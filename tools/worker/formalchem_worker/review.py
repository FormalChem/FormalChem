import json
import os
from pathlib import Path
import re
import shlex
import shutil
import subprocess
import sys
import tempfile

from .repo import run

TRUSTED_SCRIPTS = ("scripts/run_review.py", "scripts/check_review_gate.py")


def unique(pairs):
    obj = dict(pairs)
    if len(obj) != len(pairs):
        raise ValueError("Duplicate JSON field")
    return obj


def verdict(text, stage=None):
    result = json.loads(text, object_pairs_hook=unique)
    allowed = {"pass", "pass_with_caveats", "block", "advisory"}
    if stage == 1:
        allowed.remove("advisory")
    if stage == 2:
        allowed.remove("block")
    if (not isinstance(result, dict) or set(result) != {"verdict", "summary", "findings"}
            or not isinstance(result["verdict"], str) or result["verdict"] not in allowed
            or not isinstance(result["summary"], str) or not result["summary"].strip()
            or not isinstance(result["findings"], list)):
        raise ValueError("Invalid review verdict")
    fields = {"file", "issue", "fix", "evidence"}
    for item in result["findings"]:
        if (not isinstance(item, dict) or set(item) != fields | {"line"}
                or type(item["line"]) is not int or item["line"] < 1
                or any(not isinstance(item[k], str) or not item[k].strip() for k in fields)):
            raise ValueError("Invalid finding")
    return result


def head(repo, pr, slug):
    live = json.loads(run("gh", "pr", "view", str(pr), "--repo", slug,
                          "--json", "headRefOid,baseRefName", cwd=repo))
    local = run("git", "rev-parse", "HEAD", cwd=repo).strip()
    if live["headRefOid"] != local:
        raise ValueError(f"PR #{pr} head differs from local HEAD {local}")
    return local, live.get("baseRefName") or "main"


def trusted_base(repo, base_ref):
    for ref in (f"upstream/{base_ref}", f"origin/{base_ref}", base_ref):
        try:
            run("git", "rev-parse", "--verify", "--end-of-options", f"{ref}^{{commit}}", cwd=repo)
            return ref
        except subprocess.CalledProcessError:
            continue
    raise ValueError(f"Cannot locate trusted base ref for {base_ref!r}; fetch the default branch first")


def verify_trusted_scripts(repo, base_ref):
    base = trusted_base(repo, base_ref)
    dirty = run("git", "status", "--porcelain", "--", *TRUSTED_SCRIPTS, cwd=repo).strip()
    if dirty:
        raise ValueError("Refusing to execute modified local review scripts")
    diff = run("git", "diff", "--name-only", f"{base}..HEAD", "--", *TRUSTED_SCRIPTS, cwd=repo).strip()
    if diff:
        raise ValueError(
            "PR modifies trusted review scripts; refusing to execute untrusted review code with credentials"
        )
    return base


def review(repo, pr, slug, post=False, reviewer_command=None, signing_key=None):
    if post and not reviewer_command:
        raise ValueError("--post requires --reviewer-command")
    sha, base_ref = head(repo, pr, slug)
    base = verify_trusted_scripts(repo, base_ref)
    # run_review.py uses the checkout's Python environment (including PyYAML).
    python = os.getenv("FORMALCHEM_PYTHON") or shutil.which("python3") or sys.executable
    script = [python, "-B", repo / "scripts/run_review.py"]
    env = dict(os.environ, GH_REPO=slug)
    env.pop("REVIEW_SIGNING_KEY", None)
    if not reviewer_command:
        print(run(*script, "--base", base, cwd=repo, env=env))
        return
    with tempfile.TemporaryDirectory() as tmp:
        prompts, results = Path(tmp) / "prompts", Path(tmp) / "results"
        results.mkdir()
        manifest = json.loads(run(*script, "--base", base, "--stage", "all", "--output-dir", prompts,
                                  "--json", cwd=repo, env=env))
        if manifest["target_commit"] != sha:
            raise ValueError("Prompt target differs from PR head")
        for item in manifest["selected_rubrics"]:
            number, angle = item["stage"], item["angle"]
            if number not in (1, 2) or not re.fullmatch("[a-z0-9-]+", angle):
                raise ValueError("Invalid rubric")
            filename = f"stage{number}-{angle}"
            prompt = (prompts / (filename + ".md")).read_text(encoding="utf-8")
            parsed = verdict(run(*shlex.split(reviewer_command), cwd=repo, env=env, data=prompt), number)
            report = dict(pr=pr, head_sha=sha, stage=number, angle=angle, **parsed)
            (results / (filename + ".json")).write_text(json.dumps(report), encoding="utf-8")
            if parsed["verdict"] == "block":
                break
        args = [*script, "--render-scoreboard", results]
        if post:
            if head(repo, pr, slug)[0] != sha:
                raise ValueError("PR head changed during review")
            args.extend(["--post", str(pr)])
        key = signing_key if signing_key is not None else os.getenv("REVIEW_SIGNING_KEY", "")
        print(run(*args, cwd=repo, env=dict(env, REVIEW_SIGNING_KEY=key)))
