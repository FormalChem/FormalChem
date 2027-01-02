#!/usr/bin/env python3
"""Run the repository checks on a temporary project with one fault at a time."""

import argparse
from contextlib import contextmanager, redirect_stdout
import gzip
import hashlib
import io
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
from unittest.mock import patch

import yaml

import audit
import check_repo
import docs_build
import kernel
import fetch_cache
import profile_heartbeats as profile
from audit import internal_imports
from check_repo import EXPR_AST, FINGERPRINT_LOCK, read_fingerprints
from docs_build import result_type, witness_result

ROOT = Path(__file__).resolve().parents[1]
PROOF = Path("FormalChem/Example/Probe.lean")
MODULE = "FormalChem.Example.Probe"
METADATA = Path("catalog/semantic_metadata.yaml")
QUEUE = Path("catalog/expert_review_queue.yaml")
POLICY = Path("docs/DEPRECATION_POLICY.md")
CHECK = [sys.executable, "-B", "scripts/check_repo.py", "--skip-axioms"]


def prepare(root, env):
    for name in ("scripts/kernel.py", "scripts/check_repo.py", "scripts/verify_axioms.sh", "scripts/docs_build.py",
                 "lean-toolchain", "scripts/run_review.py", "formalchem.toml",
                 "review/schema.yaml", "review/rubrics/scope.md",
                 ".lake/packages/chemlib/Chemlib/Megatheorems/registry.yaml"):
        target = root / name
        target.parent.mkdir(parents=True, exist_ok=True)
        source = ROOT / name
        if source.is_file():
            shutil.copy2(source, target)
    # The one-module synthetic fixture intentionally exercises legacy static checks
    # without requiring the current 306-file physical-scope corpus.
    policy = root / "formalchem.toml"
    if policy.is_file():
        text = policy.read_text(encoding="utf-8")
        text = text.replace("require_five_point_physical_scope_for_core = true",
                            "require_five_point_physical_scope_for_core = false")
        policy.write_text(text, encoding="utf-8")
    registry = root / ".lake/packages/chemlib/formalization.yaml"
    if not registry.exists():
        registry.write_text("schema_version: 1\nproject: chemlib\nentries: []\n")
    legacy_registry = root / ".lake/packages/chemlib/Chemlib/Megatheorems/registry.yaml"
    legacy_registry.parent.mkdir(parents=True, exist_ok=True)
    legacy_registry.write_text(
        "schema_version: 1\nallowed_standard_axioms:\n- propext\n- Classical.choice\n- Quot.sound\nmegatheorems: []\n")

    # This miniature repository has no historical ledger or migration commits.
    (root / "scripts/audit.py").write_text(
        "def check_audit(*args, **kwargs):\n"
        "    return {'example': {'record_id': 'SA-example-v1', 'verdict': 'verified_with_caveats'}}\n")
    base = root / ".lake/packages/chemlib/Chemlib/Foundations/Premises.lean"
    base.parent.mkdir()
    base.touch()
    (root / PROOF).parent.mkdir(parents=True)

    # Keep the release pin and project metadata used by the production validator.
    header, marker, _ = (ROOT / "formalization.yaml").read_text().partition("\nentries:\n")
    if not marker:
        raise ValueError("missing entries section in formalization.yaml")
    (root / "formalization.yaml").write_text(header + marker + f"""  - id: example
    title: Example
    domain: Foundations
    kind: core_library
    status: proved
    axioms: standard_only
    path: {PROOF}
    canonical_id: Example.Probe
    verified_declarations:
      - module: {MODULE}
        declarations: [FormalChem.Example.exampleProof]
""")
    (root / "README.md").write_text(
        "| Active catalog entries | **1** |\n"
        "| Registered theorems | **1** |\n"
        "| Witnessed premise structures | **0** |\n"
        "all **1 / 1** library modules\n")
    (root / "README.zh-CN.md").write_text(
        "| 活跃目录条目 | **1** |\n"
        "| 登记定理 | **1** |\n"
        "| 有见证的前提结构体 | **0 / 0** |\n"
        "全部 **1 / 1** 个库模块\n")
    (root / "docs/zh-CN").mkdir(parents=True)
    for folder in ("docs", "docs/zh-CN"):
        (root / folder / "AI-POLICY.md").write_text("# Policy\n")
        (root / folder / POLICY.name).write_text("Deprecation policy fixture.\n" * 10)
    (root / METADATA).parent.mkdir()
    upstream = {"id": "upstream_example", "domain": "Foundations", "status": "proved"}
    (root / ".lake/packages/chemlib/formalization.yaml").write_text(
        json.dumps({"schema_version": 1, "project": "chemlib", "entries": [upstream]}))
    target = {"domain": "Foundations", "priority_tier": "P1_hub", "status": "queued",
              "selection_rationale": "Synthetic review queue fixture.",
              "reviewer": None, "reviewed_commit": None, "verdict": None}
    (root / QUEUE).write_text(json.dumps({
        "schema_version": 1,
        "formalchem_targets": [dict(target, id="example", repo="FormalChem/FormalChem")],
        "upstream_chemlib_targets": [dict(target, id=upstream["id"], repo="FormalChem/chemlib")],
    }))
    item = {"record_id": "SA-example-v1", "derivation_depth": "L0_mathematical_foundation",
            "primary_theorem": "FormalChem.Example.exampleProof",
            "rationale": "Minimal toy theorem verifying standard propositional truth in the test harness.",
            "caveats": ["Synthetic test fixture entry used solely by CI fault injection."]}
    (root / METADATA).write_text(json.dumps({"schema_version": 1, "entries": {"example": item}}))
    (root / "docs/STATEMENTS.md").write_text(
        "| ID | Domain | Statement / Target | Status | Path |\n|---|---|---|---|---|\n")
    (root / "docs/PROOFS.md").write_text(
        "| ID | Domain | Path | Verified Theorems | Axioms |\n|---|---|---|---|---|\n"
        f"| example | Foundations | {PROOF} | `FormalChem.Example.exampleProof` | standard_only |\n")
    (root / "FormalChem.lean").write_text(f"module\n\npublic import {MODULE}\n")
    (root / PROOF).write_text(
        "import Init\ntheorem FormalChem.Example.exampleProof : True := True.intro\n")
    subprocess.run(["git", "init", "-q", "-b", "ci-probe"], cwd=root, env=env, check=True)
    subprocess.run(["git", "add", "--force", "."], cwd=root, env=env, check=True)


def expect(root, env, command, case, diagnostic, *, reject):
    result = subprocess.run(command, cwd=root, env=env, text=True,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    lines = result.stdout.splitlines()
    # Lean prefixes its diagnostic with the location in the generated audit source.
    matched = any(line == diagnostic or line.endswith(": error: " + diagnostic) for line in lines)
    if result.returncode != int(reject) or not matched:
        raise ValueError(f"{case}: exit {result.returncode}, expected {diagnostic!r}\n{result.stdout}")
    print(f"PASS {case} (exit {result.returncode}): {diagnostic}", flush=True)


@contextmanager
def rejected(message, error_type=ValueError):
    try:
        yield
    except error_type as error:
        if str(error) != message:
            raise
    else:
        raise ValueError(f"expected rejection: {message}")
    print(f"PASS reject {message}", flush=True)


def check_review(root, env):
    # Only the two index snapshots are needed. Exercise the review tool on
    # real Git trees without creating commits or consulting the caller's HEAD.
    def snapshot():
        return subprocess.check_output(["git", "write-tree"], cwd=root, env=env, text=True).strip()

    before = snapshot()
    rubric = Path("review/rubrics/scope.md")
    (root / rubric).write_text((root / rubric).read_text() + "\n<!-- probe -->\n")
    subprocess.run(["git", "add", str(rubric)], cwd=root, env=env, check=True)
    after = snapshot()
    run = ("import sys; sys.path.insert(0, 'scripts'); import run_review as review; "
           f"review.commit = {{'base': {before!r}, 'HEAD': {after!r}}}.__getitem__; review.main()")
    command = [sys.executable, "-B", "-c", run, "--base", "base",
               "--angle", "scope", "--output-dir", "prompts", "--json"]
    result = json.loads(subprocess.check_output(command, cwd=root, env=env))
    warnings = result["protected_path_warnings"]
    prompt = (root / "prompts/stage1-scope.md").read_text()
    if ([w["path"] for w in warnings] != [str(rubric)]
            or str(rubric) not in prompt or (root / rubric).read_text() not in prompt):
        raise ValueError("review did not flag the protected rubric or include the selected rubric")
    print("PASS review of modified protected rubric", flush=True)


def check_static(root, env):
    # Negative fixture for status accounting. An in_progress entry must never
    # be counted as a statement_audited entry or declaration total.
    from docs_build import Registry
    fixture = {"status": "in_progress", "audited_declarations": [{"module": "M", "declarations": ["d"]}]}
    if Registry().audited(fixture) != 0:
        raise ValueError("in_progress entry was counted as statement_audited")
    print("PASS docs_build status fixture: in_progress is excluded from audited totals", flush=True)
    expect(root, env, CHECK, "static control", "Lean source scan passed.", reject=False)
    check_repo.check_docgen_pin_guard()
    v100 = root / "FormalChemTest/MigrationV100Transport.manifest.json"
    if v100.is_file():
        manifest = json.loads(v100.read_text())
        if not manifest:
            raise ValueError("empty v13 transport fixture")
    with tempfile.TemporaryDirectory() as directory:
        guard_root = Path(directory)
        (guard_root / "tools/docgen").mkdir(parents=True)
        pin = {"packages": [{"name": "chemlib", "rev": "a" * 40,
                             "inputRev": "v0.33.0"}]}
        (guard_root / "lake-manifest.json").write_text(json.dumps(pin))
        bad = dict(pin)
        bad["packages"] = [dict(pin["packages"][0], rev="b" * 40)]
        (guard_root / "tools/docgen/lake-manifest.json").write_text(json.dumps(bad))
        with patch.object(check_repo, "ROOT", guard_root), \
                rejected("docgen Chemlib pin drift"):
            check_repo.check_docgen_pin_guard()
    proof = (root / PROOF).read_text()
    index = Path("docs/STATEMENTS.md")
    private_path = "/".join(("", "Users", "someone", "secret"))
    local = PROOF
    base_env = {k: v for k, v in env.items() if k not in ("CI", "GITHUB_ACTIONS")}
    for flag in ("CI", "GITHUB_ACTIONS"):
        for val in ("1", ""):
            expect(root, {**base_env, flag: val}, [*CHECK, "--pre-audit"],
                   f"reject pre-audit under {flag}={val!r}",
                   "[audit] --pre-audit is forbidden in CI", reject=True)
            expect(root, {**base_env, flag: val}, [*CHECK[:-1], "--update-fingerprints"],
                   f"reject lock update under {flag}={val!r}",
                   "[audit] --update-fingerprints is forbidden in CI", reject=True)
    orphan = PROOF.with_name("Orphan.lean")
    (root / orphan).write_text("import Init\n")
    expect(root, env, CHECK, "unregistered module", f"[audit] unregistered module: {orphan}", reject=True)
    catalog = root / "formalization.yaml"
    original = catalog.read_text()
    catalog.write_text(original.replace(f"path: {PROOF}", f"path: {PROOF}\n    support_paths: [{orphan}]"))
    umbrella = root / "FormalChem.lean"
    original_umbrella = umbrella.read_text()
    umbrella.write_text(f"module\n\npublic import FormalChem.Example.Orphan\npublic import {MODULE}\n")
    for name in ("README.md", "README.zh-CN.md"):
        page = root / name
        page.write_text(page.read_text(encoding="utf-8").replace("**1 / 1**", "**2 / 2**"),
                        encoding="utf-8")
    expect(root, env, CHECK, "registered helper", "Lean source scan passed.", reject=False)
    umbrella.write_text(original_umbrella)
    catalog.write_text(original)
    (root / orphan).unlink()
    for name in ("README.md", "README.zh-CN.md"):
        page = root / name
        page.write_text(page.read_text(encoding="utf-8").replace("**2 / 2**", "**1 / 1**"),
                        encoding="utf-8")
    collision = root / ".lake/packages/chemlib/Chemlib/Example/Probe.lean"
    collision.parent.mkdir()
    collision.write_bytes((root / local).read_bytes())
    expect(root, env, CHECK, "two-repo collision",
           "[audit] duplicate module: Example/Probe.lean", reject=True)
    collision.unlink()
    # Move the index entry too, so the hygiene scan reaches the policy check.
    backup = POLICY.with_suffix(".bak")
    subprocess.run(["git", "mv", POLICY, backup], cwd=root, env=env, check=True)
    expect(root, env, CHECK, "missing deprecation policy", f"[audit] missing policy: {POLICY}", reject=True)
    subprocess.run(["git", "mv", backup, POLICY], cwd=root, env=env, check=True)
    cases = [
        (POLICY, (root / POLICY).read_text() + "ChemPaperLib", "stale deprecation policy",
         f"[audit] policy drift in {POLICY}: ChemPaperLib"),
        (Path("docs/AI-POLICY.md"), "not stored in this repository", "stale English policy",
         "[audit] policy drift in docs/AI-POLICY.md: not stored in this repository"),
        (Path("docs/AI-POLICY.md"), "See vendor/custom-pkg for details.", "stale vendor path in policy",
         "[audit] policy drift in docs/AI-POLICY.md: vendor/"),
        (Path("docs/zh-CN/AI-POLICY.md"), "待核定", "stale Chinese policy",
         "[audit] policy drift in docs/zh-CN/AI-POLICY.md: 待核定"),
        (local, "import Mathlib.Init import Papers.Example.Proof\n", "cross-layer import", f"[core import] {local}:1"),
        (local, "import\nPapers.Example\n", "multiline cross-layer import", f"[core import] {local}:1"),
        (local, "import /-\ncomment\n-/ Mathlib\n", "comment before Mathlib", f"[bare Mathlib import] {local}:1"),
        (local, "import Mathlib.Tactic\n", "bare tactic import", f"[bare Mathlib.Tactic import] {local}:1"),
        (PROOF, proof.replace("True.intro", "by sorry"), "incomplete proof", f"[sorry] {PROOF}:2"),
        (PROOF, proof + "axiom fake : False\n", "custom axiom", f"[axiom] {PROOF}:3"),
        (PROOF, proof + "example : True := by native_decide\n", "native decision procedure",
         f"[native_decide] {PROOF}:3"),
        (index, private_path + "\n\n" + (root / index).read_text(), "private path", f"[local-path] {index}:1"),
    ]
    for field, changes, issue in (
        ("formalchem_targets", {"id": "unknown"}, "unknown expert review ID in FormalChem/FormalChem: unknown"),
        ("upstream_chemlib_targets", {"id": "unknown"}, "unknown expert review ID in FormalChem/chemlib: unknown"),
        ("formalchem_targets", {"reviewer": "Reviewer"}, "invalid reviewer for queued target: example"),
        ("formalchem_targets", {"status": "reviewed", "reviewer": "Reviewer",
                               "reviewed_commit": "a" * 39, "verdict": "verified_faithful"},
         "invalid reviewed_commit: example"),
    ):
        queue = json.loads((root / QUEUE).read_bytes())
        queue[field][0].update(changes)
        cases.append((QUEUE, json.dumps(queue), issue, f"[audit] {issue}"))
    for field, value, issue in (("caveats", [], "missing caveats"),
                                ("caveats", ["short"], "invalid caveats"),
                                ("rationale", "brief", "missing or brief rationale"),
                                ("record_id", "SA-example-v2", "semantic record_id mismatch"),
                                ("derivation_depth", "invalid", "invalid derivation_depth")):
        data = json.loads((root / METADATA).read_bytes())
        data["entries"]["example"][field] = value
        cases.append((METADATA, json.dumps(data), issue, f"[audit] {issue}: example"))
    # Reject FormalChem.lean / proof_path bypass and cross-entry duplicate verified declarations.
    catalog_text = (root / "formalization.yaml").read_text()
    cases.append((
        Path("formalization.yaml"),
        catalog_text + f"""  - id: example_copy
    title: Example Copy
    domain: Foundations
    kind: core_library
    status: proved
    axioms: standard_only
    path: FormalChem.lean
    proof_path: {PROOF}
    verified_declarations:
      - module: {MODULE}
        declarations: [FormalChem.Example.exampleProof]
""",
        "FormalChem.lean entry path bypass",
        "[audit] FormalChem.lean cannot be an entry path: example_copy",
    ))
    cases.append((
        Path("formalization.yaml"),
        catalog_text + f"""  - id: paper_dup
    title: Duplicate Decl Copy
    domain: Foundations
    kind: paper
    status: proved
    axioms: standard_only
    path: {PROOF}
    proof_path: {PROOF}
    verified_declarations:
      - module: {MODULE}
        declarations: [FormalChem.Example.exampleProof]
""",
        "cross-entry duplicate verified declaration",
        "[audit] duplicate verified declaration across entries: paper_dup",
    ))
    cases.append((
        Path("scripts/audit.py"),
        "def check_audit(*args, **kwargs):\n"
        "    return {'example': {'record_id': 'SA-example-v1', 'verdict': 'needs_revision'}}\n",
        "active proved entry needs_revision",
        "[audit] active entry needs revision: example",
    ))
    cases.append((PROOF, "-- line\n" * 801, "line limit", f"[audit] line limit: {PROOF}: 801 > 800"))
    for source, issue in [
        ("sorryAx", "sorryAx"), ("Lean.ofReduceBool", "Lean.ofReduceBool"),
        ("Lean . trustCompiler", "Lean.trustCompiler"), ("«sorryAx»", "sorryAx"),
        ("_root_.«Lean».«ofReduceBool»", "Lean.ofReduceBool"), ("decide +native", "decide +native"),
        ("-- CAT-THERMO-001", "process marker"), ("/- stage2_catalog_fix -/", "process marker"),
        ("-- KT2", "process marker"),
    ]:
        cases.append((PROOF, proof + source + "\n", source, f"[{issue}] {PROOF}:3"))
    for path, contents, case, diagnostic in cases:
        target = root / path
        original = target.read_bytes()
        target.write_text(contents)
        expect(root, env, CHECK, case, diagnostic, reject=True)
        target.write_bytes(original)


def check_archives(root, env):
    path = root / "docs/Probe.GZ"
    issue = f"[audit] invalid gzip: {path}"
    good = kernel.deterministic_gzip(b"public\n")
    if (good != kernel.deterministic_gzip(b"public\n") or good[9] != 255
            or gzip.decompress(good) != b"public\n"):
        raise ValueError("non-deterministic gzip header or payload")
    path.write_bytes(good)
    expect(root, env, CHECK, "non-catalog gzip", "Public hygiene passed.", reject=False)
    secret = "/".join(("", "Users", "someone", "secret"))
    path.write_bytes(good + kernel.deterministic_gzip(secret.encode()))
    expect(root, env, CHECK, "gzip second member", "[local-path] docs/Probe.GZ:2", reject=True)
    for case, data in (("truncated", good[:-1]), ("empty", b""), ("corrupt", b"invalid")):
        path.write_bytes(data)
        expect(root, env, CHECK, case + " gzip", issue, reject=True)
    path.unlink()

    path = root / check_repo.TYPE_INDEX
    live = b'{"declarations":[{"kind":"theorem"}]}'
    with patch.object(kernel, "type_index_bytes", return_value=live):
        path.write_bytes(gzip.compress(live, mtime=1))
        check_repo.check_type_index(path)
        stale = kernel.deterministic_gzip(live.replace(b"theorem", b"def"))
        path.write_bytes(stale)
        with rejected("[type-index] stale catalog/type_index.json.gz, run python3 -B scripts/kernel.py --type-index"):
            check_repo.check_type_index(path)
        if path.read_bytes() != stale:
            raise ValueError("freshness check rewrote stale index")
        path.write_bytes(stale[:-1])
        with rejected(f"invalid gzip: {path}"):
            check_repo.check_type_index(path)
        path.unlink()
        for linked in (False, True):
            if linked:
                path.symlink_to(root / METADATA)
            with rejected("[type-index] missing or linked catalog/type_index.json.gz"):
                check_repo.check_type_index(path)
        path.unlink()


def check_transport_manifest():
    name, symbol = "FormalChem.Example.exampleProof", "FormalChemTest.MigrationV090Transport.bridge"
    before, after = {name: "a" * 64}, {name: "b" * 64}
    entry = dict(before_sha256=before[name], after_sha256=after[name], proof=symbol)
    source = "namespace FormalChemTest.MigrationV090Transport\ntheorem bridge : True ↔ True := Iff.rfl\n".encode()

    def replay(entries, lean=source):
        def read(root, rev, path, missing_ok=False):
            if rev != "migration":
                raise ValueError("wrong transport snapshot")
            return {audit.TRANSPORT + ".manifest.json": json.dumps(entries).encode(),
                    audit.TRANSPORT + ".lean": lean}[path]

        with patch.object(audit, "blob", read):
            audit.transport_manifest(ROOT, "migration", before, after, audit.TRANSPORT)

    replay({name: entry})
    for entries in ({}, {name: entry, "extra": entry}):
        with rejected("transport manifest declaration mismatch"):
            replay(entries)
    with rejected(f"invalid transport fingerprints: {name}"):
        replay({name: dict(entry, after_sha256=before[name])})
    with rejected(f"invalid transport proof: {name}"):
        replay({name: entry}, source.replace(b"theorem", b"-- theorem"))
    for token in (b"sorry", b"admit", b"axiom"):
        with rejected("forbidden transport proof token"):
            replay({name: entry}, source + token)


def check_sharded_ledger():
    """Exercise fail-closed archive loading without invoking Lean."""
    baseline = "```yaml\nrecord_id: SA-BASELINE-COMPACT-v1\naudit_kind: baseline\n```\n"
    active = "```yaml\nrecord_id: SA-example-v2\naudit_kind: catalog_entry\n```\n"
    shard = "```yaml\nrecord_id: SA-example-v1\naudit_kind: catalog_entry\n```\n".encode()
    with tempfile.TemporaryDirectory() as directory:
        root = Path(directory)
        (root / "docs/audit_archive").mkdir(parents=True)
        def write(manifest, tail=""):
            (root / audit.REGISTRY).write_text(
                baseline + active + "<!-- generated:archive:begin -->\n" + manifest
                + "<!-- generated:archive:end -->\n" + tail, encoding="utf-8")
            (root / "docs/audit_archive/shard.md").write_bytes(shard)
        sha = hashlib.sha256(shard).hexdigest()
        write(f"| Shard | Records | SHA-256 |\n|---|---|---|\n| shard.md | 1 | {sha} |\n")
        expanded = [yaml.safe_load(b)["record_id"] for b in audit.BLOCK.findall(audit.load_ledger_bytes(root))]
        if expanded != ["SA-BASELINE-COMPACT-v1", "SA-example-v1", "SA-example-v2"]:
            raise ValueError(f"unexpected sharded ledger order: {expanded}")
        # A prose mention of record_id inside a YAML block must not inflate the shard count.
        prose = shard + b"```yaml\ncaveats:\n  - 'Mention record_id: inside caveat prose'\n```\n"
        prose_sha = hashlib.sha256(prose).hexdigest()
        (root / "docs/audit_archive/shard.md").write_bytes(prose)
        (root / audit.REGISTRY).write_text(
            baseline + active + "<!-- generated:archive:begin -->\n"
            f"| Shard | Records | SHA-256 |\n|---|---|---|\n| shard.md | 1 | {prose_sha} |\n"
            "<!-- generated:archive:end -->\n", encoding="utf-8")
        audit.load_ledger_bytes(root)
        print("PASS sharded ledger ignores prose record_id mentions", flush=True)
        cases = [
            ("missing shard", lambda: (root / "docs/audit_archive/shard.md").unlink()),
            ("tampered SHA-256", lambda: write(f"| shard.md | 1 | {'0' * 64} |\n")),
            ("record count mismatch", lambda: write(f"| shard.md | 2 | {sha} |\n")),
            ("unlisted shard", lambda: (root / "docs/audit_archive/extra.md").write_bytes(shard)),
            ("path traversal", lambda: write(f"| ../shard.md | 1 | {sha} |\n")),
            ("missing markers", lambda: (root / audit.REGISTRY).write_text(baseline)),
            ("duplicate markers", lambda: write(f"| shard.md | 1 | {sha} |\n") or
             (root / audit.REGISTRY).write_text((root / audit.REGISTRY).read_text() + "<!-- generated:archive:begin -->")),
            ("YAML fence in after", lambda: write(f"| shard.md | 1 | {sha} |\n", "```yaml\nbad: true\n```\n")),
        ]
        for label, mutate in cases:
            write(f"| shard.md | 1 | {sha} |\n")
            mutate()
            try:
                audit.load_ledger_bytes(root)
            except ValueError:
                print(f"PASS sharded ledger fault: {label}", flush=True)
            else:
                raise ValueError(f"accepted sharded ledger fault: {label}")


def check_v14_ast_faults():
    """Lean-free synthetic checks for strict v14 commitments and restrictions."""
    import replay_transport as replay
    old = ("app", ("const", 'a."Mathlib"."Old"', "[]"), ("lit", "natVal", "1"))
    new = ("app", ("const", 'a."Mathlib"."New"', "[]"), ("lit", "natVal", "1"))
    hunks = [{"path": [0], "old": list(old[1]), "new": list(new[1])}]
    if replay._v14_apply_hunks(old, hunks) != new:
        raise ValueError("v14 synthetic atom rename failed")
    with rejected("v14 delta old subtree mismatch at (0,)"):
        replay._v14_apply_hunks(old, [{"path": [0], "old": ["const", "wrong"], "new": list(new[1])}])
    _, commitment = replay._v14_delta_commitment(old, new)
    tampered = dict(commitment, diff_sha256="0" * 64)
    with rejected("v14 delta sha256 mismatch: synthetic"):
        replay._v14_verify_delta_commitment("synthetic", old, new, tampered)
    tampered = dict(commitment, hunk_count=commitment["hunk_count"] + 1)
    with rejected("v14 delta hunk count mismatch: synthetic"):
        replay._v14_verify_delta_commitment("synthetic", old, new, tampered)
    with rejected('unlisted v14 atom rename: a."Mathlib"."Old" -> a."Mathlib"."New"'):
        replay.normalize_v14_source_tree(
            '1 0 0 const a."Mathlib"."Old" []',
            '1 0 0 const a."Mathlib"."New" []')
    with rejected("v14 structural alignment allowlist mismatch"):
        replay._v14_check_failed_alignments(set())
    changed_domain = ("app", ("const", 'a."FormalChem"."Changed"', "[]"),
                      ("lit", "natVal", "1"))
    _, changed_commitment = replay._v14_delta_commitment(old, changed_domain)
    with rejected("changed FormalChem/Chemlib constants: synthetic"):
        replay._v14_verify_delta_commitment("synthetic", old, changed_domain, changed_commitment)
    print("PASS v14 synthetic AST fault injections", flush=True)


def check_affected_entries():
    entries = {k: {"verified_declarations": [{"declarations": [k]}]}
               for k in ("owner", "former", "new", "unchanged")}
    old = {k: set() for k in entries}
    new = {k: set() for k in entries}
    old["former"].add("Chemlib/Removed.lean")
    new["new"].add("FormalChem/Changed.lean")
    with patch.object(audit, "blob", return_value=b""), patch.object(audit, "inventory", return_value=entries), \
            patch.object(audit, "watches_at", side_effect=[old, new]):
        required = audit.affected_entries(ROOT, ROOT, "source", "migration", {"owner"},
                                          {"FormalChem/Changed.lean"}, {"Chemlib/Removed.lean"})
    if required != {"owner", "former", "new"}:
        raise ValueError(f"incorrect post-migration scope: {required}")


def check_profiles():
    trace = "[Elab.command] [12345.000] a\n[Elab.command] [2500.000] b"
    summary = "cumulative profiling times:\n\telaboration 25ms"
    if profile.parse_profile(trace, summary) != (12.345, 0.025):
        raise ValueError("incorrect heartbeat peak or elapsed time")
    with rejected("invalid Elab.command heartbeat count"):
        profile.parse_profile("[Elab.command] [?] a", summary)
    args = argparse.Namespace(files=None, git_diff="main", sample=False)
    with patch.object(profile.subprocess, "check_output",
                      return_value=b"FormalChem.lean\0FormalChem/Example/Probe.lean\0"):
        if profile.select_files(args) != [PROOF]:
            raise ValueError("unexpected profile file selection")
    limits = profile.budgets(ROOT / "catalog/perf_budgets.json")
    for wall, peak, reason in [(0, limits["max_decl_heartbeats"] + 1, "heartbeats"),
                               (limits["max_wall_seconds"] + 1, 0, "wall time")]:
        output = io.StringIO()
        with patch.object(profile, "measure", return_value=(wall, peak, 0)), redirect_stdout(output):
            code = profile.main(["--sample", "--max-files", "1", "--fail-on-regression"])
        if code != 1 or f"FAIL ({reason})" not in output.getvalue():
            raise ValueError(f"missed {reason} regression")
    with tempfile.TemporaryDirectory() as tmp:
        config = Path(tmp) / "budgets.json"
        target = Path(profile.SAMPLE[0])
        module = profile.module_name(target)
        override = {"max_wall_seconds": 70.5, "max_decl_heartbeats": 300000, "reason": "fixture"}
        for name, change in [(MODULE, {}), ("../FormalChem", {}), (module, {"reason": " "}),
                             (module, {"max_decl_heartbeats": 0}), (module, {"max_wall_seconds": True}),
                             (module, {"max_wall_seconds": float("inf")}), (module, {"typo": 1})]:
            config.write_text(json.dumps(dict(limits, module_overrides={name: override | change})))
            with rejected(f"invalid module override: {name!r}"):
                profile.main(["--check-config", "--budget-file", str(config)])
        config.write_text(json.dumps(dict(limits, module_overrides={module: override})))
        diff = os.fsencode(profile.SAMPLE[1]) + b"\0" + os.fsencode(target) + b"\0"
        for wall, peak, expected in [(70.5, 300000, 0), (71, 300000, 1), (70, 300001, 1)]:
            output = io.StringIO()
            with (patch.object(profile.subprocess, "check_output", return_value=diff),
                  patch.object(profile, "measure", return_value=(wall, peak, 0)) as measure,
                  redirect_stdout(output)):
                code = profile.main(["--git-diff", "main", "--max-files", "1",
                                     "--budget-file", str(config), "--fail-on-regression"])
            measure.assert_called_once_with(target)
            if code != expected or "profiled 1 of 2" not in output.getvalue():
                raise ValueError("incorrect module override or truncation")
    print("PASS module override validation, limits and diff priority", flush=True)
    print("PASS command profile parser, barrel exclusion and budget failures", flush=True)


def check_parsers():
    header = """/- /- import FormalChem.Hidden -/
import Chemlib.Hidden
-/
module
public import FormalChem.A /- comment -/ import Chemlib.B -- import FormalChem.Hidden
-- import FormalChem.Hidden
import Chemlib.C
namespace FormalChem.Phantom
"""
    if list(internal_imports(header)) != ["FormalChem/A.lean", "Chemlib/B.lean", "Chemlib/C.lean"]:
        raise ValueError("incorrect import closure edges")
    for source in ("import\nFormalChem.A", "import /-\ncomment\n-/ FormalChem.A",
                   "import FormalChem.A\nnamespace FormalChem.B"):
        if list(internal_imports(source)) != ["FormalChem/A.lean"]:
            raise ValueError(f"incorrect import edges: {source}")
    accepted = ("M", "M ⊤ ⊥", "Nonempty (M ℝ)", "∃ (m : M ⊤) (x : Nat), True",
                "∃ x, Nonempty (M x)", "True ∧ Nonempty M", "∀ x : ℝ, 0 < x → Nonempty (M x)",
                "∀ (x : Real) (y : Nat), 0 < x → Nonempty (M x y)", "∀ x : ℤ, Nonempty M")
    rejected = ("False → Nonempty M", "Nonempty M → Nonempty M", "∀ h : False, Nonempty M",
                "∀ h : Nonempty M, Nonempty M", "Nonempty (Option M)", "∀ x : ℝ, False → Nonempty M")
    for value in accepted + rejected:
        if witness_result(result_type(value + " := by trivial", 0), {"M"}) != (value in accepted):
            raise ValueError(f"incorrect witness result: {value}")
    print("PASS import and witness parsers", flush=True)


def check_record_rules():
    row = {"record_id": "SA-example-v1", "auditors": {"gpt": "verified_faithful", "claude": "invalid"},
           "verdict": "verified_faithful", "audited_declarations": ["exampleProof"],
           "audited_declarations_count": 1, "watched_files": [str(PROOF)]}
    with rejected("invalid auditor vote: SA-example-v1"):
        audit.check_record(row)
    base = {"record_id": "SA-example-v1", "verdict": "verified_with_caveats",
            "caveats": ["Synthetic test caveat describing an explicit idealization boundary."],
            "provenance": {"independent_of_author": True, "review_commit": "a" * 40},
            "audited_commit": "a" * 40}
    audit.check_evidence(base)
    for bad, label, message in (
        ({k: v for k, v in base.items() if k != "caveats"}, "missing caveats field",
         "missing caveats field: SA-example-v1"),
        (dict(base, verdict="verified_faithful",
              auditors={"gpt": "verified_faithful", "claude": "verified_faithful"}),
         "faithful with caveats", "unexpected caveats: SA-example-v1"),
        (dict(base, caveats=[]), "caveated with empty caveats", "missing or invalid caveats: SA-example-v1"),
        (dict(base, verdict="needs_revision", caveats="not-a-list"), "needs_revision non-list caveats",
         "missing or invalid caveats: SA-example-v1"),
        (dict(base, provenance={"independent_of_author": False, "review_commit": "a" * 40}),
         "not independent", "invalid provenance: SA-example-v1"),
        (dict(base, provenance={"independent_of_author": True, "review_commit": "b" * 40}),
         "review commit mismatch", "invalid provenance: SA-example-v1"),
    ):
        with rejected(message):
            audit.check_evidence(bad)
        print(f"PASS evidence: {label}", flush=True)
    # Reject invalid manifest fields and competing lakefile.lean.
    manifest_data = json.loads((ROOT / audit.MANIFEST).read_bytes())
    bad_subdir = json.loads(json.dumps(manifest_data))
    for pkg in bad_subdir["packages"]:
        if pkg["name"] == "chemlib":
            pkg["subDir"] = "evil"
    with rejected("invalid chemlib dependency"):
        audit.upstream_package(json.dumps(bad_subdir).encode())
    with tempfile.TemporaryDirectory() as dep_dir:
        dep_root = Path(dep_dir)
        (dep_root / "lakefile.lean").write_text("-- shadows lakefile.toml\n")
        (dep_root / "lakefile.toml").write_text('name = "formalchem"\n')
        with rejected("competing lakefile.lean shadows lakefile.toml"):
            audit.current_dependency(dep_root, dep_root)
        (dep_root / "lakefile.lean").unlink()
        (dep_root / ".lake").mkdir()
        (dep_root / ".lake/package-overrides.json").write_text(
            json.dumps({"packages": [{"name": "chemlib", "type": "path", "dir": "../chemlib"}]}))
        with rejected("package-overrides.json is forbidden during audit"):
            audit.current_dependency(dep_root, dep_root)
        (dep_root / ".lake/package-overrides.json").unlink()
        with patch.dict(os.environ, {"LAKE_PKG_URL_MAP": json.dumps({"chemlib": "https://example.invalid"})}):
            with rejected("LAKE_PKG_URL_MAP override is forbidden during audit"):
                audit.current_dependency(dep_root, dep_root)
    print("PASS reject competing lakefile.lean, package-overrides.json, and LAKE_PKG_URL_MAP", flush=True)
    entries = audit.inventory((ROOT / "formalization.yaml").read_bytes())
    with patch.object(audit, "is_ancestor", return_value=False):
        with rejected("audit history does not descend from the compaction baseline"):
            audit.check_audit(ROOT, entries, kernel=False, offline=True)
    print("PASS reject audit history not descending from the compaction baseline", flush=True)


def check_author_sources():
    for family, aliases in {"openai": ("GPT-5", "openai", "Codex"), "google": ("Gemini", "google"),
                            "minimax": ("MiniMax", "minimax_m4"),
                            **{name: (name,) for name in ("claude", "deepseek", "kimi", "qwen", "llama", "grok")}}.items():
        if any(audit.auditor_family(alias) != family for alias in aliases):
            raise ValueError(f"incorrect family normalization: {family}")
    row = {"record_id": "example", "auditors": {"GPT-5": None, "gemini": None}}
    for source in ({"author_kind": "human"}, {"generating_model_family": "claude"},
                   {"generating_model_families": ["Kimi", "Qwen3"]}):
        audit.check_author_provenance(dict(row, provenance=source))
    for source, error in (
        ({}, "expected one author source: example"),
        ({"author_kind": "human", "generating_model_family": "kimi"}, "expected one author source: example"),
        ({"generating_model_family": "kimi", "generating_model_families": ["qwen"]}, "expected one author source: example"),
        ({"author_kind": "other"}, "invalid author kind: example"),
        ({"generating_model_family": "gptfake"}, "unknown auditor family: gptfake"),
        ({"generating_model_families": []}, "invalid author families: example"),
        ({"generating_model_families": ["GPT", "codex"]}, "duplicate author family: example"),
        ({"generating_model_family": "codex"}, "author and auditor families overlap: example"),
        ({"generating_model_families": ["kimi", "Google"]}, "author and auditor families overlap: example"),
    ):
        with rejected(error):
            audit.check_author_provenance(dict(row, provenance=source))
    with rejected("expected distinct auditor families: example"):
        audit.check_author_provenance(dict(row, auditors={"GPT": None, "codex": None},
                                           provenance={"author_kind": "human"}))
    with rejected("expected one author source: example"):
        audit.check_authors(row, required=True)


def _ledger_text():
    return (ROOT / audit.REGISTRY).read_text(encoding="utf-8")


def _replace_block(text, index, replacement):
    match = list(audit.BLOCK.finditer(text.encode()))[index]
    return (text.encode()[:match.start(1)] + replacement + text.encode()[match.end(1):]).decode()


def _duplicate_block(text, index):
    match = list(audit.BLOCK.finditer(text.encode()))[index]
    full = text.encode()[match.start():match.end()]
    return (text.encode()[:match.end()] + b"\n" + full + text.encode()[match.end():]).decode()


def _prepend_block(text, index):
    match = list(audit.BLOCK.finditer(text.encode()))[index]
    full = text.encode()[match.start():match.end()]
    return (full + b"\n" + text.encode()).decode()


def _check_ledger(ledger, expected, error_type=ValueError, metadata=None, entries=None):
    entries = entries or audit.inventory((ROOT / "formalization.yaml").read_bytes())
    original = Path.read_bytes

    def modified(file):
        path = Path(file)
        if path == ROOT / audit.REGISTRY:
            return ledger if isinstance(ledger, bytes) else ledger.encode()
        if metadata is not None and path == ROOT / METADATA:
            return metadata
        return original(file)

    with patch.object(Path, "read_bytes", modified):
        try:
            result = audit.check_audit(ROOT, entries, kernel=False, offline=True)
        except error_type as error:
            if expected is None or str(error) != expected:
                raise
            print(f"PASS reject {expected}", flush=True)
            return None
        if expected is not None:
            raise ValueError(f"accepted ledger fault, expected {expected!r}")
        return result


def check_baseline_tampering():
    text = _ledger_text()
    baseline_block = audit.BLOCK.findall(text.encode())[0]
    first = yaml.safe_load(audit.BLOCK.findall(text.encode())[1])
    key, rid, commit = first["entry_id"], first["record_id"], first["audited_commit"]
    block = audit.BLOCK.findall(text.encode())[1]
    tampered_block = block.replace(commit.encode(), b"0" * 40, 1)
    dropped_block = block.replace(b"- lake-manifest.json\n", b"", 1)
    cases = [
        (_replace_block(text, 0, baseline_block.replace(
            f"baseline_commit: {audit.COMPACT_BASELINE}".encode(), f"baseline_commit: {'0' * 40}".encode())),
         "invalid SA-BASELINE-COMPACT-v1 anchor"),
        (_replace_block(text, 0, baseline_block.replace(
            f"archived_ledger_sha256: {audit.ARCHIVED_LEDGER_SHA256}".encode(),
            f"archived_ledger_sha256: {'0' * 64}".encode())),
         "unbound archived_ledger_sha256"),
        (_replace_block(text, 0, baseline_block.replace(
            b"carried_records_count: 362", b"carried_records_count: 361")),
         "carried_records_count mismatch"),
        (_replace_block(text, 1, tampered_block), f"carried record tampered: {key}"),
        (_replace_block(text, 1, dropped_block),
         f"incomplete watch set: {key}: ['lake-manifest.json']"),
        (_duplicate_block(text, 1), f"invalid or duplicate carried record: {rid}"),
        (_prepend_block(text, 1), "invalid SA-BASELINE-COMPACT-v1 fields"),
    ]
    for ledger, message in cases:
        _check_ledger(ledger, message)
    with patch.object(audit, "ARCHIVED_LEDGER_SHA256", "0" * 64):
        with rejected("unbound archived_ledger_sha256"):
            audit.check_audit(ROOT, audit.inventory((ROOT / "formalization.yaml").read_bytes()),
                              kernel=False, offline=True)
    # Chinese overview: 0 YAML blocks and a link to the English registry.
    original = Path.read_bytes
    for mirror, message in (
        (original(ROOT / audit.MIRROR) + b"\n```yaml\nrecord_id: SA-Bogus-v1\n```\n",
         "Chinese audit overview must not contain YAML blocks"),
        (original(ROOT / audit.MIRROR).replace(b"../SEMANTIC_AUDIT.md", b"../OTHER.md"),
         "Chinese audit overview must link to ../SEMANTIC_AUDIT.md"),
    ):
        def modified(file, data=mirror):
            return data if Path(file) == ROOT / audit.MIRROR else original(file)
        with patch.object(Path, "read_bytes", modified):
            with rejected(message):
                audit.check_audit(ROOT, audit.inventory((ROOT / "formalization.yaml").read_bytes()),
                                  kernel=False, offline=True)
    # Semantic metadata must reference the current record_id.
    metadata = yaml.safe_load((ROOT / METADATA).read_bytes())
    metadata["entries"][key]["record_id"] = "SA-bogus-v1"
    _check_ledger(text, f"semantic record_id mismatch: {key}",
                  metadata=yaml.safe_dump(metadata, sort_keys=False).encode())


def _post_baseline_record(key, row, **overrides):
    version = int(row["record_id"].rsplit("-v", 1)[1]) + 1
    record = {
        "record_id": f"SA-{key}-v{version}", "audit_kind": "catalog_entry", "entry_id": key,
        "module": row["module"], "watched_files": row["watched_files"],
        "audited_commit": audit.COMPACT_BASELINE, "scope": "synthetic post-baseline re-audit",
        "derived_status": "current", "supersedes": row["record_id"],
        "auditors": {"claude_opus_5_5": "verified_faithful", "deepseek_v4_1_flash": "verified_faithful"},
        "verdict": "verified_faithful", "caveats": [],
        "provenance": {"independent_of_author": True,
                       "review_commit": audit.COMPACT_BASELINE,
                       "generating_model_family": "kimi"},
        "audited_declarations_count": row["audited_declarations_count"],
        "audited_declarations": row["audited_declarations"],
    }
    record.update(overrides)
    return record


def check_post_baseline():
    text = _ledger_text()
    first = yaml.safe_load(audit.BLOCK.findall(text.encode())[1])
    key, row = first["entry_id"], first
    good = _post_baseline_record(key, row)
    metadata = yaml.safe_load((ROOT / METADATA).read_bytes())
    metadata["entries"][key]["record_id"] = good["record_id"]
    metadata_bytes = yaml.safe_dump(metadata, sort_keys=False).encode()
    encoded = yaml.safe_dump(good, sort_keys=False).encode()
    ledger = text + "\n```yaml\n" + encoded.decode() + "```\n"
    result = _check_ledger(ledger, None, metadata=metadata_bytes)
    if result[key]["record_id"] != good["record_id"]:
        raise ValueError("post-baseline record was not adopted")
    print(f"PASS accept strict post-baseline record {good['record_id']}", flush=True)
    parent = audit.git(ROOT, "rev-parse", audit.COMPACT_BASELINE + "^").decode().strip()
    caveated = _post_baseline_record(
        key, row, verdict="verified_with_caveats",
        auditors={"claude_opus_5_5": "verified_with_caveats", "deepseek_v4_1_flash": "verified_with_caveats"})
    missing_caveats = {k: v for k, v in caveated.items() if k != "caveats"}
    cases = [
        (_post_baseline_record(key, row, **{"provenance": None}), "expected one author source"),
        (missing_caveats, "missing caveats field"),
        (dict(caveated, caveats=[]), "missing or invalid caveats"),
        (dict(good, caveats=["Synthetic caveat describing an explicit idealization boundary."]),
         "unexpected caveats"),
        (dict(good, provenance={**good["provenance"], "independent_of_author": False}),
         "invalid provenance"),
        (dict(good, auditors={"claude_opus_5_5": "verified_faithful",
                              "claude_sonnet_5_5": "verified_faithful"}),
         "expected distinct auditor families"),
        (dict(good, provenance={**good["provenance"], "generating_model_family": "claude"}),
         "author and auditor families overlap"),
        (dict(good, record_id=f"SA-{key}-v{int(row['record_id'].rsplit('-v', 1)[1]) + 2}"),
         "version gap"),
        (dict(good, supersedes="SA-bogus-v1"), "invalid supersedes"),
        (dict(good, watched_files=[row["module"]]), "incomplete watch set"),
        (dict(good, audited_commit=parent,
              provenance={**good["provenance"], "review_commit": parent}),
         "post-baseline audit predates baseline"),
    ]
    record_scoped = {
        "expected one author source", "missing caveats field", "missing or invalid caveats",
        "unexpected caveats", "invalid provenance", "expected distinct auditor families",
        "author and auditor families overlap"}
    for record, message in cases:
        if record.get("provenance") is None:
            record = {k: v for k, v in record.items() if k != "provenance"}
        rid = record["record_id"] if message in record_scoped else key
        bad_ledger = text + "\n```yaml\n" + yaml.safe_dump(record, sort_keys=False) + "```\n"
        _check_ledger(bad_ledger, f"{message}: {rid}", metadata=metadata_bytes)
    # Watched-file staleness in the working tree and declaration-set drift.
    watched_local = next(p for p in row["watched_files"] if p.startswith("FormalChem/"))
    watched_upstream = next(p for p in row["watched_files"] if p.startswith("Chemlib/"))
    original = Path.read_bytes
    for target, watched in ((ROOT / watched_local, watched_local),
                            (ROOT / audit.MANIFEST, audit.MANIFEST),
                            (ROOT / ".lake/packages/chemlib" / watched_upstream, watched_upstream)):
        def modified(file, target=target):
            data = original(file)
            return data + b"\n" if Path(file) == target else data
        with patch.object(Path, "read_bytes", modified):
            with rejected(f"stale watched file: {watched}", audit.Stale):
                audit.check_audit(ROOT, audit.inventory((ROOT / "formalization.yaml").read_bytes()),
                                  kernel=False, offline=True)
    entries = audit.inventory((ROOT / "formalization.yaml").read_bytes())
    drifted = json.loads(json.dumps(entries))
    group = drifted[key]["verified_declarations"][0]
    group["declarations"] = group["declarations"][:-1]
    with rejected(f"stale catalog: {key}", audit.Stale):
        audit.check_audit(ROOT, drifted, kernel=False, offline=True)
    print("PASS declaration-set drift rejected as stale", flush=True)
    # A new active proved entry with no audit record must be rejected.
    extended = json.loads(json.dumps(entries))
    extended["example-new"] = {
        "id": "example-new", "title": "Synthetic", "domain": "Foundations",
        "kind": "core_library", "status": "proved", "axioms": "standard_only",
        "path": "FormalChem/Foundations/ReactionBalancing.lean",
        "verified_declarations": [{"module": "FormalChem.Foundations.ReactionBalancing",
                                   "declarations": ["isBalancedReaction_iff_mulVec_eq_zero"]}]}
    with rejected("missing audit record: ['example-new']"):
        audit.check_audit(ROOT, extended, kernel=False, offline=True)
    print("PASS reject active proved entry lacking an audit record", flush=True)


def _git(cwd, env, *args):
    return subprocess.check_output(
        ["git", "-c", "user.name=ci", "-c", "user.email=ci@example.invalid", *args],
        cwd=cwd, env=env, text=True).strip()


def check_post_baseline_commits(env):
    """Real commits: a watched-file change after the baseline is re-audited without a migration."""
    with tempfile.TemporaryDirectory() as directory:
        base = Path(directory).resolve()
        root = base / "repo"
        upstream = root / ".lake/packages/chemlib"
        upstream.mkdir(parents=True)
        (root / "FormalChem/Example").mkdir(parents=True)
        (root / "docs/zh-CN").mkdir(parents=True)
        (root / "catalog").mkdir(parents=True)
        _git(upstream, env, "init", "-q", "-b", "main")
        (upstream / "lakefile.toml").write_text('name = "chemlib"\nversion = "0.1.0"\n')
        (upstream / "formalization.yaml").write_text("schema_version: 1\nentries: []\n")
        (upstream / "Chemlib").mkdir()
        (upstream / "Chemlib/Core.lean").write_text("-- core\n")
        _git(upstream, env, "add", ".")
        _git(upstream, env, "commit", "-q", "-m", "upstream")
        _git(upstream, env, "tag", "-a", "v0.1.0", "-m", "v0.1.0")
        up_commit = _git(upstream, env, "rev-parse", "HEAD")
        _git(root, env, "init", "-q", "-b", "main")
        probe = "import Init\ntheorem exampleProof : True := True.intro\n"
        (root / "FormalChem/Example/Probe.lean").write_text(probe)
        _git(root, env, "add", "FormalChem/Example/Probe.lean")
        _git(root, env, "commit", "-q", "-m", "pre-audit")
        pre = _git(root, env, "rev-parse", "HEAD")
        (root / "lean-toolchain").write_text("leanprover/lean4:v4.36.0\n")
        (root / "lakefile.toml").write_text(
            'name = "formalchem"\nversion = "0.1.0"\n[[require]]\nname = "chemlib"\n'
            f'git = "{audit.URL}"\nrev = "v0.1.0"\n')
        manifest = json.dumps({
            "version": "1.3.0", "packagesDir": ".lake/packages", "lakeDir": ".lake",
            "packages": [{"url": audit.URL, "type": "git", "subDir": None, "scope": "",
                          "rev": up_commit, "name": "chemlib", "manifestFile": audit.MANIFEST,
                          "inputRev": "v0.1.0", "inherited": False,
                          "configFile": "lakefile.toml"}]})
        (root / audit.MANIFEST).write_text(manifest)
        helper = "FormalChem/Example/Helper.lean"
        (root / helper).write_text("import Init\n")
        entry = {"support_paths": [helper], "id": "example", "title": "Example", "domain": "Foundations",
                 "kind": "core_library", "path": "FormalChem/Example/Probe.lean",
                 "status": "proved", "axioms": "standard_only",
                 "verified_declarations": [{"module": "FormalChem.Example.Probe",
                                            "declarations": ["exampleProof"]}]}
        (root / "formalization.yaml").write_text(yaml.safe_dump(
            {"schema_version": 1, "upstream_rev": "v0.1.0", "entries": [entry]}, sort_keys=False))
        (root / "docs/zh-CN/SEMANTIC_AUDIT.md").write_text(
            "# 语义审计登记簿\n\n见 [英文版](../SEMANTIC_AUDIT.md)。\n")
        watched = [helper, "FormalChem/Example/Probe.lean", audit.MANIFEST, "lean-toolchain"]
        auditors = {"claude_opus_5_5": "verified_faithful",
                    "deepseek_v4_1_flash": "verified_faithful"}
        carried = {"record_id": "SA-example-v1", "audit_kind": "catalog_entry",
                   "entry_id": "example", "module": "FormalChem/Example/Probe.lean",
                   "watched_files": watched, "audited_commit": pre,
                   "scope": "full_registered_decls", "derived_status": "current",
                   "supersedes": None, "auditors": auditors, "verdict": "verified_faithful",
                   "caveats": [], "audited_declarations_count": 1,
                   "audited_declarations": ["exampleProof"]}

        def block(row):
            return "```yaml\n" + yaml.safe_dump(row, sort_keys=False).rstrip("\n") + "\n```\n"

        archived = block(carried).encode()
        (root / audit.REGISTRY).write_text(block(carried))
        (root / METADATA).write_text(yaml.safe_dump(
            {"schema_version": 1, "entries": {"example": {"record_id": "SA-example-v1"}}},
            sort_keys=False))
        _git(root, env, "add", "FormalChem", "lean-toolchain", "lakefile.toml", audit.MANIFEST,
             "formalization.yaml", "docs", "catalog")
        _git(root, env, "commit", "-q", "-m", "compaction baseline")
        baseline = _git(root, env, "rev-parse", "HEAD")
        baseline_block = {
            "record_id": "SA-BASELINE-COMPACT-v1", "audit_kind": "baseline",
            "baseline_commit": baseline,
            "archived_ledger_sha256": hashlib.sha256(archived).hexdigest(),
            "carried_records_count": 1}
        (root / "FormalChem/Example/Probe.lean").write_text(
            "import Init\ntheorem exampleProof : True := by trivial\n")
        _git(root, env, "add", "FormalChem/Example/Probe.lean")
        _git(root, env, "commit", "-q", "-m", "watched-file change")
        audited = _git(root, env, "rev-parse", "HEAD")

        def post_record(version, supersedes, commit):
            return {
                "record_id": f"SA-example-v{version}", "audit_kind": "catalog_entry",
                "entry_id": "example", "module": "FormalChem/Example/Probe.lean",
                "watched_files": watched, "audited_commit": commit,
                "scope": "synthetic re-audit", "derived_status": "current",
                "supersedes": supersedes, "auditors": auditors,
                "verdict": "verified_faithful", "caveats": [],
                "provenance": {"independent_of_author": True, "review_commit": commit,
                               "generating_model_family": "kimi"},
                "audited_declarations_count": 1, "audited_declarations": ["exampleProof"]}

        v2 = post_record(2, "SA-example-v1", audited)
        (root / audit.REGISTRY).write_text(
            block(baseline_block) + block(dict(carried, baseline_commit=baseline)) + block(v2))
        (root / METADATA).write_text(yaml.safe_dump(
            {"schema_version": 1, "entries": {"example": {"record_id": "SA-example-v2"}}},
            sort_keys=False))
        _git(root, env, "add", audit.REGISTRY, METADATA)
        _git(root, env, "commit", "-q", "-m", "post-baseline re-audit")
        entries = audit.inventory((root / "formalization.yaml").read_bytes())
        with patch.object(audit, "COMPACT_BASELINE", baseline), \
                patch.object(audit, "ARCHIVED_LEDGER_SHA256",
                             hashlib.sha256(archived).hexdigest()):
            rows = audit.check_audit(root, entries, kernel=False, offline=True)
            if rows["example"]["record_id"] != "SA-example-v2":
                raise ValueError("committed post-baseline re-audit was not adopted")
            (root / helper).write_text("import Init\n-- changed after audit\n")
            with rejected(f"stale watched file: {helper}", audit.Stale):
                audit.check_audit(root, entries, kernel=False, offline=True)
            (root / helper).write_text("import Init\n")
        print("PASS committed watched-file change re-audited without a migration block", flush=True)
        # Negative: a superseded post-migration record followed by an older pre-migration commit.
        v3 = post_record(3, "SA-example-v2", baseline)
        (root / audit.REGISTRY).write_text(
            block(baseline_block) + block(dict(carried, baseline_commit=baseline))
            + block(v2) + block(v3))
        (root / METADATA).write_text(yaml.safe_dump(
            {"schema_version": 1, "entries": {"example": {"record_id": "SA-example-v3"}}},
            sort_keys=False))
        _git(root, env, "add", audit.REGISTRY, METADATA)
        _git(root, env, "commit", "-q", "-m", "non-monotonic re-audit")
        with patch.object(audit, "COMPACT_BASELINE", baseline), \
                patch.object(audit, "ARCHIVED_LEDGER_SHA256",
                             hashlib.sha256(archived).hexdigest()):
            with rejected("non-monotonic audit ancestry: example"):
                audit.check_audit(root, entries, kernel=False, offline=True)


def check_deps_migrations():
    root, upstream = Path("/fake/root"), Path("/fake/root/.lake/packages/chemlib")
    source, migration, head = "1" * 40, "2" * 40, "3" * 40
    from_commit, to_commit, audited = "a" * 40, "b" * 40, "4" * 40

    def manifest(rev, tag):
        return json.dumps({"packagesDir": ".lake/packages", "packages": [{
            "url": audit.URL, "type": "git", "subDir": None, "scope": "", "rev": rev,
            "name": "chemlib", "manifestFile": audit.MANIFEST, "inputRev": tag,
            "inherited": False, "configFile": "lakefile.toml"}]}).encode()

    def lakefile(tag):
        return f'name = "formalchem"\nversion = "0.5.0"\n[[require]]\nname = "chemlib"\nrev = "{tag}"\n'.encode()

    def formalization(tag):
        return f"schema_version: 1\nupstream_rev: {tag}\nentries: []\n".encode()

    def fingerprints(digest):
        return json.dumps({"schema_version": 1, "format": "lean_expr_ast_v1",
                           "fingerprints": {"exampleProof": digest}}).encode()

    probe_before, probe_after = b"theorem exampleProof : True := True.intro\n", b"theorem exampleProof : True := by trivial\n"
    core_before, core_after = b"-- core before\n", b"-- core after\n"
    toolchain = b"leanprover/lean4:v4.36.0\n"
    upstream_audit, upstream_catalog = b"# upstream audit\n", b"schema_version: 1\nentries: []\n"
    trees = {
        (root, source, "lean-toolchain"): toolchain,
        (root, migration, "lean-toolchain"): toolchain,
        (root, source, audit.MANIFEST): manifest(from_commit, "v0.19.0"),
        (root, migration, audit.MANIFEST): manifest(to_commit, "v0.20.0"),
        (root, source, "lakefile.toml"): lakefile("v0.19.0"),
        (root, migration, "lakefile.toml"): lakefile("v0.20.0"),
        (root, source, "formalization.yaml"): formalization("v0.19.0"),
        (root, migration, "formalization.yaml"): formalization("v0.20.0"),
        (root, source, "scripts/statement_fingerprints.json"): fingerprints("f" * 64),
        (root, migration, "scripts/statement_fingerprints.json"): fingerprints("e" * 64),
        (root, source, "FormalChem/Example/Probe.lean"): probe_before,
        (root, migration, "FormalChem/Example/Probe.lean"): probe_after,
        (upstream, from_commit, "Chemlib/Core.lean"): core_before,
        (upstream, to_commit, "Chemlib/Core.lean"): core_after,
        (upstream, from_commit, audit.REGISTRY): upstream_audit,
        (upstream, to_commit, audit.REGISTRY): b"# upstream audit after\n",
        (upstream, from_commit, "formalization.yaml"): upstream_catalog,
        (upstream, to_commit, "formalization.yaml"): b"schema_version: 1\nentries: []\n# after\n",
    }
    rows = {"example": {"record_id": "SA-example-v2", "audited_commit": audited, "watched_files": [
        "FormalChem/Example/Probe.lean", "Chemlib/Core.lean", "lake-manifest.json", "lean-toolchain"]}}
    watches = {"example": set(rows["example"]["watched_files"])}
    row_index = {"example": 2}

    def sha(data):
        return hashlib.sha256(data).hexdigest()

    def make_row(**overrides):
        row = {
            "record_id": "SA-MIGRATION-DEPS-v1", "audit_kind": "migration",
            "migration_type": "deps", "source_commit": source, "migration_commit": migration,
            "upstream_repo": "FormalChem/chemlib", "upstream_from_rev": "v0.19.0",
            "upstream_from_commit": from_commit, "upstream_to_rev": "v0.20.0",
            "upstream_to_commit": to_commit, "toolchain_before": toolchain.decode().strip(),
            "toolchain_after": toolchain.decode().strip(),
            "toolchain_before_sha256": sha(toolchain), "toolchain_after_sha256": sha(toolchain),
            "manifest_before_sha256": sha(trees[(root, source, audit.MANIFEST)]),
            "manifest_after_sha256": sha(trees[(root, migration, audit.MANIFEST)]),
            "catalog_pin_before": "v0.19.0", "catalog_pin_after": "v0.20.0",
            "formalization_before_sha256": sha(trees[(root, source, "formalization.yaml")]),
            "formalization_after_sha256": sha(trees[(root, migration, "formalization.yaml")]),
            "statement_fingerprints_before_sha256": sha(trees[(root, source, "scripts/statement_fingerprints.json")]),
            "statement_fingerprints_after_sha256": sha(trees[(root, migration, "scripts/statement_fingerprints.json")]),
            "changed_fingerprint_declarations": ["exampleProof"],
            "changed_local_files": {"FormalChem/Example/Probe.lean": {
                "before_sha256": sha(probe_before), "after_sha256": sha(probe_after)}},
            "changed_watched_upstream_files": {"Chemlib/Core.lean": {
                "before_sha256": sha(core_before), "after_sha256": sha(core_after)}},
            "upstream_audit_sha256": sha(trees[(upstream, to_commit, audit.REGISTRY)]),
            "upstream_catalog_sha256": sha(trees[(upstream, to_commit, "formalization.yaml")]),
        }
        row.update(overrides)
        return row

    def replay(block, *, index_map=None, rows_override=None, trees_override=None,
               changed_override=None, ancestor_false=(), expect=None):
        table = dict(trees)
        table.update(trees_override or {})
        diffs = {
            (root, source, migration): {"FormalChem/Example/Probe.lean",
                                        "docs/SEMANTIC_AUDIT.md", "lean-toolchain"},
            (upstream, from_commit, to_commit): {"Chemlib/Core.lean"},
        }
        if changed_override is not None:
            diffs.update(changed_override)

        def fake_git(repo, *args):
            if args[:1] == ("rev-parse",):
                return f"{migration}\n{source}\n".encode()
            raise AssertionError(args)

        def fake_blob(repo, rev, path, missing_ok=False):
            if (repo, rev, path) in table:
                return table[(repo, rev, path)]
            if missing_ok:
                return None
            raise ValueError(f"missing audit blob: {rev}:{path}")

        def fake_changed(repo, start, end):
            return set(diffs.get((repo, start, end), set()))

        def fake_ancestor(repo, older, newer):
            return (older, newer) not in ancestor_false

        with patch.object(audit, "git", fake_git), patch.object(audit, "blob", fake_blob), \
                patch.object(audit, "changed", fake_changed), \
                patch.object(audit, "is_ancestor", fake_ancestor):
            args = (root, upstream, head, watches, rows_override or rows,
                    row_index if index_map is None else index_map,
                    [{"index": 1, "row": block}])
            if expect is not None:
                with rejected(expect):
                    audit.validate_deps_migrations(*args)
                return
            return audit.validate_deps_migrations(*args)

    valid = make_row()
    ordered = replay(valid)
    if len(ordered) != 1 or ordered[0]["migration_commit"] != migration:
        raise ValueError("dependency migration replay failed")
    print("PASS SA-MIGRATION-DEPS-v1 replay", flush=True)
    bad_manifest = manifest("c" * 40, "v0.20.0")
    cases = [
        ({k: v for k, v in valid.items() if k != "upstream_catalog_sha256"},
         {}, {}, (), "invalid SA-MIGRATION-DEPS-v1 fields"),
        (make_row(record_id="SA-MIGRATION-DEPS-v2"), {}, {}, (),
         "invalid dependency migration at block 2"),
        (valid, {}, {}, ((audit.COMPACT_BASELINE, source),), "out-of-order dependency migration"),
        (valid, {}, {}, ((migration, head),), "dependency migration outside HEAD history"),
        (valid, {}, {}, ((from_commit, to_commit),), "invalid upstream migration range"),
        (make_row(manifest_after_sha256=sha(bad_manifest)),
         {(root, migration, audit.MANIFEST): bad_manifest}, {}, (), "invalid manifest pin: after"),
        (make_row(changed_local_files={}), {}, {}, (), "incomplete changed_local_files"),
        (make_row(changed_local_files={"FormalChem/Example/Probe.lean": {
            "before_sha256": "0" * 64, "after_sha256": sha(probe_after)}}),
         {}, {}, (), "invalid changed_local_files hashes: FormalChem/Example/Probe.lean"),
        (make_row(changed_fingerprint_declarations=[]), {}, {}, (),
         "invalid changed_fingerprint_declarations"),
        (make_row(changed_watched_upstream_files={}), {}, {}, (),
         "changed_watched_upstream_files set mismatch"),
        (make_row(changed_watched_upstream_files={"Chemlib/Core.lean": {
            "before_sha256": sha(core_before), "after_sha256": "0" * 64}}),
         {}, {}, (), "unbound changed upstream file: Chemlib/Core.lean"),
        (make_row(upstream_audit_sha256="0" * 64), {}, {}, (), "unbound upstream_audit_sha256"),
        (make_row(upstream_catalog_sha256="0" * 64), {}, {}, (), "unbound upstream_catalog_sha256"),
        (make_row(catalog_pin_before="v0.19.1"), {}, {}, (), "invalid catalog pin: before"),
        (make_row(toolchain_before_sha256="0" * 64), {}, {}, (), "invalid toolchain_before_sha256"),
    ]
    for row, trees_override, changed_override, ancestor_false, message in cases:
        replay(row, trees_override=trees_override, changed_override=changed_override,
               ancestor_false=ancestor_false, expect=message)
    replay(valid, index_map={"example": 1}, expect="missing post-migration audit: example")
    replay(valid, rows_override={"example": {
        "record_id": "SA-example-v1", "audited_commit": "0" * 40,
        "watched_files": rows["example"]["watched_files"]}},
        index_map={"example": 0}, expect="missing post-migration audit: example")
    # Cursor-to-source watched-file equality and post-migration worktree drift.
    migration_step = {"index": 1, "source_commit": source, "migration_commit": migration,
                      "upstream_from_commit": from_commit, "upstream_to_commit": to_commit,
                      "changed_local_files": set(), "changed_watched_upstream_files": set()}
    with patch.object(audit, "is_ancestor", return_value=True), \
            patch.object(audit, "changed", lambda repo, start, end: set()), \
            patch.object(audit, "tree_blobs", return_value={"FormalChem/Example/Probe.lean": "x"}), \
            patch.object(audit, "worktree_matches", return_value=True):
        audit.check_record_watches(root, upstream, head, "c" * 40, {"FormalChem/Example/Probe.lean"},
                                   audit.COMPACT_BASELINE, from_commit, [migration_step])
    with patch.object(audit, "is_ancestor", return_value=True), \
            patch.object(audit, "changed", lambda repo, start, end:
                         {"FormalChem/Example/Probe.lean"} if (start, end) == (audit.COMPACT_BASELINE, source)
                         else set()), \
            patch.object(audit, "tree_blobs", return_value={"FormalChem/Example/Probe.lean": "x"}), \
            patch.object(audit, "worktree_matches", return_value=True):
        with rejected("stale watched file: FormalChem/Example/Probe.lean", audit.Stale):
            audit.check_record_watches(root, upstream, head, "c" * 40,
                                       {"FormalChem/Example/Probe.lean"},
                                       audit.COMPACT_BASELINE, from_commit, [migration_step])
    with patch.object(audit, "is_ancestor", return_value=True), \
            patch.object(audit, "changed", lambda repo, start, end: set()), \
            patch.object(audit, "tree_blobs", return_value={"FormalChem/Example/Probe.lean": "x"}), \
            patch.object(audit, "worktree_matches", return_value=False):
        with rejected("stale watched file: FormalChem/Example/Probe.lean", audit.Stale):
            audit.check_record_watches(root, upstream, head, "c" * 40,
                                       {"FormalChem/Example/Probe.lean"},
                                       audit.COMPACT_BASELINE, from_commit, [migration_step])


    # Promoted declaration removal in SA-MIGRATION-DEPS-v1 must match promoted_by_commit exactly.
    fp_before = json.dumps({"schema_version": 1, "format": "lean_expr_ast_v1",
                            "fingerprints": {"exampleProof": "f" * 64,
                                             "FormalChem.Example.Old.thm": "a" * 64}}).encode()
    fp_after = json.dumps({"schema_version": 1, "format": "lean_expr_ast_v1",
                           "fingerprints": {"exampleProof": "e" * 64}}).encode()
    promo_trees = {
        (root, source, "scripts/statement_fingerprints.json"): fp_before,
        (root, migration, "scripts/statement_fingerprints.json"): fp_after,
    }
    promo_row = make_row(
        statement_fingerprints_before_sha256=sha(fp_before),
        statement_fingerprints_after_sha256=sha(fp_after),
    )
    replay(promo_row, trees_override=promo_trees,
           expect="added or removed statement fingerprints")
    with patch.object(audit, "git", lambda r, *a: f"{migration}\n{source}\n".encode()), \
            patch.object(audit, "blob", lambda r, rev, p, missing_ok=False:
                         {**trees, **promo_trees}[(r, rev, p)]), \
            patch.object(audit, "changed", lambda r, s, e:
                         {"FormalChem/Example/Probe.lean"} if r == root else {"Chemlib/Core.lean"}), \
            patch.object(audit, "is_ancestor", lambda r, o, n: True):
        audit.validate_deps_migrations(
            root, upstream, head, watches, rows, row_index,
            [{"index": 1, "row": promo_row}],
            promoted_by_commit={migration: {"FormalChem.Example.Old.thm"}})
    print("PASS SA-MIGRATION-DEPS-v1 promoted fingerprint removal", flush=True)


def check_promoted_entries(env):
    with tempfile.TemporaryDirectory() as directory:
        root = Path(directory).resolve()
        upstream = root / ".lake/packages/chemlib"
        upstream.mkdir(parents=True)
        _git(upstream, env, "init", "-q")
        (upstream / "lakefile.toml").write_text('name = "chemlib"\nversion = "0.21.0"\n')
        (upstream / "Chemlib/Example").mkdir(parents=True)
        (upstream / "Chemlib/Example/Promoted.lean").write_text("import Init\n")
        (upstream / "formalization.yaml").write_text(yaml.safe_dump({
            "schema_version": 1,
            "entries": [{
                "id": "promoted-id",
                "path": "Chemlib/Example/Promoted.lean",
                "status": "proved",
                "verified_declarations": [{
                    "module": "Chemlib.Example.Promoted",
                    "declarations": ["Chemlib.Example.Promoted.thm"],
                }],
            }],
        }, sort_keys=False))
        _git(upstream, env, "add", "lakefile.toml", "Chemlib", "formalization.yaml")
        _git(upstream, env, "commit", "-q", "-m", "upstream v0.21.0")
        _git(upstream, env, "tag", "-a", "v0.21.0", "-m", "v0.21.0")
        up_rev = _git(upstream, env, "rev-parse", "HEAD")

        _git(root, env, "init", "-q")
        (root / "FormalChem/Example").mkdir(parents=True)
        (root / "docs/zh-CN").mkdir(parents=True)
        (root / "catalog").mkdir()
        (root / "lean-toolchain").write_text("leanprover/lean4:v4.36.0\n")
        (root / "lakefile.toml").write_text(
            f'name = "formalchem"\n[[require]]\nname = "chemlib"\ngit = "{audit.URL}"\nrev = "v0.21.0"\n')
        (root / audit.MANIFEST).write_text(json.dumps({
            "packagesDir": ".lake/packages",
            "packages": [{
                "url": audit.URL, "type": "git", "subDir": None, "scope": "",
                "rev": up_rev, "name": "chemlib", "manifestFile": audit.MANIFEST,
                "inputRev": "v0.21.0", "inherited": False, "configFile": "lakefile.toml",
            }],
        }))
        (root / "FormalChem/Example").mkdir(parents=True, exist_ok=True)
        (root / "FormalChem/Example/Promoted.lean").write_text("import Init\n")
        _git(root, env, "add", "FormalChem", "lean-toolchain", "lakefile.toml", audit.MANIFEST)
        _git(root, env, "commit", "-q", "-m", "pre-baseline")
        pre = _git(root, env, "rev-parse", "HEAD")

        entry = {
            "id": "promoted-id", "path": "FormalChem/Example/Promoted.lean", "status": "proved",
            "verified_declarations": [{
                "module": "FormalChem.Example.Promoted",
                "declarations": ["FormalChem.Example.Promoted.thm"],
            }],
        }
        (root / "formalization.yaml").write_text(yaml.safe_dump(
            {"schema_version": 1, "upstream_rev": "v0.21.0", "entries": [entry]}, sort_keys=False))
        (root / "docs/zh-CN/SEMANTIC_AUDIT.md").write_text(
            "# 语义审计登记簿\n\n见 [英文版](../SEMANTIC_AUDIT.md)。\n")
        watched = ["FormalChem/Example/Promoted.lean", audit.MANIFEST, "lean-toolchain"]
        carried = {
            "record_id": "SA-promoted-id-v1", "audit_kind": "catalog_entry",
            "entry_id": "promoted-id", "module": "FormalChem/Example/Promoted.lean",
            "watched_files": watched, "audited_commit": pre,
            "scope": "full_registered_decls", "derived_status": "current",
            "supersedes": None,
            "auditors": {"claude_opus_5_5": "verified_faithful",
                         "deepseek_v4_1_flash": "verified_faithful"},
            "verdict": "verified_faithful", "caveats": [],
            "audited_declarations_count": 1,
            "audited_declarations": ["FormalChem.Example.Promoted.thm"],
        }

        def block(row):
            return "```yaml\n" + yaml.safe_dump(row, sort_keys=False).rstrip("\n") + "\n```\n"

        archived = block(carried).encode()
        (root / audit.REGISTRY).write_text(block(carried))
        (root / METADATA).write_text(yaml.safe_dump(
            {"schema_version": 1, "entries": {"promoted-id": {"record_id": "SA-promoted-id-v1"}}},
            sort_keys=False))
        _git(root, env, "add", "formalization.yaml", "docs", "catalog")
        _git(root, env, "commit", "-q", "-m", "compaction baseline")
        baseline = _git(root, env, "rev-parse", "HEAD")
        baseline_block = {
            "record_id": "SA-BASELINE-COMPACT-v1", "audit_kind": "baseline",
            "baseline_commit": baseline,
            "archived_ledger_sha256": hashlib.sha256(archived).hexdigest(),
            "carried_records_count": 1,
        }
        _git(root, env, "rm", "-q", "FormalChem/Example/Promoted.lean")
        (root / "formalization.yaml").write_text(yaml.safe_dump(
            {"schema_version": 1, "upstream_rev": "v0.21.0", "entries": []}, sort_keys=False))
        (root / METADATA).write_text(yaml.safe_dump({"schema_version": 1, "entries": {}}, sort_keys=False))
        _git(root, env, "add", "formalization.yaml", METADATA)
        _git(root, env, "commit", "-q", "-m", "promote to chemlib")
        promo_rev = _git(root, env, "rev-parse", "HEAD")

        def make_promo(**overrides):
            row = {
                "record_id": "SA-promoted-id-v2", "audit_kind": "promoted_entry",
                "entry_id": "promoted-id", "promoted_to_upstream": "promoted-id",
                "module": "FormalChem/Example/Promoted.lean", "watched_files": [],
                "audited_commit": promo_rev, "scope": "promoted to chemlib v0.21.0",
                "derived_status": "current", "supersedes": "SA-promoted-id-v1",
                "auditors": {"claude_opus_5_6": "promoted", "deepseek_v4_1_flash": "promoted"},
                "verdict": "promoted", "caveats": [],
                "provenance": {"independent_of_author": True, "review_commit": promo_rev,
                               "generating_model_family": "openai"},
                "audited_declarations_count": 0, "audited_declarations": [],
            }
            row.update(overrides)
            return row

        def run_check(promo_row, *, expect_err=None):
            text = (block(baseline_block) + block(dict(carried, baseline_commit=baseline))
                    + block(promo_row))
            (root / audit.REGISTRY).write_text(text)
            entries = audit.inventory((root / "formalization.yaml").read_bytes())
            audit.tree_blobs.cache_clear()
            audit.blob.cache_clear()
            with patch.object(audit, "COMPACT_BASELINE", baseline), \
                    patch.object(audit, "ARCHIVED_LEDGER_SHA256",
                                 hashlib.sha256(archived).hexdigest()):
                if expect_err is not None:
                    with rejected(expect_err):
                        audit.check_audit(root, entries, kernel=False, offline=True)
                else:
                    audit.check_audit(root, entries, kernel=False, offline=True)

        run_check(make_promo())
        print("PASS promoted_entry lifecycle verification", flush=True)
        run_check(make_promo(module="FormalChem/Example/Fake.lean"),
                  expect_err="promoted module mismatch: promoted-id")
        run_check(make_promo(promoted_to_upstream="missing-id"),
                  expect_err="missing upstream promoted entry: promoted-id -> missing-id")
        run_check(make_promo(auditors={"claude_opus_5_6": "promoted",
                                       "deepseek_v4_1_flash": "verified_faithful"}),
                  expect_err="invalid joint verdict: promoted-id")
        run_check(make_promo(watched_files=["FormalChem/Example/Promoted.lean"]),
                  expect_err="invalid watch set: promoted-id")
        run_check(make_promo(audited_declarations=["x"], audited_declarations_count=1),
                  expect_err="invalid promoted declarations: promoted-id")
        run_check(make_promo(caveats=["Substantive leftover caveat on promoted module."]),
                  expect_err="invalid promoted verdict or caveats: SA-promoted-id-v2")
        run_check(make_promo(audited_commit=baseline,
                             provenance={"independent_of_author": True, "review_commit": baseline,
                                         "generating_model_family": "openai"}),
                  expect_err="promoted module still exists: promoted-id")
        (root / "FormalChem/Example").mkdir(parents=True, exist_ok=True)
        (root / "FormalChem/Example/Promoted.lean").write_text("import Init\n")
        try:
            run_check(make_promo(), expect_err="promoted module still exists: promoted-id")
        finally:
            (root / "FormalChem/Example/Promoted.lean").unlink()
        print("PASS promoted_entry fault injections", flush=True)


@contextmanager
def audited_fixture(env):
    """Use the audited v0.26.0 corpus for strict ledger faults during local pre-audit."""
    with tempfile.TemporaryDirectory() as directory:
        snapshot = Path(directory).resolve()
        _git(ROOT, env, "clone", "-q", "--shared", "--no-checkout", str(ROOT), str(snapshot))
        _git(snapshot, env, "checkout", "-q", "--detach", "cd7a36e68123b576ab6ba2300bacf98592e9af3c")
        upstream = Path(".lake/packages/chemlib")
        (snapshot / upstream).parent.mkdir(parents=True)
        # Historical audits must use the dependency pinned in the snapshot.
        pin = audit.upstream_rev((snapshot / "lake-manifest.json").read_bytes())
        upstream_url = _git(ROOT / upstream, env, "remote", "get-url", "origin")
        _git(snapshot, env, "clone", "-q", "--no-checkout",
             upstream_url, str(snapshot / upstream))
        checkout = subprocess.run(
            ["git", "-C", str(snapshot / upstream), "-c", "user.name=ci",
             "-c", "user.email=ci@example.invalid", "checkout", "-q", "--detach", pin],
            env=env, stdout=subprocess.DEVNULL, stderr=subprocess.PIPE)
        if checkout.returncode != 0:
            url = _git(ROOT / upstream, env, "remote", "get-url", "origin")
            shutil.rmtree(snapshot / upstream)
            _git(snapshot, env, "clone", "-q", "--no-checkout", url, str(snapshot / upstream))
            _git(snapshot / upstream, env, "checkout", "-q", "--detach", pin)
        # Exercise today's validators against the fixture, including the export subprocess.
        for name in ("audit.py", "check_repo.py", "docs_build.py", "export_corpus.py"):
            shutil.copyfile(ROOT / "scripts" / name, snapshot / "scripts" / name)
        catalog = snapshot / "formalization.yaml"
        if catalog.is_file():
            data = yaml.safe_load(catalog.read_text(encoding="utf-8"))
            data["domains"] = [domain for domain in data.get("domains", []) if domain != "Megatheorems"]
            for entry in data.get("entries", []):
                path = entry.get("path", "")
                if path.startswith("FormalChem/") and path.endswith(".lean"):
                    entry["canonical_id"] = check_repo.canonical_id_from_path(path)
            catalog.write_text(yaml.safe_dump(data, sort_keys=False), encoding="utf-8")
        policy = snapshot / "formalchem.toml"
        if policy.is_file():
            text = policy.read_text(encoding="utf-8")
            text = text.replace("require_five_point_model_assumptions_for_core = true",
                                "require_five_point_model_assumptions_for_core = false")
            text = text.replace("require_five_point_physical_scope_for_core = true",
                                "require_five_point_physical_scope_for_core = false")
            policy.write_text(text, encoding="utf-8")
        with patch.object(sys.modules[__name__], "ROOT", snapshot):
            yield


def check_export(env):
    command = [sys.executable, "-B", "scripts/export_corpus.py"]
    expect(ROOT, env, [*command, "--out", "scripts"], "reject in-repository corpus",
           "[corpus] --out must be outside the repository", reject=True)
    result = subprocess.run([*command, "--check-only"], cwd=ROOT, env=env, text=True,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    match = re.search(r"Corpus: \d+ entries / \d+ declarations / v2=\d+", result.stdout)
    if result.returncode != 0 or match is None:
        raise ValueError(f"offline corpus: exit {result.returncode}\n{result.stdout}")
    print(f"PASS offline corpus (exit 0): {match[0]}", flush=True)


def canonical_id_checks():
    """Canonical IDs must be present, path-derived, unique and separate from IDs."""
    entries = {
        "ENTRY-0": {
            "id": "ENTRY-0", "status": "proved",
            "path": "FormalChem/Foundations/Module0.lean",
            "canonical_id": "Foundations.Module0",
        },
        "Foundations.Module1": {
            "id": "Foundations.Module1", "status": "proved",
            "path": "FormalChem/Foundations/Module1.lean",
            "canonical_id": "Foundations.Module1",
        },
    }
    cases = (
        (lambda rows: rows["ENTRY-0"].pop("canonical_id"),
         "invalid canonical_id: ENTRY-0"),
        (lambda rows: rows["Foundations.Module1"].update(
            path="FormalChem/Foundations/Module0.lean",
            canonical_id=rows["ENTRY-0"]["canonical_id"]),
         "duplicate or colliding canonical_id: Foundations.Module0"),
        (lambda rows: rows["ENTRY-0"].update(canonical_id="Foundations.Wrong"),
         "invalid canonical_id: ENTRY-0"),
        (lambda rows: rows["Foundations.Module1"].update(canonical_id="Foundations.Module1"),
         "duplicate or colliding canonical_id: Foundations.Module1"),
    )
    for mutator, message in cases:
        fixture = {key: dict(value) for key, value in entries.items()}
        mutator(fixture)
        with rejected(message):
            check_repo.check_canonical_ids(fixture)
    print("PASS canonical_id negative checks", flush=True)


def readme_registry_parity_checks():
    """README count parity must fail closed when a front-page number drifts."""
    with tempfile.TemporaryDirectory() as folder:
        root = Path(folder)
        (root / "FormalChem").mkdir()
        (root / "FormalChem/Probe.lean").write_text("module\n", encoding="utf-8")
        premise = root / ".lake/packages/chemlib/Chemlib/Foundations/Premises.lean"
        premise.parent.mkdir(parents=True)
        premise.write_text("", encoding="utf-8")
        (root / "README.md").write_text(
            "| Active catalog entries | **1** |\n"
            "| Registered theorems | **1** |\n"
            "| Witnessed premise structures | **0** |\n"
            "all **1 / 1** library modules\n", encoding="utf-8")
        (root / "README.zh-CN.md").write_text(
            "| 活跃目录条目 | **1** |\n"
            "| 登记定理 | **1** |\n"
            "| 有见证的前提结构体 | **0 / 0** |\n"
            "全部 **1 / 1** 个库模块\n", encoding="utf-8")
        entries = {
            "ENTRY-0": {
                "id": "ENTRY-0", "status": "proved",
                "path": "FormalChem/Probe.lean",
                "verified_declarations": [{"declarations": ["FormalChem.Probe.ok"]}],
            }
        }
        with patch.object(check_repo, "ROOT", root), patch.object(docs_build, "ROOT", root):
            check_repo.check_readme_registry_parity(entries)
            (root / "README.md").write_text(
                (root / "README.md").read_text(encoding="utf-8").replace("**1**", "**2**", 1),
                encoding="utf-8")
            with rejected("front-page active entries mismatch in README.md: [2] != 1"):
                check_repo.check_readme_registry_parity(entries)
    print("PASS README/registry parity negative check", flush=True)


def check_large_type(env):
    module = "FormalChem.ComputationalChemistry.TensorNetworkDMRG"
    source = f"import {module}\n" + EXPR_AST + r"""
set_option maxHeartbeats 0 in
run_cmd do
  let name := `FormalChem.ComputationalChemistry.TensorNetworkDMRG.canonical_forms_equivalent
  let some info := (← getEnv).find? name | throwError "missing large theorem"
  for premise in [`True, `False] do
    let ty := mkForall `h .default (mkConst premise) info.type
    IO.println (premise.toString ++ "\t" ++ (← typeAst info.levelParams ty))
"""
    result = subprocess.run(["lake", "env", "lean", "--stdin"], input=source.encode(), env=env,
                            cwd=ROOT, stdout=subprocess.PIPE, check=True)
    requests = [("standard_only", module, p) for p in ("True", "False")]
    hashes = read_fingerprints(io.BytesIO(result.stdout), requests)
    if hashes["True"] == hashes["False"]:
        raise ValueError("large theorem type collision")
    print(f"PASS canonical_forms_equivalent True={hashes['True']} False={hashes['False']}", flush=True)


def check_kernel(root, env):
    (root / "lakefile.toml").write_text(
        'name = "ci_probe"\nallowNonModules = true\n[[lean_lib]]\nname = "FormalChem"\n')
    lib = root / ".lake/build/lib/lean"

    def compile_module(path, source):
        target = lib / path.with_suffix(".olean")
        target.parent.mkdir(parents=True, exist_ok=True)
        (root / path).write_text(source)
        subprocess.run(["lake", "env", "lean", "-o", target, path], cwd=root, env=env, check=True)

    def export_index():
        compile_module(Path("FormalChem.lean"), (root / "FormalChem.lean").read_text())
        subprocess.run([sys.executable, "-B", "scripts/kernel.py", "--type-index"],
                       cwd=root, env=env, check=True)

    audit = ["bash", "scripts/verify_axioms.sh", "--no-build", "--profile", "standard_only", MODULE]
    setup = "import sys; sys.path.insert(0, 'scripts'); import check_repo as c; "
    batch = [sys.executable, "-B", "-c", setup + "c.verify_kernel(c.validate_entries()[0])"]
    clean = "theorem FormalChem.Example.exampleProof : True := True.intro\n"
    public = "module\n/-! Kernel fixture. -/\npublic section\n" + clean
    compile_module(PROOF, public)
    export_index()
    local = {k: v for k, v in env.items() if k not in ("CI", "GITHUB_ACTIONS")}
    expect(root, local, [*CHECK[:-1], "--update-fingerprints"], "generate miniature lock",
           f"Updated {FINGERPRINT_LOCK} (1 fingerprints: +1 added, ~0 changed, -0 removed).", reject=False)
    expect(root, env, [*audit, "FormalChem.Example.exampleProof"], "kernel control",
           "[standard_only] FormalChem.Example.exampleProof #[]", reject=False)
    expect(root, env, batch, "batch control",
           "Kernel: 1 modules, 1 constants, 1 declarations, 0 witnesses", reject=False)
    index = root / check_repo.TYPE_INDEX
    data = json.loads(gzip.decompress(index.read_bytes()))
    data["declarations"][0]["kind"] = "def"
    stale = kernel.deterministic_gzip(json.dumps(data, sort_keys=True, separators=(",", ":")).encode())
    index.write_bytes(stale)
    expect(root, env, CHECK[:-1], "stale live index",
           "[audit] [type-index] stale catalog/type_index.json.gz, run python3 -B scripts/kernel.py --type-index",
           reject=True)
    if index.read_bytes() != stale:
        raise ValueError("check rewrote stale live index")
    compile_module(PROOF, public + "theorem FormalChem.Example.«quoted helper» : True := True.intro\n")
    export_index()
    expect(root, local, [*CHECK[:-1], "--stats"], "stats counts quoted unregistered theorem",
           "Public API: 1 registered, 1 unregistered explicit theorems, 0 generated/internal theorems",
           reject=False)
    compile_module(PROOF, clean)
    compile_module(PROOF, "theorem FormalChem.Example.exampleProof : True ∧ True := ⟨True.intro, True.intro⟩\n")
    expect(root, env, CHECK[:-1], "changed kernel type at same name",
           "[audit] [statement-fingerprint] mismatch: FormalChem.Example.exampleProof", reject=True)
    compile_module(Path("External.lean"), "axiom cheat : True\n")
    compile_module(PROOF, "import External\n" + clean + "theorem tainted : True := cheat\n")
    message = "tainted depends on unapproved axiom cheat from External"
    expect(root, env, [*audit, "tainted"], "kernel custom axiom", message, reject=True)
    expect(root, env, batch, "unregistered tainted theorem", message, reject=True)
    compile_module(PROOF, clean + "axiom unused : True\n")
    expect(root, env, batch, "local axiom", f"forbidden local axiom unused in {MODULE}", reject=True)
    compile_module(PROOF, clean + """structure ModelAssumptions where
  x : Nat
section
variable (h : False)
include h
theorem fake : Nonempty ModelAssumptions := h.elim
end
""")
    expect(root, env, batch, "hidden section hypothesis",
           "invalid witness type: fake for ModelAssumptions", reject=True)
    compile_module(PROOF, clean + "@[ext] structure HiddenAssumptions where\n  x : Nat\n")
    expect(root, env, batch, "attributed structure without witness",
           "ValueError: missing public witnesses: ['HiddenAssumptions']", reject=True)
    # Omit the target as if source extraction missed it. Lean must still see it.
    omitted = [sys.executable, "-B", "-c", setup + f"c.kernel_probe(['{MODULE}'], [], [], {{}})"]
    expect(root, env, omitted, "omitted kernel witness target",
           "missing public witness for HiddenAssumptions", reject=True)


def check_native_cache():
    base = "lib/lean/FormalChem/Example/Probe"
    for suffix in (".olean.server", ".olean.private", ".ir", ".ir.sig"):
        for ending in ("", ".hash"):
            if not fetch_cache.allowed(base + suffix + ending):
                raise ValueError(f"missing native cache artifact: {suffix}{ending}")
    for suffix in (".olean.other", ".ir.sig.extra", "/../Probe.ir"):
        if fetch_cache.allowed(base + suffix):
            raise ValueError(f"unsafe cache artifact: {suffix}")


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("--fast", action="store_true", help="run only the static checks")
    args = parser.parse_args()
    if Path(tempfile.gettempdir()).resolve().is_relative_to(ROOT):
        raise ValueError("set TMPDIR to a directory outside the checkout")
    with tempfile.TemporaryDirectory() as directory:
        root = Path(directory).resolve()
        # A caller running from a Git hook may have exported paths to its real index.
        env = {k: v for k, v in os.environ.items() if not k.startswith("GIT_")}
        env.update(TMPDIR=str(root), PYTHONDONTWRITEBYTECODE="1")
        env["PATH"] = str(Path.home() / ".elan/bin") + os.pathsep + env["PATH"]
        check_native_cache()
        canonical_id_checks()
        readme_registry_parity_checks()
        check_profiles()
        check_parsers()
        check_record_rules()
        check_author_sources()
        check_sharded_ledger()
        check_v14_ast_faults()
        with audited_fixture(env):
            check_baseline_tampering()
            check_post_baseline()
            check_export(env)
        check_post_baseline_commits(env)
        check_deps_migrations()
        check_transport_manifest()
        check_affected_entries()
        check_promoted_entries(env)
        prepare(root, env)
        check_static(root, env)
        check_archives(root, env)
        if not args.fast:
            subprocess.run([sys.executable, "-B", "scripts/export_corpus.py", "--check-only"],
                           cwd=ROOT, env=env, check=True)
            check_kernel(root, env)
            check_large_type(env)
        check_review(root, env)


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, subprocess.CalledProcessError) as error:
        sys.exit(f"[self-test] {error}")
