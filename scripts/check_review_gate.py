#!/usr/bin/env python3
"""Verify existing review comments. Never execute reviewed code or invoke a model."""

import argparse
import hashlib
import hmac
import json
import os
import re
import secrets
import subprocess

MARKER = "<!--formalchem-scoreboard-->"
META = "<!--formalchem-meta:v1 "
FIELDS = ("pr", "head_sha", "overall", "stages", "angles", "summary", "findings_sha256")
TRUSTED = {"OWNER", "MEMBER", "COLLABORATOR"}


def unique(pairs):
    obj = dict(pairs)
    if len(obj) != len(pairs):
        raise ValueError("duplicate JSON field")
    return obj


def signature(meta, key):
    canonical = json.dumps({k: meta[k] for k in FIELDS}, sort_keys=True,
                           separators=(",", ":"), ensure_ascii=False)
    return hmac.new(key.encode(), canonical.encode(), hashlib.sha256).hexdigest()


def digest(display):
    # Bind the entire visible section, including summaries and per-angle verdicts.
    return hashlib.sha256(display.encode()).hexdigest()


def encode(meta, display, key):
    meta = dict(meta, findings_sha256=digest(display))
    if key:
        meta["hmac_sha256"] = signature(meta, key)
    raw = json.dumps(meta).replace("<", "\\u003c").replace(">", "\\u003e")
    return f"{MARKER}\n\n{META}{raw}-->\n\n{display}"


def comments(repo, pr):
    pages = json.loads(subprocess.check_output([
        "gh", "api", "--paginate", "--slurp", f"repos/{repo}/issues/{pr}/comments?per_page=100"
    ]))
    return [comment for page in pages for comment in page]


def verify(comment, pr, head, key):
    if (comment.get("author_association") not in TRUSTED
            and (comment.get("user") or {}).get("login") != "github-actions[bot]"):
        return "UNTRUSTED_AUTHOR"
    body = comment["body"].replace("\r\n", "\n")
    prefix = MARKER + "\n\n" + META
    raw, sep, display = body[len(prefix):].partition("-->\n\n")
    if not body.startswith(prefix) or not sep or MARKER in display or META in display:
        return "INVALID_FORMAT"
    try:
        meta = json.loads(raw, object_pairs_hook=unique)
        if not isinstance(meta, dict) or type(meta.get("pr")) is not int or meta["pr"] != pr:
            return "INVALID_PR"
        if meta.get("head_sha") != head:
            return "STALE_HEAD"
        if not key:
            return "ADVISORY/UNSIGNED"
        if (set(meta) != set(FIELDS) | {"hmac_sha256"}
                or meta["findings_sha256"] != digest(display)
                or not isinstance(meta["hmac_sha256"], str)
                or not re.fullmatch("[0-9a-f]{64}", meta["hmac_sha256"])
                or not hmac.compare_digest(signature(meta, key), meta["hmac_sha256"])):
            return "INVALID_SIGNATURE"
    except (ValueError, TypeError, RecursionError):
        return "INVALID_FORMAT"
    return "VERIFIED"


def self_test():
    key = secrets.token_hex()
    head = "a" * 40
    meta = dict(pr=7, head_sha=head, overall="block", stages=[1],
                angles=["scope"], summary="Check scope")
    display = "## Review · block\n\nCheck scope\n\n- A:1 incorrect claim"
    body = encode(meta, display, key)
    comment = dict(body=body, author_association="OWNER")
    for expected, item, sha, secret in [
        ("VERIFIED", comment, head, key),
        ("INVALID_SIGNATURE", dict(comment, body=body.replace("Check", "Skip", 1)), head, key),
        ("INVALID_SIGNATURE", dict(comment, body=body.replace("incorrect", "correct")), head, key),
        ("ADVISORY/UNSIGNED", comment, head, ""),
        ("UNTRUSTED_AUTHOR", dict(comment, author_association="NONE"), head, key),
        ("UNTRUSTED_AUTHOR", dict(comment, author_association="FIRST_TIME_CONTRIBUTOR"), head, key),
        ("STALE_HEAD", comment, "b" * 40, key),
    ]:
        actual = verify(item, 7, sha, secret)
        if actual != expected:
            raise AssertionError(f"expected {expected}, got {actual}")
        print("PASS", expected)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--self-test", action="store_true")
    if parser.parse_args().self_test:
        self_test()
        return
    repo = os.environ["GITHUB_REPOSITORY"]
    pr = int(os.environ["PR_NUMBER"])
    if pr < 1 or not re.fullmatch(r"[\w.-]+/[\w.-]+", repo):
        parser.error("invalid repository or PR")
    items = comments(repo, pr)
    head = json.loads(subprocess.check_output(["gh", "api", f"repos/{repo}/pulls/{pr}"]))["head"]["sha"]
    key = os.getenv("REVIEW_SIGNING_KEY", "")
    lines = [f"### Advisory review for PR #{pr}"]
    if not key:
        lines.append("ADVISORY/UNSIGNED — configure REVIEW_SIGNING_KEY before requiring this check.")
    found = False
    for item in sorted(items, key=lambda c: c.get("updated_at", ""), reverse=True):
        if MARKER in (item.get("body") or ""):
            found = True
            status = verify(item, pr, head, key)
            lines.append(f"- Comment {int(item['id'])} · {status}")
    if not found:
        lines.append("No scoreboard found.")
    summary = "\n\n".join(lines)
    print(summary)
    if os.getenv("GITHUB_STEP_SUMMARY"):
        with open(os.environ["GITHUB_STEP_SUMMARY"], "a", encoding="utf-8") as stream:
            print(summary, file=stream)


if __name__ == "__main__":
    main()
