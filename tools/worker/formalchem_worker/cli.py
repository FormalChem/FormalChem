import argparse
import json
import shutil
import subprocess
import sys

from .claims import Claims, DEFAULT, status
from .repo import discover, tool_path
from .review import review
from .work import work


def parser():
    root = argparse.ArgumentParser(prog="formalchem", allow_abbrev=False)
    commands = root.add_subparsers(dest="command", required=True)
    doctor = commands.add_parser("doctor", help="check local tools and checkout", allow_abbrev=False)
    doctor.add_argument("--auto-clone", action="store_true", help="clone missing cached checkout")
    board = commands.add_parser("status", help="list open claimable issues", allow_abbrev=False)
    claim = commands.add_parser("claim", help="manage issue claims", allow_abbrev=False)
    actions = claim.add_subparsers(dest="action", required=True)
    acquire = actions.add_parser("acquire", allow_abbrev=False)
    release = actions.add_parser("release", allow_abbrev=False)
    for cmd in (acquire, release):
        cmd.add_argument("target", metavar="TARGET")
        cmd.add_argument("--note", default="", metavar="TEXT")
    acquire.add_argument("--force", action="store_true")
    check = commands.add_parser("review", help="review a PR checked out locally", allow_abbrev=False)
    check.add_argument("pr", type=int, metavar="PR")
    check.add_argument("--post", action="store_true")
    check.add_argument("--reviewer-command", metavar="CMD")
    check.add_argument("--signing-key", metavar="KEY")
    job = commands.add_parser("work", help="claim and work on one issue", allow_abbrev=False)
    job.add_argument("--target", metavar="TASK-OR-ISSUE")
    job.add_argument("--worker-command", metavar="CMD")
    job.add_argument("--dry-run", action="store_true")
    for cmd in (doctor, board, acquire, release, check, job):
        cmd.add_argument("--repo", metavar="PATH")
    for cmd in (board, acquire, release, check, job):
        cmd.add_argument("--repo-slug", default=DEFAULT)
    for cmd in (board, acquire, release, job):
        cmd.add_argument("--owner", help="filter by owner" if cmd is board else "worker ID")
    for cmd in (doctor, board, acquire, release, job):
        cmd.add_argument("--json", action="store_true")
    return root


def main(argv=None):
    args = parser().parse_args(argv)
    try:
        if args.command == "review":
            if args.pr < 1:
                raise ValueError("Expected a positive PR number")
            review(discover(args.repo), args.pr, args.repo_slug, args.post,
                   args.reviewer_command, args.signing_key)
            return 0
        if args.command == "doctor":
            result = dict(repo=str(discover(args.repo, args.auto_clone)))
            for name in ("git", "gh", "python3", "lake", "lean"):
                result[name] = shutil.which(name, path=tool_path())
            print(json.dumps(result) if args.json else "\n".join(f"{k}: {v}" for k, v in result.items()))
            return int(not all(result.values()))

        claims = Claims(args.repo_slug, args.owner)
        if args.command == "status":
            rows = [status(issue) for issue in claims.issues()]
            if args.owner:
                rows = [row for row in rows if row["owner"] == args.owner]
            if args.json:
                print(json.dumps(rows))
            else:
                for row in rows:
                    print(f"#{row['number']}", row["state"], row["owner"] or "-", row["title"])
            return 0
        if args.command == "claim":
            number = claims.resolve(args.target, args.repo)
            action = "claim" if args.action == "acquire" else "release"
            result = claims.change(action, args.target, number, args.note, getattr(args, "force", False))
        else:
            result = work(discover(args.repo), claims, args.target, args.worker_command, args.dry_run)
        if args.json:
            print(json.dumps(result))
        else:
            for key, value in result.items():
                print(f"{key}: {value}")
        return 0
    except (OSError, RuntimeError, ValueError, KeyError, TypeError, subprocess.CalledProcessError) as exc:
        print(f"formalchem: {exc}", file=sys.stderr)
        return 1


if __name__ == "__main__":
    sys.exit(main())
