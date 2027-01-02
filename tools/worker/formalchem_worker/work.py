import json
import os
import re
import shlex
import subprocess
import sys

from .claims import status
from .repo import tasks, tool_path

TASK_ID = re.compile(r"TASK-[0-9]+[A-Za-z0-9]*")
BRACKETED_TASK_TAG = re.compile(r"\[(TASK-[0-9]+[A-Za-z0-9]*)\]")


def _parse_acceptance(acceptance):
    if not isinstance(acceptance, str) or not acceptance.strip():
        return None
    parts = [shlex.split(part) for part in re.split(r"\s*&&\s*", acceptance)]
    if not parts or any(not argv or not argv[0].strip() for argv in parts):
        return None
    return parts


def find_task(board, target, number, claims):
    if TASK_ID.fullmatch(target):
        return board.get(target)
    task = next((t for t in board.values() if t.get("number") == number), None)
    if task is not None:
        return task
    issue = claims.view(number)
    tags = list(dict.fromkeys(BRACKETED_TASK_TAG.findall(issue.get("title") or "")))
    return board.get(tags[0]) if len(tags) == 1 else None


def work(repo, claims, target=None, worker_command=None, dry_run=False):
    board = tasks(repo)
    if target is None:
        number = next((i["number"] for i in claims.issues() if status(i)["state"] == "unclaimed"), None)
        if number is None:
            return {"state": "idle"}
        target = f"#{number}"
    else:
        number = claims.resolve(target, repo)
    task = find_task(board, target, number, claims) or {}
    acceptance = task.get("acceptance_command")
    if isinstance(acceptance, str):
        acceptance = acceptance.strip() or None
    commands = None
    if acceptance is not None:
        try:
            commands = _parse_acceptance(acceptance)
        except ValueError:
            commands = None
    if not dry_run and worker_command and not commands:
        raise ValueError(
            f"No valid acceptance_command for issue #{number} in roadmap/open_tasks.yaml; "
            "refusing to run real work without an acceptance check")
    details = claims.change("claim", target, number, dry_run=dry_run)
    result = dict(details, dry_run=dry_run, acceptance_command=acceptance)
    if dry_run or not worker_command:
        return result

    env = dict(os.environ, PATH=tool_path(), FORMALCHEM_TARGET=target,
               FORMALCHEM_ISSUE=str(number), GH_REPO=claims.slug)
    subprocess.run(shlex.split(worker_command), cwd=repo, env=env, check=True,
                   input=json.dumps(details), text=True, stdout=sys.stderr)
    # Only the local roadmap supplies commands. Never execute issue text.
    for argv in commands:
        subprocess.run(argv, cwd=repo, env=env, check=True, stdout=sys.stderr)
    result.update(claims.change("release", target, number))
    return result
