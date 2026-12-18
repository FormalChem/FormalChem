import json
import os
import shlex
import subprocess
import sys

from .claims import status
from .repo import tasks, tool_path


def work(repo, claims, target=None, worker_command=None, dry_run=False):
    if target is None:
        number = next((i["number"] for i in claims.issues() if status(i)["state"] == "unclaimed"), None)
        if number is None:
            return {"state": "idle"}
        target = f"#{number}"
    else:
        number = claims.resolve(target, repo)
    task = next((t for t in tasks(repo).values() if t.get("number") == number), {})
    acceptance = task.get("acceptance_command")
    details = claims.change("claim", target, number, dry_run=dry_run)
    result = dict(details, dry_run=dry_run, acceptance_command=acceptance)
    if dry_run or not worker_command:
        return result

    env = dict(os.environ, PATH=tool_path(), FORMALCHEM_TARGET=target,
               FORMALCHEM_ISSUE=str(number), GH_REPO=claims.slug)
    subprocess.run(shlex.split(worker_command), cwd=repo, env=env, check=True,
                   input=json.dumps(details), text=True, stdout=sys.stderr)
    # Only the local roadmap supplies commands. Never execute issue text.
    if acceptance:
        for command in acceptance.split(" && "):
            subprocess.run(shlex.split(command), cwd=repo, env=env, check=True, stdout=sys.stderr)
    result.update(claims.change("release", target, number))
    return result
