from datetime import datetime, timezone
import json
import os
import re

from .repo import discover, run, tasks

DEFAULT = "FormalChem/FormalChem"
MARKER = "<!--formalchem-claim:v1 "


def _valid_event(event):
    return (
        isinstance(event, dict)
        and event.get("action") in ("claim", "release")
        and isinstance(event.get("target"), str)
        and bool(event["target"].strip())
        and isinstance(event.get("owner"), str)
        and bool(event["owner"].strip())
        and isinstance(event.get("note"), str)
        and isinstance(event.get("timestamp"), str)
        and bool(event["timestamp"].strip())
    )


def status(issue):
    """Use GitHub comment order, never a contributor's clock."""
    row = dict(number=issue["number"], title=issue["title"], state="unclaimed", owner=None)
    for comment in reversed(issue["comments"]):
        matched = None
        for line in reversed(comment["body"].splitlines()):
            stripped = line.lstrip()
            if not stripped.startswith(MARKER):
                continue
            raw, end, _ = stripped[len(MARKER):].partition("-->")
            if not end:
                continue
            try:
                event = json.loads(raw)
            except ValueError:
                continue
            if _valid_event(event):
                matched = event
                break
        if matched is None:
            continue
        if matched["action"] == "claim":
            row.update(state="claimed", owner=matched["owner"])
        break
    return row


class Claims:
    def __init__(self, slug=DEFAULT, owner=None):
        self.slug = slug
        self.owner = owner if owner is not None else os.getenv("FORMALCHEM_WORKER_ID")
        if self.owner is not None and not self.owner.strip():
            raise ValueError("Empty owner")

    def issues(self, *filters):
        return json.loads(run("gh", "issue", "list", "--repo", self.slug, "--state", "open",
                              "--label", "claimable", *filters, "--limit", "1000",
                              "--json", "number,title,comments"))

    def resolve(self, target, repo=None):
        if re.fullmatch(r"#?[1-9][0-9]*", target):
            return int(target.lstrip("#"))
        if not re.fullmatch(r"TASK-[0-9]+[A-Za-z0-9]*", target):
            raise ValueError(f"Expected TASK-XX or issue number, got {target!r}")
        try:
            checkout = discover(repo)
        except ValueError:
            if repo or os.getenv("FORMALCHEM_REPO"):
                raise
        else:
            number = tasks(checkout).get(target, {}).get("number")
            if number:
                return number
        tag = f"[{target}]"
        matches = [i["number"] for i in self.issues("--search", tag) if tag in i["title"]]
        if len(matches) != 1:
            raise ValueError(f"Expected one claimable issue for {target}, found {len(matches)}")
        return matches[0]

    def view(self, number):
        return json.loads(run("gh", "issue", "view", str(number), "--repo", self.slug,
                              "--json", "number,title,state,body,comments"))

    def change(self, action, target, number, note="", force=False, dry_run=False):
        issue = self.view(number)
        current = status(issue)
        if action == "claim" and issue["state"] != "OPEN":
            raise ValueError(f"Issue #{number} is closed")
        if self.owner is None:
            self.owner = run("gh", "api", "user", "--jq", ".login").strip()
            if not self.owner:
                raise ValueError("Cannot determine GitHub login")
        if current["owner"] and current["owner"] != self.owner and not force:
            raise ValueError(f"Issue #{number} already claimed by {current['owner']}")
        stamp = datetime.now(timezone.utc).isoformat(timespec="seconds")
        event = dict(action=action, target=target, owner=self.owner, note=note, timestamp=stamp)
        if not dry_run:
            encoded = json.dumps(event, separators=(",", ":")).replace(">", "\\u003e").replace("<", "\\u003c")
            verb = "claimed" if action == "claim" else "released"
            body = f"{MARKER}{encoded}-->\n\n{self.owner} {verb} {target} on {stamp}."
            if note:
                body += "\n\n" + note
            run("gh", "issue", "comment", str(number), "--repo", self.slug, "--body-file", "-", data=body)
        return dict(number=number, title=issue["title"], body=issue["body"], **event)
