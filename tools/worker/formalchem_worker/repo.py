import os
from pathlib import Path
import subprocess


class CommandError(RuntimeError):
    pass


def run(*args, cwd=None, data=None, env=None):
    result = subprocess.run(args, cwd=cwd, input=data, text=True, capture_output=True, env=env)
    if result.returncode:
        reason = result.stderr.strip() or result.stdout.strip() or f"exit {result.returncode}"
        raise CommandError(f"{args[0]}: {reason}")
    return result.stdout


def valid(path):
    return all((path / name).is_file() for name in ("scripts/run_review.py", "formalization.yaml"))


def discover(repo=None, auto_clone=False):
    selected = repo or os.getenv("FORMALCHEM_REPO")
    if selected:
        path = Path(selected).expanduser().resolve()
    else:
        try:
            top = Path(run("git", "rev-parse", "--show-toplevel").strip())
        except CommandError:
            pass
        else:
            if valid(top):
                return top
        path = Path.home() / ".cache/formalchem-worker/FormalChem"
        if not path.exists() and auto_clone:
            path.parent.mkdir(parents=True, exist_ok=True)
            run("git", "clone", "https://github.com/FormalChem/FormalChem.git", path)
    if not valid(path):
        raise ValueError(f"No FormalChem checkout at {path}. Set --repo or FORMALCHEM_REPO, "
                         "or use --auto-clone with no override for a missing cache.")
    return path


def tool_path():
    # elan may be installed outside the PATH inherited by GUI applications.
    return os.pathsep.join((os.environ.get("PATH", os.defpath), str(Path.home() / ".elan/bin")))


def _scalar(raw):
    value = raw.strip()
    if not value:
        return None
    if value[0] in ("'", '"'):
        quote = value[0]
        out = []
        i = 1
        while i < len(value):
            ch = value[i]
            if quote == '"' and ch == "\\" and i + 1 < len(value):
                out.append(value[i + 1])
                i += 2
                continue
            if ch == quote:
                if quote == "'" and i + 1 < len(value) and value[i + 1] == "'":
                    out.append("'")
                    i += 2
                    continue
                rest = value[i + 1:].strip()
                if rest and not rest.startswith("#"):
                    return None
                return "".join(out).strip() or None
            out.append(ch)
            i += 1
        return None
    for i, ch in enumerate(value):
        if ch == "#" and (i == 0 or value[i - 1].isspace()):
            value = value[:i]
            break
    cleaned = value.strip()
    if not cleaned or cleaned.lower() in ("null", "~"):
        return None
    return cleaned


def tasks(repo):
    """Read the board's plain scalar fields without importing a YAML library."""
    path = repo / "roadmap/open_tasks.yaml"
    if not path.is_file():
        return {}
    board = {}
    task = None
    for line in path.read_text(encoding="utf-8").splitlines():
        if line.startswith("- id: "):
            task = _scalar(line[6:])
            if task:
                board[task] = {}
        elif task and line.startswith("  issue_number: "):
            raw_num = _scalar(line.split(":", 1)[1])
            if raw_num is not None:
                board[task]["number"] = int(raw_num)
        elif task and line.startswith("  acceptance_command: "):
            board[task]["acceptance_command"] = _scalar(line.split(":", 1)[1])
        elif task and line.startswith("  status: "):
            board[task]["status"] = _scalar(line.split(":", 1)[1])
    return {key: row for key, row in board.items() if row.get("status") != "completed"}
