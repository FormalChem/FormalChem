# FormalChem worker CLI (`tools/worker/`)

`tools/worker/` is the in-repo reference CLI for contributors to `FormalChem/FormalChem`. It
inspects the open task board, records task claims as comments on GitHub Issues, assembles the
local review prompt, and runs task acceptance commands. The Python package is
`formalchem_worker` (Python ≥ 3.10, no third-party dependencies) and the console command is
`formalchem`.

The CLI expects `git` and an authenticated `gh` on `PATH` (it also looks in `~/.elan/bin` for the
Lean toolchain). Review and acceptance commands use the checkout's `python3` with `PyYAML`.

## Install

```bash
uv tool install "git+https://github.com/FormalChem/FormalChem.git#subdirectory=tools/worker"
# or, from a clone of FormalChem/FormalChem:
pip install -e tools/worker
```

## Common options

- `--repo PATH` (or environment variable `FORMALCHEM_REPO`): checkout to operate on. Without it,
  the CLI uses the current Git top level if it contains `scripts/run_review.py` and
  `formalization.yaml`, otherwise the cached checkout `~/.cache/formalchem-worker/FormalChem`.
- `--repo-slug SLUG`: GitHub repository slug, defaulting to `FormalChem/FormalChem`.
- `--owner OWNER` (or environment variable `FORMALCHEM_WORKER_ID`): worker ID recorded in claim
  comments. When unset, the CLI uses the GitHub login reported by `gh api user`.
- `--json`: print machine-readable JSON output.

## Commands

### `formalchem doctor [--repo PATH] [--auto-clone] [--json]`

Resolves the checkout and reports the path plus the availability of `git`, `gh`, `python3`,
`lake`, and `lean`. Exits non-zero if any tool is missing. `--auto-clone` clones
`https://github.com/FormalChem/FormalChem.git` into the cache directory when the checkout is
missing.

### `formalchem status [--repo PATH] [--repo-slug FormalChem/FormalChem] [--owner OWNER] [--json]`

Lists open Issues labeled `claimable` in `FormalChem/FormalChem` with their current claim state
(`claimed` or `unclaimed`) and owner. With `--owner`, only rows owned by that worker ID are shown.

### `formalchem claim acquire TARGET [--repo PATH] [--repo-slug FormalChem/FormalChem] [--owner OWNER] [--note TEXT] [--force] [--json]`

Posts a structured claim comment on the task's GitHub Issue.

- `TARGET` is a task ID such as `TASK-01` or an Issue target such as `#102` / `102`. A task ID is
  resolved through `issue_number` in the local `roadmap/open_tasks.yaml` or by searching open
  `claimable` Issues whose title contains `[TASK-01]`.
- The Issue must be open. If it is already claimed by another owner, the command fails unless
  `--force` is passed.
- `--note TEXT` adds a human-readable note to the comment.

### `formalchem claim release TARGET [--repo PATH] [--repo-slug FormalChem/FormalChem] [--owner OWNER] [--note TEXT] [--json]`

Posts a release comment on the task's GitHub Issue. `TARGET` accepts the same forms as
`claim acquire`. Use it after work is merged or abandoned.

### `formalchem review PR [--repo PATH] [--repo-slug FormalChem/FormalChem] [--post] [--reviewer-command CMD] [--signing-key KEY]`

Reviews pull request `PR` (a positive integer) checked out locally. The local `HEAD` must equal
the PR head SHA, and `scripts/` and `formalchem.toml` must be clean (no dirty or untracked files)
and unmodified relative to the PR's trusted base branch both before prompt generation and before
scoreboard signing (PRs modifying `scripts/` or `formalchem.toml` are refused so untrusted code is
never executed with `REVIEW_SIGNING_KEY`).

- Without `--reviewer-command`, the command prints the clean-room review prompts rendered by
  `scripts/run_review.py`.
- With `--reviewer-command CMD`, each rubric prompt is fed to `CMD` on stdin; the CLI parses the
  single JSON verdict object, stops on a blocking Stage 1 verdict, and renders a scoreboard.
- `--post` publishes the provenance-bound scoreboard to the PR; it requires `--reviewer-command`.
- `--signing-key KEY` signs the scoreboard metadata (defaults to the `REVIEW_SIGNING_KEY`
  environment variable).

### `formalchem work [--repo PATH] [--repo-slug FormalChem/FormalChem] [--target TASK-OR-ISSUE] [--worker-command CMD] [--owner OWNER] [--dry-run] [--json]`

Claims one task, and optionally executes a worker plus acceptance checks before releasing.

- With no `--target`, selects the first unclaimed `claimable` Issue (or reports `idle` when none
  is open). `TARGET` accepts `TASK-01` or `#102` / `102`.
- Posts a claim comment and returns the task details together with its recorded
  `acceptance_command`. Without `--worker-command`, the claim remains active for manual work and no
  local commands are executed.
- When `--worker-command CMD` is given, runs `CMD` (claim details as JSON on stdin;
  `FORMALCHEM_TARGET`, `FORMALCHEM_ISSUE`, and `GH_REPO` exported), executes each
  `acceptance_command` from the local `roadmap/open_tasks.yaml` (split on ` && `), and posts a
  release comment when both succeed (retaining the claim if either fails). Commands come only from
  the local task board, never from Issue text.
- `--dry-run` reports the planned claim and acceptance command without posting comments or
  executing commands.

## GitHub Issue claim comment format

A claim or release is recorded as a comment containing an HTML marker line:

```html
<!--formalchem-claim:v1 {"action":"claim","target":"TASK-01","owner":"<worker-id>","note":"","timestamp":"2026-12-19T00:00:00+00:00"}-->
```

The payload is a JSON object with these fields:

| Field | Meaning |
|---|---|
| `action` | `"claim"` or `"release"` |
| `target` | Task ID or Issue target as given to the CLI (for example `"TASK-01"` or `"#102"`) |
| `owner` | Non-empty worker ID of the claimant |
| `note` | Optional human-readable note (empty string when omitted) |
| `timestamp` | UTC ISO-8601 timestamp generated by the CLI |

The CLI posts the marker line followed by a human-readable status line and any note. Any
comment containing a valid marker line on an open `claimable` Issue is honored; the most recent
valid marker comment in GitHub comment order determines the Issue's claim state. Claims are
cooperative records of intent — they are not a security boundary — and conflicts are resolved
manually in the Issue thread.

## Development and tests

```bash
pytest tools/worker/tests/test_worker.py
```

`tools/**` is a protected path: changes to this directory require human maintainer review.
