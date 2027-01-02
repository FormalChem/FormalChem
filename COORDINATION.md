# FormalChem Coordination Contract

This document defines the collaboration contract between human contributors, AI-assisted contributors, automated review tooling, and maintainers working on `FormalChem/FormalChem`. It separates two kinds of rules:

- **`[HARD]`** — non-negotiable repository invariants enforced by CI, branch protection, or maintainer review. Violating any of them blocks merge.
- **`[COOP]`** — cooperative concurrency conventions that reduce duplicate work and conflicting pushes. They are advisory coordination mechanisms, not security boundaries.

See [`GOVERNANCE.md`](GOVERNANCE.md) for roles and ownership zones, [`DECISION_MAKING.md`](DECISION_MAKING.md) for merge authority, and [`docs/GETTING_STARTED_TASKS.md`](docs/GETTING_STARTED_TASKS.md) for the contributor task tracks.

---

## 1. `[HARD]` Invariants

### 1.1 Lease-checked pushes only

Every push to a branch you did not just create must use an explicit lease against the commit you observed:

```bash
git push --force-with-lease=<branch>:<observed_oid>
```

- Plain `git push --force` is forbidden on all branches.
- `--force-with-lease` without an explicit `<branch>:<observed_oid>` is not sufficient: the contract requires naming the exact commit OID you based your work on, so a concurrent update is rejected rather than overwritten.
- Rewriting history on a branch that other contributors have based work on requires maintainer coordination (see `[COOP]` §2).

### 1.2 Lean kernel verification and repository checks

Every pull request must pass:

- `lake build` (full Lean build of `FormalChem.*`), and
- `python3 -B scripts/check_repo.py` with kernel axiom verification enabled (no `--skip-axioms`).

CI runs the Lean kernel check and `check_repo.py` on the PR head. A green PR without a passing kernel axiom profile is not mergeable. See [`docs/verification.md`](docs/verification.md) for the detailed check list.

### 1.3 PR target marker

Every pull request body must contain a machine-readable target marker on its own line, placed near the top of the description (the template includes it):

```html
<!--formalchem-target:v1 {"repo":"FormalChem/FormalChem","kind":"...","target":"..."}-->
```

- `repo` is `"FormalChem/FormalChem"`.
- `kind` is one of `module`, `audit`, `doc`, `governance`, `tooling`, `roadmap`, or `task`.
- `target` is the repository-relative path or catalog entry ID the PR changes (for example `FormalChem/Kinetics/RRKMRate.lean` or a `formalization.yaml` entry ID).

Automation uses this marker to route review and to associate the PR with its claimed task or roadmap topic. Missing or malformed markers are rejected by maintainers before review.

### 1.4 Review scoreboard provenance

Automated review scoreboards posted on a PR are recognized only when they contain both:

```html
<!--formalchem-scoreboard-->
```

and a metadata payload:

```html
<!--formalchem-meta:v1 {"pr":123,"head_sha":"<sha>","overall":"...","stages":[1],"angles":["scope"],"summary":"...","findings_sha256":"...","hmac_sha256":"..."}-->
```

The following provenance rules apply:

- **`head_sha` binding**: the `head_sha` in `<!--formalchem-meta:v1 ...-->` must equal the PR's current `head.sha`. Scoreboards referring to an older commit are ignored as stale.
- **Trusted author**: only comments authored by a repository `OWNER`, `MEMBER`, or `COLLABORATOR` (or by `github-actions[bot]`) are accepted as scoreboard evidence. Comments from other accounts carrying scoreboard markers are rejected as untrusted.
- **Signature**: when the repository secret `REVIEW_SIGNING_KEY` is configured, the `hmac_sha256` field over the canonical JSON of `(pr, head_sha, overall, stages, angles, summary, findings_sha256)` is verified and the scoreboard is marked `VERIFIED`. When the secret is unset, the scoreboard is reported as `ADVISORY/UNSIGNED` and is never treated as `VERIFIED`.
- **Metered CI review stays off by default**: the `review-gate` workflow is advisory until a maintainer configures the `REVIEW_SIGNING_KEY` secret, sets the repository variable `CI_REVIEW_ENABLED=true` (which makes the gate fail closed), and adds the `review-gate` commit status check to branch protection. When `REVIEW_SIGNING_KEY` and `CI_REVIEW_ENABLED=true` are both configured, the workflow posts an explicit `review-gate` commit status on the PR head SHA that is `success` only for a verified signed scoreboard with `overall: pass` and `failure` otherwise; in advisory mode it posts a `success` status with an advisory description. The workflow runs from the trusted default branch (`pull_request_target` / `issue_comment`) and never checks out or executes untrusted PR head code; it serializes evaluations per PR via `concurrency` (`cancel-in-progress: false`) so earlier runs cannot overwrite later comment edits, and re-evaluates all PR comments on any issue-comment creation, edit, or deletion so removing or altering a scoreboard refreshes the head status (if multiple verified scoreboards share the exact same latest timestamp with conflicting verdicts, enforcement fails closed). Because GitHub commit statuses are keyed by `(head_sha, context)`, if two PRs share an identical head commit SHA, pushing or editing a comment on the target PR refreshes `review-gate` for that PR.
- Review workflow code never checks out or executes untrusted PR head code; it runs from the default branch and passes untrusted text only through environment variables or stdin JSON.

### 1.5 Protected paths and final merge authority

- Paths listed in `formalchem.toml` under `protected_paths` (including `GOVERNANCE.md`, `DECISION_MAKING.md`, `COORDINATION.md`, `formalchem.toml`, `roadmap/**`, `review/**`, `.github/**`, `scripts/**`, `tools/**`, `start.md`, `lakefile.toml`, `lake-manifest.json`, `lean-toolchain`, and the statement hash locks) require explicit human maintainer review and merge.
- Automated contributors, including AI-assisted contributors, may open pull requests against protected paths but never self-merge them.
- **Maintainers retain final merge authority** over every pull request, regardless of automated checks, scoreboard status, or AI review output. A passing scoreboard is necessary evidence, never a substitute for maintainer judgment.

---

## 2. `[COOP]` Invariants

### 2.1 Task claiming through GitHub Issues

Open tasks from [`roadmap/open_tasks.yaml`](roadmap/open_tasks.yaml) are published as GitHub Issues in `FormalChem/FormalChem` — the current board lists **11 open claimable tasks** (`TASK-36`–`TASK-47`; `TASK-42` and `TASK-43a` are completed, and earlier tasks `TASK-01`–`TASK-35` are closed). Claims are recorded directly on the corresponding Issue; there is no separate lease repository.

> **Not a security boundary.** A claim comment records intent so two contributors can see who is working on what. It does not enforce access control; enforcement lives in `[HARD]` §1.

**Claiming a task**

- Comment on the task Issue stating that you are claiming it, together with your planned scope, or
- run `formalchem claim acquire TASK-01` (also accepts `#102` or `102`), which posts a structured claim comment on the corresponding Issue:

  ```html
  <!--formalchem-claim:v1 {"action":"claim","target":"TASK-01","owner":"<worker-id>","note":"","timestamp":"<ISO-8601 UTC>"}-->
  ```

  The payload is a JSON object with `action` (`"claim"` or `"release"`), `target` (the task ID or Issue target as given), `owner` (the claiming worker ID, by default the detected GitHub login), an optional `note`, and the UTC `timestamp`; a release comment uses `"action":"release"`. The CLI posts the payload on its own HTML-comment line, followed by a human-readable status line and any note.

- Manual comments containing the same `<!--formalchem-claim:v1 ...-->` marker are equivalent to claims posted by the CLI, and are read by `formalchem status`, `formalchem claim`, and `formalchem work`. The most recent valid marker comment on an open Issue labeled `claimable` determines the current claim state.

**Conflict resolution**

- Issue comments are first-come, first-served by GitHub comment order; the latest valid claim or release marker on a task Issue owns the task.
- If two contributors claim the same task, resolve it manually in the Issue: the existing claimant keeps the task unless they agree to hand it over or split the scope.
- `formalchem claim acquire TARGET --force` posts a claim comment that overrides an earlier claim; use it only after the existing owner has agreed in the Issue.
- Release a claim with `formalchem claim release TASK-01` (which posts a release marker comment) or with an explicit comment on the Issue as soon as work is merged or abandoned.
- **No independent lease repository.** Claims live in the Issue thread. If external multi-party concurrent claiming later produces real collisions, a dedicated lease repository may be reintroduced on demand.

### 2.2 Avoiding duplicate work

- Before starting a task from [`roadmap/open_tasks.yaml`](roadmap/open_tasks.yaml) (`TASK-36`–`TASK-47`) or a roadmap topic, check the corresponding task Issue for an existing claim comment, or run `formalchem status`.
- Announce scope in the Issue before writing proofs, per [`CONTRIBUTING.md`](CONTRIBUTING.md).
- Release the claim as soon as work is merged or abandoned.

---

## 3. `tools/worker/` Quickstart (One Minute)

`tools/worker/` is the in-repo reference CLI (Python package `formalchem_worker`, console command `formalchem`) for inspecting tasks, claiming them via GitHub Issues, running the local review prompt, and executing acceptance commands. See [`tools/worker/README.md`](tools/worker/README.md) for the full command reference.

Install it from the `tools/worker` subdirectory of this repository:

```bash
uv tool install "git+https://github.com/FormalChem/FormalChem.git#subdirectory=tools/worker"
# or, from a clone of FormalChem/FormalChem:
pip install -e tools/worker
```

Then, from a clone of `FormalChem/FormalChem`:

```bash
# 1. Verify local tooling (git, gh, lake) and repository state
formalchem doctor

# 2. List open task Issues and their current claim state
formalchem status

# 3. Claim a task by posting a structured claim comment on its GitHub Issue
formalchem claim acquire TASK-01

# 4. Assemble the review prompt for pull request #123
formalchem review 123
# (or run an external reviewer command and post the scoreboard:
#  formalchem review 123 --reviewer-command <cmd> --post)

# 5. Claim a task for manual work and print its recorded acceptance command
# (pass --worker-command <cmd> to run a worker, verify acceptance, and auto-release)
formalchem work --target TASK-01

# 6. Release the claim after merge
formalchem claim release TASK-01
```

- `doctor [--repo PATH] [--auto-clone] [--json]` checks the checkout path and the availability of `git`, `gh`, `python3`, `lake`, and `lean`; `--auto-clone` clones the repository into the local cache when it is missing.
- `status [--repo PATH] [--repo-slug FormalChem/FormalChem] [--owner OWNER] [--json]` lists open Issues labeled `claimable` and their current claim state; `--owner` filters rows by owner.
- `claim acquire TARGET` posts the `<!--formalchem-claim:v1 ...-->` claim comment on the task's GitHub Issue (`TARGET` is `TASK-01` or `#102`/`102`); `claim release TARGET` posts the release comment. `--force` overrides an existing claim, `--note TEXT` adds a human-readable note, and `--owner OWNER` sets the worker ID (defaults to `FORMALCHEM_WORKER_ID` or the detected GitHub login).
- `review PR [--post] [--reviewer-command CMD] [--signing-key KEY]` assembles the review prompts from `review/rubrics/` for pull request `PR` (whose head must match local `HEAD`, and where `scripts/` and `formalchem.toml` must be clean and unmodified relative to the trusted base branch both before prompt generation and before scoreboard signing); it does not replace independent review. With `--reviewer-command CMD` it runs each rubric prompt through that command and parses the verdict; `--post` (requires `--reviewer-command`) publishes the provenance-bound scoreboard, and `--signing-key KEY` signs the scoreboard metadata.
- `work [--target TASK-OR-ISSUE] [--worker-command CMD] [--dry-run] [--json]` selects a task (or the first unclaimed `claimable` Issue when no target is given) and posts a claim comment. Without `--worker-command`, it keeps the claim active for manual work and prints the recorded `acceptance_command`. With `--worker-command CMD`, it runs `CMD` with the claim details on stdin, executes the acceptance commands recorded in local `roadmap/open_tasks.yaml`, and automatically posts a release comment when both succeed (retaining the claim on failure). `--dry-run` reports the planned claim and acceptance command without posting comments or executing commands.

All subcommands accept `--repo PATH` (or the `FORMALCHEM_REPO` environment variable). For contributors without `uv` or `pip`, the same claim can be recorded by commenting on the task Issue with the `<!--formalchem-claim:v1 ...-->` marker from §2.1.

---

## 4. Checklist for Every PR

1. PR body includes the `<!--formalchem-target:v1 ...-->` marker.
2. `lake build` passes.
3. `python3 -B scripts/check_repo.py` passes with kernel axioms enabled.
4. Protected paths are acknowledged and left to maintainer merge.
5. A claim was posted on the task Issue and released after merge.
6. `python3 -B scripts/check_repo.py` hygiene rules pass (no local paths, credentials, or internal references).
