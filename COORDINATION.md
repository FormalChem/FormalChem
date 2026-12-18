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
- **Metered CI review stays off by default**: the automated review workflow is advisory until a maintainer configures `REVIEW_SIGNING_KEY` and enables the corresponding branch-protection requirement.
- Review workflow code never checks out or executes untrusted PR head code; it runs from the default branch and passes untrusted text only through environment variables or stdin JSON.

### 1.5 Protected paths and final merge authority

- Paths listed in `formalchem.toml` under `protected_paths` (including `GOVERNANCE.md`, `DECISION_MAKING.md`, `COORDINATION.md`, `formalchem.toml`, `roadmap/**`, `review/**`, `.github/**`, `scripts/**`, `start.md`, `lakefile.toml`, `lake-manifest.json`, `lean-toolchain`, and the statement hash locks) require explicit human maintainer review and merge.
- Automated contributors, including AI-assisted contributors, may open pull requests against protected paths but never self-merge them.
- **Maintainers retain final merge authority** over every pull request, regardless of automated checks, scoreboard status, or AI review output. A passing scoreboard is necessary evidence, never a substitute for maintainer judgment.

---

## 2. `[COOP]` Invariants

### 2.1 Cooperative Git-ref leases in `FormalChem/formalchem-claims`

The repository [`FormalChem/formalchem-claims`](https://github.com/FormalChem/formalchem-claims) hosts lightweight coordination leases stored as Git refs. It is a coordination service only:

> **Not a security boundary.** Git-ref leases record intent so two contributors can see who is working on what. They do not enforce access control, cannot prevent a determined actor from writing refs, and must never be relied on to protect secrets, code, or branch state. Enforcement lives in `[HARD]` §1.

**Ref namespace**

- Branch/PR leases: `refs/formalchem-claims/branch/<pr>`
- Author/topic/task leases: `refs/formalchem-claims/author/<topic>/<task-id>`

**Operations**

| Operation | Command pattern |
|---|---|
| First creation | `git push --force-with-lease=<ref>: <remote> <ref>` (empty expected OID means "must not exist yet") |
| Renewal | `git push --force-with-lease=<ref>:<observed_oid> <remote> <ref>` |
| Takeover (after expiry) | `git push --force-with-lease=<ref>:<observed_oid> <remote> <ref>` using the expired ref's observed OID |
| Release | delete the ref with `--force-with-lease=<ref>:<observed_oid>` |
| Cleanup | remove refs whose lease has expired and whose owner is inactive |

**Lease validity**

- Default TTL: **1500 s**.
- Maximum TTL: clamped to **3600 s** on write, regardless of the requested value.
- Clock skew guard: a lease whose `committer_ts > now + 300 s` (future-dated by more than five minutes) is treated as invalid.
- Expired leases may be taken over; active leases must not be overwritten without the owner's agreement recorded on the issue or PR.
- **Fork fallback**: a first-time contributor without write access to `formalchem-claims` may fall back to `--fork-repo` mode, recording the lease in their own fork; the claim is then mirrored in the GitHub issue or PR comment so maintainers can see it.
- **Offline wait**: when the claims remote is unreachable, clients wait up to **600 s** before proceeding without a lease and noting the offline fallback in the issue or PR.

The leases are maintained by `FormalChemWorker` (§3); manual `git push` of lease refs is allowed but must follow the same `--force-with-lease=<ref>:<observed_oid>` pattern.

### 2.2 Avoiding duplicate work

- Before starting a task from [`roadmap/open_tasks.yaml`](roadmap/open_tasks.yaml) or a roadmap topic, check for an open issue or lease referencing the same `claim_key`.
- Announce scope in the issue before writing proofs, per [`CONTRIBUTING.md`](CONTRIBUTING.md).
- Release leases as soon as work is merged or abandoned.

---

## 3. `FormalChemWorker` Quickstart (One Minute)

`FormalChemWorker` is the reference CLI for claiming tasks, running the local review prompt, and coordinating leases.

```bash
uv tool install git+https://github.com/FormalChem/FormalChemWorker
```

Then, from a clone of `FormalChem/FormalChem`:

```bash
# 1. Verify local tooling, git remote, and gh authentication
formalchem doctor

# 2. Acquire the lease for a task from roadmap/open_tasks.yaml (by claim_key)
formalchem claim acquire author/tasks/task-01

# 3. Generate and run the pre-PR review prompt against your diff
formalchem review --base origin/main

# 4. Run the task's acceptance command and report status
formalchem work --task author/tasks/task-01
```

- `doctor` checks `git`, `gh`, `lake`, and the claims remote reachability (including the offline-wait behaviour in §2.1).
- `claim` creates, renews, or releases Git-ref leases; `claim release` removes the lease ref after merge.
- `review` assembles the Stage 1 blocking prompt from `review/rubrics/` for a clean-room self-review; it does not replace independent review.
- `work` runs the acceptance command recorded for the task and prints a summary you can paste into the PR.

For contributors without `uv`, the same operations can be performed with `git push --force-with-lease` against the refs in §2.1.

---

## 4. Checklist for Every PR

1. PR body includes the `<!--formalchem-target:v1 ...-->` marker.
2. `lake build` passes.
3. `python3 -B scripts/check_repo.py` passes with kernel axioms enabled.
4. Protected paths are acknowledged and left to maintainer merge.
5. A lease was acquired for claimed work and released after merge.
6. `python3 -B scripts/check_repo.py` hygiene rules pass (no local paths, credentials, or internal references).
