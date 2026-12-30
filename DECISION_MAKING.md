# FormalChem Decision Making

This document specifies how technical, scientific, and governance decisions are made in FormalChem. It complements [`GOVERNANCE.md`](GOVERNANCE.md) (roles, ownership zones, and `Chemlib` promotion rules) and [`formalchem.toml`](formalchem.toml) (machine-readable protected paths and review settings).

---

## 1. Core Decision Principles

1. **Evidence over opinion.** Decisions on mathematical statements, physical assumptions, and tooling checks are grounded in reproducible Lean verification outputs, concrete counterexamples, primary scientific literature, and measurable build/review impact.
2. **Proportional friction.** Routine fixes move quickly; changes to stable core APIs, scientific trust boundaries, and verification rules require stronger consensus and explicit human oversight.
3. **Separation of generation and verification.** No contributor—human or automated—may unilaterally approve their own scientific claims, semantic audits, or verification-harness edits.
4. **Public auditability.** Every Tier 2 and Tier 3 decision is recorded publicly in the corresponding GitHub issue, pull request, or [`docs/SEMANTIC_AUDIT.md`](docs/SEMANTIC_AUDIT.md) record.

---

## 2. Decision Tiers

FormalChem classifies repository changes into four decision tiers:

| Tier | Scope | Required Review | Lazy-Consensus Window | Merge Authority |
|---|---|---|---|---|
| **Tier 0** | Routine maintenance & documentation fixes | 1 Core Reviewer or Maintainer + green CI | None (merge on approval + green CI) | Maintainer or authorized Core Reviewer |
| **Tier 1** | Regular module & `ChemlibAlpha` contributions | Green CI + Stage 1 blocking rubrics (`pass` / `pass_with_caveats`) + 1 reviewer approval | **48 hours** (may merge earlier once explicitly approved with no open objections) | Maintainer or authorized Core Reviewer |
| **Tier 2** | `Chemlib` promotion & cross-module API evolution | All 7 promotion criteria (for promotions) + **mandatory dual-blind heterogeneous review** + relevant Domain Working Group sign-off | **72 hours** | Human Maintainer |
| **Tier 3** | Governance, security boundaries, hash-locked statements & major releases | Public RFC / issue + **mandatory dual-blind heterogeneous review** + explicit Maintainer consensus | **7 days** (public comment window) | **Human Maintainer only** (never automated) |

### Tier 0 — Routine Maintenance and Documentation Fixes

Includes:
- Typo corrections, broken link repairs, formatting normalization, and non-semantic comment clarifications.
- Bilingual documentation parity syncs (`docs/zh-CN/` mirrors) that do not alter English canonical claims.
- Regenerating derived index blocks via `scripts/docs_build.py` when no underlying theorem or policy changes.

### Tier 1 — Regular Module and `ChemlibAlpha` Contributions

Includes:
- New incubation modules in `ChemlibAlpha/` (and standard non-breaking core modules in `ChemPaperLib/` during the `v0.4` transition).
- Paper formalizations, conjecture proof developments and comparator re-proofs now live in the companion repository `FormalChem/FormalChem-Research` and follow its review process.
- Adding `## Physical Scope` docstrings (five-point format for premise-bearing modules), non-vacuity witnesses, or shared-premise migrations that preserve all public theorem signatures verbatim.
- Build-time and tactic-performance optimizations that preserve all registered declaration names, types, and `standard_only` axiom profiles.

### Tier 2 — `Chemlib` Promotion and Cross-Module API Evolution

Includes:
- Promoting any module from `ChemlibAlpha/` into `Chemlib/` (must satisfy all seven criteria in [`GOVERNANCE.md`](GOVERNANCE.md#4-promotion-criteria-chemlibalpha--chemlib)).
- Breaking or non-trivial public API changes inside `Chemlib/` (or shared `Foundations/` premises such as `Foundations/Premises.lean` and `Foundations/Units.lean`).
- Accepting new maintainer-curated research topics under `roadmap/`.
- Adopting a new upstream Lean library or vendored dependency after completing the upstream evaluation and independent reproduction policy in [`ROADMAP.md`](roadmap/ROADMAP.md).

### Tier 3 — Governance, Security Boundaries, Hash-Locked Statements, and Major Releases

Includes:
- Amending `GOVERNANCE.md`, `DECISION_MAKING.md`, `formalchem.toml`, `AI-POLICY.md`, or `CONTRIBUTING.md`.
- Modifying `review/rubrics/*.md`, `review/schema.yaml`, `.github/CODEOWNERS`, `.github/workflows/*.yml`, or verification logic in `scripts/check_repo.py` and `scripts/verify_axioms.sh`.
- Modifying any registered declaration so that its kernel type changes the entry in `scripts/statement_fingerprints.json` (`verified_declarations` of a `proved` entry). Statement edits must be reviewed as statement changes with independent semantic re-audit, never bundled silently into proof-repair passes.
- Introducing any non-standard axiom outside the `standard_only` profile (`propext`, `Classical.choice`, `Quot.sound`).
- Upgrading the pinned Lean/Mathlib toolchain (`lean-toolchain`, `lake-manifest.json`), changing repository structure or root namespaces, appointing/removing Maintainers, or cutting major releases (such as `v0.5.0`).

---

## 3. Lazy Consensus

Lazy consensus keeps technical progress responsive without sacrificing transparency:

1. A proposal or pull request clearly states its Tier, scope, affected paths, and verification evidence.
2. During the lazy-consensus window (**48 hours** for Tier 1, **72 hours** for Tier 2, **7 days** for Tier 3 RFCs), any Maintainer, Core Reviewer, or domain contributor may raise a substantive technical objection citing concrete evidence (e.g., a physical counterexample, a violated rubric criterion, a dependency cycle, or a licensing gap).
3. If no substantive objection is raised and all mandatory checks and approvals are complete, the proposal passes at the close of the window.
4. A substantive objection pauses lazy consensus until the author resolves it or the Maintainers reach an explicit decision.

---

## 4. Mandatory Heterogeneous Dual-Blind Review

All Tier 2 and Tier 3 scientific/structural changes—and all additions or promotions to paths listed in `dual_blind_required_for` in [`formalchem.toml`](formalchem.toml) (`Chemlib`)—require **independent heterogeneous dual-blind review** (the companion repository `FormalChem/FormalChem-Research` carries the same requirement for its paper and conjecture tracks):

1. **Independence and clean-room isolation.** Reviewers must be distinct from the author (and, for AI-assisted work, distinct from the generating model family) and must start from a clean session with zero access to the author's private scratchpad or to the other reviewer's draft verdict.
2. **Heterogeneity.** For `Chemlib/` admission or promotion (and for all entries targeting `dual_blind_required_for` paths in `formalchem.toml`), the two independent clean-room reviews must come from **two distinct model families** (optional human domain-expert review may supplement, but does not replace, the two-model-family dual-blind requirement). For non-promotion Tier 2/Tier 3 governance or architectural RFCs, independent review by two distinct human Maintainers or cross-family reviewers applies.
3. **Structured rubric evaluation.** Each reviewer evaluates the change against the Stage 1 blocking rubrics in [`review/rubrics/`](review/README.md) using the schema in [`review/schema.yaml`](review/schema.yaml). Any Stage 1 `block` short-circuits review and returns the PR to the author.
4. **Conservative joint reconciliation.** Both individual verdicts are recorded verbatim. The joint verdict is strictly the more conservative of the two under the ordering:
   $$\texttt{needs\_revision} \;>\; \texttt{verified\_with\_caveats} \;>\; \texttt{verified\_faithful}$$
   A single `needs_revision` or Stage 1 `block` prevents admission or promotion until fixed and re-audited.

---

## 5. Human Merge Boundaries

FormalChem welcomes automated and AI-assisted pull requests, reviews, and tooling checks, subject to strict human merge boundaries:

- **No automated self-merge on protected zones.** No bot, CI job, or automated contributor may merge pull requests modifying Zone 1 protected paths (`formalchem.toml` `protected_paths`), `.github/` workflows or `CODEOWNERS`, `GOVERNANCE.md`, `DECISION_MAKING.md`, `review/`, or `roadmap/`.
- **Human merge required for Tier 2 and Tier 3.** All `Chemlib` promotions, cross-module breaking API changes, toolchain upgrades, megatheorem registrations, and releases require explicit merge action by a human Maintainer.
- **No CI or branch-protection bypass.** Maintainers do not bypass failing Lean builds, kernel axiom checks, statement-fingerprint checks, or public-hygiene scans.
- **History preservation for audited anchors.** Pull requests that append commit-anchored semantic audit records to [`docs/SEMANTIC_AUDIT.md`](docs/SEMANTIC_AUDIT.md) must preserve the referenced commit SHA in the repository's main history (using standard merge commits rather than hash-rewriting squash merges whenever an audit record cites an earlier commit in the same PR).

---

## 6. Escalation, Appeals, and Emergency Reverts

- **Working Group escalation**: If a review stalls or two reviewers disagree on a scientific or API judgment, either party may request Maintainer adjudication by summarizing the concrete point of disagreement and candidate options on the PR.
- **Consensus rule for Maintainers**: When explicit Maintainer consensus is required (Tier 3 or escalated Tier 2), approval requires agreement from at least two human Maintainers with zero unresolved Maintainer vetoes. While the active Maintainer roster has fewer than two members, Tier 3 decisions require explicit sign-off from the active Maintainer plus the full 7-day public comment window and independent dual-blind review.
- **Emergency security or integrity revert**: If a merged commit accidentally introduces a credential/hygiene leak, an unsound axiom escape hatch, a broken CI guard, or an unauthorized statement-fingerprint mutation, any human Maintainer may revert the commit immediately without waiting for a lazy-consensus window, then open a public post-mortem issue explaining the root cause and fix.
