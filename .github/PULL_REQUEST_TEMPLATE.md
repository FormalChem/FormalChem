## Summary

<!-- Concise summary of what this PR adds or changes, and why. -->

<!--formalchem-target:v1 {"repo":"FormalChem/FormalChem","kind":"module","target":"FormalChem/<Domain>/<Module>.lean"}-->
<!-- Replace kind with one of: module, audit, doc, governance, tooling, roadmap, task; set target to the changed path or entry ID. -->

Closes #
<!-- Optional: related roadmap topic, e.g., roadmap/<Domain>/<Topic>/README.md -->

## Contribution Kind & Target Track

This repository (`FormalChem/FormalChem@v0.5.0`) hosts the open core chemistry formalization library (`FormalChem.*`), built on the standalone audited core library [`FormalChem/chemlib`](https://github.com/FormalChem/chemlib) (`Chemlib.*`, pinned at `chemlib@v0.5.0`). The accompanying papers, frontier conjectures and comparator challenges live in the companion repository [`FormalChem/FormalChem-Research`](https://github.com/FormalChem/FormalChem-Research). To promote a matured module into the audited core or change `Chemlib.*` directly, open a PR in [`FormalChem/chemlib`](https://github.com/FormalChem/chemlib) per [`GOVERNANCE.md`](https://github.com/FormalChem/FormalChem/blob/main/GOVERNANCE.md) and [`start.md`](https://github.com/FormalChem/FormalChem/blob/main/start.md).

Select all that apply:

- [ ] Core library module (`FormalChem/<Domain>/`)
- [ ] Companion derivation / cross-layer bridge (`FormalChem/<Domain>/`)
- [ ] Post-promotion `chemlib` rev bump & local duplicate removal (`lakefile.toml`, `lake-manifest.json`, `FormalChem/`)
- [ ] Semantic audit (`docs/SEMANTIC_AUDIT.md`)
- [ ] Governance, roadmap, or review rubrics (`GOVERNANCE.md`, `DECISION_MAKING.md`, `formalchem.toml`, `start.md`, `roadmap/`, `review/`)
- [ ] Documentation (`docs/`, root Markdown)
- [ ] Tooling / CI (`scripts/`, `.github/`, `tools/`)

## Build, Verification & Integrity Checklist

Aligned with [`start.md`](https://github.com/FormalChem/FormalChem/blob/main/start.md), [`CONTRIBUTING.md`](https://github.com/FormalChem/FormalChem/blob/main/CONTRIBUTING.md), [`COORDINATION.md`](https://github.com/FormalChem/FormalChem/blob/main/COORDINATION.md), [`docs/SEMANTIC_AUDIT.md`](https://github.com/FormalChem/FormalChem/blob/main/docs/SEMANTIC_AUDIT.md), and [`docs/AI-POLICY.md`](https://github.com/FormalChem/FormalChem/blob/main/docs/AI-POLICY.md):

- [ ] `lake build` passes locally (or `Lean CI / verify` is green).
- [ ] `python3 -B scripts/check_repo.py` passes with kernel axiom verification enabled (no `--skip-axioms`).
- [ ] Protected paths confirmed: this PR does not bypass maintainer review on `formalchem.toml` `protected_paths` (`GOVERNANCE.md`, `DECISION_MAKING.md`, `formalchem.toml`, `roadmap/**`, `review/**`, `.github/**`, `scripts/**`, `tools/**`, `start.md`, `lakefile.toml`, `lake-manifest.json`, `lean-toolchain`, statement hash locks).
- [ ] Push used `--force-with-lease=<branch>:<observed_oid>` where rewriting was necessary; any claimed task has a claim comment on its GitHub Issue (`#102`–`#126`) that is released via `formalchem claim release <TARGET>` or an Issue comment per [`COORDINATION.md`](https://github.com/FormalChem/FormalChem/blob/main/COORDINATION.md).
- [ ] `bash scripts/build_all.sh` passes with zero warnings or errors (verified locally or via passing `Lean CI / verify`).
- [ ] `python3 -B scripts/docs_build.py --check` passes (generated documentation blocks match `formalization.yaml` and are never hand-edited).
- [ ] Clean-room self-review completed using `python3 -B scripts/run_review.py --base <base-ref>` (generates the Stage 1 blocking prompt by default; pass `--stage 2` for Stage 2 advisory angles, and `--base origin/main`, `upstream/main`, or `HEAD^` as appropriate) and actually executing the review against the diff. Self-review is a pre-PR check and does not replace independent repository review.
- [ ] Zero forbidden constructs and scoped axiom profiles: no `sorry`, `admit`, unauthorized `axiom`, `unsafe`, `implemented_by`, `native_decide`, `import all`, `@[csimp]`, or `@[extern]`. Every registered `proved` declaration inspects as `standard_only` (`propext`, `Classical.choice`, `Quot.sound`); `statement_audited` entries carry `axioms: pending_proof` in `formalization.yaml` and are verified for declaration existence and defining module.
- [ ] `formalization.yaml` is updated where applicable, with `verified_declarations` (for `proved`) or `audited_declarations` (for `statement_audited`) naming declarations defined in the entry's own `path` (or `proof_path` when statements and proofs are split), and derived index tables (`docs/PROOFS.md`, `docs/STATEMENTS.md`, `docs/ASSUMPTION_LEDGER.md`) are regenerated via `scripts/docs_build.py`.
- [ ] `## Physical Scope` check: empirical and regime assumptions live in an explicit domain-semantic premise structure (suffix `*Assumptions` / `*Hypotheses` / `*Premise` / `*Regularity` or listed in `catalog/premise_structures.yaml`, extending `Chemlib.Foundations.Premises` structures and reusing `FormalChem.Foundations.UnitsBridge` conversion helpers where applicable), paired with a same-file public zero-binder satisfiability witness and the `## Physical Scope` module docstring section (all five required points for premise-bearing modules).
- [ ] Two-repo layer & import discipline: targeted `import Mathlib.*` imports only (zero bare `import Mathlib` in `FormalChem/`); `FormalChem.lean` remains an intentionally empty root facade driven by `lakefile.toml` globs (`FormalChem.*`); `FormalChem/` imports only targeted `Mathlib.*`, upstream `Chemlib.*` (`chemlib@v0.5.0`), and `FormalChem.*`; no module duplicates a relative path already present in `FormalChem/chemlib`.
- [ ] Upstream & public hygiene: no external Lean library is introduced without satisfying the upstream evaluation and independent reproduction policy (`roadmap/ROADMAP.md`, `DECISION_MAKING.md`); bilingual docs (`EN` + `ZH-CN`) are synced where applicable; no private paths, credentials, internal references, or personal data anywhere in the tree.

## Two-Stage Short-Circuit Review Checklist (`review/rubrics/`)

Configured in [`formalchem.toml`](https://github.com/FormalChem/FormalChem/blob/main/formalchem.toml). Stage 1 blocking angles are evaluated first; any `block` short-circuits review immediately until resolved. Stage 2 advisory angles run only after all five Stage 1 angles pass (or pass with caveats).

### Stage 1 — Blocking

- [ ] `correctness` (`review/rubrics/correctness.md`): proof completeness, statement-to-prose fidelity, boundary/degenerate cases, no hidden postulates or vacuous premises.
- [ ] `physical-faithfulness` (`review/rubrics/physical-faithfulness.md`): dimensional consistency, non-vacuous premise-structure witness, honest separation of first-principles derivations from phenomenological definitions, explicit applicability window and falsifiability.
- [ ] `reuse` (`review/rubrics/reuse.md`): reuses existing `Chemlib.*`, `FormalChem.*`, `Mathlib.*`, and `Chemlib.Foundations.Premises` abstractions rather than duplicating definitions.
- [ ] `scope` (`review/rubrics/scope.md`): stays within the claimed `roadmap/` topic or PR scope, respects three-zone `CODEOWNERS` boundaries, unidirectional two-repo layer imports, and statement hash locks.
- [ ] `attribution` (`review/rubrics/attribution.md`): Apache-2.0 / MIT license compliance, upstream commit SHA and attribution records, no unverified preprint endorsement, clean public hygiene.

### Stage 2 — Advisory (run after Stage 1 passes)

- [ ] `api-design` (`review/rubrics/api-design.md`): Mathlib naming conventions, implicit/explicit argument ergonomics, `simp`/extensionality usability, downstream composability.
- [ ] `documentation` (`review/rubrics/documentation.md`): module header docstrings, `## Physical Scope` section (five points for premise-bearing modules), alignment with `formalization.yaml`, `README.md`, and `DERIVATION.md`.
- [ ] `proof-quality` (`review/rubrics/proof-quality.md`): maintainable file length (recommended <= 1,000 lines; hard cap 1,500 lines required on promotion to `FormalChem/chemlib`), robust tactics, bounded elaboration cost.
- [ ] `quality-pass` (`review/rubrics/quality-pass.md`): holistic readiness assessment, `FormalChem/` -> `FormalChem/chemlib` promotion readiness where applicable, and candidate pure-math lemmas for Mathlib upstreaming.

## AI / Automated Tooling Disclosure

Per [`docs/AI-POLICY.md`](https://github.com/FormalChem/FormalChem/blob/main/docs/AI-POLICY.md) and [`docs/SEMANTIC_AUDIT.md`](https://github.com/FormalChem/FormalChem/blob/main/docs/SEMANTIC_AUDIT.md), disclose any AI/LLM assistance and confirm separation between generation and independent semantic audit:

- [ ] No AI/LLM assistance was used in this PR.
- [ ] AI/LLM assistance was used for drafting statements, proofs, code, or documentation (describe scope below).
- [ ] Any new or modified statements received independent semantic review from a reviewer/model separate from statement and proof generation (record listed below, or pending review).

- **Assistance scope:** <!-- e.g., none / proof tactic drafting / docstring editing / refactoring -->
- **Independent semantic audit record (if applicable):** <!-- e.g., SA-... in docs/SEMANTIC_AUDIT.md, or pending -->
