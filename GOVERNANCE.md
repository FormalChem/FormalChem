# FormalChem Governance

FormalChem is an open, community-oriented project building a machine-checked Lean 4 foundation for theoretical, computational, and mathematical chemistry. This charter defines project roles, repository ownership zones, promotion standards for the stable core library, and open contribution principles. Its structure draws on established governance practices in the Lean 4 ecosystem—including CSLib, Mathlib, and Physlib—adapted to the scientific verification requirements of chemistry.

For concrete decision tiers, lazy-consensus windows, and merge authority, see [`DECISION_MAKING.md`](DECISION_MAKING.md). For machine-readable governance paths and review configuration, see [`formalchem.toml`](formalchem.toml).

---

## 1. Guiding Principles

1. **Kernel soundness and semantic fidelity are both mandatory.** Lean's kernel certifies that a proof inhabits a type; independent domain and mathematical review certifies that the type accurately captures the intended chemistry. Neither substitutes for the other.
2. **Assumptions are data, never hidden prose.** Physical idealizations, regime boundaries, and unit conventions must be explicit typed hypotheses (`ModelAssumptions` or domain-specific premise structures) accompanied by satisfiability witnesses and documentation.
3. **Equal bar for all contributors.** Human researchers, Lean formalizers, and AI-assisted contributors are held to the exact same verification, review, and attribution standards documented in [`CONTRIBUTING.md`](CONTRIBUTING.md) and [`AI-POLICY.md`](docs/AI-POLICY.md). There are no privileged shortcuts around CI or independent review.
4. **Honest status reporting.** Proved theorems, statement-audited open problems, and unproved specifications are strictly separated. Unverified upstream work is never presented as locally reproduced.
5. **Openness and permissive licensing.** All FormalChem original contributions are accepted under the Apache-2.0 license ([`LICENSE`](LICENSE)).

---

## 2. Roles and Working Groups

### 2.1 Project Roles

- **Contributors**: Anyone opening issues, proposing specifications, submitting Lean modules, authoring documentation, optimizing builds, or performing semantic audits.
- **Core Reviewers (`@FormalChem/chemlib-reviewers`)**: Trusted domain scientists and Lean 4 maintainers authorized to review promotions into the stable core library, verify API ergonomics and physical fidelity, and approve routine core updates.
- **Maintainers (`@FormalChem/maintainers`)**: Stewards responsible for repository integrity, governance, release management, CI and verification scripts, hash-locked statement protection, and final merge decisions for protected areas. During early growth stages, Core Reviewers and Maintainers may overlap until domain rosters expand.

### 2.2 Domain Working Groups

Technical review and long-term curation are organized into four Domain Working Groups aligned with the repository's four scientific presentation layers (see [`docs/architecture.md`](docs/architecture.md) and [`docs/domains/README.md`](docs/domains/README.md)):

| Working Group | Covered Namespaces |
|---|---|
| **WG-1: Mathematical & Systems Foundations** | `Foundations`, `Dynamics`, `Composition`, `Megatheorems`, `Meta` |
| **WG-2: Core Physical & Theoretical Chemistry** | `Structure`, `QuantumChemistry`, `Thermodynamics`, `StatisticalMechanics`, `Kinetics`, `SpectroscopyAndPhotochemistry` |
| **WG-3: Chemical Subdisciplines & Computation** | `OrganicAndInorganic`, `AnalyticalChemistry`, `Biochemistry`, `NuclearAndRadiochemistry`, `ComputationalChemistry` |
| **WG-4: Materials, Interfaces & Applied Chemistry** | `SurfaceAndCatalysis`, `Electrochemistry`, `MaterialsAndSolidState`, `PolymerAndSoftMatter`, `ChemicalEngineering`, `EnvironmentalAndGeochemistry` |

Each Working Group advises on shared abstractions, premise consolidation, naming consistency, and promotion readiness within its domains.

### 2.3 Maintainer Appointment and Stepping Down

- New Core Reviewers or Maintainers are nominated by an existing Maintainer based on sustained, high-integrity contributions (proof engineering, semantic auditing, or tooling stewardship) and confirmed under the Tier 3 decision process in [`DECISION_MAKING.md`](DECISION_MAKING.md).
- Any Maintainer or Core Reviewer may step down or move to emeritus status at any time by notifying the maintainer group. Inactive maintainers (no repository activity for 12 consecutive months without notice) may be transitioned to emeritus status following a public notice period.

---

## 3. Three-Zone Ownership Model and `v0.4` → `v0.5` Evolution

FormalChem governs all research, incubation, and stable library code within a single repository using a **three-zone ownership boundary** (declared in [`formalchem.toml`](formalchem.toml) and enforced by repository CI and branch-protection rules).

> **Transitional State (`v0.4` → `v0.5`)**: In the current `v0.4` repository layout, all verified core library modules reside under the single root `ChemPaperLib/`, and `formalization.yaml` declares `core_library: ChemPaperLib`. In `v0.5`, the core library splits into two unidirectional layers—the audited, linter-clean stable core **`Chemlib/`** (default package target) and the high-throughput incubation layer **`ChemlibAlpha/`**—while keeping `Papers/`, `Conjectures/`, and `ComparatorChallenges/` as top-level research directories. Until that split lands, `ChemPaperLib/` acts as the transitional core directory, and all governance rules below apply proactively to new contributions and upcoming promotions.

### Zone 1 — Maintainer-Governed Specifications, Governance, and Infrastructure

- **Paths**: `GOVERNANCE.md`, `DECISION_MAKING.md`, `formalchem.toml`, `roadmap/`, `review/`, `.github/`, `scripts/`, `lakefile.toml`, `lake-manifest.json`, `lean-toolchain`, `scripts/statement_hashes.json`, the megatheorem registry (`ChemPaperLib/Megatheorems/registry.yaml`, migrating to `Chemlib/Megatheorems/registry.yaml` in `v0.5`), and future namespace migration maps (`catalog/v05_*_map.json`).
- **Write and merge authority**: Changes require explicit human Maintainer review and merge. Automated contributors may propose changes via pull requests, never self-merge them.
- **Rationale**: Separating specification, rubric, and verification-harness ownership from proof generation prevents circular self-approval and protects the trusted computing base of the repository.

### Zone 2 — Audited Stable Core (`Chemlib/`, transitioning from audited `ChemPaperLib/`)

- **Paths**: `Chemlib/` (and `Chemlib.lean`) once established in `v0.5`; during `v0.4`, modules in `ChemPaperLib/` designated for core promotion.
- **Role**: Provides the lean, reusable, cross-domain Lean 4 chemistry library shipped as the default package target.
- **Write and merge authority**: Open to pull requests from any contributor (human or AI-assisted), subject to Core Reviewer / Working Group review and all seven promotion criteria in Section 4.
- **Import invariant**: Strictly downward-closed. `Chemlib/` **must never** import `ChemlibAlpha/`, `Papers/`, `Conjectures/`, `ComparatorChallenges/`, or vendored persistence libraries, and must never use bare `import Mathlib`.

### Zone 3 — High-Throughput Incubation and Frontier Research

- **Paths**: `ChemlibAlpha/` (from `v0.5` onward), `Papers/`, `Conjectures/`, and `ComparatorChallenges/`.
- **Role**: Enables rapid formalization of new chemical domains, paper suites, open conjectures, and minimal-import comparator challenges without bottlenecking on core-API stabilization.
- **Write and merge authority**: Open to frequent human and AI-assisted contributions, gated by automated CI (`scripts/check_repo.py`, kernel axiom auditing, public hygiene, statement hash locks) and adversarial rubric review ([`review/README.md`](review/README.md)).
- **Protected statement exception**: Hash-locked statement files (`Conjectures/*.lean`, `Conjectures/*/Statement.lean`, `ComparatorChallenges/*.lean`, `Papers/*/Statement.lean`) remain protected under Zone 1 review rules whenever their content changes; proof-only changes that leave locked statements untouched remain in Zone 3.
- **Import invariant**: `ChemlibAlpha/` may import `Chemlib/` and `ChemlibAlpha/`, but **must never** import `Papers/`, `Conjectures/`, or `ComparatorChallenges/`.

---

## 4. Promotion Criteria: `ChemlibAlpha` → `Chemlib`

No module may enter or remain in `Chemlib/` unless it satisfies **all seven hard requirements** simultaneously. Partial compliance keeps the module in `ChemlibAlpha/`.

1. **Independent Dual-Blind Semantic Audit (Zero `needs_revision`, Zero `stale`)**
   - The module has a current, append-only audit record in [`docs/SEMANTIC_AUDIT.md`](docs/SEMANTIC_AUDIT.md) produced by **two independent heterogeneous model families** operating in clean-room sessions without cross-reading and without author history (additional human domain-expert review is encouraged and may supplement, but does not waive, the two-model-family dual-blind audit requirement for `Chemlib/` promotion).
   - The conservative joint verdict is `verified_faithful` or `verified_with_caveats`, with **zero** unresolved `needs_revision` findings and **zero** `stale` watched-file or declaration-set drift.

2. **Zero Forbidden Constructs and Standard Axioms Only**
   - Zero occurrences of `sorry`, `admit`, `axiom`, `unsafe`, `implemented_by`, `native_decide`, `import all`, `@[csimp]`, or `@[extern]` (outside audited megatheorem entries where explicitly registered, none of which are active by default).
   - Every registered declaration compiles as a genuine `theorem` inside its declared defining module and passes kernel axiom inspection (`scripts/verify_axioms.sh`) under `standard_only` (`propext`, `Classical.choice`, `Quot.sound`).

3. **Downward Closure and Unidirectional Imports**
   - Every transitive internal dependency of the module also resides in `Chemlib/`.
   - Zero imports from `ChemlibAlpha/`, `Papers/`, `Conjectures/`, `ComparatorChallenges/`, or vendored persistence packages, and zero bare `import Mathlib`.

4. **Explicit Typed Physical Premises, Non-Vacuity Witness, and Five-Point `## ModelAssumptions` Docstring**
   - Every premise-bearing structure (`*Assumptions`, `*Hypotheses`, `*Premise`, `*Regularity`) declared in the module is accompanied by a same-file public zero-argument satisfiability witness proving the hypotheses are jointly non-vacuous.
   - The module header docstring (`/-! ... -/`) includes a complete `## ModelAssumptions` section documenting all five required points: (1) structure name and local/inherited fields, (2) encoded physical idealizations, (3) validity regime and dimensionless window, (4) failure modes when key premises are dropped, and (5) regime-independent algebraic/structural results (see [`docs/ASSUMPTION_LEDGER.md`](docs/ASSUMPTION_LEDGER.md)).

5. **First-Principles Honesty and Physical Faithfulness**
   - Target physical laws are derived from stated premises rather than encoded directly into a `def` or assumption field and mislabeled as derivations.
   - Empirical correlations and phenomenological models explicitly state their applicability window, unit conventions, and limitations; all five Stage 1 blocking rubrics in [`review/rubrics/`](review/README.md) pass without `block`.

6. **Mathlib Standard Linter Compliance (Zero Warnings)**
   - The module builds cleanly with `weak.linter.mathlibStandardSet = true`, `weak.linter.unusedVariables.analyzeTactics = true`, `weak.linter.style.longFile = 1500`, `weak.linter.style.longFileDefValue = 1500`, and `warningAsError = true`, and passes `lake lint` (`batteries/runLinter`).
   - Zero-import modules must be explicitly verified so that `weak.*` options cannot silently bypass linting.

7. **Full CI Green and Catalog Synchronization**
   - Full build, `scripts/check_repo.py` (with kernel axiom verification enabled), `scripts/docs_build.py --check`, and [`formalization.yaml`](formalization.yaml) metadata checks all pass cleanly on the promotion pull request.

### Demotion and Regression Policy

If a subsequent change introduces an unresolved `needs_revision` audit finding, violates downward closure, or breaks standard linter compliance in `Chemlib/`, maintainers may either block the PR or—if an existing defect is discovered post-merge—remediate it immediately or demote the affected module (together with any dependent modules) back to `ChemlibAlpha/` until all seven criteria are restored.

---

## 5. Open Contribution Principles and Conflict Resolution

- **Transparent public workflow**: All technical discussions, topic claims, semantic audits, and code reviews take place on public GitHub issues, discussions, and pull requests.
- **Attribution and upstream hygiene**: Contributions that adapt or vendor external Apache-2.0 or MIT libraries must follow the upstream evaluation and independent reproduction policy in [`ROADMAP.md`](roadmap/ROADMAP.md) and [`AI-POLICY.md`](docs/AI-POLICY.md), including pinned commit SHAs and attribution records.
- **Constructive scientific disagreement**: Disagreements over mathematical definitions, physical approximations, or API design are resolved on technical evidence—preferring concrete counterexamples, literature citations, and Lean kernel checks over authority. When consensus cannot be reached within a Working Group, the issue escalates to the Maintainers under [`DECISION_MAKING.md`](DECISION_MAKING.md).
- **Amendments**: Changes to this charter follow the Tier 3 governance process in [`DECISION_MAKING.md`](DECISION_MAKING.md).
