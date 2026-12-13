# Getting Started: Tiered Contributor Task Guide

> 中文版： [`zh-CN/GETTING_STARTED_TASKS.md`](zh-CN/GETTING_STARTED_TASKS.md)。英文页为准；两页在同一次提交内维护。

FormalChem has closed its Version 1 foundation catalog (**455** of the original **458** modules graduated into `ChemPaperLib/`, **3** marked out of scope, **0** active targets remaining) and now holds **525 proved entries** (**11,026** kernel-verified theorems under `standard_only` axioms with zero `sorry`, across **533** total registry entries in [`formalization.yaml`](../formalization.yaml)). That makes the next highest-leverage work **semantic review, assumption clarity, physical depth, Mathlib upstreaming, frontier suites, and build optimization**.

This guide organizes concrete, ready-to-claim tasks into **six tracks** by background and Lean experience so you can pick up a self-contained contribution in five minutes.

## Pick a track in 5 minutes

| Track | Best suited for | Lean required? | Typical first PR | Where to start |
|---|---|---|---|---|
| **[1. Semantic Fidelity Audits](#track-1--semantic-fidelity-audits)** | Chemists, physicists, reviewers | **None** | Append `SA-<entry_id>-v1` to [`SEMANTIC_AUDIT.md`](SEMANTIC_AUDIT.md) | Pick one of the 18 pending Tier-0 entries below |
| **[2. `## ModelAssumptions` Docstrings & Blueprints](#track-2---modelassumptions-module-docstrings--blueprint-proposals)** | Chemists, students, Lean newcomers | Minimal (docstring / Markdown) | Add 5-point `## ModelAssumptions` to 1–3 modules or open a blueprint issue | Browse [`ASSUMPTION_LEDGER.md`](ASSUMPTION_LEDGER.md) §4 |
| **[3. Lean 4 Modules & Cross-Layer Bridges](#track-3--starter-to-advanced-lean-4-modules--cross-layer-bridges)** | Lean 4 / Mathlib users | Starter to advanced | Migrate a premise record onto `Foundations/Premises.lean`, add a falsification window, or prove a deeper reduction | [`ASSUMPTION_LEDGER.md`](ASSUMPTION_LEDGER.md) §3.4 & §6 |
| **[4. Upstreaming Math Lemmas to Mathlib](#track-4--upstreaming-general-math-lemmas-to-mathlib)** | Mathlib contributors | Intermediate | Extract 1 of the 5 pure-math gaps into a Mathlib PR (or evaluate 2 dimensional-analysis wrappers on Zulip) | [`ChemPaperLib/Foundations/`](../ChemPaperLib/Foundations/) |
| **[5. Frontier Papers, Conjectures & Comparators](#track-5--frontier-papers-conjectures--comparator-challenges)** | Researchers & advanced Lean users | Intermediate to advanced | Prove a comparator challenge, audit an open conjecture, or graduate a `Papers/<Slug>/` suite | [`ComparatorChallenges/`](../ComparatorChallenges/README.md) & [`Conjectures/`](../Conjectures/README.md) |
| **[6. Maintenance, Build Performance & Tooling](#track-6--maintenance-build-performance--tooling)** | Lean performance engineers, Python/docs maintainers | Optional (depends on task) | Speed up a Top-20 slow module, tighten a check in `scripts/`, or sync bilingual docs | [`verification.md`](verification.md#build-profiling-ef2fd1a0-baseline) |

## Unified contributor workflow

Every contribution—whether from core maintainers, external domain scientists, Lean users, or automated and AI-assisted contributors—follows the **exact same public issue, pull request, independent review, and CI workflow** documented in [`CONTRIBUTING.md`](../CONTRIBUTING.md) and [`AI-POLICY.md`](../AI-POLICY.md). There are no privileged shortcuts outside the public repository rules:

1. **Claim or scope in an issue or discussion first** (matching [`CONTRIBUTING.md`](../CONTRIBUTING.md#workflow)) so two contributors do not duplicate work and assumptions are agreed before heavy proof writing.
2. **Keep changes focused and verifiable**—zero `sorry`, zero unauthorized `axiom`, targeted `import Mathlib.*` imports inside `ChemPaperLib/`, and updated bilingual documentation where applicable.
3. **Run the full local check before opening a PR**:
   ```bash
   bash scripts/build_all.sh
   python3 -B scripts/check_repo.py
   ```
   Use `python3 -B scripts/check_repo.py --skip-axioms` for fast static iteration, then run the full axiom-enabled pass before requesting review.

---

## Track 1 — Semantic Fidelity Audits

**Lean required: None.** Lean's kernel certifies that a proof inhabits a type, not that the type faithfully matches the intended chemistry or physics. Independent semantic review closes that gap and is often the fastest way for a chemist or physicist to improve FormalChem.

### What to audit

- **Tier-0 queue (18 never-audited `pending` + 4 `stale` refresh candidates).** In the `cd20baed` snapshot recorded in [`SEMANTIC_AUDIT.md`](SEMANTIC_AUDIT.md), **20 of 39** Tier-0 entries passed dual-model audit (with 1 flagged `needs_revision` on `M4-W1-SpinHalf`). Evaluated against current `HEAD` under the registry's `watched_files` rule, **16 of 39** remain `current` passing, **4** (`M2-GibbsPhaseRule`, `M4-W2-HammettEquation`, `M3-Chromatography`, `M4-W5-HenryLaw`) are `stale` solely because `docs/domains.md` changed (all four have zero `verified_declarations` drift and are ready for quick `v2` refresh), **1** (`M4-W1-SpinHalf`) awaits a `v2` re-audit after its catalog-title fix, and the **18 `pending`** Tier-0 entries below have never been audited and are ready to claim:

| # | Entry ID | Group | Domain | Path | Decls |
|---:|---|---|---|---|---:|
| 1 | `M2-GibbsDuhem` | Group A (Hub) | `Thermodynamics` | [`ChemPaperLib/Thermodynamics/GibbsDuhem.lean`](../ChemPaperLib/Thermodynamics/GibbsDuhem.lean) | 7 |
| 2 | `M2-Stoichiometry` | Group A (Hub) | `Foundations` | [`ChemPaperLib/Foundations/Stoichiometry.lean`](../ChemPaperLib/Foundations/Stoichiometry.lean) | 15 |
| 3 | `M4-W5-MicrocanonicalEnsemble` | Group A (Hub) | `StatisticalMechanics` | [`ChemPaperLib/StatisticalMechanics/MicrocanonicalEnsemble.lean`](../ChemPaperLib/StatisticalMechanics/MicrocanonicalEnsemble.lean) | 16 |
| 4 | `Conjecture-LJ8-GlobalOptimality` | Group B (Companion Paper) | `Structure` | [`Conjectures/LJ8GlobalMin`](../Conjectures/LJ8GlobalMin/) | 78 |
| 5 | `Conjecture-Be-IonizationBound` | Group B (Companion Paper) | `QuantumChemistry` | [`Conjectures/BeIonization`](../Conjectures/BeIonization/) | 23 |
| 6 | `Conjecture-Muller-AtomicQ2-PowerThreshold` | Group B (Companion Paper) | `QuantumChemistry` | [`Conjectures/MullerQ2Atomic`](../Conjectures/MullerQ2Atomic/) | 149 |
| 7 | `Conjecture-2DLJ5to7-GlobalOptimality` | Group B (Companion Paper) | `Structure` | [`Conjectures/MorseAnd2DLJ`](../Conjectures/MorseAnd2DLJ/) | 106 |
| 8 | `Conjecture-CatalysisHopf-ERK` | Group B (Companion Paper) | `Kinetics` | [`Conjectures/CatalysisHopfERK`](../Conjectures/CatalysisHopfERK/) | 102 |
| 9 | `Conjecture-PhaseEq-NRTL-Wilson` | Group B (Companion Paper) | `Thermodynamics` | [`Conjectures/PhaseEqThermo`](../Conjectures/PhaseEqThermo/) | 106 |
| 10 | `Conjecture-FancherHorowitz-TUR` | Group B (Companion Paper) | `StatisticalMechanics` | [`Conjectures/FancherHorowitz`](../Conjectures/FancherHorowitz/) | 63 |
| 11 | `Conjecture-Mohar-MedianEigenvalues` | Group B (Companion Paper) | `Structure` | [`Conjectures/Mohar`](../Conjectures/Mohar/) | 64 |
| 12 | `M5-W34-ClapeyronEquation` | Group C (Physical Law) | `Thermodynamics` | [`ChemPaperLib/Thermodynamics/ClapeyronEquation.lean`](../ChemPaperLib/Thermodynamics/ClapeyronEquation.lean) | 15 |
| 13 | `M5-W34-VanTHoffEquation` | Group C (Physical Law) | `Thermodynamics` | [`ChemPaperLib/Thermodynamics/VanTHoffEquation.lean`](../ChemPaperLib/Thermodynamics/VanTHoffEquation.lean) | 13 |
| 14 | `M4-W5-DulongPetit` | Group C (Physical Law) | `MaterialsAndSolidState` | [`ChemPaperLib/MaterialsAndSolidState/DulongPetit.lean`](../ChemPaperLib/MaterialsAndSolidState/DulongPetit.lean) | 16 |
| 15 | `M4-W10-OsmoticVirial` | Group C (Physical Law) | `PolymerAndSoftMatter` | [`ChemPaperLib/PolymerAndSoftMatter/OsmoticVirial.lean`](../ChemPaperLib/PolymerAndSoftMatter/OsmoticVirial.lean) | 16 |
| 16 | `M3-FloryHuggins` | Group C (Physical Law) | `PolymerAndSoftMatter` | [`ChemPaperLib/PolymerAndSoftMatter/FloryHuggins.lean`](../ChemPaperLib/PolymerAndSoftMatter/FloryHuggins.lean) | 24 |
| 17 | `M4-W16-TransitionStateTheory` | Group C (Physical Law) | `Kinetics` | [`ChemPaperLib/Kinetics/TransitionStateTheory.lean`](../ChemPaperLib/Kinetics/TransitionStateTheory.lean) | 15 |
| 18 | `M5-W33-DetailedBalance` | Group C (Physical Law) | `Kinetics` | [`ChemPaperLib/Kinetics/DetailedBalance.lean`](../ChemPaperLib/Kinetics/DetailedBalance.lean) | 19 |

- **Tier-1 queue.** All **7 `Papers/` suites** (`DeficiencyTheory`, `ComplexBalancedGAC`, `ElectrocatalysisHER_OER`, `FrumkinMultistationarity`, `ElectrocatalysisScalingWall`, `NonIdealCRNT`, and `NH3SynthesisMechanisms`) plus any unaudited core library module in [`domains.md`](domains.md).

### The 4-item semantic audit checklist

For every registered declaration in the target entry (`verified_declarations` in [`formalization.yaml`](../formalization.yaml)), evaluate four items against primary literature:

1. **`checks.symbol`** — Do the Lean definitions, signs, prefactors, units, indices, and theorem statements match the standard chemical/physical formulation symbol for symbol?
2. **`checks.premises`** — Are all physical assumptions explicit, satisfiable (non-vacuous), and actually needed? Give concrete counterexamples showing what breaks when a key premise is dropped.
3. **`checks.strength`** — Does the strength of the proved conclusion match both its premises and its catalog/prose summary (no silent overclaiming, such as calling a surjection a bijection or asserting convergence when only a predicate is defined)?
4. **`boundaries`** — State the encoded idealizations, excluded physical effects, unit conventions (such as $k_B = 1$ or $\hbar = 1$), and any Lean totalization edge cases (such as `Real.log 0 = 0` or `x / 0 = 0`).

### How to submit an audit

1. Open an issue or discussion naming the entry ID you are claiming (consistent with the unified contributor workflow above).
2. Follow the exact record schema in [`SEMANTIC_AUDIT.md`](SEMANTIC_AUDIT.md) and **append** a new section `### SA-<entry_id>-v1` (or `v2` for a refresh/re-audit; records are strictly append-only and existing records are never edited in place). To count toward the Tier-0 `current` passing numerator, an entry requires **two independent blind reviews** (each independent verdict recorded verbatim, with the conservative stricter joint `verdict`), `scope: full_registered_decls`, `watched_files`, `audited_commit`, the full `audited_declarations` list copied verbatim from `formalization.yaml`, your 4 checklist paragraphs, primary references, the reproducible `scripts/verify_axioms.sh` command, and an updated top-of-file coverage summary snapshot. (A single independent reviewer may still open an issue or draft PR for a second independent reviewer to complete.)
3. Mirror the update in [`docs/zh-CN/SEMANTIC_AUDIT.md`](zh-CN/SEMANTIC_AUDIT.md) in the same commit (or note in the PR if you need translation help).
4. If you discover a statement or wording defect, open an issue with the concrete mismatch and mark the audit verdict `needs_revision`.

---

## Track 2 — `## ModelAssumptions` Module Docstrings & Blueprint Proposals

**Lean required: Low.** Editing a module docstring (`/-! ... -/`) requires no proof engineering, and drafting a module blueprint requires only clear chemistry and mathematics.

### Complete the remaining `## ModelAssumptions` sections (220 modules remaining)

Across `ChemPaperLib/`, **320 modules** declare **337 premise-bearing structures**. All **337 / 337 (100%)** already carry a same-file public zero-binder satisfiability witness, and **100 / 320 (31.3%)** carry a structured `## ModelAssumptions` docstring section—leaving **220 premise-bearing modules** across all 20 domains that still need one.

Pick any domain in [`ASSUMPTION_LEDGER.md`](ASSUMPTION_LEDGER.md) §4, inspect the module's premise structure and registered theorems, and add a `## ModelAssumptions` subsection in the module's top-level `/-! ... -/` docstring covering all **five required points** (see [`CONTRIBUTING.md`](../CONTRIBUTING.md#conventions)):

1. **Premise structure name and field summary** (listing local fields and any inherited shared-base fields).
2. **Physical idealizations encoded** (e.g., ideal gas, mean-field lateral interactions, zero electronic coupling, steady-state balance).
3. **Validity regime and dimensionless window** (where an independent dimensionless parameter exists; otherwise state why none exists).
4. **Failure modes**—what breaks when each key premise is violated.
5. **Regime-independent results**—which algebraic or structural theorems in the module remain valid outside the physical regime.

Recompile the modified module with `lake build <Module>` and run `python3 -B scripts/check_repo.py --skip-axioms` before opening a PR.

### Propose new chemistry modules or regime blueprints

Because the Version 1 foundation catalog is closed (**0** active targets), new foundation work begins with a blueprint:

- Open a GitHub issue proposing a new module, a higher-fidelity regime extension (for example, non-ideal activity models, quantum corrections, or transport couplings), or an open-problem blueprint.
- State the target domain, primary textbook or journal reference, 3–5 concrete target theorems, and the exact `ModelAssumptions` boundary **before** writing Lean proofs. See [`catalog/README.md`](../catalog/README.md) for the catalog schema and [`CONTRIBUTING.md`](../CONTRIBUTING.md#two-participation-paths-foundation-and-problem) for the distinction between known theorems (**Foundation**) and genuinely open questions (**Problem**).

---

## Track 3 — Starter-to-Advanced Lean 4 Modules & Cross-Layer Bridges

**Lean required: Starter to advanced.**

### Starter Lean 4 tasks

1. **Shared-premise `extends` migrations onto [`ChemPaperLib/Foundations/Premises.lean`](../ChemPaperLib/Foundations/Premises.lean).**
   - `Foundations/Premises.lean` provides `PositiveTemperature`, `GasConstant`, `BoltzmannConstant`, `FaradayConstant`, `PlanckConstant`, and `ThermalState`. Currently **37** model structures inherit from it.
   - For the next batch of shared-premise migrations, inspect [`ASSUMPTION_LEDGER.md`](ASSUMPTION_LEDGER.md) §6 (starting with `Electrochemistry/DonnanEquilibrium`, currently marked `registered`) and §4 for remaining `ModelAssumptions` records that redeclare local `T`, `R`, `kB`, `F`, or `h` alongside positivity proofs.
   - **Contract:** preserve all public theorem types and names identically (add compatibility projection aliases if existing code expects names such as `temperature_pos` or `gas_pos`), update the local/inherited field accounting in [`ASSUMPTION_LEDGER.md`](ASSUMPTION_LEDGER.md), and verify zero `sorry` under `standard_only`.
2. **Concrete counterexample and regime-boundary witnesses.**
   - Formalize explicit finite counterexamples showing that dropping a Tier-2 model premise (such as an ideal-solution activity assumption, a dilute-gas limit, a mean-field closure, or detailed balance) falsifies a module's main conclusion.
3. **Extend [`ChemPaperLib/Composition/ExperimentalFalsification.lean`](../ChemPaperLib/Composition/ExperimentalFalsification.lean).**
   - This module defines `DeviationBound`, `MonotoneWindow`, and `AntitoneWindow` with generic forward-envelope, falsification, and continuous-realizability theorems, currently instantiated for **Arrhenius, Nernst, Langmuir, and Henry** laws.
   - Add forward-envelope and falsification instantiations for additional monotone or antitone laws across `ChemPaperLib/` (for instance, van 't Hoff, Clausius–Clapeyron, Michaelis–Menten saturation, Debye–Hückel limiting slopes, or BET low-pressure windows) without hardcoding external datasets.

### Advanced Lean 4 tasks: deeper physical reductions

[`ASSUMPTION_LEDGER.md`](ASSUMPTION_LEDGER.md) §3.4 documents the exact proved starting points, proved endpoints, and remaining deeper gaps across cross-layer reductions. High-value targets include:

- **Discrete lattice osmotic pressure** (extending `PolymerAndSoftMatter/OsmoticVirial.lean` + `Composition/MicroMacroBridges.lean`): derive finite-particle osmotic pressure differences directly from the discrete grand-canonical lattice partition sum without passing through the continuum derivative or thermodynamic-limit free energy.
- **Bogoliubov variational bound for finite lattices** (extending `StatisticalMechanics/MeanFieldMagnetization.lean`): prove the finite-lattice Bogoliubov free-energy upper bound connecting the exact interacting Hamiltonian to the trial mean-field free energy.
- **Multidimensional RRKM saddle-point integrals** (extending `Kinetics/RRKMRate.lean`): generalize the microcanonical-to-thermal rate cancellation beyond a single reaction coordinate.
- **Beyond mean-field surface desorption** (extending `SurfaceAndCatalysis/ThermalDesorption.lean` + `PolanyiWigner.lean`): model correlated pair occupancies beyond mean-field $\theta^2$ and coverage-dependent desorption activation energy.
- **PDE-level chromatographic dispersion** (extending `AnalyticalChemistry/VanDeemterDerivation.lean`): derive longitudinal-diffusion and mass-transfer variances from the 1D advection–diffusion–sorption PDE (Giddings / Aris–Taylor).
- **Electronic-structure / beyond-first-shell foundations** (extending `OrganicAndInorganic/HammettMicroscopic.lean` or `GraphGroupAdditivity.lean`): connect substituent parameters or group increments to explicit many-electron or steric/ring-strain models.

---

## Track 4 — Upstreaming General Math Lemmas to Mathlib

**Lean required: Intermediate (Mathlib conventions).**

Several foundational theorems in [`ChemPaperLib/Foundations/`](../ChemPaperLib/Foundations/) are pure mathematics with zero chemistry dependencies. Candidates #1–#5 below fill genuine gaps absent from pinned Mathlib `v4.36.0` (`fc4f59e5`), while #6–#7 are domain-packaged dimensional-analysis wrappers built over Mathlib's rank–nullity and span APIs that should first be evaluated for upstream API demand on Zulip before opening a PR:

| # | FormalChem file | Verified declaration(s) | Scope & upstreaming notes |
|---:|---|---|---|
| 1 | [`ChemPaperLib/Foundations/CauchyBinet.lean`](../ChemPaperLib/Foundations/CauchyBinet.lean) | `CauchyBinet.cauchyBinet` | Rectangular Cauchy–Binet determinant identity (~35 lines core, ~65 lines with Gram determinant corollaries); zero internal library dependencies. |
| 2 | [`ChemPaperLib/Foundations/HoffmanWielandt.lean`](../ChemPaperLib/Foundations/HoffmanWielandt.lean) | `HoffmanWielandt.doublyStochastic_maximum` (with `doublyStochastic_rearrangement`) | Compact (~35 lines) doubly-stochastic convex-combination extension combining Mathlib's Birkhoff–von Neumann theorem and permutation rearrangement inequality; slice does not depend on `WeylInequalities`. |
| 3 | [`ChemPaperLib/Foundations/Gershgorin.lean`](../ChemPaperLib/Foundations/Gershgorin.lean) | `Gershgorin.separated_row_discs_count`, `Gershgorin.separated_col_discs_count`, `Gershgorin.real_symm_posDef_of_strict_dominant` | Second Gershgorin eigenvalue-counting theorem via off-diagonal homotopy and positive definiteness of strictly diagonally dominant real symmetric matrices **with positive diagonal entries** (`∑_{j≠i} \|Aᵢⱼ\| < Aᵢᵢ`, since `[-1]` is strictly diagonally dominant without being positive definite; splits cleanly into 2 PRs; strip compartmental kinetics section). |
| 4 | [`ChemPaperLib/Foundations/Majorization.lean`](../ChemPaperLib/Foundations/Majorization.lean) | `Majorization.reachable_of_majorizes` | Hardy–Littlewood–Pólya T-transform reachability, Schur convexity, and Karamata's inequality (~280 lines); directly advances the `## TODO` in Mathlib's `Analysis/Convex/Birkhoff.lean`. |
| 5 | [`ChemPaperLib/Foundations/MotzkinTransposition.lean`](../ChemPaperLib/Foundations/MotzkinTransposition.lean) | `MotzkinTransposition.motzkin_transposition` | Matrix Motzkin transposition theorem (paired with `Farkas.farkas_le` and Gordan/Tucker/Stiemke corollaries; ~250–350 lines; Mathlib currently has only geometric cone separation). |
| 6 | [`ChemPaperLib/Foundations/DimensionalAnalysis.lean`](../ChemPaperLib/Foundations/DimensionalAnalysis.lean) | `DimensionalAnalysis.piGroupCount_eq` | *To evaluate for upstream API demand:* Buckingham $\pi$ group count `n - D.rank` (derived directly from Mathlib's `LinearMap.finrank_range_add_finrank_ker`); generalize `ℚ` to `[Field K]` and assess bundling with candidate #7 if a general dimensional-kernel API is desired upstream. |
| 7 | [`ChemPaperLib/Foundations/DimensionalAnalysis.lean`](../ChemPaperLib/Foundations/DimensionalAnalysis.lean) | `DimensionalAnalysis.isDimensionless_iff_mem_span` | *To evaluate for upstream API demand:* dimensionless-subspace span characterization (derived via `Submodule.mem_span_range_iff_exists_fun`); assess together with candidate #6 as a compact matrix-kernel reparameterization API (~150–200 lines). |

> **Already in Mathlib `v4.36.0` (excluded from upstreaming):** `SchurComplement.block_ldu` (already covered by `Matrix.fromBlocks_eq_of_invertible₁₁` / `fromBlocks_eq_of_invertible₂₂` in Mathlib's `LinearAlgebra/Matrix/SchurComplement.lean`) and `Gershgorin.eigenvalue_mem_col_disc` (one-line transpose corollary of Mathlib's `eigenvalue_mem_ball` in `LinearAlgebra/Matrix/Gershgorin.lean`).

### Upstreaming checklist

- Strip `ModelAssumptions`, `modelAssumptions_nonempty`, and chemistry-specific application sections before opening a Mathlib PR.
- Generalize concrete types (`Fin m`, `ℚ`, `ℝ`) to Mathlib conventions (`[Fintype n] [DecidableEq n]`, `[CommRing R]`, `[Field K] [LinearOrder K] [IsStrictOrderedRing K]`) where natural, and keep imports minimal.
- Do **not** alter existing `ChemPaperLib.Foundations.*` public signatures locally until an upstream PR is merged and FormalChem explicitly upgrades its pinned Mathlib version.

---

## Track 5 — Frontier Papers, Conjectures & Comparator Challenges

**Lean required: Intermediate to advanced.**

1. **Formalized paper or standard-model suites (`Papers/<Slug>/`).**
   - Contribute a self-contained zero-`sorry` formalization of one published paper or one standard chemical model (see [`Papers/NH3SynthesisMechanisms/README.md`](../Papers/NH3SynthesisMechanisms/README.md) as a recent example).
   - Provide a dedicated `Papers/<Slug>/Statement.lean` (registered and SHA-256 hash-locked in [`scripts/statement_hashes.json`](../scripts/statement_hashes.json)) and a `README.md` mapping every source theorem to its Lean declaration—and stating plainly what is **not** formalized.
2. **Conjectures (`Conjectures/`).**
   - Propose a genuinely open chemical/mathematical problem (`status: statement_audited`, backed by primary literature and independent semantic review) or prove/disprove an existing open target such as [`Conjectures/SquareLatticeSAW.lean`](../Conjectures/SquareLatticeSAW.lean) (`CONJ-SquareLatticeSAW`).
3. **Comparator challenges (`ComparatorChallenges/`).**
   - Submit an independent, minimal-import re-proof of any of the **7 open `statement_audited` targets** in [`ComparatorChallenges/`](../ComparatorChallenges/README.md) (Brillouin stationarity, Coulson–Rushbrooke pairing, Flory–Huggins spinodal, Gale–Nikaido injectivity, Nernst–Planck equilibrium, 1D Ising correlation, and Onsager reciprocity) without modifying the hash-locked statement file.

### Two-stage exploration model

For larger or exploratory research programs, FormalChem follows a **two-stage model**:

1. **Explore downstream first.** Create a downstream Lake project that imports only the needed domain aggregate entry modules (for example `import ChemPaperLib.Kinetics` or `import ChemPaperLib.SurfaceAndCatalysis`; see [`architecture.md`](architecture.md)) so exploratory scripts, conjectures, and numerical/symbolic search iterate freely without coupling to `FormalChem`'s CI.
2. **Upstream and graduate.** Extract clean, reusable lemmas into `ChemPaperLib/<Domain>/`, and graduate stabilized zero-`sorry`, `standard_only` theorem suites into `Conjectures/` or `Papers/` once their statements pass independent semantic review.

---

## Track 6 — Maintenance, Build Performance & Tooling

**Lean required: Optional (depends on subtask).**

1. **Build performance optimization.**
   - [`verification.md`](verification.md#build-profiling-ef2fd1a0-baseline) publishes single-process wall-time and peak-RSS profiling for all 513 leaf modules at baseline `ef2fd1a0` (3,451.50 s cumulative sequential build time). The Top-20 slowest modules account for **18.7%** (645.54 s) of total sequential build time, led by:
     - [`ChemPaperLib/QuantumChemistry/JahnTeller.lean`](../ChemPaperLib/QuantumChemistry/JahnTeller.lean) — **80.58 s**, 5,425.6 MiB (`decide` tactic hotspot, 26.7 s);
     - [`ChemPaperLib/Structure/StereoisomerCounting.lean`](../ChemPaperLib/Structure/StereoisomerCounting.lean) — **79.03 s**, 5,922.7 MiB (`type checking` hotspot, 57.9 s);
     - [`ChemPaperLib/Dynamics/HopfBifurcation.lean`](../ChemPaperLib/Dynamics/HopfBifurcation.lean) — **43.33 s** (`tactic execution` / `funPropTac`);
     - [`ChemPaperLib/Dynamics/CenterManifold.lean`](../ChemPaperLib/Dynamics/CenterManifold.lean) — **42.19 s** (`refine` tactic, 11 s);
     - [`ChemPaperLib/Composition/PassiveNetworks.lean`](../ChemPaperLib/Composition/PassiveNetworks.lean) — **37.42 s** (`simp`, 15.4 s);
     - [`ChemPaperLib/StatisticalMechanics/HardSphereFluid.lean`](../ChemPaperLib/StatisticalMechanics/HardSphereFluid.lean) — **37.02 s** (`funPropTac`, 13.9 s).
   - Profile a target locally with `lake env lean -Dprofiler=true <file>`, replace slow tactics with cleaner algebraic or term proofs while keeping **every registered declaration signature and `standard_only` axiom profile unchanged**, and report before/after timings in your PR.
2. **Verification scripts & repository hygiene (`scripts/`).**
   - Discuss any new check or script change in an issue first. Keep [`scripts/check_repo.py`](../scripts/check_repo.py) reproducible and fail-closed, and add a corresponding fault-injection case in [`scripts/self_test_ci.py`](../scripts/self_test_ci.py) whenever adding a new rejection rule.
3. **Bilingual documentation parity.**
   - English pages are canonical and Chinese mirrors under `docs/zh-CN/` and `*.zh-CN.md` are maintained in the same commit. Improving clarity, fixing broken links, or keeping newly added domain entries synchronized across both languages is always welcome.
