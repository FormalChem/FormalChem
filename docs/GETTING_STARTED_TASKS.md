# Getting Started: Tiered Contributor Task Guide

> 中文版： [`zh-CN/GETTING_STARTED_TASKS.md`](zh-CN/GETTING_STARTED_TASKS.md)。英文页为准；两页在同一次提交内维护。

FormalChem has closed its Version 1 foundation catalog (**0** active targets remaining) and, following the split of the stable core into [`FormalChem/chemlib`](https://github.com/FormalChem/chemlib) and the research tracks into [`FormalChem/FormalChem-Research`](https://github.com/FormalChem/FormalChem-Research), holds **268 proved `core_library` entries** (**5,865** kernel-verified theorems under `standard_only` axioms with zero `sorry` across **309** native Lean 4.37.1 modules and **20** active chemistry domains (**21** registered namespaces in [`formalization.yaml`](../formalization.yaml): 20 active domains + `Meta`); 111 modules (2,082 registered theorems) were promoted to `chemlib` and retired locally—31 in `v0.21.0`, 30 in `v0.24.0`, 30 in `v0.25.0`, and 20 in `v0.27.0`). All **268 / 268 (100.0%)** entries currently carry passing dual-model independent semantic audits (**45** `verified_faithful`, **223** `verified_with_caveats`, **0** `needs_revision`, **0** unaudited, **0** `stale`). That makes the next highest-leverage work **upgrading `verified_with_caveats` entries, assumption clarity, physical depth, Mathlib upstreaming, frontier suites in `FormalChem-Research`, and build optimization**.

This guide organizes concrete, ready-to-claim tasks into **six tracks** by background and Lean experience so you can pick up a self-contained contribution in five minutes.

> **Contribution paths.** The machine-readable task board [`roadmap/open_tasks.yaml`](../roadmap/open_tasks.yaml) lists **11 open claimable tasks** (`TASK-36`–`TASK-47`; `TASK-42` and `TASK-43a` are completed): the earlier **35** tracked tasks (`TASK-1`–`TASK-35`, including `TASK-13` and `TASK-21`–`TASK-23`) are closed, and the current board targets remaining caveats, bridges, and module extensions. New contributions also start from the open directions below—new physics-fidelity modules, reducing the remaining **223** `verified_with_caveats` entries, upstream promotions to [`chemlib`](https://github.com/FormalChem/chemlib), and the ready Mathlib upstream drafts under [`roadmap/mathlib_upstream/`](../roadmap/mathlib_upstream/README.md). Scope and claim work by opening a GitHub Issue or discussion; the in-repo CLI under [`tools/worker/`](../tools/worker/README.md) remains available:
>
> ```bash
> uv tool install "git+https://github.com/FormalChem/FormalChem.git#subdirectory=tools/worker"
> # or, from a clone of this repository: pip install -e tools/worker
> formalchem doctor       # check the checkout and git, gh, python3, lake, lean
> formalchem status       # list open claimable task Issues and current claims
> formalchem review 123   # assemble the local Stage 1 blocking review prompt for PR #123
> ```
>
> Claims live in the Issue thread and are not a security boundary; conflicts are resolved manually in the Issue. See [`COORDINATION.md`](../COORDINATION.md) for the full collaboration contract and claim rules.

## Pick a track in 5 minutes

| Track | Best suited for | Lean required? | Typical first PR | Where to start |
|---|---|---|---|---|
| **[1. Semantic Fidelity Audits](#track-1--semantic-fidelity-audits)** | Chemists, physicists, reviewers | **None** | Upgrade one of the **223** `verified_with_caveats` entries to `verified_faithful` or audit a newly proposed `FormalChem/` module in [`SEMANTIC_AUDIT.md`](SEMANTIC_AUDIT.md) | Browse the **223** `verified_with_caveats` entries in [`SEMANTIC_AUDIT.md`](SEMANTIC_AUDIT.md) (currently **0** `needs_revision`, **0** unaudited) |
| **[2. `## Physical Scope` Docstrings & Blueprints](#track-2---physical-scope-module-docstrings--blueprint-proposals)** | Chemists, students, Lean newcomers | Minimal (docstring / Markdown) | Review or extend `## Physical Scope` docstrings (five-point format for premise-bearing modules) or open a blueprint issue | Browse [`ASSUMPTION_LEDGER.md`](ASSUMPTION_LEDGER.md) §4 |
| **[3. Lean 4 Modules & Cross-Layer Bridges](#track-3--starter-to-advanced-lean-4-modules--cross-layer-bridges)** | Lean 4 / Mathlib users | Starter to advanced | Migrate a premise record onto `Foundations/Premises.lean`, add a falsification window, or prove a deeper reduction | [`ASSUMPTION_LEDGER.md`](ASSUMPTION_LEDGER.md) §3.4 & §6 |
| **[4. Upstreaming Math Lemmas to Mathlib](#track-4--upstreaming-general-math-lemmas-to-mathlib)** | Mathlib contributors | Intermediate | Extract 1 of the 5 pure-math gaps into a Mathlib PR (or evaluate 2 dimensional-analysis wrappers on Zulip) | [`FormalChem/Foundations/`](../FormalChem/Foundations/) |
| **[5. Frontier Papers, Conjectures & Comparators](#track-5--frontier-papers-conjectures--comparator-challenges)** | Researchers & advanced Lean users | Intermediate to advanced | Prove a comparator challenge, audit an open conjecture, or graduate a paper suite — in the companion repo | [`FormalChem/FormalChem-Research`](https://github.com/FormalChem/FormalChem-Research) |
| **[6. Maintenance, Build Performance & Tooling](#track-6--maintenance-build-performance--tooling)** | Lean performance engineers, Python/docs maintainers | Optional (depends on task) | Speed up a Top-20 slow module, tighten a check in `scripts/`, or sync bilingual docs | [`verification.md`](verification.md#build-profiling-ef2fd1a0-baseline) |

## Unified contributor workflow

Every contribution—whether from core maintainers, external domain scientists, Lean users, or automated and AI-assisted contributors—follows the **exact same public issue, pull request, independent review, and CI workflow** documented in [`CONTRIBUTING.md`](../CONTRIBUTING.md) and [`AI-POLICY.md`](AI-POLICY.md). There are no privileged shortcuts outside the public repository rules:

1. **Claim or scope in an issue or discussion first** (matching [`start.md`](../start.md#3-choosing-and-claiming-work)) so two contributors do not duplicate work and assumptions are agreed before heavy proof writing.
2. **Keep changes focused and verifiable**—zero `sorry`, zero unauthorized `axiom`, targeted `import Mathlib.*` imports inside `FormalChem/`, and updated bilingual documentation where applicable.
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

- **Full core semantic audit coverage (268 / 268 = 100.0% entries; 5,865 / 5,865 = 100.0% declarations; 0 `stale`).** In [`SEMANTIC_AUDIT.md`](SEMANTIC_AUDIT.md), all **268 / 268 (100.0%)** core `proved` entries hold current independent dual-model blind semantic audits: **45** `verified_faithful`, **223** `verified_with_caveats`, **0** `needs_revision`, **0** unaudited, and **0** `stale`. Since PR #159 the active ledger carries `SA-BASELINE-COMPACT-v1` anchored at commit `588c7f89`; historical post-compaction carried, superseded, promoted, and `v1`–`v14` migration records are stored byte-for-byte in SHA-256-verified shards under `docs/audit_archive/`, while the full pre-compaction `v0.5.0`–`v0.19.0` history is archived at `588c7f89` (`git show 588c7f89:docs/SEMANTIC_AUDIT.md`).
- **Next open audit targets (0 `needs_revision`, 0 unaudited).** Focus new semantic-audit PRs on:
  1. Checking [`SEMANTIC_AUDIT.md`](SEMANTIC_AUDIT.md) — currently **0** open `needs_revision` items; if new items appear, resolve them and append dual-blind `v(n+1)` re-audits;
  2. Strengthening assumptions, docstrings, or proofs on any of the **223 `verified_with_caveats` `core_library` entries** in `FormalChem/` (listed in [`domains/README.md`](domains/README.md)) and re-auditing toward `verified_faithful`;
  3. Auditing newly proposed core modules upon admission.
- **Admission expectation for new suites.** Newly ingested frontier suites and flagship entries are expected to carry independent dual-blind semantic audit records upon admission so audit coverage does not regress as the catalog expands.

### The 4-item semantic audit checklist

For every registered declaration in the target entry (`verified_declarations` in [`formalization.yaml`](../formalization.yaml)), evaluate four items against primary literature:

1. **`checks.symbol`** — Do the Lean definitions, signs, prefactors, units, indices, and theorem statements match the standard chemical/physical formulation symbol for symbol?
2. **`checks.premises`** — Are all physical assumptions explicit, satisfiable (non-vacuous), and actually needed? Give concrete counterexamples showing what breaks when a key premise is dropped.
3. **`checks.strength`** — Does the strength of the proved conclusion match both its premises and its catalog/prose summary (no silent overclaiming, such as calling a surjection a bijection or asserting convergence when only a predicate is defined)?
4. **`boundaries`** — State the encoded idealizations, excluded physical effects, unit conventions (such as $k_B = 1$ or $\hbar = 1$), and any Lean totalization edge cases (such as `Real.log 0 = 0` or `x / 0 = 0`).

### How to submit an audit

1. Open an issue or discussion naming the entry ID you are claiming (consistent with the unified contributor workflow above).
2. Follow the exact record schema in [`SEMANTIC_AUDIT.md`](SEMANTIC_AUDIT.md) and **append** a new section `### SA-<entry_id>-v1` (or `v2` for a refresh/re-audit; records are strictly append-only and existing records are never edited in place). To count toward the `current` passing numerator, an entry requires **two independent blind reviews** (each independent verdict recorded verbatim, with the conservative stricter joint `verdict`), `scope: full_registered_decls`, `watched_files`, `audited_commit`, the full `audited_declarations` list copied verbatim from `formalization.yaml`, your 4 checklist paragraphs, primary references, the reproducible `scripts/verify_axioms.sh` command, and an updated top-of-file coverage summary snapshot. (A single independent reviewer may still open an issue or draft PR for a second independent reviewer to complete.)
3. Do not add YAML records to [`docs/zh-CN/SEMANTIC_AUDIT.md`](zh-CN/SEMANTIC_AUDIT.md); that Chinese overview contains no YAML blocks and its coverage summary is refreshed by `python3 -B scripts/docs_build.py`.
4. If you discover a statement or wording defect, open an issue with the concrete mismatch and mark the audit verdict `needs_revision`.

---

## Track 2 — `## Physical Scope` Module Docstrings & Blueprint Proposals

**Lean required: Low.** Editing a module docstring (`/-! ... -/`) requires no proof engineering, and drafting a module blueprint requires only clear chemistry and mathematics.

### `## Physical Scope` docstring coverage (complete: 306 / 306 modules)

Across the core library (`FormalChem/`), all **306 / 306 (100%)** library modules carry a `## Physical Scope` section inside their top-level `/-! ... -/` docstring. **81 modules** declare **101 local domain-semantic premise structures** (registered in `catalog/premise_structures.yaml`), and thirteen shared base structures—`PositiveTemperature`, `GasConstant`, `BoltzmannConstant`, `FaradayConstant`, `PlanckConstant`, the composite `ThermalState`, `PositiveVolume`, `PositivePressure`, `PositiveAmount`, `PositiveConcentration`, `PositiveActivity`, and the composites `FluidState` and `SolutionState`—live upstream in `Chemlib/Foundations/Premises.lean`. All **101 / 101 (100%)** local structures carry a same-file public zero-binder satisfiability witness and five-point `## Physical Scope` documentation.

Use [`ASSUMPTION_LEDGER.md`](ASSUMPTION_LEDGER.md) §4 to review a module's premise structure and registered theorems, and keep the `## Physical Scope` subsection in the module's top-level `/-! ... -/` docstring covering all **five required points** on premise-bearing modules (see [`start.md`](../start.md#4-hard-mathematical-and-physical-standards)):

1. **Premise structure name and field summary** (listing local fields and any inherited shared-base fields).
2. **Physical idealizations encoded** (e.g., ideal gas, mean-field lateral interactions, zero electronic coupling, steady-state balance).
3. **Validity regime and dimensionless window** (where an independent dimensionless parameter exists; otherwise state why none exists).
4. **Failure modes**—what breaks when each key premise is violated.
5. **Regime-independent results**—which algebraic or structural theorems in the module remain valid outside the physical regime.

Recompile the modified module with `lake build <Module>` and run `python3 -B scripts/check_repo.py --skip-axioms` before opening a PR.

### Propose new chemistry modules or regime blueprints

Because the Version 1 foundation catalog is closed (**0** active targets), new foundation work begins with a blueprint:

- Open a GitHub issue proposing a new module, a higher-fidelity regime extension (for example, non-ideal activity models, quantum corrections, or transport couplings), or an open-problem blueprint.
- State the target domain, primary textbook or journal reference, 3–5 concrete target theorems, and the exact domain-semantic premise structure and `## Physical Scope` boundary **before** writing Lean proofs. See [`catalog/README.md`](../catalog/README.md) for the catalog schema and [`start.md`](../start.md#3-choosing-and-claiming-work) for the distinction between known theorems (**Foundation**) and genuinely open questions (**Problem**).

---

## Track 3 — Starter-to-Advanced Lean 4 Modules & Cross-Layer Bridges

**Lean required: Starter to advanced.**

### Starter Lean 4 tasks

1. **Shared-premise `extends` migrations onto [`Chemlib/Foundations/Premises.lean`](https://github.com/FormalChem/chemlib/blob/v0.39.0/Chemlib/Foundations/Premises.lean).**
   - `Foundations/Premises.lean` provides `PositiveTemperature`, `GasConstant`, `BoltzmannConstant`, `FaradayConstant`, `PlanckConstant`, and `ThermalState`. Currently **18** local model structures inherit from it.
   - For the next set of shared-premise migrations, inspect [`ASSUMPTION_LEDGER.md`](ASSUMPTION_LEDGER.md) §6 and §4 for remaining domain-semantic premise structures that redeclare local `T`, `R`, `kB`, `F`, or `h` alongside positivity proofs.
   - **Contract:** preserve all public theorem types and names identically (add compatibility projection aliases if existing code expects names such as `temperature_pos` or `gas_pos`), update the local/inherited field accounting in [`ASSUMPTION_LEDGER.md`](ASSUMPTION_LEDGER.md), and verify zero `sorry` under `standard_only`.
2. **Concrete counterexample and regime-boundary witnesses.**
   - Formalize explicit finite counterexamples showing that dropping a Tier-2 model premise (such as an ideal-solution activity assumption, a dilute-gas limit, a mean-field closure, or detailed balance) falsifies a module's main conclusion.
3. **Extend [`FormalChem/Composition/ExperimentalFalsification.lean`](../FormalChem/Composition/ExperimentalFalsification.lean).**
   - This module defines `DeviationBound`, `MonotoneWindow`, and `AntitoneWindow` with generic forward-envelope, falsification, and continuous-realizability theorems, currently instantiated for **Arrhenius, Nernst, Langmuir, and Henry** laws.
   - Add forward-envelope and falsification instantiations for additional monotone or antitone laws across `FormalChem/` (for instance, van 't Hoff, Clausius–Clapeyron, Michaelis–Menten saturation, Debye–Hückel limiting slopes, or BET low-pressure windows) without hardcoding external datasets.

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

Several foundational theorems in [`FormalChem/Foundations/`](../FormalChem/Foundations/) are pure mathematics with zero chemistry dependencies. Three standalone upstream PR drafts are ready in [`roadmap/mathlib_upstream/`](../roadmap/mathlib_upstream/README.md) (Cauchy–Binet, Gershgorin, and Hoffman–Wielandt). Candidates #1–#5 below fill genuine gaps absent from pinned Mathlib `v4.36.0` (`fc4f59e5`), while #6–#7 are domain-packaged dimensional-analysis wrappers built over Mathlib's rank–nullity and span APIs that should first be evaluated for upstream API demand on Zulip before opening a PR:

| # | FormalChem file | Verified declaration(s) | Scope & upstreaming notes |
|---:|---|---|---|
| 1 | [`FormalChem/Foundations/CauchyBinet.lean`](../FormalChem/Foundations/CauchyBinet.lean) | `CauchyBinet.cauchyBinet` | Rectangular Cauchy–Binet determinant identity (~35 lines core, ~65 lines with Gram determinant corollaries); zero internal library dependencies. |
| 2 | [`FormalChem/Foundations/HoffmanWielandt.lean`](../FormalChem/Foundations/HoffmanWielandt.lean) | `HoffmanWielandt.doublyStochastic_maximum` (with `doublyStochastic_rearrangement`) | Compact (~35 lines) doubly-stochastic convex-combination extension combining Mathlib's Birkhoff–von Neumann theorem and permutation rearrangement inequality; slice does not depend on `WeylInequalities`. |
| 3 | [`FormalChem/Foundations/Gershgorin.lean`](../FormalChem/Foundations/Gershgorin.lean) | `Gershgorin.separated_row_discs_count`, `Gershgorin.separated_col_discs_count`, `Gershgorin.real_symm_posDef_of_strict_dominant` | Second Gershgorin eigenvalue-counting theorem via off-diagonal homotopy and positive definiteness of strictly diagonally dominant real symmetric matrices **with positive diagonal entries** (`∑_{j≠i} \|Aᵢⱼ\| < Aᵢᵢ`, since `[-1]` is strictly diagonally dominant without being positive definite; splits cleanly into 2 PRs; strip compartmental kinetics section). |
| 4 | [`FormalChem/Foundations/Majorization.lean`](../FormalChem/Foundations/Majorization.lean) | `Majorization.reachable_of_majorizes` | Hardy–Littlewood–Pólya T-transform reachability, Schur convexity, and Karamata's inequality (~280 lines); directly advances the `## TODO` in Mathlib's `Analysis/Convex/Birkhoff.lean`. |
| 5 | [`Chemlib/Foundations/MotzkinTransposition.lean`](https://github.com/FormalChem/chemlib/blob/v0.34.1/Chemlib/Foundations/MotzkinTransposition.lean) | `MotzkinTransposition.motzkin_transposition` | Matrix Motzkin transposition theorem (paired with `Farkas.farkas_le` and Gordan/Tucker/Stiemke corollaries; ~250–350 lines; Mathlib currently has only geometric cone separation). |
| 6 | [`FormalChem/Foundations/DimensionalAnalysis.lean`](../FormalChem/Foundations/DimensionalAnalysis.lean) | `DimensionalAnalysis.piGroupCount_eq` | *To evaluate for upstream API demand:* Buckingham $\pi$ group count `n - D.rank` (derived directly from Mathlib's `LinearMap.finrank_range_add_finrank_ker`); generalize `ℚ` to `[Field K]` and assess bundling with candidate #7 if a general dimensional-kernel API is desired upstream. |
| 7 | [`FormalChem/Foundations/DimensionalAnalysis.lean`](../FormalChem/Foundations/DimensionalAnalysis.lean) | `DimensionalAnalysis.isDimensionless_iff_mem_span` | *To evaluate for upstream API demand:* dimensionless-subspace span characterization (derived via `Submodule.mem_span_range_iff_exists_fun`); assess together with candidate #6 as a compact matrix-kernel reparameterization API (~150–200 lines). |

> **Already in Mathlib `v4.36.0` (excluded from upstreaming):** `SchurComplement.block_ldu` (already covered by `Matrix.fromBlocks_eq_of_invertible₁₁` / `fromBlocks_eq_of_invertible₂₂` in Mathlib's `LinearAlgebra/Matrix/SchurComplement.lean`) and `Gershgorin.eigenvalue_mem_col_disc` (one-line transpose corollary of Mathlib's `eigenvalue_mem_ball` in `LinearAlgebra/Matrix/Gershgorin.lean`).

### Upstreaming checklist

- Strip chemistry-specific premise structures, witnesses, and application sections before opening a Mathlib PR.
- Generalize concrete types (`Fin m`, `ℚ`, `ℝ`) to Mathlib conventions (`[Fintype n] [DecidableEq n]`, `[CommRing R]`, `[Field K] [LinearOrder K] [IsStrictOrderedRing K]`) where natural, and keep imports minimal.
- Do **not** alter existing `FormalChem.Foundations.*` or `Chemlib.Foundations.*` public signatures locally until an upstream PR is merged and FormalChem explicitly upgrades its pinned Mathlib version.

---

## Track 5 — Frontier Papers, Conjectures & Comparator Challenges

**Lean required: Intermediate to advanced.**

These three tracks now live in the companion repository
[`FormalChem/FormalChem-Research`](https://github.com/FormalChem/FormalChem-Research), which depends directly on `FormalChem/chemlib@v0.20.0` and `mathlib@v4.36.0`. It currently holds **21 self-contained studies** (**444** compiled paper pages, each study with a Chinese deep-dive guide), **1,503** root `lean/` Lake modules (`Papers` 66, `ComparatorChallenges` 8, `Conjectures` 1,429) plus **9,014** Lean 4 files in bundled study workspaces and evidence, 71 vendored `GACPersistence` modules, and 19 statement files byte-locked in `registry/statement_hashes.json`, integrated into the portal at [`https://formalchem.github.io/`](https://formalchem.github.io/).

1. **Formalized paper or standard-model suites (`Papers/<Slug>/`).** Contribute a self-contained
   zero-`sorry` formalization of one published paper or one standard chemical model, with a
   hash-locked `Statement.lean` and a `README.md` mapping every source theorem to its Lean
   declaration — and stating plainly what is **not** formalized.
2. **Conjectures (`Conjectures/`).** Propose a genuinely open chemical/mathematical problem
   (`status: statement_audited`, backed by primary literature and independent semantic review) or
   prove/disprove an existing open target.
3. **Comparator challenges (`ComparatorChallenges/`).** Submit an independent, minimal-import
   re-proof of one of the open `statement_audited` targets without modifying the hash-locked
   statement file.

See the companion repository's own contribution guide for the current open targets.

### Two-stage exploration model

For larger or exploratory research programs, FormalChem follows a **two-stage model**:

1. **Explore downstream first.** Create a downstream Lake project that imports only the needed domain modules from `Chemlib` or `FormalChem` (for example `import Chemlib.Kinetics.MassAction` or `import FormalChem.SurfaceAndCatalysis.BETIsotherm`; see [`architecture.md`](architecture.md)) so exploratory scripts, conjectures, and numerical/symbolic search iterate freely without coupling to `FormalChem`'s CI.
2. **Upstream and graduate.** Extract clean, reusable lemmas into `FormalChem/<Domain>/`, and graduate stabilized zero-`sorry`, `standard_only` theorem suites into the companion repository `FormalChem/FormalChem-Research` once their statements pass independent semantic review.

---

## Track 6 — Maintenance, Build Performance & Tooling

**Lean required: Optional (depends on subtask).**

1. **Build performance optimization.**
   - [`verification.md`](verification.md#build-profiling-ef2fd1a0-baseline) publishes single-process wall-time and peak-RSS profiling for all 513 leaf modules at baseline `ef2fd1a0` (3,451.50 s cumulative sequential build time). The Top-20 slowest modules account for **18.7%** (645.54 s) of total sequential build time, led by:
     - [`FormalChem/QuantumChemistry/JahnTeller.lean`](../FormalChem/QuantumChemistry/JahnTeller.lean) — **80.58 s**, 5,425.6 MiB (`decide` tactic hotspot, 26.7 s);
     - [`FormalChem/Structure/StereoisomerCounting.lean`](../FormalChem/Structure/StereoisomerCounting.lean) — **79.03 s**, 5,922.7 MiB (`type checking` hotspot, 57.9 s);
     - [`FormalChem/Dynamics/HopfBifurcation.lean`](../FormalChem/Dynamics/HopfBifurcation.lean) — **43.33 s** (`tactic execution` / `funPropTac`);
     - [`FormalChem/Dynamics/CenterManifold.lean`](../FormalChem/Dynamics/CenterManifold.lean) — **42.19 s** (`refine` tactic, 11 s);
     - [`FormalChem/Composition/PassiveNetworks.lean`](../FormalChem/Composition/PassiveNetworks.lean) — **37.42 s** (`simp`, 15.4 s);
     - [`FormalChem/StatisticalMechanics/HardSphereFluid.lean`](../FormalChem/StatisticalMechanics/HardSphereFluid.lean) — **37.02 s** (`funPropTac`, 13.9 s).
   - Profile a target locally with `lake env lean -Dprofiler=true <file>`, replace slow tactics with cleaner algebraic or term proofs while keeping **every registered declaration signature and `standard_only` axiom profile unchanged**, and report before/after timings in your PR.
2. **Verification scripts & repository hygiene (`scripts/`).**
   - Profile module heartbeats locally with `python3 -B scripts/profile_heartbeats.py --git-diff main --max-files 20 --fail-on-regression`, and verify Blueprint artifacts with `python3 -B scripts/build_blueprint.py --check`.
   - Regenerate the pure-AST declaration type index with `python3 -B scripts/kernel.py --type-index`, which rewrites `catalog/type_index.json.gz` (**15,601** unique public declarations across **306** library modules) for Loogle-style type-signature search after building `FormalChem`.
   - Discuss any new check or script change in an issue first. Keep [`scripts/check_repo.py`](../scripts/check_repo.py) reproducible and fail-closed, and add a corresponding fault-injection case in [`scripts/self_test_ci.py`](../scripts/self_test_ci.py) whenever adding a new rejection rule.
3. **Bilingual documentation parity.**
   - English pages are canonical and Chinese mirrors under `docs/zh-CN/` and `*.zh-CN.md` are maintained in the same commit. Improving clarity, fixing broken links, or keeping newly added domain entries synchronized across both languages is always welcome.
