# FormalChem & ChemPaperLib

**FormalChem** is an open-source initiative to formalize the mathematical and theoretical foundations of chemistry—along with landmark papers and open conjectures across the chemical sciences—in **Lean 4** (built on top of Mathlib).

Its core reusable library is **`ChemPaperLib`**.

> **Status (Milestone 1 + Milestone 2 Core Verified):** Built on **Lean 4.36.0** and **Mathlib `v4.36.0`**. FormalChem currently provides **200 distinct kernel-verified theorems** across **25 audited entries**—**19 core `ChemPaperLib` modules (167 theorems)**, **4 complete paper formalizations (31 theorems)**, **1 conjecture adapter (1 theorem)**, and **1 self-contained comparator challenge (1 theorem)**—all verified under `standard_only` axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`. Together, **Milestone 1** (CRNT, open thermodynamics, and electrocatalysis vertical slice: 82 theorems across 14 entries) and **Milestone 2 Core** (11 new pure-Mathlib `v4.36.0` modules spanning stoichiometry, flux cones, FBA, bridges, and axiomatic/differential thermodynamics: 118 theorems across 11 entries) are `proved` and merged on `main`, alongside hardened `v0.2` kernel-backed CI (`scripts/verify_axioms.sh`, `scripts/check_repo.py`, `.github/workflows/ci.yml`), a controlled megatheorem registry, and a **21-domain whole-chemistry architecture and roadmap** (**19 scientific domains + 2 infrastructure namespaces**) covering the full breadth of IUPAC/ACS modern chemistry and chemical engineering.

---

## Vision & Design Principles

Chemistry and chemical engineering span an extraordinary spectrum of formal mathematical structures—from stoichiometry, molecular graphs, symmetry groups, and quantum mechanics to thermodynamics, statistical mechanics, chemical reaction network theory, surface catalysis, electrochemistry, solid-state materials, coordination and organic chemistry, biochemical networks, analytical chemometrics, polymer and soft-matter physics, transport and reactor engineering, spectroscopy and photochemistry, nuclear and radiochemistry, computational potential-energy surfaces, and environmental geochemistry. While mathematics, computer science, and theoretical physics have built active Lean 4 formalization ecosystems, **chemistry benefits from a unified, community-extensible formalization foundation** that connects seamlessly with peer libraries rather than fragmenting into isolated silos.

FormalChem is built around **open interoperability and full-spectrum rigor**:

- **Inclusive & interoperable across the full breadth of chemistry**: FormalChem welcomes contributions from every branch of theoretical, computational, and mathematical chemistry—from foundational textbook laws and reusable core definitions to frontier papers, open conjectures, self-contained comparator challenges, and future audited bridges to Apache-2.0/MIT sibling projects such as **PhysLean / Physlib** ([`leanprover-community/physlib`](https://github.com/leanprover-community/physlib), Apache-2.0), [`hyllios/lean_dft`](https://github.com/hyllios/lean_dft) (Apache-2.0), [`the-matter-lab/fqchem`](https://github.com/the-matter-lab/fqchem) (Apache-2.0), [`google-deepmind/formal-papers`](https://github.com/google-deepmind/formal-papers) (Apache-2.0), [`openai/math`](https://github.com/openai/math) (Apache-2.0), and [`marpaia/crnt-lean`](https://github.com/marpaia/crnt-lean) (MIT). At the same time, FormalChem upholds strict scientific authority: currently FormalChem builds on **`Mathlib v4.36.0`** (pinned upstream-built foundation via official precompiled oleans, `lake-manifest.json` commit SHA) and has independently compiled and kernel-audited the vendored Apache-2.0 **`openai/math` / `BitMiracle-AI`** persistence modules (`vendor/openai-math-persistence/`); no external Lean library, proof, or preprint is adopted as a dependency or endorsed as verified by FormalChem until it passes explicit Apache-2.0/MIT license and commit-SHA provenance verification, independent semantic review of definitions and theorem statements, and full local reproduction and kernel axiom auditing inside FormalChem's CI (see [`ROADMAP.md`](ROADMAP.md#upstream-evaluation--independent-reproduction-policy)).
- **100% open-source & end-to-end reproducible**: Released under **Apache-2.0** with zero closed or private kernel dependencies—every claimed proof reproduces cleanly from scratch via `lake build`, repository CI, and direct Lean 4 kernel axiom auditing (`scripts/verify_axioms.sh` and `scripts/check_repo.py`).
- **Explicit separation of physical assumptions and mathematical theorems**: Empirical approximations (e.g., ideal-solution behavior, quasi-steady-state approximations, mean-field lateral interactions, Born–Oppenheimer separation) are encoded as explicit typed hypotheses (`ModelAssumptions`) rather than hidden premises.
- **Controlled `Megatheorems` registry**: Following `formal-papers`, widely accepted upstream textbook theorems not yet in Mathlib may be isolated in [`ChemPaperLib/Megatheorems/`](ChemPaperLib/Megatheorems/README.md) with mandatory citations and systematic discharge tracking; novel lemmas of a target paper may never be axiomatized.
- **Statements vs. Proofs separation & self-contained verification**: Open conjectures ([`Conjectures/`](Conjectures/README.md), [`STATEMENTS.md`](STATEMENTS.md), [`PROOFS.md`](PROOFS.md), inspired by [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures)) and minimal-import verification interfaces ([`ComparatorChallenges/`](ComparatorChallenges/README.md), inspired by [`openai/math`](https://github.com/openai/math)) enable independent semantic auditing and re-proving of headline theorems without hidden assumptions.
- **Built for long-term scale**: The `v0.2` CI pipeline already enforces compiler-trust guards (`import all`, `@[csimp]`, `@[extern]`, `Lean.ofReduceBool`, `Lean.trustCompiler`), the automated megatheorem contagion firewall, and the `ChemPaperLib` layer-import boundary; planned future hardening adds an optional `ChemPaperLibAlpha` staging namespace (`noAlphaImports`), sidecar `annotations/`, automated statement-signature checks for `ComparatorChallenges/`, `VacuityAudit` checks for hypothesis satisfiability, and `formalization.yaml v0.4` (`premise_gaps`) metadata (see [`ROADMAP.md`](ROADMAP.md#toolchain--infrastructure-evolution)).

---

## Quick Start & Local Verification

### Prerequisites

- [`elan`](https://github.com/leanprover/elan) (automatically selects the pinned toolchain `leanprover/lean4:v4.36.0` from `lean-toolchain`)
- Python 3 with `PyYAML` (`python3 -m pip install pyyaml` in a virtual environment, or `python3-yaml` via your system package manager)

### Build & Verify Locally

```bash
# 1. Fetch precompiled Mathlib v4.36.0 oleans
lake exe cache get

# 2. Build ChemPaperLib, GACPersistence, Papers, Conjectures, and ComparatorChallenges
bash scripts/build_all.sh

# 3. Run full repository, catalog-sync, static hygiene, and Lean kernel axiom verification
python3 -B scripts/check_repo.py
```

`scripts/build_all.sh` builds `ChemPaperLib`, `Papers`, `Conjectures`, `ComparatorChallenges`, and `GACPersistence`. `scripts/check_repo.py` validates `formalization.yaml` (including exact alignment with `lean-toolchain`) and `ChemPaperLib/Megatheorems/registry.yaml`, enforces bidirectional consistency with [`STATEMENTS.md`](STATEMENTS.md) and [`PROOFS.md`](PROOFS.md), scans both project and vendored Lean sources (`vendor/openai-math-persistence/`) for forbidden `sorry`, `admit`, `unsafe`, `implemented_by`, `native_decide`, `import all`, `@[csimp]`, `@[extern]`, and misplaced `axiom` declarations, enforces the automated **megatheorem contagion firewall** (rejecting global `@[simp]`/`@[grind]`/`@[aesop]`/`instance`/`default_instance` and `attribute [...]` automation tags on axioms in `ChemPaperLib/Megatheorems/`) and the **`ChemPaperLib` layer-import boundary** (blocking core library imports of `Papers`, `Conjectures`, or `ComparatorChallenges`), and verifies every claimed proof directly in the Lean 4 kernel via `scripts/verify_axioms.sh` (which verifies defining-module ownership and unconditionally rejects `sorryAx`, `Lean.ofReduceBool`, and `Lean.trustCompiler` alongside any unapproved axioms).

---

## Repository Architecture

```text
FormalChem/
├── README.md
├── ROADMAP.md                               # Whole-chemistry 21-domain formalization roadmap
├── LICENSE                                  # Apache-2.0
├── CITATION.cff
├── AI-POLICY.md                             # Standards for AI-assisted formalization & semantic auditing
├── CONTRIBUTING.md
├── lean-toolchain                           # Pinned Lean 4 toolchain (leanprover/lean4:v4.36.0)
├── lakefile.toml                            # Lake configuration (Mathlib v4.36.0)
├── formalization.yaml                       # Machine-readable catalog of targets, status, and declarations
├── STATEMENTS.md                            # Index of audited formal statements & paper/conjecture targets
├── PROOFS.md                                # Index of kernel-verified (zero-sorry) proofs
├── .github/
│   └── workflows/
│       └── ci.yml                           # GitHub Actions CI: build + kernel verification
├── ChemPaperLib.lean                        # Root library import module
├── ChemPaperLib/                            # Core reusable Lean 4 chemistry library (21 canonical domains: 19 scientific + 2 infrastructure; planned domain folders are created on demand as verified Lean modules land)
│   ├── Foundations/                         # Elements, stoichiometry, conservation laws, SI/CODATA units
│   ├── Structure/                           # Molecular graphs, bonding, stereochemistry, point/space groups, chemical topology
│   ├── QuantumChemistry/                    # Born–Oppenheimer, orbital symmetry, DFT/RDM interfaces & representability boundaries
│   ├── Thermodynamics/                      # Axiomatic thermodynamics, state functions, phase rule, solutions, dissipation
│   ├── StatisticalMechanics/                # Ensembles, partition functions, Legendre duality, TST, ionization equilibria
│   ├── Kinetics/                            # Chemical reaction network theory (CRNT), mass-action, astro/plasma & generalized kinetics
│   ├── SurfaceAndCatalysis/                 # Adsorption isotherms, coverage simplices, microkinetics, colloid & interface chemistry
│   ├── Electrochemistry/                    # Nernst, Butler–Volmer, Marcus theory, electrocatalytic networks
│   ├── MaterialsAndSolidState/              # Bravais lattices, band theory, convex-hull stability, transport
│   ├── OrganicAndInorganic/                 # Coordination/ligand field theory, electron counting, physical organic & supramolecular
│   ├── Biochemistry/                        # Flux balance analysis (FBA), elementary flux modes, metabolic control, medicinal & PK/PD
│   ├── Dynamics/                            # Positive-orthant/simplex invariance, Lyapunov, LaSalle, Chetaev tools
│   ├── AnalyticalChemistry/                 # Acid-base equilibria, Beer–Lambert, chromatography, chemometrics
│   ├── PolymerAndSoftMatter/                # Step-growth, Flory–Stockmayer gelation, Flory–Huggins, chain statistics & self-assembly
│   ├── ChemicalEngineering/                 # Reactors (PFR/CSTR), transport, separations, process safety & green metrics
│   ├── SpectroscopyAndPhotochemistry/       # Selection rules, vibronic spectra, Lorentz/Bloch lineshapes, photophysics
│   ├── NuclearAndRadiochemistry/            # Bateman decay chains, nuclear stability, Rayleigh & kinetic isotope effects
│   ├── ComputationalChemistry/              # E(3)-equivariant PES, symplectic MD integrators, basis-set interlacing, Hessian index
│   ├── EnvironmentalAndGeochemistry/        # Pourbaix diagrams, aquatic carbonate equilibria, atmospheric cycles, box models
│   ├── Megatheorems/                        # Audited upstream textbook axioms pending discharge
│   │   ├── README.md
│   │   └── registry.yaml
│   └── Meta/                                # Typed status tags and formalization metadata
├── Papers/                                  # Per-paper zero-sorry Lean 4 formalizations & alignment notes
├── Conjectures/                             # Formalized open conjectures across chemistry
│   ├── ComplexBalancedGAC.lean              # Verified GAC conjecture statement (M1-GAC-Conjecture)
│   └── README.md
├── ComparatorChallenges/                    # Self-contained verification targets for headline results
│   ├── ComplexBalancedGAC.lean              # Verified self-contained GAC challenge (M1-GAC-Comparator)
│   └── README.md
├── vendor/
│   └── openai-math-persistence/             # Apache-2.0 vendored persistence modules (GACPersistence)
│       ├── ATTRIBUTION.md                   # Upstream revision and license attribution
│       ├── LICENSE                          # Apache-2.0
│       ├── NOTICE
│       └── lean/
│           └── docs/SOURCE_MAP.md           # File-by-file upstream source map
└── scripts/                                 # Local & CI build, repo audit, and kernel axiom verification scripts
```

### Key Documentation

- [Whole-Chemistry Roadmap (`ROADMAP.md`)](ROADMAP.md) — ecosystem positioning, upstream evaluation & independent-reproduction policy, concrete formalization targets across all 21 domains (19 scientific + 2 infrastructure) plus cross-cutting sub-namespaces, and Milestone 1–2 expansion plans.
- [Formal Statements Index (`STATEMENTS.md`)](STATEMENTS.md) — paper, conjecture, and comparator targets synchronized with `formalization.yaml`.
- [Kernel-Verified Proofs Index (`PROOFS.md`)](PROOFS.md) — zero-`sorry` theorems verified under Lean 4 kernel axiom checks.
- [Megatheorems Policy & Registry (`ChemPaperLib/Megatheorems/README.md`)](ChemPaperLib/Megatheorems/README.md) — admission criteria, CI enforcement, and discharge workflow.
- [Open Conjectures Guide (`Conjectures/README.md`)](Conjectures/README.md) — contribution standards and multi-domain conjecture backlog.
- [Comparator Challenges Specification (`ComparatorChallenges/README.md`)](ComparatorChallenges/README.md) — self-contained verification interface for headline theorems.
- [AI Policy (`AI-POLICY.md`)](AI-POLICY.md) & [Contributing Guide (`CONTRIBUTING.md`)](CONTRIBUTING.md).

---

## Verified Targets on `main` (`proved`)

While FormalChem spans all 21 domains of theoretical chemistry and infrastructure ([`ROADMAP.md`](ROADMAP.md)), **Milestone 1** and **Milestone 2 Core** are `proved` and merged on `main`, providing **200 distinct kernel-verified `standard_only` theorems across 25 audited entries** (**167 core library** across 19 modules, **31 paper** across 4 paper suites, **1 conjecture**, and **1 comparator**), all zero `sorry` on **Lean 4.36.0** / **Mathlib `v4.36.0`** (see [`STATEMENTS.md`](STATEMENTS.md), [`PROOFS.md`](PROOFS.md), and [`formalization.yaml`](formalization.yaml)).

### Milestone 1 — CRNT, Open Thermodynamics & Electrocatalysis (82 theorems, 14 entries)

Together with `v0.1` core foundations (`CORE-META-01`, `CORE-FOUND-01`), Milestone 1 (`v0.2`) delivers an end-to-end kernel-verified vertical slice across `Meta`, `Foundations`, `Kinetics`, `Thermodynamics`, `SurfaceAndCatalysis`, `Electrochemistry`, and `Dynamics`, comprising 8 core `ChemPaperLib` modules (`CORE-META-01`, `CORE-FOUND-01`, `M1-Network`, `M1-MassAction`, `M1-Simplex`, `M1-ButlerVolmer`, `M1-Flow`, `M1-A3`; 49 theorems) and 6 paper/conjecture/comparator targets (33 theorems):

| ID | Path | Scope | Status |
|---|---|---|---|
| `M1-B1` | `Papers/DeficiencyTheory` | Feinberg Deficiency Zero & Deficiency One Theorems in Lean 4 (8 theorems) | `proved` (`standard_only`) |
| `M1-B2` | `Papers/ComplexBalancedGAC` | Complex-Balanced Global Attractor Conjecture (4 theorems; unified `ChemPaperLib` CRNT formulation building on vendored Apache-2.0 persistence modules from [`openai/math`](https://github.com/openai/math) Family 149 / [`BitMiracle-AI/detailed-balance-gac`](https://github.com/BitMiracle-AI/detailed-balance-gac) compiled in FormalChem, and respectfully acknowledging independent prior-art work reported in [`marpaia/crnt-lean`](https://github.com/marpaia/crnt-lean) [MIT]) | `proved` (`standard_only`) |
| `M1-A1` | `Papers/ElectrocatalysisHER_OER` | Non-equilibrium steady-state uniqueness, global convergence, and polarization monotonicity for surface-site-conserved HER (Volmer–Heyrovsky–Tafel) & 4-step OER microkinetics (8 theorems) | `proved` (`standard_only`) |
| `M1-A2` | `Papers/FrumkinMultistationarity` | Non-mass-action Frumkin/Temkin lateral-interaction surface networks: sufficient conditions for hysteresis-free global stability & certified saddle-node multistationarity witnesses (11 theorems) | `proved` (`standard_only`) |
| `M1-A3` | `ChemPaperLib/Thermodynamics/OpenThermodynamics.lean` | Open-system entropy production, cycle affinities, Wegscheider closed-loop identities, and entropy/free-energy balances (8 theorems) | `proved` (`standard_only`) |
| `M1-GAC-Conjecture` | `Conjectures/ComplexBalancedGAC.lean` | Formalized complex-balanced Global Attractor Conjecture statement proved via `Papers/ComplexBalancedGAC/ComparatorAdapter.lean` (1 theorem) | `proved` (`standard_only`) |
| `M1-GAC-Comparator` | `ComparatorChallenges/ComplexBalancedGAC.lean` | Self-contained minimal-import Global Attractor Conjecture verification interface proved via `Papers/ComplexBalancedGAC/ComparatorAdapter.lean` (1 theorem) | `proved` (`standard_only`) |

### Milestone 2 Core — Pure-Mathlib Stoichiometry, Biochemistry & Thermodynamics (118 theorems, 11 modules)

Milestone 2 Core adds 11 new pure-Mathlib `v4.36.0` core `ChemPaperLib` modules (`standard_only`, zero `sorry`) across `Foundations`, `Biochemistry`, `Kinetics`, and `Thermodynamics`:

| ID | Path | Scope | Status |
|---|---|---|---|
| `M2-Stoichiometry` | `ChemPaperLib/Foundations/Stoichiometry.lean` | Stoichiometric matrices, element/charge balance ($E S = 0$), rank-nullity, compatibility classes & open-system conservation (15 theorems) | `proved` (`standard_only`) |
| `M2-Farkas` | `ChemPaperLib/Foundations/Farkas.lean` | Finitely generated cone closure, matrix Farkas equality/inequality alternatives, rational/natural positive kernel lifting, and integer Gordan & Stiemke alternatives (8 theorems) | `proved` (`standard_only`) |
| `M2-ReactionBalancing` | `ChemPaperLib/Foundations/ReactionBalancing.lean` | Single-reaction nontrivial/positive natural-number balancing criteria with impossibility certificates & network steady-state flux criteria (10 theorems) | `proved` (`standard_only`) |
| `M2-FluxCone` | `ChemPaperLib/Biochemistry/FluxCone.lean` | Pointed (`Salient`) irreversible steady-state flux cones, elementary flux modes (EFMs), extreme-ray equivalence, conic-span decomposition & reversible splitting (10 theorems) | `proved` (`standard_only`) |
| `M2-FBA` | `ChemPaperLib/Biochemistry/FBA.lean` | Flux balance analysis (FBA) weak/strong LP duality, complementary slackness, flux-polytope compactness & conserved metabolite pool invariants (10 theorems) | `proved` (`standard_only`) |
| `M2-KineticsBridge` | `ChemPaperLib/Kinetics/StoichiometryBridge.lean` | Reaction-network integer net stoichiometry bridge, compatibility-class conservation & stoichiometric rank-nullity (7 theorems) | `proved` (`standard_only`) |
| `M2-ThermoBridge` | `ChemPaperLib/Thermodynamics/StoichiometryBridge.lean` | Open-system internal/reservoir/electron block stoichiometry bridge & full-system element conservation (6 theorems) | `proved` (`standard_only`) |
| `M2-LiebYngvason` | `ChemPaperLib/Thermodynamics/LiebYngvason.lean` | Lieb–Yngvason axiomatic adiabatic entropy representation for a thermodynamic system and its finite positively scaled products & affine uniqueness (18 theorems) | `proved` (`standard_only`) |
| `M2-LegendreStability` | `ChemPaperLib/Thermodynamics/LegendreStability.lean` | Partial Legendre–Fenchel thermodynamic potentials ($F, G$), biconjugate recovery & second-order stability ($C_V \ge 0$, strict pressure monotonicity, $\kappa_T > 0$) (10 theorems) | `proved` (`standard_only`) |
| `M2-GibbsDuhem` | `ChemPaperLib/Thermodynamics/GibbsDuhem.lean` | Euler homogeneity for extensive potentials, Gibbs–Duhem bilinear/differential relations & open-system free-energy derivative adapter (7 theorems) | `proved` (`standard_only`) |
| `M2-GibbsPhaseRule` | `ChemPaperLib/Thermodynamics/GibbsPhaseRule.lean` | Implicit-function local coexistence manifold parametrization & reacting Gibbs phase rule $F + P + r = N + 2$ (17 theorems) | `proved` (`standard_only`) |

For the remaining `planned` **Milestone 2+** cross-chemistry expansion tracks (phase-diagram convex hulls, chemical group representation theory, QSSA / electronic-structure approximation-boundary auditing, and initial modules across the expanded 19 scientific domains), completed `Lean 4.36.0` / `v0.2` CI hardening, and FormalChem's upstream evaluation and independent-reproduction policy, see [`ROADMAP.md`](ROADMAP.md#phased-release-plan). For multi-domain candidate open problems, see [`Conjectures/README.md`](Conjectures/README.md).

---

## License

Released under the **Apache License 2.0** (see [LICENSE](LICENSE)) to ensure broad compatibility with upstream Lean 4 / Mathlib and open scientific formalization ecosystems.
