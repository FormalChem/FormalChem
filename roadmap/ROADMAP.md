# FormalChem Roadmap

> 中文版： [`docs/zh-CN/ROADMAP.md`](../docs/zh-CN/ROADMAP.md)。英文页为准；两页在同一次提交内维护。

FormalChem builds a machine-checked Lean 4 foundation for the whole of theoretical, computational and mathematical chemistry. This page records where the project is, what it plans next, and the rules by which it adopts outside work. Verified content and per-domain detail live in [`README.md`](../README.md), [`PAPERS.md`](../docs/PAPERS.md) and [`docs/domains/README.md`](../docs/domains/README.md).

The scientific scope is aligned with IUPAC divisions and ACS technical disciplines: the scientific domains, plus the `Composition` interface domain and the `Megatheorems` and `Meta` infrastructure namespaces, are the registered namespaces in [`formalization.yaml`](../formalization.yaml) and mirrored in [`Chemlib/Meta/Status.lean`](https://github.com/FormalChem/chemlib/blob/v0.5.0/Chemlib/Meta/Status.lean).

### Domain layers

The registered namespaces and the catalog enumerations are unchanged. For navigation, the repository groups them into four layers, and the same grouping is used in the [README coverage table](../docs/domains/README.md#domain-matrix) and the [domain catalogue](../docs/domains/README.md).

| Layer | Domains |
|---|---|
| **1. Mathematical & Systems Foundations** (5) | `Foundations`, `Dynamics`, `Composition`, `Megatheorems`, `Meta` |
| **2. Core Physical & Theoretical Chemistry** (6) | `Structure`, `QuantumChemistry`, `Thermodynamics`, `StatisticalMechanics`, `Kinetics`, `SpectroscopyAndPhotochemistry` |
| **3. Chemical Subdisciplines & Computation** (5) | `OrganicAndInorganic`, `AnalyticalChemistry`, `Biochemistry`, `NuclearAndRadiochemistry`, `ComputationalChemistry` |
| **4. Materials, Interfaces & Applied Chemistry** (6) | `SurfaceAndCatalysis`, `Electrochemistry`, `MaterialsAndSolidState`, `PolymerAndSoftMatter`, `ChemicalEngineering`, `EnvironmentalAndGeochemistry` |

`Dynamics` sits in layer 1 deliberately: forward-trajectory vocabulary, invariance results and Lyapunov tools are reused by kinetics, catalysis and box models, so filing it under a chemical subdiscipline would misdescribe what it provides.

---

## Ecosystem positioning and upstream evaluation

FormalChem is designed to interoperate with the Lean 4 scientific ecosystem rather than fragment it, and to be explicit about what has actually been checked. Those two commitments are in tension, so the resolution is a fixed evaluation procedure with a public outcome recorded somewhere a reader can inspect.

### Upstream evaluation and independent reproduction policy

The following requirements govern new dependencies and claims of upstream verification. The current dependency table records what FormalChem uses and the checks documented here.

1. **License and provenance.** An explicit Apache-2.0 or MIT `LICENSE` in the upstream repository, with a pinned commit SHA recorded in an `ATTRIBUTION.md` or `NOTICE` file. Unstated licenses and non-commercial or AI-restricted terms are excluded; license exclusion is a technical compatibility statement, not a judgement about the work.
2. **Independent semantic review.** A reviewer with no history in the upstream project checks the definitions and theorem statements against the underlying chemistry and mathematics, looking for hidden hypotheses, degenerate definitions, unstated premises and conceptual drift.
3. **Local reproduction and kernel audit.** FormalChem builds the pinned commit locally and re-verifies it: theorem kinds, defining modules, the `standard_only` axiom set, and absence of `sorry`, `admit`, `unsafe`, `implemented_by`, `native_decide`, `import all`, `@[csimp]` and `@[extern]`. Challenge files that legitimately contain `sorry` are excluded rather than excused.
4. **Auditable size.** A certificate too large to review meaningfully is not merged, however impressive. The repository stays a library a reader can inspect.
5. **Honest status.** A project that has not passed steps 1–3 is described as reported upstream, with no implication of verification. Work that has passed but is not peer-reviewed is additionally marked as a preprint.

### Current dependencies

| Upstream | License | Status |
|---|---|---|
| [`leanprover-community/mathlib4`](https://github.com/leanprover-community/mathlib4) `v4.36.0` | Apache-2.0 | Pinned foundation; commit SHA in `lake-manifest.json`, precompiled oleans via `lake exe cache get` |
| `openai/math` and `BitMiracle-AI/detailed-balance-gac` persistence modules | Apache-2.0 | Vendored (as `GACPersistence`) in the companion repository `FormalChem/FormalChem-Research`, where the papers that use it now live; not part of this core library |

Nothing else is a dependency. Every other project named below is **tracked for evaluation** and is described according to what its own public repository reports.

### Evaluation candidates

These projects are permissively licensed and potentially reusable. Their reported coverage is cited from their public repositories; none has yet been independently reproduced or kernel-audited here.

- **Physics — [`leanprover-community/physlib`](https://github.com/leanprover-community/physlib)** (Apache-2.0). Reported to provide `Physlib/Units` with a seven-dimensional `ISQDimensionBase`, crystal and Bravais lattice modules, quantum-information entropy, and staging condensed-matter modules in `PhyslibAlpha/`. `Physlib/Thermodynamics` is reported as minimal, which is why chemical thermodynamics is a FormalChem priority rather than a bridging target.
- **Quantum chemistry — [`hyllios/lean_dft`](https://github.com/hyllios/lean_dft)** (Apache-2.0). Reported to formalize lattice and continuum Hohenberg–Kohn theorems, Kohn–Sham theory, the Lieb functional, TDDFT, molecular Schrödinger Hamiltonians, HVZ/Zhislin spectral theory, Hartree–Fock and Green's functions.
- **Quantum chemistry — [`the-matter-lab/fqchem`](https://github.com/the-matter-lab/fqchem)** (Apache-2.0). Reported to formalize Rayleigh–Ritz variational bounds, 1-RDM $N$-representability, molecular Hohenberg–Kohn, VMC, AFQMC, MPS, VQE, ONIOM and qubitization.
  Basic DFT is deliberately not reimplemented here: FormalChem's own quantum-chemistry work targets interfacial electronic structure, representability boundaries and approximation-boundary auditing, and bridges to these libraries only after the policy above is satisfied.
- **Chemical reaction networks — [`marpaia/crnt-lean`](https://github.com/marpaia/crnt-lean)** (MIT). Reported to formalize the complex-balanced global attractor conjecture, including a general declared statement alongside documentation that lists proof routes still to be completed. FormalChem has not reproduced it, has not audited which of its declarations compile under the pinned toolchain, and does not characterise its coverage beyond what its own repository states. `M1-B2`, `M1-GAC-Conjecture` and `M1-GAC-Comparator` are independent work built on the library's own abstractions; `crnt-lean` is acknowledged as prior art.
- **Mathematical foundations — [`google-deepmind/formal-papers`](https://github.com/google-deepmind/formal-papers)** (Apache-2.0). Reported to include convex duality, bipartite graph spectra and Gibbs–Boltzmann entropy, relevant to `Thermodynamics`, `StatisticalMechanics`, `Structure` and `MaterialsAndSolidState`.
- **`openai/math` beyond persistence** (Apache-2.0). Other outputs, such as reported counterexample analyses of Kohn–Sham ensemble representability, are tracked as literature motivating representability work; they are not Lean dependencies and are not verified here.
- **Focused libraries** (Apache-2.0/MIT). [`ATOMSLab/LeanLJ`](https://github.com/ATOMSLab/LeanLJ), [`ATOMSLab/LeanDimensionalAnalysis`](https://github.com/ATOMSLab/LeanDimensionalAnalysis), [`Oscario0/RealLike`](https://github.com/Oscario0/RealLike), [`fractastical/leanbio`](https://github.com/fractastical/leanbio), [`lean-dojo/PDEAtlas`](https://github.com/lean-dojo/PDEAtlas) and [`lean-dojo/SymLean`](https://github.com/lean-dojo/SymLean) cover Lennard-Jones potentials, dimensional analysis, symbolic-to-`Float` evaluation, biological formalization, and PDE or symbolic computation. `PDEAtlas` is a partial exception to that licensing summary: its own `NOTICE` records analysis modules distributed under separate author permission rather than the repository license, so reuse would have to follow that file. FormalChem avoids duplicating a standalone single-topic library unless unified integration into the core library (`Chemlib` and `FormalChem`) is genuinely needed.

### Reference-only and legacy works

Valued as literature and inspiration, not as code sources or verified dependencies:

- [`ATOMSLab/LeanBET`](https://github.com/ATOMSLab/LeanBET)—Lean 4, license unstated; reported to formalize BET isotherm derivations.
- [`ATOMSLab/LeanChemicalTheories`](https://github.com/ATOMSLab/LeanChemicalTheories)—Lean 3 `v3.51.1`, license unstated; an early Lean 3 formalization of chemical physics, cited as historical context.
- The `LeanPhysBench` dataset distributed with `Lean4PHYS` carries CC BY-NC 4.0 terms and AI-training restrictions, and is excluded.

### License hygiene

New direct code reuse and new Lake dependencies require a permissive, compatible license and completion of the evaluation above. Reference-only works are cited, never copied. Excluded datasets stay out of the tree. Every case is recorded in the table that applies to it, so the licensing position of any file in the repository can be traced to a specific statement.

### What FormalChem does not do

FormalChem is not a formula card collection, a numerical engine, or a wrapper around another project's results. It builds cross-domain definitions that other domains actually reuse—stoichiometry feeding kinetics and thermodynamics, simplex geometry feeding microkinetics, Legendre duality feeding phase stability—and keeps every physical approximation visible as a typed hypothesis. Results that merely restate one textbook identity in isolation are accepted only where they anchor a reusable interface.

---

## Current position

| Milestone | Scope | Status |
|---|---|---|
| `v0.1` — infrastructure and foundations | Lean 4.34.1 / Mathlib `v4.34.1` build, kernel axiom CI, `Meta.Status`, `Foundations.Units`, megatheorem registry | completed |
| **Milestone 1** (`v0.2`) — CRNT, open thermodynamics, electrocatalysis | Toolchain raised to Lean 4.36.0 / Mathlib `v4.36.0`; CRNT core, deficiency theory, complex-balanced GAC, HER/OER microkinetics, Frumkin multistationarity, open-system thermodynamics, dynamical infrastructure; CI hardening with compiler-trust guards, the automation firewall and the import boundary | **`proved`** |
| **Milestone 2 Core** — pure-Mathlib stoichiometry, biochemistry, thermodynamics | Stoichiometric matrices, Farkas/Gordan/Stiemke alternatives, reaction balancing, flux cones, FBA, kinetics and thermodynamics bridges, Lieb–Yngvason entropy, Legendre stability, Gibbs–Duhem, reacting phase rule | **`proved`** |
| **Milestone 3 Wave 1** — first multi-domain batch | ComputationalChemistry (equivariance, symplectic integrators), AnalyticalChemistry (acid–base, Beer–Lambert, chromatography), PolymerAndSoftMatter (step-growth, Flory–Huggins), Biochemistry QSSA, Electrochemistry Marcus | **`proved`** |
| **Milestone 3 Wave 2** — four new top-level domains | ChemicalEngineering (reactors, transport, separations), SpectroscopyAndPhotochemistry (selection rules, photophysics), NuclearAndRadiochemistry (decay chains, isotopes and stability), EnvironmentalAndGeochemistry (Pourbaix and carbonate, atmospheric and box models) | **`proved`** |
| **Milestone 3 Wave 3** — last five domains | modules across Structure, QuantumChemistry, StatisticalMechanics, MaterialsAndSolidState and OrganicAndInorganic; completes the scientific-domain coverage | **`proved`** |
| **Track B1** — frontier paper suites | the `M4-A4` scaling wall for the four-electron OER/ORR cycle and `M4-A5` non-ideal complex-balanced CRNT, together with the other paper suites of that era, all of which now live in the companion repository `FormalChem/FormalChem-Research` | **`proved`** |
| **Milestone 4** — catalog graduation into `ChemPaperLib/` (the v0.4 library directory; v0.5 split it into the upstream `Chemlib/` and this repository's `FormalChem/`) | The Version 1 foundation catalog closed: every in-scope module graduated into `ChemPaperLib/` across all 20 catalog domains, including `Composition`, `OrganicAndInorganic` and `ComputationalChemistry`; `core_library` became the library's main body | **`proved`** |
| **Frontier conjecture suites & `papers-v0.3`** | the proved conjecture-track suites, together with their companion papers (permanent Zenodo DOIs in [`papers-v0.3`](https://github.com/FormalChem/FormalChem/releases/tag/papers-v0.3)) and their GitHub-native `DERIVATION.md` guides; indexed in [`PAPERS.md`](../docs/PAPERS.md) | **`proved`** |
| **Conjecture track** — square-lattice self-avoiding walks | `CONJ-SquareLatticeSAW`: the Nienhuis scaling conjecture for self-avoiding walks on the square lattice, stated with real exponents and a strong asymptotic form, with sanity lemmas on the first walk counts; 4 audited declarations | **`statement_audited`** |
| **Comparator challenges** — statement-audited interfaces | Classical results stated in minimal form for independent re-proof: Coulson–Rushbrooke pairing, Onsager reciprocity, Brillouin stationarity, the one-dimensional Ising correlation, the Flory–Huggins spinodal, Nernst–Planck equilibrium and Gale–Nikaido injectivity; 14 audited declarations: seven unproved general targets and seven proved witnesses | **`statement_audited`** |
| **Open-problem line** — CRNT global attractor | The registered complex-balanced global attractor conjecture is proved in the companion repository `FormalChem/FormalChem-Research` through `Papers/ComplexBalancedGAC/ComparatorAdapter.lean`. Extensions beyond its hypotheses are separate candidate problems, not registered targets | **`proved`** |

Detailed module-level results and assumptions are in [`docs/domains/README.md`](../docs/domains/README.md); companion papers and DOIs are in [`PAPERS.md`](../docs/PAPERS.md); theorem-level records are in [`PROOFS.md`](../docs/PROOFS.md).

---

## Milestone 3 Wave 3: the last five domains (completed)

This wave closed the taxonomy: with `Structure`, `QuantumChemistry`, `StatisticalMechanics`, `MaterialsAndSolidState` and `OrganicAndInorganic` in place, **all scientific domains** carry kernel-verified modules. It added modules over pure Mathlib `v4.36.0`, zero `sorry`, `standard_only` axioms and explicit assumptions.

| Domain | Entry | Module | Theorems |
|---|---|---|---|
| `Structure` | `M3-MolecularGraph` | `Structure/MolecularGraph.lean` | 11 |
| `Structure` | `M3-Stereochemistry` | `Structure/Stereochemistry.lean` | 12 |
| `QuantumChemistry` | `M3-VariationalPrinciple` | `QuantumChemistry/VariationalPrinciple.lean` | 8 |
| `QuantumChemistry` | `M3-HohenbergKohnAndHuckel` | `QuantumChemistry/HohenbergKohnAndHuckel.lean` | 16 |
| `StatisticalMechanics` | `M3-BoltzmannGibbs` | `StatisticalMechanics/BoltzmannGibbs.lean` | 18 |
| `StatisticalMechanics` | `M3-IdealGasAndEnsembles` | `StatisticalMechanics/IdealGasAndEnsembles.lean` | 10 |
| `MaterialsAndSolidState` | `M3-Crystallography` | `MaterialsAndSolidState/Crystallography.lean` | 9 |
| `MaterialsAndSolidState` | `M3-BandTheory` | `MaterialsAndSolidState/BandTheory.lean` | 16 |
| `OrganicAndInorganic` | `M3-AromaticityAndPericyclic` | `OrganicAndInorganic/AromaticityAndPericyclic.lean` | 10 |
| `OrganicAndInorganic` | `M3-CoordinationChemistry` | `OrganicAndInorganic/CoordinationChemistry.lean` | 14 |

Coverage is now a matter of depth rather than breadth. What each domain still leaves open is recorded per domain in [`docs/domains/README.md`](../docs/domains/README.md) and enumerated in [`catalog/domains/`](../catalog/README.md).

## Open-problem line

The complex-balanced global attractor conjecture is verified here for three stated hypothesis sets: the single-linkage-class case (Anderson 2011), the Wiuf (2026) hypothesis set, and a general complex-balanced statement that assumes only positive rates, a positive complex-balanced witness and a positive initial state. The conjecture itself is about finite mass-action networks with positive rates and a complex-balanced steady state, quantified over any positive initial state; the compatibility class in the conclusion is the one that initial state determines, and the complex-balanced witness used to discharge the hypothesis need not lie in it. Questions outside that setting—non-weakly-reversible or non-mass-action rate laws, non-complex-balanced networks, other persistence notions—are separate generalization problems, not unproved cases of the same statement; each would need its own precise claim before any status could be asserted.

The registered conjecture is proved in the companion repository `FormalChem/FormalChem-Research` (suite `Papers/ComplexBalancedGAC`, discharging `Conjectures/ComplexBalancedGAC.lean`). Extensions beyond its hypotheses are separate candidate problems; none of them is a registered target, and nothing is claimed about them here.

Candidate open problems across other domains are catalogued in `FormalChem/FormalChem-Research`, with the explicit caveat that a backlog item is an idea, not a verified claim about the literature.

---

## Long-term coverage targets

Taxonomy coverage is complete, so the remaining work is depth. [`catalog/`](../catalog/README.md) launched with 458 modules (1,374 `key_theorems`) across 20 domains—the 19 chemistry domains plus the Layer 1 `Composition` interface—and Version 1 is now closed: every in-scope module graduated into `ChemPaperLib/` (the v0.4 directory that v0.5 split into the upstream `Chemlib/` and this repository's `FormalChem/`), the rest are marked out of scope, and no target awaits a claimant. The record, including the difficulty grades, is kept in [`catalog/README.md`](../catalog/README.md). Every entry names a target path, its Lean prerequisites, three target statements, one primary reference and the assumptions under which the statements hold. The format is specified in [`catalog/schema.yaml`](../catalog/schema.yaml).

| Tier | Modules | Key theorem targets (3 per module) | Projected kernel-verified declarations |
|---|---|---|---|
| **1 — classical textbook core** | 600–800 | 1,800–2,400 | 8,000–12,000 |
| **2 — research-grade formalizable chemistry** | 1,500–2,500 | 4,500–7,500 | 20,000–40,000 |
| **3 — genuinely open problems** | 50–150 audited conjectures | one statement per entry | tracked in `Conjectures/` |

The two theorem counts measure different things and are not interchangeable. `key_theorems` is what the catalog enumerates: exactly three target statements per module, so its tier figure is three times the module count. The larger figure estimates what a finished module registers in `formalization.yaml` as `verified_declarations`—roughly twelve to sixteen per module, because each also carries supporting lemmas and helper constructions. The larger figure is an estimate of a finished library, not an inventory.

### Storage layering

At that scale the registry has to stay usable, so content is split by what it claims:

- **`formalization.yaml`** is the registry. Its entry counts and their statuses are generated from the file itself and shown on the [front page](../README.md); the validator accepts all four documented statuses. Policy keeps bulk foundation roadmaps in the catalog rather than as `planned` rows here. It stays the machine-checked core of the repository.
- **[`catalog/domains/<Domain>.yaml`](../catalog/domains/)** holds the remaining foundation module targets, one file per domain so that two contributors claiming modules in different domains never touch the same file. These are statements of what could be built, not entries with proofs.
- **`ComparatorChallenges/`** holds classical hard theorems stated in minimal form, so an outsider can re-prove them independently.
- **`Conjectures/`** holds conjecture-track statements and may also hold their proofs, companion LaTeX papers and native `DERIVATION.md` guides. A proof kept elsewhere is recorded in the entry's `proof_path`. Admission requires a primary-literature check.

No module may appear in the catalog and the registry at once. Graduating means deleting the catalog entry in the same pull request that registers the proved module—so the catalog count and the verified theorem count move in opposite directions as work lands.

`check_repo.py` validates the registry and checks both index tables against it, and scans `catalog/` for public hygiene like any other tracked file. No automated check validates catalog entries against the schema; reviewers do. The catalog is not part of the kernel-verified record. See the two participation paths in [`start.md`](../start.md#3-choosing-and-claiming-work).

## Cross-cutting sub-namespaces

The table below proposes sub-namespaces for six interdisciplinary fields within the existing top-level domains, keeping the taxonomy stable. None of these namespaces exists in the Lean sources or in the registry yet:

| Subfield | Sub-namespace | Representative scope |
|---|---|---|
| Solutions and electrolytes | `Thermodynamics.SolutionsAndElectrolytes` | Activity coefficients, Debye–Hückel and Pitzer models, osmotic pressure, Donnan equilibria |
| Colloid and interface | `SurfaceAndCatalysis.ColloidAndInterface` | DLVO stability, Young–Laplace and Kelvin relations, double layers, CMC |
| Medicinal chemistry and PK/PD | `Biochemistry.MedicinalAndPKPD` | Receptor–ligand equilibria, Hill and Cheng–Prusoff relations, compartmental PK/PD ODEs |
| Chemical topology and supramolecular | `Structure.ChemicalTopology` and `OrganicAndInorganic.Supramolecular` | Knots, catenanes, rotaxanes; host–guest isotherms |
| Astrochemistry and plasma | `Kinetics.AstroAndPlasma` and `StatisticalMechanics.IonizationEquilibria` | Extreme-regime networks, tunnelling kinetics, Saha ionization |
| Process safety and green chemistry | `ChemicalEngineering.ProcessSafetyAndGreen` | Runaway boundaries, atom economy, E-factor bounds |

---

## Infrastructure evolution

**Completed.** Lean 4.36.0 / Mathlib `v4.36.0` convergence, with all earlier results re-verified on the new line. CI enforces compiler-trust guards, the megatheorem automation firewall, the core-layer import boundary, and the exact synchronization of catalog and indexes described in [`docs/verification.md`](../docs/verification.md).

- **Statement hash lock (`scripts/statement_hashes.json`).** The statement files—the paper `Statement.lean` files, `Conjectures/ElectrocatalysisGlobalLimits/Statement.lean`, the top-level conjecture files, the proved comparator challenge and the statement-audited challenges—are pinned by SHA-256 and checked on every run. The lock is path-scoped by four patterns (`Conjectures/*.lean`, `Conjectures/*/Statement.lean`, `ComparatorChallenges/*.lean`, `Papers/*/Statement.lean`) and is not recursive, so suites without a top-level `Statement.lean` such as `Conjectures/Mohar/` are outside it. The lock covers whole files: editing a proof inside one of them changes the digest, and imported definition files are not covered, so "proof bodies only" remains a review rule rather than a machine guarantee. Extending the lock to definitions is still planned.
- **Fault-injection self-test (`scripts/self_test_ci.py`).** A miniature project is built in a temporary directory and the checkers are run against deliberately defective inputs—a tampered statement, a fake proof, an unauthorized axiom, an unregistered statement—so that "the checker catches X" is demonstrated rather than assumed.

**Planned.**
- **Staging namespace for experimental modules.** Experimental modules guarded so that stable modules cannot import them, alongside sidecar literature `annotations/`.
- **Statement-signature checks and `VacuityAudit`.** Comparator-style definitional signature comparison for `ComparatorChallenges/`, and satisfiability checks confirming that `ModelAssumptions` hypotheses are not vacuous.
- **Catalog schema `v0.4`.** Explicit `premise_gaps` metadata, so any remaining modelling or mathematical gap is surfaced in the catalog rather than in a reviewer's memory.
- **Domain-scoped automation.** `chem_stoich`, `chem_thermo` and `chem_kinetics` simp sets, so rewriting stays predictable and does not pollute global tactic search.

---

## Future ecosystem

Beyond the core proof library, ecosystem tooling and documentation are organised into separate repositories and sites:

**`FormalChem/Composition/` — a chemical mechanism morphism layer.** Already active in the registry, with its Version 1 catalog targets graduated: a Lean interface for composing reaction mechanisms, carrying quantity dimensions, stoichiometric conservation and surface-coverage simplex constraints, and transporting trajectories along mechanism morphisms.

**`FormalChemGen` — the companion repository.** [FormalChem/FormalChemGen](https://github.com/FormalChem/FormalChemGen) is established under the same organization and license as a **v0.0 skeleton**; it is not part of the proof base and nothing in this repository depends on it. FormalChem remains a pure Lean 4 proof base with no Python, SMT or simulation engine mixed in: mechanism enumeration, mutation and numerical simulation that feed back into checked interfaces belong in that companion repository, consuming `Chemlib` and `FormalChem` rather than extending them. The split is deliberate—the proof base stays auditable in one sitting.

**Community portal.** The documentation portal is live at **[formalchem.github.io/website](https://formalchem.github.io/website/)**, built from this information architecture—domain matrix, verification guide, companion papers and result index—so that readers can browse chemistry-first rather than file-first.

---

## Proposing or claiming work

1. Decide which path you are on: **foundation** (a known theorem not yet formalized here, or a core module still to be built) or **problem** (a genuinely open question verified against primary literature). The two carry different catalog kinds and different completion criteria; see the two-path table in [`start.md`](../start.md#3-choosing-and-claiming-work).
2. Read [`CONTRIBUTING.md`](../CONTRIBUTING.md), [`AI-POLICY.md`](../docs/AI-POLICY.md) and [`docs/architecture.md`](../docs/architecture.md).
3. Identify the domain in [`docs/domains/README.md`](../docs/domains/README.md)—including what it already covers and which gaps remain in [`catalog/domains/`](../catalog/README.md).
4. For an open problem, work in the companion repository `FormalChem/FormalChem-Research`; an existing audited statement there may already cover it.
5. For a core module, open a proposal naming the target domain and stating the `ModelAssumptions` boundary before any proof work begins. A statement agreed first is cheaper than a proof that has to be re-targeted.
