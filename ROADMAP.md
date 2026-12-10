# FormalChem Whole-Chemistry Roadmap

FormalChem aims to establish an inclusive, interoperable, and machine-checked Lean 4 library (`ChemPaperLib`) covering the full breadth of theoretical, computational, and mathematical chemistry. Rather than focusing narrowly on a single subfield, the library welcomes contributions across the entire spectrum of the chemical sciences—from foundational textbook laws to frontier papers, open conjectures, self-contained comparator challenges, and clean bridges to Apache-2.0/MIT sibling projects—structured around **12 scientific chemistry domains** supported by **2 infrastructure namespaces** (`Megatheorems` and `Meta`), matching the 14 domains registered in [`formalization.yaml`](formalization.yaml).

FormalChem is **100% open-source (Apache-2.0) and end-to-end reproducible**, with zero closed or private kernel dependencies, full `lake build` and CI verification, and Lean 4 kernel axiom auditing. Every scientific target follows the core FormalChem contract ([`AI-POLICY.md`](AI-POLICY.md)): empirical approximations and regime restrictions are encoded as explicit typed hypotheses (`ModelAssumptions`), and mathematical consequences are proved inside the Lean 4 kernel with zero `sorry`.

---

## Ecosystem Positioning & Upstream Dependencies

FormalChem is built for **open interoperability and full-spectrum rigor**: it complements existing Lean 4 scientific formalization efforts through respectful attribution, clear license boundaries, and explicit upstream reuse rather than parallel reimplementation.

### Permissive Lean 4 Scientific Ecosystems (Apache-2.0 / MIT — Eligible for Direct Reuse & Bridging)

- **Core Mathematical Foundation — Mathlib ([`leanprover-community/mathlib4`](https://github.com/leanprover-community/mathlib4), Apache-2.0, `v4.34.1` → `v4.36.0`)**: The shared Lean 4 mathematical foundation underpinning `ChemPaperLib` and the broader scientific formalization ecosystem.
- **Physics — PhysLean / Physlib ([`leanprover-community/physlib`](https://github.com/leanprover-community/physlib), Apache-2.0, `v4.36.0`)**: Provides `Physlib/Units` (full 7-dimensional `ISQDimensionBase` with calculus consistency), `StatisticalMechanics`, stable `Physlib/CondensedMatter/Crystal/` (`Basic`, `Bravais/`, `Embedding`, `PeriodicGraph`, and `Symmetry`), quantum information entropy (`QuantumInfo/Entropy/`), and staging condensed-matter modules in **`PhyslibAlpha/CondensedMatter/`** (Physlib's lower-review staging namespace, where `Reciprocal.lean`, `Bloch/FiniteBloch.lean`, and `Bloch/Spectrum.lean` currently live). By contrast, `Physlib/Thermodynamics` is currently minimal. Accordingly, chemical thermodynamics (Lieb–Yngvason entropy, chemical potentials, and phase equilibria) is a primary greenfield priority for `ChemPaperLib`, while units and condensed-matter modules maintain type compatibility and interface with `Physlib` (tracking promotion of `PhyslibAlpha` modules into stable `Physlib`) rather than duplicating upstream infrastructure.
- **Quantum Chemistry & DFT ([`hyllios/lean_dft`](https://github.com/hyllios/lean_dft) & [`the-matter-lab/fqchem`](https://github.com/the-matter-lab/fqchem), Apache-2.0)**:
  - [`hyllios/lean_dft`](https://github.com/hyllios/lean_dft) (Apache-2.0, `v4.36.0`, 1,000+ Lean files) formalizes lattice and continuum Hohenberg–Kohn theorems, Kohn–Sham theory, the Lieb functional, TDDFT, molecular Schrödinger Hamiltonians, HVZ/Zhislin spectral theory, Hartree–Fock, and Green's functions.
  - [`the-matter-lab/fqchem`](https://github.com/the-matter-lab/fqchem) (Apache-2.0, `v4.36.0-rc2`, ~290 Lean files; [`fqchem.matterlab.ca`](https://fqchem.matterlab.ca)) formalizes Rayleigh–Ritz variational bounds, 1-RDM $N$-representability, molecular Hohenberg–Kohn, VMC, AFQMC, MPS, VQE, ONIOM, and Qubitization.
  - FormalChem does **not** reimplement basic Rayleigh–Ritz, Hohenberg–Kohn, or standard Levy–Lieb DFT from scratch; instead, following the post-Milestone-1 `v4.36.0` upgrade, FormalChem plans to interface and bridge with `lean_dft` and `fqchem` while focusing its own quantum-chemistry formalization on unformalized gaps (interfacial electrochemistry electronic structure, Kohn–Sham representability boundaries, and approximation-boundary auditing).
- **Chemical Reaction Network Theory ([`marpaia/crnt-lean`](https://github.com/marpaia/crnt-lean), MIT, `v4.34.0`)**: Provides a complete zero-`sorry` Lean 4 formalization of the complex-balanced Global Attractor Conjecture (GAC). FormalChem respectfully acknowledges `marpaia/crnt-lean`'s complete GAC proof and complements it with unified cross-domain CRNT abstractions in `ChemPaperLib.Kinetics`, compact self-contained [`ComparatorChallenges`](ComparatorChallenges/README.md) verification targets, and extensions to non-mass-action catalytic and electrocatalytic networks.
- **Biology ([`fractastical/leanbio`](https://github.com/fractastical/leanbio), Apache-2.0)**: Targets biological formalizations, complementing FormalChem's `Biochemistry` modules focused on stoichiometric networks, flux cones, and kinetic reduction.
- **Focused Chemical Engineering, Units & Numeric Libraries (Apache-2.0 / MIT)**: Permissively licensed focused Lean 4 libraries—including [`ATOMSLab/LeanLJ`](https://github.com/ATOMSLab/LeanLJ) (Apache-2.0; Lennard-Jones potentials), [`ATOMSLab/LeanDimensionalAnalysis`](https://github.com/ATOMSLab/LeanDimensionalAnalysis) (Apache-2.0; [arXiv:2509.13142](https://arxiv.org/abs/2509.13142)), and [`Oscario0/RealLike`](https://github.com/Oscario0/RealLike) (MIT; unifying symbolic `Real` proofs with executable `Float` evaluation)—address specialized topics and numerical interfaces. FormalChem avoids reimplementing standalone Lennard-Jones libraries unless minimal integration into unified `ChemPaperLib` abstractions is required, while evaluating `RealLike`-style proof/numeric interfaces for `Foundations` and `SurfaceAndCatalysis`.
- **Formula & Genealogy Catalogs ([`JGong-CatenaryGong/chem-genealogy-public`](https://github.com/JGong-CatenaryGong/chem-genealogy-public), Apache-2.0 code / CC BY 4.0 content; [arXiv:2609.32251](https://arxiv.org/abs/2609.32251))**: Organizes chemical relations and derivation lineage, serving as a complementary catalog alongside FormalChem's machine-checked proof library.

### Reusable Apache-2.0 Mathematical Foundations & Tooling to Evaluate

- **[`google-deepmind/formal-papers`](https://github.com/google-deepmind/formal-papers) (`PaperLib`, Apache-2.0)**: Candidate upstream source for convex duality (`LegendreDuality`, `FenchelRockafellar`, `KreinMilman`, `LineFreePolyhedron`, `Majorization`), bipartite graph spectra (`Sachs/BipartiteSpectrum`), and statistical entropy (`Entropy/GibbsBoltzmann`), directly supporting `Thermodynamics`, `StatisticalMechanics`, `Structure`, `MaterialsAndSolidState`, and `Biochemistry`.
- **[`openai/math`](https://github.com/openai/math) (Apache-2.0)**: Upstream reference and foundation for `MassAction.lean` (Family 149: weakly reversible mass-action persistence in `Kinetics`, vendored via Apache-2.0 modules in `vendor/openai-math-persistence/` to support `M1-B2`) and candidate reference for quantum Coulomb / representability modules—including reported counterexample analyses (e.g., `openai/math` Family 278; manuscript not yet peer-reviewed or Lean-formalized) concerning local-potential $L^{3/2} + L^\infty$ Kohn–Sham ensemble representability, which motivate focusing FormalChem's `QuantumChemistry` work on representability boundaries and approximation-boundary auditing alongside `lean_dft` and `fqchem` interfaces.
- **[`lean-dojo/PDEAtlas`](https://github.com/lean-dojo/PDEAtlas) (Apache-2.0) & [`lean-dojo/SymLean`](https://github.com/lean-dojo/SymLean) (Apache-2.0; [arXiv:2612.04720](https://arxiv.org/abs/2612.04720))**: Candidate PDE and symbolic-computation dependencies to evaluate for `MaterialsAndSolidState` (Fick and Nernst–Planck transport PDEs) and `QuantumChemistry`.

### Reference-Only & Legacy Repositories (Unstated License or Lean 3)

The following works are valued literature references and sources of inspiration, **not** Lean 4 Lake dependencies or direct code-reuse sources:

- **[`ATOMSLab/LeanBET`](https://github.com/ATOMSLab/LeanBET)** (Lean 4; license unstated): Formalizes BET adsorption isotherm derivations; treated strictly as reference and inspiration rather than direct code reuse unless a compatible permissive license is declared. FormalChem avoids duplicating standalone BET libraries unless unified `ChemPaperLib` integration is needed.
- **[`ATOMSLab/LeanChemicalTheories`](https://github.com/ATOMSLab/LeanChemicalTheories)** (**Lean 3 `v3.51.1` legacy repository**; license unstated; [arXiv:2210.12150](https://arxiv.org/abs/2210.12150), *Formalizing Chemical Physics using the Lean Theorem Prover*): Early Lean 3 formalization of chemical physics and thermodynamics; noted as a historical reference and inspiration only, not a Lean 4 dependency.

### License Hygiene

To preserve FormalChem's clean **Apache-2.0** licensing across `ChemPaperLib` and all downstream consumers, FormalChem separates eligible permissive dependencies, reference-only works, and excluded non-commercial datasets:

- **Direct code reuse & upstream Lake dependencies**: Only verified Apache-2.0- or MIT-compatible repositories—such as `Mathlib` (Apache-2.0), `leanprover-community/physlib` (Apache-2.0), `hyllios/lean_dft` (Apache-2.0), `the-matter-lab/fqchem` (Apache-2.0), `google-deepmind/formal-papers` (Apache-2.0), `openai/math` (Apache-2.0), `marpaia/crnt-lean` (MIT), and other verified Apache-2.0/MIT code modules—are eligible, subject to toolchain compatibility and per-repository license verification.
- **Reference / inspiration only**: Repositories whose license is unstated (e.g., `ATOMSLab/LeanBET`, `ATOMSLab/LeanChemicalTheories`) or legacy Lean 3 repositories are cited for literature context and design inspiration only, without direct code copying.
- **Excluded non-commercial / AI-restricted datasets**: The `LeanPhysBench` benchmark dataset distributed alongside `Lean4PHYS` carries CC BY-NC 4.0 and AI-training restrictions and is therefore excluded from FormalChem. By contrast, Apache-2.0 libraries (including `Physlib` and Apache-2.0 code modules) remain eligible subject to toolchain and license verification.

### FormalChem's Distinct Scope

FormalChem focuses on building a unified, reusable, cross-domain **`ChemPaperLib`** emphasizing deep analytic, geometric, convex-duality, and representation-theoretic proofs paired with explicit `ModelAssumptions` approximation-boundary auditing and reproducible kernel verification—bridging seamlessly with peer Lean 4 libraries rather than fragmenting chemistry into isolated standalone formula cards.

---

## Domain-by-Domain Formalization Plan

### 1. `Foundations` — Stoichiometry, Conservation & Units

- **SI / CODATA Dimensional Analysis** (`proved` in `v0.1` via `ChemPaperLib/Foundations/Units.lean`): Strongly typed dimensional quantities (`BaseDimension`, `Dimension`, `Quantity`), derived thermodynamic/electrochemical dimensions, and exact 2019 SI fundamental constants ($N_A$, $k_B$, $e$, $h$, $R = N_A k_B$, $F = N_A e$) with positivity and consistency theorems; post-`v4.36.0` work maintains type compatibility and interfaces with `Physlib/Units` (`ISQDimensionBase` + calculus consistency) rather than duplicating general physical unit infrastructure, while evaluating `RealLike`-style bridges between symbolic `Real` proofs and executable `Float` evaluation.
- **Periodic Table & Isotope Data** (`planned`): Typed representations of atomic number, mass number, nuclear charge, valence electron shells, and standard isotopic abundance simplices.
- **Stoichiometric Matrices & Conservation Laws** (`planned`): Species–reaction stoichiometry matrices $S$, elemental composition matrices $E$, mass/element/charge conservation ($E S = 0$), stoichiometric compatibility classes, and rank-nullity invariants linking reaction subspaces to conserved moieties.

### 2. `Structure` — Molecular Graphs, Stereochemistry & Symmetry

- **Molecular Graphs & Valence Invariants** (`planned`): Multigraph and weighted-graph models of chemical connectivity, valence and bond-order degree constraints, degree-sum / handshaking identities, and cyclomatic number (matching degree of unsaturation / ring-plus-double-bond equivalence when bond orders are encoded as edge multiplicities).
- **Stereochemistry & Permutation Chirality** (`planned`): Oriented tetrahedral centers modeled via $S_4 / A_4$ parity, enantiomeric inversion, cis/trans double-bond invariants, and formalization of canonical priority-based configurational descriptors.
- **Molecular Point Groups & Crystallographic Space Groups** (`planned`): Finite subgroups of $O(3)$ (Schoenflies classes such as $C_n, D_n, C_{nv}, D_{nh}, T_d, O_h, I_h$), crystallographic restriction theorem, symmetry operations on molecular orbitals, and character orthogonality relations.

### 3. `QuantumChemistry` — Electronic Structure Bridges, Representability & Orbital Symmetry

Because [`hyllios/lean_dft`](https://github.com/hyllios/lean_dft) and [`the-matter-lab/fqchem`](https://github.com/the-matter-lab/fqchem) already provide extensive Apache-2.0 formalizations of basic Rayleigh–Ritz bounds, Hohenberg–Kohn theorems, standard Levy–Lieb / Kohn–Sham DFT, and 1-RDM $N$-representability, FormalChem does **not** reimplement those foundations from scratch. Instead, following the post-Milestone-1 `v4.36.0` upgrade, `ChemPaperLib.QuantumChemistry` focuses on bridging those upstream libraries and addressing unformalized chemistry-specific gaps:

- **Upstream DFT & Electronic-Structure Bridges (`lean_dft` / `fqchem`)** (`planned`): Post-`v4.36.0` compatibility interfaces connecting `ChemPaperLib` types and `ModelAssumptions` to [`hyllios/lean_dft`](https://github.com/hyllios/lean_dft) (Hohenberg–Kohn, Kohn–Sham, Lieb functional, TDDFT, molecular Schrödinger / HVZ / HF / Green's functions) and [`the-matter-lab/fqchem`](https://github.com/the-matter-lab/fqchem) (Rayleigh–Ritz, 1-RDM $N$-representability, molecular HK, VMC/AFQMC/MPS/VQE/ONIOM/Qubitization).
- **Kohn–Sham Representability Counterexamples & Approximation-Boundary Auditing** (`planned`): Investigation and formalization of Kohn–Sham representability obstructions—informed by reported counterexample analyses (e.g., `openai/math` Family 278; manuscript not yet peer-reviewed or Lean-formalized) on local-potential $L^{3/2} + L^\infty$ ensemble representability—together with explicit `ModelAssumptions` auditing of unique-continuation, basis-truncation, and exchange-correlation validity regimes.
- **Interfacial Electrochemistry Electronic Structure** (`planned`): Unformalized electronic-structure models of electrified solid–liquid interfaces (electrode work function, potential of zero charge, grand-canonical electron chemical potential, and adsorbate–surface coupling linking `QuantumChemistry` to `Electrochemistry` and `SurfaceAndCatalysis`).
- **Born–Oppenheimer Separation & Parametric Derivatives** (`planned`): Explicit adiabatic / clamped-nuclei `ModelAssumptions` separating electronic parametric Hamiltonians $H_{\text{el}}(R)$ from nuclear motion, together with Hellmann–Feynman and molecular virial regularity boundaries defining potential energy surfaces cleanly without conflating approximation with exact identity.
- **Woodward–Hoffmann Orbital Symmetry Rules** (`planned`): Formal conservation of orbital symmetry along symmetry-preserving reaction coordinates for electrocyclic, cycloaddition, and sigmatropic pericyclic reactions via orbital/state correlation parity.

### 4. `Thermodynamics` — Axiomatic & Irreversible Thermodynamics

Because `Physlib/Thermodynamics` is currently minimal, chemical thermodynamics—spanning Lieb–Yngvason axiomatic entropy, chemical potentials, Gibbs–Duhem relations, and phase equilibria—is a primary greenfield priority for `ChemPaperLib`:

- **Axiomatic Thermodynamics** (`planned`): Carathéodory adiabatic inaccessibility and Lieb–Yngvason adiabatic comparability axioms yielding existence, additivity, extensivity, and uniqueness (up to affine scaling) of entropy $S$.
- **Exact Differential State Functions & Maxwell Relations** (`planned`): Thermodynamic potentials ($U, H, F, G$) as smooth state functions, Schwarz mixed-partial symmetry yielding the four Maxwell relations, and Jacobian thermodynamic identities.
- **Gibbs–Duhem Equation** (`planned`): Euler's homogeneous function theorem applied to extensive thermodynamic potentials, yielding $S\,dT - V\,dP + \sum_i n_i\,d\mu_i = 0$ and intensive-variable dependence constraints.
- **Gibbs Phase Rule** (`planned`): Formal derivation of $F = C - P + 2$ from intensive-variable counting and phase-equilibrium chemical potential equalities, including the chemically reacting extension $F = (C - r) - P + 2$ with independent stoichiometric rank $r$.
- **Open-System Entropy Production & Cycle Thermodynamics** (`proved` in `v0.2` via `ChemPaperLib/Thermodynamics/OpenThermodynamics.lean`, `M1-A3`, `standard_only`): Non-negativity and vanishing characterization of entropy production, cycle affinities, Wegscheider closed-loop identities, and open-system entropy and free-energy balances.
- **Onsager Reciprocal Relations** (`planned`): Linear irreversible thermodynamics near equilibrium and symmetry of phenomenological transport tensors $L_{ij} = L_{ji}$ under microscopic reversibility hypotheses.

### 5. `StatisticalMechanics` — Ensembles, Free Energy & Rate Theory

- **Canonical & Grand-Canonical Partition Functions** (`planned`): Existence, strict positivity, and cumulant-generating identities for discrete and continuous state spaces ($\langle E \rangle = -\partial_\beta \ln Z$, heat-capacity variance identity $\mathrm{Var}(E) \ge 0$).
- **Convexity & Legendre–Fenchel Duality of Free Energies** (`planned`): Convexity of $\ln Z(\beta)$ and $\ln \Xi(\beta, \mu)$, Legendre–Fenchel duality connecting microcanonical entropy, Helmholtz free energy, and grand potential, and thermodynamic stability inequalities.
- **Equilibrium Distributions** (`planned`): Maximum-entropy variational derivation of Boltzmann, Fermi–Dirac, and Bose–Einstein occupation distributions under energy and particle-number constraints.
- **Eyring Transition-State Theory (TST)** (`planned`): Explicit quasi-equilibrium and transmission-coefficient (`ModelAssumptions`) derivation of the Eyring–Polanyi rate expression $k_{\mathrm{TST}} = \kappa \frac{k_B T}{h} \exp(-\Delta G^\ddagger / RT)$, linking `Foundations.Units` and `StatisticalMechanics`.

### 6. `Kinetics` — Chemical Reaction Network Theory & Multiscale Reduction

- **Chemical Reaction Network Theory (CRNT)** (`proved` in Milestone 1 / `v0.2`, `standard_only`): Formal definitions of species, complexes, linkage classes, deficiency $\delta = n - \ell - s$, and mass-action kinetics (`ChemPaperLib/Kinetics/Network.lean` [`M1-Network`] and `ChemPaperLib/Kinetics/MassAction.lean` [`M1-MassAction`]), Feinberg Deficiency Zero and Deficiency One theorems (`M1-B1`), and unified `ChemPaperLib` formulations plus compact self-contained [`ComparatorChallenges`](ComparatorChallenges/README.md) and [`Conjectures`](Conjectures/README.md) verification targets for the Complex-Balanced Global Attractor Conjecture (`M1-B2`, `M1-GAC-Conjecture`, `M1-GAC-Comparator`, respectfully complementing [`marpaia/crnt-lean`](https://github.com/marpaia/crnt-lean)'s complete MIT-licensed GAC proof and [`openai/math`](https://github.com/openai/math) Family 149's Apache-2.0 weakly reversible persistence proof).
- **Michaelis–Menten & QSSA Singular Perturbation Bounds** (`planned`): Formal derivation of Michaelis–Menten steady-state rate laws and Fenichel/Tikhonov singular perturbation error bounds establishing explicit validity regimes for the quasi-steady-state approximation (QSSA).

### 7. `SurfaceAndCatalysis` — Adsorption, Microkinetics & Lateral Interactions

- **Adsorption Isotherms** (`planned`): Algebraic and statistical-mechanical derivations of Langmuir (single- and multi-site competitive), Frumkin, and Temkin adsorption isotherms with explicit surface-uniformity and interaction hypotheses (avoiding standalone duplication of existing BET or Lennard-Jones libraries unless needed for unified `ChemPaperLib` integration, while evaluating `RealLike`-style proof/numeric interfaces).
- **Coverage Simplices & Microkinetic Conservation** (`proved` in Milestone 1 / `v0.2` via `ChemPaperLib/SurfaceAndCatalysis/Simplex.lean`, `M1-Simplex`, `standard_only`): Positive-orthant and closed/open-simplex coordinate equivalences and conservation identities for catalytic site conservation $\sum_i \theta_i + \theta_* = 1$.
- **Sabatier Volcano Bounds** (`planned`): Upper bounds on catalytic turnover frequency under linear scaling relations (Brønsted–Evans–Polanyi and adsorption-energy correlations), characterizing optimal binding descriptors.
- **Lateral-Interaction Multistationarity** (`proved` in Milestone 1 / `v0.2` via `Papers/FrumkinMultistationarity`, `M1-A2`, `standard_only`): Non-mass-action Frumkin/Temkin coverage-dependent kinetics—sufficient conditions for hysteresis-free global stability and certified saddle-node multistationarity witnesses (`M1-A2`).

### 8. `Electrochemistry` — Interfacial Potentials & Electron Transfer

- **Nernst Equilibrium Potential** (`planned`): Thermodynamic derivation of $E = E^\circ - \frac{RT}{nF} \ln Q$ from electrochemical potential equality $\tilde{\mu}_i = \mu_i + z_i F \phi$.
- **Butler–Volmer Kinetics** (`proved` in Milestone 1 / `v0.2` via `ChemPaperLib/Electrochemistry/ButlerVolmer.lean`, `M1-ButlerVolmer`, `standard_only`): Potential-coupled elementary electron-transfer forward/reverse rates, positivity, and thermodynamic ratio identities (with Tafel asymptotic limits and exchange-current extensions remaining extensible in future milestones).
- **Marcus Electron-Transfer Theory** (`planned`): Diabatic free-energy parabolas, reorganization energy $\lambda$, quadratic activation barrier $\Delta G^\ddagger = \frac{(\lambda + \Delta G^\circ)^2}{4\lambda}$, and formal existence of the Marcus inverted region ($\Delta G^\circ < -\lambda$).
- **Electrocatalytic HER/OER Microkinetics** (`proved` in Milestone 1 / `v0.2` via `Papers/ElectrocatalysisHER_OER`, `M1-A1`, `standard_only`): Non-equilibrium steady-state uniqueness, global convergence, and polarization monotonicity for Volmer–Heyrovsky–Tafel HER and 4-step OER surface networks (`M1-A1`).

### 9. `MaterialsAndSolidState` — Lattices, Bands, Phase Stability & Transport

- **Bravais Lattices & Reciprocal Space** (`planned`): Discrete rank-$d$ lattices in $\mathbb{R}^d$, dual/reciprocal lattice bases ($a_i \cdot b_j = 2\pi \delta_{ij}$), Wigner–Seitz cells, and first Brillouin zone geometry—interfacing with stable `Physlib/CondensedMatter/Crystal/` (`Basic`, `Bravais/`, `Embedding`, `PeriodicGraph`, `Symmetry`) and tracking `PhyslibAlpha/CondensedMatter/` (`Reciprocal.lean`) rather than duplicating upstream lattice infrastructure.
- **Bloch's Theorem & Basic Band Theory** (`planned`): Commutation of translation operators with periodic Hamiltonians, Bloch wave decomposition $\psi_{n,k}(r) = e^{ik\cdot r} u_{n,k}(r)$, and energy-band periodicity and symmetry properties—interfacing with `PhyslibAlpha/CondensedMatter/` (`Bloch/FiniteBloch.lean`, `Bloch/Spectrum.lean`) as those staging modules mature into stable `Physlib`.
- **Thermodynamic Convex-Hull Phase Stability** (`planned`): Lower convex envelope of formation energy over composition simplices, phase coexistence tie-lines, energy-above-hull ($E_{\text{hull}} \ge 0$) stability criteria, and machine-checkable common-tangent / phase-decomposition certificates.
- **Fickian & Nernst–Planck Transport** (`planned`): Flux conservation equations, Fick's laws, and Nernst–Planck electrodiffusion equations with zero-flux Boltzmann/Donnan equilibrium solutions (evaluating `PDEAtlas` and `SymLean` as candidate PDE/symbolic dependencies).

### 10. `OrganicAndInorganic` — Coordination, Electron Counting & Polymers

- **Coordination Complexes & Ligand-Field Splitting** (`planned`): Group-theoretic splitting of $d$-orbital manifolds under octahedral ($O_h$), tetrahedral ($T_d$), and square-planar ($D_{4h}$) ligand fields, plus crystal-field stabilization energy bounds.
- **Electron-Counting & Wade–Mingos Rules** (`planned`): Formal 18-electron rule bookkeeping for transition-metal complexes and Wade–Mingos polyhedral skeletal electron pair (PSEP) topological invariants for *closo*, *nido*, and *arachno* clusters.
- **Flory–Stockmayer Polymer Statistics** (`planned`): Random branching-tree / percolation models of step-growth polymerization, critical gelation conversion $p_c = \frac{1}{f - 1}$, and closed-form molecular weight distribution moments.

### 11. `Biochemistry` — Stoichiometric & Metabolic Network Analysis

- **Stoichiometric Flux Balance Analysis (FBA)** (`planned`): Steady-state flux polyhedra $\{v \mid S v = 0,\; l \le v \le u\}$, feasibility, boundedness, and linear-programming optimality certificates for metabolic objectives.
- **Elementary Flux Modes (EFMs)** (`planned`): Support-minimal nonzero vectors in the pointed irreversible steady-state flux cone, conformal decomposition theorems, and thermodynamic loop-law filtering.
- **Metabolic Control Analysis (MCA)** (`planned`): Formal proofs of the flux control summation theorem ($\sum_i C_i^J = 1$), concentration control summation theorem ($\sum_i C_i^{X_k} = 0$), and elasticity connectivity theorems.

### 12. `Dynamics` — Shared Dynamical Systems Infrastructure

- **Forward Trajectories & Positive-Orthant / Simplex Invariance** (`proved` in Milestone 1 / `v0.2` via `ChemPaperLib/Dynamics/Flow.lean` [`M1-Flow`] and paper invariance lemmas, `standard_only`): Global forward-solution predicates, continuation and uniqueness interfaces, and positive-orthant / conservation-simplex trajectory invariance used across CRNT and surface microkinetics.
- **Lyapunov, LaSalle & Chetaev Stability** (`proved` in Milestone 1 / `v0.2` via `ChemPaperLib/Dynamics/Flow.lean`, `Papers/DeficiencyTheory`, and `Papers/ComplexBalancedGAC`, `standard_only`): Horn–Jackson pseudo-Helmholtz free energy (`hornJacksonEnergy_nonneg`), entropy-dissipation Lyapunov stability, local asymptotic stability, and Wiuf Chetaev boundary-exclusion inequalities.
- **Bounded-Speed Descent & Confinement** (`proved` in Milestone 1 / `v0.2` via `ChemPaperLib/Dynamics/Flow.lean` and `Papers/ComplexBalancedGAC`, `standard_only`): Trajectory confinement, persistence barriers, and `BoundedSpeedDescent` machinery supporting global convergence across kinetics and catalysis.

### Supporting Namespaces (`Megatheorems` & `Meta`)

- **`ChemPaperLib/Meta/`** (`proved` in `v0.1`): Typed domain enums, entry kinds, proof statuses, and axiom profiles (`ChemPaperLib/Meta/Status.lean`).
- **`ChemPaperLib/Megatheorems/`** (`v0.1` infrastructure ready): Audited upstream textbook axioms missing from Mathlib, tracked in `registry.yaml` for systematic discharge (see [`ChemPaperLib/Megatheorems/README.md`](ChemPaperLib/Megatheorems/README.md)).

---

## Phased Release Plan

| Phase | Target Scope | Primary Domains | Status |
|---|---|---|---|
| **`v0.1` — Infrastructure, CI & Core Foundations** | Lean 4.34.1 + Mathlib `v4.34.1` build, kernel axiom CI (`verify_axioms.sh`, `check_repo.py`), initial `Meta.Status` & `Foundations.Units` modules, `Megatheorems` registry, whole-chemistry roadmap | `Meta`, `Foundations`, `Megatheorems` | Completed |
| **Milestone 1 (`v0.2`) — CRNT & Electrocatalysis Vertical Slice** | **82 kernel-verified theorems** across 14 audited entries (`standard_only`, zero `sorry`): 8 core `ChemPaperLib` modules (49 theorems), 4 complete paper formalizations (`M1-B1` Deficiency Theory, `M1-B2` Complex-Balanced GAC, `M1-A1` HER/OER Electrocatalysis, `M1-A2` Frumkin/Temkin Multistationarity; 31 theorems), `M1-GAC-Conjecture` (1 theorem), and `M1-GAC-Comparator` (1 theorem) | `Kinetics`, `SurfaceAndCatalysis`, `Electrochemistry`, `Thermodynamics`, `Dynamics` | **`proved` (Current Release)** |
| **Milestone 2 (`v0.3+` candidates) — Cross-Chemistry Expansion** | Post-`v4.36.0` ecosystem alignment (`Physlib`, `formal-papers`, `lean_dft`, `fqchem`) plus five prioritized whole-chemistry tracks (detailed below) covering stoichiometry/FBA, axiomatic thermodynamics & phase equilibria, phase-diagram convex hulls, chemical group representation theory, and QSSA / electronic-structure approximation-boundary auditing | All 12 scientific domains | `planned` |

### Toolchain & Infrastructure Evolution

- **Verified Milestone 1 Baseline (`Lean 4.34.1`)**: Milestone 1 (`v0.2`) is verified on frozen `Lean 4.34.1` / `Mathlib v4.34.1` across all 82 kernel-checked theorems (`standard_only`, zero `sorry`).
- **Next Planned Infrastructure Step — Ecosystem Convergence (`v4.34.1` → `v4.36.0`)**: Following Milestone 1 (`v0.2`), the next planned infrastructure step is a dedicated toolchain upgrade to **`Lean 4.36.0` / `Mathlib v4.36.0`** to align with the Apache-2.0 scientific ecosystem (`Physlib`, `formal-papers`, `lean_dft`, `fqchem`), enabling direct upstream Lake dependencies and type-level bridges where appropriate.
- **Planned Post-Milestone-1 CI & Library Architecture Hardening**:
  - *Compiler-trust & soundness guards*: building on `v0.2` static scanning for `sorry`, `admit`, `unsafe`, `implemented_by`, `native_decide`, and misplaced `axiom` declarations, extend static and kernel CI checks to block remaining unsafe or compiler-trust mechanisms (`import all`, `@[csimp]`, `@[extern]`, `Lean.ofReduceBool`, `Lean.trustCompiler`).
  - *Closure-level exclusion & megatheorem firewall automation*: verify transitive proof closures exclude forbidden constructs or unregistered axioms, and automate static CI enforcement of Megatheorem Criterion 6 (banning `@[simp]`, `@[grind]`, `@[aesop]`, and typeclass `instance` attributes on registered megatheorems).
  - *Layer import boundaries & staging namespace*: enforce clean dependency layer boundaries (including an optional `ChemPaperLibAlpha` staging namespace guarded by `noAlphaImports` so stable modules never import experimental declarations) alongside sidecar literature annotations (`annotations/`).
  - *Statement-signature verification, `VacuityAudit` & `premise_gaps` metadata*: add automated `comparator`-style definitional signature checks for [`ComparatorChallenges/`](ComparatorChallenges/README.md), `VacuityAudit` checks confirming that `ModelAssumptions` hypotheses are satisfiable/non-vacuous, and explicit `premise_gaps` catalog metadata so any remaining modeling or mathematical gap is surfaced transparently.
  - *Domain-scoped automation*: introduce domain-scoped `simp` attribute sets (`chem_stoich`, `chem_thermo`, `chem_kinetics`) so domain rewriting stays predictable and modular without polluting global tactic search.

### Prioritized Milestone 2 Expansion Tracks (`planned`)

The following five cross-chemistry tracks are prioritized **candidate** modules for Milestone 2 (`v0.3+`), selected for Mathlib 4 readiness, cross-domain reuse in `ChemPaperLib`, and maintainer/community claiming:

1. **`Foundations` + `Biochemistry` — Stoichiometry, Flux Cones & FBA** (`planned`): Element and charge conservation ($E S = 0$), Gordan-type positive-integer reaction balancing, elementary flux mode (EFM) extreme-ray cones, and flux balance analysis (FBA) convex duality with conserved metabolite pools.
2. **`Thermodynamics` — Axiomatic Entropy & Phase Equilibria** (`planned`): Manifold-free Lieb–Yngvason order-and-convexity existence and uniqueness of entropy, chemical potentials, Legendre–Fenchel thermodynamic stability (evaluating `PaperLib` convex-duality tools), and a rigorous Gibbs phase rule under explicit regularity hypotheses—targeting a primary greenfield gap left minimal in `Physlib/Thermodynamics`.
3. **`MaterialsAndSolidState` — Phase-Diagram Convex Hull & Certified Decomposition** (`planned`): Compositional phase-diagram convex-hull stability and machine-checkable common-tangent / phase-decomposition certificate verification, interfacing with stable `Physlib/CondensedMatter/Crystal/` (`Basic`, `Bravais/`, `Embedding`, `PeriodicGraph`, `Symmetry`) and staging `PhyslibAlpha/CondensedMatter/` (`Reciprocal.lean`, `Bloch/FiniteBloch.lean`, `Bloch/Spectrum.lean`) rather than duplicating them.
4. **`OrganicAndInorganic` + `Structure` — Group Representation Theory in Chemistry** (`planned`): Character-theoretic crystal-field splitting ($O_h / T_d$), group-theoretic Jahn–Teller symmetry breaking, and Woodward–Hoffmann orbital-symmetry parity conservation.
5. **`QuantumChemistry` + `Biochemistry` — Approximation-Boundary Auditing & Unformalized Gaps** (`planned`): Singular-perturbation $O(\varepsilon)$ trajectory error bounds for the Michaelis–Menten quasi-steady-state approximation (QSSA), moving beyond algebraic steady-state substitution, paired with post-`v4.36.0` bridging to `lean_dft` and `fqchem` focused on interfacial electrochemistry electronic structure and Kohn–Sham representability boundaries/counterexamples rather than reimplementing basic DFT.

**Cross-cutting reuse & interoperability notes for Milestone 2:**
- Maintain type compatibility with `Physlib/Units` (`ISQDimensionBase`), stable `Physlib/CondensedMatter/Crystal/`, and staging `PhyslibAlpha/CondensedMatter/` modules, and interface with `lean_dft` and `fqchem` after the `v4.36.0` upgrade rather than rewriting upstream foundations.
- Evaluate `RealLike`-style proof/numeric interfaces in `Foundations` and `SurfaceAndCatalysis` so symbolic `Real` theorems can be linked cleanly to executable `Float` calculations.
- Avoid reimplementing existing standalone single-topic libraries (such as BET adsorption or Lennard-Jones potentials) unless required for unified `ChemPaperLib` integration.

---

## Proposing or Claiming Roadmap Targets

Contributors from any branch of chemistry, chemical engineering, or Lean 4 formalization are invited to claim Milestone 2+ items or propose new papers and open conjectures:

1. Review [`CONTRIBUTING.md`](CONTRIBUTING.md) and [`AI-POLICY.md`](AI-POLICY.md).
2. For open problems, check [`Conjectures/README.md`](Conjectures/README.md).
3. For reusable core library modules, open a proposal referencing the target domain in `ChemPaperLib/` and explicitly specify the `ModelAssumptions` boundary before writing proofs.
