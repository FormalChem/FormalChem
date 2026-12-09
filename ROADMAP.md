# FormalChem Whole-Chemistry Roadmap

FormalChem aims to establish a unified, machine-checked Lean 4 library (`ChemPaperLib`) covering the full breadth of theoretical, computational, and mathematical chemistry. Rather than focusing narrowly on a single subfield, the library is structured around **12 scientific chemistry domains** supported by **2 infrastructure namespaces** (`Megatheorems` and `Meta`), matching the 14 domains registered in [`formalization.yaml`](formalization.yaml).

Every scientific target follows the core FormalChem contract ([`AI-POLICY.md`](AI-POLICY.md)): empirical approximations and regime restrictions are encoded as explicit typed hypotheses (`ModelAssumptions`), and mathematical consequences are proved inside the Lean 4 kernel with zero `sorry`.

---

## Domain-by-Domain Formalization Plan

### 1. `Foundations` — Stoichiometry, Conservation & Units

- **SI / CODATA Dimensional Analysis** (`proved` in `v0.1` via `ChemPaperLib/Foundations/Units.lean`): Strongly typed dimensional quantities (`BaseDimension`, `Dimension`, `Quantity`), derived thermodynamic/electrochemical dimensions, and exact 2019 SI fundamental constants ($N_A$, $k_B$, $e$, $h$, $R = N_A k_B$, $F = N_A e$) with positivity and consistency theorems.
- **Periodic Table & Isotope Data** (`planned`): Typed representations of atomic number, mass number, nuclear charge, valence electron shells, and standard isotopic abundance simplices.
- **Stoichiometric Matrices & Conservation Laws** (`planned`): Species–reaction stoichiometry matrices $S$, elemental composition matrices $E$, mass/element/charge conservation ($E S = 0$), stoichiometric compatibility classes, and rank-nullity invariants linking reaction subspaces to conserved moieties.

### 2. `Structure` — Molecular Graphs, Stereochemistry & Symmetry

- **Molecular Graphs & Valence Invariants** (`planned`): Multigraph and weighted-graph models of chemical connectivity, valence and bond-order degree constraints, degree-sum / handshaking identities, and cyclomatic number (matching degree of unsaturation / ring-plus-double-bond equivalence when bond orders are encoded as edge multiplicities).
- **Stereochemistry & Permutation Chirality** (`planned`): Oriented tetrahedral centers modeled via $S_4 / A_4$ parity, enantiomeric inversion, cis/trans double-bond invariants, and formalization of canonical priority-based configurational descriptors.
- **Molecular Point Groups & Crystallographic Space Groups** (`planned`): Finite subgroups of $O(3)$ (Schoenflies classes such as $C_n, D_n, C_{nv}, D_{nh}, T_d, O_h, I_h$), crystallographic restriction theorem, symmetry operations on molecular orbitals, and character orthogonality relations.

### 3. `QuantumChemistry` — Electronic Structure & Orbital Symmetry

- **Born–Oppenheimer Separation** (`planned`): Explicit adiabatic / clamped-nuclei `ModelAssumptions` separating electronic parametric Hamiltonians $H_{\text{el}}(R)$ from nuclear motion, defining potential energy surfaces cleanly without conflating approximation with exact identity.
- **Rayleigh–Ritz Variational Principle** (`planned`): Ground-state energy upper-bound theorems on Hilbert spaces and finite-dimensional Galerkin / basis-set subspaces, plus Hylleraas–Undheim–MacDonald interlacing bounds for excited states.
- **Hohenberg–Kohn Theorems (DFT Foundations)** (`planned`): First Hohenberg–Kohn injectivity theorem (external potential modulo additive constant determined by non-degenerate ground-state density), second variational theorem, and the Levy–Lieb constrained-search universal functional $F[\rho]$.
- **Hellmann–Feynman Theorem** (`planned`): Derivative of parametric eigenvalues with respect to nuclear coordinates or external fields under explicit differentiability and normalization hypotheses, along with the molecular virial theorem.
- **Woodward–Hoffmann Orbital Symmetry Rules** (`planned`): Formal conservation of orbital symmetry along symmetry-preserving reaction coordinates for electrocyclic, cycloaddition, and sigmatropic pericyclic reactions via orbital/state correlation parity.

### 4. `Thermodynamics` — Axiomatic & Irreversible Thermodynamics

- **Axiomatic Thermodynamics** (`planned`): Carathéodory adiabatic inaccessibility and Lieb–Yngvason adiabatic comparability axioms yielding existence, additivity, extensivity, and uniqueness (up to affine scaling) of entropy $S$.
- **Exact Differential State Functions & Maxwell Relations** (`planned`): Thermodynamic potentials ($U, H, F, G$) as smooth state functions, Schwarz mixed-partial symmetry yielding the four Maxwell relations, and Jacobian thermodynamic identities.
- **Gibbs–Duhem Equation** (`planned`): Euler's homogeneous function theorem applied to extensive thermodynamic potentials, yielding $S\,dT - V\,dP + \sum_i n_i\,d\mu_i = 0$ and intensive-variable dependence constraints.
- **Gibbs Phase Rule** (`planned`): Formal derivation of $F = C - P + 2$ from intensive-variable counting and phase-equilibrium chemical potential equalities, including the chemically reacting extension $F = (C - r) - P + 2$ with independent stoichiometric rank $r$.
- **Onsager Reciprocal Relations & Open-System Entropy Production** (`planned`): Linear irreversible thermodynamics near equilibrium, symmetry of phenomenological transport tensors $L_{ij} = L_{ji}$ under microscopic reversibility hypotheses, and non-negativity of De Donder entropy production $\sigma = \sum_r A_r v_r \ge 0$.

### 5. `StatisticalMechanics` — Ensembles, Free Energy & Rate Theory

- **Canonical & Grand-Canonical Partition Functions** (`planned`): Existence, strict positivity, and cumulant-generating identities for discrete and continuous state spaces ($\langle E \rangle = -\partial_\beta \ln Z$, heat-capacity variance identity $\mathrm{Var}(E) \ge 0$).
- **Convexity & Legendre–Fenchel Duality of Free Energies** (`planned`): Convexity of $\ln Z(\beta)$ and $\ln \Xi(\beta, \mu)$, Legendre–Fenchel duality connecting microcanonical entropy, Helmholtz free energy, and grand potential, and thermodynamic stability inequalities.
- **Equilibrium Distributions** (`planned`): Maximum-entropy variational derivation of Boltzmann, Fermi–Dirac, and Bose–Einstein occupation distributions under energy and particle-number constraints.
- **Eyring Transition-State Theory (TST)** (`planned`): Explicit quasi-equilibrium and transmission-coefficient (`ModelAssumptions`) derivation of the Eyring–Polanyi rate expression $k_{\mathrm{TST}} = \kappa \frac{k_B T}{h} \exp(-\Delta G^\ddagger / RT)$, linking `Foundations.Units` and `StatisticalMechanics`.

### 6. `Kinetics` — Chemical Reaction Network Theory & Multiscale Reduction

- **Chemical Reaction Network Theory (CRNT)** (`in_progress` in Milestone 1): Formal definitions of species, complexes, linkage classes, deficiency $\delta = n - \ell - s$, mass-action kinetics, Feinberg Deficiency Zero and Deficiency One theorems (`M1-B1`), and the Complex-Balanced Global Attractor Conjecture and weakly reversible persistence (`M1-B2`).
- **Michaelis–Menten & QSSA Singular Perturbation Bounds** (`planned`): Formal derivation of Michaelis–Menten steady-state rate laws and Fenichel/Tikhonov singular perturbation error bounds establishing explicit validity regimes for the quasi-steady-state approximation (QSSA).

### 7. `SurfaceAndCatalysis` — Adsorption, Microkinetics & Lateral Interactions

- **Adsorption Isotherms** (`planned`): Algebraic and statistical-mechanical derivations of Langmuir (single- and multi-site competitive), BET (multilayer), Frumkin, and Temkin adsorption isotherms, with explicit surface-uniformity and interaction hypotheses.
- **Coverage Simplices & Microkinetic Conservation** (`in_progress` in Milestone 1): Positive-orthant and closed-simplex invariance for catalytic site conservation $\sum_i \theta_i + \theta_* = 1$.
- **Sabatier Volcano Bounds** (`planned`): Upper bounds on catalytic turnover frequency under linear scaling relations (Brønsted–Evans–Polanyi and adsorption-energy correlations), characterizing optimal binding descriptors.
- **Lateral-Interaction Multistationarity** (`in_progress` in Milestone 1): Non-mass-action Frumkin/Temkin coverage-dependent kinetics—sufficient conditions for hysteresis-free global stability and certified saddle-node multistationarity witnesses (`M1-A2`).

### 8. `Electrochemistry` — Interfacial Potentials & Electron Transfer

- **Nernst Equilibrium Potential** (`planned`): Thermodynamic derivation of $E = E^\circ - \frac{RT}{nF} \ln Q$ from electrochemical potential equality $\tilde{\mu}_i = \mu_i + z_i F \phi$.
- **Butler–Volmer Kinetics** (`in_progress` in Milestone 1): Potential-coupled elementary electron-transfer rates, symmetry-factor monotonicity, exchange current density, and Tafel asymptotic limits.
- **Marcus Electron-Transfer Theory** (`planned`): Diabatic free-energy parabolas, reorganization energy $\lambda$, quadratic activation barrier $\Delta G^\ddagger = \frac{(\lambda + \Delta G^\circ)^2}{4\lambda}$, and formal existence of the Marcus inverted region ($\Delta G^\circ < -\lambda$).
- **Electrocatalytic HER/OER Microkinetics** (`in_progress` in Milestone 1): Non-equilibrium steady-state uniqueness, global convergence, and polarization monotonicity for Volmer–Heyrovsky–Tafel HER and 4-step OER surface networks (`M1-A1`).

### 9. `MaterialsAndSolidState` — Lattices, Bands, Phase Stability & Transport

- **Bravais Lattices & Reciprocal Space** (`planned`): Discrete rank-$d$ lattices in $\mathbb{R}^d$, dual/reciprocal lattice bases ($a_i \cdot b_j = 2\pi \delta_{ij}$), Wigner–Seitz cells, and first Brillouin zone geometry.
- **Bloch's Theorem & Basic Band Theory** (`planned`): Commutation of translation operators with periodic Hamiltonians, Bloch wave decomposition $\psi_{n,k}(r) = e^{ik\cdot r} u_{n,k}(r)$, and basic energy-band periodicity and symmetry properties.
- **Thermodynamic Convex-Hull Phase Stability** (`planned`): Lower convex envelope of formation energy over composition simplices, phase coexistence tie-lines, and energy-above-hull ($E_{\text{hull}} \ge 0$) stability criteria.
- **Fickian & Nernst–Planck Transport** (`planned`): Flux conservation equations, Fick's laws, and Nernst–Planck electrodiffusion equations with zero-flux Boltzmann/Donnan equilibrium solutions.

### 10. `OrganicAndInorganic` — Coordination, Electron Counting & Polymers

- **Coordination Complexes & Ligand-Field Splitting** (`planned`): Group-theoretic splitting of $d$-orbital manifolds under octahedral ($O_h$), tetrahedral ($T_d$), and square-planar ($D_{4h}$) ligand fields, plus crystal-field stabilization energy bounds.
- **Electron-Counting & Wade–Mingos Rules** (`planned`): Formal 18-electron rule bookkeeping for transition-metal complexes and Wade–Mingos polyhedral skeletal electron pair (PSEP) topological invariants for *closo*, *nido*, and *arachno* clusters.
- **Flory–Stockmayer Polymer Statistics** (`planned`): Random branching-tree / percolation models of step-growth polymerization, critical gelation conversion $p_c = \frac{1}{f - 1}$, and closed-form molecular weight distribution moments.

### 11. `Biochemistry` — Stoichiometric & Metabolic Network Analysis

- **Stoichiometric Flux Balance Analysis (FBA)** (`planned`): Steady-state flux polyhedra $\{v \mid S v = 0,\; l \le v \le u\}$, feasibility, boundedness, and linear-programming optimality certificates for metabolic objectives.
- **Elementary Flux Modes (EFMs)** (`planned`): Support-minimal nonzero vectors in the pointed irreversible steady-state flux cone, conformal decomposition theorems, and thermodynamic loop-law filtering.
- **Metabolic Control Analysis (MCA)** (`planned`): Formal proofs of the flux control summation theorem ($\sum_i C_i^J = 1$), concentration control summation theorem ($\sum_i C_i^{X_k} = 0$), and elasticity connectivity theorems.

### 12. `Dynamics` — Shared Dynamical Systems Infrastructure

- **Positive-Orthant & Simplex Invariance** (`in_progress` in Milestone 1): Reusable subtangentiality / boundary-inflow theorems guaranteeing that trajectories of reaction and surface ODEs remain inside $\mathbb{R}_{\ge 0}^n$, $\mathbb{R}_{>0}^n$, or conservation simplices.
- **Lyapunov, LaSalle & Chetaev Stability** (`in_progress` in Milestone 1): Global asymptotic stability via strict and non-strict Lyapunov functions (including Horn–Jackson pseudo-Helmholtz free energy), LaSalle invariance principle, and Chetaev instability criteria.
- **Bounded-Speed Descent & Confinement** (`in_progress` in Milestone 1): Trajectory precompactness, persistence barriers, and bounded-speed descent tools reusable across kinetics, catalysis, electrochemistry, and biochemical networks.

### Supporting Namespaces (`Megatheorems` & `Meta`)

- **`ChemPaperLib/Meta/`** (`proved` in `v0.1`): Typed domain enums, entry kinds, proof statuses, and axiom profiles (`ChemPaperLib/Meta/Status.lean`).
- **`ChemPaperLib/Megatheorems/`** (`v0.1` infrastructure ready): Audited upstream textbook axioms missing from Mathlib, tracked in `registry.yaml` for systematic discharge (see [`ChemPaperLib/Megatheorems/README.md`](ChemPaperLib/Megatheorems/README.md)).

---

## Phased Release Plan

| Phase | Target Scope | Primary Domains | Status |
|---|---|---|---|
| **`v0.1` — Infrastructure, CI & Core Foundations** | Lean 4.34.1 + Mathlib `v4.34.1` build, kernel axiom CI (`verify_axioms.sh`, `check_repo.py`), `Meta.Status` & `Foundations.Units` (13 verified theorems), `Megatheorems` registry, whole-chemistry roadmap | `Meta`, `Foundations`, `Megatheorems` | **Current Release** |
| **Milestone 1 (`v0.2` target) — CRNT & Electrocatalysis Vertical Slice** | First 4 zero-`sorry` paper formalizations (`M1-B1` Deficiency Theory, `M1-B2` Complex-Balanced GAC, `M1-A1` HER/OER Electrocatalysis, `M1-A2` Frumkin/Temkin Multistationarity) + initial `ComparatorChallenges/` | `Kinetics`, `SurfaceAndCatalysis`, `Electrochemistry`, `Thermodynamics`, `Dynamics` | `in_progress` |
| **Milestone 2 (`v0.3+` candidates) — Cross-Chemistry Foundations** | Community- and maintainer-selected foundational modules across non-electrochemistry domains: stoichiometric conservation (`Foundations`), molecular graphs & point-group symmetry (`Structure`), axiomatic thermodynamics & Gibbs phase rule (`Thermodynamics`), Rayleigh–Ritz & Hohenberg–Kohn (`QuantumChemistry`), partition functions & equilibrium distributions (`StatisticalMechanics`), Bravais lattices & convex-hull phase stability (`MaterialsAndSolidState`), electron counting & Flory–Stockmayer (`OrganicAndInorganic`), FBA & MCA (`Biochemistry`) | All 12 scientific domains | `planned` |

---

## Proposing or Claiming Roadmap Targets

Contributors from any branch of chemistry, chemical engineering, or Lean 4 formalization are invited to claim Milestone 2+ items or propose new papers and open conjectures:

1. Review [`CONTRIBUTING.md`](CONTRIBUTING.md) and [`AI-POLICY.md`](AI-POLICY.md).
2. For open problems, check [`Conjectures/README.md`](Conjectures/README.md).
3. For reusable core library modules, open a proposal referencing the target domain in `ChemPaperLib/` and explicitly specify the `ModelAssumptions` boundary before writing proofs.
