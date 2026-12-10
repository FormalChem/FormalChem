# FormalChem Whole-Chemistry Roadmap

FormalChem aims to establish an inclusive, interoperable, and machine-checked Lean 4 library (`ChemPaperLib`) covering the full breadth of theoretical, computational, and mathematical chemistry and chemical engineering. Rather than focusing narrowly on a single subfield, the library welcomes contributions across the entire spectrum of the chemical sciences—from foundational textbook laws to frontier papers, open conjectures, self-contained comparator challenges, and clean bridges to Apache-2.0/MIT sibling projects—structured around **19 scientific domains** (aligned with the full breadth of IUPAC divisions and ACS technical disciplines) supported by **2 infrastructure namespaces** (`Megatheorems` and `Meta`), matching the **21 domains** registered in [`formalization.yaml`](formalization.yaml) and complemented by explicit **cross-cutting sub-namespaces** for interdisciplinary subfields.

FormalChem is **100% open-source (Apache-2.0) and end-to-end reproducible**, with zero closed or private kernel dependencies, full `lake build` and CI verification, and Lean 4 kernel axiom auditing. Every scientific target follows the core FormalChem contract ([`AI-POLICY.md`](AI-POLICY.md)): empirical approximations and regime restrictions are encoded as explicit typed hypotheses (`ModelAssumptions`), and mathematical consequences are proved inside the Lean 4 kernel with zero `sorry`.

---

## Ecosystem Positioning & Upstream Dependencies

FormalChem is built for **open interoperability and full-spectrum rigor**: it complements existing Lean 4 scientific formalization efforts through respectful attribution, clear license boundaries, and audited upstream reuse rather than parallel reimplementation.

### Upstream Evaluation & Independent Reproduction Policy

FormalChem is inclusive and welcomes interoperability with Apache-2.0/MIT open-source formalization projects, while upholding strict scientific authority: **no external Lean library, proof, or preprint is adopted as a dependency or endorsed as verified by FormalChem until it passes**:

1. **Explicit Apache-2.0/MIT license & commit-SHA provenance verification**;
2. **Independent semantic review of definitions, `ModelAssumptions`, and theorem statements**; and
3. **Full local reproduction and kernel axiom auditing inside FormalChem's CI**.

Accordingly, FormalChem explicitly distinguishes between two categories of external code:

- **Pinned foundation & independently compiled external code in FormalChem**:
  - **[`leanprover-community/mathlib4`](https://github.com/leanprover-community/mathlib4) (`Mathlib v4.36.0`, Apache-2.0)**: pinned upstream-built foundation (tag `v4.36.0` in [`lakefile.toml`](lakefile.toml), commit SHA in [`lake-manifest.json`](lake-manifest.json), fetched via official precompiled oleans).
  - **Vendored `openai/math` / `BitMiracle-AI` persistence modules ([`vendor/openai-math-persistence/`](vendor/openai-math-persistence/ATTRIBUTION.md), Apache-2.0)**: pinned commit SHAs recorded in [`vendor/openai-math-persistence/ATTRIBUTION.md`](vendor/openai-math-persistence/ATTRIBUTION.md), independently compiled as `GACPersistence`, scanned by `scripts/check_repo.py`, and kernel-audited inside FormalChem's CI in support of `M1-B2`.
- **External ecosystem projects tracked for future evaluation**: All other sibling repositories mentioned in this roadmap (`Physlib`, `lean_dft`, `fqchem`, `formal-papers`, `marpaia/crnt-lean`, `leanbio`, `ATOMSLab` repositories, `LeanDojo` repositories, `RealLike`, `chem-genealogy-public`, etc.) are cited according to the scope and claims **reported in their public repositories** and have **not yet been independently reproduced, semantically audited, or kernel-verified by FormalChem**.

### Permissive Lean 4 Scientific Ecosystems (Apache-2.0 / MIT — Verified Foundations & Evaluation Candidates)

Except for `Mathlib v4.36.0` and the vendored `openai/math` / `BitMiracle-AI` modules in `vendor/openai-math-persistence/`, all libraries below are external ecosystem projects tracked for future evaluation; their reported coverage is cited from their public repositories pending independent FormalChem verification.

- **Core Mathematical Foundation — Mathlib ([`leanprover-community/mathlib4`](https://github.com/leanprover-community/mathlib4), Apache-2.0, `v4.36.0` — verified in FormalChem)**: The shared Lean 4 mathematical foundation underpinning `ChemPaperLib` and the broader scientific formalization ecosystem (upgraded from `v4.34.1` to `v4.36.0`).
- **Physics — PhysLean / Physlib ([`leanprover-community/physlib`](https://github.com/leanprover-community/physlib), Apache-2.0, tracked for evaluation)**: Reported in its public repository (`v4.36.0`) to provide `Physlib/Units` (7-dimensional `ISQDimensionBase` with calculus consistency), `StatisticalMechanics`, stable `Physlib/CondensedMatter/Crystal/` (`Basic`, `Bravais/`, `Embedding`, `PeriodicGraph`, and `Symmetry`), quantum information entropy (`QuantumInfo/Entropy/`), and staging condensed-matter modules in **`PhyslibAlpha/CondensedMatter/`** (`Reciprocal.lean`, `Bloch/FiniteBloch.lean`, and `Bloch/Spectrum.lean`), while `Physlib/Thermodynamics` is reported as minimal (pending independent FormalChem verification). Accordingly, chemical thermodynamics (Lieb–Yngvason entropy, chemical potentials, and phase equilibria) is a primary greenfield priority for `ChemPaperLib`, while units and condensed-matter modules track `Physlib` for future audited bridging rather than duplicating upstream infrastructure prematurely.
- **Quantum Chemistry & DFT ([`hyllios/lean_dft`](https://github.com/hyllios/lean_dft) & [`the-matter-lab/fqchem`](https://github.com/the-matter-lab/fqchem), Apache-2.0, tracked for evaluation)**:
  - [`hyllios/lean_dft`](https://github.com/hyllios/lean_dft) (Apache-2.0; `v4.36.0`, 1,000+ Lean files reported in its repository, pending independent FormalChem verification) reports formalizations of lattice and continuum Hohenberg–Kohn theorems, Kohn–Sham theory, the Lieb functional, TDDFT, molecular Schrödinger Hamiltonians, HVZ/Zhislin spectral theory, Hartree–Fock, and Green's functions.
  - [`the-matter-lab/fqchem`](https://github.com/the-matter-lab/fqchem) (Apache-2.0; `v4.36.0-rc2`, ~290 Lean files reported in its repository; [`fqchem.matterlab.ca`](https://fqchem.matterlab.ca); pending independent FormalChem verification) reports formalizations of Rayleigh–Ritz variational bounds, 1-RDM $N$-representability, molecular Hohenberg–Kohn, VMC, AFQMC, MPS, VQE, ONIOM, and Qubitization.
  - Rather than duplicating basic Rayleigh–Ritz, Hohenberg–Kohn, or standard Levy–Lieb DFT from scratch, FormalChem (now converged on `Lean 4.36.0` / `Mathlib v4.36.0`) plans to evaluate and—subject to independent reproduction, semantic review, and kernel auditing—bridge with `lean_dft` and `fqchem`, while focusing its own quantum-chemistry formalization on unformalized gaps (interfacial electrochemistry electronic structure, Kohn–Sham representability boundaries, and approximation-boundary auditing).
- **Chemical Reaction Network Theory ([`marpaia/crnt-lean`](https://github.com/marpaia/crnt-lean), MIT, tracked prior art)**: Reported in its public repository (`v4.34.0`) as an independent Lean 4 formalization of the complex-balanced Global Attractor Conjecture (GAC), with zero-`sorry` completion claimed upstream (not independently reproduced or kernel-audited by FormalChem). FormalChem respectfully acknowledges `marpaia/crnt-lean` as independent prior art while providing its own kernel-verified `ChemPaperLib.Kinetics` CRNT abstractions, compact self-contained [`ComparatorChallenges`](ComparatorChallenges/README.md) verification targets, and extensions to non-mass-action catalytic and electrocatalytic networks.
- **Biology ([`fractastical/leanbio`](https://github.com/fractastical/leanbio), Apache-2.0, tracked for evaluation)**: Reported in its public repository to target biological formalizations (pending independent FormalChem verification), potentially complementing FormalChem's `Biochemistry` modules focused on stoichiometric networks, flux cones, and kinetic reduction.
- **Focused Chemical Engineering, Units & Numeric Libraries (Apache-2.0 / MIT, tracked for evaluation)**: Permissively licensed focused Lean 4 libraries—including [`ATOMSLab/LeanLJ`](https://github.com/ATOMSLab/LeanLJ) (Apache-2.0; reported to cover Lennard-Jones potentials), [`ATOMSLab/LeanDimensionalAnalysis`](https://github.com/ATOMSLab/LeanDimensionalAnalysis) (Apache-2.0; [arXiv:2509.13142](https://arxiv.org/abs/2509.13142)), and [`Oscario0/RealLike`](https://github.com/Oscario0/RealLike) (MIT; reported to bridge symbolic `Real` proofs with executable `Float` evaluation)—address specialized topics and numerical interfaces (all pending independent FormalChem verification). FormalChem avoids duplicating standalone Lennard-Jones libraries unless minimal integration into unified `ChemPaperLib` abstractions is required, while tracking `RealLike`-style proof/numeric interfaces for evaluation in `Foundations` and `SurfaceAndCatalysis`.
- **Formula & Genealogy Catalogs ([`JGong-CatenaryGong/chem-genealogy-public`](https://github.com/JGong-CatenaryGong/chem-genealogy-public), Apache-2.0 code / CC BY 4.0 content; [arXiv:2609.32251](https://arxiv.org/abs/2609.32251))**: Reported in its repository and preprint to organize chemical relations and derivation lineage, serving as a complementary external catalog alongside FormalChem's machine-checked proof library (not a Lean dependency or FormalChem-verified proof source).

### Reusable Apache-2.0 Mathematical Foundations & Tooling to Evaluate

- **[`google-deepmind/formal-papers`](https://github.com/google-deepmind/formal-papers) (`PaperLib`, Apache-2.0, tracked for evaluation)**: Candidate upstream source (pending independent FormalChem reproduction and auditing) reported in its repository to include convex duality (`LegendreDuality`, `FenchelRockafellar`, `KreinMilman`, `LineFreePolyhedron`, `Majorization`), bipartite graph spectra (`Sachs/BipartiteSpectrum`), and statistical entropy (`Entropy/GibbsBoltzmann`), potentially supporting `Thermodynamics`, `StatisticalMechanics`, `Structure`, `MaterialsAndSolidState`, and `Biochemistry`.
- **[`openai/math`](https://github.com/openai/math) (Apache-2.0)**:
  - *Independently compiled & kernel-verified subset*: The weakly reversible mass-action persistence modules adapted from `openai/math` Family 149 and [`BitMiracle-AI/detailed-balance-gac`](https://github.com/BitMiracle-AI/detailed-balance-gac) are vendored in [`vendor/openai-math-persistence/`](vendor/openai-math-persistence/ATTRIBUTION.md) (with pinned commit SHAs), compiled as `GACPersistence`, and kernel-audited in FormalChem's CI to support `M1-B2`.
  - *Unevaluated candidate references*: Other `openai/math` outputs—such as quantum Coulomb / representability modules and reported counterexample analyses (e.g., `openai/math` Family 278; manuscript not yet peer-reviewed, Lean-formalized, or independently verified by FormalChem) concerning local-potential $L^{3/2} + L^\infty$ Kohn–Sham ensemble representability—are tracked strictly as candidate literature/code references motivating FormalChem's focus on representability boundaries and approximation-boundary auditing.
- **[`lean-dojo/PDEAtlas`](https://github.com/lean-dojo/PDEAtlas) (Apache-2.0) & [`lean-dojo/SymLean`](https://github.com/lean-dojo/SymLean) (Apache-2.0; [arXiv:2612.04720](https://arxiv.org/abs/2612.04720))**: Tracked candidate PDE and symbolic-computation repositories (pending independent FormalChem reproduction and auditing) to evaluate for `MaterialsAndSolidState` (Fick and Nernst–Planck transport PDEs) and `QuantumChemistry`.

### Reference-Only & Legacy Repositories (Unstated License or Lean 3)

The following works are valued literature references and sources of inspiration, **not** Lean 4 Lake dependencies, direct code-reuse sources, or independently verified by FormalChem:

- **[`ATOMSLab/LeanBET`](https://github.com/ATOMSLab/LeanBET)** (Lean 4; license unstated): Reported in its repository to formalize BET adsorption isotherm derivations (not independently reproduced by FormalChem); treated strictly as reference and inspiration rather than direct code reuse unless a compatible permissive license is declared and FormalChem's evaluation criteria are met. FormalChem avoids duplicating standalone BET libraries unless unified `ChemPaperLib` integration is needed.
- **[`ATOMSLab/LeanChemicalTheories`](https://github.com/ATOMSLab/LeanChemicalTheories)** (**Lean 3 `v3.51.1` legacy repository**; license unstated; [arXiv:2210.12150](https://arxiv.org/abs/2210.12150), *Formalizing Chemical Physics using the Lean Theorem Prover*): Reported as an early Lean 3 formalization of chemical physics and thermodynamics; noted as a historical reference and inspiration only, not a Lean 4 dependency or independently verified by FormalChem.

### License Hygiene

To preserve FormalChem's clean **Apache-2.0** licensing across `ChemPaperLib` and all downstream consumers, FormalChem separates eligible permissive dependencies, reference-only works, and excluded non-commercial datasets:

- **Direct code reuse & upstream Lake dependencies**: Only verified Apache-2.0- or MIT-compatible repositories—such as `Mathlib` (Apache-2.0), `leanprover-community/physlib` (Apache-2.0), `hyllios/lean_dft` (Apache-2.0), `the-matter-lab/fqchem` (Apache-2.0), `google-deepmind/formal-papers` (Apache-2.0), `openai/math` (Apache-2.0), `marpaia/crnt-lean` (MIT), and other verified Apache-2.0/MIT code modules—are eligible **for evaluation**, and may be adopted only after passing FormalChem's [Upstream Evaluation & Independent Reproduction Policy](#upstream-evaluation--independent-reproduction-policy) (license and commit-SHA provenance verification, independent semantic review, and full local reproduction and kernel axiom auditing in CI).
- **Reference / inspiration only**: Repositories whose license is unstated (e.g., `ATOMSLab/LeanBET`, `ATOMSLab/LeanChemicalTheories`) or legacy Lean 3 repositories are cited for literature context and design inspiration only, without direct code copying.
- **Excluded non-commercial / AI-restricted datasets**: The `LeanPhysBench` benchmark dataset distributed alongside `Lean4PHYS` carries CC BY-NC 4.0 and AI-training restrictions and is therefore excluded from FormalChem. By contrast, Apache-2.0 libraries (including `Physlib` and Apache-2.0 code modules) remain eligible for evaluation subject to FormalChem's license, provenance, and independent-reproduction requirements.

### FormalChem's Distinct Scope

FormalChem focuses on building a unified, reusable, cross-domain **`ChemPaperLib`** emphasizing deep analytic, geometric, convex-duality, and representation-theoretic proofs paired with explicit `ModelAssumptions` approximation-boundary auditing and reproducible kernel verification—bridging seamlessly with peer Lean 4 libraries rather than fragmenting chemistry into isolated standalone formula cards.

---

## Domain-by-Domain Formalization Plan

### 1. `Foundations` — Stoichiometry, Conservation & Units

- **SI / CODATA Dimensional Analysis** (`proved` in `v0.1` via `ChemPaperLib/Foundations/Units.lean`): Strongly typed dimensional quantities (`BaseDimension`, `Dimension`, `Quantity`), derived thermodynamic/electrochemical dimensions, and exact 2019 SI fundamental constants ($N_A$, $k_B$, $e$, $h$, $R = N_A k_B$, $F = N_A e$) with positivity and consistency theorems; Milestone 2 work on `Lean 4.36.0` plans to evaluate `Physlib/Units` (reported to provide `ISQDimensionBase` with calculus consistency, pending independent FormalChem verification) for type-compatible bridging rather than duplicating general physical unit infrastructure, while evaluating `RealLike`-style bridges between symbolic `Real` proofs and executable `Float` evaluation.
- **Periodic Table & Isotope Data** (`planned`): Typed representations of atomic number, mass number, nuclear charge, valence electron shells, and standard isotopic abundance simplices.
- **Stoichiometric Matrices & Conservation Laws** (`planned`): Species–reaction stoichiometry matrices $S$, elemental composition matrices $E$, mass/element/charge conservation ($E S = 0$), stoichiometric compatibility classes, and rank-nullity invariants linking reaction subspaces to conserved moieties.

### 2. `Structure` — Molecular Graphs, Stereochemistry & Symmetry

- **Molecular Graphs & Valence Invariants** (`planned`): Multigraph and weighted-graph models of chemical connectivity, valence and bond-order degree constraints, degree-sum / handshaking identities, and cyclomatic number (matching degree of unsaturation / ring-plus-double-bond equivalence when bond orders are encoded as edge multiplicities).
- **Stereochemistry & Permutation Chirality** (`planned`): Oriented tetrahedral centers modeled via $S_4 / A_4$ parity, enantiomeric inversion, cis/trans double-bond invariants, and formalization of canonical priority-based configurational descriptors.
- **Molecular Point Groups & Crystallographic Space Groups** (`planned`): Finite subgroups of $O(3)$ (Schoenflies classes such as $C_n, D_n, C_{nv}, D_{nh}, T_d, O_h, I_h$), crystallographic restriction theorem, symmetry operations on molecular orbitals, and character orthogonality relations.

### 3. `QuantumChemistry` — Electronic Structure Bridges, Representability & Orbital Symmetry

Because [`hyllios/lean_dft`](https://github.com/hyllios/lean_dft) and [`the-matter-lab/fqchem`](https://github.com/the-matter-lab/fqchem) report extensive Apache-2.0 formalizations covering basic Rayleigh–Ritz bounds, Hohenberg–Kohn theorems, standard Levy–Lieb / Kohn–Sham DFT, and 1-RDM $N$-representability (pending independent FormalChem reproduction and auditing), FormalChem prioritizes evaluating and—where audited—bridging those upstream libraries on `Lean 4.36.0` rather than reimplementing basic DFT foundations prematurely, while focusing `ChemPaperLib.QuantumChemistry` on unformalized chemistry-specific gaps:

- **Upstream DFT & Electronic-Structure Bridges (`lean_dft` / `fqchem`)** (`planned`): Compatibility interfaces on `Lean 4.36.0`—contingent on independent reproduction, semantic review, and kernel auditing—connecting `ChemPaperLib` types and `ModelAssumptions` to reported modules in [`hyllios/lean_dft`](https://github.com/hyllios/lean_dft) (Hohenberg–Kohn, Kohn–Sham, Lieb functional, TDDFT, molecular Schrödinger / HVZ / HF / Green's functions) and [`the-matter-lab/fqchem`](https://github.com/the-matter-lab/fqchem) (Rayleigh–Ritz, 1-RDM $N$-representability, molecular HK, VMC/AFQMC/MPS/VQE/ONIOM/Qubitization).
- **Kohn–Sham Representability Counterexamples & Approximation-Boundary Auditing** (`planned`): Investigation and formalization of Kohn–Sham representability obstructions—informed by reported counterexample analyses (e.g., `openai/math` Family 278; manuscript not yet peer-reviewed, Lean-formalized, or independently verified by FormalChem) on local-potential $L^{3/2} + L^\infty$ ensemble representability—together with explicit `ModelAssumptions` auditing of unique-continuation, basis-truncation, and exchange-correlation validity regimes.
- **Interfacial Electrochemistry Electronic Structure** (`planned`): Unformalized electronic-structure models of electrified solid–liquid interfaces (electrode work function, potential of zero charge, grand-canonical electron chemical potential, and adsorbate–surface coupling linking `QuantumChemistry` to `Electrochemistry` and `SurfaceAndCatalysis`).
- **Born–Oppenheimer Separation & Parametric Derivatives** (`planned`): Explicit adiabatic / clamped-nuclei `ModelAssumptions` separating electronic parametric Hamiltonians $H_{\text{el}}(R)$ from nuclear motion, together with Hellmann–Feynman and molecular virial regularity boundaries defining potential energy surfaces cleanly without conflating approximation with exact identity.
- **Woodward–Hoffmann Orbital Symmetry Rules** (`planned`): Formal conservation of orbital symmetry along symmetry-preserving reaction coordinates for electrocyclic, cycloaddition, and sigmatropic pericyclic reactions via orbital/state correlation parity.

### 4. `Thermodynamics` — Axiomatic & Irreversible Thermodynamics

Because `Physlib/Thermodynamics` is reported as minimal, chemical thermodynamics—spanning Lieb–Yngvason axiomatic entropy, chemical potentials, Gibbs–Duhem relations, and phase equilibria—is a primary greenfield priority for `ChemPaperLib`:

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

- **Chemical Reaction Network Theory (CRNT)** (`proved` in Milestone 1 / `v0.2`, `standard_only`): Formal definitions of species, complexes, linkage classes, deficiency $\delta = n - \ell - s$, and mass-action kinetics (`ChemPaperLib/Kinetics/Network.lean` [`M1-Network`] and `ChemPaperLib/Kinetics/MassAction.lean` [`M1-MassAction`]), Feinberg Deficiency Zero and Deficiency One theorems (`M1-B1`), and unified `ChemPaperLib` formulations plus compact self-contained [`ComparatorChallenges`](ComparatorChallenges/README.md) and [`Conjectures`](Conjectures/README.md) verification targets for the Complex-Balanced Global Attractor Conjecture (`M1-B2`, `M1-GAC-Conjecture`, `M1-GAC-Comparator`), building on the vendored Apache-2.0 weakly reversible persistence modules adapted from [`openai/math`](https://github.com/openai/math) Family 149 and [`BitMiracle-AI/detailed-balance-gac`](https://github.com/BitMiracle-AI/detailed-balance-gac) (independently compiled and kernel-verified in FormalChem) and respectfully acknowledging independent prior-art work reported in [`marpaia/crnt-lean`](https://github.com/marpaia/crnt-lean) (MIT; not independently reproduced by FormalChem).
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

- **Bravais Lattices & Reciprocal Space** (`planned`): Discrete rank-$d$ lattices in $\mathbb{R}^d$, dual/reciprocal lattice bases ($a_i \cdot b_j = 2\pi \delta_{ij}$), Wigner–Seitz cells, and first Brillouin zone geometry—evaluating reported `Physlib/CondensedMatter/Crystal/` (`Basic`, `Bravais/`, `Embedding`, `PeriodicGraph`, `Symmetry`) and staging `PhyslibAlpha/CondensedMatter/` (`Reciprocal.lean`) modules for future audited bridging rather than duplicating upstream lattice infrastructure prematurely.
- **Bloch's Theorem & Basic Band Theory** (`planned`): Commutation of translation operators with periodic Hamiltonians, Bloch wave decomposition $\psi_{n,k}(r) = e^{ik\cdot r} u_{n,k}(r)$, and energy-band periodicity and symmetry properties—evaluating reported `PhyslibAlpha/CondensedMatter/` (`Bloch/FiniteBloch.lean`, `Bloch/Spectrum.lean`) modules as they mature and pass independent FormalChem verification.
- **Thermodynamic Convex-Hull Phase Stability** (`planned`): Lower convex envelope of formation energy over composition simplices, phase coexistence tie-lines, energy-above-hull ($E_{\text{hull}} \ge 0$) stability criteria, and machine-checkable common-tangent / phase-decomposition certificates.
- **Fickian & Nernst–Planck Transport** (`planned`): Flux conservation equations, Fick's laws, and Nernst–Planck electrodiffusion equations with zero-flux Boltzmann/Donnan equilibrium solutions (evaluating `PDEAtlas` and `SymLean` as tracked candidate PDE/symbolic dependencies, pending independent verification).

### 10. `OrganicAndInorganic` — Coordination, Electron Counting & Supramolecular

- **Coordination Complexes & Ligand-Field Splitting** (`planned`): Group-theoretic splitting of $d$-orbital manifolds under octahedral ($O_h$), tetrahedral ($T_d$), and square-planar ($D_{4h}$) ligand fields, plus crystal-field stabilization energy bounds.
- **Electron-Counting & Wade–Mingos Rules** (`planned`): Formal 18-electron rule bookkeeping for transition-metal complexes and Wade–Mingos polyhedral skeletal electron pair (PSEP) topological invariants for *closo*, *nido*, and *arachno* clusters.
- **Physical Organic LFER & Supramolecular Host–Guest Equilibria** (`planned`): Linear free-energy relationships (Hammett and Brønsted correlations under explicit `ModelAssumptions`) and supramolecular host–guest binding isotherms under `OrganicAndInorganic.Supramolecular`. *(Note: Flory–Stockmayer gelation and polymer statistics now live in domain 14, `PolymerAndSoftMatter`.)*

### 11. `Biochemistry` — Stoichiometric & Metabolic Network Analysis

- **Stoichiometric Flux Balance Analysis (FBA)** (`planned`): Steady-state flux polyhedra $\{v \mid S v = 0,\; l \le v \le u\}$, feasibility, boundedness, and linear-programming optimality certificates for metabolic objectives.
- **Elementary Flux Modes (EFMs)** (`planned`): Support-minimal nonzero vectors in the pointed irreversible steady-state flux cone, conformal decomposition theorems, and thermodynamic loop-law filtering.
- **Metabolic Control Analysis (MCA)** (`planned`): Formal proofs of the flux control summation theorem ($\sum_i C_i^J = 1$), concentration control summation theorem ($\sum_i C_i^{X_k} = 0$), and elasticity connectivity theorems.

### 12. `Dynamics` — Shared Dynamical Systems Infrastructure

- **Forward Trajectories & Positive-Orthant / Simplex Invariance** (`proved` in Milestone 1 / `v0.2` via `ChemPaperLib/Dynamics/Flow.lean` [`M1-Flow`] and paper invariance lemmas, `standard_only`): Global forward-solution predicates, continuation and uniqueness interfaces, and positive-orthant / conservation-simplex trajectory invariance used across CRNT and surface microkinetics.
- **Lyapunov, LaSalle & Chetaev Stability** (`proved` in Milestone 1 / `v0.2` via `ChemPaperLib/Dynamics/Flow.lean`, `Papers/DeficiencyTheory`, and `Papers/ComplexBalancedGAC`, `standard_only`): Horn–Jackson pseudo-Helmholtz free energy (`hornJacksonEnergy_nonneg`), entropy-dissipation Lyapunov stability, local asymptotic stability, and Wiuf Chetaev boundary-exclusion inequalities.
- **Bounded-Speed Descent & Confinement** (`proved` in Milestone 1 / `v0.2` via `ChemPaperLib/Dynamics/Flow.lean` and `Papers/ComplexBalancedGAC`, `standard_only`): Trajectory confinement, persistence barriers, and `BoundedSpeedDescent` machinery supporting global convergence across kinetics and catalysis.

*All initial formalization targets in Domains 13–19 below are designed for pure **`Mathlib v4.36.0`** (calculus, linear algebra, convex analysis, group representations, and elementary ODEs) with zero unverified external library dependencies, explicit typed `ModelAssumptions`, and non-vacuous satisfiability witnesses.*

### 13. `AnalyticalChemistry` — Analytical Chemistry & Chemometrics

Planned sub-namespaces: `AcidBase`, `Spectrophotometry`, `Chromatography`, `Chemometrics`.

- **Henderson–Hasselbalch & Van Slyke Buffer Capacity Maximum** (`planned`): Under explicit dilute-solution and negligible water-autoionization `ModelAssumptions`, proof that monoprotic acid–base titration curves are strictly monotone and that buffer capacity $\beta = dC_b / d\mathrm{pH} > 0$ achieves its unique local maximum at $\mathrm{pH} = \mathrm{p}K_a$.
- **Multicomponent Beer–Lambert Identifiability & Perturbation Bounds** (`planned`): Proof that full column rank of the molar absorptivity matrix $E$ is necessary and sufficient for unique linear concentration inversion, paired with operator-norm error bounds mapping absorbance measurement noise to concentration uncertainty.
- **van Deemter Plate-Height Optimality & Purnell Resolution** (`planned`): For $H(u) = A + B/u + Cu$ ($A \ge 0$, $B, C > 0$), proof of the unique global minimum $H_{\min} = A + 2\sqrt{BC}$ at optimal linear velocity $u_{\mathrm{opt}} = \sqrt{B/C}$, together with monotonicity of chromatographic resolution under Purnell's equation.
- **Linear Calibration OLS Optimality & IUPAC Limit-of-Detection Lower Bounds** (`planned`): Gauss–Markov minimum-variance optimality of ordinary least-squares linear calibration estimators and strict lower bounds on IUPAC detection limits at fixed signal-to-noise ratios.

### 14. `PolymerAndSoftMatter` — Polymer & Soft-Matter Chemistry

Planned sub-namespaces: `StepGrowth`, `Gelation`, `Solutions`, `ChainStatistics`, `SelfAssembly`.

- **Carothers Equation & Schulz–Flory Molecular-Weight Dispersity** (`planned`): Exact number-average and weight-average degrees of polymerization for ideal linear step-growth geometric distributions, proving dispersity $Đ = M_w / M_n = 1 + p < 2$ for $0 \le p < 1$.
- **Flory–Stockmayer Gelation Threshold** (`planned`): Random branching-tree / percolation model of ideal $f$-functional ($f \ge 3$) step-growth polymerization, proving critical gelation conversion $p_c = \frac{1}{f - 1}$, closed-form molecular-weight moments, and divergence $DP_w \to +\infty$ as $p \uparrow p_c$.
- **Flory–Huggins Solution Spinodal & Critical Consolute Point** (`planned`): Derivation of the spinodal boundary from the second derivative of the Flory–Huggins mixing free energy, proving the unique critical volume fraction $\phi_c = (1 + \sqrt{N})^{-1}$ and critical interaction parameter $\chi_c = \frac{1}{2}(1 + N^{-1/2})^2$ for degree of polymerization $N \ge 1$.
- **Freely Jointed Chain (FJC) Statistics & Langevin Force–Extension Monotonicity** (`planned`): Mean-square end-to-end distance $\langle \|R\|^2 \rangle = N b^2$ for isotropic $N$-segment chains, strict monotonicity of the Langevin force–extension response, and its linear Hookean small-force limit.

### 15. `ChemicalEngineering` — Chemical Engineering, Transport & Reactor Theory

Planned sub-namespaces: `Reactors`, `Transport`, `Separations`, `ProcessSafetyAndGreen`.

- **PFR vs. CSTR Conversion Dominance for Positive-Order Kinetics** (`planned`): For strictly increasing positive rate laws $r(C)$, proof that achieving a given conversion requires strictly smaller residence time in an ideal plug-flow reactor (PFR) than in a single ideal continuous stirred-tank reactor (CSTR), and that an $N$-CSTR cascade approaches PFR performance monotonically as $N$ grows.
- **Thiele Modulus & Catalyst Effectiveness Factor Bounds** (`planned`): For isothermal first-order reaction–diffusion in slab and spherical catalyst pellets, proof that the effectiveness factor $\eta(\phi) = \tanh(\phi)/\phi$ (slab) satisfies $0 < \eta(\phi) \le 1$, is strictly decreasing, approaches $1$ as $\phi \to 0$, and is asymptotic to $1/\phi$ as $\phi \to \infty$.
- **Fenske Minimum Theoretical Stages & Kremser Absorption Recovery** (`planned`): Under constant relative volatility $\alpha > 1$ `ModelAssumptions`, exact derivation of the Fenske total-reflux minimum stage count and the finite-stage countercurrent Kremser geometric-series absorption recovery identity.
- **Semenov Thermal-Runaway Criterion & Green-Chemistry Conservation Bounds** (`planned`): Under the Frank-Kamenetskii exponential approximation and Newtonian heat loss, proof of the critical tangency Semenov number $\psi_c = 1/e$; paired with `Foundations.Stoichiometry` conservation bounds proving atom economy $0 < \mathrm{AE} \le 1$ and stoichiometric lower bounds on the E-factor.

### 16. `SpectroscopyAndPhotochemistry` — Spectroscopy & Photochemistry

Planned sub-namespaces: `SelectionRules`, `Vibrational`, `Lineshapes`, `Photochemistry`.

- **Rule of Mutual Exclusion for Centrosymmetric Molecules** (`planned`): For molecular point groups containing the inversion operation $i$, irreducible character parity proof that electric-dipole-active ($u$, infrared) and polarizability-active ($g$, Raman) fundamental transitions are mutually exclusive.
- **Jablonski Quantum-Yield Conservation & Stern–Volmer Quenching Law** (`planned`): From linear steady-state excited-state balance equations, proof that competing deactivation quantum yields sum to at most $1$ and exact derivation of the dynamic quenching law $\Phi_0 / \Phi = 1 + K_{\mathrm{SV}} [Q]$.
- **Lorentzian Lineshapes & Steady-State Bloch Absorption/Dispersion** (`planned`): Proof that the one-sided Fourier transform of a single complex damped exponential $e^{-(1/T_2)t} e^{i\omega_0 t}$ ($t \ge 0$) yields an absorptive Lorentzian peak with exact angular-frequency full width at half maximum $\mathrm{FWHM} = 2 / T_2$, and that steady-state solutions of the Bloch equations recover the same Lorentzian absorption/dispersion profile in the weak-excitation (unsaturated) limit.
- **Morse Anharmonic Levels & Birge–Sponer Dissociation Sum** (`planned`): Proof that quadratic vibrational energy spacing $\Delta G_{v+1/2} = \omega_e - 2\omega_e x_e (v + 1)$ admits only finitely many bound levels and yields an exact discrete dissociation-energy upper bound.

### 17. `NuclearAndRadiochemistry` — Nuclear, Radio- & Isotope Chemistry

Planned sub-namespaces: `DecayChains`, `NuclearStructure`, `IsotopeEffects`.

- **Bateman Decay-Chain Solutions, Conservation & Equilibrium Limits** (`planned`): Explicit Bateman solutions for serial radioactive decay ODEs with distinct active decay constants $\lambda_1, \dots, \lambda_n > 0$ terminating in a stable daughter ($\lambda_{n+1} = 0$), proving non-negativity, conservation of total nuclide count across the chain plus stable daughter (equivalently chain sum plus cumulative terminal outflow), and asymptotic secular ($\lambda_1 \ll \lambda_2$) and transient ($\lambda_1 < \lambda_2$) equilibrium limits.
- **Bethe–Weizsäcker Valley of Beta Stability** (`planned`): Strict convexity in atomic number $Z$ at fixed mass number $A$ of the semi-empirical liquid-drop mass formula, determining the unique continuous most-stable nuclear charge $Z^*(A)$.
- **Rayleigh Isotope Fractionation Law** (`planned`): Integration of the open-system differential fractionation equation yielding $R / R_0 = f^{\alpha - 1}$ and monotonicity of isotopic enrichment governed by the sign of $\alpha - 1$.
- **Harmonic Zero-Point Kinetic Isotope Effect (KIE) & Classical High-$T$ Limit** (`planned`): Under a primary transition-state harmonic model in which a single reactant stretching mode ($\omega_H > \omega_D$) is lost along the reaction coordinate while spectator modes cancel, proof that the vibrational rate ratio $k_H / k_D = \sinh(\hbar\omega_H / (2k_B T)) / \sinh(\hbar\omega_D / (2k_B T))$ satisfies $k_H / k_D > 1$ for all $T > 0$ (exponentially enhanced in the zero-point-energy regime) and converges to $\omega_H / \omega_D$ (the square-root reduced-mass ratio under an isotope-invariant force constant) as $T \to \infty$.

### 18. `ComputationalChemistry` — Computational Chemistry, Potential Energy Surfaces & Equivariant ML Foundations

Planned sub-namespaces: `Equivariance`, `PotentialEnergySurfaces`, `MolecularDynamics`, `BasisSets`.

- **$O(3)$-Equivariant Conservative Forces & Zero Net Force/Torque for $E(3)$-Invariant PES** (`planned`): For any differentiable potential energy surface $V : (\mathbb{R}^3)^N \to \mathbb{R}$ invariant under translations and orthogonal transformations $O(3)$, proof that the conservative force field $F = -\nabla V$ is $O(3)$-equivariant and satisfies $\sum_i F_i = 0$ and $\sum_i r_i \times F_i = 0$.
- **Velocity Verlet Time-Reversibility, Symplecticity & Volume Preservation** (`planned`): Kick–Drift–Kick shear factorization proving exact time-reversibility ($\Phi_{-\Delta t} \circ \Phi_{\Delta t} = \mathrm{id}$), symplecticity ($D\Phi^\top J D\Phi = J$), and unit Jacobian determinant (Liouville phase-space volume preservation).
- **Hylleraas–Undheim–MacDonald Nested Basis-Set Interlacing** (`planned`): For nested finite-dimensional variational subspaces $V_n \subset V_{n+1}$, symmetric-matrix Cauchy interlacing proof that Rayleigh–Ritz eigenvalues converge monotonically from above: $\lambda_k^{(n+1)} \le \lambda_k^{(n)} \le \lambda_{k+1}^{(n+1)}$.
- **PES Stationary-Point Hessian Index & First-Order Saddle Descent Cone** (`planned`): Formal characterization of local minima (Hessian index 0) and first-order transition states (index 1), proving the existence of a local strictly energy-decreasing path along the unique negative-eigenvalue direction.

### 19. `EnvironmentalAndGeochemistry` — Atmospheric, Environmental & Geochemistry

Planned sub-namespaces: `Pourbaix`, `AquaticEquilibria`, `AtmosphericCycles`, `BoxModels`.

- **Pourbaix ($E_h$–$\mathrm{pH}$) Convex Polygonal Stability Partition** (`planned`): From Nernst and acid–base free-energy minimization, proof that species predominance domains in the $(E_h, \mathrm{pH})$ plane are convex intersections of affine half-spaces, characterizing the water stability window and triple-point coexistence equations.
- **Aquatic Carbonate Bjerrum Simplex, Alkalinity & Revelle Buffer Factor** (`planned`): Proof that carbonate speciation fractions satisfy $\alpha_0 + \alpha_1 + \alpha_2 = 1$ with exact $\mathrm{pH}$-monotonicity intervals, conservation of carbonate alkalinity under $\mathrm{CO}_2$ exchange, and strict positivity of the Revelle buffer factor.
- **Leighton $\mathrm{NO}_x$–$\mathrm{O}_3$ Photostationary State & Chapman Ozone Cycle** (`planned`): Proof of unique positivity of the photostationary ozone concentration $[\mathrm{O}_3] = J_{\mathrm{NO}_2}[\mathrm{NO}_2]/(k[\mathrm{NO}])$ and analytic steady-state radical bounds for the Chapman stratospheric ozone cycle.
- **Linear Geochemical Box-Model Residence-Time Identity** (`planned`): For open linear Metzler compartment models separating conservative internal exchange from system outflow, assuming every compartment has a directed path to an external outflow (so $-A$ is a nonsingular M-matrix) and nonnegative external inflow $b \ge 0$ with positive total inflow $F_{\mathrm{in}} = \mathbf{1}^\top b > 0$, proof of the unique nonnegative steady-state reservoir vector $M^* = (-A)^{-1} b$ (strictly positive when every compartment is reachable from positive inflows) and the global mean residence-time identity $\tau = (\mathbf{1}^\top M^*) / F_{\mathrm{in}}$.

### Supporting Namespaces (`Megatheorems` & `Meta`)

- **`ChemPaperLib/Megatheorems/`** (`v0.1` infrastructure ready): Audited upstream textbook axioms pending discharge, tracked in `registry.yaml` for systematic discharge (see [`ChemPaperLib/Megatheorems/README.md`](ChemPaperLib/Megatheorems/README.md)).
- **`ChemPaperLib/Meta/`** (`proved` in `v0.1`, updated to 21 domains): Typed domain enums, entry kinds, proof statuses, and axiom profiles (`ChemPaperLib/Meta/Status.lean`).

### Cross-Cutting Sub-Namespaces

To maintain complete disciplinary coverage without fragmenting the top-level taxonomy, six interdisciplinary subfields map cleanly onto explicit sub-namespaces within the 19 scientific domains:

| Cross-Cutting Subfield | Target Sub-Namespace(s) | Representative Scope |
|---|---|---|
| Solutions & Electrolytes | `Thermodynamics.SolutionsAndElectrolytes` | Activity coefficients, Debye–Hückel / Pitzer models, osmotic pressure, Donnan equilibria (reused by `Electrochemistry`) |
| Colloid & Interface | `SurfaceAndCatalysis.ColloidAndInterface` | DLVO stability, Young–Laplace & Kelvin equations, electrical double layers, CMC (bridging `PolymerAndSoftMatter.SelfAssembly`) |
| Medicinal Chemistry, Chemical Biology & PK/PD | `Biochemistry.MedicinalAndPKPD` | Receptor–ligand binding equilibria (Hill, Cheng–Prusoff) and compartmental PK/PD ODEs (reusing `Dynamics`) |
| Chemical Topology & Supramolecular Chemistry | `Structure.ChemicalTopology` + `OrganicAndInorganic.Supramolecular` | Molecular knots, catenanes, rotaxanes (`Structure`), and host–guest binding isotherms (`OrganicAndInorganic`) |
| Astrochemistry & Plasma Chemistry | `Kinetics.AstroAndPlasma` + `StatisticalMechanics.IonizationEquilibria` | Extreme-regime reaction networks, low-temperature tunneling kinetics, and Saha ionization equilibria |
| Process Safety & Green Chemistry | `ChemicalEngineering.ProcessSafetyAndGreen` | Thermal-runaway stability boundaries, atom economy, and stoichiometric E-factor bounds (reusing `Foundations.Stoichiometry`) |

---

## Phased Release Plan

| Phase | Target Scope | Primary Domains | Status |
|---|---|---|---|
| **`v0.1` — Infrastructure, CI & Core Foundations** | Initial Lean 4.34.1 + Mathlib `v4.34.1` build, kernel axiom CI (`verify_axioms.sh`, `check_repo.py`), initial `Meta.Status` & `Foundations.Units` modules, `Megatheorems` registry, whole-chemistry roadmap | `Meta`, `Foundations`, `Megatheorems` | Completed |
| **Milestone 1 (`v0.2`) — CRNT & Electrocatalysis Vertical Slice + `v4.36.0` CI Hardening** | **82 kernel-verified theorems** across 14 audited entries (`standard_only`, zero `sorry`) verified on **Lean 4.36.0 / Mathlib `v4.36.0`** with hardened `v0.2` CI guards: 8 core `ChemPaperLib` modules (49 theorems), 4 complete paper formalizations (`M1-B1` Deficiency Theory, `M1-B2` Complex-Balanced GAC, `M1-A1` HER/OER Electrocatalysis, `M1-A2` Frumkin/Temkin Multistationarity; 31 theorems), `M1-GAC-Conjecture` (1 theorem), and `M1-GAC-Comparator` (1 theorem) | `Kinetics`, `SurfaceAndCatalysis`, `Electrochemistry`, `Thermodynamics`, `Dynamics` | **`proved` (Current Release)** |
| **Milestone 2 (`v0.3+` candidates) — Cross-Chemistry Expansion** | Audited ecosystem evaluation & bridging (`Physlib`, `formal-papers`, `lean_dft`, `fqchem`, subject to independent reproduction and CI verification) plus five prioritized whole-chemistry tracks (detailed below) covering stoichiometry/FBA, axiomatic thermodynamics & phase equilibria, phase-diagram convex hulls, chemical group representation theory, and QSSA / electronic-structure approximation-boundary auditing | All 19 scientific domains | `planned` |

### Toolchain & Infrastructure Evolution

- **Ecosystem Toolchain Convergence (`Lean 4.36.0` / `Mathlib v4.36.0`)** (`completed`): Upgraded from the initial `v0.1` baseline (`Lean 4.34.1` / `Mathlib v4.34.1`) to **`Lean 4.36.0` / `Mathlib v4.36.0`**, with all 82 kernel-checked Milestone 1 theorems re-verified under `standard_only` axioms and zero `sorry`, placing FormalChem on the same Lean release line as major Apache-2.0 scientific libraries for future audited evaluation.
- **`v0.2` CI Hardening** (`completed`):
  - *Compiler-trust & soundness guards*: `scripts/check_repo.py` scans project and vendored Lean sources (`vendor/openai-math-persistence/`) to reject `sorry`, `admit`, `unsafe`, `implemented_by`, `native_decide`, `import all`, `@[csimp]`, `@[extern]`, and misplaced `axiom` declarations, while `scripts/verify_axioms.sh` and `registry.yaml` validation unconditionally reject `sorryAx`, `Lean.ofReduceBool`, and `Lean.trustCompiler` in Lean 4 kernel axiom checks.
  - *Automated megatheorem contagion firewall*: `scripts/check_repo.py` enforces Megatheorem Criterion 6 in CI by blocking global (non-`local`, non-`scoped`) automation attributes (`simp`, `grind`/`grind!`/`grind?`/`grind!?`, `aesop`, `instance`, `default_instance`) applied via either inline `@[...]` or standalone `attribute [...]` commands on axioms in `ChemPaperLib/Megatheorems/`.
  - *`ChemPaperLib` layer-import boundary*: `scripts/check_repo.py` enforces that `ChemPaperLib.lean` and `ChemPaperLib/` core modules never import `Papers`, `Conjectures`, or `ComparatorChallenges`.
- **Planned Infrastructure Hardening (`v0.3+` / `formalization.yaml v0.4`)** (`planned`):
  - *Staging namespace & sidecar annotations (`planned`)*: introduce an optional **`ChemPaperLibAlpha`** staging namespace guarded by `noAlphaImports` so stable modules never import experimental declarations, alongside sidecar literature **`annotations/`**.
  - *Statement-signature verification, `VacuityAudit`, `premise_gaps` & `formalization.yaml v0.4` (`planned`)*: add automated `comparator`-style definitional signature checks for [`ComparatorChallenges/`](ComparatorChallenges/README.md), **`VacuityAudit`** checks confirming that `ModelAssumptions` hypotheses are satisfiable/non-vacuous, and a **`formalization.yaml v0.4`** schema extension introducing explicit **`premise_gaps`** catalog metadata so any remaining modeling or mathematical gap is surfaced transparently.
  - *Domain-scoped automation (`planned`)*: introduce domain-scoped `simp` attribute sets (`chem_stoich`, `chem_thermo`, `chem_kinetics`) so domain rewriting stays predictable and modular without polluting global tactic search.

### Prioritized Milestone 2 Expansion Tracks (`planned`)

The following five cross-chemistry tracks are prioritized **candidate** modules for Milestone 2 (`v0.3+`), selected for Mathlib 4 readiness, cross-domain reuse in `ChemPaperLib`, and maintainer/community claiming:

1. **`Foundations` + `Biochemistry` — Stoichiometry, Flux Cones & FBA** (`planned`): Element and charge conservation ($E S = 0$), Gordan-type positive-integer reaction balancing, elementary flux mode (EFM) extreme-ray cones, and flux balance analysis (FBA) convex duality with conserved metabolite pools.
2. **`Thermodynamics` — Axiomatic Entropy & Phase Equilibria** (`planned`): Manifold-free Lieb–Yngvason order-and-convexity existence and uniqueness of entropy, chemical potentials, Legendre–Fenchel thermodynamic stability (evaluating reported `PaperLib` convex-duality tools subject to independent reproduction and auditing), and a rigorous Gibbs phase rule under explicit regularity hypotheses—targeting a primary greenfield gap reported as minimal in `Physlib/Thermodynamics`.
3. **`MaterialsAndSolidState` — Phase-Diagram Convex Hull & Certified Decomposition** (`planned`): Compositional phase-diagram convex-hull stability and machine-checkable common-tangent / phase-decomposition certificate verification, evaluating reported `Physlib/CondensedMatter/Crystal/` (`Basic`, `Bravais/`, `Embedding`, `PeriodicGraph`, `Symmetry`) and staging `PhyslibAlpha/CondensedMatter/` (`Reciprocal.lean`, `Bloch/FiniteBloch.lean`, `Bloch/Spectrum.lean`) modules for future audited bridging rather than duplicating them prematurely.
4. **`OrganicAndInorganic` + `Structure` — Group Representation Theory in Chemistry** (`planned`): Character-theoretic crystal-field splitting ($O_h / T_d$), group-theoretic Jahn–Teller symmetry breaking, and Woodward–Hoffmann orbital-symmetry parity conservation.
5. **`QuantumChemistry` + `Biochemistry` — Approximation-Boundary Auditing & Unformalized Gaps** (`planned`): Singular-perturbation $O(\varepsilon)$ trajectory error bounds for the Michaelis–Menten quasi-steady-state approximation (QSSA), moving beyond algebraic steady-state substitution, paired with audited evaluation and bridging of `lean_dft` and `fqchem` on `Lean 4.36.0` focused on interfacial electrochemistry electronic structure and Kohn–Sham representability boundaries/counterexamples rather than reimplementing basic DFT prematurely.

**Cross-cutting reuse & interoperability notes for Milestone 2:**
- Evaluate reported `Physlib/Units` (`ISQDimensionBase`), `Physlib/CondensedMatter/Crystal/`, `PhyslibAlpha/CondensedMatter/`, `lean_dft`, and `fqchem` modules on `Lean 4.36.0` under FormalChem's [Upstream Evaluation & Independent Reproduction Policy](#upstream-evaluation--independent-reproduction-policy), adopting bridges only after independent reproduction, semantic review, and kernel auditing.
- Evaluate `RealLike`-style proof/numeric interfaces in `Foundations` and `SurfaceAndCatalysis` (pending independent verification) so symbolic `Real` theorems can be linked cleanly to executable `Float` calculations.
- Avoid reimplementing existing standalone single-topic libraries (such as BET adsorption or Lennard-Jones potentials) unless required for unified `ChemPaperLib` integration.

---

## Proposing or Claiming Roadmap Targets

Contributors from any branch of chemistry, chemical engineering, or Lean 4 formalization are invited to claim Milestone 2+ items or propose new papers and open conjectures:

1. Review [`CONTRIBUTING.md`](CONTRIBUTING.md) and [`AI-POLICY.md`](AI-POLICY.md).
2. For open problems, check [`Conjectures/README.md`](Conjectures/README.md).
3. For reusable core library modules, open a proposal referencing the target domain in `ChemPaperLib/` and explicitly specify the `ModelAssumptions` boundary before writing proofs.
