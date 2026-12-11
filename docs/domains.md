# Domain Catalogue

> 中文版： [`zh-CN/domains.md`](zh-CN/domains.md)。英文页为准；两页在同一次提交内维护。

The 22 registered domains—19 scientific plus the `Composition` interface domain, `Megatheorems` and `Meta`—define where chemistry lives in the repository. This page records what is verified in each, the assumptions the results are conditioned on, and what remains open. Counts and theorem names are those of [`formalization.yaml`](../formalization.yaml) and [`PROOFS.md`](../PROOFS.md); the entry-level narrative below is a reading aid, not a second source of truth.

For how statuses and axiom profiles are defined, see [`architecture.md`](architecture.md). For the audit that produces them, [`verification.md`](verification.md).
## Status summary

- **All 20 catalog domains now carry kernel-verified modules**—the 19 scientific domains plus the `Composition` interface domain—alongside the `Meta` and `Megatheorems` infrastructure namespaces. The registry holds **95 entries**: 87 `proved` entries with **1,460 theorems**, plus 8 `statement_audited` entries carrying 18 audited declarations: eight unproved general targets and ten witnesses and sanity lemmas; 21 of the 22 registered namespaces have entries, and `Megatheorems` holds no registered axiom.
- **By layer:** foundations 9 entries / 98 theorems; core physical and theoretical chemistry 38 / 463; chemical subdisciplines and computation 19 / 282; materials, interfaces and applied chemistry 29 / 617.
- **`Megatheorems`** is the registry for audited upstream axioms and is empty, so every registered theorem uses the `standard_only` profile: `propext`, `Classical.choice`, `Quot.sound`. Vendored code compiled from upstream modules is identified per entry.
- **Next coverage line** is not another domain but depth: foundation module targets not yet in the registry, classical hard theorems stated as comparator challenges, and genuinely open conjectures are tracked separately. See the two participation paths in [`CONTRIBUTING.md`](../CONTRIBUTING.md).

## Domain layers

The 22 registered namespaces are unchanged; for navigation the repository presents them in four layers. `Dynamics` sits with the systems foundation rather than with a chemical subdiscipline, because what it provides is trajectory vocabulary reused across domains.

| Layer | Domains | Count |
|---|---|---|
| **1. Mathematical & Systems Foundations** | `Foundations`, `Dynamics`, `Composition`, `Megatheorems`, `Meta` | 5 |
| **2. Core Physical & Theoretical Chemistry** | `Structure`, `QuantumChemistry`, `Thermodynamics`, `StatisticalMechanics`, `Kinetics`, `SpectroscopyAndPhotochemistry` | 6 |
| **3. Chemical Subdisciplines & Computation** | `OrganicAndInorganic`, `AnalyticalChemistry`, `Biochemistry`, `NuclearAndRadiochemistry`, `ComputationalChemistry` | 5 |
| **4. Materials, Interfaces & Applied Chemistry** | `SurfaceAndCatalysis`, `Electrochemistry`, `MaterialsAndSolidState`, `PolymerAndSoftMatter`, `ChemicalEngineering`, `EnvironmentalAndGeochemistry` | 6 |

---

## 1. Mathematical & Systems Foundations

### `Foundations` — 5 entries, 64 theorems


| Entry | Module | Theorems | Content |
|---|---|---|---|
| `CORE-FOUND-01` | `Foundations/Units.lean` | 16 | Typed dimensions and quantities, derived thermodynamic and electrochemical dimensions, exact 2019 SI defining constants ($N_A$, $k_B$, $e$, $h$) with positivity, and $R = N_A k_B$, $F = N_A e$ defined as products |
| `M2-Stoichiometry` | `Foundations/Stoichiometry.lean` | 15 | Integer/rational/real stoichiometry matrices, element and charge balance $ES = 0$, conservation subspaces, rank–nullity, compatibility classes, open-system block conservation |
| `M2-Farkas` | `Foundations/Farkas.lean` | 8 | Finitely generated cone closure, matrix Farkas equality and inequality alternatives, rational and natural positive kernel lifting, integer Gordan and Stiemke alternatives |
| `M2-ReactionBalancing` | `Foundations/ReactionBalancing.lean` | 10 | Nontrivial and strictly positive natural-number balancing criteria with impossibility certificates; network steady-state flux criteria |
| `M4-W2-JensenConvexity` | `Foundations/JensenConvexity.lean` | 15 | Jensen's inequality, the second-derivative characterization of convexity, local minima of convex functions are global with strict-convexity uniqueness, closure of convexity under sums, addition of linear terms and pointwise maxima, and convexity of nonnegative quadratic potentials |

*Assumptions.* Stoichiometry is exact integer arithmetic with no thermodynamic content. The underlying cone and alternative results are stated over a linearly ordered field; the public balancing criteria use integer element matrices with natural-number coefficients and real separating certificates. Nothing here assumes a rate law.

*Open.* Periodic-table and isotope data as typed structures with standard abundance simplices; audited bridging to an external unit system for physical dimensions.

### `Dynamics` — shared dynamical-systems infrastructure


| Entry | Module | Theorems | Content |
|---|---|---|---|
| `M1-Flow` | `Dynamics/Flow.lean` | 2 | Global forward-solution characterization on `Ici 0`, and non-negativity of the Horn–Jackson pseudo-Helmholtz free energy |
| `M4-W2-LogisticGrowth` | `Dynamics/LogisticGrowth.lean` | 15 | The logistic equation's closed-form solution with positivity and carrying-capacity bounds, strict monotonicity, convergence to capacity, the zero and capacity equilibria, and uniqueness of the positive forward solution |

*Assumptions.* The forward-solution predicate is stated for an autonomous vector field with a prescribed initial state; no smoothness is built in, because downstream results supply it as a hypothesis. The Horn–Jackson energy is a finite-dimensional construction on the positive orthant. The logistic results assume a positive intrinsic growth rate and a positive carrying capacity, and hold on that regime.

*Note.* `Dynamics/Flow.lean` is small by design: it holds the shared trajectory vocabulary that kinetics, catalysis and box models reuse, rather than results specific to one domain. `LogisticGrowth` is the first concrete single-species growth model placed here.

### `Composition` — 1 entry, 15 theorems


| Entry | Module | Theorems | Content |
|---|---|---|---|
| `M4-W3-StoichiometricMonoid` | `Composition/StoichiometricMonoid.lean` | 15 | Stoichiometry as an injective monoid homomorphism on free commutative monoids: element and reaction balance as column balance, composition of reactions, and the net-complex and monomial maps |

*Assumptions.* The results concern the combinatorial bookkeeping of balanced reactions on free commutative monoids; they carry no thermodynamic content and assume no rate law.

### `Megatheorems` — 0 registered axioms


Admission criteria, schema and discharge workflow are in [`ChemPaperLib/Megatheorems/README.md`](../ChemPaperLib/Megatheorems/README.md) and are not restated here. The registry is empty, so every registered theorem carries the `standard_only` profile.

---

### `Meta` — 1 entry, 2 theorems (`CORE-META-01`)


`ChemPaperLib/Meta/Status.lean` defines the typed taxonomy: `Domain`, `EntryKind`, `ProofStatus`, `AxiomProfile`, the `FormalizationMeta` record, and the `isKernelVerified` predicate with its two theorems. These are the Lean-side mirror of `formalization.yaml`; a domain that exists only in prose is a defect.

---

## 2. Core Physical & Theoretical Chemistry

### `Structure` — 5 entries, 102 theorems

| Entry | Module | Theorems | Content |
|---|---|---|---|
| `M3-MolecularGraph` | `Structure/MolecularGraph.lean` | 11 | Finite σ-skeleton graph with bond-order excess, hydrogen counting on a tetravalent carbon skeleton, and parity classes of alternant hydrocarbons |
| `M3-Stereochemistry` | `Structure/Stereochemistry.lean` | 12 | Handedness from the oriented volume of four ligand positions, permutation parity effects, and orbits of a finite point group acting on the four sites |
| `Conjecture-Mohar-MedianEigenvalues` | `Conjectures/Mohar` | 64 | Mohar's median eigenvalue conjecture $\lvert\lambda_h\rvert, \lvert\lambda_\ell\rvert \le \sqrt{d-1}$ for every maximum degree $d \ge 2$; disproofs of the average-degree relaxation, disconnected and connected; strict gaps below $\sqrt{6}$, $\sqrt{10}$ and $\sqrt{3}$; structural bounds and a moment no-go theorem toward the $\pm\sqrt{2}$ threshold |
| `CMP-CoulsonRushbrooke` | `ComparatorChallenges/CoulsonRushbrooke.lean` | — | `statement_audited`. Coulson–Rushbrooke pairing: for a bipartite Hückel matrix with zero diagonal blocks and nonnegative inter-part bond orders, $P(-\lambda) = (-1)^{p+q}P(\lambda)$, and every eigenvalue $\lambda$ is mirrored by $-\lambda$; 2 audited statements |
| `M4-W2-BurnsideOrbits` | `Structure/BurnsideOrbits.lean` | 15 | The Burnside orbit-counting lemma expressing orbits as the average fixed-point count, orbit–stabilizer divisibility, behaviour under product actions, and enumeration of the binary two-site molecular substitution patterns |

*Assumptions.* Molecular graphs are finite simple graphs with one edge per bonded pair; bond-order excess counts one unit per additional π bond; hydrogen counts model a single-bonded tetravalent carbon skeleton with degree at most four. The $\mathbb{Z}/2$ labels on alternant hydrocarbons are the two bipartite classes of the conjugated skeleton's vertices. Stereochemistry fixes four ligand positions in Cartesian coordinates and reads handedness from the sign of the oriented volume for a noncoplanar configuration under the given ligand order; a spatial transformation acts with determinant $-1$ and is not assumed orthogonal; a finite point group acts on the four sites and must preserve ligand labels, with no classification of molecular point groups assumed.

*Assumptions (Mohar suite).* Graphs are finite, simple and nonempty; median eigenvalues are taken at the middle indices of the adjacency spectrum, for even order the two median indices differ while the eigenvalues themselves may coincide. The general result is unconditional in the maximum degree $d \ge 2$; the $d = 11$ gap is conditional on `¬ HasProjectivePlane 10`, an explicit hypothesis restating the Lam–Thiel–Swiercz non-existence result rather than an axiom. The moment theorem uses a stored moment tuple that the companion manuscript reports for a $78$-vertex graph of girth six: for each tail $x > \sqrt{2}$ or $x < -\sqrt{2}$ there is a positive rational matching measure supported in $(-4,4]$ with tail mass above $1/2$—ten rational support points, matching normalized moments of orders $0$–$8$, and mass $1/78$ at $4$—and consequently every real polynomial of degree at most eight that majorizes the chosen tail's indicator on those rational points has moment-weighted value above $1/2$. It is not a claim that the $\pm\sqrt{2}$ threshold is false. The suite is `kind: conjecture`, a conjecture-track entry, and its status is `proved`: a verified proof of the registered statement. The registry does not record whether the target was open when it was first registered. Its statement files are **not** covered by `scripts/statement_hashes.json`: the lock's patterns are `Conjectures/*.lean`, `ComparatorChallenges/*.lean` and `Papers/*/Statement.lean`, none of which matches a file under `Conjectures/Mohar/`.

*Open.* For `Structure` as a whole: continuous point groups, character tables and the crystallographic restriction are not covered, nor are the `ChemicalTopology` invariants (knots, catenanes, rotaxanes). In the Mohar suite, the Conjecture 6.2 threshold at girth $6$ remains open beyond the degree-$\le 8$ obstruction.

---

### `QuantumChemistry` — 5 entries, 54 theorems

| Entry | Module | Theorems | Content |
|---|---|---|---|
| `M3-VariationalPrinciple` | `QuantumChemistry/VariationalPrinciple.lean` | 8 | Rayleigh–Ritz variational principle, a lower bound on the excited-state Rayleigh quotient, the two-state secular equation with normalized complex coefficients, and the Hellmann–Feynman theorem for an affine perturbation family |
| `M3-HohenbergKohnAndHuckel` | `QuantumChemistry/HohenbergKohnAndHuckel.lean` | 16 | Discrete Hohenberg–Kohn theorems on a finite lattice, and Hückel spectra for cyclic and open chains |
| `CMP-BrillouinStationarity` | `ComparatorChallenges/BrillouinStationarity.lean` | — | `statement_audited`. For symmetric $F$ and an orthogonal occupied projector $P$, stationarity under every skew-symmetric rotation generator implies the block $(1-P)FP$ of the Fock matrix vanishes; 2 audited statements |
| `M4-W1-SpinHalf` | `QuantumChemistry/SpinHalf.lean` | 15 | Pauli spin-half algebra, directional spectra and the Bloch-sphere bijection |
| `M4-W3-DeterminantExpansion` | `QuantumChemistry/DeterminantExpansion.lean` | 15 | Slater determinants as Laplace permutation expansions with antisymmetry, sign flips under transposition, vanishing on duplicate or linearly dependent orbitals, and row and cofactor expansion |

*Assumptions.* The one-particle Hamiltonian has a real symmetric kinetic matrix and a diagonal external potential on a finite lattice; states have real amplitudes and unit squared norm. The first density theorem assumes a variational ground state whose ground eigenspace for the first potential is one-dimensional, and recovery of the potential difference uses a shared eigenstate with full support. The constrained search ranges over representable densities of total mass one. The Hückel ring (at least three sites) and open chain use orthonormal site orbitals, a common site energy and nearest-neighbour hopping for independent π electrons; the two-site model uses a real hopping amplitude, taken positive in the explicit construction.

*Open.* Kohn–Sham representability boundaries, approximation-boundary auditing, interfacial electronic structure and Born–Oppenheimer separation are not covered by this suite. How the work is divided with sibling projects is a question for [`ROADMAP.md`](../ROADMAP.md), not a claim about what these modules prove.

### `Thermodynamics` — 9 entries, 96 theorems


| Entry | Module | Theorems | Content |
|---|---|---|---|
| `M2-LiebYngvason` | `Thermodynamics/LiebYngvason.lean` | 18 | Manifold-free Lieb–Yngvason adiabatic order and scaling for one system and its finite positively scaled products; existence, additivity, extensivity and affine uniqueness of entropy (Lieb–Yngvason §II, Theorem 2.2) |
| `M2-LegendreStability` | `Thermodynamics/LegendreStability.lean` | 10 | Partial Legendre–Fenchel transforms giving $F$ and $G$, biconjugate recovery, concavity in $(T,p)$, convexity in $(V,n)$, $C_V \ge 0$, strict pressure monotonicity, $\kappa_T > 0$ with local inversion |
| `M2-GibbsDuhem` | `Thermodynamics/GibbsDuhem.lean` | 7 | Euler homogeneity on open cones, Fréchet derivatives of internal energy, bilinear and differential Gibbs–Duhem relations, open-system free-energy derivative adapter |
| `M2-GibbsPhaseRule` | `Thermodynamics/GibbsPhaseRule.lean` | 17 | Implicit-function parametrization of the coexistence manifold; reacting phase rule $F + P + r = N + 2$, nonreactive $F = N - P + 2$, triple-point invariance, Gibbs–Duhem phase specialization |
| `M1-A3` | `Thermodynamics/OpenThermodynamics.lean` | 8 | Non-negativity and vanishing characterization of entropy production, cycle affinities, Wegscheider closed-loop identities, entropy and free-energy balances |
| `M2-ThermoBridge` | `Thermodynamics/StoichiometryBridge.lean` | 6 | Internal, reservoir and electron-exchange blocks connected to `Foundations.Stoichiometry`; block-flux identities, full-system element conservation, closed-system reduction |
| `CMP-OnsagerReciprocity` | `ComparatorChallenges/OnsagerReciprocity.lean` | — | `statement_audited`. At a detailed-balanced equilibrium the linearised mass-action Jacobian is symmetric up to a positive diagonal weighting, so the Onsager matrix $L = -J\,\mathrm{diag}(c)$ is symmetric; 2 audited statements |
| `M4-W1-IdealSolutionMixing` | `Thermodynamics/IdealSolutionMixing.lean` | 15 | Ideal-solution mixing Gibbs energy and entropy, and Raoult-law properties |
| `M4-W3-LeverRule` | `Thermodynamics/LeverRule.lean` | 15 | Two-phase mass balance: lever fractions that sum to one, lie in the unit interval and recover the phase amounts, with the overall composition inside the phase-composition interval |

*Assumptions.* The Lieb–Yngvason development is axiomatic: comparability and scaling are hypotheses, not consequences of a manifold model. `LegendreStability` needs convexity and lower semicontinuity for biconjugate recovery and smoothness for classical second-order statements. `GibbsPhaseRule` assumes a strictly differentiable residual whose joint derivative is surjective, which is what makes the implicit-function parametrization—and therefore the phase rule—local rather than global. `M1-A3` assumes a finite reaction network with positive rates and an entropy-production functional.

*Open.* Maxwell relations from Schwarz symmetry, Jacobian thermodynamic identities, Onsager reciprocity under microscopic reversibility, Carathéodory adiabatic inaccessibility, and multi-system thermal equilibrium.

### `StatisticalMechanics` — 5 entries, 58 theorems

| Entry | Module | Theorems | Content |
|---|---|---|---|
| `M3-BoltzmannGibbs` | `StatisticalMechanics/BoltzmannGibbs.lean` | 18 | Finite canonical ensemble, Boltzmann probabilities, Gibbs inequality and fluctuation–dissipation identities |
| `M3-IdealGasAndEnsembles` | `StatisticalMechanics/IdealGasAndEnsembles.lean` | 10 | Sackur–Tetrode entropy, the Gibbs paradox, adiabatic paths with the Carnot bound, and finite grand canonical ensembles |
| `CMP-OneDIsingCorrelation` | `ComparatorChallenges/OneDIsingCorrelation.lean` | — | `statement_audited`. On a finite open Ising chain with at least one bond, uniform nearest-neighbour coupling $J$, zero external field and $\beta > 0$, the two-point correlations equal $\tanh(\beta J)^{j-i}$ for $i \le j$; 2 audited statements |
| `M4-W1-Equipartition` | `StatisticalMechanics/Equipartition.lean` | 15 | Classical equipartition, with ideal-gas and harmonic-oscillator heat capacities |
| `M4-W3-RigidRotor` | `StatisticalMechanics/RigidRotor.lean` | 15 | The quantum rigid-rotor level ladder and partition function, its classical limit, the equipartition energy, and a rotational heat capacity tending to R at high temperature and to zero at low temperature, with the symmetry-number entropy shift |

*Assumptions.* The canonical ensemble has finitely many microstates with at least one state; energies are fixed real numbers and degeneracy is allowed; temperature is positive and **volume is fixed**, in units where $k_B = 1$ and $\beta = 1/T$. The Gibbs inequality compares a probability distribution, which may vanish on some states, with a strictly positive one. The gas is classical, monatomic, nonrelativistic and noninteracting with at least one particle; the corrected entropy uses the Stirling approximation in the thermodynamic limit, and the algebra holds exactly for that formula at each positive argument. The adiabatic path is quasistatic with a constant heat-capacity ratio greater than one. The Carnot bound is a separate hypothesis set: it assumes the Clausius inequality with positive heat input and ordered positive reservoir temperatures. The grand ensemble has positive inverse temperature, fixed real energies, and one state for each particle count from zero through a finite cutoff.

*Open.* The maximum-entropy derivation of Fermi–Dirac and Bose–Einstein occupations, and Eyring transition-state theory with an explicit transmission coefficient, are not covered by this suite.

### `Kinetics` — 11 entries, 87 theorems


| Entry | Module | Theorems | Content |
|---|---|---|---|
| `M1-Network` | `Kinetics/Network.lean` | 8 | Finite reaction networks, complexes, linkage classes, deficiency $\delta = n - \ell - s$ |
| `M1-MassAction` | `Kinetics/MassAction.lean` | 4 | Mass-action vector field, positive rates, complex balance, stoichiometric compatibility classes |
| `M2-KineticsBridge` | `Kinetics/StoichiometryBridge.lean` | 7 | Integer net-stoichiometry mapping into `Foundations.Stoichiometry`; stoichiometric-subspace and rank equality, compatibility-class conservation, rank–nullity |
| `M4-A5` | `Papers/NonIdealCRNT` | 24 | Non-ideal complex-balanced networks: activities as ideal monomials times a lateral-interaction Boltzmann factor, a generalized Horn–Jackson free energy and dissipation, at most one positive non-ideal complex-balanced state per positive compatibility class for positive rates and symmetric positive semidefinite interactions, a Frumkin-monostability bridge under positive semidefinite interactions, and a non-weakly-reversible network with a positive equilibrium and a positive trajectory in the same class tending to zero |
| `M1-B1` | `Papers/DeficiencyTheory` | 8 | Feinberg deficiency zero and deficiency one theorems: absence of positive equilibria and periodic orbits without weak reversibility, existence and uniqueness per compatibility class, local asymptotic stability, at-most-one and weakly reversible uniqueness statements |
| `M1-B2` | `Papers/ComplexBalancedGAC` | 4 | Complex-balanced global attractor theorem: single linkage class (Anderson 2011), Wiuf (2026) main theorem and local boundary exclusion, and the general complex-balanced case |
| `M1-GAC-Conjecture` | `Conjectures/ComplexBalancedGAC.lean` | 1 | Formal statement of the global attractor conjecture for finite mass-action networks, discharged through the adapter. The independent semantic review record for this proved entry is 待核定; see [`AI-POLICY.md`](../AI-POLICY.md) |
| `M1-GAC-Comparator` | `ComparatorChallenges/ComplexBalancedGAC.lean` | 1 | Minimal-import self-contained interface for the same claim, generated without `ChemPaperLib` |
| `CMP-GaleNikaidoInjectivity` | `ComparatorChallenges/GaleNikaidoInjectivity.lean` | — | `statement_audited`. With strictly positive rate constants, if the Jacobian of a mass-action velocity field is a P-matrix at every point of the positive orthant, the field is injective there; 2 audited statements |
| `M4-W1-ArrheniusLaw` | `Kinetics/ArrheniusLaw.lean` | 15 | Arrhenius rate law: monotonicity, curvature inflection and two-temperature inversion |
| `M4-W3-CollisionTheory` | `Kinetics/CollisionTheory.lean` | 15 | Reduced mass and mean relative speed of hard-sphere collisions, the collision frequency as a density- and velocity-scaled flux, and the threshold rate coefficient with a steric factor bounded by the cross-section |

*Assumptions.* Mass-action kinetics with positive rate constants on a finite network; `HasDistinctComplexes` for the classical reaction-graph convention, because the core permits distinct vertex labels with equal complex vectors. The three GAC statements have different hypothesis sets. The general one assumes only positive rates, a positive complex-balanced witness and a positive initial state, deriving weak reversibility and persistence inside the proof. The Wiuf theorem states siphon and diamond hypotheses explicitly, and the local boundary-exclusion statement assumes a global forward solution with positive states and an eventual limit on the complement of the siphon.

*Open.* Persistence for networks outside the weakly reversible mass-action regime; global stability for non-mass-action rate laws; sharp multistationarity and Hopf thresholds.

### `SpectroscopyAndPhotochemistry` — 3 entries, 66 theorems


| Entry | Module | Theorems | Content |
|---|---|---|---|
| `M3-SelectionRules` | `SpectroscopyAndPhotochemistry/SelectionRules.lean` | 30 | Rule of mutual exclusion for groups with a central involution: with the IR operator anticommuting and the Raman operator commuting with inversion, the two transition matrix elements for the *same pair of inversion eigenstates* cannot both be non-zero; Morse oscillator with finitely many bound levels and the Birge–Sponer dissociation sum |
| `M3-Photophysics` | `SpectroscopyAndPhotochemistry/Photophysics.lean` | 21 | Jablonski quantum-yield conservation and Stern–Volmer quenching; Lorentzian lineshape from a single damped coherence with $\mathrm{FWHM} = 2/T_2$; weak-excitation Bloch steady-state absorption and dispersion |
| `M4-W2-RotationalSpectrum` | `SpectroscopyAndPhotochemistry/RotationalSpectrum.lean` | 15 | Rigid-rotor rotational energy levels, equally spaced line positions with constant spacing, and the thermal intensity envelope with its peak rotational quantum number and monotonic rise and fall |

*Assumptions.* The selection-rule development is representation-theoretic and deliberately abstract: a group with a central involution acting linearly over a field of characteristic $\ne 2$, with a group-invariant bilinear form that may be degenerate or nonsymmetric. A state with mixed parity is explicitly excluded—the docstring gives the counterexample—so the theorem is about inversion eigenstates. The Morse model requires positive harmonic frequency and anharmonicity below one for a bound ground state. Photophysics assumes a stationary excited population, first-order radiative decay, nonnegative nonradiative and quenching rates, no excimer formation, a single homogeneous $T_2$ with no Doppler or instrumental broadening, and the rotating-wave approximation for Bloch.

*Open.* Vibronic progressions and Franck–Condon factors; inhomogeneous broadening; photochemical product channels.

---

## 3. Chemical Subdisciplines & Computation

### `OrganicAndInorganic` — 3 entries, 39 theorems

| Entry | Module | Theorems | Content |
|---|---|---|---|
| `M3-AromaticityAndPericyclic` | `OrganicAndInorganic/AromaticityAndPericyclic.lean` | 10 | Hückel $4n+2$ aromaticity rule for annulenes and Woodward–Hoffmann electrocyclic selection rules |
| `M3-CoordinationChemistry` | `OrganicAndInorganic/CoordinationChemistry.lean` | 14 | Octahedral and tetrahedral crystal-field splitting, high-spin filling, spin crossover and the 18-electron rule |
| `M4-W2-HammettEquation` | `OrganicAndInorganic/HammettEquation.lean` | 15 | The Hammett linear free-energy relation between substituent constants and rate ratios, its equivalence to the activation free-energy-difference relation with a sign condition for barrier lowering, and substituent-constant properties read off a reference equilibrium ratio (sign, swap antisymmetry and log-difference form) |

*Assumptions.* The annulene ring is planar and rigid with independent electrons, uniform nearest-neighbour coupling and no Jahn–Teller distortion; the closed-form Hückel spectrum is model data with the chemical convention $\beta < 0$, two electrons per spatial orbital, and degeneracy alone not selecting a many-electron configuration. The pericyclic analysis assumes parallel terminal $p_z$ axes, a conrotatory $C_2$ axis in the molecular plane and a disrotatory mirror plane perpendicular to it, each bisecting the forming or breaking bond; positive terminal overlap defines bonding, thermal selection uses the HOMO, and the photochemical case promotes one electron to the next orbital. Crystal field: an ideal field splits the five $d$ orbitals into a triply and a doubly degenerate set; the octahedral and tetrahedral splitting parameters are independent; the shell holds at most ten electrons, electrons fill distinct orbitals within a degenerate set before pairing, and each pair costs the same in either spin configuration. The 18-electron count uses a ligand model in which each ligand donates two electrons and the metal contributes its $d$ electrons.

*Open.* Wade–Mingos skeletal electron counting for clusters, linear free-energy relations beyond the Hammett series and supramolecular host–guest isotherms are not covered by this suite.

---

### `AnalyticalChemistry` — 5 entries, 78 theorems


| Entry | Module | Theorems | Content |
|---|---|---|---|
| `M3-AcidBase` | `AnalyticalChemistry/AcidBase.lean` | 18 | Monoprotic charge balance and monotone titration curves under the full charge balance; Van Slyke buffer capacity for the acid pair, with its unique maximum at $\mathrm{pH} = \mathrm{p}K_a$. The full aqueous capacity is positive, but its derivative at that point is not generally zero and it diverges at both ends |
| `M3-BeerLambert` | `AnalyticalChemistry/BeerLambert.lean` | 12 | Multi-component absorbance additivity, full-rank identifiability of concentration inversion, operator-norm perturbation bounds, Gauss–Markov optimality of least-squares calibration |
| `M3-Chromatography` | `AnalyticalChemistry/Chromatography.lean` | 18 | van Deemter plate height with unique minimum $A + 2\sqrt{BC}$ at $u_{\mathrm{opt}} = \sqrt{B/C}$; Purnell resolution monotonicity |
| `M4-W1-SolubilityProductPrecipitation` | `AnalyticalChemistry/SolubilityProductPrecipitation.lean` | 15 | Solubility-product equilibria, common-ion convexity and selective precipitation criteria |
| `M4-W3-UncertaintyPropagation` | `AnalyticalChemistry/UncertaintyPropagation.lean` | 15 | First-order uncertainty propagation: the derived variance as a sum of squared partial-derivative terms, monotone in the input uncertainties, with product and quotient relative-error forms |

*Assumptions.* Concentrations stand for activities in an ideal dilute solution on a fixed standard scale; the analytical acid concentration is held constant as pH varies, so no titrant dilution is modelled, and the charge balance includes free hydrogen. Beer–Lambert assumes no interaction, fluorescence or scattering, with strictly positive path length. Chromatography assumes $A \ge 0$, $B, C > 0$ and $u > 0$.

*Open.* IUPAC limit-of-detection bounds; chemometric error propagation beyond the linear model.

### `Biochemistry` — 5 entries, 74 theorems


| Entry | Module | Theorems | Content |
|---|---|---|---|
| `M2-FluxCone` | `Biochemistry/FluxCone.lean` | 10 | Pointed irreversible steady-state flux cones, support-minimal elementary flux modes, uniqueness up to positive scaling, equivalence with extreme rays, conic-span decomposition, reversible splitting |
| `M2-FBA` | `Biochemistry/FBA.lean` | 10 | Bounded steady-state flux polytope compactness, primal attainment, weak and strong LP duality, complementary slackness, conserved metabolite pool invariants and species upper bounds |
| `M3-QSSA` | `Biochemistry/QSSA.lean` | 24 | Michaelis–Menten conservation, and Segel–Slemrod non-asymptotic error bounds for the quasi-steady-state approximation: an interval comparison estimate on the deviation from the complex nullcline bounds transient and forced components without taking a singular limit |
| `M4-W1-HaldaneRelationReversibleKinetics` | `Biochemistry/HaldaneRelationReversibleKinetics.lean` | 15 | Reversible enzyme kinetics, detailed balance and the Haldane relation |
| `M4-W3-TwoStateProteinFolding` | `Biochemistry/TwoStateProteinFolding.lean` | 15 | Two-state folding: the folded fraction from the equilibrium constant, decreasing in folding free energy and denaturant with a midpoint at zero free energy, and a van 't Hoff slope that equals the calorimetric enthalpy |

*Assumptions.* Steady-state flux analysis assumes a fixed stoichiometric matrix with finite flux bounds; irreversibility is what makes the flux cone pointed (salient), and thermodynamic loop-law filtering remains open. QSSA carries explicit rate and initial-condition positivity with no assumption of a small parameter.

*Open.* Metabolic control analysis summation and connectivity theorems; thermodynamic loop-law filtering of flux modes.

### `NuclearAndRadiochemistry` — 3 entries, 56 theorems


| Entry | Module | Theorems | Content |
|---|---|---|---|
| `M3-DecayChains` | `NuclearAndRadiochemistry/DecayChains.lean` | 23 | Explicit Bateman solutions for a parent, one radioactive daughter and the stable terminal daughter (distinct and equal rate cases), non-negativity, total-nuclide conservation for the serial chain, daughter peak and activity-ratio results, transient and secular equilibrium limits |
| `M3-IsotopeAndStability` | `NuclearAndRadiochemistry/IsotopeAndStability.lean` | 18 | Bethe–Weizsäcker isobaric mass as a strictly convex quadratic in $Z$ with a unique most-stable charge; Rayleigh fractionation $R/R_0 = f^{\alpha-1}$ with sign-governed monotonicity; harmonic zero-point kinetic isotope effect $k_H/k_D > 1$ with high-temperature limit $\omega_H/\omega_D$ |
| `M4-W2-RadiocarbonDating` | `NuclearAndRadiochemistry/RadiocarbonDating.lean` | 15 | Radiocarbon activity decay, age recovered as the mean life times a log activity-ratio with the half-life special case, the calibration-curve plateau that breaks injectivity, and linear propagation of age uncertainty |

*Assumptions.* Each decay is first-order with a constant positive rate and produces exactly one nucleus of the next species; the chain is closed, with no activation or external source. The mass formula is the smooth spherical liquid drop with pairing deliberately omitted. The uniqueness statements quantify over real $Z$, where the minimizer is unique; an accompanying integer result locates the integral minimum at the floor or ceiling of that charge, so adjacent integers may tie. Rayleigh fractionation assumes instantaneous equilibrium and a constant positive fractionation factor. The KIE result uses the full single-mode harmonic partition function including zero-point energy, with spectator modes cancelling.

*Open.* Branching decay networks; pairing and shell corrections; non-harmonic reaction-coordinate models.

### `ComputationalChemistry` — 3 entries, 35 theorems


| Entry | Module | Theorems | Content |
|---|---|---|---|
| `M3-Equivariance` | `ComputationalChemistry/Equivariance.lean` | 7 | For a translation- and $O(3)$-invariant potential energy surface, the conservative force field is $O(3)$-equivariant with zero net force $\sum_i F_i = 0$ and zero net torque $\sum_i r_i \times F_i = 0$ |
| `M3-MolecularDynamics` | `ComputationalChemistry/MolecularDynamics.lean` | 13 | Velocity Verlet kick–drift–kick factorization: exact time reversal, symplecticity $D\Phi^\top J D\Phi = J$, unit Jacobian (Liouville volume preservation), and—for the harmonic oscillator under the step-size condition $h^2 k < 4m$—a conserved shadow energy with an all-time bounded energy error |
| `M4-W2-ConformationalAveraging` | `ComputationalChemistry/ConformationalAveraging.lean` | 15 | Boltzmann conformational weights that are positive and normalized, bounds on ensemble averages and the partition function, free-energy bounds and additive behaviour under a uniform energy shift, and decay of high-energy contributions |

*Assumptions.* Equivariance requires differentiability of the surface and its invariance under the full Euclidean group. Molecular dynamics uses the standard separable Hamiltonian with per-particle masses subject to a positivity structure, and the symplecticity statement is about the map, not a numerical trajectory on a finite grid.

*Open.* Nested basis-set interlacing (Hylleraas–Undheim–MacDonald) and variational monotonicity; PES stationary-point Hessian index and saddle descent cones.

---

## 4. Materials, Interfaces & Applied Chemistry

### `SurfaceAndCatalysis` — 4 entries, 46 theorems


| Entry | Module | Theorems | Content |
|---|---|---|---|
| `M1-Simplex` | `SurfaceAndCatalysis/Simplex.lean` | 5 | Positive-orthant and closed/open simplex coordinate equivalences; site-conservation identities $\sum_i \theta_i + \theta_* = 1$ |
| `M1-A2` | `Papers/FrumkinMultistationarity` | 11 | Non-mass-action Frumkin/Temkin lateral-interaction networks: monostability characterization, global convergence, two-intermediate Jacobian derivation, cycle affinity $\log 9 + \eta$, monostability threshold $a \le 4$, a certified window of $\eta$ with exactly three steady states for $a > 4$ (two stable nodes around a saddle, with nondegenerate saddle-node bifurcations at the window ends), and an explicit $a = 6, \eta = 0$ witness |
| `M4-W1-LangmuirIsotherm` | `SurfaceAndCatalysis/LangmuirIsotherm.lean` | 15 | Langmuir isotherm, its concavity, the Lineweaver–Burk linearization and capacity recovery |
| `M4-W3-CompetitiveLangmuir` | `SurfaceAndCatalysis/CompetitiveLangmuir.lean` | 15 | Competitive Langmuir adsorption of two species from the site balance, coverages monotone in a species' own pressure and decreasing in its competitor, and separation selectivity expressed through the Henry ratio |

*Assumptions.* Mean-field lateral interactions with a symmetric interaction matrix; site conservation holds exactly, so the state space is a simplex rather than the positive orthant. The three-steady-state window is an interval statement about a fold function, with the middle branch a saddle and the outer two stable nodes—bistability, not tristability—and it is not a numeric approximation. The convergence statements concern the steady-state current, not a quantity constant along each trajectory.

*Open.* Beyond-mean-field lateral interactions with spatial correlation; Langmuir/Frumkin/Temkin isotherm derivations as standalone results; Sabatier volcano bounds under scaling relations.

### `Electrochemistry` — 8 entries, 327 theorems


| Entry | Module | Theorems | Content |
|---|---|---|---|
| `M1-ButlerVolmer` | `Electrochemistry/ButlerVolmer.lean` | 4 | Potential-coupled elementary electron-transfer rates, positivity, thermodynamic ratio identities |
| `M3-Marcus` | `Electrochemistry/Marcus.lean` | 25 | Diabatic parabolas with equal force constant, reorganization energy $\lambda$, crossing-point barrier $\Delta G^\ddagger = \frac{(\lambda + \Delta G^\circ)^2}{4\lambda}$, inverted-region monotonicity, and the cross relation (Marcus, Rev. Mod. Phys. 65 (1993) 599–610) |
| `M1-A1` | `Papers/ElectrocatalysisHER_OER` | 8 | Volmer–Heyrovsky–Tafel HER and four-step OER surface networks: 2D-to-1D reduction, unique NESS with exponential convergence, and—for nonzero overpotential and a thermodynamically consistent parameter set—nonzero current with positive entropy production; a zero-current non-Wegscheider counterexample; polarization strict monotonicity for HER; OER monotonicity, or negative differential conductance, depending on whether transfer coefficients lie in $[0,1]$ |
| `M4-A4` | `Papers/ElectrocatalysisScalingWall` | 21 | Thermodynamic scaling wall for the four-electron OER/ORR cycle: the linear scaling relation plus cycle closure pin two disjoint pairs of step energies, their means bound the limiting step and hence the theoretical overpotential, an explicit family attains the bound, and the wall vanishes exactly at a critical scaling intercept |
| `CMP-NernstPlanckEquilibrium` | `ComparatorChallenges/NernstPlanckEquilibrium.lean` | — | `statement_audited`. For one species in a one-dimensional cell, the zero-flux ODE implies the Boltzmann profile $c(x) = c(0)\,e^{-\kappa z(\phi(x)-\phi(0))}$; 2 audited declarations, one general target and one witness |
| `M4-W1-NernstEquation` | `Electrochemistry/NernstEquation.lean` | 15 | Nernst equation, its relation to the equilibrium constant, and Gibbs temperature–pressure coefficients |
| `M4-W3-TafelKinetics` | `Electrochemistry/TafelKinetics.lean` | 15 | Tafel asymptotics of electrode kinetics: the net anodic current as a forward-scaled current with a negligible reverse branch, an affine Tafel log whose slope is set by the transfer coefficient, and a constant decade shift of the Tafel line |
| `Electrochemistry-TafelIdentifiability` | `Electrochemistry/TafelIdentifiability/` | 239 | Mechanistic non-uniqueness of Tafel slopes: the local Tafel slope as a decade voltage over an apparent transfer coefficient, an explicit assumption ledger across five kinetic model families, identifiability-breaking observables and evidence bounds, with a bilingual survey |

*Assumptions.* Marcus uses the zero-coupling diabatic approximation with a common positive force constant and an arithmetic-mean reorganization energy; the cross relation additionally assumes a geometric-mean prefactor. HER assumes an inward-flux rate condition and site conservation; the nonzero-current result additionally assumes $\eta \ne 0$ and `p.ThermodynamicallyConsistent`. OER assumes positive rate constants on the four-step cycle, with the monotonicity dichotomy controlled by the transfer coefficients $\alpha_i$. The scaling-wall suite assumes the linear relation $\Delta G_{\mathrm{OOH}} = \Delta G_{\mathrm{OH}} + c$ along the four-electron cycle at equilibrium potential $U$; its bounds concern limiting-step energies and theoretical overpotentials, and a parameter family attains them.

*Open.* Nernst equilibrium potential from electrochemical potential equality; Tafel asymptotics and exchange-current extensions; multi-intermediate overpotential bounds under scaling relations.

### `MaterialsAndSolidState` — 3 entries, 40 theorems

| Entry | Module | Theorems | Content |
|---|---|---|---|
| `M3-Crystallography` | `MaterialsAndSolidState/Crystallography.lean` | 9 | Reciprocal lattice biorthogonality, the Laue condition and Bragg diffraction geometry |
| `M3-BandTheory` | `MaterialsAndSolidState/BandTheory.lean` | 16 | One-dimensional tight-binding dispersion, group velocity, effective mass and the SSH Peierls gap |
| `M4-W2-CrystalPacking` | `MaterialsAndSolidState/CrystalPacking.lean` | 15 | Atomic packing fractions of the simple-cubic, body-centred-cubic and face-centred-cubic structures from their contact conditions, and the strict ordering simple < body-centred < face-centred < 1 |

*Assumptions.* The rows of a real matrix are the three primitive basis vectors of a periodic lattice in Cartesian coordinates; a physical cell has nonzero determinant and its volume is oriented; the reciprocal basis uses the physicists' convention with a factor of $2\pi$; Miller indices and direct lattice coordinates are integers; plane spacing uses the Euclidean norm on $\mathbb{R}^3$. The Bragg relation describes geometric diffraction with positive wavelength, plane spacing and diffraction order, and omits structure factors, atomic form factors, absorption, superlattices, aperiodic structures and space-group chirality. The chain has one orbital per site, real nearest-neighbour hopping and no interactions or spin–orbit coupling; in the monatomic chain the lattice constant and the hopping are positive, and group velocity and effective mass are read as $E'/\hbar$ and $\hbar^2/E''$ wherever the curvature is nonzero. The SSH chain has two sites per unit cell with alternating real hoppings and a dimerization prescribed independently of lattice energetics; its direct gap compares the two branch energies at the same wave vector.

*Open.* Convex-hull phase stability with common-tangent certificates, and Fickian or Nernst–Planck transport, are not covered by this suite.

---

### `PolymerAndSoftMatter` — 6 entries, 68 theorems


| Entry | Module | Theorems | Content |
|---|---|---|---|
| `M3-StepGrowth` | `PolymerAndSoftMatter/StepGrowth.lean` | 22 | Carothers relation, Schulz–Flory distributions with dispersity $Đ = 1 + p$, Flory–Stockmayer gelation threshold $p_c = 1/(f-1)$ with diverging weight-average degree of polymerization, tree-cluster branching model |
| `M3-FloryHuggins` | `PolymerAndSoftMatter/FloryHuggins.lean` | 16 | Incompressible binary lattice mixing free energy, spinodal curve, unique critical consolute point $(\phi_c, \chi_c)$ for degree of polymerization $N \ge 1$ |
| `CMP-FloryHugginsSpinodal` | `ComparatorChallenges/FloryHugginsSpinodal.lean` | — | `statement_audited`. Multi-component Flory–Huggins spinodal criterion: stationarity on the simplex plus a positive-definite Hessian on its tangent space is sufficient for a strict local minimum; 2 audited statements |
| `CONJ-SquareLatticeSAW` | `Conjectures/SquareLatticeSAW.lean` | — | `statement_audited`. Nienhuis scaling conjecture for self-avoiding walks on the square lattice, stated with real exponents and a strong asymptotic form, plus three sanity lemmas on the walk counts at $n = 0, 1, 2$; 4 audited declarations |
| `M4-W1-StokesEinstein` | `PolymerAndSoftMatter/StokesEinstein.lean` | 15 | Einstein relation, Stokes–Einstein diffusivity and three-dimensional mean-square displacement |
| `M4-W2-SedimentationEquilibrium` | `PolymerAndSoftMatter/SedimentationEquilibrium.lean` | 15 | The barometric sedimentation concentration profile and how its scale height depends on buoyant mass and temperature, the vanishing drift–diffusion flux at equilibrium, and the discrete free-energy-minimum characterization |

*Assumptions.* Ideal step-growth with conversion $p$ and initial functional-group ratio $r$; the branching model describes tree-like clusters strictly below the gel point, so post-gel connectivity is outside its scope. Flory–Huggins assumes an incompressible lattice with a site per solvent molecule and $N$ sites per chain, differentiating at fixed $\chi$.

*Open.* Freely jointed chain statistics and Langevin force–extension monotonicity; self-assembly and micellization.

### `ChemicalEngineering` — 5 entries, 77 theorems


| Entry | Module | Theorems | Content |
|---|---|---|---|
| `M3-Reactors` | `ChemicalEngineering/Reactors.lean` | 14 | PFR versus CSTR residence-time dominance for strictly increasing positive rate laws, $N$-CSTR cascade monotonicity, first-order tank series; Semenov steady states with the critical Frank-Kamenetskii tangency $\psi_c = 1/e$ |
| `M3-Transport` | `ChemicalEngineering/Transport.lean` | 12 | Thiele modulus and internal effectiveness factor for slab $(\tanh\phi)/\phi$ and sphere geometries: bounds, strict decrease, small- and large-modulus asymptotics |
| `M3-Separations` | `ChemicalEngineering/Separations.lean` | 21 | Fenske minimum stages at total reflux, Kremser absorption recovery for a finite stage count, atom economy and E-factor material-efficiency bounds |
| `M4-W1-HeatExchangerLMTD` | `ChemicalEngineering/HeatExchangerLMTD.lean` | 15 | Logarithmic-mean temperature-difference bounds, monotonicity and exchanger-area identities |
| `M4-W3-HagenPoiseuille` | `ChemicalEngineering/HagenPoiseuille.lean` | 15 | The parabolic Hagen–Poiseuille velocity profile as the unique radial-ODE solution with no-slip walls, the quartic radius dependence of flow rate, the mean velocity, and wall shear |

*Assumptions.* Reactors assume constant volumetric flow, no pressure drop or temperature gradient, ideal plug flow or complete mixing, and a positive strictly increasing consumption rate on the operating interval. The Semenov model uses a lumped heat capacity, one zero-order Arrhenius source, linear Newton cooling and the Frank-Kamenetskii linearization in the exponent. Transport assumes isothermal first-order reaction with constant diffusivity, Fickian quasi-steady diffusion, no external mass-transfer resistance, and a strictly positive Thiele modulus. Separations assume ideal stages and constant molar flow. Fenske additionally assumes constant relative volatility $\alpha > 1$ and total reflux; Kremser works at a finite positive absorption factor $A = L/(mV)$ with a dilute solute, a linear equilibrium relation and a solute-free entering solvent, or concentrations measured relative to inlet equilibrium.

*Open.* Non-isothermal reactor stability beyond the lumped Semenov model; transient and multidimensional transport; stage-efficiency corrections.

---

### `EnvironmentalAndGeochemistry` — 3 entries, 59 theorems


| Entry | Module | Theorems | Content |
|---|---|---|---|
| `M3-AquaticAndPourbaix` | `EnvironmentalAndGeochemistry/AquaticAndPourbaix.lean` | 21 | Pourbaix predominance domains as intersections of affine half-spaces with continuity and overlap structure, water stability window with the shared Nernst slope, carbonate Bjerrum speciation simplex with alkalinity conservation and Revelle buffer factor |
| `M3-AtmosphericAndBoxModels` | `EnvironmentalAndGeochemistry/AtmosphericAndBoxModels.lean` | 23 | Leighton $\mathrm{NO}_x$–$\mathrm{O}_3$ photostationary state, Chapman ozone balance with exact quadratic and square-root approximation plus a neglect criterion, and open linear Metzler box models with unique steady state and residence-time identity $\tau = \mathbf{1}^\top M^*/F_{\mathrm{in}}$ |
| `M4-W2-IsotopeMixing` | `EnvironmentalAndGeochemistry/IsotopeMixing.lean` | 15 | Delta-notation isotope ratios as an affine map, two-endmember mass balance conserving total amount, the exact isotopic composition of a mixture, and recovery of the mixing fraction from a measured delta |

*Assumptions.* Pourbaix coordinates are $(E_h, \mathrm{pH})$; at fixed oxidation and coordination state each species has affine free energy, equilibrium is the global minimum over a finite species family, and kinetic metastability is ignored, so a domain may be empty or unbounded. At unit activities the hydrogen and oxygen boundaries share the slope $-RT\ln 10/F$. The carbonate system is closed and dilute with unit activity coefficients and positive dissociation constants. Atmospheric models use steady photochemical balance, ideal gases, uniform temperature and photolysis rates, negligible transport; the Leighton balance absorbs the $\mathrm{O} + \mathrm{NO}_2 \to \mathrm{NO} + \mathrm{O}_2$ branch. Box models are well mixed with constant nonnegative sources, first-order exchange and outflow, time-independent coefficients, no chemistry, and outflow reachability from every compartment.

*Open.* Kinetic (metastable) predominance and passivation; multiphase and transport-coupled atmospheric chemistry.

