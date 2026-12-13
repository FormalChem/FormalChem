# Formal Statements and Conjectures Index

中文说明见 [`docs/zh-CN/README.md`](zh-CN/README.md)；本索引只维护一份，以免双语副本发生偏差。

> This index covers every paper, conjecture and comparator entry. Which of them is proved and which is only `statement_audited` is recorded per row; the registry is authoritative for the totals, and the front page reports them.

This index covers every `paper`, `conjecture` and `comparator` entry, plus every entry whose status is `statement_audited`: paper formalizations (`Papers/`), conjecture-track entries (`Conjectures/`) and self-contained comparator challenges (`ComparatorChallenges/`). It is a view of [`formalization.yaml`](../formalization.yaml) and is checked against it by `scripts/check_repo.py`; the catalog, not this page, is authoritative.

Statuses follow the lifecycle defined in [`docs/architecture.md`](architecture.md):
- `planned`: scoped target, not yet drafted in Lean 4.
- `in_progress`: statement drafting or semantic review underway.
- `statement_audited`: compiles and has passed independent semantic review (see [`AI-POLICY.md`](AI-POLICY.md)).
- `proved`: zero-`sorry` proof, kernel-audited, and also listed in [`PROOFS.md`](PROOFS.md).

A statement target may remain open. An open conjecture is never axiomatized; see [`Conjectures/README.md`](../Conjectures/README.md).

Each row's status records the state of its formalization. A `comparator` or `paper` row is **foundation**: the result is known, and what the repository holds is the statement or its proof. A `conjecture` row identifies a conjecture-track target. Its status then records what the repository holds for that target: a `proved` row means a verified proof or disproof of the registered statement, not that the question is still open. The registry does not record whether a target was open when it was first registered. The `kind` field in [`formalization.yaml`](../formalization.yaml) decides which, and no row may claim a known theorem as a conjecture. The table below carries exactly the entries this index covers. The checker verifies the expected IDs, domains, paths and statuses, and requires nonempty target text; it does not compare the wording of that text.

| ID | Domain | Statement / Target | Status | Path |
|---|---|---|---|---|
| `M1-B1` | `Kinetics` | Feinberg Deficiency Zero & Deficiency One Theorems | `proved` | `Papers/DeficiencyTheory` |
| `M1-B2` | `Kinetics` | Complex-Balanced Global Attractor Conjecture | `proved` | `Papers/ComplexBalancedGAC` |
| `M1-A1` | `Electrochemistry` | HER (VHT) & 4-step OER Non-Equilibrium Steady-State Global Convergence | `proved` | `Papers/ElectrocatalysisHER_OER` |
| `M1-A2` | `SurfaceAndCatalysis` | Frumkin/Temkin Lateral-Interaction Uniqueness & Multistationarity Thresholds | `proved` | `Papers/FrumkinMultistationarity` |
| `M1-GAC-Conjecture` | `Kinetics` | Complex-balanced global attractor conjecture | `proved` | `Conjectures/ComplexBalancedGAC.lean` |
| `M1-GAC-Comparator` | `Kinetics` | Independent complex-balanced global attractor interface | `proved` | `ComparatorChallenges/ComplexBalancedGAC.lean` |
| `M4-A4` | `Electrochemistry` | Universal scaling wall for four-electron OER/ORR with exact breaking criterion | `proved` | `Papers/ElectrocatalysisScalingWall` |
| `M4-A5` | `Kinetics` | Generalized Horn-Jackson dissipation and uniqueness for non-ideal complex-balanced networks | `proved` | `Papers/NonIdealCRNT` |
| `M4-A6` | `SurfaceAndCatalysis` | Ammonia Synthesis Mechanisms | `proved` | `Papers/NH3SynthesisMechanisms` |
| `M4-A7` | `SurfaceAndCatalysis` | Ammonia Synthesis Deep Theory | `proved` | `Papers/NH3SynthesisDeepTheory` |
| `Conjecture-Mohar-MedianEigenvalues` | `Structure` | Mohar median eigenvalue conjecture (all d >= 2), connected average-degree disproof, non-projective-plane gaps, and quartic structural bounds | `proved` | `Conjectures/Mohar` |
| `Conjecture-PerdewSun-ExactExchangeBound` | `QuantumChemistry` | Perdew-Sun exact-exchange bound with F_x < 1.20 and exact two-electron radial transfer theorem | `proved` | `Conjectures/PerdewSunFx` |
| `Conjecture-LJ8-GlobalOptimality` | `Structure` | Conditional global-uniqueness assembly and certificate-soundness, separation, sparse-graph exclusion and local rigidity lemmas for the 3D untruncated eight-particle Lennard-Jones cluster (existence and the numeric hypotheses are supplied by the companion manuscript and the exact-rational replay, not inside Lean) | `proved` | `Conjectures/LJ8GlobalMin` |
| `Conjecture-PhaseEq-NRTL-Wilson` | `Thermodynamics` | Strict convexity criterion for the general n-component NRTL Gibbs energy, with Wilson, Tsuboka-Katayama, and regular-solution companions | `proved` | `Conjectures/PhaseEqThermo` |
| `Conjecture-Muller-AtomicQ2-PowerThreshold` | `QuantumChemistry` | Conditional Müller lower-bound counterexample at physical spin q=2 (Neon-like atom) under explicit continuum-model interfaces and interval-endpoint hypotheses, plus the two-sided CHF disproof and the sharp power-functional exponent alpha_c = 1/2 for two-electron He-like atoms | `proved` | `Conjectures/MullerQ2Atomic` |
| `Conjecture-2DLJ5to7-GlobalOptimality` | `Structure` | Conditional global-optimality assembly and rigidity/separation lemmas for planar untruncated Lennard-Jones (N = 5, 6, 7) and Morse clusters (N = 4, 8) | `proved` | `Conjectures/MorseAnd2DLJ` |
| `Conjecture-Be-IonizationBound` | `QuantumChemistry` | Beryllium ionization bound N_c(4) <= 6, conditional on AtomicSpectralModel, via constant-screen quadratic removal, 11-leaf Bernstein screen certificate and four rational Riccati supersolutions | `proved` | `Conjectures/BeIonization` |
| `Conjecture-UniversalIonization` | `QuantumChemistry` | Radial bounds β₃ ≥ 2297/2500 and β₂ ≥ 4327/5000, giving N < (2500/2297) Z + 3.91 Z^(1/3) for Z ≥ 4 under the Hundertmark–Pattakos–Schulz hypotheses | `proved` | `Conjectures/UniversalIonization` |
| `Conjecture-ElectrocatalysisGlobalLimits` | `Electrochemistry` | Strict global kinetic-thermodynamic limits in nonequilibrium multi-step electrocatalysis (51 declarations listed in [Appendix](../Conjectures/ElectrocatalysisGlobalLimits/paper/appendix.tex)) | `proved` | `Conjectures/ElectrocatalysisGlobalLimits` |
| `Conjecture-LowerEndotacticPersistence` | `Kinetics` | Uniform persistence of bounded positive trajectories in lower-endotactic reaction networks of arbitrary positive dimension | `proved` | `Conjectures/LowerEndotacticPersistence` |
| `CMP-CoulsonRushbrooke` | `Structure` | Coulson-Rushbrooke alternant hydrocarbon pairing theorem | `statement_audited` | `ComparatorChallenges/CoulsonRushbrooke.lean` |
| `CMP-OnsagerReciprocity` | `Thermodynamics` | Onsager reciprocal relations for detailed-balanced mass-action networks | `statement_audited` | `ComparatorChallenges/OnsagerReciprocity.lean` |
| `CMP-BrillouinStationarity` | `QuantumChemistry` | Orthogonal-basis Brillouin / Fock projector stationarity theorem | `statement_audited` | `ComparatorChallenges/BrillouinStationarity.lean` |
| `CMP-OneDIsingCorrelation` | `StatisticalMechanics` | Exact two-point correlation decay of the finite open-boundary 1D Ising chain | `statement_audited` | `ComparatorChallenges/OneDIsingCorrelation.lean` |
| `CMP-FloryHugginsSpinodal` | `PolymerAndSoftMatter` | Multi-component Flory-Huggins spinodal stability criterion | `statement_audited` | `ComparatorChallenges/FloryHugginsSpinodal.lean` |
| `CMP-NernstPlanckEquilibrium` | `Electrochemistry` | One-dimensional single-species zero-flux Nernst-Planck equilibrium | `statement_audited` | `ComparatorChallenges/NernstPlanckEquilibrium.lean` |
| `CMP-GaleNikaidoInjectivity` | `Kinetics` | Gale-Nikaido P-matrix global injectivity for mass-action reaction networks | `statement_audited` | `ComparatorChallenges/GaleNikaidoInjectivity.lean` |
| `CONJ-SquareLatticeSAW` | `PolymerAndSoftMatter` | Nienhuis strong asymptotic scaling conjecture for 2D square-lattice self-avoiding walks | `statement_audited` | `Conjectures/SquareLatticeSAW.lean` |
| `Conjecture-CatalysisHopf-ERK` | `Kinetics` | Catalytic reverse-step deletion counterexamples to the Feliu-Kaihnsa Hopf conjecture and sharp ERK steady-state bounds | `proved` | `Conjectures/CatalysisHopfERK` |
| `Conjecture-Clar-ZZ-Unimodality` | `OrganicAndInorganic` | Clar (ZZ) polynomial of benzenoid systems: block-graph identity for catacondensed systems, unbounded log-concavity failure, Darroch mode bound, and infinite pericondensed families | `proved` | `Conjectures/ZZUnimodality` |
| `Conjecture-FancherHorowitz-TUR` | `StatisticalMechanics` | Sharp state-count and graph-minor thresholds for the Fancher-Horowitz nonequilibrium response conjectures, minimal positive-rate counterexamples, adjoint duality for the fixed-(W,d) sensitivity bound, and a Q3 minimal-sensitivity erratum | `proved` | `Conjectures/FancherHorowitz` |
