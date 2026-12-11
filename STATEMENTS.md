# Formal Statements & Open Conjectures Index

This file tracks formal statement targets in `FormalChem` for papers (`Papers/`), open conjectures (`Conjectures/`), and self-contained verification interfaces (`ComparatorChallenges/`). It is synchronized automatically with [`formalization.yaml`](formalization.yaml) by `scripts/check_repo.py`.

> **Current Totals:** 18 tracked entries (10 proved: 6 paper suites, 3 conjectures and 1 comparator; 8 statement-audited: 7 comparator challenges and 1 open conjecture).

Lifecycle statuses:
- `planned` — scoped target not yet drafted in Lean 4.
- `in_progress` — Lean 4 statement drafting and semantic review underway.
- `statement_audited` — compiles in Lean 4 and has passed independent semantic review (see [`AI-POLICY.md`](AI-POLICY.md)).
- `proved` — complete zero-`sorry` proof merged and kernel-verified (also listed in [`PROOFS.md`](PROOFS.md)).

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
| `Conjecture-Mohar-MedianEigenvalues` | `Structure` | Mohar median eigenvalue conjecture (all d >= 2), connected average-degree disproof, non-projective-plane gaps, and quartic structural bounds | `proved` | `Conjectures/Mohar` |
| `CMP-CoulsonRushbrooke` | `Structure` | Coulson-Rushbrooke alternant hydrocarbon pairing theorem | `statement_audited` | `ComparatorChallenges/CoulsonRushbrooke.lean` |
| `CMP-OnsagerReciprocity` | `Thermodynamics` | Onsager reciprocal relations for detailed-balanced mass-action networks | `statement_audited` | `ComparatorChallenges/OnsagerReciprocity.lean` |
| `CMP-BrillouinStationarity` | `QuantumChemistry` | Orthogonal-basis Brillouin / Fock projector stationarity theorem | `statement_audited` | `ComparatorChallenges/BrillouinStationarity.lean` |
| `CMP-OneDIsingCorrelation` | `StatisticalMechanics` | Exact two-point correlation decay of the finite open-boundary 1D Ising chain | `statement_audited` | `ComparatorChallenges/OneDIsingCorrelation.lean` |
| `CMP-FloryHugginsSpinodal` | `PolymerAndSoftMatter` | Multi-component Flory-Huggins spinodal stability criterion | `statement_audited` | `ComparatorChallenges/FloryHugginsSpinodal.lean` |
| `CMP-NernstPlanckEquilibrium` | `Electrochemistry` | One-dimensional single-species zero-flux Nernst-Planck equilibrium | `statement_audited` | `ComparatorChallenges/NernstPlanckEquilibrium.lean` |
| `CMP-GaleNikaidoInjectivity` | `Kinetics` | Gale-Nikaido P-matrix global injectivity for mass-action reaction networks | `statement_audited` | `ComparatorChallenges/GaleNikaidoInjectivity.lean` |
| `CONJ-SquareLatticeSAW` | `PolymerAndSoftMatter` | Nienhuis strong asymptotic scaling conjecture for 2D square-lattice self-avoiding walks | `statement_audited` | `Conjectures/SquareLatticeSAW.lean` |
| `Conjecture-FancherHorowitz-TUR` | `StatisticalMechanics` | Sharp state-count and graph-minor thresholds for the Fancher-Horowitz nonequilibrium response conjectures, minimal positive-rate counterexamples, adjoint duality for the fixed-(W,d) sensitivity bound, and a Q3 minimal-sensitivity erratum | `proved` | `Conjectures/FancherHorowitz` |
