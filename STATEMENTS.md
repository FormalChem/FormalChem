# Formal Statements & Open Conjectures Index

This file tracks formal statement targets in `FormalChem` for papers (`Papers/`), open conjectures (`Conjectures/`), and self-contained verification interfaces (`ComparatorChallenges/`). It is synchronized automatically with [`formalization.yaml`](formalization.yaml) by `scripts/check_repo.py`.

> **Current Totals:** 8 proved entries (6 paper suites, 1 conjecture and 1 comparator).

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
