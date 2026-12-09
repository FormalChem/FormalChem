# Formal Statements & Open Conjectures Index

This file tracks formal statement targets in `FormalChem` for papers (`Papers/`), open conjectures (`Conjectures/`), and self-contained verification interfaces (`ComparatorChallenges/`). It is synchronized automatically with [`formalization.yaml`](formalization.yaml) by `scripts/check_repo.py`.

> **Current Status (`v0.1`):** 4 Milestone 1 paper targets are tracked as `in_progress`; 0 `statement_audited` or `proved` paper/conjecture statements are merged into `main` yet. (For verified `ChemPaperLib` core library modules, see [`PROOFS.md`](PROOFS.md).)

Lifecycle statuses:
- `planned` — scoped target not yet drafted in Lean 4.
- `in_progress` — Lean 4 statement drafting and semantic review underway.
- `statement_audited` — compiles in Lean 4 and has passed independent semantic review (see [`AI-POLICY.md`](AI-POLICY.md)).
- `proved` — complete zero-`sorry` proof merged and kernel-verified (also listed in [`PROOFS.md`](PROOFS.md)).

| ID | Domain | Statement / Target | Status | Path |
|---|---|---|---|---|
| `M1-B1` | `Kinetics` | Feinberg Deficiency Zero & Deficiency One Theorems | `in_progress` | `Papers/DeficiencyTheory` |
| `M1-B2` | `Kinetics` | Complex-Balanced Global Attractor Conjecture | `in_progress` | `Papers/ComplexBalancedGAC` |
| `M1-A1` | `Electrochemistry` | HER (VHT) & 4-step OER Non-Equilibrium Steady-State Global Convergence | `in_progress` | `Papers/ElectrocatalysisHER_OER` |
| `M1-A2` | `SurfaceAndCatalysis` | Frumkin/Temkin Lateral-Interaction Uniqueness & Multistationarity Thresholds | `in_progress` | `Papers/FrumkinMultistationarity` |
