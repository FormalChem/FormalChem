# Kernel-Verified Proofs Index

This file lists only entries whose Lean 4 theorems compile cleanly with **zero `sorry`** and pass Lean kernel declaration and axiom auditing (`scripts/verify_axioms.sh` and `scripts/check_repo.py`). It is synchronized 1-to-1 with all `status: proved` entries in [`formalization.yaml`](formalization.yaml).

> **Current Count (`v0.1`):**
> - **Papers & Conjectures:** 0 merged into `main` (Milestone 1 proofs are `in_progress`; see [`STATEMENTS.md`](STATEMENTS.md)).
> - **Core Library (`ChemPaperLib`):** 2 verified foundation modules containing **13 kernel-verified theorems** (`standard_only` axioms).

| ID | Domain | Path | Verified Theorems | Axioms |
|---|---|---|---|---|
| `CORE-META-01` | `Meta` | `ChemPaperLib/Meta/Status.lean` | `ChemPaperLib.Meta.isKernelVerified_proved_standard`, `ChemPaperLib.Meta.isKernelVerified_pending_false` | `standard_only` |
| `CORE-FOUND-01` | `Foundations` | `ChemPaperLib/Foundations/Units.lean` | `ChemPaperLib.Foundations.Units.concentration_add_volume`, `ChemPaperLib.Foundations.Units.reactionRate_add_time`, `ChemPaperLib.Foundations.Units.electricPotential_add_charge`, `ChemPaperLib.Foundations.Units.avogadroConstant_pos`, `ChemPaperLib.Foundations.Units.boltzmannConstant_pos`, `ChemPaperLib.Foundations.Units.elementaryCharge_pos`, `ChemPaperLib.Foundations.Units.planckConstant_pos`, `ChemPaperLib.Foundations.Units.gasConstant_pos`, `ChemPaperLib.Foundations.Units.faradayConstant_pos`, `ChemPaperLib.Foundations.Units.gasConstant_value_eq`, `ChemPaperLib.Foundations.Units.faradayConstant_value_eq` | `standard_only` |
