# AI-Assisted Formalization & Verification Policy

FormalChem welcomes both human-authored and AI-assisted Lean 4 formalizations, subject to strict machine-checked and semantic integrity standards.

## Mandatory Requirements

1. **Zero `sorry` for Claimed Proofs**: Every theorem listed in `PROOFS.md` or marked `status: proved` in `formalization.yaml` must compile cleanly under the Lean 4 kernel with zero `sorry` statements.
2. **Axiom Auditing (`#print axioms`)**: Standard Lean foundational axioms (`propext`, `Classical.choice`, `Quot.sound`) are permitted. Any additional axiom is forbidden unless explicitly registered as an audited entry in `ChemPaperLib/Megatheorems/`.
3. **Controlled `Megatheorems` Discipline**:
   - Only well-established, independent upstream textbook/reference theorems missing from Mathlib may be placed in `ChemPaperLib/Megatheorems/`.
   - Every megatheorem must cite an authoritative reference and track its discharge status.
   - Core lemmas or novel claims of a target paper must **never** be declared as axioms.
4. **Semantic Audit of Statements**: Passing the Lean type-checker proves logical deduction from stated hypotheses, not fidelity to chemistry or physics. Every `Statement.lean` and `ComparatorChallenges/` target must undergo independent semantic review (cross-model and/or domain-expert audit) to guard against vacuous definitions, overly strong hidden assumptions, or misstated physical models.
5. **Explicit Physical Approximations**: Physical approximations (ideal gas/solution, QSSA, mean-field lateral interactions, constant bulk chemical potential, etc.) must be modeled as explicit typed hypotheses, never silently baked into definitions.
