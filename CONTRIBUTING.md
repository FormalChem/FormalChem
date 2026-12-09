# Contributing to FormalChem & ChemPaperLib

Thank you for your interest in formalizing chemistry in Lean 4!

## Contribution Categories

1. **Core Library (`ChemPaperLib/`)**: Reusable definitions, chemical units, conservation laws, thermodynamic identities, symmetry structures, and dynamical systems lemmas.
2. **Formalized Papers (`Papers/<PaperSlug>/`)**: Complete, zero-`sorry` Lean 4 formalizations of classic or contemporary chemistry papers, accompanied by alignment notes mapping LaTeX theorems to Lean declarations.
3. **Open Conjectures (`Conjectures/`)**: Clean, audited Lean 4 statements of open problems in theoretical chemistry, kinetics, catalysis, materials science, and quantum chemistry.
4. **Comparator Challenges (`ComparatorChallenges/`)**: Self-contained Lean 4 statement files with minimal imports so external provers and reviewers can independently verify headline proofs.

## Pull Request Checklist

- [ ] All declarations follow `AI-POLICY.md` (zero `sorry` for proofs; explicit `#print axioms` check).
- [ ] Physical model assumptions are documented clearly and separated from mathematical deductions.
- [ ] `formalization.yaml`, `STATEMENTS.md`, and/or `PROOFS.md` are updated accurately (do not mark partial or unverified work as `proved`).
