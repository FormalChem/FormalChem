# Comparator Challenges — Self-Contained Verification Interface

`ComparatorChallenges/` provides minimal-import, self-contained Lean 4 statement targets for headline theorems in FormalChem, inspired by [`openai/math` ComparatorChallenges](https://github.com/openai/math).

> **Current Status (`v0.2`):** **1 verified self-contained challenge** — [`ComparatorChallenges/ComplexBalancedGAC.lean`](ComplexBalancedGAC.lean) (`M1-GAC-Comparator`, `proved` via [`Papers/ComplexBalancedGAC/ComparatorAdapter.lean`](../Papers/ComplexBalancedGAC/ComparatorAdapter.lean), `standard_only`).

---

## Purpose

Large formalization libraries naturally accumulate helper modules, tactics, and domain abstractions. To guarantee that a headline chemistry theorem can be audited and independently re-proved without hidden definitions or implicit assumptions, `ComparatorChallenges/` enforces a strict separation between **problem statement** and **proof implementation**:

- Reviewers can inspect a single compact statement file to confirm exactly what is being claimed.
- Independent human contributors and automated provers can submit alternative proofs against the exact same Lean type signature.

---

## Specification & File Layout

Each challenge resides under `ComparatorChallenges/<ChallengeSlug>/` (or as a standalone `ComparatorChallenges/<ChallengeSlug>.lean` file):

1. **Minimal-Import Statement File**:
   - Imports only Lean core / Mathlib (plus, when essential, strictly audited foundational definitions from `ChemPaperLib` with zero axioms).
   - Contains **no** proof-engineering helpers, custom tactics, or non-standard axioms.
   - Uses `autoImplicit = false` and `relaxedAutoImplicit = false` (enforced globally by `lakefile.toml`).
2. **Explicit Separation of Physical Assumptions**:
   - Every empirical or regime assumption (e.g., mass-action law, Butler–Volmer kinetics, site conservation, Frumkin mean-field interaction, ideal-solution chemical potential) is represented explicitly as a typed parameter or `ModelAssumptions` structure in the challenge signature.
   - A solution proof must satisfy the exact universally quantified statement without strengthening hypotheses or specializing physical parameters.
3. **Zero-`sorry` Solution Verification**:
   - Every claimed solution must compile cleanly against the challenge statement with zero `sorry` and pass semantic audit as required by [`AI-POLICY.md`](../AI-POLICY.md).

---

## Kernel-Backed Verification (`v0.2`)

In `v0.2`, verification of declarations and axiom dependencies is enforced directly through the Lean 4 kernel via `scripts/verify_axioms.sh` and `scripts/check_repo.py`:

```bash
scripts/verify_axioms.sh --profile standard_only <ModuleName> <Decl1> [Decl2 ...]
```

For each declared theorem, `scripts/verify_axioms.sh` queries Lean's `Lean.Environment` and `Lean.collectAxioms` to verify that:

1. Every listed declaration exists in the compiled environment as an actual `theorem` (`ConstantInfo.thmInfo`, never an `axiom`, `def`, or `opaque`).
2. Each declaration's defining module matches `<ModuleName>` verbatim (preventing substitution of unrelated upstream theorems).
3. Transitive axiom dependencies contain zero `sorryAx` and stay strictly within `{propext, Classical.choice, Quot.sound}` (or, if explicitly declared `megatheorems`, within active registered entries of [`ChemPaperLib/Megatheorems/registry.yaml`](../ChemPaperLib/Megatheorems/registry.yaml)).

---

## Future Compatibility with Standalone Comparator Tooling

The minimal-import statement/solution split in `ComparatorChallenges/` is intentionally structured to remain compatible with standalone `comparator`-style verification tools (which check definitional signature equivalence between an untrusted solution environment and a trusted challenge statement environment). With the first Milestone 1 challenge (`M1-GAC-Comparator`) verified, FormalChem plans to pair kernel verification with automated comparator checks in CI.
