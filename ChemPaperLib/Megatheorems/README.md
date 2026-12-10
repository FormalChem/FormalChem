# ChemPaperLib Megatheorems Registry & Policy

`ChemPaperLib/Megatheorems/` isolates well-established, independent upstream mathematical theorems that are not yet available in the pinned version of Mathlib, allowing chemistry formalizations to proceed transparently while tracking every temporary dependency for eventual proof discharge.

> **Current Count (`v0.2`):** 0 active megatheorems (`registry.yaml` has `megatheorems: []`).

---

## Admission Criteria

An `axiom` may be admitted to `ChemPaperLib/Megatheorems/` **only** if it satisfies every condition below:

1. **Established Upstream Result Only**: The statement must be a widely accepted theorem from standard mathematical or mathematical-physics literature (e.g., classical ODE theory, convex analysis, spectral theory, functional analysis) whose proof is independent of the target chemistry paper.
2. **Missing from Pinned Mathlib**: The result (or a straightforward corollary) is demonstrably absent from the repository's pinned Mathlib release (`v4.36.0` in `v0.2`).
3. **No Paper-Specific or Novel Lemmas**: Novel lemmas, main results, or domain-specific intermediate claims of a target paper are **strictly forbidden** from being declared as axioms.
4. **No Physical Modeling Assumptions**: Empirical approximations (e.g., ideal-solution behavior, QSSA, Born–Oppenheimer separation, mean-field lateral interactions) must never be axiomatized; they must be passed explicitly as typed `ModelAssumptions` hypotheses.
5. **Strict Module Placement**: Every `axiom` declaration in the entire repository must reside under `ChemPaperLib/Megatheorems/` (in a Lean module prefixed `ChemPaperLib.Megatheorems.`).
6. **No Global Automation Attributes (Contagion Firewall)**: Registered megatheorems must **never** be tagged with global automation attributes (`@[simp]`, `@[grind]`, `@[aesop]`, or typeclass `instance`). This prevents an upstream axiom from silently leaking into unrelated downstream proofs through automated tactic search; every downstream proof that relies on a megatheorem must cite it explicitly.

---

## `registry.yaml` Schema

All permitted axioms are cataloged in [`registry.yaml`](registry.yaml):

```yaml
schema_version: 1
allowed_standard_axioms:
  - propext
  - Classical.choice
  - Quot.sound
megatheorems: []
```

Each future entry in `megatheorems` must provide all six required fields:

| Field | Requirement |
|---|---|
| `axiom_name` | Fully qualified Lean declaration name (e.g., `ChemPaperLib.Megatheorems.ODE.lasalle_invariance`). |
| `module` | Defining Lean module name; must begin with `ChemPaperLib.Megatheorems.`. |
| `reference` | Authoritative textbook, monograph, or peer-reviewed citation with exact theorem/section number. |
| `justification` | Brief explanation of why downstream chemistry formalizations require the theorem and why it is absent in the pinned Mathlib release. |
| `discharge_status` | One of `open`, `in_progress`, or `discharged`. |
| `review_record` | Reference (PR number, commit SHA, or review log identifier) to the independent mathematical and semantic review approving admission. |

---

## CI & Kernel Verification Enforcement

Repository CI (`scripts/check_repo.py` invoking `scripts/verify_axioms.sh`) enforces the megatheorem policy at both the source level and the Lean 4 kernel level:

- **Standard Axioms Locked & Compiler-Trust Axioms Unconditionally Rejected**: Both `registry.yaml` validation (in `scripts/check_repo.py` and `scripts/verify_axioms.sh`) and Lean 4 kernel axiom auditing verify that `allowed_standard_axioms` equals the exact set `{propext, Classical.choice, Quot.sound}` and unconditionally reject `sorryAx`, `Lean.ofReduceBool`, and `Lean.trustCompiler` under all profiles.
- **Profile Separation (`standard_only` vs. `megatheorems`)**:
  - Entries declared `axioms: standard_only` in `formalization.yaml` may depend **only** on `{propext, Classical.choice, Quot.sound}`.
  - Entries declared `axioms: megatheorems` may depend on standard axioms plus active entries in `registry.yaml` whose `axiom_name` **and** defining module in the Lean `Environment` match `registry.yaml` exactly.
- **Static Placement & Soundness Guards**: `scripts/check_repo.py` scans all project and vendored `.lean` files (ignoring comments and string literals) and rejects any `axiom` declaration outside `ChemPaperLib/Megatheorems/`, alongside forbidden constructs (`unsafe`, `implemented_by`, `native_decide`, `import all`, `@[csimp]`, `@[extern]`, plus `sorry` and `admit` in core, vendored, and `proved` sources).
- **Automation-Attribute Firewall (Criterion 6 — Automated in CI)**: Enforced automatically in CI by `scripts/check_repo.py`, which scans `ChemPaperLib/Megatheorems/` and rejects global (non-`local`, non-`scoped`) automation attributes—`simp`, `grind` (`grind!`, `grind?`, `grind!?`), `aesop`, `instance`, and `default_instance`—applied to `axiom` declarations via either inline `@[...]` syntax or standalone `attribute [...]` commands targeting declared or registered axioms.

---

## Discharge Workflow

Megatheorems are temporary dependencies meant to be retired as proofs are formalized in `ChemPaperLib` or upstreamed to Mathlib:

1. **Prove or Upstream**: Replace the `axiom` with a zero-`sorry` `theorem` proved in `ChemPaperLib/` (or import the equivalent theorem after upgrading Mathlib).
2. **Verify Axiom Reduction**: Run `bash scripts/build_all.sh` and `python3 -B scripts/check_repo.py` to confirm via Lean's kernel that the former axiom no longer appears in transitive axiom sets.
3. **Update Registry & Metadata**:
   - Mark `discharge_status: discharged` in `ChemPaperLib/Megatheorems/registry.yaml` (or retire the axiom entry once no declaration depends on it).
   - Upgrade downstream entries in [`formalization.yaml`](../../formalization.yaml) and [`PROOFS.md`](../../PROOFS.md) from `megatheorems` to `standard_only` once all their megatheorem dependencies are discharged.
