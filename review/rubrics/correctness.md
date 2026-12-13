# Review Rubric: Correctness

- **Stage**: 1 (Blocking — any `block` verdict short-circuits Stage 2)
- **Angle**: `correctness`
- **Rubric version**: `v0.5`
- **Output format**: [`../schema.yaml`](../schema.yaml)

## Purpose

Verify that every claimed theorem is genuinely proved without unsound escape hatches, that every formal statement matches its prose and catalog description without overclaiming, and that no vacuous hypothesis, empty type, or Lean totalization artifact makes a theorem trivially true or mathematically misleading.

---

## Checklist

- **`COR-1` — Zero forbidden constructs and sound axiom footprint**
  - No `sorry`, `admit`, `unsafe`, `implemented_by`, `native_decide`, `import all`, `@[csimp]`, or `@[extern]` in proved modules.
  - No `axiom` outside an explicitly registered, reviewed entry in `Megatheorems/registry.yaml`.
  - All declarations claimed as `proved` belong to the entry's own module and verify under `standard_only` (`propext`, `Classical.choice`, `Quot.sound`) unless explicitly registered under `megatheorems`.
- **`COR-2` — Non-vacuity and edge-case degeneracy check**
  - Verify that premises are jointly satisfiable (`ModelAssumptions` or premise bundles are inhabited by a concrete witness).
  - Check finite-index types for `[Nonempty ι]` when sums, partition functions, or averages would collapse to `0` on an empty type.
  - Check Lean totalization traps: `x / 0 = 0`, `Real.log 0 = 0`, `Real.sqrt x = 0` for `x < 0`, `sInf ∅ = 0`, and natural-number subtraction `a - b = 0` for `a < b`. Verify hypotheses exclude degenerate inputs where totalization would mask divergence or produce spurious equalities.
- **`COR-3` — Statement-to-prose and catalog fidelity**
  - Compare every registered theorem's actual Lean type against its docstring, `formalization.yaml` title/description, `DERIVATION.md`, and `Papers/<Slug>/README.md` mapping.
  - Reject any overclaim: e.g., claiming a bijection when Lean proves only a surjection, claiming global convergence when Lean only defines a predicate, or claiming an equality when Lean proves only an inequality.
- **`COR-4` — Hypothesis strength and hidden postulates**
  - Inspect theorem hypotheses to confirm the conclusion is not already smuggled into an assumption (e.g., an unused or tautological equivalence, or a hypothesis stronger than the conclusion).
  - For theorems claiming to prove an external paper or standard-model result, verify that no proof step is skipped by an extra ad-hoc hypothesis absent from the cited statement without explicit disclosure.
- **`COR-5` — Declaration ownership and registry integrity**
  - Every name listed in `verified_declarations` is a genuine `theorem` defined in the entry's declared file (not re-exported from Mathlib or another module).

---

## Verdict Criteria

- **`block`**: Any forbidden construct or unauthorized axiom; a vacuous or contradictory premise set; an unchecked Lean totalization artifact that invalidates the stated mathematical claim; a prose/catalog claim strictly stronger than the Lean theorem; or a hidden tautological hypothesis.
- **`pass_with_caveats`**: All Lean theorems are mathematically sound and match their stated scope, with only minor non-misleading imprecisions (e.g., an unused hypothesis parameter that does not weaken validity, or a boundary convention that should be highlighted in documentation).
- **`pass`**: Every theorem is sound, non-vacuous, edge-case clean, and faithfully described across code, docstrings, and catalog metadata.

---

## Chemistry Formalization Examples

### Positive Example (Pass)

In `Thermodynamics/OpenThermodynamics.lean` and `Dynamics/Flow.lean`, the Horn–Jackson free-energy non-negativity theorem explicitly requires `IsPos xStar` (`∀ i, 0 < xStar i`) and `∀ i, 0 ≤ x i`, handling boundary coordinates `x i = 0` explicitly via `0 * (Real.log (0 / xStar i) - 1) + xStar i = xStar i ≥ 0`. Every hypothesis is necessary: dropping `IsPos xStar` allows `x = 1, xStar = 0`, which evaluates to `-1` under Lean's totalized division and `Real.log 0 = 0`.

### Negative Examples (Block)

1. **Empty-type or division-by-zero totalization masking**: A canonical partition function theorem proves `∑ i, boltz E β i = 1` without `[Nonempty ι]`, or proves Gibbs' inequality `D(p ‖ q) = 0 ↔ p = q` without requiring `∀ i, 0 < q i` (allowing `p = (1, 0), q = (0, 1)` to totalize `Real.log (1 / 0) = 0`).
2. **Prose overclaiming**: A `formalization.yaml` entry and module docstring claim "the Bloch-sphere map is a bijection and establishes directional spectra," while the Lean theorem only proves surjectivity onto the unit ball and mentions no directional spectrum.
3. **Tautological hypothesis**: A theorem titled `arrhenius_rate_law` takes `h_law : ∀ T, k T = A * Real.exp (-Ea / (R * T))` as an input field and returns `k T = A * Real.exp (-Ea / (R * T))` as its conclusion while describing the module as a kinetic derivation.
