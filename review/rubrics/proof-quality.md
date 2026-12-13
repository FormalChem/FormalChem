# Review Rubric: Proof Quality

- **Stage**: 2 (Advisory — runs only after all Stage 1 blocking angles pass; linter and file-length ceilings become hard requirements in `Chemlib/`)
- **Angle**: `proof-quality`
- **Rubric version**: `v0.5`
- **Output format**: [`../schema.yaml`](../schema.yaml)

## Purpose

Maintain fast, maintainable, idiomatic Lean 4 proofs that build cleanly under Mathlib's standard linter suite without excessive elaboration time, memory spikes, or brittle tactic scripts.

---

## Checklist

- **`PRQ-1` — File length and modular decomposition**
  - Recommended target: **≤ 1,000 lines** per module.
  - Hard ceiling in `Chemlib/`: **1,500 lines** (`weak.linter.style.longFile = 1500`, `weak.linter.style.longFileDefValue = 1500` with `warningAsError = true`).
  - If a module exceeds 1,000 lines, recommend splitting cohesive definitions, helper lemmas, and domain applications into smaller sub-modules.
- **`PRQ-2` — Build performance and hotspot avoidance**
  - Watch for known Lean 4 elaboration hotspots documented in [`../../docs/verification.md`](../../docs/verification.md):
    - Heavy `decide` on large finite arithmetic/combinatorial goals;
    - Unbounded `simp` calls where `simp only [...]` is faster and more stable;
    - Repeated `funProp` / `continuity` / `measurability` synthesis on deep composite expressions that should be factored into intermediate `have` lemmas;
    - Massive term-level `ring` / `linarith` / `nlinarith` calls without algebraic factoring.
  - Verify targeted `import Mathlib.*` imports stay minimal so downstream modules do not pay unnecessary `.olean` load costs.
- **`PRQ-3` — Linter readiness (`mathlibStandardSet` & `lake lint`)**
  - Line length ≤ 100 characters (`style.longLine`).
  - Zero unused variables, hypotheses, or tactic bindings (`linter.unusedVariables`, `unusedVariables.analyzeTactics = true`).
  - Clean `omit` / `include` discipline and no silenced compiler warnings.
  - Note: For zero-import files (e.g., pure enum/status files), verify that `weak.*` linter options did not silently skip linting.
- **`PRQ-4` — Proof clarity and maintainability**
  - Prefer structured `calc` chains and named private helper lemmas over opaque 80-line tactic blocks.
  - Avoid fragile tactics that depend on auto-generated hypothesis names (e.g., `rename_i` chains or `assumption` over anonymous contexts).

---

## Verdict Criteria

- **`advisory`** (or **`pass`** / **`pass_with_caveats`**): Stage 2 advisory report. Mark violations of the 1,500-line ceiling, `style.header`, `longLine`, or `unusedVariables` as `major` when the module targets `Chemlib/`, since `Chemlib/` compiles with `warningAsError = true`.

---

## Chemistry Formalization Examples

### Positive Example

A 320-line module imports only the 5 exact `Mathlib.*` files it uses, factors algebraic identities (such as stoichiometric transpose sums and log-ratio inequalities) into short `private theorem` helpers, uses `simp only` with explicit lemma lists, and elaborates in under 5 seconds with zero linter warnings.

### Negative Example (Advisory Improvement)

A 2,100-line single-file proof relies on repeated bare `simp`, invokes `decide` over a large finite permutation group (driving build time above 60 s and peak RSS above 5 GiB), has 40 lines exceeding 100 characters, and leaves unused binders across multiple tactic proofs.
