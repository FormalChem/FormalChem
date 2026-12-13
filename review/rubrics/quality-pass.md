# Review Rubric: Quality Pass

- **Stage**: 2 (Advisory — holistic final synthesis after Stage 1 passes)
- **Angle**: `quality-pass`
- **Rubric version**: `v0.5`
- **Output format**: [`../schema.yaml`](../schema.yaml)

## Purpose

Provide an integrated, high-level engineering and scientific assessment of a pull request: synthesize cross-cutting observations from all preceding angles, judge readiness for `ChemlibAlpha → Chemlib` promotion, and flag general mathematical lemmas worth upstreaming to Mathlib or factoring into shared core interfaces.

---

## Checklist

- **`QLP-1` — Synthesis of caveats across Stage 1 and Stage 2**
  - Confirm that no combination of individually minor `pass_with_caveats` findings compounds into a misleading overall scientific claim (for example, a slightly loose docstring combined with an undocumented unit convention and an unstated boundary assumption).
- **`QLP-2` — `ChemlibAlpha → Chemlib` promotion readiness check**
  - Explicitly score the target module against all seven promotion requirements in [`../../GOVERNANCE.md`](../../GOVERNANCE.md#4-promotion-criteria-chemlibalpha--chemlib):
    1. Dual-blind semantic audit (`verified_faithful` or `verified_with_caveats`, zero `needs_revision`, zero `stale`);
    2. Zero forbidden constructs and `standard_only` kernel verification;
    3. Downward closure (zero `ChemlibAlpha` / leaf imports, zero bare `import Mathlib`);
    4. Explicit premise structure, same-file satisfiability witness, and five-point `## ModelAssumptions` docstring;
    5. First-principles honesty and Stage 1 physical faithfulness;
    6. Mathlib standard linter compliance (`warningAsError = true`, `lake lint`, zero-import check);
    7. Full CI green and `formalization.yaml` sync.
  - Recommend clearly: **Ready for `Chemlib`**, **Merge to `ChemlibAlpha` first (list concrete remaining promotion items)**, or **Keep in `Papers/` / `Conjectures/`**.
- **`QLP-3` — Mathlib upstreaming opportunities**
  - Identify any self-contained pure mathematics lemmas (linear algebra, convexity, matrix inequalities, ODE comparison, graph spectra, majorization) that have zero chemistry dependencies and could be upstreamed to Mathlib (see [`../../docs/GETTING_STARTED_TASKS.md`](../../docs/GETTING_STARTED_TASKS.md#track-4--upstreaming-general-math-lemmas-to-mathlib)).
- **`QLP-4` — Cross-domain leverage and follow-up roadmap suggestions**
  - Highlight opportunities to connect the new module with existing FormalChem domains (e.g., adding an instantiation to `Composition/ExperimentalFalsification.lean`, extending `Foundations/Premises.lean`, or unlocking a downstream `roadmap/` topic).

---

## Verdict Criteria

- **`advisory`** (or **`pass`** / **`pass_with_caveats`**): Never short-circuits on its own; outputs a concise promotion recommendation and prioritized follow-up suggestions in `summary` and `findings`.

---

## Chemistry Formalization Examples

### Positive Example

The quality pass confirms that a new non-equilibrium thermodynamics module passed all five Stage 1 angles, notes that all seven `Chemlib` criteria are satisfied except for two 105-character lines and a missing dimensionless regime note in `## ModelAssumptions`, recommends fixing those two items before requesting Tier 2 promotion, and flags a general matrix-positivity helper lemma as a clean Mathlib upstream candidate.

### Negative Example (Compounded Caveat Warning)

Even though no single Stage 1 check triggered `block`, the quality pass spots that three separate minor caveats—an unused temperature hypothesis, an abbreviated docstring, and a custom local rate record—together make the module unsuitable for `Chemlib` without refactoring, and recommends landing it in `ChemlibAlpha` first with a tracked follow-up issue.
