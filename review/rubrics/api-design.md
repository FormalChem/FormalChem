# Review Rubric: API Design

- **Stage**: 2 (Advisory — runs only after all Stage 1 blocking angles pass)
- **Angle**: `api-design`
- **Rubric version**: `v0.5`
- **Output format**: [`../schema.yaml`](../schema.yaml)

## Purpose

Evaluate whether definitions, structures, namespaces, and theorem signatures are idiomatic in Lean 4 / Mathlib, readable to both chemists and formalizers, and cleanly composable across domains. Severe API ergonomics issues should be resolved before promoting a module from `ChemlibAlpha/` to `Chemlib/`.

---

## Checklist

- **`API-1` — Mathlib and chemistry naming discipline**
  - Types, structures, and classes use `UpperCamelCase`; definitions use `lowerCamelCase`; theorems and lemmas use descriptive `snake_case` reflecting their mathematical/chemical content (e.g., `gibbs_phase_rule_add`, `entropyProduction_nonneg`, `hornJacksonEnergy_eq_zero_iff`) rather than opaque numbering (`thm_3_2_b`, `lemma1`).
  - Avoid misleading names (e.g., naming a theorem `entropy_eq_beta_energy_sub_logZ` when the right-hand side is `+ Real.log Z`).
- **`API-2` — Binder and parameter ergonomics (`autoImplicit = false`)**
  - All type variables and parameters are bound explicitly (`autoImplicit = false`, `relaxedAutoImplicit = false`).
  - Prefer implicit binders `{x}` where Lean reliably infers the value from subsequent hypotheses, and explicit binders `(M : <Domain>Model)` where callers supply physical parameters or domain-semantic premise structures.
  - Prefer polymorphic finite index types `{ι : Type*} [Fintype ι] [DecidableEq ι]` over hardcoded `Fin 3` when the underlying chemistry holds for arbitrary finite species/sites.
- **`API-3` — Attribute hygiene (`@[simp]`, `@[ext]`, `@[gcongr]`, `@[positivity]`)**
  - Add `@[simp]` only on terminating, confluent, genuinely simplifying normal-form lemmas; never add global automation attributes to axioms (blocked in CI) or looping rewrite rules.
  - Provide `@[ext]` lemmas for new record structures representing chemical states, networks, or parameter bundles when equality reasoning is common downstream.
- **`API-4` — Cross-domain composability and namespace clarity**
  - Separate reusable definitions and premise records cleanly from theorem blocks so downstream modules can import the interface without pulling in heavy computational scripts.
  - Check namespace alignment: prefer placing declarations under the module's canonical namespace so downstream callers and FQN tools encounter no ambiguous shadowing.

---

## Verdict Criteria

- **`advisory`** (or **`pass`** / **`pass_with_caveats`**): Stage 2 never short-circuits an incubation PR. Tag findings as `major` when an API defect would cause breaking downstream churn if promoted to `Chemlib/`, or `minor` / `suggestion` for ergonomic polish.

---

## Chemistry Formalization Examples

### Positive Example

`Thermodynamics/OpenThermodynamics.lean` parameterizes `OpenStoichiometry (X Y R : Type*) [Fintype X] [Fintype Y] [Fintype R]` over arbitrary finite internal species, external chemostats, and reaction indices, with dot-notation accessors (`K.netFlux`, `K.entropyProduction`, `N.externalAffinity`) that compose smoothly with electrocatalysis and CRNT modules.

### Negative Example (Advisory Improvement)

Declaring `theorem thm_4 (a b c d e : ℝ) (h1 : 0 < a) (h2 : 0 < b) ... : ...` with five positional ungrouped scalars instead of bundling the physical regime in a domain-semantic premise structure (e.g. `<Topic>Model`), and naming the theorem by a textbook section number rather than the physical relation it states.
