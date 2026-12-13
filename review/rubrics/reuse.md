# Review Rubric: Reuse

- **Stage**: 1 (Blocking — any `block` verdict short-circuits Stage 2)
- **Angle**: `reuse`
- **Rubric version**: `v0.5`
- **Output format**: [`../schema.yaml`](../schema.yaml)

## Purpose

Keep FormalChem a coherent, composable library rather than a fragmented collection of isolated formula scripts. Reviewers verify that new modules reuse existing Mathlib APIs and shared core-library abstractions instead of duplicating foundational types where chemical conventions can silently diverge.

---

## Checklist

- **`REU-1` — Reuse of shared premise bases (`Foundations/Premises.lean`)**
  - When a module requires standard physical parameters (`PositiveTemperature`, `GasConstant`, `BoltzmannConstant`, `FaradayConstant`, `PlanckConstant`, `ThermalState`), check whether its premise structure extends the shared records in `Foundations/Premises.lean` rather than redeclaring ad-hoc copies of `T : ℝ`, `T_pos : 0 < T`, `R : ℝ`, `R_pos : 0 < R`.
  - Exemptions are acceptable only for intentionally minimal-import `ComparatorChallenges/` files (whose purpose is self-contained external re-proving) or when a specific mathematical abstraction requires a strictly different carrier (must be justified in the docstring).
- **`REU-2` — Reuse of established domain abstractions**
  - Check whether the module redefines core abstractions already present in the library, such as:
    - `Foundations/Units.lean` and `Foundations/Stoichiometry.lean` (units, dimensional analysis, stoichiometric subspaces),
    - `Kinetics/Network.lean` and `Kinetics/MassAction.lean` (`ReactionNetwork`, `Rates`, `PosRates`, `IsComplexBalanced`, `massActionVF`),
    - `Dynamics/Flow.lean` (`IsGlobalForwardSolution`, `hornJacksonEnergy`, `omegaLimit`),
    - `SurfaceAndCatalysis/Simplex.lean` (`OpenSimplex`, vacancy-dropping maps),
    - `Thermodynamics/OpenThermodynamics.lean` and `Thermodynamics/EntropyProduction.lean` (`OpenStoichiometry`, `PositiveKinetics`, `LocalDetailedBalance`).
- **`REU-3` — Reuse of Mathlib theorems and structures**
  - Prefer existing Mathlib linear algebra, convex analysis, calculus, matrix positivity, and measure theory lemmas over re-proving standard mathematical facts locally.
  - Note: Targeted `import Mathlib.*` imports are mandatory; never use bare `import Mathlib`.
- **`REU-4` — Core vs leaf placement**
  - If a definition or lemma introduced inside `Papers/<Slug>/` or `Conjectures/` is reusable across multiple domains or models, check whether it belongs in the core library (`Chemlib/` or `ChemlibAlpha/`, or `ChemPaperLib/` during `v0.4`) rather than trapped inside a single paper directory.

---

## Verdict Criteria

- **`block`**: Redefining an existing core-library domain type (e.g., `ReactionNetwork`, `OpenSimplex`, `OpenStoichiometry`, or `PositiveTemperature`) in a core module without compelling mathematical justification, breaking cross-domain interoperability; or re-proving a substantial Mathlib theorem already present in the pinned Mathlib version when direct reuse is straightforward.
- **`pass_with_caveats`**: Minor local helper definitions that could later be consolidated into `Foundations/` or a shared domain utility, without creating conflicting semantic definitions.
- **`pass`**: Cleanly builds on Mathlib and existing core-library abstractions, preserving cross-domain composability.

---

## Chemistry Formalization Examples

### Positive Example (Pass)

A new electrocatalysis microkinetics module imports `Foundations.Premises` (`ThermalState`, `FaradayConstant`), `SurfaceAndCatalysis.Simplex` (`OpenSimplex`), and `Electrochemistry.ButlerVolmer`, deriving overpotential-dependent coverage bounds that compose directly with `Thermodynamics.OpenThermodynamics` entropy-production theorems.

### Negative Examples (Block)

1. **Duplicate reaction-network representation**: A new `Kinetics/` or `SurfaceAndCatalysis/` module defines its own `structure MyChemNet` with custom stoichiometric matrices and mass-action rate vectors instead of using `Kinetics.Network.ReactionNetwork` and `Kinetics.MassAction.massActionVF`, making it impossible to apply existing deficiency, siphon, or Lyapunov theorems to it.
2. **Duplicate thermodynamic parameter bundle**: A new `Thermodynamics/` module declares its own `structure ThermoParams` containing `T : ℝ`, `hT : 0 < T`, `R : ℝ`, `hR : 0 < R` instead of extending `Foundations.Premises.ThermalState`, fragmenting the assumption ledger.
