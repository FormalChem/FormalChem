# Review Rubric: Physical Faithfulness

- **Stage**: 1 (Blocking — any `block` verdict short-circuits Stage 2)
- **Angle**: `physical-faithfulness`
- **Rubric version**: `v0.5`
- **Output format**: [`../schema.yaml`](../schema.yaml)

## Purpose

Ensure that formalized definitions, signs, constants, units, premise bundles, and derivations represent honest chemistry and physics—not algebraically convenient caricatures or circular definitions masquerading as physical laws.

---

## Checklist

- **`PF-1` — Sign, prefactor, and unit-convention fidelity**
  - Verify signs and constants against standard IUPAC / primary literature conventions (e.g., Gibbs free energy $\Delta G = \Delta H - T \Delta S$, Nernst sign for reduction vs oxidation potentials, entropy production $\sigma \ge 0$, Butler–Volmer anodic/cathodic symmetry factor $\alpha \in (0, 1)$, Onsager matrix $L = -J\,\mathrm{diag}(c)$).
  - Verify dimensional consistency: every exponential argument, logarithm argument, and additive combination of physical quantities must be dimensionally homogeneous; if reduced units ($k_B = 1$, $\hbar = 1$, $RT = 1$) are used, they must be stated explicitly in both code comments and docstrings.
- **`PF-2` — Explicit, non-vacuous, physically realizable premise structures**
  - Physical idealizations (ideal gas, dilute solution, mean-field lateral interaction, single-site Langmuir adsorption, harmonic oscillator, zero non-adiabatic coupling) must live in a typed domain-semantic premise structure (registered in `catalog/premise_structures.yaml`), not baked silently into an opaque `def`.
  - Every premise structure must have a concrete, physically realizable, same-file public zero-argument satisfiability witness (e.g., positive temperature, positive rate constants, non-degenerate basis) demonstrating the regime is non-empty.
- **`PF-3` — First-principles derivation vs phenomenological postulate**
  - Distinguish rigorously between:
    1. **First-principles or structural derivations** (e.g., deriving the Gibbs–Duhem relation from Euler homogeneity of extensive thermodynamic potentials, or deriving Onsager symmetry from microscopic time-reversibility); and
    2. **Phenomenological / empirical constitutive models** (e.g., Langmuir, Frumkin, Hammett, Henry, Marcus, or Arrhenius forms).
  - Never encode a target physical law directly inside a `def` or assumption field and present the module as deriving that law from first principles. When formalizing a phenomenological model, state plainly what is postulated as the model input and what structural consequences are derived from it.
- **`PF-4` — Applicability window and dimensionless regime**
  - Verify that the physical validity window (such as $\hbar\omega / (k_B T) \ll 1$ for classical equipartition, ionic strength $I \to 0$ for Debye–Hückel limiting slopes, or low pressure $P \to 0$ for Henry's law) is accurately identified and not contradicted by the formalized domain.
- **`PF-5` — Falsification and counterexample honesty**
  - Dropping a critical physical hypothesis (e.g., positivity of rate constants, detailed balance, positive semidefiniteness of an interaction matrix, ideal-solution activity) should genuinely break the physical conclusion; verify that stated failure modes are accurate and, where counterexamples are claimed, that they witness the actual physical breakdown rather than a type-level degenerate zero.

---

## Verdict Criteria

- **`block`**: Any sign error, wrong prefactor, or dimensional mismatch (such as adding energy to entropy or taking `Real.exp` of a dimensionful quantity without stating reduced units); a target law smuggled into `def` and claimed as a first-principles derivation; an unsatisfiable or physically impossible premise structure; or missing satisfiability witness on a newly introduced `*Assumptions`/`*Hypotheses`/`*Premise`/`*Regularity` structure.
- **`pass_with_caveats`**: Physics, signs, units, and witnesses are sound, but documentation omits secondary caveats (e.g., an explicit dimensionless window or a unit-convention reminder that is clear from the formula).
- **`pass`**: Definitions, signs, units, witnesses, derivation-vs-model honesty, and validity regimes all align faithfully with primary chemical physics literature.

---

## Chemistry Formalization Examples

### Positive Example (Pass)

In `StatisticalMechanics/Equipartition.lean`, Gaussian partition integrals are derived analytically from Mathlib measure theory for any positive quadratic stiffness `0 < c` and positive thermal scale `0 < k, 0 < T` (extending `PositiveTemperature`), yielding `c * ⟨x^2⟩ = k * T / 2`, `idealGasHeatCapacity = 3 * N * k / 2`, and `dulongPetit = 3 * N * k`. A concrete witness (`T = k = c = 1`) proves the premise structure non-empty, and the `## Physical Scope` docstring explicitly notes the classical high-temperature validity regime $\hbar\omega / (k_B T) \ll 1$ and the exclusion of quantum freeze-out and anharmonicity.

### Negative Examples (Block)

1. **Circular "derivation" baked into `def`**: Defining `def vanTHoffK (ΔH ΔS R T : ℝ) := Real.exp (-ΔH / (R * T) + ΔS / R)` and then proving `d/dT (log (vanTHoffK ...)) = ΔH / (R * T^2)` while describing the module as a "thermodynamic derivation of the van 't Hoff equation from the Gibbs–Helmholtz relation" rather than differentiation of a constant-enthalpy constitutive ansatz.
2. **Dimensional mismatch**: Writing `Real.exp (-Ea / T)` alongside a docstring stating `Ea` is in $\mathrm{J\,mol^{-1}}$ and `T` in $\mathrm{K}$ while silently dropping the gas constant $R$ without declaring reduced units $R = 1$.
3. **Unphysical zero-flux witness**: Allowing `forwardRate ≥ 0` instead of `0 < forwardRate` in detailed-balanced mass-action kinetics, so `kf = kb = 0` vacuously satisfies flux balance `kf * c^α = kb * c^β` with zero active chemical reactions.
