module

public import Chemlib.Foundations.Units
public import Chemlib.Kinetics.ArrheniusLaw
public import Chemlib.Electrochemistry.NernstEquation
public import Chemlib.SurfaceAndCatalysis.LangmuirIsotherm
public import Chemlib.ChemicalEngineering.HenryLaw
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Falsifying shared parameters with bounded observations

## Physical Scope

- **Physical interpretation**. Temperatures are in kelvin, pressures use a common unit,
  and reaction quotients and activities are dimensionless and positive. Potentials may
  have either sign and use volts. Rates are expressed relative to a fixed reference
  before taking logarithms. The formal variables are real numbers without unit types.
- **Shared parameters**. Each fit uses one Arrhenius prefactor and activation energy,
  one Nernst standard potential and electron number, one Langmuir affinity (and capacity
  for uptake), or one pair of Henry standard potentials. Activation energy may be signed.
- **Error bounds**. The bands are closed and deterministic. A fit itself implies
  nonnegative radii. Taking logarithms or reciprocals of an entire measurement band
  requires a positive lower endpoint. The coverage bounds use upper endpoints below one.
- **Scope**. Disjoint parameter or slope intervals exclude a common fit. Touching
  endpoints can also suffice when the model imposes a strict inequality, as in the
  Nernst sign and Langmuir saturation criteria. Varying parameters between observations
  or exceeding the error bounds can invalidate these conclusions.

The scalar results with explicit physical assumptions specialize algebraic criteria
with fewer hypotheses. The indexed results exclude a fit to a whole series using
only the indicated observations. `TwoPointObservationAssumptions` packages the first
two measurements when both are positive. The benchmarks are
synthetic and use normalized constants except in the 298.15 K Nernst examples.
- Quantities use the units and types declared by this module.
-/

@[expose] public section

namespace FormalChem.Composition.MultiPointFalsification

open Chemlib.Foundations.Units
open Chemlib.Kinetics.ArrheniusLaw (arrhenius log_arrhenius)
open Chemlib.Electrochemistry.NernstEquation (nernst nernst_strictAntiOn)
open Chemlib.SurfaceAndCatalysis.LangmuirIsotherm
  (coverage coverage_lt_one adsorbedAmount adsorbedAmount_lineweaverBurk)
open Chemlib.ChemicalEngineering.HenryLaw
  (Equilibrium henryConstant pressure_eq_henry_mul_activity)
open Real (log)

/-- Two observations with ordered inputs and measurement tolerances. -/
structure TwoPointObservationAssumptions where
  /-- First input. -/
  x₁ : ℝ
  /-- Second input. -/
  x₂ : ℝ
  /-- First measured response. -/
  y₁ : ℝ
  /-- Second measured response. -/
  y₂ : ℝ
  /-- First error tolerance. -/
  δ₁ : ℝ
  /-- Second error tolerance. -/
  δ₂ : ℝ
  x₁_pos : 0 < x₁
  x₂_pos : 0 < x₂
  ordered : x₁ < x₂
  y₁_pos : 0 < y₁
  y₂_pos : 0 < y₂
  δ₁_nonneg : 0 ≤ δ₁
  δ₂_nonneg : 0 ≤ δ₂

/-- A pair satisfying the observation assumptions. -/
theorem twoPointObservationAssumptions_nonempty : Nonempty TwoPointObservationAssumptions := by
  refine ⟨⟨1, 10, 1 / 2, 10 / 11, 1 / 100, 1 / 100, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;> norm_num

/-- One admissible parameter must satisfy all observation bands simultaneously. -/
def MultiPointRealizable {ι Θ X : Type*} (P : Θ → Prop) (f : Θ → X → ℝ)
    (xs : ι → X) (ys δs : ι → ℝ) : Prop :=
  ∃ θ, P θ ∧ ∀ i, |ys i - f θ (xs i)| ≤ δs i

/-- Disjoint parameter intervals exclude a shared model. -/
theorem falsification_of_disjoint_param_intervals {L₁ H₁ L₂ H₂ : ℝ}
    (h : H₁ < L₂ ∨ H₂ < L₁) :
    ¬ ∃ θ : ℝ, (L₁ ≤ θ ∧ θ ≤ H₁) ∧ (L₂ ≤ θ ∧ θ ≤ H₂) := by
  rintro ⟨θ, ⟨hl, hu⟩, ⟨hl', hu'⟩⟩
  exact h.elim (not_lt_of_ge (hl'.trans hu)) (not_lt_of_ge (hl.trans hu'))

private theorem band {y f δ : ℝ} (h : |y - f| ≤ δ) : y - δ ≤ f ∧ f ≤ y + δ := by
  obtain ⟨hl, hu⟩ := abs_le.mp h
  constructor <;> linarith

/-- Strict separation of the two adjacent secant slope intervals. -/
def SlopeBandsDisjoint (u₁ u₂ u₃ L₁ H₁ L₂ H₂ L₃ H₃ : ℝ) : Prop :=
  (H₂ - L₁) / (u₂ - u₁) < (L₃ - H₂) / (u₃ - u₂) ∨
  (H₃ - L₂) / (u₃ - u₂) < (L₂ - H₁) / (u₂ - u₁)

/-- Slope interval determined by two affine observations. -/
theorem affine_two_point_slope_bounds {u₁ u₂ L₁ H₁ L₂ H₂ a b : ℝ} (hu : u₁ < u₂)
    (h₁ : L₁ ≤ a + b * u₁ ∧ a + b * u₁ ≤ H₁)
    (h₂ : L₂ ≤ a + b * u₂ ∧ a + b * u₂ ≤ H₂) :
    (L₂ - H₁) / (u₂ - u₁) ≤ b ∧ b ≤ (H₂ - L₁) / (u₂ - u₁) := by
  rw [div_le_iff₀ (sub_pos.mpr hu), le_div_iff₀ (sub_pos.mpr hu)]
  constructor <;> linarith

/-- Three-point exclusion criterion for an affine response. -/
theorem affine_three_point_falsification {u₁ u₂ u₃ L₁ H₁ L₂ H₂ L₃ H₃ : ℝ}
    (h₁₂ : u₁ < u₂) (h₂₃ : u₂ < u₃)
    (h : SlopeBandsDisjoint u₁ u₂ u₃ L₁ H₁ L₂ H₂ L₃ H₃) :
    ¬ ∃ a b : ℝ, L₁ ≤ a + b * u₁ ∧ a + b * u₁ ≤ H₁ ∧
      L₂ ≤ a + b * u₂ ∧ a + b * u₂ ≤ H₂ ∧ L₃ ≤ a + b * u₃ ∧ a + b * u₃ ≤ H₃ := by
  rintro ⟨a, b, l₁, r₁, l₂, r₂, l₃, r₃⟩
  exact falsification_of_disjoint_param_intervals h
    ⟨b, affine_two_point_slope_bounds h₁₂ ⟨l₁, r₁⟩ ⟨l₂, r₂⟩,
      affine_two_point_slope_bounds h₂₃ ⟨l₂, r₂⟩ ⟨l₃, r₃⟩⟩

/-- Symmetric three-point exclusion criterion. -/
theorem affine_three_point_symmetric_falsification {u₁ u₂ u₃ z₁ z₂ z₃ ε₁ ε₂ ε₃ : ℝ}
    (h₁₂ : u₁ < u₂) (h₂₃ : u₂ < u₃)
    (h : SlopeBandsDisjoint u₁ u₂ u₃ (z₁ - ε₁) (z₁ + ε₁) (z₂ - ε₂) (z₂ + ε₂)
      (z₃ - ε₃) (z₃ + ε₃)) :
    ¬ ∃ a b : ℝ, |z₁ - (a + b * u₁)| ≤ ε₁ ∧ |z₂ - (a + b * u₂)| ≤ ε₂ ∧
      |z₃ - (a + b * u₃)| ≤ ε₃ := by
  rintro ⟨a, b, e₁, e₂, e₃⟩
  exact affine_three_point_falsification h₁₂ h₂₃ h
    ⟨a, b, (band e₁).1, (band e₁).2, (band e₂).1, (band e₂).2, band e₃⟩

/-! ## Arrhenius rates -/

private theorem temp_order {R S T : ℝ} (hR : 0 < R) (hS : 0 < S) (hst : S < T) :
    -1 / (R * S) < -1 / (R * T) := by
  rw [neg_div, neg_div, neg_lt_neg_iff]
  exact one_div_lt_one_div_of_lt (mul_pos hR hS) (mul_lt_mul_of_pos_left hst hR)

private theorem log_rate {A Ea R T : ℝ} (hA : 0 < A) :
    log (arrhenius A Ea R T) = log A + Ea * (-1 / (R * T)) := by
  rw [log_arrhenius hA]
  ring

/-- The measured log rates may be arbitrary real numbers. -/
theorem arrhenius_two_temp_Ea_bounds_of_log_rates {A Ea R T₁ T₂ z₁ z₂ ε₁ ε₂ : ℝ}
    (hA : 0 < A) (hR : 0 < R) (hT : 0 < T₁) (ht : T₁ < T₂)
    (e₁ : |z₁ - log (arrhenius A Ea R T₁)| ≤ ε₁)
    (e₂ : |z₂ - log (arrhenius A Ea R T₂)| ≤ ε₂) :
    (z₂ - ε₂ - (z₁ + ε₁)) / (-1 / (R * T₂) - -1 / (R * T₁)) ≤ Ea ∧
    Ea ≤ (z₂ + ε₂ - (z₁ - ε₁)) / (-1 / (R * T₂) - -1 / (R * T₁)) := by
  rw [log_rate hA] at e₁ e₂
  exact affine_two_point_slope_bounds (temp_order hR hT ht) (band e₁) (band e₂)

/-- Activation-energy bounds from two temperatures. -/
theorem arrhenius_two_temp_Ea_bounds {A Ea R T₁ T₂ y₁ y₂ ε₁ ε₂ : ℝ}
    (hA : 0 < A) (hR : 0 < R) (hT : 0 < T₁) (ht : T₁ < T₂)
    (_hy₁ : 0 < y₁) (_hy₂ : 0 < y₂) (_hε₁ : 0 ≤ ε₁) (_hε₂ : 0 ≤ ε₂)
    (e₁ : |log y₁ - log (arrhenius A Ea R T₁)| ≤ ε₁)
    (e₂ : |log y₂ - log (arrhenius A Ea R T₂)| ≤ ε₂) :
    (log y₂ - ε₂ - (log y₁ + ε₁)) / (-1 / (R * T₂) - -1 / (R * T₁)) ≤ Ea ∧
    Ea ≤ (log y₂ + ε₂ - (log y₁ - ε₁)) / (-1 / (R * T₂) - -1 / (R * T₁)) :=
  arrhenius_two_temp_Ea_bounds_of_log_rates hA hR hT ht e₁ e₂

/-- Disjoint activation energy intervals exclude a common fit to log rates. -/
theorem arrhenius_three_temp_log_falsification_of_log_rates {R T₁ T₂ T₃ z₁ z₂ z₃ ε₁ ε₂ ε₃ : ℝ}
    (hR : 0 < R) (hT : 0 < T₁) (h₁₂ : T₁ < T₂) (h₂₃ : T₂ < T₃)
    (h : SlopeBandsDisjoint (-1 / (R * T₁)) (-1 / (R * T₂)) (-1 / (R * T₃))
      (z₁ - ε₁) (z₁ + ε₁) (z₂ - ε₂) (z₂ + ε₂)
      (z₃ - ε₃) (z₃ + ε₃)) :
    ¬ ∃ A Ea : ℝ, 0 < A ∧ |z₁ - log (arrhenius A Ea R T₁)| ≤ ε₁ ∧
      |z₂ - log (arrhenius A Ea R T₂)| ≤ ε₂ ∧
      |z₃ - log (arrhenius A Ea R T₃)| ≤ ε₃ := by
  rintro ⟨A, Ea, hA, e₁, e₂, e₃⟩
  rw [log_rate hA] at e₁ e₂ e₃
  exact affine_three_point_symmetric_falsification (temp_order hR hT h₁₂)
    (temp_order hR (hT.trans h₁₂) h₂₃) h ⟨log A, Ea, e₁, e₂, e₃⟩

/-- Reject an Arrhenius fit using three logarithmic rates. -/
theorem arrhenius_three_temp_log_falsification {R T₁ T₂ T₃ y₁ y₂ y₃ ε₁ ε₂ ε₃ : ℝ}
    (hR : 0 < R) (hT : 0 < T₁) (h₁₂ : T₁ < T₂) (h₂₃ : T₂ < T₃)
    (_hy₁ : 0 < y₁) (_hy₂ : 0 < y₂) (_hy₃ : 0 < y₃)
    (_hε₁ : 0 ≤ ε₁) (_hε₂ : 0 ≤ ε₂) (_hε₃ : 0 ≤ ε₃)
    (h : SlopeBandsDisjoint (-1 / (R * T₁)) (-1 / (R * T₂)) (-1 / (R * T₃))
      (log y₁ - ε₁) (log y₁ + ε₁) (log y₂ - ε₂) (log y₂ + ε₂)
      (log y₃ - ε₃) (log y₃ + ε₃)) :
    ¬ ∃ A Ea : ℝ, 0 < A ∧ |log y₁ - log (arrhenius A Ea R T₁)| ≤ ε₁ ∧
      |log y₂ - log (arrhenius A Ea R T₂)| ≤ ε₂ ∧
      |log y₃ - log (arrhenius A Ea R T₃)| ≤ ε₃ :=
  arrhenius_three_temp_log_falsification_of_log_rates hR hT h₁₂ h₂₃ h

private theorem log_band {A Ea R T y δ : ℝ} (hA : 0 < A) (hd : δ < y)
    (e : |y - arrhenius A Ea R T| ≤ δ) :
    log (y - δ) ≤ log A + Ea * (-1 / (R * T)) ∧
    log A + Ea * (-1 / (R * T)) ≤ log (y + δ) := by
  rw [← log_rate hA]
  obtain ⟨hl, hu⟩ := band e
  exact ⟨Real.log_le_log (sub_pos.mpr hd) hl, Real.log_le_log ((sub_pos.mpr hd).trans_le hl) hu⟩

/-- A positive lower endpoint suffices to take logarithms in any putative fit. -/
theorem arrhenius_three_temp_linear_falsification_of_pos_lower_bounds
    {R T₁ T₂ T₃ y₁ y₂ y₃ δ₁ δ₂ δ₃ : ℝ}
    (hR : 0 < R) (hT : 0 < T₁) (h₁₂ : T₁ < T₂) (h₂₃ : T₂ < T₃)
    (hy₁ : δ₁ < y₁) (hy₂ : δ₂ < y₂) (hy₃ : δ₃ < y₃)
    (h : SlopeBandsDisjoint (-1 / (R * T₁)) (-1 / (R * T₂)) (-1 / (R * T₃))
      (log (y₁ - δ₁)) (log (y₁ + δ₁)) (log (y₂ - δ₂)) (log (y₂ + δ₂))
      (log (y₃ - δ₃)) (log (y₃ + δ₃))) :
    ¬ ∃ A Ea : ℝ, 0 < A ∧ |y₁ - arrhenius A Ea R T₁| ≤ δ₁ ∧
      |y₂ - arrhenius A Ea R T₂| ≤ δ₂ ∧ |y₃ - arrhenius A Ea R T₃| ≤ δ₃ := by
  rintro ⟨A, Ea, hA, e₁, e₂, e₃⟩
  obtain ⟨l₁, r₁⟩ := log_band hA hy₁ e₁
  obtain ⟨l₂, r₂⟩ := log_band hA hy₂ e₂
  exact affine_three_point_falsification (temp_order hR hT h₁₂)
    (temp_order hR (hT.trans h₁₂) h₂₃) h
    ⟨log A, Ea, l₁, r₁, l₂, r₂, log_band hA hy₃ e₃⟩

/-- Reject an Arrhenius fit using three linear-scale measurements. -/
theorem arrhenius_three_temp_linear_falsification {R T₁ T₂ T₃ y₁ y₂ y₃ δ₁ δ₂ δ₃ : ℝ}
    (hR : 0 < R) (hT : 0 < T₁) (h₁₂ : T₁ < T₂) (h₂₃ : T₂ < T₃)
    (_hδ₁ : 0 ≤ δ₁) (_hδ₂ : 0 ≤ δ₂) (_hδ₃ : 0 ≤ δ₃)
    (hy₁ : δ₁ < y₁) (hy₂ : δ₂ < y₂) (hy₃ : δ₃ < y₃)
    (h : SlopeBandsDisjoint (-1 / (R * T₁)) (-1 / (R * T₂)) (-1 / (R * T₃))
      (log (y₁ - δ₁)) (log (y₁ + δ₁)) (log (y₂ - δ₂)) (log (y₂ + δ₂))
      (log (y₃ - δ₃)) (log (y₃ + δ₃))) :
    ¬ ∃ A Ea : ℝ, 0 < A ∧ |y₁ - arrhenius A Ea R T₁| ≤ δ₁ ∧
      |y₂ - arrhenius A Ea R T₂| ≤ δ₂ ∧ |y₃ - arrhenius A Ea R T₃| ≤ δ₃ :=
  arrhenius_three_temp_linear_falsification_of_pos_lower_bounds hR hT h₁₂ h₂₃ hy₁ hy₂ hy₃ h

/-! ## Nernst potentials -/

/-- For fixed electron number the difference identity needs only nonzero quotients. -/
theorem nernst_two_quotient_falsification_of_ne_zero {R T F n Q₁ Q₂ E₁ E₂ δ₁ δ₂ : ℝ}
    (hQ₁ : Q₁ ≠ 0) (hQ₂ : Q₂ ≠ 0)
    (h : δ₁ + δ₂ < |(E₂ - E₁) + R * T / (n * F) * log (Q₂ / Q₁)|) :
    ¬ ∃ E0 : ℝ, |E₁ - nernst E0 R T n F Q₁| ≤ δ₁ ∧ |E₂ - nernst E0 R T n F Q₂| ≤ δ₂ := by
  rintro ⟨E0, e₁, e₂⟩
  rw [Real.log_div hQ₂ hQ₁] at h
  apply h.not_ge
  unfold nernst at e₁ e₂
  rw [abs_le] at e₁ e₂ ⊢
  constructor <;> linarith

/-- Two-quotient exclusion test for Nernst potentials. -/
theorem nernst_two_quotient_falsification {R T F n Q₁ Q₂ E₁ E₂ δ₁ δ₂ : ℝ}
    (_hR : 0 < R) (_hT : 0 < T) (_hF : 0 < F) (_hn : 0 < n)
    (hQ : 0 < Q₁) (hq : Q₁ < Q₂) (_hδ₁ : 0 ≤ δ₁) (_hδ₂ : 0 ≤ δ₂)
    (h : δ₁ + δ₂ < |(E₂ - E₁) + R * T / (n * F) * log (Q₂ / Q₁)|) :
    ¬ ∃ E0 : ℝ, |E₁ - nernst E0 R T n F Q₁| ≤ δ₁ ∧ |E₂ - nernst E0 R T n F Q₂| ≤ δ₂ :=
  nernst_two_quotient_falsification_of_ne_zero hQ.ne' (hQ.trans hq).ne' h

/-- Strict decrease excludes even touching bands in the opposite order. -/
theorem nernst_two_quotient_sign_falsification_of_pos_mul {R T F Q₁ Q₂ E₁ E₂ δ₁ δ₂ : ℝ}
    (hRT : 0 < R * T) (hF : 0 < F) (hQ : 0 < Q₁) (hq : Q₁ < Q₂)
    (h : E₁ + δ₁ ≤ E₂ - δ₂) :
    ¬ ∃ E0 n : ℝ, 0 < n ∧ |E₁ - nernst E0 R T n F Q₁| ≤ δ₁ ∧
      |E₂ - nernst E0 R T n F Q₂| ≤ δ₂ := by
  rintro ⟨E0, n, hn, e₁, e₂⟩
  have hstrict := nernst_strictAntiOn (E0 := E0) (R := R * T) (T := 1)
    hRT one_pos hn hF hQ (hQ.trans hq) hq
  change nernst E0 (R * T) 1 n F Q₂ < nernst E0 (R * T) 1 n F Q₁ at hstrict
  have hbad : nernst E0 R T n F Q₁ ≤ nernst E0 R T n F Q₂ :=
    (band e₁).2.trans (h.trans (band e₂).1)
  have heq (Q : ℝ) : nernst E0 R T n F Q = nernst E0 (R * T) 1 n F Q := by
    simp [nernst]
  rw [heq Q₁, heq Q₂] at hbad
  linarith

/-- Sign inconsistency between two Nernst readings. -/
theorem nernst_two_quotient_sign_falsification {R T F Q₁ Q₂ E₁ E₂ δ₁ δ₂ : ℝ}
    (hR : 0 < R) (hT : 0 < T) (hF : 0 < F) (hQ : 0 < Q₁) (hq : Q₁ < Q₂)
    (_hδ₁ : 0 ≤ δ₁) (_hδ₂ : 0 ≤ δ₂) (h : E₁ + δ₁ ≤ E₂ - δ₂) :
    ¬ ∃ E0 n : ℝ, 0 < n ∧ |E₁ - nernst E0 R T n F Q₁| ≤ δ₁ ∧
      |E₂ - nernst E0 R T n F Q₂| ≤ δ₂ :=
  nernst_two_quotient_sign_falsification_of_pos_mul (mul_pos hR hT) hF hQ hq h

/-- The slope test excludes every affine dependence on the logarithm of the quotient. -/
theorem nernst_three_quotient_falsification_of_disjoint_slopes
    {R T F Q₁ Q₂ Q₃ E₁ E₂ E₃ δ₁ δ₂ δ₃ : ℝ}
    (hQ : 0 < Q₁) (h₁₂ : Q₁ < Q₂) (h₂₃ : Q₂ < Q₃)
    (h : SlopeBandsDisjoint (log Q₁) (log Q₂) (log Q₃)
      (E₁ - δ₁) (E₁ + δ₁) (E₂ - δ₂) (E₂ + δ₂) (E₃ - δ₃) (E₃ + δ₃)) :
    ¬ ∃ E0 n : ℝ, 0 < n ∧ |E₁ - nernst E0 R T n F Q₁| ≤ δ₁ ∧
      |E₂ - nernst E0 R T n F Q₂| ≤ δ₂ ∧ |E₃ - nernst E0 R T n F Q₃| ≤ δ₃ := by
  rintro ⟨E0, n, _, e₁, e₂, e₃⟩
  apply affine_three_point_symmetric_falsification (Real.log_lt_log hQ h₁₂)
    (Real.log_lt_log (hQ.trans h₁₂) h₂₃) h
  refine ⟨E0, -(R * T / (n * F)), ?_⟩
  simpa only [neg_mul, ← sub_eq_add_neg, nernst] using And.intro e₁ (And.intro e₂ e₃)

/-- Three-quotient exclusion test for Nernst potentials. -/
theorem nernst_three_quotient_falsification {R T F Q₁ Q₂ Q₃ E₁ E₂ E₃ δ₁ δ₂ δ₃ : ℝ}
    (_hR : 0 < R) (_hT : 0 < T) (_hF : 0 < F)
    (hQ : 0 < Q₁) (h₁₂ : Q₁ < Q₂) (h₂₃ : Q₂ < Q₃)
    (_hδ₁ : 0 ≤ δ₁) (_hδ₂ : 0 ≤ δ₂) (_hδ₃ : 0 ≤ δ₃)
    (h : SlopeBandsDisjoint (log Q₁) (log Q₂) (log Q₃)
      (E₁ - δ₁) (E₁ + δ₁) (E₂ - δ₂) (E₂ + δ₂) (E₃ - δ₃) (E₃ + δ₃)) :
    ¬ ∃ E0 n : ℝ, 0 < n ∧ |E₁ - nernst E0 R T n F Q₁| ≤ δ₁ ∧
      |E₂ - nernst E0 R T n F Q₂| ≤ δ₂ ∧ |E₃ - nernst E0 R T n F Q₃| ≤ δ₃ :=
  nernst_three_quotient_falsification_of_disjoint_slopes hQ h₁₂ h₂₃ h

/-! ## Langmuir coverage and adsorbed amount -/

/-- A coverage band with lower endpoint at least one excludes any positive affinity. -/
theorem langmuir_coverage_above_one_falsification_of_lower_bound {p y δ : ℝ}
    (hp : 0 < p) (h : 1 ≤ y - δ) :
    ¬ ∃ K : ℝ, 0 < K ∧ |y - coverage K p| ≤ δ := by
  rintro ⟨K, hK, e⟩
  exact (coverage_lt_one hK hp).not_ge (h.trans (band e).1)

/-- Coverage above unity excludes Langmuir adsorption. -/
theorem langmuir_coverage_above_one_falsification {p y δ : ℝ}
    (hp : 0 < p) (_hδ : 0 ≤ δ) (h : 1 ≤ y - δ) :
    ¬ ∃ K : ℝ, 0 < K ∧ |y - coverage K p| ≤ δ :=
  langmuir_coverage_above_one_falsification_of_lower_bound hp h

private theorem coverage_bounds {K p y δ : ℝ} (hK : 0 < K) (hp : 0 < p)
    (hu : y + δ < 1) (e : |y - coverage K p| ≤ δ) :
    (y - δ) / (p * (1 - (y - δ))) ≤ K ∧ K ≤ (y + δ) / (p * (1 - (y + δ))) := by
  obtain ⟨l, r⟩ := band e
  have hl := l.trans_lt (coverage_lt_one hK hp)
  have hd : 0 < 1 + K * p := by positivity
  unfold coverage at l r
  rw [le_div_iff₀ hd] at l
  rw [div_le_iff₀ hd] at r
  rw [div_le_iff₀ (mul_pos hp (sub_pos.mpr hl)), le_div_iff₀ (mul_pos hp (sub_pos.mpr hu))]
  constructor <;> linarith

/-- The lower endpoints need not be positive to bound the affinity. -/
theorem langmuir_two_pressure_coverage_falsification_of_upper_bounds {p₁ p₂ y₁ y₂ δ₁ δ₂ : ℝ}
    (hp₁ : 0 < p₁) (hp₂ : 0 < p₂)
    (hu₁ : y₁ + δ₁ < 1) (hu₂ : y₂ + δ₂ < 1)
    (h : (y₁ + δ₁) / (p₁ * (1 - (y₁ + δ₁))) < (y₂ - δ₂) / (p₂ * (1 - (y₂ - δ₂))) ∨
         (y₂ + δ₂) / (p₂ * (1 - (y₂ + δ₂))) < (y₁ - δ₁) / (p₁ * (1 - (y₁ - δ₁)))) :
    ¬ ∃ K : ℝ, 0 < K ∧ |y₁ - coverage K p₁| ≤ δ₁ ∧ |y₂ - coverage K p₂| ≤ δ₂ := by
  rintro ⟨K, hK, e₁, e₂⟩
  exact falsification_of_disjoint_param_intervals h
    ⟨K, coverage_bounds hK hp₁ hu₁ e₁, coverage_bounds hK hp₂ hu₂ e₂⟩

/-- Incompatible two-pressure Langmuir coverages. -/
theorem langmuir_two_pressure_coverage_falsification {p₁ p₂ y₁ y₂ δ₁ δ₂ : ℝ}
    (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (_hδ₁ : 0 ≤ δ₁) (_hδ₂ : 0 ≤ δ₂)
    (_hl₁ : 0 < y₁ - δ₁) (hu₁ : y₁ + δ₁ < 1)
    (_hl₂ : 0 < y₂ - δ₂) (hu₂ : y₂ + δ₂ < 1)
    (h : (y₁ + δ₁) / (p₁ * (1 - (y₁ + δ₁))) < (y₂ - δ₂) / (p₂ * (1 - (y₂ - δ₂))) ∨
         (y₂ + δ₂) / (p₂ * (1 - (y₂ + δ₂))) < (y₁ - δ₁) / (p₁ * (1 - (y₁ - δ₁)))) :
    ¬ ∃ K : ℝ, 0 < K ∧ |y₁ - coverage K p₁| ≤ δ₁ ∧ |y₂ - coverage K p₂| ≤ δ₂ :=
  langmuir_two_pressure_coverage_falsification_of_upper_bounds hp₁ hp₂ hu₁ hu₂ h

private theorem reciprocal_band {nMax K p y δ : ℝ} (hn : 0 < nMax) (hK : 0 < K)
    (hp : 0 < p) (hl : 0 < y - δ) (e : |y - adsorbedAmount nMax K p| ≤ δ) :
    1 / (y + δ) ≤ 1 / nMax + (1 / (nMax * K)) * (1 / p) ∧
    1 / nMax + (1 / (nMax * K)) * (1 / p) ≤ 1 / (y - δ) := by
  rw [← adsorbedAmount_lineweaverBurk hn hK hp]
  obtain ⟨l, r⟩ := band e
  exact ⟨one_div_le_one_div_of_le (hl.trans_le l) r, one_div_le_one_div_of_le hl l⟩

/-- Reciprocation reverses the pressure order and exchanges the uptake endpoints. -/
theorem langmuir_three_pressure_adsorbed_falsification_of_pos_lower_bounds
    {p₁ p₂ p₃ y₁ y₂ y₃ δ₁ δ₂ δ₃ : ℝ}
    (hp : 0 < p₁) (h₁₂ : p₁ < p₂) (h₂₃ : p₂ < p₃)
    (hl₁ : 0 < y₁ - δ₁) (hl₂ : 0 < y₂ - δ₂) (hl₃ : 0 < y₃ - δ₃)
    (h : SlopeBandsDisjoint (1 / p₃) (1 / p₂) (1 / p₁)
      (1 / (y₃ + δ₃)) (1 / (y₃ - δ₃)) (1 / (y₂ + δ₂)) (1 / (y₂ - δ₂))
      (1 / (y₁ + δ₁)) (1 / (y₁ - δ₁))) :
    ¬ ∃ nMax K : ℝ, 0 < nMax ∧ 0 < K ∧ |y₁ - adsorbedAmount nMax K p₁| ≤ δ₁ ∧
      |y₂ - adsorbedAmount nMax K p₂| ≤ δ₂ ∧ |y₃ - adsorbedAmount nMax K p₃| ≤ δ₃ := by
  rintro ⟨nMax, K, hn, hK, e₁, e₂, e₃⟩
  have hp₂ := hp.trans h₁₂
  obtain ⟨l₃, r₃⟩ := reciprocal_band hn hK (hp₂.trans h₂₃) hl₃ e₃
  obtain ⟨l₂, r₂⟩ := reciprocal_band hn hK hp₂ hl₂ e₂
  exact affine_three_point_falsification (one_div_lt_one_div_of_lt hp₂ h₂₃)
    (one_div_lt_one_div_of_lt hp h₁₂) h
    ⟨1 / nMax, 1 / (nMax * K), l₃, r₃, l₂, r₂, reciprocal_band hn hK hp hl₁ e₁⟩

/-- Three-pressure exclusion test for adsorbed amounts. -/
theorem langmuir_three_pressure_adsorbed_falsification {p₁ p₂ p₃ y₁ y₂ y₃ δ₁ δ₂ δ₃ : ℝ}
    (hp : 0 < p₁) (h₁₂ : p₁ < p₂) (h₂₃ : p₂ < p₃)
    (_hδ₁ : 0 ≤ δ₁) (_hδ₂ : 0 ≤ δ₂) (_hδ₃ : 0 ≤ δ₃)
    (hl₁ : 0 < y₁ - δ₁) (hl₂ : 0 < y₂ - δ₂) (hl₃ : 0 < y₃ - δ₃)
    (h : SlopeBandsDisjoint (1 / p₃) (1 / p₂) (1 / p₁)
      (1 / (y₃ + δ₃)) (1 / (y₃ - δ₃)) (1 / (y₂ + δ₂)) (1 / (y₂ - δ₂))
      (1 / (y₁ + δ₁)) (1 / (y₁ - δ₁))) :
    ¬ ∃ nMax K : ℝ, 0 < nMax ∧ 0 < K ∧ |y₁ - adsorbedAmount nMax K p₁| ≤ δ₁ ∧
      |y₂ - adsorbedAmount nMax K p₂| ≤ δ₂ ∧ |y₃ - adsorbedAmount nMax K p₃| ≤ δ₃ :=
  langmuir_three_pressure_adsorbed_falsification_of_pos_lower_bounds hp h₁₂ h₂₃ hl₁ hl₂ hl₃ h

/-- Clearing the positive denominators in the collinearity relation for the three
reciprocal measurements gives this polynomial in pressures and adsorbed amounts. -/
noncomputable def langmuirPressureResidual (p₁ p₂ p₃ a b c : ℝ) : ℝ :=
  p₂ * (p₃ - p₁) * a * c - b * (p₁ * (p₃ - p₂) * c + p₃ * (p₂ - p₁) * a)

private theorem reciprocal_determinant {p₁ p₂ p₃ a b c : ℝ}
    (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hp₃ : 0 < p₃)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    (1 / b - 1 / c) * (1 / p₁ - 1 / p₂) - (1 / a - 1 / b) * (1 / p₂ - 1 / p₃) =
      langmuirPressureResidual p₁ p₂ p₃ a b c / (p₁ * p₂ * p₃ * a * b * c) := by
  unfold langmuirPressureResidual
  field_simp
  ring

/-- Test three positive pressures directly in the original measurement units.
The two endpoint choices give the two possible strict separations of reciprocal
secant slopes. Neither the pressures nor the observations need to be inverted. -/
theorem langmuir_three_pressure_physical_falsification {p₁ p₂ p₃ y₁ y₂ y₃ δ₁ δ₂ δ₃ : ℝ}
    (hp : 0 < p₁) (h₁₂ : p₁ < p₂) (h₂₃ : p₂ < p₃)
    (hl₁ : 0 < y₁ - δ₁) (hl₂ : 0 < y₂ - δ₂) (hl₃ : 0 < y₃ - δ₃)
    (h : langmuirPressureResidual p₁ p₂ p₃ (y₁ + δ₁) (y₂ - δ₂) (y₃ + δ₃) < 0 ∨
      0 < langmuirPressureResidual p₁ p₂ p₃ (y₁ - δ₁) (y₂ + δ₂) (y₃ - δ₃)) :
    ¬ ∃ nMax K : ℝ, 0 < nMax ∧ 0 < K ∧ |y₁ - adsorbedAmount nMax K p₁| ≤ δ₁ ∧
      |y₂ - adsorbedAmount nMax K p₂| ≤ δ₂ ∧ |y₃ - adsorbedAmount nMax K p₃| ≤ δ₃ := by
  rintro ⟨nMax, K, hn, hK, e₁, e₂, e₃⟩
  have hp₂ := hp.trans h₁₂
  have hp₃ := hp₂.trans h₂₃
  have hu₁ := hl₁.trans_le ((band e₁).1.trans (band e₁).2)
  have hu₂ := hl₂.trans_le ((band e₂).1.trans (band e₂).2)
  have hu₃ := hl₃.trans_le ((band e₃).1.trans (band e₃).2)
  have d₁₂ := sub_pos.mpr (one_div_lt_one_div_of_lt hp h₁₂)
  have d₂₃ := sub_pos.mpr (one_div_lt_one_div_of_lt hp₂ h₂₃)
  refine langmuir_three_pressure_adsorbed_falsification_of_pos_lower_bounds
    hp h₁₂ h₂₃ hl₁ hl₂ hl₃ ?_ ⟨nMax, K, hn, hK, e₁, e₂, e₃⟩
  rcases h with h | h
  · left
    rw [div_lt_div_iff₀ d₂₃ d₁₂, ← sub_neg, reciprocal_determinant hp hp₂ hp₃ hu₁ hl₂ hu₃]
    exact div_neg_of_neg_of_pos h (by positivity)
  · right
    rw [div_lt_div_iff₀ d₁₂ d₂₃, ← sub_pos, reciprocal_determinant hp hp₂ hp₃ hl₁ hu₂ hl₃]
    exact div_pos h (by positivity)

/-! ## Henry pressures -/

private theorem henry_bounds {x H y δ : ℝ} (hx : 0 < x) (e : |y - H * x| ≤ δ) :
    (y - δ) / x ≤ H ∧ H ≤ (y + δ) / x := by
  rw [div_le_iff₀ hx, le_div_iff₀ hx]
  exact band e

/-- The common Henry coefficient must lie in both intervals, regardless of its sign. -/
theorem henry_two_activity_falsification_of_disjoint_intervals {R T pRef x₁ x₂ y₁ y₂ δ₁ δ₂ : ℝ}
    (hx₁ : 0 < x₁) (hx₂ : 0 < x₂)
    (h : (y₁ + δ₁) / x₁ < (y₂ - δ₂) / x₂ ∨ (y₂ + δ₂) / x₂ < (y₁ - δ₁) / x₁) :
    ¬ ∃ gas liq : ℝ, |y₁ - henryConstant R T pRef gas liq * x₁| ≤ δ₁ ∧
      |y₂ - henryConstant R T pRef gas liq * x₂| ≤ δ₂ := by
  rintro ⟨gas, liq, e₁, e₂⟩
  exact falsification_of_disjoint_param_intervals h
    ⟨henryConstant R T pRef gas liq, henry_bounds hx₁ e₁, henry_bounds hx₂ e₂⟩

/-- Incompatible Henry constants from two activities. -/
theorem henry_two_activity_falsification {R T pRef x₁ x₂ y₁ y₂ δ₁ δ₂ : ℝ}
    (_hR : 0 < R) (_hT : 0 < T) (_hpRef : 0 < pRef)
    (hx₁ : 0 < x₁) (hx₂ : 0 < x₂) (_hδ₁ : 0 ≤ δ₁) (_hδ₂ : 0 ≤ δ₂)
    (h : (y₁ + δ₁) / x₁ < (y₂ - δ₂) / x₂ ∨ (y₂ + δ₂) / x₂ < (y₁ - δ₁) / x₁) :
    ¬ ∃ gas liq : ℝ, |y₁ - henryConstant R T pRef gas liq * x₁| ≤ δ₁ ∧
      |y₂ - henryConstant R T pRef gas liq * x₂| ≤ δ₂ :=
  henry_two_activity_falsification_of_disjoint_intervals hx₁ hx₂ h

/-- Two equilibria excluding a common Henry constant. -/
theorem henry_two_equilibrium_falsification {R T pRef x₁ x₂ y₁ y₂ δ₁ δ₂ : ℝ}
    (hR : 0 < R) (hT : 0 < T) (hpRef : 0 < pRef)
    (hx₁ : 0 < x₁) (hx₂ : 0 < x₂) (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂)
    (h : (y₁ + δ₁) / x₁ < (y₂ - δ₂) / x₂ ∨ (y₂ + δ₂) / x₂ < (y₁ - δ₁) / x₁) :
    ¬ ∃ gas liq p₁ p₂ : ℝ, 0 < p₁ ∧ 0 < p₂ ∧ Equilibrium R T pRef gas liq p₁ x₁ ∧
      Equilibrium R T pRef gas liq p₂ x₂ ∧ |y₁ - p₁| ≤ δ₁ ∧ |y₂ - p₂| ≤ δ₂ := by
  rintro ⟨gas, liq, p₁, p₂, hp₁, hp₂, he₁, he₂, e₁, e₂⟩
  rw [pressure_eq_henry_mul_activity hR hT hpRef hp₁ hx₁ he₁] at e₁
  rw [pressure_eq_henry_mul_activity hR hT hpRef hp₂ hx₂ he₂] at e₂
  exact henry_two_activity_falsification hR hT hpRef hx₁ hx₂ hδ₁ hδ₂ h ⟨gas, liq, e₁, e₂⟩

/-- At equilibrium the same interval test applies to the two observed pressures. -/
theorem henry_two_equilibrium_falsification_of_disjoint_intervals {R T pRef x₁ x₂ y₁ y₂ δ₁ δ₂ : ℝ}
    (hR : 0 < R) (hT : 0 < T) (hpRef : 0 < pRef)
    (hx₁ : 0 < x₁) (hx₂ : 0 < x₂)
    (h : (y₁ + δ₁) / x₁ < (y₂ - δ₂) / x₂ ∨ (y₂ + δ₂) / x₂ < (y₁ - δ₁) / x₁) :
    ¬ ∃ gas liq p₁ p₂ : ℝ, 0 < p₁ ∧ 0 < p₂ ∧ Equilibrium R T pRef gas liq p₁ x₁ ∧
      Equilibrium R T pRef gas liq p₂ x₂ ∧ |y₁ - p₁| ≤ δ₁ ∧ |y₂ - p₂| ≤ δ₂ := by
  rintro ⟨gas, liq, p₁, p₂, hp₁, hp₂, he₁, he₂, e₁, e₂⟩
  exact henry_two_equilibrium_falsification hR hT hpRef hx₁ hx₂
    ((abs_nonneg _).trans e₁) ((abs_nonneg _).trans e₂) h
    ⟨gas, liq, p₁, p₂, hp₁, hp₂, he₁, he₂, e₁, e₂⟩

/-! ## Incompatible subsets of an indexed series

The index type need not be finite. Any shared fit would satisfy the bounds at
each selected index with exactly the same parameter values.
-/

section

variable {ι : Type*} {i j k : ι} {y δ : ι → ℝ}

/-- Three temperature measurements exclude a shared prefactor and activation energy. -/
theorem arrhenius_not_multiPointRealizable {R : ℝ} {T : ι → ℝ}
    (hR : 0 < R) (hT : 0 < T i) (hij : T i < T j) (hjk : T j < T k)
    (hi : δ i < y i) (hj : δ j < y j) (hk : δ k < y k)
    (h : SlopeBandsDisjoint (-1 / (R * T i)) (-1 / (R * T j)) (-1 / (R * T k))
      (log (y i - δ i)) (log (y i + δ i)) (log (y j - δ j)) (log (y j + δ j))
      (log (y k - δ k)) (log (y k + δ k))) :
    ¬ MultiPointRealizable (fun θ : ℝ × ℝ => 0 < θ.1)
      (fun θ => arrhenius θ.1 θ.2 R) T y δ := by
  rintro ⟨⟨A, Ea⟩, hA, e⟩
  exact arrhenius_three_temp_linear_falsification_of_pos_lower_bounds hR hT hij hjk hi hj hk h
    ⟨A, Ea, hA, e i, e j, e k⟩

/-- Here the observations and tolerances are already on the logarithmic scale. -/
theorem arrhenius_log_not_multiPointRealizable {R : ℝ} {T : ι → ℝ}
    (hR : 0 < R) (hT : 0 < T i) (hij : T i < T j) (hjk : T j < T k)
    (h : SlopeBandsDisjoint (-1 / (R * T i)) (-1 / (R * T j)) (-1 / (R * T k))
      (y i - δ i) (y i + δ i) (y j - δ j) (y j + δ j) (y k - δ k) (y k + δ k)) :
    ¬ MultiPointRealizable (fun θ : ℝ × ℝ => 0 < θ.1)
      (fun θ t => log (arrhenius θ.1 θ.2 R t)) T y δ := by
  rintro ⟨⟨A, Ea⟩, hA, e⟩
  exact arrhenius_three_temp_log_falsification_of_log_rates hR hT hij hjk h
    ⟨A, Ea, hA, e i, e j, e k⟩

/-- With a fixed electron number, a single incompatible potential difference suffices. -/
theorem nernst_fixed_n_not_multiPointRealizable {R T n F : ℝ} {Q : ι → ℝ}
    (hi : Q i ≠ 0) (hj : Q j ≠ 0)
    (h : δ i + δ j < |(y j - y i) + R * T / (n * F) * log (Q j / Q i)|) :
    ¬ MultiPointRealizable (fun _ : ℝ => True) (fun E0 => nernst E0 R T n F) Q y δ := by
  rintro ⟨E0, _, e⟩
  exact nernst_two_quotient_falsification_of_ne_zero hi hj h ⟨E0, e i, e j⟩

/-- Allow both the standard potential and the positive electron number to vary across fits. -/
theorem nernst_not_multiPointRealizable {R T F : ℝ} {Q : ι → ℝ}
    (hi : 0 < Q i) (hij : Q i < Q j) (hjk : Q j < Q k)
    (h : SlopeBandsDisjoint (log (Q i)) (log (Q j)) (log (Q k))
      (y i - δ i) (y i + δ i) (y j - δ j) (y j + δ j) (y k - δ k) (y k + δ k)) :
    ¬ MultiPointRealizable (fun θ : ℝ × ℝ => 0 < θ.2)
      (fun θ => nernst θ.1 R T θ.2 F) Q y δ := by
  rintro ⟨⟨E0, n⟩, hn, e⟩
  exact nernst_three_quotient_falsification_of_disjoint_slopes
    (R := R) (T := T) (F := F) hi hij hjk h ⟨E0, n, hn, e i, e j, e k⟩

/-- Two incompatible coverage bands exclude a single affinity for the entire series. -/
theorem langmuir_coverage_not_multiPointRealizable {p : ι → ℝ}
    (hi : 0 < p i) (hj : 0 < p j) (ui : y i + δ i < 1) (uj : y j + δ j < 1)
    (h : (y i + δ i) / (p i * (1 - (y i + δ i))) < (y j - δ j) / (p j * (1 - (y j - δ j))) ∨
         (y j + δ j) / (p j * (1 - (y j + δ j))) < (y i - δ i) / (p i * (1 - (y i - δ i)))) :
    ¬ MultiPointRealizable (fun K => 0 < K) coverage p y δ := by
  rintro ⟨K, hK, e⟩
  exact langmuir_two_pressure_coverage_falsification_of_upper_bounds hi hj ui uj h
    ⟨K, hK, e i, e j⟩

/-- A pressure triple excludes every common positive capacity and affinity. -/
theorem langmuir_adsorbed_not_multiPointRealizable {p : ι → ℝ}
    (hp : 0 < p i) (hij : p i < p j) (hjk : p j < p k)
    (hi : 0 < y i - δ i) (hj : 0 < y j - δ j) (hk : 0 < y k - δ k)
    (h : langmuirPressureResidual (p i) (p j) (p k) (y i + δ i) (y j - δ j) (y k + δ k) < 0 ∨
      0 < langmuirPressureResidual (p i) (p j) (p k) (y i - δ i) (y j + δ j) (y k - δ k)) :
    ¬ MultiPointRealizable (fun θ : ℝ × ℝ => 0 < θ.1 ∧ 0 < θ.2)
      (fun θ => adsorbedAmount θ.1 θ.2) p y δ := by
  rintro ⟨⟨nMax, K⟩, ⟨hn, hK⟩, e⟩
  exact langmuir_three_pressure_physical_falsification hp hij hjk hi hj hk h
    ⟨nMax, K, hn, hK, e i, e j, e k⟩

/-- Incompatible Henry coefficient intervals exclude all pairs of standard potentials. -/
theorem henry_not_multiPointRealizable {R T pRef : ℝ} {x : ι → ℝ}
    (hi : 0 < x i) (hj : 0 < x j)
    (h : (y i + δ i) / x i < (y j - δ j) / x j ∨ (y j + δ j) / x j < (y i - δ i) / x i) :
    ¬ MultiPointRealizable (fun _ : ℝ × ℝ => True)
      (fun θ a => henryConstant R T pRef θ.1 θ.2 * a) x y δ := by
  rintro ⟨⟨gas, liq⟩, _, e⟩
  exact henry_two_activity_falsification_of_disjoint_intervals
    (R := R) (T := T) (pRef := pRef) hi hj h ⟨gas, liq, e i, e j⟩

end

namespace TwoPointObservationAssumptions

/-- Extend the two rate measurements by a third at a higher temperature. -/
theorem arrhenius_not_multiPointRealizable (d : TwoPointObservationAssumptions)
    {R T₃ y₃ δ₃ : ℝ} (hR : 0 < R) (h₂₃ : d.x₂ < T₃)
    (h₁ : d.δ₁ < d.y₁) (h₂ : d.δ₂ < d.y₂) (h₃ : δ₃ < y₃)
    (h : SlopeBandsDisjoint (-1 / (R * d.x₁)) (-1 / (R * d.x₂)) (-1 / (R * T₃))
      (log (d.y₁ - d.δ₁)) (log (d.y₁ + d.δ₁)) (log (d.y₂ - d.δ₂)) (log (d.y₂ + d.δ₂))
      (log (y₃ - δ₃)) (log (y₃ + δ₃))) :
    ¬ MultiPointRealizable (fun θ : ℝ × ℝ => 0 < θ.1) (fun θ => arrhenius θ.1 θ.2 R)
      ![d.x₁, d.x₂, T₃] ![d.y₁, d.y₂, y₃] ![d.δ₁, d.δ₂, δ₃] :=
  MultiPointFalsification.arrhenius_not_multiPointRealizable (i := 0) (j := 1) (k := 2)
    hR d.x₁_pos d.ordered h₂₃ h₁ h₂ h₃ h

/-- For positive measured potentials, the recorded ordering gives the Nernst sign test. -/
theorem nernst_not_multiPointRealizable (d : TwoPointObservationAssumptions)
    {R T F : ℝ} (hRT : 0 < R * T) (hF : 0 < F) (h : d.y₁ + d.δ₁ ≤ d.y₂ - d.δ₂) :
    ¬ MultiPointRealizable (fun θ : ℝ × ℝ => 0 < θ.2) (fun θ => nernst θ.1 R T θ.2 F)
      ![d.x₁, d.x₂] ![d.y₁, d.y₂] ![d.δ₁, d.δ₂] := by
  rintro ⟨⟨E0, n⟩, hn, e⟩
  exact nernst_two_quotient_sign_falsification_of_pos_mul hRT hF d.x₁_pos d.ordered h
    ⟨E0, n, hn, e 0, e 1⟩

/-- Apply the coverage criterion to the two recorded pressures and their error bands. -/
theorem coverage_not_multiPointRealizable (d : TwoPointObservationAssumptions)
    (hu₁ : d.y₁ + d.δ₁ < 1) (hu₂ : d.y₂ + d.δ₂ < 1)
    (h : (d.y₁ + d.δ₁) / (d.x₁ * (1 - (d.y₁ + d.δ₁))) <
           (d.y₂ - d.δ₂) / (d.x₂ * (1 - (d.y₂ - d.δ₂))) ∨
         (d.y₂ + d.δ₂) / (d.x₂ * (1 - (d.y₂ + d.δ₂))) <
           (d.y₁ - d.δ₁) / (d.x₁ * (1 - (d.y₁ - d.δ₁)))) :
    ¬ MultiPointRealizable (fun K => 0 < K) coverage
      ![d.x₁, d.x₂] ![d.y₁, d.y₂] ![d.δ₁, d.δ₂] :=
  langmuir_coverage_not_multiPointRealizable (i := 0) (j := 1)
    d.x₁_pos d.x₂_pos hu₁ hu₂ h

/-- Interpret the two inputs as activities and the observations as pressures. -/
theorem henry_not_multiPointRealizable (d : TwoPointObservationAssumptions) {R T pRef : ℝ}
    (h : (d.y₁ + d.δ₁) / d.x₁ < (d.y₂ - d.δ₂) / d.x₂ ∨
         (d.y₂ + d.δ₂) / d.x₂ < (d.y₁ - d.δ₁) / d.x₁) :
    ¬ MultiPointRealizable (fun _ : ℝ × ℝ => True)
      (fun θ a => henryConstant R T pRef θ.1 θ.2 * a)
      ![d.x₁, d.x₂] ![d.y₁, d.y₂] ![d.δ₁, d.δ₂] :=
  MultiPointFalsification.henry_not_multiPointRealizable (i := 0) (j := 1)
    d.x₁_pos d.x₂_pos h

end TwoPointObservationAssumptions

/-! ## Synthetic observations with shared witnesses and incompatible alternatives -/

private theorem decade_drop :
    0.05915 < gasConstant.value * 298.15 / (1 * faradayConstant.value) * log 10 ∧
    gasConstant.value * 298.15 / (1 * faradayConstant.value) * log 10 < 0.05917 := by
  have hl := add_lt_add Real.log_two_gt_d9 Real.log_five_gt_d9
  have hu := add_lt_add Real.log_two_lt_d9 Real.log_five_lt_d9
  rw [Real.log_ten_eq]
  norm_num [gasConstant_value_eq, faradayConstant_value_eq, avogadroConstant,
    boltzmannConstant, elementaryCharge]
  constructor <;> linarith

/-- Consistent Nernst example at 298 K. -/
theorem nernst_298K_benchmark_consistent :
    ∃ E0 : ℝ, |0 - nernst E0 gasConstant.value 298.15 1 faradayConstant.value 1| ≤ 1 / 1000 ∧
      |-59 / 1000 - nernst E0 gasConstant.value 298.15 1 faradayConstant.value 10| ≤ 1 / 1000 := by
  refine ⟨0, ?_, ?_⟩
  · norm_num [nernst]
  · unfold nernst
    rw [abs_le]
    constructor <;> linarith [decade_drop]

/-- Inconsistent Nernst example at 298 K. -/
theorem nernst_298K_benchmark_falsified :
    ¬ ∃ E0 : ℝ, |0 - nernst E0 gasConstant.value 298.15 1 faradayConstant.value 1| ≤ 1 / 1000 ∧
      |-45 / 1000 - nernst E0 gasConstant.value 298.15 1 faradayConstant.value 10| ≤ 1 / 1000 := by
  apply nernst_two_quotient_falsification gasConstant_pos (by norm_num) faradayConstant_pos
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [div_one]
  exact lt_of_lt_of_le (by linarith [decade_drop]) (le_abs_self _)

/-- Consistent three-temperature Arrhenius example. -/
theorem arrhenius_three_temp_benchmark_consistent :
    ∃ A Ea : ℝ, 0 < A ∧ |log 1 - log (arrhenius A Ea 1 250)| ≤ 1 / 100 ∧
      |log 2 - log (arrhenius A Ea 1 300)| ≤ 1 / 100 ∧
      |log 4 - log (arrhenius A Ea 1 375)| ≤ 1 / 100 := by
  have hA : (0 : ℝ) < 64 := by norm_num
  have h₆ : log 64 = 6 * log 2 := by
    rw [show (64 : ℝ) = 2 ^ 6 by norm_num, Real.log_pow]
    norm_num
  have h₂ : log 4 = 2 * log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  refine ⟨64, 1040, hA, ?_, ?_, ?_⟩ <;>
    rw [log_arrhenius hA, h₆, abs_le] <;>
    constructor <;> linarith [Real.log_one, h₂, Real.log_two_gt_d9, Real.log_two_lt_d9]

/-- Inconsistent three-temperature Arrhenius example. -/
theorem arrhenius_three_temp_benchmark_falsified :
    ¬ ∃ A Ea : ℝ, 0 < A ∧ |log 1 - log (arrhenius A Ea 1 250)| ≤ 1 / 100 ∧
      |log 2 - log (arrhenius A Ea 1 300)| ≤ 1 / 100 ∧
      |log 8 - log (arrhenius A Ea 1 375)| ≤ 1 / 100 := by
  apply arrhenius_three_temp_log_falsification <;> norm_num
  have h₃ : log 8 = 3 * log 2 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
    norm_num
  left
  norm_num [h₃]
  linarith [Real.log_two_gt_d9]

/-- Consistent two-pressure Langmuir example. -/
theorem langmuir_two_pressure_benchmark_consistent :
    ∃ K : ℝ, 0 < K ∧ |1 / 2 - coverage K 1| ≤ 1 / 100 ∧
      |10 / 11 - coverage K 10| ≤ 1 / 100 := by
  refine ⟨1, ?_⟩
  norm_num [coverage]

/-- Inconsistent two-pressure Langmuir example. -/
theorem langmuir_two_pressure_benchmark_falsified :
    ¬ ∃ K : ℝ, 0 < K ∧ |1 / 2 - coverage K 1| ≤ 1 / 100 ∧
      |3 / 4 - coverage K 10| ≤ 1 / 100 := by
  apply langmuir_two_pressure_coverage_falsification <;> norm_num

/-- Consistent two-activity Henry example. -/
theorem henry_two_activity_benchmark_consistent :
    ∃ gas liq : ℝ, |1 - henryConstant 1 300 100 gas liq * (1 / 100)| ≤ 1 / 100 ∧
      |10 - henryConstant 1 300 100 gas liq * (1 / 10)| ≤ 1 / 100 := by
  refine ⟨0, 0, ?_⟩
  norm_num [henryConstant, Chemlib.Thermodynamics.ChemicalPotential.partitionConstant]

/-- Inconsistent two-activity Henry example. -/
theorem henry_two_activity_benchmark_falsified :
    ¬ ∃ gas liq : ℝ, |1 - henryConstant 1 300 100 gas liq * (1 / 100)| ≤ 1 / 100 ∧
      |12 - henryConstant 1 300 100 gas liq * (1 / 10)| ≤ 1 / 100 := by
  apply henry_two_activity_falsification <;> norm_num

end FormalChem.Composition.MultiPointFalsification
