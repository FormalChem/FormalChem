import Chemlib.Foundations.Units
import Chemlib.Kinetics.ArrheniusLaw
import Chemlib.Electrochemistry.NernstEquation
import Chemlib.SurfaceAndCatalysis.LangmuirIsotherm
import Chemlib.ChemicalEngineering.HenryLaw
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-!
# Falsifying shared parameters with bounded observations

## ModelAssumptions

- **Dimensions and positivity**. Temperatures in K, pressures in a common unit and
  dimensionless quotients and activities are positive. Potential errors are in V.
  Rates use one reference unit before taking logs. Log errors are dimensionless.
- **Model choices**. Each series shares one Arrhenius pair, Nernst standard potential
  and electron number, single-site Langmuir parameters or Henry standard potentials.
  Arrhenius activation energies may have either sign.
- **Validity window**. Error bounds are deterministic and inclusive. Logarithmic and
  reciprocal transforms of absolute error bands require positive lower endpoints.
  Coverage inversion also requires an upper endpoint strictly below one.
- **Failure modes**. Strict separation rules out every shared fit under these assumptions.
  Touching intervals alone give no contradiction. Changing parameters between observations
  or exceeding the stated errors can invalidate the inference.
- **Prerequisite structure**. `TwoPointObservationAssumptions` packages two positive
  observations with ordered positive inputs. The individual theorems state their own
  domains explicitly, allowing signed potentials and arbitrary real affine coefficients.
-/

namespace FormalChem.Composition.MultiPointFalsification

open Chemlib.Foundations.Units
open Chemlib.Kinetics.ArrheniusLaw (arrhenius log_arrhenius)
open Chemlib.Electrochemistry.NernstEquation (nernst nernst_strictAntiOn)
open Chemlib.SurfaceAndCatalysis.LangmuirIsotherm
  (coverage coverage_lt_one adsorbedAmount adsorbedAmount_lineweaverBurk)
open Chemlib.ChemicalEngineering.HenryLaw
  (Equilibrium henryConstant pressure_eq_henry_mul_activity)
open Real (log)

structure TwoPointObservationAssumptions where
  x₁ : ℝ
  x₂ : ℝ
  y₁ : ℝ
  y₂ : ℝ
  δ₁ : ℝ
  δ₂ : ℝ
  x₁_pos : 0 < x₁
  x₂_pos : 0 < x₂
  ordered : x₁ < x₂
  y₁_pos : 0 < y₁
  y₂_pos : 0 < y₂
  δ₁_nonneg : 0 ≤ δ₁
  δ₂_nonneg : 0 ≤ δ₂

theorem twoPointObservationAssumptions_nonempty : Nonempty TwoPointObservationAssumptions := by
  refine ⟨⟨1, 10, 1 / 2, 10 / 11, 1 / 100, 1 / 100, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;> norm_num

/-- One admissible parameter must satisfy all observation bands simultaneously. -/
def MultiPointRealizable {ι Θ X : Type*} (P : Θ → Prop) (f : Θ → X → ℝ)
    (xs : ι → X) (ys δs : ι → ℝ) : Prop :=
  ∃ θ, P θ ∧ ∀ i, |ys i - f θ (xs i)| ≤ δs i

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

theorem affine_two_point_slope_bounds {u₁ u₂ L₁ H₁ L₂ H₂ a b : ℝ} (hu : u₁ < u₂)
    (h₁ : L₁ ≤ a + b * u₁ ∧ a + b * u₁ ≤ H₁)
    (h₂ : L₂ ≤ a + b * u₂ ∧ a + b * u₂ ≤ H₂) :
    (L₂ - H₁) / (u₂ - u₁) ≤ b ∧ b ≤ (H₂ - L₁) / (u₂ - u₁) := by
  rw [div_le_iff₀ (sub_pos.mpr hu), le_div_iff₀ (sub_pos.mpr hu)]
  constructor <;> linarith

theorem affine_three_point_falsification {u₁ u₂ u₃ L₁ H₁ L₂ H₂ L₃ H₃ : ℝ}
    (h₁₂ : u₁ < u₂) (h₂₃ : u₂ < u₃)
    (h : SlopeBandsDisjoint u₁ u₂ u₃ L₁ H₁ L₂ H₂ L₃ H₃) :
    ¬ ∃ a b : ℝ, L₁ ≤ a + b * u₁ ∧ a + b * u₁ ≤ H₁ ∧
      L₂ ≤ a + b * u₂ ∧ a + b * u₂ ≤ H₂ ∧ L₃ ≤ a + b * u₃ ∧ a + b * u₃ ≤ H₃ := by
  rintro ⟨a, b, l₁, r₁, l₂, r₂, l₃, r₃⟩
  exact falsification_of_disjoint_param_intervals h
    ⟨b, affine_two_point_slope_bounds h₁₂ ⟨l₁, r₁⟩ ⟨l₂, r₂⟩,
      affine_two_point_slope_bounds h₂₃ ⟨l₂, r₂⟩ ⟨l₃, r₃⟩⟩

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

theorem arrhenius_two_temp_Ea_bounds {A Ea R T₁ T₂ y₁ y₂ ε₁ ε₂ : ℝ}
    (hA : 0 < A) (hR : 0 < R) (hT : 0 < T₁) (ht : T₁ < T₂)
    (_hy₁ : 0 < y₁) (_hy₂ : 0 < y₂) (_hε₁ : 0 ≤ ε₁) (_hε₂ : 0 ≤ ε₂)
    (e₁ : |log y₁ - log (arrhenius A Ea R T₁)| ≤ ε₁)
    (e₂ : |log y₂ - log (arrhenius A Ea R T₂)| ≤ ε₂) :
    (log y₂ - ε₂ - (log y₁ + ε₁)) / (-1 / (R * T₂) - -1 / (R * T₁)) ≤ Ea ∧
    Ea ≤ (log y₂ + ε₂ - (log y₁ - ε₁)) / (-1 / (R * T₂) - -1 / (R * T₁)) := by
  rw [log_rate hA] at e₁ e₂
  exact affine_two_point_slope_bounds (temp_order hR hT ht) (band e₁) (band e₂)

theorem arrhenius_three_temp_log_falsification {R T₁ T₂ T₃ y₁ y₂ y₃ ε₁ ε₂ ε₃ : ℝ}
    (hR : 0 < R) (hT : 0 < T₁) (h₁₂ : T₁ < T₂) (h₂₃ : T₂ < T₃)
    (_hy₁ : 0 < y₁) (_hy₂ : 0 < y₂) (_hy₃ : 0 < y₃)
    (_hε₁ : 0 ≤ ε₁) (_hε₂ : 0 ≤ ε₂) (_hε₃ : 0 ≤ ε₃)
    (h : SlopeBandsDisjoint (-1 / (R * T₁)) (-1 / (R * T₂)) (-1 / (R * T₃))
      (log y₁ - ε₁) (log y₁ + ε₁) (log y₂ - ε₂) (log y₂ + ε₂)
      (log y₃ - ε₃) (log y₃ + ε₃)) :
    ¬ ∃ A Ea : ℝ, 0 < A ∧ |log y₁ - log (arrhenius A Ea R T₁)| ≤ ε₁ ∧
      |log y₂ - log (arrhenius A Ea R T₂)| ≤ ε₂ ∧
      |log y₃ - log (arrhenius A Ea R T₃)| ≤ ε₃ := by
  rintro ⟨A, Ea, hA, e₁, e₂, e₃⟩
  rw [log_rate hA] at e₁ e₂ e₃
  exact affine_three_point_symmetric_falsification (temp_order hR hT h₁₂)
    (temp_order hR (hT.trans h₁₂) h₂₃) h ⟨log A, Ea, e₁, e₂, e₃⟩

private theorem log_band {A Ea R T y δ : ℝ} (hA : 0 < A) (hd : δ < y)
    (e : |y - arrhenius A Ea R T| ≤ δ) :
    log (y - δ) ≤ log A + Ea * (-1 / (R * T)) ∧
    log A + Ea * (-1 / (R * T)) ≤ log (y + δ) := by
  rw [← log_rate hA]
  obtain ⟨hl, hu⟩ := band e
  exact ⟨Real.log_le_log (sub_pos.mpr hd) hl, Real.log_le_log ((sub_pos.mpr hd).trans_le hl) hu⟩

theorem arrhenius_three_temp_linear_falsification {R T₁ T₂ T₃ y₁ y₂ y₃ δ₁ δ₂ δ₃ : ℝ}
    (hR : 0 < R) (hT : 0 < T₁) (h₁₂ : T₁ < T₂) (h₂₃ : T₂ < T₃)
    (_hδ₁ : 0 ≤ δ₁) (_hδ₂ : 0 ≤ δ₂) (_hδ₃ : 0 ≤ δ₃)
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

/-! ## Nernst potentials -/

theorem nernst_two_quotient_falsification {R T F n Q₁ Q₂ E₁ E₂ δ₁ δ₂ : ℝ}
    (_hR : 0 < R) (_hT : 0 < T) (_hF : 0 < F) (_hn : 0 < n)
    (hQ : 0 < Q₁) (hq : Q₁ < Q₂) (_hδ₁ : 0 ≤ δ₁) (_hδ₂ : 0 ≤ δ₂)
    (h : δ₁ + δ₂ < |(E₂ - E₁) + R * T / (n * F) * log (Q₂ / Q₁)|) :
    ¬ ∃ E0 : ℝ, |E₁ - nernst E0 R T n F Q₁| ≤ δ₁ ∧ |E₂ - nernst E0 R T n F Q₂| ≤ δ₂ := by
  rintro ⟨E0, e₁, e₂⟩
  rw [Real.log_div (hQ.trans hq).ne' hQ.ne'] at h
  apply h.not_ge
  unfold nernst at e₁ e₂
  rw [abs_le] at e₁ e₂ ⊢
  constructor <;> linarith

theorem nernst_two_quotient_sign_falsification {R T F Q₁ Q₂ E₁ E₂ δ₁ δ₂ : ℝ}
    (hR : 0 < R) (hT : 0 < T) (hF : 0 < F) (hQ : 0 < Q₁) (hq : Q₁ < Q₂)
    (_hδ₁ : 0 ≤ δ₁) (_hδ₂ : 0 ≤ δ₂) (h : E₁ + δ₁ ≤ E₂ - δ₂) :
    ¬ ∃ E0 n : ℝ, 0 < n ∧ |E₁ - nernst E0 R T n F Q₁| ≤ δ₁ ∧
      |E₂ - nernst E0 R T n F Q₂| ≤ δ₂ := by
  rintro ⟨E0, n, hn, e₁, e₂⟩
  exact (nernst_strictAntiOn (E0 := E0) (mul_pos hR hT) (mul_pos hn hF)
    hQ (hQ.trans hq) hq).not_ge ((band e₁).2.trans (h.trans (band e₂).1))

theorem nernst_three_quotient_falsification {R T F Q₁ Q₂ Q₃ E₁ E₂ E₃ δ₁ δ₂ δ₃ : ℝ}
    (_hR : 0 < R) (_hT : 0 < T) (_hF : 0 < F)
    (hQ : 0 < Q₁) (h₁₂ : Q₁ < Q₂) (h₂₃ : Q₂ < Q₃)
    (_hδ₁ : 0 ≤ δ₁) (_hδ₂ : 0 ≤ δ₂) (_hδ₃ : 0 ≤ δ₃)
    (h : SlopeBandsDisjoint (log Q₁) (log Q₂) (log Q₃)
      (E₁ - δ₁) (E₁ + δ₁) (E₂ - δ₂) (E₂ + δ₂) (E₃ - δ₃) (E₃ + δ₃)) :
    ¬ ∃ E0 n : ℝ, 0 < n ∧ |E₁ - nernst E0 R T n F Q₁| ≤ δ₁ ∧
      |E₂ - nernst E0 R T n F Q₂| ≤ δ₂ ∧ |E₃ - nernst E0 R T n F Q₃| ≤ δ₃ := by
  rintro ⟨E0, n, _, e₁, e₂, e₃⟩
  apply affine_three_point_symmetric_falsification (Real.log_lt_log hQ h₁₂)
    (Real.log_lt_log (hQ.trans h₁₂) h₂₃) h
  refine ⟨E0, -(R * T / (n * F)), ?_⟩
  simpa only [neg_mul, ← sub_eq_add_neg, nernst] using And.intro e₁ (And.intro e₂ e₃)

/-! ## Langmuir coverage and adsorbed amount -/

theorem langmuir_coverage_above_one_falsification {p y δ : ℝ}
    (hp : 0 < p) (_hδ : 0 ≤ δ) (h : 1 ≤ y - δ) :
    ¬ ∃ K : ℝ, 0 < K ∧ |y - coverage K p| ≤ δ := by
  rintro ⟨K, hK, e⟩
  exact (coverage_lt_one hK hp).not_ge (h.trans (band e).1)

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

theorem langmuir_two_pressure_coverage_falsification {p₁ p₂ y₁ y₂ δ₁ δ₂ : ℝ}
    (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (_hδ₁ : 0 ≤ δ₁) (_hδ₂ : 0 ≤ δ₂)
    (_hl₁ : 0 < y₁ - δ₁) (hu₁ : y₁ + δ₁ < 1)
    (_hl₂ : 0 < y₂ - δ₂) (hu₂ : y₂ + δ₂ < 1)
    (h : (y₁ + δ₁) / (p₁ * (1 - (y₁ + δ₁))) < (y₂ - δ₂) / (p₂ * (1 - (y₂ - δ₂))) ∨
         (y₂ + δ₂) / (p₂ * (1 - (y₂ + δ₂))) < (y₁ - δ₁) / (p₁ * (1 - (y₁ - δ₁)))) :
    ¬ ∃ K : ℝ, 0 < K ∧ |y₁ - coverage K p₁| ≤ δ₁ ∧ |y₂ - coverage K p₂| ≤ δ₂ := by
  rintro ⟨K, hK, e₁, e₂⟩
  exact falsification_of_disjoint_param_intervals h
    ⟨K, coverage_bounds hK hp₁ hu₁ e₁, coverage_bounds hK hp₂ hu₂ e₂⟩

private theorem reciprocal_band {nMax K p y δ : ℝ} (hn : 0 < nMax) (hK : 0 < K)
    (hp : 0 < p) (hl : 0 < y - δ) (e : |y - adsorbedAmount nMax K p| ≤ δ) :
    1 / (y + δ) ≤ 1 / nMax + (1 / (nMax * K)) * (1 / p) ∧
    1 / nMax + (1 / (nMax * K)) * (1 / p) ≤ 1 / (y - δ) := by
  rw [← adsorbedAmount_lineweaverBurk hn hK hp]
  obtain ⟨l, r⟩ := band e
  exact ⟨one_div_le_one_div_of_le (hl.trans_le l) r, one_div_le_one_div_of_le hl l⟩

/-- Reciprocal pressure reverses the order, so the affine data start at pressure 3. -/
theorem langmuir_three_pressure_adsorbed_falsification {p₁ p₂ p₃ y₁ y₂ y₃ δ₁ δ₂ δ₃ : ℝ}
    (hp : 0 < p₁) (h₁₂ : p₁ < p₂) (h₂₃ : p₂ < p₃)
    (_hδ₁ : 0 ≤ δ₁) (_hδ₂ : 0 ≤ δ₂) (_hδ₃ : 0 ≤ δ₃)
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

/-! ## Henry pressures -/

private theorem henry_bounds {x H y δ : ℝ} (hx : 0 < x) (e : |y - H * x| ≤ δ) :
    (y - δ) / x ≤ H ∧ H ≤ (y + δ) / x := by
  rw [div_le_iff₀ hx, le_div_iff₀ hx]
  exact band e

theorem henry_two_activity_falsification {R T pRef x₁ x₂ y₁ y₂ δ₁ δ₂ : ℝ}
    (_hR : 0 < R) (_hT : 0 < T) (_hpRef : 0 < pRef)
    (hx₁ : 0 < x₁) (hx₂ : 0 < x₂) (_hδ₁ : 0 ≤ δ₁) (_hδ₂ : 0 ≤ δ₂)
    (h : (y₁ + δ₁) / x₁ < (y₂ - δ₂) / x₂ ∨ (y₂ + δ₂) / x₂ < (y₁ - δ₁) / x₁) :
    ¬ ∃ gas liq : ℝ, |y₁ - henryConstant R T pRef gas liq * x₁| ≤ δ₁ ∧
      |y₂ - henryConstant R T pRef gas liq * x₂| ≤ δ₂ := by
  rintro ⟨gas, liq, e₁, e₂⟩
  exact falsification_of_disjoint_param_intervals h
    ⟨henryConstant R T pRef gas liq, henry_bounds hx₁ e₁, henry_bounds hx₂ e₂⟩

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

theorem nernst_298K_benchmark_consistent :
    ∃ E0 : ℝ, |0 - nernst E0 gasConstant.value 298.15 1 faradayConstant.value 1| ≤ 1 / 1000 ∧
      |-59 / 1000 - nernst E0 gasConstant.value 298.15 1 faradayConstant.value 10| ≤ 1 / 1000 := by
  refine ⟨0, ?_, ?_⟩
  · norm_num [nernst]
  · unfold nernst
    rw [abs_le]
    constructor <;> linarith [decade_drop]

theorem nernst_298K_benchmark_falsified :
    ¬ ∃ E0 : ℝ, |0 - nernst E0 gasConstant.value 298.15 1 faradayConstant.value 1| ≤ 1 / 1000 ∧
      |-45 / 1000 - nernst E0 gasConstant.value 298.15 1 faradayConstant.value 10| ≤ 1 / 1000 := by
  apply nernst_two_quotient_falsification gasConstant_pos (by norm_num) faradayConstant_pos
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [div_one]
  exact lt_of_lt_of_le (by linarith [decade_drop]) (le_abs_self _)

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

theorem langmuir_two_pressure_benchmark_consistent :
    ∃ K : ℝ, 0 < K ∧ |1 / 2 - coverage K 1| ≤ 1 / 100 ∧
      |10 / 11 - coverage K 10| ≤ 1 / 100 := by
  refine ⟨1, ?_⟩
  norm_num [coverage]

theorem langmuir_two_pressure_benchmark_falsified :
    ¬ ∃ K : ℝ, 0 < K ∧ |1 / 2 - coverage K 1| ≤ 1 / 100 ∧
      |3 / 4 - coverage K 10| ≤ 1 / 100 := by
  apply langmuir_two_pressure_coverage_falsification <;> norm_num

theorem henry_two_activity_benchmark_consistent :
    ∃ gas liq : ℝ, |1 - henryConstant 1 300 100 gas liq * (1 / 100)| ≤ 1 / 100 ∧
      |10 - henryConstant 1 300 100 gas liq * (1 / 10)| ≤ 1 / 100 := by
  refine ⟨0, 0, ?_⟩
  norm_num [henryConstant, Chemlib.Thermodynamics.ChemicalPotential.partitionConstant]

theorem henry_two_activity_benchmark_falsified :
    ¬ ∃ gas liq : ℝ, |1 - henryConstant 1 300 100 gas liq * (1 / 100)| ≤ 1 / 100 ∧
      |12 - henryConstant 1 300 100 gas liq * (1 / 10)| ≤ 1 / 100 := by
  apply henry_two_activity_falsification <;> norm_num

end FormalChem.Composition.MultiPointFalsification
