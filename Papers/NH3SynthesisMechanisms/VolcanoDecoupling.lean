import Papers.NH3SynthesisMechanisms.Common
import ChemPaperLib.Kinetics.ArrheniusLaw
import ChemPaperLib.SurfaceAndCatalysis.MarsVanKrevelen

/-!
# Single-site scaling, bifunctional transfer and limiting potentials

## ModelAssumptions

Two affine barriers have slopes a₁ and −a₂ with a₁, a₂ positive. The descriptors range
over the real line. The transfer barrier has a fixed floor and a directional cost. Its
slope is positive for the minimax results. The kinetic model uses irreversible steps in
series, positive constant Arrhenius prefactors and positive gas constant and temperature.
The symmetric bound requires a₁ = a₂ and a common prefactor for all three steps.

In the computational hydrogen electrode (CHE) model each limiting step transfers one
electron. Its affine energy is expressed as ΔG/e in volts (eV per electron).
-/

namespace Papers.NH3SynthesisMechanisms.VolcanoDecoupling

open ChemPaperLib.Kinetics.ArrheniusLaw (arrhenius arrhenius_pos log_arrhenius)
open ChemPaperLib.SurfaceAndCatalysis

noncomputable section

def singleBarrier (a₁ a₂ b₁ b₂ x : ℝ) : ℝ :=
  max (a₁ * x + b₁) (-a₂ * x + b₂)

def volcanoMinimum (a₁ a₂ b₁ b₂ : ℝ) : ℝ :=
  (a₂ * b₁ + a₁ * b₂) / (a₁ + a₂)

/-- Descriptor where the two barriers coincide. -/
def optimalDescriptor (a₁ a₂ b₁ b₂ : ℝ) : ℝ :=
  (b₂ - b₁) / (a₁ + a₂)

private theorem barriers_at_crossing {a₁ a₂ : ℝ} (b₁ b₂ : ℝ) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) :
    a₁ * optimalDescriptor a₁ a₂ b₁ b₂ + b₁ = volcanoMinimum a₁ a₂ b₁ b₂ ∧
    -a₂ * optimalDescriptor a₁ a₂ b₁ b₂ + b₂ = volcanoMinimum a₁ a₂ b₁ b₂ := by
  have hs := add_pos ha₁ ha₂
  unfold optimalDescriptor volcanoMinimum
  constructor <;> field_simp <;> ring

/-- The single-site barrier has a sharp lower bound with a unique minimizer. -/
theorem single_site_volcano_ceiling (a₁ a₂ b₁ b₂ x : ℝ) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) :
    volcanoMinimum a₁ a₂ b₁ b₂ ≤ singleBarrier a₁ a₂ b₁ b₂ x ∧
    (singleBarrier a₁ a₂ b₁ b₂ x = volcanoMinimum a₁ a₂ b₁ b₂ ↔
      x = optimalDescriptor a₁ a₂ b₁ b₂) := by
  obtain ⟨h₁, h₂⟩ := barriers_at_crossing b₁ b₂ ha₁ ha₂
  unfold singleBarrier
  constructor
  · apply (div_le_iff₀ (add_pos ha₁ ha₂)).mpr
    linarith only [mul_le_mul_of_nonneg_left (le_max_left (a₁ * x + b₁) (-a₂ * x + b₂)) ha₂.le,
      mul_le_mul_of_nonneg_left (le_max_right (a₁ * x + b₁) (-a₂ * x + b₂)) ha₁.le]
  constructor
  · intro he
    obtain ⟨hl, hr⟩ := max_le_iff.mp he.le
    apply le_antisymm
    · apply (mul_le_mul_iff_of_pos_left ha₁).mp
      linarith only [hl, h₁]
    · apply (mul_le_mul_iff_of_pos_left ha₂).mp
      linarith only [hr, h₂]
  · rintro rfl
    rw [h₁, h₂, max_self]

/-- The CHE limiting potential in volts for two one-electron reductions. -/
def limitingPotential (a₁ a₂ b₁ b₂ x : ℝ) : ℝ := -singleBarrier a₁ a₂ b₁ b₂ x

theorem electrochemical_che_overpotential_floor (a₁ a₂ b₁ b₂ Ueq : ℝ)
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (h : -(a₁ + a₂) * Ueq < a₂ * b₁ + a₁ * b₂) :
    0 < Ueq + volcanoMinimum a₁ a₂ b₁ b₂ ∧
    ∀ x, Ueq + volcanoMinimum a₁ a₂ b₁ b₂ ≤ Ueq - limitingPotential a₁ a₂ b₁ b₂ x := by
  constructor
  · have hp : -Ueq < volcanoMinimum a₁ a₂ b₁ b₂ :=
      (lt_div_iff₀ (add_pos ha₁ ha₂)).mpr (by linarith only [h])
    linarith only [hp]
  · intro x
    rw [limitingPotential, sub_neg_eq_add]
    exact add_le_add_right (single_site_volcano_ceiling a₁ a₂ b₁ b₂ x ha₁ ha₂).1 _

def transferBarrier (γ δ₀ δ₁ x₁ x₂ : ℝ) : ℝ :=
  max δ₀ (γ * (x₂ - x₁) + δ₁)

def dualBarrier (a₁ a₂ b₁ b₂ γ δ₀ δ₁ x₁ x₂ : ℝ) : ℝ :=
  max (max (a₁ * x₁ + b₁) (-a₂ * x₂ + b₂)) (transferBarrier γ δ₀ δ₁ x₁ x₂)

def dualMinimum (a₁ a₂ b₁ b₂ γ δ₀ δ₁ : ℝ) : ℝ :=
  max δ₀ ((γ * (a₂ * b₁ + a₁ * b₂) + a₁ * a₂ * δ₁) / (γ * (a₁ + a₂) + a₁ * a₂))

/-- At any feasible level both local barriers can be set exactly at that level. -/
private theorem dual_sublevel_iff {a₁ a₂ γ : ℝ} (b₁ b₂ δ₀ δ₁ : ℝ)
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hγ : 0 < γ) (t : ℝ) :
    (∃ x₁ x₂, dualBarrier a₁ a₂ b₁ b₂ γ δ₀ δ₁ x₁ x₂ ≤ t) ↔
      dualMinimum a₁ a₂ b₁ b₂ γ δ₀ δ₁ ≤ t := by
  have hd : 0 < γ * (a₁ + a₂) + a₁ * a₂ := by positivity
  simp only [dualBarrier, transferBarrier, dualMinimum, max_le_iff, div_le_iff₀ hd]
  constructor
  · rintro ⟨x₁, x₂, ⟨h₁, h₂⟩, h₀, ht⟩
    refine ⟨h₀, ?_⟩
    linarith only [mul_le_mul_of_nonneg_left h₁ (mul_pos hγ ha₂).le,
      mul_le_mul_of_nonneg_left h₂ (mul_pos hγ ha₁).le,
      mul_le_mul_of_nonneg_left ht (mul_pos ha₁ ha₂).le]
  · rintro ⟨h₀, ht⟩
    refine ⟨(t - b₁) / a₁, (b₂ - t) / a₂, ⟨?_, ?_⟩, h₀, ?_⟩
    · rw [mul_div_cancel₀ _ ha₁.ne', sub_add_cancel]
    · rw [neg_mul, mul_div_cancel₀ _ ha₂.ne']
      linarith
    · field_simp
      linarith only [ht]

/-- The dual minimum is attained. Both transfer offsets must lie below the
single-site minimum for a strict barrier improvement, and together they suffice. -/
theorem bifunctional_minimax_and_breakthrough_iff (a₁ a₂ b₁ b₂ γ δ₀ δ₁ : ℝ)
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hγ : 0 < γ) :
    IsLeast {t | ∃ x₁ x₂, dualBarrier a₁ a₂ b₁ b₂ γ δ₀ δ₁ x₁ x₂ = t}
      (dualMinimum a₁ a₂ b₁ b₂ γ δ₀ δ₁) ∧
    ((∃ x₁ x₂, dualBarrier a₁ a₂ b₁ b₂ γ δ₀ δ₁ x₁ x₂ < volcanoMinimum a₁ a₂ b₁ b₂) ↔
      δ₀ < volcanoMinimum a₁ a₂ b₁ b₂ ∧ δ₁ < volcanoMinimum a₁ a₂ b₁ b₂) := by
  have hf := dual_sublevel_iff b₁ b₂ δ₀ δ₁ ha₁ ha₂ hγ
  have lb (x₁ x₂ : ℝ) : dualMinimum a₁ a₂ b₁ b₂ γ δ₀ δ₁ ≤
      dualBarrier a₁ a₂ b₁ b₂ γ δ₀ δ₁ x₁ x₂ :=
    (hf _).mp ⟨x₁, x₂, le_rfl⟩
  obtain ⟨u, v, huv⟩ := (hf _).mpr le_rfl
  refine ⟨⟨⟨u, v, le_antisymm huv (lb _ _)⟩, ?_⟩, ?_⟩
  · rintro _ ⟨x₁, x₂, rfl⟩
    exact lb x₁ x₂
  rw [show (∃ x₁ x₂, dualBarrier a₁ a₂ b₁ b₂ γ δ₀ δ₁ x₁ x₂ < volcanoMinimum a₁ a₂ b₁ b₂) ↔
      dualMinimum a₁ a₂ b₁ b₂ γ δ₀ δ₁ < volcanoMinimum a₁ a₂ b₁ b₂ from
    ⟨fun ⟨x₁, x₂, h⟩ => (lb x₁ x₂).trans_lt h, fun h => ⟨u, v, huv.trans_lt h⟩⟩]
  have hd : 0 < γ * (a₁ + a₂) + a₁ * a₂ := by positivity
  have he : (a₁ + a₂) * volcanoMinimum a₁ a₂ b₁ b₂ = a₂ * b₁ + a₁ * b₂ :=
    mul_div_cancel₀ _ (add_pos ha₁ ha₂).ne'
  rw [dualMinimum, max_lt_iff, div_lt_iff₀ hd, ← he]
  apply and_congr_right
  intro _
  rw [← mul_lt_mul_iff_of_pos_left (mul_pos ha₁ ha₂) (b := δ₁)]
  constructor <;> intro h <;> linarith only [h]

/-! ## Series turnover frequencies -/

def singleTOF (a₁ a₂ b₁ b₂ A₁ A₂ R T x : ℝ) : ℝ :=
  MarsVanKrevelen.rate (arrhenius A₁ (a₁ * x + b₁) R T) (arrhenius A₂ (-a₂ * x + b₂) R T)

/-- The descriptor that balances the slope-weighted waiting times. -/
def tofDescriptor (a₁ a₂ b₁ b₂ A₁ A₂ R T : ℝ) : ℝ :=
  (b₂ - b₁ + R * T * (Real.log A₁ - Real.log A₂ + Real.log a₂ - Real.log a₁)) / (a₁ + a₂)

def optimal_tof (a₁ a₂ b₁ b₂ A₁ A₂ R T : ℝ) : ℝ :=
  singleTOF a₁ a₂ b₁ b₂ A₁ A₂ R T (tofDescriptor a₁ a₂ b₁ b₂ A₁ A₂ R T)

def dualWaitingTime (a₁ a₂ b₁ b₂ γ δ₀ δ₁ A₁ A₂ Atr R T x₁ x₂ : ℝ) : ℝ :=
  (arrhenius A₁ (a₁ * x₁ + b₁) R T)⁻¹ + (arrhenius A₂ (-a₂ * x₂ + b₂) R T)⁻¹ +
    (arrhenius Atr (transferBarrier γ δ₀ δ₁ x₁ x₂) R T)⁻¹

def dualTOF (a₁ a₂ b₁ b₂ γ δ₀ δ₁ A₁ A₂ Atr R T x₁ x₂ : ℝ) : ℝ :=
  (dualWaitingTime a₁ a₂ b₁ b₂ γ δ₀ δ₁ A₁ A₂ Atr R T x₁ x₂)⁻¹

/-- The tangent of an exponential waiting time bounds it globally from below. -/
private theorem wait_tangent {A R T : ℝ} (hA : 0 < A) (E E' : ℝ) :
    (arrhenius A E R T)⁻¹ * ((E' - E) / (R * T) + 1) ≤ (arrhenius A E' R T)⁻¹ := by
  refine (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _)
    (inv_pos.mpr (arrhenius_pos hA)).le).trans_eq ?_
  simp only [arrhenius, Real.exp_neg, mul_inv_rev, inv_inv]
  rw [mul_right_comm, ← Real.exp_add, ← add_div, add_sub_cancel]

private theorem single_tof_maximum {a₁ a₂ A₁ A₂ R T : ℝ} (b₁ b₂ : ℝ)
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hA₁ : 0 < A₁) (hA₂ : 0 < A₂) (hR : 0 < R) (hT : 0 < T) :
    IsGreatest (Set.range (singleTOF a₁ a₂ b₁ b₂ A₁ A₂ R T)) (optimal_tof a₁ a₂ b₁ b₂ A₁ A₂ R T) := by
  let y := tofDescriptor a₁ a₂ b₁ b₂ A₁ A₂ R T
  let k₁ (x : ℝ) := arrhenius A₁ (a₁ * x + b₁) R T
  let k₂ (x : ℝ) := arrhenius A₂ (-a₂ * x + b₂) R T
  have hk₁ (x : ℝ) : 0 < k₁ x := arrhenius_pos hA₁
  have hk₂ (x : ℝ) : 0 < k₂ x := arrhenius_pos hA₂
  have balance : a₁ * (k₁ y)⁻¹ = a₂ * (k₂ y)⁻¹ := by
    have he : Real.log (a₁ / k₁ y) = Real.log (a₂ / k₂ y) ↔ a₁ / k₁ y = a₂ / k₂ y :=
      Real.log_injOn_pos.eq_iff (div_pos ha₁ (hk₁ y)) (div_pos ha₂ (hk₂ y))
    rw [← div_eq_mul_inv, ← div_eq_mul_inv, ← he,
      Real.log_div ha₁.ne' (hk₁ y).ne', Real.log_div ha₂.ne' (hk₂ y).ne']
    unfold k₁ k₂
    rw [log_arrhenius hA₁, log_arrhenius hA₂]
    unfold y tofDescriptor
    field_simp [(add_pos ha₁ ha₂).ne']
    ring
  refine ⟨⟨y, rfl⟩, ?_⟩
  rintro _ ⟨x, rfl⟩
  have h (z : ℝ) := MarsVanKrevelen.rate_resistance_and_bounds (hk₁ z) (hk₂ z)
  change MarsVanKrevelen.rate (k₁ x) (k₂ x) ≤ MarsVanKrevelen.rate (k₁ y) (k₂ y)
  rw [← inv_le_inv₀ (h y).2.1 (h x).2.1, (h y).1, (h x).1]
  calc
    _ = (k₁ y)⁻¹ * ((a₁ * x + b₁ - (a₁ * y + b₁)) / (R * T) + 1) +
        (k₂ y)⁻¹ * ((-a₂ * x + b₂ - (-a₂ * y + b₂)) / (R * T) + 1) := by
      linear_combination -((x - y) / (R * T)) * balance
    _ ≤ _ := add_le_add (wait_tangent hA₁ _ _) (wait_tangent hA₂ _ _)

/-- For arbitrary positive slopes and prefactors, the explicit single-site optimum is
attained. The three-step cycle beats it exactly when its total waiting time is shorter. -/
theorem bifunctional_tof_general_comparison (a₁ a₂ b₁ b₂ γ δ₀ δ₁ A₁ A₂ Atr R T x₁ x₂ : ℝ)
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hA₁ : 0 < A₁) (hA₂ : 0 < A₂) (hAtr : 0 < Atr)
    (hR : 0 < R) (hT : 0 < T) :
    IsGreatest (Set.range (singleTOF a₁ a₂ b₁ b₂ A₁ A₂ R T)) (optimal_tof a₁ a₂ b₁ b₂ A₁ A₂ R T) ∧
    (optimal_tof a₁ a₂ b₁ b₂ A₁ A₂ R T < dualTOF a₁ a₂ b₁ b₂ γ δ₀ δ₁ A₁ A₂ Atr R T x₁ x₂ ↔
      dualWaitingTime a₁ a₂ b₁ b₂ γ δ₀ δ₁ A₁ A₂ Atr R T x₁ x₂ <
        (optimal_tof a₁ a₂ b₁ b₂ A₁ A₂ R T)⁻¹) := by
  refine ⟨single_tof_maximum b₁ b₂ ha₁ ha₂ hA₁ hA₂ hR hT, ?_⟩
  have hp : 0 < optimal_tof a₁ a₂ b₁ b₂ A₁ A₂ R T := by
    unfold optimal_tof singleTOF MarsVanKrevelen.rate arrhenius
    positivity
  have hd : 0 < dualTOF a₁ a₂ b₁ b₂ γ δ₀ δ₁ A₁ A₂ Atr R T x₁ x₂ := by
    unfold dualTOF dualWaitingTime arrhenius
    positivity
  rw [← inv_lt_inv₀ hd hp, dualTOF, inv_inv]

private theorem symmetric_peak {a A : ℝ} (b₁ b₂ R T : ℝ) (ha : 0 < a) (hA : 0 < A) :
    optimal_tof a a b₁ b₂ A A R T = arrhenius A (volcanoMinimum a a b₁ b₂) R T / 2 := by
  have he : tofDescriptor a a b₁ b₂ A A R T = optimalDescriptor a a b₁ b₂ := by
    simp [tofDescriptor, optimalDescriptor]
  obtain ⟨h₁, h₂⟩ := barriers_at_crossing b₁ b₂ ha ha
  have hk : 0 < arrhenius A (volcanoMinimum a a b₁ b₂) R T := arrhenius_pos hA
  rw [optimal_tof, singleTOF, he, h₁, h₂, MarsVanKrevelen.rate, div_eq_iff (add_pos hk hk).ne']
  ring

/-- The gap bounds a single waiting time by two thirds of the common peak step time. -/
private theorem wait_lt_of_gap {A R T V E : ℝ} (hA : 0 < A) (hRT : 0 < R * T)
    (hgap : R * T * Real.log (3 / 2) < V - E) :
    3 * (arrhenius A E R T)⁻¹ < 2 * (arrhenius A V R T)⁻¹ := by
  have h : Real.log (3 / 2) + E / (R * T) < V / (R * T) := by
    rw [← lt_sub_iff_add_lt, ← sub_div, lt_div_iff₀ hRT, mul_comm]
    exact hgap
  have he := Real.exp_lt_exp.mpr h
  rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 3 / 2)] at he
  simp only [arrhenius, Real.exp_neg, mul_inv_rev, inv_inv]
  rw [← mul_assoc, ← mul_assoc]
  exact mul_lt_mul_of_pos_right (by linarith only [he]) (inv_pos.mpr hA)

/-- With a common positive slope magnitude and prefactor, any minimax pair beats
the exact two-step peak if the barrier saving exceeds the three-step penalty. -/
theorem bifunctional_tof_beats_sabatier_peak_symmetric (a b₁ b₂ γ δ₀ δ₁ A R T x₁ x₂ : ℝ)
    (ha : 0 < a) (hγ : 0 < γ) (hA : 0 < A) (hR : 0 < R) (hT : 0 < T)
    (hmin : ∀ u v, dualBarrier a a b₁ b₂ γ δ₀ δ₁ x₁ x₂ ≤ dualBarrier a a b₁ b₂ γ δ₀ δ₁ u v)
    (hgap : R * T * Real.log (3 / 2) < volcanoMinimum a a b₁ b₂ - dualMinimum a a b₁ b₂ γ δ₀ δ₁) :
    IsGreatest (Set.range (singleTOF a a b₁ b₂ A A R T))
      (A * Real.exp (-(volcanoMinimum a a b₁ b₂ / (R * T))) / 2) ∧
    A * Real.exp (-(volcanoMinimum a a b₁ b₂ / (R * T))) / 2 <
      dualTOF a a b₁ b₂ γ δ₀ δ₁ A A A R T x₁ x₂ := by
  obtain ⟨hp, hcomp⟩ := bifunctional_tof_general_comparison a a b₁ b₂ γ δ₀ δ₁ A A A R T x₁ x₂
    ha ha hA hA hA hR hT
  rw [symmetric_peak b₁ b₂ R T ha hA] at hp hcomp
  refine ⟨hp, hcomp.mpr ?_⟩
  obtain ⟨u, v, huv⟩ :=
    (bifunctional_minimax_and_breakthrough_iff a a b₁ b₂ γ δ₀ δ₁ ha ha hγ).1.1
  obtain ⟨hl, ht⟩ := max_le_iff.mp ((hmin u v).trans_eq huv)
  obtain ⟨h₁, h₂⟩ := max_le_iff.mp hl
  have bound (E : ℝ) (hE : E ≤ dualMinimum a a b₁ b₂ γ δ₀ δ₁) :=
    wait_lt_of_gap hA (mul_pos hR hT) (hgap.trans_le (sub_le_sub_left hE _))
  rw [dualWaitingTime, inv_div, div_eq_mul_inv]
  linarith only [bound _ h₁, bound _ h₂, bound _ ht]

end
end Papers.NH3SynthesisMechanisms.VolcanoDecoupling
