module

public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import FormalChem.MaterialsAndSolidState.LeverRule

/-!
# Scheil solidification and solute segregation

The liquid is perfectly mixed, the solid retains the composition at which it formed,
and the interfacial partition coefficient is constant. The independent variable is the
solid mass fraction. The balance and its unique solution apply before complete
solidification. The endpoint limits describe extrapolation of the primary-solid model.

Reference: Porter, Easterling and Sherif, *Phase Transformations in Metals and Alloys*,
3rd ed. (2009), Ch. 4.

## Physical Scope
- Quantities use the units and types declared by this module.
- Positivity and regularity hypotheses mark its admissible regime.
- Equations follow the stated coordinates and constitutive conventions.
- Results cover the finite or asymptotic regime in their hypotheses.
- Behavior outside those hypotheses is not inferred by these results.
-/

@[expose] public section

namespace FormalChem.MaterialsAndSolidState.ScheilSolidification

open Set Filter MeasureTheory
open scoped Topology Interval

noncomputable section

/-- Solute concentration in the well-mixed liquid. -/
def liquid (c₀ k f : ℝ) : ℝ := c₀ * (1 - f) ^ (k - 1)

/-- Concentration of the solid forming at fraction `f`. -/
def solid (c₀ k f : ℝ) : ℝ := k * liquid c₀ k f

/-- Differential balance and partition equilibrium for arbitrary concentration profiles.
The derivative is taken with respect to solid mass fraction. -/
def SatisfiesBalance (k : ℝ) (L S : ℝ → ℝ) : Prop :=
  ∀ f ∈ Ico (0 : ℝ) 1, S f = k * L f ∧
    ∃ v, HasDerivAt L v f ∧ (1 - f) * v = L f - S f

/-- Initial liquid and solid compositions. -/
theorem initial_compositions (c₀ k : ℝ) :
    liquid c₀ k 0 = c₀ ∧ solid c₀ k 0 = k * c₀ := by
  simp [liquid, solid]

/-- Liquid enrichment rate with respect to solid fraction. -/
theorem liquid_hasDerivAt (c₀ k : ℝ) {f : ℝ} (hf : f < 1) :
    HasDerivAt (liquid c₀ k) ((1 - k) * liquid c₀ k f / (1 - f)) f := by
  have hb : 1 - f ≠ 0 := (sub_pos.mpr hf).ne'
  have h := ((hasDerivAt_id f).const_sub 1).rpow_const (p := k - 1) (Or.inl hb)
  convert h.const_mul c₀ using 1
  · rfl
  simp only [id_eq, liquid, Real.rpow_sub_one hb (k - 1)]
  ring

/-- Rate of change of the instantaneous solid composition. -/
theorem solid_hasDerivAt (c₀ k : ℝ) {f : ℝ} (hf : f < 1) :
    HasDerivAt (solid c₀ k) (k * ((1 - k) * liquid c₀ k f / (1 - f))) f :=
  (liquid_hasDerivAt c₀ k hf).const_mul k

/-- Scheil profiles satisfy solute balance. -/
theorem profiles_satisfyBalance (c₀ k : ℝ) :
    SatisfiesBalance k (liquid c₀ k) (solid c₀ k) := by
  intro f hf
  refine ⟨rfl, _, liquid_hasDerivAt c₀ k hf.2, ?_⟩
  unfold solid
  field_simp [(sub_pos.mpr hf.2).ne']

/-- Dividing any solution by the positive explicit liquid profile gives a constant.
Its initial value fixes both profiles throughout the physical interval. -/
theorem profiles_unique {c₀ k : ℝ} {L S : ℝ → ℝ} (hc : 0 < c₀)
    (hinit : L 0 = c₀) (h : SatisfiesBalance k L S) {f : ℝ} (hf : f ∈ Ico (0 : ℝ) 1) :
    L f = liquid c₀ k f ∧ S f = solid c₀ k f := by
  have pos (u : ℝ) (hu : u < 1) : 0 < liquid c₀ k u :=
    mul_pos hc (Real.rpow_pos_of_pos (sub_pos.mpr hu) _)
  have hd (u : ℝ) (hu : u ∈ uIcc 0 f) :
      HasDerivAt (fun x => L x / liquid c₀ k x) 0 u := by
    rw [uIcc_of_le hf.1] at hu
    have hu' := hu.2.trans_lt hf.2
    obtain ⟨hp, v, hv, hb⟩ := h u ⟨hu.1, hu'⟩
    rw [hp] at hb
    convert hv.div (liquid_hasDerivAt c₀ k hu') (pos u hu').ne' using 1
    apply Eq.symm
    apply div_eq_zero_iff.mpr
    left
    field_simp [(sub_pos.mpr hu').ne']
    linear_combination (liquid c₀ k u) * hb
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (intervalIntegrable_const (μ := volume) (c := (0 : ℝ)))
  simp only [intervalIntegral.integral_zero, hinit, (initial_compositions c₀ k).1,
    ne_eq, hc.ne', not_false_eq_true, div_self] at hi
  have he : L f = liquid c₀ k f := by
    apply (div_eq_one_iff_eq (pos f hf.2).ne').mp
    linarith
  exact ⟨he, (h f hf).1.trans (congrArg (k * ·) he)⟩

/-- Previously deposited solid contributes its integrated deposition concentration. -/
theorem global_conservation (c₀ k : ℝ) {f : ℝ} (hf : f ∈ Ico (0 : ℝ) 1) :
    (∫ u in 0..f, solid c₀ k u) + (1 - f) * liquid c₀ k f = c₀ := by
  have hu' {u : ℝ} (hu : u ∈ uIcc 0 f) : u < 1 := by
    rw [uIcc_of_le hf.1] at hu
    exact hu.2.trans_lt hf.2
  have hd (u : ℝ) (hu : u ∈ uIcc 0 f) :
      HasDerivAt (fun x => c₀ - (1 - x) * liquid c₀ k x) (solid c₀ k u) u := by
    have hx := ((hasDerivAt_id u).const_sub 1).mul (liquid_hasDerivAt c₀ k (hu' hu))
    convert hx.const_sub c₀ using 1
    · rfl
    simp only [id_eq, solid]
    field_simp [(sub_pos.mpr (hu' hu)).ne']
    ring
  have hc : ContinuousOn (solid c₀ k) (uIcc 0 f) :=
    fun u hu => (solid_hasDerivAt c₀ k (hu' hu)).continuousAt.continuousWithinAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable]
  simp [(initial_compositions c₀ k).1]

/-- Both derivatives are positive for a solute rejected by the solid. -/
theorem derivatives_pos {c₀ k f : ℝ} (hc : 0 < c₀) (hk : k ∈ Ioo (0 : ℝ) 1) (hf : f < 1) :
    0 < deriv (liquid c₀ k) f ∧ 0 < deriv (solid c₀ k) f := by
  rw [(liquid_hasDerivAt c₀ k hf).deriv, (solid_hasDerivAt c₀ k hf).deriv]
  have hp : 0 < (1 - k) * liquid c₀ k f / (1 - f) :=
    div_pos (mul_pos (sub_pos.mpr hk.2)
      (mul_pos hc (Real.rpow_pos_of_pos (sub_pos.mpr hf) _))) (sub_pos.mpr hf)
  exact ⟨hp, mul_pos hk.1 hp⟩

/-- Both compositions increase for partition coefficients below one. -/
theorem profiles_strictMonoOn {c₀ k : ℝ} (hc : 0 < c₀) (hk : k ∈ Ioo (0 : ℝ) 1) :
    StrictMonoOn (liquid c₀ k) (Ico 0 1) ∧ StrictMonoOn (solid c₀ k) (Ico 0 1) := by
  have hl : StrictMonoOn (liquid c₀ k) (Ico 0 1) := by
    intro a _ b hb hab
    exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow_of_neg (sub_pos.mpr hb.2)
      (sub_lt_sub_left hab 1) (sub_neg.mpr hk.2)) hc
  exact ⟨hl, fun a ha b hb hab => mul_lt_mul_of_pos_left (hl ha hb hab) hk.1⟩

/-- The first solid is solute depleted. -/
theorem initial_solid_lt_bulk {c₀ k : ℝ} (hc : 0 < c₀) (hk : k < 1) :
    solid c₀ k 0 < c₀ := by
  rw [(initial_compositions c₀ k).2]
  exact mul_lt_of_lt_one_left hc hk

private theorem remaining_tendsto :
    Tendsto (fun f : ℝ => 1 - f) (𝓝[<] 1) (𝓝[>] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have h : Tendsto (fun f : ℝ => 1 - f) (𝓝[<] 1) (𝓝 ((1 : ℝ) - 1)) :=
      tendsto_const_nhds.sub nhdsWithin_le_nhds
    simpa only [sub_self] using h
  · filter_upwards [self_mem_nhdsWithin (s := Iio (1 : ℝ)) (a := 1)] with x hx
    exact sub_pos.mpr (show x < 1 from hx)

/-- Both profiles diverge near complete solidification for subunit partition. -/
theorem profiles_tendsto_atTop {c₀ k : ℝ} (hc : 0 < c₀) (hk : k ∈ Ioo (0 : ℝ) 1) :
    Tendsto (liquid c₀ k) (𝓝[<] 1) atTop ∧ Tendsto (solid c₀ k) (𝓝[<] 1) atTop := by
  have hl : Tendsto (liquid c₀ k) (𝓝[<] 1) atTop :=
    ((tendsto_rpow_neg_nhdsGT_zero (sub_neg.mpr hk.2)).comp remaining_tendsto).const_mul_atTop hc
  exact ⟨hl, hl.const_mul_atTop hk.1⟩

/-- The solid profile decreases for partition coefficients above one. -/
theorem solid_strictAntiOn {c₀ k : ℝ} (hc : 0 < c₀) (hk : 1 < k) :
    StrictAntiOn (solid c₀ k) (Ico 0 1) := by
  intro a _ b hb hab
  exact mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left
    (Real.rpow_lt_rpow (sub_pos.mpr hb.2).le (sub_lt_sub_left hab 1) (sub_pos.mpr hk)) hc)
    (zero_lt_one.trans hk)

/-- The depleted solid composition approaches zero. -/
theorem solid_tendsto_zero {k : ℝ} (c₀ : ℝ) (hk : 1 < k) :
    Tendsto (solid c₀ k) (𝓝[<] 1) (𝓝 0) := by
  have hp := (Real.continuousAt_rpow_const 0 (k - 1) (Or.inr (sub_nonneg.mpr hk.le))).tendsto
  have hh := hp.comp (tendsto_nhdsWithin_iff.mp remaining_tendsto).1
  change Tendsto (fun f : ℝ => k * (c₀ * (1 - f) ^ (k - 1))) _ _
  simpa [Function.comp_def, Real.zero_rpow (sub_pos.mpr hk).ne'] using
    (hh.const_mul c₀).const_mul k

/-- Unit partition preserves the bulk composition. -/
theorem solid_partition_one (c₀ f : ℝ) : solid c₀ 1 f = c₀ := by
  simp [solid, liquid]

/-- Residual liquid fraction when the liquid reaches the eutectic, parameterized
by the concentration ratio `r = c₀ / cₑ`. -/
def eutecticLiquidFraction (k r : ℝ) : ℝ := r ^ (1 / (1 - k))

/-- Primary solid fraction at the same instant. -/
def eutecticSolidFraction (k r : ℝ) : ℝ := 1 - eutecticLiquidFraction k r

/-- Solid and liquid fractions at the eutectic. -/
theorem eutectic_fractions {c₀ cₑ k : ℝ} (hc : 0 < c₀) (he : c₀ < cₑ) :
    let q := (cₑ / c₀) ^ (-1 / (1 - k))
    eutecticSolidFraction k (c₀ / cₑ) = 1 - q ∧
      1 - eutecticSolidFraction k (c₀ / cₑ) = q ∧
      eutecticLiquidFraction k (c₀ / cₑ) = q ∧
      q = Real.exp (-Real.log (cₑ / c₀) / (1 - k)) := by
  have hq : 0 < cₑ / c₀ := div_pos (hc.trans he) hc
  have hr : eutecticLiquidFraction k (c₀ / cₑ) = (cₑ / c₀) ^ (-1 / (1 - k)) := by
    unfold eutecticLiquidFraction
    rw [← inv_div, Real.inv_rpow hq.le, neg_div, Real.rpow_neg hq.le]
  dsimp only
  simp only [eutecticSolidFraction, sub_sub_cancel, hr, true_and]
  rw [Real.rpow_def_of_pos hq]
  congr 1
  ring

/-- Logarithmic relation between eutectic composition and liquid fraction. -/
theorem eutectic_log_law {c₀ cₑ k : ℝ} (hc : 0 < c₀) (he : c₀ < cₑ) :
    -Real.log (1 - eutecticSolidFraction k (c₀ / cₑ)) =
      (1 / (1 - k)) * Real.log (cₑ / c₀) := by
  have h := (eutectic_fractions (k := k) hc he).2
  rw [h.1, h.2.2, Real.log_exp]
  ring

/-- Existence, uniqueness, and identification of the eutectic crossing. -/
theorem eutectic_crossing {c₀ cₑ k : ℝ} (hc : 0 < c₀) (he : c₀ < cₑ)
    (hk : k ∈ Ioo (0 : ℝ) 1) :
    let f := eutecticSolidFraction k (c₀ / cₑ)
    f ∈ Ioo (0 : ℝ) 1 ∧ liquid c₀ k f = cₑ ∧
      ∀ u ∈ Ico (0 : ℝ) 1, liquid c₀ k u = cₑ → u = f := by
  have hq : 1 < cₑ / c₀ := (one_lt_div hc).mpr he
  have hp : 0 < 1 - k := sub_pos.mpr hk.2
  have hfrac := eutectic_fractions (k := k) hc he
  have hf : eutecticSolidFraction k (c₀ / cₑ) ∈ Ioo (0 : ℝ) 1 := by
    rw [hfrac.1]
    exact ⟨sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg hq (div_neg_of_neg_of_pos
      (by norm_num) hp)),
      sub_lt_self _ (Real.rpow_pos_of_pos (zero_lt_one.trans hq) _)⟩
  have hv : liquid c₀ k (eutecticSolidFraction k (c₀ / cₑ)) = cₑ := by
    rw [liquid, hfrac.2.1, ← Real.rpow_mul (zero_lt_one.trans hq).le]
    have hexp : -1 / (1 - k) * (k - 1) = 1 := by
      field_simp [hp.ne']
      ring
    rw [hexp, Real.rpow_one]
    field_simp
  exact ⟨hf, hv, fun u hu hval =>
    (profiles_strictMonoOn hc hk).1.injOn hu ⟨hf.1.le, hf.2⟩ (hval.trans hv.symm)⟩

/-- The liquid reaches the eutectic at a unique interior fraction. -/
theorem existsUnique_eutectic {c₀ cₑ k : ℝ} (hc : 0 < c₀) (he : c₀ < cₑ)
    (hk : k ∈ Ioo (0 : ℝ) 1) :
    ∃! f ∈ Ioo (0 : ℝ) 1, liquid c₀ k f = cₑ := by
  obtain ⟨hf, hv, hu⟩ := eutectic_crossing hc he hk
  exact ⟨_, ⟨hf, hv⟩, fun u h => hu u ⟨h.1.1.le, h.1.2⟩ h.2⟩

/-- Increasing partition reduces the eutectic liquid fraction. -/
theorem eutecticLiquid_strictAntiOn_partition {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    StrictAntiOn (fun k => eutecticLiquidFraction k r) (Ioo 0 1) := by
  intro a _ b hb hab
  exact Real.rpow_lt_rpow_of_exponent_gt hr.1 hr.2
    (one_div_lt_one_div_of_lt (sub_pos.mpr hb.2) (sub_lt_sub_left hab 1))

/-- Increasing partition raises the eutectic solid fraction. -/
theorem eutecticSolid_strictMonoOn_partition {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    StrictMonoOn (fun k => eutecticSolidFraction k r) (Ioo 0 1) := by
  intro a ha b hb hab
  exact sub_lt_sub_left (eutecticLiquid_strictAntiOn_partition hr ha hb hab) 1

/-- A higher bulk-to-eutectic ratio raises the liquid fraction. -/
theorem eutecticLiquid_strictMonoOn_ratio {k : ℝ} (hk : k < 1) :
    StrictMonoOn (eutecticLiquidFraction k) (Ioo 0 1) := by
  intro a ha b _ hab
  exact Real.rpow_lt_rpow ha.1.le hab (one_div_pos.mpr (sub_pos.mpr hk))

/-- Equilibrium leaves no eutectic liquid below the terminal solid solubility
`k * cₑ` and follows the lever rule above it. Scheil retains more liquid in
both regimes. In normalized composition, the lever-rule line is the tangent
to the strictly convex Scheil power law at the eutectic composition. -/
theorem eutecticLiquid_gt_equilibrium {c₀ cₑ k : ℝ} (hc : 0 < c₀) (he : c₀ < cₑ)
    (hk : k ∈ Ioo (0 : ℝ) 1) :
    max 0 (LeverRule.eutecticMicroconstituentFraction c₀ (k * cₑ) cₑ) <
      eutecticLiquidFraction k (c₀ / cₑ) := by
  have hce := hc.trans he
  have hr := div_pos hc hce
  have hr1 := (div_lt_one hce).mpr he
  have hp := sub_pos.mpr hk.2
  have hsep := mul_lt_of_lt_one_left hce hk.2
  have hslope := LeverRule.eutecticMicroconstituent_slope (k * cₑ) (c₀ - k * cₑ) _ _ hsep
  rw [add_sub_cancel, LeverRule.eutecticMicroconstituent_endpoint_solubility, sub_zero] at hslope
  refine max_lt (Real.rpow_pos_of_pos hr _) ?_
  calc
    LeverRule.eutecticMicroconstituentFraction c₀ (k * cₑ) cₑ
        = (c₀ - k * cₑ) / (cₑ - k * cₑ) := hslope
    _ = 1 + (1 / (1 - k)) * (c₀ / cₑ - 1) := by
      field_simp [hce.ne', hp.ne', (sub_pos.mpr hsep).ne']
      ring
    _ < (1 + (c₀ / cₑ - 1)) ^ (1 / (1 - k)) :=
      one_add_mul_self_lt_rpow_one_add (by linarith) (sub_ne_zero.mpr hr1.ne)
        ((one_lt_div hp).mpr (by linarith [hk.1]))
    _ = eutecticLiquidFraction k (c₀ / cₑ) := by rw [add_sub_cancel]; rfl

end

end FormalChem.MaterialsAndSolidState.ScheilSolidification
