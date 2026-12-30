module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Neutron activation analysis

A thin target with negligible burnup has constant production rate during
irradiation. One product undergoes first-order decay. Cooling starts with
the product inventory at shutdown and has no further production. Both
phase clocks start at zero; only right derivatives are required there.

## Physical Scope
- Quantities use the units and types declared by this module.
- Positivity and regularity hypotheses mark its admissible regime.
- Equations follow the stated coordinates and constitutive conventions.
- Results cover the finite or asymptotic regime in their hypotheses.
- Behavior outside those hypotheses is not inferred by these results.
-/

@[expose] public section

namespace FormalChem.NuclearAndRadiochemistry.NeutronActivationAnalysis

noncomputable section

open Filter Set
open scoped Topology

/-- Number of induced nuclei decaying per unit time. -/
def activity (lam : ℝ) (pop : ℝ → ℝ) (t : ℝ) : ℝ := lam * pop t

/-- Inventory balance on the physical time domain of a single phase. -/
def Balance (source lam : ℝ) (pop : ℝ → ℝ) : Prop :=
  ∀ t ≥ 0, HasDerivWithinAt pop (source - lam * pop t) (Ici 0) t

/-- Integral of the lifetime density up to the irradiation time. -/
def saturationFactor (lam t : ℝ) : ℝ := ∫ u in (0 : ℝ)..t, lam * Real.exp (-lam * u)

private theorem expRate_deriv (k t : ℝ) :
    HasDerivAt (fun u => Real.exp (k * u)) (Real.exp (k * t) * k) t := by
  simpa using ((hasDerivAt_id t).const_mul k).exp

private theorem decay_tendsto {lam : ℝ} (hl : 0 < lam) :
    Tendsto (fun t : ℝ => Real.exp (-lam * t)) atTop (𝓝 0) :=
  Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hl))

/-- General constant-source solution, including any pre-existing activity. -/
theorem activity_of_balance {src lam : ℝ} {pop : ℝ → ℝ} (hb : Balance src lam pop)
    {t : ℝ} (ht : 0 ≤ t) :
    activity lam pop t = src + (activity lam pop 0 - src) * Real.exp (-lam * t) := by
  let F := fun u => (activity lam pop u - src) * Real.exp (lam * u)
  have hd (u : ℝ) (hu : 0 ≤ u) : HasDerivWithinAt F 0 (Ici 0) u := by
    have h := (((hb u hu).const_mul lam).sub_const src).mul
      (expRate_deriv lam u).hasDerivWithinAt
    convert h using 1
    · rfl
    · ring
  have hc : ContinuousOn F (Icc 0 t) :=
    fun u hu => ((hd u hu.1).continuousWithinAt).mono Icc_subset_Ici_self
  have h := constant_of_has_deriv_right_zero hc
    (fun u hu => (hd u hu.1).mono (Ici_subset_Ici.mpr hu.1)) t ⟨ht, le_rfl⟩
  simp only [mul_zero, Real.exp_zero, mul_one, F] at h
  rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv]
  exact (sub_eq_iff_eq_add'.mp ((eq_div_iff (Real.exp_pos _).ne').mpr h))

/-- Buildup from an initially absent product under constant neutron flux. -/
theorem irradiation_activity {target crossSection flux lam : ℝ} {irr : ℝ → ℝ}
    (hb : Balance (target * crossSection * flux) lam irr) (hf : irr 0 = 0)
    {t : ℝ} (ht : 0 ≤ t) :
    activity lam irr t = target * crossSection * flux * (1 - Real.exp (-lam * t)) := by
  rw [activity_of_balance hb ht]
  simp [activity, hf]
  ring

/-- Closed form of the saturation factor. -/
theorem saturationFactor_eq (lam t : ℝ) :
    saturationFactor lam t = 1 - Real.exp (-lam * t) := by
  have hd (u : ℝ) : HasDerivAt (fun v => -Real.exp (-lam * v))
      (lam * Real.exp (-lam * u)) u := by
    convert (expRate_deriv (-lam) u).neg using 1
    ring
  have hc : Continuous (fun u : ℝ => lam * Real.exp (-lam * u)) := by fun_prop
  simpa [saturationFactor, sub_eq_add_neg, add_comm] using
    intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t) (fun u _ => hd u)
      (hc.intervalIntegrable 0 t)

/-- Saturation stays between zero and one. -/
theorem saturationFactor_bounds {lam t : ℝ} (hl : 0 ≤ lam) (ht : 0 ≤ t) :
    0 ≤ saturationFactor lam t ∧ saturationFactor lam t < 1 := by
  rw [saturationFactor_eq]
  exact ⟨sub_nonneg.mpr (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) ht)),
    sub_lt_self _ (Real.exp_pos _)⟩

/-- Longer irradiation increases saturation. -/
theorem saturationFactor_strictMono {lam : ℝ} (hl : 0 < lam) :
    StrictMono (saturationFactor lam) := by
  intro s t hst
  simp only [saturationFactor_eq, sub_lt_sub_iff_left, Real.exp_lt_exp]
  exact mul_lt_mul_of_neg_left hst (neg_lt_zero.mpr hl)

/-- After n half-lives, the unfilled fraction is exactly two to the power -n. -/
theorem saturationFactor_at_halfLives {lam : ℝ} (hl : 0 < lam) (n : ℕ) :
    saturationFactor lam (n * (Real.log 2 / lam)) = 1 - (1 / 2 : ℝ) ^ n := by
  rw [saturationFactor_eq, show -lam * (n * (Real.log 2 / lam)) = n * (-Real.log 2) by
    field_simp [hl.ne']]
  rw [Real.exp_natCast_mul, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2), one_div]

/-- Saturation approaches unity. -/
theorem saturationFactor_tendsto_one {lam : ℝ} (hl : 0 < lam) :
    Tendsto (saturationFactor lam) atTop (𝓝 1) := by
  change Tendsto (fun t => saturationFactor lam t) _ _
  simpa [saturationFactor_eq] using (tendsto_const_nhds (x := (1 : ℝ))).sub (decay_tendsto hl)

/-- Activity approaches the production rate. -/
theorem activity_tendsto_source {src lam : ℝ} {irr : ℝ → ℝ} (hb : Balance src lam irr)
    (hl : 0 < lam) : Tendsto (activity lam irr) atTop (𝓝 src) := by
  have h := (tendsto_const_nhds (x := src)).add
    ((decay_tendsto hl).const_mul (activity lam irr 0 - src))
  apply Tendsto.congr' _ (by simpa using h)
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  simpa only [neg_mul] using (activity_of_balance hb ht).symm

/-- Right marginal gain, including at the start of irradiation. -/
theorem marginal_gain {src lam : ℝ} {irr : ℝ → ℝ} (hb : Balance src lam irr)
    (hf : irr 0 = 0) {t : ℝ} (ht : 0 ≤ t) :
    derivWithin (activity lam irr) (Ici 0) t = lam * src * Real.exp (-lam * t) := by
  have hd := ((hb t ht).const_mul lam).derivWithin (uniqueDiffOn_Ici 0 t ht)
  change derivWithin (activity lam irr) (Ici 0) t = lam * (src - activity lam irr t) at hd
  rw [hd, activity_of_balance hb ht]
  simp [activity, hf]
  ring

/-- Marginal activity gain vanishes for long irradiation. -/
theorem marginal_gain_tendsto_zero {src lam : ℝ} {irr : ℝ → ℝ} (hb : Balance src lam irr)
    (hf : irr 0 = 0) (hl : 0 < lam) :
    Tendsto (derivWithin (activity lam irr) (Ici 0)) atTop (𝓝 0) := by
  apply Tendsto.congr' _ (by simpa using (decay_tendsto hl).const_mul (lam * src))
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  simpa only [neg_mul] using (marginal_gain hb hf ht).symm

/-- Activity decays exponentially during cooling. -/
theorem cooling_activity {lam : ℝ} {pop : ℝ → ℝ} (hb : Balance 0 lam pop)
    {d : ℝ} (hd : 0 ≤ d) :
    activity lam pop d = activity lam pop 0 * Real.exp (-lam * d) := by
  simpa using activity_of_balance hb hd

/-- Combined irradiation and cooling formula. -/
theorem delayed_activity {src lam t d : ℝ} {irr cooled : ℝ → ℝ}
    (hi : Balance src lam irr) (hf : irr 0 = 0) (hc : Balance 0 lam cooled)
    (hs : cooled 0 = irr t) (ht : 0 ≤ t) (hd : 0 ≤ d) :
    activity lam cooled d = src * saturationFactor lam t * Real.exp (-lam * d) := by
  rw [cooling_activity hc hd, show activity lam cooled 0 = activity lam irr t by
    simp [activity, hs], activity_of_balance hi ht, saturationFactor_eq]
  simp [activity, hf]
  ring

/-- Finite irradiation falls strictly short of the cooled saturation limit. -/
theorem delayed_activity_lt_cooled_saturation {src lam t d : ℝ} {irr cooled : ℝ → ℝ}
    (hi : Balance src lam irr) (hf : irr 0 = 0) (hc : Balance 0 lam cooled)
    (hs : cooled 0 = irr t) (ht : 0 ≤ t) (hd : 0 ≤ d) (hsrc : 0 < src) :
    activity lam cooled d < src * Real.exp (-lam * d) := by
  rw [delayed_activity hi hf hc hs ht hd, saturationFactor_eq]
  exact mul_lt_mul_of_pos_right (mul_lt_of_lt_one_right hsrc (sub_lt_self _ (Real.exp_pos _)))
    (Real.exp_pos _)

/-- Long-irradiation limit at a fixed counting delay. -/
theorem delayed_activity_tendsto {src lam d : ℝ} {irr : ℝ → ℝ} {cool : ℝ → ℝ → ℝ}
    (hi : Balance src lam irr) (hs : ∀ t ≥ 0, cool t 0 = irr t)
    (hc : ∀ t ≥ 0, Balance 0 lam (cool t)) (hl : 0 < lam) (hd : 0 ≤ d) :
    Tendsto (fun t => activity lam (cool t) d) atTop (𝓝 (src * Real.exp (-lam * d))) := by
  apply Tendsto.congr' _ ((activity_tendsto_source hi hl).mul_const _)
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  rw [cooling_activity (hc t ht) hd]
  simp [activity, hs t ht]

end

end FormalChem.NuclearAndRadiochemistry.NeutronActivationAnalysis
