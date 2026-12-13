/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
import ChemPaperLib.SurfaceAndCatalysis.LangmuirIsotherm
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Temkin adsorption on a uniform interval of site strengths

At fixed temperature, let `s ∈ [0,1]` rank sites uniformly from strongest to weakest.
Their adsorption heat in units of RT decreases by `a * s` from its upper endpoint.
The corresponding equilibrium constant is `K * exp (-a * s)`, where `K = Kmax`.
Integrating the individual Langmuir occupancies over this rank gives the total coverage.
Rank is a site-population coordinate; fractional occupation at finite pressure is smooth.

For CAT-SURF-006, the logarithmic Temkin law approximates this integral when
`1 / (Kmax * p)` and `Kmin * p` are both small. Exact equality requires
`(Kmax * p) * (Kmin * p) = 1`. For instance, Kmax = 1, a = log 8 and p = 2
are inside the admissible interval but give different coverages. The admissible
interval specifies where the logarithmic approximation takes values between zero
and one. As a function of log pressure it is affine and hence weakly concave.

## ModelAssumptions

- **Premise structure**: `ModelAssumptions` (6 local fields — `K`, `a`, `p`, `K_pos`, `a_pos`,
  `p_pos`; no parent).
- **Physical idealizations**: Site strengths are uniformly ranked and each site obeys a local
  Langmuir isotherm.
- **Validity regime**: For positive spread and pressure the intermediate approximation has
  small error when both `1 / (K * p)` and `K * p * exp (-a)` are small.
- **Failure modes**: At zero spread every site has the same strength and the divided log
  expression requires a limit.
- **Regime-independent results**: The endpoint log difference equals the log of the endpoint ratio
  for positive arguments.
-/

namespace ChemPaperLib.SurfaceAndCatalysis.TemkinIsotherm

noncomputable section

open Filter Topology Real
open ChemPaperLib.SurfaceAndCatalysis.LangmuirIsotherm (coverage)

/-- Weakest-site equilibrium constant for dimensionless heat width `a`. -/
def minAffinity (K a : ℝ) : ℝ := K * exp (-a)

/-- Mean of the local Langmuir occupancies over the normalized heat rank. -/
def meanCoverage (K a p : ℝ) : ℝ := ∫ s in (0 : ℝ)..1, coverage (K * exp (-a * s)) p

/-- Middle-pressure logarithmic approximation. -/
def temkinCoverage (K a p : ℝ) : ℝ := log (K * p) / a

/-- Positive strongest-site equilibrium constant, reduced energy range and pressure. -/
structure ModelAssumptions where
  /-- Equilibrium constant at the strongest site. -/
  K : ℝ
  /-- Spread of adsorption energies in thermal units. -/
  a : ℝ
  /-- Gas pressure. -/
  p : ℝ
  K_pos : 0 < K
  a_pos : 0 < a
  p_pos : 0 < p

theorem modelAssumptions_nonempty : Nonempty ModelAssumptions :=
  ⟨⟨1, 1, 1, one_pos, one_pos, one_pos⟩⟩

private lemma min_pos {K a : ℝ} (hK : 0 < K) : 0 < minAffinity K a :=
  mul_pos hK (exp_pos _)

private lemma cont_site {K a p : ℝ} (hK : 0 < K) (hp : 0 ≤ p) :
    Continuous (fun s : ℝ => coverage (K * exp (-a * s)) p) := by
  have hn : Continuous (fun s : ℝ => K * exp (-a * s) * p) := by fun_prop
  exact hn.div (continuous_const.add hn) (fun s =>
    show 1 + K * exp (-a * s) * p ≠ 0 by positivity)

/-- Evaluation of the uniform-site integral by the fundamental theorem of calculus. -/
theorem meanCoverage_eq_logRatio {K a p : ℝ} (hK : 0 < K) (ha : 0 < a) (hp : 0 ≤ p) :
    meanCoverage K a p = log ((1 + K * p) / (1 + minAffinity K a * p)) / a := by
  let F := fun s : ℝ => -log (1 + K * exp (-a * s) * p) / a
  have hd (s : ℝ) : HasDerivAt F (coverage (K * exp (-a * s)) p) s := by
    have he := ((hasDerivAt_id s).const_mul (-a)).exp
    have hl := ((((he.const_mul K).mul_const p).const_add 1).log
      (show 1 + K * exp (-a * s) * p ≠ 0 by positivity)).neg.div_const a
    convert hl using 1 <;> dsimp [F, coverage, id]
    field_simp
  unfold meanCoverage
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
    ((cont_site hK hp).intervalIntegrable ..)]
  rw [log_div (by positivity) (show 1 + minAffinity K a * p ≠ 0 by
    have := min_pos (a := a) hK
    positivity)]
  simp [F, minAffinity]
  ring

/-- The two homogeneous endpoint populations bracket the integral. Includes zero width. -/
theorem meanCoverage_langmuir_bounds {K a p : ℝ} (hK : 0 < K) (ha : 0 ≤ a) (hp : 0 < p) :
    coverage (minAffinity K a) p ≤ meanCoverage K a p ∧
      meanCoverage K a p ≤ coverage K p := by
  have mono {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) : coverage x p ≤ coverage y p := by
    have hy := hx.trans_le hxy
    unfold coverage
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    nlinarith [mul_le_mul_of_nonneg_right hxy hp.le]
  have hi := (cont_site (a := a) hK hp.le).intervalIntegrable (μ := MeasureTheory.volume) 0 1
  constructor
  · have h := intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_const hi
        (fun s hs => mono (min_pos hK) (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
          (show -a ≤ -a * s by nlinarith [mul_le_mul_of_nonneg_left hs.2 ha])) hK.le))
    simpa [meanCoverage] using h
  · have h := intervalIntegral.integral_mono_on zero_le_one hi intervalIntegrable_const
        (fun s hs => mono (mul_pos hK (exp_pos _)) (mul_le_of_le_one_right hK.le
          (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha) hs.1))))
    simpa [meanCoverage] using h

private lemma logRatio_error {x y : ℝ} (hy : 0 ≤ y) (hyx : y ≤ x) :
    0 ≤ (x - y) - log ((1 + x) / (1 + y)) ∧
      (x - y) - log ((1 + x) / (1 + y)) ≤ (x - y) * x := by
  have hx := hy.trans hyx
  have hd : 0 < (1 + x) / (1 + y) := by positivity
  have hu := log_le_sub_one_of_pos hd
  have hl := one_sub_inv_le_log_of_pos hd
  rw [inv_div] at hl
  constructor
  · have : (1 + x) / (1 + y) ≤ 1 + (x - y) := by
      apply (div_le_iff₀ (by positivity)).2
      nlinarith [mul_nonneg (sub_nonneg.mpr hyx) hy]
    linarith
  · have : (1 + y) / (1 + x) ≤ 1 - (x - y) + (x - y) * x := by
      apply (div_le_iff₀ (by positivity)).2
      nlinarith [mul_nonneg (sub_nonneg.mpr hyx) (sq_nonneg x)]
    linarith

private lemma endpoints {K a p : ℝ} (hK : 0 < K) (ha : 0 < a) (hp : 0 < p) :
    0 < minAffinity K a * p ∧ minAffinity K a * p ≤ K * p :=
  ⟨mul_pos (min_pos hK) hp, mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hK.le
    (exp_le_one_iff.mpr (neg_nonpos.mpr ha.le))) hp.le⟩

/-- Henry's linear term exceeds the integral by at most a quadratic in pressure. -/
theorem lowPressure_error {K a p : ℝ} (hK : 0 < K) (ha : 0 < a) (hp : 0 < p) :
    let d := (K * p - minAffinity K a * p) / a
    0 ≤ d - meanCoverage K a p ∧ d - meanCoverage K a p ≤ d * (K * p) := by
  dsimp only
  rw [meanCoverage_eq_logRatio hK ha hp.le, ← sub_div]
  have h := endpoints hK ha hp
  have e := logRatio_error h.1.le h.2
  exact ⟨div_nonneg e.1 ha.le, by simpa only [div_mul_eq_mul_div] using
    (div_le_div_of_nonneg_right e.2 ha.le)⟩

private lemma vacancy_formula {K a p : ℝ} (hK : 0 < K) (ha : 0 < a) (hp : 0 < p) :
    1 - meanCoverage K a p =
      log ((1 + (minAffinity K a * p)⁻¹) / (1 + (K * p)⁻¹)) / a := by
  have hb := (endpoints hK ha hp).1
  have _hx : 0 < K * p := mul_pos hK hp
  have ratio : ((1 + (minAffinity K a * p)⁻¹) / (1 + (K * p)⁻¹)) *
      ((1 + K * p) / (1 + minAffinity K a * p)) = exp a := by
    unfold minAffinity
    rw [exp_neg]
    field_simp
    ring
  rw [meanCoverage_eq_logRatio hK ha hp.le, eq_div_iff ha.ne']
  have h := congrArg log ratio
  rw [log_mul (by positivity) (by positivity), log_exp] at h
  rw [sub_mul, one_mul, div_mul_cancel₀ _ ha.ne']
  linarith

/-- The leading inverse-pressure vacancy exceeds the true vacancy by O(p⁻²). -/
theorem highPressure_error {K a p : ℝ} (hK : 0 < K) (ha : 0 < a) (hp : 0 < p) :
    let d := ((minAffinity K a * p)⁻¹ - (K * p)⁻¹) / a
    0 ≤ d - (1 - meanCoverage K a p) ∧
      d - (1 - meanCoverage K a p) ≤ d * (minAffinity K a * p)⁻¹ := by
  dsimp only
  rw [vacancy_formula hK ha hp, ← sub_div]
  have h := endpoints hK ha hp
  have e := logRatio_error (inv_nonneg.mpr (mul_nonneg hK.le hp.le))
    (inv_anti₀ h.1 h.2)
  exact ⟨div_nonneg e.1 ha.le, by simpa only [div_mul_eq_mul_div] using
    (div_le_div_of_nonneg_right e.2 ha.le)⟩

theorem meanCoverage_tendsto_zero {K a : ℝ} (hK : 0 < K) (ha : 0 ≤ a) :
    Tendsto (meanCoverage K a) (𝓝[>] 0) (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (LangmuirIsotherm.coverage_tendsto_zero (min_pos hK))
        (LangmuirIsotherm.coverage_tendsto_zero hK)
  · filter_upwards [self_mem_nhdsWithin] with p hp using (meanCoverage_langmuir_bounds hK ha hp).1
  · filter_upwards [self_mem_nhdsWithin] with p hp using (meanCoverage_langmuir_bounds hK ha hp).2

theorem meanCoverage_tendsto_one {K a : ℝ} (hK : 0 < K) (ha : 0 ≤ a) :
    Tendsto (meanCoverage K a) atTop (𝓝 1) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (LangmuirIsotherm.coverage_tendsto_one (min_pos hK)) (LangmuirIsotherm.coverage_tendsto_one hK)
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with p hp using
        (meanCoverage_langmuir_bounds hK ha hp).1
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with p hp using
        (meanCoverage_langmuir_bounds hK ha hp).2

/-- Shrinking the heat width at fixed strongest-site affinity recovers homogeneous Langmuir. -/
theorem homogeneous_limit {K p : ℝ} (hK : 0 < K) (hp : 0 < p) :
    meanCoverage K 0 p = coverage K p ∧
      Tendsto (fun a => meanCoverage K a p) (𝓝[>] 0) (𝓝 (coverage K p)) := by
  constructor
  · simp [meanCoverage]
  · have hc : ContinuousAt (fun a => coverage (minAffinity K a) p) 0 := by
      have hn : ContinuousAt (fun a : ℝ => K * exp (-a) * p) 0 := by fun_prop
      exact hn.div (continuousAt_const.add hn) (show 1 + K * exp (-0) * p ≠ 0 by positivity)
    have hl : Tendsto (fun a => coverage (minAffinity K a) p) (𝓝[>] 0) (𝓝 (coverage K p)) := by
      simpa [minAffinity] using hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds
    · filter_upwards [self_mem_nhdsWithin] with a (ha : 0 < a) using
          (meanCoverage_langmuir_bounds hK ha.le hp).1
    · filter_upwards [self_mem_nhdsWithin] with a (ha : 0 < a) using
          (meanCoverage_langmuir_bounds hK ha.le hp).2

/-- Signed correction from incomplete saturation at the strong end and finite occupancy
at the weak end. -/
theorem intermediate_error_identity {K a p : ℝ} (hK : 0 < K) (ha : 0 < a) (hp : 0 < p) :
    meanCoverage K a p - temkinCoverage K a p =
      (log (1 + (K * p)⁻¹) - log (1 + minAffinity K a * p)) / a := by
  have hb := (endpoints hK ha hp).1
  have hx := mul_pos hK hp
  have split : 1 + K * p = (K * p) * (1 + (K * p)⁻¹) := by
    rw [mul_add, mul_one, mul_inv_cancel₀ hx.ne', add_comm]
  rw [meanCoverage_eq_logRatio hK ha hp.le, log_div (by positivity) (by positivity),
    split, log_mul hx.ne' (by positivity), temkinCoverage]
  ring

/-- A uniform accuracy estimate throughout any chosen intermediate window. -/
theorem intermediate_error_bound {K a p : ℝ} (hK : 0 < K) (ha : 0 < a) (hp : 0 < p) :
    |meanCoverage K a p - temkinCoverage K a p| ≤
      max (K * p)⁻¹ (minAffinity K a * p) / a := by
  have hb := (endpoints hK ha hp).1
  have hx : 0 < (K * p)⁻¹ := by positivity
  have one_add_log {x : ℝ} (h : 0 < x) : 0 ≤ log (1 + x) ∧ log (1 + x) ≤ x :=
    ⟨log_nonneg (by linarith), by linarith [log_le_sub_one_of_pos (show 0 < 1 + x by positivity)]⟩
  rw [intermediate_error_identity hK ha hp, abs_div, abs_of_pos ha]
  apply div_le_div_of_nonneg_right _ ha.le
  rw [abs_le]
  constructor
  · linarith [(one_add_log hb).2, (one_add_log hx).1, le_max_right (K * p)⁻¹ (minAffinity K a * p)]
  · linarith [(one_add_log hx).2, (one_add_log hb).1, le_max_left (K * p)⁻¹ (minAffinity K a * p)]

/-- Exact agreement occurs only at the geometric middle of the two endpoint pressures. -/
theorem temkin_exact_iff {K a p : ℝ} (hK : 0 < K) (ha : 0 < a) (hp : 0 < p) :
    meanCoverage K a p = temkinCoverage K a p ↔ (K * p) * (minAffinity K a * p) = 1 := by
  have hb := (endpoints hK ha hp).1
  have hx := mul_pos hK hp
  rw [← sub_eq_zero, intermediate_error_identity hK ha hp, div_eq_zero_iff,
    or_iff_left ha.ne', sub_eq_zero]
  constructor
  · intro h
    have e : 1 + (K * p)⁻¹ = 1 + minAffinity K a * p :=
        log_injOn_pos (show 0 < 1 + (K * p)⁻¹ by positivity)
      (show 0 < 1 + minAffinity K a * p by positivity) h
    have i : (K * p)⁻¹ = minAffinity K a * p := by linarith
    rw [← i, mul_inv_cancel₀ hx.ne']
  · intro h
    have i : (K * p)⁻¹ = minAffinity K a * p := by
      apply mul_left_cancel₀ hx.ne'
      rw [mul_inv_cancel₀ hx.ne', h]
    rw [i]

/-- Admissible pressures for the open-unit-range logarithmic law at positive pressure. -/
theorem temkin_admissible_iff {K a p : ℝ} (hK : 0 < K) (ha : 0 < a) (hp : 0 < p) :
    temkinCoverage K a p ∈ Set.Ioo 0 1 ↔ p ∈ Set.Ioo (1 / K) (exp a / K) := by
  change 0 < log (K * p) / a ∧ log (K * p) / a < 1 ↔ _
  rw [div_pos_iff_of_pos_right ha, div_lt_one ha, log_pos_iff (mul_pos hK hp).le,
    log_lt_iff_lt_exp (mul_pos hK hp)]
  simp only [Set.mem_Ioo, div_lt_iff₀ hK, lt_div_iff₀ hK, mul_comm K p]

/-- Interior counterexample to the unconditional exact logarithmic law in CAT-SURF-006. -/
theorem temkin_interior_counterexample :
    (2 : ℝ) ∈ Set.Ioo (1 / 1) (exp (log 8) / 1) ∧
      meanCoverage 1 (log 8) 2 ≠ temkinCoverage 1 (log 8) 2 := by
  rw [exp_log (by norm_num : (0 : ℝ) < 8)]
  constructor
  · norm_num [Set.mem_Ioo]
  · rw [ne_eq, temkin_exact_iff one_pos (log_pos (by norm_num)) (by norm_num)]
    norm_num [minAffinity, exp_neg, exp_log]

theorem temkin_logPressure_affine {K : ℝ} (hK : 0 < K) (a x : ℝ) :
    temkinCoverage K a (exp x) = (log K + x) / a := by
  rw [temkinCoverage, log_mul hK.ne' (exp_pos x).ne', log_exp]

/-- Positive slope and weak concavity hold on all log pressures, including the valid interval. -/
theorem temkin_logPressure_shape {K a : ℝ} (hK : 0 < K) (ha : 0 < a) :
    StrictMono (fun x => temkinCoverage K a (exp x)) ∧
      ConcaveOn ℝ Set.univ (fun x => temkinCoverage K a (exp x)) := by
  simp_rw [temkin_logPressure_affine hK]
  constructor
  · intro x y h
    exact div_lt_div_of_pos_right (by linarith : log K + x < log K + y) ha
  · refine ⟨convex_univ, ?_⟩
    intro x _ y _ u v _ _ huv
    simp only [smul_eq_mul]
    apply le_of_eq
    linear_combination (log K / a) * huv

theorem modelAssumptions_bridge (M : ModelAssumptions) :
    meanCoverage M.K M.a M.p ∈ Set.Ioo 0 1 ∧
      meanCoverage M.K M.a M.p =
        log ((1 + M.K * M.p) / (1 + minAffinity M.K M.a * M.p)) / M.a ∧
      |meanCoverage M.K M.a M.p - temkinCoverage M.K M.a M.p| ≤
        max (M.K * M.p)⁻¹ (minAffinity M.K M.a * M.p) / M.a := by
  have b := meanCoverage_langmuir_bounds M.K_pos M.a_pos.le M.p_pos
  exact ⟨⟨(LangmuirIsotherm.coverage_pos (min_pos M.K_pos) M.p_pos).trans_le b.1,
    b.2.trans_lt (LangmuirIsotherm.coverage_lt_one M.K_pos M.p_pos)⟩,
    meanCoverage_eq_logRatio M.K_pos M.a_pos M.p_pos.le,
    intermediate_error_bound M.K_pos M.a_pos M.p_pos⟩

end
end ChemPaperLib.SurfaceAndCatalysis.TemkinIsotherm
