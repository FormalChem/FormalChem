module

public import FormalChem.ChemicalEngineering.ResidenceTimeDistribution
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Axial dispersion in a finite reactor

Lengths and times are scaled by reactor length and space time. The flux inlet
and zero-gradient outlet are the closed-closed (Danckwerts) conditions.
For the tracer, the second central moment integrates the spatial kernel
`exp (-Pe * |x-s|)` over the unit square. Separations of length `t`
give the weight `2 * (1-t)`. The mean residence time in these units is one.
For first-order decay the same boundary conditions apply to steady concentration.

The stated variance, CSTR limit and conversion interpolation are those of the closed-closed
(Danckwerts) conditions. The open-open variance in space-time units is `2/Pe + 8/Pe²`.

Reference: H. S. Fogler, *Elements of Chemical Reaction Engineering*, 5th ed.,
chapter 16 (2016), and the companion web chapter 18, §18.4.

## Physical Scope
- Quantities use the units and types declared by this module.
- Positivity and regularity hypotheses mark its admissible regime.
- Equations follow the stated coordinates and constitutive conventions.
- Results cover the finite or asymptotic regime in their hypotheses.
- Behavior outside those hypotheses is not inferred by these results.
-/

@[expose] public section

namespace FormalChem.ChemicalEngineering.AxialDispersion

open Set Filter MeasureTheory ProbabilityTheory Real
open scoped Topology
open ResidenceTimeDistribution (cstrDensity residenceMeasure)

noncomputable section

/-- Closed-closed dimensionless variance, as a separation integral. -/
def closedVariance (p : ℝ) : ℝ := ∫ t in (0 : ℝ)..1, 2 * (1 - t) * exp (-p * t)

/-- Closed-boundary residence-time variance in explicit form. -/
theorem closedVariance_eq {p : ℝ} (hp : 0 < p) :
    closedVariance p = 2 / p - 2 * (1 - exp (-p)) / p ^ 2 := by
  let F (t : ℝ) := (2 * (t - 1) / p + 2 / p ^ 2) * exp (-p * t)
  have h (t : ℝ) : HasDerivAt F (2 * (1 - t) * exp (-p * t)) t := by
    apply (((((hasDerivAt_id t).sub_const 1).const_mul 2 |>.div_const p).add_const
      (2 / p ^ 2)).mul (((hasDerivAt_id t).const_mul (-p)).exp)).congr_deriv
    dsimp
    field_simp
    ring
  rw [closedVariance, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => h t)
    ((by fun_prop : Continuous fun t : ℝ => 2 * (1 - t) * exp (-p * t)).intervalIntegrable 0 1)]
  simp [F]
  ring

/-- Triangular form of the exact dispersion moment (twice the lower half-square). -/
theorem closedVariance_moment {p : ℝ} (hp : 0 < p) :
    2 * (∫ x in (0 : ℝ)..1, ∫ s in (0 : ℝ)..x, exp (p * (s - x))) = closedVariance p := by
  have inner (x : ℝ) : (∫ s in (0 : ℝ)..x, exp (p * (s - x))) =
      (1 - exp (-p * x)) / p := by
    have h (s : ℝ) : HasDerivAt (fun s => exp (p * (s - x)) / p) (exp (p * (s - x))) s := by
      apply ((((hasDerivAt_id s).sub_const x).const_mul p).exp.div_const p).congr_deriv
      dsimp
      field_simp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => h s)
      ((by fun_prop : Continuous fun s : ℝ => exp (p * (s - x))).intervalIntegrable 0 x)]
    simp
    ring
  simp_rw [inner]
  have h (x : ℝ) : HasDerivAt (fun s => s / p + exp (-p * s) / p ^ 2)
      ((1 - exp (-p * x)) / p) x := by
    apply (((hasDerivAt_id x).div_const p).add
      (((hasDerivAt_id x).const_mul (-p)).exp.div_const (p ^ 2))).congr_deriv
    dsimp
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => h s)
    ((by fun_prop : Continuous fun s : ℝ => (1 - exp (-p * s)) / p).intervalIntegrable 0 1),
    closedVariance_eq hp]
  simp
  ring

/-- Steady spatial moment equations in conservative form. The moment flux is
`j = m - m'/p`, and its derivative is the lower-moment source. For a unit
inlet pulse the positive-order inlet flux vanishes. At the outlet the zero
concentration gradient equates the flux and concentration moments. -/
structure MomentBalance (p : ℝ) (source m j : ℝ → ℝ) : Prop where
  gradient : ∀ x ∈ Icc 0 1, HasDerivWithinAt m (p * (m x - j x)) (Icc 0 1) x
  balance : ∀ x ∈ Icc 0 1, HasDerivWithinAt j (source x) (Icc 0 1) x
  inlet : j 0 = 0
  outlet : m 1 = j 1

private theorem constant_on_reactor {f : ℝ → ℝ}
    (hf : ∀ x ∈ Icc 0 1, HasDerivWithinAt f 0 (Icc 0 1) x) {x y : ℝ}
    (hx : x ∈ Icc 0 1) (hy : y ∈ Icc 0 1) : f x = f y := by
  apply (convex_Icc (0 : ℝ) 1).is_const_of_fderivWithin_eq_zero
    (fun t ht => (hf t ht).differentiableWithinAt) _ hx hy
  intro t ht
  simpa using (hf t ht).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Icc_zero_one t ht)

/-- The first two tracer moment balances determine the outlet mean and
central variance. The first flux grows linearly, an integrating factor gives
the first concentration moment, and integrating twice that moment gives the
second outlet moment. -/
theorem closedVariance_from_balances {p : ℝ} (hp : 0 < p) {m j n k : ℝ → ℝ}
    (h₁ : MomentBalance p (fun _ => 1) m j)
    (h₂ : MomentBalance p (fun x => 2 * m x) n k) :
    m 1 = 1 ∧ n 1 - (m 1) ^ 2 = closedVariance p := by
  have h0 : (0 : ℝ) ∈ Icc 0 1 := by simp
  have h1 : (1 : ℝ) ∈ Icc 0 1 := by simp
  have hj (x : ℝ) (hx : x ∈ Icc 0 1) : j x = x := by
    have H (t : ℝ) (ht : t ∈ Icc 0 1) :
        HasDerivWithinAt (j - id) 0 (Icc 0 1) t := by
      simpa using (h₁.balance t ht).sub (hasDerivWithinAt_id t (Icc 0 1))
    simpa [h₁.inlet, sub_eq_zero] using constant_on_reactor H hx h0
  have hmean := h₁.outlet.trans (hj 1 h1)
  let M (x : ℝ) := x + (1 - exp (p * (x - 1))) / p
  have he (x : ℝ) := (((hasDerivAt_id x).sub_const 1).const_mul p).exp
  have hM (x : ℝ) : HasDerivAt M (1 - exp (p * (x - 1))) x := by
    apply ((hasDerivAt_id x).add (((he x).const_sub 1).div_const p)).congr_deriv
    dsimp
    field_simp
    ring
  have hm (x : ℝ) (hx : x ∈ Icc 0 1) : m x = M x := by
    let F (t : ℝ) := exp (-p * t) * (m t - M t)
    have H (t : ℝ) (ht : t ∈ Icc 0 1) : HasDerivWithinAt F 0 (Icc 0 1) t := by
      apply (((hasDerivAt_id t).const_mul (-p)).exp.hasDerivWithinAt.mul
        ((h₁.gradient t ht).sub (hM t).hasDerivWithinAt)).congr_deriv
      dsimp [M]
      rw [hj t ht]
      field_simp
      ring
    have h := constant_on_reactor H hx h1
    simpa [F, M, hmean, sub_eq_zero] using h
  let K (x : ℝ) := x ^ 2 + 2 * x / p - 2 * exp (p * (x - 1)) / p ^ 2
  have hK (x : ℝ) : HasDerivAt K (2 * M x) x := by
    apply ((((hasDerivAt_id x).pow 2).add (((hasDerivAt_id x).const_mul 2).div_const p)).sub
      (((he x).const_mul 2).div_const (p ^ 2))).congr_deriv
    dsimp [M]
    field_simp
    ring
  have H (t : ℝ) (ht : t ∈ Icc 0 1) : HasDerivWithinAt (k - K) 0 (Icc 0 1) t := by
    apply ((h₂.balance t ht).sub (hK t).hasDerivWithinAt).congr_deriv
    rw [hm t ht]
    ring
  have h := constant_on_reactor H h1 h0
  simp [K, h₂.inlet] at h
  refine ⟨hmean, ?_⟩
  rw [hmean, h₂.outlet, closedVariance_eq hp]
  linear_combination h

private theorem variance_continuous : Continuous closedVariance := by
  unfold closedVariance
  fun_prop

/-- Closed-boundary variance approaches one at low Péclet number. -/
theorem closedVariance_at_zero :
    Tendsto closedVariance (𝓝[>] 0) (𝓝 1) := by
  have h : closedVariance 0 = 1 := by
    simp only [closedVariance, neg_zero, zero_mul, exp_zero, mul_one,
      intervalIntegral.integral_const_mul]
    rw [intervalIntegral.integral_sub (g :=
      fun x : ℝ => x) (continuous_const.intervalIntegrable _ _)
      (continuous_id.intervalIntegrable _ _), integral_id]
    norm_num
  rw [← h]
  exact variance_continuous.continuousAt.continuousWithinAt

/-- High-Péclet limit of the closed-boundary variance. -/
theorem closedVariance_atTop : Tendsto closedVariance atTop (𝓝 0) := by
  have hi := tendsto_inv_atTop_zero (𝕜 := ℝ)
  have h := (hi.const_mul 2).sub ((((tendsto_const_nhds (x := (1 : ℝ))).sub
    Real.tendsto_exp_neg_atTop_nhds_zero).const_mul 2).mul (hi.pow 2))
  apply (show Tendsto _ _ (𝓝 (0 : ℝ)) by simpa using h).congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with p hp
  rw [closedVariance_eq hp]
  simp [div_eq_mul_inv]

private def varianceNumerator (p : ℝ) := p - 2 + (p + 2) * exp (-p)

private theorem varianceNumerator_deriv (p : ℝ) :
    HasDerivAt varianceNumerator (1 - (p + 1) * exp (-p)) p := by
  apply (((hasDerivAt_id p).sub_const 2).add (((hasDerivAt_id p).add_const 2).mul
    (hasDerivAt_id p).neg.exp)).congr_deriv
  dsimp
  ring

/-- Péclet derivative of the closed-boundary variance. -/
theorem closedVariance_derivative {p : ℝ} (hp : 0 < p) :
    ∃ v : ℝ, v < 0 ∧ HasDerivAt closedVariance v p := by
  have hm : StrictMonoOn varianceNumerator (Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici _) (fun x _ =>
      (varianceNumerator_deriv x).continuousAt.continuousWithinAt)
    intro x hx
    rw [interior_Ici, mem_Ioi] at hx
    rw [(varianceNumerator_deriv x).deriv, exp_neg, ← div_eq_mul_inv]
    exact sub_pos.mpr ((div_lt_one (exp_pos _)).mpr (add_one_lt_exp hx.ne'))
  have hv := hm (self_mem_Ici (a := (0 : ℝ))) hp.le hp
  have hz : varianceNumerator 0 = 0 := by norm_num [varianceNumerator]
  rw [hz] at hv
  refine ⟨-2 * varianceNumerator p / p ^ 3, div_neg_of_neg_of_pos
    (mul_neg_of_neg_of_pos (by norm_num) hv) (by positivity), ?_⟩
  have h := ((hasDerivAt_const p (2 : ℝ)).div (hasDerivAt_id p) hp.ne').sub
    ((((hasDerivAt_const p (1 : ℝ)).sub (hasDerivAt_id p).neg.exp).const_mul 2).div
      ((hasDerivAt_id p).pow 2) (pow_ne_zero _ hp.ne'))
  apply (h.congr_deriv ?_).congr_of_eventuallyEq
  · filter_upwards [lt_mem_nhds hp] with x hx using closedVariance_eq hx
  · dsimp [varianceNumerator]
    field_simp
    ring

/-- Closed-boundary variance decreases strictly with Péclet number. -/
theorem closedVariance_strictAnti : StrictAntiOn closedVariance (Ioi 0) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioi _) variance_continuous.continuousOn
  intro x hx
  obtain ⟨v, hv, hd⟩ := closedVariance_derivative (interior_subset hx : x ∈ Ioi 0)
  rwa [hd.deriv]

private theorem between_limits {f : ℝ → ℝ} {a b p : ℝ} (hp : 0 < p)
    (hm : StrictMonoOn f (Ioi 0)) (ha : Tendsto f (𝓝[>] 0) (𝓝 a))
    (hb : Tendsto f atTop (𝓝 b)) : a < f p ∧ f p < b := by
  have hhalf : 0 < p / 2 := by linarith
  have hdouble : 0 < p + 1 := by linarith
  constructor
  · apply lt_of_le_of_lt _ (hm hhalf hp (by linarith : p / 2 < p))
    apply le_of_tendsto ha
    filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds hhalf)] with x hx h using (hm hx hhalf h).le
  · apply lt_of_lt_of_le (hm hp hdouble (by linarith : p < p + 1))
    apply ge_of_tendsto hb
    filter_upwards [eventually_gt_atTop (p + 1)] with x hx using
      (hm hdouble (hdouble.trans hx) hx).le

/-- Ideal-reactor bounds on the closed-boundary variance. -/
theorem closedVariance_ideal_bounds {p : ℝ} (hp : 0 < p) :
    variance id (Measure.dirac (1 : ℝ)) < closedVariance p ∧
    closedVariance p < variance id (residenceMeasure (cstrDensity 1)) := by
  rw [ResidenceTimeDistribution.pfr_variance, ResidenceTimeDistribution.cstr_variance one_pos,
    one_pow]
  have h := between_limits hp (f := fun x => -closedVariance x)
    (fun x hx y hy h => neg_lt_neg (closedVariance_strictAnti hx hy h))
    closedVariance_at_zero.neg closedVariance_atTop.neg
  exact ⟨by linarith [h.2], by linarith [h.1]⟩

/-- Closed-boundary variance lies strictly between zero and one. -/
theorem closedVariance_mem_Ioo {p : ℝ} (hp : 0 < p) : closedVariance p ∈ Ioo 0 1 := by
  simpa [mem_Ioo, ResidenceTimeDistribution.pfr_variance,
    ResidenceTimeDistribution.cstr_variance one_pos] using closedVariance_ideal_bounds hp

/-- Open-open variance in units of the nominal space time squared. -/
def openVariance (p : ℝ) := 2 / p + 8 / p ^ 2

/-- Open-boundary variance diverges at low Péclet number. -/
theorem openVariance_at_zero : Tendsto openVariance (𝓝[>] 0) atTop := by
  apply tendsto_atTop_mono' _ _ (tendsto_inv_nhdsGT_zero (𝕜 := ℝ))
  filter_upwards [self_mem_nhdsWithin] with p hp
  have h : 0 < p := hp
  unfold openVariance
  rw [← one_div]
  exact (div_le_div_of_nonneg_right (by norm_num) h.le).trans (le_add_of_nonneg_right
    (by positivity))

/-! Write `a = Pe/2` and `r² = a² + 2a Da`. Evolving backwards from a unit
outlet concentration gives an inlet flux equal to the reciprocal outlet fraction. -/

private def root (d a : ℝ) := √(a ^ 2 + 2 * a * d)

private theorem root_pos {d a : ℝ} (hd : 0 < d) (ha : 0 < a) : 0 < root d a := by
  unfold root
  positivity

private theorem root_sq {d a : ℝ} (hd : 0 < d) (ha : 0 < a) :
    root d a ^ 2 = a ^ 2 + 2 * a * d := sq_sqrt (by positivity)

private def inletFlux (d a : ℝ) :=
  exp (-a) * (cosh (root d a) + (a + d) / root d a * sinh (root d a))

private theorem flux_pos {d a : ℝ} (hd : 0 < d) (ha : 0 < a) : 0 < inletFlux d a := by
  have hr := root_pos hd ha
  have _hs := sinh_pos_iff.mpr hr
  unfold inletFlux
  positivity

/-- Fraction converted at Damköhler number `d` and Péclet number `p`. -/
@[no_expose] def conversion (d p : ℝ) := 1 - (inletFlux d (p / 2))⁻¹

private theorem root_deriv {d a : ℝ} (hd : 0 < d) (ha : 0 < a) :
    HasDerivAt (root d) ((a + d) / root d a) a := by
  apply ((((hasDerivAt_id a).pow 2).add (((hasDerivAt_id a).const_mul 2).mul_const d)).sqrt
    (by dsimp; positivity)).congr_deriv
  dsimp [root]
  ring

private theorem hyp_pos {r : ℝ} (hr : 0 < r) : 0 < r * cosh r - sinh r := by
  have h (x : ℝ) : HasDerivAt (fun t => t * cosh t - sinh t) (x * sinh x) x := by
    apply (((hasDerivAt_id x).mul (hasDerivAt_cosh x)).sub (hasDerivAt_sinh x)).congr_deriv
    dsimp
    ring
  have hm : StrictMonoOn (fun t => t * cosh t - sinh t) (Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici _) (by fun_prop)
    intro x hx
    rw [interior_Ici, mem_Ioi] at hx
    rw [(h x).deriv]
    exact mul_pos hx (sinh_pos_iff.mpr hx)
  simpa using hm (self_mem_Ici (a := (0 : ℝ))) hr.le hr

private theorem flux_deriv {d a : ℝ} (hd : 0 < d) (ha : 0 < a) :
    HasDerivAt (inletFlux d) (exp (-a) * d ^ 2 / root d a ^ 3 *
      (root d a * cosh (root d a) - sinh (root d a))) a := by
  have hr := root_deriv hd ha
  have hpos := root_pos hd ha
  apply ((hasDerivAt_id a).neg.exp.mul (hr.cosh.add
    ((((hasDerivAt_id a).add_const d).div hr hpos.ne').mul hr.sinh))).congr_deriv
  dsimp
  field_simp
  linear_combination (norm := ring)
    (sinh (root d a) - root d a * cosh (root d a)) * (root_sq hd ha)

/-- Conversion rises strictly with Péclet number. -/
theorem conversion_strictMono {d : ℝ} (hd : 0 < d) : StrictMonoOn (conversion d) (Ioi 0) := by
  have hm : StrictMonoOn (inletFlux d) (Ioi 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioi _) (fun x hx =>
      (flux_deriv hd hx).continuousAt.continuousWithinAt)
    intro x hx
    have hx' : 0 < x := interior_subset hx
    rw [(flux_deriv hd hx').deriv]
    exact mul_pos (div_pos (mul_pos (exp_pos _) (sq_pos_of_pos hd))
      (pow_pos (root_pos hd hx') _)) (hyp_pos (root_pos hd hx'))
  intro x hx y hy hxy
  have h₁ := half_pos (show 0 < x from hx)
  have h₂ := half_pos (show 0 < y from hy)
  exact sub_lt_sub_left ((inv_lt_inv₀ (flux_pos hd h₂) (flux_pos hd h₁)).2
    (hm h₁ h₂ (div_lt_div_of_pos_right hxy zero_lt_two))) 1

private theorem flux_zero {d : ℝ} (hd : 0 < d) :
    Tendsto (inletFlux d) (𝓝[>] 0) (𝓝 (1 + d)) := by
  have ha : Tendsto (fun a : ℝ => a) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hr : Tendsto (root d) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (root d) := by unfold root; fun_prop
    simpa [root] using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have hr' : Tendsto (root d) (𝓝[>] 0) (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨hr, by filter_upwards [self_mem_nhdsWithin] with a ha using root_pos hd ha⟩
  have hs : Tendsto (fun x : ℝ => sinh x / x) (𝓝[>] 0) (𝓝 1) := by
    simpa [div_eq_mul_inv, mul_comm, smul_eq_mul] using (hasDerivAt_sinh 0).tendsto_slope_zero_right
  have h := (continuous_exp.continuousAt.tendsto.comp ha.neg).mul
    ((continuous_cosh.continuousAt.tendsto.comp hr).add ((ha.add_const d).mul (hs.comp hr')))
  apply (show Tendsto _ _ (𝓝 (1 + d)) by simpa using h).congr
  intro x
  dsimp [inletFlux, Function.comp_def]
  ring

/-- The low-Péclet limit gives mixed-reactor conversion. -/
theorem conversion_at_zero {d : ℝ} (hd : 0 < d) :
    Tendsto (conversion d) (𝓝[>] 0) (𝓝 (d / (1 + d))) := by
  have ha : Tendsto (fun p : ℝ => p / 2) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    have h : Tendsto (fun a : ℝ => a) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    exact ⟨by simpa using h.div_const 2, by
      filter_upwards [self_mem_nhdsWithin] with x hx using
        (half_pos (show 0 < x from hx) : 0 < x / 2)⟩
  have h := ((flux_zero hd).comp ha).inv₀ (by positivity) |>.const_sub 1
  rw [show d / (1 + d) = 1 - (1 + d)⁻¹ by field_simp; ring]
  exact h

private def ratio (d a : ℝ) := √(1 + 2 * d / a)

private theorem root_eq {d a : ℝ} (_hd : 0 < d) (ha : 0 < a) :
    root d a = a * ratio d a := by
  have h : a ^ 2 + 2 * a * d = a ^ 2 * (1 + 2 * d / a) := by field_simp
  simp [root, ratio, h, sqrt_mul (sq_nonneg a), sqrt_sq ha.le]

private theorem flux_atTop {d : ℝ} (hd : 0 < d) :
    Tendsto (inletFlux d) atTop (𝓝 (exp d)) := by
  have hi := tendsto_inv_atTop_zero (𝕜 := ℝ)
  have hq : Tendsto (ratio d) atTop (𝓝 1) := by
    unfold ratio
    simpa [div_eq_mul_inv] using (((hi.const_mul (2 * d)).const_add 1).sqrt)
  have hc : Tendsto (fun a => (1 + d / a) / ratio d a) atTop (𝓝 1) := by
    simpa [div_eq_mul_inv, Pi.mul_def, Pi.inv_def] using
      (((hi.const_mul d).const_add 1).div hq one_ne_zero)
  have hdiff : Tendsto (fun a => root d a - a) atTop (𝓝 d) := by
    have h := (tendsto_const_nhds (x := 2 * d)).div (hq.add_const 1) (by norm_num)
    rw [show 2 * d / (1 + 1) = d by ring] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with a ha
    have hn : 0 < ratio d a := by unfold ratio; positivity
    have hs : ratio d a ^ 2 = 1 + 2 * d / a := sq_sqrt (by positivity)
    change 2 * d / (ratio d a + 1) = root d a - a
    rw [root_eq hd ha, div_eq_iff (by positivity : ratio d a + 1 ≠ 0)]
    field_simp at hs
    linear_combination -hs
  have hsum : Tendsto (fun a => root d a + a) atTop atTop := by
    apply tendsto_atTop_mono' _ _ tendsto_id
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with a ha using le_add_of_nonneg_left
      (root_pos hd ha).le
  have he := continuous_exp.continuousAt.tendsto.comp hdiff
  have hz := tendsto_exp_neg_atTop_nhds_zero.comp hsum
  have h := (((hc.const_add 1).mul he).add ((hc.const_sub 1).mul hz)).div_const 2
  norm_num only [mul_zero, add_zero, one_add_one_eq_two, mul_div_cancel_left₀,
    two_ne_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with a ha
  have hr := root_pos hd ha
  have hc' : (1 + d / a) / ratio d a = (a + d) / root d a := by
    rw [root_eq hd ha]
    field_simp
  change ((1 + _) * exp (root d a - a) + (1 - _) * exp (-(root d a + a))) / 2 = _
  rw [hc', inletFlux, exp_sub, neg_add, exp_add, exp_neg a, cosh_eq, sinh_eq]
  field_simp
  ring

/-- The high-Péclet limit gives plug-flow conversion. -/
theorem conversion_atTop {d : ℝ} (hd : 0 < d) :
    Tendsto (conversion d) atTop (𝓝 (1 - exp (-d))) := by
  rw [exp_neg]
  exact (((flux_atTop hd).comp (tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 2))).inv₀
    (exp_ne_zero d)).const_sub 1

/-- Conversion is bounded by the ideal reactor limits. -/
theorem conversion_ideal_bounds {d p : ℝ} (hd : 0 < d) (hp : 0 < p) :
    d / (1 + d) < conversion d p ∧ conversion d p < 1 - exp (-d) :=
  between_limits hp (conversion_strictMono hd) (conversion_at_zero hd) (conversion_atTop hd)

/-- Ideal limiting conversions attain the same space time in the upstream
first-order design equations, here with unit rate constant. -/
theorem ideal_space_times {d : ℝ} (hd : 0 < d) :
    Chemlib.ChemicalEngineering.Reactors.tauCSTR (fun c => 1 * c) (1 - d / (1 + d)) 1 = d ∧
    Chemlib.ChemicalEngineering.Reactors.tauPFR (fun c => 1 * c) (1 - (1 - exp (-d))) 1 = d ∧
    d / (1 + d) < 1 - exp (-d) := by
  have hC : Chemlib.ChemicalEngineering.Reactors.tauCSTR (fun c => 1 * c) (1 - d / (1 +
    d)) 1 = d := by
    unfold Chemlib.ChemicalEngineering.Reactors.tauCSTR
    have h : 1 - d / (1 + d) = 1 / (1 + d) := by field_simp; ring
    rw [h]
    field_simp
    ring
  have hx : 1 - exp (-d) ∈ Ioo (0 : ℝ) 1 :=
    ⟨sub_pos.mpr (exp_lt_one_iff.mpr (by linarith)), sub_lt_self _ (exp_pos _)⟩
  have hP : Chemlib.ChemicalEngineering.Reactors.tauPFR (fun c => 1 * c) (1 - (1 - exp (-d))) 1 =
    d := by
    rw [← Chemlib.ChemicalEngineering.Reactors.tauPFRFirstOrder_eq one_pos hx]
    simp [Chemlib.ChemicalEngineering.Reactors.tauPFRFirstOrder]
  refine ⟨hC, hP, Chemlib.ChemicalEngineering.Reactors.conversion_PFR_gt_CSTR hd
    (fun c hc => by simpa using hc.1)
    (by intro x _ y _ h; simpa using h) (by fun_prop) hx ⟨by positivity, ?_⟩ hP hC⟩
  exact (div_lt_one (by positivity)).mpr (by linarith)

/-- Classical concentration and slope on the physical interval. The second
derivative is written in normal form, `v' = p * (v + d*y)`. -/
structure SolvesDanckwerts (d p : ℝ) (y v : ℝ → ℝ) : Prop where
  first : ∀ x ∈ Icc 0 1, HasDerivWithinAt y (v x) (Icc 0 1) x
  second : ∀ x ∈ Icc 0 1, HasDerivWithinAt v (p * (v x + d * y x)) (Icc 0 1) x
  inlet : y 0 - v 0 / p = 1
  outlet : v 1 = 0

private def shape (d a x : ℝ) := exp (a * (x - 1)) *
  (cosh (root d a * (1 - x)) + a / root d a * sinh (root d a * (1 - x)))

private def shapeSlope (d a x : ℝ) := exp (a * (x - 1)) *
  (-2 * a * d / root d a * sinh (root d a * (1 - x)))

private theorem shape_derivatives {d a : ℝ} (hd : 0 < d) (ha : 0 < a) (x : ℝ) :
    HasDerivAt (shape d a) (shapeSlope d a x) x ∧
    HasDerivAt (shapeSlope d a) (2 * a * (shapeSlope d a x + d * shape d a x)) x := by
  have hr := root_pos hd ha
  have he := (((hasDerivAt_id x).sub_const 1).const_mul a).exp
  have ht := (((hasDerivAt_id x).const_sub 1).const_mul (root d a))
  constructor
  · apply (he.mul (ht.cosh.add (ht.sinh.const_mul (a / root d a)))).congr_deriv
    dsimp [shapeSlope]
    field_simp
    linear_combination -sinh (root d a * (1 - x)) * (root_sq hd ha)
  · apply (he.mul (ht.sinh.const_mul (-2 * a * d / root d a))).congr_deriv
    dsimp [shapeSlope, shape]
    field_simp
    ring

/-- Explicit concentration profile at unit inlet feed. -/
@[no_expose] def concentration (d p x : ℝ) := shape d (p / 2) x / inletFlux d (p / 2)

private def slope (d p x : ℝ) := shapeSlope d (p / 2) x / inletFlux d (p / 2)

/-- First and second derivatives of the concentration profile. -/
theorem concentration_derivatives {d p : ℝ} (hd : 0 < d) (hp : 0 < p) (x : ℝ) :
    HasDerivAt (concentration d p) (deriv (concentration d p) x) x ∧
    HasDerivAt (deriv (concentration d p)) (p * (deriv (concentration d p) x +
      d * concentration d p x)) x := by
  have h (z : ℝ) : HasDerivAt (concentration d p) (slope d p z) z :=
    ((shape_derivatives hd (half_pos hp) z).1.div_const _)
  have heq : deriv (concentration d p) = slope d p := funext fun z => (h z).deriv
  rw [heq]
  refine ⟨h x, (((shape_derivatives hd (half_pos hp) x).2.div_const _).congr_deriv ?_)⟩
  dsimp [slope, concentration]
  ring

/-- The concentration profile solves the transport problem. -/
theorem concentration_solves {d p : ℝ} (hd : 0 < d) (hp : 0 < p) :
    SolvesDanckwerts d p (concentration d p) (deriv (concentration d p)) := by
  have hs (x : ℝ) : deriv (concentration d p) x = slope d p x :=
    (((shape_derivatives hd (half_pos hp) x).1.div_const (inletFlux d (p / 2))) :
      HasDerivAt (concentration d p) _ x).deriv
  refine ⟨fun x _ => (concentration_derivatives hd hp x).1.hasDerivWithinAt,
    fun x _ => (concentration_derivatives hd hp x).2.hasDerivWithinAt, ?_, ?_⟩
  · rw [hs]
    have hf := flux_pos hd (half_pos hp)
    have hr := root_pos hd (half_pos hp)
    unfold concentration slope
    field_simp
    simp [shape, shapeSlope, inletFlux]
    field_simp
    ring
  · rw [hs]
    simp [slope, shapeSlope]

/-- Conversion computed from the outlet concentration. -/
theorem conversion_eq_outlet (d p : ℝ) : conversion d p = 1 - concentration d p 1 := by
  simp [conversion, concentration, shape]

/-- Wehner–Wilhelm outlet fraction in the conventional exponential form. -/
theorem wehner_wilhelm {d p : ℝ} (hd : 0 < d) (hp : 0 < p) :
    let q := √(1 + 4 * d / p)
    concentration d p 1 = 4 * q * exp (p / 2) /
      ((1 + q) ^ 2 * exp (q * p / 2) - (1 - q) ^ 2 * exp (-(q * p / 2))) := by
  let a := p / 2
  let q := ratio d a
  have ha : 0 < a := half_pos hp
  have hq : 0 < q := by dsimp [q, ratio]; positivity
  have hq2 : q ^ 2 = 1 + 2 * d / a := sq_sqrt (by positivity)
  have hd' : 2 * d = a * q ^ 2 - a := by
    field_simp at hq2
    linarith
  have heq : √(1 + 4 * d / p) = q := by
    dsimp [q, ratio, a]
    congr 2
    ring
  dsimp only
  rw [heq]
  change concentration d p 1 = 4 * q * exp a /
    ((1 + q) ^ 2 * exp (q * p / 2) - (1 - q) ^ 2 * exp (-(q * p / 2)))
  rw [show q * p / 2 = a * q by dsimp [a]; ring]
  have hflux : inletFlux d a = exp (-a) * (((1 + q) ^ 2 * exp (a * q) -
      (1 - q) ^ 2 * exp (-(a * q))) / (4 * q)) := by
    unfold inletFlux
    rw [root_eq hd ha]
    change exp (-a) * (cosh (a * q) + (a + d) / (a * q) * sinh (a * q)) = _
    rw [cosh_eq, sinh_eq]
    congr 1
    field_simp
    linear_combination 2 * (exp (a * q) - exp (-(a * q))) * hd'
  simp only [concentration, shape, sub_self, mul_zero, exp_zero, cosh_zero, sinh_zero,
    mul_one, add_zero, one_div]
  change (inletFlux d a)⁻¹ = _
  rw [hflux, exp_neg]
  simp only [mul_inv_rev, inv_inv, inv_div]
  ring

/-- Uniqueness on the closed reactor interval, including one-sided derivatives
at its ends. For the difference of two solutions the weighted product
`exp (-p*x) * f * f'` has nonnegative derivative. Its inlet value is
nonnegative and its outlet value vanishes. -/
theorem concentration_unique {d p : ℝ} (hd : 0 < d) (hp : 0 < p) {y v : ℝ → ℝ}
    (hy : SolvesDanckwerts d p y v) :
    EqOn y (concentration d p) (Icc 0 1) ∧
    EqOn v (deriv (concentration d p)) (Icc 0 1) := by
  let z := concentration d p
  let w := deriv z
  have hz : SolvesDanckwerts d p z w := concentration_solves hd hp
  let f := y - z
  let g := v - w
  have hf (x : ℝ) (hx : x ∈ Icc 0 1) : HasDerivWithinAt f (g x) (Icc 0 1) x :=
    (hy.first x hx).sub (hz.first x hx)
  have hg (x : ℝ) (hx : x ∈ Icc 0 1) :
      HasDerivWithinAt g (p * (g x + d * f x)) (Icc 0 1) x := by
    apply ((hy.second x hx).sub (hz.second x hx)).congr_deriv
    dsimp [f, g]
    ring
  let E (x : ℝ) := exp (-p * x) * f x * g x
  let rate (x : ℝ) := exp (-p * x) * (g x ^ 2 + p * d * f x ^ 2)
  have hE (x : ℝ) (hx : x ∈ Icc 0 1) : HasDerivWithinAt E (rate x) (Icc 0 1) x := by
    apply (((((hasDerivAt_id x).const_mul (-p)).exp.hasDerivWithinAt).mul
      (hf x hx)).mul (hg x hx)).congr_deriv
    dsimp [rate]
    ring
  have hm : MonotoneOn E (Icc 0 1) := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
    (fun x hx => (hE x hx).continuousWithinAt)
    (fun x hx => (hE x (interior_subset hx)).mono interior_subset)
    (fun x _ => by dsimp [rate]; positivity)
  have h₀ : g 0 = p * f 0 := by
    have h := hy.inlet
    have k := hz.inlet
    field_simp at h k
    dsimp [f, g]
    linarith
  have hleft : 0 ≤ E 0 := by
    simp only [E, mul_zero, exp_zero, one_mul, h₀]
    nlinarith [mul_nonneg hp.le (sq_nonneg (f 0))]
  have hright : E 1 = 0 := by simp [E, g, hy.outlet, hz.outlet]
  have hzero : EqOn E (fun _ => 0) (Icc 0 1) := by
    intro x hx
    exact le_antisymm ((hm hx (by simp) hx.2).trans_eq hright)
      (hleft.trans (hm (by simp) hx hx.1))
  have both (x : ℝ) (hx : x ∈ Icc 0 1) : f x = 0 ∧ g x = 0 := by
    have hu := uniqueDiffOn_Icc_zero_one x hx
    have he := (hE x hx).derivWithin hu
    rw [derivWithin_congr hzero (hzero hx), (hasDerivWithinAt_const x _
      (0 : ℝ)).derivWithin hu] at he
    have hr : g x ^ 2 + p * d * f x ^ 2 = 0 :=
      (mul_eq_zero.mp (show exp (-p*x) * _ = 0 from he.symm)).resolve_left (exp_ne_zero _)
    have hfg := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (mul_nonneg
      (mul_nonneg hp.le hd.le) (sq_nonneg _))).mp hr
    exact ⟨by simpa [hp.ne', hd.ne'] using hfg.2, by simpa using hfg.1⟩
  exact ⟨fun x hx => sub_eq_zero.mp (both x hx).1, fun x hx => sub_eq_zero.mp (both x hx).2⟩

end

end FormalChem.ChemicalEngineering.AxialDispersion
