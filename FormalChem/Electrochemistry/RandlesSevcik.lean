module

public import Chemlib.Foundations.Premises
public import Chemlib.Electrochemistry.NernstEquation
public import Chemlib.ChemicalEngineering.Transport
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Randles-Sevcik scaling for planar reversible voltammetry

Use positive current for reduction, equal diffusivities, constant total
concentration, and z = (E0 - E)/(RT/(nF)). The forward ramp is prepared at
z = -infinity. The half-space step response has zero initial and far-field
concentration increment. Superposing its Fick flux against increments of
Nernst surface occupancy gives the current. Writing elapsed time as r^2
removes the Abel singularity: the Jacobian is 2r on the positive half-line,
or |r| on the whole line for the even integrand.

The exact forward coefficient is the maximum of the Abel trace divided by
sqrt(pi). The decimal 0.4463 describes its usual numerical approximation.
A scan ending at or before -log(10) has coefficient at most 1/10, strictly below the current
coefficient reached by z = 0.
A full peak must be in the acquired window. For a triangular sweep the return
branch retains the forward history. Comparing rates requires the same reduced
switching potential and branch windows, with corresponding extrema selected.
No universal peak separation for arbitrary switching protocols is asserted.

## RandlesSevcikModel

- **Dimensions and positivity**: Inherited from `ThermalState` and `FaradayConstant`: temperature
  `T` (`K`, `T_pos : 0 < T`), molar gas constant `R` (`J·mol⁻¹·K⁻¹`, `R_pos : 0 < R`), and
  Faraday constant `F` (`C·mol⁻¹`, `F_pos : 0 < F`). Local fields: electron number `n`
  (dimensionless, `n_pos : 0 < n`), planar electrode area `A` (`m²`, `A_pos : 0 < A`), common
  diffusivity `D` (`m²·s⁻¹`, `D_pos : 0 < D`), and bulk concentration `C` (`mol·m⁻³`, `C_pos : 0
  < C`). Potential scan rate `v` (`V·s⁻¹`) and monolayer surface excess `G` (`mol·m⁻²`) enter
  theorem signatures independently.
- **Model choices**: Semi-infinite one-dimensional planar Fick diffusion (`stepResponse`,
  `planar_step_diffusion`, `planar_step_limits`) of a Nernstian (infinitely fast) redox couple
  with equal oxidized/reduced diffusivities and constant total concentration under a linear or
  triangular potential sweep prepared from `z → -∞` (`nernst_linear_ramp`,
  `abel_current_similarity`, `triangular_scan_extrema`), contrasted with a reversible adsorbed
  monolayer (`surfaceCharge`, `adsorption_peak_current`). Quasi-reversible or irreversible
  electron-transfer kinetics, unequal diffusivities, uncompensated ohmic drop, capacitive
  current, migration, convection, and non-planar edge diffusion are excluded.
- **Validity window**: Controlled by the dimensionless potential `z = (E0 - E) / (R * T / (n *
  F))` and positive scan rate `v > 0`. The forward wave attains its global Randles–Ševčík peak
  (`randles_sevcik_peak_current`, `peak_current_scan_rate_ratio`, scaling as `n ^ (3 / 2) * A *
  √D * C * √v`) on a window `W` if and only if `W` contains a global maximizer of `trace loading`
  (`window_attains_peak_iff`, whereas a scan truncated at `z ≤ -Real.log 10` stays below `1 / 10
  < 0.4463` and below `trace loading 0` by `truncated_scan_counterexample`); for triangular
  sweeps on `[a, s]` and `[s, e]`, forward/return peak potentials and their separation scale with
  `thermal m = R * T / (n * F)` independently of `v > 0` for fixed reduced vertex `s`
  (`peak_potentials_scan_rate_independent`), and comparing two positive scan rates distinguishes
  diffusion (`√(w / v)`) from adsorption (`w / v`) if and only if `w ≠ v`
  (`scan_rate_discrimination`).
- **Failure modes**: Violating any positivity field in `RandlesSevcikModel` or taking `v ≤ 0` (or
  `G ≤ 0` in `scan_rate_discrimination`, which additionally requires `0 < G`) removes the
  hypotheses of `abel_current_similarity`, `randles_sevcik_peak_current`,
  `peak_current_scan_rate_ratio`, `peak_potentials_scan_rate_independent`,
  `scan_rate_discrimination`, and `RandlesSevcikModel_bridge` (at `v = 0` or `thermal m = 0`,
  Lean's `x / 0 = 0` collapses `scanTime` and `amplitude` to `0`); a scan window `W` fails to
  attain the global peak if and only if `W` contains no global maximizer of `trace loading`
  (`window_attains_peak_iff`—merely omitting the chosen `peakCoordinate` does not itself rule out
  another global maximizer, whereas stopping at `z ≤ -Real.log 10` stays strictly below the peak
  by `truncated_scan_counterexample`); and varying the reduced switching potential `s` across
  scan rates breaks `peak_potentials_scan_rate_independent`. Outside `RandlesSevcikModel`,
  `nernst_coverage_bounds` (for `0 < z`), `universal_peak_exists`,
  `truncated_scan_counterexample` (for `z ≤ -Real.log 10`), and `triangular_scan_extrema` (for `a
  ≤ s ≤ e`) hold purely from the dimensionless Nernst occupancy and Abel kernel, while
  `planar_step_diffusion` (for `0 < D`, `0 < t`) and `planar_step_limits` (for `0 < D`) hold for
  any semi-infinite 1D step-diffusion problem independently of voltammetry.
- **Prerequisite structure**: `RandlesSevcikModel` (8 local fields; `extends ThermalState,
  FaradayConstant`).

## Physical Scope
- Quantities use the units and types declared by this module.
- Positivity and regularity hypotheses mark its admissible regime.
- Equations follow the stated coordinates and constitutive conventions.
- Results cover the finite or asymptotic regime in their hypotheses.
- Behavior outside those hypotheses is not inferred by these results.
-/

@[expose] public section

namespace FormalChem.Electrochemistry.RandlesSevcik

open Chemlib.Foundations.Premises

open Real Set Filter MeasureTheory
open scoped Topology

noncomputable section

/-- Positive bulk and thermodynamic data; scan rate is varied independently. -/
structure RandlesSevcikModel extends ThermalState, FaradayConstant where
  /-- Electron transfer number. -/
  n : ℝ
  /-- Electrode area. -/
  A : ℝ
  /-- Diffusion coefficient. -/
  D : ℝ
  /-- Bulk reactant concentration. -/
  C : ℝ
  n_pos : 0 < n
  A_pos : 0 < A
  D_pos : 0 < D
  C_pos : 0 < C

/-- Thermal voltage for the electrode reaction. -/
def thermal (m : RandlesSevcikModel) := Chemlib.Electrochemistry.NernstEquation.nernstSlope
    m.R m.T m.n m.F

private theorem thermal_pos (m : RandlesSevcikModel) : 0 < thermal m :=
  Chemlib.Electrochemistry.NernstEquation.nernst_slope_pos m.R_pos m.T_pos m.n_pos m.F_pos

/-- Equilibrium occupancy at dimensionless potential `z`. -/
def occupancy (z : ℝ) := exp z / (1 + exp z)

/-- Derivative of the logistic occupancy. -/
def loading (z : ℝ) := exp z / (1 + exp z) ^ 2

private theorem loading_pos (z : ℝ) : 0 < loading z := by unfold loading; positivity

/-- The linear potential ramp gives the Nernst occupancy. -/
theorem nernst_linear_ramp (m : RandlesSevcikModel) (E0 v t : ℝ) :
    let z := v / thermal m * t
    Chemlib.Electrochemistry.NernstEquation.nernst E0 m.R m.T m.n m.F (occupancy z / (1 -
        occupancy z)) =
      E0 - v * t := by
  dsimp only
  have hq (z : ℝ) : occupancy z / (1 - occupancy z) = exp z := by
    unfold occupancy
    have _hp : 0 < 1 + exp z := by positivity
    have he : 1 - exp z / (1 + exp z) = 1 / (1 + exp z) := by field_simp; ring
    rw [he]
    field_simp
  rw [hq, Chemlib.Electrochemistry.NernstEquation.nernst, Real.log_exp]
  change E0 - thermal m * _ = _
  field_simp [(thermal_pos m).ne']

/-- Bounds on occupancy from the hyperbolic tangent formula for the secant through z = 0. -/
theorem nernst_coverage_bounds {z : ℝ} (hz : 0 < z) :
    0 < 2 * occupancy z - 1 ∧ 2 * occupancy z - 1 < z / 2 := by
  have hp : 0 < z / 2 := by positivity
  have h : 2 * occupancy z - 1 =
      (z / 2) * Chemlib.ChemicalEngineering.Transport.etaSlab (z / 2) := by
    rw [Chemlib.ChemicalEngineering.Transport.etaSlab, Real.tanh_eq, Real.exp_neg,
      show z = z / 2 + z / 2 by ring] at ⊢
    simp only [add_halves]
    unfold occupancy
    rw [show z = z / 2 + z / 2 by ring, Real.exp_add]
    simp only [add_halves]
    have _he := Real.exp_pos (z / 2)
    field_simp
    ring
  rw [h]
  exact ⟨mul_pos hp (Chemlib.ChemicalEngineering.Transport.etaSlab_pos hp),
    by simpa using mul_lt_mul_of_pos_left
        (Chemlib.ChemicalEngineering.Transport.etaSlab_lt_one hp) hp⟩

private theorem occupancy_deriv (z : ℝ) : HasDerivAt occupancy (loading z) z := by
  apply ((Real.hasDerivAt_exp z).fun_div ((Real.hasDerivAt_exp z).const_add 1)
    (by positivity)).congr_deriv
  unfold loading
  ring

private def gauss (y : ℝ) := exp (-y ^ 2)

private def tail (y : ℝ) := 1 - 2 / √π * ∫ u in (0 : ℝ)..y, gauss u

private theorem tail_deriv (y : ℝ) :
    HasDerivAt tail (-(2 / √π) * gauss y) y := by
  have hc : Continuous gauss := by unfold gauss; fun_prop
  have hd := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 y)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  unfold tail
  simpa only [neg_mul] using ((hd.const_mul (2 / √π)).const_sub 1)

/-- Planar diffusion response to a unit boundary step. -/
@[no_expose] def stepResponse (D x t : ℝ) := tail (x / (2 * √D * √t))

private theorem step_dx (D x t : ℝ) :
    HasDerivAt (fun y => stepResponse D y t)
      (-(2 / √π) * gauss (x / (2 * √D * √t)) * (1 / (2 * √D * √t))) x := by
  exact (tail_deriv _).comp x ((hasDerivAt_id x).div_const _)

/-- The unit surface step solves the heat equation on the half-line, with
unit surface value and Fick flux evaluated from its spatial derivative. -/
theorem planar_step_diffusion {D t : ℝ} (hD : 0 < D) (ht : 0 < t) (x : ℝ) :
    deriv (stepResponse D x) t =
        D * deriv (fun y => deriv (fun w => stepResponse D w t) y) x ∧
    stepResponse D 0 t = 1 ∧
    -D * deriv (fun y => stepResponse D y t) 0 = √D / (√π * √t) := by
  have _ha := Real.sqrt_pos.2 hD
  have _hb := Real.sqrt_pos.2 ht
  have _hc := Real.sqrt_pos.2 Real.pi_pos
  let k := 2 * √D * √t
  have hk : 0 < k := by dsimp [k]; positivity
  have hs := (Real.hasDerivAt_sqrt ht.ne').const_mul (2 * √D)
  have htime := (tail_deriv _).comp t ((hasDerivAt_const t x).fun_div hs hk.ne')
  have hspace := (((((hasDerivAt_id x).div_const k).fun_pow 2).neg.exp).const_mul
    (-(2 / √π))).mul_const (1 / k)
  constructor
  · rw [show deriv (stepResponse D x) t = _ from htime.deriv]
    simp_rw [(step_dx D _ t).deriv]
    change _ = D * deriv (fun y => -(2 / √π) * exp (-(y / k) ^ 2) * (1 / k)) x
    dsimp only [Pi.neg_apply, id_eq] at hspace
    rw [hspace.deriv]
    dsimp [k, gauss]
    field_simp
    linear_combination x * Real.sq_sqrt hD.le
  · refine ⟨by simp [stepResponse, tail], ?_⟩
    rw [(step_dx D 0 t).deriv]
    simp [gauss]
    field_simp
    nlinarith [Real.sq_sqrt hD.le]

/-- The step response vanishes in the bulk and initially away from the boundary. -/
theorem planar_step_limits {D : ℝ} (hD : 0 < D) :
    (∀ t > 0, Tendsto (fun x => stepResponse D x t) atTop (𝓝 0)) ∧
    (∀ x > 0, Tendsto (stepResponse D x) (𝓝[>] 0) (𝓝 0)) := by
  have gi : Integrable gauss := by
      unfold gauss; simpa using integrable_exp_neg_mul_sq (b := 1) one_pos
  have h := intervalIntegral_tendsto_integral_Ioi 0 gi.integrableOn tendsto_id
  have hv : (∫ u in Ioi (0 : ℝ), gauss u) = √π / 2 := by
    simpa [gauss] using integral_gaussian_Ioi 1
  rw [hv] at h
  have lim : Tendsto tail atTop (𝓝 0) := by
    have H := (h.const_mul (2 / √π)).const_sub 1
    rw [show 1 - 2 / √π * (√π / 2) = 0 by field_simp [(Real.sqrt_pos.2 Real.pi_pos).ne']; ring] at H
    exact H
  constructor
  · intro t ht
    exact lim.comp (tendsto_id.atTop_div_const (by positivity : 0 < 2 * √D * √t))
  · intro x hx
    have hs : Tendsto Real.sqrt (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · simpa using ((Real.continuous_sqrt.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0)))
      · filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ)) (a := 0)] with u hu
        exact Real.sqrt_pos.2 hu
    have hi := tendsto_inv_nhdsGT_zero.comp hs
    have hl := hi.const_mul_atTop (by positivity : 0 < x / (2 * √D))
    apply lim.comp
    apply hl.congr
    intro u
    dsimp
    ring

/-- Unnormalized Abel trace in the square root of elapsed dimensionless time. -/
def trace (b : ℝ → ℝ) (z : ℝ) := ∫ r : ℝ, b (z - r ^ 2)

/-- Duhamel superposition of the Fick flux for unit boundary steps, weighted
by the physical time derivative of the surface loading and by the Jacobian. -/
def current (m : RandlesSevcikModel) (b : ℝ → ℝ) (v t : ℝ) :=
  m.n * m.F * m.A * m.C * ∫ r : ℝ,
    (-m.D * deriv (fun x => stepResponse m.D x (r ^ 2)) 0) *
      (v / thermal m * b (v / thermal m * (t - r ^ 2))) * |r|

/-- Current scale for a linear potential scan. -/
def amplitude (m : RandlesSevcikModel) (v : ℝ) :=
  m.n * m.F * m.A * m.C * √m.D * √(v / thermal m) / √π

private theorem amplitude_pos (m : RandlesSevcikModel) {v : ℝ} (hv : 0 < v) : 0 < amplitude m v :=
  div_pos (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos m.n_pos m.F_pos) m.A_pos) m.C_pos)
    (Real.sqrt_pos.2 m.D_pos)) (Real.sqrt_pos.2 (div_pos hv (thermal_pos m))))
    (Real.sqrt_pos.2 Real.pi_pos)

/-- The Abel current separates into an amplitude and a universal trace. -/
theorem abel_current_similarity (m : RandlesSevcikModel) (b : ℝ → ℝ) {v : ℝ}
    (hv : 0 < v) (t : ℝ) :
    current m b v t = amplitude m v * trace b (v / thermal m * t) := by
  let a := v / thermal m
  have ha : 0 < a := div_pos hv (thermal_pos m)
  have hs := Real.sqrt_pos.2 ha
  have _hp := Real.sqrt_pos.2 Real.pi_pos
  let g (r : ℝ) := b (a * t - r ^ 2)
  have hi : current m b v t = m.n * m.F * m.A * m.C *
      ∫ r : ℝ, (√m.D / √π * a) * g (√a * r) := by
    unfold current
    congr 1
    apply integral_congr_ae
    filter_upwards [Measure.ae_ne (volume : Measure ℝ) 0] with r hr
    rw [(planar_step_diffusion m.D_pos (sq_pos_of_ne_zero hr) 0).2.2, Real.sqrt_sq_eq_abs]
    dsimp [g]
    rw [mul_pow, Real.sq_sqrt ha.le, ← mul_sub]
    change _ * (a * _) * |r| = _
    dsimp [a]
    field_simp [abs_ne_zero.mpr hr]
  rw [hi, integral_const_mul, Measure.integral_comp_mul_left, abs_of_pos (inv_pos.2 hs),
    smul_eq_mul]
  change _ = m.n * m.F * m.A * m.C * √m.D * √a / √π * ∫ r : ℝ, g r
  field_simp
  linear_combination (m.n * m.F * m.A * m.C * √m.D * ∫ y : ℝ, g y) * (Real.sq_sqrt ha.le).symm

private theorem loading_le_exp (z : ℝ) : loading z ≤ exp z := by
  rw [loading, div_le_iff₀ (by positivity)]
  nlinarith only [Real.exp_pos z, sq_nonneg (exp z), pow_pos (Real.exp_pos z) 3]

private theorem loading_even (z : ℝ) : loading (-z) = loading z := by
  rw [loading, loading, Real.exp_neg]
  have _hp := Real.exp_pos z
  field_simp
  ring

private theorem gaussian_bound {z B : ℝ} (h : z ≤ B) (r : ℝ) :
    loading (z - r ^ 2) ≤ exp B * gauss r := by
  rw [gauss, ← Real.exp_add]
  exact (loading_le_exp _).trans (Real.exp_le_exp.mpr (by linarith))

private theorem gauss_integrable : Integrable gauss := by
  unfold gauss
  simpa using integrable_exp_neg_mul_sq (b := 1) one_pos

private theorem loading_cont : Continuous loading := by
  unfold loading
  exact Real.continuous_exp.div ((continuous_const.add Real.continuous_exp).pow 2)
    fun z => by positivity

private theorem trace_integrable (z : ℝ) : Integrable (fun r : ℝ => loading (z - r ^ 2)) :=
  (gauss_integrable.const_mul (exp z)).mono' (loading_cont.comp (continuous_const.sub
      (continuous_id.pow 2))).aestronglyMeasurable
    (ae_of_all _ fun r => by
      rw [Real.norm_eq_abs, abs_of_pos (loading_pos _)]
      exact gaussian_bound le_rfl r)

private theorem trace_pos (z : ℝ) : 0 < trace loading z :=
  integral_pos_of_integrable_nonneg_ne_zero
    (loading_cont.comp (continuous_const.sub (continuous_id.pow 2))) (trace_integrable z)
    (fun _ => (loading_pos _).le) (x := 0) (loading_pos _).ne'

private theorem trace_cont : Continuous (trace loading) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  apply continuousAt_of_dominated (bound := fun r => exp (z + 1) * gauss r)
  · exact .of_forall fun u => (trace_integrable u).aestronglyMeasurable
  · filter_upwards [gt_mem_nhds (show z < z + 1 by linarith)] with u hu
    exact ae_of_all _ fun r => by
      rw [Real.norm_eq_abs, abs_of_pos (loading_pos _)]
      exact gaussian_bound hu.le r
  · exact gauss_integrable.const_mul _
  · exact ae_of_all _ fun r => (loading_cont.comp (continuous_id.sub continuous_const)).continuousAt

private theorem trace_early_bound (z : ℝ) : trace loading z ≤ exp z * √π := by
  have h := integral_mono (trace_integrable z) (gauss_integrable.const_mul (exp z))
    (gaussian_bound le_rfl)
  have hg : (∫ r : ℝ, gauss r) = √π := by simpa [gauss] using integral_gaussian 1
  simpa only [trace, integral_const_mul, hg] using h

private theorem trace_late_bound {y : ℝ} (hy : 0 < y) : trace loading (y ^ 2) ≤ 4 / y := by
  let g (s : ℝ) := exp (-|s|)
  have hg : (∫ s : ℝ, g s) = 2 := by
    change (∫ s : ℝ, (fun u => exp (-u)) |s|) = 2
    rw [integral_comp_abs (f := fun u : ℝ => exp (-u)), integral_exp_neg_Ioi_zero, mul_one]
  let bound (r : ℝ) := g (y * (r - y))
  have hb : (∫ r : ℝ, bound r) = 2 / y := by
    change (∫ r : ℝ, (fun u => g (y * u)) (r - y)) = _
    rw [integral_sub_right_eq_self (fun u : ℝ => g (y * u)) y, Measure.integral_comp_mul_left,
        abs_of_pos (inv_pos.2 hy),
      smul_eq_mul, hg]
    ring
  have hbi : Integrable bound := Integrable.of_integral_ne_zero (by rw [hb]; positivity)
  have hdom (r : ℝ) (hr : r ∈ Ioi 0) : loading (y ^ 2 - r ^ 2) ≤ bound r := by
    have h (x : ℝ) : loading x ≤ exp (-|x|) := by
      rcases le_or_gt x 0 with hx | hx
      · simpa [abs_of_nonpos hx] using loading_le_exp x
      · simpa [abs_of_pos hx, loading_even] using loading_le_exp (-x)
    apply (h _).trans
    apply Real.exp_le_exp.mpr
    rw [show y ^ 2 - r ^ 2 = -(r - y) * (y + r) by ring, abs_mul, abs_neg,
      abs_of_pos (add_pos hy hr), abs_mul, abs_of_pos hy]
    nlinarith only [mul_nonneg (abs_nonneg (r - y)) (le_of_lt (show 0 < r from hr))]
  have heven : trace loading (y ^ 2) = 2 * ∫ r in Ioi (0 : ℝ), loading (y ^ 2 - r ^ 2) := by
    have h := integral_comp_abs (f := fun r : ℝ => loading (y ^ 2 - r ^ 2))
    simp only [sq_abs] at h
    exact h
  have H := (setIntegral_mono_on (trace_integrable _).integrableOn hbi.integrableOn
    measurableSet_Ioi hdom).trans (setIntegral_le_integral hbi (ae_of_all _ fun _ =>
        (Real.exp_pos _).le))
  rw [heven]
  rw [hb] at H
  calc
    _ ≤ 2 * (2 / y) := mul_le_mul_of_nonneg_left H (by norm_num)
    _ = _ := by ring

/-- The complete forward trace attains its positive maximum at a finite reduced potential. -/
theorem universal_peak_exists : ∃ p : ℝ, 0 < trace loading p ∧ ∀ z, trace loading z ≤
    trace loading p := by
  have h0 := trace_pos 0
  have hpi := Real.sqrt_pos.2 Real.pi_pos
  let L := min 0 (Real.log (trace loading 0 / √π))
  let Y := 4 / trace loading 0
  have hY : 0 < Y := by dsimp [Y]; positivity
  have hL : L ≤ 0 := min_le_left _ _
  have hR : 0 ≤ Y ^ 2 := sq_nonneg _
  obtain ⟨p, _hp, hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (hL.trans hR))
    trace_cont.continuousOn
  have hc := isMaxOn_iff.mp hm 0 ⟨hL, hR⟩
  refine ⟨p, trace_pos p, fun z => ?_⟩
  rcases lt_or_ge z L with hz | hz
  · apply (trace_early_bound z).trans (le_trans _ hc)
    have he := Real.exp_le_exp.mpr (hz.le.trans (min_le_right _ _))
    rw [Real.exp_log (div_pos h0 hpi)] at he
    exact (le_div_iff₀ hpi).mp he
  rcases le_or_gt z (Y ^ 2) with hr | hr
  · exact isMaxOn_iff.mp hm z ⟨hz, hr⟩
  · have hz0 : 0 < z := hR.trans_lt hr
    have hs := Real.sqrt_pos.2 hz0
    have hsq := Real.sq_sqrt hz0.le
    have hys : Y ≤ √z := by nlinarith
    have h := trace_late_bound hs
    rw [hsq] at h
    apply h.trans (le_trans _ hc)
    rw [div_le_iff₀ hs]
    have H := (div_le_iff₀ h0).mp hys
    linarith

private theorem trace_at_zero_lower : (1 : ℝ) / 4 ≤ trace loading 0 := by
  have hl (r : ℝ) (hr : r ∈ Icc (-1 : ℝ) 1) : 1 / 8 ≤ loading (0 - r ^ 2) := by
    have hr2 : r ^ 2 ≤ 1 := by nlinarith [mul_nonneg (sub_nonneg.mpr hr.2) (sub_nonneg.mpr hr.1)]
    let u := exp (0 - r ^ 2)
    have hu : 0 < u := Real.exp_pos _
    have hlo : 1 / 3 ≤ u := by
      have h := Real.exp_le_exp.mpr (show -1 ≤ 0 - r ^ 2 by linarith)
      rw [Real.exp_neg, ← one_div] at h
      exact (one_div_le_one_div_of_le (Real.exp_pos _) Real.exp_one_lt_three.le).trans h
    have hhi : u ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [sq_nonneg r])
    change 1 / 8 ≤ u / (1 + u) ^ 2
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith only [hlo, mul_nonneg hu.le (sub_nonneg.mpr hhi)]
  let W := Icc (-1 : ℝ) 1
  have hi : IntegrableOn (fun _ : ℝ => (1 : ℝ) / 8) W volume :=
    integrableOn_const measure_Icc_lt_top.ne
  calc
    (1 : ℝ) / 4 = ∫ _ in W, (1 : ℝ) / 8 := by
      norm_num [W, setIntegral_const, Real.volume_real_Icc_of_le, smul_eq_mul]
    _ ≤ ∫ r in W, loading (0 - r ^ 2) :=
      setIntegral_mono_on hi (trace_integrable 0).integrableOn measurableSet_Icc hl
    _ ≤ trace loading 0 :=
      setIntegral_le_integral (trace_integrable 0) (ae_of_all _ fun r =>
          (loading_pos (0 - r ^ 2)).le)

/-- An early acquisition window cannot yield the tabulated peak coefficient. -/
theorem truncated_scan_counterexample {z : ℝ} (hz : z ≤ -Real.log 10) :
    trace loading z / √π ≤ 1 / 10 ∧ trace loading z / √π < 0.4463 ∧
    trace loading z < trace loading 0 := by
  have h := Real.exp_le_exp.mpr hz
  rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 10)] at h
  have H := (div_le_iff₀ (Real.sqrt_pos.2 Real.pi_pos)).mpr (trace_early_bound z)
  have hs : √π < 2 := by nlinarith [Real.sq_sqrt Real.pi_pos.le, Real.pi_lt_four]
  have hb : trace loading z ≤ 1 / 10 * √π :=
    (div_le_iff₀ (Real.sqrt_pos.2 Real.pi_pos)).mp (H.trans (by linarith))
  exact ⟨by linarith, by linarith, by linarith only [hs, hb, trace_at_zero_lower]⟩

/-- A dimensionless scan coordinate attaining the peak. -/
def peakCoordinate : ℝ := Classical.choose universal_peak_exists

private theorem peak_max (z : ℝ) : trace loading z ≤ trace loading peakCoordinate :=
  (Classical.choose_spec universal_peak_exists).2 z

/-- Universal dimensionless peak current coefficient. -/
def peakCoefficient := trace loading peakCoordinate / √π

/-- Time at which a linear scan reaches a given coordinate. -/
def scanTime (m : RandlesSevcikModel) (v z : ℝ) := z / (v / thermal m)

private theorem current_at_coordinate (m : RandlesSevcikModel) (b : ℝ → ℝ) {v : ℝ}
    (hv : 0 < v) (z : ℝ) : current m b v (scanTime m v z) = amplitude m v * trace b z := by
  rw [abel_current_similarity m b hv, scanTime, mul_div_cancel₀ _ (div_pos hv (thermal_pos m)).ne']

/-- Exact window condition: the recorded value equals the global peak iff the
window contains a point with maximal dimensionless trace. -/
theorem window_attains_peak_iff (m : RandlesSevcikModel) {v : ℝ} (hv : 0 < v) (W : Set ℝ) :
    (∃ z ∈ W, current m loading v (scanTime m v z) =
      current m loading v (scanTime m v peakCoordinate)) ↔
    ∃ z ∈ W, ∀ u, trace loading u ≤ trace loading z := by
  simp only [current_at_coordinate m loading hv,
    mul_right_inj' (amplitude_pos m hv).ne']
  constructor
  · rintro ⟨z, hz, he⟩
    refine ⟨z, hz, fun u => ?_⟩
    rw [he]
    exact peak_max u
  · rintro ⟨z, hz, hm⟩
    exact ⟨z, hz, le_antisymm (peak_max z) (hm _)⟩

/-- The maximum over all physical times and its exact Randles-Sevcik law.
The product n * sqrt(n) is the three-halves power of the electron number. -/
theorem randles_sevcik_peak_current (m : RandlesSevcikModel) {v : ℝ} (hv : 0 < v) :
    (∀ t, current m loading v t ≤ current m loading v (scanTime m v peakCoordinate)) ∧
    current m loading v (scanTime m v peakCoordinate) =
      peakCoefficient * (m.F * √m.F / (√m.R * √m.T)) *
        (m.n * √m.n) * m.A * √m.D * m.C * √v := by
  rw [current_at_coordinate m loading hv]
  constructor
  · intro t
    rw [abel_current_similarity m loading hv]
    exact mul_le_mul_of_nonneg_left (peak_max _) (amplitude_pos m hv).le
  · simp only [amplitude, thermal, Chemlib.Electrochemistry.NernstEquation.nernstSlope,
      peakCoefficient,
      Real.sqrt_div hv.le, Real.sqrt_div (mul_pos m.R_pos m.T_pos).le,
      Real.sqrt_mul m.R_pos.le, Real.sqrt_mul m.n_pos.le]
    simp only [div_eq_mul_inv, mul_inv, inv_inv]
    ring

/-- Peak currents scale as the square root of the scan rate. -/
theorem peak_current_scan_rate_ratio (m : RandlesSevcikModel) {v w : ℝ} (hv : 0 < v) (hw : 0 < w) :
    current m loading w (scanTime m w peakCoordinate) /
      current m loading v (scanTime m v peakCoordinate) = √(w / v) := by
  rw [(randles_sevcik_peak_current m hw).2, (randles_sevcik_peak_current m hv).2,
    Real.sqrt_div hw.le]
  have hc : 0 < peakCoefficient := div_pos (trace_pos _) (Real.sqrt_pos.2 Real.pi_pos)
  have hn := m.n_pos
  have hF := m.F_pos
  have hR := m.R_pos
  have hT := m.T_pos
  have hA := m.A_pos
  have hD := m.D_pos
  have hC := m.C_pos
  generalize hKdef : peakCoefficient * (m.F * √m.F / (√m.R * √m.T)) * (m.n * √m.n) * m.A *
    √m.D * m.C = K at *
  have hK : K ≠ 0 := by subst K; positivity
  field_simp

/-- The reduced clock keeps increasing after the vertex; the potential reverses. -/
def triangle (s u : ℝ) := if u ≤ s then u else 2 * s - u

/-- Signed loading before and after a scan reversal. -/
def cyclicLoading (s u : ℝ) := if u ≤ s then loading u else -loading (2 * s - u)

private theorem cyclic_occupancy_deriv (s u : ℝ) (h : u ≠ s) :
    HasDerivAt (fun x => occupancy (triangle s x)) (cyclicLoading s u) u := by
  rcases lt_or_gt_of_ne h with hu | hu
  · rw [cyclicLoading, ite_eq_left hu.le]
    apply (occupancy_deriv u).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds hu] with x hx
    simp [triangle, hx.le]
  · rw [cyclicLoading, ite_eq_right hu.not_ge]
    have hd := (occupancy_deriv (2 * s - u)).comp u ((hasDerivAt_id u).const_sub (2 * s))
    apply (hd.congr_deriv (by simp)).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hu] with x hx
    simp [triangle, hx.not_ge]

private theorem cyclic_trace_cont (s : ℝ) : Continuous (trace (cyclicLoading s)) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  apply continuousAt_of_dominated (bound := fun r => exp (z + 1) * gauss r)
  · apply Eventually.of_forall
    intro u
    unfold cyclicLoading
    exact ((loading_cont.measurable.comp (by fun_prop)).ite (by measurability)
      (loading_cont.measurable.comp (by fun_prop)).neg).aestronglyMeasurable
  · filter_upwards [gt_mem_nhds (show z < z + 1 by linarith)] with u hu
    apply ae_of_all
    intro r
    rw [cyclicLoading, Real.norm_eq_abs]
    split_ifs with h
    · rw [abs_of_pos (loading_pos _)]
      exact gaussian_bound hu.le r
    · rw [abs_neg, abs_of_pos (loading_pos _), gauss, ← Real.exp_add]
      exact (loading_le_exp _).trans (Real.exp_le_exp.mpr (by linarith))
  · exact gauss_integrable.const_mul _
  · filter_upwards [Measure.ae_ne (volume : Measure ℝ) (√(z - s)),
      Measure.ae_ne (volume : Measure ℝ) (-√(z - s))] with r h₁ h₂
    have hne : z - r ^ 2 ≠ s := by
      intro he
      have h := Real.sqrt_sq_eq_abs r
      rw [show z - s = r ^ 2 by linarith, h] at h₁ h₂
      rcases le_or_gt 0 r with hr | hr
      · exact h₁ (abs_of_nonneg hr).symm
      · exact h₂ (by rw [abs_of_neg hr, neg_neg])
    have hc : ContinuousAt (cyclicLoading s) (z - r ^ 2) := by
      rcases lt_or_gt_of_ne hne with h | h
      · apply (continuousAt_congr (f := cyclicLoading s) (g := loading) ?_).mpr
          loading_cont.continuousAt
        filter_upwards [gt_mem_nhds h] with u hu
        simp [cyclicLoading, hu.le]
      · have hret : Continuous (fun u : ℝ => -loading (2 * s - u)) :=
          (loading_cont.comp (continuous_const.sub continuous_id)).neg
        apply (continuousAt_congr (f := cyclicLoading s) (g := fun u => -loading (2 *
            s - u)) ?_).mpr
          hret.continuousAt
        filter_upwards [lt_mem_nhds h] with u hu
        simp [cyclicLoading, hu.not_ge]
    exact hc.comp (f := fun u : ℝ => u - r ^ 2) (continuous_id.sub continuous_const).continuousAt

/-- Opposite extrema exist on fixed forward and return windows of a single
triangular sweep, including the complete pre-vertex history. -/
theorem triangular_scan_extrema {a s e : ℝ} (ha : a ≤ s) (he : s ≤ e) :
    (∀ u ≠ s, HasDerivAt (fun x => occupancy (triangle s x)) (cyclicLoading s u) u) ∧
    ∃ p ∈ Icc a s, ∃ q ∈ Icc s e,
      IsMaxOn (trace (cyclicLoading s)) (Icc a s) p ∧
      IsMinOn (trace (cyclicLoading s)) (Icc s e) q := by
  obtain ⟨p, hp, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr ha)
    (cyclic_trace_cont s).continuousOn
  obtain ⟨q, hq, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr he)
    (cyclic_trace_cont s).continuousOn
  exact ⟨cyclic_occupancy_deriv s, p, hp, q, hq, hmax, hmin⟩

/-- Electrode potential along the triangular scan. -/
def cyclicPotential (m : RandlesSevcikModel) (E0 s v t : ℝ) :=
  E0 - thermal m * triangle s (v / thermal m * t)

/-- A single pair of peak coordinates works for every positive scan rate.
The individual potentials and their signed separation have thermal scale RT/(nF). -/
theorem peak_potentials_scan_rate_independent (m : RandlesSevcikModel) (E0 : ℝ)
    {a s e : ℝ} (ha : a ≤ s) (he : s ≤ e) :
    ∃ p ∈ Icc a s, ∃ q ∈ Icc s e, ∀ v > 0,
      IsMaxOn (fun z => current m (cyclicLoading s) v (scanTime m v z)) (Icc a s) p ∧
      IsMinOn (fun z => current m (cyclicLoading s) v (scanTime m v z)) (Icc s e) q ∧
      cyclicPotential m E0 s v (scanTime m v p) = E0 - thermal m * p ∧
      cyclicPotential m E0 s v (scanTime m v q) = E0 - thermal m * (2 * s - q) ∧
      cyclicPotential m E0 s v (scanTime m v q) - cyclicPotential m E0 s v (scanTime m v p) =
        thermal m * (p + q - 2 * s) := by
  obtain ⟨p, hp, q, hq, hm, hn⟩ := (triangular_scan_extrema ha he).2
  refine ⟨p, hp, q, hq, fun v hv => ?_⟩
  have hpot (z : ℝ) : cyclicPotential m E0 s v (scanTime m v z) = E0 - thermal m *
      triangle s z := by
    rw [cyclicPotential, scanTime, mul_div_cancel₀ _ (div_pos hv (thermal_pos m)).ne']
  have hq' : triangle s q = 2 * s - q := by
    rcases eq_or_lt_of_le hq.1 with rfl | h
    · simp [triangle]; ring
    · simp [triangle, h.not_ge]
  simp only [current_at_coordinate m _ hv, hpot, hq', show triangle s p =
      p by simp [triangle, hp.2]]
  exact ⟨isMaxOn_iff.mpr fun z hz => mul_le_mul_of_nonneg_left (isMaxOn_iff.mp hm z hz)
      (amplitude_pos m hv).le,
    isMinOn_iff.mpr fun z hz => mul_le_mul_of_nonneg_left (isMinOn_iff.mp hn z hz)
      (amplitude_pos m hv).le, trivial, trivial, by ring⟩

/-- Charge stored in a reversible monolayer with surface excess G. -/
def surfaceCharge (m : RandlesSevcikModel) (G v t : ℝ) :=
  m.n * m.F * m.A * G * occupancy (v / thermal m * t)

/-- The adsorption current peaks at the midpoint of the transition. -/
theorem adsorption_peak_current (m : RandlesSevcikModel) {G v : ℝ} (hG : 0 < G) (hv : 0 < v) :
    IsMaxOn (deriv (surfaceCharge m G v)) univ 0 ∧
    deriv (surfaceCharge m G v) 0 = m.n * m.F * m.A * G / (4 * thermal m) * v := by
  let a := v / thermal m
  have ha : 0 < a := div_pos hv (thermal_pos m)
  have hd (t : ℝ) : deriv (surfaceCharge m G v) t =
      m.n * m.F * m.A * G * (loading (a * t) * a) := by
    exact ((((occupancy_deriv _).comp t ((hasDerivAt_id t).const_mul a)).const_mul
      (m.n * m.F * m.A * G)).congr_deriv (by simp)).deriv
  have hmax (z : ℝ) : loading z ≤ 1 / 4 := by
    rw [loading, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith only [sq_nonneg (exp z - 1)]
  have hzero : loading 0 = 1 / 4 := by norm_num [loading]
  constructor
  · apply isMaxOn_univ_iff.mpr
    intro t
    rw [hd, hd, mul_zero, hzero]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hmax _) ha.le)
      (mul_pos (mul_pos (mul_pos m.n_pos m.F_pos) m.A_pos) hG).le
  · rw [hd, mul_zero, hzero]
    dsimp [a]
    ring

/-- The ratios at two positive scan rates distinguish diffusion and adsorption
exactly when the two scan rates differ. -/
theorem scan_rate_discrimination (m : RandlesSevcikModel) {G v w : ℝ}
    (hG : 0 < G) (hv : 0 < v) (hw : 0 < w) :
    current m loading w (scanTime m w peakCoordinate) /
      current m loading v (scanTime m v peakCoordinate) =
      deriv (surfaceCharge m G w) 0 / deriv (surfaceCharge m G v) 0 ↔ w = v := by
  rw [peak_current_scan_rate_ratio m hv hw, (adsorption_peak_current m hG hw).2,
    (adsorption_peak_current m hG hv).2]
  have hK : 0 < m.n * m.F * m.A * G / (4 * thermal m) :=
    div_pos (mul_pos (mul_pos (mul_pos m.n_pos m.F_pos) m.A_pos) hG)
      (mul_pos (by norm_num) (thermal_pos m))
  rw [mul_div_mul_left _ _ hK.ne']
  constructor
  · intro h
    have hs := Real.sq_sqrt (div_pos hw hv).le
    rw [h] at hs
    have hx : w / v = 1 := by
      rcases mul_eq_zero.mp (show w / v * (w / v - 1) = 0 by nlinarith) with he | he
      · exact False.elim ((div_pos hw hv).ne' he)
      · linarith
    exact (div_eq_one_iff_eq hv.ne').mp hx
  · rintro rfl
    simp [hv.ne']

/-- The scan model admits positive parameters. -/
theorem RandlesSevcikModel_nonempty : Nonempty RandlesSevcikModel :=
  ⟨{ R := 1, T := 1, F := 1, n := 1, A := 1, D := 1, C := 1,
     R_pos := one_pos, T_pos := one_pos, F_pos := one_pos, n_pos := one_pos,
     A_pos := one_pos, D_pos := one_pos, C_pos := one_pos }⟩

/-- Positive model parameters yield positive thermal voltage and peak currents. -/
theorem RandlesSevcikModel_bridge (m : RandlesSevcikModel) {v G : ℝ} (hv : 0 < v) (hG : 0 < G) :
    0 < thermal m ∧
    0 < current m loading v (scanTime m v peakCoordinate) ∧
    0 < deriv (surfaceCharge m G v) 0 := by
  rw [current_at_coordinate m loading hv, (adsorption_peak_current m hG hv).2]
  exact ⟨thermal_pos m, mul_pos (amplitude_pos m hv) (trace_pos _),
    mul_pos (div_pos (mul_pos (mul_pos (mul_pos m.n_pos m.F_pos) m.A_pos) hG)
      (mul_pos (by norm_num) (thermal_pos m))) hv⟩

end
end FormalChem.Electrochemistry.RandlesSevcik
