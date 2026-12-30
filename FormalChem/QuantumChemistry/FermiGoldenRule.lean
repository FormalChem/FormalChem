module

public import Chemlib.QuantumChemistry.PerturbationSeries

/-!
# First-order transition probabilities and Fermi's golden rule

A perturbation switched on at time zero produces a finite-time line profile.
Its normalization is obtained by integrating a nonnegative Laplace integral
in two orders. The parameter `h` is the reduced Planck constant ℏ.
Energy integration then gives Dirac's continuum rate
(Proc. Roy. Soc. A 114 (1927), 243–265).

## Physical Scope
- Quantities use the units and types declared by this module.
- Positivity and regularity hypotheses mark its admissible regime.
- Equations follow the stated coordinates and constitutive conventions.
- Results cover the finite or asymptotic regime in their hypotheses.
- Behavior outside those hypotheses is not inferred by these results.
-/

@[expose] public section

namespace FormalChem.QuantumChemistry.FermiGoldenRule

noncomputable section

open MeasureTheory Filter Set Real
open scoped Topology

/-- Interaction-picture phase for a final-minus-initial angular frequency. -/
def phase (w s : ℝ) : ℂ := Complex.exp ((w : ℂ) * Complex.I * s)

/-- First-order interaction-picture amplitude for a time-dependent matrix element. -/
def amplitude (h w t : ℝ) (v : ℝ → ℂ) : ℂ :=
  (-Complex.I / h) * ∫ s in 0..t, v s * phase w s

/-- FTC evaluation for a constant matrix element away from resonance. -/
theorem amplitude_off_resonance (h w t : ℝ) (v : ℂ) (hw : w ≠ 0) :
    amplitude h w t (fun _ => v) =
      (-Complex.I / h) * v * ((phase w t - 1) / ((w : ℂ) * Complex.I)) := by
  rw [amplitude, intervalIntegral.integral_const_mul]
  unfold phase
  rw [integral_exp_mul_complex (mul_ne_zero (Complex.ofReal_ne_zero.mpr hw) Complex.I_ne_zero)]
  simp [mul_assoc]

private theorem phase_sub_one_sq (w t : ℝ) :
    ‖phase w t - 1‖ ^ 2 = 4 * sin (w * t / 2) ^ 2 := by
  have he : phase w t = Complex.exp (((w * t : ℝ) : ℂ) * Complex.I) := by
    unfold phase
    push_cast
    congr 1
    ring
  rw [he, Complex.sq_norm, Complex.normSq_sub]
  simp only [Complex.ofReal_mul, Complex.normSq_eq_norm_sq, Complex.norm_exp_mul_I,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_mul, add_zero, neg_zero,
    exp_zero, one_pow, map_one, mul_one, Complex.exp_re, Complex.mul_re, sub_zero,
    Complex.I_re, Complex.I_im, sub_self, one_mul]
  have hc := cos_two_mul (w * t / 2)
  rw [show 2 * (w * t / 2) = w * t by ring] at hc
  nlinarith [sin_sq_add_cos_sq (w * t / 2)]

/-- Finite-time probability away from resonance. -/
theorem probability_off_resonance (h w t : ℝ) (v : ℂ) (hw : w ≠ 0) :
    ‖amplitude h w t (fun _ => v)‖ ^ 2 =
      ‖v‖ ^ 2 / h ^ 2 * (4 * sin (w * t / 2) ^ 2 / w ^ 2) := by
  rw [amplitude_off_resonance _ _ _ _ hw]
  simp only [norm_mul, norm_div, norm_neg, Complex.norm_I, Complex.norm_real,
    Real.norm_eq_abs, mul_pow, div_pow, phase_sub_one_sq, sq_abs, one_pow, mul_one]
  ring

/-- Transition amplitude at exact resonance. -/
theorem amplitude_resonance (h t : ℝ) (v : ℂ) :
    amplitude h 0 t (fun _ => v) = (-Complex.I / h) * (t * v) := by
  simp [amplitude, phase, Complex.real_smul]

/-- Resonant probability grows quadratically in time. -/
theorem probability_resonance (h t : ℝ) (v : ℂ) :
    ‖amplitude h 0 t (fun _ => v)‖ ^ 2 = ‖v‖ ^ 2 * t ^ 2 / h ^ 2 := by
  simp [amplitude, phase, mul_pow, Real.norm_eq_abs, sq_abs]
  ring

/-- The sinc form includes the removable singularity at zero detuning. -/
theorem probability_sinc (h w t : ℝ) (v : ℂ) :
    ‖amplitude h w t (fun _ => v)‖ ^ 2 =
      ‖v‖ ^ 2 * t ^ 2 / h ^ 2 * sinc (w * t / 2) ^ 2 := by
  by_cases hw : w = 0
  · simp [hw, probability_resonance]
  rw [probability_off_resonance _ _ _ _ hw]
  by_cases ht : t = 0
  · simp [ht]
  rw [sinc_of_ne_zero (div_ne_zero (mul_ne_zero hw ht) two_ne_zero)]
  ring_nf
  field_simp

/-- Transition probability is continuous in the frequency offset. -/
theorem probability_continuous (h t : ℝ) (v : ℂ) :
    Continuous (fun w => ‖amplitude h w t (fun _ => v)‖ ^ 2) := by
  simp_rw [probability_sinc]
  exact continuous_const.mul ((continuous_sinc.comp
    ((continuous_id.mul_const t).div_const 2)).pow 2)

/-- The perturbation block acting on the unperturbed reference state gives the
matrix element used in the time-dependent transition. -/
theorem model_transition_probability {n : ℕ} (M :
    Chemlib.QuantumChemistry.PerturbationSeries.PerturbationModel n)
    (i : Fin n) (h t : ℝ) :
    ‖amplitude h ((M.level i - M.base) / h) t (fun _ => M.rows 0 i)‖ ^ 2 =
      ‖M.coupling i‖ ^ 2 * t ^ 2 / h ^ 2 *
        sinc (((M.level i - M.base) / h) * t / 2) ^ 2 := by
  rw [M.rows_zero, probability_sinc]

/-- The two coherent amplitudes of a cosine drive have detunings `w - drive`
(absorption) and `w + drive` (stimulated emission). -/
theorem harmonic_amplitude (h w drive t : ℝ) (v : ℂ) :
    amplitude h w t (fun s => 2 * v * (cos (drive * s) : ℝ)) =
      amplitude h (w - drive) t (fun _ => v) + amplitude h (w + drive) t (fun _ => v) := by
  have split (s : ℝ) : 2 * v * (cos (drive * s) : ℝ) * phase w s =
      v * phase (w - drive) s + v * phase (w + drive) s := by
    simp only [phase, Complex.ofReal_cos, Complex.cos, Complex.ofReal_mul, Complex.ofReal_sub,
      Complex.ofReal_add]
    rw [show ((w : ℂ) - drive) * Complex.I * s =
      -(drive * (s : ℂ) * Complex.I) + (w : ℂ) * Complex.I * s by ring,
      show ((w : ℂ) + drive) * Complex.I * s =
      drive * (s : ℂ) * Complex.I + (w : ℂ) * Complex.I * s by ring]
    simp only [Complex.exp_add]
    ring_nf
  simp only [amplitude, split]
  rw [intervalIntegral.integral_add, mul_add]
  all_goals exact Continuous.intervalIntegrable (by unfold phase; fun_prop) _ _

/-- Auxiliary Laplace integral. Integrating in s gives sinc(x) ^ 2, while
integrating in x gives the derivative of arctan(s). -/
private def laplace (s x : ℝ) := 4 * s * (exp (-(2 * s) * x) * sin x ^ 2)

private theorem laplace_frequency {x : ℝ} (hx : 0 < x) :
    ∫ s in Ioi 0, laplace s x = sinc x ^ 2 := by
  have hm := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 2) (by norm_num) (r := 2 * x)
    (by positivity : 0 < 2 * x)
  norm_num [Real.Gamma_add_one] at hm
  calc
    _ = (4 * sin x ^ 2) * ∫ s in Ioi 0, s * exp (-(2 * x * s)) := by
      rw [← integral_const_mul]
      congr 1
      funext s
      unfold laplace
      ring_nf
    _ = _ := by rw [hm, sinc_of_ne_zero hx.ne']; ring

private theorem laplace_time {s : ℝ} (hs : 0 < s) :
    ∫ x in Ioi 0, laplace s x = (1 + s ^ 2)⁻¹ := by
  let z : ℂ := ⟨-(2 * s), 2⟩
  have hz : z.re < 0 := by dsimp [z]; linarith
  have hzint := integrableOn_exp_mul_complex_Ioi hz 0
  have hr (x : ℝ) : (Complex.exp (z * x)).re = exp (-(2 * s) * x) * cos (2 * x) := by
    simp [Complex.exp_re, Complex.mul_re, Complex.mul_im, z]
  have he : -(2 * s) < 0 := by linarith
  calc
    _ = (2 * s) * ((∫ x in Ioi 0, exp (-(2 * s) * x)) -
        ∫ x : ℝ in Ioi 0, RCLike.re (Complex.exp (z * x))) := by
      rw [← integral_sub (integrableOn_exp_mul_Ioi he 0) hzint.re, ← integral_const_mul]
      congr 1
      funext x
      rw [RCLike.re_to_complex, hr, cos_two_mul]
      unfold laplace
      linear_combination (4 * s * exp (-(2 * s) * x)) * (sin_sq_add_cos_sq x)
    _ = _ := by
      rw [integral_re hzint, RCLike.re_to_complex,
        integral_exp_mul_complex_Ioi hz, integral_exp_mul_Ioi he]
      simp [Complex.div_re, Complex.normSq_apply, z]
      field_simp
      ring

/-- Absolute normalization of the real-line sinc-squared profile. -/
theorem integral_sinc_sq : (∫ x : ℝ, sinc x ^ 2) = π := by
  let m := volume.restrict (Ioi (0 : ℝ))
  have ha : ∀ᵐ x : ℝ ∂m, 0 < x := ae_restrict_mem measurableSet_Ioi
  have hi : Integrable (Function.uncurry laplace) (m.prod m) := by
    apply (integrable_prod_iff (Continuous.aestronglyMeasurable
      (by unfold Function.uncurry laplace; fun_prop))).2
    constructor
    · filter_upwards [ha] with s hs
      exact Integrable.of_integral_ne_zero (by
        change (∫ x in Ioi 0, laplace s x) ≠ 0
        rw [laplace_time hs]
        positivity)
    · apply integrable_inv_one_add_sq.integrableOn.congr
      filter_upwards [ha] with s hs
      rw [← laplace_time hs]
      apply integral_congr_ae
      filter_upwards with x
      exact (Real.norm_of_nonneg (by unfold laplace; positivity)).symm
  have half : (∫ x : ℝ in Ioi 0, sinc x ^ 2) = π / 2 := calc
    _ = ∫ x, ∫ s, laplace s x ∂m ∂m := integral_congr_ae (ha.mono fun x hx =>
      (laplace_frequency hx).symm)
    _ = ∫ s, ∫ x, laplace s x ∂m ∂m := (integral_integral_swap hi).symm
    _ = ∫ s : ℝ in Ioi 0, (1 + s ^ 2)⁻¹ := integral_congr_ae (ha.mono fun _ => laplace_time)
    _ = _ := by simp
  have even (x : ℝ) : sinc |x| = sinc x := by
    rcases le_total 0 x with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, sinc_neg]
  calc
    _ = 2 * ∫ x in Ioi 0, sinc x ^ 2 := by
      simpa only [even] using (integral_comp_abs (f := fun x => sinc x ^ 2))
    _ = _ := by rw [half]; ring

/-- Normalized finite-time kernel in angular frequency, continuously extended at zero. -/
def kernel (t x : ℝ) := t / (2 * π) * sinc (t / 2 * x) ^ 2

/-- The finite-time kernel is nonnegative. -/
theorem kernel_nonneg {t : ℝ} (ht : 0 ≤ t) (x : ℝ) : 0 ≤ kernel t x := by
  unfold kernel
  positivity

/-- Kernel formula away from zero frequency. -/
theorem kernel_off_resonance {t x : ℝ} (ht : 0 < t) (hx : x ≠ 0) :
    kernel t x = 2 * sin (t / 2 * x) ^ 2 / (π * t * x ^ 2) := by
  rw [kernel, sinc_of_ne_zero (mul_ne_zero (div_ne_zero ht.ne' two_ne_zero) hx)]
  field_simp

/-- Elementary inverse-square envelope of the sidelobes. -/
theorem kernel_tail_bound {t x : ℝ} (ht : 0 < t) (hx : x ≠ 0) :
    kernel t x ≤ 2 / (π * t * x ^ 2) := by
  rw [kernel_off_resonance ht hx]
  gcongr
  nlinarith [sin_sq_add_cos_sq (t / 2 * x), sq_nonneg (cos (t / 2 * x))]

/-- The transition kernel integrates to one. -/
theorem kernel_unit_mass {t : ℝ} (ht : 0 < t) : ∫ x, kernel t x = 1 := by
  unfold kernel
  rw [integral_const_mul, Measure.integral_comp_mul_left (fun u => sinc u ^ 2),
    integral_sinc_sq, abs_of_pos (by positivity), smul_eq_mul]
  field_simp

private theorem kernel_integrable {t : ℝ} (ht : 0 < t) : Integrable (kernel t) :=
  Integrable.of_integral_ne_zero (by rw [kernel_unit_mass ht]; norm_num)

/-- A rescaled Cauchy density majorizes the inverse-square envelope on the tails. -/
theorem kernel_tail_mass_le {d t : ℝ} (hd : 0 < d) (ht : 0 < t) :
    (∫ x in {x : ℝ | d ≤ |x|}, kernel t x) ≤ 4 / (t * d) := by
  let C := 4 / (π * t * d ^ 2)
  have _hC : 0 ≤ C := by dsimp [C]; positivity
  have hi := (integrable_inv_one_add_mul_sq (inv_ne_zero hd.ne')).const_mul C
  calc
    _ ≤ ∫ x in {x : ℝ | d ≤ |x|}, C * (1 + (d⁻¹ * x) ^ 2)⁻¹ := by
      apply setIntegral_mono_on (kernel_integrable ht).integrableOn hi.integrableOn
        (isClosed_le continuous_const continuous_abs).measurableSet
      intro x (hx : d ≤ |x|)
      have hn : x ≠ 0 := abs_pos.mp (hd.trans_le hx)
      have hs : d ^ 2 ≤ x ^ 2 := by simpa using pow_le_pow_left₀ hd.le hx 2
      apply (kernel_tail_bound ht hn).trans
      dsimp [C]
      have hp : 0 < 1 + (d⁻¹ * x) ^ 2 := by positivity
      rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) hp]
      field_simp
      nlinarith
    _ ≤ ∫ x : ℝ, C * (1 + (d⁻¹ * x) ^ 2)⁻¹ :=
      setIntegral_le_integral hi (ae_of_all _ (fun _ => by dsimp; positivity))
    _ = _ := by
      rw [integral_const_mul, integral_univ_inv_one_add_mul_sq, abs_of_pos (inv_pos.mpr hd)]
      dsimp [C]
      field_simp

/-- The kernel tail vanishes at long times. -/
theorem kernel_tail_tendsto {d : ℝ} (hd : 0 < d) :
    Tendsto (fun t => ∫ x in {x : ℝ | d ≤ |x|}, kernel t x) atTop (𝓝 0) := by
  apply squeeze_zero' (eventually_gt_atTop (0 : ℝ) |>.mono fun t ht =>
    integral_nonneg (kernel_nonneg ht.le))
    (eventually_gt_atTop (0 : ℝ) |>.mono fun t ht => kernel_tail_mass_le hd ht)
  exact tendsto_const_nhds.div_atTop (tendsto_id.atTop_mul_const hd)

/-- Change variables from detuning to the time-independent sinc profile. -/
private theorem kernel_rescale {t : ℝ} (ht : 0 < t) (g : ℝ → ℝ) :
    (∫ x, kernel t x * g x) = (1 / π) * ∫ u, sinc u ^ 2 * g (2 * u / t) := by
  let f (u : ℝ) := sinc u ^ 2 * g (2 * u / t)
  calc
    _ = t / (2 * π) * ∫ x, f (t / 2 * x) := by
      rw [← integral_const_mul]
      congr 1
      funext x
      simp only [kernel, f, mul_assoc, show 2 * (t / 2 * x) / t = x by field_simp]
    _ = _ := by
      rw [Measure.integral_comp_mul_left, abs_of_pos (by positivity), smul_eq_mul]
      dsimp [f]
      field_simp

/-- Weak convergence against bounded measurable profiles continuous at resonance. -/
theorem kernel_tendsto_delta {g : ℝ → ℝ} (hg : AEStronglyMeasurable g) (hc : ContinuousAt g 0)
    {B : ℝ} (hb : ∀ x, |g x| ≤ B) :
    Tendsto (fun t => ∫ x, kernel t x * g x) atTop (𝓝 (g 0)) := by
  have hi : Integrable (fun u : ℝ => sinc u ^ 2) :=
    Integrable.of_integral_ne_zero (integral_sinc_sq ▸ pi_ne_zero)
  have hlim : Tendsto (fun t : ℝ => ∫ u : ℝ, sinc u ^ 2 * g (2 * u / t)) atTop
      (𝓝 (∫ u : ℝ, sinc u ^ 2 * g 0)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun u => sinc u ^ 2 * B)
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      have hs := hg.comp_quasiMeasurePreserving (Measure.quasiMeasurePreserving_smul volume
        (div_ne_zero (by norm_num : (2 : ℝ) ≠ 0) ht.ne'))
      have hm : AEStronglyMeasurable (fun u : ℝ => sinc u ^ 2 * g ((2 / t) * u)) :=
        (continuous_sinc.pow 2).aestronglyMeasurable.mul hs
      simpa only [div_mul_eq_mul_div] using hm
    · filter_upwards with t
      filter_upwards with u
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
      exact mul_le_mul_of_nonneg_left (hb _) (sq_nonneg _)
    · exact hi.mul_const B
    · filter_upwards with u
      exact tendsto_const_nhds.mul (hc.tendsto.comp (tendsto_const_nhds.div_atTop tendsto_id))
  have h := hlim.const_mul (1 / π)
  rw [integral_mul_const, integral_sinc_sq, ← mul_assoc, one_div, inv_mul_cancel₀ pi_ne_zero,
    one_mul] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  simpa only [one_div] using (kernel_rescale ht g).symm

/-- Total first-order probability integrated against the continuum density per unit energy. -/
def continuumProbability (h initial t : ℝ) (v : ℝ → ℂ) (density : ℝ → ℝ) : ℝ :=
  ∫ E, ‖amplitude h ((E - initial) / h) t (fun _ => v E)‖ ^ 2 * density E

/-- The Jacobian dE = h dw converts the angular-frequency kernel into the
energy rate. Only the combined spectral weight needs a global bound. -/
theorem golden_rule {h : ℝ} (hh : 0 < h) (initial : ℝ) (v : ℝ → ℂ) (density : ℝ → ℝ)
    (hm : AEStronglyMeasurable (fun E => ‖v E‖ ^ 2 * density E))
    (hv : ContinuousAt (fun E => ‖v E‖ ^ 2) initial) (hd : ContinuousAt density initial)
    {B : ℝ} (hb : ∀ E, |‖v E‖ ^ 2 * density E| ≤ B) :
    Tendsto (fun t => continuumProbability h initial t v density / t) atTop
      (𝓝 (2 * π / h * ‖v initial‖ ^ 2 * density initial)) := by
  let g (x : ℝ) := ‖v (initial + h * x)‖ ^ 2 * density (initial + h * x)
  have hc : ContinuousAt g 0 := by
    have ha : Tendsto (fun x : ℝ => initial + h * x) (𝓝 0) (𝓝 initial) := by
      simpa using (show Continuous (fun x : ℝ => initial + h * x) by fun_prop).tendsto 0
    simpa [ContinuousAt, g, Function.comp_def] using (hv.mul hd).tendsto.comp ha
  have hm' : AEStronglyMeasurable g := hm.comp_quasiMeasurePreserving
    ((quasiMeasurePreserving_add_left volume initial).comp
      (Measure.quasiMeasurePreserving_smul volume hh.ne'))
  have limit := (kernel_tendsto_delta hm' hc
    (fun x => hb (initial + h * x))).const_mul (2 * π / h)
  have hg0 : g 0 = ‖v initial‖ ^ 2 * density initial := by simp [g]
  rw [hg0, ← mul_assoc] at limit
  apply limit.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  let f (E : ℝ) := ‖amplitude h ((E - initial) / h) t (fun _ => v E)‖ ^ 2 * density E
  have jac : (∫ E, f E) = h * ∫ x : ℝ, f (initial + h * x) := by
    rw [Measure.integral_comp_mul_left (fun y => f (initial + y)), integral_add_left_eq_self,
      abs_of_pos (inv_pos.mpr hh), smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hh.ne', one_mul]
  change (2 * π / h) * (∫ x, kernel t x * g x) = (∫ E, f E) / t
  rw [jac, ← integral_const_mul, mul_div_assoc h, ← MeasureTheory.integral_div,
    ← integral_const_mul]
  congr 1
  funext x
  simp only [f, probability_sinc, g, kernel, add_sub_cancel_left, mul_div_cancel_left₀ _ hh.ne']
  rw [show t / 2 * x = x * t / 2 by ring]
  field_simp

end
end FormalChem.QuantumChemistry.FermiGoldenRule
