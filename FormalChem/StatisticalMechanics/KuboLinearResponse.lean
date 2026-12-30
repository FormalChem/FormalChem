module

public import Mathlib.MeasureTheory.Function.L2Space
public import Chemlib.StatisticalMechanics.BrownianLangevin

/-! # Classical Kubo response

Time differences are observation time minus perturbation time. The Fourier convention
is exp(+iωt), so the imaginary part of a passive Debye susceptibility is positive
at positive frequency. All time and frequency integrals use Lebesgue measure.

## Physical Scope
- Quantities use the units and types declared by this module.
- Positivity and regularity hypotheses mark its admissible regime.
- Equations follow the stated coordinates and constitutive conventions.
- Results cover the finite or asymptotic regime in their hypotheses.
- Behavior outside those hypotheses is not inferred by these results.
-/

@[expose] public section

namespace FormalChem.StatisticalMechanics.KuboLinearResponse

open Chemlib.StatisticalMechanics
open MeasureTheory Set Filter Real
open scoped Topology ComplexConjugate
noncomputable section

/-- Extend a positive-lag response kernel by zero before the perturbation. -/
def retarded (k : ℝ → ℝ) : ℝ → ℝ := (Ici 0).indicator k

/-- The retarded kernel vanishes before the perturbation. -/
theorem retarded_before (k : ℝ → ℝ) {t : ℝ} (ht : t < 0) : retarded k t = 0 :=
  indicator_of_notMem (not_le.mpr ht) _

/-- Response in lag coordinates. -/
def response (k f : ℝ → ℝ) (t : ℝ) := ∫ u in Ici 0, k u * f (t - u)

/-- Response as an integral over past times. -/
theorem response_history (k f : ℝ → ℝ) (t : ℝ) :
    response k f t = ∫ s in Iic t, retarded k (t - s) * f s := by
  unfold response
  rw [← integral_indicator measurableSet_Ici, ← integral_indicator measurableSet_Iic,
    ← integral_sub_left_eq_self ((Ici 0).indicator (fun u => k u * f (t-u))) volume t]
  apply integral_congr_ae
  filter_upwards with s
  by_cases hs : s ≤ t <;> simp [retarded, indicator, hs, sub_nonneg, sub_sub_cancel]

/-- Linearity of the response to forcing. -/
theorem response_linear (k f g : ℝ → ℝ) (a b t : ℝ)
    (hf : IntegrableOn (fun u => k u * f (t - u)) (Ici 0))
    (hg : IntegrableOn (fun u => k u * g (t - u)) (Ici 0)) :
    response k (fun s => a * f s + b * g s) t = a * response k f t + b * response k g t := by
  unfold response
  simp_rw [show ∀ u, k u * (a * f (t-u) + b * g (t-u)) =
    a * (k u * f (t-u)) + b * (k u * g (t-u)) from fun _ => by ring]
  rw [integral_add (hf.const_mul a) (hg.const_mul b), integral_const_mul, integral_const_mul]

/-- The response depends only on past and present forcing. -/
theorem response_causal (k f g : ℝ → ℝ) (t : ℝ) (h : EqOn f g (Iic t)) :
    response k f t = response k g t := by
  rw [response_history, response_history]
  exact setIntegral_congr_fun measurableSet_Iic fun s hs => by rw [h hs]

/-- Time translations commute with response. -/
theorem response_translate (k f : ℝ → ℝ) (a t : ℝ) :
    response k (fun s => f (s-a)) t = response k f (t-a) := by
  unfold response
  simp_rw [sub_right_comm t _ a]

/-- Constant field switched off at zero. -/
def stepOff (a : ℝ) : ℝ → ℝ := (Iic 0).indicator (fun _ => a)

/-- Relaxation after switching off the field. -/
def relaxation (k : ℝ → ℝ) (t : ℝ) := ∫ u in Ioi t, k u

/-- Step response expressed through relaxation. -/
theorem response_step (k : ℝ → ℝ) (a : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    response k (stepOff a) t = a * relaxation k t := by
  unfold response relaxation
  have h (u : ℝ) : k u * stepOff a (t-u) = (Ici t).indicator (fun x => a * k x) u := by
    by_cases hu : t ≤ u <;> simp [stepOff, indicator, hu, mul_comm]
  simp_rw [h]
  rw [setIntegral_indicator measurableSet_Ici, inter_eq_right.mpr (Ici_subset_Ici.mpr ht),
    integral_Ici_eq_integral_Ioi, integral_const_mul]

/-- Time derivative of the relaxation integral. -/
theorem relaxation_derivative {k : ℝ → ℝ} (hi : IntegrableOn k (Ioi 0))
    {t : ℝ} (ht : 0 < t) (hk : ContinuousAt k t) : HasDerivAt (relaxation k) (-k t) t := by
  have hd := intervalIntegral.integral_hasDerivAt_right
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le).mpr (hi.mono_set Ioc_subset_Ioi_self))
    ⟨Ioi 0, Ioi_mem_nhds ht, hi.aestronglyMeasurable⟩ hk
  apply (hd.const_sub (relaxation k 0)).congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds ht] with x hx
  have := intervalIntegral.integral_Ioi_sub_Ioi hi hx.le
  unfold relaxation
  linarith

/-- At switch-off the tail has a right derivative under right continuity. -/
theorem relaxation_derivative_at_switch {k : ℝ → ℝ} (hi : IntegrableOn k (Ioi 0))
    (hk : ContinuousWithinAt k (Ioi 0) 0) :
    HasDerivWithinAt (relaxation k) (-k 0) (Ici 0) 0 := by
  have hd := intervalIntegral.integral_hasDerivWithinAt_right (s := Ici 0)
    (a := 0) IntervalIntegrable.refl ⟨Ioi 0, self_mem_nhdsWithin, hi.aestronglyMeasurable⟩ hk
  apply (hd.const_sub (relaxation k 0)).congr_of_mem _ (mem_Ici.mpr le_rfl)
  intro x hx
  have h := intervalIntegral.integral_Ioi_sub_Ioi hi (mem_Ici.mp hx)
  unfold relaxation
  linarith

/-- Connected equilibrium correlation of two observables evaluated at lag t and at zero. -/
@[nolint unusedArguments]
def equilibriumCorrelation {X : Type*} [MeasurableSpace X] (P : Measure X)
    [IsProbabilityMeasure P] (B : ℝ → X → ℝ) (A : X → ℝ) (t : ℝ) :=
  ∫ x, (B t x - ∫ y, B t y ∂P) * (A x - ∫ y, A y ∂P) ∂P

/-- Inverse thermal energy. -/
def inverseTemperature (kB T : ℝ) := (kB * T)⁻¹

/-- Inverse temperature is positive. -/
theorem inverseTemperature_pos {kB T : ℝ} (hk : 0 < kB) (hT : 0 < T) :
    0 < inverseTemperature kB T := inv_pos.mpr (mul_pos hk hT)

/-- The input to classical FDT is the derivative of the connected equilibrium correlation
on positive lags. The two-sided derivative at zero need not exist. -/
structure ClassicalCorrelation where
  /-- Inverse temperature. -/
  beta : ℝ
  /-- Positive inverse temperature. -/
  beta_pos : 0 < beta
  /-- Equilibrium correlation. -/
  corr : ℝ → ℝ
  /-- Time derivative of the correlation. -/
  slope : ℝ → ℝ
  /-- Continuity from time zero. -/
  continuous : ContinuousOn corr (Ici 0)
  /-- Derivative at positive times. -/
  derivative : ∀ t > 0, HasDerivAt corr (slope t) t
  /-- Decay at long times. -/
  decay : Tendsto corr atTop (𝓝 0)
  /-- Integrability of the derivative. -/
  integrableSlope : IntegrableOn slope (Ioi 0)

/-- Retarded kernel from a classical correlation. -/
def classicalKernel (c : ClassicalCorrelation) : ℝ → ℝ :=
  retarded (fun t => -c.beta * c.slope t)

/-- Classical fluctuation–dissipation identity. -/
theorem classical_fdt (c : ClassicalCorrelation) {t : ℝ} (ht : 0 < t) :
    classicalKernel c t = -c.beta * deriv c.corr t := by
  simp [classicalKernel, retarded, ht.le, (c.derivative t ht).deriv]

/-- Relaxation in terms of equilibrium correlation. -/
theorem classical_relaxation (c : ClassicalCorrelation) {t : ℝ} (ht : 0 ≤ t) :
    relaxation (classicalKernel c) t = c.beta * c.corr t := by
  have h := integral_Ioi_of_hasDerivAt_of_tendsto
    ((c.continuous t ht).mono (Ici_subset_Ici.mpr ht))
    (fun x (hx : t < x) => c.derivative x (ht.trans_lt hx))
    (c.integrableSlope.mono_set (Ioi_subset_Ioi ht)) c.decay
  unfold relaxation
  rw [setIntegral_congr_fun measurableSet_Ioi (g := fun x => -c.beta * c.slope x)
    (fun x (hx : t < x) => by simp [classicalKernel, retarded, ht.trans hx.le]), integral_const_mul,
      h]
  ring

/-- Static susceptibility from the initial correlation. -/
theorem static_susceptibility (c : ClassicalCorrelation) :
    (∫ t in Ioi 0, classicalKernel c t) = c.beta * c.corr 0 :=
  classical_relaxation c le_rfl

/-- Onsager regression after switch-off. -/
theorem onsager_regression (c : ClassicalCorrelation) (a : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    response (classicalKernel c) (stepOff a) t = c.beta * a * c.corr t := by
  rw [response_step _ _ ht, classical_relaxation c ht]
  ring

/-- Normalized relaxation follows normalized correlation. -/
theorem normalized_regression (c : ClassicalCorrelation) {a t : ℝ} (ht : 0 ≤ t)
    (ha : a ≠ 0) (hc : c.corr 0 ≠ 0) :
    response (classicalKernel c) (stepOff a) t / response (classicalKernel c) (stepOff a) 0 =
      c.corr t / c.corr 0 := by
  rw [onsager_regression c a ht, onsager_regression c a le_rfl]
  field_simp [c.beta_pos.ne', ha, hc]


section Stationarity

variable {X : Type*} [MeasurableSpace X] (P : Measure X)
  (B A : ℝ → Lp ℝ 2 P) (V : Lp ℝ 2 P) (c : ClassicalCorrelation)

/-- For centered stationary observables, differentiating in the earlier time gives
the negative lag derivative. Mean-square differentiability of A suffices because
pairing with B is continuous on the equilibrium L² space. -/
theorem stationary_flux_response
    (hstat : ∀ t s, inner ℝ (B t) (A s) = c.corr (t - s))
    (hvel : HasDerivAt A V 0) {t : ℝ} (ht : 0 < t) :
    classicalKernel c t = c.beta * ∫ x, B t x * V x ∂P := by
  have hd := (innerSL ℝ (B t)).hasFDerivAt.comp_hasDerivAt 0 hvel
  change HasDerivAt (fun s => inner ℝ (B t) (A s)) (inner ℝ (B t) V) 0 at hd
  simp_rw [hstat] at hd
  have hlag : HasDerivAt (fun s : ℝ => c.corr (t-s)) (-c.slope t) 0 := by
    have h := (show HasDerivAt c.corr (c.slope t) (t-0) by simpa using c.derivative t ht).comp
      0 ((hasDerivAt_id (0 : ℝ)).const_sub t)
    simpa [Function.comp_def] using h
  have h := hd.unique hlag
  rw [L2.inner_def] at h
  simp_rw [Real.inner_apply] at h
  rw [h]
  simp [classicalKernel, retarded, ht.le]

/-- Average the microscopic impulse over both the perturbation history and the
equilibrium ensemble. Fubini and stationarity give the macroscopic convolution. -/
theorem equilibrium_history_response [IsProbabilityMeasure P] (f : ℝ → ℝ) (t : ℝ)
    (hstat : ∀ u s, inner ℝ (B u) (A s) = c.corr (u - s))
    (hvel : HasDerivAt A V 0)
    (hi : Integrable (fun z : X × ℝ => c.beta * (B z.2 z.1 * V z.1) * f (t-z.2))
      (P.prod (volume.restrict (Ioi 0)))) :
    (∫ x, ∫ u in Ioi 0, c.beta * (B u x * V x) * f (t-u) ∂volume ∂P) =
      response (classicalKernel c) f t := by
  rw [integral_integral_swap hi]
  unfold response
  rw [integral_Ici_eq_integral_Ioi]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro u hu
  dsimp only
  rw [integral_mul_const, integral_const_mul, stationary_flux_response P B A V c hstat hvel hu]

end Stationarity

/-- After switch-off the observable evolves freely from a Gibbs preparation with
energy shift −εaA. The denominator normalizes the perturbed probability. -/
def gibbsPreparedMean {X : Type*} [MeasurableSpace X] (P : Measure X)
    (B A : X → ℝ) (q e : ℝ) :=
  (∫ x, B x * exp (e * (q * A x)) ∂P) / ∫ x, exp (e * (q * A x)) ∂P

private theorem gibbsMoment_derivative {X : Type*} [Finite X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (P : Measure X) [IsProbabilityMeasure P] (B Q : X → ℝ) :
    HasDerivAt (fun e => ∫ x, B x * exp (e * Q x) ∂P) (∫ x, B x * Q x ∂P) 0 := by
  let := Fintype.ofFinite X
  simp_rw [integral_fintype (Integrable.of_finite), smul_eq_mul]
  apply HasDerivAt.fun_sum
  intro x _
  simpa using ((((hasDerivAt_id (0 : ℝ)).mul_const (Q x)).exp.const_mul (B x)).const_mul
    (P.real {x}))

-- The Gibbs response theorems retain the finite enumeration used by their callers.
set_option linter.unusedFintypeInType false in
/-- Derivative of the Gibbs-prepared mean at zero perturbation. -/
theorem gibbs_step_derivative {X : Type*} [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (P : Measure X) [IsProbabilityMeasure P]
    (B : ℝ → X → ℝ) (A : X → ℝ) (q t : ℝ) :
    HasDerivAt (gibbsPreparedMean P (B t) A q) (q * equilibriumCorrelation P B A t) 0 := by
  have hn := gibbsMoment_derivative P (B t) (fun x => q * A x)
  have hd := gibbsMoment_derivative P (fun _ => 1) (fun x => q * A x)
  simp only [one_mul] at hd
  have hz : (∫ x, exp (0 * (q * A x)) ∂P) ≠ 0 := by simp
  apply (hn.div hd hz).congr_deriv
  simp only [zero_mul, exp_zero, mul_one, integral_const, probReal_univ, one_smul,
    one_pow, div_one]
  unfold equilibriumCorrelation
  simp_rw [sub_mul, mul_sub]
  simp only [integral_sub Integrable.of_finite Integrable.of_finite, integral_mul_const,
    integral_const_mul, integral_const, probReal_univ, one_smul]
  simp_rw [show ∀ x, B t x * (q * A x) = q * (B t x * A x) from fun _ => by ring]
  rw [integral_const_mul]
  ring

set_option linter.unusedFintypeInType false in
/-- Identify the retarded step response with the field derivative of a normalized
Gibbs expectation whenever the equilibrium correlation has the stated decay. -/
theorem gibbs_step_response {X : Type*} [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (P : Measure X) [IsProbabilityMeasure P]
    (B : ℝ → X → ℝ) (A : X → ℝ) (c : ClassicalCorrelation)
    (h : c.corr = equilibriumCorrelation P B A) (a : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (gibbsPreparedMean P (B t) A (c.beta * a))
      (response (classicalKernel c) (stepOff a) t) 0 := by
  rw [onsager_regression c a ht, h]
  exact gibbs_step_derivative P B A _ _

private def phase (w t : ℝ) := Complex.exp ((w * t : ℝ) * Complex.I)

/-- One-sided Fourier transform of the response kernel. -/
@[no_expose] def susceptibility (k : ℝ → ℝ) (w : ℝ) : ℂ :=
  ∫ t in Ioi 0, phase w t * (k t : ℂ)

/-- Fourier transform of the correlation function. -/
@[no_expose] def powerSpectrum (C : ℝ → ℝ) (w : ℝ) : ℂ := ∫ t, phase w t * (C t : ℂ)

private theorem phase_neg (w t : ℝ) : phase (-w) t = conj (phase w t) := by
  simp [phase, ← Complex.exp_conj]

private theorem phase_integrable {f : ℝ → ℝ} {m : Measure ℝ} (hf : Integrable f m) (w : ℝ) :
    Integrable (fun t => phase w t * (f t : ℂ)) m := by
  apply hf.ofReal.bdd_mul (c := 1)
  · exact (show Continuous (phase w) by unfold phase; fun_prop).aestronglyMeasurable
  · exact ae_of_all _ fun t => (Complex.norm_exp_ofReal_mul_I _).le

/-- Zero-frequency susceptibility. -/
theorem susceptibility_zero (k : ℝ → ℝ) :
    susceptibility k 0 = (relaxation k 0 : ℂ) := by
  simp [susceptibility, phase, relaxation, integral_complex_ofReal]

/-- Conjugate symmetry of susceptibility. -/
theorem susceptibility_hermitian (k : ℝ → ℝ) (w : ℝ) :
    susceptibility k (-w) = conj (susceptibility k w) := by
  unfold susceptibility
  rw [← integral_conj]
  simp [phase_neg]

/-- Parity of the real and imaginary parts. -/
theorem susceptibility_parity (k : ℝ → ℝ) (w : ℝ) :
    (susceptibility k (-w)).re = (susceptibility k w).re ∧
    (susceptibility k (-w)).im = -(susceptibility k w).im := by
  simp [susceptibility_hermitian]

/-- Cosine transform for the real component. -/
theorem susceptibility_real {k : ℝ → ℝ} (hk : IntegrableOn k (Ioi 0)) (w : ℝ) :
    (susceptibility k w).re = ∫ t in Ioi 0, cos (w*t) * k t := by
  simpa [susceptibility, phase, ← Complex.ofReal_mul, Complex.exp_ofReal_mul_I_re] using
    (integral_re (phase_integrable hk w)).symm

/-- Sine transform for the imaginary component. -/
theorem susceptibility_imag {k : ℝ → ℝ} (hk : IntegrableOn k (Ioi 0)) (w : ℝ) :
    (susceptibility k w).im = ∫ t in Ioi 0, sin (w*t) * k t := by
  simpa [susceptibility, phase, ← Complex.ofReal_mul, Complex.exp_ofReal_mul_I_im] using
    (integral_im (phase_integrable hk w)).symm

/-- Reflection changes the negative-time half of an even real correlation into
the conjugate of its positive-time transform. -/
theorem even_power_spectrum {C : ℝ → ℝ} (he : Function.Even C) (hi : Integrable C) (w : ℝ) :
    powerSpectrum C w = ((2 * ∫ t in Ioi 0, cos (w*t) * C t : ℝ) : ℂ) := by
  have h (t : ℝ) : phase w (-t) * (C (-t) : ℂ) = conj (phase w t * (C t : ℂ)) := by
    rw [he t, show phase w (-t) = phase (-w) t by simp [phase, mul_neg, neg_mul], phase_neg]
    simp
  unfold powerSpectrum
  have hn := integral_comp_neg_Ioi 0 (fun t => phase w t * (C t : ℂ))
  rw [neg_zero] at hn
  rw [← integral_add_compl (s := Ioi 0) measurableSet_Ioi (phase_integrable hi w),
    compl_Ioi, ← hn]
  simp_rw [h]
  rw [integral_conj, ← susceptibility_real hi.integrableOn]
  change susceptibility C w + conj (susceptibility C w) = _
  apply Complex.ext <;> simp
  ring

/-- Frequency-domain fluctuation–dissipation identity. -/
theorem frequency_fdt (c : ClassicalCorrelation) (he : Function.Even c.corr)
    (hi : Integrable c.corr) (w : ℝ) :
    ((susceptibility (classicalKernel c) w).im : ℂ) =
      (c.beta * w / 2 : ℝ) * powerSpectrum c.corr w := by
  have hk (t : ℝ) (ht : 0 < t) : classicalKernel c t = -c.beta * c.slope t := by
    simp [classicalKernel, retarded, ht.le]
  have hki : IntegrableOn (classicalKernel c) (Ioi 0) :=
    (c.integrableSlope.const_mul (-c.beta)).congr
      ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun t ht => (hk t ht).symm))
  have hs : IntegrableOn (fun t => sin (w*t) * c.slope t) (Ioi 0) :=
    c.integrableSlope.bdd_mul (c := 1) (by fun_prop)
      (ae_of_all _ fun t => abs_sin_le_one _)
  have hc : IntegrableOn (fun t => cos (w*t) * c.corr t) (Ioi 0) :=
    hi.integrableOn.bdd_mul (c := 1) (by fun_prop)
      (ae_of_all _ fun t => abs_cos_le_one _)
  have hd (t : ℝ) : HasDerivAt (fun x => sin (w*x)) (w * cos (w*t)) t := by
    convert ((hasDerivAt_id t).const_mul w).sin using 1 <;> simp [mul_comm]
  have ibp := integral_Ioi_mul_deriv_eq_deriv_mul
    (u := fun t => sin (w*t)) (u' := fun t => w * cos (w*t))
    (v := c.corr) (v' := c.slope) (a := 0) (a' := 0) (b' := 0)
    (fun t _ => hd t) c.derivative hs (by
      simpa only [IntegrableOn, Pi.mul_def, mul_assoc] using hc.const_mul w)
    (by
      have hcont := ((hd 0).continuousAt.continuousWithinAt (s := Ici 0)).mul
        (c.continuous 0 (mem_Ici.mpr le_rfl))
      simpa using hcont.tendsto.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self))
    (isBoundedUnder_le_mul_tendsto_zero
      ⟨1, eventually_map.mpr (Eventually.of_forall fun t => abs_sin_le_one (w*t))⟩ c.decay)
  simp only [sub_zero, zero_sub, mul_assoc, integral_const_mul] at ibp
  rw [even_power_spectrum he hi, susceptibility_imag hki,
    setIntegral_congr_fun measurableSet_Ioi
      (g := fun t => -c.beta * (sin (w*t) * c.slope t))
      (fun t ht => by rw [hk t ht]; ring), integral_const_mul, ibp]
  push_cast
  ring

/-- Debye kernel parametrized by static susceptibility and positive decay rate. -/
def debyeKernel (a g : ℝ) := retarded (fun t => a * g * exp (-g * t))

/-- An even exponential equilibrium correlation with variance v has static
susceptibility βv. Its right derivative fixes the endpoint value of the kernel. -/
def debyeCorrelation (v beta g : ℝ) (hb : 0 < beta) (hg : 0 < g) : ClassicalCorrelation where
  beta := beta
  beta_pos := hb
  corr t := v * exp (-g * |t|)
  slope t := (-g * v) * exp (-g * t)
  continuous := by fun_prop
  derivative t ht := by
    have hd := (((hasDerivAt_id t).const_mul (-g)).exp).const_mul v
    apply (hd.congr_deriv (by dsimp; ring)).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds ht] with x hx
    simp [abs_of_pos hx]
  decay := by
    have h := tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hg))
    apply (show Tendsto (fun t : ℝ => v * exp (-g * t)) atTop (𝓝 0) by
      simpa using (tendsto_const_nhds (x := v)).mul h).congr'
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    rw [abs_of_nonneg ht]
  integrableSlope := (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hg) 0).const_mul _

/-- Classical kernel for exponential decay. -/
theorem debye_classical_kernel (v beta g : ℝ) (hb : 0 < beta) (hg : 0 < g) :
    classicalKernel (debyeCorrelation v beta g hb hg) = debyeKernel (beta * v) g := by
  unfold classicalKernel debyeKernel
  congr 1
  funext t
  dsimp [debyeCorrelation]
  ring

/-- Exponential Debye relaxation. -/
theorem debye_relaxation (a : ℝ) {g t : ℝ} (hg : 0 < g) (ht : 0 ≤ t) :
    relaxation (debyeKernel a g) t = a * exp (-g * t) := by
  unfold relaxation
  rw [setIntegral_congr_fun measurableSet_Ioi (g := fun x => a * g * exp (-g*x))
    (fun x (hx : t < x) => by simp [debyeKernel, retarded, ht.trans hx.le]),
    integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr hg)]
  field_simp

private theorem exponential_transform {k : ℝ → ℝ} {g : ℝ} (hg : 0 < g) (b w : ℝ)
    (h : ∀ t > 0, k t = b * exp (-g * t)) :
    susceptibility k w = (b : ℂ) / ((g : ℂ) - w * Complex.I) := by
  let z : ℂ := -(g : ℂ) + w * Complex.I
  have hz : z.re < 0 := by simpa [z] using hg
  have he (t : ℝ) (ht : 0 < t) :
      phase w t * (k t : ℂ) = (b : ℂ) * Complex.exp (z * t) := by
    rw [h t ht, Complex.ofReal_mul, Complex.ofReal_exp]
    unfold phase
    rw [mul_left_comm, ← Complex.exp_add]
    push_cast
    congr 2
    dsimp [z]
    ring
  unfold susceptibility
  rw [setIntegral_congr_fun (measurableSet_Ioi (a := (0 : ℝ))) (fun t ht => he t ht),
    integral_const_mul,
    integral_exp_mul_complex_Ioi hz]
  have hz' : z = -((g : ℂ) - w * Complex.I) := by dsimp [z]; ring
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, hz', div_eq_mul_inv, inv_neg,
    neg_mul_neg, one_mul]

/-- Frequency response of the Debye model. -/
theorem debye_susceptibility (a : ℝ) {g : ℝ} (hg : 0 < g) (w : ℝ) :
    susceptibility (debyeKernel a g) w = (a * g : ℝ) / ((g : ℂ) - w * Complex.I) :=
  exponential_transform hg (a*g) w fun t ht => by simp [debyeKernel, retarded, ht.le]

/-- Real and imaginary Debye response. -/
theorem debye_components (a : ℝ) {g : ℝ} (hg : 0 < g) (w : ℝ) :
    (susceptibility (debyeKernel a g) w).re = a * g^2 / (g^2 + w^2) ∧
    (susceptibility (debyeKernel a g) w).im = a * g * w / (g^2 + w^2) := by
  rw [debye_susceptibility a hg]
  constructor <;> simp [Complex.div_re, Complex.div_im, Complex.normSq_apply, sq] <;> ring

/-- Positive static susceptibility gives a unique loss maximum at the relaxation rate. -/
theorem debye_loss_peak {a g : ℝ} (ha : 0 < a) (hg : 0 < g) (w : ℝ) :
    (susceptibility (debyeKernel a g) w).im ≤ a / 2 ∧
    ((susceptibility (debyeKernel a g) w).im = a / 2 ↔ w = g) := by
  rw [(debye_components a hg w).2]
  have hd : 0 < g^2 + w^2 := by positivity
  constructor
  · apply (div_le_iff₀ hd).mpr
    nlinarith [mul_nonneg ha.le (sq_nonneg (w-g))]
  · rw [div_eq_iff hd.ne']
    constructor
    · intro h
      have : a * (w-g)^2 = 0 := by linarith only [h]
      rcases mul_eq_zero.mp this with h0 | h0
      · exact (ha.ne' h0).elim
      · nlinarith
    · rintro rfl
      ring

/-- Integrated Debye sum rule. -/
theorem debye_sum_rule (a : ℝ) {g : ℝ} (hg : 0 < g) :
    ((2 / π * ∫ w in Ioi 0, (susceptibility (debyeKernel a g) w).im / w : ℝ) : ℂ) =
      susceptibility (debyeKernel a g) 0 := by
  have h (w : ℝ) (hw : 0 < w) : (susceptibility (debyeKernel a g) w).im / w =
      (a / g) * (1 + (g⁻¹ * w)^2)⁻¹ := by
    rw [(debye_components a hg w).2]
    field_simp [hg.ne', hw.ne']
  rw [setIntegral_congr_fun (measurableSet_Ioi (a := (0 : ℝ))) (fun w hw => h w hw),
    integral_const_mul,
    integral_comp_mul_left_Ioi (fun x : ℝ => (1 + x^2)⁻¹) 0 (inv_pos.mpr hg),
    susceptibility_zero, debye_relaxation a hg le_rfl]
  simp [integral_Ioi_inv_one_add_sq]
  field_simp [Real.pi_ne_zero, hg.ne']

/-- Velocity response to an external force uses β times the velocity autocorrelation
itself. Its integral at zero frequency is the Green–Kubo diffusivity times β. -/
def mobility (p : BrownianLangevin.BrownianLangevinSystem) :=
  susceptibility (fun t => inverseTemperature p.k p.T * BrownianLangevin.covariance p t)

/-- Mobility of the Ornstein–Uhlenbeck model. -/
theorem ou_mobility (p : BrownianLangevin.BrownianLangevinSystem) (w : ℝ) :
    mobility p w = 1 / ((p.m : ℂ) * (p.γ - w * Complex.I)) := by
  unfold mobility
  rw [exponential_transform p.γ_pos (1 / p.m) w (fun t ht => by
    rw [BrownianLangevin.covariance_of_nonneg p ht.le]
    unfold inverseTemperature BrownianLangevin.variance
    field_simp [p.k_pos.ne', p.T_pos.ne', p.m_pos.ne'])]
  simp [div_eq_mul_inv, mul_comm]

/-- Einstein relation from the Kubo formula. -/
theorem einstein_kubo (p : BrownianLangevin.BrownianLangevinSystem) :
    mobility p 0 = (inverseTemperature p.k p.T * BrownianLangevin.diffusivity p : ℝ) ∧
    inverseTemperature p.k p.T * BrownianLangevin.diffusivity p = 1 / (p.m * p.γ) := by
  have h : inverseTemperature p.k p.T * BrownianLangevin.diffusivity p = 1 / (p.m * p.γ) := by
    rw [BrownianLangevin.einstein_relation]
    unfold inverseTemperature
    field_simp [p.k_pos.ne', p.T_pos.ne', p.m_pos.ne', p.γ_pos.ne']
  exact ⟨by rw [h, ou_mobility]; simp, h⟩

end
end FormalChem.StatisticalMechanics.KuboLinearResponse
