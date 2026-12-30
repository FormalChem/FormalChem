module

public import Chemlib.Foundations.Premises
public import Chemlib.Foundations.QuantityBridge
public import Chemlib.SpectroscopyAndPhotochemistry.RotationalSpectrum
public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Doppler broadening of an isolated spectral line

The beam-axis marginal of an isotropic equilibrium Maxwellian is a normal
velocity density with variance k T / m. The nonrelativistic Doppler law is
linear in this velocity. Frequencies range over the real line in this
linearized model. The homogeneous component has Lorentzian half-width gamma;
the Voigt profile uses detuning from the unperturbed line center.

The model excludes collisional narrowing, speed-dependent homogeneous
broadening and saturation. Reference: Demtroeder, Laser Spectroscopy,
Vol. 1: Basic Principles, 4th ed. (2008), Ch. 3.

## Physical Scope
- Quantities use the units and types declared by this module.
- Positivity and regularity hypotheses mark its admissible regime.
- Equations follow the stated coordinates and constitutive conventions.
- Results cover the finite or asymptotic regime in their hypotheses.
- Behavior outside those hypotheses is not inferred by these results.
-/

@[expose] public section

namespace FormalChem.SpectroscopyAndPhotochemistry.DopplerBroadening

noncomputable section

open Real Filter MeasureTheory
open scoped Topology Convolution

/-- Thermal velocity scale. -/
def thermalSpeed (k T m : ℝ) : ℝ := √(k * T / m)

/-- Frequency shifted by the line-of-sight velocity. -/
def dopplerFrequency (ν₀ c v : ℝ) : ℝ := ν₀ * (1 + v / c)

/-- Standard deviation in frequency space. -/
def dopplerSigma (ν₀ c k T m : ℝ) : ℝ := (ν₀ / c) * thermalSpeed k T m

private def standardNormal (x : ℝ) : ℝ := exp (-(x ^ 2) / 2) / √(2 * π)

private def standardLorentz (x : ℝ) : ℝ := (1 + x ^ 2)⁻¹ / π

private def rescale (f : ℝ → ℝ) (s x : ℝ) : ℝ := f (x / s) / s

/-- Centered Gaussian density with standard deviation s. -/
@[no_expose] def gaussian (s : ℝ) : ℝ → ℝ := rescale standardNormal s

/-- Centered Lorentzian density with half-width at half maximum g. -/
@[no_expose] def lorentzian (g : ℝ) : ℝ → ℝ := rescale standardLorentz g

/-- Gaussian density of the velocity component. -/
def velocityDensity (k T m : ℝ) : ℝ → ℝ := gaussian (thermalSpeed k T m)

/-- Doppler profile in frequency space. -/
def dopplerLine (ν₀ s ν : ℝ) : ℝ := gaussian s (ν - ν₀)

/-- Half width at half maximum. -/
def halfWidth (s : ℝ) : ℝ := s * √(2 * log 2)

/-- Separation of the two half-height frequencies, in frequency units. -/
def fwhm (ν₀ c k T m : ℝ) : ℝ :=
  let h := halfWidth (dopplerSigma ν₀ c k T m)
  (ν₀ + h) - (ν₀ - h)

/-- Voigt profile with Doppler broadening. -/
def voigt (s g : ℝ) : ℝ → ℝ :=
  gaussian s ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] lorentzian g

private theorem integral_standardNormal : ∫ x, standardNormal x = 1 := by
  have heq : standardNormal = ProbabilityTheory.gaussianPDFReal 0 1 := by
    ext x
    simp [standardNormal, ProbabilityTheory.gaussianPDFReal, div_eq_mul_inv, mul_comm]
  rw [heq, ProbabilityTheory.integral_gaussianPDFReal_eq_one 0 one_ne_zero]

private theorem integral_standardLorentz : ∫ x, standardLorentz x = 1 := by
  simp [standardLorentz, integral_div, Real.pi_ne_zero]

/-- Change of scale, including the inverse Jacobian, against any observable. -/
private theorem integral_rescale (f q : ℝ → ℝ) {a : ℝ} (ha : 0 < a) :
    (∫ x, rescale f a x * q x) = ∫ u, f u * q (a * u) := by
  let F := fun u => f u * q (a * u)
  have h (x : ℝ) : rescale f a x * q x = F (x / a) / a := by
    simp [rescale, F, mul_div_cancel₀ _ ha.ne']
    ring
  simp_rw [h]
  rw [integral_div, Measure.integral_comp_div, abs_of_pos ha, smul_eq_mul]
  exact mul_div_cancel_left₀ _ ha.ne'

private theorem integral_rescale_one (f : ℝ → ℝ) {a : ℝ} (ha : 0 < a)
    (hf : ∫ x, f x = 1) : ∫ x, rescale f a x = 1 := by
  simpa [hf] using integral_rescale f (fun _ => 1) ha

/-- The inverse velocity substitution and its Jacobian give a Gaussian line. -/
theorem dopplerLine_eq_velocityDensity {ν₀ c : ℝ} (hν : 0 < ν₀) (hc : 0 < c)
    (k T m ν : ℝ) :
    dopplerLine ν₀ (dopplerSigma ν₀ c k T m) ν =
      velocityDensity k T m ((ν - ν₀) / (ν₀ / c)) / |ν₀ / c| := by
  rw [abs_of_pos (div_pos hν hc)]
  unfold dopplerLine dopplerSigma velocityDensity gaussian rescale
  rw [div_div, mul_comm (thermalSpeed k T m) (ν₀ / c)]
  simp only [div_div]

/-- Equality of the frequency and velocity integrals for every observable. -/
theorem doppler_changeOfVariables {ν₀ c : ℝ} (hν : 0 < ν₀) (hc : 0 < c)
    (k T m : ℝ) (q : ℝ → ℝ) :
    (∫ ν, dopplerLine ν₀ (dopplerSigma ν₀ c k T m) ν * q ν) =
      ∫ v, velocityDensity k T m v * q (dopplerFrequency ν₀ c v) := by
  let a := ν₀ / c
  let F := fun x => rescale (velocityDensity k T m) a x * q (x + ν₀)
  have h (ν : ℝ) : dopplerLine ν₀ (dopplerSigma ν₀ c k T m) ν * q ν = F (ν - ν₀) := by
    rw [dopplerLine_eq_velocityDensity hν hc]
    simp [F, rescale, a, abs_of_pos (div_pos hν hc)]
  simp_rw [h]
  rw [integral_sub_right_eq_self F]
  unfold F
  rw [integral_rescale (velocityDensity k T m) (fun x => q (x + ν₀)) (div_pos hν hc)]
  congr 1
  ext v
  congr 2
  unfold dopplerFrequency
  ring

/-- The Doppler profile has unit integral. -/
theorem dopplerLine_integral (ν₀ : ℝ) {s : ℝ} (hs : 0 < s) :
    ∫ ν, dopplerLine ν₀ s ν = 1 := by
  unfold dopplerLine
  rw [integral_sub_right_eq_self (gaussian s)]
  exact integral_rescale_one _ hs integral_standardNormal

private theorem gaussian_even (s x : ℝ) : gaussian s (-x) = gaussian s x := by
  simp [gaussian, rescale, standardNormal, neg_div]

/-- Reflection about the line center preserves the profile. -/
theorem dopplerLine_symmetric (ν₀ s x : ℝ) :
    dopplerLine ν₀ s (ν₀ - x) = dopplerLine ν₀ s (ν₀ + x) := by
  simpa [dopplerLine, sub_sub_cancel_left] using gaussian_even s x

/-- The line center is the unique maximum. -/
theorem dopplerLine_unique_peak (ν₀ : ℝ) {s ν : ℝ} (hs : 0 < s) (hν : ν ≠ ν₀) :
    dopplerLine ν₀ s ν < dopplerLine ν₀ s ν₀ := by
  simp only [dopplerLine, gaussian, rescale, standardNormal, sub_self, zero_div,
    zero_pow (by decide : 2 ≠ 0), neg_zero, exp_zero]
  apply (div_lt_div_iff_of_pos_right hs).2
  apply (div_lt_div_iff_of_pos_right (by positivity)).2
  apply exp_lt_one_iff.mpr
  have := sq_pos_of_ne_zero (div_ne_zero (sub_ne_zero.mpr hν) hs.ne')
  linarith

/-- This equivalence identifies both half-height points and excludes all others. -/
theorem dopplerLine_halfMaximum_iff (ν₀ ν : ℝ) {s : ℝ} (hs : 0 < s) :
    dopplerLine ν₀ s ν = dopplerLine ν₀ s ν₀ / 2 ↔ |ν - ν₀| = halfWidth s := by
  have _hlog : 0 < log 2 := log_pos (by norm_num)
  have hroot : 0 < √(2 * π) := by positivity
  have he : exp (-(log 2)) = 1 / 2 := by rw [exp_neg, exp_log (by norm_num)]; ring
  simp only [dopplerLine, gaussian, rescale, standardNormal, sub_self, zero_div,
    zero_pow (by decide : 2 ≠ 0), neg_zero, exp_zero]
  calc
    _ ↔ exp (-(((ν - ν₀) / s) ^ 2) / 2) = exp (-(log 2)) := by
      rw [he]
      constructor <;> intro h <;> field_simp [hs.ne', hroot.ne'] at h ⊢ <;> linarith
    _ ↔ ((ν - ν₀) / s) ^ 2 = (√(2 * log 2)) ^ 2 := by
      rw [Real.exp_injective.eq_iff, Real.sq_sqrt (by positivity)]
      constructor <;> intro h <;> linarith
    _ ↔ _ := by
      rw [sq_eq_sq_iff_abs_eq_abs, abs_div, abs_of_pos hs, abs_of_nonneg (sqrt_nonneg _),
        div_eq_iff hs.ne', halfWidth, mul_comm]

/-- Full width at half maximum of the Gaussian line. -/
theorem fwhm_eq {ν₀ c k T m : ℝ} (hc : 0 < c) (hk : 0 < k) (hT : 0 < T) (hm : 0 < m) :
    fwhm ν₀ c k T m = 2 * ν₀ * √(2 * k * T * log 2 / (m * c ^ 2)) := by
  have h : 2 * k * T * log 2 / (m * c ^ 2) = (k * T / m) * (2 * log 2) / c ^ 2 := by ring
  rw [h, sqrt_div (by positivity), sqrt_mul (by positivity), sqrt_sq hc.le]
  unfold fwhm halfWidth dopplerSigma thermalSpeed
  ring

/-- Temperature scaling of the Doppler width. -/
theorem fwhm_temperature_scale (ν₀ c k T m : ℝ) {a : ℝ} (ha : 0 < a) :
    fwhm ν₀ c k (a * T) m = √a * fwhm ν₀ c k T m := by
  unfold fwhm halfWidth dopplerSigma thermalSpeed
  rw [show k * (a * T) / m = a * (k * T / m) by ring, sqrt_mul ha.le]
  ring

/-- Mass scaling of the Doppler width. -/
theorem fwhm_mass_scale (ν₀ c k T m : ℝ) {a : ℝ} (ha : 0 < a) :
    fwhm ν₀ c k T (a * m) = fwhm ν₀ c k T m / √a := by
  unfold fwhm halfWidth dopplerSigma thermalSpeed
  rw [show k * T / (a * m) = a⁻¹ * (k * T / m) by ring, sqrt_mul (inv_nonneg.mpr ha.le),
    sqrt_inv]
  ring

/-- With R = N k and M = N m, the same formula uses molar quantities. -/
theorem fwhm_molar (ν₀ c k T m : ℝ) {N : ℝ} (hN : 0 < N) :
    fwhm ν₀ c (N * k) T (N * m) = fwhm ν₀ c k T m := by
  unfold fwhm halfWidth dopplerSigma thermalSpeed
  rw [mul_assoc N, mul_div_mul_left _ _ hN.ne']

/-- Convolution representation of the Voigt profile. -/
theorem voigt_convolution (s g x : ℝ) :
    voigt s g x = ∫ t, gaussian s t * lorentzian g (x - t) := rfl

/-- Normalization of the Voigt profile. -/
theorem voigt_integral {s g : ℝ} (hs : 0 < s) (hg : 0 < g) : ∫ x, voigt s g x = 1 := by
  have hG : ∫ x, gaussian s x = 1 := integral_rescale_one _ hs integral_standardNormal
  have hL : ∫ x, lorentzian g x = 1 := integral_rescale_one _ hg integral_standardLorentz
  unfold voigt
  rw [integral_convolution _ (Integrable.of_integral_ne_zero (by rw [hG]; norm_num))
    (Integrable.of_integral_ne_zero (by rw [hL]; norm_num)), hG, hL]
  norm_num

/-- Reflection symmetry of the Voigt profile. -/
theorem voigt_symmetric (s g x : ℝ) : voigt s g (-x) = voigt s g x := by
  unfold voigt
  apply convolution_neg_of_neg_eq (L := ContinuousLinearMap.mul ℝ ℝ) (μ := volume)
    (g := lorentzian g) (ae_of_all _ (gaussian_even s))
  exact ae_of_all _ fun y => by simp [lorentzian, rescale, standardLorentz, neg_div]

/-- After scaling out the narrow kernel, bounded convergence under its fixed
integrable weight gives the pointwise limit. -/
private theorem narrow_kernel_limit (K f : ℝ → ℝ) (hK : ∫ u, K u = 1)
    (hf : Continuous f) (B : ℝ) (hb : ∀ y, ‖f y‖ ≤ B) (x : ℝ) :
    Tendsto (fun a => ∫ t, rescale K a t * f (x - t)) (𝓝[>] 0) (𝓝 (f x)) := by
  have hi : Integrable K := Integrable.of_integral_ne_zero (by rw [hK]; norm_num)
  have hlim : Tendsto (fun a : ℝ => ∫ u, K u * f (x - a * u)) (𝓝 0)
      (𝓝 (∫ u, K u * f x)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun u => ‖K u‖ * B)
    · exact .of_forall fun a => hi.aestronglyMeasurable.mul
        (hf.comp (continuous_const.sub (continuous_const.mul continuous_id))).aestronglyMeasurable
    · exact .of_forall fun a => ae_of_all _ fun u => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hb _) (norm_nonneg _)
    · exact hi.norm.mul_const B
    · apply ae_of_all
      intro u
      have h : Continuous (fun a : ℝ => K u * f (x - a * u)) := by fun_prop
      simpa using h.tendsto 0
  rw [integral_mul_const, hK, one_mul] at hlim
  apply (hlim.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin] with a ha
  exact (integral_rescale K (fun t => f (x - t)) ha).symm

/-- Fixed Doppler width, vanishing homogeneous half-width. -/
theorem voigt_tendsto_gaussian {s : ℝ} (hs : 0 < s) (x : ℝ) :
    Tendsto (fun g => voigt s g x) (𝓝[>] 0) (𝓝 (gaussian s x)) := by
  have hc : Continuous (gaussian s) := by unfold gaussian rescale standardNormal; fun_prop
  have hb (y : ℝ) : ‖gaussian s y‖ ≤ 1 / √(2 * π) / s := by
    unfold gaussian rescale standardNormal
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    apply div_le_div_of_nonneg_right _ hs.le
    apply div_le_div_of_nonneg_right _ (sqrt_nonneg _)
    exact exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
      (by norm_num))
  apply (narrow_kernel_limit standardLorentz _ integral_standardLorentz hc _ hb x).congr
  intro g
  rw [voigt, convolution_mul_swap]
  apply integral_congr_ae
  exact ae_of_all _ fun t => mul_comm _ _

/-- Fixed homogeneous half-width, vanishing Doppler standard deviation. -/
theorem voigt_tendsto_lorentzian {g : ℝ} (hg : 0 < g) (x : ℝ) :
    Tendsto (fun s => voigt s g x) (𝓝[>] 0) (𝓝 (lorentzian g x)) := by
  have hc : Continuous (lorentzian g) := by
    unfold lorentzian rescale standardLorentz
    fun_prop (disch := intro y; positivity)
  have hb (y : ℝ) : ‖lorentzian g y‖ ≤ 1 / π / g := by
    unfold lorentzian rescale standardLorentz
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    apply div_le_div_of_nonneg_right _ hg.le
    apply div_le_div_of_nonneg_right _ pi_pos.le
    exact inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg (y / g)])
  exact narrow_kernel_limit standardNormal _ integral_standardNormal hc _ hb x

open Chemlib.Foundations.Premises Chemlib.Foundations.Units
open Chemlib.Foundations.QuantityBridge

/-- Thermal velocity as a fraction of light speed gives the relative Doppler width. -/
def sigmaQ (ν₀ : Quantity Frequency) (c : Quantity Velocity) (k : BoltzmannConstant)
    (t : PositiveTemperature) (m : Quantity (base .mass)) : Quantity Frequency :=
  let v : Quantity Velocity := ⟨thermalSpeed k.kB t.T m.value⟩
  Quantity.cast (by dim_eq) (ν₀ * sameDimRatio v c)

/-- The SI value agrees with the standard deviation of the velocity pushforward. -/
@[chemlib_simp] theorem sigmaQ_value (ν₀ : Quantity Frequency) (c : Quantity Velocity)
    (k : BoltzmannConstant) (t : PositiveTemperature) (m : Quantity (base .mass)) :
    (sigmaQ ν₀ c k t m).value = dopplerSigma ν₀.value c.value k.kB t.T m.value := by
  change ν₀.value * (thermalSpeed k.kB t.T m.value / c.value) =
    ν₀.value / c.value * thermalSpeed k.kB t.T m.value
  ring

/-- The Doppler profile at a given detuning has the normalized Gaussian form
of the slow-modulation limit in line-shape theory. -/
theorem dopplerLine_gaussianShape (ν₀ ω : ℝ) {Δ : ℝ} (hΔ : 0 < Δ) :
    dopplerLine ν₀ Δ (ν₀ + ω) = (1 / (√(2 * π) * Δ)) * exp (-ω ^ 2 / (2 * Δ ^ 2)) := by
  unfold dopplerLine gaussian rescale standardNormal
  rw [add_sub_cancel_left, show -((ω / Δ) ^ 2) / 2 = -ω ^ 2 / (2 * Δ ^ 2) by
    field_simp]
  ring

end

end FormalChem.SpectroscopyAndPhotochemistry.DopplerBroadening
