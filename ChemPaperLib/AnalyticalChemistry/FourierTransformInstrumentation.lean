import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Fourier-transform instrumentation

An ideal phase-resolved interferogram is the unnormalized DFT of the line amplitudes.
A scan uses N equal dwells in either instrument. A scanning spectrometer observes each
line once. Multiplex readout observes all lines at each dwell and uses inverse DFT
weights of modulus 1/N. Centered independent read errors need only their diagonal
second moments. For equal photon flux per channel, each multiplex dwell has N times
the single-channel shot variance. Unequal flux changes this comparison.

For an even interferogram on optical path [-L,L] we integrate its cosine response on
[0,L]. Angular frequency is used for line shapes and cycles per unit path for sampling.
Resolution here means center to first null, not a universal two-line detection limit.
The Bartlett taper doubles this distance and has a quadratically decaying envelope.

Two qualifications for the catalog: critical-rate reconstruction below uses a spectral
density in L2 on one frequency interval; an endpoint sine (a line spectrum) escapes
detection. Exponential apodization adds decay rates, hence Lorentzian half-widths,
but there is no universal equal-factor SNR gain. In the one-sided white-noise model
the peak is the integral of the windowed decay and the noise power is the integral of
the squared window (unit noise density). Increasing the taper rate beyond the matched
rate can broaden the line while reducing SNR.
-/

namespace ChemPaperLib.AnalyticalChemistry.FourierTransformInstrumentation

noncomputable section

open Finset Real MeasureTheory
open scoped ComplexConjugate

variable {N : ℕ} [NeZero N]

/-- Finite probability law for centered errors. Diagonal covariance is the exact
second-moment consequence of pairwise independence used by the decoder. -/
structure ReadNoise (N : ℕ) (Ω : Type*) [Fintype Ω] (v : ℝ) where
  mass : Ω → ℝ
  nonneg : ∀ s, 0 ≤ mass s
  total : ∑ s, mass s = 1
  error : ZMod N → Ω → ℂ
  centered : ∀ j, ∑ s, (mass s : ℂ) * error j s = 0
  diagonal : ∀ i j, ∑ s, (mass s : ℂ) * (error i s * conj (error j s)) =
    if i = j then (v : ℂ) else 0

/-- Mean squared error in a reconstructed spectral bin after additive read noise. -/
def decodedPower {Ω : Type*} [Fintype Ω] {v : ℝ} (law : ReadNoise N Ω v)
    (a : ZMod N → ℂ) (k : ZMod N) : ℝ :=
  ∑ s, law.mass s * Complex.normSq ((ZMod.dft.symm
    (fun j => ZMod.dft a j + law.error j s)) k - a k)

private lemma quadratic_mean {Ω : Type*} [Fintype Ω] {v : ℝ}
    (law : ReadNoise N Ω v) (w : ZMod N → ℂ) :
    (∑ s, (law.mass s : ℂ) * ((∑ i, w i * law.error i s) *
      conj (∑ j, w j * law.error j s))) = ∑ i, w i * conj (w i) * v := by
  classical
  simp only [map_sum, map_mul]
  simp_rw [sum_mul_sum, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  have term (j : ZMod N) :
      (∑ s, (law.mass s : ℂ) * (w i * law.error i s * (conj (w j) * conj (law.error j s)))) =
        w i * conj (w j) * (if i = j then (v : ℂ) else 0) := by
    rw [← law.diagonal i j, mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  simp only [term]
  simp [mul_ite]

private lemma decodedPower_eq {Ω : Type*} [Fintype Ω] {v : ℝ} (law : ReadNoise N Ω v)
    (a : ZMod N → ℂ) (k : ZMod N) : decodedPower law a k = v / N := by
  classical
  let w (j : ZMod N) : ℂ := (N : ℂ)⁻¹ * ZMod.stdAddChar (j * k)
  have err (s : Ω) : ZMod.dft.symm (fun j => ZMod.dft a j + law.error j s) k - a k =
      ∑ j, w j * law.error j s := by
    change ZMod.dft.symm (ZMod.dft a + (fun j => law.error j s)) k - a k = _
    rw [map_add, ZMod.dft.symm_apply_apply, Pi.add_apply, add_sub_cancel_left,
      ZMod.invDFT_apply, smul_eq_mul, mul_sum]
    simp [w, mul_assoc]
  have unit (j : ZMod N) : w j * conj (w j) = ((N : ℂ)⁻¹)^2 := by
    rw [Complex.mul_conj', show ‖w j‖ = (N : ℝ)⁻¹ by simp [w, ZMod.stdAddChar_apply]]
    push_cast
    rfl
  have q := quadratic_mean law w
  simp only [unit, sum_const, card_univ, ZMod.card, nsmul_eq_mul] at q
  have hn : (N : ℂ) ≠ 0 := NeZero.ne _
  have hq : (N : ℂ) * ((N : ℂ)⁻¹ ^ 2 * v) = (v : ℂ) / N := by field_simp
  rw [hq] at q
  unfold decodedPower
  simp_rw [err]
  simp_rw [Complex.mul_conj] at q
  exact_mod_cast q

/-- Detector-limited SNR for one equal-time scan: the decoded RMS noise is reduced
by sqrt(N) at unchanged signal amplitude. -/
theorem fellgett_detector_snr {Ω : Type*} [Fintype Ω] {v : ℝ} (hv : 0 < v)
    (law : ReadNoise N Ω v) (a : ZMod N → ℂ) (k : ZMod N) :
    decodedPower law a k = v / N ∧
    ‖a k‖ / sqrt (decodedPower law a k) = sqrt N * (‖a k‖ / sqrt v) := by
  rw [decodedPower_eq, Real.sqrt_div hv.le]
  exact ⟨rfl, by rw [div_div_eq_mul_div]; ring⟩

/-- Equal per-channel shot variance accumulates across all N channels in each dwell. -/
theorem shot_noise_equal_flux {Ω : Type*} [Fintype Ω] {v : ℝ}
    (law : ReadNoise N Ω (N * v)) (a : ZMod N → ℂ) (k : ZMod N) :
    decodedPower law a k = v ∧ ‖a k‖ / sqrt (decodedPower law a k) = ‖a k‖ / sqrt v := by
  rw [decodedPower_eq, mul_div_cancel_left₀ _ (NeZero.ne (N : ℝ))]
  exact ⟨rfl, rfl⟩

/-- Unit-peak response of a rectangular optical-path aperture. -/
def boxLine (L w : ℝ) := (∫ t in 0..L, cos (t * w)) / L

theorem boxLine_eq_sinc {L : ℝ} (hL : 0 < L) (w : ℝ) : boxLine L w = sinc (L * w) := by
  by_cases hw : w = 0
  · simp [boxLine, hw, hL.ne']
  rw [boxLine, intervalIntegral.integral_comp_mul_right cos hw, integral_cos,
    Real.sinc_of_ne_zero (mul_ne_zero hL.ne' hw)]
  simp [div_eq_mul_inv, mul_comm, mul_assoc]

theorem boxLine_first_null {L : ℝ} (hL : 0 < L) :
    boxLine L (π / L) = 0 ∧ ∀ w : ℝ, |w| < π / L → 0 < boxLine L w := by
  constructor
  · rw [boxLine_eq_sinc hL, mul_div_cancel₀ _ hL.ne', sinc_of_ne_zero pi_ne_zero, sin_pi, zero_div]
  · intro w hw
    rw [boxLine_eq_sinc hL]
    apply sinc_pos
    rw [abs_mul, abs_of_pos hL, mul_comm]
    exact (lt_div_iff₀ hL).mp hw

/-- Unit-peak response of the triangular (Bartlett) optical-path window. -/
def tentLine (L w : ℝ) := (2 / L) * ∫ t in 0..L, (1 - t / L) * cos (t * w)

theorem tentLine_eq_sinc_sq {L : ℝ} (hL : 0 < L) (w : ℝ) :
    tentLine L w = sinc (L * w / 2) ^ 2 := by
  have hlin : (∫ t in (0 : ℝ)..L, 1 - t / L) = L / 2 := by
    rw [intervalIntegral.integral_sub (f := fun _ : ℝ => (1 : ℝ)) (g := fun t : ℝ => t / L)
      (continuous_const.intervalIntegrable ..) ((continuous_id.div_const L).intervalIntegrable ..),
      intervalIntegral.integral_div, integral_id, intervalIntegral.integral_const]
    simp
    field_simp
    ring
  by_cases hw : w = 0
  · simp [tentLine, hw, hlin, hL.ne', field]
  let F (t : ℝ) := (1 - t / L) * sin (t * w) / w - cos (t * w) / (L * w^2)
  have der (t : ℝ) : HasDerivAt F ((1 - t / L) * cos (t * w)) t := by
    have ht := (hasDerivAt_id t).mul_const w
    have hf := ((((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_id t).div_const L)).mul
      ht.sin).div_const w).sub (ht.cos.div_const (L * w^2))
    apply hf.congr_deriv
    dsimp
    field_simp
    ring
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := L)
    (fun t _ => der t) (Continuous.intervalIntegrable (by fun_prop) ..)
  rw [tentLine, hi, sinc_of_ne_zero (div_ne_zero (mul_ne_zero hL.ne' hw) two_ne_zero)]
  dsimp [F]
  have hc := cos_two_mul (L * w / 2)
  rw [show 2 * (L * w / 2) = L * w by ring] at hc
  have hs := sin_sq_add_cos_sq (L * w / 2)
  simp [hL.ne', hc]
  field_simp
  nlinarith

/-- Twice the box first-null distance. The far sidelobe envelopes are respectively
1/|L*w| and 4/|L*w|^2 (a strict improvement for |L*w| > 4). -/
theorem apodization_resolution_sidelobes {L : ℝ} (hL : 0 < L) :
    tentLine L (2 * π / L) = 0 ∧
    (∀ w : ℝ, |w| < 2 * π / L → 0 < tentLine L w) ∧
    ∀ w : ℝ, 4 < |L * w| →
      |boxLine L w| ≤ 1 / |L * w| ∧
      |tentLine L w| ≤ (2 / |L * w|)^2 ∧ (2 / |L * w|)^2 < 1 / |L * w| := by
  constructor
  · rw [tentLine_eq_sinc_sq hL, show L * (2 * π / L) / 2 = π by field_simp,
      sinc_of_ne_zero pi_ne_zero, sin_pi]
    norm_num
  constructor
  · intro w hw
    rw [tentLine_eq_sinc_sq hL]
    apply sq_pos_of_pos
    apply sinc_pos
    rw [abs_div, abs_mul, abs_of_pos hL, abs_of_pos (by norm_num : (0:ℝ)<2)]
    have := (lt_div_iff₀ hL).mp hw
    linarith [mul_comm L |w|]
  intro w hw
  let u := L * w
  change 4 < |u| at hw
  have hu : 0 < |u| := by linarith
  have hn := abs_pos.mp hu
  rw [boxLine_eq_sinc hL, tentLine_eq_sinc_sq hL]
  change |sinc u| ≤ _ ∧ |sinc (u / 2)^2| ≤ _ ∧ _
  rw [sinc_of_ne_zero hn, abs_div, abs_pow, sinc_of_ne_zero (div_ne_zero hn two_ne_zero),
    abs_div, abs_div, abs_of_pos (by norm_num : (0:ℝ)<2)]
  refine ⟨div_le_div_of_nonneg_right (abs_sin_le_one _) hu.le, ?_, ?_⟩
  · apply pow_le_pow_left₀ (by positivity)
    calc _ ≤ 1 / (|u| / 2) := div_le_div_of_nonneg_right (abs_sin_le_one _) (by positivity)
         _ = _ := by change _ = 2 / |u|; ring
  · change (2 / |u|)^2 < 1 / |u|
    field_simp
    linarith

/-- Multiplication of an interferogram by a window gives cyclic convolution of the
two unnormalized spectra, with the inverse-transform normalization 1/N. -/
theorem window_dft_convolution (win x : ZMod N → ℂ) (k : ZMod N) :
    ZMod.dft (fun j => win j * x j) k =
      (N : ℂ)⁻¹ * ∑ r, ZMod.dft win (k - r) * ZMod.dft x r := by
  have inv (j : ZMod N) : x j = (N : ℂ)⁻¹ * ∑ r, ZMod.stdAddChar (r * j) * ZMod.dft x r := by
    calc
      x j = ZMod.dft.symm (ZMod.dft x) j := congrFun (ZMod.dft.symm_apply_apply x).symm j
      _ = _ := ZMod.invDFT_apply (ZMod.dft x) j
  rw [ZMod.dft_apply]
  conv_lhs => enter [2, j]; rw [inv j]
  simp only [smul_eq_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun r _ => ?_
  rw [ZMod.dft_apply win (k - r), sum_mul, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [show -(j * (k-r)) = -(j*k) + r*j by ring, AddChar.map_add_eq_mul, smul_eq_mul]
  ring

/-- Absorptive part of the transform of a one-sided exponential decay with an
exponential window. The frequency argument is angular detuning. -/
def expLine (a b w : ℝ) : ℝ :=
  (∫ t : ℝ in Set.Ioi 0, Complex.exp (-(b : ℂ) * t) *
    Complex.exp ((-(a : ℂ) + (w : ℂ) * Complex.I) * t)).re

private lemma expLine_formula {a b : ℝ} (h : 0 < a+b) (w : ℝ) :
    expLine a b w = (a+b) / ((a+b)^2 + w^2) := by
  let z : ℂ := ⟨-(a+b), w⟩
  have hz : z.re < 0 := neg_neg_of_pos h
  have he (t : ℝ) : Complex.exp (-(b : ℂ) * t) *
      Complex.exp ((-(a : ℂ) + (w : ℂ) * Complex.I) * t) = Complex.exp (z*t) := by
    rw [← Complex.exp_add, ← add_mul]
    congr 2
    apply Complex.ext <;> simp [z]
  simp only [expLine, he, integral_exp_mul_complex_Ioi hz, Complex.ofReal_zero, mul_zero,
    Complex.exp_zero, Complex.div_re, Complex.neg_re, Complex.neg_im, Complex.one_re,
    Complex.one_im, neg_zero, zero_mul, zero_div, add_zero]
  simp [z, Complex.normSq_apply, pow_two, div_eq_mul_inv]
  exact Or.inl (by ring)

/-- The Lorentzian reaches half its peak precisely at absolute detuning a+b. -/
theorem exponential_line_half_width {a b : ℝ} (h : 0 < a+b) (w : ℝ) :
    expLine a b w = (a+b) / ((a+b)^2 + w^2) ∧
    (expLine a b w = expLine a b 0 / 2 ↔ |w| = a+b) := by
  refine ⟨expLine_formula h _, ?_⟩
  rw [expLine_formula h, expLine_formula h]
  have hd : 0 < (a+b)^2 + w^2 := by positivity
  have hh := sq_pos_of_pos h
  rw [← sq_eq_sq₀ (abs_nonneg w) h.le, sq_abs]
  simp only [zero_pow (by decide : 2 ≠ 0), add_zero]
  field_simp
  constructor <;> intro he
  · linarith only [he]
  · rw [he]
    ring

/-- One-sided white-noise power passed by an exponential window with rate b. -/
def expNoisePower (b : ℝ) := ∫ t : ℝ in Set.Ioi 0, exp (-b*t)^2

private lemma expNoisePower_formula {b : ℝ} (hb : 0 < b) :
    expNoisePower b = 1 / (2*b) := by
  have he (t : ℝ) : exp (-b*t)^2 = exp ((-(2*b))*t) := by rw [← exp_nat_mul]; congr 1; ring
  simp only [expNoisePower, he, integral_exp_mul_Ioi (show -(2*b) < 0 by linarith)]
  simp

/-- Squared on-center SNR at unit input signal and unit white-noise density. -/
def expSnrSq (a b : ℝ) := expLine a b 0 ^ 2 / expNoisePower b

/-- The SNR is maximal at b=a. For intrinsic rate 1, changing the taper from 1 to 3
doubles the half-width (2 to 4) and lowers squared SNR from 1/2 to 3/8. -/
theorem exponential_snr_counterexample {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    expSnrSq a b = 2*b/(a+b)^2 ∧
    (expSnrSq a b ≤ expSnrSq a a) ∧ (expSnrSq a b = expSnrSq a a ↔ b = a) ∧
    expLine 1 1 2 = expLine 1 1 0 / 2 ∧ expLine 1 3 4 = expLine 1 3 0 / 2 ∧
    expSnrSq 1 3 < expSnrSq 1 1 := by
  have formula {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
      expSnrSq x y = 2*y/(x+y)^2 := by
    rw [expSnrSq, expLine_formula (add_pos hx hy), expNoisePower_formula hy]
    simp
    field_simp
  rw [formula ha hb, formula ha ha, formula (by norm_num : (0:ℝ)<1) (by norm_num : (0:ℝ)<3),
    formula (by norm_num : (0:ℝ)<1) (by norm_num : (0:ℝ)<1)]
  refine ⟨rfl, ?_, ?_, (exponential_line_half_width (by norm_num : (0:ℝ)<1+1) 2).2.mpr (by norm_num),
    (exponential_line_half_width (by norm_num : (0:ℝ)<1+3) 4).2.mpr (by norm_num), by norm_num⟩
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg ha.le (sq_nonneg (a-b))]
  · rw [div_eq_div_iff (by positivity) (by positivity)]
    constructor
    · intro he
      have hz : a*(a-b)^2 = 0 := by nlinarith only [he]
      exact (sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hz).resolve_left ha.ne'))).symm
    · rintro rfl
      rfl

/-- Signal with spectral density F supported on [-T/2,T/2], normalized by band
length. The sign convention agrees with the forward Fourier transform. -/
def bandSignal (T : ℝ) (F : AddCircle T → ℂ) (t : ℝ) : ℂ :=
  (1/T) • ∫ f in -(T/2)..(-(T/2)+T),
    Complex.exp (-2 * π * Complex.I * (t : ℂ) * f) * F f

/-- Nyquist reconstruction at spacing 1/T for a spectral density on a band of
width T. The samples reconstruct the density in L2 and hence determine the signal. -/
theorem nyquist_band_reconstruction {T : ℝ} [Fact (0 < T)]
    (F : Lp ℂ 2 (@AddCircle.haarAddCircle T _)) :
    HasSum (fun n : ℤ => bandSignal T F (n/T) • fourierLp (T := T) 2 n) F := by
  have key (n : ℤ) : bandSignal T F (n/T) = fourierCoeff F n := by
    rw [fourierCoeff_eq_intervalIntegral (F : AddCircle T → ℂ) n (-(T/2))]
    unfold bandSignal
    apply congrArg (fun z : ℂ => (1/T) • z)
    apply intervalIntegral.integral_congr
    intro f _
    dsimp only
    rw [fourier_coe_apply (n := -n) (x := f), smul_eq_mul]
    push_cast
    congr 2
    ring
  rw [show (fun n : ℤ => bandSignal T F (n/T) • fourierLp (T := T) 2 n) =
      (fun n : ℤ => fourierCoeff F n • fourierLp (T := T) 2 n) from
    funext (fun n => congrArg (fun z : ℂ => z • fourierLp (T := T) 2 n) (key n))]
  exact hasSum_fourier_series_L2 F

/-- Real, zero-phase tone at frequency f in cycles per unit path. -/
def tone (f t : ℝ) := cos (2*π*f*t)

/-- Exact real-cosine alias classes on the uniform lattice: frequencies differ
by a sign and an integer multiple of the sampling rate. -/
theorem sampled_cosine_alias_iff {d : ℝ} (hd : 0 < d) (f g : ℝ) :
    (∀ n : ℤ, tone g (n*d) = tone f (n*d)) ↔
      ∃ m : ℤ, g = m/d + f ∨ g = m/d - f := by
  constructor
  · intro h
    have h1 := (h 1).symm
    simp only [tone, Int.cast_one, one_mul] at h1
    obtain ⟨m, hm | hm⟩ := Real.cos_eq_cos_iff.mp h1
    · refine ⟨m, Or.inl ?_⟩
      apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (by norm_num : (2:ℝ) ≠ 0) pi_ne_zero) hd.ne')
      field_simp at *
      linarith
    · refine ⟨m, Or.inr ?_⟩
      apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (by norm_num : (2:ℝ) ≠ 0) pi_ne_zero) hd.ne')
      field_simp at *
      linarith
  · rintro ⟨m, rfl | rfl⟩ n
    · rw [tone, show 2*π*(m/d+f)*(n*d) = 2*π*f*(n*d) + (n*m:ℤ)*(2*π) by
            push_cast; field_simp; ring, cos_add_int_mul_two_pi]
      rfl
    · rw [tone, show 2*π*(m/d-f)*(n*d) = -(2*π*f*(n*d)) + (n*m:ℤ)*(2*π) by
            push_cast; field_simp; ring, cos_add_int_mul_two_pi, cos_neg]
      rfl

/-- A sine exactly at the band edge vanishes at every sample and equals one
halfway between the first two samples. It is a line spectrum outside the L2 model. -/
theorem nyquist_endpoint_counterexample {d : ℝ} (hd : 0 < d) :
    (∀ n : ℤ, sin (2*π*(1/(2*d))*(n*d)) = 0) ∧ sin (2*π*(1/(2*d))*(d/2)) = 1 := by
  constructor
  · intro n
    rw [show 2*π*(1/(2*d))*(n*d) = n*π by field_simp, sin_int_mul_pi]
  · rw [show 2*π*(1/(2*d))*(d/2) = π/2 by field_simp, sin_pi_div_two]

/-- Continuous frequency response of the finite acquired record; d is the dwell. -/
def recordSpectrum (n : ℕ) (d : ℝ) (x : ℕ → ℂ) (f : ℝ) : ℂ :=
  ∑ j ∈ range n, x j * Complex.exp (-2 * π * Complex.I * f * (j : ℂ) * d)

/-- DFT bin frequency in cycles per unit time. -/
def binFrequency (n : ℕ) (d : ℝ) (k : ℕ) : ℝ := k / (n*d)

omit [NeZero N] in
/-- The standard DFT is evaluation of the record transform on the reciprocal-duration grid. -/
theorem dft_bin_spacing {d : ℝ} (hd : 0 < d) (x : ℕ → ℂ) (k : ℕ) :
    binFrequency N d (k+1) - binFrequency N d k = 1/(N*d) ∧
    recordSpectrum N d x (binFrequency N d k) =
      ∑ j ∈ range N, x j * Complex.exp (-2 * π * Complex.I * k * j / N) := by
  constructor
  · simp [binFrequency, add_div]
  · unfold recordSpectrum binFrequency
    refine sum_congr rfl fun j _ => ?_
    push_cast
    congr 2
    have hd' : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd.ne'
    field_simp

/-- Padding changes only the evaluation grid: the entire frequency response,
including every lobe and null, agrees at every real frequency. -/
theorem zero_fill_preserves_response (n extra : ℕ) (d : ℝ) (x : ℕ → ℂ) (f : ℝ) :
    recordSpectrum (n+extra) d (fun j => if j < n then x j else 0) f = recordSpectrum n d x f := by
  unfold recordSpectrum
  rw [sum_range_add]
  have zeros (j : ℕ) : ¬n+j < n := by omega
  simp only [zeros, ite_false, zero_mul, sum_const_zero, add_zero]
  exact sum_congr rfl fun j hj => by simp [mem_range.mp hj]

/-- The four equiprobable sign pairs for two independent unit-variance reads. -/
private def twoReadLaw : ReadNoise 2 (Fin 4) 1 where
  mass := fun _ => 1 / 4
  nonneg := fun _ => by norm_num
  total := by norm_num [Fin.sum_univ_four]
  error := fun j s => if j = 0 then (if s < 2 then 1 else -1)
    else (if s = 0 ∨ s = 2 then 1 else -1)
  centered := by
    intro j
    fin_cases j <;> norm_num [Fin.sum_univ_four]
  diagonal := by
    intro i j
    have only_one : ∀ k : ZMod 2, k ≠ 0 → k = 1 := by decide
    by_cases hi : i = 0 <;> by_cases hj : j = 0
    · subst i; subst j; norm_num [Fin.sum_univ_four]
    · subst i; norm_num [Fin.sum_univ_four, hj, Ne.symm hj]
    · subst j; norm_num [Fin.sum_univ_four, hi]
    · have hij := (only_one i hi).trans (only_one j hj).symm
      subst j
      norm_num [Fin.sum_univ_four, hi]

/-- Physical scales and an actual finite detector-noise law for the interferometer. -/
structure ModelAssumptions where
  channels : ℕ
  channels_pos : 0 < channels
  maxPath : ℝ
  path_pos : 0 < maxPath
  dwell : ℝ
  dwell_pos : 0 < dwell
  detectorVariance : ℝ
  variance_pos : 0 < detectorVariance
  outcomes : ℕ
  detector : ReadNoise channels (Fin outcomes) detectorVariance

theorem modelAssumptions_nonempty : Nonempty ModelAssumptions :=
  ⟨⟨2, by decide, 1, by norm_num, 1, by norm_num, 1, by norm_num, 4, twoReadLaw⟩⟩

theorem modelAssumptions_bridge (M : ModelAssumptions) :
    let _ : NeZero M.channels := ⟨M.channels_pos.ne'⟩
    (∀ (a : ZMod M.channels → ℂ) (k : ZMod M.channels),
      ‖a k‖ / sqrt (decodedPower M.detector a k) =
        sqrt M.channels * (‖a k‖ / sqrt M.detectorVariance)) ∧
    (boxLine M.maxPath (π/M.maxPath) = 0 ∧
      ∀ w : ℝ, |w| < π/M.maxPath → 0 < boxLine M.maxPath w) ∧
    ∀ f g : ℝ, (∀ n : ℤ, tone g (n*M.dwell) = tone f (n*M.dwell)) ↔
      ∃ m : ℤ, g = m/M.dwell + f ∨ g = m/M.dwell - f := by
  let _ : NeZero M.channels := ⟨M.channels_pos.ne'⟩
  exact ⟨fun a k => (fellgett_detector_snr M.variance_pos M.detector a k).2,
    boxLine_first_null M.path_pos, sampled_cosine_alias_iff M.dwell_pos⟩

end

end ChemPaperLib.AnalyticalChemistry.FourierTransformInstrumentation
