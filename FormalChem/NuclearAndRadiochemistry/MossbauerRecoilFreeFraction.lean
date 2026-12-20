import Chemlib.Foundations.Premises
import Chemlib.StatisticalMechanics.HarmonicOscillatorEnsemble
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Recoil and the Lamb–Mössbauer factor

The rest-frame level spacing Δ and the photon energy E are distinct. The free
emitter starts in the upper level, the free absorber in the lower one. Line
separation here concerns their centers, without a claim of zero overlap of tails.
The rounded iron-57 inputs are in eV (14.4 keV, natural FWHM 4.7 neV;
Heeg et al., Phys. Rev. Lett. 114, 207401, Fig. 1).

For the lattice we use the centered Gaussian displacement law of a harmonic
thermal state and the lowering/raising matrix elements of the position operator.
Their squared magnitudes give the level variance ħ(2n+1)/(2Mω). The directional
Debye density is 3x² dx on 0 < x = ω/ω_D ≤ 1, with ħω_D = k_B Θ_D.
Only the positive-frequency modes contribute to the integral. Temperature is
absolute; zero occupation at T = 0 leaves the ground-state variance.

## ModelAssumptions

- **Dimensions and positivity**: Inherited `kB` (`J·K⁻¹`, `kB_pos : 0 < kB`); nuclear mass `mass` (`kg`, `mass_pos : 0 < mass`), speed of light `c` (`m·s⁻¹`, `c_pos : 0 < c`), reduced Planck constant `hbar` (`J·s`, `hbar_pos : 0 < hbar`), Debye temperature `theta` (`K`, `theta_pos : 0 < theta`), photon wavenumber `k` (`m⁻¹`, `k_pos : 0 < k`), and photon energy `photon` (`J`) linked by `dispersion : photon = hbar * k * c`.
- **Model choices**: Lattice vibrations follow an isotropic harmonic Debye spectrum `3 * x^2 dx` on `0 < x ≤ 1` with cutoff `ℏ * ω_D = kB * theta` (`cutoffVariance`, `debyeVariance`), Bose–Einstein mode occupation (`gibbsOccupation`, `oscillator_mean_occupation`), and a centered Gaussian nuclear displacement distribution (`gaussian_elastic_fraction`). Anharmonicity, localized defect modes, crystal anisotropy, and finite line-tail overlaps are excluded.
- **Validity window**: Free-nucleus nonrelativistic recoil is controlled by the dimensionless ratio `E / (mass * c^2) ≪ 1` with explicit error bound `(recoil R E)^2 / (2 * R)` (`nonrelativistic_recoil_error`), while lattice thermal suppression is controlled by reduced temperature `T / theta ≥ 0` (`thermalKernel`, `debye_spectral_decomposition`) with cold limit `T → 0⁺` (`debye_variance_cold_limit`, `debye_fraction_cold_limit`).
- **Failure modes**: Departing from the harmonic Debye spectrum or Gaussian displacement law invalidates `debye_fraction_zero` and `modelAssumptions_bridge`; negative `T` lies outside the physical model and the `T ≥ 0` hypotheses of `debye_spectral_decomposition` and `debye_fraction_strictAntiOn` (the totalized definitions extend constantly to the `T = 0` value on `T ≤ 0`, so the spectral-decomposition equality still holds formally there while strict anti-monotonicity fails). Independently of the Debye lattice assumptions, the free-nucleus conservation theorems (`relativistic_recoil_of_conservation`, `nonrelativistic_recoil_error`, `free_line_centers_of_conservation`) and the general Gaussian elastic identity `gaussian_elastic_fraction` still hold.
- **Prerequisite structure**: `ModelAssumptions` (12 local fields; `extends BoltzmannConstant`).
-/

namespace FormalChem.NuclearAndRadiochemistry.MossbauerRecoilFreeFraction

open Chemlib.Foundations.Premises
open Chemlib.StatisticalMechanics.HarmonicOscillatorEnsemble

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal

/-- Exact kinetic energy at photon momentum, with rest energy R = Mc². -/
def relativisticRecoil (R E : ℝ) : ℝ := Real.sqrt (R ^ 2 + E ^ 2) - R

/-- Nonrelativistic recoil, in rest-energy variables. -/
def recoil (R E : ℝ) : ℝ := E ^ 2 / (2 * R)

/-- Opposite recoil momentum and the positive mass-shell root determine kinetic energy. -/
theorem relativistic_recoil_of_conservation {R c E p K : ℝ} (htot : 0 ≤ R + K)
    (hmom : p * c = -E) (hshell : (R + K) ^ 2 = R ^ 2 + (p * c) ^ 2) :
    K = relativisticRecoil R E := by
  rw [hmom, neg_sq] at hshell
  rw [relativisticRecoil, ← hshell, Real.sqrt_sq htot]
  ring

theorem nonrelativistic_recoil_of_conservation {M c E p : ℝ} (hc : 0 < c)
    (hmom : p * c = -E) :
    p ^ 2 / (2 * M) = recoil (M * c ^ 2) E := by
  have hp : p = -E / c := (eq_div_iff hc.ne').2 hmom
  rw [hp, recoil]
  ring

/-- The leading recoil overestimates the exact value by at most E⁴/(8R³). -/
theorem nonrelativistic_recoil_error {R : ℝ} (hR : 0 < R) (E : ℝ) :
    0 ≤ recoil R E - relativisticRecoil R E ∧
    recoil R E - relativisticRecoil R E ≤ (recoil R E) ^ 2 / (2 * R) := by
  have hs := Real.sq_sqrt (show 0 ≤ R ^ 2 + E ^ 2 by positivity)
  have hK : 0 ≤ relativisticRecoil R E := by
    unfold relativisticRecoil
    have h := Real.sqrt_le_sqrt (show R ^ 2 ≤ R ^ 2 + E ^ 2 by nlinarith [sq_nonneg E])
    rwa [Real.sqrt_sq hR.le, ← sub_nonneg] at h
  have hid : recoil R E - relativisticRecoil R E = relativisticRecoil R E ^ 2 / (2 * R) := by
    unfold recoil relativisticRecoil
    field_simp
    nlinarith
  have hdiff : 0 ≤ recoil R E - relativisticRecoil R E := hid ▸ (by positivity)
  refine ⟨hdiff, ?_⟩
  rw [hid]
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hK (by linarith) 2) (by positivity)

/-- Ground-state rest energy R and upper-state rest energy R+Δ. -/
def emissionCenter (R Δ : ℝ) := Δ - recoil (R + Δ) Δ

def absorptionCenter (R Δ : ℝ) := Δ + recoil R Δ

/-- Eliminate the final nuclear four-momentum from each energy balance. -/
theorem free_line_centers_of_conservation {R Δ e a : ℝ} (hR : 0 < R) (hΔ : 0 < Δ)
    (hem : (R + Δ - e) ^ 2 = R ^ 2 + e ^ 2)
    (hab : (R + a) ^ 2 = (R + Δ) ^ 2 + a ^ 2) :
    e = emissionCenter R Δ ∧ a = absorptionCenter R Δ := by
  have hsum := add_pos hR hΔ
  unfold emissionCenter absorptionCenter recoil
  constructor <;> field_simp <;> nlinarith

/-- Rounded ground-state rest energy 53 GeV. Even the smaller (emission)
shift exceeds 400,000 natural widths; the separation exceeds 800,000. -/
theorem iron57_recoil_and_line_separation :
    let R : ℝ := 53000000000
    let Δ : ℝ := 14400
    let Γ : ℝ := 4.7 / 10 ^ 9
    400000 * Γ < Δ - emissionCenter R Δ ∧
      800000 * Γ < absorptionCenter R Δ - emissionCenter R Δ := by
  norm_num [emissionCenter, absorptionCenter, recoil]

/-- Occupation-number expectation in the Gibbs ensemble, with the common
ground-state Boltzmann factor canceled from numerator and denominator. -/
def gibbsOccupation (u : ℝ) :=
  (∑' n : ℕ, (n : ℝ) * Real.exp (-u) ^ n) / (∑' n : ℕ, Real.exp (-u) ^ n)

theorem oscillator_mean_occupation {u : ℝ} (hu : 0 < u) :
    gibbsOccupation u = 1 / (Real.exp u - 1) := by
  simpa only [meanOccupation, excitationPartition, neg_mul, neg_mul_eq_mul_neg,
    Real.exp_nat_mul, gibbsOccupation] using meanOccupation_eq hu

def recoilFreeFraction (k v : ℝ) := Real.exp (-(k ^ 2 * v))

/-- Elastic intensity equals the squared modulus of the thermal displacement amplitude. -/
theorem gaussian_elastic_fraction (k : ℝ) (v : ℝ≥0) :
    ‖charFun (gaussianReal 0 v) k‖ ^ 2 = recoilFreeFraction k v := by
  rw [charFun_gaussianReal, Complex.norm_exp, sq, ← Real.exp_add]
  unfold recoilFreeFraction
  congr 1
  simp [← Complex.ofReal_pow]
  ring

theorem fraction_tendsto_one_of_variance_tendsto_zero {α : Type*} {l : Filter α}
    {v : α → ℝ} (k : ℝ) (hv : Tendsto v l (𝓝 0)) :
    Tendsto (fun t => recoilFreeFraction k (v t)) l (𝓝 1) := by
  simpa [recoilFreeFraction, Function.comp_def] using (Real.continuous_exp.tendsto _).comp
    ((tendsto_const_nhds (x := k ^ 2)).mul hv).neg

/-- x times the Bose occupation, at reduced temperature t = T/Θ_D. -/
def thermalKernel (t x : ℝ) := if 0 < t then x / (Real.exp (x / t) - 1) else 0

/-- Ground-state variance of the cutoff oscillator, using ħω_D = k_B Θ_D. -/
def cutoffVariance (ℏ M kB θ : ℝ) := ℏ ^ 2 / (2 * M * kB * θ)

/-- In units ħ/(2Mω), the position variance in |n⟩ is the squared norm of
(a + a†)|n⟩. The two components lie in orthogonal number states. -/
def ladderVariance (n : ℕ) := Real.sqrt (n : ℝ) ^ 2 + Real.sqrt ((n : ℝ) + 1) ^ 2

def gibbsVarianceFactor (u : ℝ) :=
  (∑' n : ℕ, ladderVariance n * Real.exp (-u) ^ n) / (∑' n : ℕ, Real.exp (-u) ^ n)

private theorem gibbs_variance_factor {u : ℝ} (hu : 0 < u) :
    gibbsVarianceFactor u = 1 + 2 * (1 / (Real.exp u - 1)) := by
  have hw : Summable (fun n : ℕ => Real.exp (-u) ^ n) := by
    simpa only [neg_mul, neg_mul_eq_mul_neg, Real.exp_nat_mul] using (excitation_hasSum hu).summable
  have hz : (∑' n : ℕ, Real.exp (-u) ^ n) = (1 - Real.exp (-u))⁻¹ := by
    simpa only [excitationPartition, neg_mul, neg_mul_eq_mul_neg, Real.exp_nat_mul] using
      excitationPartition_eq hu
  have hq := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hu)
  have hn := hasSum_coe_mul_geometric_of_norm_lt_one
    (show ‖Real.exp (-u)‖ < 1 by rwa [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)])
  have hv (n : ℕ) : ladderVariance n = 1 + 2 * (n : ℝ) := by
    rw [ladderVariance, Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (by positivity)]
    ring
  rw [← oscillator_mean_occupation hu]
  simp_rw [gibbsVarianceFactor, gibbsOccupation, hv, add_mul, one_mul, mul_assoc]
  rw [hw.tsum_add (hn.summable.mul_left 2), tsum_mul_left, add_div, div_self
    (hz ▸ inv_ne_zero (sub_pos.mpr hq).ne'), mul_div_assoc]

/-- Variance of the oscillator at reduced frequency x, for cutoff variance A. -/
def modeVariance (A t x : ℝ) :=
  A / x * (if 0 < t then gibbsVarianceFactor (x / t) else ladderVariance 0)

/-- Mean-square displacement along the photon direction. -/
def debyeVariance (A θ T : ℝ) := ∫ x in (0 : ℝ)..1, 3 * x ^ 2 * modeVariance A (T / θ) x

private theorem kernel_bounds {t x : ℝ} (ht : 0 ≤ t) (hx : 0 < x) :
    0 ≤ thermalKernel t x ∧ thermalKernel t x ≤ t := by
  unfold thermalKernel
  split_ifs with h
  · have hden := sub_pos.mpr (Real.one_lt_exp_iff.mpr (div_pos hx h))
    refine ⟨div_nonneg hx.le hden.le, (div_le_iff₀ hden).2 ?_⟩
    have hl : x / t ≤ Real.exp (x / t) - 1 := by linarith [Real.add_one_le_exp (x / t)]
    linarith [(div_le_iff₀ h).mp hl]
  · exact ⟨le_rfl, ht⟩

private theorem kernel_integrable {t : ℝ} (ht : 0 ≤ t) :
    IntervalIntegrable (thermalKernel t) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  refine Integrable.mono' (g := fun _ => t) (integrableOn_const (by simp)) ?_ ?_
  · unfold thermalKernel
    split_ifs <;> apply Measurable.aestronglyMeasurable <;> fun_prop
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with x hx
    simpa [Real.norm_eq_abs, abs_of_nonneg (kernel_bounds ht hx.1).1] using (kernel_bounds ht hx.1).2

/-- Integrating the Debye density against the mode variance separates its
zero-point contribution ∫₀¹ x dx and its thermal occupation integral. -/
theorem debye_spectral_decomposition {A θ T : ℝ} (hθ : 0 < θ) (hT : 0 ≤ T) :
    debyeVariance A θ T = 3 * A * (1 / 2 + 2 * ∫ x in (0 : ℝ)..1, thermalKernel (T / θ) x) := by
  unfold debyeVariance
  calc
    _ = ∫ x in (0 : ℝ)..1, (3 * A) * (x + 2 * thermalKernel (T / θ) x) := by
      apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
      intro x hx
      unfold modeVariance thermalKernel
      dsimp only
      split_ifs with ht
      · rw [gibbs_variance_factor (div_pos hx.1 ht)]
        field_simp [ne_of_gt hx.1]
      · simp [ladderVariance]
        field_simp [ne_of_gt hx.1]
    _ = _ := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
        (show IntervalIntegrable (fun x : ℝ => x) volume 0 1 from continuous_id.intervalIntegrable ..) ((kernel_integrable (div_nonneg hT hθ.le)).const_mul 2),
        intervalIntegral.integral_const_mul, integral_id]
      norm_num

theorem debye_zero_point_variance {A θ : ℝ} (hA : 0 < A) (hθ : 0 < θ) :
    debyeVariance A θ 0 = 3 * A / 2 ∧ 0 < debyeVariance A θ 0 := by
  rw [debye_spectral_decomposition hθ le_rfl]
  simp [thermalKernel]
  constructor <;> linarith

private theorem thermal_integral_nonneg {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ ∫ x in (0 : ℝ)..1, thermalKernel t x := by
  apply intervalIntegral.integral_nonneg zero_le_one
  intro x hx
  rcases hx.1.eq_or_lt with h | h
  · simp [← h, thermalKernel]
  · exact (kernel_bounds ht h).1

private theorem thermal_integral_tendsto_zero {θ : ℝ} (hθ : 0 < θ) :
    Tendsto (fun T => ∫ x in (0 : ℝ)..1, thermalKernel (T / θ) x) (𝓝[>] 0) (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (show Tendsto (fun T : ℝ => T / θ) (𝓝[>] 0) (𝓝 0) by
      simpa using (show Tendsto (fun T : ℝ => T) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds).div_const θ)
  · filter_upwards [self_mem_nhdsWithin] with T hT
    exact thermal_integral_nonneg (div_nonneg (le_of_lt hT) hθ.le)
  · filter_upwards [self_mem_nhdsWithin] with T hT
    have ht := div_nonneg (le_of_lt hT) hθ.le
    simpa using intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one
      (kernel_integrable ht) (intervalIntegrable_const (c := T / θ))
      (fun x hx => (kernel_bounds ht hx.1).2)

theorem debye_variance_cold_limit (A : ℝ) {θ : ℝ} (hθ : 0 < θ) :
    Tendsto (debyeVariance A θ) (𝓝[>] 0) (𝓝 (3 * A / 2)) := by
  have hh := (tendsto_const_nhds (x := 3 * A)).mul
    ((tendsto_const_nhds (x := (1 / 2 : ℝ))).add
      ((tendsto_const_nhds (x := (2 : ℝ))).mul (thermal_integral_tendsto_zero hθ)))
  apply (show Tendsto _ _ (𝓝 (3 * A / 2)) by simpa [div_eq_mul_inv] using hh).congr'
  filter_upwards [self_mem_nhdsWithin] with T hT
  simpa [div_eq_mul_inv] using (debye_spectral_decomposition (A := A) hθ (le_of_lt hT)).symm

/-- At zero temperature the exponent involves the free recoil scale (ħk)²/(2M). -/
theorem debye_fraction_zero {ℏ M kB θ k : ℝ} (hh : 0 < ℏ) (hM : 0 < M)
    (hb : 0 < kB) (hθ : 0 < θ) (hk : 0 < k) :
    let A := cutoffVariance ℏ M kB θ
    recoilFreeFraction k (debyeVariance A θ 0) =
      Real.exp (-(3 * ((ℏ * k) ^ 2 / (2 * M)) / (2 * kB * θ))) ∧
      recoilFreeFraction k (debyeVariance A θ 0) ∈ Ioo 0 1 := by
  dsimp only
  have hA : 0 < cutoffVariance ℏ M kB θ := by unfold cutoffVariance; positivity
  rw [(debye_zero_point_variance hA hθ).1]
  unfold recoilFreeFraction
  constructor
  · congr 1
    unfold cutoffVariance
    ring
  · exact ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (by positivity))⟩

theorem debye_fraction_cold_limit (k A : ℝ) {θ : ℝ} (hθ : 0 < θ) :
    Tendsto (fun T => recoilFreeFraction k (debyeVariance A θ T)) (𝓝[>] 0)
      (𝓝 (recoilFreeFraction k (3 * A / 2))) :=
  (Real.continuous_exp.tendsto _).comp
    (((tendsto_const_nhds (x := k ^ 2)).mul (debye_variance_cold_limit A hθ)).neg)

private theorem kernel_strict_in_temperature {s t x : ℝ} (hs : 0 ≤ s) (hst : s < t)
    (hx : 0 < x) : thermalKernel s x < thermalKernel t x := by
  have ht := hs.trans_lt hst
  simp only [thermalKernel, ite_eq_left ht]
  have hd := sub_pos.mpr (Real.one_lt_exp_iff.mpr (div_pos hx ht))
  split_ifs with h
  · exact div_lt_div_of_pos_left hx hd (sub_lt_sub_right
      (Real.exp_lt_exp.mpr (div_lt_div_of_pos_left hx h hst)) 1)
  · exact div_pos hx hd

theorem debye_fraction_strictAntiOn {k A θ : ℝ} (hk : 0 < k) (hA : 0 < A) (hθ : 0 < θ) :
    StrictAntiOn (fun T => recoilFreeFraction k (debyeVariance A θ T)) (Ici 0) := by
  intro S hS T hT hST
  have hs := div_nonneg (show 0 ≤ S from hS) hθ.le
  have ht := div_nonneg (show 0 ≤ T from hT) hθ.le
  have hint := intervalIntegral.intervalIntegral_pos_of_pos_on
    ((kernel_integrable ht).sub (kernel_integrable hs))
    (fun x hx => sub_pos.mpr (kernel_strict_in_temperature hs
      ((div_lt_div_iff_of_pos_right hθ).2 hST) hx.1)) zero_lt_one
  rw [intervalIntegral.integral_sub (kernel_integrable ht) (kernel_integrable hs)] at hint
  unfold recoilFreeFraction
  apply Real.exp_lt_exp.mpr
  apply neg_lt_neg
  apply mul_lt_mul_of_pos_left _ (sq_pos_of_pos hk)
  rw [debye_spectral_decomposition hθ hS, debye_spectral_decomposition hθ hT]
  exact mul_lt_mul_of_pos_left (by linarith) (by positivity)

/-- Physical parameters and photon dispersion in a harmonic Debye solid. -/
structure ModelAssumptions extends BoltzmannConstant where
  mass : ℝ
  c : ℝ
  hbar : ℝ
  theta : ℝ
  k : ℝ
  photon : ℝ
  mass_pos : 0 < mass
  c_pos : 0 < c
  hbar_pos : 0 < hbar
  theta_pos : 0 < theta
  k_pos : 0 < k
  dispersion : photon = hbar * k * c

/-- The same photon sets the free recoil and the limiting elastic intensity. -/
theorem modelAssumptions_bridge (m : ModelAssumptions) :
    let A := cutoffVariance m.hbar m.mass m.kB m.theta
    let R := m.mass * m.c ^ 2
    let f := fun T => recoilFreeFraction m.k (debyeVariance A m.theta T)
    f 0 = Real.exp (-(3 * recoil R m.photon / (2 * m.kB * m.theta))) ∧
      f 0 ∈ Ioo 0 1 ∧ Tendsto f (𝓝[>] 0) (𝓝 (f 0)) ∧ StrictAntiOn f (Ici 0) ∧
      ∀ T ≥ 0, ∃ v : ℝ≥0, (v : ℝ) = debyeVariance A m.theta T ∧
        ‖charFun (gaussianReal 0 v) m.k‖ ^ 2 = f T := by
  dsimp only
  have hA : 0 < cutoffVariance m.hbar m.mass m.kB m.theta := by
    unfold cutoffVariance
    exact div_pos (sq_pos_of_pos m.hbar_pos)
      (mul_pos (mul_pos (mul_pos (by norm_num) m.mass_pos) m.kB_pos) m.theta_pos)
  obtain ⟨hz, hi⟩ := debye_fraction_zero m.hbar_pos m.mass_pos m.kB_pos m.theta_pos m.k_pos
  have hr : recoil (m.mass * m.c ^ 2) m.photon = (m.hbar * m.k) ^ 2 / (2 * m.mass) := by
    rw [m.dispersion, recoil]
    field_simp [m.c_pos.ne', m.mass_pos.ne']
  refine ⟨by rw [hr]; exact hz, hi, ?_, debye_fraction_strictAntiOn m.k_pos hA m.theta_pos, ?_⟩
  · rw [(debye_zero_point_variance hA m.theta_pos).1]
    exact debye_fraction_cold_limit _ _ m.theta_pos
  · intro T hT
    have hvariance : 0 ≤ debyeVariance (cutoffVariance m.hbar m.mass m.kB m.theta) m.theta T := by
      rw [debye_spectral_decomposition m.theta_pos hT]
      have := thermal_integral_nonneg (div_nonneg hT m.theta_pos.le)
      positivity
    exact ⟨⟨_, hvariance⟩, rfl, gaussian_elastic_fraction _ _⟩

/-- Concrete positive-mass, nonzero-momentum witness with strictly subunit intensity. -/
theorem model_exists : ∃ m : ModelAssumptions,
    0 < recoil (m.mass * m.c ^ 2) m.photon ∧
    recoilFreeFraction m.k (debyeVariance (cutoffVariance m.hbar m.mass m.kB m.theta) m.theta 0)
      ∈ Ioo 0 1 := by
  let m : ModelAssumptions :=
    { mass := 2, c := 3, hbar := 1, kB := 1, theta := 4, k := 2, photon := 6
      mass_pos := by norm_num
      c_pos := by norm_num
      hbar_pos := one_pos, kB_pos := one_pos
      theta_pos := by norm_num
      k_pos := by norm_num
      dispersion := by norm_num }
  exact ⟨m, by norm_num [m, recoil], (modelAssumptions_bridge m).2.1⟩

end

end FormalChem.NuclearAndRadiochemistry.MossbauerRecoilFreeFraction
