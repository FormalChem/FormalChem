module
public import FormalChem.SpectroscopyAndPhotochemistry.FermiGoldenRule
/-!
# Two-photon electric-dipole absorption
We retain the positive-frequency absorption branch of a classical weak field.
For a finite intermediate manifold, time ordering gives an energy-denominator
sum and a switch-on transient. Across the continuum observation band the
projected dipoles are constant, the density may vary, and the outer one-photon
resonances are excluded. The golden-rule limit concerns the coefficient in
perturbation theory, with the final energy integrated before taking long times.
Reference: M. Göppert-Mayer, *Über Elementarakte mit zwei Quantensprüngen*,
Annalen der Physik 9 (1931), 273–294.
## TwoPhotonAbsorptionModel
1. `TwoPhotonAbsorptionModel` supplies energies, frequencies, dipoles, positive ℏ and nonzero first
   detunings. `SecondColorAssumptions` supplies dipoles and nonzero detunings in reverse order.
   `BandAssumptions` requires a bounded nonnegative measurable integrable density continuous at
   the center and a positive outer gap on its nonzero set. `TwoColorBandAssumptions` adds the
   reverse gap. `BeamAssumptions` gives positive speed and permittivity. `ParityAssumptions`
   gives parity labels and an odd dipole matrix. `ThreeLevelAssumptions` gives positive ℏ and
   frequency, a detuned middle energy and two nonzero dipoles.
2. Two ordered dipole interactions connect the initial and final states via virtual levels.
3. In the long-time band limit the dimensionless product of duration and outer frequency gap
   grows without bound. No finite cutoff is specified.
4. A resonant intermediate state invalidates the off-resonance denominator. A closing outer gap
   removes uniform transient control.
5. `kernel_off_resonance` evaluates the time kernel for any nonzero frequency difference.
## Physical Scope
- Quantities use the units and types declared by this module.
- Positivity and regularity hypotheses mark its admissible regime.
- Equations follow the stated coordinates and constitutive conventions.
- Results cover the finite or asymptotic regime in their hypotheses.
- Behavior outside those hypotheses is not inferred by these results.
-/
@[expose] public section
namespace FormalChem.SpectroscopyAndPhotochemistry.TwoPhotonAbsorption
noncomputable section
open Complex MeasureTheory Filter
open scoped Topology BigOperators
open FermiGoldenRule
/-- Oscillating interaction-picture phase at angular detuning `d`. -/
def phase (d t : ℝ) : ℂ := Complex.exp (I * (d : ℂ) * t)
/-- Finite-time absorption integral, regular at resonance. -/
def kernel (d t : ℝ) : ℂ := ∫ s in 0..t, phase d s
/-- Finite-time kernel away from resonance. -/
theorem kernel_off_resonance {d : ℝ} (hd : d ≠ 0) (t : ℝ) :
    kernel d t = (phase d t - 1) / (I * d) := by
  simp [kernel, phase, integral_exp_mul_complex (mul_ne_zero I_ne_zero (ofReal_ne_zero.mpr hd))]
/-- The resonant kernel equals the elapsed time. -/
@[simp] theorem kernel_resonance (t : ℝ) : kernel 0 t = t := by
  simp [kernel, phase]
private lemma phase_norm (d t : ℝ) : ‖phase d t‖ = 1 := by
  simpa [phase, ofReal_mul, mul_assoc] using norm_exp_I_mul_ofReal (d * t)
private lemma kernel_bound {d : ℝ} (hd : d ≠ 0) (t : ℝ) :
    ‖kernel d t‖ ≤ 2 / |d| := by
  rw [kernel_off_resonance hd, norm_div, norm_mul, norm_I, one_mul, norm_real, Real.norm_eq_abs]
  apply div_le_div_of_nonneg_right _ (abs_nonneg _)
  have h := norm_sub_le (phase d t) 1
  norm_num [phase_norm] at h
  exact h
private lemma kernel_norm (d t : ℝ) :
    ‖kernel d t‖ = |t * Real.sinc (d * t / 2)| := by
  by_cases hd : d = 0
  · simp [hd]
  by_cases ht : t = 0
  · simp [ht, kernel]
  rw [kernel_off_resonance hd, norm_div, norm_mul, norm_I, one_mul, norm_real, Real.norm_eq_abs]
  have he : phase d t = Complex.exp (I * ((d * t : ℝ) : ℂ)) := by simp [phase, mul_assoc]
  rw [he, norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, ← abs_div,
    Real.sinc_of_ne_zero (div_ne_zero (mul_ne_zero hd ht) (by norm_num))]
  congr 1
  field_simp
private lemma phase_add (a b t : ℝ) : phase (a + b) t = phase a t * phase b t := by
  unfold phase
  rw [← Complex.exp_add]
  push_cast
  ring_nf
/-- Exact evaluation of the ordered double integral for one intermediate level.
The outer detuning and the sum detuning may vanish. -/
theorem ordered_integral {a : ℝ} (ha : a ≠ 0) (b t : ℝ) :
    (∫ s in 0..t, phase b s * (∫ u in 0..s, phase a u)) =
      (kernel (b + a) t - kernel b t) / (I * a) := by
  change (∫ s in 0..t, phase b s * kernel a s) = _
  simp_rw [kernel_off_resonance ha, ← mul_div_assoc, mul_sub, mul_one, ← phase_add]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_sub]
  · rfl
  all_goals apply Continuous.intervalIntegrable; unfold phase; fun_prop
/-- Energies and projected dipoles for a single chronological ordering.
The first color couples the initial level to the intermediate manifold. -/
structure TwoPhotonAbsorptionModel (ι : Type*) where
  /-- Reduced Planck constant. -/
  hbar : ℝ
  /-- Positive action scale. -/
  hbar_pos : 0 < hbar
  /-- Initial energy. -/
  initial : ℝ
  /-- Intermediate energies. -/
  energy : ι → ℝ
  /-- First angular frequency. -/
  first : ℝ
  /-- Second angular frequency. -/
  second : ℝ
  /-- Entrance dipoles. -/
  enter : ι → ℂ
  /-- Exit dipoles. -/
  leave : ι → ℂ
  /-- No resonant intermediate state. -/
  virtual : ∀ m, energy m - initial - hbar * first ≠ 0

variable {ι : Type*} [Fintype ι]

namespace TwoPhotonAbsorptionModel

/-- Final energy at two-photon resonance. -/
def center (p : TwoPhotonAbsorptionModel ι) := p.initial + p.hbar * (p.first + p.second)
/-- Energy detuning of an intermediate state. -/
def denominator (p : TwoPhotonAbsorptionModel ι) (m : ι) := p.energy m - p.initial - p.hbar *
  p.first
/-- Angular detuning of the second interaction. -/
def outer (p : TwoPhotonAbsorptionModel ι) (E : ℝ) (m : ι) := (E - p.energy m) / p.hbar - p.second
/-- Contribution of a virtual path. -/
def pathWeight (p : TwoPhotonAbsorptionModel ι) (m : ι) : ℂ :=
  p.leave m * p.enter m / (p.denominator m : ℂ)
/-- Coherent sum over intermediate states. -/
def matrixElement (p : TwoPhotonAbsorptionModel ι) : ℂ := ∑ m, p.pathWeight m

/-- The ordered second-order Dyson amplitude. Each absorption vertex uses
`-field/2` from the component proportional to `exp(-iωt)`. -/
def dyson (p : TwoPhotonAbsorptionModel ι) (field₁ field₂ E t : ℝ) : ℂ :=
  (-I / p.hbar) ^ 2 * ∑ m,
    ((-field₂ / 2 : ℝ) * p.leave m) * ((-field₁ / 2 : ℝ) * p.enter m) *
    ∫ s in 0..t, phase (p.outer E m) s *
      (∫ u in 0..s, phase (p.denominator m / p.hbar) u)

/-- Common field factor in the amplitude. -/
def prefactor (p : TwoPhotonAbsorptionModel ι) (f g : ℝ) : ℂ :=
  I / p.hbar * (f / 2 : ℝ) * (g / 2 : ℝ)
/-- Resonant part of the ordered amplitude. -/
def secular (p : TwoPhotonAbsorptionModel ι) (f g E t : ℝ) : ℂ :=
  p.prefactor f g * p.matrixElement * kernel ((E - p.center) / p.hbar) t
/-- Transient contribution from the outer detunings. -/
def transient (p : TwoPhotonAbsorptionModel ι) (f g E t : ℝ) : ℂ :=
  p.prefactor f g * ∑ m, p.pathWeight m * kernel (p.outer E m) t

/-- Decomposition into secular and transient terms. -/
theorem dyson_eq (p : TwoPhotonAbsorptionModel ι) (f g E t : ℝ) :
    p.dyson f g E t = p.secular f g E t - p.transient f g E t := by
  unfold dyson secular transient matrixElement
  rw [mul_assoc, Finset.sum_mul, ← mul_sub, ← Finset.sum_sub_distrib]
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m _
  have hh := p.hbar_pos.ne'
  have hd : p.denominator m ≠ 0 := p.virtual m
  have hs : p.outer E m + p.denominator m / p.hbar = (E - p.center) / p.hbar := by
    unfold outer denominator center
    field_simp
    ring
  rw [ordered_integral (div_ne_zero hd hh), hs]
  unfold prefactor pathWeight
  push_cast
  field_simp [hh, hd, I_ne_zero]

end TwoPhotonAbsorptionModel

/-- A bounded, integrable density, continuous at the two-photon energy.
A positive frequency gap separates the observation band from each outer
one-photon resonance of the abruptly switched-on field. -/
structure BandAssumptions (p : TwoPhotonAbsorptionModel ι) where
  /-- Final-state density. -/
  density : ℝ → ℝ
  /-- Nonnegative density. -/
  nonneg : ∀ E, 0 ≤ density E
  /-- Measurability of the density. -/
  measurable_density : Measurable density
  /-- Integrability of the density. -/
  integrable_density : Integrable density
  /-- Continuity at resonance. -/
  continuous_center : ContinuousAt density p.center
  /-- Density bound. -/
  bound : ℝ
  /-- Uniform bound on the density. -/
  bounded : ∀ E, density E ≤ bound
  /-- Minimum outer detuning. -/
  gap : ℝ
  /-- Positive frequency gap. -/
  gap_pos : 0 < gap
  /-- Separation throughout the band. -/
  separated : ∀ E, density E ≠ 0 → ∀ m, gap ≤ |p.outer E m|

private lemma kernel_measurable (t : ℝ) : Measurable (fun d => kernel d t) := by
  classical
  have he (d : ℝ) : kernel d t = if d = 0 then (t : ℂ) else
      (phase d t - 1) / (I * d) := by
    split_ifs with hd
    · simp [hd]
    · exact kernel_off_resonance hd t
  simp_rw [he]
  apply Measurable.ite (measurableSet_singleton 0) measurable_const
  unfold phase
  fun_prop

private lemma kernel_bound_time (d t : ℝ) : ‖kernel d t‖ ≤ |t| := by
  rw [kernel_norm, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sinc_le_one _)

namespace TwoPhotonAbsorptionModel

private def transientBound (p : TwoPhotonAbsorptionModel ι) (f g gap : ℝ) :=
  ‖p.prefactor f g‖ * ∑ m, ‖p.pathWeight m‖ * (2 / gap)

private lemma transient_le (p : TwoPhotonAbsorptionModel ι) (f g E t : ℝ) {gap : ℝ}
    (hg : 0 < gap) (hs : ∀ m, gap ≤ |p.outer E m|) :
    ‖p.transient f g E t‖ ≤ p.transientBound f g gap := by
  unfold transient transientBound
  rw [norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply (norm_sum_le _ _).trans (Finset.sum_le_sum _)
  intro m _
  rw [norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  exact (kernel_bound (abs_pos.mp (hg.trans_le (hs m))) _).trans
    (div_le_div_of_nonneg_left (by norm_num) hg (hs m))

/-- Explicit inverse-time bound throughout the detected band. -/
theorem transient_div_time_bound (p : TwoPhotonAbsorptionModel ι) (B : BandAssumptions p)
    (f g E : ℝ) (hE : B.density E ≠ 0) {t : ℝ} (ht : 0 < t) :
    ‖p.transient f g E t / t‖ ≤
      (‖p.prefactor f g‖ * ∑ m, ‖p.pathWeight m‖ * (2 / B.gap)) / t := by
  rw [norm_div, norm_real, Real.norm_of_nonneg ht.le]
  exact div_le_div_of_nonneg_right (p.transient_le f g E t B.gap_pos (B.separated E hE)) ht.le

/-- The transient contribution vanishes after division by time. -/
theorem transient_div_time_limit (p : TwoPhotonAbsorptionModel ι) (B : BandAssumptions p)
    (f g E : ℝ) (hE : B.density E ≠ 0) :
    Tendsto (fun t : ℝ => p.transient f g E t / t) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (g := fun t : ℝ => p.transientBound f g B.gap / t)
    (Eventually.of_forall fun _ => norm_nonneg _)
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    exact p.transient_div_time_bound B f g E hE ht
  · exact tendsto_const_nhds.div_atTop tendsto_id

private lemma transient_measurable (p : TwoPhotonAbsorptionModel ι) (f g t : ℝ) :
    Measurable (fun E => p.transient f g E t) := by
  unfold transient
  apply measurable_const.mul
  apply Finset.measurable_fun_sum
  intro m _
  apply measurable_const.mul
  exact (kernel_measurable t).comp (by unfold outer; fun_prop)

end TwoPhotonAbsorptionModel

private lemma probability_error {s r : ℂ} {K : ℝ} (hr : ‖r‖ ≤ K) :
    |‖s - r‖ ^ 2 - ‖s‖ ^ 2| ≤ K * (2 * ‖s‖ + K) := by
  rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  rw [mul_comm (‖s - r‖ + ‖s‖)]
  apply mul_le_mul _ _ (add_nonneg (norm_nonneg _) (norm_nonneg _)) ((norm_nonneg _).trans hr)
  · simpa using (abs_norm_sub_norm_le (s - r) s).trans (by simpa using hr)
  · linarith [norm_sub_le s r]

omit [Fintype ι] in
private lemma continuum_limit_with_transient (p : TwoPhotonAbsorptionModel ι) (B :
  BandAssumptions p)
    (f g : ℝ) (M : ℂ) (full remainder : ℝ → ℝ → ℂ)
    (split_amp : ∀ E t, full E t = p.prefactor f g * M * kernel ((E - p.center) / p.hbar) t -
      remainder E t)
    (hm : ∀ t, Measurable (fun E => remainder E t)) {K : ℝ} (hK : 0 ≤ K)
    (hbnd : ∀ E t, B.density E ≠ 0 → ‖remainder E t‖ ≤ K) :
    Tendsto (fun t : ℝ => (∫ E, ‖full E t‖ ^ 2 * B.density E) / t) atTop
      (𝓝 (2 * Real.pi / p.hbar * (|f / 2| * |g / 2| * ‖M‖) ^ 2 * B.density p.center)) := by
  let S := fun E t => p.prefactor f g * M * kernel ((E - p.center) / p.hbar) t
  let v := |f / 2| * |g / 2| * ‖M‖
  let A := ‖p.prefactor f g * M‖
  have hSm t : Measurable (fun E => S E t) :=
    measurable_const.mul ((kernel_measurable t).comp (by fun_prop))
  have hprob E t : ‖S E t‖ ^ 2 = firstOrderProbability p.hbar v (E - p.center) t := by
    simp [S, v, TwoPhotonAbsorptionModel.prefactor, kernel_norm, Real.norm_eq_abs, abs_of_pos
  p.hbar_pos,
      firstOrderProbability, mul_pow, div_pow, sq_abs]
    ring
  let err := fun t E : ℝ =>
    (‖full E t‖ ^ 2 - ‖S E t‖ ^ 2) / t * B.density E
  have herrm t : Measurable (err t) := by
    dsimp [err]
    simp_rw [split_amp]
    exact (((((hSm t).sub (hm t)).norm.pow_const 2).sub
      ((hSm t).norm.pow_const 2)).div_const t).mul B.measurable_density
  have he t E (ht : 0 < t) (hE : B.density E ≠ 0) :
      ‖err t E‖ ≤ K * (2 * ‖S E t‖ + K) / t * B.density E := by
    dsimp [err]
    rw [abs_mul, abs_div, abs_of_pos ht, abs_of_nonneg (B.nonneg E), split_amp]
    apply mul_le_mul_of_nonneg_right _ (B.nonneg E)
    apply div_le_div_of_nonneg_right _ ht.le
    exact probability_error (hbnd E t hE)
  have hS t E : ‖S E t‖ ≤ A * |t| := by
    dsimp only [S]
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (kernel_bound_time _ _) (norm_nonneg _)
  let C := K * (2 * A + K)
  have hb t (ht : 1 ≤ t) E : ‖err t E‖ ≤ C * B.density E := by
    by_cases hE : B.density E = 0
    · simp [err, hE]
    have ht' : 0 < t := by linarith
    apply (he t E ht' hE).trans
    apply mul_le_mul_of_nonneg_right _ (B.nonneg E)
    rw [div_le_iff₀ ht']
    have hs := hS t E
    rw [abs_of_pos ht'] at hs
    dsimp [C]
    calc K * (2 * ‖S E t‖ + K) ≤ K * (2 * (A * t) + K * t) := by
           gcongr
           exact le_mul_of_one_le_right hK ht
         _ = _ := by ring
  have hci := B.integrable_density.const_mul C
  have hlim : Tendsto (fun t => ∫ E, err t E) atTop (𝓝 (∫ _ : ℝ, (0 : ℝ))) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun E => C * B.density E)
    · exact Eventually.of_forall fun t => (herrm t).aestronglyMeasurable
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
      exact Eventually.of_forall (hb t ht)
    · exact hci
    · filter_upwards [volume.ae_ne p.center] with E hEc
      by_cases hE : B.density E = 0
      · simp [err, hE]
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      apply squeeze_zero' (g := fun t : ℝ => K * (2 * (A * (2 / |(E - p.center) / p.hbar|)) +
        K) / t * B.density E)
        (Eventually.of_forall fun _ => norm_nonneg _)
      · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
        apply (he t E ht hE).trans
        apply mul_le_mul_of_nonneg_right _ (B.nonneg E)
        apply div_le_div_of_nonneg_right _ ht.le
        apply mul_le_mul_of_nonneg_left _ hK
        apply add_le_add_left
        apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 2)
        dsimp only [S]
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left
          (kernel_bound (div_ne_zero (sub_ne_zero.mpr hEc) p.hbar_pos.ne') t) (norm_nonneg _)
      · simpa using (tendsto_const_nhds.div_atTop tendsto_id :
          Tendsto (fun t : ℝ => K * (2 * (A * (2 / |(E - p.center) / p.hbar|)) + K) / t)
            atTop (𝓝 0)).mul_const (B.density E)
  have hgold := golden_rate_limit p.hbar_pos p.center (fun _ => v) B.density
    continuousAt_const B.continuous_center (measurable_const.mul B.measurable_density)
    (M := v ^ 2 * B.bound) (fun E => by
      rw [abs_of_nonneg (mul_nonneg (sq_nonneg _) (B.nonneg E))]
      exact mul_le_mul_of_nonneg_left (B.bounded E) (sq_nonneg _))
  simp only [integral_zero] at hlim
  have htotal := hgold.add hlim
  rw [add_zero] at htotal
  apply htotal.congr'
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    have hsint : Integrable (fun E => ‖S E t‖ ^ 2 * B.density E) := by
      apply (B.integrable_density.const_mul ((A * |t|) ^ 2)).mono'
        (((hSm t).norm.pow_const 2).mul B.measurable_density).aestronglyMeasurable
      filter_upwards with E
      simp only [Pi.mul_apply]
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (B.nonneg E))]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hS t E) 2) (B.nonneg E)
    have heint := hci.mono' (herrm t).aestronglyMeasurable (Eventually.of_forall (hb t ht))
    simp_rw [← hprob]
    rw [← integral_div, ← integral_add (hsint.div_const t) heint, ← integral_div]
    apply integral_congr_ae
    filter_upwards with E
    dsimp [err]
    ring

/-- Long-time rate of the full ordered Dyson probability integrated over final
energy. The squared transient and its interference with the secular amplitude
both disappear in the rate. Setting both frequencies and field amplitudes equal
gives the monochromatic Göppert-Mayer coefficient. -/
theorem dyson_rate_limit (p : TwoPhotonAbsorptionModel ι) (B : BandAssumptions p) (f g : ℝ) :
    Tendsto (fun t : ℝ => (∫ E, ‖p.dyson f g E t‖ ^ 2 * B.density E) / t) atTop
      (𝓝 (2 * Real.pi / p.hbar * (|f / 2| * |g / 2| * ‖p.matrixElement‖) ^ 2 *
        B.density p.center)) := by
  apply continuum_limit_with_transient p B f g p.matrixElement (p.dyson f g) (p.transient f g)
    (p.dyson_eq f g) (p.transient_measurable f g) (K := p.transientBound f g B.gap)
  · unfold TwoPhotonAbsorptionModel.transientBound
    positivity [B.gap_pos]
  · exact fun E t hE => p.transient_le f g E t B.gap_pos (B.separated E hE)

/-- The other polarization supplies its own entrance dipole and virtual gap. -/
structure SecondColorAssumptions (p : TwoPhotonAbsorptionModel ι) where
  /-- Entrance dipoles for reversed order. -/
  enterSecond : ι → ℂ
  /-- Exit dipoles for reversed order. -/
  leaveFirst : ι → ℂ
  /-- Virtual intermediates in reverse order. -/
  virtualSecond : ∀ m, p.energy m - p.initial - p.hbar * p.second ≠ 0

/-- Exchange the chronological order of the two colors. -/
def reverseOrder (p : TwoPhotonAbsorptionModel ι) (q : SecondColorAssumptions p) :
  TwoPhotonAbsorptionModel ι :=
  { p with first := p.second, second := p.first, enter := q.enterSecond,
           leave := q.leaveFirst, virtual := q.virtualSecond }
/-- Coherent matrix element for both orderings. -/
def twoColorElement (p : TwoPhotonAbsorptionModel ι) (q : SecondColorAssumptions p) : ℂ :=
  ∑ m, (p.leave m * p.enter m / (p.denominator m : ℂ) +
    q.leaveFirst m * q.enterSecond m / ((p.energy m - p.initial - p.hbar * p.second : ℝ) : ℂ))
/-- The two mixed terms in the Dyson expansion share a final-energy resonance.
Their intermediate denominators use the frequency absorbed first. -/
theorem two_color_dyson (p : TwoPhotonAbsorptionModel ι) (q : SecondColorAssumptions p) (f g E
  t : ℝ) :
    p.dyson f g E t + (reverseOrder p q).dyson g f E t =
      p.prefactor f g * twoColorElement p q * kernel ((E - p.center) / p.hbar) t -
        (p.transient f g E t + (reverseOrder p q).transient g f E t) := by
  have hc : (reverseOrder p q).center = p.center := by
    simp [reverseOrder, TwoPhotonAbsorptionModel.center, add_comm]
  have hf : (reverseOrder p q).prefactor g f = p.prefactor f g := by
    unfold TwoPhotonAbsorptionModel.prefactor reverseOrder
    ring
  rw [p.dyson_eq, (reverseOrder p q).dyson_eq]
  unfold TwoPhotonAbsorptionModel.secular twoColorElement
  rw [hc, hf, Finset.sum_add_distrib, show (reverseOrder p q).hbar = p.hbar from rfl]
  change _ = p.prefactor f g * (p.matrixElement + (reverseOrder p q).matrixElement) * _ - _
  ring
/-- Both time orderings are observed through the same density of final states. -/
structure TwoColorBandAssumptions (p : TwoPhotonAbsorptionModel ι) (q : SecondColorAssumptions p)
    extends BandAssumptions p where
  /-- Reverse frequency gap. -/
  reverseGap : ℝ
  /-- Positive reverse gap. -/
  reverseGap_pos : 0 < reverseGap
  /-- Separation for reversed order. -/
  reverseSeparated : ∀ E, density E ≠ 0 → ∀ m, reverseGap ≤ |(reverseOrder p q).outer E m|
/-- The continuum rate for the mixed two-color channel includes interference
between the two time orderings. The same observation band must exclude outer
one-photon resonances for either ordering. -/
theorem two_color_rate_limit (p : TwoPhotonAbsorptionModel ι) (q : SecondColorAssumptions p)
    (B : TwoColorBandAssumptions p q) (f g : ℝ) :
    Tendsto (fun t : ℝ => (∫ E, ‖p.dyson f g E t + (reverseOrder p q).dyson g f E t‖ ^ 2 *
      B.density E) / t) atTop
      (𝓝 (2 * Real.pi / p.hbar * (|f / 2| * |g / 2| * ‖twoColorElement p q‖) ^ 2 *
        B.density p.center)) := by
  let r := reverseOrder p q
  apply continuum_limit_with_transient p B.toBandAssumptions f g (twoColorElement p q) _
    (fun E t => p.transient f g E t + r.transient g f E t)
    (two_color_dyson p q f g) (fun t => (p.transient_measurable f g t).add (r.transient_measurable g
      f t))
    (K := p.transientBound f g B.gap + r.transientBound g f B.reverseGap)
  · unfold TwoPhotonAbsorptionModel.transientBound
    positivity [B.gap_pos, B.reverseGap_pos]
  · intro E t hE
    exact (norm_add_le _ _).trans (add_le_add (p.transient_le f g E t B.gap_pos (B.separated E hE))
      (r.transient_le g f E t B.reverseGap_pos (B.reverseSeparated E hE)))
/-- Coincident colors and identical dipoles give two copies of the single
ordering when the photons are labeled. Removing this multiplicity gives the
single-field matrix element. -/
theorem identical_color_reduction (p : TwoPhotonAbsorptionModel ι) (q : SecondColorAssumptions p)
    (hw : p.first = p.second) (hi : q.enterSecond = p.enter) (hf : q.leaveFirst = p.leave) :
    twoColorElement p q / 2 = p.matrixElement := by
  simp only [twoColorElement, TwoPhotonAbsorptionModel.denominator, hi, hf, ← hw,
    Finset.sum_add_distrib, TwoPhotonAbsorptionModel.matrixElement,
  TwoPhotonAbsorptionModel.pathWeight]
  ring
/-- Conversion between real electric-field amplitude and cycle-averaged intensity. -/
structure BeamAssumptions where
  /-- Light speed. -/
  c : ℝ
  /-- Permittivity. -/
  epsilon : ℝ
  /-- Positive light speed. -/
  c_pos : 0 < c
  /-- Positive permittivity. -/
  epsilon_pos : 0 < epsilon

namespace BeamAssumptions

/-- Beam intensity as a function of field amplitude. -/
def intensity (b : BeamAssumptions) (field : ℝ) := b.c * b.epsilon * field ^ 2 / 2
/-- Two-photon absorption rate at a given intensity. -/
def twoPhotonRate (b : BeamAssumptions) (h rho : ℝ) (M : ℂ) (J : ℝ) :=
  goldenRate h (‖M‖ / (2 * b.c * b.epsilon)) rho * J ^ 2
/-- Rate expressed through the field amplitude. -/
theorem field_rate (b : BeamAssumptions) (h rho field : ℝ) (M : ℂ) :
    b.twoPhotonRate h rho M (b.intensity field) =
      2 * Real.pi / h * |field / 2| ^ 4 * ‖M‖ ^ 2 * rho := by
  unfold twoPhotonRate intensity goldenRate
  rw [show |field / 2| ^ 4 = (field / 2) ^ 4 by exact Even.pow_abs (by decide) _]
  field_simp [b.c_pos.ne', b.epsilon_pos.ne']
/-- Quadratic scaling with intensity. -/
theorem quadratic_scaling (b : BeamAssumptions) (h rho : ℝ) (M : ℂ) (a J : ℝ) :
    b.twoPhotonRate h rho M (a * J) = a ^ 2 * b.twoPhotonRate h rho M J := by
  unfold twoPhotonRate
  ring
/-- Positivity of the two-photon rate. -/
theorem rate_positive (b : BeamAssumptions) {h rho J : ℝ} {M : ℂ}
    (hh : 0 < h) (hr : 0 < rho) (hM : M ≠ 0) (hJ : 0 < J) :
    0 < b.twoPhotonRate h rho M J := by
  unfold twoPhotonRate goldenRate
  positivity [norm_pos_iff.mpr hM, b.c_pos, b.epsilon_pos]
/-- Strict increase of the rate with intensity. -/
theorem rate_strictMono (b : BeamAssumptions) {h rho : ℝ} {M : ℂ}
    (hh : 0 < h) (hr : 0 < rho) (hM : M ≠ 0) :
    StrictMonoOn (b.twoPhotonRate h rho M) (Set.Ici 0) := by
  intro x hx y hy hxy
  apply mul_lt_mul_of_pos_left ((sq_lt_sq₀ hx hy).mpr hxy)
  unfold goldenRate
  positivity [norm_pos_iff.mpr hM, b.c_pos, b.epsilon_pos]
/-- Cross-section in the convention in which the rate is cross-section times
squared photon flux. -/
def crossSection (b : BeamAssumptions) (h omega rho : ℝ) (M : ℂ) :=
  b.twoPhotonRate h rho M (h * omega)
/-- Rate as cross section times squared photon flux. -/
theorem rate_eq_flux_squared (b : BeamAssumptions) {h omega : ℝ} (hh : 0 < h)
    (hw : 0 < omega) (rho : ℝ) (M : ℂ) (J : ℝ) :
    b.twoPhotonRate h rho M J = b.crossSection h omega rho M * (J / (h * omega)) ^ 2 := by
  unfold crossSection twoPhotonRate
  field_simp
/-- The one-photon coupling is one dipole times half the field amplitude. -/
def onePhotonRate (b : BeamAssumptions) (h rho : ℝ) (d : ℂ) (J : ℝ) :=
  goldenRate h ‖d‖ rho / (2 * b.c * b.epsilon) * J
/-- One-photon rate expressed through the field. -/
theorem one_photon_field_rate (b : BeamAssumptions) (h rho field : ℝ) (d : ℂ) :
    b.onePhotonRate h rho d (b.intensity field) = goldenRate h (|field / 2| * ‖d‖) rho := by
  simp only [onePhotonRate, intensity, goldenRate, mul_pow, sq_abs]
  field_simp [b.c_pos.ne', b.epsilon_pos.ne']
/-- Linear intensity scaling of the one-photon rate. -/
theorem linear_scaling (b : BeamAssumptions) (h rho : ℝ) (d : ℂ) (a J : ℝ) :
    b.onePhotonRate h rho d (a * J) = a * b.onePhotonRate h rho d J := by
  unfold onePhotonRate
  ring
/-- Intensity scaling of the two-to-one photon rate ratio. -/
theorem ratio_scaling (b : BeamAssumptions) (h rho₂ rho₁ : ℝ) (M d : ℂ) (a J : ℝ) :
    b.twoPhotonRate h rho₂ M (a * J) / b.onePhotonRate h rho₁ d (a * J) =
      a * (b.twoPhotonRate h rho₂ M J / b.onePhotonRate h rho₁ d J) := by
  rw [b.quadratic_scaling, b.linear_scaling]
  by_cases ha : a = 0
  · simp [ha]
  field_simp

end BeamAssumptions

/-- Monochromatic weak-field rate, expressed in measured intensity. -/
theorem monochromatic_rate_limit (p : TwoPhotonAbsorptionModel ι) (B : BandAssumptions p)
    (b : BeamAssumptions) (hw : p.second = p.first) (field : ℝ) :
    Tendsto (fun t : ℝ => (∫ E, ‖p.dyson field field E t‖ ^ 2 * B.density E) / t) atTop
      (𝓝 (b.twoPhotonRate p.hbar (B.density (p.initial + 2 * p.hbar * p.first))
        p.matrixElement (b.intensity field))) := by
  have hc : p.center = p.initial + 2 * p.hbar * p.first := by
    unfold TwoPhotonAbsorptionModel.center
    rw [hw]
    ring
  rw [b.field_rate, ← hc]
  convert dyson_rate_limit p B field field using 2
  ring
/-- In a parity eigenbasis, `true` denotes gerade and `false` ungerade. -/
def paritySign (even : Bool) : ℂ := if even then 1 else -1
/-- Diagonal operator of parity signs. -/
def parityOperator [DecidableEq ι] (even : ι → Bool) : Matrix ι ι ℂ :=
  Matrix.diagonal (fun j => paritySign (even j))
/-- Basis vectors are parity eigenvectors. -/
theorem parity_eigenvector [DecidableEq ι] (even : ι → Bool) (j : ι) :
    (parityOperator even).mulVec (Pi.single j 1) = Pi.single j (paritySign (even j)) := by
  simp [parityOperator]
/-- Parity squared is the identity. -/
theorem parity_involution [DecidableEq ι] (even : ι → Bool) :
    parityOperator even * parityOperator even = 1 := by
  rw [parityOperator, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext j
  cases even j <;> simp [paritySign]

omit [Fintype ι] in
/-- Parity is self-adjoint. -/
theorem parity_selfadjoint [DecidableEq ι] (even : ι → Bool) :
    (parityOperator even).conjTranspose = parityOperator even := by
  rw [parityOperator, Matrix.diagonal_conjTranspose]
  congr 1
  funext j
  cases h : even j <;> simp [Pi.star_apply, paritySign, h]
/-- Parity is unitary. -/
theorem parity_unitary [DecidableEq ι] (even : ι → Bool) :
    (parityOperator even).conjTranspose * parityOperator even = 1 := by
  rw [parity_selfadjoint, parity_involution]
/-- Inversion changes the sign of each electric dipole component. -/
structure ParityAssumptions (ι : Type*) [Fintype ι] [DecidableEq ι] where
  /-- Even-parity indicator. -/
  even : ι → Bool
  /-- Dipole operator. -/
  dipole : Matrix ι ι ℂ
  /-- Odd parity of the dipole. -/
  odd : parityOperator even * dipole * parityOperator even = -dipole

namespace ParityAssumptions

variable [DecidableEq ι]

/-- Equal parities forbid an electric dipole transition. -/
theorem one_photon_forbidden (P : ParityAssumptions ι) {i f : ι} (hf : P.even f = P.even i) :
    P.dipole f i = 0 := by
  have h := congrArg (fun D : Matrix ι ι ℂ => D f i) P.odd
  simp only [parityOperator, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.neg_apply, hf] at h
  cases hi : P.even i <;> simp [hi, paritySign] at h <;> linear_combination (norm := ring) h / 2
/-- Each of the two vertices must flip parity, including with different
polarizations represented by two odd dipole components in the same basis. -/
theorem path_selection (P Q : ParityAssumptions ι) (basis : Q.even = P.even) {i m f : ι}
    (h : Q.dipole f m * P.dipole m i ≠ 0) :
    P.even m = !P.even i ∧ P.even f = !P.even m ∧ P.even f = P.even i := by
  have hmi : P.even m ≠ P.even i := fun e => h (by rw [P.one_photon_forbidden e, mul_zero])
  have hfm : P.even f ≠ P.even m := fun e => h (by
    rw [Q.one_photon_forbidden (by simpa only [basis] using e : Q.even f = Q.even m), zero_mul])
  revert hmi hfm
  cases P.even m <;> cases P.even i <;> cases P.even f <;> decide
/-- Opposite parities forbid a two-photon transition. -/
theorem two_photon_forbidden (P Q : ParityAssumptions ι) (basis : Q.even = P.even)
    (p : TwoPhotonAbsorptionModel ι) {i f : ι}
    (hi : ∀ m, p.enter m = P.dipole m i) (hf : ∀ m, p.leave m = Q.dipole f m)
    (hne : P.even f ≠ P.even i) : p.matrixElement = 0 := by
  apply Finset.sum_eq_zero
  intro m _
  unfold TwoPhotonAbsorptionModel.pathWeight
  rw [hi, hf, show Q.dipole f m * P.dipole m i = 0 from
    by_contra fun h => hne (P.path_selection Q basis h).2.2, zero_div]

end ParityAssumptions

/-- Three energy eigenstates with parities g, u, g, nonzero adjacent couplings,
and a nonresonant middle level. -/
structure ThreeLevelAssumptions where
  /-- Reduced Planck constant. -/
  hbar : ℝ
  /-- Photon frequency. -/
  omega : ℝ
  /-- Intermediate energy. -/
  middleEnergy : ℝ
  /-- Lower transition dipole. -/
  lowerDipole : ℂ
  /-- Upper transition dipole. -/
  upperDipole : ℂ
  /-- Positive action scale. -/
  hbar_pos : 0 < hbar
  /-- Positive frequency. -/
  omega_pos : 0 < omega
  /-- Off-resonant intermediate. -/
  detuned : middleEnergy ≠ hbar * omega
  /-- Nonzero lower dipole. -/
  lower_ne : lowerDipole ≠ 0
  /-- Nonzero upper dipole. -/
  upper_ne : upperDipole ≠ 0

namespace ThreeLevelAssumptions

/-- Dipole matrix for the three-level ladder. -/
def dipoles (a : ThreeLevelAssumptions) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![0, star a.lowerDipole, 0; a.lowerDipole, 0, star a.upperDipole; 0, a.upperDipole, 0]
/-- Alternating parities of the ladder. -/
def parity (a : ThreeLevelAssumptions) : ParityAssumptions (Fin 3) where
  even := ![true, false, true]
  dipole := a.dipoles
  odd := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [parityOperator, Matrix.mul_diagonal, Matrix.diagonal_mul, paritySign, dipoles]
/-- Ordered absorption data for the ladder. -/
def model (a : ThreeLevelAssumptions) : TwoPhotonAbsorptionModel (Fin 3) where
  hbar := a.hbar
  hbar_pos := a.hbar_pos
  initial := 0
  energy := ![0, a.middleEnergy, 2 * a.hbar * a.omega]
  first := a.omega
  second := a.omega
  enter := fun m => a.dipoles m 0
  leave := fun m => a.dipoles 2 m
  virtual := by
    intro m
    fin_cases m
    · simp [a.hbar_pos.ne', a.omega_pos.ne']
    · simpa using sub_ne_zero.mpr a.detuned
    · change 2 * a.hbar * a.omega - 0 - a.hbar * a.omega ≠ 0
      nlinarith [mul_pos a.hbar_pos a.omega_pos]
/-- The g-to-g transition has zero direct dipole, one surviving virtual path
and positive two-photon rate at positive density and intensity. -/
theorem allowed_transition (a : ThreeLevelAssumptions) (b : BeamAssumptions) {rho J : ℝ}
    (hr : 0 < rho) (hJ : 0 < J) :
    a.model.energy 2 = a.model.center ∧ a.dipoles 2 0 = 0 ∧
    a.model.matrixElement = a.upperDipole * a.lowerDipole / ((a.middleEnergy - a.hbar * a.omega :
      ℝ) : ℂ) ∧
    a.model.matrixElement ≠ 0 ∧ 0 < b.twoPhotonRate a.hbar rho a.model.matrixElement J := by
  have hM : a.model.matrixElement =
      a.upperDipole * a.lowerDipole / ((a.middleEnergy - a.hbar * a.omega : ℝ) : ℂ) := by
    simp [TwoPhotonAbsorptionModel.matrixElement, Fin.sum_univ_three,
  TwoPhotonAbsorptionModel.pathWeight,
      TwoPhotonAbsorptionModel.denominator, model, dipoles]
  have hn : a.model.matrixElement ≠ 0 := by
    rw [hM]
    exact div_ne_zero (mul_ne_zero a.upper_ne a.lower_ne) (ofReal_ne_zero.mpr (sub_ne_zero.mpr
      a.detuned))
  refine ⟨?_, a.parity.one_photon_forbidden (i := 0) (f := 2) rfl, hM, hn,
    b.rate_positive a.hbar_pos hr hn hJ⟩
  simp [model, TwoPhotonAbsorptionModel.center]
  ring
/-- In units ℏ = ω = 1, the levels 0, 1/2, 2 with unit adjacent
dipoles give a signed two-photon matrix element of −2. -/
def exampleLevels : ThreeLevelAssumptions where
  hbar := 1
  omega := 1
  middleEnergy := 1 / 2
  lowerDipole := 1
  upperDipole := 1
  hbar_pos := one_pos
  omega_pos := one_pos
  detuned := by norm_num
  lower_ne := one_ne_zero
  upper_ne := one_ne_zero
/-- An allowed two-photon transition in the example ladder. -/
theorem three_level_witness (b : BeamAssumptions) {rho J : ℝ} (hr : 0 < rho) (hJ : 0 < J) :
    exampleLevels.dipoles 2 0 = 0 ∧ exampleLevels.model.matrixElement = -2 ∧
      0 < b.twoPhotonRate 1 rho exampleLevels.model.matrixElement J := by
  obtain ⟨_, h₁, h₂, _, hW⟩ := exampleLevels.allowed_transition b hr hJ
  refine ⟨h₁, h₂.trans ?_, hW⟩
  norm_num [exampleLevels]

end ThreeLevelAssumptions

end

/-- Existence of three-level absorption data. -/
theorem TwoPhotonAbsorptionModel_nonempty : Nonempty (TwoPhotonAbsorptionModel (Fin 3)) :=
  ⟨ThreeLevelAssumptions.exampleLevels.model⟩

open ThreeLevelAssumptions (exampleLevels)

/-- Existence of an admissible observation band. -/
theorem bandAssumptions_nonempty : Nonempty (BandAssumptions exampleLevels.model) :=
  ⟨{ density := fun _ => 0
     nonneg := fun _ => le_rfl
     measurable_density := measurable_const
     integrable_density := MeasureTheory.integrable_zero _ _ _
     continuous_center := continuousAt_const
     bound := 0
     bounded := fun _ => le_rfl
     gap := 1
     gap_pos := zero_lt_one
     separated := fun _ h => (h rfl).elim }⟩
/-- Existence of second-color dipoles. -/
theorem secondColorAssumptions_nonempty : Nonempty (SecondColorAssumptions exampleLevels.model) :=
  ⟨⟨exampleLevels.model.enter, exampleLevels.model.leave, exampleLevels.model.virtual⟩⟩
/-- Existence of a common two-color band. -/
theorem twoColorBandAssumptions_nonempty :
    ∃ q : SecondColorAssumptions exampleLevels.model,
      Nonempty (TwoColorBandAssumptions exampleLevels.model q) := by
  obtain ⟨q⟩ := secondColorAssumptions_nonempty
  obtain ⟨B⟩ := bandAssumptions_nonempty
  exact ⟨q, ⟨⟨B, B.gap, B.gap_pos, B.separated⟩⟩⟩
/-- A nontrivial density satisfying the band conditions. -/
theorem nontrivial_bandAssumptions_witness :
    ∃ B : BandAssumptions exampleLevels.model,
      0 < B.density exampleLevels.model.center ∧ Continuous B.density ∧
        HasCompactSupport B.density := by
  let ρ : ℝ → ℝ := fun E => max 0 (1 - 4 * |E - 2|)
  have hc : Continuous ρ := by unfold ρ; fun_prop
  have hs : Function.support ρ ⊆ Set.Icc (7 / 4) (9 / 4) := by
    intro E hE
    have h : |E - 2| < 1 / 4 := by
      by_contra! h
      exact hE (max_eq_left (by linarith : 1 - 4 * |E - 2| ≤ 0))
    obtain ⟨hl, hu⟩ := abs_lt.mp h
    exact ⟨by linarith, by linarith⟩
  have hk := HasCompactSupport.of_support_subset_isCompact isCompact_Icc hs
  let B : BandAssumptions exampleLevels.model := {
    density := ρ
    nonneg := fun _ => le_max_left _ _
    measurable_density := hc.measurable
    integrable_density := hc.integrable_of_hasCompactSupport hk
    continuous_center := hc.continuousAt
    bound := 1
    bounded := fun E => max_le zero_le_one (sub_le_self _ (by positivity))
    gap := 1 / 4
    gap_pos := by norm_num
    separated := by
      intro E hE m
      obtain ⟨hl, hu⟩ := hs hE
      by_contra! h
      obtain ⟨h₁, h₂⟩ := abs_lt.mp h
      fin_cases m <;>
        norm_num [TwoPhotonAbsorptionModel.outer, ThreeLevelAssumptions.model, exampleLevels]
  at h₁ h₂ <;>
        linarith }
  refine ⟨B, ?_, hc, hk⟩
  norm_num [B, ρ, TwoPhotonAbsorptionModel.center, ThreeLevelAssumptions.model, exampleLevels]
/-- A nontrivial common band for the two orderings. -/
theorem nontrivial_twoColorBandAssumptions_witness :
    ∃ (q : SecondColorAssumptions exampleLevels.model)
      (B : TwoColorBandAssumptions exampleLevels.model q),
      0 < B.density exampleLevels.model.center ∧ Continuous B.density ∧
        HasCompactSupport B.density := by
  obtain ⟨B, hpos, hc, hk⟩ := nontrivial_bandAssumptions_witness
  let q : SecondColorAssumptions exampleLevels.model :=
    ⟨exampleLevels.model.enter, exampleLevels.model.leave, exampleLevels.model.virtual⟩
  exact ⟨q, ⟨B, B.gap, B.gap_pos, B.separated⟩, hpos, hc, hk⟩
/-- Existence of beam parameters. -/
theorem beamAssumptions_nonempty : Nonempty BeamAssumptions :=
  ⟨⟨1, 1, zero_lt_one, zero_lt_one⟩⟩
/-- Existence of a parity-odd dipole matrix. -/
theorem parityAssumptions_nonempty : Nonempty (ParityAssumptions (Fin 3)) := ⟨exampleLevels.parity⟩

end FormalChem.SpectroscopyAndPhotochemistry.TwoPhotonAbsorption
