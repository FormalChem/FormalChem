module

public import Chemlib.SpectroscopyAndPhotochemistry.TwoLevelRabi
public import Mathlib.Analysis.Fourier.Convolution
public import Mathlib.Analysis.Fourier.Inversion
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Fermi's golden rule and exponential depletion

The coefficient of the squared coupling in the exact Rabi population gives the
finite-time transition kernel. Integrating in final energy and then taking the
long-time limit gives the golden rule. The spectral weight must be continuous
at the initial energy to identify its point value. Constant fractional depletion
is an additional kinetic assumption on the time interval of exponential decay.

Reference: Cohen-Tannoudji, Diu and Laloë, *Quantum Mechanics*, Ch. XIII.

## Physical Scope
- Quantities use the units and types declared by this module.
- Positivity and regularity hypotheses mark its admissible regime.
- Equations follow the stated coordinates and constitutive conventions.
- Results cover the finite or asymptotic regime in their hypotheses.
- Behavior outside those hypotheses is not inferred by these results.
-/

@[expose] public section

namespace FormalChem.SpectroscopyAndPhotochemistry.FermiGoldenRule

noncomputable section

open Real MeasureTheory Set Filter FourierTransform
    Chemlib.SpectroscopyAndPhotochemistry.TwoLevelRabi
open scoped Topology Convolution Asymptotics

private lemma mul_sinc (x : ℝ) : x * sinc x = sin x := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [sinc_of_ne_zero hx]
    field_simp

/-- Finite-time probability at first order in the transition amplitude.
`v` is the modulus of the matrix element and `gap` the final minus initial energy. -/
def firstOrderProbability (hbar v gap t : ℝ) : ℝ :=
  (v / hbar) ^ 2 * t ^ 2 * sinc (gap / hbar * t / 2) ^ 2

/-- Exact Rabi population expressed with a continuous kernel, including zero detuning. -/
theorem rabi_population_sinc {omega delta : ℝ} {c : ℝ → State}
    (hc : GroundIVP omega delta c) (t : ℝ) :
    excitedPopulation c t = (omega / 2) ^ 2 * t ^ 2 *
      sinc (effectiveFrequency omega delta * t / 2) ^ 2 := by
  rw [excitedPopulation_eq hc, ← mul_sinc]
  by_cases hr : effectiveFrequency omega delta = 0
  · have h := Real.sq_sqrt (show 0 ≤ omega ^ 2 + delta ^ 2 by positivity)
    change effectiveFrequency omega delta ^ 2 = _ at h
    rw [hr] at h
    have ho : omega = 0 := by nlinarith [sq_nonneg delta, sq_nonneg omega]
    simp [ho]
  · field_simp

/-- Divide the exact population by the squared coupling parameter and let it
vanish at fixed observation time. This includes exact resonance. -/
theorem rabi_weak_coupling_limit (hbar v gap t : ℝ) :
    Tendsto (fun a : ℝ => excitedPopulation
      (rabiState (2 * (a * v / hbar)) (gap / hbar)) t / a ^ 2)
      (𝓝[≠] 0) (𝓝 (firstOrderProbability hbar v gap t)) := by
  let F := fun a : ℝ => (v / hbar) ^ 2 * t ^ 2 *
    sinc (effectiveFrequency (2 * (a * v / hbar)) (gap / hbar) * t / 2) ^ 2
  have hF : Continuous F := by unfold F effectiveFrequency; fun_prop
  have hzero : F 0 = firstOrderProbability hbar v gap t := by
    simp only [effectiveFrequency, zero_mul, zero_div, mul_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, zero_add, sqrt_sq_eq_abs, firstOrderProbability,
      mul_eq_mul_left_iff, mul_eq_zero, pow_eq_zero_iff, div_eq_zero_iff, F]
    rcases le_total 0 (gap / hbar) with h | h
    · simp [abs_of_nonneg h]
    · simp [abs_of_nonpos h, neg_mul, neg_div]
  rw [← hzero]
  apply (hF.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin] with a ha
  have h : a ≠ 0 := ha
  rw [rabi_population_sinc (rabiState_groundIVP _ _)]
  dsimp [F]
  field_simp

/-- The quadratic coefficient of the single-state perturbative probability at
short times is independent of the energy gap. -/
theorem first_order_short_time_limit (hbar v gap : ℝ) :
    Tendsto (fun t => firstOrderProbability hbar v gap t / t ^ 2) (𝓝[≠] 0)
      (𝓝 ((v / hbar) ^ 2)) := by
  have hc : Continuous (fun t : ℝ => (v / hbar) ^ 2 * sinc (gap / hbar * t / 2) ^ 2) := by
    fun_prop
  have h := (hc.continuousAt (x := 0)).tendsto
  simp only [mul_zero, zero_div, sinc_zero, one_pow, mul_one] at h
  apply (h.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : t ≠ 0 := ht
  unfold firstOrderProbability
  field_simp

private lemma sinc_sq_le (x : ℝ) : sinc x ^ 2 ≤ 1 := by
  simpa using (sq_le_sq.mpr (show |sinc x| ≤ |(1 : ℝ)| by simpa using abs_sinc_le_one x))

/-- For an exact ground-initialized Rabi trajectory the ground-state loss is
quadratic at short times, uniformly in detuning. -/
theorem rabi_survival_loss_isBigO {omega delta : ℝ} {c : ℝ → State}
    (hc : GroundIVP omega delta c) :
    (fun t => 1 - Complex.normSq (c t 0)) =O[𝓝 0] (fun t : ℝ => t ^ 2) := by
  refine Asymptotics.isBigO_iff.mpr ⟨(omega / 2) ^ 2, Eventually.of_forall fun t => ?_⟩
  have h := totalProbability_eq_one hc t
  change Complex.normSq (c t 0) + excitedPopulation c t = 1 at h
  rw [show 1 - Complex.normSq (c t 0) = excitedPopulation c t by linarith,
    rabi_population_sinc hc, Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (sq_nonneg _)]
  exact mul_le_of_le_one_right (by positivity) (sinc_sq_le _)

/-- The unnormalized sinc-squared kernel has integrable tails. -/
theorem integrable_sinc_sq : Integrable (fun x : ℝ => sinc x ^ 2) := by
  apply (integrable_inv_one_add_sq.const_mul 2).mono' (by fun_prop)
  filter_upwards with x
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  have h := congrArg (fun y : ℝ => y ^ 2) (mul_sinc x)
  nlinarith [sinc_sq_le x, Real.sin_sq_le_one x]

private def box : ℝ → ℂ := (Icc (-1 : ℝ) 1).indicator (fun _ => 1)

private lemma box_integrable : Integrable box :=
  (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const (by simp [Real.volume_Icc]))

private lemma box_fourier (w : ℝ) : 𝓕 box w = ↑(2 * sinc (2 * π * w)) := by
  let r := -(2 * π * w)
  let f := fun y : ℝ => Complex.exp (↑y * Complex.I)
  have h : 𝓕 box w = ∫ x in (-1 : ℝ)..1, f (r * x) := by
    rw [Real.fourier_real_eq_integral_exp_smul, intervalIntegral.integral_of_le (by norm_num),
      ← integral_Icc_eq_integral_Ioc, ← integral_indicator measurableSet_Icc]
    apply integral_congr_ae
    filter_upwards with x
    by_cases hx : x ∈ Icc (-1 : ℝ) 1 <;> simp [box, hx, f, r, mul_comm, mul_left_comm]
  rw [h]
  by_cases hr : r = 0
  · have hw : w = 0 := by simpa [r, Real.pi_ne_zero] using hr
    simp [hr, hw, f]
    norm_num
  have hs := intervalIntegral.smul_integral_comp_mul_left (a := -1) (b := 1) f r
  simp only [mul_neg_one, mul_one] at hs
  rw [show (∫ x in -r..r, f x) = _ from integral_exp_mul_I_eq_sinc r] at hs
  apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hr) (a := (r : ℂ))
  rw [Complex.real_smul] at hs
  rw [hs]
  simp [r]
  ring

private lemma box_convolution (x : ℝ) :
    (box ⋆[ContinuousLinearMap.mul ℂ ℂ] box) x =
      ↑(max (min 1 (x + 1) - max (-1) (x - 1)) 0) := by
  let s := Icc (max (-1) (x - 1)) (min 1 (x + 1))
  have h : (box ⋆[ContinuousLinearMap.mul ℂ ℂ] box) x = ∫ _y in s, (1 : ℂ) := by
    rw [convolution_def, ← integral_indicator (show MeasurableSet s from measurableSet_Icc)]
    apply integral_congr_ae
    filter_upwards with y
    have hm : y ∈ s ↔ y ∈ Icc (-1 : ℝ) 1 ∧ x - y ∈ Icc (-1 : ℝ) 1 := by
      simp only [s, mem_Icc, max_le_iff, le_min_iff]
      constructor <;> rintro ⟨⟨_, _⟩, _, _⟩ <;> exact ⟨⟨by linarith, by linarith⟩, by linarith,
        by linarith⟩
    by_cases hy : y ∈ Icc (-1 : ℝ) 1 <;> by_cases hz : x - y ∈ Icc (-1 : ℝ) 1 <;>
      simp [box, hm, hy, hz]
  rw [h, setIntegral_const, Real.volume_real_Icc, Complex.real_smul, mul_one]

/-- Fourier inversion of the convolution of two interval indicators at zero
fixes the exact mass of the unnormalized kernel. -/
theorem integral_sinc_sq : (∫ u : ℝ, sinc u ^ 2) = π := by
  let B := box ⋆[ContinuousLinearMap.mul ℂ ℂ] box
  have hB : Integrable B :=
    (box_integrable.convolution_integrand (L := ContinuousLinearMap.mul ℂ ℂ)
      box_integrable).integral_prod_left
  have hcont : Continuous B := by
    change Continuous (box ⋆[ContinuousLinearMap.mul ℂ ℂ] box)
    simp_rw [show (box ⋆[ContinuousLinearMap.mul ℂ ℂ] box) = _ from funext box_convolution]
    fun_prop
  have hF : 𝓕 B = fun w : ℝ => ((4 * sinc ((2 * π) * w) ^ 2 : ℝ) : ℂ) := by
    funext w
    rw [show 𝓕 B w = _ from Real.fourier_mul_convolution_eq box_integrable box_integrable w,
      box_fourier]
    push_cast
    ring
  have hi : Integrable (𝓕 B) := by
    rw [hF]
    exact ((integrable_sinc_sq.comp_mul_left' (show 2 * π ≠ 0 by positivity)).const_mul 4).ofReal
  have hinv := hB.fourierInv_fourier_eq hi (hcont.continuousAt (x := 0))
  rw [Real.fourierInv_eq', hF] at hinv
  have hB0 : B 0 = 2 := by rw [show B 0 = _ from box_convolution 0]; norm_num
  rw [hB0] at hinv
  simp only [inner_zero_right, mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero,
    one_smul] at hinv
  have h : (∫ v : ℝ, 4 * sinc (2 * π * v) ^ 2) = 2 := by exact_mod_cast hinv
  rw [integral_const_mul, Measure.integral_comp_mul_left (fun u : ℝ => sinc u ^ 2),
    abs_of_pos (by positivity), smul_eq_mul] at h
  field_simp at h
  linarith

/-- The integrated first-order population for a spectral weight per unit energy.
The energy argument of the kernel is centered at the initial energy `e`. -/
def continuumProbability (hbar e : ℝ) (w : ℝ → ℝ) (t : ℝ) : ℝ :=
  (t / hbar) ^ 2 * ∫ E, w E * sinc ((t / (2 * hbar)) * (E - e)) ^ 2

/-- Integrating the single-final-state probability against the density of states
gives the weighted continuum expression. -/
theorem continuum_eq_integral (hbar e t : ℝ) (v rho : ℝ → ℝ) :
    continuumProbability hbar e (fun E => v E ^ 2 * rho E) t =
      ∫ E, firstOrderProbability hbar (v E) (E - e) t * rho E := by
  rw [continuumProbability, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with E
  unfold firstOrderProbability
  rw [show (E - e) / hbar * t / 2 = t / (2 * hbar) * (E - e) by ring]
  ring

private lemma rescale_rate {hbar t : ℝ} (hh : 0 < hbar) (ht : 0 < t)
    (e : ℝ) (w : ℝ → ℝ) :
    continuumProbability hbar e w t / t =
      (2 / hbar) * ∫ u, w (e + 2 * hbar * u / t) * sinc u ^ 2 := by
  let a := t / (2 * hbar)
  have ha : 0 < a := by dsimp [a]; positivity
  let f := fun u => w (e + 2 * hbar * u / t) * sinc u ^ 2
  have he (E : ℝ) : e + 2 * hbar * (a * (E - e)) / t = E := by
    dsimp [a]
    field_simp
    ring
  have hshift : (∫ E, w E * sinc (a * (E - e)) ^ 2) = ∫ x, f (a * x) := by
    rw [← integral_sub_right_eq_self (fun x => f (a * x)) e]
    simp only [f, he]
  unfold continuumProbability
  rw [hshift, Measure.integral_comp_mul_left f a, abs_of_pos (inv_pos.mpr ha), smul_eq_mul]
  dsimp only [a, f]
  field_simp


/-- The energy kernels converge to a point mass of mass `2π/ℏ` against every
bounded measurable spectral weight continuous at the initial energy. -/
theorem continuum_rate_limit {hbar : ℝ} (hh : 0 < hbar) (e : ℝ) (w : ℝ → ℝ)
    (hm : Measurable w) (hc : ContinuousAt w e) {M : ℝ} (hb : ∀ E, |w E| ≤ M) :
    Tendsto (fun t => continuumProbability hbar e w t / t) atTop
      (𝓝 (2 * π / hbar * w e)) := by
  let F := fun t u : ℝ => w (e + 2 * hbar * u / t) * sinc u ^ 2
  have hi : Tendsto (fun t => ∫ u, F t u) atTop (𝓝 (∫ u : ℝ, w e * sinc u ^ 2)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun u => M * sinc u ^ 2)
    · exact Eventually.of_forall fun t => ((hm.comp (by fun_prop)).mul
        (Real.continuous_sinc.pow 2).measurable).aestronglyMeasurable
    · refine Eventually.of_forall fun t => Eventually.of_forall fun u => ?_
      dsimp [F]
      rw [abs_mul, abs_of_nonneg (sq_nonneg (sinc u))]
      exact mul_le_mul_of_nonneg_right (hb _) (sq_nonneg _)
    · exact integrable_sinc_sq.const_mul M
    · refine Eventually.of_forall fun u => ?_
      have h : Tendsto (fun t : ℝ => (2 * hbar * u) / t) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_id
      have he : Tendsto (fun t : ℝ => e + 2 * hbar * u / t) atTop (𝓝 e) := by
        simpa using h.const_add e
      exact (hc.tendsto.comp he).mul_const _
  rw [integral_const_mul, integral_sinc_sq] at hi
  rw [show 2 * π / hbar * w e = (2 / hbar) * (w e * π) by ring]
  apply (hi.const_mul (2 / hbar)).congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  exact (rescale_rate hh ht e w).symm

/-- Golden rule rate for matrix element modulus `v` and density of states `rho`. -/
def goldenRate (hbar v rho : ℝ) : ℝ := 2 * π / hbar * v ^ 2 * rho

/-- The physical continuum rate with separate matrix element and density.
Only their product needs to be bounded and measurable away from resonance. -/
theorem golden_rate_limit {hbar : ℝ} (hh : 0 < hbar) (e : ℝ) (v rho : ℝ → ℝ)
    (hv : ContinuousAt v e) (hr : ContinuousAt rho e)
    (hm : Measurable (fun E => v E ^ 2 * rho E)) {M : ℝ}
    (hb : ∀ E, |v E ^ 2 * rho E| ≤ M) :
    Tendsto (fun t => (∫ E, firstOrderProbability hbar (v E) (E - e) t * rho E) / t)
      atTop (𝓝 (goldenRate hbar (v e) (rho e))) := by
  simp_rw [← continuum_eq_integral]
  simpa only [goldenRate, mul_assoc] using
    continuum_rate_limit hh e _ hm ((hv.pow 2).mul hr) hb

/-- Scaling the matrix element by a real factor scales the rate quadratically. -/
theorem golden_rate_scaling (hbar a v rho : ℝ) :
    goldenRate hbar (a * v) rho = a ^ 2 * goldenRate hbar v rho := by
  unfold goldenRate
  ring

/-- With finite integrated spectral weight the continuum population itself has a
quadratic onset. Its coefficient uses the whole spectrum. -/
theorem continuum_short_time_limit (hbar e : ℝ) {w : ℝ → ℝ} (hw : Integrable w) :
    Tendsto (fun t => continuumProbability hbar e w t / t ^ 2) (𝓝[≠] 0)
      (𝓝 ((∫ E, w E) / hbar ^ 2)) := by
  have hi : Tendsto (fun t : ℝ => ∫ E, w E * sinc (t / (2 * hbar) * (E - e)) ^ 2)
      (𝓝 0) (𝓝 (∫ E, w E)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun E => ‖w E‖)
    · exact Eventually.of_forall fun t => hw.aestronglyMeasurable.mul (by fun_prop)
    · refine Eventually.of_forall fun t => Eventually.of_forall fun E => ?_
      rw [norm_mul, Real.norm_of_nonneg (sq_nonneg _)]
      exact mul_le_of_le_one_right (norm_nonneg _) (sinc_sq_le _)
    · exact hw.norm
    · refine Eventually.of_forall fun E => ?_
      have hc : Continuous (fun t : ℝ => w E * sinc (t / (2 * hbar) * (E - e)) ^ 2) := by
        fun_prop
      simpa using (hc.continuousAt (x := 0)).tendsto
  apply ((hi.div_const (hbar ^ 2)).mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have h : t ≠ 0 := ht
  unfold continuumProbability
  rw [div_pow]
  field_simp

/-- The normalized exponential realizes the kinetic assumption with the
continuum rate, including at the entrance time. -/
theorem exponential_depletion_solution (hbar v rho : ℝ) :
    let g := goldenRate hbar v rho
    let S := fun t : ℝ => exp (-g * t)
    S 0 = 1 ∧ ∀ t, HasDerivAt S (-g * S t) t := by
  dsimp only
  refine ⟨by simp, fun t => ?_⟩
  apply (((hasDerivAt_id t).const_mul (-(goldenRate hbar v rho))).exp).congr_deriv
  simp [mul_comm]

/-- Under constant fractional depletion on an observation interval the survival
is fixed by its entrance value. The rate is the same golden rule coefficient
that the continuum limit determines. -/
theorem exponential_survival_on {hbar v rho a b : ℝ} {S : ℝ → ℝ}
    (hS : ∀ x ∈ Icc a b, HasDerivAt S (-(goldenRate hbar v rho) * S x) x)
    {t : ℝ} (ht : t ∈ Icc a b) :
    S t = S a * exp (-(goldenRate hbar v rho) * (t - a)) := by
  let g := goldenRate hbar v rho
  let F := fun x => S x * exp (g * (x - a))
  have hd (x : ℝ) (hx : x ∈ Icc a b) : HasDerivAt F 0 x := by
    have he := (((hasDerivAt_id x).sub_const a).const_mul g).exp
    apply ((hS x hx).mul he).congr_deriv
    dsimp [g]
    ring
  have h := constant_of_has_deriv_right_zero (a := a) (b := b) (f := F)
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hd x ⟨hx.1, hx.2.le⟩).hasDerivWithinAt) t ht
  simp only [F, sub_self, mul_zero, Real.exp_zero, mul_one] at h
  rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, eq_div_iff (Real.exp_pos _).ne']
  exact h

/-- The normalized exponential law has linear initial loss of slope Γ. -/
theorem exponential_loss_linear (g : ℝ) :
    Tendsto (fun t => (1 - exp (-g * t)) / t) (𝓝[≠] 0) (𝓝 g) := by
  have hd : HasDerivAt (fun t : ℝ => 1 - exp (-g * t)) g 0 := by
    apply ((((hasDerivAt_id (0 : ℝ)).const_mul (-g)).exp).const_sub 1).congr_deriv
    simp
  simpa [div_eq_inv_mul] using hd.tendsto_slope_zero

/-- In units ℏ = 1, constant unit coupling and a Lorentzian density with unit
half-width have rate 2π at band center and quadratic onset coefficient π.
The normalized exponential with this rate realizes the depletion equation. -/
theorem lorentzian_witness :
    let rho := fun E : ℝ => (1 + E ^ 2)⁻¹
    Tendsto (fun t => (∫ E, firstOrderProbability 1 1 (E - 0) t * rho E) / t)
      atTop (𝓝 (2 * π)) ∧
    Tendsto (fun t => continuumProbability 1 0 rho t / t ^ 2) (𝓝[≠] 0) (𝓝 π) ∧
    (let S := fun t : ℝ => exp (-(2 * π) * t)
     S 0 = 1 ∧ ∀ t, HasDerivAt S (-(2 * π) * S t) t) := by
  dsimp only
  constructor
  · have h := golden_rate_limit (hbar := 1) one_pos 0 (fun _ => 1)
      (fun E => (1 + E ^ 2)⁻¹) continuousAt_const (by fun_prop (disch := positivity))
      (by fun_prop (disch := positivity)) (M := 1) (by
        intro E
        simp only [one_pow, one_mul, abs_of_pos (by positivity : 0 < (1 + E ^ 2)⁻¹)]
        exact inv_le_one_of_one_le₀ (by linarith [sq_nonneg E]))
    simpa [goldenRate] using h
  · constructor
    · simpa [integral_univ_inv_one_add_sq] using
        continuum_short_time_limit 1 0 integrable_inv_one_add_sq
    · simpa [goldenRate] using exponential_depletion_solution 1 1 1

end

end FormalChem.SpectroscopyAndPhotochemistry.FermiGoldenRule
