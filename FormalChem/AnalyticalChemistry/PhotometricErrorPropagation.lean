module

public import FormalChem.AnalyticalChemistry.BeerLambert
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Complex.ExponentialBounds

/-! # Photometric error propagation

## Physical scope

An ideal single-wavelength Beer-Lambert slab has a constant attenuation coefficient.
The physical domain requires absorptivity `0 < ε`, path length `0 < b`, and
transmittance `0 < T < 1`. We propagate deterministic transmittance perturbations
to first order, with amplitudes `σ` (additive), `σ * √T` (shot noise), and
`σ * T` (multiplicative). The model excludes stray light, source drift, spectral
overlap, nonlinear detector response, and statistical noise models.

Reference: Ingle and Crouch, Spectrochemical Analysis (1988), Ch. 2.

## PhotometricBeerLambertModel

1. `PhotometricBeerLambertModel ε b T` records `absorptivity_pos` and `path_pos` for the slab and
   `trans_pos` and `trans_lt_one` for the transmitted fraction.
2. A single attenuation coefficient relates absorbance to concentration. The derivative
   propagates a small change in transmittance with absorptivity and path length fixed.
3. Dimensionless transmittance satisfies `0 < T < 1`, so optical depth `-log T` is positive.
   For a local estimate, the perturbation should be small compared with `T`.
4. Stray light can dominate at low transmission. Near unit transmission the inferred
   concentration approaches zero, so a small absolute error can give a large relative error.
5. The minima at depths one and two follow from the additive and shot noise curves alone.
   Neither optimum requires values for absorptivity or path length.

## Physical Scope
- Quantities use the units and types declared by this module.
- Positivity and regularity hypotheses mark its admissible regime.
- Equations follow the stated coordinates and constitutive conventions.
- Results cover the finite or asymptotic regime in their hypotheses.
- Behavior outside those hypotheses is not inferred by these results.
-/

@[expose] public section

namespace FormalChem.AnalyticalChemistry.PhotometricErrorPropagation

open Real Set Filter
open scoped Topology

noncomputable section

/-- Decadic absorbance at a given transmittance. -/
def absorbance (T : ℝ) := -log T / log 10

/-- Concentration inferred from transmittance. -/
def concentration (ε b T : ℝ) := absorbance T / (ε * b)

/-- Relative concentration error under a transmittance perturbation. -/
def relativeError (σ T : ℝ) := σ / (T * -log T)

/-- With optical depth x = -log T, noise proportional to T^(1-p)
gives this relative error per unit noise amplitude. -/
def depthCurve (p x : ℝ) := exp (p * x) / x

/-- Error amplification as a function of transmittance. -/
def errorCurve (p T : ℝ) := depthCurve p (-log T)

/-- Positive optical parameters and admissible transmittance. -/
structure PhotometricBeerLambertModel (ε b T : ℝ) : Prop where
  absorptivity_pos : 0 < ε
  path_pos : 0 < b
  trans_pos : 0 < T
  trans_lt_one : T < 1

/-- The optical assumptions can be satisfied. -/
theorem PhotometricBeerLambertModel_nonempty : Nonempty (PhotometricBeerLambertModel 1 1 (1 /
  2)) := by
  exact ⟨by constructor <;> norm_num⟩

variable {ε b T p x : ℝ}

/-- Derivative of absorbance with respect to transmittance. -/
theorem absorbance_hasDerivAt (ht : 0 < T) (_h1 : T < 1) :
    HasDerivAt absorbance (-T⁻¹ / log 10) T :=
  ((hasDerivAt_log ht.ne').neg).div_const _

/-- The inferred concentration obeys the Beer–Lambert law. -/
theorem beer_lambert (hε : 0 < ε) (hb : 0 < b) (_ht : 0 < T) (_h1 : T < 1) :
    ε * b * concentration ε b T = absorbance T := by
  unfold concentration
  field_simp

/-- Transmittance derivative of the inferred concentration. -/
theorem concentration_hasDerivAt (hε : 0 < ε) (hb : 0 < b) (ht : 0 < T) (h1 : T < 1) :
    HasDerivAt (concentration ε b) (-T⁻¹ / log 10 / (ε * b)) T := by
  have hden := (mul_pos hε hb).ne'
  convert (absorbance_hasDerivAt ht h1).div (hasDerivAt_const T (ε * b)) hden using 1
  · rfl
  · field_simp
    ring

/-- The decadic coefficient ε contributes `log 10 * ε * c` to the attenuation rate
in natural optical depth. The transmitted fraction determines the concentration. -/
theorem transmittance_of_radiativeAttenuation {c l : ℝ} {I : ℝ → ℝ}
    (hε : 0 < ε) (hc : 0 < c) (hl : 0 < l) (h₀ : 0 < I 0)
    (h : BeerLambert.RadiativeAttenuation (log 10 * ε * c) I l) :
    let T := I l / I 0
    0 < T ∧ T < 1 ∧ absorbance T = ε * l * c ∧ concentration ε l T = c := by
  have hten : 0 < log 10 := log_pos (by norm_num)
  have hT : I l / I 0 = exp (-(log 10 * ε * c) * l) := by
    rw [BeerLambert.radiativeAttenuation_unique hl.le h l ⟨hl.le, le_rfl⟩,
      mul_div_cancel_left₀ _ h₀.ne']
  have hA : absorbance (I l / I 0) = ε * l * c := by
    rw [absorbance, hT, log_exp, div_eq_iff hten.ne']
    ring
  refine ⟨hT.symm ▸ exp_pos _, ?_, hA, ?_⟩
  · rw [hT, exp_lt_one_iff]
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos (mul_pos (mul_pos hten hε) hc)) hl
  · rw [concentration, hA, mul_div_cancel_left₀ _ (mul_pos hε hl).ne']

/-- Differential formula for relative concentration error. -/
theorem differential_relative_error (h : PhotometricBeerLambertModel ε b T) (dT : ℝ) :
    |deriv (concentration ε b) T * dT / concentration ε b T| = relativeError |dT| T := by
  obtain ⟨hε, hb, ht, h1⟩ := h
  have hl := log_neg ht h1
  have hten : 0 < log 10 := log_pos (by norm_num)
  rw [(concentration_hasDerivAt hε hb ht h1).deriv, concentration, absorbance, relativeError,
    abs_div, abs_mul, abs_div, abs_div, abs_neg, abs_inv, abs_of_pos ht,
    abs_div, abs_div, abs_neg, abs_of_neg hl, abs_of_pos hten, abs_of_pos (mul_pos hε hb)]
  field_simp

/-- Propagation of additive transmittance noise. -/
theorem additive_error (ht : 0 < T) (_h1 : T < 1) (σ : ℝ) :
    relativeError σ T = σ * errorCurve 1 T := by
  simp [relativeError, errorCurve, depthCurve, exp_neg, exp_log ht, div_eq_mul_inv, mul_comm]

/-- Propagation of shot noise. -/
theorem shot_noise_error (ht : 0 < T) (h1 : T < 1) (σ : ℝ) :
    relativeError (σ * √T) T = σ * errorCurve (1 / 2) T := by
  have he : exp (1 / 2 * -log T) = (√T)⁻¹ := by
    rw [show 1 / 2 * -log T = -(log T / 2) by ring, exp_neg, exp_half, exp_log ht]
  unfold relativeError errorCurve depthCurve
  rw [he]
  have hl : log T ≠ 0 := (log_neg ht h1).ne
  have _hs := Real.sqrt_pos.2 ht
  field_simp
  nlinarith [Real.sq_sqrt ht.le, congrArg (fun y : ℝ => σ * y) (Real.sq_sqrt ht.le)]

/-- Derivative of the error curve in optical depth. -/
theorem depthCurve_hasDerivAt (hx : 0 < x) (p : ℝ) :
    HasDerivAt (depthCurve p) (exp (p*x) * (p*x-1) / x^2) x := by
  convert (((hasDerivAt_id x).const_mul p).exp.div (hasDerivAt_id x) hx.ne') using 1
  · rfl
  · simp [id]
    ring

/-- Transmittance derivative of the error curve. -/
theorem errorCurve_hasDerivAt (ht : 0 < T) (h1 : T < 1) (p : ℝ) :
    HasDerivAt (errorCurve p)
      ((exp (p * -log T) * (p * -log T - 1) / (-log T)^2) * -T⁻¹) T :=
  (depthCurve_hasDerivAt (neg_pos.mpr (log_neg ht h1)) p).comp T
    (hasDerivAt_log ht.ne').neg

private theorem depth_min (hp : 0 < p) (hx : 0 < x) (hne : x ≠ p⁻¹) :
    depthCurve p p⁻¹ < depthCurve p x := by
  have hi := inv_pos.mpr hp
  rcases lt_or_gt_of_ne hne with h | h
  · apply strictAntiOn_of_deriv_neg (convex_Ioc 0 p⁻¹) _ _ ⟨hx, h.le⟩ ⟨hi, le_rfl⟩ h
    · exact fun y hy => (depthCurve_hasDerivAt hy.1 p).continuousAt.continuousWithinAt
    · intro y hy
      rw [interior_Ioc] at hy
      rw [(depthCurve_hasDerivAt hy.1 p).deriv]
      have hh := mul_lt_mul_of_pos_left hy.2 hp
      rw [mul_inv_cancel₀ hp.ne'] at hh
      exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (exp_pos _) (sub_neg.mpr hh))
        (sq_pos_of_pos hy.1)
  · apply strictMonoOn_of_deriv_pos (f := depthCurve p) (convex_Ici p⁻¹) _ _
      (show p⁻¹ ≤ p⁻¹ from le_rfl) (show x ∈ Ici p⁻¹ from h.le) h
    · exact fun y hy => (depthCurve_hasDerivAt (hi.trans_le hy) p).continuousAt.continuousWithinAt
    · intro y hy
      rw [interior_Ici] at hy
      have hh := mul_lt_mul_of_pos_left (show p⁻¹ < y from hy) hp
      rw [mul_inv_cancel₀ hp.ne'] at hh
      rw [(depthCurve_hasDerivAt (hi.trans hy) p).deriv]
      exact div_pos (mul_pos (exp_pos _) (sub_pos.mpr hh)) (sq_pos_of_pos (hi.trans hy))

private theorem curve_min (hp : 0 < p) (ht : 0 < T) (h1 : T < 1)
    (hne : T ≠ exp (-p⁻¹)) : errorCurve p (exp (-p⁻¹)) < errorCurve p T := by
  simp only [errorCurve, log_exp, neg_neg]
  apply depth_min hp (neg_pos.mpr (log_neg ht h1))
  intro e
  apply hne
  rw [← e, neg_neg, exp_log ht]

/-- Unique optimum for additive noise. -/
theorem additive_unique_min (ht : 0 < T) (h1 : T < 1) (hne : T ≠ exp (-1)) :
    errorCurve 1 (exp (-1)) < errorCurve 1 T := by
  simpa only [inv_one] using curve_min (p := 1) zero_lt_one ht h1
    (by simpa only [inv_one] using hne)

/-- Unique optimum for shot noise. -/
theorem shot_noise_unique_min (ht : 0 < T) (h1 : T < 1) (hne : T ≠ exp (-2)) :
    errorCurve (1/2) (exp (-2)) < errorCurve (1/2) T := by
  have hi : (1 / 2 : ℝ)⁻¹ = 2 := by norm_num
  simpa only [hi] using curve_min (p := 1/2) (by norm_num) ht h1 (by rwa [hi])

/-- Absorbances corresponding to the two noise optima. -/
theorem optimum_absorbances :
    absorbance (exp (-1)) = 1 / log 10 ∧ absorbance (exp (-2)) = 2 / log 10 ∧
    |absorbance (exp (-1)) - 0.4343| < 0.00005 ∧
    |absorbance (exp (-2)) - 0.8686| < 0.00005 := by
  have ht : 0 < log 10 := log_pos (by norm_num)
  simp only [absorbance, log_exp, neg_neg, true_and, abs_lt]
  constructor <;> constructor
  all_goals first
    | rw [sub_lt_iff_lt_add, div_lt_iff₀ ht]
    | rw [lt_sub_iff_add_lt, lt_div_iff₀ ht]
  all_goals rw [log_ten_eq]
  all_goals linarith [log_two_gt_d9, log_two_lt_d9, log_five_gt_d9, log_five_lt_d9]

/-- Under additive transmittance noise, equality holds exactly at unit optical depth. -/
theorem radiativeAttenuation_error_bound {c l : ℝ} {I : ℝ → ℝ}
    (hε : 0 < ε) (hc : 0 < c) (hl : 0 < l) (h₀ : 0 < I 0)
    (h : BeerLambert.RadiativeAttenuation (log 10 * ε * c) I l) :
    let T := I l / I 0
    errorCurve 1 (exp (-1)) ≤ errorCurve 1 T ∧
      (errorCurve 1 (exp (-1)) = errorCurve 1 T ↔ ε * l * c = 1 / log 10) := by
  obtain ⟨ht, h1, hA, _⟩ := transmittance_of_radiativeAttenuation hε hc hl h₀ h
  have hopt : ε * l * c = 1 / log 10 ↔ I l / I 0 = exp (-1) := by
    have hten : 0 < log 10 := log_pos (by norm_num)
    rw [← hA, ← optimum_absorbances.1, absorbance, absorbance, div_left_inj₀ hten.ne', neg_inj]
    exact log_injOn_pos.eq_iff ht (exp_pos _)
  rw [hopt]
  by_cases he : I l / I 0 = exp (-1)
  · simp [he]
  · have hlt := additive_unique_min ht h1 he
    exact ⟨hlt.le, iff_of_false hlt.ne he⟩

/-- Limiting error at vanishing transmittance. -/
theorem errorCurve_at_zero (hp : 0 < p) : Tendsto (errorCurve p) (𝓝[>] 0) atTop := by
  have h := (tendsto_exp_mul_div_rpow_atTop 1 p hp).comp
    (tendsto_neg_atBot_atTop.comp tendsto_log_nhdsGT_zero)
  change Tendsto (fun t : ℝ => exp (p * -log t) / -log t) _ _
  simpa only [Function.comp_def, Real.rpow_one] using h

/-- Limiting error near complete transmission. -/
theorem errorCurve_at_one (p : ℝ) : Tendsto (errorCurve p) (𝓝[<] 1) atTop := by
  have hd : Tendsto (fun t : ℝ => -log t) (𝓝[<] 1) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa [Pi.neg_def] using (continuousAt_log one_ne_zero).neg.tendsto.mono_left
        (show 𝓝[<] (1 : ℝ) ≤ 𝓝 1 from nhdsWithin_le_nhds)
    · filter_upwards [self_mem_nhdsWithin, (lt_mem_nhds zero_lt_one : Ioi (0 : ℝ) ∈ 𝓝 1)
        |> mem_nhdsWithin_of_mem_nhds] with t ht hpos
      exact neg_pos.mpr (log_neg hpos ht)
  have hn : Tendsto (fun t : ℝ => exp (p * -log t)) (𝓝[<] 1) (𝓝 1) := by
    simpa [Function.comp_def] using Real.continuous_exp.continuousAt.tendsto.comp
      ((tendsto_nhdsWithin_iff.mp hd).1.const_mul p)
  apply (hn.pos_mul_atTop zero_lt_one (tendsto_inv_nhdsGT_zero.comp hd)).congr'
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (lt_mem_nhds zero_lt_one : Ioi (0 : ℝ) ∈ 𝓝 1)] with t h1 ht
  change exp (p * -log t) * (-log t)⁻¹ = exp (p * -log t) / -log t
  rw [eq_div_iff (neg_pos.mpr (log_neg ht h1)).ne', mul_assoc,
    inv_mul_cancel₀ (neg_pos.mpr (log_neg ht h1)).ne', mul_one]

/-- Relative error under multiplicative noise. -/
theorem multiplicative_error (ht : 0 < T) (_h1 : T < 1) (σ : ℝ) :
    relativeError (σ*T) T = σ / -log T := by
  unfold relativeError
  rw [mul_comm T, mul_div_mul_right _ _ ht.ne']

/-- Fractional transmittance noise favors smaller T and hence larger absorbance. -/
theorem multiplicative_strictMono (hσ : 0 < x) :
    StrictMonoOn (fun t => relativeError (x*t) t) (Ioo 0 1) := by
  intro a ha b hb hab
  dsimp only
  rw [multiplicative_error ha.1 ha.2, multiplicative_error hb.1 hb.2]
  exact div_lt_div_of_pos_left hσ (neg_pos.mpr (log_neg hb.1 hb.2))
    (neg_lt_neg (log_lt_log ha.1 hab))

/-- Beer–Lambert inversion and its differential error formula. -/
theorem PhotometricBeerLambertModel_bridge (h : PhotometricBeerLambertModel ε b T) (dT : ℝ) :
    ε * b * concentration ε b T = absorbance T ∧
      |deriv (concentration ε b) T * dT / concentration ε b T| =
        |dT| * errorCurve 1 T :=
  ⟨beer_lambert h.absorptivity_pos h.path_pos h.trans_pos h.trans_lt_one,
    (differential_relative_error h dT).trans (additive_error h.trans_pos h.trans_lt_one _)⟩

end

end FormalChem.AnalyticalChemistry.PhotometricErrorPropagation
