module

public import FormalChem.SpectroscopyAndPhotochemistry.DopplerBroadening
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Kubo stochastic theory of the absorption line shape

Stationary exponential frequency modulation with a single correlation time and
no population relaxation. The frequency-fluctuation correlation function is
`C t = Δ ^ 2 * exp (-|t| / τ_c)`. The Kubo phase-relaxation function is the
double time integral `g t = ∫ s in 0..t, (t - s) * C s`, with closed form
`g t = Δ ^ 2 * τ_c ^ 2 * (exp (-t / τ_c) - 1 + t / τ_c)` for `t ≥ 0`. The dipole
relaxation is `Φ t = exp (-g |t|)` and the absorption line shape is the real
Fourier cosine transform `I ω = (1 / π) ∫ t in Ioi 0, cos (ω t) * Φ t`.

Two scaling limits are derived by dominated convergence. In the fast-fluctuation
(motional narrowing) limit `τ_c → 0` at fixed `Γ = Δ ^ 2 τ_c` the line approaches
the Lorentzian `(1 / π) Γ / (ω ^ 2 + Γ ^ 2)` of full width `2 Γ`. In the
slow-fluctuation (static) limit `τ_c → ∞` at fixed `Δ` the line approaches the
Gaussian of root-mean-square width `Δ`, whose full width at half maximum reuses
`DopplerBroadening.halfWidth`.

Reference: Kubo, Note on the Stochastic Theory of Resonance Absorption,
Journal of the Physical Society of Japan 9 (1954), 935-944.

## Physical Scope
- Quantities use the units and types declared by this module.
- Positivity and regularity hypotheses mark its admissible regime.
- Equations follow the stated coordinates and constitutive conventions.
- Results cover the finite or asymptotic regime in their hypotheses.
- Behavior outside those hypotheses is not inferred by these results.
-/

@[expose] public section

namespace FormalChem.SpectroscopyAndPhotochemistry.LineShapeTheory

noncomputable section

open Real MeasureTheory Filter Set
open scoped Topology

/-- Stationary exponential frequency-fluctuation correlation function. -/
def corr (Δ τc t : ℝ) : ℝ := Δ ^ 2 * exp (-|t| / τc)

/-- Kubo phase-relaxation function, closed form valid for `t ≥ 0`. -/
def kuboPhase (Δ τc t : ℝ) : ℝ := Δ ^ 2 * τc ^ 2 * (exp (-t / τc) - 1 + t / τc)

/-- Dipole autocorrelation (relaxation) function `Φ t = exp (-g |t|)`. -/
def dipoleRelax (Δ τc t : ℝ) : ℝ := exp (-kuboPhase Δ τc |t|)

/-- Absorption line shape: real Fourier cosine transform of `Φ`. -/
def lineShape (Δ τc ω : ℝ) : ℝ :=
  (1 / π) * ∫ t in Ioi (0 : ℝ), cos (ω * t) * dipoleRelax Δ τc t

/-- Target Lorentzian with half width `Γ`. -/
def lorentzian (Γ ω : ℝ) : ℝ := (1 / π) * Γ / (ω ^ 2 + Γ ^ 2)

/-- Target Gaussian with root-mean-square width `Δ`. -/
def gaussianShape (Δ ω : ℝ) : ℝ := (1 / (√(2 * π) * Δ)) * exp (-ω ^ 2 / (2 * Δ ^ 2))

/-! ## Calculus of the phase-relaxation function -/

/-- A continuously differentiable function that vanishes at `0` and has a
nonnegative derivative on `[0, ∞)` is itself nonnegative there. Proved through
the fundamental theorem of calculus. -/
private theorem nonneg_of_hasDerivAt {f f' : ℝ → ℝ} (hd : ∀ s, HasDerivAt f (f' s) s)
    (hc : Continuous f') (h0 : f 0 = 0) (hpos : ∀ s, 0 ≤ s → 0 ≤ f' s) {x : ℝ}
    (hx : 0 ≤ x) : 0 ≤ f x := by
  have hint : IntervalIntegrable f' volume 0 x := hc.intervalIntegrable _ _
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s) hint
  rw [h0, sub_zero] at hftc
  rw [← hftc]
  exact intervalIntegral.integral_nonneg hx fun s hs => hpos s hs.1

/-- The Kubo phase vanishes at time zero. -/
theorem kuboPhase_zero (Δ τc : ℝ) : kuboPhase Δ τc 0 = 0 := by
  simp [kuboPhase]

/-- The Kubo phase-relaxation function is the double time integral of the
correlation function, written as a single interval integral via the FTC. -/
theorem kuboPhase_eq_intervalIntegral (Δ : ℝ) {τc : ℝ} (hτ : 0 < τc) {t : ℝ}
    (ht : 0 ≤ t) : kuboPhase Δ τc t = ∫ s in (0 : ℝ)..t, (t - s) * corr Δ τc s := by
  have hτ0 : τc ≠ 0 := hτ.ne'
  have hcongr : (∫ s in (0 : ℝ)..t, (t - s) * corr Δ τc s)
      = ∫ s in (0 : ℝ)..t, (t - s) * (Δ ^ 2 * exp (-s / τc)) := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le ht] at hs
    simp only [corr, abs_of_nonneg hs.1]
  rw [hcongr]
  have hderiv : ∀ s ∈ uIcc (0 : ℝ) t,
      HasDerivAt (fun s => Δ ^ 2 * τc * (exp (-s / τc) * (s + τc - t)))
        ((t - s) * (Δ ^ 2 * exp (-s / τc))) s := by
    intro s _
    have h1 : HasDerivAt (fun s : ℝ => -s / τc) (-1 / τc) s := by
      simpa using ((hasDerivAt_id s).neg.div_const τc)
    have h2 : HasDerivAt (fun s : ℝ => exp (-s / τc)) (exp (-s / τc) * (-1 / τc)) s := h1.exp
    have h3 : HasDerivAt (fun s : ℝ => s + τc - t) 1 s := by
      simpa using ((hasDerivAt_id s).add_const τc).sub_const t
    have h4 := (h2.mul h3).const_mul (Δ ^ 2 * τc)
    convert h4 using 1
    field_simp
    ring
  have hint : IntervalIntegrable (fun s => (t - s) * (Δ ^ 2 * exp (-s / τc))) volume 0 t :=
    (by fun_prop : Continuous fun s => (t - s) * (Δ ^ 2 * exp (-s / τc))).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [kuboPhase, neg_zero, zero_div, exp_zero]
  field_simp
  ring

/-- Elementary derivative of `t ↦ exp (-t / τc)`. -/
private theorem hasDerivAt_exp_neg_div (τc t : ℝ) :
    HasDerivAt (fun t : ℝ => exp (-t / τc)) (exp (-t / τc) * (-1 / τc)) t :=
  (by simpa using ((hasDerivAt_id t).neg.div_const τc) : HasDerivAt (fun t : ℝ =>
    -t / τc) (-1 / τc) t).exp

/-- First derivative `g'(t) = Δ² τc (1 - exp (-t / τc))`. -/
theorem hasDerivAt_kuboPhase (Δ : ℝ) {τc : ℝ} (hτ : τc ≠ 0) (t : ℝ) :
    HasDerivAt (kuboPhase Δ τc) (Δ ^ 2 * τc * (1 - exp (-t / τc))) t := by
  have h2 := hasDerivAt_exp_neg_div τc t
  have h3 : HasDerivAt (fun t : ℝ => t / τc) (1 / τc) t := (hasDerivAt_id t).div_const τc
  have h4 := ((h2.sub_const 1).add h3).const_mul (Δ ^ 2 * τc ^ 2)
  have hval : Δ ^ 2 * τc ^ 2 * (exp (-t / τc) * (-1 / τc) + 1 / τc)
      = Δ ^ 2 * τc * (1 - exp (-t / τc)) := by field_simp; ring
  rw [hval] at h4
  exact h4

/-- Second derivative `g''(t) = Δ² exp (-t / τc)`. -/
theorem hasDerivAt_kuboPhase_deriv (Δ : ℝ) {τc : ℝ} (hτ : τc ≠ 0) (t : ℝ) :
    HasDerivAt (fun t => Δ ^ 2 * τc * (1 - exp (-t / τc))) (Δ ^ 2 * exp (-t / τc)) t := by
  have h2 := hasDerivAt_exp_neg_div τc t
  have h4 := ((hasDerivAt_const t (1 : ℝ)).sub h2).const_mul (Δ ^ 2 * τc)
  have hval : Δ ^ 2 * τc * (0 - exp (-t / τc) * (-1 / τc)) = Δ ^ 2 * exp (-t / τc) := by
    field_simp; ring
  rw [hval] at h4
  exact h4

/-- The first derivative is strictly positive for `t > 0`. -/
theorem kuboPhase_deriv_pos {Δ τc t : ℝ} (hΔ : 0 < Δ) (hτ : 0 < τc) (ht : 0 < t) :
    0 < Δ ^ 2 * τc * (1 - exp (-t / τc)) := by
  have hlt : exp (-t / τc) < 1 := by
    rw [exp_lt_one_iff, neg_div]
    exact neg_neg_of_pos (div_pos ht hτ)
  have : 0 < Δ ^ 2 * τc := by positivity
  nlinarith [this, hlt]

/-- The second derivative is strictly positive. -/
theorem kuboPhase_secondDeriv_pos {Δ τc t : ℝ} (hΔ : 0 < Δ) :
    0 < Δ ^ 2 * exp (-t / τc) := by positivity

/-- The phase-relaxation function is nonnegative on `[0, ∞)`. -/
theorem kuboPhase_nonneg {Δ τc : ℝ} (hτ : 0 < τc) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ kuboPhase Δ τc t := by
  refine nonneg_of_hasDerivAt (f' := fun t => Δ ^ 2 * τc * (1 - exp (-t / τc)))
    (fun s => hasDerivAt_kuboPhase Δ hτ.ne' s) (by fun_prop) (kuboPhase_zero Δ τc) ?_ ht
  intro s hs
  have hle : exp (-s / τc) ≤ 1 := by
    rw [exp_le_one_iff, neg_div]
    exact neg_nonpos.mpr (div_nonneg hs hτ.le)
  have : 0 ≤ Δ ^ 2 * τc := by positivity
  nlinarith [this, hle]

/-- The dipole relaxation function is strictly positive. -/
theorem dipoleRelax_pos (Δ τc t : ℝ) : 0 < dipoleRelax Δ τc t := exp_pos _

/-- The dipole relaxation function is even. -/
theorem dipoleRelax_even (Δ τc t : ℝ) : dipoleRelax Δ τc (-t) = dipoleRelax Δ τc t := by
  simp [dipoleRelax, abs_neg]

/-! ## Taylor comparison bounds for `exp (-u)` -/

private theorem exp_neg_le_one {u : ℝ} (hu : 0 ≤ u) : exp (-u) ≤ 1 :=
  exp_le_one_iff.mpr (neg_nonpos.mpr hu)

private theorem hasDerivAt_rexp_neg (u : ℝ) :
    HasDerivAt (fun u : ℝ => exp (-u)) (-exp (-u)) u := by
  simpa using ((hasDerivAt_id u).neg.exp)

/-- `0 ≤ -1 + u + exp (-u)` for `u ≥ 0` (nonnegativity of the second Taylor error). -/
private theorem exp_neg_quad_deriv {u : ℝ} (hu : 0 ≤ u) : 0 ≤ -1 + u + exp (-u) := by
  refine nonneg_of_hasDerivAt (f := fun u => -1 + u + exp (-u)) (f' := fun u => 1 - exp (-u))
    ?_ (by fun_prop) ?_ ?_ hu
  · intro s
    have h := ((hasDerivAt_const s (-1 : ℝ)).add (hasDerivAt_id s)).add (hasDerivAt_rexp_neg s)
    have hv : (0 + 1 : ℝ) + -exp (-s) = 1 - exp (-s) := by ring
    rw [hv] at h; exact h
  · rw [neg_zero, exp_zero]; ring
  · intro s hs; linarith [exp_neg_le_one hs]

/-- Second-order upper bound `exp (-u) ≤ 1 - u + u² / 2` for `u ≥ 0`. -/
private theorem exp_neg_upper {u : ℝ} (hu : 0 ≤ u) : exp (-u) ≤ 1 - u + u ^ 2 / 2 := by
  have h0 : 0 ≤ 1 - u + u ^ 2 / 2 - exp (-u) := by
    refine nonneg_of_hasDerivAt (f := fun u => 1 - u + u ^ 2 / 2 - exp (-u))
      (f' := fun u => -1 + u + exp (-u)) ?_ (by fun_prop) ?_ ?_ hu
    · intro s
      have h := (((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)).add
        ((hasDerivAt_pow 2 s).div_const 2)).sub (hasDerivAt_rexp_neg s)
      have hv : (0 - 1 + ↑(2 : ℕ) * s ^ (2 - 1) / 2) - -exp (-s) = -1 + s + exp (-s) := by norm_num
      rw [hv] at h; exact h
    · rw [neg_zero, exp_zero]; ring
    · intro s hs; exact exp_neg_quad_deriv hs
  linarith

/-- Third-order lower bound `1 - u + u² / 2 - u³ / 6 ≤ exp (-u)` for `u ≥ 0`. -/
private theorem exp_neg_lower {u : ℝ} (hu : 0 ≤ u) :
    1 - u + u ^ 2 / 2 - u ^ 3 / 6 ≤ exp (-u) := by
  have h0 : 0 ≤ exp (-u) - 1 + u - u ^ 2 / 2 + u ^ 3 / 6 := by
    refine nonneg_of_hasDerivAt (f := fun u => exp (-u) - 1 + u - u ^ 2 / 2 + u ^ 3 / 6)
      (f' := fun u => 1 - u + u ^ 2 / 2 - exp (-u)) ?_ (by fun_prop) ?_ ?_ hu
    · intro s
      have h := ((((hasDerivAt_rexp_neg s).sub_const 1).add (hasDerivAt_id s)).sub
        ((hasDerivAt_pow 2 s).div_const 2)).add ((hasDerivAt_pow 3 s).div_const 6)
      have hv : -exp (-s) + 1 - ↑(2 : ℕ) * s ^ (2 - 1) / 2 + ↑(3 : ℕ) * s ^ (3 - 1) / 6
          = 1 - s + s ^ 2 / 2 - exp (-s) := by norm_num; ring
      rw [hv] at h; exact h
    · rw [neg_zero, exp_zero]; ring
    · intro s hs; linarith [exp_neg_upper hs]
  linarith

private theorem phase_shape_bounds {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ u ^ 2 / 2 - (exp (-u) - 1 + u) ∧ u ^ 2 / 2 - (exp (-u) - 1 + u) ≤ u ^ 3 / 6 :=
  ⟨by linarith [exp_neg_upper hu], by linarith [exp_neg_lower hu]⟩

/-! ## Scaling bounds -/

/-- Fast-fluctuation bound: with `Γ = Δ² τc`, `0 ≤ Γ t - g t ≤ Γ τc` for `t ≥ 0`. -/
theorem kuboPhase_fast_bound {Δ τc t : ℝ} (hτ : 0 < τc) (ht : 0 ≤ t) :
    0 ≤ Δ ^ 2 * τc * t - kuboPhase Δ τc t ∧
      Δ ^ 2 * τc * t - kuboPhase Δ τc t ≤ Δ ^ 2 * τc * τc := by
  have hτ0 := hτ.ne'
  have hid : Δ ^ 2 * τc * t - kuboPhase Δ τc t = Δ ^ 2 * τc ^ 2 * (1 - exp (-t / τc)) := by
    simp only [kuboPhase]; field_simp; ring
  rw [hid]
  have h1 : exp (-t / τc) ≤ 1 := by
    rw [exp_le_one_iff, neg_div]; exact neg_nonpos.mpr (div_nonneg ht hτ.le)
  have h2 : 0 ≤ exp (-t / τc) := (exp_pos _).le
  have hc : 0 ≤ Δ ^ 2 * τc ^ 2 := by positivity
  exact ⟨by nlinarith [mul_nonneg hc (sub_nonneg.mpr h1)], by nlinarith [mul_nonneg hc h2]⟩

/-- Slow-fluctuation Taylor bound: `0 ≤ ½ Δ² t² - g t ≤ Δ² t³ / (6 τc)` for `t ≥ 0`. -/
theorem kuboPhase_slow_bound {Δ τc t : ℝ} (hτ : 0 < τc) (ht : 0 ≤ t) :
    0 ≤ 1 / 2 * Δ ^ 2 * t ^ 2 - kuboPhase Δ τc t ∧
      1 / 2 * Δ ^ 2 * t ^ 2 - kuboPhase Δ τc t ≤ Δ ^ 2 * t ^ 3 / (6 * τc) := by
  have hτ0 := hτ.ne'
  obtain ⟨hlo, hup⟩ := phase_shape_bounds (div_nonneg ht hτ.le)
  have hid : 1 / 2 * Δ ^ 2 * t ^ 2 - kuboPhase Δ τc t
      = Δ ^ 2 * τc ^ 2 * ((t / τc) ^ 2 / 2 - (exp (-(t / τc)) - 1 + t / τc)) := by
    simp only [kuboPhase, neg_div]; field_simp
  have hid2 : Δ ^ 2 * t ^ 3 / (6 * τc) = Δ ^ 2 * τc ^ 2 * ((t / τc) ^ 3 / 6) := by
    field_simp
  rw [hid, hid2]
  have hc : 0 ≤ Δ ^ 2 * τc ^ 2 := by positivity
  exact ⟨mul_nonneg hc hlo, mul_le_mul_of_nonneg_left hup hc⟩

/-- The phase-relaxation function is monotone in the correlation time. -/
theorem kuboPhase_mono_tau {Δ τ₁ τ₂ t : ℝ} (hτ₁ : 0 < τ₁) (hle : τ₁ ≤ τ₂) (ht : 0 ≤ t) :
    kuboPhase Δ τ₁ t ≤ kuboPhase Δ τ₂ t := by
  have hτ₂ : 0 < τ₂ := lt_of_lt_of_le hτ₁ hle
  rw [kuboPhase_eq_intervalIntegral Δ hτ₁ ht, kuboPhase_eq_intervalIntegral Δ hτ₂ ht]
  refine intervalIntegral.integral_mono_on ht
    ((by unfold corr; fun_prop : Continuous fun s => (t - s) * corr Δ τ₁ s).intervalIntegrable _ _)
    ((by unfold corr; fun_prop : Continuous fun s => (t - s) * corr Δ τ₂ s).intervalIntegrable _ _)
    ?_
  intro s hs
  have hs0 : 0 ≤ s := hs.1
  refine mul_le_mul_of_nonneg_left ?_ (by linarith [hs.2] : (0 : ℝ) ≤ t - s)
  unfold corr
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg Δ)
  rw [exp_le_exp, abs_of_nonneg hs0, neg_div, neg_div, neg_le_neg_iff,
    div_eq_mul_one_div s τ₂, div_eq_mul_one_div s τ₁]
  exact mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le hτ₁ hle) hs0

/-! ## Integrability, symmetry and the central peak -/

/-- Exponential domination of the dipole relaxation on `[0, ∞)`. -/
private theorem dipoleRelax_le (Δ : ℝ) {τc t : ℝ} (hτ : 0 < τc) (ht : 0 ≤ t) :
    dipoleRelax Δ τc t ≤ exp (Δ ^ 2 * τc ^ 2) * exp (-(Δ ^ 2 * τc) * t) := by
  have hdr : dipoleRelax Δ τc t = exp (-kuboPhase Δ τc t) := by
    rw [dipoleRelax, abs_of_nonneg ht]
  have hfb := (kuboPhase_fast_bound (Δ := Δ) hτ ht).2
  rw [hdr, ← exp_add]
  exact exp_le_exp.mpr (by nlinarith [hfb])

private theorem dom_integrableOn (Δ : ℝ) {τc : ℝ} (hΔ : 0 < Δ) (hτ : 0 < τc) :
    IntegrableOn (fun t => exp (Δ ^ 2 * τc ^ 2) * exp (-(Δ ^ 2 * τc) * t)) (Ioi (0 : ℝ)) := by
  have hpos : (0 : ℝ) < Δ ^ 2 * τc := by positivity
  exact (integrableOn_exp_mul_Ioi (show -(Δ ^ 2 * τc) < 0 by linarith) 0).const_mul _

/-- The dipole relaxation is integrable over the positive half-line. -/
theorem dipoleRelax_integrableOn (Δ τc : ℝ) (hΔ : 0 < Δ) (hτ : 0 < τc) :
    IntegrableOn (dipoleRelax Δ τc) (Ioi 0) := by
  refine Integrable.mono' (dom_integrableOn Δ hΔ hτ) ?_ ?_
  · apply Continuous.aestronglyMeasurable; unfold dipoleRelax kuboPhase; fun_prop
  rw [ae_restrict_iff' measurableSet_Ioi]
  refine ae_of_all _ fun t ht => ?_
  rw [Real.norm_eq_abs, abs_of_pos (dipoleRelax_pos _ _ _)]
  exact dipoleRelax_le Δ hτ (le_of_lt ht)

/-- The line-shape integrand is integrable over the positive half-line. -/
theorem lineShape_integrableOn (Δ τc ω : ℝ) (hΔ : 0 < Δ) (hτ : 0 < τc) :
    IntegrableOn (fun t => cos (ω * t) * dipoleRelax Δ τc t) (Ioi 0) := by
  refine Integrable.mono' (dom_integrableOn Δ hΔ hτ) ?_ ?_
  · apply Continuous.aestronglyMeasurable; unfold dipoleRelax kuboPhase; fun_prop
  rw [ae_restrict_iff' measurableSet_Ioi]
  refine ae_of_all _ fun t ht => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (dipoleRelax_pos _ _ _)]
  refine le_trans (mul_le_mul_of_nonneg_right (abs_cos_le_one _) (dipoleRelax_pos _ _ _).le) ?_
  rw [one_mul]
  exact dipoleRelax_le Δ hτ (le_of_lt ht)

/-- The line shape is even in the detuning. -/
theorem lineShape_symmetric (Δ τc ω : ℝ) : lineShape Δ τc (-ω) = lineShape Δ τc ω := by
  have h : (∫ t in Ioi 0, cos ((-ω) * t) * dipoleRelax Δ τc t)
      = ∫ t in Ioi 0, cos (ω * t) * dipoleRelax Δ τc t :=
    setIntegral_congr_fun measurableSet_Ioi fun t _ => by
      rw [show (-ω) * t = -(ω * t) by ring, cos_neg]
  unfold lineShape; rw [h]

/-- The line-shape value at line center is the integral of the dipole relaxation. -/
theorem lineShape_zero (Δ τc : ℝ) :
    lineShape Δ τc 0 = (1 / π) * ∫ t in Ioi 0, dipoleRelax Δ τc t := by
  have h : (∫ t in Ioi 0, cos (0 * t) * dipoleRelax Δ τc t)
      = ∫ t in Ioi 0, dipoleRelax Δ τc t :=
    setIntegral_congr_fun measurableSet_Ioi fun t _ => by rw [zero_mul, cos_zero, one_mul]
  unfold lineShape; rw [h]

/-- The line-center value is strictly positive. -/
theorem lineShape_zero_pos (Δ τc : ℝ) (hΔ : 0 < Δ) (hτ : 0 < τc) : 0 < lineShape Δ τc 0 := by
  rw [lineShape_zero]
  refine mul_pos (by positivity) ?_
  rw [setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun t => (dipoleRelax_pos _ _ _).le)
    (dipoleRelax_integrableOn Δ τc hΔ hτ)]
  have hsupp : Function.support (dipoleRelax Δ τc) = univ :=
    eq_univ_of_forall fun t => Function.mem_support.mpr (dipoleRelax_pos _ _ _).ne'
  rw [hsupp, univ_inter, Real.volume_Ioi]
  exact ENNReal.zero_lt_top

/-- The line center is the global maximum of the absorption profile. -/
theorem lineShape_abs_le (Δ τc ω : ℝ) (hΔ : 0 < Δ) (hτ : 0 < τc) :
    |lineShape Δ τc ω| ≤ lineShape Δ τc 0 := by
  rw [lineShape_zero]
  unfold lineShape
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / π)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc |∫ t in Ioi 0, cos (ω * t) * dipoleRelax Δ τc t|
      ≤ ∫ t in Ioi 0, ‖cos (ω * t) * dipoleRelax Δ τc t‖ := by
        rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
    _ ≤ ∫ t in Ioi 0, dipoleRelax Δ τc t := by
        refine setIntegral_mono_on (lineShape_integrableOn Δ τc ω hΔ hτ).norm
          (dipoleRelax_integrableOn Δ τc hΔ hτ) measurableSet_Ioi fun t _ => ?_
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (dipoleRelax_pos _ _ _)]
        exact le_trans (mul_le_mul_of_nonneg_right (abs_cos_le_one _)
          (dipoleRelax_pos _ _ _).le) (by rw [one_mul])

/-! ## Fast-fluctuation (motional narrowing) limit -/

/-- Phase function expressed through the kept quantity `Γ = Δ² τc`. -/
def phaseGamma (Γ τc t : ℝ) : ℝ := Γ * τc * (exp (-t / τc) - 1 + t / τc)

/-- Line shape parametrized by `Γ = Δ² τc`; equals `lineShape` along that slice. -/
def lineShapeGamma (Γ τc ω : ℝ) : ℝ :=
  (1 / π) * ∫ t in Ioi (0 : ℝ), cos (ω * t) * exp (-phaseGamma Γ τc t)

/-- The two parametrizations agree with `Γ = Δ² τc`. -/
theorem lineShapeGamma_eq (Δ τc ω : ℝ) : lineShapeGamma (Δ ^ 2 * τc) τc ω = lineShape Δ τc ω := by
  have h : (∫ t in Ioi 0, cos (ω * t) * exp (-phaseGamma (Δ ^ 2 * τc) τc t))
      = ∫ t in Ioi 0, cos (ω * t) * dipoleRelax Δ τc t :=
    setIntegral_congr_fun measurableSet_Ioi fun t ht => by
      rw [dipoleRelax, abs_of_pos ht,
        show phaseGamma (Δ ^ 2 * τc) τc t = kuboPhase Δ τc t by
          unfold phaseGamma kuboPhase; ring]
  unfold lineShapeGamma lineShape; rw [h]

/-- Fast-limit phase bound `0 ≤ Γ t - g ≤ Γ τc` in the `Γ` parametrization. -/
private theorem phaseGamma_bound {Γ τc t : ℝ} (hΓ : 0 ≤ Γ) (hτ : 0 < τc) (ht : 0 ≤ t) :
    0 ≤ Γ * t - phaseGamma Γ τc t ∧ Γ * t - phaseGamma Γ τc t ≤ Γ * τc := by
  have hτ0 := hτ.ne'
  have hid : Γ * t - phaseGamma Γ τc t = Γ * τc * (1 - exp (-t / τc)) := by
    unfold phaseGamma; field_simp; ring
  rw [hid]
  have h1 : exp (-t / τc) ≤ 1 := by
    rw [exp_le_one_iff, neg_div]; exact neg_nonpos.mpr (div_nonneg ht hτ.le)
  have h2 : 0 ≤ exp (-t / τc) := (exp_pos _).le
  exact ⟨mul_nonneg (mul_nonneg hΓ hτ.le) (by linarith),
    by nlinarith [mul_nonneg (mul_nonneg hΓ hτ.le) h2]⟩

/-- Closed form of the Lorentzian cosine transform over the half-line. -/
private theorem integral_cos_exp_Ioi {Γ : ℝ} (hΓ : 0 < Γ) (ω : ℝ) :
    ∫ t in Ioi 0, cos (ω * t) * exp (-Γ * t) = Γ / (ω ^ 2 + Γ ^ 2) := by
  set a : ℂ := Complex.ofReal (-Γ) + Complex.ofReal ω * Complex.I with ha_def
  have hare : a.re = -Γ := by simp [ha_def]
  have haim : a.im = ω := by simp [ha_def]
  have ha : a.re < 0 := by rw [hare]; linarith
  have hint : IntegrableOn (fun x : ℝ => Complex.exp (a * x)) (Ioi 0) :=
    integrableOn_exp_mul_complex_Ioi ha 0
  have hptwise : ∀ t : ℝ, cos (ω * t) * exp (-Γ * t) = (Complex.exp (a * (t : ℂ))).re := by
    intro t
    rw [Complex.exp_re]
    have hre : (a * (t : ℂ)).re = -Γ * t := by
      rw [Complex.mul_re, hare, haim, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    have him : (a * (t : ℂ)).im = ω * t := by
      rw [Complex.mul_im, hare, haim, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add]
    rw [hre, him]; ring
  rw [setIntegral_congr_fun measurableSet_Ioi (fun t _ => hptwise t)]
  have hcomm := Complex.reCLM.integral_comp_comm hint
  simp only [Complex.reCLM_apply] at hcomm
  rw [hcomm, integral_exp_mul_complex_Ioi ha 0, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
    Complex.div_re, Complex.normSq_apply, hare, haim]
  simp only [Complex.neg_re, Complex.one_re, Complex.neg_im, Complex.one_im]
  field_simp
  ring

/-- Pointwise convergence of the phase to `Γ t` as `τc → 0⁺`. -/
private theorem phaseGamma_tendsto (Γ t : ℝ) (hΓ : 0 ≤ Γ) (ht : 0 ≤ t) :
    Tendsto (fun τc => phaseGamma Γ τc t) (𝓝[>] 0) (𝓝 (Γ * t)) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (g := fun τc => Γ * t - Γ * τc) (h := fun _ => Γ * t) ?_ tendsto_const_nhds ?_ ?_
  · have hc : Tendsto (fun τc : ℝ => Γ * t - Γ * τc) (𝓝 0) (𝓝 (Γ * t - Γ * 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.mul (continuous_id.tendsto 0))
    rw [mul_zero, sub_zero] at hc
    exact hc.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with τc hτc
    linarith [(phaseGamma_bound hΓ hτc ht).2]
  · filter_upwards [self_mem_nhdsWithin] with τc hτc
    linarith [(phaseGamma_bound hΓ hτc ht).1]

/-- Dominated-convergence limit of the line shape to the exact Lorentzian as the
correlation time vanishes at fixed `Γ = Δ² τc`. -/
theorem lineShape_tendsto_lorentzian {Γ ω : ℝ} (hΓ : 0 < Γ) :
    Tendsto (fun τc => lineShapeGamma Γ τc ω) (𝓝[>] 0) (𝓝 (lorentzian Γ ω)) := by
  have hdct : Tendsto (fun τc => ∫ t in Ioi 0, cos (ω * t) * exp (-phaseGamma Γ τc t))
      (𝓝[>] 0) (𝓝 (∫ t in Ioi 0, cos (ω * t) * exp (-Γ * t))) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun t => exp Γ * exp (-Γ * t))
    · exact Filter.Eventually.of_forall fun τc =>
        (by unfold phaseGamma; fun_prop :
          Continuous fun t => cos (ω * t) * exp (-phaseGamma Γ τc t)).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with τc hτc hτc1
      rw [ae_restrict_iff' measurableSet_Ioi]
      refine ae_of_all _ fun t ht => ?_
      have ht0 : (0 : ℝ) ≤ t := le_of_lt ht
      have hb2 := (phaseGamma_bound hΓ.le hτc ht0).2
      have hτcle : τc ≤ 1 := hτc1
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _)]
      refine le_trans (mul_le_mul_of_nonneg_right (abs_cos_le_one _) (exp_pos _).le) ?_
      rw [one_mul, ← exp_add]
      exact exp_le_exp.mpr (by nlinarith [hb2, mul_le_of_le_one_right hΓ.le hτcle])
    · exact (integrableOn_exp_mul_Ioi (show -Γ < 0 by linarith) 0).const_mul _
    · rw [ae_restrict_iff' measurableSet_Ioi]
      refine ae_of_all _ fun t ht => ?_
      have ht0 : (0 : ℝ) ≤ t := le_of_lt ht
      have hc := ((Real.continuous_exp.tendsto (-(Γ * t))).comp
        (phaseGamma_tendsto Γ t hΓ.le ht0).neg).const_mul (cos (ω * t))
      simpa [neg_mul] using hc
  rw [integral_cos_exp_Ioi hΓ] at hdct
  rw [show lorentzian Γ ω = (1 / π) * (Γ / (ω ^ 2 + Γ ^ 2)) by unfold lorentzian; ring]
  simpa [lineShapeGamma] using hdct.const_mul (1 / π)

/-- The Lorentzian half-maximum points are exactly `ω = ±Γ`, so its full width at
half maximum is `2 Γ = 2 Δ² / γ`. -/
theorem lorentzian_half_max_iff {Γ : ℝ} (hΓ : 0 < Γ) (ω : ℝ) :
    lorentzian Γ ω = lorentzian Γ 0 / 2 ↔ |ω| = Γ := by
  have _hπ : π ≠ 0 := Real.pi_ne_zero
  have key : lorentzian Γ ω = lorentzian Γ 0 / 2 ↔ ω ^ 2 = Γ ^ 2 := by
    unfold lorentzian
    rw [show (0 : ℝ) ^ 2 + Γ ^ 2 = Γ ^ 2 by ring]
    rw [div_div, div_eq_div_iff (by positivity) (by positivity)]
    constructor
    · intro h
      have hc : (0 : ℝ) < 1 / π * Γ := by positivity
      linarith [mul_left_cancel₀ hc.ne' h]
    · intro h; rw [h]; ring
  rw [key, sq_eq_sq_iff_abs_eq_abs, abs_of_pos hΓ]

/-- Motional narrowing: at fixed amplitude the fast-limit linewidth `2 Δ² / γ`
is strictly decreasing in the fluctuation rate `γ`. -/
theorem motional_narrowing {Δ : ℝ} (hΔ : 0 < Δ) {γ₁ γ₂ : ℝ} (hγ₁ : 0 < γ₁) (hlt : γ₁ < γ₂) :
    2 * Δ ^ 2 / γ₂ < 2 * Δ ^ 2 / γ₁ :=
  div_lt_div_of_pos_left (by positivity) hγ₁ hlt

/-! ## Slow-fluctuation (static Gaussian) limit -/

/-- Full-line Gaussian cosine transform, evaluated through `integral_cexp_quadratic`. -/
private theorem integral_cos_gaussian_full {a : ℝ} (ha : 0 < a) (ω : ℝ) :
    ∫ t : ℝ, cos (ω * t) * exp (-a * t ^ 2) = √(π / a) * exp (-ω ^ 2 / (4 * a)) := by
  have hbre : (Complex.ofReal (-a)).re < 0 := by simp [ha]
  have hint : Integrable (fun x : ℝ =>
      Complex.exp (Complex.ofReal (-a) * (x : ℂ) ^ 2 + Complex.ofReal ω * Complex.I * x + 0)) :=
    integrable_cexp_quadratic' hbre _ _
  have hpt : ∀ t : ℝ, cos (ω * t) * exp (-a * t ^ 2)
      = (Complex.exp (Complex.ofReal (-a) * (t : ℂ) ^ 2 + Complex.ofReal ω * Complex.I * t +
        0)).re := by
    intro t
    rw [Complex.exp_re]
    have hre : (Complex.ofReal (-a) * (t : ℂ) ^ 2 + Complex.ofReal ω * Complex.I * t + 0).re
        = -a * t ^ 2 := by
      simp only [pow_two, Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.zero_re]; ring
    have him : (Complex.ofReal (-a) * (t : ℂ) ^ 2 + Complex.ofReal ω * Complex.I * t + 0).im
        = ω * t := by
      simp only [pow_two, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.zero_im]; ring
    rw [hre, him]; ring
  simp_rw [hpt]
  have hcomm := Complex.reCLM.integral_comp_comm hint
  simp only [Complex.reCLM_apply] at hcomm
  rw [hcomm, integral_cexp_quadratic hbre (Complex.ofReal ω * Complex.I) 0]
  have _ha0 : a ≠ 0 := ha.ne'
  have hbase : ((π : ℂ) / -(Complex.ofReal (-a))) = Complex.ofReal (π / a) := by
    rw [Complex.ofReal_neg, neg_neg]; push_cast; ring
  have hA : ((π : ℂ) / -(Complex.ofReal (-a))) ^ (1 / 2 : ℂ) = Complex.ofReal (√(π / a)) := by
    rw [hbase, show ((1 : ℂ) / 2) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_cpow (by positivity), ← Real.sqrt_eq_rpow]
  have harg : (0 : ℂ) - (Complex.ofReal ω * Complex.I) ^ 2 / (4 * Complex.ofReal (-a))
      = Complex.ofReal (-ω ^ 2 / (4 * a)) := by
    rw [mul_pow, Complex.I_sq]; push_cast; field_simp; ring
  rw [hA, harg, ← Complex.ofReal_exp, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- Half-line Gaussian cosine transform at the static-limit curvature. -/
private theorem integral_cos_gaussian_Ioi {Δ : ℝ} (hΔ : 0 < Δ) (ω : ℝ) :
    ∫ t in Ioi 0, cos (ω * t) * exp (-(1 / 2 * Δ ^ 2) * t ^ 2)
      = √(2 * π) / (2 * Δ) * exp (-ω ^ 2 / (2 * Δ ^ 2)) := by
  have hΔ0 : Δ ≠ 0 := hΔ.ne'
  have hfull := integral_cos_gaussian_full (show (0 : ℝ) < 1 / 2 * Δ ^ 2 by positivity) ω
  have hgabs : ∀ x : ℝ, cos (ω * |x|) * exp (-(1 / 2 * Δ ^ 2) * |x| ^ 2)
      = cos (ω * x) * exp (-(1 / 2 * Δ ^ 2) * x ^ 2) := by
    intro x
    rw [sq_abs]
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx]
    · rw [abs_of_nonpos hx, mul_neg, Real.cos_neg]
  have heven : (∫ t : ℝ, cos (ω * t) * exp (-(1 / 2 * Δ ^ 2) * t ^ 2))
      = 2 * ∫ t in Ioi 0, cos (ω * t) * exp (-(1 / 2 * Δ ^ 2) * t ^ 2) := by
    rw [← integral_comp_abs (f := fun s => cos (ω * s) * exp (-(1 / 2 * Δ ^ 2) * s ^ 2))]
    exact integral_congr_ae (ae_of_all _ fun x => (hgabs x).symm)
  rw [hfull] at heven
  have hval : ∫ t in Ioi 0, cos (ω * t) * exp (-(1 / 2 * Δ ^ 2) * t ^ 2)
      = √(π / (1 / 2 * Δ ^ 2)) * exp (-ω ^ 2 / (4 * (1 / 2 * Δ ^ 2))) / 2 := by linarith
  have hs : √(π / (1 / 2 * Δ ^ 2)) = √(2 * π) / Δ := by
    rw [show π / (1 / 2 * Δ ^ 2) = (2 * π) * (Δ ^ 2)⁻¹ by field_simp,
      Real.sqrt_mul (by positivity), Real.sqrt_inv, Real.sqrt_sq hΔ.le, ← div_eq_mul_inv]
  rw [hval, hs, show (4 : ℝ) * (1 / 2 * Δ ^ 2) = 2 * Δ ^ 2 by ring]
  ring

/-- Pointwise convergence of the phase to the Gaussian curvature as `τc → ∞`. -/
private theorem kuboPhase_tendsto_slow (Δ t : ℝ) (ht : 0 ≤ t) :
    Tendsto (fun τc => kuboPhase Δ τc t) atTop (𝓝 (1 / 2 * Δ ^ 2 * t ^ 2)) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (g := fun τc => 1 / 2 * Δ ^ 2 * t ^ 2 - Δ ^ 2 * t ^ 3 / (6 * τc))
    (h := fun _ => 1 / 2 * Δ ^ 2 * t ^ 2) ?_ tendsto_const_nhds ?_ ?_
  · have h0 := (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul (Δ ^ 2 * t ^ 3 / 6)
    rw [mul_zero] at h0
    have hz : Tendsto (fun τc : ℝ => Δ ^ 2 * t ^ 3 / (6 * τc)) atTop (𝓝 0) :=
      h0.congr fun τc => by ring
    have hconst : Tendsto (fun _ : ℝ => 1 / 2 * Δ ^ 2 * t ^ 2) atTop (𝓝 (1 / 2 * Δ ^ 2 * t ^ 2)) :=
      tendsto_const_nhds
    simpa using hconst.sub hz
  · filter_upwards [eventually_gt_atTop 0] with τc hτc
    linarith [(kuboPhase_slow_bound (Δ := Δ) hτc ht).2]
  · filter_upwards [eventually_gt_atTop 0] with τc hτc
    linarith [(kuboPhase_slow_bound (Δ := Δ) hτc ht).1]

/-- Dominated-convergence limit of the line shape to the exact Gaussian as the
correlation time diverges at fixed amplitude. The limiting profile is the
centered Gaussian of root-mean-square width `Δ`. -/
theorem lineShape_tendsto_gaussian {Δ ω : ℝ} (hΔ : 0 < Δ) :
    Tendsto (fun τc => lineShape Δ τc ω) atTop (𝓝 (gaussianShape Δ ω)) := by
  have hdct : Tendsto (fun τc => ∫ t in Ioi 0, cos (ω * t) * dipoleRelax Δ τc t)
      atTop (𝓝 (∫ t in Ioi 0, cos (ω * t) * exp (-(1 / 2 * Δ ^ 2) * t ^ 2))) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun t => dipoleRelax Δ 1 t)
    · exact Filter.Eventually.of_forall fun τc =>
        (by unfold dipoleRelax kuboPhase; fun_prop :
          Continuous fun t => cos (ω * t) * dipoleRelax Δ τc t).aestronglyMeasurable
    · filter_upwards [eventually_ge_atTop 1] with τc hτc
      rw [ae_restrict_iff' measurableSet_Ioi]
      refine ae_of_all _ fun t ht => ?_
      have ht0 : (0 : ℝ) ≤ t := le_of_lt ht
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (dipoleRelax_pos _ _ _)]
      refine le_trans (mul_le_mul_of_nonneg_right (abs_cos_le_one _) (dipoleRelax_pos _ _ _).le) ?_
      rw [one_mul]
      simp only [dipoleRelax, abs_of_nonneg ht0]
      exact exp_le_exp.mpr (by linarith [kuboPhase_mono_tau (Δ := Δ) one_pos hτc ht0])
    · exact dipoleRelax_integrableOn Δ 1 hΔ one_pos
    · rw [ae_restrict_iff' measurableSet_Ioi]
      refine ae_of_all _ fun t ht => ?_
      have ht0 : (0 : ℝ) ≤ t := le_of_lt ht
      have hdr : ∀ τc, dipoleRelax Δ τc t = exp (-kuboPhase Δ τc t) :=
        fun τc => by rw [dipoleRelax, abs_of_pos ht]
      simp_rw [hdr]
      have hexp := ((Real.continuous_exp.tendsto _).comp
        (kuboPhase_tendsto_slow Δ t ht0).neg).const_mul (cos (ω * t))
      simpa [neg_mul] using hexp
  rw [integral_cos_gaussian_Ioi hΔ] at hdct
  have hc : (1 : ℝ) / (√(2 * π) * Δ) = 1 / π * (√(2 * π) / (2 * Δ)) := by
    have hsp : √(2 * π) * √(2 * π) = 2 * π := Real.mul_self_sqrt (by positivity)
    have hsqne : √(2 * π) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have hπ : π ≠ 0 := Real.pi_ne_zero
    field_simp
    nlinarith [hsp]
  rw [show gaussianShape Δ ω = 1 / π * (√(2 * π) / (2 * Δ) * exp (-ω ^ 2 / (2 * Δ ^ 2))) by
    unfold gaussianShape; rw [hc]; ring]
  simpa [lineShape] using hdct.const_mul (1 / π)

/-- The Gaussian half-maximum points are exactly `ω = ± halfWidth Δ`, reusing the
upstream Doppler half-width, so the full width at half maximum is
`2 √(2 log 2) Δ`. -/
theorem gaussianShape_half_max_iff {Δ : ℝ} (hΔ : 0 < Δ) (ω : ℝ) :
    gaussianShape Δ ω = gaussianShape Δ 0 / 2 ↔
      |ω| = DopplerBroadening.halfWidth Δ := by
  have _hsq : (0 : ℝ) < √(2 * π) * Δ := by positivity
  have _hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hcancel : gaussianShape Δ ω = gaussianShape Δ 0 / 2 ↔
      exp (-ω ^ 2 / (2 * Δ ^ 2)) = 1 / 2 := by
    unfold gaussianShape
    rw [show (-(0 : ℝ) ^ 2 / (2 * Δ ^ 2)) = 0 by ring, exp_zero, mul_one,
      show (1 : ℝ) / (√(2 * π) * Δ) / 2 = (1 / (√(2 * π) * Δ)) * (1 / 2) by ring]
    exact mul_right_inj' (by positivity)
  have heq : (-ω ^ 2 / (2 * Δ ^ 2) = -Real.log 2) ↔ ω ^ 2 = (Δ * √(2 * Real.log 2)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity), div_eq_iff (by positivity : (2 : ℝ) * Δ ^ 2 ≠ 0)]
    constructor <;> intro h <;> nlinarith [h]
  rw [hcancel, show (1 : ℝ) / 2 = exp (-Real.log 2) by
        rw [exp_neg, Real.exp_log (by norm_num)]; norm_num,
    Real.exp_eq_exp, heq, sq_eq_sq_iff_abs_eq_abs, DopplerBroadening.halfWidth,
    abs_of_pos (by positivity : (0 : ℝ) < Δ * √(2 * Real.log 2))]

end

end FormalChem.SpectroscopyAndPhotochemistry.LineShapeTheory
