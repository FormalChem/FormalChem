module

public import FormalChem.SpectroscopyAndPhotochemistry.ChemicalShift
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Spin echo: refocusing of static dephasing, transverse relaxation and diffusion

## Physical Scope

An ensemble of noninteracting spins precesses in the transverse plane. Each spin carries a
complex transverse magnetization `M_+` that solves the Bloch equation
`M_+'(t) = -(i Δω + 1/T₂) M_+(t)`, where `Δω` is the static Larmor offset of that spin
relative to the rotating frame and `T₂` is the transverse relaxation time. The static
offset is the chemical-shift gap: reusing the upstream Larmor resonance condition of
`ChemicalShift`, the offset equals `γ B₀ (σ_ref - σ)`, the difference of shielded
residuals times the applied field.

A hard refocusing pulse at `t = τ` acts instantaneously. A `180°` pulse about the `x`
axis conjugates the transverse magnetization, `M_+ ↦ conj M_+`; about the `y` axis it sends
`M_+ ↦ -conj M_+`. After the pulse the spin resumes free precession under the same Bloch
equation. The static-offset phase then unwinds and vanishes identically at `t = 2τ` for
every offset, so the ensemble refocuses into a spin echo whose amplitude is set only by
`T₂` and, in a field gradient, by molecular self-diffusion.

Molecular self-diffusion in a uniform field gradient `G` adds a random phase whose variance
accumulates along the Hahn sequence with the triangular kernel `f_τ(t) = min t (2τ - t)`,
giving a Gaussian attenuation cubic in the delay and quadratic in the gradient. A
Carr–Purcell–Meiboom–Gill train of `n` echoes in fixed total time reduces the diffusion
exponent by `1/n²`.

J-modulation, radiation damping, multi-spin cross relaxation and the detailed pulse
dynamics lie outside this model: the pulse enters only through its net action on `M_+`, and
no scalar coupling or dipolar term appears.
- Quantities use the units and types declared by this module.
- Positivity and regularity hypotheses mark its admissible regime.
- Equations follow the stated coordinates and constitutive conventions.
- Results cover the finite or asymptotic regime in their hypotheses.
- Behavior outside those hypotheses is not inferred by these results.
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate

namespace FormalChem.SpectroscopyAndPhotochemistry.SpinEcho

open FormalChem.SpectroscopyAndPhotochemistry

/-! ## Static Larmor offset from the chemical shift (upstream reuse) -/

/-- The static Larmor **angular** offset of a shielded spin relative to a reference spin in
the same applied field. It is `2π` times the Larmor frequency difference supplied by the
upstream `ChemicalShift` resonance condition. -/
def larmorOffset (gamma sigma B0 sigmaRef : ℝ) : ℝ :=
  ChemicalShift.twoPi *
    (ChemicalShift.larmorFreq gamma sigma B0 - ChemicalShift.larmorFreq gamma sigmaRef B0)

/-- The static offset driving transverse dephasing is exactly the chemical-shift gap: the
gyromagnetic ratio times the applied field times the difference of shielding constants.
This reuses the affine Larmor law `ChemicalShift.larmorFreq_affine_in_shielding`. -/
theorem larmorOffset_eq_shielding_gap (gamma sigma B0 sigmaRef : ℝ) :
    larmorOffset gamma sigma B0 sigmaRef = gamma * B0 * (sigmaRef - sigma) := by
  have h2 : ChemicalShift.twoPi ≠ 0 := by unfold ChemicalShift.twoPi; positivity
  unfold larmorOffset
  rw [ChemicalShift.larmorFreq_affine_in_shielding,
    ChemicalShift.larmorFreq_affine_in_shielding]
  field_simp
  ring

/-- A spin resonating at the reference shielding has zero static offset, so it never
dephases. -/
theorem larmorOffset_self (gamma B0 sigmaRef : ℝ) :
    larmorOffset gamma sigmaRef B0 sigmaRef = 0 := by
  rw [larmorOffset_eq_shielding_gap]; ring

/-! ## Transverse Bloch equation and its unique solution -/

/-- The complex decay rate `i Δω + 1/T₂` of the transverse Bloch equation. -/
def transverseRate (Δω T2 : ℝ) : ℂ := Complex.I * (Δω : ℂ) + ((1 / T2 : ℝ) : ℂ)

/-- The transverse complex magnetization `M_+(t) = M_+(0) exp(-(i Δω + 1/T₂) t)`. -/
def transverseSol (M0 : ℂ) (Δω T2 t : ℝ) : ℂ :=
  M0 * Complex.exp (-(transverseRate Δω T2) * (t : ℂ))

/-- The real part of the decay rate is the transverse relaxation rate `1/T₂`. -/
theorem transverseRate_re (Δω T2 : ℝ) : (transverseRate Δω T2).re = 1 / T2 := by
  simp [transverseRate]

/-- The solution starts at the prescribed initial magnetization. -/
theorem transverseSol_zero (M0 : ℂ) (Δω T2 : ℝ) : transverseSol M0 Δω T2 0 = M0 := by
  simp [transverseSol]

/-- **Existence.** The stated `M_+(t)` solves the transverse Bloch equation
`M_+'(t) = -(i Δω + 1/T₂) M_+(t)` at every time, with the derivative taken through
`HasDerivAt`. -/
theorem transverseSol_hasDerivAt (M0 : ℂ) (Δω T2 t : ℝ) :
    HasDerivAt (fun s : ℝ => transverseSol M0 Δω T2 s)
      (-(transverseRate Δω T2) * transverseSol M0 Δω T2 t) t := by
  have hof : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := by
    simpa using (hasDerivAt_id t).ofReal_comp
  have hlin : HasDerivAt (fun s : ℝ => -(transverseRate Δω T2) * (s : ℂ))
      (-(transverseRate Δω T2)) t := by
    simpa using hof.const_mul (-(transverseRate Δω T2))
  have hexp := hlin.cexp
  have hfull := hexp.const_mul M0
  have hderiv :
      M0 * (Complex.exp (-(transverseRate Δω T2) * (t : ℂ)) * -(transverseRate Δω T2))
        = -(transverseRate Δω T2) * transverseSol M0 Δω T2 t := by
    unfold transverseSol; ring
  rw [hderiv] at hfull
  exact hfull

/-- **Uniqueness.** Any solution of the transverse Bloch equation on all of `ℝ` coincides
with the integrating-factor solution determined by its initial value: multiplying a
solution `f` by `exp(r t)` gives a function of zero derivative, hence constant. -/
theorem transverseSol_unique {Δω T2 : ℝ} {f : ℝ → ℂ}
    (hf : ∀ s : ℝ, HasDerivAt f (-(transverseRate Δω T2) * f s) s) (t : ℝ) :
    f t = transverseSol (f 0) Δω T2 t := by
  set r := transverseRate Δω T2 with hr
  have hexp : ∀ s : ℝ,
      HasDerivAt (fun u : ℝ => Complex.exp (r * (u : ℂ))) (Complex.exp (r * (s : ℂ)) * r) s := by
    intro s
    have hof : HasDerivAt (fun u : ℝ => (u : ℂ)) 1 s := by
      simpa using (hasDerivAt_id s).ofReal_comp
    have hl : HasDerivAt (fun u : ℝ => r * (u : ℂ)) r s := by
      simpa using hof.const_mul r
    simpa using hl.cexp
  have hg : ∀ s : ℝ, HasDerivAt (fun u : ℝ => f u * Complex.exp (r * (u : ℂ))) 0 s := by
    intro s
    have hd := (hf s).mul (hexp s)
    have hz : (-(r) * f s) * Complex.exp (r * (s : ℂ))
        + f s * (Complex.exp (r * (s : ℂ)) * r) = 0 := by ring
    rwa [hz] at hd
  have hconst :
      (fun u : ℝ => f u * Complex.exp (r * (u : ℂ))) t
        = (fun u : ℝ => f u * Complex.exp (r * (u : ℂ))) 0 :=
    is_const_of_deriv_eq_zero (fun x => (hg x).differentiableAt) (fun x => (hg x).deriv) t 0
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one] at hconst
  have h2 : Complex.exp (r * (t : ℂ)) * Complex.exp (-(r) * (t : ℂ)) = 1 := by
    rw [← Complex.exp_add]; simp
  have hft : f t = f 0 * Complex.exp (-(r) * (t : ℂ)) := by
    calc f t = f t * (Complex.exp (r * (t : ℂ)) * Complex.exp (-(r) * (t : ℂ))) := by
            rw [h2]; ring
      _ = (f t * Complex.exp (r * (t : ℂ))) * Complex.exp (-(r) * (t : ℂ)) := by ring
      _ = f 0 * Complex.exp (-(r) * (t : ℂ)) := by rw [hconst]
  unfold transverseSol
  rw [← hr]
  exact hft

/-- **Static dephasing envelope.** The modulus of the free transverse magnetization decays
purely with the transverse relaxation time, independent of the static offset:
`|M_+(t)| = |M_+(0)| exp(-t/T₂)`. -/
theorem transverseSol_norm (M0 : ℂ) (Δω T2 t : ℝ) :
    ‖transverseSol M0 Δω T2 t‖ = ‖M0‖ * Real.exp (-(t / T2)) := by
  unfold transverseSol
  rw [norm_mul, Complex.norm_exp]
  have hre : (-(transverseRate Δω T2) * (t : ℂ)).re = -(t / T2) := by
    simp [transverseRate, Complex.mul_re]
    ring
  rw [hre]

/-! ## Hard refocusing pulse and the exact spin echo at `t = 2τ` -/

/-- A hard `180°` pulse about the `x` axis conjugates the transverse magnetization. -/
def pulseX (z : ℂ) : ℂ := conj z

/-- A hard `180°` pulse about the `y` axis conjugates and negates the transverse
magnetization. -/
def pulseY (z : ℂ) : ℂ := -conj z

/-- The transverse magnetization after an `x`-axis refocusing pulse applied at `t = τ`,
written in closed form for `t ≥ τ`:
`M_+(t) = conj(M_+(0)) exp(-i Δω (t - 2τ)) exp(-t/T₂)`. -/
def echoSol (M0 : ℂ) (Δω T2 τ t : ℝ) : ℂ :=
  conj M0 *
    Complex.exp (-(Complex.I * (Δω : ℂ) * ((t - 2 * τ : ℝ) : ℂ)) - ((t / T2 : ℝ) : ℂ))

/-- The refocused branch is free precession under the same Bloch rate from a conjugated,
phase-advanced initial amplitude: it is the transverse solution with initial magnetization
`conj(M_+(0)) exp(i Δω · 2τ)`. -/
theorem echoSol_eq_transverseSol (M0 : ℂ) (Δω T2 τ t : ℝ) :
    echoSol M0 Δω T2 τ t
      = transverseSol (conj M0 * Complex.exp (Complex.I * (Δω : ℂ) * ((2 * τ : ℝ) : ℂ)))
          Δω T2 t := by
  unfold echoSol transverseSol transverseRate
  rw [mul_assoc (conj M0), ← Complex.exp_add]
  congr 1
  congr 1
  push_cast
  ring

/-- **The refocused branch solves the same Bloch equation.** After the hard pulse the spin
resumes free precession, so `echoSol` satisfies `M_+'(t) = -(i Δω + 1/T₂) M_+(t)`. -/
theorem echoSol_hasDerivAt (M0 : ℂ) (Δω T2 τ t : ℝ) :
    HasDerivAt (fun s : ℝ => echoSol M0 Δω T2 τ s)
      (-(transverseRate Δω T2) * echoSol M0 Δω T2 τ t) t := by
  have hfun : (fun s : ℝ => echoSol M0 Δω T2 τ s)
      = fun s : ℝ => transverseSol
          (conj M0 * Complex.exp (Complex.I * (Δω : ℂ) * ((2 * τ : ℝ) : ℂ))) Δω T2 s := by
    funext s; exact echoSol_eq_transverseSol M0 Δω T2 τ s
  rw [hfun, echoSol_eq_transverseSol]
  exact transverseSol_hasDerivAt _ Δω T2 t

/-- **Correct pulse boundary condition.** At the pulse time `t = τ` the refocused branch
equals the `x`-axis pulse applied to the free-induction value just before the pulse. With
`echoSol_hasDerivAt` and the uniqueness theorem this certifies `echoSol` as the physical
post-pulse magnetization. -/
theorem echoSol_at_pulse (M0 : ℂ) (Δω T2 τ : ℝ) :
    echoSol M0 Δω T2 τ τ = pulseX (transverseSol M0 Δω T2 τ) := by
  unfold echoSol pulseX transverseSol transverseRate
  rw [map_mul, ← Complex.exp_conj]
  congr 1
  congr 1
  simp only [map_mul, map_add, map_neg, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

/-- **Exact spin echo with vanishing static phase.** At `t = 2τ` the offset-dependent
phase `exp(-i Δω (t - 2τ))` is identically one, so the echo value is
`conj(M_+(0)) exp(-2τ/T₂)` with no dependence on the static offset `Δω`. -/
theorem echoSol_at_echo (M0 : ℂ) (Δω T2 τ : ℝ) :
    echoSol M0 Δω T2 τ (2 * τ) = conj M0 * ((Real.exp (-(2 * τ / T2)) : ℝ) : ℂ) := by
  unfold echoSol
  have hz : (-(Complex.I * (Δω : ℂ) * ((2 * τ - 2 * τ : ℝ) : ℂ)) - ((2 * τ / T2 : ℝ) : ℂ))
      = (((-(2 * τ / T2)) : ℝ) : ℂ) := by push_cast; ring
  rw [hz, ← Complex.ofReal_exp]

/-- **Refocusing for EVERY static offset.** The echo value at `t = 2τ` does not depend on
the static Larmor offset: two spins with any offsets `Δω`, `Δω'` refocus to the same
value, so static field inhomogeneity is cancelled exactly. -/
theorem echoSol_offset_independent (M0 : ℂ) (T2 τ Δω Δω' : ℝ) :
    echoSol M0 Δω T2 τ (2 * τ) = echoSol M0 Δω' T2 τ (2 * τ) := by
  rw [echoSol_at_echo, echoSol_at_echo]

/-- The echo modulus at `t = 2τ` is `|M_+(0)| exp(-2τ/T₂)`, set only by the transverse
relaxation time. -/
theorem echoSol_norm_at_echo (M0 : ℂ) (Δω T2 τ : ℝ) :
    ‖echoSol M0 Δω T2 τ (2 * τ)‖ = ‖M0‖ * Real.exp (-(2 * τ / T2)) := by
  rw [echoSol_at_echo, norm_mul, RCLike.norm_conj, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)]

/-- The `y`-axis refocusing pulse produces the negative of the `x`-axis echo branch, with
the identical modulus and the identical cancellation of static offset. -/
theorem echoSolY_at_pulse (M0 : ℂ) (Δω T2 τ : ℝ) :
    -echoSol M0 Δω T2 τ τ = pulseY (transverseSol M0 Δω T2 τ) := by
  rw [echoSol_at_pulse]; rfl

/-- The `y`-axis echo modulus equals the `x`-axis echo modulus. -/
theorem echoSolY_norm_at_echo (M0 : ℂ) (Δω T2 τ : ℝ) :
    ‖-echoSol M0 Δω T2 τ (2 * τ)‖ = ‖M0‖ * Real.exp (-(2 * τ / T2)) := by
  rw [norm_neg, echoSol_norm_at_echo]

/-! ## Ensemble of spins: free-induction decay versus the exact echo -/

/-- The polarization identity for the squared norm of a sum in `ℂ`. -/
private theorem norm_add_sq_re (a b : ℂ) :
    ‖a + b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 + 2 * (a * conj b).re := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply, Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

/-- A unit phasor has modulus one. -/
private theorem phasor_norm (α : ℝ) : ‖Complex.exp ((α : ℂ) * Complex.I)‖ = 1 := by
  rw [Complex.norm_exp]
  simp [Complex.mul_re]

/-- The real part of a product of a phasor and the conjugate of another is the cosine of
the phase difference. -/
private theorem cis_mul_conj_cis_re (α β : ℝ) :
    (Complex.exp ((α : ℂ) * Complex.I) * conj (Complex.exp ((β : ℂ) * Complex.I))).re
      = Real.cos (α - β) := by
  rw [← Complex.exp_conj, ← Complex.exp_add,
    show (α : ℂ) * Complex.I + conj ((β : ℂ) * Complex.I) = (((α - β) : ℝ) : ℂ) * Complex.I from by
      simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]; push_cast; ring]
  exact Complex.exp_ofReal_mul_I_re _

/-- **Strict two-spin triangle inequality.** Two unit phasors with positive weights whose
phase difference is not a multiple of `2π` interfere destructively: the modulus of the
weighted sum is strictly below the sum of the weights. -/
private theorem two_phasor_norm_lt (wi wk α β : ℝ) (hwi : 0 < wi) (hwk : 0 < wk)
    (hcos : Real.cos (α - β) < 1) :
    ‖(wi : ℂ) * Complex.exp ((α : ℂ) * Complex.I)
        + (wk : ℂ) * Complex.exp ((β : ℂ) * Complex.I)‖ < wi + wk := by
  set a : ℂ := (wi : ℂ) * Complex.exp ((α : ℂ) * Complex.I) with ha
  set b : ℂ := (wk : ℂ) * Complex.exp ((β : ℂ) * Complex.I) with hb
  have hna : ‖a‖ = wi := by
    rw [ha, norm_mul, phasor_norm, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hwi]
  have hnb : ‖b‖ = wk := by
    rw [hb, norm_mul, phasor_norm, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hwk]
  have hre : (a * conj b).re = wi * wk * Real.cos (α - β) := by
    rw [ha, hb]
    have h1 : (wi : ℂ) * Complex.exp ((α : ℂ) * Complex.I)
          * conj ((wk : ℂ) * Complex.exp ((β : ℂ) * Complex.I))
        = ((wi * wk : ℝ) : ℂ)
          * (Complex.exp ((α : ℂ) * Complex.I) * conj (Complex.exp ((β : ℂ) * Complex.I))) := by
      simp only [map_mul, Complex.conj_ofReal]; push_cast; ring
    rw [h1, Complex.re_ofReal_mul, cis_mul_conj_cis_re]
  have hsq : ‖a + b‖ ^ 2 < (wi + wk) ^ 2 := by
    rw [norm_add_sq_re, hna, hnb, hre]
    nlinarith [mul_pos (mul_pos hwi hwk) (sub_pos.mpr hcos)]
  exact lt_of_pow_lt_pow_left₀ 2 (add_pos hwi hwk).le hsq

/-- The free-induction signal of an ensemble: a weighted sum of single-spin transverse
solutions, each with its own static offset. -/
def fidEnsemble (M0 : ℂ) (T2 t : ℝ) {n : ℕ} (w Δω : Fin n → ℝ) : ℂ :=
  ∑ j, (w j : ℂ) * transverseSol M0 (Δω j) T2 t

/-- The refocused (echo) signal of an ensemble: a weighted sum of single-spin echo
branches. -/
def echoEnsemble (M0 : ℂ) (T2 τ t : ℝ) {n : ℕ} (w Δω : Fin n → ℝ) : ℂ :=
  ∑ j, (w j : ℂ) * echoSol M0 (Δω j) T2 τ t

/-- The common offset-phasor sum factored out of the free-induction signal. -/
def phasorSum {n : ℕ} (w Δω : Fin n → ℝ) (t : ℝ) : ℂ :=
  ∑ j, (w j : ℂ) * Complex.exp (((-(Δω j * t) : ℝ) : ℂ) * Complex.I)

/-- The free-induction signal factors into the common relaxation envelope `exp(-t/T₂)`
times the offset-phasor sum. -/
theorem fidEnsemble_eq_phasorSum {n : ℕ} (M0 : ℂ) (T2 t : ℝ) (w Δω : Fin n → ℝ) :
    fidEnsemble M0 T2 t w Δω = M0 * ((Real.exp (-(t / T2)) : ℝ) : ℂ) * phasorSum w Δω t := by
  unfold fidEnsemble phasorSum transverseSol transverseRate
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [show Complex.exp (-(Complex.I * (Δω j : ℂ) + ((1 / T2 : ℝ) : ℂ)) * (t : ℂ))
        = ((Real.exp (-(t / T2)) : ℝ) : ℂ)
          * Complex.exp (((-(Δω j * t) : ℝ) : ℂ) * Complex.I) from by
      rw [Complex.ofReal_exp, ← Complex.exp_add]
      congr 1
      push_cast
      ring]
  ring

/-- **Free-induction decay envelope.** With nonnegative weights summing to one, the
free-induction amplitude never exceeds the common relaxation envelope `|M₀| exp(-t/T₂)`;
static inhomogeneity can only reduce it. -/
theorem fidEnsemble_norm_le {n : ℕ} (M0 : ℂ) (T2 t : ℝ) (w Δω : Fin n → ℝ)
    (hw : ∀ j, 0 ≤ w j) (hsum : ∑ j, w j = 1) :
    ‖fidEnsemble M0 T2 t w Δω‖ ≤ ‖M0‖ * Real.exp (-(t / T2)) := by
  unfold fidEnsemble
  calc ‖∑ j, (w j : ℂ) * transverseSol M0 (Δω j) T2 t‖
      ≤ ∑ j, ‖(w j : ℂ) * transverseSol M0 (Δω j) T2 t‖ := norm_sum_le _ _
    _ = ∑ j, w j * (‖M0‖ * Real.exp (-(t / T2))) := by
        apply Finset.sum_congr rfl; intro j _
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw j),
          transverseSol_norm]
    _ = (∑ j, w j) * (‖M0‖ * Real.exp (-(t / T2))) := by rw [← Finset.sum_mul]
    _ = ‖M0‖ * Real.exp (-(t / T2)) := by rw [hsum, one_mul]

/-- The offset-phasor sum has modulus at most one. -/
theorem phasorSum_norm_le {n : ℕ} (w Δω : Fin n → ℝ) (t : ℝ)
    (hw : ∀ j, 0 ≤ w j) (hsum : ∑ j, w j = 1) :
    ‖phasorSum w Δω t‖ ≤ 1 := by
  unfold phasorSum
  calc ‖∑ j, (w j : ℂ) * Complex.exp (((-(Δω j * t) : ℝ) : ℂ) * Complex.I)‖
      ≤ ∑ j, ‖(w j : ℂ) * Complex.exp (((-(Δω j * t) : ℝ) : ℂ) * Complex.I)‖ := norm_sum_le _ _
    _ = ∑ j, w j := by
        apply Finset.sum_congr rfl; intro j _
        rw [norm_mul, phasor_norm, mul_one, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (hw j)]
    _ = 1 := hsum

/-- **Strict dephasing.** If two spins carry positive weight at distinct offsets whose phase
difference `(Δω_i - Δω_k) t` is not a multiple of `2π`, the offset-phasor sum has modulus
strictly below one. -/
theorem phasorSum_norm_lt {n : ℕ} (w Δω : Fin n → ℝ) (t : ℝ)
    (hw : ∀ j, 0 ≤ w j) (hsum : ∑ j, w j = 1)
    {i k : Fin n} (hik : i ≠ k) (hwi : 0 < w i) (hwk : 0 < w k)
    (hno : ∀ m : ℤ, (m : ℝ) * (2 * Real.pi) ≠ (Δω i - Δω k) * t) :
    ‖phasorSum w Δω t‖ < 1 := by
  classical
  have hcos : Real.cos ((-(Δω i * t)) - (-(Δω k * t))) < 1 := by
    have h1 : (-(Δω i * t)) - (-(Δω k * t)) = -((Δω i - Δω k) * t) := by ring
    rw [h1, Real.cos_neg]
    rcases (Real.cos_le_one ((Δω i - Δω k) * t)).lt_or_eq with h | h
    · exact h
    · exfalso; rw [Real.cos_eq_one_iff] at h; obtain ⟨m, hm⟩ := h; exact hno m hm
  set f : Fin n → ℂ := fun j => (w j : ℂ) * Complex.exp (((-(Δω j * t) : ℝ) : ℂ) * Complex.I)
    with hf
  have hki : k ∈ Finset.univ.erase i :=
    Finset.mem_erase.mpr ⟨Ne.symm hik, Finset.mem_univ k⟩
  have hps : phasorSum w Δω t = ∑ j, f j := rfl
  rw [hps, ← Finset.add_sum_erase Finset.univ f (Finset.mem_univ i),
    ← Finset.add_sum_erase (Finset.univ.erase i) f hki]
  have htri : ‖f i + (f k + ∑ j ∈ (Finset.univ.erase i).erase k, f j)‖
      ≤ ‖f i + f k‖ + ‖∑ j ∈ (Finset.univ.erase i).erase k, f j‖ := by
    rw [← add_assoc]; exact norm_add_le _ _
  have h2 : ‖f i + f k‖ < w i + w k := by
    simp only [hf]
    exact two_phasor_norm_lt (w i) (w k) (-(Δω i * t)) (-(Δω k * t)) hwi hwk hcos
  have hR_le : ‖∑ j ∈ (Finset.univ.erase i).erase k, f j‖
      ≤ ∑ j ∈ (Finset.univ.erase i).erase k, w j := by
    calc ‖∑ j ∈ (Finset.univ.erase i).erase k, f j‖
        ≤ ∑ j ∈ (Finset.univ.erase i).erase k, ‖f j‖ := norm_sum_le _ _
      _ = ∑ j ∈ (Finset.univ.erase i).erase k, w j := by
          apply Finset.sum_congr rfl; intro j _
          simp only [hf]
          rw [norm_mul, phasor_norm, mul_one, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (hw j)]
  have hrest : (∑ j ∈ (Finset.univ.erase i).erase k, w j) = 1 - w i - w k := by
    have e1 : w i + ∑ j ∈ Finset.univ.erase i, w j = 1 := by
      rw [Finset.add_sum_erase Finset.univ w (Finset.mem_univ i)]; exact hsum
    have e2 : w k + ∑ j ∈ (Finset.univ.erase i).erase k, w j
        = ∑ j ∈ Finset.univ.erase i, w j :=
      Finset.add_sum_erase (Finset.univ.erase i) w hki
    linarith
  calc ‖f i + (f k + ∑ j ∈ (Finset.univ.erase i).erase k, f j)‖
      ≤ ‖f i + f k‖ + ‖∑ j ∈ (Finset.univ.erase i).erase k, f j‖ := htri
    _ < (w i + w k) + ‖∑ j ∈ (Finset.univ.erase i).erase k, f j‖ := by linarith
    _ ≤ (w i + w k) + (1 - w i - w k) := by linarith [hR_le, hrest]
    _ = 1 := by ring

/-- **Free-induction decay is strict under inhomogeneity.** With a nonzero initial
magnetization and two positively weighted spins whose phase difference avoids `2πℤ`, the
free-induction amplitude is strictly below the relaxation envelope: static inhomogeneity
genuinely destroys transverse signal. -/
theorem fidEnsemble_norm_lt {n : ℕ} (M0 : ℂ) (T2 t : ℝ) (w Δω : Fin n → ℝ)
    (hM0 : M0 ≠ 0) (hw : ∀ j, 0 ≤ w j) (hsum : ∑ j, w j = 1)
    {i k : Fin n} (hik : i ≠ k) (hwi : 0 < w i) (hwk : 0 < w k)
    (hno : ∀ m : ℤ, (m : ℝ) * (2 * Real.pi) ≠ (Δω i - Δω k) * t) :
    ‖fidEnsemble M0 T2 t w Δω‖ < ‖M0‖ * Real.exp (-(t / T2)) := by
  rw [fidEnsemble_eq_phasorSum, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)]
  have hlt := phasorSum_norm_lt w Δω t hw hsum hik hwi hwk hno
  have hpos : 0 < ‖M0‖ * Real.exp (-(t / T2)) :=
    mul_pos (norm_pos_iff.mpr hM0) (Real.exp_pos _)
  calc ‖M0‖ * Real.exp (-(t / T2)) * ‖phasorSum w Δω t‖
      < ‖M0‖ * Real.exp (-(t / T2)) * 1 := mul_lt_mul_of_pos_left hlt hpos
    _ = ‖M0‖ * Real.exp (-(t / T2)) := mul_one _

/-- **Exact spin echo, independent of static inhomogeneity.** At `t = 2τ` every spin
refocuses to the same value regardless of its offset, so the ensemble echo amplitude is
*exactly* `|M₀| exp(-2τ/T₂)` for any distribution of static offsets whose weights sum to
one. The right-hand side contains no offset data: the inhomogeneity is cancelled
identically. -/
theorem echoEnsemble_norm_at_echo {n : ℕ} (M0 : ℂ) (T2 τ : ℝ) (w Δω : Fin n → ℝ)
    (hsum : ∑ j, w j = 1) :
    ‖echoEnsemble M0 T2 τ (2 * τ) w Δω‖ = ‖M0‖ * Real.exp (-(2 * τ / T2)) := by
  have hval : echoEnsemble M0 T2 τ (2 * τ) w Δω
      = conj M0 * ((Real.exp (-(2 * τ / T2)) : ℝ) : ℂ) := by
    unfold echoEnsemble
    rw [show (∑ j, (w j : ℂ) * echoSol M0 (Δω j) T2 τ (2 * τ))
          = ∑ j, (w j : ℂ) * (conj M0 * ((Real.exp (-(2 * τ / T2)) : ℝ) : ℂ)) from
        Finset.sum_congr rfl (fun j _ => by rw [echoSol_at_echo]),
      ← Finset.sum_mul, ← Complex.ofReal_sum, hsum]
    push_cast
    ring
  rw [hval, norm_mul, RCLike.norm_conj, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)]

/-! ## Self-diffusion in a field gradient: the Hahn/Carr–Purcell attenuation -/

/-- The Hahn-sequence phase-accumulation kernel: `t` on `[0, τ]` and `2τ - t` on
`[τ, 2τ]`, written uniformly as `min t (2τ - t)`. The refocusing pulse flips the sign of the
accumulated gradient phase, giving this triangular weighting. -/
def diffKernel (τ t : ℝ) : ℝ := min t (2 * τ - t)

/-- On the first interval the kernel equals the elapsed time. -/
theorem diffKernel_eq_left (τ t : ℝ) (ht : t ≤ τ) : diffKernel τ t = t := by
  unfold diffKernel; exact min_eq_left (by linarith)

/-- On the second interval the kernel equals the time remaining to the echo. -/
theorem diffKernel_eq_right (τ t : ℝ) (ht : τ ≤ t) : diffKernel τ t = 2 * τ - t := by
  unfold diffKernel; exact min_eq_right (by linarith)

/-- **Exact phase-variance integral.** By the fundamental theorem of calculus the squared
kernel integrates to `∫₀^{2τ} f_τ(t)² dt = 2τ³/3`. -/
theorem diffKernel_sq_integral (τ : ℝ) (hτ : 0 ≤ τ) :
    ∫ t in (0 : ℝ)..(2 * τ), diffKernel τ t ^ 2 = 2 * τ ^ 3 / 3 := by
  have hcont : Continuous fun t : ℝ => diffKernel τ t ^ 2 := by
    unfold diffKernel
    exact (continuous_id.min (continuous_const.sub continuous_id)).pow 2
  have hint1 : IntervalIntegrable (fun t => diffKernel τ t ^ 2) MeasureTheory.volume 0 τ :=
    hcont.intervalIntegrable 0 τ
  have hint2 : IntervalIntegrable (fun t => diffKernel τ t ^ 2) MeasureTheory.volume τ (2 * τ) :=
    hcont.intervalIntegrable τ (2 * τ)
  rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
  have hleft : ∫ t in (0 : ℝ)..τ, diffKernel τ t ^ 2 = ∫ t in (0 : ℝ)..τ, t ^ 2 := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le hτ] at ht
    change diffKernel τ t ^ 2 = t ^ 2
    rw [diffKernel_eq_left τ t ht.2]
  have hright : ∫ t in τ..(2 * τ), diffKernel τ t ^ 2
      = ∫ t in τ..(2 * τ), (2 * τ - t) ^ 2 := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le (by linarith)] at ht
    change diffKernel τ t ^ 2 = (2 * τ - t) ^ 2
    rw [diffKernel_eq_right τ t ht.1]
  have hsub : ∫ t in τ..(2 * τ), (2 * τ - t) ^ 2
      = ∫ x in (2 * τ - 2 * τ)..(2 * τ - τ), x ^ 2 :=
    intervalIntegral.integral_comp_sub_left (fun x => x ^ 2) (2 * τ)
  rw [hleft, hright, hsub, integral_pow, integral_pow]
  push_cast
  ring

/-- The accumulated phase variance at the echo for self-diffusion with coefficient `D` in a
gradient `G`: `σ²_φ(2τ) = 2 D (γG)² ∫₀^{2τ} f_τ²`. -/
def phaseVariance (D γ G τ : ℝ) : ℝ :=
  2 * D * (γ * G) ^ 2 * ∫ t in (0 : ℝ)..(2 * τ), diffKernel τ t ^ 2

/-- **Cubic-in-delay, quadratic-in-gradient phase variance.**
`σ²_φ(2τ) = (4/3) D γ² G² τ³`. -/
theorem phaseVariance_eq (D γ G τ : ℝ) (hτ : 0 ≤ τ) :
    phaseVariance D γ G τ = 4 / 3 * D * γ ^ 2 * G ^ 2 * τ ^ 3 := by
  unfold phaseVariance
  rw [diffKernel_sq_integral τ hτ]
  ring

/-- **Exact Gaussian attenuation.** The echo is attenuated by `exp(-σ²_φ/2)`, which equals
`exp(-(2/3) D γ² G² τ³)`. -/
theorem gaussianAttenuation_eq (D γ G τ : ℝ) (hτ : 0 ≤ τ) :
    Real.exp (-phaseVariance D γ G τ / 2)
      = Real.exp (-(2 / 3 * D * γ ^ 2 * G ^ 2 * τ ^ 3)) := by
  rw [phaseVariance_eq D γ G τ hτ]
  congr 1
  ring

/-- The full echo amplitude in a gradient:
`A(2τ) = A₀ exp(-2τ/T₂ - (2/3) D γ² G² τ³)`, combining transverse relaxation with the
diffusion attenuation. -/
def echoAmplitude (A0 D γ G T2 τ : ℝ) : ℝ :=
  A0 * Real.exp (-(2 * τ / T2) - 2 / 3 * D * γ ^ 2 * G ^ 2 * τ ^ 3)

/-- **Diffusion strictly attenuates the echo.** For positive diffusion, gradient, gyromagnetic
ratio and delay the gradient echo is strictly below the pure-relaxation echo. -/
theorem echoAmplitude_lt (A0 D γ G T2 τ : ℝ) (hA0 : 0 < A0) (hD : 0 < D)
    (hγ : 0 < γ) (hG : 0 < G) (hτ : 0 < τ) :
    echoAmplitude A0 D γ G T2 τ < A0 * Real.exp (-(2 * τ / T2)) := by
  unfold echoAmplitude
  rw [show (-(2 * τ / T2) - 2 / 3 * D * γ ^ 2 * G ^ 2 * τ ^ 3)
        = (-(2 * τ / T2)) + (-(2 / 3 * D * γ ^ 2 * G ^ 2 * τ ^ 3)) by ring,
    Real.exp_add, ← mul_assoc]
  have hfac : 0 < A0 * Real.exp (-(2 * τ / T2)) := mul_pos hA0 (Real.exp_pos _)
  have hlt1 : Real.exp (-(2 / 3 * D * γ ^ 2 * G ^ 2 * τ ^ 3)) < 1 := by
    rw [show (1 : ℝ) = Real.exp 0 from Real.exp_zero.symm, Real.exp_lt_exp]
    have hpos : 0 < 2 / 3 * D * γ ^ 2 * G ^ 2 * τ ^ 3 := by positivity
    linarith
  calc A0 * Real.exp (-(2 * τ / T2)) * Real.exp (-(2 / 3 * D * γ ^ 2 * G ^ 2 * τ ^ 3))
      < A0 * Real.exp (-(2 * τ / T2)) * 1 := mul_lt_mul_of_pos_left hlt1 hfac
    _ = A0 * Real.exp (-(2 * τ / T2)) := mul_one _

/-- The gradient echo is strictly decreasing in the diffusion coefficient. -/
theorem echoAmplitude_strictAnti_D (A0 γ G T2 τ : ℝ) (hA0 : 0 < A0) (hγ : 0 < γ)
    (hG : 0 < G) (hτ : 0 < τ) {D1 D2 : ℝ} (hD : D1 < D2) :
    echoAmplitude A0 D2 γ G T2 τ < echoAmplitude A0 D1 γ G T2 τ := by
  unfold echoAmplitude
  apply mul_lt_mul_of_pos_left _ hA0
  rw [Real.exp_lt_exp]
  have hc : 0 < 2 / 3 * γ ^ 2 * G ^ 2 * τ ^ 3 := by positivity
  nlinarith [hc, hD]

/-- The gradient echo is strictly decreasing in the squared gradient. -/
theorem echoAmplitude_strictAnti_Gsq (A0 D γ T2 τ : ℝ) (hA0 : 0 < A0) (hD : 0 < D)
    (hγ : 0 < γ) (hτ : 0 < τ) {G1 G2 : ℝ} (hG1 : 0 ≤ G1) (hG : G1 < G2) :
    echoAmplitude A0 D γ G2 T2 τ < echoAmplitude A0 D γ G1 T2 τ := by
  unfold echoAmplitude
  apply mul_lt_mul_of_pos_left _ hA0
  rw [Real.exp_lt_exp]
  have hc : 0 < 2 / 3 * D * γ ^ 2 * τ ^ 3 := by positivity
  have hGsq : G1 ^ 2 < G2 ^ 2 := by nlinarith [hG1, hG]
  nlinarith [hc, hGsq]

/-- The gradient echo is strictly decreasing in the delay `τ`: both transverse relaxation and
diffusion push the amplitude down as the echo is pushed out in time. -/
theorem echoAmplitude_strictAnti_tau (A0 D γ G T2 : ℝ) (hA0 : 0 < A0) (hD : 0 ≤ D)
    (hT2 : 0 < T2) {τ1 τ2 : ℝ} (hτ1 : 0 ≤ τ1) (hτ : τ1 < τ2) :
    echoAmplitude A0 D γ G T2 τ2 < echoAmplitude A0 D γ G T2 τ1 := by
  unfold echoAmplitude
  apply mul_lt_mul_of_pos_left _ hA0
  rw [Real.exp_lt_exp]
  have hA : 2 * τ1 / T2 < 2 * τ2 / T2 := by
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_lt_mul_of_pos_right (by linarith) (inv_pos.mpr hT2)
  have hB : 2 / 3 * D * γ ^ 2 * G ^ 2 * τ1 ^ 3 ≤ 2 / 3 * D * γ ^ 2 * G ^ 2 * τ2 ^ 3 := by
    apply mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hτ1 hτ.le 3)
    positivity
  linarith [hA, hB]

/-- The total diffusion exponent of a Carr–Purcell–Meiboom–Gill train of `n` echoes in total
time `T`: `n` intervals, each a Hahn echo of delay `τ = T/(2n)`. -/
def cpmgExponent (D γ G T : ℝ) (n : ℕ) : ℝ :=
  (n : ℝ) * (2 / 3 * D * γ ^ 2 * G ^ 2 * (T / (2 * n)) ^ 3)

/-- The CPMG diffusion exponent in closed form, `D γ² G² T³ / (12 n²)`, cubic in total time
and inversely quadratic in the number of echoes. -/
theorem cpmgExponent_closed (D γ G T : ℝ) {n : ℕ} (hn : 0 < n) :
    cpmgExponent D γ G T n = D * γ ^ 2 * G ^ 2 * T ^ 3 / (12 * (n : ℝ) ^ 2) := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  unfold cpmgExponent
  field_simp
  ring

/-- **CPMG suppresses diffusion by `1/n²`.** At fixed total time `T` the `n`-echo train
attenuates diffusion by the single-echo exponent divided by `n²`. -/
theorem cpmgExponent_reduction (D γ G T : ℝ) {n : ℕ} (hn : 0 < n) :
    cpmgExponent D γ G T n = cpmgExponent D γ G T 1 / (n : ℝ) ^ 2 := by
  rw [cpmgExponent_closed D γ G T hn, cpmgExponent_closed D γ G T one_pos]
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp
  ring

/-- More refocusing pulses give less diffusion attenuation: the CPMG exponent strictly
decreases as the number of echoes grows at fixed total time. -/
theorem cpmgExponent_strictAnti (D γ G T : ℝ) (hD : 0 < D) (hγ : 0 < γ) (hG : 0 < G)
    (hT : 0 < T) {n1 n2 : ℕ} (hn1 : 0 < n1) (hn : n1 < n2) :
    cpmgExponent D γ G T n2 < cpmgExponent D γ G T n1 := by
  rw [cpmgExponent_closed D γ G T hn1, cpmgExponent_closed D γ G T (lt_trans hn1 hn)]
  have hC : 0 < D * γ ^ 2 * G ^ 2 * T ^ 3 := by positivity
  have hn1r : (0 : ℝ) < (n1 : ℝ) := by exact_mod_cast hn1
  have hn12 : (n1 : ℝ) < (n2 : ℝ) := by exact_mod_cast hn
  have hn2r : (0 : ℝ) < (n2 : ℝ) := lt_trans hn1r hn12
  have hd1 : (0 : ℝ) < 12 * (n1 : ℝ) ^ 2 := by positivity
  have hd2 : (0 : ℝ) < 12 * (n2 : ℝ) ^ 2 := by positivity
  have hsq : (n1 : ℝ) ^ 2 < (n2 : ℝ) ^ 2 := by nlinarith [hn12, hn1r]
  rw [div_lt_div_iff₀ hd2 hd1]
  nlinarith [hC, hsq]

/-! ## Capstone: the echo refocuses chemical-shift dephasing (upstream reuse) -/

/-- Threading the upstream chemical-shift offset through the echo: when the static offset is
the chemical-shift gap `larmorOffset`, the echo modulus at `t = 2τ` is `|M₀| exp(-2τ/T₂)`
with no dependence on either shielding constant. Static chemical-shift inhomogeneity is
refocused exactly. -/
theorem echo_refocuses_chemical_shift (M0 : ℂ) (T2 τ gamma B0 sigma sigmaRef : ℝ) :
    ‖echoSol M0 (larmorOffset gamma sigma B0 sigmaRef) T2 τ (2 * τ)‖
      = ‖M0‖ * Real.exp (-(2 * τ / T2)) :=
  echoSol_norm_at_echo M0 (larmorOffset gamma sigma B0 sigmaRef) T2 τ

end FormalChem.SpectroscopyAndPhotochemistry.SpinEcho
