module

public import Chemlib.MaterialsAndSolidState.SolidStateDiffusion
public import Mathlib.Analysis.RCLike.Sqrt
public import Mathlib.Analysis.Complex.RealDeriv

/-!
# Drude conduction

Reference: N. W. Ashcroft and N. D. Mermin, *Solid State Physics* (1976), Ch. 1.

## Physical Scope

The signed charge and one Cartesian component of the drift velocity are used
throughout. The relaxation time and mass are positive. The harmonic convention
is exp(-iωt). Optical results assume a vacuum interface, normal incidence, unit
relative permeability and collisionless carriers. The Einstein relation uses
local classical Boltzmann equilibrium and zero net particle flux.
- Quantities use the units and types declared by this module.
- Positivity and regularity hypotheses mark its admissible regime.
- Equations follow the stated coordinates and constitutive conventions.
- Results cover the finite or asymptotic regime in their hypotheses.
- Behavior outside those hypotheses is not inferred by these results.
-/

@[expose] public section

namespace FormalChem.MaterialsAndSolidState.DrudeConductivity

noncomputable section

open Filter Complex
open scoped Topology

/-- Steady drift velocity in a constant field. -/
def steadyVelocity (q τ m E : ℝ) := q * τ / m * E

/-- Magnitude of the drift mobility. -/
def mobility (q τ m : ℝ) := |q| * τ / m

/-- Drude conductivity at zero frequency. -/
def dcConductivity (n q τ m : ℝ) := n * q ^ 2 * τ / m

/-- Multiplying the velocity derivative by the mass gives the net force. -/
def SolvesDrude (q τ m E : ℝ) (v : ℝ → ℝ) : Prop :=
  ∀ t, HasDerivAt v ((q * E - m / τ * v t) / m) t

/-- Force balance characterizes steady drift. -/
theorem steady_velocity_iff {q τ m E v : ℝ} (hτ : 0 < τ) (hm : 0 < m) :
    q * E - m / τ * v = 0 ↔ v = steadyVelocity q τ m E := by
  unfold steadyVelocity
  field_simp [hτ.ne', hm.ne']
  constructor <;> intro h <;> linarith only [h]

/-- Speed is mobility times field magnitude. -/
theorem drift_speed {q τ m E : ℝ} (hτ : 0 < τ) (hm : 0 < m) :
    |steadyVelocity q τ m E| = mobility q τ m * |E| := by
  simp [steadyVelocity, mobility, abs_mul, abs_div, abs_of_pos hτ, abs_of_pos hm]

/-- Steady current obeys Ohm's law. -/
theorem steady_current (n q τ m E : ℝ) :
    n * q * steadyVelocity q τ m E = dcConductivity n q τ m * E := by
  unfold steadyVelocity dcConductivity
  ring

/-- Conductivity scales with density and relaxation time. -/
theorem dc_scaling (a b n q τ m : ℝ) :
    dcConductivity (a * n) q (b * τ) m = a * b * dcConductivity n q τ m := by
  unfold dcConductivity
  ring

/-- DC conductivity is positive for mobile charged carriers. -/
theorem dc_pos {n q τ m : ℝ} (hn : 0 < n) (hq : q ≠ 0) (hτ : 0 < τ) (hm : 0 < m) :
    0 < dcConductivity n q τ m :=
  div_pos (mul_pos (mul_pos hn (sq_pos_of_ne_zero hq)) hτ) hm

private theorem acceleration_centered {q τ m E v : ℝ} (hm : 0 < m) (hτ : 0 < τ) :
    (q * E - m / τ * v) / m = -(v - steadyVelocity q τ m E) / τ := by
  unfold steadyVelocity
  field_simp [hm.ne', hτ.ne']
  ring

/-- The integrating factor makes the displacement from steady drift constant. -/
theorem velocity_formula {q τ m E : ℝ} {v : ℝ → ℝ} (hm : 0 < m) (hτ : 0 < τ)
    (hv : SolvesDrude q τ m E v) (t : ℝ) :
    v t = steadyVelocity q τ m E + (v 0 - steadyVelocity q τ m E) * Real.exp (-t / τ) := by
  let u := steadyVelocity q τ m E
  let f := fun s => (v s - u) * Real.exp (s / τ)
  have hf (s : ℝ) : HasDerivAt f 0 s := by
    apply (((hv s).sub_const u).mul ((hasDerivAt_id s).div_const τ).exp).congr_deriv
    rw [acceleration_centered hm hτ]
    dsimp [u]
    ring
  have hc := is_const_of_deriv_eq_zero (fun s => (hf s).differentiableAt)
    (fun s => (hf s).deriv) t 0
  change (v t - u) * Real.exp (t / τ) = (v 0 - u) * Real.exp (0 / τ) at hc
  simp only [zero_div, Real.exp_zero, mul_one] at hc
  change v t = u + (v 0 - u) * Real.exp (-t / τ)
  rw [neg_div, Real.exp_neg, ← div_eq_mul_inv, ← (eq_div_iff (Real.exp_pos _).ne').2 hc]
  ring

/-- The formula gives a global solution for every initial velocity, and fixes it uniquely. -/
theorem velocity_ivp_iff {q τ m E v₀ : ℝ} {v : ℝ → ℝ} (hm : 0 < m) (hτ : 0 < τ) :
    v 0 = v₀ ∧ SolvesDrude q τ m E v ↔
      v = fun t => steadyVelocity q τ m E + (v₀ - steadyVelocity q τ m E) * Real.exp (-t / τ) := by
  constructor
  · rintro ⟨h₀, hv⟩
    exact funext fun t => h₀ ▸ velocity_formula hm hτ hv t
  · rintro rfl
    refine ⟨by simp, fun t => ?_⟩
    rw [acceleration_centered hm hτ]
    apply (((((hasDerivAt_id t).neg.div_const τ).exp).const_mul
      (v₀ - steadyVelocity q τ m E)).const_add (steadyVelocity q τ m E)).congr_deriv
    dsimp
    ring

/-- Exponential decay characterizes the field-free initial value problem. -/
theorem field_off_ivp_iff {q τ m v₀ : ℝ} {v : ℝ → ℝ} (hm : 0 < m) (hτ : 0 < τ) :
    v 0 = v₀ ∧ SolvesDrude q τ m 0 v ↔ v = fun t => v₀ * Real.exp (-t / τ) := by
  simpa [steadyVelocity] using (velocity_ivp_iff (q := q) (E := 0) (v₀ := v₀) (v := v) hm hτ)

/-- Velocity approaches steady drift. -/
theorem velocity_tendsto {q τ m E : ℝ} {v : ℝ → ℝ} (hm : 0 < m) (hτ : 0 < τ)
    (hv : SolvesDrude q τ m E v) : Tendsto v atTop (𝓝 (steadyVelocity q τ m E)) := by
  have h := Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.atTop_div_const hτ)
  have hl := (h.const_mul (v 0 - steadyVelocity q τ m E)).const_add (steadyVelocity q τ m E)
  simp only [mul_zero, add_zero] at hl
  exact hl.congr fun t => by simpa [Function.comp_def,
    neg_div] using (velocity_formula hm hτ hv t).symm

/-- Field-free velocity loses a factor of e per relaxation time and tends to zero. -/
theorem field_off_decay {q τ m : ℝ} {v : ℝ → ℝ} (hm : 0 < m) (hτ : 0 < τ)
    (hv : SolvesDrude q τ m 0 v) :
    v τ = v 0 * Real.exp (-1) ∧ Tendsto v atTop (𝓝 0) := by
  exact ⟨by simpa [steadyVelocity, neg_div, hτ.ne'] using velocity_formula hm hτ hv τ,
    by simpa [steadyVelocity] using velocity_tendsto hm hτ hv⟩

/-! ## Harmonic response -/

/-- Complex harmonic signal with negative phase convention. -/
def harmonic (A : ℂ) (ω t : ℝ) : ℂ := A * exp (-I * ω * t)

/-- Complex Drude conductivity at angular frequency ω. -/
def acConductivity (σ₀ τ ω : ℝ) : ℂ := σ₀ / (1 - (↑(ω * τ) : ℂ) * I)

private theorem denominator_ne (ω τ : ℝ) : (1 - (↑(ω * τ) : ℂ) * I) ≠ 0 := by
  intro h
  simpa using congrArg Complex.re h

private theorem harmonic_derivative (A : ℂ) (ω t : ℝ) :
    HasDerivAt (harmonic A ω) ((-I * ω) * harmonic A ω t) t := by
  apply ((((hasDerivAt_id t).ofReal_comp.const_mul (-I * ω)).cexp).const_mul A).congr_deriv
  simp [harmonic]
  ring

/-- The time-dependent complex ODE is equivalent to a unique phasor amplitude.
Evaluating at zero gives necessity; differentiating the wave gives sufficiency. -/
theorem harmonic_ode_iff {q τ m ω : ℝ} (hm : 0 < m) (hτ : 0 < τ) (V E₀ : ℂ) :
    (∀ t, HasDerivAt (harmonic V ω)
      ((q * harmonic E₀ ω t - (m : ℂ) / τ * harmonic V ω t) / m) t) ↔
      V = ((q : ℂ) * τ / m * E₀) / (1 - (↑(ω * τ) : ℂ) * I) := by
  have hm' : (m : ℂ) ≠ 0 := ofReal_ne_zero.mpr hm.ne'
  have hτ' : (τ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hτ.ne'
  rw [eq_div_iff (denominator_ne ω τ), ofReal_mul]
  constructor
  · intro h
    have hv := (harmonic_derivative V ω 0).unique (h 0)
    simp only [harmonic, ofReal_zero, mul_zero, exp_zero, mul_one] at hv
    field_simp [hm', hτ'] at hv ⊢
    linear_combination hv
  · intro h t
    apply (harmonic_derivative V ω t).congr_deriv
    unfold harmonic
    field_simp [hm', hτ'] at h ⊢
    linear_combination h

/-- The AC conductivity relates current and field amplitudes. -/
theorem harmonic_current {q τ m ω : ℝ} (hm : 0 < m) (hτ : 0 < τ) (n : ℝ) (V E₀ : ℂ)
    (h : ∀ t, HasDerivAt (harmonic V ω)
      ((q * harmonic E₀ ω t - (m : ℂ) / τ * harmonic V ω t) / m) t) :
    (n : ℂ) * q * V = acConductivity (dcConductivity n q τ m) τ ω * E₀ := by
  rw [(harmonic_ode_iff hm hτ V E₀).1 h]
  unfold acConductivity dcConductivity
  push_cast
  ring

/-- Real and imaginary parts of the AC response. -/
theorem ac_parts (σ₀ τ ω : ℝ) :
    (acConductivity σ₀ τ ω).re = σ₀ / (1 + ω ^ 2 * τ ^ 2) ∧
    (acConductivity σ₀ τ ω).im = σ₀ * ω * τ / (1 + ω ^ 2 * τ ^ 2) := by
  constructor <;> simp [acConductivity, Complex.div_re, Complex.div_im,
    Complex.normSq_apply] <;> ring

/-- The dissipative component is positive. -/
theorem ac_re_pos {σ₀ : ℝ} (h : 0 < σ₀) (τ ω : ℝ) : 0 < (acConductivity σ₀ τ ω).re := by
  rw [(ac_parts ..).1]
  positivity

/-- Zero frequency recovers the DC conductivity. -/
theorem ac_at_zero (σ₀ τ : ℝ) : acConductivity σ₀ τ 0 = σ₀ := by simp [acConductivity]

/-- The low-frequency limit is the DC response. -/
theorem ac_tendsto_dc (σ₀ τ : ℝ) : Tendsto (acConductivity σ₀ τ) (𝓝 0) (𝓝 (σ₀ : ℂ)) := by
  rw [← ac_at_zero σ₀ τ]
  apply ContinuousAt.tendsto
  unfold acConductivity
  fun_prop (disch := simp)

/-- Conductivity vanishes at high frequency. -/
theorem ac_tendsto_atTop (σ₀ : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    Tendsto (acConductivity σ₀ τ) atTop (𝓝 0) := by
  have hd : Tendsto (fun ω : ℝ => ‖1 - (↑(ω * τ) : ℂ) * I‖) atTop atTop := by
    apply tendsto_atTop_mono (f := fun ω : ℝ => ω * τ) _ (tendsto_id.atTop_mul_const hτ)
    intro ω
    simpa using (le_abs_self (ω * τ)).trans (by simpa using abs_im_le_norm (1 - (↑(ω * τ) : ℂ) * I))
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simpa only [acConductivity, norm_div] using (tendsto_const_nhds (x := ‖(σ₀ : ℂ)‖)).div_atTop hd

/-! ## Dielectric response and normal-incidence reflection -/

/-- Carrier plasma frequency. -/
def plasmaFrequency (n q ε₀ m : ℝ) := Real.sqrt (n * q ^ 2 / (ε₀ * m))

/-- The plasma frequency is positive. -/
theorem plasma_frequency_pos {n q ε₀ m : ℝ} (hn : 0 < n) (hq : q ≠ 0)
    (hε : 0 < ε₀) (hm : 0 < m) : 0 < plasmaFrequency n q ε₀ m :=
  Real.sqrt_pos.mpr (div_pos (mul_pos hn (sq_pos_of_ne_zero hq)) (mul_pos hε hm))

/-- Squared plasma frequency in terms of carrier parameters. -/
theorem plasma_frequency_sq {n q ε₀ m : ℝ} (hn : 0 ≤ n) (hε : 0 < ε₀) (hm : 0 < m) :
    plasmaFrequency n q ε₀ m ^ 2 = n * q ^ 2 / (ε₀ * m) :=
  Real.sq_sqrt (div_nonneg (mul_nonneg hn (sq_nonneg q)) (mul_pos hε hm).le)

/-- Lossless Drude dielectric function. -/
def dielectric (ωp ω : ℝ) := 1 - ωp ^ 2 / ω ^ 2

/-- Dielectric response with finite relaxation time. -/
def dampedDielectric (ωp τ ω : ℝ) : ℂ :=
  1 - (ωp : ℂ) ^ 2 / ((ω : ℂ) * (ω + I / τ))

/-- With exp(-iωt) time dependence, the polarization current gives
ε = 1 + iσ/(ε₀ω). Its free-carrier part has the damped Drude denominator. -/
theorem damped_dielectric_from_conductivity {n q ε₀ m τ ω : ℝ} (hn : 0 ≤ n)
    (hε : 0 < ε₀) (hm : 0 < m) (hτ : 0 < τ) (hω : ω ≠ 0) :
    dampedDielectric (plasmaFrequency n q ε₀ m) τ ω =
      1 + I * acConductivity (dcConductivity n q τ m) τ ω / ((ε₀ : ℂ) * ω) := by
  have hτ' : (τ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hτ.ne'
  have hω' : (ω : ℂ) ≠ 0 := ofReal_ne_zero.mpr hω
  have hd : (ω : ℂ) + I / τ ≠ 0 := by
    intro h
    apply hω
    simpa using congrArg Complex.re h
  have ha := denominator_ne ω τ
  rw [ofReal_mul] at ha
  unfold dampedDielectric acConductivity dcConductivity
  rw [← ofReal_pow, plasma_frequency_sq hn hε hm]
  push_cast
  field_simp [ha, hd, hτ', hω', ofReal_ne_zero.mpr hε.ne', ofReal_ne_zero.mpr hm.ne']
  ring_nf
  have hfactor : (ω : ℂ) * τ + I = I * (1 - ω * τ * I) := by
    linear_combination ω * (τ : ℂ) * I_sq
  rw [hfactor, mul_inv_rev, inv_I]
  ring

/-- The lossless response is negative precisely below the plasma frequency. -/
theorem dielectric_neg_iff {ωp ω : ℝ} (hp : 0 < ωp) (hω : 0 < ω) :
    dielectric ωp ω < 0 ↔ ω < ωp := by
  unfold dielectric
  rw [sub_neg, one_lt_div (sq_pos_of_pos hω), sq_lt_sq₀ hω.le hp.le]

/-- The dielectric function vanishes at the plasma frequency. -/
theorem dielectric_at_plasma {ωp : ℝ} (hp : 0 < ωp) : dielectric ωp ωp = 0 := by
  simp [dielectric, hp.ne']

/-- The response lies between zero and one above the plasma frequency. -/
theorem dielectric_mem_unit_iff {ωp ω : ℝ} (hp : 0 < ωp) (hω : 0 < ω) :
    dielectric ωp ω ∈ Set.Ioo 0 1 ↔ ωp < ω := by
  change 0 < 1 - ωp ^ 2 / ω ^ 2 ∧ 1 - ωp ^ 2 / ω ^ 2 < 1 ↔ _
  have h : 0 < ωp ^ 2 / ω ^ 2 := by positivity
  rw [and_iff_left (by linarith), sub_pos, div_lt_one (sq_pos_of_pos hω), sq_lt_sq₀ hp.le hω.le]

/-- The high-frequency dielectric limit is one. -/
theorem dielectric_tendsto_one (ωp : ℝ) : Tendsto (dielectric ωp) atTop (𝓝 1) := by
  unfold dielectric
  simpa only [sub_zero] using (tendsto_const_nhds (x := ωp ^ 2) |>.div_atTop
    (tendsto_pow_atTop (by decide : 2 ≠ 0)) |>.const_sub (1 : ℝ))

open scoped ComplexOrder

/-- Principal complex refractive index. -/
def refractiveIndex (ωp ω : ℝ) : ℂ := Complex.sqrt (dielectric ωp ω : ℂ)

/-- Decay coefficient below the plasma frequency. -/
def extinctionCoefficient (ωp ω : ℝ) := Real.sqrt (ωp ^ 2 / ω ^ 2 - 1)

/-- The subplasma refractive index is purely imaginary. -/
theorem refractive_index_below {ωp ω : ℝ} (hω : 0 < ω) (h : ω < ωp) :
    0 < extinctionCoefficient ωp ω ∧
      refractiveIndex ωp ω = I * (extinctionCoefficient ωp ω : ℂ) := by
  have he := (dielectric_neg_iff (hω.trans h) hω).2 h
  have hk : 0 < ωp ^ 2 / ω ^ 2 - 1 := by unfold dielectric at he; linarith
  refine ⟨Real.sqrt_pos.mpr hk, ?_⟩
  have hk' : (0 : ℂ) ≤ ((ωp ^ 2 / ω ^ 2 - 1 : ℝ) : ℂ) := by
    exact_mod_cast hk.le
  unfold refractiveIndex dielectric extinctionCoefficient
  rw [← neg_sub (ωp ^ 2 / ω ^ 2) 1, ofReal_neg, Complex.sqrt_neg_of_nonneg hk',
    Complex.sqrt_of_nonneg hk', ofReal_re]

/-- Normal-incidence power reflectivity. -/
def reflectivity (index : ℂ) : ℝ := ‖(1 - index) / (1 + index)‖ ^ 2

private theorem reflectivity_imaginary (κ : ℝ) : reflectivity (I * (κ : ℂ)) = 1 := by
  have hd : 1 + I * (κ : ℂ) ≠ 0 := by
    intro h
    simpa using congrArg Complex.re h
  have he : ‖1 - I * (κ : ℂ)‖ = ‖1 + I * (κ : ℂ)‖ := by
    simpa [sub_eq_add_neg] using (Complex.norm_conj (1 + I * (κ : ℂ)))
  simp [reflectivity, he, hd]

/-- Reflection is total below the plasma frequency. -/
theorem reflectivity_below_plasma {ωp ω : ℝ} (hω : 0 < ω) (h : ω < ωp) :
    reflectivity (refractiveIndex ωp ω) = 1 := by
  rw [(refractive_index_below hω h).2, reflectivity_imaginary]

/-- Reflectivity is below unity above the plasma frequency. -/
theorem reflectivity_above_plasma {ωp ω : ℝ} (hp : 0 < ωp) (h : ωp < ω) :
    reflectivity (refractiveIndex ωp ω) < 1 := by
  obtain ⟨he, he'⟩ := (dielectric_mem_unit_iff hp (hp.trans h)).2 h
  have hc : (0 : ℂ) ≤ ↑(dielectric ωp ω) := by exact_mod_cast he.le
  let r := Real.sqrt (dielectric ωp ω)
  have hr : 0 < r := Real.sqrt_pos.mpr he
  have hr' : r < 1 := by
    have hs := Real.sq_sqrt he.le
    change Real.sqrt (dielectric ωp ω) < 1
    nlinarith
  have hi : refractiveIndex ωp ω = (r : ℂ) := Complex.sqrt_of_nonneg hc
  rw [hi, reflectivity]
  have hnorm : ‖(1 - (r : ℂ)) / (1 + r)‖ = (1 - r) / (1 + r) := by
    rw [← ofReal_one, ← ofReal_sub, ← ofReal_add, ← ofReal_div, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (div_nonneg (by linarith) (by linarith))]
  rw [hnorm]
  have hlt : (1 - r) / (1 + r) < 1 := (div_lt_one (by linarith)).2 (by linarith)
  exact pow_lt_one₀ (div_nonneg (by linarith) (by linarith)) hlt (by decide)

/-! ## Einstein relation from equilibrium drift and Fick flux -/

open Chemlib.MaterialsAndSolidState.SolidStateDiffusion
  (flux1D Conserves1D Concentration heat_equation_1D)

/-- Local classical Boltzmann statistics give kT ∂ₓc = q E c. At a nonzero
density gradient, cancellation of drift and Fick flux determines D uniquely. -/
theorem einstein_relation {c : ℝ → ℝ} {D k T q E τ m x : ℝ} (hq : q ≠ 0)
    (hg : deriv c x ≠ 0) (hBoltzmann : k * T * deriv c x = q * E * c x)
    (hflux : c x * steadyVelocity q τ m E + flux1D (fun _ => D) c x = 0) :
    D = mobility q τ m * k * T / |q| := by
  unfold flux1D steadyVelocity at hflux
  unfold mobility
  rw [eq_div_iff (abs_ne_zero.mpr hq)]
  apply mul_right_cancel₀ hg
  linear_combination -|q| * hflux - (|q| * τ / m) * hBoltzmann

/-- Once an equilibrium profile fixes a uniform diffusivity, conservation of the
Fick flux evolves any smooth concentration with the same Einstein coefficient. -/
theorem einstein_heat_equation {cEq : ℝ → ℝ} {c : Concentration ℝ}
    {D k T q E τ m y t x : ℝ} (hq : q ≠ 0) (hg : deriv cEq y ≠ 0)
    (hBoltzmann : k * T * deriv cEq y = q * E * cEq y)
    (hflux : cEq y * steadyVelocity q τ m E + flux1D (fun _ => D) cEq y = 0)
    (hc₁ : ∀ᶠ z in 𝓝 x, DifferentiableAt ℝ (c t) z)
    (hc : DifferentiableAt ℝ (deriv (c t)) x)
    (hcons : Conserves1D c (flux1D (fun _ => D) (c t)) t x) :
    deriv (fun s => c s x) t = mobility q τ m * k * T / |q| * deriv (deriv (c t)) x := by
  rw [heat_equation_1D hc₁ hc hcons, einstein_relation hq hg hBoltzmann hflux]

end
end FormalChem.MaterialsAndSolidState.DrudeConductivity
