module

public import Chemlib.SpectroscopyAndPhotochemistry.EinsteinCoefficients
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The Mössbauer effect: recoilless emission, the Lamb–Mössbauer factor, hyperfine shifts

A nucleus bound in a harmonic (Debye) lattice can emit or absorb a gamma quantum
without transferring recoil momentum to a single nucleus. This file develops, from
first principles:

* **Recoil kinematics.** From momentum conservation `p_γ = E_γ / c` and the kinetic
  energy `p²/(2M)`, the free-nucleus recoil energy is `E_R = E_γ² / (2 M c²)`. Emission
  and absorption lines sit at `E₀ ∓ E_R`, separated by `2 E_R`, and the recoil energy
  vanishes in the macroscopic-mass limit.

* **Lamb–Mössbauer recoilless fraction.** With the continuous Debye kernel
  `g(u) = u / (eᵘ - 1)` (extended by `g(0) = 1`), the Debye–Waller exponent is
  `2W(T) = 3E_R/(2k_BΘ_D) + (6E_R/(k_BΘ_D))(T/Θ_D)² ∫₀^{Θ_D/T} g` and
  `f(T) = exp(-2W(T))`. We prove `f ∈ (0,1)`, strict monotonicity (down in `T` and
  `E_R`, up in `Θ_D`), the exact zero-point limit `f(0⁺) = exp(-3E_R/(2k_BΘ_D))`, the
  high-temperature asymptotics, and the free-nucleus limit `Θ_D → 0⁺ ⟹ f → 0`.

* **Natural linewidth, isomer shift, quadrupole splitting.** The natural linewidth
  `Γ = ħ A₂₁` is tied to the upstream `EinsteinCoefficients` development; the Lorentzian
  line has full width at half maximum equal to `Γ`; the free-nucleus overlap vanishes as
  `Γ → 0` while the recoilless overlap stays at the peak; the isomer shift follows from a
  genuine radial integral over a uniform spherical nuclear charge; and the axial
  quadrupole splitting for `I = 3/2` follows from the quadrupole Hamiltonian eigenvalues.

Scope: harmonic lattice in the Debye model; magnetic hyperfine splitting and
thick-absorber effects are excluded. Reference: R. Mössbauer, Kernresonanzfluoreszenz
von Gammastrahlung in Ir-191, Z. Phys. 151 (1958), 124–143.

## Physical Scope
- Quantities use the units and types declared by this module.
- Positivity and regularity hypotheses mark its admissible regime.
- Equations follow the stated coordinates and constitutive conventions.
- Results cover the finite or asymptotic regime in their hypotheses.
- Behavior outside those hypotheses is not inferred by these results.
-/

@[expose] public section

namespace FormalChem.SpectroscopyAndPhotochemistry.MoessbauerEffect

open Real Filter Topology MeasureTheory Set intervalIntegral

noncomputable section

/-! ## Free-nucleus recoil kinematics -/

/-- Free-nucleus recoil energy for a gamma quantum of energy `Eγ`. -/
def recoilEnergy (Eγ M c : ℝ) : ℝ := Eγ ^ 2 / (2 * M * c ^ 2)

/-- The recoil energy is the kinetic energy `p²/(2M)` carried by a nucleus that absorbs
the photon momentum `p = Eγ / c`. -/
theorem recoilEnergy_from_momentum {M c : ℝ} (hM : 0 < M) (hc : 0 < c) (Eγ : ℝ) :
    (Eγ / c) ^ 2 / (2 * M) = recoilEnergy Eγ M c := by
  unfold recoilEnergy
  rw [div_pow]
  field_simp

/-- Energy–momentum conservation: if `E₀ = Eγ + p²/(2M)` with `p = Eγ/c`, then the
energy not carried by the photon is exactly the recoil energy. -/
theorem recoil_conservation {M c : ℝ} (hM : 0 < M) (hc : 0 < c) {E₀ Eγ : ℝ}
    (hcons : E₀ = Eγ + (Eγ / c) ^ 2 / (2 * M)) : E₀ - Eγ = recoilEnergy Eγ M c := by
  rw [hcons, ← recoilEnergy_from_momentum hM hc]
  ring

/-- Centre of the recoilless-free emission line (nucleus recoils forward). -/
def emissionLine (E₀ ER : ℝ) : ℝ := E₀ - ER

/-- Centre of the recoilless-free absorption line (photon must supply the recoil). -/
def absorptionLine (E₀ ER : ℝ) : ℝ := E₀ + ER

/-- The free-nucleus emission and absorption lines are separated by twice the recoil
energy. -/
theorem lineSeparation (E₀ ER : ℝ) : absorptionLine E₀ ER - emissionLine E₀ ER = 2 * ER := by
  unfold absorptionLine emissionLine; ring

/-- In the macroscopic-mass (rigid-lattice) limit the recoil energy vanishes. -/
theorem recoilEnergy_macroscopic_limit {Eγ c : ℝ} (hc : 0 < c) :
    Tendsto (fun M => recoilEnergy Eγ M c) atTop (𝓝 0) := by
  have hco : Tendsto (fun M : ℝ => (Eγ ^ 2 / (2 * c ^ 2)) * M⁻¹) atTop (𝓝 0) := by
    have h := tendsto_inv_atTop_zero.const_mul (Eγ ^ 2 / (2 * c ^ 2))
    rwa [mul_zero] at h
  refine hco.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with M hM
  unfold recoilEnergy
  field_simp

/-! ## The continuous Debye kernel `g(u) = u / (eᵘ - 1)` -/

/-- The Debye integrand, extended continuously by `g(0) = 1`. -/
def debyeKernel (u : ℝ) : ℝ := if u = 0 then 1 else u / (Real.exp u - 1)

/-- Value of the Debye kernel at zero. -/
@[simp] theorem debyeKernel_zero : debyeKernel 0 = 1 := by simp [debyeKernel]

/-- Formula for the Debye kernel away from zero. -/
theorem debyeKernel_of_ne {u : ℝ} (hu : u ≠ 0) :
    debyeKernel u = u / (Real.exp u - 1) := by simp [debyeKernel, hu]

/-- The extended Debye kernel is strictly positive on `[0, ∞)`. -/
theorem debyeKernel_pos {u : ℝ} (hu : 0 ≤ u) : 0 < debyeKernel u := by
  rcases eq_or_lt_of_le hu with h | h
  · simp [← h]
  · rw [debyeKernel_of_ne (ne_of_gt h)]
    exact div_pos h (by have := Real.one_lt_exp_iff.mpr h; linarith)

/-- The extended Debye kernel is bounded above by `1` on `[0, ∞)`. -/
theorem debyeKernel_le_one {u : ℝ} (hu : 0 ≤ u) : debyeKernel u ≤ 1 := by
  rcases eq_or_lt_of_le hu with h | h
  · simp [← h]
  · rw [debyeKernel_of_ne (ne_of_gt h)]
    rw [div_le_one (by have := Real.one_lt_exp_iff.mpr h; linarith)]
    have := Real.add_one_le_exp u; linarith

/-- The extended Debye kernel is continuous on all of `ℝ`. -/
theorem debyeKernel_continuous : Continuous debyeKernel := by
  rw [continuous_iff_continuousAt]
  intro x
  rcases eq_or_ne x 0 with rfl | hx
  · -- Removable singularity: `(eᵘ - 1)/u → 1`, so `u/(eᵘ-1) → 1 = g(0)`.
    have hd : HasDerivAt Real.exp 1 0 := by simpa using Real.hasDerivAt_exp 0
    have hs : Tendsto (slope Real.exp 0) (𝓝[≠] (0 : ℝ)) (𝓝 1) :=
      hasDerivAt_iff_tendsto_slope.mp hd
    have hslope : Tendsto (fun u => (Real.exp u - 1) / u) (𝓝[≠] (0 : ℝ)) (𝓝 1) := by
      refine hs.congr ?_
      intro u; rw [slope_def_field, Real.exp_zero, sub_zero]
    have hinv : Tendsto (fun u => ((Real.exp u - 1) / u)⁻¹) (𝓝[≠] (0 : ℝ)) (𝓝 1) := by
      simpa using hslope.inv₀ (one_ne_zero)
    have hev : (fun u => ((Real.exp u - 1) / u)⁻¹) =ᶠ[𝓝[≠] (0 : ℝ)] debyeKernel := by
      filter_upwards [self_mem_nhdsWithin] with u hu
      rw [debyeKernel_of_ne hu, inv_div]
    have hpunct : Tendsto debyeKernel (𝓝[≠] (0 : ℝ)) (𝓝 1) := hinv.congr' hev
    have hsplit : 𝓝 (0 : ℝ) = 𝓝[≠] 0 ⊔ 𝓝[{0}] 0 := by
      rw [← nhdsWithin_union, compl_union_self, nhdsWithin_univ]
    have : Tendsto debyeKernel (𝓝 (0 : ℝ)) (𝓝 (debyeKernel 0)) := by
      rw [debyeKernel_zero, hsplit, tendsto_sup]
      refine ⟨hpunct, ?_⟩
      rw [nhdsWithin_singleton]
      simpa using tendsto_pure_nhds debyeKernel 0
    exact this
  · have hden : Real.exp x - 1 ≠ 0 :=
      sub_ne_zero.mpr (fun h => hx (Real.exp_injective (by rw [Real.exp_zero]; exact h)))
    have hcont : ContinuousAt (fun u => u / (Real.exp u - 1)) x :=
      ContinuousAt.div continuousAt_id (Real.continuous_exp.sub continuous_const).continuousAt hden
    have heq : debyeKernel =ᶠ[𝓝 x] (fun u => u / (Real.exp u - 1)) := by
      filter_upwards [compl_singleton_mem_nhds hx] with u hu
      exact debyeKernel_of_ne hu
    exact hcont.congr heq.symm

/-- The extended Debye kernel is strictly decreasing on `[0, ∞)`. -/
theorem debyeKernel_strictAntiOn : StrictAntiOn debyeKernel (Set.Ici 0) := by
  apply strictAntiOn_of_deriv_neg (convex_Ici 0) debyeKernel_continuous.continuousOn
  intro x hx
  rw [interior_Ici] at hx
  have hx0 : (0 : ℝ) < x := hx
  have hxne : x ≠ 0 := ne_of_gt hx0
  have h1 : 1 < Real.exp x := Real.one_lt_exp_iff.mpr hx0
  have hden : Real.exp x - 1 ≠ 0 := sub_ne_zero.mpr h1.ne'
  have heq : debyeKernel =ᶠ[𝓝 x] (fun u => u / (Real.exp u - 1)) := by
    filter_upwards [Ioi_mem_nhds hx0] with u hu
    exact debyeKernel_of_ne (ne_of_gt hu)
  have hp : HasDerivAt (fun u : ℝ => u) 1 x := hasDerivAt_id x
  have hq : HasDerivAt (fun u : ℝ => Real.exp u - 1) (Real.exp x) x :=
    (Real.hasDerivAt_exp x).sub_const 1
  have hdiv : HasDerivAt (fun u => u / (Real.exp u - 1))
      ((1 * (Real.exp x - 1) - x * Real.exp x) / (Real.exp x - 1) ^ 2) x := hp.div hq hden
  have hderiv : HasDerivAt debyeKernel
      ((1 * (Real.exp x - 1) - x * Real.exp x) / (Real.exp x - 1) ^ 2) x :=
    hdiv.congr_of_eventuallyEq heq
  rw [hderiv.deriv]
  have hnum : 1 * (Real.exp x - 1) - x * Real.exp x < 0 := by
    have hlt : -x + 1 < Real.exp (-x) := Real.add_one_lt_exp (neg_ne_zero.mpr hxne)
    have h2 : (-x + 1) * Real.exp x < Real.exp (-x) * Real.exp x :=
      mul_lt_mul_of_pos_right hlt (Real.exp_pos x)
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h2
    nlinarith [h2]
  exact div_neg_of_neg_of_pos hnum (pow_pos (by linarith) 2)

/-- Monotone (non-strict) form of the previous lemma. -/
theorem debyeKernel_antitoneOn : AntitoneOn debyeKernel (Set.Ici 0) :=
  debyeKernel_strictAntiOn.antitoneOn

/-! ## The Debye integral `D(x) = ∫₀ˣ g(u) du` -/

/-- The Debye integral of the recoilless exponent. -/
def debyeD (x : ℝ) : ℝ := ∫ u in (0 : ℝ)..x, debyeKernel u

/-- Value of the Debye function at zero. -/
@[simp] theorem debyeD_zero : debyeD 0 = 0 := by simp [debyeD]

/-- The Debye kernel is integrable on finite intervals. -/
theorem debyeKernel_intervalIntegrable (a b : ℝ) :
    IntervalIntegrable debyeKernel volume a b :=
  debyeKernel_continuous.intervalIntegrable a b

/-- The Debye integral is nonnegative for nonnegative upper limits. -/
theorem debyeD_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ debyeD x :=
  intervalIntegral.integral_nonneg hx (fun _u hu => (debyeKernel_pos hu.1).le)

/-- The Debye integral is strictly positive for positive upper limits. -/
theorem debyeD_pos {x : ℝ} (hx : 0 < x) : 0 < debyeD x :=
  intervalIntegral_pos_of_pos_on (debyeKernel_intervalIntegrable 0 x)
    (fun _u hu => debyeKernel_pos hu.1.le) hx

/-- Since `g ≤ 1`, the Debye integral is bounded above by its upper limit. -/
theorem debyeD_le {x : ℝ} (hx : 0 ≤ x) : debyeD x ≤ x := by
  have h1 : debyeD x ≤ ∫ _u in (0 : ℝ)..x, (1 : ℝ) :=
    intervalIntegral.integral_mono_on hx (debyeKernel_intervalIntegrable 0 x)
      intervalIntegrable_const (fun _u hu => debyeKernel_le_one hu.1)
  simpa using h1

/-- Linear rescaling of the integration variable: `D(c) = c ∫₀¹ g(c w) dw`. -/
theorem debyeD_eq_scaled {c : ℝ} (hc : 0 < c) :
    debyeD c = c * ∫ w in (0 : ℝ)..1, debyeKernel (c * w) := by
  have h := intervalIntegral.integral_comp_mul_left debyeKernel hc.ne' (a := (0 : ℝ)) (b := (1 : ℝ))
  rw [h, mul_zero, mul_one, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]
  rfl

/-- The right derivative of the Debye integral at the origin is `g(0) = 1`. -/
theorem debyeD_hasDerivAt_zero : HasDerivAt debyeD 1 0 := by
  have h := intervalIntegral.integral_hasStrictDerivAt_right
    (debyeKernel_intervalIntegrable 0 0)
    (debyeKernel_continuous.stronglyMeasurableAtFilter volume (𝓝 0))
    debyeKernel_continuous.continuousAt
  rw [debyeKernel_zero] at h
  exact h.hasDerivAt

/-- `D(x)/x → 1` as `x → 0⁺`: the small-argument slope of the Debye integral. -/
theorem debyeD_div_tendsto_one : Tendsto (fun x => debyeD x / x) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  have hslope : Tendsto (slope debyeD 0) (𝓝[≠] (0 : ℝ)) (𝓝 1) :=
    hasDerivAt_iff_tendsto_slope.mp debyeD_hasDerivAt_zero
  have hpunct : Tendsto (fun x => debyeD x / x) (𝓝[≠] (0 : ℝ)) (𝓝 1) := by
    refine hslope.congr ?_
    intro x; rw [slope_def_field, debyeD_zero, sub_zero, sub_zero]
  exact hpunct.mono_left (nhdsWithin_mono 0 (fun x hx => ne_of_gt hx))

/-! ## The Lamb–Mössbauer recoilless fraction -/

/-- Twice the Debye–Waller exponent. -/
def twoW (ER kB ΘD T : ℝ) : ℝ :=
  3 * ER / (2 * kB * ΘD) + 6 * ER / (kB * ΘD) * (T / ΘD) ^ 2 * debyeD (ΘD / T)

/-- The Lamb–Mössbauer recoilless fraction `f(T) = exp(-2W(T))`. -/
def lambMoessbauer (ER kB ΘD T : ℝ) : ℝ := Real.exp (-(twoW ER kB ΘD T))

/-- Continuity of the rescaled Debye kernel `w ↦ g(c w)`. -/
private theorem continuous_scaledKernel (c : ℝ) :
    Continuous (fun w : ℝ => debyeKernel (c * w)) :=
  debyeKernel_continuous.comp (continuous_const.mul continuous_id)

/-- For a positive linear argument, `T · g(ΘD w / T) = ΘD w / (exp(ΘD w / T) - 1)`. -/
private theorem recoil_term_eq {ΘD T w : ℝ} (hΘ : 0 < ΘD) (hT : 0 < T) (hw : 0 < w) :
    T * debyeKernel (ΘD / T * w) = ΘD * w / (Real.exp (ΘD * w / T) - 1) := by
  have harg : ΘD / T * w = ΘD * w / T := by ring
  have hpos : (0 : ℝ) < ΘD * w / T := div_pos (mul_pos hΘ hw) hT
  have hDpos : 0 < Real.exp (ΘD * w / T) - 1 := by
    have := Real.one_lt_exp_iff.mpr hpos; linarith
  rw [harg, debyeKernel_of_ne (ne_of_gt hpos)]
  field_simp

/-- The reciprocal-denominator quantity `a / (exp(a/T) - 1)` strictly increases in `T`. -/
private theorem recoil_frac_mono {a T₁ T₂ : ℝ} (ha : 0 < a) (hT₁ : 0 < T₁) (h12 : T₁ < T₂) :
    a / (Real.exp (a / T₁) - 1) < a / (Real.exp (a / T₂) - 1) := by
  have hT₂ : 0 < T₂ := hT₁.trans h12
  have harg : a / T₂ < a / T₁ := div_lt_div_of_pos_left ha hT₁ h12
  have hexp : Real.exp (a / T₂) < Real.exp (a / T₁) := Real.exp_lt_exp.mpr harg
  have hpos₂ : 0 < Real.exp (a / T₂) - 1 := by
    have := Real.one_lt_exp_iff.mpr (div_pos ha hT₂); linarith
  exact div_lt_div_of_pos_left ha hpos₂ (by linarith)

/-- The rescaled weight `(T/ΘD)² D(ΘD/T)` as a parameter integral over `[0,1]`. -/
private theorem debyeWeight_eq_integral {ΘD T : ℝ} (hΘ : 0 < ΘD) (hT : 0 < T) :
    (T / ΘD) ^ 2 * debyeD (ΘD / T)
      = (∫ w in (0 : ℝ)..1, T * debyeKernel (ΘD / T * w)) / ΘD := by
  rw [debyeD_eq_scaled (div_pos hΘ hT), intervalIntegral.integral_const_mul]
  field_simp

/-- The Debye weight `(T/ΘD)² D(ΘD/T)` is strictly increasing in temperature. -/
private theorem debyeWeight_strictMono {ΘD : ℝ} (hΘ : 0 < ΘD) {T₁ T₂ : ℝ}
    (hT₁ : 0 < T₁) (h12 : T₁ < T₂) :
    (T₁ / ΘD) ^ 2 * debyeD (ΘD / T₁) < (T₂ / ΘD) ^ 2 * debyeD (ΘD / T₂) := by
  have hT₂ : 0 < T₂ := hT₁.trans h12
  rw [debyeWeight_eq_integral hΘ hT₁, debyeWeight_eq_integral hΘ hT₂,
    div_lt_div_iff_of_pos_right hΘ]
  have hc₁ : Continuous (fun w : ℝ => T₁ * debyeKernel (ΘD / T₁ * w)) :=
    continuous_const.mul (continuous_scaledKernel (ΘD / T₁))
  have hc₂ : Continuous (fun w : ℝ => T₂ * debyeKernel (ΘD / T₂ * w)) :=
    continuous_const.mul (continuous_scaledKernel (ΘD / T₂))
  have hpos : 0 < ∫ w in (0 : ℝ)..1,
      (T₂ * debyeKernel (ΘD / T₂ * w) - T₁ * debyeKernel (ΘD / T₁ * w)) := by
    apply intervalIntegral_pos_of_pos_on ((hc₂.sub hc₁).intervalIntegrable 0 1) _ (by norm_num)
    intro w hw
    have hw0 : 0 < w := hw.1
    change 0 < T₂ * debyeKernel (ΘD / T₂ * w) - T₁ * debyeKernel (ΘD / T₁ * w)
    rw [recoil_term_eq hΘ hT₂ hw0, recoil_term_eq hΘ hT₁ hw0]
    have := recoil_frac_mono (a := ΘD * w) (mul_pos hΘ hw0) hT₁ h12
    linarith
  rw [intervalIntegral.integral_sub (hc₂.intervalIntegrable 0 1) (hc₁.intervalIntegrable 0 1)]
    at hpos
  linarith

/-- The exponent `2W` is strictly positive. -/
private theorem twoW_pos {ER kB ΘD T : ℝ} (hER : 0 < ER) (hkB : 0 < kB) (hΘ : 0 < ΘD)
    (hT : 0 < T) : 0 < twoW ER kB ΘD T := by
  have h2 : 0 ≤ 6 * ER / (kB * ΘD) * (T / ΘD) ^ 2 * debyeD (ΘD / T) :=
    mul_nonneg (by positivity) (debyeD_nonneg (le_of_lt (div_pos hΘ hT)))
  have h1 : 0 < 3 * ER / (2 * kB * ΘD) := by positivity
  unfold twoW; linarith

/-- The recoilless fraction lies strictly between `0` and `1`. -/
theorem lambMoessbauer_mem_Ioo {ER kB ΘD T : ℝ} (hER : 0 < ER) (hkB : 0 < kB)
    (hΘ : 0 < ΘD) (hT : 0 < T) : lambMoessbauer ER kB ΘD T ∈ Set.Ioo 0 1 := by
  refine ⟨Real.exp_pos _, ?_⟩
  rw [lambMoessbauer, Real.exp_lt_one_iff]
  linarith [twoW_pos hER hkB hΘ hT]

/-- The recoilless fraction strictly decreases with temperature. -/
theorem lambMoessbauer_strictAntiOn_temperature {ER kB ΘD : ℝ}
    (hER : 0 < ER) (hkB : 0 < kB) (hΘ : 0 < ΘD) :
    StrictAntiOn (fun T => lambMoessbauer ER kB ΘD T) (Set.Ioi 0) := by
  intro T₁ hT₁ T₂ hT₂ h12
  simp only [Set.mem_Ioi] at hT₁ hT₂
  have hco : (0 : ℝ) < 6 * ER / (kB * ΘD) := by positivity
  have hdiff : twoW ER kB ΘD T₂ - twoW ER kB ΘD T₁
      = 6 * ER / (kB * ΘD) *
        ((T₂ / ΘD) ^ 2 * debyeD (ΘD / T₂) - (T₁ / ΘD) ^ 2 * debyeD (ΘD / T₁)) := by
    unfold twoW; ring
  have hpos : 0 < twoW ER kB ΘD T₂ - twoW ER kB ΘD T₁ := by
    rw [hdiff]
    exact mul_pos hco (by linarith [debyeWeight_strictMono hΘ hT₁ h12])
  change lambMoessbauer ER kB ΘD T₂ < lambMoessbauer ER kB ΘD T₁
  rw [lambMoessbauer, lambMoessbauer]
  exact Real.exp_lt_exp.mpr (by linarith)

/-- The recoilless fraction strictly decreases with the recoil energy. -/
theorem lambMoessbauer_strictAntiOn_recoil {kB ΘD T : ℝ}
    (hkB : 0 < kB) (hΘ : 0 < ΘD) (hT : 0 < T) :
    StrictAntiOn (fun ER => lambMoessbauer ER kB ΘD T) (Set.Ioi 0) := by
  intro E₁ hE₁ E₂ hE₂ h12
  simp only [Set.mem_Ioi] at hE₁ hE₂
  have hK : 0 < 3 / (2 * kB * ΘD) + 6 / (kB * ΘD) * (T / ΘD) ^ 2 * debyeD (ΘD / T) := by
    have h2 : 0 ≤ 6 / (kB * ΘD) * (T / ΘD) ^ 2 * debyeD (ΘD / T) :=
      mul_nonneg (by positivity) (debyeD_nonneg (le_of_lt (div_pos hΘ hT)))
    have h1 : 0 < 3 / (2 * kB * ΘD) := by positivity
    linarith
  have hdiff : twoW E₂ kB ΘD T - twoW E₁ kB ΘD T
      = (E₂ - E₁) * (3 / (2 * kB * ΘD) + 6 / (kB * ΘD) * (T / ΘD) ^ 2 * debyeD (ΘD / T)) := by
    unfold twoW; ring
  have hpos : 0 < twoW E₂ kB ΘD T - twoW E₁ kB ΘD T := by
    rw [hdiff]; exact mul_pos (by linarith) hK
  change lambMoessbauer E₂ kB ΘD T < lambMoessbauer E₁ kB ΘD T
  rw [lambMoessbauer, lambMoessbauer]
  exact Real.exp_lt_exp.mpr (by linarith)

/-- Pointwise antitone comparison of the reparametrised integrand in the Debye
temperature. -/
private theorem debye_integrand_anti {ΘD₁ ΘD₂ T w : ℝ}
    (hΘ₁ : 0 < ΘD₁) (h12 : ΘD₁ < ΘD₂) (hT : 0 < T) (hw : 0 ≤ w) :
    debyeKernel (ΘD₂ / T * w) / ΘD₂ ^ 2 ≤ debyeKernel (ΘD₁ / T * w) / ΘD₁ ^ 2 := by
  have hΘ₂ : 0 < ΘD₂ := hΘ₁.trans h12
  have ha1 : (0 : ℝ) ≤ ΘD₁ / T * w := by positivity
  have hle_arg : ΘD₁ / T * w ≤ ΘD₂ / T * w :=
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h12.le hT.le) hw
  have hker : debyeKernel (ΘD₂ / T * w) ≤ debyeKernel (ΘD₁ / T * w) :=
    debyeKernel_antitoneOn ha1 (ha1.trans hle_arg) hle_arg
  have hΘsq : ΘD₁ ^ 2 ≤ ΘD₂ ^ 2 := by nlinarith
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact mul_le_mul hker (inv_anti₀ (pow_pos hΘ₁ 2) hΘsq)
    (inv_nonneg.mpr (pow_pos hΘ₂ 2).le) (debyeKernel_pos ha1).le

/-- The Debye-temperature-dependent second term, as a parameter integral over `[0,1]`. -/
private theorem second_eq_integral {ER kB ΘD T : ℝ} (hΘ : 0 < ΘD) (hT : 0 < T) :
    6 * ER / (kB * ΘD) * (T / ΘD) ^ 2 * debyeD (ΘD / T)
      = 6 * ER * T / kB * ∫ w in (0 : ℝ)..1, debyeKernel (ΘD / T * w) / ΘD ^ 2 := by
  rw [debyeD_eq_scaled (div_pos hΘ hT), intervalIntegral.integral_div]
  field_simp

/-- The recoilless fraction strictly increases with the Debye temperature. -/
theorem lambMoessbauer_strictMonoOn_debye {ER kB T : ℝ}
    (hER : 0 < ER) (hkB : 0 < kB) (hT : 0 < T) :
    StrictMonoOn (fun ΘD => lambMoessbauer ER kB ΘD T) (Set.Ioi 0) := by
  intro Θ₁ hΘ₁ Θ₂ hΘ₂ h12
  simp only [Set.mem_Ioi] at hΘ₁ hΘ₂
  have hfirst : 3 * ER / (2 * kB * Θ₂) < 3 * ER / (2 * kB * Θ₁) :=
    div_lt_div_of_pos_left (by positivity) (by positivity)
      (mul_lt_mul_of_pos_left h12 (by positivity))
  have hcΘ : ∀ Θ : ℝ, Continuous (fun w : ℝ => debyeKernel (Θ / T * w) / Θ ^ 2) :=
    fun Θ => (continuous_scaledKernel (Θ / T)).div_const (Θ ^ 2)
  have hsecond : 6 * ER / (kB * Θ₂) * (T / Θ₂) ^ 2 * debyeD (Θ₂ / T)
      ≤ 6 * ER / (kB * Θ₁) * (T / Θ₁) ^ 2 * debyeD (Θ₁ / T) := by
    rw [second_eq_integral hΘ₁ hT, second_eq_integral hΘ₂ hT]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply intervalIntegral.integral_mono_on (by norm_num)
      ((hcΘ Θ₂).intervalIntegrable 0 1) ((hcΘ Θ₁).intervalIntegrable 0 1)
    intro w hw
    exact debye_integrand_anti hΘ₁ h12 hT hw.1
  have htwoW : twoW ER kB Θ₂ T < twoW ER kB Θ₁ T := by unfold twoW; linarith
  change lambMoessbauer ER kB Θ₁ T < lambMoessbauer ER kB Θ₂ T
  rw [lambMoessbauer, lambMoessbauer]
  exact Real.exp_lt_exp.mpr (by linarith)

/-! ### Limiting regimes of the recoilless fraction -/

/-- Zero-point (low-temperature) limit: `f(0⁺) = exp(-3E_R/(2k_BΘ_D)) ∈ (0,1)`. -/
theorem lambMoessbauer_zeroTemp_limit {ER kB ΘD : ℝ}
    (hER : 0 < ER) (hkB : 0 < kB) (hΘ : 0 < ΘD) :
    Tendsto (fun T => lambMoessbauer ER kB ΘD T) (𝓝[>] 0)
      (𝓝 (Real.exp (-(3 * ER / (2 * kB * ΘD))))) := by
  have hsec : Tendsto (fun T => 6 * ER / (kB * ΘD) * (T / ΘD) ^ 2 * debyeD (ΘD / T))
      (𝓝[>] 0) (𝓝 0) := by
    apply squeeze_zero' (g := fun T => 6 * ER * T / (kB * ΘD ^ 2))
    · filter_upwards [self_mem_nhdsWithin] with T hT
      exact mul_nonneg (by positivity) (debyeD_nonneg (le_of_lt (div_pos hΘ hT)))
    · filter_upwards [self_mem_nhdsWithin] with T hT
      have hle : debyeD (ΘD / T) ≤ ΘD / T := debyeD_le (le_of_lt (div_pos hΘ hT))
      calc 6 * ER / (kB * ΘD) * (T / ΘD) ^ 2 * debyeD (ΘD / T)
          ≤ 6 * ER / (kB * ΘD) * (T / ΘD) ^ 2 * (ΘD / T) :=
            mul_le_mul_of_nonneg_left hle (by positivity)
        _ = 6 * ER * T / (kB * ΘD ^ 2) := by
            have hTne := (Set.mem_Ioi.mp hT).ne'; field_simp
    · have hg : Continuous (fun T : ℝ => 6 * ER * T / (kB * ΘD ^ 2)) := by fun_prop
      exact (hg.tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds
  have htwoW : Tendsto (fun T => twoW ER kB ΘD T) (𝓝[>] 0)
      (𝓝 (3 * ER / (2 * kB * ΘD))) := by
    simp only [twoW]
    have h := hsec.const_add (3 * ER / (2 * kB * ΘD))
    rwa [add_zero] at h
  have hcomp : Tendsto (fun T => Real.exp (-(twoW ER kB ΘD T))) (𝓝[>] 0)
      (𝓝 (Real.exp (-(3 * ER / (2 * kB * ΘD))))) :=
    (Real.continuous_exp.tendsto _).comp htwoW.neg
  exact hcomp

/-- High-temperature asymptotics: `2W(T)` is asymptotic to `6E_R T/(k_BΘ_D²)`. -/
theorem lambMoessbauer_highTemp_asymptotics {ER kB ΘD : ℝ}
    (hER : 0 < ER) (hkB : 0 < kB) (hΘ : 0 < ΘD) :
    Tendsto (fun T => twoW ER kB ΘD T / (6 * ER * T / (kB * ΘD ^ 2))) atTop (𝓝 1) := by
  have hΘoverT : Tendsto (fun T : ℝ => ΘD / T) atTop (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have h := tendsto_inv_atTop_zero.const_mul ΘD
      rw [mul_zero] at h
      exact h.congr' (Eventually.of_forall fun T => by simp [div_eq_mul_inv])
    · filter_upwards [eventually_gt_atTop 0] with T hT
      exact div_pos hΘ hT
  have hsecond : Tendsto (fun T : ℝ => debyeD (ΘD / T) / (ΘD / T)) atTop (𝓝 1) :=
    debyeD_div_tendsto_one.comp hΘoverT
  have hfirst : Tendsto (fun T : ℝ => ΘD / 4 * T⁻¹) atTop (𝓝 0) := by
    have h := tendsto_inv_atTop_zero.const_mul (ΘD / 4)
    rwa [mul_zero] at h
  have hsum := hfirst.add hsecond
  rw [zero_add] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with T hT
  unfold twoW
  rw [eq_comm]
  have hTne := hT.ne'
  field_simp
  ring

/-- Because `2W → ∞`, the recoilless fraction vanishes at high temperature. -/
theorem lambMoessbauer_highTemp_tendsto_zero {ER kB ΘD : ℝ}
    (hER : 0 < ER) (hkB : 0 < kB) (hΘ : 0 < ΘD) :
    Tendsto (fun T => lambMoessbauer ER kB ΘD T) atTop (𝓝 0) := by
  have hnorm : Tendsto (fun T : ℝ => 6 * ER * T / (kB * ΘD ^ 2)) atTop atTop := by
    have h := tendsto_id.const_mul_atTop (show (0 : ℝ) < 6 * ER / (kB * ΘD ^ 2) by positivity)
    refine h.congr' (Eventually.of_forall fun T => ?_)
    simp only [id_eq]; ring
  have hmul := (lambMoessbauer_highTemp_asymptotics hER hkB hΘ).pos_mul_atTop one_pos hnorm
  have htwoW : Tendsto (fun T => twoW ER kB ΘD T) atTop atTop := by
    refine hmul.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with T hT
    have hnz : (6 * ER * T / (kB * ΘD ^ 2)) ≠ 0 := by positivity
    exact div_mul_cancel₀ _ hnz
  have hcomp : Tendsto (fun T => Real.exp (-(twoW ER kB ΘD T))) atTop (𝓝 0) :=
    tendsto_exp_neg_atTop_nhds_zero.comp htwoW
  exact hcomp

/-- Free-nucleus limit: as the Debye temperature collapses, the recoilless fraction vanishes. -/
theorem lambMoessbauer_freeNucleus_limit {ER kB T : ℝ}
    (hER : 0 < ER) (hkB : 0 < kB) (hT : 0 < T) :
    Tendsto (fun ΘD => lambMoessbauer ER kB ΘD T) (𝓝[>] 0) (𝓝 0) := by
  have hfirst : Tendsto (fun ΘD : ℝ => 3 * ER / (2 * kB * ΘD)) (𝓝[>] 0) atTop := by
    have h := (tendsto_inv_nhdsGT_zero (𝕜 := ℝ)).const_mul_atTop
      (show (0 : ℝ) < 3 * ER / (2 * kB) by positivity)
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ΘD hΘ
    have hΘne := (Set.mem_Ioi.mp hΘ).ne'
    field_simp
  have htwoW : Tendsto (fun ΘD => twoW ER kB ΘD T) (𝓝[>] 0) atTop := by
    refine tendsto_atTop_mono' (𝓝[>] 0) ?_ hfirst
    filter_upwards [self_mem_nhdsWithin] with ΘD hΘ
    have hΘ0 : 0 < ΘD := Set.mem_Ioi.mp hΘ
    have h2 : 0 ≤ 6 * ER / (kB * ΘD) * (T / ΘD) ^ 2 * debyeD (ΘD / T) :=
      mul_nonneg (by positivity) (debyeD_nonneg (le_of_lt (div_pos hΘ0 hT)))
    unfold twoW; linarith
  have hcomp : Tendsto (fun ΘD => Real.exp (-(twoW ER kB ΘD T))) (𝓝[>] 0) (𝓝 0) :=
    tendsto_exp_neg_atTop_nhds_zero.comp htwoW
  exact hcomp

/-! ## Natural linewidth, Lorentzian shape, and resonance overlap -/

/-- The natural linewidth of the nuclear transition, `Γ = ħ A₂₁`. -/
def naturalLinewidth (ħ A21 : ℝ) : ℝ := ħ * A21

open Chemlib.SpectroscopyAndPhotochemistry.EinsteinCoefficients in
/-- Natural linewidth tied to the upstream Einstein coefficients: whenever the two-level
populations match the Planck spectrum at two distinct temperatures, the spontaneous rate
satisfies `A₂₁ = B₂₁ · (Planck prefactor)`, hence `Γ = ħ B₂₁ · (Planck prefactor)`. -/
theorem naturalLinewidth_eq (m : EinsteinCoefficientSystem) {ħ A21 B12 B21 T1 T2 L1 U1 L2 U2 : ℝ}
    (hT1 : 0 < T1) (hT2 : 0 < T2) (hne : T1 ≠ T2) (hB : 0 < B12)
    (eq1 : Equilibrium m T1 L1 U1 A21 B12 B21 (planckDensity m T1))
    (eq2 : Equilibrium m T2 L2 U2 A21 B12 B21 (planckDensity m T2)) :
    naturalLinewidth ħ A21 = ħ * B21 * planckPrefactor m := by
  obtain ⟨_, hAB⟩ := coefficients_of_two_planck_matches m hT1 hT2 hne hB eq1 eq2
  have hB21 : B21 ≠ 0 := by
    rintro rfl
    rw [div_zero] at hAB
    exact (planckPrefactor_pos m).ne' hAB.symm
  have hA : A21 = planckPrefactor m * B21 := (div_eq_iff hB21).mp hAB
  rw [naturalLinewidth, hA]; ring

/-- Peak-normalised Lorentzian line of full width `Γ` centred at `E₀`. -/
def lorentzian (Γ E₀ E : ℝ) : ℝ := (Γ / 2) ^ 2 / ((E - E₀) ^ 2 + (Γ / 2) ^ 2)

/-- The Lorentzian attains its maximum value `1` at the line centre. -/
theorem lorentzian_peak {Γ : ℝ} (hΓ : 0 < Γ) (E₀ : ℝ) : lorentzian Γ E₀ E₀ = 1 := by
  unfold lorentzian
  rw [sub_self]
  have h : ((0 : ℝ)) ^ 2 + (Γ / 2) ^ 2 = (Γ / 2) ^ 2 := by ring
  rw [h, div_self (by positivity)]

/-- The two half-maximum points sit exactly at `E₀ ± Γ/2`. -/
theorem lorentzian_halfMax_iff {Γ : ℝ} (hΓ : 0 < Γ) (E₀ E : ℝ) :
    lorentzian Γ E₀ E = 1 / 2 ↔ |E - E₀| = Γ / 2 := by
  unfold lorentzian
  have hd : (0 : ℝ) < (E - E₀) ^ 2 + (Γ / 2) ^ 2 := by positivity
  rw [div_eq_iff hd.ne']
  constructor
  · intro h
    have h2 : (E - E₀) ^ 2 = (Γ / 2) ^ 2 := by nlinarith [h]
    exact ((sq_eq_sq_iff_abs_eq_abs _ _).mp h2).trans
      (abs_of_pos (show (0 : ℝ) < Γ / 2 by positivity))
  · intro h
    have h2 : (E - E₀) ^ 2 = (Γ / 2) ^ 2 :=
      (sq_eq_sq_iff_abs_eq_abs _ _).mpr
        (h.trans (abs_of_pos (show (0 : ℝ) < Γ / 2 by positivity)).symm)
    nlinarith [h2]

/-- The separation of the two half-maximum points is the full width `Γ`. -/
theorem lorentzian_fwhm (Γ E₀ : ℝ) : (E₀ + Γ / 2) - (E₀ - Γ / 2) = Γ := by ring

/-- Overlap of two free-nucleus lines shifted by `±E_R`, evaluated at the mutual detuning. -/
def freeNucleusOverlap (Γ ER : ℝ) : ℝ := lorentzian Γ 0 (2 * ER)

/-- Overlap of two recoilless lines, which sit at the same centre. -/
def recoillessOverlap (Γ : ℝ) : ℝ := lorentzian Γ 0 0

/-- Recoilless emission and absorption overlap at the Lorentzian peak. -/
theorem recoilless_overlap_peak {Γ : ℝ} (hΓ : 0 < Γ) : recoillessOverlap Γ = 1 :=
  lorentzian_peak hΓ 0

/-- With a finite recoil shift the free-nucleus overlap is strictly below the recoilless
peak. -/
theorem freeNucleus_overlap_lt_recoilless {Γ ER : ℝ} (hΓ : 0 < Γ) (hER : 0 < ER) :
    freeNucleusOverlap Γ ER < recoillessOverlap Γ := by
  rw [recoilless_overlap_peak hΓ]
  unfold freeNucleusOverlap lorentzian
  rw [div_lt_one (by positivity)]
  nlinarith [mul_pos hER hER, sq_nonneg (Γ / 2)]

/-- As the natural linewidth collapses relative to `2E_R`, the free-nucleus overlap
vanishes, while the recoilless overlap stays pinned at the peak. -/
theorem freeNucleus_overlap_vanishes {ER : ℝ} (hER : 0 < ER) :
    Tendsto (fun Γ => freeNucleusOverlap Γ ER) (𝓝[>] 0) (𝓝 0) := by
  have hcont : Continuous (fun Γ : ℝ => freeNucleusOverlap Γ ER) := by
    unfold freeNucleusOverlap lorentzian
    simp only [sub_zero]
    apply Continuous.div
    · exact (continuous_id.div_const 2).pow 2
    · exact continuous_const.add ((continuous_id.div_const 2).pow 2)
    · intro Γ
      exact (add_pos_of_pos_of_nonneg (pow_pos (show (0 : ℝ) < 2 * ER by positivity) 2)
        (sq_nonneg (Γ / 2))).ne'
  have hval : freeNucleusOverlap 0 ER = 0 := by
    unfold freeNucleusOverlap lorentzian; norm_num
  exact (hcont.tendsto' 0 0 hval).mono_left nhdsWithin_le_nhds

/-! ## Isomer shift from a uniform spherical nuclear charge -/

/-- Radial integrand `r²[V_sphere(r) - V_point(r)]` (dropping the common prefactor) for a
uniformly charged nuclear sphere of radius `R`: `(3/(2R) - r²/(2R³) - 1/r) · r²`, written as a
polynomial after the `r²` factor cancels the Coulomb singularity. -/
def isomerRadialIntegrand (R r : ℝ) : ℝ := 3 * r ^ 2 / (2 * R) - r ^ 4 / (2 * R ^ 3) - r

/-- The radial integral `∫₀ᴿ r²[V_sphere - V_point] dr = -R²/10`. -/
theorem isomerRadialIntegral_eq {R : ℝ} (hR : 0 < R) :
    ∫ r in (0 : ℝ)..R, isomerRadialIntegrand R r = -(R ^ 2) / 10 := by
  have hcont : Continuous (fun r => isomerRadialIntegrand R r) := by
    unfold isomerRadialIntegrand; fun_prop
  have key : ∀ r ∈ Set.uIcc (0 : ℝ) R,
      HasDerivAt (fun x : ℝ => x ^ 3 / (2 * R) - x ^ 5 / (10 * R ^ 3) - x ^ 2 / 2)
        (isomerRadialIntegrand R r) r := by
    intro r _
    have h1 : HasDerivAt (fun x : ℝ => x ^ 3 / (2 * R)) (3 * r ^ 2 / (2 * R)) r := by
      simpa using (hasDerivAt_pow 3 r).div_const (2 * R)
    have h2 : HasDerivAt (fun x : ℝ => x ^ 5 / (10 * R ^ 3)) (5 * r ^ 4 / (10 * R ^ 3)) r := by
      simpa using (hasDerivAt_pow 5 r).div_const (10 * R ^ 3)
    have h3 : HasDerivAt (fun x : ℝ => x ^ 2 / 2) (2 * r / 2) r := by
      simpa using (hasDerivAt_pow 2 r).div_const 2
    convert (h1.sub h2).sub h3 using 1
    unfold isomerRadialIntegrand
    have := hR.ne'
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt key (hcont.intervalIntegrable 0 R)]
  have := hR.ne'
  field_simp
  ring

/-- The electrostatic level shift `(-e)|ψ(0)|² ∫ (V_sphere - V_point) d³r` for a uniform
nuclear sphere, obtained from the radial integral. -/
def isomerLevelShift (Z e ε₀ R ψ2 : ℝ) : ℝ :=
  (-e) * ψ2 * (Z * e / (4 * Real.pi * ε₀)) * (4 * Real.pi) *
    ∫ r in (0 : ℝ)..R, isomerRadialIntegrand R r

/-- Closed form of the single-level electrostatic shift. -/
theorem isomerLevelShift_eq {Z e ε₀ R ψ2 : ℝ} (hR : 0 < R) :
    isomerLevelShift Z e ε₀ R ψ2 = (2 * Real.pi / 5) * (Z * e ^ 2 / (4 * Real.pi * ε₀)) * R ^ 2 *
      ψ2 := by
  unfold isomerLevelShift
  rw [isomerRadialIntegral_eq hR]
  ring

/-- The isomer shift: difference between absorber and source of the nuclear transition shift,
each proportional to `R_e² - R_g²` through the radial integral. -/
def isomerShift (Z e ε₀ Re Rg ψa ψs : ℝ) : ℝ :=
  (-e) * (Z * e / (4 * Real.pi * ε₀)) * (4 * Real.pi) *
    ((ψa - ψs) * ((∫ r in (0 : ℝ)..Re, isomerRadialIntegrand Re r)
                 - ∫ r in (0 : ℝ)..Rg, isomerRadialIntegrand Rg r))

/-- Isomer shift proportional to `(R_e² - R_g²)(|ψ_a(0)|² - |ψ_s(0)|²)`. -/
theorem isomerShift_eq {Z e ε₀ Re Rg ψa ψs : ℝ} (hRe : 0 < Re) (hRg : 0 < Rg) :
    isomerShift Z e ε₀ Re Rg ψa ψs
      = (2 * Real.pi / 5) * (Z * e ^ 2 / (4 * Real.pi * ε₀)) * (Re ^ 2 - Rg ^ 2) * (ψa - ψs) := by
  unfold isomerShift
  rw [isomerRadialIntegral_eq hRe, isomerRadialIntegral_eq hRg]
  ring

/-! ## Axial quadrupole splitting for `I = 3/2` -/

/-- Eigenvalue of the axial (`η = 0`) quadrupole Hamiltonian for nuclear spin `I` and
magnetic sublevel `mᵢ`. -/
def quadrupoleEnergy (e Q Vzz I mI : ℝ) : ℝ :=
  (e * Q * Vzz / (4 * I * (2 * I - 1))) * (3 * mI ^ 2 - I * (I + 1))

/-- For `I = 3/2`, the `m_I = ±3/2` sublevels lie at `+eQV_zz/4`. -/
theorem quadrupoleEnergy_threeHalves_outer (e Q Vzz : ℝ) :
    quadrupoleEnergy e Q Vzz (3 / 2) (3 / 2) = e * Q * Vzz / 4 := by
  unfold quadrupoleEnergy; ring

/-- For `I = 3/2`, the `m_I = ±1/2` sublevels lie at `-eQV_zz/4`. -/
theorem quadrupoleEnergy_threeHalves_inner (e Q Vzz : ℝ) :
    quadrupoleEnergy e Q Vzz (3 / 2) (1 / 2) = -(e * Q * Vzz / 4) := by
  unfold quadrupoleEnergy; ring

/-- Quadrupole splitting as the gap between the two `I = 3/2` doublets. -/
def quadrupoleSplitting (e Q Vzz : ℝ) : ℝ :=
  quadrupoleEnergy e Q Vzz (3 / 2) (3 / 2) - quadrupoleEnergy e Q Vzz (3 / 2) (1 / 2)

/-- The axial quadrupole splitting is `eQV_zz/2`. -/
theorem quadrupoleSplitting_eq (e Q Vzz : ℝ) :
    quadrupoleSplitting e Q Vzz = e * Q * Vzz / 2 := by
  unfold quadrupoleSplitting
  rw [quadrupoleEnergy_threeHalves_outer, quadrupoleEnergy_threeHalves_inner]
  ring

/-- Magnitude of the quadrupole splitting, `½ eQ |V_zz|`, for a nonnegative `eQ`. -/
theorem quadrupoleSplitting_abs {e Q Vzz : ℝ} (h : 0 ≤ e * Q) :
    |quadrupoleSplitting e Q Vzz| = 1 / 2 * (e * Q) * |Vzz| := by
  rw [quadrupoleSplitting_eq, show e * Q * Vzz / 2 = 1 / 2 * (e * Q) * Vzz by ring,
    abs_mul, abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ 1 / 2 by norm_num), abs_of_nonneg h]

/-! ## Model summary -/

/-- A bundle of the headline results under positive physical parameters: the recoil energy
formula, the recoilless fraction in `(0,1)`, its zero-point limit, the Lorentzian FWHM,
and the quadrupole splitting. -/
theorem moessbauer_bridge {Eγ M c ER kB ΘD T e Q Vzz : ℝ}
    (hER : 0 < ER) (hkB : 0 < kB) (hΘ : 0 < ΘD) (hT : 0 < T) :
    recoilEnergy Eγ M c = Eγ ^ 2 / (2 * M * c ^ 2)
    ∧ lambMoessbauer ER kB ΘD T ∈ Set.Ioo 0 1
    ∧ Tendsto (fun t => lambMoessbauer ER kB ΘD t) (𝓝[>] 0)
        (𝓝 (Real.exp (-(3 * ER / (2 * kB * ΘD)))))
    ∧ quadrupoleSplitting e Q Vzz = e * Q * Vzz / 2 :=
  ⟨rfl, lambMoessbauer_mem_Ioo hER hkB hΘ hT, lambMoessbauer_zeroTemp_limit hER hkB hΘ,
    quadrupoleSplitting_eq e Q Vzz⟩

end

end FormalChem.SpectroscopyAndPhotochemistry.MoessbauerEffect
