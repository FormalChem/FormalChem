module

public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Chemlib.Electrochemistry.DebyeHuckelActivity
public import Chemlib.PolymerAndSoftMatter.SmoluchowskiCoagulation

/-!
# Derjaguin-Landau-Verwey-Overbeek colloid stability

Two identical charged spheres of radius `R` at surface separation `h > 0`.
In the Derjaguin approximation the pair potential is the sum of an attractive
dispersion term and a repulsive screened-Coulomb term,

  `V(h) = -A_H R / (12 h) + B exp(-κ h)`,

with Hamaker constant `A_H > 0`, prefactor `B > 0` and the Debye screening
parameter `κ > 0`. Writing `a = A_H R / 12 > 0` the reduced potential is
`potential a B κ h = -a / h + B exp(-κ h)`. The screening parameter is the
inverse Debye length of the double layer, reused from
`Chemlib.Electrochemistry.DebyeHuckelActivity.inverseDebyeLength`. The
barrier height relative to the thermal energy sets the sticking probability
that enters the constant-kernel Smoluchowski rate of
`Chemlib.PolymerAndSoftMatter.SmoluchowskiCoagulation`.

The dispersion term is pairwise additive and the double layer enters at
constant surface potential; hydration, steric and charge-regulation forces are
excluded. The Schulze-Hardy law is the asymptotic high-potential limit of the
screened-Coulomb coefficient.

Reference: W. B. Russel, D. A. Saville and W. R. Schowalter, Colloidal
Dispersions (1989), Cambridge University Press, Ch. 7.

The van der Waals term is sometimes quoted as "proportional to the Hamaker constant divided
by the square of the separation". That `1/h²` form is the *planar plate-plate* energy per
unit area `-A_H / (12 π h²)` (`vdwPlanar`). For the *two-sphere* Derjaguin geometry
described here and in the primary reference, the van der Waals interaction energy scales as
`1/h`, namely `-A_H R / (12 h)` (`vdwSphere`); see `vdw_sphere_inv_first_power` versus
`vdw_planar_inv_second_power`. The sphere-sphere `1/h` form is the one formalized as the
DLVO `potential` below.

## Physical Scope
- Quantities use the units and types declared by this module.
- Positivity and regularity hypotheses mark its admissible regime.
- Equations follow the stated coordinates and constitutive conventions.
- Results cover the finite or asymptotic regime in their hypotheses.
- Behavior outside those hypotheses is not inferred by these results.
-/

@[expose] public section

namespace FormalChem.PolymerAndSoftMatter.DLVOColloids

noncomputable section

open Set Filter
open scoped Topology

/-- Reduced sphere-sphere DLVO pair potential, `a = A_H R / 12`. -/
def potential (a B κ h : ℝ) : ℝ := -a / h + B * Real.exp (-κ * h)

/-- Planar plate-plate van der Waals energy per unit area: the catalog `1/h²` form. -/
def vdwPlanar (A_H h : ℝ) : ℝ := -A_H / (12 * Real.pi * h ^ 2)

/-- Two-sphere Derjaguin van der Waals energy: the `1/h` form used by `potential`. -/
def vdwSphere (A_H R h : ℝ) : ℝ := -(A_H * R) / (12 * h)

/-- Sign test for `V'`: equals `h² · V'(h)`. -/
def signSlope (a B κ h : ℝ) : ℝ := a - B * κ * (h ^ 2 * Real.exp (-κ * h))

/-! ## Catalog contrast: planar `1/h²` versus sphere-sphere `1/h` -/

/-- The sphere-sphere Derjaguin dispersion energy scales as `1/h`: `h · V_vdW` is
the constant `-A_H R / 12`. -/
theorem vdw_sphere_inv_first_power {A_H R h : ℝ} (hh : h ≠ 0) :
    vdwSphere A_H R h * h = -(A_H * R) / 12 := by
  rw [vdwSphere]; field_simp

/-- The planar plate-plate dispersion energy scales as `1/h²`: `h² · V_vdW` is the
constant `-A_H / (12 π)`. -/
theorem vdw_planar_inv_second_power {A_H h : ℝ} (hh : h ≠ 0) :
    vdwPlanar A_H h * h ^ 2 = -A_H / (12 * Real.pi) := by
  rw [vdwPlanar]; field_simp

/-! ## Auxiliary exponential bound -/

/-- Elementary cubic lower bound on the exponential for nonnegative arguments. -/
private lemma exp_cube_lower {x : ℝ} (hx : 0 ≤ x) : (x / 3) ^ 3 ≤ Real.exp x := by
  have e : Real.exp x = Real.exp (x / 3) ^ 3 := by
    rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
  rw [e]
  exact pow_le_pow_left₀ (by positivity) (by have := Real.add_one_le_exp (x / 3); linarith) 3

/-! ## Derivative of the DLVO potential -/

/-- `V'(h) = a/h² − Bκ e^{−κh}`. -/
theorem potential_hasDerivAt {a B κ h : ℝ} (hh : h ≠ 0) :
    HasDerivAt (potential a B κ) (a / h ^ 2 - B * κ * Real.exp (-κ * h)) h := by
  have h1 : HasDerivAt (fun x : ℝ => -a / x) (a / h ^ 2) h := by
    have e : (fun x : ℝ => -a / x) = fun x : ℝ => -a * x⁻¹ := by funext x; rw [div_eq_mul_inv]
    rw [e]
    have := (hasDerivAt_inv hh).const_mul (-a)
    convert this using 1
    rw [div_eq_mul_inv]; ring
  have h2 : HasDerivAt (fun x : ℝ => B * Real.exp (-κ * x)) (-(B * κ) * Real.exp (-κ * h)) h := by
    have hd : HasDerivAt (fun x : ℝ => Real.exp (-κ * x)) (Real.exp (-κ * h) * (-κ * 1)) h :=
      (((hasDerivAt_id h).const_mul (-κ)).exp)
    convert hd.const_mul B using 1
    ring
  convert h1.add h2 using 1
  · funext x; simp only [potential, Pi.add_apply, neg_mul]
  · ring

/-- Derivative of the sign-test function `g(h) = a − Bκ h² e^{−κh}`. -/
theorem signSlope_hasDerivAt {a B κ h : ℝ} :
    HasDerivAt (signSlope a B κ) (B * κ * h * Real.exp (-κ * h) * (κ * h - 2)) h := by
  have hp : HasDerivAt (fun x : ℝ => x ^ 2) (2 * h) h := by
    simpa using hasDerivAt_pow 2 h
  have he : HasDerivAt (fun x : ℝ => Real.exp (-κ * x)) (Real.exp (-κ * h) * (-κ * 1)) h :=
    (((hasDerivAt_id h).const_mul (-κ)).exp)
  have hw := (hp.mul he).const_mul (B * κ)
  have hthis := hw.const_sub a
  convert hthis using 1
  · funext x; simp only [signSlope, Pi.mul_apply, neg_mul]
  · ring

/-- Value of `V'` as a derivative. -/
theorem potential_deriv {a B κ h : ℝ} (hh : h ≠ 0) :
    deriv (potential a B κ) h = a / h ^ 2 - B * κ * Real.exp (-κ * h) :=
  (potential_hasDerivAt hh).deriv

/-- `V'(h) = g(h)/h²`, so the sign of `V'` on `(0,∞)` is the sign of `signSlope`. -/
theorem potential_deriv_eq_signSlope {a B κ h : ℝ} (hh : h ≠ 0) :
    deriv (potential a B κ) h = signSlope a B κ h / h ^ 2 := by
  rw [potential_deriv hh, signSlope]; field_simp

/-- Continuity of the function controlling the slope sign. -/
theorem signSlope_continuous {a B κ : ℝ} : Continuous (signSlope a B κ) := by
  unfold signSlope; fun_prop

/-- The interaction potential is continuous at positive separation. -/
theorem potential_continuousOn {a B κ : ℝ} {s : Set ℝ} (hs : s ⊆ {x | x ≠ 0}) :
    ContinuousOn (potential a B κ) s :=
  fun _ hx => ((potential_hasDerivAt (hs hx)).continuousAt).continuousWithinAt

/-! ## Worst-case repulsion bound, barrierless regime and critical tangency -/

/-- The repulsion is bounded below by its value at the tangency point `h = 1/κ`:
`V(h) ≤ (B − a e κ) e^{−κh}` for all `h > 0`, with equality at `h = 1/κ`. This is
the sharp inequality `exp(κh) ≥ e κ h`. -/
theorem potential_le_bound {a B κ : ℝ} (ha : 0 ≤ a) (hκ : 0 < κ) {h : ℝ} (hh : 0 < h) :
    potential a B κ h ≤ (B - a * Real.exp 1 * κ) * Real.exp (-κ * h) := by
  have hexp : Real.exp 1 * (κ * h) ≤ Real.exp (κ * h) := by
    have hle := Real.add_one_le_exp (κ * h - 1)
    calc Real.exp 1 * (κ * h) ≤ Real.exp 1 * Real.exp (κ * h - 1) := by
            apply mul_le_mul_of_nonneg_left _ (Real.exp_pos 1).le; linarith
      _ = Real.exp (κ * h) := by rw [← Real.exp_add]; ring_nf
  have he1 : Real.exp (κ * h) * Real.exp (-κ * h) = 1 := by
    rw [← Real.exp_add, show κ * h + -κ * h = 0 from by ring, Real.exp_zero]
  have hle1 : Real.exp 1 * κ * h * Real.exp (-κ * h) ≤ 1 := by
    nlinarith [mul_le_mul_of_nonneg_right hexp (Real.exp_pos (-κ * h)).le, he1]
  have key : a * Real.exp 1 * κ * Real.exp (-κ * h) ≤ a / h := by
    have hah : 0 ≤ a / h := by positivity
    calc a * Real.exp 1 * κ * Real.exp (-κ * h)
          = (a / h) * (Real.exp 1 * κ * h * Real.exp (-κ * h)) := by field_simp
      _ ≤ (a / h) * 1 := mul_le_mul_of_nonneg_left hle1 hah
      _ = a / h := by ring
  have hpot : potential a B κ h = B * Real.exp (-κ * h) - a / h := by rw [potential]; ring
  have hrhs : (B - a * Real.exp 1 * κ) * Real.exp (-κ * h)
      = B * Real.exp (-κ * h) - a * Real.exp 1 * κ * Real.exp (-κ * h) := by ring
  rw [hpot, hrhs]; linarith [key]

/-- Below the critical tangency the potential is negative everywhere: barrierless
(fast) coagulation. -/
theorem potential_neg_of_lt_critical {a B κ : ℝ} (ha : 0 < a) (hκ : 0 < κ)
    (hlt : B < Real.exp 1 * a * κ) {h : ℝ} (hh : 0 < h) : potential a B κ h < 0 := by
  have hb := potential_le_bound (B := B) ha.le hκ hh
  have hneg : B - a * Real.exp 1 * κ < 0 := by nlinarith [hlt]
  have : (B - a * Real.exp 1 * κ) * Real.exp (-κ * h) < 0 :=
    mul_neg_of_neg_of_pos hneg (Real.exp_pos _)
  linarith

/-- At `B = e a κ` the potential and its derivative vanish at `h_c = 1/κ`: the two
curves are tangent there, so `V ≤ 0` with a single contact point. -/
theorem critical_tangency {a B κ : ℝ} (hκ : 0 < κ) (hB : B = Real.exp 1 * a * κ) :
    potential a B κ (1 / κ) = 0 ∧ deriv (potential a B κ) (1 / κ) = 0 := by
  have hκ0 : κ ≠ 0 := hκ.ne'
  have hne : (1 / κ) ≠ 0 := by positivity
  have harg : -κ * (1 / κ) = -1 := by field_simp
  have hee : Real.exp 1 * Real.exp (-1) = 1 := by rw [← Real.exp_add]; norm_num
  refine ⟨?_, ?_⟩
  · rw [potential, harg, hB]
    have e : -a / (1 / κ) + Real.exp 1 * a * κ * Real.exp (-1)
        = a * κ * (Real.exp 1 * Real.exp (-1) - 1) := by field_simp; ring
    rw [e, hee]; ring
  · rw [potential_deriv hne, harg, hB]
    have hid : a / (1 / κ) ^ 2 - Real.exp 1 * a * κ * κ * Real.exp (-1)
        = a * κ ^ 2 * (1 - Real.exp 1 * Real.exp (-1)) := by field_simp
    rw [hid, hee]; ring

/-! ## Limiting behaviour -/

/-- Polynomial-times-decaying-exponential vanishes at infinity. -/
private lemma tendsto_pow_mul_exp (n : ℕ) {κ : ℝ} (hκ : 0 < κ) :
    Tendsto (fun h : ℝ => h ^ n * Real.exp (-κ * h)) atTop (𝓝 0) := by
  have hcomp := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n).comp
    (Tendsto.const_mul_atTop hκ tendsto_id)
  have h2 := hcomp.const_mul ((κ⁻¹) ^ n)
  simp only [mul_zero] at h2
  refine h2.congr (fun h => ?_)
  have hk : κ⁻¹ ^ n * (κ * h) ^ n = h ^ n := by
    rw [mul_pow, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hκ.ne', one_pow, one_mul]
  simp only [Function.comp_apply, id_eq, neg_mul]
  rw [← mul_assoc, hk]

/-- `V(h) → −∞` as `h → 0⁺`: the dispersion attraction dominates at contact. -/
theorem potential_tendsto_atBot {a B κ : ℝ} (ha : 0 < a) :
    Tendsto (potential a B κ) (𝓝[>] 0) atBot := by
  have hvdw : Tendsto (fun h : ℝ => -a / h) (𝓝[>] 0) atBot := by
    have h := Tendsto.const_mul_atTop_of_neg (show -a < 0 by linarith) tendsto_inv_nhdsGT_zero
    simpa only [div_eq_mul_inv] using h
  have hrep : Tendsto (fun h : ℝ => B * Real.exp (-κ * h)) (𝓝[>] 0) (𝓝 B) := by
    have hc : Continuous (fun h : ℝ => B * Real.exp (-κ * h)) := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  exact hvdw.atBot_add hrep

/-- `V(h) → 0` as `h → ∞`. -/
theorem potential_tendsto_zero_atTop {a B κ : ℝ} (hκ : 0 < κ) :
    Tendsto (potential a B κ) atTop (𝓝 0) := by
  have hvdw : Tendsto (fun h : ℝ => -a / h) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using tendsto_inv_atTop_zero.const_mul (-a)
  have hrep : Tendsto (fun h : ℝ => B * Real.exp (-κ * h)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_mul_exp 0 hκ).const_mul B
  have hsum : Tendsto (fun h : ℝ => -a / h + B * Real.exp (-κ * h)) atTop (𝓝 0) := by
    simpa only [add_zero] using hvdw.add hrep
  exact hsum

/-- `V(h) < 0` for all sufficiently large `h`: the limit `0` is approached from
below (a `0⁻` tail), consistent with the long-range attraction. -/
theorem potential_eventually_neg_atTop {a B κ : ℝ} (ha : 0 < a) (hκ : 0 < κ) :
    ∀ᶠ h in atTop, potential a B κ h < 0 := by
  have hdecay : Tendsto (fun h : ℝ => B * (h * Real.exp (-κ * h))) atTop (𝓝 0) := by
    simpa [pow_one] using (tendsto_pow_mul_exp 1 hκ).const_mul B
  have hlt : ∀ᶠ h in atTop, B * (h * Real.exp (-κ * h)) < a :=
    hdecay.eventually_lt tendsto_const_nhds ha
  filter_upwards [hlt, eventually_gt_atTop 0] with h hh1 hh2
  have hBexp : B * Real.exp (-κ * h) < a / h := by
    rw [lt_div_iff₀ hh2]
    calc B * Real.exp (-κ * h) * h = B * (h * Real.exp (-κ * h)) := by ring
      _ < a := hh1
  have hpot : potential a B κ h = B * Real.exp (-κ * h) - a / h := by rw [potential]; ring
  rw [hpot]; linarith [hBexp]

/-! ## Primary maximum and secondary minimum -/

/-- Derivative of the slope sign function. -/
theorem signSlope_deriv {a B κ h : ℝ} :
    deriv (signSlope a B κ) h = B * κ * h * Real.exp (-κ * h) * (κ * h - 2) :=
  signSlope_hasDerivAt.deriv

private lemma signSlope_zero {a B κ : ℝ} : signSlope a B κ 0 = a := by
  simp [signSlope]

private lemma signSlope_strictAntiOn {a B κ : ℝ} (hB : 0 < B) (hκ : 0 < κ) :
    StrictAntiOn (signSlope a B κ) (Icc 0 (2 / κ)) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _) signSlope_continuous.continuousOn
  intro x hx
  rw [interior_Icc] at hx
  obtain ⟨hx0, hx2⟩ := hx
  rw [signSlope_deriv]
  have hκx : κ * x < 2 := by rw [lt_div_iff₀ hκ] at hx2; linarith
  exact mul_neg_of_pos_of_neg (by positivity) (by linarith)

private lemma signSlope_strictMonoOn {a B κ : ℝ} (hB : 0 < B) (hκ : 0 < κ) :
    StrictMonoOn (signSlope a B κ) (Ici (2 / κ)) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici _) signSlope_continuous.continuousOn
  intro x hx
  rw [interior_Ici, mem_Ioi] at hx
  have hx0 : 0 < x := lt_trans (by positivity) hx
  rw [signSlope_deriv]
  have hκx : 2 < κ * x := by rw [div_lt_iff₀ hκ] at hx; linarith
  exact mul_pos (by positivity) (by linarith)

private lemma signSlope_two_div_neg {a B κ : ℝ} (hκ : 0 < κ)
    (hthr : Real.exp 1 ^ 2 * a * κ / 4 < B) : signSlope a B κ (2 / κ) < 0 := by
  have harg : -κ * (2 / κ) = -2 := by field_simp
  have he21 : Real.exp 1 ^ 2 * Real.exp (-2) = 1 := by
    rw [← Real.exp_natCast_mul, ← Real.exp_add]; norm_num
  have hval : signSlope a B κ (2 / κ) = a - 4 * B * Real.exp (-2) / κ := by
    rw [signSlope, harg]; field_simp; ring
  have h1 : Real.exp 1 ^ 2 * a * κ < 4 * B := by linarith
  have hX : Real.exp 1 ^ 2 * a * κ * Real.exp (-2)
      = a * κ * (Real.exp 1 ^ 2 * Real.exp (-2)) := by ring
  have key : a * κ < 4 * B * Real.exp (-2) := by
    have := mul_lt_mul_of_pos_right h1 (Real.exp_pos (-2))
    rw [hX, he21, mul_one] at this; linarith
  rw [hval, sub_lt_zero, lt_div_iff₀ hκ]
  linarith [key]

/-- Value of the potential at any interior stationary point. -/
private lemma stationary_value {a B κ h : ℝ} (hκ : 0 < κ) (hh : 0 < h)
    (hs : signSlope a B κ h = 0) :
    potential a B κ h = a * (1 - κ * h) / (κ * h ^ 2) := by
  have hBexp : B * Real.exp (-κ * h) = a / (κ * h ^ 2) := by
    rw [signSlope] at hs
    rw [eq_div_iff (by positivity : (κ * h ^ 2) ≠ 0)]
    linear_combination -hs
  rw [potential, hBexp]; field_simp; ring

/-- Above `B = e²aκ/4` the DLVO potential has a strict primary maximum
`0 < h_max < 2/κ` (the barrier) and a strict secondary minimum `h_min > 2/κ`
with `V(h_min) < 0`; the barrier is positive exactly above the critical
tangency `B = eaκ`. -/
theorem exists_primary_barrier_secondary_min {a B κ : ℝ}
    (ha : 0 < a) (hB : 0 < B) (hκ : 0 < κ)
    (hthr : Real.exp 1 ^ 2 * a * κ / 4 < B) :
    ∃ hmax hmin : ℝ, 0 < hmax ∧ hmax < 2 / κ ∧ 2 / κ < hmin ∧
      deriv (potential a B κ) hmax = 0 ∧ deriv (potential a B κ) hmin = 0 ∧
      StrictMonoOn (potential a B κ) (Ioc 0 hmax) ∧
      StrictAntiOn (potential a B κ) (Icc hmax hmin) ∧
      StrictMonoOn (potential a B κ) (Ici hmin) ∧
      IsLocalMax (potential a B κ) hmax ∧ IsLocalMin (potential a B κ) hmin ∧
      potential a B κ hmin < 0 ∧
      (0 < potential a B κ hmax ↔ Real.exp 1 * a * κ < B) := by
  have h2κ : (0 : ℝ) < 2 / κ := by positivity
  have hc2 : signSlope a B κ (2 / κ) < 0 := signSlope_two_div_neg hκ hthr
  obtain ⟨hmax, hmax_mem, hmax_zero⟩ :=
    intermediate_value_Ioo' h2κ.le signSlope_continuous.continuousOn
      (show (0 : ℝ) ∈ Ioo (signSlope a B κ (2 / κ)) (signSlope a B κ 0) by
        rw [signSlope_zero]; exact ⟨hc2, ha⟩)
  obtain ⟨hmax0, hmax2⟩ := hmax_mem
  have hdecay : Tendsto (fun h => B * κ * (h ^ 2 * Real.exp (-κ * h))) atTop (𝓝 0) := by
    simpa using (tendsto_pow_mul_exp 2 hκ).const_mul (B * κ)
  obtain ⟨Hbig, hHb, hHb2⟩ := ((hdecay.eventually_lt tendsto_const_nhds ha).and
    (eventually_gt_atTop (2 / κ))).exists
  have hHpos : 0 < signSlope a B κ Hbig := by rw [signSlope]; linarith [hHb]
  obtain ⟨hmin, hmin_mem, hmin_zero⟩ :=
    intermediate_value_Ioo hHb2.le signSlope_continuous.continuousOn
      (show (0 : ℝ) ∈ Ioo (signSlope a B κ (2 / κ)) (signSlope a B κ Hbig) from ⟨hc2, hHpos⟩)
  obtain ⟨hmin2, hminHb⟩ := hmin_mem
  have hminpos : 0 < hmin := lt_trans h2κ hmin2
  have hmaxmem : hmax ∈ Icc (0 : ℝ) (2 / κ) := ⟨hmax0.le, hmax2.le⟩
  -- sign of g on the three regions
  have sigL : ∀ x ∈ Ioo 0 hmax, 0 < signSlope a B κ x := fun x hx => by
    have := signSlope_strictAntiOn (a := a) hB hκ ⟨hx.1.le, (lt_trans hx.2 hmax2).le⟩ hmaxmem hx.2
    rw [hmax_zero] at this; linarith
  have sigM : ∀ x ∈ Ioo hmax hmin, signSlope a B κ x < 0 := fun x hx => by
    rcases le_total x (2 / κ) with hle | hge
    · rcases eq_or_lt_of_le hle with heq | hlt
      · rw [heq]; exact hc2
      · have := signSlope_strictAntiOn (a :=
          a) hB hκ hmaxmem ⟨(lt_trans hmax0 hx.1).le, hlt.le⟩ hx.1
        rw [hmax_zero] at this; linarith
    · have := signSlope_strictMonoOn (a := a) hB hκ hge hmin2.le hx.2
      rw [hmin_zero] at this; linarith
  have sigR : ∀ x ∈ Ioi hmin, 0 < signSlope a B κ x := fun x hx => by
    have := signSlope_strictMonoOn (a := a) hB hκ hmin2.le (lt_trans hmin2 hx).le hx
    rw [hmin_zero] at this; linarith
  have hderiv_max : deriv (potential a B κ) hmax = 0 := by
    rw [potential_deriv_eq_signSlope hmax0.ne', hmax_zero, zero_div]
  have hderiv_min : deriv (potential a B κ) hmin = 0 := by
    rw [potential_deriv_eq_signSlope hminpos.ne', hmin_zero, zero_div]
  have hden : 0 < κ * hmax ^ 2 := mul_pos hκ (pow_pos hmax0 2)
  have h1κmem : (1 / κ) ∈ Icc (0 : ℝ) (2 / κ) := by
    refine ⟨by positivity, ?_⟩
    rw [show (2 : ℝ) / κ = 1 / κ + 1 / κ from by ring]
    linarith [show (0 : ℝ) ≤ 1 / κ from by positivity]
  have hsig1 : signSlope a B κ (1 / κ) = a - B * Real.exp (-1) / κ := by
    rw [signSlope, show -κ * (1 / κ) = -1 from by field_simp]; field_simp
  have hsig1_iff : signSlope a B κ (1 / κ) < 0 ↔ Real.exp 1 * a * κ < B := by
    rw [hsig1, sub_lt_zero, lt_div_iff₀ hκ,
      show B * Real.exp (-1) = B / Real.exp 1 from by rw [Real.exp_neg]; ring,
      lt_div_iff₀ (Real.exp_pos 1), show a * κ * Real.exp 1 = Real.exp 1 * a * κ from by ring]
  have hiff2 : signSlope a B κ (1 / κ) < 0 ↔ κ * hmax < 1 := by
    rw [← hmax_zero, (signSlope_strictAntiOn (a := a) hB hκ).lt_iff_gt h1κmem hmaxmem,
      lt_div_iff₀ hκ, mul_comm]
  refine ⟨hmax, hmin, hmax0, hmax2, hmin2, hderiv_max, hderiv_min, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply strictMonoOn_of_deriv_pos (convex_Ioc _ _)
      (potential_continuousOn fun x hx => hx.1.ne')
    intro x hx
    rw [interior_Ioc] at hx
    rw [potential_deriv_eq_signSlope hx.1.ne']
    exact div_pos (sigL x hx) (pow_pos hx.1 2)
  · apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
      (potential_continuousOn fun x hx => (lt_of_lt_of_le hmax0 hx.1).ne')
    intro x hx
    rw [interior_Icc] at hx
    have hx0 : 0 < x := lt_trans hmax0 hx.1
    rw [potential_deriv_eq_signSlope hx0.ne']
    exact div_neg_of_neg_of_pos (sigM x hx) (pow_pos hx0 2)
  · apply strictMonoOn_of_deriv_pos (convex_Ici _)
      (potential_continuousOn fun x hx => (lt_of_lt_of_le hminpos hx).ne')
    intro x hx
    rw [interior_Ici, mem_Ioi] at hx
    have hx0 : 0 < x := lt_trans hminpos hx
    rw [potential_deriv_eq_signSlope hx0.ne']
    exact div_pos (sigR x hx) (pow_pos hx0 2)
  · exact isLocalMax_of_deriv_Ioo hmax0 (lt_trans hmax2 hmin2)
      (potential_hasDerivAt hmax0.ne').continuousAt
      (fun x hx => (potential_hasDerivAt hx.1.ne').differentiableAt.differentiableWithinAt)
      (fun x hx => (potential_hasDerivAt
        (lt_trans hmax0 hx.1).ne').differentiableAt.differentiableWithinAt)
      (fun x hx => le_of_lt (by
        rw [potential_deriv_eq_signSlope hx.1.ne']; exact div_pos (sigL x hx) (pow_pos hx.1 2)))
      (fun x hx => le_of_lt (by
        rw [potential_deriv_eq_signSlope (lt_trans hmax0 hx.1).ne']
        exact div_neg_of_neg_of_pos (sigM x hx) (pow_pos (lt_trans hmax0 hx.1) 2)))
  · exact isLocalMin_of_deriv_Ioo (lt_trans hmax2 hmin2) (lt_add_one hmin)
      (potential_hasDerivAt hminpos.ne').continuousAt
      (fun x hx => (potential_hasDerivAt
        (lt_trans hmax0 hx.1).ne').differentiableAt.differentiableWithinAt)
      (fun x hx => (potential_hasDerivAt
        (lt_trans hminpos hx.1).ne').differentiableAt.differentiableWithinAt)
      (fun x hx => le_of_lt (by
        rw [potential_deriv_eq_signSlope (lt_trans hmax0 hx.1).ne']
        exact div_neg_of_neg_of_pos (sigM x hx) (pow_pos (lt_trans hmax0 hx.1) 2)))
      (fun x hx => le_of_lt (by
        rw [potential_deriv_eq_signSlope (lt_trans hminpos hx.1).ne']
        exact div_pos (sigR x hx.1) (pow_pos (lt_trans hminpos hx.1) 2)))
  · rw [stationary_value hκ hminpos hmin_zero]
    have h2 : 2 < hmin * κ := by rw [div_lt_iff₀ hκ] at hmin2; exact hmin2
    apply div_neg_of_neg_of_pos
    · nlinarith [mul_pos ha (show (0 : ℝ) < κ * hmin - 1 by nlinarith)]
    · exact mul_pos hκ (pow_pos hminpos 2)
  · rw [stationary_value hκ hmax0 hmax_zero, lt_div_iff₀ hden, zero_mul,
      mul_pos_iff_of_pos_left ha, sub_pos]
    exact hiff2.symm.trans hsig1_iff

/-! ## Schulze-Hardy law -/

/-- The Debye screening parameter of a symmetric `z:z` electrolyte, reusing the
upstream `inverseDebyeLength`, satisfies `κ² = 2 q² z² c / (ε k_B T)`. -/
theorem debyeLength_sq_symmetric {eps thermal qe z cc : ℝ} (hε : 0 < eps) (ht : 0 < thermal)
    (hcc : 0 ≤ cc) :
    Chemlib.Electrochemistry.DebyeHuckelActivity.inverseDebyeLength eps thermal qe
        ![z, -z] ![cc, cc] ^ 2 = 2 * qe ^ 2 * z ^ 2 * cc / (eps * thermal) := by
  have hsum : qe ^ 2 / (eps * thermal) * ∑ i, ![cc, cc] i * ![z, -z] i ^ 2
      = 2 * qe ^ 2 * z ^ 2 * cc / (eps * thermal) := by
    rw [Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  rw [Chemlib.Electrochemistry.DebyeHuckelActivity.inverseDebyeLength,
    Real.sq_sqrt (by rw [hsum]; positivity), hsum]

/-- `tanh → 1` at infinity: the Gouy-Chapman charge factor saturates at high
surface potential. -/
theorem tanh_tendsto_one_atTop : Tendsto Real.tanh atTop (𝓝 1) := by
  have hexp2 : Tendsto (fun x : ℝ => Real.exp (2 * x)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (Tendsto.const_mul_atTop (by norm_num) tendsto_id)
  have hden : Tendsto (fun x : ℝ => Real.exp (2 * x) + 1) atTop atTop :=
    hexp2.atTop_add tendsto_const_nhds
  have hkey : Tendsto (fun x : ℝ => 1 - 2 / (Real.exp (2 * x) + 1)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub (hden.const_div_atTop 2)
  refine hkey.congr (fun x => ?_)
  have hEx : Real.exp (2 * x) = Real.exp x ^ 2 := by rw [two_mul, Real.exp_add, ← pow_two]
  rw [Real.tanh_eq, Real.exp_neg, hEx]
  field_simp [(Real.exp_pos x).ne']
  ring

/-- Gouy-Chapman saturation factor `γ₀ = tanh(z q ψ₀ / 4 k_B T)`. -/
def gamma0 (qe thermal z ψ0 : ℝ) : ℝ := Real.tanh (z * qe * ψ0 / (4 * thermal))

/-- At high surface potential `γ₀ → 1`, independently of the valence `z`. -/
theorem gamma0_tendsto_one {qe thermal z : ℝ} (hq : 0 < qe) (ht : 0 < thermal) (hz : 0 < z) :
    Tendsto (gamma0 qe thermal z) atTop (𝓝 1) := by
  have harg : Tendsto (fun ψ0 : ℝ => z * qe * ψ0 / (4 * thermal)) atTop atTop := by
    refine (Tendsto.const_mul_atTop (show 0 < z * qe / (4 * thermal) by positivity)
      tendsto_id).congr (fun ψ => ?_)
    simp only [id_eq]; ring
  exact tanh_tendsto_one_atTop.comp harg

/-- Critical coagulation concentration from the tangency condition `B = e a κ_c`
with `a = A_H R/12`, `B = C₀ γ₀²/z²` and `κ_c² = 2 q² z² c/(ε k_B T)`. -/
def cccConc (eps thermal qe A_H R C0 γ0 z : ℝ) : ℝ :=
  72 * eps * thermal * C0 ^ 2 * γ0 ^ 4 / (qe ^ 2 * Real.exp 1 ^ 2 * A_H ^ 2 * R ^ 2 * z ^ 6)

/-- The CCC factorizes as a constant times `γ₀⁴ / (A_H² z⁶)`. -/
theorem cccConc_proportional {eps thermal qe A_H R C0 γ0 z : ℝ}
    (hq : qe ≠ 0) (hR : R ≠ 0) (hA : A_H ≠ 0) (hz : z ≠ 0) :
    cccConc eps thermal qe A_H R C0 γ0 z
      = 72 * eps * thermal * C0 ^ 2 / (qe ^ 2 * Real.exp 1 ^ 2 * R ^ 2) *
        (γ0 ^ 4 / (A_H ^ 2 * z ^ 6)) := by
  unfold cccConc
  field_simp [Real.exp_ne_zero]

/-- Inverse-sixth-power scaling of the CCC in the counterion valence. -/
theorem cccConc_inv_sixth_power (eps thermal qe A_H R C0 γ0 z : ℝ) :
    cccConc eps thermal qe A_H R C0 γ0 z = cccConc eps thermal qe A_H R C0 γ0 1 / z ^ 6 := by
  simp only [cccConc, one_pow, mul_one]
  ring

/-- Schulze-Hardy valence ratios `1 : 1/64 : 1/729` for `z = 1, 2, 3` at a common
(high-potential) `γ₀`. -/
theorem cccConc_valence_ratio (eps thermal qe A_H R C0 γ0 : ℝ) :
    cccConc eps thermal qe A_H R C0 γ0 2 = cccConc eps thermal qe A_H R C0 γ0 1 / 64 ∧
      cccConc eps thermal qe A_H R C0 γ0 3 = cccConc eps thermal qe A_H R C0 γ0 1 / 729 := by
  refine ⟨?_, ?_⟩
  · rw [cccConc_inv_sixth_power eps thermal qe A_H R C0 γ0 2]; norm_num
  · rw [cccConc_inv_sixth_power eps thermal qe A_H R C0 γ0 3]; norm_num

/-- At the CCC the Debye parameter (from upstream `inverseDebyeLength`) equals the
tangency value `κ_c = B/(e a)`: this is exactly the condition `V(h_c)=V'(h_c)=0`. -/
theorem cccConc_satisfies_tangency {eps thermal qe A_H R C0 γ0 z : ℝ}
    (hε : 0 < eps) (ht : 0 < thermal) (hq : 0 < qe) (hR : 0 < R) (hA : 0 < A_H)
    (hz : 0 < z) (hC : 0 < C0) (hγ : γ0 ≠ 0) :
    let a := A_H * R / 12
    let B := C0 * γ0 ^ 2 / z ^ 2
    let c := cccConc eps thermal qe A_H R C0 γ0 z
    let κ := Chemlib.Electrochemistry.DebyeHuckelActivity.inverseDebyeLength
      eps thermal qe ![z, -z] ![c, c]
    κ = B / (Real.exp 1 * a) ∧ potential a B κ (1 / κ) = 0 ∧
      deriv (potential a B κ) (1 / κ) = 0 := by
  dsimp only
  have hpos : 0 < C0 * γ0 ^ 2 / z ^ 2 / (Real.exp 1 * (A_H * R / 12)) := by positivity
  have heq : Chemlib.Electrochemistry.DebyeHuckelActivity.inverseDebyeLength eps thermal qe ![z, -z]
        ![cccConc eps thermal qe A_H R C0 γ0 z, cccConc eps thermal qe A_H R C0 γ0 z]
      = C0 * γ0 ^ 2 / z ^ 2 / (Real.exp 1 * (A_H * R / 12)) := by
    apply (sq_eq_sq₀ (Real.sqrt_nonneg _) hpos.le).mp
    refine (debyeLength_sq_symmetric (qe := qe) (z := z) (cc :=
      cccConc eps thermal qe A_H R C0 γ0 z) hε ht (by unfold cccConc; positivity)).trans ?_
    unfold cccConc
    field_simp [Real.exp_ne_zero]
    ring
  rw [heq]
  exact ⟨rfl, critical_tangency hpos (by field_simp [Real.exp_ne_zero])⟩

/-! ## Barrier height and coagulation rate -/

/-- Arrhenius sticking probability set by the dimensionless barrier `V_max/k_BT`. -/
def stickingProbability (Vmax thermal : ℝ) : ℝ := Real.exp (-Vmax / thermal)

/-- The sticking probability lies between zero and one. -/
theorem stickingProbability_mem_Icc {Vmax thermal : ℝ} (hV : 0 ≤ Vmax) (ht : 0 < thermal) :
    stickingProbability Vmax thermal ∈ Icc 0 1 := by
  refine ⟨(Real.exp_pos _).le, ?_⟩
  rw [stickingProbability, Real.exp_le_one_iff, div_le_iff₀ ht, zero_mul]
  linarith

/-- The barrier height controls the coagulation kernel through the upstream
Smoluchowski bound: the effective rate `p·K` never exceeds the barrierless rate
`K`, and it equals `K` (fast coagulation) exactly when the barrier vanishes;
any positive barrier gives a strictly slower rate. -/
theorem coagulation_bridge {Vmax thermal K : ℝ} (hV : 0 ≤ Vmax) (ht : 0 < thermal) (hK : 0 < K) :
    0 ≤ stickingProbability Vmax thermal * K ∧
      stickingProbability Vmax thermal * K ≤ K ∧
      (stickingProbability Vmax thermal * K = K ↔ Vmax = 0) := by
  obtain ⟨h0, h1, h2⟩ :=
    Chemlib.PolymerAndSoftMatter.SmoluchowskiCoagulation.stickingRate_bound hK
      (stickingProbability_mem_Icc hV ht)
  refine ⟨h0, h1, ?_⟩
  rw [h2, stickingProbability, Real.exp_eq_one_iff, div_eq_zero_iff]
  constructor
  · rintro (h | h)
    · linarith
    · exact absurd h ht.ne'
  · intro h; exact Or.inl (by linarith)

end

end FormalChem.PolymerAndSoftMatter.DLVOColloids
