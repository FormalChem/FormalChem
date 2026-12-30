module

public import Chemlib.ChemicalEngineering.HagenPoiseuille

/-!
# Pressure gradient in a packed bed

Ergun, S., Fluid flow through packed columns, Chem. Eng. Prog. 48 (1952), 89-94.
The bed is a random packing of stationary uniform spheres at constant porosity,
with single-phase flow and no wall channelling. The superficial speed is based
on the empty column area, so the interstitial speed is u / e. The wetted area
per bed volume is the solid fraction times the sphere area-to-volume ratio.
The hydraulic-diameter resistance coefficients below are empirical: converting
to particle diameter gives the conventional 150 and 1.75.

The capillary bundle has tube radius half the hydraulic diameter and effective
length τ times the bed length. Solving the radial Stokes boundary value problem
with no slip and averaging over the cross section gives the viscous coefficient
32 τ. The tortuosity and shape factor τ = 25/12 and the kinetic head-loss
coefficient f_K = 7/3 are empirical inputs for the packed bed.

## Physical Scope
- Quantities use the units and types declared by this module.
- Positivity and regularity hypotheses mark its admissible regime.
- Equations follow the stated coordinates and constitutive conventions.
- Results cover the finite or asymptotic regime in their hypotheses.
- Behavior outside those hypotheses is not inferred by these results.
-/

@[expose] public section

namespace FormalChem.ChemicalEngineering.ErgunPackedBed

noncomputable section

open Chemlib.ChemicalEngineering
open Filter Set
open scoped Topology

/-- Hydraulic diameter of the packed bed. -/
def hydraulicDiameter (e d : ℝ) : ℝ := 4 * e / ((1 - e) * (6 / d))

/-- Viscous contribution to pressure loss per unit length. -/
def viscous (e d mu u : ℝ) : ℝ :=
  (200 / 3) * mu * (u / e) / hydraulicDiameter e d ^ 2

/-- Inertial contribution to pressure loss per unit length. -/
def inertial (e d rho u : ℝ) : ℝ :=
  (7 / 6) * rho * (u / e) ^ 2 / hydraulicDiameter e d

/-- Total packed-bed pressure gradient. -/
def gradient (e d mu rho u : ℝ) : ℝ := viscous e d mu u + inertial e d rho u

/-- Particle Reynolds number corrected for porosity. -/
def particleRe (e d mu rho u : ℝ) : ℝ := rho * u * d / (mu * (1 - e))

/-- Dimensionless friction factor. -/
def frictionFactor (e d mu rho u : ℝ) : ℝ :=
  gradient e d mu rho u * d * e ^ 3 / (rho * u ^ 2 * (1 - e))

/-- Ergun friction law in Reynolds coordinates. -/
def frictionLaw (r : ℝ) : ℝ := 150 / r + 7 / 4

/-- Hydraulic diameter in terms of porosity and particle size. -/
theorem hydraulicDiameter_eq (e d : ℝ) :
    hydraulicDiameter e d = 2 * e * d / (3 * (1 - e)) := by
  simp [hydraulicDiameter, div_eq_mul_inv, mul_inv_rev]
  ring

/-- Blake–Kozeny form of viscous resistance. -/
theorem blakeKozeny (e d mu u : ℝ) :
    viscous e d mu u = 150 * (1 - e)^2 * mu * u / (e^3 * d^2) := by
  rw [viscous, hydraulicDiameter_eq]
  simp only [div_eq_mul_inv, mul_inv_rev, inv_pow, inv_inv, mul_pow]
  ring

/-- Burke–Plummer form of inertial resistance. -/
theorem burkePlummer (e d rho u : ℝ) :
    inertial e d rho u = (7 / 4) * (1 - e) * rho * u^2 / (e^3 * d) := by
  rw [inertial, hydraulicDiameter_eq]
  simp only [div_eq_mul_inv, mul_inv_rev, inv_pow, inv_inv, mul_pow]
  ring

/-- Ergun equation for the total pressure gradient. -/
theorem ergunEquation (e d mu rho u : ℝ) :
    gradient e d mu rho u = 150 * (1 - e)^2 * mu * u / (e^3 * d^2) +
      (7 / 4) * (1 - e) * rho * u^2 / (e^3 * d) := by
  rw [gradient, blakeKozeny, burkePlummer]

/-- The normalized pressure gradient obeys the friction law. -/
theorem frictionFactor_eq {e d mu rho u : ℝ} (he : e ∈ Ioo 0 1)
    (hd : 0 < d) (hr : 0 < rho) (hu : 0 < u) :
    frictionFactor e d mu rho u = frictionLaw (particleRe e d mu rho u) := by
  rw [frictionFactor, ergunEquation, frictionLaw, particleRe]
  field_simp [he.1.ne', (sub_pos.mpr he.2).ne', hd.ne', hr.ne', hu.ne']

/-- Ratio of inertial to viscous resistance. -/
theorem resistanceRatio {e d mu rho u : ℝ} (he : e ∈ Ioo 0 1)
    (hd : 0 < d) (hm : 0 < mu) (hu : 0 < u) :
    inertial e d rho u / viscous e d mu u = particleRe e d mu rho u / (600 / 7) := by
  rw [burkePlummer, blakeKozeny, particleRe]
  field_simp [he.1.ne', (sub_pos.mpr he.2).ne', hd.ne', hm.ne', hu.ne']
  ring

private lemma viscous_pos {e d mu u : ℝ} (he : e ∈ Ioo 0 1)
    (hd : 0 < d) (hm : 0 < mu) (hu : 0 < u) : 0 < viscous e d mu u := by
  rw [blakeKozeny]
  have := he.1
  have := sub_pos.mpr he.2
  positivity

/-- Reynolds number at equal resistance. -/
theorem crossover {e d mu rho u : ℝ} (he : e ∈ Ioo 0 1)
    (hd : 0 < d) (hm : 0 < mu) (hu : 0 < u) :
    inertial e d rho u = viscous e d mu u ↔ particleRe e d mu rho u = 600 / 7 := by
  have hv := viscous_pos he hd hm hu
  rw [← div_eq_one_iff_eq hv.ne', resistanceRatio he hd hm hu, div_eq_one_iff_eq (by norm_num)]

/-- Dominant resistance on each side of the crossover. -/
theorem dominance {e d mu rho u : ℝ} (he : e ∈ Ioo 0 1)
    (hd : 0 < d) (hm : 0 < mu) (hu : 0 < u) :
    (inertial e d rho u < viscous e d mu u ↔ particleRe e d mu rho u < 600 / 7) ∧
    (viscous e d mu u < inertial e d rho u ↔ 600 / 7 < particleRe e d mu rho u) := by
  have hv := viscous_pos he hd hm hu
  have h := resistanceRatio (rho := rho) he hd hm hu
  constructor
  · simpa [div_lt_one hv, div_lt_one (by norm_num : (0 : ℝ) < 600 / 7)] using
      (show inertial e d rho u / viscous e d mu u < 1 ↔ particleRe e d mu rho u /
        (600 / 7) < 1 by rw [h])
  · simpa [one_lt_div hv, one_lt_div (by norm_num : (0 : ℝ) < 600 / 7)] using
      (show 1 < inertial e d rho u / viscous e d mu u ↔ 1 < particleRe e d mu rho u /
        (600 / 7) by rw [h])

/-- Low-Reynolds limit of the friction law. -/
theorem lowRe_limit : Tendsto (fun r => r * frictionLaw r) (𝓝[>] 0) (𝓝 150) := by
  have h : Tendsto (fun r : ℝ => 150 + r * (7 / 4)) (𝓝[>] 0) (𝓝 (150 + 0 * (7 / 4))) :=
    tendsto_const_nhds.add (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id |>.mul_const _)
  apply (by simpa using h : Tendsto _ _ (𝓝 (150 : ℝ))).congr'
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  unfold frictionLaw
  field_simp

/-- High-Reynolds limit of the friction law. -/
theorem highRe_limit : Tendsto frictionLaw atTop (𝓝 (7 / 4)) := by
  change Tendsto (fun r : ℝ => 150 / r + 7 / 4) atTop (𝓝 (7 / 4))
  simp_rw [div_eq_mul_inv (150 : ℝ)]
  simpa only [mul_zero, zero_add] using
    ((tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul 150 |>.add_const ((7 : ℝ) / 4))

/-- The pressure gradient is positive. -/
theorem gradient_pos {e d mu rho u : ℝ} (he : e ∈ Ioo 0 1)
    (hd : 0 < d) (hm : 0 < mu) (hr : 0 < rho) (hu : 0 < u) :
    0 < gradient e d mu rho u := by
  rw [gradient, burkePlummer]
  have := he.1
  have := sub_pos.mpr he.2
  exact add_pos (viscous_pos he hd hm hu) (by positivity)

/-- Pressure loss grows strictly with velocity. -/
theorem gradient_strictMono_velocity {e d mu rho : ℝ} (he : e ∈ Ioo 0 1)
    (hd : 0 < d) (hm : 0 < mu) (hr : 0 < rho) :
    StrictMonoOn (gradient e d mu rho) (Ici 0) := by
  intro x hx y _ hxy
  change 0 ≤ x at hx
  have := he.1
  have := sub_pos.mpr he.2
  simp only [ergunEquation]
  apply add_lt_add
  · gcongr
  · gcongr

/-- Larger particles reduce pressure loss. -/
theorem gradient_strictAnti_diameter {e mu rho u : ℝ} (he : e ∈ Ioo 0 1)
    (hm : 0 < mu) (hr : 0 < rho) (hu : 0 < u) :
    StrictAntiOn (fun d => gradient e d mu rho u) (Ioi 0) := by
  intro x hx y _ hxy
  change 0 < x at hx
  have := he.1
  have := sub_pos.mpr he.2
  simp only [ergunEquation]
  apply add_lt_add <;> gcongr

/-- Greater porosity reduces pressure loss. -/
theorem gradient_strictAnti_porosity {d mu rho u : ℝ} (hd : 0 < d)
    (hm : 0 < mu) (hr : 0 < rho) (hu : 0 < u) :
    StrictAntiOn (fun e => gradient e d mu rho u) (Ioo 0 1) := by
  intro x hx y hy hxy
  have := hx.1
  have := sub_pos.mpr hx.2
  have := sub_pos.mpr hy.2
  simp only [ergunEquation]
  apply add_lt_add <;> gcongr

/-- Strict convexity of pressure loss in velocity. -/
theorem gradient_strictConvex_velocity {e d mu rho : ℝ} (he : e ∈ Ioo 0 1)
    (hd : 0 < d) (hr : 0 < rho) : StrictConvexOn ℝ (Ici 0) (gradient e d mu rho) := by
  refine ⟨convex_Ici _, ?_⟩
  intro x _ y _ hxy a b ha hb hab
  have := he.1
  have := sub_pos.mpr he.2
  let k := (7 / 4 : ℝ) * (1 - e) * rho / (e^3 * d)
  have hk : 0 < k := by dsimp [k]; positivity
  have hgap := mul_pos (mul_pos (mul_pos hk ha) hb) (sq_pos_of_ne_zero (sub_ne_zero.mpr hxy))
  simp only [smul_eq_mul, ergunEquation]
  apply sub_pos.mp
  convert hgap using 1
  dsimp [k]
  linear_combination (norm := ring) (-((7 / 4 : ℝ) * (1 - e) * rho / (e^3 * d)) *
    (a * x^2 + b * y^2)) * hab

private theorem hydraulicDiameter_pos {e d : ℝ} (he : e ∈ Ioo 0 1) (hd : 0 < d) :
    0 < hydraulicDiameter e d := by
  rw [hydraulicDiameter_eq]
  have := he.1
  have := sub_pos.mpr he.2
  positivity

/-- Kozeny–Carman relation from capillary flow. -/
theorem kozenyCarman_of_hagenPoiseuille {e d mu L τ dp u : ℝ}
    (he : e ∈ Ioo 0 1) (hd : 0 < d) (hmu : 0 < mu) (hL : 0 < L) (hτ : 0 < τ)
    (hv : HagenPoiseuille.meanVelocity dp mu (τ * L) (hydraulicDiameter e d / 2) = u / e) :
    dp / L = 32 * τ * mu * (u / e) / hydraulicDiameter e d ^ 2 := by
  rw [← hv, HagenPoiseuille.meanVelocity_eq_closedForm]
  field_simp [(hydraulicDiameter_pos he hd).ne']
  ring

/-- Viscous pressure loss from the Poiseuille law. -/
theorem viscous_of_hagenPoiseuille {e d mu L dp u : ℝ}
    (he : e ∈ Ioo 0 1) (hd : 0 < d) (hmu : 0 < mu) (hL : 0 < L)
    (hv : HagenPoiseuille.meanVelocity dp mu ((25 / 12) * L) (hydraulicDiameter e d / 2) =
      u / e) :
    dp / L = viscous e d mu u := by
  rw [kozenyCarman_of_hagenPoiseuille he hd hmu hL (by norm_num : (0 : ℝ) < 25 / 12) hv,
    viscous]
  ring

/-- The no-slip profile is determined on the entire radius, so its annular integral
agrees with the Poiseuille flow rate. We allow only continuous radial fluxes. -/
theorem viscous_of_radialStokes {e d mu L dp u : ℝ} {v_ax g : ℝ → ℝ}
    (he : e ∈ Ioo 0 1) (hd : 0 < d) (hmu : 0 < mu) (hL : 0 < L) :
    let R := hydraulicDiameter e d / 2
    let L_eff := (25 / 12) * L
    ContinuousOn v_ax (Icc 0 R) →
    (∀ r ∈ Ioo 0 R, HasDerivAt v_ax (g r) r) →
    ContinuousOn (fun r => r * mu * g r) (Icc 0 R) →
    (∀ r ∈ Ioo 0 R, HasDerivAt (fun s => s * mu * g s) (r * -(dp / L_eff)) r) →
    v_ax R = 0 →
    (2 * Real.pi * ∫ r in (0 : ℝ)..R, r * v_ax r) / (Real.pi * R ^ 2) = u / e →
    dp / L = viscous e d mu u := by
  intro R L_eff hcont hderiv _hflux_cont hflux_ode hslip hmean
  have hR : 0 < R := half_pos (hydraulicDiameter_pos he hd)
  have hprofile := HagenPoiseuille.velocityProfile_eq_of_radialODE hmu
    (show 0 < L_eff by unfold L_eff; positivity) hR hcont hderiv hflux_ode hslip
  have hint : (∫ r in (0 : ℝ)..R, r * v_ax r) =
      ∫ r in (0 : ℝ)..R, r * HagenPoiseuille.velocityProfile dp mu L_eff R r := by
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le hR.le] at hr
    exact congrArg (r * ·) (hprofile r hr)
  rw [hint] at hmean
  exact viscous_of_hagenPoiseuille he hd hmu hL hmean

/-- Ergun law from viscous and kinetic contributions. -/
theorem ergun_of_poiseuille_and_kinetic {e d mu L dp_v dp_i rho u : ℝ}
    (he : e ∈ Ioo 0 1) (hd : 0 < d) (hmu : 0 < mu) (hL : 0 < L)
    (hv : HagenPoiseuille.meanVelocity dp_v mu ((25 / 12) * L)
      (hydraulicDiameter e d / 2) = u / e)
    (hi : dp_i / L = (7 / 3) * ((1 / 2) * rho * (u / e) ^ 2) / hydraulicDiameter e d) :
    (dp_v + dp_i) / L = gradient e d mu rho u := by
  rw [add_div, viscous_of_hagenPoiseuille he hd hmu hL hv, hi, gradient, inertial]
  ring

end

end FormalChem.ChemicalEngineering.ErgunPackedBed
