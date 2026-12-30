module

public import Chemlib.Bridges.LinearTransportInterface
public import Chemlib.Foundations.Premises
public import Chemlib.Foundations.QuantityBridge
public import Chemlib.Electrochemistry.LimitingCurrent
public import Chemlib.EnvironmentalAndGeochemistry.ContaminantTransport
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Convex.SpecificFunctions.Pow
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Cottrell current for a planar potential step

## CottrellResponseModel

An instantaneous, diffusion-limited potential step holds the surface concentration at zero.
The half-line initially contains a uniform concentration of one electroactive species.
Diffusivity is constant. Transport is by diffusion alone, and the measured current is
the positive magnitude of the Faradaic consumption current. The electron number, Faraday
constant, electrode area, bulk concentration, and diffusivity are positive.

## Scope and Catalog Clarifications

The concentration rises from zero at the surface to the bulk value as the normalized
error function. The complementary error function in the third catalog statement describes
the fractional depletion. The initial trace is taken at each strictly positive distance;
the step creates a discontinuity at the space-time corner. The effective Nernst thickness
matches the instantaneous surface flux to the steady planar limiting current density.

Reference: Bard and Faulkner, *Electrochemical Methods*, 2nd ed., Ch. 5.

## Physical Scope
- Quantities use the units and types declared by this module.
- Positivity and regularity hypotheses mark its admissible regime.
- Equations follow the stated coordinates and constitutive conventions.
- Results cover the finite or asymptotic regime in their hypotheses.
- Behavior outside those hypotheses is not inferred by these results.
-/

@[expose] public section

namespace FormalChem.Electrochemistry.CottrellResponse

open Chemlib.Electrochemistry
open Filter Real Set MeasureTheory
open scoped Topology
open Chemlib.EnvironmentalAndGeochemistry.ContaminantTransport
  (erfc erfc_zero erfc_hasDerivAt erfc_tendsto_atTop)

noncomputable section

/-- Positivity of the electrochemical and transport parameters in the Cottrell model. -/
structure CottrellResponseModel (n F A cb D : ℝ) : Prop where
  electrons_pos : 0 < n
  faraday_pos : 0 < F
  area_pos : 0 < A
  bulk_pos : 0 < cb
  diffusivity_pos : 0 < D

/-- Error function, using the upstream normalized Gaussian tail integral. -/
def erf (u : ℝ) : ℝ := 1 - erfc u

/-- Splitting the Gaussian mass at u gives the usual integral definition of erf. -/
theorem erf_eq_integral (u : ℝ) :
    erf u = (2 / √π) * ∫ z in (0 : ℝ)..u, exp (-(z ^ 2)) := by
  have hc : Continuous (fun z : ℝ => -(2 / √π) * exp (-(z ^ 2))) := by fun_prop
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := u)
    (fun z _ => erfc_hasDerivAt z) (hc.intervalIntegrable ..)
  rw [intervalIntegral.integral_const_mul, erfc_zero, neg_mul] at h
  unfold erf
  linarith

/-- Similarity solution for the remaining reactant concentration at positive times. -/
def concentration (cb D x t : ℝ) : ℝ := cb * erf (x / (2 * √(D * t)))

/-- The concentration deficit is proportional to the complementary error function. -/
theorem depletion_eq_erfc (cb D x t : ℝ) :
    cb - concentration cb D x t = cb * erfc (x / (2 * √(D * t))) := by
  unfold concentration erf
  ring

/-- The absorbing surface has zero concentration. -/
theorem concentration_surface (cb D t : ℝ) : concentration cb D 0 t = 0 := by
  simp [concentration, erf, erfc_zero]

private theorem erf_hasDerivAt (u : ℝ) :
    HasDerivAt erf ((2 / √π) * exp (-(u ^ 2))) u := by
  unfold erf
  simpa using (erfc_hasDerivAt u).const_sub 1

/-- The spatial derivative extends to the electrode by the same smooth formula. -/
theorem concentration_hasDerivAt_space (cb D x t : ℝ) :
    HasDerivAt (fun y => concentration cb D y t)
      (cb * ((2 / √π) * exp (-((x / (2 * √(D * t))) ^ 2)) * (1 / (2 * √(D * t))))) x :=
  ((erf_hasDerivAt _).comp x ((hasDerivAt_id x).div_const _)).const_mul cb

/-- The similarity solution satisfies Fick's second law at every positive time. -/
theorem diffusion_equation (cb x : ℝ) {D t : ℝ} (hD : 0 < D) (ht : 0 < t) :
    deriv (concentration cb D x) t = D * deriv (deriv (fun y => concentration cb D y t)) x := by
  let w := 2 * √(D * t)
  let u := fun y : ℝ => y / w
  have hw : w ≠ 0 := by dsimp [w]; positivity
  have hu : HasDerivAt u (1 / w) x := (hasDerivAt_id x).div_const w
  have hsq : HasDerivAt (fun y => -(u y ^ 2)) (-(2 * u x * (1 / w))) x :=
    (hu.pow 2).neg.congr_deriv (by simp)
  have hxx := (((hsq.exp.const_mul (2 / √π)).mul_const (1 / w)).const_mul cb)
  have hd : HasDerivAt (fun s : ℝ => D * s) D t := by
    simpa using (hasDerivAt_id t).const_mul D
  have hw' : HasDerivAt (fun s : ℝ => 2 * √(D * s)) (2 * (D / w)) t :=
    (hd.sqrt (mul_pos hD ht).ne').const_mul 2
  have hu' := (hasDerivAt_const t x).div hw' hw
  have htime := ((erf_hasDerivAt _).comp t hu').const_mul cb
  rw [show deriv (fun y => concentration cb D y t) = _ from
    funext fun y => (concentration_hasDerivAt_space cb D y t).deriv]
  change deriv _ t = D * deriv (fun y => cb * (2 / √π * exp (-(u y ^ 2)) * (1 / w))) x
  rw [show deriv (concentration cb D x) t = _ from htime.deriv, hxx.deriv]
  change cb * (2 / √π * exp (-(u x ^ 2)) * ((0 * w - x * (2 * (D / w))) / w ^ 2)) =
    D * (cb * (2 / √π * (exp (-(u x ^ 2)) * -(2 * u x *
      (1 / w))) * (1 / w)))
  dsimp only [u]
  ring

private theorem erf_tendsto_atTop : Tendsto erf atTop (𝓝 1) := by
  unfold erf
  simpa using erfc_tendsto_atTop.const_sub 1

/-- The concentration approaches its bulk value far from the surface. -/
theorem concentration_bulk (cb : ℝ) {D t : ℝ} (hD : 0 < D) (ht : 0 < t) :
    Tendsto (fun x => concentration cb D x t) atTop (𝓝 cb) := by
  have hw : 0 < (2 * √(D * t))⁻¹ := by positivity
  simpa [concentration, div_eq_mul_inv, Function.comp_def] using
    (erf_tendsto_atTop.comp (tendsto_id.atTop_mul_const hw)).const_mul cb

/-- The initial concentration away from the surface is the bulk value. -/
theorem concentration_initial (cb : ℝ) {D x : ℝ} (hD : 0 < D) (hx : 0 < x) :
    Tendsto (concentration cb D x) (𝓝[>] 0) (𝓝 cb) := by
  have h : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hw : Tendsto (fun t : ℝ => 2 * √(D * t)) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa using ((h.const_mul D).sqrt.const_mul 2)
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact mul_pos zero_lt_two (Real.sqrt_pos.mpr (mul_pos hD ht))
  unfold concentration
  simpa [div_eq_mul_inv, Function.comp_def] using
    (erf_tendsto_atTop.comp ((tendsto_inv_nhdsGT_zero.comp hw).const_mul_atTop hx)).const_mul cb

/-- Surface consumption flux, positive in the direction toward the electrode. -/
def surfaceFlux (cb D t : ℝ) : ℝ := D * deriv (fun y => concentration cb D y t) 0

/-- Total Faradaic current obtained from the surface consumption flux. -/
def current (n F A cb D t : ℝ) : ℝ := n * F * A * surfaceFlux cb D t

/-- Coefficient of the inverse square root of time. -/
def cottrellCoefficient (n F A cb D : ℝ) : ℝ := n * F * A * cb * (√D / √π)

variable {n F A cb D t : ℝ}

private theorem surfaceFlux_split (cb : ℝ) (hD : 0 < D) (t : ℝ) :
    surfaceFlux cb D t = cb * (√D / √π) / √t := by
  rw [surfaceFlux, (concentration_hasDerivAt_space cb D 0 t).deriv, Real.sqrt_mul hD.le]
  simp only [zero_div, zero_pow (by decide : 2 ≠ 0), neg_zero, exp_zero, mul_one]
  rw [← Real.sq_sqrt hD.le] at ⊢
  rw [Real.sqrt_sq (Real.sqrt_nonneg _)]
  simp only [div_eq_mul_inv, mul_inv_rev]
  have hs := (Real.sqrt_pos.mpr hD).ne'
  field_simp [hs]

/-- The surface flux follows the inverse square root law. -/
theorem surfaceFlux_eq (cb : ℝ) (hD : 0 < D) (ht : 0 < t) :
    surfaceFlux cb D t = cb * √(D / (π * t)) := by
  rw [surfaceFlux_split cb hD, Real.sqrt_div hD.le, Real.sqrt_mul' π ht.le]
  ring

/-- The surface flux gives the Cottrell current. -/
theorem cottrell_current (n F A cb : ℝ) (hD : 0 < D) (ht : 0 < t) :
    current n F A cb D t = n * F * A * cb * √(D / (π * t)) := by
  rw [current, surfaceFlux_eq cb hD ht]
  ring

private theorem current_split (n F A cb : ℝ) (hD : 0 < D) (t : ℝ) :
    current n F A cb D t = cottrellCoefficient n F A cb D / √t := by
  rw [current, surfaceFlux_split cb hD]
  unfold cottrellCoefficient
  ring

private theorem coefficient_pos (h : CottrellResponseModel n F A cb D) :
    0 < cottrellCoefficient n F A cb D := by
  rcases h with ⟨hn, hF, hA, hcb, hD⟩
  unfold cottrellCoefficient
  positivity

/-- Multiplication by the square root of time removes the time dependence. -/
theorem current_scaling (n F A cb : ℝ) (hD : 0 < D) (ht : 0 < t) :
    current n F A cb D t * √t = cottrellCoefficient n F A cb D := by
  rw [current_split n F A cb hD, div_mul_cancel₀ _ (Real.sqrt_pos.mpr ht).ne']

/-- The current strictly decreases for positive time. -/
theorem current_strictAntiOn (h : CottrellResponseModel n F A cb D) :
    StrictAntiOn (current n F A cb D) (Ioi 0) := by
  intro a ha b _ hab
  rw [current_split n F A cb h.diffusivity_pos, current_split n F A cb h.diffusivity_pos]
  exact div_lt_div_of_pos_left (coefficient_pos h) (Real.sqrt_pos.mpr ha)
    (Real.sqrt_lt_sqrt ha.le hab)

private theorem current_rpow (n F A cb : ℝ) (hD : 0 < D) {s : ℝ} (hs : 0 ≤ s) :
    current n F A cb D s = cottrellCoefficient n F A cb D * s ^ (-(1 / 2) : ℝ) := by
  rw [current_split n F A cb hD, Real.rpow_neg hs, ← Real.sqrt_eq_rpow, div_eq_mul_inv]

private theorem current_hasDerivAt (n F A cb : ℝ) (hD : 0 < D) (ht : 0 < t) :
    HasDerivAt (current n F A cb D)
      (cottrellCoefficient n F A cb D * (-(1 / 2) * t ^ (-(1 / 2) - 1 : ℝ))) t := by
  apply ((Real.hasDerivAt_rpow_const (p := -(1 / 2)) (Or.inl ht.ne')).const_mul
    (cottrellCoefficient n F A cb D)).congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds ht] with s hs using current_rpow n F A cb hD hs.le

/-- The current has positive second derivative for positive time. -/
theorem current_second_deriv_pos (h : CottrellResponseModel n F A cb D) (ht : 0 < t) :
    0 < deriv (deriv (current n F A cb D)) t := by
  have he : deriv (current n F A cb D) =ᶠ[𝓝 t] fun s =>
      cottrellCoefficient n F A cb D * (-(1 / 2) * s ^ (-(1 / 2) - 1 : ℝ)) := by
    filter_upwards [lt_mem_nhds ht] with s hs using
      (current_hasDerivAt n F A cb h.diffusivity_pos hs).deriv
  rw [he.deriv_eq, (((Real.hasDerivAt_rpow_const (p := -(1 / 2) - 1)
    (Or.inl ht.ne')).const_mul (-(1 / 2))).const_mul _).deriv]
  apply mul_pos (coefficient_pos h)
  exact mul_pos_of_neg_of_neg (by norm_num) (mul_neg_of_neg_of_pos (by norm_num)
    (Real.rpow_pos_of_pos ht _))

/-- The current is strictly convex for positive time. -/
theorem current_strictConvexOn (h : CottrellResponseModel n F A cb D) :
    StrictConvexOn ℝ (Ioi 0) (current n F A cb D) :=
  strictConvexOn_of_deriv2_pos' (convex_Ioi _)
    (fun _ ht => (current_hasDerivAt n F A cb h.diffusivity_pos ht).continuousAt.continuousWithinAt)
    (fun _ ht => current_second_deriv_pos h ht)

/-- The current diverges immediately after the potential step. -/
theorem current_tendsto_zero_time (h : CottrellResponseModel n F A cb D) :
    Tendsto (current n F A cb D) (𝓝[>] 0) atTop := by
  have hi := Real.tendsto_sqrt_atTop.comp (tendsto_inv_nhdsGT_zero (𝕜 := ℝ))
  change Tendsto (fun s => current n F A cb D s) _ _
  simpa [current_split n F A cb h.diffusivity_pos, div_eq_mul_inv, Function.comp_def,
    Real.sqrt_inv] using hi.const_mul_atTop (coefficient_pos h)

/-- The current vanishes in the long-time limit. -/
theorem current_tendsto_infty (n F A cb : ℝ) (hD : 0 < D) :
    Tendsto (current n F A cb D) atTop (𝓝 0) := by
  have hi := tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop
  change Tendsto (fun s => current n F A cb D s) _ _
  simpa [current_split n F A cb hD, div_eq_mul_inv, Function.comp_def] using
    hi.const_mul (cottrellCoefficient n F A cb D)

/-- The initial current singularity is integrable, including the lower endpoint. -/
theorem current_intervalIntegrable (n F A cb : ℝ) (hD : 0 < D) (ht : 0 ≤ t) :
    IntervalIntegrable (current n F A cb D) volume 0 t := by
  apply ((intervalIntegral.intervalIntegrable_rpow' (r := -(1 / 2)) (by norm_num)).const_mul
    (cottrellCoefficient n F A cb D)).congr_uIoo
  intro s hs
  rw [uIoo_of_le ht] at hs
  exact (current_rpow n F A cb hD hs.1.le).symm

/-- Charge passed from the instant of the step to time t. -/
def charge (n F A cb D t : ℝ) : ℝ := ∫ s in 0..t, current n F A cb D s

/-- Charge scales with the square root of elapsed time. -/
theorem charge_scaling (n F A cb : ℝ) (hD : 0 < D) (ht : 0 ≤ t) :
    charge n F A cb D t = 2 * cottrellCoefficient n F A cb D * √t := by
  unfold charge
  calc
    _ = ∫ s in (0 : ℝ)..t, cottrellCoefficient n F A cb D * s ^ (-(1 / 2) : ℝ) := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le ht]
      exact fun s hs => current_rpow n F A cb hD hs.1
    _ = _ := by
      rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by norm_num))]
      rw [show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
      simp only [Real.sqrt_zero, sub_zero]
      ring

/-- Integrating the Cottrell current gives the total transferred charge. -/
theorem integrated_charge (n F A cb : ℝ) (hD : 0 < D) (ht : 0 ≤ t) :
    charge n F A cb D t = 2 * n * F * A * cb * √(D * t / π) := by
  rw [charge_scaling n F A cb hD ht, Real.sqrt_div (mul_nonneg hD.le ht), Real.sqrt_mul hD.le]
  unfold cottrellCoefficient
  ring

/-- The accumulated charge increases strictly in time. -/
theorem charge_strictMonoOn (h : CottrellResponseModel n F A cb D) :
    StrictMonoOn (charge n F A cb D) (Ici 0) := by
  intro a ha b hb hab
  rw [charge_scaling n F A cb h.diffusivity_pos ha, charge_scaling n F A cb h.diffusivity_pos hb]
  exact mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt ha hab) (mul_pos zero_lt_two (coefficient_pos h))

/-- The accumulated charge is strictly concave in time. -/
theorem charge_strictConcaveOn (h : CottrellResponseModel n F A cb D) :
    StrictConcaveOn ℝ (Ici 0) (charge n F A cb D) := by
  refine ⟨convex_Ici _, ?_⟩
  intro x hx y hy hxy a b ha hb hab
  have hz := (convex_Ici (𝕜 := ℝ) 0) hx hy ha.le hb.le hab
  rw [charge_scaling n F A cb h.diffusivity_pos hx, charge_scaling n F A cb h.diffusivity_pos hy,
    charge_scaling n F A cb h.diffusivity_pos hz]
  have hs := Real.strictConcaveOn_sqrt.2 hx hy hxy ha hb hab
  have hmul := mul_lt_mul_of_pos_left hs (mul_pos zero_lt_two (coefficient_pos h))
  simpa only [smul_eq_mul, mul_add, mul_left_comm (2 * cottrellCoefficient n F A cb D)] using hmul

/-- Nernst thickness obtained by extrapolating the tangent at the surface to the bulk value. -/
def effectiveThickness (D t : ℝ) : ℝ := √(π * D * t)

/-- Faraday conversion with the upstream outward-signed Nernst-Planck flux. -/
theorem current_eq_faraday_flux (n F A cb D t k : ℝ) :
    current n F A cb D t = A * (-(n * F) * NernstPlanck.flux D k (concentration cb D 0 t)
      (deriv (fun y => concentration cb D y t) 0) 0 0) := by
  unfold NernstPlanck.flux
  unfold current surfaceFlux
  ring

/-- The upstream limiting current is a density; multiplication by area gives total current. -/
theorem current_eq_limitingCurrent (n F A cb : ℝ) (hD : 0 < D) (ht : 0 < t) :
    current n F A cb D t =
      A * LimitingCurrent.limitingCurrent n F D (effectiveThickness D t) cb := by
  rw [current_split n F A cb hD, effectiveThickness,
    Real.sqrt_mul (mul_nonneg pi_pos.le hD.le), Real.sqrt_mul pi_pos.le]
  unfold cottrellCoefficient LimitingCurrent.limitingCurrent LimitingCurrent.massTransfer
  field_simp [(Real.sqrt_pos.mpr hD).ne', (Real.sqrt_pos.mpr pi_pos).ne',
    (Real.sqrt_pos.mpr ht).ne']
  ring_nf
  rw [Real.sq_sqrt hD.le]

/-- At unit time with unit electrochemical factors and D = pi, current is one and charge two. -/
theorem worked_example : CottrellResponseModel 1 1 1 1 π ∧
    current 1 1 1 1 π 1 = 1 ∧ charge 1 1 1 1 π 1 = 2 := by
  refine ⟨⟨zero_lt_one, zero_lt_one, zero_lt_one, zero_lt_one, pi_pos⟩, ?_, ?_⟩
  · simp [cottrell_current 1 1 1 1 pi_pos (t := 1) zero_lt_one, pi_pos.ne']
  · simp [integrated_charge 1 1 1 1 pi_pos (t := 1) zero_le_one, pi_pos.ne']

open Chemlib.Foundations.Premises Chemlib.Foundations.Units
open Chemlib.Foundations.LinearTransportLaw

/-- At any positive time the Cottrell current is electrode area times the
linear diffusion-film current density at complete surface depletion. -/
theorem current_eq_film (film : DiffusionFilm) (bulk : PositiveConcentration)
    (area : Quantity Area) (time : Quantity (base .time)) (ht : 0 < time.value)
    (hδ : film.δ = effectiveThickness film.D time.value) :
    let j : Quantity (base .current - Area) := ⟨J film bulk.c⟩
    (Quantity.cast (by dim_eq) (area * j) : Quantity (base .current)).value =
      current film.n film.F area.value bulk.c film.D time.value := by
  change area.value * J film bulk.c = _
  rw [film_limitingCurrent, hδ, current_eq_limitingCurrent _ _ _ _ film.D_pos ht]

/-- At a time satisfying the Sand product, the Cottrell current density is
2/π times the imposed constant current density. -/
theorem current_at_sand_time {j τ : ℝ} (hD : 0 < D) (hτ : 0 < τ)
    (hs : j * √τ = n * F * cb * √(π * D) / 2) :
    current n F 1 cb D τ = 2 / π * j := by
  apply mul_right_cancel₀ (Real.sqrt_pos.mpr hτ).ne'
  rw [current_scaling _ _ _ _ hD hτ, mul_assoc (2 / π), hs, cottrellCoefficient,
    Real.sqrt_mul pi_pos.le, mul_one]
  have _hπ := Real.sqrt_pos.mpr pi_pos
  field_simp
  rw [Real.sq_sqrt pi_pos.le]

end
end FormalChem.Electrochemistry.CottrellResponse
