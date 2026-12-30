module

public import Chemlib.ChemicalEngineering.HenryLaw
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Constant-rate and falling-rate drying periods

## DryingKineticsModel

The dry mass and exposed area are fixed and positive. Surface vapour pressure
exceeds the bulk partial pressure. The transfer coefficient is positive and
strictly increasing at positive air velocities. Equilibrium moisture is
nonnegative and lies strictly below critical moisture.

Moisture is measured per unit dry mass. At fixed air state the wet surface
maintains a fixed vapour pressure. Below the critical moisture the flux is
proportional to free moisture. Phase durations integrate the reciprocal flux
from the final to the initial moisture, in the direction of positive elapsed time.

Reference: Treybal, R. E., *Mass-Transfer Operations*, 3rd ed. (1980), McGraw-Hill, Ch. 7.

At the wet-bulb temperature, convective heat supplies the latent heat of
evaporation. For falling-rate drying we verify the first cosine mode of
one-dimensional Fick diffusion in a slab with a symmetry plane and a surface
at equilibrium. Its spatial mean solves the reduced moisture balance when
the initial amplitude and decay rate match. The piecewise flux law remains
a model assumption for general moisture profiles.

## Physical Scope
- Quantities use the units and types declared by this module.
- Positivity and regularity hypotheses mark its admissible regime.
- Equations follow the stated coordinates and constitutive conventions.
- Results cover the finite or asymptotic regime in their hypotheses.
- Behavior outside those hypotheses is not inferred by these results.
-/

@[expose] public section

namespace FormalChem.ChemicalEngineering.DryingKinetics

open Set Filter Real MeasureTheory
open scoped Topology
noncomputable section

/-- Drying parameters with admissible moisture and transfer conditions. -/
structure DryingKineticsModel where
  /-- Mass of dry solid. -/
  mass : ℝ
  /-- Exposed drying area. -/
  area : ℝ
  /-- Equilibrium moisture content. -/
  equilibrium : ℝ
  /-- Critical moisture content. -/
  critical : ℝ
  /-- Vapor pressure at the wet surface. -/
  surface : ℝ
  /-- Vapor pressure in the bulk gas. -/
  bulk : ℝ
  /-- Mass transfer coefficient. -/
  transfer : ℝ → ℝ
  mass_pos : 0 < mass
  area_pos : 0 < area
  equilibrium_nonneg : 0 ≤ equilibrium
  critical_gt : equilibrium < critical
  pressure_gt : bulk < surface
  transfer_pos : ∀ v > 0, 0 < transfer v
  transfer_increasing : StrictMonoOn transfer (Ioi 0)

variable (d : DryingKineticsModel)

/-- Surface flux during constant-rate drying. -/
def constantRate (v : ℝ) : ℝ := d.transfer v * (d.surface - d.bulk)

/-- Constant drying flux is positive. -/
theorem constantRate_pos {v : ℝ} (hv : 0 < v) : 0 < constantRate d v :=
  mul_pos (d.transfer_pos v hv) (sub_pos.mpr d.pressure_gt)

/-- For a locally equilibrated wet surface, its activity determines the driving pressure. -/
theorem constantRate_of_surface_equilibrium {R T pRef gas liq activity : ℝ} (v : ℝ)
    (hR : 0 < R) (hT : 0 < T) (hpRef : 0 < pRef) (hp : 0 < d.surface)
    (ha : 0 < activity) (heq : Chemlib.ChemicalEngineering.HenryLaw.Equilibrium R T pRef
      gas liq d.surface activity) :
    constantRate d v = d.transfer v *
      (Chemlib.ChemicalEngineering.HenryLaw.henryConstant R T pRef gas liq *
        activity - d.bulk) := by
  rw [constantRate, Chemlib.ChemicalEngineering.HenryLaw.pressure_eq_henry_mul_activity
    hR hT hpRef hp ha heq]

/-- Flux on the physical domain X ≥ equilibrium. Capping X at the critical
moisture joins the two branches at their common flux. -/
def rate (v x : ℝ) : ℝ :=
  constantRate d v * (min x d.critical - d.equilibrium) / (d.critical - d.equilibrium)

/-- Drying rate above critical moisture. -/
theorem rate_of_critical_le (v : ℝ) {x : ℝ} (hx : d.critical ≤ x) :
    rate d v x = d.transfer v * (d.surface - d.bulk) := by
  simp [rate, min_eq_right hx, constantRate, (sub_pos.mpr d.critical_gt).ne']

/-- Drying rate below critical moisture. -/
theorem rate_of_le_critical (v : ℝ) {x : ℝ} (hx : x ≤ d.critical) :
    rate d v x = constantRate d v * (x - d.equilibrium) / (d.critical - d.equilibrium) := by
  simp [rate, min_eq_left hx]

/-- Continuity across the transition between drying regimes. -/
theorem rate_continuous (v : ℝ) : Continuous (rate d v) := by
  unfold rate
  fun_prop

/-- Drying rate at the critical moisture content. -/
theorem rate_critical (v : ℝ) : rate d v d.critical = constantRate d v :=
  rate_of_critical_le d v le_rfl

/-- Drying stops at equilibrium moisture. -/
theorem rate_equilibrium (v : ℝ) : rate d v d.equilibrium = 0 := by
  simp [rate_of_le_critical d v d.critical_gt.le]

/-- The moisture balance solved for the time derivative. -/
def BalanceAt (v : ℝ) (X : ℝ → ℝ) (t : ℝ) : Prop :=
  HasDerivAt X (-(d.area / d.mass) * rate d v (X t)) t

/-- Equivalence of moisture balance and surface flux. -/
theorem balance_iff_flux {v t u : ℝ} {X : ℝ → ℝ} (h : HasDerivAt X u t) :
    BalanceAt d v X t ↔ -(d.mass / d.area) * u = rate d v (X t) := by
  rw [BalanceAt, show HasDerivAt X (-(d.area / d.mass) * rate d v (X t)) t ↔
    u = -(d.area / d.mass) * rate d v (X t) from ⟨h.unique, fun e => e ▸ h⟩]
  constructor <;> intro he <;> field_simp [d.mass_pos.ne', d.area_pos.ne'] at * <;> linarith

/-- Moisture loss per unit time in the constant-rate period. -/
def speed (v : ℝ) : ℝ := d.area * constantRate d v / d.mass

/-- Exponential decay coefficient for falling-rate drying. -/
def decay (v : ℝ) : ℝ := speed d v / (d.critical - d.equilibrium)

private theorem speed_pos {v : ℝ} (hv : 0 < v) : 0 < speed d v :=
  div_pos (mul_pos d.area_pos (constantRate_pos d hv)) d.mass_pos

private theorem decay_pos {v : ℝ} (hv : 0 < v) : 0 < decay d v :=
  div_pos (speed_pos d hv) (sub_pos.mpr d.critical_gt)

private theorem constant_slope (v : ℝ) {x : ℝ} (hx : d.critical ≤ x) :
    -(d.area / d.mass) * rate d v x = -speed d v := by
  rw [rate_of_critical_le d v hx]
  unfold speed constantRate
  ring

private theorem falling_slope (v : ℝ) {x : ℝ} (hx : x ≤ d.critical) :
    -(d.area / d.mass) * rate d v x = -decay d v * (x - d.equilibrium) := by
  rw [rate_of_le_critical d v hx]
  unfold decay speed
  ring

/-- The linear profile satisfies the moisture balance. -/
theorem linear_balance (v x₀ t : ℝ) (hx : d.critical ≤ x₀ - speed d v * t) :
    BalanceAt d v (fun s => x₀ - speed d v * s) t := by
  unfold BalanceAt
  rw [constant_slope d v hx]
  simpa using (((hasDerivAt_id t).const_mul (speed d v)).const_sub x₀)

/-- Integrating the balance over a constant-rate interval fixes its trajectory. -/
theorem constant_trajectory {v t : ℝ} {X : ℝ → ℝ}
    (hbal : ∀ s ∈ uIcc 0 t, BalanceAt d v X s)
    (hwet : ∀ s ∈ uIcc 0 t, d.critical ≤ X s) :
    X t = X 0 - speed d v * t := by
  have hder (s) (hs : s ∈ uIcc 0 t) : HasDerivAt X (-speed d v) s := by
    simpa [BalanceAt, constant_slope d v (hwet s hs)] using hbal s hs
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hder (intervalIntegrable_const)
  simp at h
  linarith only [h, mul_comm t (speed d v)]

private theorem expShift (k a t : ℝ) :
    HasDerivAt (fun s => exp (k * (s - a))) (exp (k * (t - a)) * k) t := by
  simpa using (((hasDerivAt_id t).sub_const a).const_mul k).exp

/-- The exponential profile satisfies the moisture balance. -/
theorem exponential_balance (v tc t : ℝ) (ht : tc ≤ t) (hv : 0 < v) :
    BalanceAt d v (fun s => d.equilibrium + (d.critical - d.equilibrium) *
      exp (-decay d v * (s - tc))) t := by
  have he : exp (-decay d v * (t - tc)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (decay_pos d hv).le)
      (sub_nonneg.mpr ht))
  unfold BalanceAt
  rw [falling_slope d v (by nlinarith [d.critical_gt])]
  apply (((expShift (-decay d v) tc t).const_mul (d.critical - d.equilibrium)).const_add
    d.equilibrium).congr_deriv
  ring

/-- Multiplication by the integrating factor leaves zero derivative throughout
the falling-rate interval, so every solution has the same free moisture. -/
theorem falling_trajectory {v tc t : ℝ} {X : ℝ → ℝ} (hi : X tc = d.critical)
    (hbal : ∀ s ∈ uIcc tc t, BalanceAt d v X s)
    (hfall : ∀ s ∈ uIcc tc t, X s ≤ d.critical) :
    X t - d.equilibrium = (d.critical - d.equilibrium) * exp (-decay d v * (t - tc)) := by
  let k := decay d v
  have hder (s) (hs : s ∈ uIcc tc t) : HasDerivAt
      (fun r => (X r - d.equilibrium) * exp (k * (r - tc))) 0 s := by
    have hb := hbal s hs
    rw [BalanceAt, falling_slope d v (hfall s hs)] at hb
    apply ((hb.sub_const d.equilibrium).mul (expShift k tc s)).congr_deriv
    dsimp [k]
    ring
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hder (intervalIntegrable_const)
  simp [hi] at h
  rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv]
  exact (eq_div_iff (Real.exp_pos _).ne').2 (sub_eq_zero.mp h.symm)

/-- Duration of constant-rate drying. -/
def constantTime (v x₀ : ℝ) : ℝ :=
  ∫ x in d.critical..x₀, d.mass / (d.area * rate d v x)

/-- Duration of falling-rate drying. -/
def fallingTime (v xf : ℝ) : ℝ :=
  ∫ x in xf..d.critical, d.mass / (d.area * rate d v x)

/-- Combined drying time across the two regimes. -/
def totalTime (v x₀ xf : ℝ) : ℝ := constantTime d v x₀ + fallingTime d v xf

/-- Explicit constant-rate time formula. -/
theorem constantTime_eq (v : ℝ) {x₀ : ℝ} (h₀ : d.critical ≤ x₀) :
    constantTime d v x₀ = d.mass / (d.area * constantRate d v) * (x₀ - d.critical) := by
  unfold constantTime
  calc
    _ = ∫ _ in d.critical..x₀, d.mass / (d.area * constantRate d v) := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [uIcc_of_le h₀] at hx
      dsimp only
      rw [rate_of_critical_le d v hx.1, constantRate]
    _ = _ := by rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]

/-- Explicit falling-rate time formula. -/
theorem fallingTime_eq (v : ℝ) {xf : ℝ} (hf : xf ∈ Ioc d.equilibrium d.critical) :
    fallingTime d v xf = d.mass * (d.critical - d.equilibrium) / (d.area * constantRate d v) *
      log ((d.critical - d.equilibrium) / (xf - d.equilibrium)) := by
  let c := d.mass * (d.critical - d.equilibrium) / (d.area * constantRate d v)
  unfold fallingTime
  calc
    _ = ∫ x in xf..d.critical, c * (x - d.equilibrium)⁻¹ := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [uIcc_of_le hf.2] at hx
      dsimp only
      rw [rate_of_le_critical d v hx.2]
      simp only [c, div_eq_mul_inv, mul_inv_rev, inv_inv]
      ring
    _ = _ := by
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_sub_right (fun x : ℝ => x⁻¹),
        integral_inv_of_pos (sub_pos.mpr hf.1) (sub_pos.mpr d.critical_gt)]

/-- Time for the linear profile to reach its target. -/
theorem constant_hitting_time {v t : ℝ} {X : ℝ → ℝ} (hv : 0 < v)
    (h₀ : d.critical ≤ X 0) (hbal : ∀ s ∈ uIcc 0 t, BalanceAt d v X s)
    (hwet : ∀ s ∈ uIcc 0 t, d.critical ≤ X s) :
    X t = d.critical ↔ t = constantTime d v (X 0) := by
  rw [constant_trajectory d hbal hwet, constantTime_eq d v h₀]
  unfold speed
  field_simp [d.mass_pos.ne', d.area_pos.ne', (constantRate_pos d hv).ne']
  constructor <;> intro h <;> linarith

/-- Time for the exponential profile to reach its target. -/
theorem falling_hitting_time {v tc t xf : ℝ} {X : ℝ → ℝ} (hv : 0 < v)
    (hf : xf ∈ Ioc d.equilibrium d.critical) (hi : X tc = d.critical)
    (hbal : ∀ s ∈ uIcc tc t, BalanceAt d v X s)
    (hfall : ∀ s ∈ uIcc tc t, X s ≤ d.critical) :
    X t = xf ↔ t - tc = fallingTime d v xf := by
  have h := falling_trajectory d hi hbal hfall
  have hc := sub_pos.mpr d.critical_gt
  have hp := sub_pos.mpr hf.1
  have he : X t = xf ↔ exp (-decay d v * (t - tc)) =
      (xf - d.equilibrium) / (d.critical - d.equilibrium) := by
    rw [eq_div_iff hc.ne']
    constructor <;> intro he <;> linarith only [h, he, mul_comm (d.critical - d.equilibrium)
      (exp (-decay d v * (t - tc)))]
  rw [he, ← Real.log_injOn_pos.eq_iff (mem_Ioi.mpr (Real.exp_pos _)) (mem_Ioi.mpr (div_pos hp hc)),
    Real.log_exp, fallingTime_eq d v hf, Real.log_div hc.ne' hp.ne', Real.log_div hp.ne' hc.ne']
  unfold decay speed
  field_simp [d.mass_pos.ne', d.area_pos.ne', (constantRate_pos d hv).ne', hc.ne']
  constructor <;> intro he <;> linarith

/-- Total time in terms of the drying parameters. -/
theorem totalTime_eq (v : ℝ) {x₀ xf : ℝ} (h₀ : d.critical ≤ x₀)
    (hf : xf ∈ Ioc d.equilibrium d.critical) :
    totalTime d v x₀ xf = d.mass / (d.area * (d.transfer v * (d.surface - d.bulk))) *
      ((x₀ - d.critical) + (d.critical - d.equilibrium) *
        log ((d.critical - d.equilibrium) / (xf - d.equilibrium))) := by
  rw [totalTime, constantTime_eq d v h₀, fallingTime_eq d v hf, constantRate]
  ring

/-- Elapsed time on a trajectory that crosses the critical moisture at tc. -/
theorem totalTime_of_balance {v tc t : ℝ} {X : ℝ → ℝ} (hv : 0 < v)
    (hi : X tc = d.critical) (hf : X t ∈ Ioc d.equilibrium d.critical)
    (hbal₁ : ∀ s ∈ uIcc 0 tc, BalanceAt d v X s)
    (hwet : ∀ s ∈ uIcc 0 tc, d.critical ≤ X s)
    (hbal₂ : ∀ s ∈ uIcc tc t, BalanceAt d v X s)
    (hfall : ∀ s ∈ uIcc tc t, X s ≤ d.critical) :
    t = totalTime d v (X 0) (X t) := by
  have h₁ := (constant_hitting_time d hv (hwet 0 left_mem_uIcc) hbal₁ hwet).mp hi
  have h₂ := (falling_hitting_time d hv hf hi hbal₂ hfall).mp rfl
  unfold totalTime
  linarith

/-- No time elapses between identical critical states. -/
theorem totalTime_critical_self (v : ℝ) : totalTime d v d.critical d.critical = 0 := by
  simp [totalTime, constantTime, fallingTime]

/-- More initial moisture increases the drying time. -/
theorem totalTime_strictMono_initial {v xf : ℝ} (hv : 0 < v)
    (hf : xf ∈ Ioc d.equilibrium d.critical) :
    StrictMonoOn (fun x₀ => totalTime d v x₀ xf) (Ici d.critical) := by
  intro a ha b hb hab
  dsimp only
  rw [totalTime_eq d v ha hf, totalTime_eq d v hb hf]
  have hp := div_pos d.mass_pos (mul_pos d.area_pos (constantRate_pos d hv))
  exact mul_lt_mul_of_pos_left (add_lt_add_left (sub_lt_sub_right hab _) _) hp

/-- Higher final moisture shortens the drying time. -/
theorem totalTime_strictAnti_final {v x₀ : ℝ} (hv : 0 < v) (h₀ : d.critical ≤ x₀) :
    StrictAntiOn (totalTime d v x₀) (Ioc d.equilibrium d.critical) := by
  intro a ha b hb hab
  rw [totalTime_eq d v h₀ hb, totalTime_eq d v h₀ ha]
  have hc := sub_pos.mpr d.critical_gt
  have hratio := (div_lt_div_iff_of_pos_left hc (sub_pos.mpr hb.1) (sub_pos.mpr ha.1)).2
    (sub_lt_sub_right hab d.equilibrium)
  exact mul_lt_mul_of_pos_left (add_lt_add_right (mul_lt_mul_of_pos_left
    (Real.log_lt_log (div_pos hc (sub_pos.mpr hb.1)) hratio) hc) _)
    (div_pos d.mass_pos (mul_pos d.area_pos (constantRate_pos d hv)))

/-- Removing a positive amount of water makes the velocity dependence strict. -/
theorem totalTime_strictAnti_velocity {x₀ xf : ℝ} (h₀ : d.critical ≤ x₀)
    (hf : xf ∈ Ioc d.equilibrium d.critical) (hremove : xf < x₀) :
    StrictAntiOn (fun v => totalTime d v x₀ xf) (Ioi 0) := by
  intro u hu v hv huv
  dsimp only
  rw [totalTime_eq d v h₀ hf, totalTime_eq d u h₀ hf]
  have hc := sub_pos.mpr d.critical_gt
  have hp := sub_pos.mpr hf.1
  have hw : 0 < (x₀ - d.critical) + (d.critical - d.equilibrium) *
      log ((d.critical - d.equilibrium) / (xf - d.equilibrium)) := by
    rcases hf.2.lt_or_eq with hlt | heq
    · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr h₀)
        (mul_pos hc (Real.log_pos ((one_lt_div hp).2 (sub_lt_sub_right hlt _))))
    · simpa [heq, hc.ne'] using sub_pos.mpr (heq ▸ hremove : d.critical < x₀)
  apply mul_lt_mul_of_pos_right _ hw
  apply (div_lt_div_iff_of_pos_left d.mass_pos (mul_pos d.area_pos (constantRate_pos d hv))
    (mul_pos d.area_pos (constantRate_pos d hu))).2
  exact mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right (d.transfer_increasing hu hv huv)
    (sub_pos.mpr d.pressure_gt)) d.area_pos

/-- Drying time diverges near equilibrium. -/
theorem totalTime_tendsto_at_equilibrium {v x₀ : ℝ} (hv : 0 < v) (h₀ : d.critical ≤ x₀) :
    Tendsto (totalTime d v x₀) (𝓝[>] d.equilibrium) atTop := by
  have hc := sub_pos.mpr d.critical_gt
  have hsub : Tendsto (fun x : ℝ => x - d.equilibrium) (𝓝[>] d.equilibrium) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.2
    constructor
    · have h : Continuous (fun x : ℝ => x - d.equilibrium) := by fun_prop
      simpa using (h.continuousWithinAt (s := Ioi d.equilibrium) (x := d.equilibrium)).tendsto
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact sub_pos.mpr (mem_Ioi.mp hx)
  have hlog := tendsto_neg_atTop_iff.mpr (Real.tendsto_log_nhdsGT_zero.comp hsub)
  let g := d.critical - d.equilibrium
  have hdiff := tendsto_atTop_add_const_left _ (log g) hlog
  have hsum := tendsto_atTop_add_const_left _ (x₀ - d.critical) (hdiff.const_mul_atTop hc)
  have hlim := hsum.const_mul_atTop (div_pos d.mass_pos
    (mul_pos d.area_pos (constantRate_pos d hv)))
  apply hlim.congr'
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds d.critical_gt)] with x hx hxc
  rw [totalTime_eq d v h₀ ⟨hx, le_of_lt hxc⟩, Real.log_div hc.ne' (sub_pos.mpr hx).ne']
  rfl

/-- Heat and mass transfer balance at the wet bulb. -/
structure WetBulbBalance (h Tg Twb «λv» kp ps pb : ℝ) : Prop where
  «λv_pos» : 0 < «λv»
  energy_mass : h * (Tg - Twb) = «λv» * kp * (ps - pb)

/-- Constant drying flux from wet-bulb energy balance. -/
theorem constantRate_of_wetBulb (v h Tg Twb «λv» : ℝ)
    (wb : WetBulbBalance h Tg Twb «λv» (d.transfer v) d.surface d.bulk) :
    constantRate d v = h * (Tg - Twb) / «λv» := by
  rw [eq_div_iff wb.«λv_pos».ne', wb.energy_mass, constantRate]
  ring

/-- Decay rate of the slab diffusion mode. -/
def slabDecayRate (D L : ℝ) : ℝ := Real.pi ^ 2 * D / (4 * L ^ 2)

/-- Single-mode moisture profile in a slab. -/
def slabMode (Xeq A D L x t : ℝ) : ℝ :=
  Xeq + A * Real.cos (Real.pi * x / (2 * L)) * Real.exp (-slabDecayRate D L * t)

/-- Mean moisture content of the slab. -/
def slabMeanMoisture (Xeq A D L t : ℝ) : ℝ :=
  (1 / L) * ∫ x in (0 : ℝ)..L, slabMode Xeq A D L x t

private theorem slabGradient (Xeq A D L x t : ℝ) :
    HasDerivAt (fun y => slabMode Xeq A D L y t)
      (A * (-sin (π * x / (2 * L)) * (π / (2 * L))) * exp (-slabDecayRate D L * t)) x := by
  have h : HasDerivAt (fun y => π * y / (2 * L)) (π / (2 * L)) x := by
    simpa using ((hasDerivAt_id x).const_mul π).div_const (2 * L)
  exact ((h.cos.const_mul A).mul_const _).const_add Xeq

/-- The time derivative is diffusivity times the spatial second derivative. -/
theorem slabMode_satisfies_diffusion_pde (Xeq A D : ℝ) {L : ℝ} (hL : L ≠ 0) (x t : ℝ) :
    let cxx := -(π / (2 * L)) ^ 2 * (slabMode Xeq A D L x t - Xeq)
    HasDerivAt (slabMode Xeq A D L x) (D * cxx) t ∧
      HasDerivAt (deriv (fun y => slabMode Xeq A D L y t)) cxx x := by
  intro cxx
  constructor
  · apply ((((hasDerivAt_id t).const_mul (-slabDecayRate D L)).exp.const_mul
      (A * cos (π * x / (2 * L)))).const_add Xeq).congr_deriv
    simp only [cxx, slabMode, id_eq, add_sub_cancel_left]
    rw [show slabDecayRate D L = D * (π / (2 * L)) ^ 2 by
      unfold slabDecayRate
      field_simp
      ring]
    ring
  · rw [show deriv (fun y => slabMode Xeq A D L y t) = _ from
      funext (fun y => (slabGradient Xeq A D L y t).deriv)]
    have h := ((hasDerivAt_id x).const_mul π).div_const (2 * L)
    apply (((h.sin.neg.mul_const (π / (2 * L))).const_mul A).mul_const
      (exp (-slabDecayRate D L * t))).congr_deriv
    simp only [cxx, slabMode, id_eq]
    ring

/-- The slab center has zero moisture flux. -/
theorem slabMode_zeroFlux_center (Xeq A D : ℝ) {L : ℝ} (hL : L ≠ 0) (t : ℝ) :
    HasDerivAt (fun x => slabMode Xeq A D L x t) 0 0 := by
  apply (slabGradient Xeq A D L 0 t).congr_deriv
  have _ := hL -- A nondegenerate slab has a well-defined spatial frequency.
  simp

/-- The slab surface stays at equilibrium. -/
theorem slabMode_surface_equilibrium (Xeq A D : ℝ) {L : ℝ} (hL : L ≠ 0) (t : ℝ) :
    slabMode Xeq A D L L t = Xeq := by
  rw [slabMode, mul_div_mul_right _ _ hL, Real.cos_pi_div_two]
  ring

/-- Explicit spatial average of the slab mode. -/
theorem slabMeanMoisture_eq (Xeq A D : ℝ) {L : ℝ} (hL : L ≠ 0) (t : ℝ) :
    slabMeanMoisture Xeq A D L t = Xeq + (2 / π) * A * exp (-slabDecayRate D L * t) := by
  have hc : Continuous (fun x : ℝ => A * cos (π * x / (2 * L)) *
      exp (-slabDecayRate D L * t)) := by fun_prop
  have hi : (∫ x in (0 : ℝ)..L, cos (π * x / (2 * L))) = 2 * L / π := by
    simp_rw [mul_div_right_comm π _ (2 * L)]
    rw [intervalIntegral.integral_comp_mul_left Real.cos (div_ne_zero Real.pi_ne_zero
       (mul_ne_zero (by norm_num) hL)), integral_cos,
      show π / (2 * L) * L = π / 2 by field_simp, Real.sin_pi_div_two]
    simp [smul_eq_mul, inv_div]
  unfold slabMeanMoisture slabMode
  rw [intervalIntegral.integral_add intervalIntegrable_const (hc.intervalIntegrable ..),
    intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_mul_const,
    intervalIntegral.integral_const_mul, hi]
  field_simp [Real.pi_ne_zero]
  ring

/-- The average slab moisture satisfies the balance. -/
theorem slabMeanMoisture_satisfies_balance {v A D L t : ℝ} (hv : 0 < v) (hD : 0 < D)
    (hL : L ≠ 0) (ht : 0 ≤ t) (hA : (2 / π) * A = d.critical - d.equilibrium)
    (hdecay : decay d v = slabDecayRate D L) :
    BalanceAt d v (slabMeanMoisture d.equilibrium A D L) t := by
  have _ := hD
  have heq : slabMeanMoisture d.equilibrium A D L = fun s =>
      d.equilibrium + (d.critical - d.equilibrium) * exp (-decay d v * (s - 0)) := by
    funext s
    rw [slabMeanMoisture_eq _ _ _ hL, hA, hdecay, sub_zero]
  rw [heq]
  exact exponential_balance d v 0 t ht hv

/-- A realization of the drying assumptions. -/
theorem DryingKineticsModel_nonempty : Nonempty DryingKineticsModel :=
  ⟨{ mass := 1, area := 1, equilibrium := 1, critical := 2, surface := 2, bulk := 1
     transfer := id
     mass_pos := zero_lt_one
     area_pos := zero_lt_one
     equilibrium_nonneg := zero_le_one
     critical_gt := by norm_num
     pressure_gt := by norm_num
     transfer_pos := fun _ hv => hv
     transfer_increasing := strictMono_id.strictMonoOn _ }⟩

end
end FormalChem.ChemicalEngineering.DryingKinetics
