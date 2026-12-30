module

public import FormalChem.EnvironmentalAndGeochemistry.PhotolysisRate

/-!
# Dry deposition velocity and pollutant removal

Reference: Seinfeld and Pandis, *Atmospheric Chemistry and Physics*, 3rd ed.
(2016), Ch. 19. Downward flux is positive. A single surface with zero
compensation concentration takes up a dilute pollutant through three steady
resistances. Integrating the one-dimensional steady diffusion equation
through each atmospheric layer gives its resistance as the integral of
reciprocal diffusivity. Turbulent and molecular diffusivities may vary
with height and need not match at the interface.

In the mixed-layer model, height and removal rates are constant
and the deposition reference concentration equals the bulk concentration.

## DepositionVelocityModel

1. `FluxBalance` equates three resistance fluxes. `DiffusiveLayer` orders the endpoints and
   requires continuous concentration, continuous positive diffusivity and a Fick gradient.
   `DepositionVelocityModel` adds positive height and resistances, nonnegative photolysis,
  continuous
   bulk concentration, flux balance and a column budget.
2. A well-mixed column feeds three steady transport and uptake steps in series.
3. For forward time t the dimensionless exposures Jt and vt/H are nonnegative, with v the
   deposition velocity. Neither exposure needs to be small.
4. Storage at an interface can make incoming and outgoing fluxes differ.
5. `layerResistance_pos` uses ordered endpoints and continuous positive diffusivity alone.

## Physical Scope
- Quantities use the units and types declared by this module.
- Positivity and regularity hypotheses mark its admissible regime.
- Equations follow the stated coordinates and constitutive conventions.
- Results cover the finite or asymptotic regime in their hypotheses.
- Behavior outside those hypotheses is not inferred by these results.
-/

@[expose] public section

namespace FormalChem.EnvironmentalAndGeochemistry.DepositionVelocity

noncomputable section

open Set Filter PhotolysisRate
open scoped Topology

variable {ra rb rc Cz F C₁ Cs H J t : ℝ}

/-- A common downward flux across the aerodynamic layer, quasi-laminar
sublayer and surface. The last drop is measured relative to zero. -/
structure FluxBalance (ra rb rc Cz F C₁ Cs : ℝ) : Prop where
  aerodynamic : F = (Cz - C₁) / ra
  sublayer : F = (C₁ - Cs) / rb
  uptake : F = Cs / rc

/-- Deposition velocity through three resistances in series. -/
def velocity (ra rb rc : ℝ) : ℝ := 1 / (ra + rb + rc)

/-- Summing the three concentration drops determines the flux, and working
back from the surface determines both interfacial concentrations. -/
theorem fluxBalance_iff (ha : 0 < ra) (hb : 0 < rb) (hc : 0 < rc) :
    FluxBalance ra rb rc Cz F C₁ Cs ↔
      F = velocity ra rb rc * Cz ∧ C₁ = F * (rb + rc) ∧ Cs = F * rc := by
  have total : 0 < ra + rb + rc := by positivity
  constructor
  · intro h
    have a := (eq_div_iff ha.ne').mp h.aerodynamic
    have b := (eq_div_iff hb.ne').mp h.sublayer
    have c := (eq_div_iff hc.ne').mp h.uptake
    refine ⟨?_, by linarith [mul_add F rb rc], c.symm⟩
    rw [velocity, one_div_mul_eq_div, eq_div_iff total.ne']
    linarith [mul_add F (ra + rb) rc, mul_add F ra rb]
  · rintro ⟨hF, rfl, rfl⟩
    have drop : F * (ra + rb + rc) = Cz := by
      rw [hF, velocity, one_div_mul_eq_div, div_mul_cancel₀ _ total.ne']
    rw [mul_add, mul_add] at drop
    refine ⟨(eq_div_iff ha.ne').2 ?_, (eq_div_iff hb.ne').2 (by ring), (eq_div_iff hc.ne').2 rfl⟩
    rw [mul_add]
    linarith

/-- Steady one-dimensional diffusion with upward altitude and downward flux.
Adjacent layers can share a concentration profile and flux while using distinct diffusivities. -/
structure DiffusiveLayer (z0 z1 F : ℝ) (K C : ℝ → ℝ) : Prop where
  ordered : z0 < z1
  C_cont : ContinuousOn C (Icc z0 z1)
  K_cont : ContinuousOn K (Icc z0 z1)
  K_pos : ∀ z ∈ Icc z0 z1, 0 < K z
  fick_ode : ∀ z ∈ Ioo z0 z1, HasDerivAt C (F / K z) z

/-- Resistance accumulated through a layer of height-dependent diffusivity. -/
def layerResistance (K : ℝ → ℝ) (z0 z1 : ℝ) : ℝ := ∫ z in z0..z1, (K z)⁻¹

section Diffusion

variable {z0 z1 z2 : ℝ} {K Ka Kb C : ℝ → ℝ}

/-- Positive diffusivity over a nondegenerate layer gives positive resistance. -/
theorem layerResistance_pos (hz : z0 < z1) (hK_cont : ContinuousOn K (Icc z0 z1))
    (hK_pos : ∀ z ∈ Icc z0 z1, 0 < K z) : 0 < layerResistance K z0 z1 := by
  have hp (z : ℝ) (hz' : z ∈ Icc z0 z1) := inv_pos.mpr (hK_pos z hz')
  exact intervalIntegral.integral_pos hz (hK_cont.inv₀ fun z h => (hK_pos z h).ne')
    (fun z h => (hp z (Ioc_subset_Icc_self h)).le)
    ⟨z0, left_mem_Icc.mpr hz.le, hp z0 (left_mem_Icc.mpr hz.le)⟩

/-- Integrating Fick's law recovers the concentration drop and the common flux. -/
theorem diffusiveLayer_flux_eq (h : DiffusiveLayer z0 z1 F K C) :
    C z1 - C z0 = F * layerResistance K z0 z1 ∧
      F = (C z1 - C z0) / layerResistance K z0 z1 := by
  have hc : ContinuousOn (fun z => F / K z) (Icc z0 z1) :=
    continuousOn_const.div h.K_cont fun z hz => (h.K_pos z hz).ne'
  have drop := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le h.ordered.le
    h.C_cont h.fick_ode (hc.intervalIntegrable_of_Icc h.ordered.le)
  simp_rw [div_eq_mul_inv, intervalIntegral.integral_const_mul] at drop
  exact ⟨drop.symm, (eq_div_iff (layerResistance_pos h.ordered h.K_cont h.K_pos).ne').2 drop⟩

/-- Uniform diffusivity recovers thickness divided by diffusivity. -/
theorem layerResistance_const (K0 z0 z1 : ℝ) :
    layerResistance (fun _ => K0) z0 z1 = (z1 - z0) / K0 := by
  simp [layerResistance, intervalIntegral.integral_const, div_eq_mul_inv]

/-- Two layers carrying the same flux, followed by surface uptake, determine
the deposition velocity relative to the upper concentration. -/
theorem fluxBalance_of_diffusiveLayers (ha : DiffusiveLayer z1 z2 F Ka C)
    (hb : DiffusiveLayer z0 z1 F Kb C) (hrc : 0 < rc) (huptake : F = C z0 / rc) :
    FluxBalance (layerResistance Ka z1 z2) (layerResistance Kb z0 z1) rc
      (C z2) F (C z1) (C z0) ∧
    F = velocity (layerResistance Ka z1 z2) (layerResistance Kb z0 z1) rc * C z2 := by
  have balance : FluxBalance (layerResistance Ka z1 z2) (layerResistance Kb z0 z1) rc
      (C z2) F (C z1) (C z0) :=
    ⟨(diffusiveLayer_flux_eq ha).2, (diffusiveLayer_flux_eq hb).2, huptake⟩
  exact ⟨balance, ((fluxBalance_iff (layerResistance_pos ha.ordered ha.K_cont ha.K_pos)
    (layerResistance_pos hb.ordered hb.K_cont hb.K_pos) hrc).mp balance).1⟩

end Diffusion

/-- The resistance balances determine a unique flux solution. -/
theorem existsUnique_fluxBalance (ha : 0 < ra) (hb : 0 < rb) (hc : 0 < rc) (Cz : ℝ) :
    ∃! p : ℝ × ℝ × ℝ, FluxBalance ra rb rc Cz p.1 p.2.1 p.2.2 := by
  let flux := velocity ra rb rc * Cz
  refine ⟨(flux, flux * (rb + rc), flux * rc), (fluxBalance_iff ha hb hc).2 ⟨rfl, rfl, rfl⟩, ?_⟩
  rintro ⟨f, c₁, cs⟩ h
  change FluxBalance ra rb rc Cz f c₁ cs at h
  obtain ⟨rfl, rfl, rfl⟩ := (fluxBalance_iff ha hb hc).1 h
  rfl

/-- Positive resistances give positive deposition velocity. -/
theorem velocity_pos (ha : 0 < ra) (hb : 0 < rb) (hc : 0 < rc) :
    0 < velocity ra rb rc := by unfold velocity; positivity

private theorem reciprocal_strictAntiOn {s : ℝ} (hs : 0 < s) :
    StrictAntiOn (fun x : ℝ => 1 / (x + s)) (Ioi 0) := by
  intro x hx y _ hxy
  exact one_div_lt_one_div_of_lt (add_pos hx hs) (by linarith)

/-- Increasing resistance strictly reduces deposition velocity. -/
theorem velocity_strictAntiOn (ha : 0 < ra) (hb : 0 < rb) (hc : 0 < rc) :
    StrictAntiOn (fun x => velocity x rb rc) (Ioi 0) ∧
    StrictAntiOn (fun x => velocity ra x rc) (Ioi 0) ∧
    StrictAntiOn (fun x => velocity ra rb x) (Ioi 0) := by
  refine ⟨?_, ?_, ?_⟩
  · simpa only [velocity, add_assoc] using reciprocal_strictAntiOn (add_pos hb hc)
  · simpa only [velocity, add_assoc, add_left_comm, add_comm] using
      reciprocal_strictAntiOn (add_pos ha hc)
  · simpa only [velocity, add_assoc, add_left_comm, add_comm] using
      reciprocal_strictAntiOn (add_pos ha hb)

private theorem reciprocal_hasDerivAt (x s : ℝ) (h : x + s ≠ 0) :
    HasDerivAt (fun y : ℝ => 1 / (y + s)) (-1 / (x + s) ^ 2) x := by
  simpa [one_div, Pi.inv_def] using ((hasDerivAt_id x).add_const s).inv h

/-- Derivative of deposition velocity with respect to resistance. -/
theorem velocity_hasDerivAt (ha : 0 < ra) (hb : 0 < rb) (hc : 0 < rc) :
    let slope := -1 / (ra + rb + rc) ^ 2
    HasDerivAt (fun x => velocity x rb rc) slope ra ∧
    HasDerivAt (fun x => velocity ra x rc) slope rb ∧
    HasDerivAt (fun x => velocity ra rb x) slope rc ∧ slope < 0 := by
  dsimp only
  refine ⟨?_, ?_, ?_, div_neg_of_neg_of_pos (by norm_num) (by positivity)⟩
  · simpa only [velocity, add_assoc] using
      reciprocal_hasDerivAt ra (rb + rc) (by positivity)
  · simpa only [velocity, add_assoc, add_left_comm, add_comm] using
      reciprocal_hasDerivAt rb (ra + rc) (by positivity)
  · simpa only [velocity, add_assoc, add_left_comm, add_comm] using
      reciprocal_hasDerivAt rc (ra + rb) (by positivity)

/-- Bounds on the effective deposition velocity. -/
theorem velocity_bounds (ha : 0 < ra) (hb : 0 < rb) (hc : 0 < rc) :
    1 / (3 * max (max ra rb) rc) ≤ velocity ra rb rc ∧
    velocity ra rb rc ≤ min (min (1 / ra) (1 / rb)) (1 / rc) := by
  unfold velocity
  have hab := le_max_left (max ra rb) rc
  constructor
  · apply one_div_le_one_div_of_le (by positivity)
    linarith [(le_max_left ra rb).trans hab, (le_max_right ra rb).trans hab,
      le_max_right (max ra rb) rc]
  · exact le_min (le_min (one_div_le_one_div_of_le ha (by linarith))
      (one_div_le_one_div_of_le hb (by linarith))) (one_div_le_one_div_of_le hc (by linarith))

/-- With fixed atmospheric resistances, an increasingly resistive surface
controls the flux to leading order. -/
theorem surface_dominates (ra rb : ℝ) :
    Tendsto (fun x => x * velocity ra rb x) atTop (𝓝 1) := by
  have small : Tendsto (fun x : ℝ => (ra + rb) / x) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have limit := (small.add_const 1).inv₀ (by norm_num : (0 : ℝ) + 1 ≠ 0)
  apply (by simpa using limit : Tendsto (fun x : ℝ => ((ra + rb) / x + 1)⁻¹) atTop (𝓝 1)).congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  rw [← div_add_same hx.ne']
  simp [velocity, div_eq_mul_inv, mul_comm]

/-- Two surface pathways see the same concentration drop. Adding their
fluxes gives the unique equivalent resistance at a nonzero surface concentration. -/
theorem parallel_surface_iff {rs rk r : ℝ} (hs : 0 < rs) (hk : 0 < rk)
    (hr : 0 < r) (hCs : Cs ≠ 0) :
    Cs / r = Cs / rs + Cs / rk ↔ r = rs * rk / (rs + rk) := by
  have hsum := add_pos hs hk
  constructor
  · intro h
    field_simp [hr.ne', hs.ne', hk.ne'] at h
    apply (eq_div_iff hsum.ne').2
    simpa only [add_comm rk rs] using h.symm
  · rintro rfl
    field_simp [hs.ne', hk.ne', hsum.ne']
    ring

/-- Dry deposition e-folding time at constant mixing height. -/
def lifetime (H ra rb rc : ℝ) : ℝ := H / velocity ra rb rc

/-- Lifetime in terms of the column height and loss processes. -/
theorem lifetime_eq (H ra rb rc : ℝ) : lifetime H ra rb rc = H * (ra + rb + rc) := by
  simp [lifetime, velocity, div_eq_mul_inv]

/-- A well-mixed column with no source. Its inventory per unit area is
`H * C`. The same flux that crosses the three interfaces leaves this inventory. -/
structure DepositionVelocityModel (H ra rb rc J : ℝ) (C flux lower surface : ℝ → ℝ) : Prop where
  height_pos : 0 < H
  aerodynamic_pos : 0 < ra
  sublayer_pos : 0 < rb
  surface_pos : 0 < rc
  photolysis_nonneg : 0 ≤ J
  continuous : ContinuousOn C (Ici 0)
  fluxes : ∀ u, 0 < u → FluxBalance ra rb rc (C u) (flux u) (lower u) (surface u)
  budget : ∀ u, 0 < u → HasDerivAt (fun s => H * C s) (-flux u - J * (H * C u)) u

variable {C flux lower surface : ℝ → ℝ}

/-- The column balance yields a first-order loss equation. -/
theorem column_firstOrderLoss (m : DepositionVelocityModel H ra rb rc J C flux lower surface) :
    FirstOrderLoss (velocity ra rb rc / H + J) C := by
  refine ⟨m.continuous, fun u hu => ?_⟩
  have hflux := ((fluxBalance_iff m.aerodynamic_pos m.sublayer_pos m.surface_pos).1
    (m.fluxes u hu)).1
  have hd := (m.budget u hu).const_mul H⁻¹
  rw [hflux] at hd
  simpa only [← mul_assoc, inv_mul_cancel₀ m.height_pos.ne', one_mul] using
    (show HasDerivAt (fun s => H⁻¹ * (H * C s)) (-(velocity ra rb rc / H + J) * C u) u by
      convert hd using 1
      field_simp [m.height_pos.ne']
      ring)

/-- The deposition assumptions imply the column loss model. -/
theorem DepositionVelocityModel_bridge (m : DepositionVelocityModel H ra rb rc J C flux lower
  surface)
    (ht : 0 ≤ t) : C t = C 0 * Real.exp (-(velocity ra rb rc / H + J) * t) :=
  concentration_eq_exponential (column_firstOrderLoss m) ht

/-- The total loss rate is positive. -/
theorem DepositionVelocityModel_totalLoss_pos (m : DepositionVelocityModel H ra rb rc J C flux
  lower surface) :
    0 < velocity ra rb rc / H + J :=
  add_pos_of_pos_of_nonneg
    (div_pos (velocity_pos m.aerodynamic_pos m.sublayer_pos m.surface_pos) m.height_pos)
    m.photolysis_nonneg

/-- Column concentration vanishes in the long-time limit. -/
theorem DepositionVelocityModel_tendsto_zero (m : DepositionVelocityModel H ra rb rc J C flux
  lower surface) :
    Tendsto C atTop (𝓝 0) := by
  have h := Real.tendsto_exp_atBot.comp
    (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr (DepositionVelocityModel_totalLoss_pos m)))
  have hC := h.const_mul (C 0)
  rw [mul_zero] at hC
  apply hC.congr'
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  exact (DepositionVelocityModel_bridge m ht).symm

/-- The exponential is a solution at every time, including the initial time. -/
theorem exponential_hasDerivAt (C₀ k t : ℝ) :
    HasDerivAt (fun u => C₀ * Real.exp (-k * u))
      (-k * (C₀ * Real.exp (-k * t))) t := by
  convert (((hasDerivAt_id t).const_mul (-k)).exp.const_mul C₀) using 1 <;> simp
  ring

/-- Solutions with the same initial value coincide on the physical half-line,
for either deposition alone or a combined constant loss rate. -/
theorem loss_unique {k : ℝ} {C D : ℝ → ℝ} (hC : FirstOrderLoss k C)
    (hD : FirstOrderLoss k D) (initial : C 0 = D 0) : EqOn C D (Ici 0) := by
  intro u hu
  rw [concentration_eq_exponential hC hu, concentration_eq_exponential hD hu, initial]

/-- Exponential decay of the depositing column. -/
theorem deposition_decay (h : FirstOrderLoss (velocity ra rb rc / H) C) (ht : 0 ≤ t) :
    C t = C 0 * Real.exp (-t / lifetime H ra rb rc) := by
  rw [concentration_eq_exponential h ht, lifetime]
  simp [div_eq_mul_inv, mul_comm, mul_left_comm]

/-- Characterization of the time for a factor of Euler's number decrease. -/
theorem deposition_eFoldingTime_iff (h : FirstOrderLoss (velocity ra rb rc / H) C)
    (h₀ : 0 < C 0) (hH : 0 < H) (ha : 0 < ra) (hb : 0 < rb) (hc : 0 < rc)
    (ht : 0 ≤ t) : C t = C 0 * Real.exp (-1) ↔ t = lifetime H ra rb rc := by
  simpa [lifetime, div_eq_mul_inv, mul_comm] using
    eFoldingTime_iff h h₀ (div_pos (velocity_pos ha hb hc) hH) ht

/-- Characterization of the deposition half-life. -/
theorem deposition_halfLife_iff (h : FirstOrderLoss (velocity ra rb rc / H) C)
    (h₀ : 0 < C 0) (hH : 0 < H) (ha : 0 < ra) (hb : 0 < rb) (hc : 0 < rc)
    (ht : 0 ≤ t) : C t = C 0 / 2 ↔ t = Real.log 2 * lifetime H ra rb rc := by
  have hτ : 0 < lifetime H ra rb rc := div_pos hH (velocity_pos ha hb hc)
  rw [deposition_decay h ht, show C 0 / 2 = C 0 * Real.exp (-Real.log 2) by
    rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2), div_eq_mul_inv],
    mul_right_inj' h₀.ne', Real.exp_injective.eq_iff, neg_div, neg_inj, div_eq_iff hτ.ne']

/-- The e-folding time for independent deposition and photolysis. Here the
photolysis loss frequency is determined by the spectral photon balance. -/
theorem deposition_photolysis_lifetime {a b : ℝ} {σ q light events : ℝ → ℝ}
    (band : BandBalance a b σ q light events)
    (h : FirstOrderLoss (velocity ra rb rc / H + bandFrequency events a b) C)
    (h₀ : 0 < C 0) (hH : 0 < H) (ha : 0 < ra) (hb : 0 < rb) (hc : 0 < rc)
    (hJ : 0 < bandFrequency events a b) (ht : 0 ≤ t) :
    let τJ := 1 / bandFrequency events a b
    let τtot := 1 / (velocity ra rb rc / H + ∫ w in a..b, σ w * q w * light w)
    (C t = C 0 * Real.exp (-1) ↔ t = τtot) ∧
      1 / τtot = 1 / lifetime H ra rb rc + 1 / τJ := by
  dsimp only
  rw [← frequency_eq_integral band]
  refine ⟨eFoldingTime_iff h h₀ (add_pos (div_pos (velocity_pos ha hb hc) hH) hJ) ht, ?_⟩
  simp [lifetime, div_eq_mul_inv, mul_comm]

end

/-- The column assumptions admit a realization. -/
theorem DepositionVelocityModel_nonempty :
    Nonempty (DepositionVelocityModel 1 1 1 1 0 (fun _ => 0) (fun _ => 0)
      (fun _ => 0) (fun _ => 0)) := by
  refine ⟨⟨zero_lt_one, zero_lt_one, zero_lt_one, zero_lt_one, le_rfl,
    continuousOn_const, fun _ _ => ⟨by simp, by simp, by simp⟩, ?_⟩⟩
  intro u _
  simpa using hasDerivAt_const u (0 : ℝ)

end FormalChem.EnvironmentalAndGeochemistry.DepositionVelocity
