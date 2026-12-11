import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

/-!
# Steady geothermal heat conduction

Depth increases downward from the surface at 0 to the base at L. Flux is
positive upward. Conductivity and volumetric heating are constant; the
balance includes neither advection nor time dependence.

Reference: Turcotte and Schubert, Geodynamics, 3rd ed. (2014), Ch. 4.
-/

namespace ChemPaperLib.EnvironmentalAndGeochemistry.GeothermalConduction

open Set

noncomputable section

/-- Temperature, its depth gradient, and the upward component of the heat flux. -/
structure Fields where
  temperature : ℝ → ℝ
  gradient : ℝ → ℝ
  flux : ℝ → ℝ

/-- The differential and constitutive laws are required only in the layer. -/
structure Steady (u : Fields) (k H L : ℝ) : Prop where
  temperature_deriv : ∀ z ∈ Icc 0 L, HasDerivAt u.temperature (u.gradient z) z
  fourier : ∀ z ∈ Icc 0 L, u.flux z = k * u.gradient z
  balance : ∀ z ∈ Icc 0 L, HasDerivAt u.flux (-H) z

/-- The explicit candidate parametrized by surface temperature and upward flux. -/
def profile (Ts qs k H : ℝ) : Fields where
  temperature z := Ts + (qs / k) * z - H / (2 * k) * z ^ 2
  gradient z := (qs - H * z) / k
  flux z := qs - H * z

/-- The candidate solves the given problem and every solution agrees with all
three of its fields throughout the layer. Values outside the layer are free. -/
def UniqueOnLayer (L : ℝ) (v : Fields) (problem : Fields → Prop) : Prop :=
  problem v ∧ ∀ u, problem u →
    EqOn u.temperature v.temperature (Icc 0 L) ∧
    EqOn u.gradient v.gradient (Icc 0 L) ∧ EqOn u.flux v.flux (Icc 0 L)

variable {u : Fields} {k H L z : ℝ}

private theorem integrate_from_surface {f p slope : ℝ → ℝ}
    (hf : ∀ x ∈ Icc 0 L, HasDerivAt f (slope x) x)
    (hp : ∀ x ∈ Icc 0 L, HasDerivAt p (slope x) x) (h0 : f 0 = p 0) :
    EqOn f p (Icc 0 L) :=
  fun _ hx => eq_of_has_deriv_right_eq
    (fun x h => (hf x (mem_Icc_of_Ico h)).hasDerivWithinAt)
    (fun x h => (hp x (mem_Icc_of_Ico h)).hasDerivWithinAt)
    (fun x h => (hf x h).continuousAt.continuousWithinAt)
    (fun x h => (hp x h).continuousAt.continuousWithinAt) h0 _ hx

private theorem profile_steady (Ts qs H L : ℝ) (hk : 0 < k) :
    Steady (profile Ts qs k H) k H L := by
  constructor
  · intro z _
    apply (((hasDerivAt_const_mul (qs / k) (x := z)).const_add Ts).sub
      ((hasDerivAt_pow 2 z).const_mul (H / (2 * k)))).congr_deriv
    dsimp [profile]
    field_simp [hk.ne']
  · intro z _
    dsimp [profile]
    field_simp
  · intro z _
    simpa [profile] using (hasDerivAt_const_mul H (x := z)).const_sub qs

/-- Fourier's law in the downward depth coordinate, also at the surface. -/
theorem upwardFlux_eq_conductivity_mul_deriv (s : Steady u k H L) (hz : z ∈ Icc 0 L) :
    u.flux z = k * deriv u.temperature z := by
  rw [(s.temperature_deriv z hz).deriv, s.fourier z hz]

/-- Integrating the steady energy balance gives the flux at every depth. -/
theorem flux_eq_surface_sub_production (s : Steady u k H L) :
    EqOn u.flux (fun x => u.flux 0 - H * x) (Icc 0 L) := by
  apply integrate_from_surface s.balance
  · intro x _
    simpa using (hasDerivAt_const_mul H (x := x)).const_sub (u.flux 0)
  · simp

/-- The geothermal gradient is affine in depth with slope -H/k. -/
theorem gradient_eq_affine (hk : 0 < k) (s : Steady u k H L) (hz : z ∈ Icc 0 L) :
    u.gradient z = (u.flux 0 - H * z) / k := by
  apply (eq_div_iff hk.ne').2
  rw [mul_comm, ← s.fourier z hz]
  exact flux_eq_surface_sub_production s hz

/-- The second derivative from inside the layer is -H/k, including at the
endpoints. At interior depths this is the ordinary second derivative. -/
theorem steady_temperature_curvature (hk : 0 < k) (s : Steady u k H L) :
    (∀ x ∈ Icc 0 L, HasDerivWithinAt (deriv u.temperature) (-H / k) (Icc 0 L) x) ∧
    (∀ x ∈ Ioo 0 L, k * deriv (deriv u.temperature) x = -H) := by
  have withinLayer (x : ℝ) (hx : x ∈ Icc 0 L) :
      HasDerivWithinAt (deriv u.temperature) (-H / k) (Icc 0 L) x := by
    apply (((hasDerivAt_const_mul H (x := x)).const_sub (u.flux 0)).div_const k
      |>.hasDerivWithinAt).congr_of_mem _ hx
    intro y hy
    rw [(s.temperature_deriv y hy).deriv]
    exact gradient_eq_affine hk s hy
  refine ⟨withinLayer, fun x hx => ?_⟩
  rw [((withinLayer x ⟨hx.1.le, hx.2.le⟩).hasDerivAt (Icc_mem_nhds hx.1 hx.2)).deriv]
  field_simp

/-- Integrating the gradient fixes the temperature of any steady solution. -/
theorem temperature_eq_quadratic (hk : 0 < k) (s : Steady u k H L) :
    EqOn u.temperature
      (fun x => u.temperature 0 + (u.flux 0 / k) * x - H / (2 * k) * x ^ 2) (Icc 0 L) := by
  apply integrate_from_surface s.temperature_deriv
  · intro x hx
    rw [gradient_eq_affine hk s hx]
    exact (profile_steady (u.temperature 0) (u.flux 0) H L hk).temperature_deriv x hx
  · simp

/-- Existence and uniqueness for prescribed surface temperature and flux. -/
theorem surface_data_unique (hk : 0 < k) (Ts qs H L : ℝ) :
    UniqueOnLayer L (profile Ts qs k H)
      (fun v => Steady v k H L ∧ v.temperature 0 = Ts ∧ v.flux 0 = qs) := by
  refine ⟨⟨profile_steady Ts qs H L hk, by simp [profile], by simp [profile]⟩, ?_⟩
  intro v ⟨s, hT, hq⟩
  refine ⟨?_, ?_, ?_⟩
  · simpa only [profile, hT, hq] using temperature_eq_quadratic hk s
  · intro x hx
    simpa only [profile, hq] using gradient_eq_affine hk s hx
  · intro x hx
    simpa only [profile, hq] using flux_eq_surface_sub_production s hx

/-- With zero heating the unique solution is linear with constant gradient
and constant upward flux. -/
theorem no_production_linear_unique (hk : 0 < k) (Ts qs L : ℝ) :
    UniqueOnLayer L ⟨fun x => Ts + (qs / k) * x, fun _ => qs / k, fun _ => qs⟩
      (fun v => Steady v k 0 L ∧ v.temperature 0 = Ts ∧ v.flux 0 = qs) := by
  simpa [profile] using surface_data_unique hk Ts qs 0 L

/-- Surface heat flux equals basal heat flux plus production in the column. -/
theorem surface_flux_eq_basal_plus_production (hL : 0 ≤ L) (s : Steady u k H L) :
    u.flux 0 = u.flux L + H * L := by
  have h := flux_eq_surface_sub_production s (right_mem_Icc.mpr hL)
  dsimp at h
  linarith

/-- Given the basal flux, energy balance determines the missing surface flux. -/
theorem basal_flux_data_unique (hk : 0 < k) (hL : 0 ≤ L) (Ts qb H : ℝ) :
    UniqueOnLayer L (profile Ts (qb + H * L) k H)
      (fun v => Steady v k H L ∧ v.temperature 0 = Ts ∧ v.flux L = qb) := by
  obtain ⟨⟨s, hT, _⟩, unique⟩ := surface_data_unique hk Ts (qb + H * L) H L
  refine ⟨⟨s, hT, by simp [profile]⟩, ?_⟩
  intro v ⟨hv, h0, hb⟩
  exact unique v ⟨hv, h0, by simpa [hb] using surface_flux_eq_basal_plus_production hL hv⟩

/-- Two endpoint temperatures determine the surface flux and all three fields. -/
theorem endpoint_temperatures_unique (hk : 0 < k) (hL : 0 < L) (Ts Tb H : ℝ) :
    UniqueOnLayer L (profile Ts (k * (Tb - Ts) / L + H * L / 2) k H)
      (fun v => Steady v k H L ∧ v.temperature 0 = Ts ∧ v.temperature L = Tb) := by
  obtain ⟨⟨s, hT, _⟩, unique⟩ :=
    surface_data_unique hk Ts (k * (Tb - Ts) / L + H * L / 2) H L
  refine ⟨⟨s, hT, ?_⟩, ?_⟩
  · dsimp [profile]
    field_simp [hk.ne', hL.ne']
    ring
  · intro v ⟨hv, h0, hb⟩
    apply unique v
    refine ⟨hv, h0, ?_⟩
    have h := temperature_eq_quadratic hk hv (right_mem_Icc.mpr hL.le)
    dsimp at h
    rw [h0, hb] at h
    field_simp [hk.ne', hL.ne'] at h ⊢
    linarith

/-- Positive production makes upward flux strictly decrease with depth. -/
theorem flux_strictAntiOn (hH : 0 < H) (s : Steady u k H L) :
    StrictAntiOn u.flux (Icc 0 L) := by
  intro x hx y hy hxy
  rw [flux_eq_surface_sub_production s hx, flux_eq_surface_sub_production s hy]
  exact sub_lt_sub_left (mul_lt_mul_of_pos_left hxy hH) _

/-- The geothermal gradient strictly decreases when production is positive. -/
theorem gradient_strictAntiOn (hk : 0 < k) (hH : 0 < H) (s : Steady u k H L) :
    StrictAntiOn u.gradient (Icc 0 L) := by
  intro x hx y hy hxy
  rw [gradient_eq_affine hk s hx, gradient_eq_affine hk s hy]
  exact div_lt_div_of_pos_right (sub_lt_sub_left (mul_lt_mul_of_pos_left hxy hH) _) hk

/-- The interior gradient is positive even if the basal flux is zero. -/
theorem temperature_strictMonoOn (hk : 0 < k) (hH : 0 < H) (s : Steady u k H L)
    (hb : 0 ≤ u.flux L) : StrictMonoOn u.temperature (Icc 0 L) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc ..)
    (fun x hx => (s.temperature_deriv x hx).continuousAt.continuousWithinAt)
  intro x hx
  rw [interior_Icc] at hx
  have hL := hx.1.le.trans hx.2.le
  have hpos := hb.trans_lt (flux_strictAntiOn hH s ⟨hx.1.le, hx.2.le⟩
    (right_mem_Icc.mpr hL) hx.2)
  rw [upwardFlux_eq_conductivity_mul_deriv s ⟨hx.1.le, hx.2.le⟩] at hpos
  exact pos_of_mul_pos_right hpos hk.le

/-- At fixed basal flux the excess above the unheated basal temperature is
H L^2 / (2 k), independently of the sign of the flux. -/
theorem basal_temperature_excess (hk : 0 < k) (hL : 0 ≤ L) (s : Steady u k H L) :
    u.temperature L = (u.temperature 0 + (u.flux L / k) * L) + H * L ^ 2 / (2 * k) := by
  rw [temperature_eq_quadratic hk s (right_mem_Icc.mpr hL)]
  dsimp
  rw [surface_flux_eq_basal_plus_production hL s]
  ring

/-- A physical layer with its observed fields and local steady laws. -/
structure ModelAssumptions where
  conductivity : ℝ
  production : ℝ
  thickness : ℝ
  fields : Fields
  conductivity_pos : 0 < conductivity
  thickness_pos : 0 < thickness
  steady : Steady fields conductivity production thickness

/-- A unit layer with positive heating and zero basal flux realizes the laws. -/
theorem modelAssumptions_nonempty : Nonempty ModelAssumptions :=
  ⟨⟨1, 1, 1, profile 0 1 1 1, by norm_num, by norm_num,
    profile_steady 0 1 1 1 (by norm_num)⟩⟩

/-- Recover surface flux from measured endpoint temperatures in the model. -/
theorem modelAssumptions_bridge (m : ModelAssumptions) :
    m.fields.flux 0 =
      m.conductivity * (m.fields.temperature m.thickness - m.fields.temperature 0) /
        m.thickness + m.production * m.thickness / 2 ∧
    m.fields.flux 0 = m.fields.flux m.thickness + m.production * m.thickness := by
  obtain ⟨_, unique⟩ := endpoint_temperatures_unique m.conductivity_pos m.thickness_pos
    (m.fields.temperature 0) (m.fields.temperature m.thickness) m.production
  have eqFlux := (unique m.fields ⟨m.steady, rfl, rfl⟩).2.2 (left_mem_Icc.mpr m.thickness_pos.le)
  exact ⟨by simpa [profile] using eqFlux,
    surface_flux_eq_basal_plus_production m.thickness_pos.le m.steady⟩

end

end ChemPaperLib.EnvironmentalAndGeochemistry.GeothermalConduction
