import Chemlib.Dynamics.FirstIntegrals
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# Bendixson–Dulac negative criterion for planar flows

Bendixson, *Sur les courbes définies par des équations différentielles*,
Acta Mathematica 24 (1901), 1–88.

The rectangle formula is Mathlib's planar divergence theorem. For general
periodic orbits the Jordan interior and Green formula are explicit geometric
inputs. The region model supplies these for arbitrary test fields, independently
of any divergence sign. Clockwise motion and nonminimal periods are allowed.

The final limit-set implications take the finite-equilibrium Poincaré–Bendixson
classification as a hypothesis (Teschl, *Ordinary Differential Equations and
Dynamical Systems*, chapter 7).
-/

namespace FormalChem.Dynamics.BendixsonDulac

open Chemlib.Dynamics.FirstIntegrals Set MeasureTheory Filter
open scoped Topology

noncomputable section

variable {F G : Plane → Plane} {B : Plane → ℝ} {γ : ℝ → Plane} {U : Set Plane} {T : ℝ}

/-- A nonconstant full solution returning after a positive time. -/
structure IsPeriodicOrbit (F : Plane → Plane) (γ : ℝ → Plane) (T : ℝ) : Prop where
  trajectory : IsTrajectory F γ
  positive : 0 < T
  periodic : Function.Periodic γ T
  nonconstant : ∃ s t, γ s ≠ γ t

/-- The sum of the two diagonal partial derivatives. -/
def divergence (F : Plane → Plane) (z : Plane) : ℝ :=
  fderiv ℝ (fun w => (F w).1) z (1, 0) + fderiv ℝ (fun w => (F w).2) z (0, 1)

/-- The field obtained by multiplying both components by the same scalar. -/
def rescale (B : Plane → ℝ) (F : Plane → Plane) (z : Plane) : Plane :=
  B z • F z

/-- The product rule, with the gradient term written as the orbital derivative of B. -/
theorem divergence_rescale {z : Plane} (hB : DifferentiableAt ℝ B z)
    (hF : DifferentiableAt ℝ F z) :
    divergence (rescale B F) z = B z * divergence F z + lieDerivative F B z := by
  have expand : F z = (F z).1 • ((1, 0) : Plane) + (F z).2 • ((0, 1) : Plane) := by
    ext <;> simp
  unfold divergence lieDerivative
  change fderiv ℝ (B * fun w => (F w).1) z (1, 0) +
    fderiv ℝ (B * fun w => (F w).2) z (0, 1) = _
  rw [(hB.hasFDerivAt.mul hF.fst.hasFDerivAt).fderiv,
    (hB.hasFDerivAt.mul hF.snd.hasFDerivAt).fderiv]
  conv_rhs => arg 2; rw [expand, map_add, map_smul, map_smul]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

/-- The signed outward flux density for a counterclockwise parametrization. -/
def fluxDensity (G : Plane → Plane) (γ : ℝ → Plane) (t : ℝ) : ℝ :=
  (G (γ t)).1 * deriv (fun s => (γ s).2) t - (G (γ t)).2 * deriv (fun s => (γ s).1) t

/-- The integral of P dy − Q dx along the parametrized path. -/
def boundaryFlux (G : Plane → Plane) (γ : ℝ → Plane) (T : ℝ) : ℝ :=
  ∫ t in 0..T, fluxDensity G γ t

/-- Substituting the ODE in the flux of BF gives (BP)Q − (BQ)P at every time. -/
theorem rescaled_fluxDensity_zero (hγ : IsTrajectory F γ) (B : Plane → ℝ) (t : ℝ) :
    fluxDensity (rescale B F) γ t = 0 := by
  have hx := ((hasFDerivAt_fst (𝕜 := ℝ) (p := γ t)).comp_hasDerivAt t (hγ t)).deriv
  have hy := ((hasFDerivAt_snd (𝕜 := ℝ) (p := γ t)).comp_hasDerivAt t (hγ t)).deriv
  change deriv (fun s => (γ s).1) t = (F (γ t)).1 at hx
  change deriv (fun s => (γ s).2) t = (F (γ t)).2 at hy
  simp only [fluxDensity, rescale, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, hx, hy]
  ring

theorem fluxDensity_zero (hγ : IsTrajectory F γ) (t : ℝ) :
    fluxDensity F γ t = 0 := by
  simpa [fluxDensity, rescale] using rescaled_fluxDensity_zero hγ (fun _ => 1) t

theorem rescaled_boundaryFlux_zero (hγ : IsTrajectory F γ) (B : Plane → ℝ) (T : ℝ) :
    boundaryFlux (rescale B F) γ T = 0 := by
  simp [boundaryFlux, rescaled_fluxDensity_zero hγ]

theorem boundaryFlux_zero (hγ : IsTrajectory F γ) (T : ℝ) :
    boundaryFlux F γ T = 0 := by
  simp [boundaryFlux, fluxDensity_zero hγ]

/-- C¹ regularity is needed only on the open domain of the field. -/
theorem divergence_continuousOn (hU : IsOpen U) (hF : ContDiffOn ℝ 1 F U) :
    ContinuousOn (divergence F) U :=
  ((hF.fst.continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply continuousOn_const).add
    ((hF.snd.continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply continuousOn_const)

/-- Green's formula for rectangles, proved without any Jordan-domain hypothesis. -/
theorem green_rectangle (hF : ContDiff ℝ 1 F) (a b : Plane) (hab : a ≤ b) :
    (∫ z in Icc a b, divergence F z) =
      (((∫ x in a.1..b.1, (F (x, b.2)).2) - ∫ x in a.1..b.1, (F (x, a.2)).2) +
        ∫ y in a.2..b.2, (F (b.1, y)).1) - ∫ y in a.2..b.2, (F (a.1, y)).1 := by
  apply integral_divergence_prod_Icc_of_hasFDerivAt_of_le _ _ _ _ a b hab
    hF.continuous.fst.continuousOn hF.continuous.snd.continuousOn
    (fun z _ => (hF.fst.differentiable one_ne_zero z).hasFDerivAt)
    (fun z _ => (hF.snd.differentiable one_ne_zero z).hasFDerivAt)
  exact ((divergence_continuousOn isOpen_univ hF.contDiffOn).mono (subset_univ _)).integrableOn_compact
    isCompact_Icc

/-- One traversal of a periodic orbit, its enclosed region, and Green's
formula for every C¹ test field on the ambient domain. -/
structure GreenInterior (U : Set Plane) (γ : ℝ → Plane) (T : ℝ) where
  region : Set Plane
  isOpen : IsOpen region
  connected : IsConnected region
  bounded : Bornology.IsBounded region
  area_pos : 0 < volume region
  closure_subset : closure region ⊆ U
  frontier_eq : frontier region = range γ
  lap : ℝ
  lap_pos : 0 < lap
  lap_le : lap ≤ T
  period : Function.Periodic γ lap
  simple : InjOn γ (Ico 0 lap)
  /-- The sign of the boundary orientation is shared by all test fields. -/
  orientation : ℝ
  orientation_sign : orientation = 1 ∨ orientation = -1
  green : ∀ G : Plane → Plane, ContDiffOn ℝ 1 G U →
    (∫ z in region, divergence G z) = orientation * boundaryFlux G γ lap

/-- Geometric input for a simply connected open set. The enclosure is supplied
for all periodic orbits of all C¹ fields, without reference to a multiplier. -/
structure PlanarRegionGreenModel (U : Set Plane) : Prop where
  isOpen : IsOpen U
  simplyConnected : IsSimplyConnected U
  enclosure : ∀ {F : Plane → Plane} {γ : ℝ → Plane} {T : ℝ}, ContDiffOn ℝ 1 F U →
    IsPeriodicOrbit F γ T → range γ ⊆ U → Nonempty (GreenInterior U γ T)

/-- The weak sign version requires strictness somewhere in *each* nonempty
open subset, since a hypothetical orbit may enclose only part of U. -/
def NonnegativeNontrivialOn (f : Plane → ℝ) (U : Set Plane) : Prop :=
  (∀ z ∈ U, 0 ≤ f z) ∧
    ∀ D : Set Plane, IsOpen D → D.Nonempty → D ⊆ U → ∃ z ∈ D, 0 < f z

private theorem integral_pos_on_interior {f : Plane → ℝ} (hU : IsOpen U)
    (hf : ContinuousOn f U) (I : GreenInterior U γ T) (hn : ∀ z ∈ I.region, 0 ≤ f z)
    (hp : ∃ z ∈ I.region, 0 < f z) : 0 < ∫ z in I.region, f z := by
  have hsub := subset_closure.trans I.closure_subset
  obtain ⟨z, hz, hp⟩ := hp
  have hint : IntegrableOn f I.region :=
    ((hf.mono I.closure_subset).integrableOn_compact I.bounded.isCompact_closure).mono_set subset_closure
  apply (setIntegral_pos_iff_support_of_nonneg_ae
    ((ae_restrict_mem I.isOpen.measurableSet).mono fun w hw => hn w hw) hint).2
  apply volume.measure_pos_of_mem_nhds (x := z)
  apply inter_mem _ (I.isOpen.mem_nhds hz)
  exact (hf.continuousAt (hU.mem_nhds (hsub hz))).eventually_ne hp.ne'

/-- For a specified enclosed domain it suffices that the divergence be nonnegative
there and positive at one interior point (or the sign-reversed condition). -/
theorem greenInterior_flux_ne_zero (hU : IsOpen U) (hG : ContDiffOn ℝ 1 G U)
    (I : GreenInterior U γ T)
    (hs : ((∀ z ∈ I.region, 0 ≤ divergence G z) ∧ (∃ z ∈ I.region, 0 < divergence G z)) ∨
      ((∀ z ∈ I.region, divergence G z ≤ 0) ∧ (∃ z ∈ I.region, divergence G z < 0))) :
    boundaryFlux G γ I.lap ≠ 0 := by
  intro hzero
  have hz := I.green G hG
  rw [hzero, mul_zero] at hz
  have hc := divergence_continuousOn hU hG
  rcases hs with ⟨hn, hp⟩ | ⟨hn, z, hz', hp⟩
  · exact (integral_pos_on_interior hU hc I hn hp).ne' hz
  · have h := integral_pos_on_interior hU hc.neg I (fun w hw => neg_nonneg.mpr (hn w hw))
      ⟨z, hz', neg_pos.mpr hp⟩
    simp [integral_neg, hz] at h

private theorem weakSign_of_pos {f : Plane → ℝ} (hf : ∀ z ∈ U, 0 < f z) :
    NonnegativeNontrivialOn f U :=
  ⟨fun z hz => (hf z hz).le, fun _ _ ⟨z, hz⟩ hsub => ⟨z, hz, hf z (hsub hz)⟩⟩

/-- The common Bendixson obstruction: a C¹ test field with zero boundary
flux cannot have one-sided divergence nontrivial on every open subregion. -/
theorem bendixson_flux_obstruction (M : PlanarRegionGreenModel U)
    (hF : ContDiffOn ℝ 1 F U) (hG : ContDiffOn ℝ 1 G U)
    (hs : NonnegativeNontrivialOn (divergence G) U ∨
      NonnegativeNontrivialOn (fun z => -divergence G z) U)
    (hγ : IsPeriodicOrbit F γ T) (hUγ : range γ ⊆ U)
    (hflux : ∀ p > 0, boundaryFlux G γ p = 0) : False := by
  obtain ⟨I⟩ := M.enclosure hF hγ hUγ
  have hsub := subset_closure.trans I.closure_subset
  have hne := (I.isOpen.measure_pos_iff volume).mp I.area_pos
  apply greenInterior_flux_ne_zero M.isOpen hG I _ (hflux I.lap I.lap_pos)
  rcases hs with hs | hs
  · exact Or.inl ⟨fun z hz => hs.1 z (hsub hz), hs.2 _ I.isOpen hne hsub⟩
  · obtain ⟨z, hz, hp⟩ := hs.2 _ I.isOpen hne hsub
    exact Or.inr ⟨fun w hw => neg_nonneg.mp (hs.1 w (hsub hw)), z, hz, neg_pos.mp hp⟩

/-- Bendixson's strict-sign criterion. -/
theorem bendixson_no_periodicOrbit (M : PlanarRegionGreenModel U) (hF : ContDiffOn ℝ 1 F U)
    (hs : (∀ z ∈ U, 0 < divergence F z) ∨ (∀ z ∈ U, divergence F z < 0)) (hUγ : range γ ⊆ U) :
    ¬ IsPeriodicOrbit F γ T := by
  intro hγ
  apply bendixson_flux_obstruction M hF hF _ hγ hUγ (fun p _ => boundaryFlux_zero hγ.trajectory p)
  exact hs.imp weakSign_of_pos (fun h => weakSign_of_pos fun z hz => neg_pos.mpr (h z hz))

/-- Dulac's criterion uses the Bendixson flux obstruction on BF along the
original trajectory of F. Zeros of B require no time reparametrization. -/
theorem dulac_no_periodicOrbit (M : PlanarRegionGreenModel U) (hF : ContDiffOn ℝ 1 F U)
    (hB : ContDiffOn ℝ 1 B U) (hs : (∀ z ∈ U, 0 < divergence (rescale B F) z) ∨
      (∀ z ∈ U, divergence (rescale B F) z < 0)) (hUγ : range γ ⊆ U) :
    ¬ IsPeriodicOrbit F γ T := by
  intro hγ
  apply bendixson_flux_obstruction M hF (hB.smul hF) _ hγ hUγ
    (fun p _ => rescaled_boundaryFlux_zero hγ.trajectory B p)
  exact hs.imp weakSign_of_pos (fun h => weakSign_of_pos fun z hz => neg_pos.mpr (h z hz))

/-- The open positive concentration quadrant. -/
def positiveQuadrant : Set Plane := (Ioi 0) ×ˢ (Ioi 0)

/-- Unit-rate mass action for X+Y → 2X+2Y, 2X+Y → X+Y and X+2Y → X+Y.
The rates are xy, x²y and xy² respectively. -/
def massActionField (z : Plane) : Plane :=
  (z.1 * z.2 * (1 - z.1), z.1 * z.2 * (1 - z.2))

/-- Reciprocal reaction-rate factor, smooth on the positive quadrant. -/
def reciprocalMultiplier (z : Plane) : ℝ := (z.1 * z.2)⁻¹

/-- On the positive quadrant the rescaled field is (1−x, 1−y). -/
theorem massAction_rescaled_divergence {z : Plane} (hz : z ∈ positiveQuadrant) :
    divergence (rescale reciprocalMultiplier massActionField) z = -2 := by
  have he : rescale reciprocalMultiplier massActionField =ᶠ[𝓝 z]
      fun w : Plane => (1 - w.1, 1 - w.2) := by
    filter_upwards [(isOpen_Ioi.prod isOpen_Ioi).mem_nhds hz] with w hw
    have hn : w.1 * w.2 ≠ 0 := mul_ne_zero (ne_of_gt hw.1) (ne_of_gt hw.2)
    exact Prod.ext (inv_mul_cancel_left₀ hn _) (inv_mul_cancel_left₀ hn _)
  have hx : (fun w => (rescale reciprocalMultiplier massActionField w).1) =ᶠ[𝓝 z]
      (fun w : Plane => 1 - w.1) := he.mono fun _ h => congrArg Prod.fst h
  have hy : (fun w => (rescale reciprocalMultiplier massActionField w).2) =ᶠ[𝓝 z]
      (fun w : Plane => 1 - w.2) := he.mono fun _ h => congrArg Prod.snd h
  unfold divergence
  rw [hx.fderiv_eq, hy.fderiv_eq]
  have dx := ((hasFDerivAt_fst (𝕜 := ℝ) (p := z)).const_sub 1).fderiv
  have dy := ((hasFDerivAt_snd (𝕜 := ℝ) (p := z)).const_sub 1).fderiv
  change fderiv ℝ (fun w : Plane => 1 - w.1) z (1, 0) +
    fderiv ℝ (fun w : Plane => 1 - w.2) z (0, 1) = -2
  rw [dx, dy]
  norm_num

/-- Application of Dulac's criterion with B = 1/(xy). -/
theorem massAction_no_periodicOrbit (M : PlanarRegionGreenModel positiveQuadrant)
    (hUγ : range γ ⊆ positiveQuadrant) : ¬ IsPeriodicOrbit massActionField γ T := by
  have hF : ContDiff ℝ 1 massActionField := by unfold massActionField; fun_prop
  have hB : ContDiffOn ℝ 1 reciprocalMultiplier positiveQuadrant :=
    (contDiffOn_fst.mul contDiffOn_snd).inv fun _ hz => mul_ne_zero hz.1.ne' hz.2.ne'
  exact dulac_no_periodicOrbit M hF.contDiffOn hB
    (Or.inr fun _ hz => (massAction_rescaled_divergence hz).trans_lt (by norm_num)) hUγ

/-- For this network the squared distance to (1,1) also gives a direct
proof of the exclusion, independent of the general Jordan-domain formula. -/
theorem massAction_no_periodicOrbit_of_descent (hUγ : range γ ⊆ positiveQuadrant) :
    ¬ IsPeriodicOrbit massActionField γ T := by
  let V (z : Plane) := (1 - z.1) ^ 2 + (1 - z.2) ^ 2
  have hV : Differentiable ℝ V := by dsimp [V]; fun_prop
  intro hγ
  apply lyapunov_no_nonconstant_periodic hγ.trajectory (fun t => hUγ (mem_range_self t))
    (fun z _ => hV z) _ hγ.nonconstant ⟨T, hγ.positive, hγ.periodic⟩
  intro z hz hreg
  have hr : 0 < z.1 * z.2 := mul_pos hz.1 hz.2
  have hs : 0 < (1 - z.1) ^ 2 + (1 - z.2) ^ 2 := by
    by_contra! h
    have hx : 1 - z.1 = 0 := by nlinarith [sq_nonneg (1 - z.2), sq_nonneg (1 - z.1)]
    have hy : 1 - z.2 = 0 := by nlinarith [sq_nonneg (1 - z.1), sq_nonneg (1 - z.2)]
    exact hreg (by simp [massActionField, hx, hy])
  have dx := ((hasFDerivAt_fst (𝕜 := ℝ) (p := z)).const_sub 1).pow 2
  have dy := ((hasFDerivAt_snd (𝕜 := ℝ) (p := z)).const_sub 1).pow 2
  change fderiv ℝ ((fun w : Plane => (1 - w.1) ^ 2) + (fun w => (1 - w.2) ^ 2)) z
    (massActionField z) < 0
  rw [(dx.add dy).fderiv]
  simp only [add_apply, smul_apply, neg_apply, smul_eq_mul, two_nsmul, pow_one,
    Nat.reduceSub, massActionField]
  change ((1 - z.1) + (1 - z.1)) * -(z.1 * z.2 * (1 - z.1)) +
    ((1 - z.2) + (1 - z.2)) * -(z.1 * z.2 * (1 - z.2)) < 0
  nlinarith only [mul_pos hr hs]

/-- All accumulation points along times tending to positive infinity. -/
def omegaSet (γ : ℝ → Plane) : Set Plane := {z | MapClusterPt z atTop γ}

/-- A nonstationary complete orbit in L connecting two equilibria in L.
Coincident endpoints give a homoclinic orbit. -/
def IsConnectionIn (F : Plane → Plane) (L : Set Plane) (c : ℝ → Plane) : Prop :=
  IsTrajectory F c ∧ range c ⊆ L ∧ (∃ s t, c s ≠ c t) ∧
    ∃ a ∈ L, ∃ b ∈ L, F a = 0 ∧ F b = 0 ∧ Tendsto c atBot (𝓝 a) ∧ Tendsto c atTop (𝓝 b)

/-- The nonsingleton alternative with equilibria: every regular point lies on
a connecting orbit and the entire set is connected. -/
def IsConnectingLimitSet (F : Plane → Plane) (L : Set Plane) : Prop :=
  IsConnected L ∧ (∃ z ∈ L, F z ≠ 0) ∧
    ∀ z ∈ L, F z ≠ 0 → ∃ c, IsConnectionIn F L c ∧ z ∈ range c

/-- The finite-equilibrium Poincaré–Bendixson classification, used as an
explicit hypothesis. The periodic alternative identifies the entire limit set. -/
def PoincareBendixsonTrichotomy (F : Plane → Plane) (U : Set Plane) : Prop :=
  ∀ γ : ℝ → Plane, IsTrajectoryOn F γ (Ici 0) → MapsTo γ (Ici 0) U →
    (omegaSet γ).Nonempty → IsCompact (omegaSet γ) → omegaSet γ ⊆ U →
    {z ∈ omegaSet γ | F z = 0}.Finite →
    (∃ a, F a = 0 ∧ omegaSet γ = {a}) ∨
    (∃ c p, IsPeriodicOrbit F c p ∧ omegaSet γ = range c) ∨ IsConnectingLimitSet F (omegaSet γ)

/-- Excluding periodic orbits leaves both the equilibrium and connection alternatives. -/
theorem omegaSet_equilibrium_or_connections (hPB : PoincareBendixsonTrichotomy F U)
    (hγ : IsTrajectoryOn F γ (Ici 0)) (hu : MapsTo γ (Ici 0) U)
    (hne : (omegaSet γ).Nonempty) (hk : IsCompact (omegaSet γ)) (hsub : omegaSet γ ⊆ U)
    (hfin : {z ∈ omegaSet γ | F z = 0}.Finite)
    (hnp : ∀ c p, range c ⊆ U → ¬ IsPeriodicOrbit F c p) :
    (∃ a, F a = 0 ∧ omegaSet γ = {a}) ∨ IsConnectingLimitSet F (omegaSet γ) := by
  rcases hPB γ hγ hu hne hk hsub hfin with ha | ⟨c, p, hp, hc⟩ | hconn
  · exact Or.inl ha
  · exact (hnp c p (hc ▸ hsub) hp).elim
  · exact Or.inr hconn

/-- When the limit set also contains no homoclinic or heteroclinic orbit,
the finite-equilibrium classification reduces to a single equilibrium. -/
theorem omegaSet_singleton_of_no_connections (hPB : PoincareBendixsonTrichotomy F U)
    (hγ : IsTrajectoryOn F γ (Ici 0)) (hu : MapsTo γ (Ici 0) U)
    (hne : (omegaSet γ).Nonempty) (hk : IsCompact (omegaSet γ)) (hsub : omegaSet γ ⊆ U)
    (hfin : {z ∈ omegaSet γ | F z = 0}.Finite)
    (hnp : ∀ c p, range c ⊆ U → ¬ IsPeriodicOrbit F c p)
    (hnc : ∀ c, ¬ IsConnectionIn F (omegaSet γ) c) : ∃ a, F a = 0 ∧ omegaSet γ = {a} := by
  rcases omegaSet_equilibrium_or_connections hPB hγ hu hne hk hsub hfin hnp with ha | hconn
  · exact ha
  · obtain ⟨z, hz, hreg⟩ := hconn.2.1
    obtain ⟨c, hc, _⟩ := hconn.2.2 z hz hreg
    exact (hnc c hc).elim

end
end FormalChem.Dynamics.BendixsonDulac
