module

public import Chemlib.Electrochemistry.TafelKinetics
public import Mathlib.Analysis.Calculus.Deriv.Inverse
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Cell overpotential and steady one-dimensional transport

Anodic current is positive. The terminal voltage is the metal potential
relative to a reversible reference at the far side of the electrolyte.
Subtracting two half-cell potentials gives the metal-to-metal cell voltage.

## Physical scope

- **Dimensions and positivity**. The exchange current density `i0` (A m⁻²)
  and inverse thermal voltage `f` (V⁻¹) are positive, and the transfer coefficient
  lies in (0, 1). The diffusion layer and electrolyte have positive thicknesses
  `δ` and `L` (m). Each species has a positive diffusivity (m² s⁻¹) and bulk
  concentration (mol m⁻³). Conductivity (S m⁻¹) is continuous and positive on
  the closed slab. The potential and the Nernst scale are measured in volts.
- **Model choices**. A spatially uniform current density drives Ohmic conduction.
  The conductivity may vary with position, including through the local composition.
  Integrating the electric field gives the voltage drop without prescribing a
  conductivity law. Each species obeys steady Fick diffusion. Flux is positive
  for consumption at the electrode. For one Faradaic reaction, the total current
  fixes all fluxes through the electron number `n`, Faraday constant `F` (C mol⁻¹)
  and signed stoichiometric coefficients `ν`. Positive coefficients denote
  products of oxidation. The same coefficients weight the logarithms of the
  activities in the equilibrium potential. Concentrations are expressed relative
  to a fixed unit reference for this ideal-solution law. The prescribed-flux
  results also apply when the fluxes are specified independently of the current.
- **Validity window**. The two-branch Butler–Volmer law has a global inverse
  for fixed kinetic parameters. At small positive currents the activation
  resistance approaches `(i0 * f)⁻¹`. At large anodic currents the Tafel
  asymptote implies that any fixed positive Ohmic resistance eventually
  dominates activation. These comparisons concern a fixed resistance and
  impose no mass-transport constraint on the current.
- **Failure modes**. At or above a species' limiting consumption flux its
  surface concentration is nonpositive and the Nernst interpretation fails.
  Zero conductivity invalidates the local field law. The Faradaic coupling
  excludes parallel reactions and double-layer charging. Marginal balance
  requires an interior minimum with current free to vary in a neighborhood.

## Physical Scope
- Quantities use the units and types declared by this module.
- Positivity and regularity hypotheses mark its admissible regime.
- Equations follow the stated coordinates and constitutive conventions.
- Results cover the finite or asymptotic regime in their hypotheses.
- Behavior outside those hypotheses is not inferred by these results.
-/

@[expose] public section

namespace FormalChem.Electrochemistry.OverpotentialDecomposition

noncomputable section
open Filter Topology Chemlib.Electrochemistry.TafelKinetics

/-- Exchange current, transfer coefficient and inverse thermal voltage. -/
structure Kinetics where
  /-- Exchange current density. -/
  i0 : ℝ
  /-- Charge transfer coefficient. -/
  alpha : ℝ
  /-- Inverse thermal voltage factor. -/
  f : ℝ
  i0_pos : 0 < i0
  alpha_pos : 0 < alpha
  alpha_lt_one : alpha < 1
  f_pos : 0 < f

open Chemlib.Electrochemistry (bvCurrent)

private def current (K : Kinetics) := bvCurrent K.i0 K.alpha K.f

private theorem current_zero (K : Kinetics) : current K 0 = 0 := by
  simp [current, bvCurrent, Chemlib.Electrochemistry.bvForward, Chemlib.Electrochemistry.bvReverse]

private def currentIso (K : Kinetics) : ℝ ≃o ℝ := by
  let p := K.alpha * K.f
  let q := -(1 - K.alpha) * K.f
  have hp : 0 < p := mul_pos K.alpha_pos K.f_pos
  have hq : q < 0 := mul_neg_of_neg_of_pos (by linarith [K.alpha_lt_one]) K.f_pos
  apply StrictMono.orderIsoOfSurjective (current K)
  · intro x y h
    exact sub_lt_sub (mul_lt_mul_of_pos_left
      (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left h hp)) K.i0_pos)
      (reverse_branch_strictAnti_overpotential K.i0_pos K.alpha_lt_one K.f_pos h)
  · have hc : Continuous (current K) := by
      unfold current bvCurrent Chemlib.Electrochemistry.bvForward Chemlib.Electrochemistry.bvReverse
      fun_prop
    apply hc.surjective
    · have hf := (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hp)).const_mul_atTop
        K.i0_pos
      have hr := (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg hq)).const_mul K.i0
      exact (show Tendsto (fun x : ℝ => K.i0 * Real.exp (p*x) - K.i0 * Real.exp (q*x))
        atTop atTop by simpa [Function.comp_def, sub_eq_add_neg] using hf.atTop_add hr.neg)
    · have hf := (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot hp)).const_mul K.i0
      have hr := (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atBot_of_neg
          hq)).const_mul_atTop K.i0_pos
      exact (show Tendsto (fun x : ℝ => K.i0 * Real.exp (p*x) - K.i0 * Real.exp (q*x))
        atBot atBot by
            simpa [Function.comp_def, sub_eq_add_neg] using hf.add_atBot
              (tendsto_neg_atTop_atBot.comp hr))

/-- Activation voltage is obtained by inverting the measured net current law. -/
@[no_expose] def activation (K : Kinetics) (i : ℝ) : ℝ := (currentIso K).symm i

/-- Activation overpotential inverts the kinetic current relation. -/
theorem activation_inverse (K : Kinetics) (i eta : ℝ) :
    bvCurrent K.i0 K.alpha K.f (activation K i) = i ∧
      activation K (bvCurrent K.i0 K.alpha K.f eta) = eta :=
  ⟨(currentIso K).apply_symm_apply i, (currentIso K).symm_apply_apply eta⟩

private theorem activation_zero (K : Kinetics) : activation K 0 = 0 := by
  have h : activation K (current K 0) = 0 := (activation_inverse K 0 0).2
  rwa [current_zero] at h

/-- Characterization of nonnegative activation overpotential. -/
theorem activation_nonneg_iff (K : Kinetics) (i : ℝ) : 0 ≤ activation K i ↔ 0 ≤ i := by
  calc
    0 ≤ activation K i ↔ activation K 0 ≤ activation K i := by rw [activation_zero]
    _ ↔ 0 ≤ i := (currentIso K).symm.le_iff_le

/-- Local equilibrium potential at dimensionless product activity a. -/
def equilibrium (standard scale a : ℝ) := standard + scale * Real.log a

/-- The concentration drop equals a logarithmic activity ratio. -/
theorem concentration_drop_eq_log_ratio (standard scale : ℝ) {surface bulk : ℝ}
    (hs : 0 < surface) (hb : 0 < bulk) :
    equilibrium standard scale surface - equilibrium standard scale bulk =
      scale * Real.log (surface / bulk) := by
  rw [equilibrium, equilibrium, Real.log_div hs.ne' hb.ne']
  ring

/-- Integrating a constant field across the slab gives a linear drop. -/
theorem ohmic_drop_linear {i length conductivity near far : ℝ}
    (hl : 0 < length) (hc : 0 < conductivity)
    (hflux : i = conductivity * ((near - far) / length)) :
    near - far = i * (length / conductivity) := by
  rw [hflux]
  field_simp

/-- Terminal voltage and the reversible bulk voltage are independently measured.
The two local constitutive laws determine the intervening drops. -/
theorem voltage_decomposition (K : Kinetics)
    {i metal near far standard scale surface bulk length conductivity : ℝ}
    (hs : 0 < surface) (hb : 0 < bulk) (hl : 0 < length) (hc : 0 < conductivity)
    (hkin : bvCurrent K.i0 K.alpha K.f
      (metal - near - equilibrium standard scale surface) = i)
    (hflux : i = conductivity * ((near - far) / length)) :
    metal - far = equilibrium standard scale bulk + activation K i +
      scale * Real.log (surface / bulk) + i * (length / conductivity) := by
  have ha := (activation_inverse K i (metal - near - equilibrium standard scale surface)).2
  rw [hkin] at ha
  linarith [concentration_drop_eq_log_ratio standard scale hs hb, ohmic_drop_linear hl hc hflux]

/-- The coordinate runs from the electrode to the bulk. With `c' = flux / D`,
`c 0 = bulk - flux * δ / D`. Positive flux means surface consumption and negative
flux means surface enrichment. -/
structure SteadyDiffusionLayer (D δ bulk flux : ℝ) (c : ℝ → ℝ) : Prop where
  continuous : ContinuousOn c (Set.Icc 0 δ)
  bulk_boundary : c δ = bulk
  fick_ode : ∀ x ∈ Set.Ioo 0 δ, HasDerivAt c (flux / D) x

/-- Flux at which the surface concentration vanishes. -/
def limitingFlux (D bulk δ : ℝ) : ℝ := D * bulk / δ

/-- Ohm's law in a slab of uniform conductivity with current directed towards `L`. -/
structure OhmicPotentialProfile (i κ L : ℝ) (φ : ℝ → ℝ) : Prop where
  continuous : ContinuousOn φ (Set.Icc 0 L)
  ohm_ode : ∀ x ∈ Set.Ioo 0 L, HasDerivAt φ (-i / κ) x

/-- The affine potential has the signed slope used in the uniform Ohmic law. -/
theorem hasDerivAt_linear_neg_div (φ₀ i κ x : ℝ) :
    HasDerivAt (fun y => φ₀ - (i / κ) * y) (-i / κ) x := by
  rw [neg_div]
  simpa only [mul_one] using ((hasDerivAt_id' x).const_mul (i / κ)).const_sub φ₀

/-- Local Ohm's law for a continuous positive conductivity on the slab.
Only the interior derivative of the potential is prescribed. -/
structure VariableOhmicPotentialProfile (i : ℝ) (κ : ℝ → ℝ) (L : ℝ) (φ : ℝ → ℝ) : Prop where
  continuous : ContinuousOn φ (Set.Icc 0 L)
  conductivity_continuous : ContinuousOn κ (Set.Icc 0 L)
  conductivity_pos : ∀ x ∈ Set.Icc 0 L, 0 < κ x
  ohm_ode : ∀ x ∈ Set.Ioo 0 L, HasDerivAt φ (-i / κ x) x

/-- A linearly increasing conductivity gives a logarithmic potential at unit current. -/
theorem variableOhmicPotentialProfile_example :
    VariableOhmicPotentialProfile 1 (fun x => 1 + x) 1 (fun x => -Real.log (1 + x)) := by
  have hp : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < 1 + x := fun _ hx => add_pos_of_pos_of_nonneg one_pos hx.1
  have hc : ContinuousOn (fun x => 1 + x) (Set.Icc (0 : ℝ) 1) := by fun_prop
  refine ⟨(hc.log fun x hx => (hp x hx).ne').neg, hc, hp, ?_⟩
  intro x hx
  rw [neg_div]
  exact (((hasDerivAt_id' x).const_add 1).log
    (hp x (Set.Ioo_subset_Icc_self hx)).ne').neg

/-- A uniform slab is a special case of the local conductivity law. -/
theorem OhmicPotentialProfile.toVariable {i κ L : ℝ} {φ : ℝ → ℝ}
    (h : OhmicPotentialProfile i κ L φ) (hκ : 0 < κ) :
    VariableOhmicPotentialProfile i (fun _ => κ) L φ :=
  ⟨h.continuous, continuousOn_const, fun _ _ => hκ, h.ohm_ode⟩

/-- Integrate the signed field from the electrode to the far boundary. -/
theorem ohmic_drop_eq_integral {i L : ℝ} {κ φ : ℝ → ℝ}
    (hL : 0 < L) (h : VariableOhmicPotentialProfile i κ L φ) :
    φ 0 - φ L = ∫ x in (0 : ℝ)..L, i / κ x := by
  have hc : ContinuousOn (fun x => -i / κ x) (Set.Icc 0 L) :=
    continuousOn_const.div h.conductivity_continuous fun x hx => (h.conductivity_pos x hx).ne'
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hL.le h.continuous
    h.ohm_ode (hc.intervalIntegrable_of_Icc hL.le)
  simp only [neg_div, intervalIntegral.integral_neg] at he
  rw [← neg_sub, ← he, neg_neg]

private theorem uniform_field_integral (i κ L : ℝ) :
    (∫ _x in (0 : ℝ)..L, i / κ) = i * (L / κ) := by
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  ring

/-- The potential profile gives the ohmic voltage drop. -/
theorem ohmic_drop_of_potentialProfile {i κ L : ℝ} {φ : ℝ → ℝ}
    (hκ : 0 < κ) (hL : 0 < L) (h : OhmicPotentialProfile i κ L φ) :
    φ 0 - φ L = i * (L / κ) :=
  (ohmic_drop_eq_integral hL (h.toVariable hκ)).trans (uniform_field_integral i κ L)

private theorem endpoint_difference {u : ℝ → ℝ} {L d : ℝ} (hL : 0 < L)
    (hc : ContinuousOn u (Set.Icc 0 L)) (hd : ∀ x ∈ Set.Ioo 0 L, HasDerivAt u d x) :
    u L - u 0 = d * L := by
  obtain ⟨_, _, he⟩ := exists_hasDerivAt_eq_slope u (fun _ => d) hL hc hd
  rw [sub_zero, eq_div_iff hL.ne'] at he
  exact he.symm

section ProductTransport

variable {ι : Type*} {D bulk flux ν : ι → ℝ} {δ i L metal standard scale : ℝ}
  {c : ι → ℝ → ℝ} {κ φ : ℝ → ℝ}

/-- Each species has its own diffusivity and limiting flux in a common layer. -/
theorem diffusionLayers_surface_eq (hD : ∀ j, 0 < D j) (hδ : 0 < δ)
    (hb : ∀ j, 0 < bulk j) (hd : ∀ j, SteadyDiffusionLayer (D j) δ (bulk j) (flux j) (c j))
    (j : ι) :
    c j 0 = bulk j * (1 - flux j / limitingFlux (D j) (bulk j) δ) := by
  have he := endpoint_difference hδ (hd j).continuous (hd j).fick_ode
  rw [(hd j).bulk_boundary] at he
  rw [← sub_sub_cancel (bulk j) (c j 0), he, limitingFlux]
  field_simp [(hD j).ne', (hb j).ne']

/-- Ideal equilibrium potential with the contributions of fixed activities
absorbed into `standard`. The coefficients refer to the oxidation direction. -/
def multiProductEquilibrium [Fintype ι] (standard scale : ℝ) (ν a : ι → ℝ) : ℝ :=
  standard + scale * ∑ j, ν j * Real.log (a j)

/-- Below each limiting flux, the surface activities are positive and the Nernst
shift is a stoichiometrically weighted sum of logarithmic concentration ratios. -/
theorem concentration_overpotential_of_diffusionLayers [Fintype ι] (standard scale : ℝ)
    (ν : ι → ℝ) (hD : ∀ j, 0 < D j) (hδ : 0 < δ) (hb : ∀ j, 0 < bulk j)
    (hd : ∀ j, SteadyDiffusionLayer (D j) δ (bulk j) (flux j) (c j))
    (hf : ∀ j, flux j < limitingFlux (D j) (bulk j) δ) :
    (∀ j, 0 < c j 0) ∧
      multiProductEquilibrium standard scale ν (fun j => c j 0) -
        multiProductEquilibrium standard scale ν bulk =
      scale * ∑ j, ν j * Real.log (1 - flux j / limitingFlux (D j) (bulk j) δ) := by
  have hs (j : ι) : 0 < c j 0 := by
    have hlim : 0 < limitingFlux (D j) (bulk j) δ := div_pos (mul_pos (hD j) (hb j)) hδ
    rw [diffusionLayers_surface_eq hD hδ hb hd j]
    exact mul_pos (hb j) (sub_pos.mpr ((div_lt_one hlim).mpr (hf j)))
  refine ⟨hs, ?_⟩
  rw [multiProductEquilibrium, multiProductEquilibrium, add_sub_add_left_eq_sub,
    ← mul_sub, ← Finset.sum_sub_distrib]
  refine congrArg (scale * ·) (Finset.sum_congr rfl fun j _ => ?_)
  rw [← mul_sub, ← Real.log_div (hs j).ne' (hb j).ne', diffusionLayers_surface_eq hD hδ hb hd j,
    mul_div_cancel_left₀ _ (hb j).ne']

/-- Terminal voltage for independently prescribed species fluxes and a
spatially varying conductivity. The current law uses the surface activities. -/
theorem voltage_decomposition_of_multiProduct_transport [Fintype ι] (K : Kinetics)
    (hD : ∀ j, 0 < D j) (hδ : 0 < δ) (hb : ∀ j, 0 < bulk j) (hL : 0 < L)
    (hd : ∀ j, SteadyDiffusionLayer (D j) δ (bulk j) (flux j) (c j))
    (hf : ∀ j, flux j < limitingFlux (D j) (bulk j) δ)
    (ho : VariableOhmicPotentialProfile i κ L φ)
    (hkin : bvCurrent K.i0 K.alpha K.f
      (metal - φ 0 - multiProductEquilibrium standard scale ν (fun j => c j 0)) = i) :
    metal - φ L = multiProductEquilibrium standard scale ν bulk + activation K i +
      scale * (∑ j, ν j * Real.log (1 - flux j / limitingFlux (D j) (bulk j) δ)) +
      ∫ x in (0 : ℝ)..L, i / κ x := by
  have ha := (activation_inverse K i
    (metal - φ 0 - multiProductEquilibrium standard scale ν (fun j => c j 0))).2
  rw [hkin] at ha
  have hc := (concentration_overpotential_of_diffusionLayers standard scale ν hD hδ hb hd hf).2
  linarith [ohmic_drop_eq_integral hL ho]

/-- A single interfacial reaction drives every species in the layer. The total
current density `i` corresponds to a reaction rate per area of `i / (n * F)`.
The inward flux of an oxidation product is negative for anodic current. -/
structure FaradaicDiffusionLayer (i n F δ : ℝ) (ν D bulk flux : ι → ℝ)
    (c : ι → ℝ → ℝ) : Prop where
  electrons_pos : 0 < n
  faraday_pos : 0 < F
  thickness_pos : 0 < δ
  diffusivity_pos : ∀ j, 0 < D j
  bulk_pos : ∀ j, 0 < bulk j
  layer : ∀ j, SteadyDiffusionLayer (D j) δ (bulk j) (flux j) (c j)
  faraday : ∀ j, n * F * flux j = -(ν j * i)

/-- Two products form in a two-to-one ratio at unit reaction rate in normalized units. -/
theorem faradaicDiffusionLayer_example :
    FaradaicDiffusionLayer 1 1 1 1 (fun b : Bool => if b then 2 else 1)
      (fun _ => 1) (fun _ => 1) (fun b => -(if b then 2 else 1))
      (fun b x => 1 + (if b then 2 else 1) * (1 - x)) := by
  refine ⟨one_pos, one_pos, one_pos, fun _ => one_pos, fun _ => one_pos, ?_, by simp⟩
  intro b
  refine ⟨by fun_prop, by simp, ?_⟩
  intro x _
  simpa using ((((hasDerivAt_id' x).const_sub 1).const_mul
    (if b then (2 : ℝ) else 1)).const_add 1)

variable {n F : ℝ}

/-- Solving the charge balance fixes each signed molar flux. -/
theorem FaradaicDiffusionLayer.flux_eq (h : FaradaicDiffusionLayer i n F δ ν D bulk flux c)
    (j : ι) : flux j = -(ν j * i / (n * F)) := by
  rw [← neg_div, eq_div_iff (mul_pos h.electrons_pos h.faraday_pos).ne', mul_comm, h.faraday]

/-- The common current fixes every surface concentration, including at depletion. -/
theorem FaradaicDiffusionLayer.surface_eq (h : FaradaicDiffusionLayer i n F δ ν D bulk flux c)
    (j : ι) :
    c j 0 = bulk j * (1 + (ν j * i / (n * F)) / limitingFlux (D j) (bulk j) δ) := by
  rw [diffusionLayers_surface_eq h.diffusivity_pos h.thickness_pos h.bulk_pos h.layer j,
    h.flux_eq, neg_div, sub_neg_eq_add]

/-- The same stoichiometry determines the surface enrichment and the Nernst
weights. Each consumption rate must lie below its own diffusion limit. -/
theorem voltage_decomposition_of_faraday_transport [Fintype ι] (K : Kinetics)
    (hd : FaradaicDiffusionLayer i n F δ ν D bulk flux c)
    (hf : ∀ j, -(ν j * i / (n * F)) < limitingFlux (D j) (bulk j) δ)
    (hL : 0 < L) (ho : VariableOhmicPotentialProfile i κ L φ)
    (hkin : bvCurrent K.i0 K.alpha K.f
      (metal - φ 0 - multiProductEquilibrium standard scale ν (fun j => c j 0)) = i) :
    metal - φ L = multiProductEquilibrium standard scale ν bulk + activation K i +
      scale * (∑ j, ν j * Real.log (1 + (ν j * i / (n * F)) / limitingFlux (D j) (bulk j) δ)) +
      ∫ x in (0 : ℝ)..L, i / κ x := by
  have hlim (j : ι) : flux j < limitingFlux (D j) (bulk j) δ := by
    rw [hd.flux_eq]
    exact hf j
  simpa only [hd.flux_eq, neg_div, sub_neg_eq_add] using
    voltage_decomposition_of_multiProduct_transport K hd.diffusivity_pos hd.thickness_pos
      hd.bulk_pos hL hd.layer hlim ho hkin

end ProductTransport

/-- The diffusion layer fixes the surface concentration. -/
theorem diffusionLayer_surface_eq {D δ bulk flux : ℝ} {c : ℝ → ℝ}
    (hD : 0 < D) (hδ : 0 < δ) (hb : 0 < bulk) (h : SteadyDiffusionLayer D δ bulk flux c) :
    c 0 = bulk * (1 - flux / limitingFlux D bulk δ) :=
  diffusionLayers_surface_eq (D := fun _ : Unit => D) (bulk := fun _ => bulk)
    (flux := fun _ => flux) (c := fun _ => c) (fun _ => hD) hδ (fun _ => hb) (fun _ => h) ()

/-- Diffusion determines the concentration overpotential. -/
theorem concentration_overpotential_of_diffusionLayer (standard scale : ℝ)
    {D δ bulk flux : ℝ} {c : ℝ → ℝ} (hD : 0 < D) (hδ : 0 < δ) (hb : 0 < bulk)
    (h : SteadyDiffusionLayer D δ bulk flux c) (hf : flux < limitingFlux D bulk δ) :
    0 < c 0 ∧ equilibrium standard scale (c 0) - equilibrium standard scale bulk =
      scale * Real.log (1 - flux / limitingFlux D bulk δ) := by
  simpa [multiProductEquilibrium, equilibrium] using
    concentration_overpotential_of_diffusionLayers (D := fun _ : Unit => D)
      (bulk := fun _ => bulk) (flux := fun _ => flux) (c := fun _ => c)
      standard scale (fun _ => 1) (fun _ => hD) hδ (fun _ => hb) (fun _ => h) (fun _ => hf)

/-- One product with unit coefficient and uniform conductivity. Here the flux
and current remain independent inputs. -/
theorem voltage_decomposition_of_transport (K : Kinetics)
    {D δ bulk flux i κ L metal standard scale : ℝ} {c φ : ℝ → ℝ}
    (hD : 0 < D) (hδ : 0 < δ) (hb : 0 < bulk) (hκ : 0 < κ) (hL : 0 < L)
    (hd : SteadyDiffusionLayer D δ bulk flux c) (hf : flux < limitingFlux D bulk δ)
    (ho : OhmicPotentialProfile i κ L φ)
    (hkin : bvCurrent K.i0 K.alpha K.f
      (metal - φ 0 - equilibrium standard scale (c 0)) = i) :
    metal - φ L = equilibrium standard scale bulk + activation K i +
      scale * Real.log (1 - flux / limitingFlux D bulk δ) + i * (L / κ) := by
  simpa only [multiProductEquilibrium, equilibrium, Fintype.sum_unique, one_mul,
    uniform_field_integral] using
    voltage_decomposition_of_multiProduct_transport (D := fun _ : Unit => D)
      (bulk := fun _ => bulk) (flux := fun _ => flux) (c := fun _ => c) (ν := fun _ => 1)
      (standard := standard) (scale := scale) (metal := metal) K (fun _ => hD) hδ
      (fun _ => hb) hL (fun _ => hd) (fun _ => hf) (ho.toVariable hκ)
      (by simpa [multiProductEquilibrium, equilibrium] using hkin)

/-- With one product per reaction and constant conductivity, the concentration
term depends only on the current and the transport parameters. -/
theorem voltage_decomposition_of_singleProduct_faraday_transport (K : Kinetics)
    {D δ bulk flux i n F κ L metal standard scale : ℝ} {c φ : ℝ → ℝ}
    (hD : 0 < D) (hδ : 0 < δ) (hb : 0 < bulk) (hκ : 0 < κ) (hL : 0 < L)
    (hn : 0 < n) (hF : 0 < F) (hd : SteadyDiffusionLayer D δ bulk flux c)
    (hfaraday : n * F * flux = -i) (hf : -(i / (n * F)) < limitingFlux D bulk δ)
    (ho : OhmicPotentialProfile i κ L φ)
    (hkin : bvCurrent K.i0 K.alpha K.f
      (metal - φ 0 - equilibrium standard scale (c 0)) = i) :
    metal - φ L = equilibrium standard scale bulk + activation K i +
      scale * Real.log (1 + (i / (n * F)) / limitingFlux D bulk δ) + i * (L / κ) := by
  have layer : FaradaicDiffusionLayer i n F δ (fun _ : Unit => 1)
      (fun _ => D) (fun _ => bulk) (fun _ => flux) (fun _ => c) :=
    ⟨hn, hF, hδ, fun _ => hD, fun _ => hb, fun _ => hd, by simp [hfaraday]⟩
  simpa only [multiProductEquilibrium, equilibrium, Fintype.sum_unique, one_mul,
    uniform_field_integral] using
    voltage_decomposition_of_faraday_transport (standard := standard) (scale := scale)
      (metal := metal) K layer (fun _ => by simpa only [one_mul] using hf) hL (ho.toVariable hκ)
      (by simpa [multiProductEquilibrium, equilibrium] using hkin)

/-- The driven voltage losses are nonnegative. -/
theorem driven_losses_nonneg (K : Kinetics) {i scale surface bulk R : ℝ}
    (hi : 0 ≤ i) (hb : 0 < bulk) (hs : bulk ≤ surface) (hbScale : 0 ≤ scale) (hR : 0 ≤ R) :
    0 ≤ activation K i ∧ 0 ≤ scale * Real.log (surface / bulk) ∧ 0 ≤ i * R :=
  ⟨(activation_nonneg_iff K i).2 hi,
    mul_nonneg hbScale (Real.log_nonneg ((one_le_div hb).2 hs)), mul_nonneg hi hR⟩

/-- Reversing the current and depleting the surface gives three signed drops. -/
private theorem reverse_losses_nonpos (K : Kinetics) {i scale surface bulk R : ℝ}
    (hi : i ≤ 0) (hs : 0 < surface) (hb : surface ≤ bulk) (hbScale : 0 ≤ scale) (hR : 0 ≤ R) :
    activation K i ≤ 0 ∧ scale * Real.log (surface / bulk) ≤ 0 ∧ i * R ≤ 0 := by
  have ha : activation K i ≤ activation K 0 := (currentIso K).symm.monotone hi
  rw [activation_zero] at ha
  exact ⟨ha, mul_nonpos_of_nonneg_of_nonpos hbScale
    (Real.log_nonpos (div_nonneg hs.le (hs.trans_le hb).le) ((div_le_one (hs.trans_le hb)).2 hb)),
    mul_nonpos_of_nonpos_of_nonneg hi hR⟩

/-- For two active electrodes the same series current enters one interface
and leaves the other. Subtracting the two half-cell potentials gives the cell
voltage. Product enrichment at the anode and depletion at the cathode make
each cell-level loss nonnegative in the positive drive convention. In the
opposite terminal polarity, the delivered voltage falls below or equals its
open-circuit value. -/
theorem driven_cell_voltage_decomposition (anode cathode : Kinetics)
    {i metalA metalC solutionA solutionC standardA standardC scaleA scaleC
      surfaceA surfaceC bulkA bulkC length conductivity : ℝ}
    (hi : 0 ≤ i) (hbA : 0 < bulkA) (hsA : bulkA ≤ surfaceA)
    (hsC : 0 < surfaceC) (hbC : surfaceC ≤ bulkC)
    (hscaleA : 0 ≤ scaleA) (hscaleC : 0 ≤ scaleC)
    (hl : 0 < length) (hc : 0 < conductivity)
    (hanode : bvCurrent anode.i0 anode.alpha anode.f
      (metalA - solutionA - equilibrium standardA scaleA surfaceA) = i)
    (hcathode : bvCurrent cathode.i0 cathode.alpha cathode.f
      (metalC - solutionC - equilibrium standardC scaleC surfaceC) = -i)
    (hflux : i = conductivity * ((solutionA - solutionC) / length)) :
    let eqCell := equilibrium standardA scaleA bulkA - equilibrium standardC scaleC bulkC
    let act := activation anode i - activation cathode (-i)
    let conc := scaleA * Real.log (surfaceA / bulkA) - scaleC * Real.log (surfaceC / bulkC)
    metalA - metalC = eqCell + act + conc + i * (length / conductivity) ∧
      0 ≤ act ∧ 0 ≤ conc ∧ 0 ≤ i * (length / conductivity) ∧
      metalC - metalA = -eqCell - act - conc - i * (length / conductivity) ∧
      metalC - metalA ≤ -eqCell := by
  dsimp only
  have hA := voltage_decomposition anode (hbA.trans_le hsA) hbA hl hc hanode hflux
  have hC := (activation_inverse cathode (-i)
    (metalC - solutionC - equilibrium standardC scaleC surfaceC)).2
  rw [hcathode] at hC
  have hR := (div_pos hl hc).le
  obtain ⟨ha, hca, hr⟩ := driven_losses_nonneg anode hi hbA hsA hscaleA hR
  obtain ⟨hc', hcc, _⟩ := reverse_losses_nonpos cathode (neg_nonpos.mpr hi) hsC hbC hscaleC hR
  have hN := concentration_drop_eq_log_ratio standardC scaleC hsC (hsC.trans_le hbC)
  exact ⟨by linarith, sub_nonneg.mpr (hc'.trans ha), sub_nonneg.mpr (hcc.trans hca), hr,
    by linarith, by linarith⟩

/-- An interior optimum balances marginal losses. -/
theorem interior_min_marginal_balance {a c : ℝ → ℝ} {R i : ℝ}
    (ha : DifferentiableAt ℝ a i) (hc : DifferentiableAt ℝ c i)
    (hm : IsLocalMin (fun j => a j + c j + j * R) i) :
    deriv a i = -deriv c i - R := by
  have hd := hm.hasDerivAt_eq_zero
    ((ha.hasDerivAt.add hc.hasDerivAt).add ((hasDerivAt_id i).mul_const R))
  linarith

private def differentialConductance (K : Kinetics) (eta : ℝ) : ℝ :=
  Chemlib.Electrochemistry.bvForward K.i0 K.alpha K.f eta * (K.alpha * K.f) +
    Chemlib.Electrochemistry.bvReverse K.i0 K.alpha K.f eta * ((1 - K.alpha) * K.f)

private theorem conductance_pos (K : Kinetics) (eta : ℝ) : 0 < differentialConductance K eta :=
  add_pos (mul_pos (Chemlib.Electrochemistry.bvForward_pos K.i0_pos _ _ _)
      (mul_pos K.alpha_pos K.f_pos))
    (mul_pos (Chemlib.Electrochemistry.bvReverse_pos K.i0_pos _ _ _) (mul_pos
        (sub_pos.mpr K.alpha_lt_one) K.f_pos))

private theorem activation_derivative (K : Kinetics) (i : ℝ) :
    HasDerivAt (activation K) (differentialConductance K (activation K i))⁻¹ i := by
  let eta := activation K i
  have branch (s : ℝ) : HasDerivAt (fun x : ℝ => K.i0 * Real.exp (s * x))
      (K.i0 * Real.exp (s * eta) * s) eta := by
    simpa [mul_assoc] using ((((hasDerivAt_id eta).const_mul s).exp).const_mul K.i0)
  have hj : HasDerivAt (current K) (differentialConductance K eta) eta := by
    convert (branch (K.alpha * K.f)).sub (branch (-(1 - K.alpha) * K.f)) using 1
    · rfl
    · unfold differentialConductance Chemlib.Electrochemistry.bvForward
        Chemlib.Electrochemistry.bvReverse
      ring
  exact HasDerivAt.of_local_left_inverse (currentIso K).symm.continuous.continuousAt hj
    (conductance_pos K eta).ne' (.of_forall fun j => (activation_inverse K j 0).1)

private theorem activation_derivative_zero (K : Kinetics) :
    HasDerivAt (activation K) (K.i0 * K.f)⁻¹ 0 := by
  have h := activation_derivative K 0
  rw [activation_zero] at h
  convert h using 1
  simp [differentialConductance, Chemlib.Electrochemistry.bvForward,
      Chemlib.Electrochemistry.bvReverse]
  ring

/-- The passive cell with constant composition minimizes its loss at zero on
the nonnegative half-line. Every prescribed current is a minimum on its
singleton feasible set, even though the derivative is strictly positive. -/
theorem constrained_min_counterexample (K : Kinetics) {R : ℝ} (hR : 0 < R) (j : ℝ) :
    IsMinOn (fun i => activation K i + i * R) (Set.Ici 0) 0 ∧
    IsMinOn (fun i => activation K i + i * R) ({j} : Set ℝ) j ∧
    0 < deriv (fun i => activation K i + i * R) j := by
  refine ⟨isMinOn_iff.mpr (fun i hi => ?_), isMinOn_iff.mpr (fun i hi => ?_), ?_⟩
  · simpa [activation_zero] using add_nonneg ((activation_nonneg_iff K i).2 hi)
      (mul_nonneg hi hR.le)
  · obtain rfl := Set.mem_singleton_iff.mp hi
    exact le_rfl
  · have hd : HasDerivAt (fun i => activation K i + i * R)
        ((differentialConductance K (activation K j))⁻¹ + 1 * R) j :=
      (activation_derivative K j).add ((hasDerivAt_id j).mul_const R)
    rw [hd.deriv, one_mul]
    exact add_pos (inv_pos.mpr (conductance_pos K _)) hR

/-- The low-current activation slope follows from the kinetic response. -/
theorem low_current_activation_slope (K : Kinetics) :
    Tendsto (fun i => activation K i / i) (𝓝[>] 0) (𝓝 (K.i0 * K.f)⁻¹) := by
  simpa [activation_zero, div_eq_inv_mul] using (activation_derivative_zero
      K).tendsto_slope_zero_right

/-- Criterion for activation losses to dominate at low current. -/
theorem low_current_activation_dominates (K : Kinetics) {R : ℝ} (h : R < (K.i0 * K.f)⁻¹) :
    ∀ᶠ i in 𝓝[>] 0, i * R < activation K i := by
  filter_upwards [(low_current_activation_slope K) (lt_mem_nhds h),
    self_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0)] with i hi hp
  simpa [mul_comm] using (lt_div_iff₀ hp).mp hi

/-- Criterion for ohmic losses to dominate at low current. -/
theorem low_current_ohmic_dominates (K : Kinetics) {R : ℝ} (h : (K.i0 * K.f)⁻¹ < R) :
    ∀ᶠ i in 𝓝[>] 0, activation K i < i * R := by
  filter_upwards [(low_current_activation_slope K) (gt_mem_nhds h),
    self_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0)] with i hi hp
  simpa [mul_comm] using (div_lt_iff₀ hp).mp hi

/-- Inverting the full current law gives the Tafel voltage with an absolute
error tending to zero. The argument of the logarithm is dimensionless. -/
theorem high_current_tafel_limit (K : Kinetics) :
    Tendsto (fun i => activation K i - Real.log (i / K.i0) / (K.alpha * K.f)) atTop (𝓝 0) := by
  have ht := (bvCurrent_ratio_tendsto_one (alpha := K.alpha) K.i0_pos K.f_pos).comp
    (currentIso K).symm.tendsto_atTop
  have hratio : Tendsto (fun i => i / Chemlib.Electrochemistry.bvForward K.i0 K.alpha K.f
      (activation K i)) atTop (𝓝 1) := by
    convert ht using 1
    funext i
    exact congrArg (fun j => j / Chemlib.Electrochemistry.bvForward K.i0 K.alpha K.f
        (activation K i))
      (activation_inverse K i 0).1.symm
  have hlog := (hratio.log one_ne_zero).neg.div_const (K.alpha * K.f)
  simp only [Real.log_one, neg_zero, zero_div] at hlog
  apply hlog.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with i hi
  rw [Real.log_div hi.ne' (Chemlib.Electrochemistry.bvForward_pos K.i0_pos _ _ _).ne',
      Chemlib.Electrochemistry.bvForward,
    Real.log_mul K.i0_pos.ne' (Real.exp_ne_zero _), Real.log_exp, Real.log_div hi.ne' K.i0_pos.ne']
  field_simp [K.alpha_pos.ne', K.f_pos.ne']
  ring

/-- The activation to ohmic loss ratio vanishes at high current. -/
theorem high_current_activation_to_ohmic_ratio (K : Kinetics) {R : ℝ} (hR : 0 < R) :
    Tendsto (fun i => activation K i / (i * R)) atTop (𝓝 0) := by
  have he := (high_current_tafel_limit K).div_atTop (tendsto_id.atTop_mul_const hR)
  have hl : Tendsto (fun i : ℝ => Real.log i / (i * R)) atTop (𝓝 0) := by
    simpa [mul_comm] using Real.tendsto_pow_log_div_mul_add_atTop R 0 1 hR.ne'
  have hc := (tendsto_const_nhds (x := Real.log K.i0)).div_atTop (tendsto_id.atTop_mul_const hR)
  have h := he.add ((hl.sub hc).div_const (K.alpha * K.f))
  simp only [sub_zero, zero_div, add_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with i hi
  simp only [Real.log_div hi.ne' K.i0_pos.ne', id_eq]
  ring

/-- Ohmic losses eventually dominate at high current. -/
theorem high_current_ohmic_dominates (K : Kinetics) {R : ℝ} (hR : 0 < R) :
    ∀ᶠ i in atTop, activation K i < i * R := by
  have h : ∀ᶠ i : ℝ in atTop, activation K i / (i * R) < 1 :=
    (high_current_activation_to_ohmic_ratio K hR) (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))
  filter_upwards [h, eventually_gt_atTop (0 : ℝ)] with i hi hp
  simpa only [one_mul] using (div_lt_iff₀ (mul_pos hp hR)).mp hi

end

end FormalChem.Electrochemistry.OverpotentialDecomposition
