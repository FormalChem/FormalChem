import Chemlib.Electrochemistry.TafelKinetics
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Cell overpotential in a lumped one-dimensional model

Current is signed positive for the anodic branch. Terminal voltage is measured
from the metal to a reversible reference on the far side of the electrolyte.
Pairing two such electrode potentials gives the metal-to-metal cell voltage.
The interfacial and electrolyte voltage drops telescope in this convention.
The surface activity is that of an oxidation product, with other activities
fixed. Geometry, conductivity and kinetic parameters are independent of current.

The low-current comparison uses both Butler-Volmer branches. The high-current
comparison concerns activation and ohmic losses in the kinetic law, with no
limiting current imposed. A stationarity condition in current requires current
to be a free variable in a neighborhood of the operating point.

## ModelAssumptions

- **Dimensions and positivity**: Inherited from `Kinetics`: exchange current density `i0` (`A·m⁻²`, `i0_pos : 0 < i0`), anodic transfer coefficient `alpha` (dimensionless, `alpha_pos : 0 < alpha`, `alpha_lt_one : alpha < 1`), and inverse thermal voltage `f = n * F / (R * T)` (`V⁻¹`, `f_pos : 0 < f`). Local fields: electrolyte slab thickness `length` (`m`, `length_pos : 0 < length`), uniform electrolyte conductivity `conductivity` (`S·m⁻¹`, `conductivity_pos : 0 < conductivity`), and Nernst potential scale `nernstScale` (`V`, `nernstScale_pos : 0 < nernstScale`).
- **Model choices**: Lumped one-dimensional electrode/electrolyte slab combining reversible two-branch Butler–Volmer kinetics inverted globally for activation overpotential (`activation`), Nernstian local equilibrium for a single oxidation-product activity with other activities fixed (`equilibrium`, `concentration_drop_eq_log_ratio`), and uniform-conductivity linear Ohm's law (`ohmic_drop_linear`), telescoping into additive half-cell and full-cell overpotential decompositions (`voltage_decomposition`, `driven_cell_voltage_decomposition`). Mass-transport limiting currents, concentration-dependent conductivity, double-layer charging, and current-dependent kinetic parameters are excluded.
- **Validity window**: Activation inversion (`activation`, `activation_inverse`, `activation_nonneg_iff`) holds for all signed currents `i ∈ ℝ` (dimensionless drive `i / i0` and resistance ratio `R * i0 * f` with `R = length / conductivity`). As `i → 0⁺`, the activation secant resistance `activation K i / i` (while `activation K i → 0`) approaches the linear charge-transfer resistance `(i0 * f)⁻¹` (`low_current_activation_slope`), dominating ohmic loss if `R < (i0 * f)⁻¹` (`low_current_activation_dominates`) and dominated by ohmic loss if `(i0 * f)⁻¹ < R` (`low_current_ohmic_dominates`); as `i → +∞`, activation follows the logarithmic Tafel asymptote (`high_current_tafel_limit`), so any positive ohmic resistance eventually dominates (`high_current_activation_to_ohmic_ratio`, `high_current_ohmic_dominates`, `modelAssumptions_bridge`).
- **Failure modes**: Violating `Kinetics` positivity or `0 < alpha < 1` breaks strict monotonicity and surjectivity of the Butler–Volmer law, invalidating `activation` and all asymptotic bounds; violating `length_pos` or `conductivity_pos` (`length ≤ 0` or `conductivity ≤ 0`) breaks `ohmic_drop_linear`, `voltage_decomposition`, and `modelAssumptions_bridge` (while `high_current_activation_to_ohmic_ratio` and `high_current_ohmic_dominates` take `0 < R` directly without slab thickness or conductivity fields); nonpositive `surface` or `bulk` activity removes the positivity hypotheses of `concentration_drop_eq_log_ratio`, `voltage_decomposition`, and `driven_cell_voltage_decomposition` (where Lean's totalized `Real.log` still returns a finite real value); and operating on a boundary or fixed-current constraint invalidates the interior stationarity balance `interior_min_marginal_balance` (`constrained_min_counterexample`). Outside `ModelAssumptions` (without slab geometry or `nernstScale`), all `Kinetics`-level theorems (`activation_inverse`, `activation_nonneg_iff`, `low_current_activation_slope`, `low_current_activation_dominates`, `low_current_ohmic_dominates`, `high_current_tafel_limit`, `high_current_activation_to_ohmic_ratio`, `high_current_ohmic_dominates`, `constrained_min_counterexample`) hold for any `K : Kinetics`; `concentration_drop_eq_log_ratio` holds for arbitrary `standard`, `scale` and `0 < surface`, `0 < bulk`; `ohmic_drop_linear` requires only `0 < length`, `0 < conductivity`, and Ohm's law; `driven_losses_nonneg` allows `scale = 0` or `R = 0`; and `interior_min_marginal_balance` holds for any differentiable `a`, `c` and real `R` at an interior local minimum.
- **Prerequisite structure**: `ModelAssumptions` (6 local fields; `extends Kinetics`, which itself has 7 local fields and no parent).
-/

namespace FormalChem.Electrochemistry.OverpotentialDecomposition

noncomputable section
open Filter Topology Chemlib.Electrochemistry.TafelKinetics

/-- Exchange current, transfer coefficient and inverse thermal voltage. -/
structure Kinetics where
  i0 : ℝ
  alpha : ℝ
  f : ℝ
  i0_pos : 0 < i0
  alpha_pos : 0 < alpha
  alpha_lt_one : alpha < 1
  f_pos : 0 < f

/-- Material parameters for a uniform slab and a single electrode reaction. -/
structure ModelAssumptions extends Kinetics where
  length : ℝ
  conductivity : ℝ
  nernstScale : ℝ
  length_pos : 0 < length
  conductivity_pos : 0 < conductivity
  nernstScale_pos : 0 < nernstScale

private def current (K : Kinetics) := netAnodicCurrent K.i0 K.alpha K.f

private theorem current_zero (K : Kinetics) : current K 0 = 0 := by
  simp [current, netAnodicCurrent, Chemlib.Electrochemistry.bvForward, Chemlib.Electrochemistry.bvReverse]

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
      unfold current netAnodicCurrent Chemlib.Electrochemistry.bvForward Chemlib.Electrochemistry.bvReverse
      fun_prop
    apply hc.surjective
    · have hf := (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hp)).const_mul_atTop K.i0_pos
      have hr := (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg hq)).const_mul K.i0
      exact (show Tendsto (fun x : ℝ => K.i0 * Real.exp (p*x) - K.i0 * Real.exp (q*x))
        atTop atTop by simpa [Function.comp_def, sub_eq_add_neg] using hf.atTop_add hr.neg)
    · have hf := (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot hp)).const_mul K.i0
      have hr := (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atBot_of_neg hq)).const_mul_atTop K.i0_pos
      exact (show Tendsto (fun x : ℝ => K.i0 * Real.exp (p*x) - K.i0 * Real.exp (q*x))
        atBot atBot by simpa [Function.comp_def, sub_eq_add_neg] using hf.add_atBot (tendsto_neg_atTop_atBot.comp hr))

/-- Activation voltage is obtained by inverting the measured net current law. -/
def activation (K : Kinetics) (i : ℝ) : ℝ := (currentIso K).symm i

theorem activation_inverse (K : Kinetics) (i eta : ℝ) :
    netAnodicCurrent K.i0 K.alpha K.f (activation K i) = i ∧
      activation K (netAnodicCurrent K.i0 K.alpha K.f eta) = eta :=
  ⟨(currentIso K).apply_symm_apply i, (currentIso K).symm_apply_apply eta⟩

private theorem activation_zero (K : Kinetics) : activation K 0 = 0 := by
  have h : activation K (current K 0) = 0 := (activation_inverse K 0 0).2
  rwa [current_zero] at h

theorem activation_nonneg_iff (K : Kinetics) (i : ℝ) : 0 ≤ activation K i ↔ 0 ≤ i := by
  calc
    0 ≤ activation K i ↔ activation K 0 ≤ activation K i := by rw [activation_zero]
    _ ↔ 0 ≤ i := (currentIso K).symm.le_iff_le

/-- Local equilibrium potential at dimensionless product activity a. -/
def equilibrium (standard scale a : ℝ) := standard + scale * Real.log a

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
    (hkin : netAnodicCurrent K.i0 K.alpha K.f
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

private theorem endpoint_difference {u : ℝ → ℝ} {L d : ℝ} (hL : 0 < L)
    (hc : ContinuousOn u (Set.Icc 0 L)) (hd : ∀ x ∈ Set.Ioo 0 L, HasDerivAt u d x) :
    u L - u 0 = d * L := by
  obtain ⟨_, _, he⟩ := exists_hasDerivAt_eq_slope u (fun _ => d) hL hc hd
  rw [sub_zero, eq_div_iff hL.ne'] at he
  exact he.symm

theorem diffusionLayer_surface_eq {D δ bulk flux : ℝ} {c : ℝ → ℝ}
    (hD : 0 < D) (hδ : 0 < δ) (hb : 0 < bulk) (h : SteadyDiffusionLayer D δ bulk flux c) :
    c 0 = bulk * (1 - flux / limitingFlux D bulk δ) := by
  have he := endpoint_difference hδ h.continuous h.fick_ode
  rw [h.bulk_boundary] at he
  rw [← sub_sub_cancel bulk (c 0), he, limitingFlux]
  field_simp

theorem concentration_overpotential_of_diffusionLayer (standard scale : ℝ)
    {D δ bulk flux : ℝ} {c : ℝ → ℝ} (hD : 0 < D) (hδ : 0 < δ) (hb : 0 < bulk)
    (h : SteadyDiffusionLayer D δ bulk flux c) (hf : flux < limitingFlux D bulk δ) :
    0 < c 0 ∧ equilibrium standard scale (c 0) - equilibrium standard scale bulk =
      scale * Real.log (1 - flux / limitingFlux D bulk δ) := by
  have hlim : 0 < limitingFlux D bulk δ := div_pos (mul_pos hD hb) hδ
  rw [diffusionLayer_surface_eq hD hδ hb h]
  have hs := mul_pos hb (sub_pos.mpr ((div_lt_one hlim).mpr hf))
  refine ⟨hs, ?_⟩
  rw [concentration_drop_eq_log_ratio standard scale hs hb, mul_div_cancel_left₀ _ hb.ne']

theorem ohmic_drop_of_potentialProfile {i κ L : ℝ} {φ : ℝ → ℝ}
    (hκ : 0 < κ) (hL : 0 < L) (h : OhmicPotentialProfile i κ L φ) :
    φ 0 - φ L = i * (L / κ) := by
  rw [← neg_sub, endpoint_difference hL h.continuous h.ohm_ode]
  field_simp

/-- The two spatial profiles determine the concentration and ohmic terms in the
terminal voltage. The interfacial current law supplies the activation term. -/
theorem voltage_decomposition_of_transport (K : Kinetics)
    {D δ bulk flux i κ L metal standard scale : ℝ} {c φ : ℝ → ℝ}
    (hD : 0 < D) (hδ : 0 < δ) (hb : 0 < bulk) (hκ : 0 < κ) (hL : 0 < L)
    (hd : SteadyDiffusionLayer D δ bulk flux c) (hf : flux < limitingFlux D bulk δ)
    (ho : OhmicPotentialProfile i κ L φ)
    (hkin : netAnodicCurrent K.i0 K.alpha K.f
      (metal - φ 0 - equilibrium standard scale (c 0)) = i) :
    metal - φ L = equilibrium standard scale bulk + activation K i +
      scale * Real.log (1 - flux / limitingFlux D bulk δ) + i * (L / κ) := by
  have hs := (concentration_overpotential_of_diffusionLayer standard scale hD hδ hb hd hf).1
  have hflux : i = κ * ((φ 0 - φ L) / L) := by
    rw [ohmic_drop_of_potentialProfile hκ hL ho]
    field_simp
  rw [voltage_decomposition K hs hb hL hκ hkin hflux, diffusionLayer_surface_eq hD hδ hb hd,
    mul_div_cancel_left₀ _ hb.ne']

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
    (hanode : netAnodicCurrent anode.i0 anode.alpha anode.f
      (metalA - solutionA - equilibrium standardA scaleA surfaceA) = i)
    (hcathode : netAnodicCurrent cathode.i0 cathode.alpha cathode.f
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
  add_pos (mul_pos (Chemlib.Electrochemistry.bvForward_pos K.i0_pos _ _ _) (mul_pos K.alpha_pos K.f_pos))
    (mul_pos (Chemlib.Electrochemistry.bvReverse_pos K.i0_pos _ _ _) (mul_pos (sub_pos.mpr K.alpha_lt_one) K.f_pos))

private theorem activation_derivative (K : Kinetics) (i : ℝ) :
    HasDerivAt (activation K) (differentialConductance K (activation K i))⁻¹ i := by
  let eta := activation K i
  have branch (s : ℝ) : HasDerivAt (fun x : ℝ => K.i0 * Real.exp (s * x))
      (K.i0 * Real.exp (s * eta) * s) eta := by
    simpa [mul_assoc] using ((((hasDerivAt_id eta).const_mul s).exp).const_mul K.i0)
  have hj : HasDerivAt (current K) (differentialConductance K eta) eta := by
    convert (branch (K.alpha * K.f)).sub (branch (-(1 - K.alpha) * K.f)) using 1
    · rfl
    · unfold differentialConductance Chemlib.Electrochemistry.bvForward Chemlib.Electrochemistry.bvReverse
      ring
  exact HasDerivAt.of_local_left_inverse (currentIso K).symm.continuous.continuousAt hj
    (conductance_pos K eta).ne' (.of_forall fun j => (activation_inverse K j 0).1)

private theorem activation_derivative_zero (K : Kinetics) :
    HasDerivAt (activation K) (K.i0 * K.f)⁻¹ 0 := by
  have h := activation_derivative K 0
  rw [activation_zero] at h
  convert h using 1
  simp [differentialConductance, Chemlib.Electrochemistry.bvForward, Chemlib.Electrochemistry.bvReverse]
  ring

/-- The passive cell with constant composition minimizes its loss at zero on
the nonnegative half-line. Every prescribed current is a minimum on its
singleton feasible set, even though the derivative is strictly positive. -/
theorem constrained_min_counterexample (K : Kinetics) {R : ℝ} (hR : 0 < R) (j : ℝ) :
    IsMinOn (fun i => activation K i + i * R) (Set.Ici 0) 0 ∧
    IsMinOn (fun i => activation K i + i * R) ({j} : Set ℝ) j ∧
    0 < deriv (fun i => activation K i + i * R) j := by
  refine ⟨isMinOn_iff.mpr (fun i hi => ?_), isMinOn_iff.mpr (fun i hi => ?_), ?_⟩
  · simpa [activation_zero] using add_nonneg ((activation_nonneg_iff K i).2 hi) (mul_nonneg hi hR.le)
  · obtain rfl := Set.mem_singleton_iff.mp hi
    exact le_rfl
  · have hd : HasDerivAt (fun i => activation K i + i * R)
        ((differentialConductance K (activation K j))⁻¹ + 1 * R) j :=
      (activation_derivative K j).add ((hasDerivAt_id j).mul_const R)
    rw [hd.deriv, one_mul]
    exact add_pos (inv_pos.mpr (conductance_pos K _)) hR

theorem low_current_activation_slope (K : Kinetics) :
    Tendsto (fun i => activation K i / i) (𝓝[>] 0) (𝓝 (K.i0 * K.f)⁻¹) := by
  simpa [activation_zero, div_eq_inv_mul] using (activation_derivative_zero K).tendsto_slope_zero_right

theorem low_current_activation_dominates (K : Kinetics) {R : ℝ} (h : R < (K.i0 * K.f)⁻¹) :
    ∀ᶠ i in 𝓝[>] 0, i * R < activation K i := by
  filter_upwards [(low_current_activation_slope K) (lt_mem_nhds h),
    self_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0)] with i hi hp
  simpa [mul_comm] using (lt_div_iff₀ hp).mp hi

theorem low_current_ohmic_dominates (K : Kinetics) {R : ℝ} (h : (K.i0 * K.f)⁻¹ < R) :
    ∀ᶠ i in 𝓝[>] 0, activation K i < i * R := by
  filter_upwards [(low_current_activation_slope K) (gt_mem_nhds h),
    self_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0)] with i hi hp
  simpa [mul_comm] using (div_lt_iff₀ hp).mp hi

/-- Inverting the full current law gives the Tafel voltage with an absolute
error tending to zero. The argument of the logarithm is dimensionless. -/
theorem high_current_tafel_limit (K : Kinetics) :
    Tendsto (fun i => activation K i - Real.log (i / K.i0) / (K.alpha * K.f)) atTop (𝓝 0) := by
  have ht := (netAnodicCurrent_ratio_tendsto_one (alpha := K.alpha) K.i0_pos K.f_pos).comp
    (currentIso K).symm.tendsto_atTop
  have hratio : Tendsto (fun i => i / Chemlib.Electrochemistry.bvForward K.i0 K.alpha K.f (activation K i)) atTop (𝓝 1) := by
    convert ht using 1
    funext i
    exact congrArg (fun j => j / Chemlib.Electrochemistry.bvForward K.i0 K.alpha K.f (activation K i))
      (activation_inverse K i 0).1.symm
  have hlog := (hratio.log one_ne_zero).neg.div_const (K.alpha * K.f)
  simp only [Real.log_one, neg_zero, zero_div] at hlog
  apply hlog.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with i hi
  rw [Real.log_div hi.ne' (Chemlib.Electrochemistry.bvForward_pos K.i0_pos _ _ _).ne', Chemlib.Electrochemistry.bvForward,
    Real.log_mul K.i0_pos.ne' (Real.exp_ne_zero _), Real.log_exp, Real.log_div hi.ne' K.i0_pos.ne']
  field_simp [K.alpha_pos.ne', K.f_pos.ne']
  ring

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

theorem high_current_ohmic_dominates (K : Kinetics) {R : ℝ} (hR : 0 < R) :
    ∀ᶠ i in atTop, activation K i < i * R := by
  have h : ∀ᶠ i : ℝ in atTop, activation K i / (i * R) < 1 :=
    (high_current_activation_to_ohmic_ratio K hR) (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))
  filter_upwards [h, eventually_gt_atTop (0 : ℝ)] with i hi hp
  simpa only [one_mul] using (div_lt_iff₀ (mul_pos hp hR)).mp hi

theorem modelAssumptions_bridge (M : ModelAssumptions) :
    (∀ i surface bulk : ℝ, 0 ≤ i → 0 < bulk → bulk ≤ surface →
      0 ≤ activation M.toKinetics i ∧ 0 ≤ M.nernstScale * Real.log (surface / bulk) ∧
        0 ≤ i * (M.length / M.conductivity)) ∧
    Tendsto (fun i => activation M.toKinetics i / i) (𝓝[>] 0) (𝓝 (M.i0 * M.f)⁻¹) ∧
    (∀ᶠ i in atTop, activation M.toKinetics i < i * (M.length / M.conductivity)) := by
  have hR := div_pos M.length_pos M.conductivity_pos
  exact ⟨fun _ _ _ hi hb hs => driven_losses_nonneg M.toKinetics hi hb hs M.nernstScale_pos.le hR.le,
    low_current_activation_slope M.toKinetics, high_current_ohmic_dominates M.toKinetics hR⟩

/-- A concrete slab with resistance two and charge-transfer resistance one. -/
private theorem low_current_counterexample :
    ∃ M : ModelAssumptions, ∀ᶠ i in 𝓝[>] 0,
      activation M.toKinetics i < i * (M.length / M.conductivity) := by
  let M : ModelAssumptions := {
    i0 := 1, alpha := 1 / 2, f := 1, length := 2, conductivity := 1, nernstScale := 1
    i0_pos := by norm_num
    alpha_pos := by norm_num
    alpha_lt_one := by norm_num
    f_pos := by norm_num
    length_pos := by norm_num
    conductivity_pos := by norm_num
    nernstScale_pos := by norm_num }
  exact ⟨M, low_current_ohmic_dominates M.toKinetics (R := M.length / M.conductivity) (by norm_num [M])⟩

end

theorem modelAssumptions_nonempty : Nonempty ModelAssumptions := by
  obtain ⟨M, _⟩ := low_current_counterexample
  exact ⟨M⟩

end FormalChem.Electrochemistry.OverpotentialDecomposition
