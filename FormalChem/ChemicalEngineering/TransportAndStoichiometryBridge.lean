module

public import Chemlib.Bridges.StoichiometricSystemInterface
public import Chemlib.Bridges.LinearTransportInterface
public import Chemlib.Kinetics.ReversibleInterface
public import Chemlib.Foundations.QuantityBridge
public import Chemlib.Thermodynamics.EquationOfStateInterface
public import Chemlib.Electrochemistry.NernstQuantityBridge

/-!
# Diffusion and reversible dissociative electron transfer

Consider AB(g) + e⁻ ⇌ A(g) + B⁻ at an electrode. Reduction is positive. Two
stagnant layers deliver AB to the electrode. The anion activity is buffered and
absorbed into the formal potential. Gas activities use the same standard pressure.

## TransportStoichiometryModel

- **Premise structure**: `TransportStoichiometryModel` supplies two positive Fick slabs, a positive
  exchange current density and a transfer coefficient between zero and one.
- **Physical idealizations**: One electron is transferred per event. The interfacial
  Butler–Volmer law uses the equilibrium voltage minus the applied voltage. Both
  layers use one concentration scale and carry the same steady molar flux.
- **Validity regime**: The gas quotient applies at positive interfacial pressures.
  Replacing pressures by inverse molar volumes requires an isothermal pair at unit
  compressibility. Ideal gas activities are a separate chemical assumption.
- **Failure modes**: Side currents break the extent conversion. A varying anion
  activity or nonideal fugacities change the reaction quotient. The inventory
  identities describe reaction contributions only, excluding reservoir exchange.
- **Regime-independent results**: The two atomic balances and charge conservation
  hold for arbitrary signed extents, independently of kinetic and transport laws.

## Physical Scope
- Quantities use the units and types declared by this module.
- Positivity and regularity hypotheses mark its admissible regime.
- Equations follow the stated coordinates and constitutive conventions.
- Results cover the finite or asymptotic regime in their hypotheses.
- Behavior outside those hypotheses is not inferred by these results.
-/

@[expose] public section

noncomputable section

namespace FormalChem.ChemicalEngineering.TransportAndStoichiometryBridge

open Chemlib.Foundations Chemlib.Foundations.Stoichiometry
open Chemlib.Foundations.LinearTransportLaw Chemlib.Foundations.StoichiometricSystem
open Chemlib.Foundations.Units Chemlib.Foundations.UnitSystems Chemlib.Foundations.QuantityBridge
open Chemlib.Kinetics.ReversibleInterface
open Chemlib.Thermodynamics.EquationOfStateClass
open Chemlib.Electrochemistry.NernstQuantityBridge

/-- Isothermal electrode with two diffusion layers in series. -/
structure TransportStoichiometryModel where
  /-- Outer diffusion slab. -/
  outer : FickSlab
  /-- Inner diffusion slab. -/
  inner : FickSlab
  /-- Exchange current density. -/
  exchange : ℝ
  /-- Charge transfer coefficient. -/
  transfer : ℝ
  exchange_pos : 0 < exchange
  transfer_mem : transfer ∈ Set.Ioo (0 : ℝ) 1

/-- Different layer conductances and a symmetric transfer barrier in scaled units. -/
theorem TransportStoichiometryModel_nonempty : Nonempty TransportStoichiometryModel :=
  ⟨⟨⟨1, 1, one_pos, one_pos⟩, ⟨1, 2, one_pos, by norm_num⟩, 1, 1 / 2, one_pos,
    by norm_num [Set.mem_Ioo]⟩⟩

/-- Species ordered as AB, A, B⁻ and e⁻, with reduction as the single column. -/
def reduction : Matrix (Fin 4) Unit ℤ := Matrix.of fun i _ => ![-1, 1, 1, -1] i

instance : StoichiometricSystem TransportStoichiometryModel (Fin 4) Unit where
  ν _ := reduction
  change _ := (castReal reduction).mulVec
  balance _ _ := rfl

variable (a : TransportStoichiometryModel)

/-- The reaction source term preserves A atoms, B atoms and total signed charge. -/
theorem atoms_and_charge (ξ : ℝ) :
    let Δ := change a (fun _ => ξ)
    Δ 0 + Δ 1 = 0 ∧ Δ 0 + Δ 2 = 0 ∧ -Δ 2 - Δ 3 = 0 := by
  have law (w : Fin 4 → ℝ) (hw : -w 0 + w 1 + w 2 - w 3 = 0) :
      dotProduct w (change a (fun _ => ξ)) = 0 := by
    apply conserved
    rw [mem_conservationSubspace_iff]
    intro j
    change dotProduct w ((castReal reduction).col j) = 0
    simp [dotProduct, Fin.sum_univ_succ, Matrix.col, reduction]
    linarith
  dsimp only
  have hA := law ![1, 1, 0, 0] (by norm_num)
  have hB := law ![1, 0, 1, 0] (by norm_num)
  have hq := law ![0, 0, -1, -1] (by norm_num)
  simpa [dotProduct, Fin.sum_univ_succ, sub_eq_add_neg] using And.intro hA (And.intro hB hq)

/-- The electron reservoir supplies exactly one electron for each A fragment released. -/
theorem extent_coordinates (ξ : ℝ) :
    change a (fun _ => ξ) = ![-ξ, ξ, ξ, -ξ] := by
  rw [balance]
  change (castReal reduction).mulVec (fun _ => ξ) = _
  funext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, reduction]

/-- Restrict the charge conversion to the stoichiometry of the electrode. -/
abbrev OneElectron := {s : NernstState // s.n = 1}

section Gas

variable {M : Type*} [EquationOfState M] {m : M} (ab frag : MolarState m)

/-- Interfacial reduction potential with quotient p(A)/p(AB) and one electron. -/
def gasState (E₀ : Quantity ElectricPotential) (hab : 0 < ab.pressureQ.value)
    (ha : 0 < frag.pressureQ.value) : OneElectron :=
  ⟨⟨ab.t, E₀, sameDimRatio frag.pressureQ ab.pressureQ, ab.gasConstantQ, faradayConstant, 1,
    ab.ht, div_pos ha hab, EquationOfState.gasConstant_pos m, faradayConstant_pos, one_pos⟩, rfl⟩

/-- The gas quotient is the inverse molar-volume ratio in every coherent unit system. -/
theorem pressure_ratio (u : UnitScale) (ht : frag.t = ab.t)
    (hz : ab.zQ.value = 1) (hz' : frag.zQ.value = 1) :
    (sameDimRatio frag.pressureQ ab.pressureQ).value = toUnits u ab.v / toUnits u frag.v := by
  rw [← sameDimRatio_in_units, sameDimRatio_value, sameDimRatio_value,
    ab.pressure_eq_ideal hz, frag.pressure_eq_ideal hz']
  change (EquationOfState.gasConstant m * frag.t.value / frag.v.value) /
    (EquationOfState.gasConstant m * ab.t.value / ab.v.value) = _
  rw [ht]
  have hv := lt_of_le_of_lt (EquationOfState.minVolume_nonneg m) ab.hv
  have hv' := lt_of_le_of_lt (EquationOfState.minVolume_nonneg m) frag.hv
  field_simp [ab.ht.ne', (EquationOfState.gasConstant_pos m).ne']

/-- The typed electrode voltage can be inferred from isothermal molar volumes alone. -/
theorem voltage_from_volumes (u : UnitScale) (E₀ : Quantity ElectricPotential)
    (hab : 0 < ab.pressureQ.value) (ha : 0 < frag.pressureQ.value)
    (ht : frag.t = ab.t) (hz : ab.zQ.value = 1) (hz' : frag.zQ.value = 1) :
    (gasState ab frag E₀ hab ha).val.nernstPotentialQ =
      E₀ - Real.log (toUnits u ab.v / toUnits u frag.v) • (gasState ab frag E₀ hab
        ha).val.slopeQ := by
  rw [NernstState.nernstPotentialQ, ← pressure_ratio ab frag u ht hz hz']
  rfl

end Gas

/-- One-electron current density at fixed exchange current and temperature. -/
def branches (s : OneElectron) : ButlerVolmer :=
  ⟨a.exchange, a.transfer, s.val.F.value / (s.val.R.value * s.val.T.value), a.exchange_pos⟩

/-- Reduction extent per unit time and area, in molar units. -/
def rate (s : OneElectron) (E : Quantity ElectricPotential) : ℝ :=
  netFlux (branches a s) (s.val.nernstPotentialQ.value - E.value) / s.val.F.value

variable (s : OneElectron) (E : Quantity ElectricPotential)

/-- The signed production rate changes direction at the Nernst potential. -/
theorem forward_iff :
    0 < rate a s E ↔ E.value < s.val.nernstPotentialQ.value := by
  rw [rate, div_pos_iff_of_pos_right s.val.F_pos,
    netFlux_pos_iff (branches a s) _ (Set.mem_univ _)]
  exact (mul_pos_iff_of_pos_left (div_pos s.val.F_pos (mul_pos s.val.R_pos s.val.T_pos))).trans
    sub_pos

/-- A stationary reaction inventory is equivalent to reversible detailed balance. -/
theorem stationary_iff :
    change a (fun _ => rate a s E) = 0 ↔ E = s.val.nernstPotentialQ := by
  have hr : rate a s E = 0 ↔ E = s.val.nernstPotentialQ := by
    rw [rate, div_eq_zero_iff, or_iff_left s.val.F_pos.ne',
      netFlux_eq_zero_iff (branches a s) _ (Set.mem_univ _)]
    change s.val.F.value / (s.val.R.value * s.val.T.value) *
      (s.val.nernstPotentialQ.value - E.value) = 0 ↔ _
    rw [mul_eq_zero, or_iff_right (div_pos s.val.F_pos (mul_pos s.val.R_pos s.val.T_pos)).ne',
      sub_eq_zero, eq_comm, Quantity.value_injective.eq_iff]
  rw [← hr]
  constructor
  · intro h
    rw [extent_coordinates] at h
    exact congrFun h 1
  · intro h
    rw [h]
    exact change_zero a

/-- Series resistance for delivery of AB per unit electrode area. -/
def resistance : ℝ := (L a.outer)⁻¹ + (L a.inner)⁻¹

private theorem slab_pos (b : FickSlab) : 0 < L b := div_pos b.D_pos b.thickness_pos

private theorem resistance_pos : 0 < resistance a :=
  add_pos (inv_pos.mpr (slab_pos _)) (inv_pos.mpr (slab_pos _))

variable {bulk mid surface : ℝ}

/-- The diffusive drop fixes the full stoichiometric source, including electron uptake. -/
theorem source_from_diffusion
    (ho : J a.outer (bulk - mid) = rate a s E)
    (hi : J a.inner (mid - surface) = rate a s E) :
    change a (fun _ => rate a s E) =
      ((bulk - surface) / resistance a) • ![(-1 : ℝ), 1, 1, -1] := by
  have h := series_resistance a.outer a.inner (slab_pos _) (slab_pos _) ho hi
  rw [sub_add_sub_cancel] at h
  have hr : (bulk - surface) / resistance a = rate a s E := by
    rw [h]
    exact mul_div_cancel_left₀ _ (resistance_pos a).ne'
  rw [hr, extent_coordinates]
  funext i
  fin_cases i <;> simp

/-- Nonnegative interfacial concentration bounds the reduction current by the two-film limit. -/
theorem limiting_current (hs : 0 ≤ surface)
    (ho : J a.outer (bulk - mid) = rate a s E)
    (hi : J a.inner (mid - surface) = rate a s E) :
    netFlux (branches a s) (s.val.nernstPotentialQ.value - E.value) ≤
      s.val.F.value * (bulk / resistance a) := by
  have h := series_resistance a.outer a.inner (slab_pos _) (slab_pos _) ho hi
  rw [sub_add_sub_cancel] at h
  rw [mul_comm, ← div_le_iff₀ s.val.F_pos, le_div_iff₀ (resistance_pos a), mul_comm]
  exact le_trans h.ge (sub_le_self _ hs)

/-- At steady state no AB depletion is equivalent to the gas concentration-cell voltage.
The interfacial AB concentration is the inverse of its molar volume.
The same condition extinguishes all four reaction sources. -/
theorem no_depletion_iff {M : Type*} [EquationOfState M] {m : M}
    (ab frag : MolarState m) (u : UnitScale) (E₀ : Quantity ElectricPotential)
    (hab : 0 < ab.pressureQ.value) (ha : 0 < frag.pressureQ.value)
    (ht : frag.t = ab.t) (hz : ab.zQ.value = 1) (hz' : frag.zQ.value = 1)
    (ho : J a.outer (bulk - mid) = rate a (gasState ab frag E₀ hab ha) E)
    (hi : J a.inner (mid - ab.v.value⁻¹) = rate a (gasState ab frag E₀ hab ha) E) :
    bulk = ab.v.value⁻¹ ↔
      E = E₀ - Real.log (toUnits u ab.v / toUnits u frag.v) •
        (gasState ab frag E₀ hab ha).val.slopeQ := by
  rw [← voltage_from_volumes ab frag u E₀ hab ha ht hz hz',
    ← stationary_iff a, source_from_diffusion a _ E ho hi]
  constructor
  · intro h
    simp [h]
  · intro h
    have h₁ := congrFun h 1
    simpa [div_eq_zero_iff, (resistance_pos a).ne', sub_eq_zero] using h₁

end FormalChem.ChemicalEngineering.TransportAndStoichiometryBridge
