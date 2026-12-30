module

public import Chemlib.Bridges.DimensionalLaws
public import Chemlib.Foundations.UnitSystems
public import Chemlib.Meta.Automation
public import Chemlib.Foundations.Units
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Dimensioned chemical laws and bounds from the 2019 SI constants

## Physical scope

Use consistent SI units and the positivity hypotheses stated for each law.
`Quantity d` checks dimensions. Callers must convert scales such as kJ to J
and bar to Pa. Standard and chemical potentials may have either sign.

The bounds assume thermal activation for Arrhenius kinetics, a reversible
cell for the Nernst equation, independent single-occupancy sites for Langmuir
adsorption, ideal dilution for Henry equilibrium and negligible molecular
interactions for the ideal gas law.

## Physical Scope
- Quantities use the units and types declared by this module.
- Positivity and regularity hypotheses mark its admissible regime.
- Equations follow the stated coordinates and constitutive conventions.
- Results cover the finite or asymptotic regime in their hypotheses.
- Behavior outside those hypotheses is not inferred by these results.
-/

@[expose] public section

namespace FormalChem.Foundations.DimensionalChains

open Chemlib.Foundations
open Chemlib.Foundations.Units hiding Dimensionless Pressure InversePressure Frequency MolarVolume
  AdsorptionRateConst
open Chemlib.Kinetics Chemlib.Electrochemistry Chemlib.SurfaceAndCatalysis
open Chemlib.ChemicalEngineering

noncomputable section

/-- Dimension of absolute temperature. -/
abbrev Temperature : Dimension := base .temperature
/-- Dimension of amount of substance. -/
abbrev Amount : Dimension := base .amount
/-- Dimension of a pure number. -/
def Dimensionless : Dimension := Units.Dimensionless
/-- Dimension of pressure. -/
def Pressure : Dimension := Units.Pressure
/-- Dimension of reciprocal pressure. -/
def InversePressure : Dimension := Units.InversePressure
/-- Dimension of frequency. -/
def Frequency : Dimension := Units.Frequency
/-- Dimension of volume per mole. -/
def MolarVolume : Dimension := Units.MolarVolume
/-- Dimension of an adsorption rate constant. -/
def AdsorptionRateConst : Dimension := Units.AdsorptionRateConst

/-- Thermal energy per mole, in J/mol. -/
def molarThermalEnergy (T : Quantity Temperature) : Quantity MolarEnergy :=
  DimensionalLaws.molarThermalEnergy T

/-- Molar activation energy divided by molar thermal energy. -/
def molarActivationRatio (Ea : Quantity MolarEnergy) (T : Quantity Temperature) :
    Quantity Dimensionless :=
  DimensionalLaws.molarActivationRatio Ea T

/-- Convert a molar barrier to joules per particle. -/
def particleEnergy (Ea : Quantity MolarEnergy) : Quantity Energy :=
  DimensionalLaws.particleEnergy Ea

/-- Activation energy per particle divided by particle thermal energy. -/
def particleActivationRatio (Ea : Quantity Energy) (T : Quantity Temperature) :
    Quantity Dimensionless :=
  DimensionalLaws.particleActivationRatio Ea T

/-- Molar and particle conventions give the same activation ratio. -/
theorem molarActivationRatio_eq_particle (Ea : Quantity MolarEnergy) (T : Quantity Temperature)
    (hT : 0 < T.value) :
    molarActivationRatio Ea T = particleActivationRatio (particleEnergy Ea) T :=
  DimensionalLaws.molarActivationRatio_eq_particleEnergy Ea T hT

/-- Arrhenius rate with frequency units. -/
def arrheniusRate (A : Quantity Frequency) (Ea : Quantity MolarEnergy) (T : Quantity Temperature) :
    Quantity Frequency :=
  DimensionalLaws.arrheniusRate A Ea T

/-- The value of the dimensional rate is the scalar Arrhenius law. -/
theorem arrheniusRate_value (A : Quantity Frequency) (Ea : Quantity MolarEnergy)
    (T : Quantity Temperature) (hA : 0 < A.value) (hT : 0 < T.value) :
    (arrheniusRate A Ea T).value =
      ArrheniusLaw.arrhenius A.value Ea.value gasConstant.value T.value :=
  DimensionalLaws.arrheniusRate_value A Ea T hA hT

/-- One-electron thermal voltage in volts. -/
def thermalPotential (T : Quantity Temperature) : Quantity ElectricPotential :=
  DimensionalLaws.thermalPotential T

/-- Nernst potential with explicit electric potential units. -/
def nernstPotential (E0 : Quantity ElectricPotential) (T : Quantity Temperature)
    (nElec Q : Quantity Dimensionless) : Quantity ElectricPotential :=
  DimensionalLaws.nernstPotential E0 T nElec Q

/-- Scalar Nernst equation for the dimensional potential. -/
theorem nernstPotential_value (E0 : Quantity ElectricPotential) (T : Quantity Temperature)
    (nElec Q : Quantity Dimensionless) (hT : 0 < T.value) (hn : 0 < nElec.value)
    (hQ : 0 < Q.value) :
    (nernstPotential E0 T nElec Q).value =
      NernstEquation.nernst E0.value gasConstant.value T.value nElec.value faradayConstant.value
        Q.value :=
  DimensionalLaws.nernstPotential_value E0 T nElec Q hT hn hQ

/-- Langmuir equilibrium constant from adsorption and desorption rates. -/
def langmuirKOfRates (ka : Quantity AdsorptionRateConst) (kd : Quantity Frequency) :
    Quantity InversePressure :=
  DimensionalLaws.langmuirKOfRates ka kd

/-- Dimensionless Langmuir coverage. -/
def langmuirCoverage (K : Quantity InversePressure) (p : Quantity Pressure) :
    Quantity Dimensionless :=
  DimensionalLaws.langmuirCoverage K p

/-- Amount adsorbed at the specified pressure. -/
def langmuirAdsorbed (nMax : Quantity Amount) (K : Quantity InversePressure)
    (p : Quantity Pressure) : Quantity Amount :=
  DimensionalLaws.langmuirAdsorbed nMax K p

/-- The coverage value agrees with the scalar isotherm. -/
theorem langmuirCoverage_value (K : Quantity InversePressure) (p : Quantity Pressure)
    (hK : 0 ≤ K.value) (hp : 0 ≤ p.value) :
    (langmuirCoverage K p).value = LangmuirIsotherm.coverage K.value p.value :=
  DimensionalLaws.langmuirCoverage_value K p hK hp

/-- The adsorbed amount agrees with the scalar isotherm. -/
theorem langmuirAdsorbed_value (nMax : Quantity Amount) (K : Quantity InversePressure)
    (p : Quantity Pressure) (hnMax : 0 < nMax.value) (hK : 0 ≤ K.value) (hp : 0 ≤ p.value) :
    (langmuirAdsorbed nMax K p).value =
      LangmuirIsotherm.adsorbedAmount nMax.value K.value p.value :=
  DimensionalLaws.langmuirAdsorbed_value nMax K p hnMax hK hp

/-- Henry constant in the pressure per unit mole fraction convention. -/
def henryConstantQ (T : Quantity Temperature) (pRef : Quantity Pressure)
    (gas liq : Quantity MolarEnergy) : Quantity Pressure :=
  DimensionalLaws.henryConstantQ T pRef gas liq

/-- Partial pressure from the Henry constant and mole fraction. -/
def henryPressure (H : Quantity Pressure) (x : Quantity Dimensionless) : Quantity Pressure :=
  DimensionalLaws.henryPressure H x

/-- Scalar expression for the dimensional Henry constant. -/
theorem henryConstantQ_value (T : Quantity Temperature) (pRef : Quantity Pressure)
    (gas liq : Quantity MolarEnergy) (hT : 0 < T.value) (hpRef : 0 < pRef.value) :
    (henryConstantQ T pRef gas liq).value =
      HenryLaw.henryConstant gasConstant.value T.value pRef.value gas.value liq.value :=
  DimensionalLaws.henryConstantQ_value T pRef gas liq hT hpRef

/-- The ideal-dilute liquid has activity `x`. -/
theorem henryPressure_of_equilibrium {T : Quantity Temperature} {pRef p : Quantity Pressure}
    {gas liq : Quantity MolarEnergy} {x : Quantity Dimensionless}
    (hT : 0 < T.value) (hpRef : 0 < pRef.value) (hp : 0 < p.value) (hx : 0 < x.value)
    (heq : HenryLaw.Equilibrium gasConstant.value T.value pRef.value gas.value liq.value
      p.value x.value) :
    p = henryPressure (henryConstantQ T pRef gas liq) x :=
  Quantity.ext (HenryLaw.pressure_eq_henry_mul_activity gasConstant_pos hT hpRef hp hx heq)

/-- Total volume from amount and molar volume. -/
def totalVolume (n : Quantity Amount) (Vm : Quantity MolarVolume) : Quantity Volume :=
  DimensionalLaws.totalVolume n Vm

/-- Compare pressure work and thermal energy as quantities in joules. -/
def IdealGasQ (P : Quantity Pressure) (V : Quantity Volume) (n : Quantity Amount)
    (T : Quantity Temperature) : Prop :=
  DimensionalLaws.IdealGas P V n T

/-- The dimensional ideal gas law is equivalent to the scalar equation. -/
theorem idealGasQ_iff (P : Quantity Pressure) (V : Quantity Volume) (n : Quantity Amount)
    (T : Quantity Temperature) :
    IdealGasQ P V n T ↔ P.value * V.value = n.value * gasConstant.value * T.value :=
  DimensionalLaws.idealGas_iff P V n T

/-- Molar form of the ideal gas law. -/
theorem idealGasQ_iff_molar (P : Quantity Pressure) (Vm : Quantity MolarVolume)
    (n : Quantity Amount) (T : Quantity Temperature) (hn : n.value ≠ 0) :
    IdealGasQ P (totalVolume n Vm) n T ↔ P.value * Vm.value = gasConstant.value * T.value :=
  DimensionalLaws.idealGas_iff_molar P Vm n T hn

/-! ## Bounds from exact SI values -/

private theorem gasConstant_exact : gasConstant.value = 8.31446261815324 := by
  norm_num [gasConstant_value_eq, avogadroConstant, boltzmannConstant]

private theorem faradayConstant_exact : faradayConstant.value = 96485.3321233100184 := by
  norm_num [faradayConstant_value_eq, avogadroConstant, elementaryCharge]

/-- Numerical bounds for the gas constant in SI units. -/
theorem gasConstant_si_bounds :
    8.31446 < gasConstant.value ∧ gasConstant.value < 8.31447 := by
  norm_num [gasConstant_exact]

/-- Numerical bounds for the Faraday constant in SI units. -/
theorem faradayConstant_si_bounds :
    96485.33 < faradayConstant.value ∧ faradayConstant.value < 96485.34 := by
  norm_num [faradayConstant_exact]

/-- Thermal voltage bounds at 298.15 kelvin. -/
theorem thermalPotential_298_15K_bounds :
    0.025692 < (thermalPotential ⟨298.15⟩).value ∧
      (thermalPotential ⟨298.15⟩).value < 0.025693 := by
  norm_num [thermalPotential, DimensionalLaws.thermalPotential, DimensionalLaws.molarThermalEnergy,
    gasConstant_exact, faradayConstant_exact]

/-- Magnitude of the potential decrease for a tenfold quotient increase at one electron. -/
theorem nernst_decade_drop_298_15K_bounds :
    0.05915 < (thermalPotential ⟨298.15⟩).value * Real.log 10 ∧
      (thermalPotential ⟨298.15⟩).value * Real.log 10 < 0.05917 := by
  rw [Real.log_ten_eq]
  obtain ⟨hlo, hhi⟩ := thermalPotential_298_15K_bounds
  have hl := add_lt_add Real.log_two_gt_d9 Real.log_five_gt_d9
  have hu := add_lt_add Real.log_two_lt_d9 Real.log_five_lt_d9
  have hpos : 0 < Real.log 2 + Real.log 5 := lt_trans (by norm_num) hl
  exact ⟨lt_trans (by norm_num) (mul_lt_mul_of_pos hlo hl (by norm_num) hpos),
    lt_trans (mul_lt_mul_of_pos' hhi hu hpos (by norm_num)) (by norm_num)⟩

/-- Ideal gas molar volume bounds at 273.15 kelvin and one atmosphere. -/
theorem idealGas_molarVolume_273_15K_101325Pa_bounds :
    0.022413 < (molarThermalEnergy ⟨273.15⟩).value / 101325 ∧
      (molarThermalEnergy ⟨273.15⟩).value / 101325 < 0.022415 := by
  norm_num [molarThermalEnergy, DimensionalLaws.molarThermalEnergy, gasConstant_exact]

/-- Rate ratio bounds from 298 to 308 kelvin at 50 kilojoules per mole. -/
theorem arrhenius_ratio_298K_308K_50kJ_bounds (A : Quantity Frequency) (hA : 0 < A.value) :
    1.9255 < (arrheniusRate A ⟨50000⟩ ⟨308⟩).value /
        (arrheniusRate A ⟨50000⟩ ⟨298⟩).value ∧
      (arrheniusRate A ⟨50000⟩ ⟨308⟩).value /
          (arrheniusRate A ⟨50000⟩ ⟨298⟩).value < 1.9256 := by
  rw [arrheniusRate_value A ⟨50000⟩ ⟨308⟩ hA (by norm_num),
    arrheniusRate_value A ⟨50000⟩ ⟨298⟩ hA (by norm_num)]
  simp only [ArrheniusLaw.arrhenius, mul_div_mul_left _ _ hA.ne', ← Real.exp_sub]
  let x := -(50000 / (gasConstant.value * 308)) - -(50000 / (gasConstant.value * 298))
  have hx : |x| ≤ 1 := by norm_num [x, gasConstant_exact]
  have h := Real.exp_bound hx (n := 8) (by norm_num)
  obtain ⟨hu, hl⟩ := abs_sub_le_iff.mp h
  refine ⟨lt_of_lt_of_le ?_ (sub_le_comm.mp hl),
    lt_of_le_of_lt (sub_le_iff_le_add.mp hu) ?_⟩ <;>
      norm_num [x, gasConstant_exact, Finset.sum_range_succ, Nat.factorial]

/-- The two dimensional formulations of the ideal gas law agree. -/
theorem idealGasQ_iff_dimensionalLaws (P : Quantity Pressure) (V : Quantity Volume)
    (n : Quantity Amount) (T : Quantity Temperature) :
    IdealGasQ P V n T ↔ DimensionalLaws.IdealGas P V n T := Iff.rfl

/-- The Nernst potential agrees with the dimensional laws formulation. -/
theorem nernstPotential_eq_dimensionalLaws (E0 : Quantity ElectricPotential)
    (T : Quantity Temperature) (nElec Q : Quantity Dimensionless) :
    nernstPotential E0 T nElec Q = DimensionalLaws.nernstPotential E0 T nElec Q := rfl

/-- Conversion to scalar values preserves the molar and particle activation identity. -/
theorem toUnits_molarActivationRatio (u : UnitSystems.UnitScale)
    (Ea : Quantity MolarEnergy) (T : Quantity Temperature) (hT : 0 < T.value) :
    UnitSystems.toUnits u (molarActivationRatio Ea T) =
      (DimensionalLaws.particleActivationRatio (particleEnergy Ea) T).value := by
  rw [molarActivationRatio_eq_particle Ea T hT, UnitSystems.toUnits]
  have h : UnitSystems.dimScale u Dimensionless = 1 := UnitSystems.dimScale_zero u
  rw [h, div_one]
  rfl

end
end FormalChem.Foundations.DimensionalChains
