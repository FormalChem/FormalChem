import Chemlib.Foundations.Units
import Chemlib.Foundations.Premises
import Chemlib.Kinetics.ArrheniusLaw
import Chemlib.Electrochemistry.NernstEquation
import Chemlib.SurfaceAndCatalysis.LangmuirIsotherm
import Chemlib.ChemicalEngineering.HenryLaw
import FormalChem.Foundations.UnitsBridge
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-!
# Dimensioned chemical laws and bounds from the 2019 SI constants

## ModelAssumptions

- **Dimensions and positivity**: All inputs in the record are positive. Use kelvins for
  `T`, pascals for `P, p, pRef`, cubic metres for `V`, moles for `nMol, nMax`, J/mol
  for `Ea`, reciprocal seconds for `A, kd` and Pa⁻¹ s⁻¹ for `ka`. The electron number
  `nElec`, quotient `Q` and mole fraction `x` are dimensionless. `Quantity d` checks
  dimensions. Callers must convert scales such as kJ to J and bar to Pa.
- **Model choices**: Use a first-order Arrhenius rate with fixed barrier and prefactor,
  a reversible Nernst cell, independent single-occupancy Langmuir sites, Henry equilibrium
  with liquid activity equal to mole fraction, and the ideal gas equation.
- **Validity window**: The laws apply in their respective regimes of thermal activation,
  zero net current, monolayer equilibrium, ideal dilution and negligible gas interactions.
  Positivity alone establishes neither equilibrium nor ideality.
- **Failure modes**: A zero desorption rate makes the adsorption ratio singular and a
  nonpositive quotient invalidates the physical logarithm. Tunnelling, overpotential,
  multilayer adsorption, nonunit activity coefficients and gas nonideality can change
  the respective predictions. The numerical intervals bound model values in SI.
- **Prerequisite structure**: `ModelAssumptions` (28 local fields, no parent) packages
  fourteen quantities and their positivity proofs. The gas law and phase equilibrium
  are separate predicates. The standard potential and chemical potentials may have either sign.
-/

namespace FormalChem.Foundations.DimensionalChains

open Chemlib.Foundations.Units
open Chemlib.Kinetics Chemlib.Electrochemistry Chemlib.SurfaceAndCatalysis
open Chemlib.ChemicalEngineering

noncomputable section

abbrev Temperature : Dimension := base .temperature
abbrev Amount : Dimension := base .amount
def Dimensionless : Dimension := 0
def Pressure : Dimension := base .mass - base .length - 2 • base .time
def InversePressure : Dimension := -Pressure
def Frequency : Dimension := -base .time
def MolarVolume : Dimension := Volume - base .amount
def AdsorptionRateConst : Dimension := Frequency - Pressure

private def ratio {d : Dimension} (x y : Quantity d) : Quantity Dimensionless :=
  Quantity.cast (sub_self d) (x / y)

private def scale {d : Dimension} (q : Quantity d) (s : Quantity Dimensionless) : Quantity d :=
  Quantity.cast (add_zero d) (q * s)

private def expQ (x : Quantity Dimensionless) : Quantity Dimensionless := ⟨Real.exp x.value⟩

/-- Thermal energy per mole, in J/mol. -/
def molarThermalEnergy (T : Quantity Temperature) : Quantity MolarEnergy :=
  Quantity.cast (by unfold MolarEntropy Entropy MolarEnergy Energy Temperature; abel)
    (gasConstant * T)

def molarActivationRatio (Ea : Quantity MolarEnergy) (T : Quantity Temperature) :
    Quantity Dimensionless :=
  ratio Ea (molarThermalEnergy T)

/-- Convert a molar barrier to joules per particle. -/
def particleEnergy (Ea : Quantity MolarEnergy) : Quantity Energy :=
  Quantity.cast (by unfold MolarEnergy Energy ReciprocalAmount; abel) (Ea / avogadroConstant)

def particleActivationRatio (Ea : Quantity Energy) (T : Quantity Temperature) :
    Quantity Dimensionless :=
  ratio Ea (Quantity.cast (sub_add_cancel _ _) (boltzmannConstant * T))

theorem molarActivationRatio_eq_particle (Ea : Quantity MolarEnergy) (T : Quantity Temperature) :
    molarActivationRatio Ea T = particleActivationRatio (particleEnergy Ea) T := by
  apply Quantity.ext
  change Ea.value / (gasConstant.value * T.value) =
    Ea.value / avogadroConstant.value / (boltzmannConstant.value * T.value)
  rw [gasConstant_value_eq, mul_assoc, div_div]

def arrheniusRate (A : Quantity Frequency) (Ea : Quantity MolarEnergy) (T : Quantity Temperature) :
    Quantity Frequency :=
  scale A (expQ ⟨-(molarActivationRatio Ea T).value⟩)

theorem arrheniusRate_value (A : Quantity Frequency) (Ea : Quantity MolarEnergy)
    (T : Quantity Temperature) :
    (arrheniusRate A Ea T).value =
      ArrheniusLaw.arrhenius A.value Ea.value gasConstant.value T.value := rfl

/-- One-electron thermal voltage in volts. -/
def thermalPotential (T : Quantity Temperature) : Quantity ElectricPotential :=
  Quantity.cast (by unfold MolarEnergy MolarCharge Charge ElectricPotential; abel)
    (molarThermalEnergy T / faradayConstant)

def nernstPotential (E0 : Quantity ElectricPotential) (T : Quantity Temperature)
    (nElec Q : Quantity Dimensionless) : Quantity ElectricPotential :=
  E0 - scale (Quantity.cast (sub_zero _) (thermalPotential T / nElec)) ⟨Real.log Q.value⟩

theorem nernstPotential_value (E0 : Quantity ElectricPotential) (T : Quantity Temperature)
    (nElec Q : Quantity Dimensionless) :
    (nernstPotential E0 T nElec Q).value =
      NernstEquation.nernst E0.value gasConstant.value T.value nElec.value faradayConstant.value
        Q.value := by
  change E0.value - gasConstant.value * T.value / faradayConstant.value / nElec.value *
    Real.log Q.value = _
  rw [div_div, mul_comm faradayConstant.value, NernstEquation.nernst]

def langmuirKOfRates (ka : Quantity AdsorptionRateConst) (kd : Quantity Frequency) :
    Quantity InversePressure :=
  Quantity.cast (by unfold AdsorptionRateConst InversePressure; abel) (ka / kd)

def langmuirCoverage (K : Quantity InversePressure) (p : Quantity Pressure) :
    Quantity Dimensionless :=
  let loading : Quantity Dimensionless := Quantity.cast (neg_add_cancel Pressure) (K * p)
  ratio loading (⟨1⟩ + loading)

def langmuirAdsorbed (nMax : Quantity Amount) (K : Quantity InversePressure)
    (p : Quantity Pressure) : Quantity Amount :=
  scale nMax (langmuirCoverage K p)

theorem langmuirCoverage_value (K : Quantity InversePressure) (p : Quantity Pressure) :
    (langmuirCoverage K p).value = LangmuirIsotherm.coverage K.value p.value := rfl

theorem langmuirAdsorbed_value (nMax : Quantity Amount) (K : Quantity InversePressure)
    (p : Quantity Pressure) :
    (langmuirAdsorbed nMax K p).value =
      LangmuirIsotherm.adsorbedAmount nMax.value K.value p.value := rfl

/-- Henry constant in the pressure per unit mole fraction convention. -/
def henryConstantQ (T : Quantity Temperature) (pRef : Quantity Pressure)
    (gas liq : Quantity MolarEnergy) : Quantity Pressure :=
  scale pRef (expQ (ratio (liq - gas) (molarThermalEnergy T)))

def henryPressure (H : Quantity Pressure) (x : Quantity Dimensionless) : Quantity Pressure :=
  scale H x

theorem henryConstantQ_value (T : Quantity Temperature) (pRef : Quantity Pressure)
    (gas liq : Quantity MolarEnergy) :
    (henryConstantQ T pRef gas liq).value =
      HenryLaw.henryConstant gasConstant.value T.value pRef.value gas.value liq.value := rfl

/-- The ideal-dilute liquid has activity `x`. -/
theorem henryPressure_of_equilibrium {T : Quantity Temperature} {pRef p : Quantity Pressure}
    {gas liq : Quantity MolarEnergy} {x : Quantity Dimensionless}
    (hT : 0 < T.value) (hpRef : 0 < pRef.value) (hp : 0 < p.value) (hx : 0 < x.value)
    (heq : HenryLaw.Equilibrium gasConstant.value T.value pRef.value gas.value liq.value
      p.value x.value) :
    p = henryPressure (henryConstantQ T pRef gas liq) x :=
  Quantity.ext (HenryLaw.pressure_eq_henry_mul_activity gasConstant_pos hT hpRef hp hx heq)

def totalVolume (n : Quantity Amount) (Vm : Quantity MolarVolume) : Quantity Volume :=
  Quantity.cast (by unfold Amount MolarVolume; abel) (n * Vm)

/-- Compare pressure work and thermal energy as quantities in joules. -/
def IdealGasQ (P : Quantity Pressure) (V : Quantity Volume) (n : Quantity Amount)
    (T : Quantity Temperature) : Prop :=
  (Quantity.cast (by unfold Pressure Volume Energy; abel) (P * V) : Quantity Energy) =
    Quantity.cast (by unfold Amount MolarEnergy Energy; abel) (n * molarThermalEnergy T)

theorem idealGasQ_iff (P : Quantity Pressure) (V : Quantity Volume) (n : Quantity Amount)
    (T : Quantity Temperature) :
    IdealGasQ P V n T ↔ P.value * V.value = n.value * gasConstant.value * T.value := by
  rw [mul_assoc]
  exact ⟨fun h => congrArg Quantity.value h, fun h => Quantity.ext h⟩

theorem idealGasQ_iff_molar (P : Quantity Pressure) (Vm : Quantity MolarVolume)
    (n : Quantity Amount) (T : Quantity Temperature) (hn : n.value ≠ 0) :
    IdealGasQ P (totalVolume n Vm) n T ↔ P.value * Vm.value = gasConstant.value * T.value := by
  rw [idealGasQ_iff, totalVolume, Quantity.cast_value, Quantity.mul_value,
    mul_left_comm, mul_assoc n.value, mul_right_inj' hn]

/-! ## Bounds from exact SI values -/

private theorem gasConstant_exact : gasConstant.value = 8.31446261815324 := by
  norm_num [gasConstant_value_eq, avogadroConstant, boltzmannConstant]

private theorem faradayConstant_exact : faradayConstant.value = 96485.3321233100184 := by
  norm_num [faradayConstant_value_eq, avogadroConstant, elementaryCharge]

theorem gasConstant_si_bounds :
    8.31446 < gasConstant.value ∧ gasConstant.value < 8.31447 := by
  norm_num [gasConstant_exact]

theorem faradayConstant_si_bounds :
    96485.33 < faradayConstant.value ∧ faradayConstant.value < 96485.34 := by
  norm_num [faradayConstant_exact]

theorem thermalPotential_298_15K_bounds :
    0.025692 < (thermalPotential ⟨298.15⟩).value ∧
      (thermalPotential ⟨298.15⟩).value < 0.025693 := by
  norm_num [thermalPotential, molarThermalEnergy, gasConstant_exact, faradayConstant_exact]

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

theorem idealGas_molarVolume_273_15K_101325Pa_bounds :
    0.022413 < (molarThermalEnergy ⟨273.15⟩).value / 101325 ∧
      (molarThermalEnergy ⟨273.15⟩).value / 101325 < 0.022415 := by
  norm_num [molarThermalEnergy, gasConstant_exact]

theorem arrhenius_ratio_298K_308K_50kJ_bounds (A : Quantity Frequency) (hA : 0 < A.value) :
    1.9255 < (arrheniusRate A ⟨50000⟩ ⟨308⟩).value / (arrheniusRate A ⟨50000⟩ ⟨298⟩).value ∧
      (arrheniusRate A ⟨50000⟩ ⟨308⟩).value / (arrheniusRate A ⟨50000⟩ ⟨298⟩).value < 1.9256 := by
  simp only [arrheniusRate_value, ArrheniusLaw.arrhenius, mul_div_mul_left _ _ hA.ne',
    ← Real.exp_sub]
  let x := -(50000 / (gasConstant.value * 308)) - -(50000 / (gasConstant.value * 298))
  have hx : |x| ≤ 1 := by norm_num [x, gasConstant_exact]
  have h := Real.exp_bound hx (n := 8) (by norm_num)
  obtain ⟨hu, hl⟩ := abs_sub_le_iff.mp h
  refine ⟨lt_of_lt_of_le ?_ (sub_le_comm.mp hl), lt_of_le_of_lt (sub_le_iff_le_add.mp hu) ?_⟩ <;>
    norm_num [x, gasConstant_exact, Finset.sum_range_succ, Nat.factorial]

/-! ## Positive inputs and their consequences -/

structure ModelAssumptions where
  T : Quantity Temperature
  T_pos : 0 < T.value
  P : Quantity Pressure
  P_pos : 0 < P.value
  V : Quantity Volume
  V_pos : 0 < V.value
  nMol : Quantity Amount
  nMol_pos : 0 < nMol.value
  nElec : Quantity Dimensionless
  nElec_pos : 0 < nElec.value
  Q : Quantity Dimensionless
  Q_pos : 0 < Q.value
  A : Quantity Frequency
  A_pos : 0 < A.value
  Ea : Quantity MolarEnergy
  Ea_pos : 0 < Ea.value
  ka : Quantity AdsorptionRateConst
  ka_pos : 0 < ka.value
  kd : Quantity Frequency
  kd_pos : 0 < kd.value
  nMax : Quantity Amount
  nMax_pos : 0 < nMax.value
  p : Quantity Pressure
  p_pos : 0 < p.value
  pRef : Quantity Pressure
  pRef_pos : 0 < pRef.value
  x : Quantity Dimensionless
  x_pos : 0 < x.value

/-- One mole at room temperature and one atmosphere, with a 50 kJ/mol barrier. -/
theorem modelAssumptions_nonempty : Nonempty ModelAssumptions :=
  ⟨{ T := ⟨298.15⟩, T_pos := by norm_num
     P := ⟨101325⟩, P_pos := by norm_num
     V := ⟨gasConstant.value * 298.15 / 101325⟩
     V_pos := div_pos (mul_pos gasConstant_pos (by norm_num)) (by norm_num)
     nMol := ⟨1⟩, nMol_pos := zero_lt_one
     nElec := ⟨2⟩, nElec_pos := by norm_num
     Q := ⟨10⟩, Q_pos := by norm_num
     A := ⟨10 ^ 12⟩, A_pos := by norm_num
     Ea := ⟨50000⟩, Ea_pos := by norm_num
     ka := ⟨0.001⟩, ka_pos := by norm_num
     kd := ⟨1⟩, kd_pos := zero_lt_one
     nMax := ⟨0.001⟩, nMax_pos := by norm_num
     p := ⟨1000⟩, p_pos := by norm_num
     pRef := ⟨100000⟩, pRef_pos := by norm_num
     x := ⟨0.01⟩, x_pos := by norm_num }⟩

/-- Bounds for the rate and uptake, the zero-voltage criterion, the equilibrium
pressure law and the molar form of the gas equation for one set of inputs. -/
theorem modelAssumptions_bridge (M : ModelAssumptions) :
    0 < (arrheniusRate M.A M.Ea M.T).value ∧
    (arrheniusRate M.A M.Ea M.T).value < M.A.value ∧
    (∀ E0 : Quantity ElectricPotential, (nernstPotential E0 M.T M.nElec M.Q).value = 0 ↔
      Real.log M.Q.value = M.nElec.value * faradayConstant.value * E0.value /
        (molarThermalEnergy M.T).value) ∧
    (langmuirAdsorbed M.nMax (langmuirKOfRates M.ka M.kd) M.p).value ∈ Set.Ioo 0 M.nMax.value ∧
    (∀ gas liq : Quantity MolarEnergy,
      HenryLaw.Equilibrium gasConstant.value M.T.value M.pRef.value gas.value liq.value
        M.p.value M.x.value →
      M.p = henryPressure (henryConstantQ M.T M.pRef gas liq) M.x) ∧
    0 < M.V.value / M.nMol.value ∧
    (IdealGasQ M.P M.V M.nMol M.T ↔
      M.V.value / M.nMol.value = (molarThermalEnergy M.T).value / M.P.value) := by
  let state := UnitsBridge.thermalStateOfQuantity M.T M.T_pos
  have hK : 0 < (langmuirKOfRates M.ka M.kd).value := div_pos M.ka_pos M.kd_pos
  refine ⟨ArrheniusLaw.arrhenius_pos M.A_pos,
    ArrheniusLaw.arrhenius_lt_preExp M.A_pos M.Ea_pos state.R_pos state.T_pos, ?_, ?_,
    fun _ _ => henryPressure_of_equilibrium M.T_pos M.pRef_pos M.p_pos M.x_pos,
    div_pos M.V_pos M.nMol_pos, ?_⟩
  · intro E0
    rw [nernstPotential_value]
    exact NernstEquation.nernst_eq_zero_iff M.Q_pos (mul_pos gasConstant_pos M.T_pos).ne'
      (mul_pos M.nElec_pos faradayConstant_pos).ne'
  · exact ⟨mul_pos M.nMax_pos (LangmuirIsotherm.coverage_pos hK M.p_pos),
      mul_lt_of_lt_one_right M.nMax_pos (LangmuirIsotherm.coverage_lt_one hK M.p_pos)⟩
  · rw [idealGasQ_iff, div_eq_div_iff M.nMol_pos.ne' M.P_pos.ne', mul_comm M.V.value,
      mul_comm _ M.nMol.value, mul_assoc]
    rfl

end
end FormalChem.Foundations.DimensionalChains
