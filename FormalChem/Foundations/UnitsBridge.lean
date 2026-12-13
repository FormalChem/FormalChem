import Chemlib.Foundations.Premises
import Chemlib.Foundations.Units

/-!
# Units ↔ Premises bridge

`Foundations/Units.lean` carries dimensioned constants (`Quantity d`) with exact 2019 SI
rational values; `Foundations/Premises.lean` carries symbolic positive parameters (`T`, `R`,
`kB`, `F`, `h`) as bare `ℝ` fields so existing premise records keep protected theorem types.

This module is the typed adapter between the two registers. It introduces no new axiom,
no `@[simp]` lemma, and no typeclass instance, and it is not imported by `Premises.lean`
or `Units.lean`.

## Statement classification
- **Definitional projections (`rfl`)**: `gasConstantOfUnits_R`, `boltzmannConstantOfUnits_kB`,
  `faradayConstantOfUnits_F`, `planckConstantOfUnits_h`, `thermalStateOf_T`,
  `thermalStateOf_R`, `thermalStateOfQuantity_value`.
- **Transported existing `rfl` identities from `Units.lean:106-110`**:
  `gasConstantOfUnits_eq_avogadro_mul_boltzmann`,
  `faradayConstantOfUnits_eq_avogadro_mul_elementaryCharge`.
- **Algebraic and dimensional theorems (non-`rfl`)**:
  `molarEnergy_eq_avogadro_mul_molecularEnergy`, `gasConstant_dimension_sub_boltzmann`.
-/

namespace FormalChem.Foundations.UnitsBridge
open Chemlib.Foundations.Units
open Chemlib.Foundations.Premises
noncomputable section

def gasConstantOfUnits : Chemlib.Foundations.Premises.GasConstant :=
  ⟨Chemlib.Foundations.Units.gasConstant.value, Chemlib.Foundations.Units.gasConstant_pos⟩

def boltzmannConstantOfUnits : Chemlib.Foundations.Premises.BoltzmannConstant :=
  ⟨Chemlib.Foundations.Units.boltzmannConstant.value, Chemlib.Foundations.Units.boltzmannConstant_pos⟩

def faradayConstantOfUnits : Chemlib.Foundations.Premises.FaradayConstant :=
  ⟨Chemlib.Foundations.Units.faradayConstant.value, Chemlib.Foundations.Units.faradayConstant_pos⟩

def planckConstantOfUnits : Chemlib.Foundations.Premises.PlanckConstant :=
  ⟨Chemlib.Foundations.Units.planckConstant.value, Chemlib.Foundations.Units.planckConstant_pos⟩

def temperatureOf (T : ℝ) (hT : 0 < T) : Chemlib.Foundations.Premises.PositiveTemperature := ⟨T, hT⟩

def thermalStateOf (T : ℝ) (hT : 0 < T) : Chemlib.Foundations.Premises.ThermalState :=
  { T := T, T_pos := hT, R := Chemlib.Foundations.Units.gasConstant.value, R_pos := Chemlib.Foundations.Units.gasConstant_pos }

def thermalStateOfQuantity (T : Quantity (Chemlib.Foundations.Units.base .temperature)) (hT : 0 < T.value) :
    Chemlib.Foundations.Premises.ThermalState :=
  thermalStateOf T.value hT

theorem gasConstantOfUnits_R : gasConstantOfUnits.R = Chemlib.Foundations.Units.gasConstant.value := rfl
theorem boltzmannConstantOfUnits_kB : boltzmannConstantOfUnits.kB = Chemlib.Foundations.Units.boltzmannConstant.value := rfl
theorem faradayConstantOfUnits_F : faradayConstantOfUnits.F = Chemlib.Foundations.Units.faradayConstant.value := rfl
theorem planckConstantOfUnits_h : planckConstantOfUnits.h = Chemlib.Foundations.Units.planckConstant.value := rfl
theorem thermalStateOf_T (T : ℝ) (hT : 0 < T) : (thermalStateOf T hT).T = T := rfl
theorem thermalStateOf_R (T : ℝ) (hT : 0 < T) : (thermalStateOf T hT).R = Chemlib.Foundations.Units.gasConstant.value := rfl
theorem thermalStateOfQuantity_value (T : Quantity (Chemlib.Foundations.Units.base .temperature)) (hT : 0 < T.value) :
    (thermalStateOfQuantity T hT).T = T.value := rfl

/-- Transported from `Chemlib.Foundations.Units.gasConstant_value_eq` (definitional in `Units.lean:106`). -/
theorem gasConstantOfUnits_eq_avogadro_mul_boltzmann :
    gasConstantOfUnits.R = Chemlib.Foundations.Units.avogadroConstant.value * boltzmannConstantOfUnits.kB :=
  Chemlib.Foundations.Units.gasConstant_value_eq

/-- Transported from `Chemlib.Foundations.Units.faradayConstant_value_eq` (definitional in `Units.lean:109`). -/
theorem faradayConstantOfUnits_eq_avogadro_mul_elementaryCharge :
    faradayConstantOfUnits.F = Chemlib.Foundations.Units.avogadroConstant.value * Chemlib.Foundations.Units.elementaryCharge.value :=
  Chemlib.Foundations.Units.faradayConstant_value_eq

/-- Molar and molecular thermal energy scales agree: `R * T = N_A * (k_B * T)`. -/
theorem molarEnergy_eq_avogadro_mul_molecularEnergy (T : ℝ) (hT : 0 < T) :
    (thermalStateOf T hT).R * T = Chemlib.Foundations.Units.avogadroConstant.value * (boltzmannConstantOfUnits.kB * T) := by
  change Chemlib.Foundations.Units.gasConstant.value * T = Chemlib.Foundations.Units.avogadroConstant.value * (Chemlib.Foundations.Units.boltzmannConstant.value * T)
  rw [Chemlib.Foundations.Units.gasConstant_value_eq]
  ring

/-- The dimension of `R` differs from that of `k_B` by one reciprocal mole. -/
theorem gasConstant_dimension_sub_boltzmann :
    Chemlib.Foundations.Units.MolarEntropy - Chemlib.Foundations.Units.Entropy = Chemlib.Foundations.Units.ReciprocalAmount := by
  funext i
  simp [Chemlib.Foundations.Units.MolarEntropy, Chemlib.Foundations.Units.Entropy, Chemlib.Foundations.Units.ReciprocalAmount, Chemlib.Foundations.Units.base]

end
end FormalChem.Foundations.UnitsBridge
