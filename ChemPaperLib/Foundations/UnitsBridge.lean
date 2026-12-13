import ChemPaperLib.Foundations.Premises
import ChemPaperLib.Foundations.Units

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

namespace ChemPaperLib.Foundations.UnitsBridge
open ChemPaperLib.Foundations.Units
open ChemPaperLib.Foundations.Premises
noncomputable section

def gasConstantOfUnits : Premises.GasConstant :=
  ⟨Units.gasConstant.value, Units.gasConstant_pos⟩

def boltzmannConstantOfUnits : Premises.BoltzmannConstant :=
  ⟨Units.boltzmannConstant.value, Units.boltzmannConstant_pos⟩

def faradayConstantOfUnits : Premises.FaradayConstant :=
  ⟨Units.faradayConstant.value, Units.faradayConstant_pos⟩

def planckConstantOfUnits : Premises.PlanckConstant :=
  ⟨Units.planckConstant.value, Units.planckConstant_pos⟩

def temperatureOf (T : ℝ) (hT : 0 < T) : Premises.PositiveTemperature := ⟨T, hT⟩

def thermalStateOf (T : ℝ) (hT : 0 < T) : Premises.ThermalState :=
  { T := T, T_pos := hT, R := Units.gasConstant.value, R_pos := Units.gasConstant_pos }

def thermalStateOfQuantity (T : Quantity (Units.base .temperature)) (hT : 0 < T.value) :
    Premises.ThermalState :=
  thermalStateOf T.value hT

theorem gasConstantOfUnits_R : gasConstantOfUnits.R = Units.gasConstant.value := rfl
theorem boltzmannConstantOfUnits_kB : boltzmannConstantOfUnits.kB = Units.boltzmannConstant.value := rfl
theorem faradayConstantOfUnits_F : faradayConstantOfUnits.F = Units.faradayConstant.value := rfl
theorem planckConstantOfUnits_h : planckConstantOfUnits.h = Units.planckConstant.value := rfl
theorem thermalStateOf_T (T : ℝ) (hT : 0 < T) : (thermalStateOf T hT).T = T := rfl
theorem thermalStateOf_R (T : ℝ) (hT : 0 < T) : (thermalStateOf T hT).R = Units.gasConstant.value := rfl
theorem thermalStateOfQuantity_value (T : Quantity (Units.base .temperature)) (hT : 0 < T.value) :
    (thermalStateOfQuantity T hT).T = T.value := rfl

/-- Transported from `Units.gasConstant_value_eq` (definitional in `Units.lean:106`). -/
theorem gasConstantOfUnits_eq_avogadro_mul_boltzmann :
    gasConstantOfUnits.R = Units.avogadroConstant.value * boltzmannConstantOfUnits.kB :=
  Units.gasConstant_value_eq

/-- Transported from `Units.faradayConstant_value_eq` (definitional in `Units.lean:109`). -/
theorem faradayConstantOfUnits_eq_avogadro_mul_elementaryCharge :
    faradayConstantOfUnits.F = Units.avogadroConstant.value * Units.elementaryCharge.value :=
  Units.faradayConstant_value_eq

/-- Molar and molecular thermal energy scales agree: `R * T = N_A * (k_B * T)`. -/
theorem molarEnergy_eq_avogadro_mul_molecularEnergy (T : ℝ) (hT : 0 < T) :
    (thermalStateOf T hT).R * T = Units.avogadroConstant.value * (boltzmannConstantOfUnits.kB * T) := by
  change Units.gasConstant.value * T = Units.avogadroConstant.value * (Units.boltzmannConstant.value * T)
  rw [Units.gasConstant_value_eq]
  ring

/-- The dimension of `R` differs from that of `k_B` by one reciprocal mole. -/
theorem gasConstant_dimension_sub_boltzmann :
    Units.MolarEntropy - Units.Entropy = Units.ReciprocalAmount := by
  funext i
  simp [Units.MolarEntropy, Units.Entropy, Units.ReciprocalAmount, Units.base]

end
end ChemPaperLib.Foundations.UnitsBridge
