import Mathlib.Basic.Real.Basic

/-!
# Symbolic parameters for thermodynamic models

Each primitive record pairs a real parameter with a proof of strict positivity.
Models can extend these records without assuming numerical values or physical laws.
The concrete, dimensioned constants have type `Quantity` in `ChemPaperLib.Foundations.Units`.
This module introduces no physical axioms, typeclasses, or `@[simp]` lemmas.
-/

namespace ChemPaperLib.Foundations.Premises

/-- Absolute temperature in kelvins. -/
structure PositiveTemperature where
  T : ℝ
  T_pos : 0 < T

/-- Molar gas constant. -/
structure GasConstant where
  R : ℝ
  R_pos : 0 < R

/-- Boltzmann constant. -/
structure BoltzmannConstant where
  kB : ℝ
  kB_pos : 0 < kB

/-- Faraday constant. -/
structure FaradayConstant where
  F : ℝ
  F_pos : 0 < F

/-- Planck constant. -/
structure PlanckConstant where
  h : ℝ
  h_pos : 0 < h

/-- Absolute temperature together with the molar gas constant. -/
structure ThermalState extends PositiveTemperature, GasConstant

theorem positiveTemperature_nonempty : Nonempty PositiveTemperature :=
  ⟨⟨1, zero_lt_one⟩⟩

theorem gasConstant_nonempty : Nonempty GasConstant :=
  ⟨⟨1, zero_lt_one⟩⟩

theorem boltzmannConstant_nonempty : Nonempty BoltzmannConstant :=
  ⟨⟨1, zero_lt_one⟩⟩

theorem faradayConstant_nonempty : Nonempty FaradayConstant :=
  ⟨⟨1, zero_lt_one⟩⟩

theorem planckConstant_nonempty : Nonempty PlanckConstant :=
  ⟨⟨1, zero_lt_one⟩⟩

theorem thermalState_nonempty : Nonempty ThermalState :=
  ⟨{ T := 1, T_pos := zero_lt_one, R := 1, R_pos := zero_lt_one }⟩

end ChemPaperLib.Foundations.Premises
