/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
import Mathlib.Basic.Real.Basic

/-!
# Symbolic parameters for thermodynamic models

Each primitive record pairs a real parameter with a proof of strict positivity.
Models can extend these records without assuming numerical values or physical laws.
The concrete, dimensioned constants have type `Quantity` in `ChemPaperLib.Foundations.Units`.
This module introduces no physical axioms, typeclasses, or `@[simp]` lemmas.

## ModelAssumptions

- **Premise structure**: `PositiveTemperature` (2 local fields — `T`, `T_pos`; no parent).
  `GasConstant` (2 local fields — `R`, `R_pos`; no parent). `BoltzmannConstant` (2 local fields —
  `kB`, `kB_pos`; no parent). `FaradayConstant` (2 local fields — `F`, `F_pos`; no parent).
  `PlanckConstant` (2 local fields — `h`, `h_pos`; no parent). `ThermalState` (0 local fields;
  extends `PositiveTemperature`, `GasConstant` with 4 inherited fields — `T`, `T_pos`, `R`,
  `R_pos`).
- **Physical idealizations**: Each physical scale is a symbolic positive real with no prescribed
  numerical calibration.
- **Validity regime**: The records require strict positivity only and impose no dimensionless
  approximation window.
- **Failure modes**: Zero temperature cannot supply a positive thermal scale for division by
  `R * T`.
- **Regime-independent results**: Each record admits a unit-valued witness independently of any
  constitutive law.
-/

namespace ChemPaperLib.Foundations.Premises

/-- Absolute temperature in kelvins. -/
structure PositiveTemperature where
  /-- Absolute temperature. -/
  T : ℝ
  T_pos : 0 < T

/-- Molar gas constant. -/
structure GasConstant where
  /-- Molar gas constant. -/
  R : ℝ
  R_pos : 0 < R

/-- Boltzmann constant. -/
structure BoltzmannConstant where
  /-- Boltzmann constant. -/
  kB : ℝ
  kB_pos : 0 < kB

/-- Faraday constant. -/
structure FaradayConstant where
  /-- Faraday constant. -/
  F : ℝ
  F_pos : 0 < F

/-- Planck constant. -/
structure PlanckConstant where
  /-- Planck constant. -/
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
