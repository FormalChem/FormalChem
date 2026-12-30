/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import FormalChem.ChemicalEngineering.TransportAndStoichiometryBridge
public import FormalChem.ChemicalEngineering.FilmTheory
public import FormalChem.Electrochemistry.DonnanEquilibrium

@[expose] public section

namespace Examples.ElectrochemicalTransportWorkflow

open FormalChem.ChemicalEngineering FormalChem.Electrochemistry.DonnanEquilibrium
open TransportAndStoichiometryBridge
open Chemlib.Foundations.Units Chemlib.Foundations.StoichiometricSystem

-- Calibrate the one-electron cell against the membrane's cation transfer potential.
-- In steady operation every mole absorbed by the films feeds one reduction event.
example (cell : TransportAndStoichiometryBridge.TransportStoichiometryModel)
    (film : FilmTheory.TwoFilmModel) (m : MembraneAssumptions)
    (E : Quantity ElectricPotential) (s : OneElectron) (calibration : s.val = m.transfer)
    (steady : film.flux = rate cell s E) :
    film.bulkP = film.slope * film.bulkC ↔ E = m.inside - m.outside := by
  have resistance_pos := add_pos (div_pos film.gas.thickness_pos film.gas.D_pos)
    (div_pos film.liquid.thickness_pos (mul_pos film.liquid.D_pos film.solubility_pos))
  have stopped : film.bulkP = film.slope * film.bulkC ↔ rate cell s E = 0 := by
    rw [← sub_eq_zero, film.pressure_balance, mul_eq_zero,
      or_iff_right resistance_pos.ne', steady]
  rw [m.voltage, ← calibration, ← stationary_iff cell, stopped]
  constructor
  · intro h
    rw [h]
    exact change_zero cell
  · intro h
    rw [extent_coordinates] at h
    exact congrFun h 1

end Examples.ElectrochemicalTransportWorkflow
