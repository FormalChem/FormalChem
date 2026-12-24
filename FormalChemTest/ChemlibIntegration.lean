/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
import FormalChem.ChemicalEngineering.TransportAndStoichiometryBridge
import FormalChem.QuantumChemistry.OperatorSymmetryBridge
import FormalChem.ChemicalEngineering.FilmTheory
import FormalChem.Kinetics.SurfaceCatalysis
import FormalChem.Electrochemistry.DonnanEquilibrium
import FormalChem.NuclearAndRadiochemistry.RadiochemicalYield

namespace FormalChemTest.ChemlibIntegration

open FormalChem.ChemicalEngineering FormalChem.Electrochemistry
open FormalChem.Kinetics FormalChem.NuclearAndRadiochemistry
open FormalChem.QuantumChemistry.OperatorSymmetryBridge
open Chemlib.Foundations.LinearTransportLaw Chemlib.Foundations.StoichiometricSystem
open Chemlib.Foundations.QuantityBridge Chemlib.Kinetics.ReversibleInterface
open Chemlib.QuantumChemistry.Operators
open Chemlib.NuclearAndRadiochemistry.RadiocarbonDating (activity)

example (a : TransportAndStoichiometryBridge.ModelAssumptions) (ξ : ℝ) :
    change a (fun _ => ξ) = ![-ξ, ξ, ξ, -ξ] :=
  TransportAndStoichiometryBridge.extent_coordinates a ξ

example (f : FilmTheory.ModelAssumptions) :
    J f.gas (f.bulkP - f.surfaceP) = J f.pressureSlab (f.surfaceP - f.slope * f.bulkC) :=
  f.gas_flux.trans f.pressure_flux.symm

example (m : DonnanEquilibrium.MembraneAssumptions) :
    m.transfer.Q = sameDimRatio m.salt m.negativeIon ∧
      m.inside - m.outside = m.transfer.nernstPotentialQ :=
  ⟨m.quotient_eq.1, m.voltage⟩

example {n : ℕ} (m : SurfaceCatalysis.ModelAssumptions n) (i : Fin (n + 1))
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    netFlux (m.edge i) ![x, y] = 0 ↔ y / x = m.ratio i := by
  have hd : ![x, y] ∈ domain (m.edge i) := ⟨hx, hy⟩
  exact (netFlux_eq_zero_iff (m.edge i) _ hd).trans (m.balance_iff i hx hy)

example {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A : selfAdjoint (H →L[ℂ] H)) (ψ : H) (s t : ℝ) :
    A.val.rayleighQuotient ((evolve A s).val ψ) =
      A.val.rayleighQuotient ((evolve A t).val ψ) :=
  (rayleigh_conserved A A (Commute.refl _) s ψ).trans
    (rayleigh_conserved A A (Commute.refl _) t ψ).symm

example (a : RadiochemicalYield.IsotopeDilutionAssumptions) :
    a.counts / a.efficiency = activity a.initial a.rate a.elapsed * a.fraction :=
  (div_eq_iff a.fraction_mem.1.ne').mp a.true_activity

end FormalChemTest.ChemlibIntegration
