/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import Chemlib.Meta.ChemTactics
public import Chemlib.Thermodynamics.ThermodynamicManifold
public import Chemlib.Structure.ConfigurationManifold
public import Chemlib.Kinetics.ReactionDiffusionMeasure
public import Chemlib.QuantumChemistry.Operators.Unbounded
public import Chemlib.StatisticalMechanics.ThermodynamicLimit
public import FormalChem.ChemicalEngineering.TransportAndStoichiometryBridge
public import FormalChem.QuantumChemistry.OperatorSymmetryBridge
public import FormalChem.ChemicalEngineering.FilmTheory
public import FormalChem.Kinetics.SurfaceCatalysis
public import FormalChem.Electrochemistry.DonnanEquilibrium
public import FormalChem.NuclearAndRadiochemistry.RadiochemicalYield

@[expose] public section

namespace FormalChemTest.ChemlibIntegration

open FormalChem.ChemicalEngineering FormalChem.Electrochemistry
open FormalChem.Kinetics FormalChem.NuclearAndRadiochemistry
open FormalChem.QuantumChemistry.OperatorSymmetryBridge
open Chemlib.Foundations.LinearTransportLaw Chemlib.Foundations.StoichiometricSystem
open Chemlib.Foundations.QuantityBridge Chemlib.Kinetics.ReversibleInterface
open Chemlib.QuantumChemistry.Operators
open Chemlib.NuclearAndRadiochemistry.RadiocarbonDating (activity)

example (a : TransportAndStoichiometryBridge.TransportStoichiometryModel) (ξ : ℝ) :
    change a (fun _ => ξ) = ![-ξ, ξ, ξ, -ξ] :=
  TransportAndStoichiometryBridge.extent_coordinates a ξ

example (f : FilmTheory.TwoFilmModel) :
    J f.gas (f.bulkP - f.surfaceP) = J f.pressureSlab (f.surfaceP - f.slope * f.bulkC) :=
  f.gas_flux.trans f.pressure_flux.symm

example (m : DonnanEquilibrium.MembraneAssumptions) :
    m.transfer.Q = sameDimRatio m.salt m.negativeIon ∧
      m.inside - m.outside = m.transfer.nernstPotentialQ :=
  ⟨m.quotient_eq.1, m.voltage⟩

example {n : ℕ} (m : SurfaceCatalysis.SurfaceCatalysisModel n) (i : Fin (n + 1))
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

open Chemlib.Foundations.Premises Chemlib.Foundations.Units

example (s : ThermalState) : 0 < (s.R * s.T)⁻¹ := by chemlib_pos

example : MolarVolume + Pressure = MolarEnergy := by chemlib_units

example (s : ThermalState) : 0 < s.R * s.T / s.T := by chemlib_simp_all

open Chemlib.Thermodynamics.ThermodynamicManifold

example (x : Plane) : idealGas.V x * idealGas.P x = idealGas.T x :=
  (mul_comm _ _).trans (idealGas_law x)

open Chemlib.Structure.ConfigurationManifold

example (V : ℝ) : (torsion V 3).Critical 0 := torsion_critical V 3 0 (by simp)

example {Ω : Type*} [MeasureTheory.MeasureSpace Ω]
    (q : Chemlib.Kinetics.ReactionDiffusionMeasure.Flow Ω) (t : ℝ) :
    0 ≤ q.entropy t + q.entropy 0 := add_nonneg (q.entropy_nonneg t) (q.entropy_nonneg 0)

example {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A : DenselyDefinedSymmetricOp H) (x : A.domain) : ‖A.op x‖ ≤ A.graphNorm x :=
  A.norm_op_le_graphNorm x

open Chemlib.StatisticalMechanics.ThermodynamicLimit.DimerGas

example : (gas 0 le_rfl 0).density = Real.log 2 := by
  rw [independent_pressure, Real.exp_zero, one_add_one_eq_two]

end FormalChemTest.ChemlibIntegration
