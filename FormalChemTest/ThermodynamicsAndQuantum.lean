/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import Chemlib.Thermodynamics.VanDerWaalsCounterexample
public import FormalChem.QuantumChemistry.ThomasFermi
public import FormalChem.QuantumChemistry.UniformElectronGas
public import FormalChem.QuantumChemistry.CoupledCluster
public import FormalChem.QuantumChemistry.RoothaanHall
public import FormalChem.PolymerAndSoftMatter.ZimmDynamics

@[expose] public section

namespace FormalChemTest.ThermodynamicsAndQuantum

open FormalChem.QuantumChemistry
open Chemlib.Thermodynamics Chemlib.Thermodynamics.VanDerWaals MeasureTheory
open FormalChem.PolymerAndSoftMatter.ZimmDynamics

example : pressure 1 0 1 1 2 < pressure 0 1 1 1 2 :=
  VanDerWaalsCounterexample.attraction_below_ideal.2.trans
    VanDerWaalsCounterexample.excluded_volume_above_ideal.2

open ThomasFermi CoordinateScaling in
example {d : VirialTheorem.Space → ℝ} (hd : Integrable d)
    (hk : Integrable (pairKernel d d)) : 0 ≤ hartree d :=
  hartree_nonneg hd hk

open UniformElectronGas ThomasFermi in
example : secondVariation (gaussian 1) (gaussian 1) < 0 :=
  gaussian_secondVariation.2

open CoupledCluster NormedSpace in
example {n : ℕ} (m : CoupledCluster.CoupledClusterAmplitudeModel n) :
    exp (coords m.T) * exp (-(coords m.T)) = 1 :=
  (exponential_inverse m).1

open RoothaanHall in
example : twoSiteStep (twoSiteStep (twoSiteDensity 0)) = twoSiteDensity 0 ∧
    twoSiteStep (twoSiteDensity 0) ≠ twoSiteDensity 0 := by
  obtain ⟨hne, _, _, h₀, h₁, _⟩ := two_site_cycle
  rw [h₀]
  exact ⟨h₁, hne.symm⟩

example (m : ZimmDynamicsModel) {n : ℝ} (hn : 0 < n) :
    m.modeTime (1 / 2) n 1 =
      m.dragFactor * m.eta * (m.size (1 / 2) n) ^ 3 / (3 * m.kB * m.T) :=
  m.longest_time_size hn

end FormalChemTest.ThermodynamicsAndQuantum
