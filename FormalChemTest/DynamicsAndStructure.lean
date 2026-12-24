/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import FormalChem.Dynamics.HopfBifurcation
public import FormalChem.Dynamics.CenterManifold
public import FormalChem.Dynamics.StableManifold
public import FormalChem.Dynamics.PoincareBendixson
public import FormalChem.QuantumChemistry.JahnTeller
public import FormalChem.Structure.StereoisomerCounting
public import FormalChem.Structure.TreeIsomorphism
public import FormalChem.Composition.PassiveNetworks

@[expose] public section

namespace FormalChemTest.DynamicsAndStructure

open Filter Topology FormalChem.Dynamics FormalChem.Structure
open FormalChem.QuantumChemistry.JahnTeller
open FormalChem.Composition.PassiveNetworks.Examples

example {F : ℝ → HopfBifurcation.Plane → HopfBifurcation.Plane}
    (m : HopfBifurcation.FlowAssumptions F) :
    ∃ q T : ℝ → ℝ, Tendsto T (𝓝 0) (𝓝 (2 * Real.pi / m.w)) ∧
      ∀ᶠ r in 𝓝[>] (0 : ℝ), Chemlib.Dynamics.BendixsonDulac.IsPeriodicOrbit
        (F (r ^ 2 * q r)) (m.flow (r ^ 2 * q r) · (r, 0)) (T r) := by
  obtain ⟨q, T, _, _, _, _, _, lim, _, cycles, _⟩ := HopfBifurcation.planar_hopf m
  exact ⟨q, fun r => T (r, q r), lim, cycles.mono fun _ h => h.2⟩

example {δ : ℝ} (h : 0 < δ) :
    ∃ (T : ℝ) (p : ℝ → ℝ × ℝ), 0 < T ∧ ‖p 0‖ < δ ∧
      (∀ t ∈ Set.Icc 0 T, HasDerivAt p (CenterManifold.quadraticField (p t)) t) ∧
      ‖p T‖ = 1 := by
  obtain ⟨_, T, p, _, _, near, ht, start, ode, _, exit⟩ :=
    CenterManifold.quadratic_instability δ 1 h one_pos
  exact ⟨T, p, ht, start.symm ▸ near, ode, exit⟩

example (x : ℝ) :
    Tendsto (fun t => StableManifold.saddleFlow t (x, x ^ 2 / 3)) atTop (𝓝 0) :=
  (StableManifold.saddle_exact_manifolds x _).1.mpr (by ring)

example (A a B b : ℝ) :
    Chemlib.Dynamics.BendixsonDulac.omegaSet (PoincareBendixson.hopfPath A a) =
      Chemlib.Dynamics.BendixsonDulac.omegaSet (PoincareBendixson.hopfPath B b) := by
  rw [PoincareBendixson.hopf_omega, PoincareBendixson.hopf_omega]

example : Triangle.distortion ∈ Triangle.doubletModes ∧ Triangle.distortion ≠ 0 := by
  have h := Triangle.nonlinear_instability 0 1 1 one_pos one_pos
  exact ⟨h.1, h.2.1⟩

example : StereoisomerCounting.TetraCounts ![1, 1, 1, 1] 2 1 0 1 :=
  StereoisomerCounting.tetrahedral_compositions.2.2.2.2

open TreeIsomorphism in
example : unrootedCanon reindexedButane ≠ unrootedCanon isobutane :=
  butane_reindexing.2.symm ▸ butane_isobutane_distinguished.1

example {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (v i w j : ℝ) :
    (terminal v i, terminal w j) ∈ ((resistor r hr).series (resistor s hs)).blackBox ↔
      v - w = (r + s) * i ∧ j = i :=
  series_resistance hr hs v i w j

end FormalChemTest.DynamicsAndStructure
