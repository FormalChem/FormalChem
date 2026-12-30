/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import FormalChem.Dynamics.HopfBifurcation
public import FormalChem.Dynamics.CenterManifold
public import FormalChem.Dynamics.PoincareBendixson

@[expose] public section

namespace Examples.DynamicalBifurcationWorkflow

open FormalChem.Dynamics CenterManifold PoincareBendixson
open scoped BoundedContinuousFunction

-- A planar concentration trace follows the normalized Hopf cycle on the
-- center graph. For each phase only one value of the fast variables can
-- return to its starting point after a full oscillation.
example {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    (m : CenterManifoldModel X Y) (rates : RateAssumptions m)
    (C : X ≃L[ℝ] (ℝ × ℝ))
    (trace : ∀ (h : X →ᵇ Y) (g : CenterGraph m h), LipschitzWith 1 h →
      ∀ t s, C (reducedFlow m g t (C.symm (unitCycle s))) = unitCycle (s + t)) :
    ∀ s, ∃! y : Y, m.flow (2 * Real.pi) (C.symm (unitCycle s), y) =
      (C.symm (unitCycle s), y) := by
  obtain ⟨h, g, hl, returns⟩ := HopfBifurcation.periodic_reduction rates
  intro s
  let x := C.symm (unitCycle s)
  have cycle : reducedFlow m g (2 * Real.pi) x = x := by
    apply C.injective
    unfold x
    rw [trace h g hl, hopf_cycle_periodic.periodic s, C.apply_symm_apply]
  have ret := returns hopf_cycle_periodic.positive
  refine ⟨h x, (ret (x, h x)).mpr (by simp [cycle]), ?_⟩
  exact fun y hy => ((ret (x, y)).mp hy).1

end Examples.DynamicalBifurcationWorkflow
