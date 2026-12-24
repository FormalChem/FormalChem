/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import FormalChem.QuantumChemistry.OperatorSymmetryBridge
public import FormalChem.QuantumChemistry.JahnTeller

@[expose] public section

namespace Examples.QuantumSymmetrySelectionWorkflow

open FormalChem.QuantumChemistry.JahnTeller
open FormalChem.QuantumChemistry.OperatorSymmetryBridge
open Chemlib.QuantumChemistry.Operators

-- Take the undistorted energy from a normalized electronic state. Its free
-- evolution preserves this reference. Nonzero coupling to the triangle's
-- active doublet lowers one branch within every positive displacement bound.
example {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A : selfAdjoint (H →L[ℂ] H)) (ψ : H) (hψ : ‖ψ‖ = 1)
    {K F ε : ℝ} (hK : 0 < K) (hF : 0 < F) (hε : 0 < ε) :
    let E := A.val.rayleighQuotient ψ
    let M := Triangle.molecule E K F hK hF
    Triangle.distortion ∈ Triangle.doubletModes ∧
    ∃ (i : Fin 2) (q : ℝ), 0 < q ∧ q < ε ∧ ∀ t : ℝ,
      ‖(evolve A t).val ψ‖ = 1 ∧
      branchEnergy E K (M.hermitian.eigenvalues i) q <
        A.val.rayleighQuotient ((evolve A t).val ψ) := by
  obtain ⟨active, _, _, _, i, _, _, lower⟩ :=
    Triangle.nonlinear_instability (A.val.rayleighQuotient ψ) K F hK hF
  obtain ⟨q, hq, small, gain⟩ := lower ε hε
  refine ⟨active, i, q, hq, small, fun t => ⟨(norm_evolve A t ψ).trans hψ, ?_⟩⟩
  rw [rayleigh_conserved A A (Commute.refl _)]
  exact gain

end Examples.QuantumSymmetrySelectionWorkflow
