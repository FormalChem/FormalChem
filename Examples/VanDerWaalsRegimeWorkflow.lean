/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import Chemlib.Thermodynamics.VanDerWaalsCounterexample
public import FormalChem.Thermodynamics.VirialExpansion

@[expose] public section

namespace Examples.VanDerWaalsRegimeWorkflow

open Chemlib.Thermodynamics.VanDerWaalsCounterexample
open FormalChem.Thermodynamics.VirialExpansion
open Chemlib.Thermodynamics.VanDerWaals

-- At finite density the positive virial tail must offset a negative linear term
-- if the pressure happens to coincide with the ideal value.
example {a b R T ρ : ℝ} (m : VanDerWaalsParameters a b R) (hT : 0 < T)
    (hρ : 0 < ρ) (hV : b < 1 / ρ)
    (balance : a / (1 / ρ) ^ 2 = R * T * b / ((1 / ρ) * (1 / ρ - b))) :
    vdwZ a b R T ρ = 1 ∧ T < vdwBoyle a b R := by
  have hx := (lt_div_iff₀ hρ).mp hV
  have hz : vdwZ a b R T ρ = 1 := by
    rw [← compressibility_pressure_eq (mul_pos m.gasConstant_pos hT).ne' hρ.ne' hx]
    exact (compressibility_eq_one_iff m.excludedVolume_pos.le hV m.gasConstant_pos hT).mpr
      balance
  refine ⟨hz, (vdwSecond_sign m hT).1.mp ?_⟩
  have tail := vdwRemainder_gt_quadratic (a := a) (R := R) (T := T)
    (mul_pos m.excludedVolume_pos hρ) hx
  rw [hz] at tail
  apply (mul_lt_mul_iff_left₀ hρ).mp
  rw [zero_mul]
  have h₃ : 0 ≤ vdwThird b * ρ ^ 2 := mul_nonneg (sq_nonneg b) (sq_nonneg ρ)
  linarith

end Examples.VanDerWaalsRegimeWorkflow
