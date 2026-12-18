-- ROADMAP SPECIFICATION ONLY (not compiled by default lake build)
-- SPDX-License-Identifier: Apache-2.0

import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Microscopic Onsager–Casimir response

Open roadmap statement template excluded from `lake build` and `formalization.yaml`.
The scalar external field changes sign under time reversal. Response is the negative
initial slope of the equilibrium correlation, expressed directly via the generator.
-/

namespace Roadmap.Thermodynamics.OnsagerMicroscopicDerivation

noncomputable section

structure Model (Ω : Type*) [Fintype Ω] [Nonempty Ω] (n : ℕ) where
  π : Ω → ℝ
  positive : ∀ x, 0 < π x
  normalized : ∑ x, π x = 1
  rev : Ω → Ω
  involutive : Function.Involutive rev
  invariant : ∀ x, π (rev x) = π x
  Q : ℝ → Matrix Ω Ω ℝ
  rows : ∀ B x, ∑ y, Q B x y = 0
  rates : ∀ B x y, x ≠ y → 0 ≤ Q B x y
  balance : ∀ B x y, π x * Q B x y = π (rev y) * Q (-B) (rev y) (rev x)
  A : Fin n → Ω → ℝ
  centered : ∀ i, ∑ x, π x * A i x = 0
  ε : Fin n → ℝ
  sign : ∀ i, ε i = 1 ∨ ε i = -1
  parity : ∀ i x, A i (rev x) = ε i * A i x

variable {Ω : Type*} [Fintype Ω] [Nonempty Ω] {n : ℕ}

def response (M : Model Ω n) (B : ℝ) (i j : Fin n) : ℝ :=
  -(∑ x, ∑ y, M.π x * M.A i x * M.Q B x y * M.A j y)

def twoState : Model (Fin 2) 1 where
  π := fun _ => 1 / 2
  positive := by intro x; norm_num
  normalized := by norm_num [Fin.sum_univ_two]
  rev := id
  involutive := fun _ => rfl
  invariant := fun _ => rfl
  Q := fun _ => !![-1, 1; 1, -1]
  rows := by intro B x; fin_cases x <;> norm_num [Fin.sum_univ_two]
  rates := by intro B x y h; fin_cases x <;> fin_cases y <;> norm_num at *
  balance := by intro B x y; fin_cases x <;> fin_cases y <;> rfl
  A := fun _ => ![1, -1]
  centered := by intro i; norm_num [Fin.sum_univ_two]
  ε := fun _ => 1
  sign := fun _ => Or.inl rfl
  parity := by intro i x; simp

theorem twoState_response : response twoState 0 0 0 = 2 := by
  norm_num [response, twoState, Fin.sum_univ_two]

/-- Exchange of channels requires both the parity factors and field reversal. -/
theorem reciprocity (M : Model Ω n) (B : ℝ) (i j : Fin n) :
    response M B i j = M.ε i * M.ε j * response M (-B) j i := by
  sorry

/-- The dissipative quadratic form is nonnegative even at nonzero field. -/
theorem entropy_production (M : Model Ω n) (B : ℝ) (X : Fin n → ℝ) :
    0 ≤ ∑ i, ∑ j, X i * response M B i j * X j := by
  sorry

end
end Roadmap.Thermodynamics.OnsagerMicroscopicDerivation
