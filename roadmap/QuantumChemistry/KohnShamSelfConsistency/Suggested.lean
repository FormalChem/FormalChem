-- ROADMAP SPECIFICATION ONLY (not compiled by default lake build)
-- SPDX-License-Identifier: Apache-2.0

import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Finite-basis Kohn–Sham self-consistency

Open roadmap statement template excluded from `lake build` and `formalization.yaml`.
Use atomic units and a real orthonormal site basis. Fractional occupations are allowed.
-/

namespace Roadmap.QuantumChemistry.KohnShamSelfConsistency

open Matrix
noncomputable section

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ
variable {n : ℕ}

def ensemble (N : ℕ) (Γ : Mat n) : Prop :=
  Γᵀ = Γ ∧ Γ.PosSemidef ∧ (1 - Γ).PosSemidef ∧ Γ.trace = (N : ℝ)

def density (Γ : Mat n) : Fin n → ℝ := fun i => Γ i i

structure Model (n : ℕ) where
  core : Mat n
  symmetric : coreᵀ = core
  hxc : (Fin n → ℝ) → ℝ
  continuous : Continuous hxc

def energy (M : Model n) (Γ : Mat n) : ℝ :=
  (M.core * Γ).trace + M.hxc (density Γ)

def minimizes (M : Model n) (N : ℕ) (Γ : Mat n) : Prop :=
  ensemble N Γ ∧ ∀ D, ensemble N D → energy M Γ ≤ energy M D

/-- The site potential represents every directional derivative of the Hxc term. -/
def potential (M : Model n) (v : (Fin n → ℝ) → Fin n → ℝ) : Prop :=
  ∀ ρ d : Fin n → ℝ, HasDerivAt (fun t : ℝ => M.hxc (ρ + t • d)) (v ρ ⬝ᵥ d) 0

theorem density_apply (Γ : Mat n) (i : Fin n) : density Γ i = Γ i i := rfl

theorem free_potential :
    potential (⟨0, transpose_zero, fun _ => 0, continuous_const⟩ : Model 2)
      (fun _ => 0) := by
  intro ρ d
  simpa using (hasDerivAt_const (0 : ℝ) (0 : ℝ))

/-- Continuity alone suffices for existence at each allowed particle count. -/
theorem exists_minimizer (M : Model n) (N : ℕ) (hN : 0 < N) (hn : N < n) :
    ∃ Γ, minimizes M N Γ := by
  sorry

/-- A minimizer commutes with its effective Hamiltonian and minimizes its linearization. -/
theorem self_consistency (M : Model n) (N : ℕ) (hN : 0 < N) (hn : N < n)
    (v : (Fin n → ℝ) → Fin n → ℝ) (hv : potential M v)
    (Γ : Mat n) (hΓ : minimizes M N Γ) :
    let F := M.core + diagonal (v (density Γ))
    F * Γ = Γ * F ∧ ∀ D, ensemble N D → (F * Γ).trace ≤ (F * D).trace := by
  sorry

end
end Roadmap.QuantumChemistry.KohnShamSelfConsistency
