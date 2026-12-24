/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import Mathlib.Algebra.Order.Rearrangement
public import Mathlib.Analysis.Convex.Birkhoff

/-!
# Rearrangement over doubly stochastic matrices
-/

public section

namespace Monovary

variable {n K : Type*} [Fintype n] [DecidableEq n] [Field K]

/-- Evaluating any cost on a Birkhoff decomposition gives its average over matchings. -/
private theorem permutation_average (c : n → n → K) (w : Equiv.Perm n → K) :
    (∑ i, ∑ j, (∑ σ : Equiv.Perm n, w σ • σ.permMatrix K) i j * c i j) =
      ∑ σ, w σ * ∑ i, c i (σ i) := by
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul]
  calc
    _ = ∑ i, ∑ σ : Equiv.Perm n, ∑ j, w σ * σ.permMatrix K i j * c i j := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
    _ = _ := by
      rw [Finset.sum_comm]
      simp [Equiv.toPEquiv_apply, mul_ite, ite_mul, Finset.mul_sum]

variable [LinearOrder K] [IsStrictOrderedRing K]

/-- The identity coupling attains the maximum product pairing among doubly
stochastic matrices whenever the two lists vary in the same order. -/
theorem doublyStochastic_rearrangement {f g : n → K} (hfg : Monovary f g)
    {D : Matrix n n K} (hD : D ∈ doublyStochastic K n) :
    (∑ i, ∑ j, D i j * (f i * g j)) ≤ ∑ i, f i * g i := by
  obtain ⟨w, hw, hsum, rfl⟩ := exists_eq_sum_perm_of_mem_doublyStochastic hD
  rw [permutation_average (fun i j => f i * g j)]
  calc
    _ ≤ ∑ σ, w σ * ∑ i, f i * g i := Finset.sum_le_sum fun σ _ =>
      mul_le_mul_of_nonneg_left (hfg.sum_mul_comp_perm_le_sum_mul (σ := σ)) (hw σ)
    _ = _ := by rw [← Finset.sum_mul, hsum, one_mul]

/-- The maximum is attained, even when the common index type is empty. -/
theorem doublyStochastic_maximum {f g : n → K} (hfg : Monovary f g) :
    IsGreatest {r | ∃ D ∈ doublyStochastic K n, (∑ i, ∑ j, D i j * (f i * g j)) = r}
      (∑ i, f i * g i) := by
  constructor
  · refine ⟨1, (doublyStochastic K n).one_mem, ?_⟩
    simp [Matrix.one_apply, ite_mul]
  · rintro _ ⟨D, hD, rfl⟩
    exact doublyStochastic_rearrangement hfg hD

end Monovary
