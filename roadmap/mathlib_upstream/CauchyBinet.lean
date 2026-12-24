/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import Mathlib.LinearAlgebra.ExteriorPower.Basis

/-!
# Rectangular Cauchy–Binet and Gram determinants
-/

public section

open Module

namespace Matrix

noncomputable section

variable {m : ℕ} {ι : Type*} [Fintype ι] [LinearOrder ι] {R : Type*} [CommRing R]

/-- Increasing enumeration of the selected indices, shared by both minors. -/
def minorIndex (s : Set.powersetCard ι m) : Fin m ↪o ι :=
  Set.powersetCard.ofFinEmbEquiv.symm s

/-- Rectangular Cauchy-Binet, with each subset counted once. -/
theorem det_mul_eq_sum_minor_mul_minor (A : Matrix (Fin m) ι R) (B : Matrix ι (Fin m) R) :
    (A * B).det = ∑ s : Set.powersetCard ι m,
      (A.submatrix id (minorIndex s)).det * (B.submatrix (minorIndex s) id).det := by
  classical
  let b := Pi.basisFun R ι
  let form := (detRowAlternating (n := Fin m) (R := R)).compLinearMap B.vecMulLinear
  let L := exteriorPower.alternatingMapLinearEquiv form
  let w := exteriorPower.ιMulti R m A
  have hprod : L w = (A * B).det := by
    rw [show L w = form A from exteriorPower.alternatingMapLinearEquiv_apply_ιMulti form A]
    rfl
  have hminor (s : Set.powersetCard ι m) :
      L (b.exteriorPower m s) = (B.submatrix (minorIndex s) id).det := by
    rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family]
    change exteriorPower.alternatingMapLinearEquiv form _ = _
    rw [exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
    change det (of fun i j => ((b (minorIndex s i)) ᵥ* B) j) = _
    simp only [b, Pi.basisFun_apply, single_one_vecMul]
    rfl
  have hcoord (s : Set.powersetCard ι m) :
      (b.exteriorPower m).repr w s = (A.submatrix id (minorIndex s)).det := by
    rw [exteriorPower.basis_repr_apply]
    exact (exteriorPower.ιMultiDual_apply_ιMulti R m b s (fun i j => A i j)).trans (by
      simp only [b, Basis.coord_apply, Pi.basisFun_repr]
      rfl)
  have h := congrArg L ((b.exteriorPower m).sum_repr w)
  simpa only [map_sum, map_smul, hcoord, hminor, smul_eq_mul, hprod] using h.symm

/-- The row Gram determinant is the sum of squares of maximal column minors. -/
theorem det_mul_transpose_eq_sum_sq (A : Matrix (Fin m) ι R) :
    (A * Aᵀ).det = ∑ s : Set.powersetCard ι m, (A.submatrix id (minorIndex s)).det ^ 2 := by
  rw [det_mul_eq_sum_minor_mul_minor]
  simp only [← transpose_submatrix, det_transpose, pow_two]

/-- The column Gram determinant is the sum of squares of maximal row minors. -/
theorem det_transpose_mul_eq_sum_sq (A : Matrix ι (Fin m) R) :
    (Aᵀ * A).det = ∑ s : Set.powersetCard ι m, (A.submatrix (minorIndex s) id).det ^ 2 := by
  simpa only [transpose_transpose, ← transpose_submatrix, det_transpose] using
    det_mul_transpose_eq_sum_sq Aᵀ

end

end Matrix
