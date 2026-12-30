module

public import FormalChem.Foundations.WeylInequalities
public import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Hermitian inertia and Schur complements with a singular pivot

An invertible change of variables carries each definite subspace to one of
the same dimension. The variational characterization then preserves the sign
at every ordered rank. Block elimination uses the same congruence operation.

## Physical Scope

The spectra are those of finite complex Hermitian matrices. Inertia counts
multiplicities, including exact zeros. For a positive semidefinite pivot the
off-diagonal columns must be in its range, witnessed by a solution of `A * X = B`.
No inverse or rank threshold is used for that pivot. Principal minors are
compared on the same coordinates under positive semidefinite increments.
- Quantities use the units and types declared by this module.
- Positivity and regularity hypotheses mark its admissible regime.
- Equations follow the stated coordinates and constitutive conventions.
- Results cover the finite or asymptotic regime in their hypotheses.
- Behavior outside those hypotheses is not inferred by these results.
-/

@[expose] public section

noncomputable section

namespace FormalChem.Foundations.ComplexSylvesterSchur

open Matrix Chemlib.Foundations.CourantFischer
open scoped ComplexOrder InnerProductSpace

section Inertia

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {A B P : Matrix ι ι ℂ}

/-- Real quadratic value of a Hermitian matrix on complex Euclidean space. -/
def hermitianForm (A : Matrix ι ι ℂ) (x : EuclideanSpace ℂ ι) : ℝ :=
  RCLike.re (inner ℂ (A.toEuclideanLin x) x)

/-- For Hermitian matrices the real value recovers the entire complex scalar `xᴴ A x`. -/
theorem hermitianForm_eq_dotProduct (hA : A.IsHermitian) (x : EuclideanSpace ℂ ι) :
    (hermitianForm A x : ℂ) = star (WithLp.ofLp x) ⬝ᵥ (A *ᵥ WithLp.ofLp x) := by
  have hs := isSymmetric_toEuclideanLin_iff.mpr hA
  refine (hs.coe_re_inner_apply_self x).trans ?_
  rw [hs x x, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  rfl

/-- Congruence pulls back the quadratic value along the coordinate map. -/
theorem hermitianForm_congruence (A P : Matrix ι ι ℂ) (x : EuclideanSpace ℂ ι) :
    hermitianForm (Pᴴ * A * P) x = hermitianForm A (P.toEuclideanLin x) := by
  change RCLike.re (inner ℂ (toLpLin 2 2 (Pᴴ * A * P) x) x) = _
  rw [toLpLin_mul_same, toLpLin_mul_same]
  change RCLike.re (inner ℂ (Pᴴ.toEuclideanLin (A.toEuclideanLin (P.toEuclideanLin x))) x) = _
  rw [toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left]
  rfl

/-- Positive, negative and null indices of a Hermitian matrix, counted with multiplicity. -/
def inertia (hA : A.IsHermitian) : ℕ × ℕ × ℕ :=
  ({i | 0 < hA.eigenvalues i}.ncard, {i | hA.eigenvalues i < 0}.ncard,
    {i | hA.eigenvalues i = 0}.ncard)

private theorem sign_transfer (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hP : IsUnit P) (he : B = Pᴴ * A * P) (k : Fin (Fintype.card ι)) :
    (0 < hB.eigenvalues₀ k → 0 < hA.eigenvalues₀ k) ∧
    (hA.eigenvalues₀ k < 0 → hB.eigenvalues₀ k < 0) := by
  obtain ⟨W, hw, hinf⟩ := (courant_fischer_max_min hB k).1
  have hp : Function.Injective P.toEuclideanLin :=
    ((Module.End.isUnit_iff _).mp (hP.map (toLpLinAlgEquiv 2))).1
  have hd := (Submodule.equivMapOfInjective P.toEuclideanLin hp W).finrank_eq
  obtain ⟨_, ⟨_, ⟨x, hx, rfl⟩, hy, rfl⟩, hu⟩ :=
    exists_rayleigh_le hA k (W.map P.toEuclideanLin) (by rw [← hd, hw])
  have hx0 : x ≠ 0 := fun h => hy (by rw [h, map_zero])
  have hl := (subspace_extrema (A := B) W (fun h => hx0 (by simpa [h] using hx))).2.2
    (show rayleigh B x ∈ values B W from ⟨x, hx, hx0, rfl⟩)
  rw [hinf] at hl
  change hB.eigenvalues₀ k ≤ hermitianForm B x / ‖x‖ ^ 2 at hl
  change hermitianForm A (P.toEuclideanLin x) / ‖P.toEuclideanLin x‖ ^ 2 ≤ _ at hu
  have eq : hermitianForm B x = hermitianForm A (P.toEuclideanLin x) := by
    rw [he, hermitianForm_congruence]
  rw [eq] at hl
  have hdx := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hx0)
  have hdy := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hy)
  constructor
  · intro h
    have hv := (lt_div_iff₀ hdx).mp (h.trans_le hl)
    rw [zero_mul] at hv
    exact (div_pos hv hdy).trans_le hu
  · intro h
    have hv := (div_lt_iff₀ hdy).mp (hu.trans_lt h)
    rw [zero_mul] at hv
    exact hl.trans_lt (div_neg_of_neg_of_pos hv hdx)

/-- Every rank in the decreasing list preserves its sign under invertible congruence. -/
theorem ordered_sign_congruence (hA : A.IsHermitian) (hP : IsUnit P)
    (k : Fin (Fintype.card ι)) :
    let hB := isHermitian_conjTranspose_mul_mul P hA
    (0 < hB.eigenvalues₀ k ↔ 0 < hA.eigenvalues₀ k) ∧
    (hB.eigenvalues₀ k < 0 ↔ hA.eigenvalues₀ k < 0) ∧
    (hB.eigenvalues₀ k = 0 ↔ hA.eigenvalues₀ k = 0) := by
  intro hB
  have back : A = P⁻¹ᴴ * (Pᴴ * A * P) * P⁻¹ := by
    let := hP.invertible
    rw [Matrix.mul_assoc Pᴴ, ← Matrix.mul_assoc P⁻¹ᴴ, ← conjTranspose_mul]
    simp [Matrix.mul_assoc]
  obtain ⟨hp, hn⟩ := sign_transfer hA hB hP rfl k
  obtain ⟨hp', hn'⟩ := sign_transfer hB hA (isUnit_nonsing_inv_iff.mpr hP) back k
  refine ⟨⟨hp, hp'⟩, ⟨hn', hn⟩, ?_⟩
  simp only [le_antisymm_iff, ← not_lt, show 0 < hB.eigenvalues₀ k ↔ _ from ⟨hp, hp'⟩,
    show hB.eigenvalues₀ k < 0 ↔ _ from ⟨hn', hn⟩]

/-- Sylvester's law of inertia for complex Hermitian matrices, including singular ones. -/
theorem inertia_congruence (hA : A.IsHermitian) (hP : IsUnit P) :
    inertia (isHermitian_conjTranspose_mul_mul P hA) = inertia hA := by
  unfold inertia
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> apply congrArg Set.ncard <;> ext i
  · exact (ordered_sign_congruence hA hP _).1
  · exact (ordered_sign_congruence hA hP _).2.1
  · exact (ordered_sign_congruence hA hP _).2.2

end Inertia

section Schur

variable {m n : Type*} [Fintype m]
variable {A : Matrix m m ℂ} {B X Y : Matrix m n ℂ} {D : Matrix n n ℂ}

/-- The range witness forces the adjoint coupling to annihilate the pivot kernel. -/
theorem ker_subset_of_range (hA : A.IsHermitian) (hB : B = A * X)
    {x : m → ℂ} (hx : A *ᵥ x = 0) : Bᴴ *ᵥ x = 0 := by
  rw [hB, conjTranspose_mul, hA.eq, ← mulVec_mulVec, hx, mulVec_zero]

/-- Different solutions of the range equation produce exactly the same complement. -/
theorem schur_independent (hA : A.IsHermitian) (hX : B = A * X) (hY : B = A * Y)
    (D : Matrix n n ℂ) : D - Xᴴ * A * X = D - Yᴴ * A * Y := by
  have he : Xᴴ * A = Yᴴ * A := by
    simpa only [conjTranspose_mul, hA.eq] using congrArg conjTranspose (hX.symm.trans hY)
  rw [he, Matrix.mul_assoc, ← hX, hY, Matrix.mul_assoc]

section Factorization

variable [Fintype n] [DecidableEq m] [DecidableEq n]

/-- An upper block shear factors the full matrix without inverting the pivot. -/
theorem block_congruence (hA : A.IsHermitian) (hB : B = A * X) (D : Matrix n n ℂ) :
    fromBlocks A B Bᴴ D = (fromBlocks 1 X 0 1)ᴴ *
      fromBlocks A 0 0 (D - Xᴴ * A * X) * fromBlocks 1 X 0 1 := by
  simp [hB, fromBlocks_conjTranspose, fromBlocks_multiply, hA.eq, Matrix.mul_assoc]

/-- The determinant factorization remains valid when the leading block is singular. -/
theorem block_det (hA : A.IsHermitian) (hB : B = A * X) (D : Matrix n n ℂ) :
    (fromBlocks A B Bᴴ D).det = A.det * (D - Xᴴ * A * X).det := by
  rw [block_congruence hA hB, det_mul, det_mul, det_conjTranspose,
    det_fromBlocks_zero₂₁, det_fromBlocks_zero₂₁]
  simp

end Factorization

/-- The generalized Schur criterion for a possibly singular positive semidefinite pivot. -/
theorem block_posSemidef_iff [Finite n] (hA : A.PosSemidef) (hB : B = A * X)
    (D : Matrix n n ℂ) :
    (fromBlocks A B Bᴴ D).PosSemidef ↔ (D - Xᴴ * A * X).PosSemidef := by
  classical
  let := Fintype.ofFinite n
  have hu : IsUnit (fromBlocks (1 : Matrix m m ℂ) X 0 (1 : Matrix n n ℂ)) := by
    rw [isUnit_iff_isUnit_det, det_fromBlocks_zero₂₁]
    simp
  rw [block_congruence hA.isHermitian hB, ← star_eq_conjTranspose,
    Matrix.IsUnit.posSemidef_star_left_conjugate_iff hu]
  constructor
  · exact fun h => h.submatrix Sum.inr
  · intro hs
    refine .of_dotProduct_mulVec_nonneg
      (hA.isHermitian.fromBlocks (by simp) hs.isHermitian) fun x => ?_
    rw [← Sum.elim_comp_inl_inr x]
    simp only [Function.star_sumElim, fromBlocks_mulVec, Sum.elim_comp_inl,
      Sum.elim_comp_inr, zero_mulVec, add_zero, zero_add, sumElim_dotProduct_sumElim]
    exact add_nonneg (hA.dotProduct_mulVec_nonneg _) (hs.dotProduct_mulVec_nonneg _)

end Schur

section PrincipalMinors

variable {n k : Type*} [Fintype k] [DecidableEq k]

private theorem det_add_mono {S T : Matrix k k ℂ} (hS : S.PosSemidef) (hT : T.PosSemidef) :
    S.det ≤ (S + T).det := by
  have hp : ∏ i, hS.isHermitian.eigenvalues i ≤
      ∏ i, (hS.isHermitian.add hT.isHermitian).eigenvalues i :=
    Finset.prod_le_prod₀ (fun i _ => hS.eigenvalues_nonneg i)
      (fun i _ => WeylInequalities.weyl_monotone hS.isHermitian hT _)
  rw [hS.isHermitian.det_eq_prod_eigenvalues, (hS.add hT).isHermitian.det_eq_prod_eigenvalues]
  change (∏ i, (hS.isHermitian.eigenvalues i : ℂ)) ≤
    ∏ i, ((hS.isHermitian.add hT.isHermitian).eigenvalues i : ℂ)
  rw [← Complex.ofReal_prod, ← Complex.ofReal_prod]
  exact Complex.le_def.mpr ⟨hp, rfl⟩

/-- Every principal minor of a positive semidefinite matrix is real and nonnegative. -/
theorem principalMinor_nonneg {S : Matrix n n ℂ} (hS : S.PosSemidef) (e : k ↪ n) :
    0 ≤ (S.submatrix e e).det :=
  (hS.submatrix e).det_nonneg

/-- A positive semidefinite increment increases every fixed principal minor of a PSD matrix. -/
theorem principalMinor_mono {S T : Matrix n n ℂ} (hS : S.PosSemidef)
    (h : (T - S).PosSemidef) (e : k ↪ n) :
    (S.submatrix e e).det ≤ (T.submatrix e e).det := by
  have hsum : S.submatrix e e + (T - S).submatrix e e = T.submatrix e e := by
    change S.submatrix e e + (T.submatrix e e - S.submatrix e e) = _
    exact add_sub_cancel _ _
  exact (det_add_mono (hS.submatrix e) (h.submatrix e)).trans_eq (congrArg det hsum)

/-- Every Schur principal minor lies between zero and the corresponding trailing minor. -/
theorem schur_principalMinor_bounds {m : Type*} [Fintype m] [Finite n]
    {A : Matrix m m ℂ} {B X : Matrix m n ℂ} {D : Matrix n n ℂ}
    (hA : A.PosSemidef) (hB : B = A * X) (hM : (fromBlocks A B Bᴴ D).PosSemidef)
    (e : k ↪ n) :
    0 ≤ ((D - Xᴴ * A * X).submatrix e e).det ∧
      ((D - Xᴴ * A * X).submatrix e e).det ≤ (D.submatrix e e).det := by
  have hs := (block_posSemidef_iff hA hB D).mp hM
  refine ⟨principalMinor_nonneg hs e, principalMinor_mono hs ?_ e⟩
  rw [sub_sub_cancel]
  exact hA.conjTranspose_mul_mul_same X

end PrincipalMinors

end FormalChem.Foundations.ComplexSylvesterSchur
