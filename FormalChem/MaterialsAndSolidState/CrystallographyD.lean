module

public import FormalChem.MaterialsAndSolidState.Crystallography

/-!
# Reciprocal geometry in arbitrary dimension and the triangular lattice

## Physical Scope

Rows are primitive vectors in orthonormal Cartesian coordinates. Cell volumes are
oriented determinants. Physical lattices have nonzero determinant. Reciprocal
vectors include the factor 2π and plane spacings use the Euclidean norm.

The planar A₂ lattice is scaled to unit nearest-neighbor distance. Its packing
density counts one disk per primitive cell, with diameter equal to the shortest
nonzero lattice displacement. This computes the density of that periodic packing.
Thue's theorem on global optimality among planar disk packings is outside this model.
- Quantities use the units and types declared by this module.
- Positivity and regularity hypotheses mark its admissible regime.
- Equations follow the stated coordinates and constitutive conventions.
- Results cover the finite or asymptotic regime in their hypotheses.
- Behavior outside those hypotheses is not inferred by these results.
-/

@[expose] public section

noncomputable section

namespace FormalChem.MaterialsAndSolidState.CrystallographyD

/-- Matrix of primitive lattice vectors in dimension `d`. -/
abbrev LatticeD (d : ℕ) := Matrix (Fin d) (Fin d) ℝ

variable {d : ℕ}

/-- Each row is a reciprocal basis vector in the 2π convention. -/
def reciprocalD (A : LatticeD d) : LatticeD d := (2 * Real.pi) • A⁻¹.transpose

/-- Oriented primitive cell volume. -/
def cellVolumeD (A : LatticeD d) : ℝ := A.det

/-- Volume fraction for one ball per primitive cell, independent of orientation. -/
def packingFractionD (ballVol : ℝ) (A : LatticeD d) : ℝ := ballVol / |cellVolumeD A|

/-- A positive ball volume and a nonsingular cell give a positive fraction. -/
theorem packingFractionD_pos {ballVol : ℝ} (hv : 0 < ballVol) (A : LatticeD d)
    (hA : A.det ≠ 0) : 0 < packingFractionD ballVol A :=
  div_pos hv (abs_pos.mpr hA)

/-- Dilating both the ball and the lattice by the same factor preserves the fraction. -/
theorem packingFractionD_scale (ballVol : ℝ) (A : LatticeD d) (c : ℝ) (hc : 0 < c) :
    packingFractionD (c ^ d * ballVol) (c • A) = packingFractionD ballVol A := by
  unfold packingFractionD cellVolumeD
  rw [Matrix.det_smul, Fintype.card_fin, abs_mul, abs_of_pos (pow_pos hc d),
    mul_div_mul_left _ _ (pow_ne_zero d hc.ne')]

/-- Reciprocal vector with the given Miller indices, in Euclidean coordinates. -/
def recipVecD (A : LatticeD d) (hkl : Fin d → ℤ) : EuclideanSpace ℝ (Fin d) :=
  (EuclideanSpace.equiv (Fin d) ℝ).symm (fun k => ∑ j, (hkl j : ℝ) * reciprocalD A j k)

/-- Spacing of the planes perpendicular to the reciprocal vector. -/
def dSpacingD (A : LatticeD d) (hkl : Fin d → ℤ) : ℝ := 2 * Real.pi / ‖recipVecD A hkl‖

/-- Reciprocal and direct vectors pair to the scaled Kronecker delta. -/
theorem reciprocalD_biorthogonal (A : LatticeD d) (hA : A.det ≠ 0) (i j : Fin d) :
    ∑ k, reciprocalD A j k * A i k = if i = j then 2 * Real.pi else 0 := by
  calc
    _ = (2 * Real.pi) * (A * A⁻¹) i j := by
      rw [Matrix.mul_apply, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      change (2 * Real.pi * A⁻¹ k j) * A i k = _
      ring
    _ = _ := by
      rw [Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hA), Matrix.one_apply]
      split <;> simp

/-- Determinant of the reciprocal lattice matrix. -/
theorem det_reciprocalD (A : LatticeD d) (hA : A.det ≠ 0) :
    (reciprocalD A).det = (2 * Real.pi) ^ d / A.det := by
  apply (eq_div_iff hA).mpr
  rw [reciprocalD, Matrix.det_smul, Fintype.card_fin, Matrix.det_transpose, mul_assoc,
    Matrix.det_nonsing_inv_mul_det A (isUnit_iff_ne_zero.mpr hA), mul_one]

/-- Product of the signed direct and reciprocal cell volumes. -/
theorem volume_productD (A : LatticeD d) (hA : A.det ≠ 0) :
    A.det * (reciprocalD A).det = (2 * Real.pi) ^ d := by
  rw [det_reciprocalD A hA, mul_comm, div_mul_cancel₀ _ hA]

private theorem recipVecD_dot_row (A : LatticeD d) (hA : A.det ≠ 0) (m : Fin d → ℤ)
    (i : Fin d) :
    ∑ k, recipVecD A m k * A i k = (m i : ℝ) * (2 * Real.pi) := by
  change ∑ k, (∑ j, (m j : ℝ) * reciprocalD A j k) * A i k = _
  simp_rw [Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, reciprocalD_biorthogonal A hA]
  simp [mul_ite]

/-- Interplanar spacing is positive. -/
theorem dSpacingD_pos (A : LatticeD d) (hA : A.det ≠ 0) (hkl : Fin d → ℤ)
    (hhkl : hkl ≠ 0) :
    0 < dSpacingD A hkl := by
  apply div_pos (by positivity) (norm_pos_iff.mpr ?_)
  intro hz
  apply hhkl
  funext i
  have h := recipVecD_dot_row A hA hkl i
  rw [hz] at h
  simpa [Real.pi_ne_zero] using h.symm

/-- A reciprocal vector gives an integral multiple of a full phase. -/
theorem laue_phaseD (A : LatticeD d) (hA : A.det ≠ 0) (n m : Fin d → ℤ)
    (R G : Fin d → ℝ) (hR : R = fun k => ∑ i, (n i : ℝ) * A i k)
    (hG : G = fun k => ∑ j, (m j : ℝ) * reciprocalD A j k) :
    ∃ M : ℤ, ∑ k, G k * R k = 2 * Real.pi * (M : ℝ) := by
  refine ⟨∑ i, n i * m i, ?_⟩
  subst R G
  change ∑ k, recipVecD A m k * (∑ i, (n i : ℝ) * A i k) = _
  simp_rw [Finset.mul_sum, mul_left_comm (recipVecD A m _)]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, recipVecD_dot_row A hA]
  push_cast
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Reversing all Miller indices preserves spacing. -/
theorem dSpacingD_neg (A : LatticeD d) (hkl : Fin d → ℤ) :
    dSpacingD A (fun i => -hkl i) = dSpacingD A hkl := by
  have h : recipVecD A (fun i => -hkl i) = -recipVecD A hkl := by
    ext k
    change (∑ j, ((-hkl j : ℤ) : ℝ) * reciprocalD A j k) = -(∑ j, (hkl j : ℝ) * reciprocalD A j k)
    simp
  simp only [dSpacingD, h, norm_neg]

/-- Uniform dilation scales spacing by the same factor. -/
theorem dSpacingD_scale (A : LatticeD d) (hA : A.det ≠ 0) (c : ℝ) (hc : 0 < c)
    (hkl : Fin d → ℤ) :
    dSpacingD (c • A) hkl = c * dSpacingD A hkl := by
  let := invertibleOfNonzero hc.ne'
  have h : recipVecD (c • A) hkl = c⁻¹ • recipVecD A hkl := by
    ext k
    change (∑ j, (hkl j : ℝ) * reciprocalD (c • A) j k) =
      c⁻¹ * ∑ j, (hkl j : ℝ) * reciprocalD A j k
    rw [Finset.mul_sum]
    simp only [reciprocalD, Matrix.inv_smul A c (isUnit_iff_ne_zero.mpr hA), invOf_eq_inv,
      Matrix.smul_apply, Matrix.transpose_apply, smul_eq_mul]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [dSpacingD, h, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hc), dSpacingD]
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  ring

/-- The three-dimensional reciprocal basis agrees with the original convention. -/
theorem reciprocalD_three (A : Crystallography.Lattice) :
    reciprocalD A = Crystallography.reciprocal A := rfl

/-- The three-dimensional volume retains the sign of the determinant. -/
theorem cellVolumeD_three (A : Crystallography.Lattice) :
    cellVolumeD A = Crystallography.cellVolume A := rfl

/-- The reciprocal vector specializes exactly to the three-dimensional vector. -/
theorem recipVecD_three (A : Crystallography.Lattice) (m : Fin 3 → ℤ) :
    recipVecD A m = Crystallography.recipVec A m := rfl

/-- In three dimensions the interplanar spacing is unchanged. -/
theorem dSpacingD_three (A : Crystallography.Lattice) (m : Fin 3 → ℤ) :
    dSpacingD A m = Crystallography.dSpacing A m := rfl

/-- A primitive cell of the planar triangular lattice with a 60-degree angle. -/
def a2Lattice : LatticeD 2 := !![1, 0; 1 / 2, Real.sqrt 3 / 2]

/-- The two rows of the triangular lattice as Euclidean vectors. -/
def a2Basis (i : Fin 2) : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm (a2Lattice i)

/-- The primitive cell has positive area √3/2. -/
theorem cellVolumeD_a2Lattice : cellVolumeD a2Lattice = Real.sqrt 3 / 2 := by
  simp [cellVolumeD, a2Lattice, Matrix.det_fin_two]

/-- The triangular basis is nonsingular. -/
theorem a2Lattice_det_ne_zero : a2Lattice.det ≠ 0 := by
  change cellVolumeD a2Lattice ≠ 0
  rw [cellVolumeD_a2Lattice]
  positivity

/-- Reciprocal primitive vectors of the unit triangular lattice. -/
def a2Reciprocal : LatticeD 2 :=
  (2 * Real.pi) • !![1, -1 / Real.sqrt 3; 0, 2 / Real.sqrt 3]

/-- The explicit reciprocal matrix is the scaled inverse transpose. -/
theorem reciprocalD_a2Lattice : reciprocalD a2Lattice = a2Reciprocal := by
  unfold reciprocalD a2Reciprocal
  congr 1
  rw [Matrix.inv_def, Ring.inverse_eq_inv]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [a2Lattice, Matrix.det_fin_two, Matrix.adjugate_fin_two_of]
  field_simp

/-- The (10) planes are separated by the altitude of a unit equilateral triangle. -/
theorem dSpacingD_a2Lattice_10 : dSpacingD a2Lattice ![1, 0] = Real.sqrt 3 / 2 := by
  have h : ‖recipVecD a2Lattice ![1, 0]‖ = 4 * Real.pi / Real.sqrt 3 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), EuclideanSpace.real_norm_sq_eq]
    change ∑ k, (∑ j, ((![1, 0] j : ℤ) : ℝ) * reciprocalD a2Lattice j k) ^ 2 = _
    rw [reciprocalD_a2Lattice]
    norm_num [Fin.sum_univ_two, a2Reciprocal]
    field_simp
    ring_nf
    norm_num [Real.sq_sqrt]
  rw [dSpacingD, h]
  field_simp
  norm_num

/-- A lattice displacement in integer coordinates. -/
def a2Vec (n : Fin 2 → ℤ) : EuclideanSpace ℝ (Fin 2) := ∑ i, (n i : ℝ) • a2Basis i

/-- Every triangular lattice displacement has integral reciprocal phase in turns. -/
theorem a2_laue_phase (n m : Fin 2 → ℤ) :
    ∃ M : ℤ, inner ℝ (recipVecD a2Lattice m) (a2Vec n) = 2 * Real.pi * (M : ℝ) := by
  rw [real_inner_comm, PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial]
  apply laue_phaseD a2Lattice a2Lattice_det_ne_zero n m _ _ _ rfl
  funext k
  rw [a2Vec, Fin.sum_univ_two, Fin.sum_univ_two]
  rfl

/-- The squared length is the integral quadratic form of the triangular lattice. -/
theorem a2Vec_norm_sq (n : Fin 2 → ℤ) :
    ‖a2Vec n‖ ^ 2 = ((n 0 ^ 2 + n 0 * n 1 + n 1 ^ 2 : ℤ) : ℝ) := by
  rw [EuclideanSpace.real_norm_sq_eq, a2Vec, Fin.sum_univ_two, Fin.sum_univ_two]
  change ((n 0 : ℝ) * 1 + n 1 * (1 / 2)) ^ 2 +
    ((n 0 : ℝ) * 0 + n 1 * (Real.sqrt 3 / 2)) ^ 2 = _
  push_cast
  ring_nf
  norm_num [Real.sq_sqrt]
  ring

/-- All lengths of displacements with nonzero integer coordinates. -/
def a2Lengths : Set ℝ := {x | ∃ n : Fin 2 → ℤ, n ≠ 0 ∧ ‖a2Vec n‖ = x}

/-- Unit distance is attained and no nonzero displacement is shorter. -/
theorem a2_nearest_neighbor : IsLeast a2Lengths 1 := by
  constructor
  · refine ⟨![1, 0], fun h => ?_, ?_⟩
    · simpa using congrFun h 0
    · rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, a2Vec_norm_sq]
      norm_num
  · rintro _ ⟨n, hn, rfl⟩
    have hp : 0 < n 0 ^ 2 + n 0 * n 1 + n 1 ^ 2 := by
      have h : n 0 ≠ 0 ∨ n 1 ≠ 0 := by
        by_contra! he
        apply hn
        funext i
        fin_cases i <;> simp [he]
      rcases h with h | h <;>
        nlinarith [sq_nonneg (n 0 + n 1), sq_pos_of_ne_zero h]
    rw [← sq_le_sq₀ zero_le_one (norm_nonneg _), a2Vec_norm_sq, one_pow]
    exact_mod_cast Int.add_one_le_of_lt hp

/-- The nearest-neighbor distance of this normalization is one. -/
theorem a2_nearest_neighbor_spacing : sInf a2Lengths = 1 := a2_nearest_neighbor.csInf_eq

/-- One disk per primitive cell, with radius half the nearest-neighbor distance. -/
def a2PackingDensity : ℝ := Real.pi * (sInf a2Lengths / 2) ^ 2 / cellVolumeD a2Lattice

/-- The unit triangular packing has one disk of area π/4 per primitive cell. -/
theorem a2PackingDensity_eq_packingFractionD :
    a2PackingDensity = packingFractionD (Real.pi / 4) a2Lattice := by
  rw [a2PackingDensity, a2_nearest_neighbor_spacing, packingFractionD, cellVolumeD_a2Lattice,
    abs_of_pos (by positivity : 0 < Real.sqrt 3 / 2)]
  ring

/-- Exact area fraction of the triangular disk packing. -/
theorem a2PackingDensity_eq : a2PackingDensity = Real.pi / (2 * Real.sqrt 3) := by
  rw [a2PackingDensity, a2_nearest_neighbor_spacing, cellVolumeD_a2Lattice]
  field_simp

end FormalChem.MaterialsAndSolidState.CrystallographyD
