import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.GroupTheory.Index
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.UnitaryGroup
import ChemPaperLib.Structure.AutomorphismActions

/-! # Point-group operations as orthogonal transformations

Reference: F. A. Cotton, *Chemical Applications of Group Theory*, 3rd ed. (1990), Ch. 3.

## ModelAssumptions

The origin is fixed. Coordinates are real Cartesian column vectors, angles are in
radians, and the axis in Rodrigues' formula has unit Euclidean length. A molecular
operation realizes a label-preserving automorphism of the finite bond graph at the
specified coordinates. The subgroup construction also covers degenerate configurations,
whose spatial symmetry group can be infinite.
-/

noncomputable section

namespace ChemPaperLib.Structure.PointGroupOperations

open Matrix
open scoped Matrix

abbrev Vec3 := Fin 3 → ℝ
abbrev Mat3 := Matrix (Fin 3) (Fin 3) ℝ
abbrev O3 := Matrix.orthogonalGroup (Fin 3) ℝ

def UnitAxis (u : Vec3) : Prop := u ⬝ᵥ u = 1

/-- The outer product of the axis with itself. -/
def axisProjector (u : Vec3) : Mat3 := Matrix.of fun i j => u i * u j

/-- The operator taking a vector to its cross product with the axis on the left. -/
def crossMatrix (u : Vec3) : Mat3 :=
  !![0, -u 2, u 1; u 2, 0, -u 0; -u 1, u 0, 0]

def identity : Mat3 := 1
def inversion : Mat3 := -1

/-- Rodrigues' formula for a right-handed rotation about the oriented unit axis. -/
def rotation (u : Vec3) (θ : ℝ) : Mat3 :=
  Real.cos θ • (1 : Mat3) + Real.sin θ • crossMatrix u + (1 - Real.cos θ) • axisProjector u

def reflection (u : Vec3) : Mat3 := 1 - (2 : ℝ) • axisProjector u

def improperRotation (u : Vec3) (θ : ℝ) : Mat3 := reflection u * rotation u θ

private theorem unit_coords {u : Vec3} (hu : UnitAxis u) :
    u 0 * u 0 + u 1 * u 1 + u 2 * u 2 = 1 := by
  simpa [UnitAxis, dotProduct, Fin.sum_univ_three] using hu

private theorem projector_sq {u : Vec3} (hu : UnitAxis u) :
    axisProjector u * axisProjector u = axisProjector u := by
  ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_three, axisProjector, Matrix.of_apply]
  linear_combination u i * u j * unit_coords hu

private theorem cross_sq {u : Vec3} (hu : UnitAxis u) :
    crossMatrix u * crossMatrix u = axisProjector u - 1 := by
  have h := unit_coords hu
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_three, crossMatrix, axisProjector, Matrix.one_apply] <;>
    first | linear_combination -h | ring

private theorem cross_projector (u : Vec3) : crossMatrix u * axisProjector u = 0 := by
  ext i j
  fin_cases i <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, crossMatrix, axisProjector] <;> ring

private theorem transpose_cross (u : Vec3) : (crossMatrix u)ᵀ = -crossMatrix u := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [crossMatrix, Matrix.transpose_apply]

private theorem transpose_projector (u : Vec3) : (axisProjector u)ᵀ = axisProjector u := by
  ext i j
  exact mul_comm _ _

private theorem projector_cross (u : Vec3) : axisProjector u * crossMatrix u = 0 := by
  simpa [Matrix.transpose_mul, transpose_projector, transpose_cross] using
    congrArg Matrix.transpose (cross_projector u)

/-- Multiplication table in the span of the identity, cross product and axial projector. -/
private theorem axial_mul {u : Vec3} (hu : UnitAxis u) (a b c d e f : ℝ) :
    (a • (1 : Mat3) + b • crossMatrix u + c • axisProjector u) *
      (d • (1 : Mat3) + e • crossMatrix u + f • axisProjector u) =
    (a*d - b*e) • (1 : Mat3) + (a*e + b*d) • crossMatrix u +
      (a*f + c*d + c*f + b*e) • axisProjector u := by
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, mul_one, one_mul,
    projector_sq hu, cross_sq hu, cross_projector, projector_cross, smul_zero, add_zero]
  module

theorem rotation_mul {u : Vec3} (hu : UnitAxis u) (α β : ℝ) :
    rotation u α * rotation u β = rotation u (α + β) := by
  unfold rotation
  rw [axial_mul hu, Real.sin_add, Real.cos_add]
  module

private theorem rotation_zero (u : Vec3) : rotation u 0 = 1 := by simp [rotation]

private theorem transpose_rotation (u : Vec3) (θ : ℝ) :
    (rotation u θ)ᵀ = rotation u (-θ) := by
  simp [rotation, Matrix.transpose_add, Matrix.transpose_smul, transpose_cross, transpose_projector]

theorem rotation_orthogonal {u : Vec3} (hu : UnitAxis u) (θ : ℝ) :
    (rotation u θ)ᵀ * rotation u θ = 1 := by
  rw [transpose_rotation, rotation_mul hu, neg_add_cancel, rotation_zero]

theorem det_eq_one_or_neg_one (Q : O3) : Q.val.det = 1 ∨ Q.val.det = -1 := by
  have h := congrArg Matrix.det ((Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp Q.property)
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
  exact mul_self_eq_one_iff.mp h

theorem det_rotation {u : Vec3} (hu : UnitAxis u) (θ : ℝ) : (rotation u θ).det = 1 := by
  -- A rotation is the square of a half-angle rotation, so its determinant is nonnegative.
  have h := det_eq_one_or_neg_one
    ⟨rotation u (θ/2), (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mpr (rotation_orthogonal hu _)⟩
  rw [show θ = θ/2 + θ/2 by ring, ← rotation_mul hu, Matrix.det_mul]
  rcases h with h | h <;> change (rotation u (θ/2)).det = _ at h <;> rw [h] <;> norm_num

private theorem reflection_form (u : Vec3) :
    reflection u = (1 : ℝ) • (1 : Mat3) + (0 : ℝ) • crossMatrix u + (-2 : ℝ) • axisProjector u := by
  unfold reflection
  module

theorem reflection_orthogonal {u : Vec3} (hu : UnitAxis u) :
    (reflection u)ᵀ * reflection u = 1 := by
  have ht : (reflection u)ᵀ = reflection u := by
    simp [reflection, Matrix.transpose_sub, Matrix.transpose_smul, transpose_projector]
  rw [ht, reflection_form, axial_mul hu]
  norm_num

theorem det_reflection {u : Vec3} (hu : UnitAxis u) : (reflection u).det = -1 := by
  norm_num [Matrix.det_fin_three, reflection, axisProjector, Matrix.one_apply]
  linear_combination -2 * unit_coords hu

theorem inversion_orthogonal : inversionᵀ * inversion = 1 := by simp [inversion]

theorem det_inversion : inversion.det = -1 := by norm_num [inversion, Matrix.det_neg]

theorem improperRotation_orthogonal {u : Vec3} (hu : UnitAxis u) (θ : ℝ) :
    (improperRotation u θ)ᵀ * improperRotation u θ = 1 := by
  have h := (Matrix.orthogonalGroup (Fin 3) ℝ).mul_mem
    ((Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mpr (reflection_orthogonal hu))
    ((Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mpr (rotation_orthogonal hu θ))
  exact (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp h

theorem det_improperRotation {u : Vec3} (hu : UnitAxis u) (θ : ℝ) :
    (improperRotation u θ).det = -1 := by
  simp [improperRotation, Matrix.det_mul, det_reflection hu, det_rotation hu]

theorem orthogonal_preserves_dot (Q : O3) (x y : Vec3) :
    (Q.val *ᵥ x) ⬝ᵥ (Q.val *ᵥ y) = x ⬝ᵥ y := by
  calc
    _ = y ⬝ᵥ (Q.valᵀ *ᵥ (Q.val *ᵥ x)) := (dotProduct_transpose_mulVec _ _ _).symm
    _ = x ⬝ᵥ y := by
      rw [mulVec_mulVec, (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp Q.property,
        one_mulVec, dotProduct_comm]

theorem orthogonal_preserves_norm (Q : O3) (x : Vec3) :
    ‖WithLp.toLp 2 (Q.val *ᵥ x)‖ = ‖WithLp.toLp 2 x‖ := by
  simp only [EuclideanSpace.norm_eq, Real.norm_eq_abs, sq_abs]
  simpa only [sq, dotProduct] using
    congrArg Real.sqrt (orthogonal_preserves_dot Q x x)

theorem orthogonal_preserves_distance (Q : O3) (x y : Vec3) :
    dist (WithLp.toLp 2 (Q.val *ᵥ x)) (WithLp.toLp 2 (Q.val *ᵥ y)) =
      dist (WithLp.toLp 2 x) (WithLp.toLp 2 y) := by
  simpa only [dist_eq_norm, ← WithLp.toLp_sub, ← Matrix.mulVec_sub] using
    orthogonal_preserves_norm Q (x - y)

theorem inverse_eq_transpose (Q : O3) : (Q⁻¹).val = Q.valᵀ := rfl

/-- A spatial symmetry must realize a single graph automorphism on all labelled sites. -/
def pointGroup {V L : Type*} [Fintype V] (G : SimpleGraph V) (label : V → L)
    (position : V → Vec3) : Subgroup O3 where
  carrier := {Q | ∃ σ : AutomorphismActions.graphAut G, ∀ v,
    label (σ.val v) = label v ∧ Q.val *ᵥ position v = position (σ.val v)}
  one_mem' := by
    refine ⟨1, fun v => ⟨rfl, one_mulVec _⟩⟩
  mul_mem' := by
    rintro Q T ⟨σ, hσ⟩ ⟨τ, hτ⟩
    refine ⟨σ * τ, fun v => ⟨(hσ _).1.trans (hτ v).1, ?_⟩⟩
    change (Q.val * T.val) *ᵥ position v = position (σ.val (τ.val v))
    rw [← mulVec_mulVec, (hτ v).2, (hσ _).2]
  inv_mem' := by
    rintro Q ⟨σ, hσ⟩
    refine ⟨σ⁻¹, fun v => ?_⟩
    obtain ⟨w, rfl⟩ := σ.val.surjective v
    change label (σ.val.symm (σ.val w)) = _ ∧ _ = position (σ.val.symm (σ.val w))
    rw [Equiv.symm_apply_apply]
    refine ⟨(hσ w).1.symm, ?_⟩
    rw [← (hσ w).2, inverse_eq_transpose, mulVec_mulVec,
      (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp Q.property, one_mulVec]

/-- Orientation character restricted to any spatial point group. -/
def orientation (G : Subgroup O3) : G →* ℝˣ :=
  ((Matrix.detMonoidHom.comp O3.subtype).comp G.subtype).toHomUnits

/-- The orientation-preserving subgroup is the kernel of the determinant. -/
def properRotations (G : Subgroup O3) : Subgroup G := (orientation G).ker

theorem mem_properRotations {G : Subgroup O3} (Q : G) :
    Q ∈ properRotations G ↔ Q.val.val.det = 1 := Units.ext_iff

theorem properRotations_normal (G : Subgroup O3) : (properRotations G).Normal :=
  inferInstanceAs (orientation G).ker.Normal

theorem properRotations_index (G : Subgroup O3) :
    (properRotations G).index = 1 ∨ (properRotations G).index = 2 := by
  classical
  by_cases h : ∀ Q : G, Q ∈ properRotations G
  · exact Or.inl (Subgroup.index_eq_one.mpr (eq_top_iff.mpr fun Q _ => h Q))
  · obtain ⟨T, hT⟩ := Classical.not_forall.mp h
    refine Or.inr (Subgroup.index_eq_two_iff_exists_notMem_and.mpr ⟨T, hT, fun Q => ?_⟩)
    have ht := (det_eq_one_or_neg_one T.val).resolve_left (fun e => hT ((mem_properRotations T).mpr e))
    rcases det_eq_one_or_neg_one Q.val with hQ | hQ
    · exact Or.inr ((mem_properRotations Q).mpr hQ)
    · apply Or.inl
      apply (mem_properRotations _).mpr
      change (Q.val.val * T.val.val).det = 1
      rw [det_mul, hQ, ht, neg_one_mul, neg_neg]

private theorem trace_projector {u : Vec3} (hu : UnitAxis u) : (axisProjector u).trace = 1 := hu

private theorem trace_cross (u : Vec3) : (crossMatrix u).trace = 0 := by
  simp [Matrix.trace, Matrix.diag, Fin.sum_univ_three, crossMatrix]

theorem trace_identity : identity.trace = 3 := by simp [identity, Matrix.trace_one]

theorem trace_inversion : inversion.trace = -3 := by simp [inversion, Matrix.trace_one]

theorem trace_reflection {u : Vec3} (hu : UnitAxis u) : (reflection u).trace = 1 := by
  norm_num [reflection, trace_one, trace_projector hu]

theorem trace_rotation {u : Vec3} (hu : UnitAxis u) (θ : ℝ) :
    (rotation u θ).trace = 1 + 2 * Real.cos θ := by
  simp [rotation, trace_one, trace_cross, trace_projector hu]
  ring

theorem trace_improperRotation {u : Vec3} (hu : UnitAxis u) (θ : ℝ) :
    (improperRotation u θ).trace = -1 + 2 * Real.cos θ := by
  rw [improperRotation, reflection_form, rotation, axial_mul hu]
  simp [trace_one, trace_cross, trace_projector hu]
  ring

/-- A change of basis preserves the trace, for any invertible change-of-basis matrix. -/
theorem trace_similarity (P : Mat3ˣ) (A : Mat3) :
    ((P⁻¹ : Mat3ˣ).val * A * P.val).trace = A.trace := by
  rw [trace_mul_cycle, Units.mul_inv, one_mul]

theorem trace_conjugate (P Q : O3) : (P⁻¹ * Q * P).val.trace = Q.val.trace := by
  change ((P⁻¹).val * Q.val * P.val).trace = _
  rw [trace_mul_cycle, inverse_eq_transpose, (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mp P.property,
    one_mul]

theorem rotation_pow {u : Vec3} (hu : UnitAxis u) (θ : ℝ) (n : ℕ) :
    rotation u θ ^ n = rotation u (n * θ) := by
  induction n with
  | zero => simp [rotation_zero]
  | succ n ih => rw [pow_succ, ih, rotation_mul hu, Nat.cast_succ, add_mul, one_mul]

/-- After n steps of angle 2πk/n the matrix is the identity for every integer k. -/
theorem cyclic_rotation_pow {u : Vec3} (hu : UnitAxis u) {n : ℕ} (hn : 0 < n) (k : ℤ) :
    rotation u (2 * Real.pi * k / n) ^ n = 1 := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [rotation_pow hu, show (n : ℝ) * (2 * Real.pi * k / n) = k * (2 * Real.pi) by
    field_simp]
  have hs := Real.sin_int_mul_two_pi_sub 0 k
  simp only [sub_zero, Real.sin_zero, neg_zero] at hs
  simp [rotation, Real.cos_int_mul_two_pi, hs]

end ChemPaperLib.Structure.PointGroupOperations
