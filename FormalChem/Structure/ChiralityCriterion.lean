module

public import Chemlib.Structure.PointGroupOperations
public import FormalChem.Structure.Stereochemistry
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-! # Chirality of rigid labelled configurations

Reference: IUPAC, *Basic terminology of stereochemistry* (1996), p. 2203.

## Physical Scope

Coordinates are relative to the geometric centroid. An orthogonal operation can
permute sites carrying equal labels. The tetrahedral example describes four
ligands around a centre at the origin, with no additional internal ligand geometry.
- Quantities use the units and types declared by this module.
- Positivity and regularity hypotheses mark its admissible regime.
- Equations follow the stated coordinates and constitutive conventions.
- Results cover the finite or asymptotic regime in their hypotheses.
- Behavior outside those hypotheses is not inferred by these results.
-/

@[expose] public section

noncomputable section

namespace FormalChem.Structure.ChiralityCriterion

open Matrix Chemlib.Structure.PointGroupOperations
open scoped Matrix BigOperators

/-- The special orthogonal group inside the orthogonal group of Cartesian space. -/
def SO3 : Subgroup O3 := (Matrix.detMonoidHom.comp O3.subtype).toHomUnits.ker

private theorem mem_SO3 (Q : O3) : Q ∈ SO3 ↔ Q.val.det = 1 := Units.ext_iff

/-- Proper symmetries form the intersection with the rotation group. -/
theorem properSubgroup_eq_intersection (G : Subgroup O3) :
    properRotations G = SO3.comap G.subtype := by
  ext Q
  exact (mem_properRotations Q).trans (mem_SO3 Q.val).symm

/-- Two improper factors give a proper product. -/
theorem improper_mul_improper {Q T : O3} (hQ : Q.val.det = -1) (hT : T.val.det = -1) :
    Q * T ∈ SO3 := by simp [mem_SO3, hQ, hT]

/-- A proper left factor preserves improperness. -/
theorem proper_mul_improper {Q T : O3} (hQ : Q ∈ SO3) (hT : T.val.det = -1) :
    (Q * T).val.det = -1 := by simp [(mem_SO3 _).mp hQ, hT]

/-- A proper right factor preserves improperness. -/
theorem improper_mul_proper {Q T : O3} (hQ : Q.val.det = -1) (hT : T ∈ SO3) :
    (Q * T).val.det = -1 := by simp [hQ, (mem_SO3 _).mp hT]

/-- An improper symmetry gives a normal subgroup of index two. -/
theorem normal_index_two_of_improper {G : Subgroup O3} (T : G)
    (ht : T.val.val.det = -1) :
    (properRotations G).Normal ∧ (properRotations G).index = 2 := by
  refine ⟨properRotations_normal G, (properRotations_index G).resolve_left fun h => ?_⟩
  have hm : T ∈ properRotations G := by
    rw [Subgroup.index_eq_one.mp h]
    exact Subgroup.mem_top _
  have hp := (mem_properRotations T).mp hm
  exact (by norm_num : (1 : ℝ) ≠ -1) (hp.symm.trans ht)

/-- The symmetry group has twice as many elements as its proper subgroup. -/
@[nolint unusedArguments]
theorem card_eq_twice_proper {G : Subgroup O3} [Finite G] {T : O3}
    (hT : T ∈ G) (ht : T.val.det = -1) :
    Nat.card G = 2 * Nat.card (properRotations G) := by
  simpa only [(normal_index_two_of_improper (⟨T, hT⟩ : G) ht).2] using
    (properRotations G).index_mul_card.symm

/-- Rigid labelled sites expressed in centroid coordinates. -/
structure Configuration (V L : Type*) [Fintype V] where
  /-- Site coordinates. -/
  position : V → Vec3
  /-- Site labels. -/
  label : V → L
  /-- Centering of the configuration. -/
  centered : ∑ v, position v = 0

variable {V L : Type*} [Fintype V]

/-- Move every site by the same orthogonal operation, carrying its label along. -/
def Configuration.image (C : Configuration V L) (Q : O3) : Configuration V L where
  position v := Q.val *ᵥ C.position v
  label := C.label
  centered := by
    change ∑ v, Q.val.mulVecLin (C.position v) = 0
    rw [← map_sum, C.centered, map_zero]

/-- There are no bond constraints in this labelled point-set model. -/
def Configuration.symmetryGroup (C : Configuration V L) : Subgroup O3 :=
  pointGroup ⊥ C.label C.position

private theorem mem_symmetryGroup (C : Configuration V L) (Q : O3) :
    Q ∈ C.symmetryGroup ↔ ∃ p : Equiv.Perm V, ∀ v,
      C.label (p v) = C.label v ∧ Q.val *ᵥ C.position v = C.position (p v) := by
  constructor
  · rintro ⟨p, hp⟩
    exact ⟨p.val, hp⟩
  · rintro ⟨p, hp⟩
    exact ⟨⟨p, fun _ _ => Iff.rfl⟩, hp⟩

/-- A single proper spatial motion and one label-preserving bijection match all sites. -/
def Superimposable (C D : Configuration V L) : Prop :=
  ∃ R ∈ SO3, ∃ p : Equiv.Perm V, ∀ v,
    D.label (p v) = C.label v ∧ R.val *ᵥ C.position v = D.position (p v)

/-- Inversion supplies the fixed improper isometry defining the mirror image. -/
def centralInversion : O3 :=
  ⟨inversion, (Matrix.mem_orthogonalGroup_iff' _ _).mpr inversion_orthogonal⟩

/-- Mirror image of a labelled configuration. -/
def Configuration.mirrorImage (C : Configuration V L) := C.image centralInversion

/-- Superposability with a mirror image by a proper motion. -/
def Achiral (C : Configuration V L) : Prop := Superimposable C.mirrorImage C

/-- Failure of proper superposability with a mirror image. -/
def Chiral (C : Configuration V L) : Prop := ¬ Achiral C

/-- Any choice of orientation-reversing image gives the same superposition criterion. -/
theorem superimposable_image_iff (C : Configuration V L) (S : O3) (hs : S.val.det = -1) :
    Superimposable (C.image S) C ↔ ∃ T ∈ C.symmetryGroup, T.val.det = -1 := by
  constructor
  · rintro ⟨R, hr, p, hp⟩
    refine ⟨R * S, (mem_symmetryGroup _ _).mpr ⟨p, fun v => ⟨(hp v).1, ?_⟩⟩,
      proper_mul_improper hr hs⟩
    exact (mulVec_mulVec _ _ _).symm.trans (hp v).2
  · rintro ⟨T, ht, hdet⟩
    obtain ⟨p, hp⟩ := (mem_symmetryGroup _ _).mp ht
    have hinv : S⁻¹.val.det = -1 := by rw [inverse_eq_transpose, det_transpose, hs]
    refine ⟨T * S⁻¹, improper_mul_improper hdet hinv, p, fun v => ⟨(hp v).1, ?_⟩⟩
    change (T * S⁻¹).val *ᵥ (S.val *ᵥ C.position v) = _
    rw [mulVec_mulVec]
    change ((T * S⁻¹) * S).val *ᵥ C.position v = _
    simpa only [inv_mul_cancel_right] using (show T.val *ᵥ C.position v = _ from (hp v).2)

/-- Achirality is equivalent to an improper symmetry. -/
theorem achiral_iff_exists_improper (C : Configuration V L) :
    Achiral C ↔ ∃ T ∈ C.symmetryGroup, T.val.det = -1 :=
  superimposable_image_iff C centralInversion det_inversion

/-- Chirality means every symmetry is proper. -/
theorem chiral_iff_symmetryGroup_le_SO3 (C : Configuration V L) :
    Chiral C ↔ C.symmetryGroup ≤ SO3 := by
  unfold Chiral
  rw [achiral_iff_exists_improper]
  constructor
  · intro h Q hQ
    exact (mem_SO3 Q).mpr ((det_eq_one_or_neg_one Q).resolve_right fun e => h ⟨Q, hQ, e⟩)
  · rintro h ⟨Q, hQ, he⟩
    have hp := (mem_SO3 Q).mp (h hQ)
    linarith

/-- Alternating corners of a cube of side two. -/
def vertices : Fin 4 → Vec3 := ![![1, 1, 1], ![1, -1, -1], ![-1, 1, -1], ![-1, -1, 1]]

private theorem vertex_dot (i j : Fin 4) :
    vertices i ⬝ᵥ vertices j = if i = j then 3 else -1 := by
  fin_cases i <;> fin_cases j <;> norm_num [vertices, dotProduct, Fin.sum_univ_three]

/-- Squared edge length of the reference tetrahedron. -/
theorem tetrahedron_edge_squared {i j : Fin 4} (h : i ≠ j) :
    (vertices i - vertices j) ⬝ᵥ (vertices i - vertices j) = 8 := by
  norm_num [sub_dotProduct, dotProduct_sub, vertex_dot, h, Ne.symm h]

/-- Labelled reference tetrahedron. -/
def tetrahedron (label : Fin 4 → L) : Configuration (Fin 4) L where
  position := vertices
  label := label
  centered := by
    funext k
    fin_cases k <;> norm_num [vertices, Fin.sum_univ_succ]

/-- Orientation of the reference tetrahedron. -/
theorem tetrahedron_orientation : Stereochemistry.orient vertices = -16 := by
  rw [Stereochemistry.orient_eq_diffDet]
  norm_num [Stereochemistry.diffDet, Chemlib.Structure.TetrahedralChirality.diffDet, vertices,
    Matrix.det_fin_three]

/-- Affine independence of the four vertices. -/
theorem tetrahedron_affineIndependent : AffineIndependent ℝ vertices := by
  rw [affineIndependent_iff_of_fintype]
  intro w hsum hpos i
  rw [Finset.weightedVSub_eq_linear_combination _ hsum] at hpos
  by_contra h
  have hn : w ≠ 0 := fun he => h (by rw [he]; rfl)
  have hz := Stereochemistry.orient_eq_zero_of_affine_dependent vertices
    ⟨w, hn, hsum, fun k => by simpa [Finset.sum_apply] using congrFun hpos k⟩
  linarith [tetrahedron_orientation]

/-- The tetrahedron spans space. -/
theorem tetrahedron_affineSpan : affineSpan ℝ (Set.range vertices) = ⊤ := by
  apply tetrahedron_affineIndependent.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr
  simp

/-- Symmetry group with distinct vertex labels. -/
theorem distinct_labels_symmetryGroup {label : Fin 4 → L} (hl : Function.Injective label) :
    (tetrahedron label).symmetryGroup = ⊥ := by
  apply le_antisymm _ bot_le
  intro Q hQ
  obtain ⟨p, hp⟩ := (mem_symmetryGroup _ _).mp hQ
  have fixed (i : Fin 4) : Q.val *ᵥ vertices i = vertices i := by
    simpa only [tetrahedron, hl (show label (p i) = label i from (hp i).1)] using (hp i).2
  have he : Q.val.mulVecLin.toAffineMap = AffineMap.id ℝ Vec3 := by
    apply AffineMap.ext_on tetrahedron_affineSpan
    rintro _ ⟨i, rfl⟩
    exact fixed i
  apply Subtype.ext
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [show (1 : O3).val = 1 from rfl, one_mulVec]
  exact DFunLike.congr_fun he (Pi.single i (1 : ℝ))

/-- Distinct labels give a chiral tetrahedron. -/
theorem distinct_labels_chiral {label : Fin 4 → L} (hl : Function.Injective label) :
    Chiral (tetrahedron label) := by
  rw [chiral_iff_symmetryGroup_le_SO3, distinct_labels_symmetryGroup hl]
  exact bot_le

/-- The unit normal to the perpendicular bisector of the edge from site j to site i. -/
private def edgeNormal (i j : Fin 4) : Vec3 :=
  (Real.sqrt 8)⁻¹ • (vertices i - vertices j)

private theorem normal_scale_sq : (Real.sqrt 8)⁻¹ * (Real.sqrt 8)⁻¹ = (1 / 8 : ℝ) := by
  rw [← _root_.mul_inv_rev, Real.mul_self_sqrt (by norm_num)]
  norm_num

private theorem edgeNormal_unit {i j : Fin 4} (h : i ≠ j) : UnitAxis (edgeNormal i j) := by
  unfold UnitAxis edgeNormal
  rw [smul_dotProduct, dotProduct_smul, tetrahedron_edge_squared h]
  change (Real.sqrt 8)⁻¹ * ((Real.sqrt 8)⁻¹ * 8) = 1
  rw [← mul_assoc, normal_scale_sq]
  norm_num

/-- Reflection in the plane through the centre perpendicular to the chosen edge. -/
@[no_expose] def edgeReflection (i j : Fin 4) (h : i ≠ j) : O3 :=
  ⟨reflection (edgeNormal i j), (Matrix.mem_orthogonalGroup_iff' _ _).mpr
    (reflection_orthogonal (edgeNormal_unit h))⟩

private theorem projector_action (u x : Vec3) :
    axisProjector u *ᵥ x = (u ⬝ᵥ x) • u := by
  funext k
  simp [axisProjector, mulVec, dotProduct, Fin.sum_univ_three]
  ring

/-- The action fixes the perpendicular bisector pointwise and reverses the edge. -/
theorem edgeReflection_apply (i j : Fin 4) (h : i ≠ j) (x : Vec3) :
    (edgeReflection i j h).val *ᵥ x =
      x - (((vertices i - vertices j) ⬝ᵥ x) / 4) • (vertices i - vertices j) := by
  change reflection (edgeNormal i j) *ᵥ x = _
  rw [reflection, sub_mulVec, one_mulVec, smul_mulVec, projector_action, edgeNormal,
    smul_dotProduct]
  funext k
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination -2 * ((vertices i - vertices j) ⬝ᵥ x) *
    (vertices i k - vertices j k) * normal_scale_sq

/-- Effect of the edge reflection on the vertices. -/
theorem edgeReflection_permutes_vertices (i j : Fin 4) (h : i ≠ j) (k : Fin 4) :
    (edgeReflection i j h).val *ᵥ vertices k = vertices (Equiv.swap i j k) := by
  rw [edgeReflection_apply, sub_dotProduct, vertex_dot, vertex_dot]
  by_cases hk : k = i
  · subst k
    norm_num [Ne.symm h]
  by_cases hk' : k = j
  · subst k
    norm_num [h]
  · simp [Ne.symm hk, Ne.symm hk', Equiv.swap_apply_of_ne_of_ne hk hk']

/-- An improper symmetry of this noncoplanar tetrahedron induces odd ligand parity. -/
theorem improper_tetrahedral_permutation_odd {Q : O3} (hq : Q.val.det = -1)
    (p : Equiv.Perm (Fin 4)) (hp : ∀ i, Q.val *ᵥ vertices i = vertices (p i)) :
    Equiv.Perm.sign p = -1 := by
  refine (Int.units_eq_one_or (Equiv.Perm.sign p)).resolve_left fun he => ?_
  have hz := Stereochemistry.achiral_even_is_planar vertices Q.val p hq hp he
  linarith [tetrahedron_orientation]

/-- Equal labels allow a reflection symmetry. -/
theorem equal_labels_reflection_mem {label : Fin 4 → L} {i j : Fin 4}
    (h : i ≠ j) (hl : label i = label j) :
    edgeReflection i j h ∈ (tetrahedron label).symmetryGroup ∧
      (edgeReflection i j h).val.det = -1 := by
  refine ⟨(mem_symmetryGroup _ _).mpr ⟨Equiv.swap i j, fun k => ⟨?_,
    edgeReflection_permutes_vertices i j h k⟩⟩, det_reflection (edgeNormal_unit h)⟩
  change label (Equiv.swap i j k) = label k
  by_cases hi : k = i
  · simpa [hi] using hl.symm
  by_cases hj : k = j
  · simpa [hj] using hl
  · rw [Equiv.swap_apply_of_ne_of_ne hi hj]

/-- Repeated labels give an achiral tetrahedron. -/
theorem equal_labels_achiral {label : Fin 4 → L} {i j : Fin 4}
    (h : i ≠ j) (hl : label i = label j) : Achiral (tetrahedron label) :=
  (achiral_iff_exists_improper _).mpr ⟨edgeReflection i j h, equal_labels_reflection_mem h hl⟩

end FormalChem.Structure.ChiralityCriterion
