module

public import Chemlib.Structure.TetrahedralChirality

/-! # Orientation of a tetrahedral stereocenter

## Physical Scope

* The four ligand positions around a single center are fixed in Cartesian coordinates.
  Bond relaxation and vibration are outside the model. For a noncoplanar configuration,
  the sign of the oriented volume describes the handedness for the given ligand order.
  The model does not distinguish multicenter diastereomers or multicenter meso configurations.
* A permutation reassigns the ligand indices. A spatial transformation acts linearly on
  column vectors and is assumed only to have determinant `-1`; it need not be orthogonal.
  Ligand coordinates occupy rows of the orientation matrix, so the corresponding right
  action on coordinate differences uses the transpose of the spatial transformation.
* A finite point group acts on the four sites. When ligand identities are specified, the
  action must preserve their labels. No classification of molecular point groups is assumed.
- Quantities use the units and types declared by this module.
- Positivity and regularity hypotheses mark its admissible regime.
-/

@[expose] public section

noncomputable section

open Chemlib.Structure
open scoped BigOperators Matrix

namespace FormalChem.Structure.Stereochemistry

/-- Homogeneous coordinates with one ligand per row and a leading column of ones. -/
abbrev orientMat (p : Fin 4 → Fin 3 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  TetrahedralChirality.orientMat p

/-- Six times the signed volume of the ordered tetrahedron. -/
abbrev orient (p : Fin 4 → Fin 3 → ℝ) : ℝ :=
  TetrahedralChirality.orient p

/-- Determinant of the three displacement rows based at ligand zero. -/
abbrev diffDet (p : Fin 4 → Fin 3 → ℝ) : ℝ :=
  TetrahedralChirality.diffDet p

/-- Sites equivalent to a given ligand site under the group action. -/
abbrev LigandOrbit (G : Type*) [Group G] [MulAction G (Fin 4)] (i : Fin 4) : Set (Fin 4) :=
  TetrahedralChirality.LigandOrbit G i

/-- Permutation law for orientation. -/
theorem orient_perm (p : Fin 4 → Fin 3 → ℝ) (σ : Equiv.Perm (Fin 4)) :
    orient (p ∘ σ) = (Equiv.Perm.sign σ : ℤ) * orient p :=
  TetrahedralChirality.orient_perm p σ

/-- Orientation as a determinant of differences. -/
theorem orient_eq_diffDet (p : Fin 4 → Fin 3 → ℝ) : orient p = diffDet p :=
  TetrahedralChirality.orient_eq_diffDet p

/-- Reflection reverses orientation. -/
theorem orient_reflection (p : Fin 4 → Fin 3 → ℝ) (S : Matrix (Fin 3) (Fin 3) ℝ)
    (hS : S.det = -1) : orient (fun i => S.mulVec (p i)) = -orient p :=
  TetrahedralChirality.orient_reflection p S hS

/-- Even permutations preserve nonzero orientation. -/
theorem orient_perm_iff_even (p : Fin 4 → Fin 3 → ℝ) (h : orient p ≠ 0)
    (σ : Equiv.Perm (Fin 4)) :
    (orient (p ∘ σ) = orient p ↔ Equiv.Perm.sign σ = 1) :=
  TetrahedralChirality.orient_perm_iff_even p h σ

/-- Exactly the even permutations preserve the sign of a nonzero orientation. -/
theorem chiralSign_wellDefined (p : Fin 4 → Fin 3 → ℝ) (h : orient p ≠ 0)
    (σ : Equiv.Perm (Fin 4)) :
    (0 < orient (p ∘ σ) ↔ 0 < orient p) ↔ Equiv.Perm.sign σ = 1 :=
  TetrahedralChirality.chiralSign_wellDefined p h σ

/-- A reflection realized by an even permutation forces zero oriented volume. -/
theorem achiral_even_is_planar (p : Fin 4 → Fin 3 → ℝ) (S : Matrix (Fin 3) (Fin 3) ℝ)
    (σ : Equiv.Perm (Fin 4)) (hS : S.det = -1)
    (hcomm : ∀ i, S.mulVec (p i) = p (σ i))
    (heven : Equiv.Perm.sign σ = 1) : orient p = 0 :=
  TetrahedralChirality.achiral_even_is_planar p S σ hS hcomm heven

/-- The witness behind the `meso` name: a regular tetrahedron, the four alternating cube
vertices `(1,1,1)`, `(1,-1,-1)`, `(-1,1,-1)`, `(-1,-1,1)`, is invariant under the improper
reflection `(x,y,z) ↦ (y,x,z)`, whose determinant is `-1` and which induces the odd vertex
permutation `swap 1 2`, while the four vertices remain noncoplanar. This exhibits improper
symmetry of an achiral tetrahedron; it is not a two-stereocentre meso compound carrying
opposite configurations. -/
theorem meso_example :
    ∃ (p : Fin 4 → Fin 3 → ℝ) (σ : Equiv.Perm (Fin 4)) (S : Matrix (Fin 3) (Fin 3) ℝ),
      S.det = -1 ∧ Equiv.Perm.sign σ = -1 ∧ (∀ i, S.mulVec (p i) = p (σ i)) ∧
        orient p ≠ 0 := by
  let p : Fin 4 → Fin 3 → ℝ := ![![1, 1, 1], ![1, -1, -1], ![-1, 1, -1], ![-1, -1, 1]]
  let S : Matrix (Fin 3) (Fin 3) ℝ := !![0, 1, 0; 1, 0, 0; 0, 0, 1]
  refine ⟨p, Equiv.swap 1 2, S, ?_, Equiv.Perm.sign_swap (by decide), ?_, ?_⟩
  · norm_num [S, Matrix.det_fin_three]
  · intro i
    funext k
    fin_cases i <;> fin_cases k <;>
      norm_num [p, S, Equiv.swap_apply_def, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  · have h : diffDet p = -16 := by
      norm_num [diffDet, TetrahedralChirality.diffDet, p, Matrix.det_fin_three]
    rw [orient_eq_diffDet, h]
    norm_num

/-- Affine dependence forces zero orientation. -/
theorem orient_eq_zero_of_affine_dependent (p : Fin 4 → Fin 3 → ℝ)
    (h : ∃ c : Fin 4 → ℝ, c ≠ 0 ∧ (∑ i, c i) = 0 ∧ ∀ k, ∑ i, c i * p i k = 0) :
    orient p = 0 :=
  TetrahedralChirality.orient_eq_zero_of_affine_dependent p h

open scoped Classical in
/-- Orbit–stabilizer identity for a general action. -/
theorem orbit_stabilizer_general (G : Type*) [Group G] [Fintype G] [MulAction G (Fin 4)]
    (b : Fin 4) :
    Fintype.card (MulAction.orbit G b) * Fintype.card (MulAction.stabilizer G b) =
      Fintype.card G :=
  TetrahedralChirality.orbit_stabilizer_general G b

open scoped Classical in
/-- Orbit–stabilizer identity for label-preserving permutations. -/
theorem orbit_stabilizer_label_preserving (G L : Type*) [Group G] [Fintype G]
    [MulAction G (Fin 4)] (label : Fin 4 → L)
    (hlabel : ∀ (g : G) (i : Fin 4), label (g • i) = label i) (b : Fin 4) :
    (∀ i ∈ MulAction.orbit G b, label i = label b) ∧
      Fintype.card (MulAction.orbit G b) * Fintype.card (MulAction.stabilizer G b) =
        Fintype.card G :=
  TetrahedralChirality.orbit_stabilizer_label_preserving G L label hlabel b

open scoped Classical in
/-- Orbit–stabilizer identity for the configuration. -/
theorem orbit_stabilizer (b : Fin 4) :
    Fintype.card (MulAction.orbit (Equiv.Perm (Fin 4)) b) *
      Fintype.card (MulAction.stabilizer (Equiv.Perm (Fin 4)) b) = 24 := by
  rw [orbit_stabilizer_general, Fintype.card_perm, Fintype.card_fin]
  decide

open scoped Classical in
/-- Six permutations fix a specified ligand site. -/
theorem stabilizer_card (b : Fin 4) :
    Fintype.card (MulAction.stabilizer (Equiv.Perm (Fin 4)) b) = 6 := by
  have horbit : Fintype.card (MulAction.orbit (Equiv.Perm (Fin 4)) b) = 4 := by
    simp [MulAction.orbit_eq_univ]
  have h := orbit_stabilizer b
  rw [horbit] at h
  omega

section TetrahedralChiralityBridge

/-- Agreement of orientation matrices with Chemlib. -/
theorem orientMat_eq_chemlib (p : Fin 4 → Fin 3 → ℝ) :
    orientMat p = TetrahedralChirality.orientMat p := rfl

/-- Agreement of orientation with Chemlib. -/
theorem orient_eq_chemlib (p : Fin 4 → Fin 3 → ℝ) :
    orient p = TetrahedralChirality.orient p := rfl

/-- Agreement of difference determinants with Chemlib. -/
theorem diffDet_eq_chemlib (p : Fin 4 → Fin 3 → ℝ) :
    diffDet p = TetrahedralChirality.diffDet p := rfl

/-- Duplicate ligand labels imply achirality in the shared model. -/
theorem achiral_of_duplicate_ligand_label_bridge {L : Type*} (ligands : Fin 4 → L)
    {i j : Fin 4} (hij : i ≠ j) (hlab : ligands i = ligands j) :
    ∃ σ : Equiv.Perm (Fin 4), Equiv.Perm.sign σ = -1 ∧
      (∀ k, ligands (σ k) = ligands k) ∧ ∀ p, orient (p ∘ σ) = -orient p :=
  TetrahedralChirality.achiral_of_duplicate_ligand_label ligands hij hlab

end TetrahedralChiralityBridge

end FormalChem.Structure.Stereochemistry
