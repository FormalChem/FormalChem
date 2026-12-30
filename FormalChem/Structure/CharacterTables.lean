module
public import Mathlib.RepresentationTheory.Maschke
public import Mathlib.RepresentationTheory.FinGroupCharZero
public import Mathlib.LinearAlgebra.Eigenspace.Semisimple
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.FieldTheory.Separable
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Chemlib.Structure.PointGroupOperations
/-! # Character tables and isotypic projections
Finite point groups over the complex numbers, following Cotton, *Chemical Applications
of Group Theory*, chapter 4. The character table is indexed by distinct irreducible
characters and by conjugacy classes.
## Physical Scope
Representations are finite dimensional over ℂ. The finite group acts exactly.
The spatial example is an ideal trigonal pyramid with three equivalent ligands.
- Quantities use the units and types declared by this module.
- Positivity and regularity hypotheses mark its admissible regime.
- Equations follow the stated coordinates and constitutive conventions.
- Results cover the finite or asymptotic regime in their hypotheses.
- Behavior outside those hypotheses is not inferred by these results.
-/
@[expose] public section
noncomputable section
namespace FormalChem.Structure.CharacterTables
open Module Representation CategoryTheory
open scoped ComplexConjugate BigOperators
variable {G : Type} [Group G] [Fintype G]
variable {V W : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
/-- The Hermitian inner product on functions, with normalized counting measure. -/
def characterInner (f h : G → ℂ) : ℂ :=
  (Nat.card G : ℂ)⁻¹ * ∑ g, conj (f g) * h g
omit [Fintype G] [FiniteDimensional ℂ V] in
/-- Characters are constant on conjugacy classes. -/
theorem character_conjugate (ρ : Representation ℂ G V) (g h : G) :
    ρ.character (h * g * h⁻¹) = ρ.character g := ρ.char_conj g h

omit [Fintype G] in
/-- The character at the identity is the dimension. -/
theorem character_identity (ρ : Representation ℂ G V) :
    ρ.character 1 = finrank ℂ V := ρ.char_one

-- The character identities retain the finite group enumeration in their signatures.
set_option linter.unusedFintypeInType false in
/-- Finite-order operators are diagonalizable with roots of unity on the diagonal. -/
theorem character_inverse (ρ : Representation ℂ G V) (g : G) :
    ρ.character g⁻¹ = conj (ρ.character g) := by
  classical
  let T : Module.End ℂ V := ρ g
  let n := orderOf g
  have hn : 0 < n := orderOf_pos g
  have hp : T ^ n = 1 := by dsimp [T]; rw [← map_pow, pow_orderOf_eq_one, map_one]
  have hs : T.IsSemisimple := Module.End.isSemisimple_of_squarefree_aeval_eq_zero
    (Polynomial.separable_X_pow_sub_C (1 : ℂ) (by exact_mod_cast hn.ne') one_ne_zero).squarefree
    (by simp [hp])
  let d := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    T.eigenspaces_iSupIndep hs.iSup_eigenspace_eq_top
  let I := (z : ℂ) × Fin (finrank ℂ (T.eigenspace z))
  let b : Basis I ℂ V := d.collectedBasis fun z => finBasis ℂ (T.eigenspace z)
  let := FiniteDimensional.fintypeBasisIndex b
  have hv (i : I) : ρ g (b i) = i.1 • b i :=
    Module.End.mem_eigenspace_iff.mp (d.collectedBasis_mem _ i)
  have hi (i : I) : ρ g⁻¹ (b i) = conj i.1 • b i := by
    have hev : T.HasEigenvector i.1 (b i) :=
      ⟨Module.End.mem_eigenspace_iff.mpr (hv i), b.ne_zero i⟩
    have hz : i.1 ^ n = 1 := smul_left_injective (R := ℂ) (b.ne_zero i) (by
      change i.1 ^ n • b i = (1 : ℂ) • b i
      rw [← hev.pow_apply, hp, one_apply_eq_self, one_smul])
    have hnorm : ‖i.1‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hz hn.ne'
    rw [← Complex.inv_eq_conj hnorm]
    have hne : i.1 ≠ 0 := by intro h; simp [h, hn.ne'] at hz
    have he := congrArg (ρ g⁻¹) (hv i)
    rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one,
      one_apply_eq_self, map_smul] at he
    conv_rhs => rw [he, inv_smul_smul₀ hne]
  simp only [Representation.character, LinearMap.trace_eq_matrix_trace ℂ b, Matrix.trace,
    Matrix.diag_apply, LinearMap.toMatrix_apply, map_sum, hi, hv, map_smul,
    smul_apply, Basis.repr_self, Finsupp.single_eq_same, smul_eq_mul, mul_one]

private theorem inner_inverse (ρ : Representation ℂ G V) (f : G → ℂ) :
    characterInner ρ.character f =
      (Nat.card G : ℂ)⁻¹ * ∑ g, f g * ρ.character g⁻¹ := by
  simp only [characterInner, character_inverse, mul_comm]

/-- Multiplicity as the dimension of the space of equivariant maps from the irrep. -/
theorem character_multiplicity (ρ : Representation ℂ G V) (σ : Representation ℂ G W) :
    characterInner ρ.character σ.character = finrank ℂ (IntertwiningMap ρ σ) := by
  let := invertibleOfNonzero (NeZero.ne (Nat.card G : ℂ))
  rw [inner_inverse, ρ.card_inv_mul_sum_char_mul_char_eq_finrank]

omit [FiniteDimensional ℂ W] in
open scoped Classical in
/-- First orthogonality relation for irreducible characters. -/
theorem first_orthogonality (ρ : Representation ℂ G V) (σ : Representation ℂ G W)
    [IsIrreducible ρ] [IsIrreducible σ] :
    characterInner ρ.character σ.character = if Nonempty (ρ.Equiv σ) then 1 else 0 := by
  let := invertibleOfNonzero (NeZero.ne (Nat.card G : ℂ))
  simpa [inner_inverse] using σ.char_orthonormal ρ

/-- Character norm criterion for irreducibility. -/
theorem irreducible_criterion (X : FDRep ℂ G) :
    Simple X ↔ characterInner (Representation.character X.ρ) (Representation.character X.ρ) =
      1 := by
  rw [FDRep.simple_iff_char_is_norm_one, inner_inverse, inv_mul_eq_one₀ (NeZero.ne _)]
  exact eq_comm

/-- A class function is a function on the conjugacy-class quotient. -/
def classCharacter (ρ : Representation ℂ G V) : ConjClasses G → ℂ :=
  Quotient.lift ρ.character fun _ _ h => by
    obtain ⟨g, rfl⟩ := isConj_iff.mp h
    exact (ρ.char_conj _ g).symm

/-- Distinct irreducible characters, with a representative representation available by choice. -/
def IrrepIndex (G : Type) [Group G] :=
  {f : ConjClasses G → ℂ // ∃ X : FDRep ℂ G, IsIrreducible X.ρ ∧ classCharacter X.ρ = f}

/-- Representative of an irreducible character. -/
def model (i : IrrepIndex G) : FDRep ℂ G := i.property.choose

instance (i : IrrepIndex G) : IsIrreducible (model i).ρ := i.property.choose_spec.1

omit [Fintype G] in
private theorem model_char (i : IrrepIndex G) (g : G) :
    Representation.character (model i).ρ g = i.val (.mk g) :=
  congrFun i.property.choose_spec.2 (.mk g)

/-- Character index of an irreducible representation. -/
def indexOf (ρ : Representation ℂ G V) [h : IsIrreducible ρ] : IrrepIndex G :=
  ⟨classCharacter ρ, FDRep.of ρ, h, rfl⟩

set_option linter.unusedFintypeInType false in
/-- The index identifies irreducibles precisely up to equivalence of representations. -/
theorem irrep_index_eq_iff (ρ : Representation ℂ G V) (σ : Representation ℂ G W)
    [IsIrreducible ρ] [IsIrreducible σ] :
    indexOf ρ = indexOf σ ↔ Nonempty (ρ.Equiv σ) := by
  constructor
  · intro h
    have he : ρ.character = σ.character := funext fun g =>
      congrArg (fun i : IrrepIndex G => i.val (.mk g)) h
    by_contra hne
    have a := first_orthogonality ρ σ
    have b := first_orthogonality ρ ρ
    simp only [ite_eq_right hne, ← he] at a
    simp only [ite_eq_left (Nonempty.intro (Representation.Equiv.refl ρ))] at b
    exact one_ne_zero (b.symm.trans a)
  · rintro ⟨e⟩
    apply Subtype.ext
    funext c
    induction c using Quotient.inductionOn with
    | _ g => exact congrFun (Representation.char_iso e) g

omit [Fintype G] in
private theorem index_model (i : IrrepIndex G) : indexOf (model i).ρ = i :=
  Subtype.ext i.property.choose_spec.2

/-- Coefficient of a class function along an irreducible character. -/
def coefficient (i : IrrepIndex G) : (ConjClasses G → ℂ) →ₗ[ℂ] ℂ where
  toFun f := characterInner (fun g => i.val (.mk g)) (fun g => f (.mk g))
  map_add' f h := by simp [characterInner, mul_add, Finset.sum_add_distrib]
  map_smul' c f := by
    simp [characterInner, Finset.mul_sum, mul_left_comm, mul_comm, mul_assoc]

open scoped Classical in
/-- Orthogonality of the character table rows. -/
theorem row_orthogonality (i j : IrrepIndex G) :
    characterInner (fun g => i.val (.mk g)) (fun g => j.val (.mk g)) =
      if i = j then 1 else 0 := by
  simpa only [← model_char, ← irrep_index_eq_iff, index_model] using
    first_orthogonality (model i).ρ (model j).ρ

open scoped Classical in
private theorem coeff_row (i j : IrrepIndex G) :
    coefficient i j.val = if i = j then 1 else 0 := row_orthogonality i j

omit [Fintype G] in
private theorem independent_rows [Finite G] :
    LinearIndependent ℂ (fun i : IrrepIndex G => i.val) := by
  classical
  let := Fintype.ofFinite G
  rw [linearIndependent_iff']
  intro s c h i hi
  simpa [coeff_row, hi] using congrArg (coefficient i) h

@[no_expose] noncomputable instance : Fintype (IrrepIndex G) :=
  @Fintype.ofFinite _ independent_rows.finite

open scoped MonoidAlgebra

/-- The element of the group algebra with the given coefficients. -/
private def element (f : G → ℂ) : ℂ[G] := ∑ g, MonoidAlgebra.single g (f g)

omit [FiniteDimensional ℂ V] in
private theorem element_action (ρ : Representation ℂ G V) (f : G → ℂ) :
    ρ.asAlgebraHom (element f) = ∑ g, f g • ρ g := by simp [element]

set_option backward.isDefEq.respectTransparency false in
omit [Fintype G] in
/-- Maschke's decomposition of the regular module makes the simple modules jointly faithful. -/
private theorem algebra_ext [Finite G] {a b : ℂ[G]}
    (h : ∀ (X : FDRep ℂ G), IsIrreducible X.ρ →
      Representation.asAlgebraHom X.ρ a = Representation.asAlgebraHom X.ρ b) : a = b := by
  let := Fintype.ofFinite G
  have hz : a - b ∈ (⊤ : Submodule ℂ[G] ℂ[G]).annihilator := by
    rw [← IsSemisimpleModule.sSup_simples_eq_top ℂ[G] ℂ[G], sSup_eq_iSup',
      Submodule.annihilator_iSup,
      Submodule.mem_iInf]
    rintro ⟨S, hS⟩
    let σ := Representation.ofModule (k := ℂ) (G := G) S
    have : IsSimpleModule ℂ[G] S := hS
    have : Module.Finite ℂ[G] S := inferInstance
    let : Module ℂ (RestrictScalars ℂ ℂ[G] S) := RestrictScalars.module ..
    let : Module ℂ[G] (RestrictScalars ℂ ℂ[G] S) := RestrictScalars.moduleOrig ..
    have : Module.Finite ℂ[G] (RestrictScalars ℂ ℂ[G] S) := ‹Module.Finite ℂ[G] S›
    have : FiniteDimensional ℂ (RestrictScalars ℂ ℂ[G] S) := Module.Finite.trans ℂ[G] _
    have e := h (FDRep.of σ) ((Representation.isSimpleModule_iff_irreducible_ofModule _).mp hS)
    apply Submodule.mem_annihilator.mpr
    intro x hx
    have he := DFunLike.congr_fun e ((RestrictScalars.addEquiv ℂ ℂ[G] S).symm ⟨x, hx⟩)
    change (Representation.ofModule (k := ℂ) (G := G) S).asAlgebraHom a _ =
      (Representation.ofModule (k := ℂ) (G := G) S).asAlgebraHom b _ at he
    simp only [ofModule_asAlgebraHom_apply_apply, AddEquiv.apply_symm_apply,
      EmbeddingLike.apply_eq_iff_eq] at he
    change (a - b) * x = 0
    rw [sub_mul, sub_eq_zero]
    exact congrArg (fun z : S => z.val) he
  have := Submodule.mem_annihilator.mp hz 1 Submodule.mem_top
  simpa [smul_eq_mul, sub_eq_zero] using this

omit [FiniteDimensional ℂ V] in
private theorem central_action (ρ : Representation ℂ G V) (f : ConjClasses G → ℂ) (h : G) :
    Commute (ρ.asAlgebraHom (element (fun g => f (.mk g)))) (ρ h) := by
  rw [element_action]
  unfold Commute SemiconjBy
  simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, ← map_mul]
  apply Fintype.sum_equiv (MulAut.conj h⁻¹).toEquiv
  intro g
  have hc : ConjClasses.mk g = ConjClasses.mk (h⁻¹ * g * h) :=
    ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_iff.mpr ⟨h⁻¹, by simp⟩)
  change f _ • ρ (g * h) = f (.mk (h⁻¹ * g * (h⁻¹)⁻¹)) • ρ (h * (h⁻¹ * g * (h⁻¹)⁻¹))
  rw [inv_inv, ← hc]
  simp [mul_assoc]

private theorem scalar_action (ρ : Representation ℂ G V) [IsIrreducible ρ]
    (f : ConjClasses G → ℂ) :
    ∃ c : ℂ, ρ.asAlgebraHom (element (fun g => f (.mk g))) = c • 1 := by
  let T : IntertwiningMap ρ ρ := ⟨_, fun g => (central_action ρ f g).eq⟩
  obtain ⟨c, hc⟩ := IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed.2 T
  exact ⟨c, congrArg IntertwiningMap.toLinearMap hc.symm⟩

private def weightedElement (f : ConjClasses G → ℂ) : ℂ[G] :=
  (Nat.card G : ℂ)⁻¹ • element (fun g => conj (f (.mk g)))

omit [FiniteDimensional ℂ V] in
private theorem weighted_trace (f : ConjClasses G → ℂ) (σ : Representation ℂ G V) :
    LinearMap.trace ℂ V (σ.asAlgebraHom (weightedElement f)) =
      characterInner (fun g => f (.mk g)) σ.character := by
  simp [weightedElement, element_action, characterInner, Representation.character]

private theorem weighted_scalar (f : ConjClasses G → ℂ) (σ : Representation ℂ G V)
    [IsIrreducible σ] : ∃ c : ℂ, σ.asAlgebraHom (weightedElement f) = c • 1 := by
  obtain ⟨c, hc⟩ := scalar_action σ (fun x => conj (f x))
  exact ⟨_, by rw [weightedElement, map_smul, hc, smul_smul]⟩

omit [Group G] in
private theorem inner_swap (f h : G → ℂ) :
    conj (characterInner f h) = characterInner h f := by
  simp [characterInner, mul_comm]

omit [Fintype G] in
private theorem dimension_ne_zero (σ : Representation ℂ G V) [IsIrreducible σ] :
    (finrank ℂ V : ℂ) ≠ 0 := by
  have : Nontrivial σ.asModule := IsSimpleModule.nontrivial ℂ[G] _
  have : Nontrivial V := σ.asModuleEquiv.injective.nontrivial
  exact_mod_cast (finrank_pos (R := ℂ) (M := V)).ne'

private theorem coefficients_separate {f : ConjClasses G → ℂ}
    (hf : ∀ i : IrrepIndex G, coefficient i f = 0) : f = 0 := by
  classical
  have hz : weightedElement f = 0 := by
    apply algebra_ext
    intro X hX
    let σ : Representation ℂ G X := X.ρ
    have : IsIrreducible σ := hX
    obtain ⟨c, hc⟩ := weighted_scalar f σ
    have ht := weighted_trace f σ
    have h := congrArg conj (hf (indexOf σ))
    change conj (characterInner σ.character (fun g => f (.mk g))) = conj 0 at h
    rw [inner_swap, map_zero] at h
    rw [hc, map_smul, LinearMap.trace_one, h, smul_eq_mul] at ht
    change σ.asAlgebraHom (weightedElement f) = σ.asAlgebraHom 0
    rw [hc, (mul_eq_zero.mp ht).resolve_right (dimension_ne_zero σ), zero_smul, map_zero]
  funext k
  induction k using Quotient.inductionOn with
  | _ g =>
    have h := congrArg (fun a : ℂ[G] => a.coeff g) hz
    change f (.mk g) = 0
    simpa [weightedElement, element, MonoidAlgebra.coeff_sum,
      Finsupp.single_apply] using h

/-- Fourier expansion of every class function in irreducible characters. -/
theorem class_function_expansion (f : ConjClasses G → ℂ) :
    f = ∑ i : IrrepIndex G, coefficient i f • i.val := by
  classical
  apply sub_eq_zero.mp
  apply coefficients_separate
  intro j
  simp [coeff_row]

/-- The irreducible rows form a basis; their averaged inner products are given by
`row_orthogonality`. -/
@[no_expose] def characterBasis : Basis (IrrepIndex G) ℂ (ConjClasses G → ℂ) :=
  Basis.mk independent_rows <| by
    intro f _
    rw [class_function_expansion f]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- Basis vectors are the indexed characters. -/
theorem character_basis_apply (i : IrrepIndex G) : characterBasis i = i.val :=
  Basis.mk_apply ..

set_option linter.unusedFintypeInType false in
/-- There are as many irreducibles as conjugacy classes. -/
theorem number_of_irreps : Nat.card (IrrepIndex G) = Nat.card (ConjClasses G) := by
  classical
  let := Fintype.ofFinite (ConjClasses G)
  simpa [Nat.card_eq_fintype_card] using (finrank_eq_card_basis (characterBasis (G := G))).symm

open scoped Classical in
/-- Each column has squared norm equal to the group order divided by its class size. -/
theorem second_orthogonality (k l : ConjClasses G) :
    ∑ i : IrrepIndex G, conj (i.val k) * i.val l =
      if k = l then (Nat.card G : ℂ) / (Nat.card k.carrier : ℂ) else 0 := by
  classical
  let s := Finset.univ.filter (fun g : G => ConjClasses.mk g = k)
  have hs : s.card = Nat.card k.carrier := by
    rw [← Nat.card_eq_finsetCard]
    apply Nat.card_congr
    exact Equiv.subtypeEquivRight fun g => by simp [s, ConjClasses.mem_carrier_iff_mk_eq]
  have hn : (Nat.card k.carrier : ℂ) ≠ 0 := by
    have : Nonempty k.carrier := by
      induction k using Quotient.inductionOn with
      | _ g => exact ⟨g, ConjClasses.mem_carrier_iff_mk_eq.mpr rfl⟩
    exact_mod_cast Nat.card_pos.ne'
  let f : ConjClasses G → ℂ := fun j => if j = k then 1 else 0
  have hc (i : IrrepIndex G) : coefficient i f =
      (Nat.card G : ℂ)⁻¹ * (Nat.card k.carrier : ℂ) * conj (i.val k) := by
    change _ * ∑ g : G, conj (i.val (.mk g)) * f (.mk g) = _
    simp only [f, mul_ite, mul_one, mul_zero, ← Finset.sum_filter]
    rw [show (∑ g ∈ s, conj (i.val (.mk g))) = ∑ _g ∈ s, conj (i.val k) from
      Finset.sum_congr rfl fun g hg => by rw [(Finset.mem_filter.mp hg).2]]
    simp [hs, mul_assoc]
  have e := congrFun (class_function_expansion f) l
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hc, mul_assoc,
    ← Finset.mul_sum] at e
  by_cases h : k = l
  · subst l
    simp only [f, ite_true, eq_self] at e ⊢
    field_simp at e ⊢
    linear_combination -e
  · rw [ite_eq_right h]
    change (if l = k then (1 : ℂ) else 0) = _ at e
    rw [ite_eq_right (Ne.symm h)] at e
    exact (mul_eq_zero.mp ((mul_eq_zero.mp e.symm).resolve_left (inv_ne_zero
      (NeZero.ne _)))).resolve_left hn

private def primitiveElement (i : IrrepIndex G) : ℂ[G] :=
  (finrank ℂ (model i) : ℂ) • weightedElement i.val

/-- Central character projector in a representation of the point group. -/
@[no_expose] def isotypicProjector (i : IrrepIndex G) (ρ : Representation ℂ G V) : Module.End ℂ V :=
  ρ.asAlgebraHom (primitiveElement i)

omit [FiniteDimensional ℂ V] in
/-- Character formula for the isotypic projector. -/
theorem projector_formula (i : IrrepIndex G) (ρ : Representation ℂ G V) :
    isotypicProjector i ρ = ((finrank ℂ (model i) : ℂ) / Nat.card G) •
      ∑ g : G, conj (i.val (.mk g)) • ρ g := by
  simp [isotypicProjector, primitiveElement, weightedElement, element_action, smul_smul,
    div_eq_mul_inv]

omit [FiniteDimensional ℂ V] in
/-- The projector commutes with the group action. -/
theorem projector_equivariant (i : IrrepIndex G) (ρ : Representation ℂ G V) (h : G) :
    Commute (isotypicProjector i ρ) (ρ h) := by
  simp only [isotypicProjector, primitiveElement, weightedElement, map_smul]
  exact ((central_action ρ (fun k => conj (i.val k)) h).smul_left _).smul_left _

open scoped Classical in
/-- Schur's lemma fixes the scalar on each irreducible summand by its trace. -/
theorem projector_on_irrep (i : IrrepIndex G) (ρ : Representation ℂ G V) [IsIrreducible ρ] :
    isotypicProjector i ρ = if i = indexOf ρ then 1 else 0 := by
  obtain ⟨c, hc⟩ := weighted_scalar i.val ρ
  have ht := weighted_trace i.val ρ
  change _ = coefficient i (indexOf ρ).val at ht
  rw [coeff_row, hc, map_smul, LinearMap.trace_one, smul_eq_mul] at ht
  simp only [isotypicProjector, primitiveElement, map_smul, hc, smul_smul]
  split_ifs at ht ⊢ with h
  · have hd : (finrank ℂ (model i) : ℂ) = finrank ℂ V := by
      rw [← Representation.char_one (model i).ρ, model_char, h]
      exact ρ.char_one
    rw [hd, mul_comm, ht, one_smul]
  · rw [(mul_eq_zero.mp ht).resolve_right (dimension_ne_zero ρ), mul_zero, zero_smul]

omit [FiniteDimensional ℂ V] in
open scoped Classical in
/-- On the image of any intertwiner from an irreducible representation the projector
acts as the identity or zero according to the isomorphism class of the source. -/
theorem projector_on_subrepresentation (i : IrrepIndex G) (σ : Representation ℂ G W)
    (ρ : Representation ℂ G V) [IsIrreducible σ] (u : IntertwiningMap σ ρ) (w : W) :
    isotypicProjector i ρ (u w) = if i = indexOf σ then u w else 0 := by
  have hn : isotypicProjector i ρ (u w) = u (isotypicProjector i σ w) := by
    simp only [projector_formula, LinearMap.smul_apply, LinearMap.sum_apply, map_smul,
      map_sum, u.isIntertwining]
  rw [hn, projector_on_irrep]
  split <;> simp

/-- The sum of the images of all equivariant maps from the chosen irreducible model. -/
def isotypicSubspace (i : IrrepIndex G) (ρ : Representation ℂ G V) : Submodule ℂ V :=
  ⨆ u : IntertwiningMap (model i).ρ ρ, LinearMap.range u.toLinearMap

omit [FiniteDimensional ℂ V] in
set_option backward.isDefEq.respectTransparency false in
/-- The projector has the prescribed isotypic range. -/
theorem projector_range (i : IrrepIndex G) (ρ : Representation ℂ G V) :
    LinearMap.range (isotypicProjector i ρ) = isotypicSubspace i ρ := by
  apply le_antisymm
  · rintro _ ⟨v, rfl⟩
    let pieces := {S : Submodule ℂ[G] ρ.asModule | IsSimpleModule ℂ[G] S}
    have hv : ρ.asModuleEquiv.symm v ∈ ⨆ S : pieces, S.val := by
      rw [← sSup_eq_iSup', IsSemisimpleModule.sSup_simples_eq_top]
      exact Submodule.mem_top
    refine Submodule.iSup_induction (motive := fun x => isotypicProjector i ρ
      (ρ.asModuleEquiv x) ∈ isotypicSubspace i ρ) _ hv ?_ (by simp)
      (fun x y hx hy => by simpa using (isotypicSubspace i ρ).add_mem hx hy)
    rintro ⟨S, hS⟩ x hx
    let σ := Representation.ofModule (k := ℂ) (G := G) S
    have : IsSimpleModule ℂ[G] S := hS
    let : Module ℂ (RestrictScalars ℂ ℂ[G] S) := RestrictScalars.module ..
    let : Module ℂ[G] (RestrictScalars ℂ ℂ[G] S) := RestrictScalars.moduleOrig ..
    have : Module.Finite ℂ[G] (RestrictScalars ℂ ℂ[G] S) := inferInstanceAs (Module.Finite ℂ[G] S)
    have : FiniteDimensional ℂ (RestrictScalars ℂ ℂ[G] S) := Module.Finite.trans ℂ[G] _
    have : IsIrreducible σ := (isSimpleModule_iff_irreducible_ofModule S).mp hS
    let incl : σ.asModule →ₗ[ℂ[G]] ρ.asModule :=
      { toFun := fun z => ((RestrictScalars.addEquiv ℂ ℂ[G] S) (σ.asModuleEquiv z)).val
        map_add' := fun _ _ => rfl
        map_smul' := fun a z => congrArg Subtype.val (smul_ofModule_asModule S a z) }
    let u := (IntertwiningMap.equivLinearMapAsModule σ ρ).symm incl
    let w := (RestrictScalars.addEquiv ℂ ℂ[G] S).symm ⟨x, hx⟩
    change isotypicProjector i ρ (u w) ∈ _
    rw [projector_on_subrepresentation]
    split_ifs with h
    · obtain ⟨e⟩ := (irrep_index_eq_iff (model i).ρ σ).mp ((index_model i).trans h)
      apply (le_iSup (fun t : IntertwiningMap (model i).ρ ρ => t.toLinearMap.range)
        (u.comp e.toIntertwiningMap))
      exact ⟨e.symm w, congrArg u (e.toLinearEquiv.apply_symm_apply w)⟩
    · exact Submodule.zero_mem _
  · apply iSup_le
    rintro u _ ⟨w, rfl⟩
    exact ⟨u w, by simpa [index_model] using projector_on_subrepresentation i (model i).ρ ρ u w⟩

open scoped Classical in
private theorem primitive_mul (i j : IrrepIndex G) :
    primitiveElement i * primitiveElement j = if i = j then primitiveElement i else 0 := by
  apply algebra_ext
  intro X hX
  let ρ : Representation ℂ G X := X.ρ
  have : IsIrreducible ρ := hX
  change ρ.asAlgebraHom _ = ρ.asAlgebraHom _
  simp only [map_mul, apply_ite, map_zero, ← isotypicProjector.eq_def, projector_on_irrep]
  split_ifs <;> simp_all

omit [FiniteDimensional ℂ V] in
/-- Each isotypic projector is idempotent. -/
theorem projector_idempotent (i : IrrepIndex G) (ρ : Representation ℂ G V) :
    isotypicProjector i ρ * isotypicProjector i ρ = isotypicProjector i ρ := by
  simp [isotypicProjector, ← map_mul, primitive_mul]

omit [FiniteDimensional ℂ V] in
/-- Distinct isotypic projectors have zero product. -/
theorem projector_orthogonal {i j : IrrepIndex G} (h : i ≠ j) (ρ : Representation ℂ G V) :
    isotypicProjector i ρ * isotypicProjector j ρ = 0 := by
  simp [isotypicProjector, ← map_mul, primitive_mul, h]

omit [FiniteDimensional ℂ V] in
/-- The isotypic projectors sum to the identity. -/
theorem projector_complete (ρ : Representation ℂ G V) :
    ∑ i : IrrepIndex G, isotypicProjector i ρ = 1 := by
  classical
  have he : ∑ i : IrrepIndex G, primitiveElement i = 1 := by
    apply algebra_ext
    intro X hX
    let σ : Representation ℂ G X := X.ρ
    have : IsIrreducible σ := hX
    change σ.asAlgebraHom _ = σ.asAlgebraHom _
    simp [← isotypicProjector.eq_def, projector_on_irrep]
  simpa [isotypicProjector] using congrArg ρ.asAlgebraHom he

set_option linter.unusedFintypeInType false in
open scoped Classical in
/-- The regular action permutes the group basis freely away from the identity. -/
theorem regular_character (g : G) :
    (ofMulAction ℂ G G).character g = if g = 1 then Nat.card G else 0 := by
  classical
  rw [Representation.character, LinearMap.trace_eq_matrix_trace ℂ (MonoidAlgebra.basis G ℂ)]
  simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply, MonoidAlgebra.basis_apply,
    ofMulAction_single, smul_eq_mul]
  change (∑ x : G, (Finsupp.single (g * x) (1 : ℂ)) x) = _
  by_cases h : g = 1 <;> simp [h, Nat.card_eq_fintype_card]

/-- In any finite-dimensional representation the Fourier coefficients of the
character are the multiplicities of its irreducible constituents. -/
theorem character_decomposition (ρ : Representation ℂ G V) (g : G) :
    ρ.character g = ∑ i : IrrepIndex G,
      (finrank ℂ (IntertwiningMap (model i).ρ ρ) : ℂ) * i.val (.mk g) := by
  have hc (i : IrrepIndex G) : coefficient i (classCharacter ρ) =
      finrank ℂ (IntertwiningMap (model i).ρ ρ) := by
    change characterInner (fun x => i.val (.mk x)) ρ.character = _
    simp only [← model_char]
    exact character_multiplicity (model i).ρ ρ
  change classCharacter ρ (.mk g) = _
  simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hc] using
    congrFun (class_function_expansion (classCharacter ρ)) (.mk g)

/-- Regular multiplicity equals representation dimension. -/
theorem regular_multiplicity (i : IrrepIndex G) :
    characterInner (fun g => i.val (.mk g)) (ofMulAction ℂ G G).character =
      finrank ℂ (model i) := by
  classical
  simp [characterInner, regular_character, mul_ite, ← model_char]
  field_simp

/-- Character decomposition of the regular representation, including all multiplicities. -/
theorem regular_decomposition (g : G) :
    (ofMulAction ℂ G G).character g =
      ∑ i : IrrepIndex G, (finrank ℂ (model i) : ℂ) * i.val (.mk g) := by
  have h := congrFun (class_function_expansion (classCharacter (ofMulAction ℂ G G))) (.mk g)
  change classCharacter (ofMulAction ℂ G G) (.mk g) = _
  simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    show ∀ i : IrrepIndex G, coefficient i (classCharacter (ofMulAction ℂ G G)) =
      finrank ℂ (model i) from regular_multiplicity] using h

/-- Degree-sum formula obtained by evaluating the regular decomposition at the identity. -/
theorem sum_squared_dimensions :
    ∑ i : IrrepIndex G, (finrank ℂ (model i)) ^ 2 = Nat.card G := by
  have h := regular_decomposition (G := G) 1
  rw [regular_character] at h
  simp only [eq_self, ite_true, ← model_char, Representation.char_one,
    ← sq] at h
  exact_mod_cast h.symm

section TrigonalPyramid

open DihedralGroup Chemlib.Structure.PointGroupOperations
open scoped Matrix

/-- The six operations of a trigonal pyramid, with its three ligands on the
positive coordinate axes and its principal axis along the body diagonal. -/
abbrev C3v := DihedralGroup 3

/-- Evaluate a dihedral element from the rotation and reflection matrices. -/
def dihedralMatrices {n : ℕ} (r s : Matrix (Fin n) (Fin n) ℤ) :
    C3v → Matrix (Fin n) (Fin n) ℤ
  | .r i => r ^ i.val
  | .sr i => s * r ^ i.val

/-- Integral spatial matrices of the trigonal group. -/
def spatialInt : C3v →* Matrix (Fin 3) (Fin 3) ℤ where
  toFun := dihedralMatrices !![0,0,1; 1,0,0; 0,1,0] !![0,1,0; 1,0,0; 0,0,1]
  map_one' := by decide
  map_mul' := by decide

/-- Faithful spatial realization in the upstream orthogonal point-group model. -/
def c3vSpatial : C3v →* O3 where
  toFun g := ⟨(Int.castRingHom ℝ).mapMatrix (spatialInt g), by
    apply (Matrix.mem_orthogonalGroup_iff' _ _).mpr
    have h : ∀ x : C3v, (spatialInt x)ᵀ * spatialInt x = 1 := by decide
    have e := congrArg (Int.castRingHom ℝ).mapMatrix (h g)
    rw [map_mul, map_one] at e
    exact e⟩
  map_one' := Subtype.ext (by simp)
  map_mul' g h := Subtype.ext (by simp only [map_mul]; rfl)

/-- The spatial action is faithful. -/
theorem c3v_faithful : Function.Injective c3vSpatial := by
  intro g h e
  have eqInt : spatialInt g = spatialInt h := by
    ext a b
    have he := congrArg (fun Q : O3 => Q.val a b) e
    change ((spatialInt g a b : ℤ) : ℝ) = (spatialInt h a b : ℝ) at he
    exact_mod_cast he
  have faithful : ∀ x y : C3v, spatialInt x = spatialInt y → x = y := by decide
  exact faithful g h eqInt

/-- The 120-degree rotation and the vertical mirror do not commute. -/
theorem c3v_nonabelian : (r 1 : C3v) * sr 0 ≠ sr 0 * r 1 := by decide

/-- Normal to the chosen mirror plane. -/
def mirrorNormal : Vec3 := ![Real.sqrt 2 / 2, -(Real.sqrt 2 / 2), 0]

private theorem mirror_unit : UnitAxis mirrorNormal := by
  have h := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  simp [UnitAxis, dotProduct, Fin.sum_univ_three, mirrorNormal]
  nlinarith

/-- The chosen mirror acts by reflection. -/
theorem c3v_mirror : (c3vSpatial (sr 0)).val = reflection mirrorNormal := by
  have h := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hs : spatialInt (sr 0) = !![0,1,0; 1,0,0; 0,0,1] := by decide
  change ((Int.castRingHom ℝ).mapMatrix (spatialInt (sr 0))) = _
  rw [hs]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [reflection, axisProjector, mirrorNormal, Matrix.one_apply] <;> nlinarith

/-- The mirror has trace one. -/
theorem c3v_mirror_trace : (c3vSpatial (sr 0)).val.trace = 1 := by
  rw [c3v_mirror, trace_reflection mirror_unit]

/-- Unit axis through the apex, in the direction (1, 1, 1). -/
def principalAxis : Vec3 := fun _ => Real.sqrt 3 / 3

/-- The principal axis has unit length. -/
theorem c3v_axis_unit : UnitAxis principalAxis := by
  have h := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  simp [UnitAxis, dotProduct, principalAxis]
  nlinarith

/-- Spatial rotation about the principal axis. -/
theorem c3v_rotation :
    (c3vSpatial (r 1)).val = rotation principalAxis (2 * Real.pi / 3) := by
  have h := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hr : spatialInt (r 1) = !![0,0,1; 1,0,0; 0,1,0] := by decide
  change (Int.castRingHom ℝ).mapMatrix (spatialInt (r 1)) = _
  rw [hr, show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [rotation, axisProjector, crossMatrix, principalAxis, Matrix.one_apply,
      Real.sin_pi_sub, Real.cos_pi_sub] <;> nlinarith

/-- Every operation is a power of the threefold rotation, optionally preceded by a mirror. -/
theorem c3v_generators (g : C3v) : ∃ n : Fin 3,
    (c3vSpatial g).val = rotation principalAxis (2 * Real.pi / 3) ^ n.val ∨
    (c3vSpatial g).val = reflection mirrorNormal * rotation principalAxis (2 *
      Real.pi / 3) ^ n.val := by
  rw [← c3v_rotation, ← c3v_mirror]
  have power (i : ZMod 3) : (c3vSpatial (r 1)).val ^ i.val = (c3vSpatial (r i)).val := by
    have e : (r 1 : C3v) ^ i.val = r i := by rw [r_one_pow, ZMod.natCast_zmod_val]
    rw [← e, map_pow]
    rfl
  cases g with
  | r i => exact ⟨i, Or.inl (power i).symm⟩
  | sr i =>
    refine ⟨i, Or.inr ?_⟩
    change (c3vSpatial (sr i)).val = (c3vSpatial (sr 0)).val * (c3vSpatial (r 1)).val ^ i.val
    rw [power, ← show sr 0 * r i = sr i by simp, map_mul]
    rfl

/-- The plane perpendicular to the principal axis has integral basis
`e₀ − e₂, e₁ − e₂`. -/
def planarInt : C3v →* Matrix (Fin 2) (Fin 2) ℤ where
  toFun := dihedralMatrices !![-1,-1; 1,0] !![0,1; 1,0]
  map_one' := by decide
  map_mul' := by decide

/-- The planar representation on the invariant plane. -/
theorem c3v_invariant_plane (g : C3v) :
    spatialInt g * !![1,0; 0,1; -1,-1] = !![1,0; 0,1; -1,-1] * planarInt g := by
  revert g
  decide

/-- One-dimensional totally symmetric and reflection-sign representations, and the
two-dimensional planar representation, in conventional row order A₁, A₂, E. -/
def oneDimensional (f : C3v →* ℂ) : Representation ℂ C3v ℂ :=
  (Algebra.lsmul ℂ ℂ ℂ).toMonoidHom.comp f

/-- Determinant character of the spatial action. -/
def c3vSign : C3v →* ℂ :=
  (Int.castRingHom ℂ).toMonoidHom.comp (Matrix.detMonoidHom.comp spatialInt)

/-- Complexification of the planar action. -/
def planeRep : Representation ℂ C3v (Fin 2 → ℂ) :=
  Matrix.toLinAlgEquiv'.toMonoidHom.comp ((Int.castRingHom ℂ).mapMatrix.toMonoidHom.comp planarInt)

/-- Three complex representations of the trigonal group. -/
def c3vRep : Fin 3 → FDRep ℂ C3v :=
  ![FDRep.of (Representation.trivial ℂ C3v ℂ), FDRep.of (oneDimensional c3vSign),
    FDRep.of planeRep]

/-- Column order: identity, nonidentity threefold rotation, vertical mirror. -/
def c3vColumn : C3v → Fin 3
  | .r i => if i = 0 then 0 else 1
  | .sr _ => 2

/-- The three chemical column labels identify exactly the conjugacy classes. -/
theorem c3v_conjugacy_classes (g h : C3v) : IsConj g h ↔ c3vColumn g = c3vColumn h := by
  rw [isConj_iff]
  revert g h
  decide

/-- Character table of the trigonal group. -/
def c3vTable : Matrix (Fin 3) (Fin 3) ℂ := !![1,1,1; 1,1,-1; 2,-1,0]

/-- Characters agree with the tabulated entries. -/
theorem c3v_character_entries (i : Fin 3) (g : C3v) :
    (c3vRep i).character g = c3vTable i (c3vColumn g) := by
  fin_cases i
  · change LinearMap.trace ℂ ℂ 1 = _
    cases g with
    | r j => by_cases h : j = 0 <;> simp [h, c3vTable, c3vColumn]
    | sr j => simp [c3vTable, c3vColumn]
  · change LinearMap.trace ℂ ℂ (c3vSign g • (1 : Module.End ℂ ℂ)) = _
    have hs : ∀ x : C3v, (spatialInt x).det = (match x with | .r _ => 1 | .sr _ => -1) := by decide
    rw [map_smul, LinearMap.trace_one]
    change ((spatialInt g).det : ℂ) * (finrank ℂ ℂ : ℂ) = _
    rw [hs]
    cases g with
    | r j => by_cases h : j = 0 <;> simp [h, c3vTable, c3vColumn]
    | sr j => simp [c3vTable, c3vColumn]
  · change LinearMap.trace ℂ _ (Matrix.toLin' ((Int.castRingHom ℂ).mapMatrix (planarInt g))) = _
    rw [Matrix.toLin'_apply', Matrix.trace_mulVecLin_eq]
    have ht : ∀ x : C3v, (planarInt x).trace =
      (match x with | .r j => if j = 0 then 2 else -1 | .sr _ => 0) := by decide
    change ((planarInt g).map (Int.castRingHom ℂ)).trace = _
    rw [← AddMonoidHom.map_trace, ht]
    cases g with
    | r j => by_cases h : j = 0 <;> simp [h, c3vTable, c3vColumn]
    | sr j => simp [c3vTable, c3vColumn]

/-- The three character rows are orthonormal. -/
theorem c3v_rows_orthonormal (i j : Fin 3) :
    characterInner (c3vRep i).character (c3vRep j).character = if i = j then 1 else 0 := by
  rw [characterInner, DihedralGroup.nat_card]
  simp only [c3v_character_entries]
  rw [← DihedralGroup.equivSum.symm.sum_comp, Fintype.sum_sum_type]
  have sum_three (f : ZMod 3 → ℂ) : ∑ x, f x = f 0 + f 1 + f 2 := Fin.sum_univ_three f
  fin_cases i <;> fin_cases j <;>
    norm_num [show (2 : ZMod 3) ≠ 0 by decide, map_ofNat, sum_three, c3vTable, c3vColumn,
      DihedralGroup.equivSum, Fin.sum_univ_three]

/-- Each row comes from an irreducible representation. -/
theorem c3v_rows_irreducible (i : Fin 3) : CategoryTheory.Simple (c3vRep i) := by
  apply (irreducible_criterion (c3vRep i)).mpr
  change characterInner (c3vRep i).character (c3vRep i).character = 1
  simpa using c3v_rows_orthonormal i i

/-- Sum of the squared representation degrees. -/
theorem c3v_degree_sum :
    (finrank ℂ (c3vRep 0))^2 + (finrank ℂ (c3vRep 1))^2 + (finrank ℂ (c3vRep 2))^2 =
      Nat.card C3v := by
  change (finrank ℂ ℂ)^2 + (finrank ℂ ℂ)^2 + (finrank ℂ (Fin 2 → ℂ))^2 = _
  norm_num [C3v, DihedralGroup.card]

/-- Every irreducible representation of the six spatial operations occurs in the table. -/
theorem c3v_table_exhaustive (X : FDRep ℂ C3v) [CategoryTheory.Simple X] :
    ∃ i : Fin 3, Nonempty (X ≅ c3vRep i) := by
  by_contra! h
  let σ : Representation ℂ C3v X := X.ρ
  let L : (C3v → ℂ) →ₗ[ℂ] ℂ :=
    { toFun := characterInner σ.character
      map_add' := fun f g => by simp [characterInner, mul_add, Finset.sum_add_distrib]
      map_smul' := fun a f => by
        simp [characterInner, Finset.mul_sum, mul_left_comm, mul_comm, mul_assoc] }
  have hz (i : Fin 3) : L (c3vRep i).character = 0 := by
    have := c3v_rows_irreducible i
    let := invertibleOfNonzero (NeZero.ne (Nat.card C3v : ℂ))
    have e := FDRep.char_orthonormal (c3vRep i) X
    have hn : ¬ Nonempty (c3vRep i ≅ X) := fun ⟨e⟩ => (h i).false e.symm
    rw [ite_eq_right hn] at e
    change characterInner σ.character (c3vRep i).character = 0
    rw [inner_inverse]
    exact e
  have hr : (ofMulAction ℂ C3v C3v).character =
      (c3vRep 0).character + (c3vRep 1).character + (2 : ℂ) • (c3vRep 2).character := by
    funext g
    simp only [regular_character, Pi.add_apply, Pi.smul_apply, c3v_character_entries,
      smul_eq_mul, DihedralGroup.nat_card]
    cases g with
    | r j =>
      have he : (r j : C3v) = 1 ↔ j = 0 := by change r j = r 0 ↔ _; simp only [r.injEq]
      by_cases hj : j = 0 <;> norm_num [he, c3vColumn, c3vTable, hj]
    | sr j =>
      have he : (sr j : C3v) ≠ 1 := by change sr j ≠ r 0; intro e; cases e
      norm_num [he, c3vColumn, c3vTable]
  have he : L (ofMulAction ℂ C3v C3v).character = 0 := by simp [hr, hz]
  change characterInner σ.character (ofMulAction ℂ C3v C3v).character = 0 at he
  have hd : finrank ℂ X = 0 := by
    simpa [characterInner, regular_character, mul_ite, mul_left_comm, mul_comm, mul_assoc] using he
  have : Subsingleton X := finrank_zero_iff.mp hd
  have hc (g : C3v) : σ.character g = 0 := by
    change LinearMap.trace ℂ X (σ g) = 0
    rw [Subsingleton.elim (σ g) 0, map_zero]
  have hn := (irreducible_criterion X).mp inferInstance
  change characterInner σ.character σ.character = 1 at hn
  simp [characterInner, hc] at hn

end TrigonalPyramid
end FormalChem.Structure.CharacterTables
