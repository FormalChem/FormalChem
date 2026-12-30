module

public import Chemlib.Composition.SymmetricMonoidalNetworks
public import Mathlib.CategoryTheory.Monoidal.Widesubcategory
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Hypergraph categories and finite cospans

Fong and Spivak, *An Invitation to Applied Category Theory* (2019),
Chapter 6, Definitions 6.52 and 6.60 and Example 6.61.

A finite cospan is represented by a reaction-free arrow of the network category.
Thus apex relabeling is quotiented out, while isolated apex points are retained.
The four operations are the forward and reversed cospans of the codiagonal and
the unique function from the empty set. In the strict presentation the feet are
numbered by finite ordinals and tensor concatenates consecutive blocks of ports.

## Physical Scope
- Quantities use the units and types declared by this module.
- Positivity and regularity hypotheses mark its admissible regime.
- Equations follow the stated coordinates and constitutive conventions.
- Results cover the finite or asymptotic regime in their hypotheses.
- Behavior outside those hypotheses is not inferred by these results.
-/

@[expose] public section

namespace FormalChem.Composition.HypergraphCategory

open CategoryTheory MonoidalCategory
open scoped MonoidalCategory
open Chemlib.Composition.SymmetricMonoidalNetworks

noncomputable section

universe v u v' u'

/-- Frobenius structure on one object. The inherited monoid and comonoid laws
include both unit laws and both counit laws. -/
structure SpecialCommFrobenius {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [SymmetricCategory C] (X : C) extends MonObj X, ComonObj X where
  mul_comm : (β_ X X).hom ≫ mul = mul
  comul_comm : comul ≫ (β_ X X).hom = comul
  frobenius_left : comul ▷ X ≫ (α_ X X X).hom ≫ X ◁ mul = mul ≫ comul
  frobenius_right : X ◁ comul ≫ (α_ X X X).inv ≫ mul ▷ X = mul ≫ comul
  special : comul ≫ mul = 𝟙 X

/-- A monoidally compatible choice of special commutative Frobenius structures. -/
structure Hypergraph (C : Type u) [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] where
  /-- Frobenius algebra assigned to each object. -/
  algebra : ∀ X : C, SpecialCommFrobenius X
  mul_tensor (X Y : C) : (algebra (X ⊗ Y)).mul =
    tensorμ X Y X Y ≫ ((algebra X).mul ⊗ₘ (algebra Y).mul)
  comul_tensor (X Y : C) : (algebra (X ⊗ Y)).comul =
    ((algebra X).comul ⊗ₘ (algebra Y).comul) ≫ tensorδ X Y X Y
  one_tensor (X Y : C) : (algebra (X ⊗ Y)).one =
    (λ_ (𝟙_ C)).inv ≫ ((algebra X).one ⊗ₘ (algebra Y).one)
  counit_tensor (X Y : C) : (algebra (X ⊗ Y)).counit =
    ((algebra X).counit ⊗ₘ (algebra Y).counit) ≫ (λ_ (𝟙_ C)).hom
  one_unit : (algebra (𝟙_ C)).one = 𝟙 _
  counit_unit : (algebra (𝟙_ C)).counit = 𝟙 _

/-- On the tensor unit, multiplication and comultiplication are the two directions
of the unitor. The nullary coherence equations determine both binary operations. -/
theorem unit_object_operations {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [SymmetricCategory C] (H : Hypergraph C) :
    (H.algebra (𝟙_ C)).mul = (λ_ (𝟙_ C)).hom ∧ (H.algebra (𝟙_ C)).comul = (λ_ (𝟙_ C)).inv := by
  constructor
  · simpa only [H.one_unit, id_whiskerRight, Category.id_comp] using (H.algebra (𝟙_ C)).one_mul
  · simpa only [H.counit_unit, id_whiskerRight, Category.comp_id] using
      (H.algebra (𝟙_ C)).counit_comul

/-- In a strict presentation all three structural isomorphisms are transports
along equalities of objects. -/
structure StrictHypergraph (C : Type u) [Category.{v} C] [MonoidalCategory C]
    [SymmetricCategory C] extends Hypergraph C where
  assoc_obj (X Y Z : C) : (X ⊗ Y) ⊗ Z = X ⊗ (Y ⊗ Z)
  left_obj (X : C) : (𝟙_ C) ⊗ X = X
  right_obj (X : C) : X ⊗ (𝟙_ C) = X
  assoc_hom (X Y Z : C) : (α_ X Y Z).hom = eqToHom (assoc_obj X Y Z)
  left_hom (X : C) : (λ_ X).hom = eqToHom (left_obj X)
  right_hom (X : C) : (ρ_ X).hom = eqToHom (right_obj X)

/-- A strict symmetric monoidal functor preserving the four chosen operations.
Object equalities supply its unit and tensor comparisons. -/
structure HypergraphFunctor {C : Type u} {D : Type u'} [Category.{v} C] [Category.{v'} D]
    [MonoidalCategory C] [SymmetricCategory C] [MonoidalCategory D] [SymmetricCategory D]
    (H : Hypergraph C) (K : Hypergraph D) extends C ⥤ D where
  tensor_obj (X Y : C) : toFunctor.obj (X ⊗ Y) = toFunctor.obj X ⊗ toFunctor.obj Y
  unit_obj : toFunctor.obj (𝟙_ C) = 𝟙_ D
  /-- Braiding preserved by the underlying functor. -/
  [braided : toFunctor.Braided]
  tensor_comparison (X Y : C) : Functor.LaxMonoidal.μ toFunctor X Y =
    eqToHom (tensor_obj X Y).symm
  unit_comparison : Functor.LaxMonoidal.ε toFunctor = eqToHom unit_obj.symm
  map_mul (X : C) : toFunctor.map (H.algebra X).mul =
    eqToHom (tensor_obj X X) ≫ (K.algebra (toFunctor.obj X)).mul
  map_one (X : C) : toFunctor.map (H.algebra X).one =
    eqToHom unit_obj ≫ (K.algebra (toFunctor.obj X)).one
  map_comul (X : C) : toFunctor.map (H.algebra X).comul =
    (K.algebra (toFunctor.obj X)).comul ≫ eqToHom (tensor_obj X X).symm
  map_counit (X : C) : toFunctor.map (H.algebra X).counit =
    (K.algebra (toFunctor.obj X)).counit ≫ eqToHom unit_obj.symm

/-- Cospans with a representative whose transition type is empty. -/
def reactionFree : MorphismProperty OpenNetCat := fun {X Y} f =>
  ∃ N : Cospan X Y, IsEmpty N.Transition ∧ arrow N = f

private theorem pureForward {X Y : OpenNetCat} (f : X → Y) : reactionFree (forward f) :=
  ⟨_, inferInstanceAs (IsEmpty Empty), rfl⟩

private theorem pureBackward {X Y : OpenNetCat} (f : Y → X) : reactionFree (backward f) :=
  ⟨_, inferInstanceAs (IsEmpty Empty), rfl⟩

instance : reactionFree.IsMultiplicative where
  id_mem X := pureForward (X := X) (Y := X) id
  comp_mem := by
    rintro X Y Z _ _ ⟨N, hN, rfl⟩ ⟨M, hM, rfl⟩
    exact ⟨_, inferInstanceAs (IsEmpty (N.Transition ⊕ M.Transition)), rfl⟩

instance : reactionFree.IsMonoidal := MorphismProperty.IsMonoidal.mk' _ (by
  rintro X Y U V _ _ ⟨N, hN, rfl⟩ ⟨M, hM, rfl⟩
  exact ⟨_, inferInstanceAs (IsEmpty (N.Transition ⊕ M.Transition)), rfl⟩)

instance : reactionFree.IsStableUnderBraiding where
  associator_hom_mem _ _ _ := pureForward _
  associator_inv_mem _ _ _ := pureForward _
  leftUnitor_hom_mem _ := pureForward _
  leftUnitor_inv_mem _ := pureForward _
  rightUnitor_hom_mem _ := pureForward _
  rightUnitor_inv_mem _ := pureForward _
  braiding_hom_mem _ _ := pureForward _
  braiding_inv_mem _ _ := pureForward _

/-- The category of finite feet and isomorphism classes of finite cospans. -/
abbrev FinCospan := WideSubcategory reactionFree

/-- Forward fold and creation, and their reversed cospans. -/
def finiteFrobenius (X : FinCospan) : SpecialCommFrobenius X where
  mul := ⟨multiplication X.obj, by exact pureForward _⟩
  one := ⟨unit X.obj, by exact pureForward _⟩
  comul := ⟨comultiplication X.obj, by exact pureBackward _⟩
  counit := ⟨counit X.obj, by exact pureBackward _⟩
  mul_assoc := WideSubcategory.hom_ext reactionFree (multiplication_assoc X.obj)
  one_mul := WideSubcategory.hom_ext reactionFree (multiplication_left_unit X.obj)
  mul_one := WideSubcategory.hom_ext reactionFree (multiplication_right_unit X.obj)
  mul_comm := WideSubcategory.hom_ext reactionFree (multiplication_comm X.obj)
  comul_assoc := WideSubcategory.hom_ext reactionFree (comultiplication_assoc X.obj)
  counit_comul := WideSubcategory.hom_ext reactionFree (comultiplication_left_counit X.obj)
  comul_counit := WideSubcategory.hom_ext reactionFree (comultiplication_right_counit X.obj)
  comul_comm := WideSubcategory.hom_ext reactionFree (comultiplication_comm X.obj)
  frobenius_left := WideSubcategory.hom_ext reactionFree (frobenius_left X.obj)
  frobenius_right := WideSubcategory.hom_ext reactionFree (frobenius_right X.obj)
  special := WideSubcategory.hom_ext reactionFree (special X.obj)

/-- Example 6.61, with disjoint union as tensor and pushout as composition. -/
def finiteCospanHypergraph : Hypergraph FinCospan where
  algebra := finiteFrobenius
  mul_tensor X Y := WideSubcategory.hom_ext reactionFree (multiplication_tensor X.obj Y.obj)
  comul_tensor X Y := WideSubcategory.hom_ext reactionFree (comultiplication_tensor X.obj Y.obj)
  one_tensor X Y := WideSubcategory.hom_ext reactionFree (unit_tensor X.obj Y.obj)
  counit_tensor X Y := WideSubcategory.hom_ext reactionFree (counit_tensor X.obj Y.obj)
  one_unit := WideSubcategory.hom_ext reactionFree unit_empty
  counit_unit := WideSubcategory.hom_ext reactionFree counit_empty

section Spiders

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
variable {X : C} (A : SpecialCommFrobenius X)

/-- A right-associated bundle of wires. Including zero allows creation and discard. -/
def wires (X : C) : ℕ → C
  | 0 => 𝟙_ C
  | 1 => X
  | n + 2 => X ⊗ wires X (n + 1)

/-- Merge an arbitrary number of wires into a single junction. -/
def merge : (n : ℕ) → wires X n ⟶ X
  | 0 => A.one
  | 1 => 𝟙 X
  | n + 2 => X ◁ merge (n + 1) ≫ A.mul

/-- Split a junction into an arbitrary number of wires. -/
def split : (n : ℕ) → X ⟶ wires X n
  | 0 => A.counit
  | 1 => 𝟙 X
  | n + 2 => A.comul ≫ X ◁ split (n + 1)

/-- Normal form for one spider, including spiders with no external legs. -/
def spider (m n : ℕ) : wires X m ⟶ wires X n := merge A m ≫ split A n

/-- Splitting into a positive number of wires and merging again gives the identity. -/
theorem split_merge_positive (k : ℕ) : split A (k + 1) ≫ merge A (k + 1) = 𝟙 X := by
  induction k with
  | zero => exact Category.id_comp _
  | succ k ih =>
    change (A.comul ≫ X ◁ split A (k + 1)) ≫ (X ◁ merge A (k + 1) ≫ A.mul) = _
    rw [Category.assoc]
    rw [← Category.assoc (X ◁ split A (k + 1)), ← whiskerLeft_comp, ih, whiskerLeft_id,
      Category.id_comp, A.special]

/-- Gluing along any positive number of parallel wires fuses two spiders. -/
theorem spider_fusion (m k n : ℕ) :
    spider A m (k + 1) ≫ spider A (k + 1) n = spider A m n := by
  simp only [spider, Category.assoc]
  rw [← Category.assoc (split A (k + 1)), split_merge_positive, Category.id_comp]

end Spiders

section Functors

set_option backward.isDefEq.respectTransparency false

variable {C : Type u} {D : Type u'} [Category.{v} C] [Category.{v'} D]
  [MonoidalCategory C] [SymmetricCategory C] [MonoidalCategory D] [SymmetricCategory D]
  {H : Hypergraph C} {K : Hypergraph D} (F : HypergraphFunctor H K) (X : C)

attribute [local instance] HypergraphFunctor.braided

/-- The comparison for a whole bundle of wires, obtained from the unit and binary comparisons. -/
def wireComparison : (n : ℕ) → wires (F.obj X) n ≅ F.obj (wires X n)
  | 0 => Functor.Monoidal.εIso F.toFunctor
  | 1 => Iso.refl _
  | n + 2 => (Iso.refl _ ⊗ᵢ wireComparison (n + 1)) ≪≫ Functor.Monoidal.μIso F.toFunctor X _

private theorem preserveMerge (n : ℕ) :
    (wireComparison F X n).hom ≫ F.map (merge (H.algebra X) n) = merge (K.algebra (F.obj X)) n := by
  match n with
  | 0 =>
    change Functor.LaxMonoidal.ε _ ≫ F.map (H.algebra X).one = _
    rw [F.unit_comparison, F.map_one]; simp [merge]
  | 1 => simpa only [wireComparison, merge, Iso.refl_hom, Category.id_comp] using F.map_id X
  | k + 2 =>
    have ih := preserveMerge (k + 1)
    have hm : Functor.LaxMonoidal.μ F.toFunctor X X ≫ F.map (H.algebra X).mul =
        (K.algebra (F.obj X)).mul := by rw [F.tensor_comparison, F.map_mul]; simp
    simp only [wireComparison, Iso.trans_hom, tensorIso_hom, Iso.refl_hom, id_tensorHom,
      Functor.Monoidal.μIso_hom, merge, Functor.map_comp, Category.assoc]
    rw [← Functor.LaxMonoidal.μ_natural_right_assoc, hm, ← whiskerLeft_comp_assoc, ih]

private theorem preserveSplit (n : ℕ) :
    F.map (split (H.algebra X) n) ≫ (wireComparison F X n).inv = split (K.algebra (F.obj X)) n := by
  match n with
  | 0 =>
    change F.map (H.algebra X).counit ≫ Functor.OplaxMonoidal.η F.toFunctor = _
    rw [F.map_counit, ← F.unit_comparison]; simp [split]
  | 1 => simp [wireComparison, split, wires]
  | k + 2 =>
    have ih := preserveSplit (k + 1)
    have hc : F.map (H.algebra X).comul ≫ Functor.OplaxMonoidal.δ F.toFunctor X X =
        (K.algebra (F.obj X)).comul := by rw [F.map_comul, ← F.tensor_comparison]; simp
    simp only [wireComparison, Iso.trans_inv, tensorIso_inv, Iso.refl_inv, id_tensorHom,
      Functor.Monoidal.μIso_inv, split, Functor.map_comp, Category.assoc]
    rw [← Functor.OplaxMonoidal.δ_natural_right_assoc, ← whiskerLeft_comp, ih, ← Category.assoc, hc]

/-- A hypergraph functor carries every spider, including creation and discard,
to the spider on the image object. -/
theorem map_spider (m n : ℕ) :
    (wireComparison F X m).hom ≫ F.map (spider (H.algebra X) m n) ≫ (wireComparison F X n).inv =
      spider (K.algebra (F.obj X)) m n := by
  rw [spider, Functor.map_comp, Category.assoc, preserveSplit, ← Category.assoc, preserveMerge,
    spider]

end Functors

/-- Realize a finite cospan with arbitrary legs and with no transitions. -/
def diagram {X Y : FinCospan} {P : Type} [Finite P] (i : X.obj → P) (o : Y.obj → P) : X ⟶ Y :=
  let N : Cospan X.obj Y.obj :=
    { Place := P, Transition := Empty, stoich := fun _ => Empty.elim,
      inlet := Function.Embedding.ofIsEmpty, outlet := Function.Embedding.ofIsEmpty,
      input := i, output := o }
  ⟨arrow N, ⟨N, inferInstanceAs (IsEmpty Empty), rfl⟩⟩

/-- Equality of finite cospans amounts exactly to a bijection preserving both legs. -/
theorem diagram_eq_iff {X Y : FinCospan} {P Q : Type} [Finite P] [Finite Q]
    (i : X.obj → P) (o : Y.obj → P) (j : X.obj → Q) (u : Y.obj → Q) :
    diagram i o = diagram j u ↔ ∃ e : P ≃ Q, (∀ x, e (i x) = j x) ∧ (∀ y, e (o y) = u y) := by
  constructor
  · intro h
    obtain ⟨e⟩ := arrow_eq_iff.mp (congrArg InducedWideCategory.Hom.hom h)
    exact ⟨e.p, e.inp, e.out⟩
  · rintro ⟨e, hi, ho⟩
    exact WideSubcategory.hom_ext _ (arrow_eq_iff.mpr
      ⟨⟨e, Equiv.refl _, fun _ t => t.elim, hi, ho⟩⟩)

/-- Every morphism has a finite-apex diagram, including its isolated components. -/
theorem exists_diagram {X Y : FinCospan} (f : X ⟶ Y) :
    ∃ (P : Type) (_ : Finite P) (i : X.obj → P) (o : Y.obj → P), f = diagram i o := by
  obtain ⟨N, h, hN⟩ := f.property
  refine ⟨N.Place, N.finitePlace, N.input, N.output, WideSubcategory.hom_ext _ ?_⟩
  rw [← hN]
  exact arrow_eq_iff.mpr ⟨⟨Equiv.refl _, Equiv.equivOfIsEmpty _ _, fun _ t => isEmptyElim t,
    fun _ => rfl, fun _ => rfl⟩⟩

/-- One junction, with every boundary port incident to its single apex point. -/
def junction (X Y : FinCospan) : X ⟶ Y := diagram (fun _ => ()) (fun _ => ())

/-- Exactly the singleton-apex cospans are already in connected normal form. -/
theorem diagram_eq_junction_iff {X Y : FinCospan} {P : Type} [Finite P]
    (i : X.obj → P) (o : Y.obj → P) :
    diagram i o = junction X Y ↔ Nonempty P ∧ Subsingleton P := by
  rw [junction, diagram_eq_iff]
  constructor
  · rintro ⟨e, _, _⟩
    exact ⟨⟨e.symm ()⟩, ⟨fun x y => e.injective (Subsingleton.elim _ _)⟩⟩
  · rintro ⟨⟨p⟩, hp⟩
    exact ⟨⟨fun _ => (), fun _ => p, fun x => hp.elim p x, fun _ => rfl⟩, fun _ => rfl,
      fun _ => rfl⟩

/-- A nonempty interface identifies the two apex points in the pushout, for
any finite input and output feet (including empty external feet). -/
theorem junction_fusion (X Y Z : FinCospan) (h : Nonempty Y.obj.carrier) :
    junction X Y ≫ junction Y Z = junction X Z := by
  obtain ⟨y⟩ := h
  apply WideSubcategory.hom_ext _
  apply arrow_eq_iff.mpr
  refine ⟨⟨⟨fun _ => (), fun _ => Quot.mk _ (Sum.inl ()), ?_, fun _ => rfl⟩,
    Equiv.emptySum _ _, fun _ t => isEmptyElim t, fun _ => rfl, fun _ => rfl⟩⟩
  rintro ⟨⟨⟩ | ⟨⟩⟩
  · rfl
  · apply Quot.sound; constructor; exact y

/-- A function as a cospan with identity right leg. -/
def graph {X Y : FinCospan} (f : X.obj → Y.obj) : X ⟶ Y := diagram f id

private theorem pre_diagram {W X Y : FinCospan} {P : Type} [Finite P]
    (f : W.obj → X.obj) (i : X.obj → P) (o : Y.obj → P) :
    graph f ≫ diagram i o = diagram (i ∘ f) o := by
  apply WideSubcategory.hom_ext _
  apply arrow_eq_iff.mpr
  refine ⟨⟨⟨Quot.lift (Sum.elim i id) ?_, fun z => Quot.mk _ (.inr z), ?_, fun _ => rfl⟩,
    Equiv.emptySum _ _, fun _ t => isEmptyElim t, fun _ => rfl, fun _ => rfl⟩⟩
  · rintro _ _ ⟨x⟩; rfl
  · rintro ⟨x | z⟩
    · symm; apply Quot.sound; constructor
    · rfl

private theorem graph_comp {X Y Z : FinCospan} (f : X.obj → Y.obj) (g : Y.obj → Z.obj) :
    graph f ≫ graph g = graph (g ∘ f) :=
  pre_diagram f g id

/-- A bijection of port sets as an isomorphism of finite cospans. -/
def graphIso {X Y : FinCospan} (e : X.obj ≃ Y.obj) : X ≅ Y where
  hom := graph e
  inv := graph e.symm
  hom_inv_id := by rw [graph_comp, Equiv.symm_comp_self]; rfl
  inv_hom_id := by rw [graph_comp, Equiv.self_comp_symm]; rfl

private theorem graph_tensor {W X Y Z : FinCospan} (f : W.obj → X.obj) (g : Y.obj → Z.obj) :
    graph f ⊗ₘ graph g = graph (X := W ⊗ Y) (Y := X ⊗ Z) (Sum.map f g) := by
  apply WideSubcategory.hom_ext _
  apply arrow_eq_iff.mpr
  exact ⟨⟨Equiv.refl _, Equiv.emptySum _ _, fun _ t => isEmptyElim t, fun _ => rfl,
    by rintro (x | y) <;> rfl⟩⟩


/-- Standard numbered finite interface of cardinality `n`. -/
abbrev ports (n : ℕ) : FinCospan := ⟨⟨Fin n⟩⟩

/-- The finite-cospan PROP, with natural-number objects and addition as tensor. -/
abbrev CospanPROP := InducedCategory FinCospan ports

/-- The numbered interface with n ports. -/
abbrev arity (n : ℕ) : CospanPROP := n
/-- Forget the numbering and retain the finite interface. -/
abbrev underlying := inducedFunctor ports

/-- Numbered interfaces cover all finite sets up to a boundary bijection. -/
theorem exists_numbering (X : FinCospan) : ∃ n : ℕ, Nonempty (ports n ≅ X) := by
  let := Fintype.ofFinite X.obj.carrier
  exact ⟨_, ⟨graphIso (Fintype.equivFin X.obj.carrier).symm⟩⟩

/-- Passing to numbered feet preserves the category of all finite cospans. -/
@[no_expose] def numberingEquivalence : CospanPROP ≌ FinCospan := by
  letI : underlying.EssSurj := ⟨exists_numbering⟩
  letI : underlying.IsEquivalence := {}
  exact underlying.asEquivalence

/-- Coordinates on an arbitrary parenthesization of a finite interface. -/
private structure Chart where
  size : ℕ
  obj : FinCospan
  coord : obj.obj ≃ Fin size

private abbrev Chart.std (n : ℕ) : Chart := ⟨n, ports n, Equiv.refl _⟩

private abbrev Chart.empty : Chart :=
  ⟨0, 𝟙_ FinCospan, Equiv.equivOfIsEmpty Empty (Fin 0)⟩

private abbrev Chart.sum (P Q : Chart) : Chart :=
  ⟨P.size + Q.size, P.obj ⊗ Q.obj, (P.coord.sumCongr Q.coord).trans finSumFinEquiv⟩

set_option backward.isDefEq.respectTransparency false

private def Chart.iso (P : Chart) : P.obj ≅ ports P.size := graphIso P.coord

private def inCoords (P Q : Chart) (f : P.obj ⟶ Q.obj) : arity P.size ⟶ arity Q.size :=
  ⟨P.iso.inv ≫ f ≫ Q.iso.hom⟩

private theorem coords_comp (P Q R : Chart) (f : P.obj ⟶ Q.obj) (g : Q.obj ⟶ R.obj) :
    inCoords P R (f ≫ g) = inCoords P Q f ≫ inCoords Q R g := by
  apply InducedCategory.hom_ext
  change _ = (P.iso.inv ≫ f ≫ Q.iso.hom) ≫ Q.iso.inv ≫ g ≫ R.iso.hom
  simp [inCoords]

private theorem coords_id (P : Chart) : inCoords P P (𝟙 _) = 𝟙 _ := by
  apply InducedCategory.hom_ext
  change P.iso.inv ≫ 𝟙 _ ≫ P.iso.hom = 𝟙 _
  simp

/-- The order-preserving identification of two consecutive blocks. -/
def block (n m : ℕ) : ports n ⊗ ports m ≅ ports (n + m) :=
  graphIso finSumFinEquiv

/-- Tensor morphisms in consecutive blocks of numbered ports. -/
def blockTensor {a b c d : CospanPROP} (f : a ⟶ b) (g : c ⟶ d) :
    arity (Nat.add a c) ⟶ arity (Nat.add b d) :=
  ⟨(block a c).inv ≫ (f.hom ⊗ₘ g.hom) ≫ (block b d).hom⟩

instance : MonoidalCategoryStruct CospanPROP where
  tensorObj := Nat.add
  tensorUnit := arity 0
  tensorHom := blockTensor
  whiskerLeft X _ _ f := blockTensor (𝟙 X) f
  whiskerRight f Y := blockTensor f (𝟙 Y)
  associator X Y Z := eqToIso (congrArg arity (Nat.add_assoc X Y Z))
  leftUnitor X := eqToIso (congrArg arity (Nat.zero_add X))
  rightUnitor X := eqToIso (congrArg arity (Nat.add_zero X))

private theorem sum_iso (P Q : Chart) :
    (P.sum Q).iso = (P.iso ⊗ᵢ Q.iso) ≪≫ block P.size Q.size := by
  apply Iso.ext
  change graph _ = (graph _ ⊗ₘ graph _) ≫ graph _
  rw [graph_tensor, graph_comp]
  rfl

private theorem coords_tensor (P Q R S : Chart) (f : P.obj ⟶ Q.obj) (g : R.obj ⟶ S.obj) :
    inCoords (P.sum R) (Q.sum S) (f ⊗ₘ g) = blockTensor (inCoords P Q f) (inCoords R S g) := by
  apply InducedCategory.hom_ext
  change (P.sum R).iso.inv ≫ _ ≫ (Q.sum S).iso.hom = (block _ _).inv ≫
    ((P.iso.inv ≫ f ≫ Q.iso.hom) ⊗ₘ (R.iso.inv ≫ g ≫ S.iso.hom)) ≫ (block _ _).hom
  simp only [sum_iso, Iso.trans_inv, Iso.trans_hom, tensorIso_inv, tensorIso_hom,
    Category.assoc, tensorHom_comp_tensorHom_assoc]

private theorem cast_graph {n m : ℕ} (h : n = m) :
    (eqToHom (congrArg arity h)).hom = graph (X := ports n) (Y := ports m) (Fin.cast h) := by
  subst m; rfl

private theorem coords_cast (P Q : Chart) (h : P.size = Q.size) (f : P.obj.obj → Q.obj.obj)
    (hf : ∀ x, (Q.coord (f x)).val = (P.coord x).val) :
    inCoords P Q (graph f) = eqToHom (congrArg arity h) := by
  apply InducedCategory.hom_ext
  rw [cast_graph h]
  change graph (X := ports P.size) (Y := P.obj) P.coord.symm ≫ graph f ≫ graph (Y :=
    ports Q.size) Q.coord = _
  rw [graph_comp, graph_comp]
  apply congrArg (graph (X := ports P.size) (Y := ports Q.size))
  funext x
  apply Fin.ext
  simpa using hf (P.coord.symm x)

private theorem coords_assoc (P Q R : Chart) :
    inCoords ((P.sum Q).sum R) (P.sum (Q.sum R)) (α_ P.obj Q.obj R.obj).hom =
      (α_ (arity P.size) (arity Q.size) (arity R.size)).hom := by
  apply coords_cast ((P.sum Q).sum R) (P.sum (Q.sum R)) (Nat.add_assoc ..) (Equiv.sumAssoc _ _ _)
  rintro ((x | y) | z)
  · rfl
  · rfl
  · exact (Nat.add_assoc _ _ _).symm

private theorem coords_left (P : Chart) :
    inCoords (Chart.empty.sum P) P (λ_ P.obj).hom = (λ_ (arity P.size)).hom := by
  apply coords_cast (Chart.empty.sum P) P (Nat.zero_add _) (Equiv.emptySum Empty _)
  rintro (x | y)
  · exact x.elim
  · exact (Nat.zero_add _).symm

private theorem coords_right (P : Chart) :
    inCoords (P.sum Chart.empty) P (ρ_ P.obj).hom = (ρ_ (arity P.size)).hom := by
  apply coords_cast (P.sum Chart.empty) P (Nat.add_zero _) (Equiv.sumEmpty _ Empty)
  rintro (x | y)
  · rfl
  · exact y.elim

private theorem std_iso (n : ℕ) : (Chart.std n).iso = Iso.refl _ := by
  apply Iso.ext; rfl

/-- Monoidal comparison maps for the numbering functor. -/
def blockData : Monoidal.InducingFunctorData underlying where
  μIso := block
  εIso := graphIso (Equiv.equivOfIsEmpty Empty (Fin 0))
  whiskerLeft_eq := by intros; rfl
  whiskerRight_eq := by intros; rfl
  tensorHom_eq := by intros; rfl
  associator_eq X Y Z := by
    have h := congrArg InducedCategory.Hom.hom (coords_assoc (.std X) (.std Y) (.std Z)).symm
    simpa [inCoords, sum_iso, std_iso, tensorIso_hom, tensorIso_inv, Category.assoc] using! h
  leftUnitor_eq X := by
    have h := congrArg InducedCategory.Hom.hom (coords_left (.std X)).symm
    simpa [inCoords, sum_iso, std_iso, tensorIso_hom, tensorIso_inv, Category.assoc] using! h
  rightUnitor_eq X := by
    have h := congrArg InducedCategory.Hom.hom (coords_right (.std X)).symm
    simpa [inCoords, sum_iso, std_iso, tensorIso_hom, tensorIso_inv, Category.assoc] using! h

instance : MonoidalCategory CospanPROP := Monoidal.induced underlying blockData
private instance : underlying.Monoidal := Monoidal.fromInducedMonoidal underlying blockData


private def coordsIso (P Q : Chart) (e : P.obj ≅ Q.obj) : arity P.size ≅ arity Q.size where
  hom := inCoords P Q e.hom
  inv := inCoords Q P e.inv
  hom_inv_id := by rw [← coords_comp, e.hom_inv_id, coords_id]
  inv_hom_id := by rw [← coords_comp, e.inv_hom_id, coords_id]

private theorem coords_inverse {P Q : Chart} {i : P.obj ≅ Q.obj} {j : arity P.size ≅ arity Q.size}
    (h : inCoords P Q i.hom = j.hom) : inCoords Q P i.inv = j.inv := by
  have e : coordsIso P Q i = j := Iso.ext h
  change (coordsIso P Q i).inv = j.inv
  rw [e]

private def blockSwap (n m : CospanPROP) : n ⊗ m ≅ m ⊗ n :=
  InducedCategory.isoMk ((block n m).symm ≪≫ β_ (ports n) (ports m) ≪≫ block m n)

private theorem swap_compatible (n m : CospanPROP) : Functor.LaxMonoidal.μ underlying n m ≫
    underlying.map (blockSwap n m).hom = (β_ _ _).hom ≫ Functor.LaxMonoidal.μ underlying m n := by
  change (block n m).hom ≫ (block n m).inv ≫ (β_ _ _).hom ≫ (block m n).hom = (β_ _ _).hom ≫
    (block m n).hom
  simp

@[no_expose]
instance : BraidedCategory CospanPROP := BraidedCategory.ofFaithful underlying blockSwap
    swap_compatible

private instance : underlying.Braided where
  braided := swap_compatible

@[no_expose] instance : SymmetricCategory CospanPROP := SymmetricCategory.ofFaithful underlying

private theorem coords_braid (P Q : Chart) : inCoords (P.sum Q) (Q.sum P) (β_ P.obj Q.obj).hom =
    (β_ (arity P.size) (arity Q.size)).hom := by
  apply InducedCategory.hom_ext
  change (P.sum Q).iso.inv ≫ _ ≫ (Q.sum P).iso.hom =
    (block _ _).inv ≫ (β_ _ _).hom ≫ (block _ _).hom
  simp [sum_iso, tensorIso_inv, tensorIso_hom, Category.assoc,
    BraidedCategory.braiding_naturality_assoc]

private theorem post_diagram {X Y Z : FinCospan} {P : Type} [Finite P]
    (i : X.obj → P) (o : Y.obj → P) (e : Y.obj ≃ Z.obj) :
    diagram i o ≫ graph e = diagram i (o ∘ e.symm) := by
  apply WideSubcategory.hom_ext _
  apply arrow_eq_iff.mpr
  refine ⟨⟨⟨Quot.lift (Sum.elim id (o ∘ e.symm)) ?_, fun z => Quot.mk _ (.inl z), ?_,
    fun _ => rfl⟩, Equiv.emptySum _ _, fun _ t => isEmptyElim t, fun _ => rfl, fun _ => rfl⟩⟩
  · rintro _ _ ⟨y⟩; exact (congrArg o (e.symm_apply_apply y)).symm
  · rintro ⟨z | t⟩
    · rfl
    · obtain ⟨y, rfl⟩ := e.surjective t
      change Quot.mk _ (Sum.inl (o (e.symm (e y)))) = Quot.mk _ (Sum.inr (e y))
      rw [e.symm_apply_apply]; apply Quot.sound; constructor

private theorem coords_diagram (P Q : Chart) {T : Type} [Finite T]
    (i : P.obj.obj → T) (o : Q.obj.obj → T) :
    (inCoords P Q (diagram i o)).hom =
      diagram (X := ports P.size) (Y := ports Q.size) (i ∘ P.coord.symm) (o ∘ Q.coord.symm) := by
  change graph _ ≫ diagram i o ≫ graph _ = _
  rw [post_diagram (X := P.obj) (Y := Q.obj) (Z := ports Q.size) i o Q.coord, pre_diagram]

private abbrev foldPort (X : FinCospan) : (X ⊗ X).obj → X.obj := Sum.elim id id

private def numberedMul (n : CospanPROP) : n ⊗ n ⟶ n :=
  ⟨graph (X := ports (Nat.add n n)) (Y := ports n) (foldPort (ports n) ∘ finSumFinEquiv.symm)⟩

private def numberedComul (n : CospanPROP) : n ⟶ n ⊗ n :=
  ⟨diagram id (foldPort (ports n) ∘ finSumFinEquiv.symm)⟩

private def numberedOne (n : CospanPROP) : 𝟙_ CospanPROP ⟶ n := ⟨graph Fin.elim0⟩
private def numberedCounit (n : CospanPROP) : n ⟶ 𝟙_ CospanPROP := ⟨diagram id Fin.elim0⟩

private theorem fold_coord (P : Chart) (x : Fin (P.size + P.size)) :
    P.coord (foldPort P.obj ((P.sum P).coord.symm x)) =
      foldPort (ports P.size) (finSumFinEquiv.symm x) := by
  obtain ⟨y, rfl⟩ := (P.sum P).coord.surjective x
  rw [Equiv.symm_apply_apply]
  change _ = foldPort (ports P.size) (finSumFinEquiv.symm (finSumFinEquiv
    ((P.coord.sumCongr P.coord) y)))
  rw [Equiv.symm_apply_apply]
  cases y <;> rfl

private abbrev Represents (P Q : Chart) (f : P.obj ⟶ Q.obj) (g : arity P.size ⟶ arity Q.size) :=
  inCoords P Q f = g

private theorem repMul (P : Chart) : Represents (P.sum P) P (finiteFrobenius P.obj).mul
    (numberedMul P.size) := by
  apply InducedCategory.hom_ext
  change (inCoords (P.sum P) P (diagram (foldPort P.obj) id)).hom = diagram _ _
  rw [coords_diagram]
  exact (diagram_eq_iff ..).mpr ⟨P.coord, fold_coord P, P.coord.apply_symm_apply⟩

private theorem repComul (P : Chart) : Represents P (P.sum P) (finiteFrobenius P.obj).comul
    (numberedComul P.size) := by
  apply InducedCategory.hom_ext
  change (inCoords P (P.sum P) (diagram id (foldPort P.obj))).hom = diagram _ _
  rw [coords_diagram]
  exact (diagram_eq_iff ..).mpr ⟨P.coord, P.coord.apply_symm_apply, fold_coord P⟩

private theorem repOne (P : Chart) : Represents Chart.empty P (finiteFrobenius P.obj).one
    (numberedOne P.size) := by
  apply InducedCategory.hom_ext
  change (inCoords Chart.empty P (diagram Empty.elim id)).hom = diagram _ _
  rw [coords_diagram]
  exact (diagram_eq_iff ..).mpr ⟨P.coord, fun x => Fin.elim0 x, P.coord.apply_symm_apply⟩

private theorem repCounit (P : Chart) : Represents P Chart.empty (finiteFrobenius P.obj).counit
    (numberedCounit P.size) := by
  apply InducedCategory.hom_ext
  change (inCoords P Chart.empty (diagram id Empty.elim)).hom = diagram _ _
  rw [coords_diagram]
  exact (diagram_eq_iff ..).mpr ⟨P.coord, P.coord.apply_symm_apply, fun x => Fin.elim0 x⟩


-- A compositional proof that an equation is independent of port coordinates.
private theorem repComp {P Q R : Chart} {f : P.obj ⟶ Q.obj} {g : Q.obj ⟶ R.obj}
    {u : arity P.size ⟶ arity Q.size} {v : arity Q.size ⟶ arity R.size}
    (hf : Represents P Q f u) (hg : Represents Q R g v) : Represents P R (f ≫ g) (u ≫ v) :=
  (coords_comp P Q R f g).trans (congrArg₂ (· ≫ ·) hf hg)

private theorem repTensor {P Q R S : Chart} {f : P.obj ⟶ Q.obj} {g : R.obj ⟶ S.obj}
    {u : arity P.size ⟶ arity Q.size} {v : arity R.size ⟶ arity S.size}
    (hf : Represents P Q f u) (hg : Represents R S g v) :
    Represents (P.sum R) (Q.sum S) (f ⊗ₘ g) (u ⊗ₘ v) :=
  (coords_tensor P Q R S f g).trans (congrArg₂ blockTensor hf hg)

private theorem repL (P : Chart) {Q R : Chart} {f : Q.obj ⟶ R.obj} {g : arity Q.size ⟶ arity R.size}
    (h : Represents Q R f g) : Represents (P.sum Q) (P.sum R) (P.obj ◁ f) (arity P.size ◁ g) :=
  repTensor (coords_id P) h

private theorem repR {P Q : Chart} {f : P.obj ⟶ Q.obj} {g : arity P.size ⟶ arity Q.size}
    (h : Represents P Q f g) (R : Chart) :
    Represents (P.sum R) (Q.sum R) (f ▷ R.obj) (g ▷ arity R.size) :=
  repTensor h (coords_id R)

private theorem repShuffle (P Q R S : Chart) :
    Represents ((P.sum Q).sum (R.sum S)) ((P.sum R).sum (Q.sum S))
      (tensorμ P.obj Q.obj R.obj S.obj) (tensorμ (arity P.size) (arity Q.size) (arity R.size)
        (arity S.size)) :=
  repComp (coords_assoc P Q (R.sum S)) <|
    repComp (repL P (coords_inverse (coords_assoc Q R S))) <|
    repComp (repL P (repR (coords_braid Q R) S)) <|
    repComp (repL P (coords_assoc R Q S)) (coords_inverse (coords_assoc P R (Q.sum S)))

private theorem repUnshuffle (P Q R S : Chart) :
    Represents ((P.sum R).sum (Q.sum S)) ((P.sum Q).sum (R.sum S))
      (tensorδ P.obj Q.obj R.obj S.obj) (tensorδ (arity P.size) (arity Q.size) (arity R.size)
        (arity S.size)) :=
  repComp (coords_assoc P R (Q.sum S)) <|
    repComp (repL P (coords_inverse (coords_assoc R Q S))) <|
    repComp (repL P (repR (coords_inverse (coords_braid Q R)) S)) <|
    repComp (repL P (coords_assoc Q R S)) (coords_inverse (coords_assoc P Q (R.sum S)))

private theorem reindex_eq {P Q : Chart} {f g : P.obj ⟶ Q.obj} {u v : arity P.size ⟶ arity Q.size}
    (hf : Represents P Q f u) (hg : Represents P Q g v) (e : f = g) : u = v :=
  hf.symm.trans ((congrArg (inCoords P Q) e).trans hg)

private def portFrobenius (P : Chart) : SpecialCommFrobenius (arity P.size) where
  mul := numberedMul P.size
  one := numberedOne P.size
  comul := numberedComul P.size
  counit := numberedCounit P.size
  one_mul := reindex_eq (repComp (repR (repOne P) P) (repMul P)) (coords_left P)
    ((finiteFrobenius P.obj).one_mul)
  mul_one := reindex_eq (P := P.sum .empty) (Q := P) (repComp (repL P (repOne P)) (repMul P))
    (coords_right P)
    ((finiteFrobenius P.obj).mul_one)
  mul_assoc := reindex_eq (repComp (repR (repMul P) P) (repMul P))
    (repComp (coords_assoc P P P) (repComp (repL P (repMul P)) (repMul P)))
    ((finiteFrobenius P.obj).mul_assoc)
  mul_comm := reindex_eq (repComp (coords_braid P P) (repMul P)) (repMul P)
    (finiteFrobenius P.obj).mul_comm
  counit_comul := reindex_eq (repComp (repComul P) (repR (repCounit P) P))
    (coords_inverse (coords_left P)) (finiteFrobenius P.obj).counit_comul
  comul_counit := reindex_eq (P := P) (Q := P.sum .empty) (repComp (repComul P) (repL P
    (repCounit P)))
    (coords_inverse (P := P.sum .empty) (Q :=
      P) (coords_right P)) (finiteFrobenius P.obj).comul_counit
  comul_assoc := reindex_eq (repComp (repComul P) (repL P (repComul P)))
    (repComp (repComul P) (repComp (repR (repComul P) P) (coords_assoc P P P)))
    (finiteFrobenius P.obj).comul_assoc
  comul_comm := reindex_eq (repComp (repComul P) (coords_braid P P)) (repComul P)
    (finiteFrobenius P.obj).comul_comm
  special := reindex_eq (repComp (repComul P) (repMul P)) (coords_id P) (finiteFrobenius
    P.obj).special
  frobenius_left := reindex_eq
    (repComp (repR (repComul P) P) (repComp (coords_assoc P P P) (repL P (repMul P))))
    (repComp (repMul P) (repComul P)) (finiteFrobenius P.obj).frobenius_left
  frobenius_right := reindex_eq
    (repComp (repL P (repComul P)) (repComp (coords_inverse (coords_assoc P P P)) (repR
      (repMul P) P)))
    (repComp (repMul P) (repComul P)) (finiteFrobenius P.obj).frobenius_right

/-- The strict hypergraph category of finite cospans in block-order coordinates. -/
@[no_expose] def strictFiniteCospan : StrictHypergraph CospanPROP where
  algebra n := portFrobenius (.std n)
  mul_tensor n m := let P := Chart.std n; let Q := Chart.std m
    reindex_eq (repMul (P.sum Q)) (repComp (repShuffle P Q P Q) (repTensor (repMul P) (repMul Q)))
      (finiteCospanHypergraph.mul_tensor P.obj Q.obj)
  comul_tensor n m := let P := Chart.std n; let Q := Chart.std m
    reindex_eq (repComul (P.sum Q)) (repComp (repTensor (repComul P) (repComul Q))
      (repUnshuffle P Q P Q))
      (finiteCospanHypergraph.comul_tensor P.obj Q.obj)
  one_tensor n m := let P := Chart.std n; let Q := Chart.std m
    reindex_eq (repOne (P.sum Q)) (repComp (coords_inverse (coords_left .empty)) (repTensor
      (repOne P) (repOne Q)))
      (finiteCospanHypergraph.one_tensor P.obj Q.obj)
  counit_tensor n m := let P := Chart.std n; let Q := Chart.std m
    reindex_eq (repCounit (P.sum Q)) (repComp (repTensor (repCounit P) (repCounit Q))
      (coords_left .empty))
      (finiteCospanHypergraph.counit_tensor P.obj Q.obj)
  one_unit := reindex_eq (repOne .empty) (coords_id .empty) finiteCospanHypergraph.one_unit
  counit_unit := reindex_eq (repCounit .empty) (coords_id .empty) finiteCospanHypergraph.counit_unit
  assoc_obj X Y Z := congrArg arity (Nat.add_assoc X Y Z)
  left_obj X := congrArg arity (Nat.zero_add X)
  right_obj X := congrArg arity (Nat.add_zero X)
  assoc_hom _ _ _ := rfl
  left_hom _ := rfl
  right_hom _ := rfl

/-- In ordinal coordinates the two binary legs fold the two consecutive blocks.
The two nullary legs are the unique map from the empty ordinal, in opposite directions. -/
theorem numbered_frobenius_maps (n : CospanPROP) :
    let fold : (ports (Nat.add n n)).obj → (ports n).obj :=
      Sum.elim id id ∘ finSumFinEquiv.symm
    let A := strictFiniteCospan.algebra n
    A.mul.hom = diagram fold id ∧ A.comul.hom = diagram id fold ∧
      A.one.hom = diagram Fin.elim0 id ∧ A.counit.hom = diagram id Fin.elim0 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The numbered finite-set model realizes the full strict hypergraph structure. -/
theorem finite_cospans_form_strict_hypergraph : Nonempty (StrictHypergraph CospanPROP) :=
  ⟨strictFiniteCospan⟩

end
end FormalChem.Composition.HypergraphCategory
