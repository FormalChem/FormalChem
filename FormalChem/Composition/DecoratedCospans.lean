module
public import Chemlib.Composition.OpenNetworks
public import Mathlib.CategoryTheory.Monoidal.Functor
public import Mathlib.Data.Fintype.Sum
/-!
# Decorated cospans as a syntax for open systems
B. Fong, *Decorated cospans*, Theory and Applications of Categories 30 (2015), 1096–1120.
## Physical Scope
Objects and cospan apexes are finite sets. The two legs may be arbitrary functions.
The parameter `Decoration` supplies a set-valued functor on types and its lax symmetric
monoidal structure for disjoint union. Composition pushes the product decoration
along the pushout quotient. Reaction decorations retain the input and output complexes
and the multiplicity of each transition, up to renaming transition indices.
- Quantities use the units and types declared by this module.
- Positivity and regularity hypotheses mark its admissible regime.
- Equations follow the stated coordinates and constitutive conventions.
- Results cover the finite or asymptotic regime in their hypotheses.
- Behavior outside those hypotheses is not inferred by these results.
-/
@[expose] public section
namespace FormalChem.Composition.DecoratedCospans
open CategoryTheory
noncomputable section
/-- A lax symmetric monoidal set-valued functor for disjoint union.
Only finite carriers are used by the cospan category. -/
structure Decoration where
  /-- Decorations on each carrier. -/
  obj : Type → Type
  /-- Transport along a carrier map. -/
  map {A B : Type} : (A → B) → obj A → obj B
  /-- Decoration of the empty carrier. -/
  unit : obj Empty
  /-- Product on disjoint carriers. -/
  product {A B : Type} : obj A → obj B → obj (A ⊕ B)
  map_id {A} (a : obj A) : map id a = a
  map_comp {A B C} (f : A → B) (g : B → C) (a : obj A) :
    map g (map f a) = map (g ∘ f) a
  natural {A B C D} (f : A → C) (g : B → D) (a : obj A) (b : obj B) :
    map (Sum.map f g) (product a b) = product (map f a) (map g b)
  assoc {A B C} (a : obj A) (b : obj B) (c : obj C) :
    map (Equiv.sumAssoc A B C) (product (product a b) c) = product a (product b c)
  left_unit {A} (a : obj A) : map (Equiv.emptySum Empty A) (product unit a) = a
  right_unit {A} (a : obj A) : map (Equiv.sumEmpty A Empty) (product a unit) = a
  symmetry {A B} (a : obj A) (b : obj B) :
    map (Equiv.sumComm A B) (product a b) = product b a
namespace Decoration
variable (F : Decoration) {A B C : Type}
/-- Empty decoration on an arbitrary apex. -/
def empty (A : Type) : F.obj A := F.map Empty.elim F.unit
/-- Overlay decorations already transported to a common set of places. -/
def overlay (a b : F.obj A) := F.map (Sum.elim id id) (F.product a b)
private theorem collect {D : Type} (f : A → C) (g : B → C) (h : C → D)
    (a : F.obj A) (b : F.obj B) :
    F.map h (F.overlay (F.map f a) (F.map g b)) =
      F.map (Sum.elim (h ∘ f) (h ∘ g)) (F.product a b) := by
  rw [overlay, ← F.natural, F.map_comp, F.map_comp]
  congr 1
  funext x
  cases x <;> rfl
private theorem split (f : A → C) (g : B → C) (a : F.obj A) (b : F.obj B) :
    F.map (Sum.elim f g) (F.product a b) = F.overlay (F.map f a) (F.map g b) := by
  simpa only [F.map_id, Function.id_comp] using (F.collect f g id a b).symm
private theorem map_overlay (f : A → B) (a b : F.obj A) :
    F.map f (F.overlay a b) = F.overlay (F.map f a) (F.map f b) := by
  simpa only [F.map_id, Function.comp_id] using
    (F.collect id id f a b).trans (F.split f f a b)
private theorem map_empty (f : A → B) : F.map f (F.empty A) = F.empty B := by
  rw [empty, F.map_comp, empty]
  congr 1
  funext x
  exact x.elim
private theorem overlay_empty (a : F.obj A) : F.overlay (F.empty A) a = a := by
  have h := F.split (Empty.elim : Empty → A) id F.unit a
  rw [F.map_id] at h
  unfold empty
  rw [← h]
  refine Eq.trans ?_ (F.left_unit a)
  exact congrArg (fun f => F.map f (F.product F.unit a)) (by
    funext x; cases x with | inl e => exact e.elim | inr _ => rfl)
private theorem overlay_comm (a b : F.obj A) : F.overlay a b = F.overlay b a := by
  unfold overlay
  rw [← F.symmetry a b, F.map_comp]
  congr 1
  funext x
  cases x <;> rfl
private theorem overlay_assoc (a b c : F.obj A) :
    F.overlay (F.overlay a b) c = F.overlay a (F.overlay b c) := by
  let fold : A ⊕ A → A := Sum.elim id id
  have l := F.split fold id (F.product a b) c
  have r := F.split id fold a (F.product b c)
  rw [F.map_id] at l r
  change F.overlay (F.map fold (F.product a b)) c = F.overlay a (F.map fold (F.product b c))
  rw [← l, ← r, ← F.assoc, F.map_comp]
  congr 1
  funext x
  rcases x with ((_ | _) | _) <;> rfl
private theorem product_overlay (a : F.obj A) (b : F.obj B) :
    F.product a b = F.overlay (F.map Sum.inl a) (F.map Sum.inr b) := by
  have h := F.split (Sum.inl : A → A ⊕ B) Sum.inr a b
  rwa [show Sum.elim (Sum.inl : A → A ⊕ B) Sum.inr = id by funext x; cases x <;> rfl,
    F.map_id] at h
end Decoration
/-- The pushout for arbitrary legs, extending the seam quotient of OpenNetworks. -/
inductive Seam {Y N M : Type} (o : Y → N) (i : Y → M) : N ⊕ M → N ⊕ M → Prop
  | port (y : Y) : Seam o i (.inl (o y)) (.inr (i y))
/-- Quotient identifying the two copies of the shared boundary. -/
abbrev Pushout {Y N M : Type} (o : Y → N) (i : Y → M) := Quot (Seam o i)

namespace Pushout
variable {Y N M : Type} {o : Y → N} {i : Y → M}
/-- Left pushout inclusion. -/
abbrev left (n : N) : Pushout o i := Quot.mk _ (.inl n)
/-- Right pushout inclusion. -/
abbrev right (m : M) : Pushout o i := Quot.mk _ (.inr m)
/-- The inclusions agree on each shared port. -/
theorem glue (y : Y) : left (o := o) (i := i) (o y) = right (i y) :=
  Quot.sound (.port y)
/-- Map induced by compatible maps from the two apexes. -/
def desc {T : Type} (f : N → T) (g : M → T) (h : ∀ y, f (o y) = g (i y)) :
    Pushout o i → T := Quot.lift (Sum.elim f g) (by rintro _ _ ⟨y⟩; exact h y)
/-- The two inclusions determine a map out of the pushout. -/
theorem hom_ext {T : Type} {f g : Pushout o i → T}
    (hl : ∀ n, f (left n) = g (left n)) (hr : ∀ m, f (right m) = g (right m)) : f = g := by
  funext x
  rcases x with ⟨n | m⟩
  · exact hl n
  · exact hr m
/-- Existence and uniqueness of the mediating function for the seam quotient. -/
theorem universal {T : Type} (f : N → T) (g : M → T) (h : ∀ y, f (o y) = g (i y)) :
    ∃! k : Pushout o i → T, (∀ n, k (left n) = f n) ∧ (∀ m, k (right m) = g m) :=
  ⟨desc f g h, ⟨fun _ => rfl, fun _ => rfl⟩, fun _ hk => hom_ext hk.1 hk.2⟩

end Pushout
/-- Decorated cospan with finite apex. -/
structure Cospan (F : Decoration) (X Y : Type) where
  /-- Internal carrier. -/
  apex : Type
  [finiteApex : Finite apex]
  /-- Input leg. -/
  inlet : X → apex
  /-- Output leg. -/
  outlet : Y → apex
  /-- Decoration on the apex. -/
  dec : F.obj apex

attribute [local instance] Cospan.finiteApex

namespace Cospan
variable {F : Decoration} {X Y Z W U V : Type}
/-- Apex equivalence preserving legs and decoration. -/
structure Iso (a b : Cospan F X Y) where
  /-- Equivalence of the two apexes. -/
  apex : a.apex ≃ b.apex
  inlet (x) : apex (a.inlet x) = b.inlet x
  outlet (y) : apex (a.outlet y) = b.outlet y
  dec : F.map apex a.dec = b.dec
/-- Identity cospan isomorphism. -/
def Iso.refl (a : Cospan F X Y) : Iso a a :=
  ⟨Equiv.refl _, fun _ => rfl, fun _ => rfl, F.map_id _⟩
/-- Inverse cospan isomorphism. -/
def Iso.symm {a b : Cospan F X Y} (e : Iso a b) : Iso b a where
  apex := e.apex.symm
  inlet x := e.apex.symm_apply_eq.mpr (e.inlet x).symm
  outlet y := e.apex.symm_apply_eq.mpr (e.outlet y).symm
  dec := by
    rw [← e.dec, F.map_comp, show (⇑e.apex.symm ∘ ⇑e.apex) = id from funext e.apex.symm_apply_apply,
      F.map_id]
/-- Composite cospan isomorphism. -/
def Iso.trans {a b c : Cospan F X Y} (e : Iso a b) (d : Iso b c) : Iso a c where
  apex := e.apex.trans d.apex
  inlet x := (congrArg d.apex (e.inlet x)).trans (d.inlet x)
  outlet y := (congrArg d.apex (e.outlet y)).trans (d.outlet y)
  dec := (F.map_comp e.apex d.apex a.dec).symm.trans ((congrArg (F.map d.apex) e.dec).trans d.dec)
instance : Setoid (Cospan F X Y) where
  r a b := Nonempty (Iso a b)
  iseqv := ⟨fun a => ⟨.refl a⟩, fun ⟨e⟩ => ⟨e.symm⟩, fun ⟨e⟩ ⟨d⟩ => ⟨e.trans d⟩⟩
/-- Gluing along the middle boundary. -/
abbrev comp (a : Cospan F X Y) (b : Cospan F Y Z) : Cospan F X Z where
  apex := Pushout a.outlet b.inlet
  finiteApex := Finite.of_surjective (Quot.mk (Seam a.outlet b.inlet)) Quot.mk_surjective
  inlet := Pushout.left ∘ a.inlet
  outlet := Pushout.right ∘ b.outlet
  dec := F.map (Quot.mk _) (F.product a.dec b.dec)
/-- Composition can also be computed by transporting both decorations to the pushout and
overlaying. -/
theorem comp_dec (a : Cospan F X Y) (b : Cospan F Y Z) :
    (comp a b).dec = F.overlay (F.map Pushout.left a.dec) (F.map Pushout.right b.dec) := by
  rw [← F.split]
  apply congrArg (fun f => F.map f (F.product a.dec b.dec))
  funext x
  cases x <;> rfl
/-- Parallel product by disjoint union. -/
abbrev tensor (a : Cospan F X Y) (b : Cospan F U V) : Cospan F (X ⊕ U) (Y ⊕ V) where
  apex := a.apex ⊕ b.apex
  inlet := Sum.map a.inlet b.inlet
  outlet := Sum.map a.outlet b.outlet
  dec := F.product a.dec b.dec
/-- Identity cospan with empty decoration. -/
abbrev identity (F : Decoration) (X : Type) [Finite X] : Cospan F X X :=
  ⟨X, id, id, F.empty X⟩

private def liftIso {a a' : Cospan F X Y} {b b' : Cospan F Y Z}
    (e : Iso a a') (d : Iso b b') : (comp a b).apex → (comp a' b').apex :=
  Pushout.desc (Pushout.left ∘ e.apex) (Pushout.right ∘ d.apex) (by
    intro y
    simp only [Function.comp_apply, e.outlet, d.inlet]
    exact Pushout.glue y)
/-- Gluing respects apex isomorphisms. -/
@[no_expose] def compIso {a a' : Cospan F X Y} {b b' : Cospan F Y Z} (e : Iso a a') (d : Iso b b') :
    Iso (comp a b) (comp a' b') := by
  let k : (comp a b).apex ≃ (comp a' b').apex := {
    toFun := liftIso e d
    invFun := liftIso e.symm d.symm
    left_inv := by
      rintro ⟨p | q⟩
      · exact congrArg Pushout.left (e.apex.symm_apply_apply p)
      · exact congrArg Pushout.right (d.apex.symm_apply_apply q)
    right_inv := by
      rintro ⟨p | q⟩
      · exact congrArg Pushout.left (e.apex.apply_symm_apply p)
      · exact congrArg Pushout.right (d.apex.apply_symm_apply q) }
  refine ⟨k, fun x => congrArg Pushout.left (e.inlet x),
    fun z => congrArg Pushout.right (d.outlet z), ?_⟩
  rw [comp_dec, comp_dec, F.map_overlay, ← e.dec, ← d.dec]
  simp only [F.map_comp]
  rfl
/-- Disjoint union respects apex isomorphisms. -/
def tensorIso {a a' : Cospan F X Y} {b b' : Cospan F U V} (e : Iso a a') (d : Iso b b') :
    Iso (tensor a b) (tensor a' b') := by
  refine ⟨e.apex.sumCongr d.apex, ?_, ?_, (F.natural _ _ _ _).trans
    (congrArg₂ (fun x y => F.product x y) e.dec d.dec)⟩
  · rintro (x | x)
    · exact congrArg Sum.inl (e.inlet x)
    · exact congrArg Sum.inr (d.inlet x)
  · rintro (y | y)
    · exact congrArg Sum.inl (e.outlet y)
    · exact congrArg Sum.inr (d.outlet y)

private def assocApex (a : Cospan F X Y) (b : Cospan F Y Z) (c : Cospan F Z W) :
    (comp (comp a b) c).apex ≃ (comp a (comp b c)).apex := by
  let ab : (comp a b).apex → (comp a (comp b c)).apex :=
    Pushout.desc Pushout.left (Pushout.right ∘ Pushout.left) (fun y => Pushout.glue y)
  let f : (comp (comp a b) c).apex → (comp a (comp b c)).apex :=
    Pushout.desc ab (Pushout.right ∘ Pushout.right) (fun z => congrArg Pushout.right
      (Pushout.glue z))
  let bc : (comp b c).apex → (comp (comp a b) c).apex :=
    Pushout.desc (Pushout.left ∘ Pushout.right) Pushout.right (fun z => Pushout.glue z)
  let g : (comp a (comp b c)).apex → (comp (comp a b) c).apex :=
    Pushout.desc (Pushout.left ∘ Pushout.left) bc (fun y => congrArg Pushout.left (Pushout.glue y))
  refine ⟨f, g, ?_, ?_⟩
  · rintro ⟨(⟨p⟩ | r)⟩
    · rcases p with ⟨p | p⟩ <;> rfl
    · rfl
  · rintro ⟨(p | ⟨q⟩)⟩
    · rfl
    · rcases q with ⟨q | q⟩ <;> rfl
/-- Reassociation of iterated pushouts. -/
@[no_expose] def assocIso (a : Cospan F X Y) (b : Cospan F Y Z) (c : Cospan F Z W) :
    Iso (comp (comp a b) c) (comp a (comp b c)) := by
  refine ⟨assocApex a b c, fun _ => rfl, fun _ => rfl, ?_⟩
  simp only [comp, F.product_overlay, F.map_overlay, F.map_comp, F.overlay_assoc]
  rfl
/-- A boundary bijection as an empty-decorated cospan. -/
abbrev wire (F : Decoration) {X Y : Type} [Finite Y] (e : X ≃ Y) : Cospan F X Y :=
  ⟨Y, e, id, F.empty Y⟩
/-- Reindexing of input ports. -/
abbrev pre (e : U ≃ X) (a : Cospan F X Y) : Cospan F U Y :=
  ⟨a.apex, a.inlet ∘ e, a.outlet, a.dec⟩
/-- Reindexing of output ports. -/
abbrev post (a : Cospan F X Y) (e : Y ≃ V) : Cospan F X V :=
  ⟨a.apex, a.inlet, a.outlet ∘ e.symm, a.dec⟩
/-- Input reindexing realized by wiring. -/
@[no_expose] def preIso [Finite X] (e : U ≃ X) (a : Cospan F X Y) :
    Iso (comp (wire F e) a) (pre e a) := by
  let k : (comp (wire F e) a).apex ≃ a.apex := {
    toFun := Pushout.desc a.inlet id (fun _ => rfl)
    invFun := Pushout.right
    left_inv := by
      rintro ⟨x | p⟩
      · exact (Pushout.glue x).symm
      · rfl
    right_inv := fun _ => rfl }
  refine ⟨k, fun _ => rfl, fun _ => rfl, ?_⟩
  rw [comp_dec, F.map_overlay, F.map_comp, F.map_comp]
  change F.overlay (F.map _ (F.empty X)) (F.map id a.dec) = a.dec
  rw [F.map_empty, F.map_id, F.overlay_empty]
/-- Output reindexing realized by wiring. -/
@[no_expose] def postIso [Finite V] (a : Cospan F X Y) (e : Y ≃ V) :
    Iso (comp a (wire F e)) (post a e) := by
  let k : (comp a (wire F e)).apex ≃ a.apex := {
    toFun := Pushout.desc id (a.outlet ∘ e.symm) (fun y => congrArg a.outlet (e.symm_apply_apply
      y).symm)
    invFun := Pushout.left
    left_inv := by
      rintro ⟨p | v⟩
      · rfl
      · exact (Pushout.glue (e.symm v)).trans (congrArg Pushout.right (e.apply_symm_apply v))
    right_inv := fun _ => rfl }
  refine ⟨k, fun _ => rfl, fun _ => rfl, ?_⟩
  rw [comp_dec, F.map_overlay, F.map_comp, F.map_comp]
  change F.overlay (F.map id a.dec) (F.map _ (F.empty V)) = a.dec
  rw [F.map_empty, F.map_id, F.overlay_comm, F.overlay_empty]

private def interchangeApex {T : Type} (a : Cospan F X Y) (b : Cospan F U V)
    (c : Cospan F Y Z) (d : Cospan F V T) :
    (comp (tensor a b) (tensor c d)).apex ≃ (tensor (comp a c) (comp b d)).apex := by
  let f : (comp (tensor a b) (tensor c d)).apex → (comp a c).apex ⊕ (comp b d).apex :=
    Pushout.desc (Sum.map Pushout.left Pushout.left) (Sum.map Pushout.right Pushout.right) (by
      rintro (y | v)
      · exact congrArg Sum.inl (Pushout.glue y)
      · exact congrArg Sum.inr (Pushout.glue v))
  let ac : (comp a c).apex → (comp (tensor a b) (tensor c d)).apex :=
    Pushout.desc (Pushout.left ∘ Sum.inl) (Pushout.right ∘ Sum.inl) (fun y => Pushout.glue (o :=
      (tensor a b).outlet) (i := (tensor c d).inlet) (.inl y))
  let bd : (comp b d).apex → (comp (tensor a b) (tensor c d)).apex :=
    Pushout.desc (Pushout.left ∘ Sum.inr) (Pushout.right ∘ Sum.inr) (fun v => Pushout.glue (o :=
      (tensor a b).outlet) (i := (tensor c d).inlet) (.inr v))
  refine ⟨f, Sum.elim ac bd, ?_, ?_⟩
  · rintro ⟨((p | q) | (r | s))⟩ <;> rfl
  · rintro (⟨p⟩ | ⟨q⟩)
    · rcases p with ⟨p | p⟩ <;> rfl
    · rcases q with ⟨q | q⟩ <;> rfl
/-- Interchange of gluing and disjoint union. -/
@[no_expose] def interchangeIso {T : Type} (a : Cospan F X Y) (b : Cospan F U V)
    (c : Cospan F Y Z) (d : Cospan F V T) :
    Iso (comp (tensor a b) (tensor c d)) (tensor (comp a c) (comp b d)) := by
  refine ⟨interchangeApex a b c d, ?_, ?_, ?_⟩
  · rintro (x | u) <;> rfl
  · rintro (z | t) <;> rfl
  · simp only [comp, tensor, F.product_overlay, F.map_overlay, F.map_comp, F.overlay_assoc]
    rw [← F.overlay_assoc _ _ (F.map _ d.dec), F.overlay_comm (F.map _ b.dec),
      F.overlay_assoc]
    rfl

end Cospan
/-- Apex-isomorphism classes with fixed feet. -/
abbrev Hom (F : Decoration) (X Y : Type) := Quotient (inferInstance : Setoid (Cospan F X Y))
/-- The decoration parameter keeps the category instances on finite types distinct. -/
structure Boundary (_F : Decoration) where
  /-- Boundary port type. -/
  carrier : Type
  [finiteCarrier : Finite carrier]

attribute [instance] Boundary.finiteCarrier
instance {F} : CoeSort (Boundary F) Type := ⟨Boundary.carrier⟩

namespace Hom
variable {F : Decoration} {X Y Z W U V : Type}
/-- Composition on isomorphism classes. -/
def comp : Hom F X Y → Hom F Y Z → Hom F X Z :=
  Quotient.map₂ Cospan.comp (fun _ _ ⟨e⟩ _ _ ⟨d⟩ => ⟨Cospan.compIso e d⟩)
/-- Parallel product on isomorphism classes. -/
def tensor : Hom F X Y → Hom F U V → Hom F (X ⊕ U) (Y ⊕ V) :=
  Quotient.map₂ Cospan.tensor (fun _ _ ⟨e⟩ _ _ ⟨d⟩ => ⟨Cospan.tensorIso e d⟩)
/-- Associativity of cospan composition. -/
theorem comp_assoc (a : Hom F X Y) (b : Hom F Y Z) (c : Hom F Z W) :
    comp (comp a b) c = comp a (comp b c) := by
  induction a using Quotient.inductionOn with | _ a =>
    induction b using Quotient.inductionOn with | _ b =>
      induction c using Quotient.inductionOn with | _ c =>
        exact Quotient.sound ⟨Cospan.assocIso a b c⟩
/-- Left identity law for gluing. -/
theorem id_comp [Finite X] (a : Hom F X Y) : comp ⟦Cospan.identity F X⟧ a = a := by
  induction a using Quotient.inductionOn with | _ a => exact Quotient.sound ⟨Cospan.preIso
    (.refl X) a⟩
/-- Right identity law for gluing. -/
theorem comp_id [Finite Y] (a : Hom F X Y) : comp a ⟦Cospan.identity F Y⟧ = a := by
  induction a using Quotient.inductionOn with | _ a => exact Quotient.sound ⟨Cospan.postIso a
    (.refl Y)⟩
/-- Interchange law on isomorphism classes. -/
theorem tensor_comp {T : Type} (a : Hom F X Y) (b : Hom F U V) (c : Hom F Y Z) (d : Hom F V T) :
    comp (tensor a b) (tensor c d) = tensor (comp a c) (comp b d) := by
  induction a using Quotient.inductionOn with | _ a =>
    induction b using Quotient.inductionOn with | _ b =>
      induction c using Quotient.inductionOn with | _ c =>
        induction d using Quotient.inductionOn with | _ d =>
          exact Quotient.sound ⟨Cospan.interchangeIso a b c d⟩

end Hom

instance (F : Decoration) : Category (Boundary F) where
  Hom X Y := Hom F X Y
  id X := ⟦Cospan.identity F X⟧
  comp := Hom.comp
  id_comp := Hom.id_comp
  comp_id := Hom.comp_id
  assoc := Hom.comp_assoc

private theorem empty_product (F : Decoration) (A B : Type) :
    F.product (F.empty A) (F.empty B) = F.empty (A ⊕ B) := by
  rw [F.product_overlay, F.map_empty, F.map_empty, F.overlay_empty]

namespace Boundary
variable {F : Decoration}
/-- Disjoint union of boundaries. -/
abbrev sum (X Y : Boundary F) : Boundary F := ⟨X ⊕ Y⟩
/-- Empty boundary. -/
abbrev empty (F : Decoration) : Boundary F := ⟨Empty⟩
/-- The structural isomorphisms of finite sums, viewed as morphisms. -/
def wire {X Y : Boundary F} (e : X ≃ Y) : X ⟶ Y := ⟦Cospan.wire F e⟧

private theorem wire_comp {X Y Z : Boundary F} (e : X ≃ Y) (d : Y ≃ Z) :
    wire e ≫ wire d = wire (e.trans d) := Quotient.sound ⟨Cospan.preIso e (Cospan.wire F d)⟩
private theorem wire_ext {X Y : Boundary F} {e d : X ≃ Y} (h : ∀ x, e x = d x) :
    wire e = wire d := congrArg wire (Equiv.ext h)

private theorem wire_id (X : Boundary F) : wire (Equiv.refl X) = 𝟙 X := rfl

private theorem tensor_wire {X Y U V : Boundary F} (e : X ≃ Y) (d : U ≃ V) :
    Hom.tensor (wire e) (wire d) = wire (X := sum X U) (Y := sum Y V) (e.sumCongr d) := by
  apply Quotient.sound
  refine ⟨⟨Equiv.refl _, fun _ => rfl, ?_, (F.map_id _).trans (empty_product F Y V)⟩⟩
  rintro (y | v) <;> rfl

/-- Boundary isomorphism represented by a bijection. -/
def wireIso {X Y : Boundary F} (e : X ≃ Y) : X ≅ Y where
  hom := wire e
  inv := wire e.symm
  hom_inv_id := by exact (wire_comp _ _).trans ((wire_ext e.symm_apply_apply).trans (wire_id X))
  inv_hom_id := by exact (wire_comp _ _).trans ((wire_ext e.apply_symm_apply).trans (wire_id Y))

/-- Tensor and coherence maps for decorated boundaries. -/
abbrev monoidalData (F : Decoration) : MonoidalCategoryStruct (Boundary F) where
  tensorObj := sum
  tensorHom := Hom.tensor
  whiskerLeft X _ _ f := Hom.tensor (𝟙 X) f
  whiskerRight f Y := Hom.tensor f (𝟙 Y)
  tensorUnit := empty F
  associator X Y Z := wireIso (Equiv.sumAssoc X Y Z)
  leftUnitor X := wireIso (Equiv.emptySum Empty X)
  rightUnitor X := wireIso (Equiv.sumEmpty X Empty)

private theorem wire_natural {X Y U V : Boundary F} (e : X ≃ U) (d : Y ≃ V)
    (a : Cospan F X Y) (b : Cospan F U V) (k : a.apex ≃ b.apex)
    (hi : ∀ x, k (a.inlet x) = b.inlet (e x)) (ho : ∀ y, k (a.outlet y) = b.outlet (d y))
    (hd : F.map k a.dec = b.dec) :
    (⟦a⟧ : X ⟶ Y) ≫ wire d = wire e ≫ (⟦b⟧ : U ⟶ V) := by
  apply Quotient.sound
  refine ⟨((Cospan.postIso a d).trans ?_).trans (Cospan.preIso e b).symm⟩
  exact ⟨k, hi, fun v => (ho (d.symm v)).trans (congrArg b.outlet (d.apply_symm_apply v)), hd⟩
private theorem tensor_assoc_natural {X Y U V A B : Boundary F}
    (f : X ⟶ Y) (g : U ⟶ V) (h : A ⟶ B) :
    Hom.comp (Hom.tensor (Hom.tensor f g) h)
        (wire (X := sum (sum Y V) B) (Y := sum Y (sum V B)) (Equiv.sumAssoc Y V B)) =
      Hom.comp (wire (X := sum (sum X U) A) (Y := sum X (sum U A)) (Equiv.sumAssoc X U A))
        (Hom.tensor f (Hom.tensor g h)) := by
  induction f using Quotient.inductionOn with | _ f =>
    induction g using Quotient.inductionOn with | _ g =>
      induction h using Quotient.inductionOn with | _ h =>
        refine wire_natural (X := sum (sum X U) A) (Y := sum (sum Y V) B)
          (U := sum X (sum U A)) (V := sum Y (sum V B)) (Equiv.sumAssoc _ _ _)
          (Equiv.sumAssoc _ _ _) ((f.tensor g).tensor h) (f.tensor (g.tensor h))
          (Equiv.sumAssoc _ _ _) ?_ ?_ (F.assoc f.dec g.dec h.dec)
        · rintro ((x | u) | a) <;> rfl
        · rintro ((y | v) | b) <;> rfl

private theorem unit_dec (F : Decoration) : F.empty Empty = F.unit := by
  unfold Decoration.empty
  rw [show (Empty.elim : Empty → Empty) = id by funext x; exact x.elim, F.map_id]

private abbrev btensor {X Y U V : Boundary F} (f : X ⟶ Y) (g : U ⟶ V) : sum X U ⟶ sum Y V :=
  Hom.tensor f g

private abbrev assocWire (X Y Z : Boundary F) : sum (sum X Y) Z ⟶ sum X (sum Y Z) :=
  wire (Equiv.sumAssoc X Y Z)

@[reducible] instance boundaryMonoidal (F : Decoration) : MonoidalCategory (Boundary F) := by
  letI := monoidalData F
  exact MonoidalCategory.ofTensorHom (C := Boundary F)
    (by
      intro X Y
      exact (tensor_wire (Equiv.refl X) (Equiv.refl Y)).trans
        ((wire_ext (by rintro (x | y) <;> rfl)).trans (wire_id (sum X Y))))
    (by exact fun _ _ _ _ => rfl)
    (by exact fun _ _ => rfl)
    (by exact fun f g h k => Hom.tensor_comp f g h k)
    (by exact fun f g h => tensor_assoc_natural f g h)
    (by
      intro X Y f
      induction f using Quotient.inductionOn with | _ a =>
        apply wire_natural _ _ _ _ (Equiv.emptySum Empty a.apex)
        · rintro (e | x)
          · exact e.elim
          · rfl
        · rintro (e | y)
          · exact e.elim
          · rfl
        · change F.map _ (F.product (F.empty Empty) a.dec) = a.dec
          rw [unit_dec]
          exact F.left_unit _)
    (by
      intro X Y f
      induction f using Quotient.inductionOn with | _ a =>
        apply wire_natural _ _ _ _ (Equiv.sumEmpty a.apex Empty)
        · rintro (x | e)
          · rfl
          · exact e.elim
        · rintro (y | e)
          · rfl
          · exact e.elim
        · change F.map _ (F.product a.dec (F.empty Empty)) = a.dec
          rw [unit_dec]
          exact F.right_unit _)
    (by
      intro W X Y Z
      change btensor (assocWire W X Y) (𝟙 Z) ≫ assocWire W (sum X Y) Z ≫
        btensor (𝟙 W) (assocWire X Y Z) = assocWire (sum W X) Y Z ≫ assocWire W X (sum Y Z)
      unfold btensor assocWire
      rw [← wire_id Z, ← wire_id W, tensor_wire, tensor_wire, wire_comp, wire_comp, wire_comp]
      apply wire_ext
      rintro (((w | x) | y) | z) <;> rfl)
    (by
      intro X Y
      change assocWire X (empty F) Y ≫ btensor (𝟙 X) (wire (X := sum (empty F) Y)
        (Equiv.emptySum Empty Y)) = btensor (wire (X := sum X (empty F)) (Equiv.sumEmpty X Empty))
          (𝟙 Y)
      unfold btensor assocWire
      rw [← wire_id X, ← wire_id Y, tensor_wire, tensor_wire, wire_comp]
      apply wire_ext
      rintro ((x | e) | y)
      · rfl
      · exact e.elim
      · rfl)

end Boundary
/-- A monoidal natural transformation of decoration functors. -/
structure Change (F G : Decoration) where
  /-- Component of the decoration change. -/
  app {A} : F.obj A → G.obj A
  natural {A B} (f : A → B) (a : F.obj A) : app (F.map f a) = G.map f (app a)
  product {A B} (a : F.obj A) (b : F.obj B) : app (F.product a b) = G.product (app a) (app b)
  unit : app F.unit = G.unit

namespace Change
variable {F G : Decoration} (α : Change F G)
/-- Change the decoration of a representative. -/
def raw {X Y} (a : Cospan F X Y) : Cospan G X Y := { a with dec := α.app a.dec }

private theorem eq_dec {X Y} (a : Cospan G X Y) (b : G.obj a.apex) (h : a.dec = b) :
    (⟦a⟧ : Hom G X Y) = ⟦{a with dec := b}⟧ := by cases h; rfl
/-- Decoration change on isomorphism classes. -/
def onHom {X Y} : Hom F X Y → Hom G X Y :=
  Quotient.map α.raw fun _ _ ⟨e⟩ =>
    ⟨⟨e.apex, e.inlet, e.outlet, (α.natural _ _).symm.trans (congrArg α.app e.dec)⟩⟩

private theorem empty (A : Type) : α.app (F.empty A) = G.empty A := by
  unfold Decoration.empty
  rw [α.natural, α.unit]
/-- Decoration change preserves parallel products. -/
theorem onHom_tensor {X Y U V} (a : Hom F X Y) (b : Hom F U V) :
    α.onHom (a.tensor b) = (α.onHom a).tensor (α.onHom b) := by
  induction a using Quotient.inductionOn with | _ a =>
    induction b using Quotient.inductionOn with | _ b =>
      exact eq_dec (α.raw (a.tensor b)) _ (α.product _ _)
/-- Change of decoration preserves the finite boundary set on the nose. -/
abbrev functor : Boundary F ⥤ Boundary G where
  obj X := ⟨X.carrier⟩
  map := α.onHom
  map_id X := by exact eq_dec (α.raw (Cospan.identity F X)) _ (α.empty X)
  map_comp {X Y Z} f g := by
    induction f using Quotient.inductionOn with | _ a =>
      induction g using Quotient.inductionOn with | _ b =>
        apply eq_dec (α.raw (a.comp b))
        exact (α.natural _ _).trans (congrArg (G.map _) (α.product _ _))
/-- Decoration change preserves identity arrows. -/
theorem onHom_id (X : Boundary F) :
    α.onHom (𝟙 X) = 𝟙 (α.functor.obj X) := α.functor.map_id X
/-- Decoration change preserves gluing. -/
theorem onHom_comp {X Y Z : Boundary F} (a : X ⟶ Y) (b : Y ⟶ Z) :
    α.onHom (a ≫ b) = Hom.comp (α.onHom a) (α.onHom b) := α.functor.map_comp a b

private theorem map_wire {X Y : Boundary F} (e : X ≃ Y) :
    α.functor.map (Boundary.wire e) = Boundary.wire (X := α.functor.obj X) (Y :=
      α.functor.obj Y) e :=
  eq_dec (α.raw (Cospan.wire F e)) _ (α.empty Y)

open MonoidalCategory
/-- Tensor and unit comparison maps are identities because the feet are fixed. -/
instance : α.functor.Monoidal := Functor.CoreMonoidal.toMonoidal {
  εIso := CategoryTheory.Iso.refl _
  μIso := fun _ _ => CategoryTheory.Iso.refl _
  μIso_hom_natural_left := by
    intro X Y f W
    simp only [CategoryTheory.Iso.refl_hom, Category.comp_id, Category.id_comp]
    have h := α.onHom_tensor f (𝟙 W)
    rw [show α.onHom (𝟙 W) = 𝟙 (α.functor.obj W) from α.functor.map_id W] at h
    exact h.symm
  μIso_hom_natural_right := by
    intro X Y W f
    simp only [CategoryTheory.Iso.refl_hom, Category.comp_id, Category.id_comp]
    have h := α.onHom_tensor (𝟙 W) f
    rw [show α.onHom (𝟙 W) = 𝟙 (α.functor.obj W) from α.functor.map_id W] at h
    exact h.symm
  associativity := by
    intro X Y Z
    simp only [CategoryTheory.Iso.refl_hom, id_whiskerRight, whiskerLeft_id,
      Category.id_comp, Category.comp_id]
    exact α.map_wire (X := (X.sum Y).sum Z) (Y := X.sum (Y.sum Z)) (Equiv.sumAssoc X Y Z)
  left_unitality := by
    intro X
    simp only [CategoryTheory.Iso.refl_hom, id_whiskerRight, Category.id_comp]
    exact (α.map_wire (X := (Boundary.empty F).sum X) (Y := X) (Equiv.emptySum Empty X)).symm
  right_unitality := by
    intro X
    simp only [CategoryTheory.Iso.refl_hom, whiskerLeft_id, Category.id_comp]
    exact (α.map_wire (X := X.sum (Boundary.empty F)) (Y := X) (Equiv.sumEmpty X Empty)).symm }
end Change
/-- Bare cospans have exactly one decoration on every apex. -/
def Bare : Decoration where
  obj _ := Unit
  map _ _ := ()
  unit := ()
  product _ _ := ()
  map_id _ := rfl
  map_comp _ _ _ := rfl
  natural _ _ _ _ := rfl
  assoc _ _ _ := rfl
  left_unit _ := rfl
  right_unit _ := rfl
  symmetry _ _ := rfl
/-- Equip a bare cospan with the empty decoration. -/
def emptyChange (F : Decoration) : Change Bare F where
  app {A} _ := F.empty A
  natural f _ := by exact (F.map_empty f).symm
  product {A B} _ _ := by exact (empty_product F A B).symm
  unit := by exact Boundary.unit_dec F
/-- The identity-on-objects strong monoidal embedding of bare cospans. -/
abbrev decorate (F : Decoration) := (emptyChange F).functor

instance (F : Decoration) : (decorate F).Faithful where
  map_injective := by
    intro X Y a b
    induction a using Quotient.inductionOn with | _ a =>
      induction b using Quotient.inductionOn with | _ b =>
        intro h
        obtain ⟨e⟩ := Quotient.exact h
        exact Quotient.sound ⟨⟨e.apex, e.inlet, e.outlet, rfl⟩⟩
/-- On representatives the embedding keeps both legs and adds the empty decoration. -/
theorem decorate_cospan (F : Decoration) {X Y : Boundary Bare} (a : Cospan Bare X Y) :
    (decorate F).map (⟦a⟧ : X ⟶ Y) =
      (⟦⟨a.apex, a.inlet, a.outlet, F.empty a.apex⟩⟧ : Hom F X Y) := rfl
/-- The comparison maps of the embedding are invertible at the unit and at every pair. -/
theorem decorate_strong (F : Decoration) (X Y : Boundary Bare) :
    IsIso (Functor.LaxMonoidal.ε (decorate F)) ∧ IsIso (Functor.LaxMonoidal.μ (decorate F) X Y) :=
  ⟨inferInstance, inferInstance⟩
/-- One directed edge or one transition, with its action under vertex relabeling. -/
structure ItemFunctor where
  /-- Items supported by a carrier. -/
  item : Type → Type
  /-- Transport of items along a map. -/
  act {A B} : (A → B) → item A → item B
  act_id {A} : act (id : A → A) = id
  act_comp {A B C} (f : A → B) (g : B → C) : act g ∘ act f = act (g ∘ f)
/-- Finite multisets count repeated edges or repeated transitions separately. -/
def ItemFunctor.multisets (S : ItemFunctor) : Decoration where
  obj A := Multiset (S.item A)
  map f := Multiset.map (S.act f)
  unit := 0
  product a b := a.map (S.act Sum.inl) + b.map (S.act Sum.inr)
  map_id a := by rw [S.act_id, Multiset.map_id]
  map_comp f g a := by rw [Multiset.map_map, S.act_comp]
  natural f g a b := by simp only [Multiset.map_add, Multiset.map_map, S.act_comp]; rfl
  assoc a b c := by simp only [Multiset.map_add, Multiset.map_map, S.act_comp, add_assoc]; rfl
  left_unit a := by
    simp only [Multiset.map_zero, zero_add, Multiset.map_map, S.act_comp]
    exact (congrArg (fun f => a.map f) S.act_id).trans (Multiset.map_id a)
  right_unit a := by
    simp only [Multiset.map_zero, add_zero, Multiset.map_map, S.act_comp]
    exact (congrArg (fun f => a.map f) S.act_id).trans (Multiset.map_id a)
  symmetry a b := by
    simp only [Multiset.map_add, Multiset.map_map, S.act_comp]
    exact add_comm _ _
/-- Directed finite multigraphs. An edge records its ordered pair of endpoints. -/
def GraphDec : Decoration := ItemFunctor.multisets {
  item := fun A => A × A
  act := fun f => Prod.map f f
  act_id := rfl
  act_comp := fun _ _ => rfl }
/-- An open multigraph with the indicated inlet, outlet and edge multiset. -/
abbrev ofGraph {X Y N : Type} [Finite N] (i : X → N) (o : Y → N) (edges : Multiset (N × N)) :
    Cospan GraphDec X Y := ⟨N, i, o, edges⟩
/-- Gluing retains each directed edge and sends both its endpoints to the glued vertex set. -/
theorem graph_comp_edges {X Y Z N M : Type} [Finite N] [Finite M]
    (i : X → N) (o : Y → N) (j : Y → M) (p : Z → M) (a : Multiset (N × N)) (b : Multiset (M × M)) :
    ((ofGraph i o a).comp (ofGraph j p b)).dec =
      a.map (Prod.map (Pushout.left (o := o) (i := j)) Pushout.left) +
      b.map (Prod.map (Pushout.right (o := o) (i := j)) Pushout.right) := by
  let q := Quot.mk (Seam o j)
  change Multiset.map (Prod.map q q) (a.map (Prod.map (Sum.inl : N → N ⊕ M) (Sum.inl : N → N ⊕ M)) +
    b.map (Prod.map (Sum.inr : M → N ⊕ M) (Sum.inr : M → N ⊕ M))) = _
  rw [Multiset.map_add, Multiset.map_map, Multiset.map_map]
  rfl

open Chemlib.Composition.StoichiometricMonoid (Complex)
/-- Each transition records the full input and output complexes. -/
abbrev Reaction (A : Type) := Chemlib.Composition.OpenNetworks.Side → Complex A
/-- Relabel the input and output complexes of a reaction. -/
def reactionMap {A B} (f : A → B) (r : Reaction A) : Reaction B :=
  fun s => Finsupp.mapDomain f (r s)
/-- Reactions as functorial decoration items. -/
def reactionItems : ItemFunctor where
  item := Reaction
  act := reactionMap
  act_id := by intro A; funext r s; exact Finsupp.mapDomain_id
  act_comp f g := by funext r s; exact (Finsupp.mapDomain_comp (v := r s)).symm
/-- A finite multiset of reactions, up to renaming the transition indices. -/
def NetDec : Decoration := reactionItems.multisets

/-- Multiset containing each item once. -/
def allItems (T : Type) [Finite T] : Multiset T :=
  @Finset.val _ (@Finset.univ _ (Fintype.ofFinite T))

private theorem allItems_sum (T U : Type) [Finite T] [Finite U] :
    allItems (T ⊕ U) = (allItems T).map Sum.inl + (allItems U).map Sum.inr := by
  let _ := Fintype.ofFinite T
  let _ := Fintype.ofFinite U
  unfold allItems
  rw [Subsingleton.elim (Fintype.ofFinite (T ⊕ U)) (inferInstance : Fintype (T ⊕ U))]
  rfl

attribute [local instance] Chemlib.Composition.OpenNetworks.Network.finiteTransition
  Chemlib.Composition.OpenNetworks.Network.finitePlace
/-- Translate the labeled transition family to a multiset, keeping multiplicities. -/
abbrev ofNetwork {X Y} (n : Chemlib.Composition.OpenNetworks.Network X Y) : Cospan NetDec X Y where
  apex := n.Place
  inlet := n.inlet
  outlet := n.outlet
  dec := (allItems n.Transition).map (fun t s => n.stoich s t)
/-- The identity network gives the identity cospan. -/
theorem ofNetwork_identity (X : Type) [Finite X] :
    (⟦ofNetwork (Chemlib.Composition.OpenNetworks.identity X)⟧ : Hom NetDec X X) =
      ⟦Cospan.identity NetDec X⟧ := by
  apply Quotient.sound
  refine ⟨⟨Equiv.refl _, fun _ => rfl, fun _ => rfl, ?_⟩⟩
  refine (NetDec.map_id _).trans ?_
  change (allItems PEmpty).map _ = Multiset.map _ 0
  have h : allItems PEmpty = 0 := Multiset.eq_zero_of_forall_notMem (fun e _ => e.elim)
  rw [h]
  rfl
/-- Network conversion preserves parallel products. -/
theorem ofNetwork_tensor {X Y U V} (n : Chemlib.Composition.OpenNetworks.Network X Y)
    (m : Chemlib.Composition.OpenNetworks.Network U V) :
    (⟦ofNetwork (Chemlib.Composition.OpenNetworks.tensor n m)⟧ : Hom NetDec (X ⊕ U) (Y ⊕ V)) =
      Hom.tensor ⟦ofNetwork n⟧ ⟦ofNetwork m⟧ := by
  apply Quotient.sound
  refine ⟨⟨Equiv.refl _, ?_, ?_, ?_⟩⟩
  · rintro (x | u) <;> rfl
  · rintro (y | v) <;> rfl
  · refine (NetDec.map_id _).trans ?_
    change (allItems (n.Transition ⊕ m.Transition)).map
      (fun t s => (Chemlib.Composition.OpenNetworks.tensor n m).stoich s t) =
      ((allItems n.Transition).map (fun t s => n.stoich s t)).map (reactionMap (Sum.inl : n.Place →
        n.Place ⊕ m.Place)) +
      ((allItems m.Transition).map (fun t s => m.stoich s t)).map (reactionMap (Sum.inr : m.Place →
        n.Place ⊕ m.Place))
    rw [allItems_sum, Multiset.map_add]
    simp only [Multiset.map_map]
    rfl

private def networkApex {X Y Z} (n : Chemlib.Composition.OpenNetworks.Network X Y)
    (m : Chemlib.Composition.OpenNetworks.Network Y Z) :
    (Chemlib.Composition.OpenNetworks.compose n m).Place ≃ ((ofNetwork n).comp
      (ofNetwork m)).apex := by
  let f : (Chemlib.Composition.OpenNetworks.compose n m).Place →
    ((ofNetwork n).comp (ofNetwork m)).apex :=
    Chemlib.Composition.OpenNetworks.Glue.desc _ _ Pushout.left Pushout.right
      (fun y => Pushout.glue y)
  let g : ((ofNetwork n).comp (ofNetwork m)).apex →
    (Chemlib.Composition.OpenNetworks.compose n m).Place :=
    Pushout.desc (Chemlib.Composition.OpenNetworks.leftPlace n m)
      (Chemlib.Composition.OpenNetworks.rightPlace n m)
      (Chemlib.Composition.OpenNetworks.glue_boundary _ _)
  exact ⟨f, g, by rintro ⟨p | q⟩ <;> rfl, by rintro ⟨p | q⟩ <;> rfl⟩
/-- Network conversion preserves serial composition. -/
theorem ofNetwork_comp {X Y Z} (n : Chemlib.Composition.OpenNetworks.Network X Y)
    (m : Chemlib.Composition.OpenNetworks.Network Y Z) :
    (⟦ofNetwork (Chemlib.Composition.OpenNetworks.compose n m)⟧ : Hom NetDec X Z) =
      Hom.comp ⟦ofNetwork n⟧ ⟦ofNetwork m⟧ := by
  apply Quotient.sound
  refine ⟨⟨networkApex n m, fun _ => rfl, fun _ => rfl, ?_⟩⟩
  let glue := Quot.mk (Seam (⇑n.outlet) (⇑m.inlet))
  change Multiset.map (reactionMap (networkApex n m))
    ((allItems (n.Transition ⊕ m.Transition)).map (fun t s =>
      (Chemlib.Composition.OpenNetworks.compose n m).stoich s t)) =
    Multiset.map (reactionMap glue)
      (((allItems n.Transition).map (fun t s => n.stoich s t)).map (reactionMap (Sum.inl : n.Place →
        n.Place ⊕ m.Place)) +
       ((allItems m.Transition).map (fun t s => m.stoich s t)).map (reactionMap (Sum.inr : m.Place →
         n.Place ⊕ m.Place)))
  rw [allItems_sum]
  simp only [Multiset.map_add, Multiset.map_map]
  congr 1 <;> apply congrArg (fun f => Multiset.map f _) <;> funext t s <;>
    change Finsupp.mapDomain _ (Finsupp.mapDomain _ _) = Finsupp.mapDomain _
      (Finsupp.mapDomain _ _) <;>
    rw [← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp] <;> rfl

end
end FormalChem.Composition.DecoratedCospans
