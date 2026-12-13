/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
import Mathlib.CategoryTheory.Monoidal.Comon_
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import ChemPaperLib.Composition.OpenNetworks

/-!
# Symmetric monoidal category of open reaction networks

J. C. Baez and B. S. Pollard, *A compositional framework for reaction networks*,
Reviews in Mathematical Physics **29** (2017), 1750028.
https://doi.org/10.1142/S0129055X17500283
The legs of a decorated cospan may identify ports. We therefore keep the finite
network of `OpenNetworks` as decoration and attach arbitrary boundary functions.
When the legs are embeddings the construction agrees with the original gluing.

## ModelAssumptions

- **Premise structure**: `OpenNetCat` (2 local fields — `carrier`, `finite`; no parent). `Cospan`
  (2 local fields — `input`, `output`; extends `Network Empty Empty` with 7 inherited fields —
  `Place`, `Transition`, `finitePlace`, `finiteTransition`, `stoich`, `inlet`, `outlet`).
  `Relabel` (5 local fields — `p`, `t`, `st`, `inp`, `out`; no parent).
- **Physical idealizations**: Ports may coincide at the apex and relabelings identify equivalent
  networks.
- **Validity regime**: Finite boundaries and finite networks carry exact multisets with no kinetic
  parameters.
- **Failure modes**: A map that merges distinct places is not a relabeling and need not preserve
  the arrow.
- **Regime-independent results**: The fold and empty maps define multiplication and unit
  independently of reaction rates.

`OpenNetCat` requires finite port sets. The decoration in `Cospan` requires finite
place and transition sets and a natural-number multiset on each side of each
transition. Isomorphisms preserve both multisets and both port maps.
-/

namespace ChemPaperLib.Composition.SymmetricMonoidalNetworks

open CategoryTheory
open scoped MonoidalCategory
open ChemPaperLib.Composition.OpenNetworks (Network Side)
open ChemPaperLib.Composition.StoichiometricMonoid (Complex)

noncomputable section

/-- An object is a finite type of boundary ports. -/
structure OpenNetCat where
  /-- Underlying type of boundary ports. -/
  carrier : Type
  [finite : Finite carrier]

attribute [instance] OpenNetCat.finite
instance : CoeSort OpenNetCat Type := ⟨OpenNetCat.carrier⟩

/-- A finite reaction network with two labeling functions for its ports. -/
structure Cospan (X Y : Type) extends Network Empty Empty where
  /-- Assignment of input ports to places. -/
  input : X → Place
  /-- Assignment of output ports to places. -/
  output : Y → Place

attribute [local instance] Network.finitePlace Network.finiteTransition

variable {A B C D E : Type}

private abbrev core (P T : Type) [Finite P] [Finite T] (st : Side → T → Complex P) :
    Network Empty Empty where
  Place := P
  Transition := T
  stoich := st
  inlet := Function.Embedding.ofIsEmpty
  outlet := Function.Embedding.ofIsEmpty

/-- Regard a network with embedded ports as a decorated cospan. -/
def ofNetwork (N : Network A B) : Cospan A B :=
  ⟨core N.Place N.Transition N.stoich, N.inlet, N.outlet⟩

/-- Isomorphisms relabel places and transitions and commute with both port maps. -/
structure Relabel (N : Cospan A B) (M : Cospan C D) (i : A → C) (o : B → D) where
  /-- Bijection of apex places. -/
  p : N.Place ≃ M.Place
  /-- Bijection of transitions. -/
  t : N.Transition ≃ M.Transition
  st : ∀ s a, Finsupp.mapDomain p (N.stoich s a) = M.stoich s (t a)
  inp : ∀ a, p (N.input a) = M.input (i a)
  out : ∀ a, p (N.output a) = M.output (o a)

private abbrev Fixed (N M : Cospan A B) := Relabel N M id id

private def reflIso (N : Cospan A B) : Fixed N N :=
  ⟨.refl _, .refl _, fun _ _ => Finsupp.mapDomain_id, fun _ => rfl, fun _ => rfl⟩

private def symIso {N M : Cospan A B} (e : Fixed N M) : Fixed M N where
  p := e.p.symm
  t := e.t.symm
  st s a := by
    rw [← e.t.apply_symm_apply a, ← e.st, ← Finsupp.mapDomain_comp]
    simp
  inp x := e.p.symm_apply_eq.mpr (e.inp x).symm
  out x := e.p.symm_apply_eq.mpr (e.out x).symm

private def transIso {N M K : Cospan A B} (e : Fixed N M) (f : Fixed M K) : Fixed N K where
  p := e.p.trans f.p
  t := e.t.trans f.t
  st s a := by rw [Equiv.coe_trans, Finsupp.mapDomain_comp, e.st, f.st]; rfl
  inp x := (congrArg f.p (e.inp x)).trans (f.inp x)
  out x := (congrArg f.p (e.out x)).trans (f.out x)

/-- Equivalence relation given by relabeling the decorated apex. -/
def networkSetoid (A B : Type) : Setoid (Cospan A B) where
  r N M := Nonempty (Fixed N M)
  iseqv := ⟨fun N => ⟨reflIso N⟩, fun h => h.map symIso,
    fun ⟨e⟩ ⟨f⟩ => ⟨transIso e f⟩⟩

/-- Decorated cospans modulo relabeling. -/
abbrev Arrow (A B : Type) := Quotient (networkSetoid A B)

/-- Arrow represented by the given decorated cospan. -/
def arrow (N : Cospan A B) : Arrow A B := Quotient.mk _ N

private theorem sound {N M : Cospan A B} (e : Fixed N M) : arrow N = arrow M :=
  Quotient.sound ⟨e⟩

/-- The original boundary-preserving isomorphisms descend to equality of arrows. -/
theorem ofNetwork_iso {N M : Network A B}
    (e : OpenNetworks.Iso (.refl A) (.refl B) N M) :
    arrow (ofNetwork N) = arrow (ofNetwork M) :=
  sound ⟨e.place, e.transition, e.map_stoich, e.map_inlet, e.map_outlet⟩

private inductive Seam (f : B → A) (g : B → C) : A ⊕ C → A ⊕ C → Prop
  | port (b : B) : Seam f g (.inl (f b)) (.inr (g b))

private abbrev PO (f : B → A) (g : B → C) := Quot (Seam f g)
private abbrev left (f : B → A) (g : B → C) (a : A) : PO f g := Quot.mk _ (.inl a)
private abbrev right (f : B → A) (g : B → C) (c : C) : PO f g := Quot.mk _ (.inr c)
private theorem seam (f : B → A) (g : B → C) (b : B) :
    left f g (f b) = right f g (g b) := Quot.sound (.port b)

private abbrev desc {f : B → A} {g : B → C} (l : A → D) (r : C → D)
    (agree : ∀ b, l (f b) = r (g b)) : PO f g → D :=
  Quot.lift (Sum.elim l r) (by rintro _ _ ⟨b⟩; exact agree b)

private instance {f : B → A} {g : B → C} [Finite A] [Finite C] : Finite (PO f g) :=
  Finite.of_surjective (Quot.mk _) Quot.mk_surjective

private abbrev merge {N : Cospan A B} {M : Cospan C D} (l : N.Place → E) (r : M.Place → E)
    (s : Side) : N.Transition ⊕ M.Transition → Complex E :=
  Sum.elim (fun t => Finsupp.mapDomain l (N.stoich s t))
    (fun t => Finsupp.mapDomain r (M.stoich s t))

private abbrev serial (N : Cospan A B) (M : Cospan B C) : Cospan A C :=
  let l := left N.output M.input
  let r := right N.output M.input
  ⟨core _ _ (merge (N := N) (M := M) l r), l ∘ N.input, r ∘ M.output⟩

private abbrev parallel (N : Cospan A B) (M : Cospan C D) : Cospan (A ⊕ C) (B ⊕ D) :=
  ⟨core _ _ (merge (N := N) (M := M) Sum.inl Sum.inr),
    Sum.map N.input M.input, Sum.map N.output M.output⟩

private abbrev bare {P : Type} [Finite P] (i : A → P) (o : B → P) : Cospan A B :=
  ⟨core P Empty (fun _ => Empty.elim), i, o⟩

private abbrev L (N : Cospan A B) (M : Cospan B C) := left N.output M.input
private abbrev R (N : Cospan A B) (M : Cospan B C) := right N.output M.input

private def poMap {N N' : Cospan A B} {M M' : Cospan B C}
    (e : Fixed N N') (f : Fixed M M') : (serial N M).Place → (serial N' M').Place :=
  desc (L N' M' ∘ e.p) (R N' M' ∘ f.p) (fun b => by
    dsimp only [Function.comp_apply]
    rw [e.out, f.inp]
    exact seam _ _ b)

private def serialIso {N N' : Cospan A B} {M M' : Cospan B C}
    (e : Fixed N N') (f : Fixed M M') : Fixed (serial N M) (serial N' M') where
  p := ⟨poMap e f, poMap (symIso e) (symIso f), by
          rintro ⟨p | p⟩
          · exact congrArg (L N M) (e.p.symm_apply_apply p)
          · exact congrArg (R N M) (f.p.symm_apply_apply p), by
          rintro ⟨p | p⟩
          · exact congrArg (L N' M') (e.p.apply_symm_apply p)
          · exact congrArg (R N' M') (f.p.apply_symm_apply p)⟩
  t := Equiv.sumCongr e.t f.t
  st := by
    rintro s (a | a)
    · change Finsupp.mapDomain _ (Finsupp.mapDomain _ _) = Finsupp.mapDomain _ (N'.stoich s (e.t a))
      rw [← e.st]; simp only [← Finsupp.mapDomain_comp]; rfl
    · change Finsupp.mapDomain _ (Finsupp.mapDomain _ _) = Finsupp.mapDomain _ (M'.stoich s (f.t a))
      rw [← f.st]; simp only [← Finsupp.mapDomain_comp]; rfl
  inp x := congrArg (L N' M') (e.inp x)
  out x := congrArg (R N' M') (f.out x)

private def parallelIso {N N' : Cospan A B} {M M' : Cospan C D}
    (e : Fixed N N') (f : Fixed M M') : Fixed (parallel N M) (parallel N' M') where
  p := Equiv.sumCongr e.p f.p
  t := Equiv.sumCongr e.t f.t
  st := by
    rintro s (a | a)
    · change Finsupp.mapDomain _ (Finsupp.mapDomain _ _) = Finsupp.mapDomain _ (N'.stoich s (e.t a))
      rw [← e.st]; simp only [← Finsupp.mapDomain_comp]; rfl
    · change Finsupp.mapDomain _ (Finsupp.mapDomain _ _) = Finsupp.mapDomain _ (M'.stoich s (f.t a))
      rw [← f.st]; simp only [← Finsupp.mapDomain_comp]; rfl
  inp := by
    rintro (x | x)
    · exact congrArg Sum.inl (e.inp x)
    · exact congrArg Sum.inr (f.inp x)
  out := by
    rintro (x | x)
    · exact congrArg Sum.inl (e.out x)
    · exact congrArg Sum.inr (f.out x)

private def comp (f : Arrow A B) (g : Arrow B C) : Arrow A C :=
  Quotient.liftOn₂ f g (fun n m => arrow (serial n m))
    (fun _ _ _ _ ⟨e⟩ ⟨k⟩ => sound (serialIso e k))

private def ten (f : Arrow A B) (g : Arrow C D) : Arrow (A ⊕ C) (B ⊕ D) :=
  Quotient.liftOn₂ f g (fun n m => arrow (parallel n m))
    (fun _ _ _ _ ⟨e⟩ ⟨k⟩ => sound (parallelIso e k))


/-- The class of a serial composite agrees with the embedded-port construction. -/
private theorem embedded_comp (N : Network A B) (M : Network B C) :
    comp (arrow (ofNetwork N)) (arrow (ofNetwork M)) = arrow
        (ofNetwork (OpenNetworks.compose N M)) := by
  let e : (serial (ofNetwork N) (ofNetwork M)).Place ≃ (OpenNetworks.compose N M).Place := {
    toFun := desc (OpenNetworks.leftPlace N M) (OpenNetworks.rightPlace N M)
      (OpenNetworks.glue_boundary _ _)
    invFun := OpenNetworks.Glue.desc _ _ (L (ofNetwork N) (ofNetwork M))
      (R (ofNetwork N) (ofNetwork M)) (seam _ _)
    left_inv := by rintro ⟨_ | _⟩ <;> rfl
    right_inv := by rintro ⟨_ | _⟩ <;> rfl }
  apply sound
  refine ⟨e, .refl _, ?_, fun _ => rfl, fun _ => rfl⟩
  rintro s (t | t) <;>
      change Finsupp.mapDomain _ (Finsupp.mapDomain _ _) = Finsupp.mapDomain _ _ <;>
    rw [← Finsupp.mapDomain_comp] <;> rfl

private theorem serial_assoc (N : Cospan A B) (M : Cospan B C) (K : Cospan C D) :
    arrow (serial (serial N M) K) = arrow (serial N (serial M K)) := by
  let nm := serial N M
  let mk := serial M K
  let f := desc (L N mk) (R N mk ∘ L M K) (seam N.output mk.input)
  let g := desc (L nm K ∘ R N M) (R nm K) (seam nm.output K.input)
  let e : (serial nm K).Place ≃ (serial N mk).Place := {
    toFun := desc f (R N mk ∘ R M K) (fun z => congrArg (R N mk) (seam M.output K.input z))
    invFun := desc (L nm K ∘ L N M) g (fun y => congrArg (L nm K) (seam N.output M.input y))
    left_inv := by rintro ⟨p | p⟩ <;> first | rfl | rcases p with ⟨p | p⟩ <;> rfl
    right_inv := by rintro ⟨p | p⟩ <;> first | rfl | rcases p with ⟨p | p⟩ <;> rfl }
  apply sound
  refine ⟨e, Equiv.sumAssoc _ _ _, ?_, fun _ => rfl, fun _ => rfl⟩
  rintro s ((a | a) | a) <;>
    dsimp only [serial, core, merge, Sum.elim_inl, Sum.elim_inr, Equiv.sumAssoc_apply_inl_inl,
      Equiv.sumAssoc_apply_inl_inr, Equiv.sumAssoc_apply_inr] <;>
    simp only [← Finsupp.mapDomain_comp] <;> rfl

private abbrev reindex (N : Cospan A B) (i : C → A) (o : D → B) : Cospan C D :=
  ⟨N.toNetwork, N.input ∘ i, N.output ∘ o⟩

private theorem precomp [Finite A] (i : C → A) (N : Cospan A B) :
    comp (arrow (bare i id)) (arrow N) = arrow (reindex N i id) := by
  let e : (serial (bare i id) N).Place ≃ N.Place := {
    toFun := desc N.input id (fun _ => rfl)
    invFun := R (bare i id) N
    left_inv := by
      rintro ⟨a | a⟩
      · exact (seam id N.input a).symm
      · rfl
    right_inv := fun _ => rfl }
  apply sound
  refine ⟨e, Equiv.emptySum _ _, ?_, fun _ => rfl, fun _ => rfl⟩
  rintro s (a | a)
  · exact a.elim
  · change Finsupp.mapDomain e (Finsupp.mapDomain _ _) = _
    rw [← Finsupp.mapDomain_comp]; exact Finsupp.mapDomain_id

private theorem postcomp [Finite B] (N : Cospan A B) (o : D → B) :
    comp (arrow N) (arrow (bare id o)) = arrow (reindex N id o) := by
  let e : (serial N (bare id o)).Place ≃ N.Place := {
    toFun := desc id N.output (fun _ => rfl)
    invFun := L N (bare id o)
    left_inv := by
      rintro ⟨a | a⟩
      · rfl
      · exact seam N.output id a
    right_inv := fun _ => rfl }
  apply sound
  refine ⟨e, Equiv.sumEmpty _ _, ?_, fun _ => rfl, fun _ => rfl⟩
  rintro s (a | a)
  · change Finsupp.mapDomain e (Finsupp.mapDomain _ _) = _
    rw [← Finsupp.mapDomain_comp]; exact Finsupp.mapDomain_id
  · exact a.elim

instance : Category OpenNetCat where
  Hom X Y := Arrow X Y
  id X := arrow (bare (id : X → X) id)
  comp := comp
  id_comp := by rintro _ _ ⟨n⟩; exact precomp id n
  comp_id := by rintro _ _ ⟨n⟩; exact postcomp n id
  assoc := by rintro _ _ _ _ ⟨n⟩ ⟨m⟩ ⟨k⟩; exact serial_assoc n m k

private abbrev sumObj (X Y : OpenNetCat) : OpenNetCat := ⟨X ⊕ Y⟩
private abbrev unitObj : OpenNetCat := ⟨Empty⟩

/-- A function as an empty-reaction cospan, with identity output leg. -/
def forward {X Y : OpenNetCat} (f : X → Y) : X ⟶ Y := arrow (bare f id)

/-- The same empty-reaction cospan with its legs reversed. -/
def backward {X Y : OpenNetCat} (f : Y → X) : X ⟶ Y := arrow (bare id f)

private theorem forward_comp {X Y Z : OpenNetCat} (f : X → Y) (g : Y → Z) :
    forward f ≫ forward g = forward (g ∘ f) := precomp f (bare g id)

private theorem backward_comp {X Y Z : OpenNetCat} (f : Y → X) (g : Z → Y) :
    backward f ≫ backward g = backward (f ∘ g) := postcomp (bare id f) g

private theorem forward_id (X : OpenNetCat) : forward (id : X → X) = 𝟙 X := rfl

private def equivIso {X Y : OpenNetCat} (e : X ≃ Y) : X ≅ Y where
  hom := forward e
  inv := forward e.symm
  hom_inv_id := by rw [forward_comp, Equiv.symm_comp_self, forward_id]
  inv_hom_id := by rw [forward_comp, Equiv.self_comp_symm, forward_id]

private theorem equiv_backward {X Y : OpenNetCat} (e : X ≃ Y) :
    forward e = backward e.symm := by
  apply sound
  exact ⟨e.symm, .refl _, fun _ t => t.elim, e.symm_apply_apply, fun _ => rfl⟩

private theorem natural {X Y X' Y' : OpenNetCat} {N : Cospan X Y} {M : Cospan X' Y'}
    (i : X ≃ X') (o : Y ≃ Y') (h : Relabel N M i o) :
    (arrow N : X ⟶ Y) ≫ forward o = forward i ≫ (arrow M : X' ⟶ Y') := by
  rw [equiv_backward o]
  change comp (arrow N) (arrow (bare id o.symm)) = comp (arrow (bare (⇑i) id)) (arrow M)
  rw [postcomp N o.symm, precomp i M]
  apply sound
  refine ⟨h.p, h.t, h.st, h.inp, fun y => ?_⟩
  simpa using h.out (o.symm y)


private theorem interchange {X Y Z U V W : OpenNetCat}
    (a : X ⟶ Y) (b : U ⟶ V) (c : Y ⟶ Z) (d : V ⟶ W) :
    comp (ten a b) (ten c d) = ten (a ≫ c) (b ≫ d) := by
  induction a using Quotient.inductionOn with | _ n =>
  induction b using Quotient.inductionOn with | _ m =>
  induction c using Quotient.inductionOn with | _ k =>
  induction d using Quotient.inductionOn with | _ l =>
  symm
  let nm := parallel n m
  let kl := parallel k l
  let nk := desc (L nm kl ∘ Sum.inl) (R nm kl ∘ Sum.inl)
    (fun y => seam nm.output kl.input (Sum.inl y))
  let ml := desc (L nm kl ∘ Sum.inr) (R nm kl ∘ Sum.inr)
    (fun v => seam nm.output kl.input (Sum.inr v))
  let back := desc (f := nm.output) (g := kl.input) (Sum.map (L n k) (L m l))
    (Sum.map (R n k) (R m l)) (by
      rintro (y | v)
      · exact congrArg Sum.inl (seam n.output k.input y)
      · exact congrArg Sum.inr (seam m.output l.input v))
  apply sound
  refine ⟨⟨Sum.elim nk ml, back, ?_, ?_⟩, Equiv.sumSumSumComm _ _ _ _, ?_, ?_, ?_⟩
  · rintro (p | p) <;> rcases p with ⟨p | p⟩ <;> rfl
  · rintro ⟨p | p⟩ <;> cases p <;> rfl
  · rintro s ((t | t) | (t | t)) <;>
      change Finsupp.mapDomain _ (Finsupp.mapDomain _ (Finsupp.mapDomain _ _)) =
        Finsupp.mapDomain _ (Finsupp.mapDomain _ _) <;>
      simp only [← Finsupp.mapDomain_comp] <;> rfl
  · rintro (x | x) <;> rfl
  · rintro (x | x) <;> rfl

private theorem ten_bare {P Q : Type} [Finite P] [Finite Q]
    (i : A → P) (o : B → P) (j : C → Q) (u : D → Q) :
    ten (arrow (bare i o)) (arrow (bare j u)) = arrow (bare (Sum.map i j) (Sum.map o u)) := by
  apply sound
  exact ⟨.refl _, Equiv.emptySum _ _, fun _ t => isEmptyElim t, fun _ => rfl, fun _ => rfl⟩

private theorem ten_forward {X Y U V : OpenNetCat} (f : X → Y) (g : U → V) :
    ten (forward f) (forward g) = (forward (Sum.map f g) : sumObj X U ⟶ sumObj Y V) := by
  simpa only [forward, Sum.map_id_id] using ten_bare f id g id

private theorem ten_backward {X Y U V : OpenNetCat} (f : Y → X) (g : V → U) :
    ten (backward f) (backward g) = (backward (Sum.map f g) : sumObj X U ⟶ sumObj Y V) := by
  simpa only [backward, Sum.map_id_id] using ten_bare id f id g

instance monoidalStruct : MonoidalCategoryStruct OpenNetCat where
  tensorObj := sumObj
  tensorUnit := unitObj
  tensorHom := ten
  whiskerLeft X _ _ f := ten (𝟙 X) f
  whiskerRight f Y := ten f (𝟙 Y)
  associator _ _ _ := equivIso (Equiv.sumAssoc _ _ _)
  leftUnitor _ := equivIso (Equiv.emptySum _ _)
  rightUnitor _ := equivIso (Equiv.sumEmpty _ _)

private theorem tensor_id (X Y : OpenNetCat) : ten (𝟙 X) (𝟙 Y) = 𝟙 (X ⊗ Y) := by
  change ten (forward (X := X) (Y := X) id) (forward (X := Y) (Y := Y) id)
    = forward (X := sumObj X Y) (Y := sumObj X Y) id
  rw [ten_forward, Sum.map_id_id]

private theorem assoc_natural {X Y Z U V W : OpenNetCat}
    (a : X ⟶ U) (b : Y ⟶ V) (c : Z ⟶ W) :
    ((a ⊗ₘ b) ⊗ₘ c) ≫ (α_ U V W).hom = (α_ X Y Z).hom ≫ (a ⊗ₘ (b ⊗ₘ c)) := by
  induction a using Quotient.inductionOn with | _ n =>
  induction b using Quotient.inductionOn with | _ m =>
  induction c using Quotient.inductionOn with | _ k =>
  apply natural (X := (X ⊗ Y) ⊗ Z) (X' := X ⊗ (Y ⊗ Z)) (Y := (U ⊗ V) ⊗ W) (Y' := U ⊗ (V ⊗ W))
    (Equiv.sumAssoc _ _ _) (Equiv.sumAssoc _ _ _)
    (N := parallel (parallel n m) k) (M := parallel n (parallel m k))
  refine ⟨Equiv.sumAssoc _ _ _, Equiv.sumAssoc _ _ _, ?_, ?_, ?_⟩
  · intro s t
    obtain ⟨e, hp, ht⟩ := OpenNetworks.tensor_assoc n.toNetwork m.toNetwork k.toNetwork
    have eq := e.map_stoich s t
    rw [hp, ht] at eq
    exact eq
  · rintro ((x | x) | x) <;> rfl
  · rintro ((x | x) | x) <;> rfl

private theorem left_natural {X Y : OpenNetCat} (f : X ⟶ Y) :
    unitObj ◁ f ≫ (λ_ Y).hom = (λ_ X).hom ≫ f := by
  induction f using Quotient.inductionOn with | _ n =>
  apply natural (X := unitObj ⊗ X) (Y := unitObj ⊗ Y) (X' := X) (Y' := Y)
    (Equiv.emptySum _ _) (Equiv.emptySum _ _)
    (N := parallel (bare (id : Empty → Empty) id) n) (M := n)
  refine ⟨Equiv.emptySum _ _, Equiv.emptySum _ _, ?_, ?_, ?_⟩
  · rintro s (t | t)
    · exact t.elim
    · change Finsupp.mapDomain _ (Finsupp.mapDomain _ _) = _
      rw [← Finsupp.mapDomain_comp]; exact Finsupp.mapDomain_id
  · rintro (x | x)
    · exact x.elim
    · rfl
  · rintro (x | x)
    · exact x.elim
    · rfl

private theorem right_natural {X Y : OpenNetCat} (f : X ⟶ Y) :
    f ▷ unitObj ≫ (ρ_ Y).hom = (ρ_ X).hom ≫ f := by
  induction f using Quotient.inductionOn with | _ n =>
  apply natural (X := X ⊗ unitObj) (Y := Y ⊗ unitObj) (X' := X) (Y' := Y)
    (Equiv.sumEmpty _ _) (Equiv.sumEmpty _ _)
    (N := parallel n (bare (id : Empty → Empty) id)) (M := n)
  refine ⟨Equiv.sumEmpty _ _, Equiv.sumEmpty _ _, ?_, ?_, ?_⟩
  · rintro s (t | t)
    · change Finsupp.mapDomain _ (Finsupp.mapDomain _ _) = _
      rw [← Finsupp.mapDomain_comp]; exact Finsupp.mapDomain_id
    · exact t.elim
  · rintro (x | x)
    · rfl
    · exact x.elim
  · rintro (x | x)
    · rfl
    · exact x.elim

private theorem swap_natural {X Y U V : OpenNetCat} (a : X ⟶ Y) (b : U ⟶ V) :
    (a ⊗ₘ b) ≫ (equivIso (X := Y ⊗ V) (Y := V ⊗ Y) (Equiv.sumComm _ _)).hom =
      (equivIso (X := X ⊗ U) (Y := U ⊗ X) (Equiv.sumComm _ _)).hom ≫ (b ⊗ₘ a) := by
  induction a using Quotient.inductionOn with | _ n =>
  induction b using Quotient.inductionOn with | _ m =>
  apply natural (X := X ⊗ U) (Y := Y ⊗ V) (X' := U ⊗ X) (Y' := V ⊗ Y)
    (Equiv.sumComm _ _) (Equiv.sumComm _ _) (N := parallel n m) (M := parallel m n)
  refine ⟨Equiv.sumComm _ _, Equiv.sumComm _ _,
      (OpenNetworks.braiding n.toNetwork m.toNetwork).map_stoich,
    ?_, ?_⟩ <;> rintro (x | x) <;> rfl

private theorem whisker_fwd_l (X : OpenNetCat) {Y Z : OpenNetCat} (f : Y → Z) :
    X ◁ forward f = forward (X := X ⊗ Y) (Y := X ⊗ Z) (Sum.map id f) :=
  ten_forward id f

private theorem whisker_fwd_r {X Y : OpenNetCat} (f : X → Y) (Z : OpenNetCat) :
    forward f ▷ Z = forward (X := X ⊗ Z) (Y := Y ⊗ Z) (Sum.map f id) :=
  ten_forward f id

private theorem assoc_hom (X Y Z : OpenNetCat) :
    (α_ X Y Z).hom = forward (Equiv.sumAssoc X Y Z) := rfl
private theorem assoc_inv (X Y Z : OpenNetCat) :
    (α_ X Y Z).inv = forward (Equiv.sumAssoc X Y Z).symm := rfl
private theorem left_hom (X : OpenNetCat) :
    (λ_ X).hom = forward (Equiv.emptySum Empty X) := rfl
private theorem right_hom (X : OpenNetCat) :
    (ρ_ X).hom = forward (Equiv.sumEmpty X Empty) := rfl

private theorem fwd_ext {X Y : OpenNetCat} {f g : X → Y} (h : ∀ x, f x = g x) :
    forward f = forward g := congrArg forward (funext h)

instance monoidal : MonoidalCategory OpenNetCat where
  tensorHom_def := by
    intro X Y U V f g
    have h := (interchange f (𝟙 U) (𝟙 Y) g).symm
    rw [Category.comp_id, Category.id_comp] at h
    exact h
  id_tensorHom_id := tensor_id
  tensorHom_comp_tensorHom := interchange
  whiskerLeft_id := tensor_id
  id_whiskerRight := tensor_id
  associator_naturality := assoc_natural
  leftUnitor_naturality := left_natural
  rightUnitor_naturality := right_natural
  pentagon := by
    intro W X Y Z
    simp only [assoc_hom, whisker_fwd_l, whisker_fwd_r, forward_comp]
    apply fwd_ext; rintro (((x | x) | x) | x) <;> rfl
  triangle := by
    intro X Y
    simp only [assoc_hom, left_hom, right_hom, whisker_fwd_l, whisker_fwd_r, forward_comp]
    apply fwd_ext
    rintro ((x | x) | x)
    · rfl
    · exact x.elim
    · rfl

private abbrev swap (X Y : OpenNetCat) : X ⊗ Y ≅ Y ⊗ X := equivIso (Equiv.sumComm _ _)

instance symmetric : SymmetricCategory OpenNetCat where
  braiding := swap
  braiding_naturality_right X _ _ f := swap_natural (𝟙 X) f
  braiding_naturality_left f Z := swap_natural f (𝟙 Z)
  hexagon_forward := by
    intro X Y Z
    simp only [swap, equivIso, assoc_hom, whisker_fwd_l, whisker_fwd_r, forward_comp]
    apply fwd_ext; rintro ((x | x) | x) <;> rfl
  hexagon_reverse := by
    intro X Y Z
    simp only [swap, equivIso, assoc_inv, whisker_fwd_l, whisker_fwd_r, forward_comp]
    apply fwd_ext; rintro (x | (x | x)) <;> rfl
  symmetry := by
    intro X Y
    change forward (X := X ⊗ Y) (Y := Y ⊗ X) (Equiv.sumComm X Y) ≫
      forward (X := Y ⊗ X) (Y := X ⊗ Y) (Equiv.sumComm Y X) = forward id
    rw [forward_comp]; apply fwd_ext; rintro (x | x) <;> rfl


private abbrev fold (X : Type) : X ⊕ X → X := Sum.elim id id

/-- Fold two copies of a boundary onto one. -/
def multiplication (X : OpenNetCat) : X ⊗ X ⟶ X := forward (fold X)
/-- Arrow from the empty boundary induced by the empty map. -/
def unit (X : OpenNetCat) : 𝟙_ OpenNetCat ⟶ X := forward Empty.elim
/-- Reverse the fold cospan to duplicate a boundary. -/
def comultiplication (X : OpenNetCat) : X ⟶ X ⊗ X := backward (fold X)
/-- Reverse the unit cospan to discard a boundary. -/
def counit (X : OpenNetCat) : X ⟶ 𝟙_ OpenNetCat := backward Empty.elim

private theorem whisker_back_l (X : OpenNetCat) {Y Z : OpenNetCat} (f : Z → Y) :
    X ◁ backward f = backward (X := X ⊗ Y) (Y := X ⊗ Z) (Sum.map id f) :=
  ten_backward id f

private theorem whisker_back_r {X Y : OpenNetCat} (f : Y → X) (Z : OpenNetCat) :
    backward f ▷ Z = backward (X := X ⊗ Z) (Y := Y ⊗ Z) (Sum.map f id) :=
  ten_backward f id

private theorem braid_hom (X Y : OpenNetCat) :
    (β_ X Y).hom = forward (Equiv.sumComm X Y) := rfl

theorem multiplication_assoc (X : OpenNetCat) :
    multiplication X ▷ X ≫ multiplication X =
      (α_ X X X).hom ≫ X ◁ multiplication X ≫ multiplication X := by
  simp only [multiplication, assoc_hom, whisker_fwd_l, whisker_fwd_r, forward_comp]
  apply fwd_ext; rintro ((x | x) | x) <;> rfl

theorem multiplication_left_unit (X : OpenNetCat) :
    unit X ▷ X ≫ multiplication X = (λ_ X).hom := by
  simp only [unit, multiplication, left_hom, whisker_fwd_r, forward_comp]
  apply fwd_ext
  rintro (x | x)
  · exact x.elim
  · rfl

theorem multiplication_right_unit (X : OpenNetCat) :
    X ◁ unit X ≫ multiplication X = (ρ_ X).hom := by
  simp only [unit, multiplication, right_hom, whisker_fwd_l, forward_comp]
  apply fwd_ext
  rintro (x | x)
  · rfl
  · exact x.elim

theorem multiplication_comm (X : OpenNetCat) :
    (β_ X X).hom ≫ multiplication X = multiplication X := by
  rw [braid_hom, multiplication, forward_comp]
  apply fwd_ext; rintro (x | x) <;> rfl

instance (X : OpenNetCat) : MonObj X where
  mul := multiplication X
  one := unit X
  mul_assoc := multiplication_assoc X
  one_mul := multiplication_left_unit X
  mul_one := multiplication_right_unit X

instance (X : OpenNetCat) : IsCommMonObj X where
  mul_comm := multiplication_comm X

private theorem back_ext {X Y : OpenNetCat} {f g : Y → X} (h : ∀ x, f x = g x) :
    backward f = backward g := congrArg backward (funext h)

theorem comultiplication_assoc (X : OpenNetCat) :
    comultiplication X ≫ X ◁ comultiplication X =
      comultiplication X ≫ comultiplication X ▷ X ≫ (α_ X X X).hom := by
  rw [assoc_hom, equiv_backward]
  simp only [comultiplication, whisker_back_l, whisker_back_r, backward_comp]
  apply back_ext; rintro (x | (x | x)) <;> rfl

theorem comultiplication_left_counit (X : OpenNetCat) :
    comultiplication X ≫ counit X ▷ X = (λ_ X).inv := by
  change _ = forward (X := X) (Y := unitObj ⊗ X) (Equiv.emptySum Empty X).symm
  rw [equiv_backward, comultiplication, counit, whisker_back_r, backward_comp]
  apply back_ext
  rintro (x | x)
  · exact x.elim
  · rfl

theorem comultiplication_right_counit (X : OpenNetCat) :
    comultiplication X ≫ X ◁ counit X = (ρ_ X).inv := by
  change _ = forward (X := X) (Y := X ⊗ unitObj) (Equiv.sumEmpty X Empty).symm
  rw [equiv_backward, comultiplication, counit, whisker_back_l, backward_comp]
  apply back_ext
  rintro (x | x)
  · rfl
  · exact x.elim

theorem comultiplication_comm (X : OpenNetCat) :
    comultiplication X ≫ (β_ X X).hom = comultiplication X := by
  rw [braid_hom, equiv_backward, comultiplication, backward_comp]
  apply back_ext; rintro (x | x) <;> rfl

instance (X : OpenNetCat) : ComonObj X where
  comul := comultiplication X
  counit := counit X
  comul_assoc := comultiplication_assoc X
  counit_comul := comultiplication_left_counit X
  comul_counit := comultiplication_right_counit X

instance (X : OpenNetCat) : IsCommComonObj X where
  comul_comm := comultiplication_comm X

/-- Compute an empty-reaction pushout by specifying its quotient map and a
section inverse on both sets of generating places. -/
private theorem bare_pushout {P Q K : Type} [Finite P] [Finite Q] [Finite K]
    (f : B → P) (g : B → Q) (l : P → K) (r : Q → K)
    (agree : ∀ b, l (f b) = r (g b)) (s : K → PO f g)
    (hl : ∀ p, s (l p) = left f g p) (hr : ∀ q, s (r q) = right f g q)
    (hs : ∀ k, desc l r agree (s k) = k) :
    comp (arrow (bare id f)) (arrow (bare g id)) = arrow (bare l r) := by
  apply sound
  refine ⟨⟨desc l r agree, s, ?_, hs⟩, Equiv.emptySum _ _, fun _ t => isEmptyElim t,
    fun _ => rfl, fun _ => rfl⟩
  rintro ⟨p | q⟩
  · exact hl p
  · exact hr q

private theorem join_split (X : OpenNetCat) :
    multiplication X ≫ comultiplication X = arrow (bare (fold X) (fold X)) :=
  precomp (fold X) (bare id (fold X))

/-- Each of the two parallel copies of a port imposes the same seam equation. -/
theorem special (X : OpenNetCat) : comultiplication X ≫ multiplication X = 𝟙 X := by
  apply bare_pushout (fold X) (fold X) id id (fun _ => rfl) (left _ _)
  · intro x; rfl
  · intro x; exact seam (fold X) (fold X) (.inl x)
  · intro x; rfl

theorem frobenius_left (X : OpenNetCat) :
    comultiplication X ▷ X ≫ (α_ X X X).hom ≫ X ◁ multiplication X =
      multiplication X ≫ comultiplication X := by
  rw [join_split, ← Category.assoc, assoc_hom, equiv_backward, comultiplication, multiplication,
    whisker_back_r, whisker_fwd_l, backward_comp]
  let f : X ⊕ (X ⊕ X) → X ⊕ X := Sum.map (fold X) id ∘ (Equiv.sumAssoc X X X).symm
  let g : X ⊕ (X ⊕ X) → X ⊕ X := Sum.map id (fold X)
  apply bare_pushout f g (fold X) (fold X) (by rintro (x | (x | x)) <;> rfl)
    (fun x => left f g (.inl x))
  · rintro (x | x)
    · rfl
    · exact (seam f g (.inr (.inl x))).trans (seam f g (.inr (.inr x))).symm
  · rintro (x | x)
    · exact seam f g (.inl x)
    · exact seam f g (.inr (.inl x))
  · intro x; rfl

theorem frobenius_right (X : OpenNetCat) :
    X ◁ comultiplication X ≫ (α_ X X X).inv ≫ multiplication X ▷ X =
      multiplication X ≫ comultiplication X := by
  rw [join_split, ← Category.assoc, assoc_inv, equiv_backward, comultiplication, multiplication,
    whisker_back_l, whisker_fwd_r, backward_comp]
  let f : (X ⊕ X) ⊕ X → X ⊕ X := Sum.map id (fold X) ∘ Equiv.sumAssoc X X X
  let g : (X ⊕ X) ⊕ X → X ⊕ X := Sum.map (fold X) id
  apply bare_pushout f g (fold X) (fold X) (by rintro ((x | x) | x) <;> rfl)
    (fun x => left f g (.inr x))
  · rintro (x | x)
    · exact (seam f g (.inl (.inr x))).trans (seam f g (.inl (.inl x))).symm
    · rfl
  · rintro (x | x)
    · exact seam f g (.inl (.inr x))
    · exact seam f g (.inr x)
  · intro x; rfl


/-- Equality in the category is exactly boundary-preserving network isomorphism. -/
theorem arrow_eq_iff {N M : Cospan A B} :
    arrow N = arrow M ↔ Nonempty (Relabel N M id id) :=
  ⟨Quotient.exact, fun ⟨e⟩ => sound e⟩

/-- Include an embedded-boundary network as a morphism between finite interfaces. -/
def networkHom (X Y : OpenNetCat) (N : Network X Y) : X ⟶ Y := arrow (ofNetwork N)

/-- The inclusion of networks with embedded boundaries respects serial gluing. -/
theorem ofNetwork_comp {X Y Z : OpenNetCat} (N : Network X Y) (M : Network Y Z) :
    networkHom X Y N ≫ networkHom Y Z M =
      networkHom X Z (OpenNetworks.compose N M) := embedded_comp N M

theorem ofNetwork_identity (X : OpenNetCat) :
    arrow (ofNetwork (OpenNetworks.identity X)) = 𝟙 X := by
  apply sound
  exact ⟨.refl _, Equiv.equivOfIsEmpty PEmpty Empty, fun _ t => t.elim, fun _ => rfl, fun _ => rfl⟩

theorem ofNetwork_tensor {X Y U V : OpenNetCat} (N : Network X Y) (M : Network U V) :
    networkHom X Y N ⊗ₘ networkHom U V M =
      networkHom (X ⊗ U) (Y ⊗ V) (OpenNetworks.tensor N M) := by
  apply sound
  refine ⟨.refl _, .refl _, ?_, ?_, ?_⟩
  · rintro s (t | t) <;> exact Finsupp.mapDomain_id
  · rintro (x | x) <;> rfl
  · rintro (x | x) <;> rfl

theorem pentagon (W X Y Z : OpenNetCat) :
    (α_ W X Y).hom ▷ Z ≫ (α_ W (X ⊗ Y) Z).hom ≫ W ◁ (α_ X Y Z).hom =
      (α_ (W ⊗ X) Y Z).hom ≫ (α_ W X (Y ⊗ Z)).hom :=
  MonoidalCategory.pentagon W X Y Z

theorem triangle (X Y : OpenNetCat) :
    (α_ X (𝟙_ OpenNetCat) Y).hom ≫ X ◁ (λ_ Y).hom = (ρ_ X).hom ▷ Y :=
  MonoidalCategory.triangle X Y

theorem hexagon_forward (X Y Z : OpenNetCat) :
    (α_ X Y Z).hom ≫ (β_ X (Y ⊗ Z)).hom ≫ (α_ Y Z X).hom =
      (β_ X Y).hom ▷ Z ≫ (α_ Y X Z).hom ≫ Y ◁ (β_ X Z).hom :=
  BraidedCategory.hexagon_forward X Y Z

theorem hexagon_reverse (X Y Z : OpenNetCat) :
    (α_ X Y Z).inv ≫ (β_ (X ⊗ Y) Z).hom ≫ (α_ Z X Y).inv =
      X ◁ (β_ Y Z).hom ≫ (α_ X Z Y).inv ≫ (β_ X Z).hom ▷ Y :=
  BraidedCategory.hexagon_reverse X Y Z

theorem symmetry (X Y : OpenNetCat) : (β_ X Y).hom ≫ (β_ Y X).hom = 𝟙 (X ⊗ Y) :=
  SymmetricCategory.symmetry X Y


open MonoidalCategory (tensorμ tensorδ tensorδ_tensorμ)

private theorem tensor_forward {X Y U V : OpenNetCat} (f : X → Y) (g : U → V) :
    forward f ⊗ₘ forward g = forward (X := X ⊗ U) (Y := Y ⊗ V) (Sum.map f g) := ten_forward f g

private theorem tensor_backward {X Y U V : OpenNetCat} (f : Y → X) (g : V → U) :
    backward f ⊗ₘ backward g = backward (X := X ⊗ U) (Y := Y ⊗ V) (Sum.map f g) := ten_backward f g

private theorem shuffle (X Y U V : OpenNetCat) :
    tensorμ X Y U V = forward (Equiv.sumSumSumComm X Y U V) := by
  simp only [tensorμ, assoc_hom, assoc_inv, braid_hom, whisker_fwd_r, whisker_fwd_l, forward_comp]
  apply fwd_ext; rintro ((x | x) | (x | x)) <;> rfl

private theorem unshuffle (X Y U V : OpenNetCat) :
    tensorδ X Y U V = backward (Equiv.sumSumSumComm X Y U V) := by
  have h : tensorμ X Y U V ≫ backward (Equiv.sumSumSumComm X Y U V) = 𝟙 _ := by
    rw [shuffle, equiv_backward, backward_comp]
    change backward (X := (X ⊗ Y) ⊗ (U ⊗ V)) (Y := (X ⊗ Y) ⊗ (U ⊗ V))
      ((Equiv.sumSumSumComm X Y U V).symm ∘ Equiv.sumSumSumComm X Y U V) = 𝟙 _
    rw [Equiv.symm_comp_self]; rfl
  calc
    _ = tensorδ X Y U V ≫ 𝟙 _ := (Category.comp_id _).symm
    _ = _ := by rw [← h, ← Category.assoc, tensorδ_tensorμ, Category.id_comp]

/-- The chosen Frobenius structures respect the canonical middle-four interchange. -/
theorem multiplication_tensor (X Y : OpenNetCat) :
    multiplication (X ⊗ Y) = tensorμ X Y X Y ≫ (multiplication X ⊗ₘ multiplication Y) := by
  rw [shuffle, multiplication, multiplication, multiplication, tensor_forward, forward_comp]
  apply fwd_ext; rintro ((x | x) | (x | x)) <;> rfl

theorem comultiplication_tensor (X Y : OpenNetCat) :
    comultiplication (X ⊗ Y) = (comultiplication X ⊗ₘ comultiplication Y) ≫ tensorδ X Y X Y := by
  rw [unshuffle, comultiplication, comultiplication,
      comultiplication, tensor_backward, backward_comp]
  apply back_ext; rintro ((x | x) | (x | x)) <;> rfl

theorem unit_tensor (X Y : OpenNetCat) :
    unit (X ⊗ Y) = (λ_ (𝟙_ OpenNetCat)).inv ≫ (unit X ⊗ₘ unit Y) := by
  have h : (λ_ (𝟙_ OpenNetCat)).inv = forward (Equiv.emptySum Empty Empty).symm := rfl
  rw [h, unit, unit, unit, tensor_forward, forward_comp]
  apply fwd_ext; intro x; exact x.elim

theorem counit_tensor (X Y : OpenNetCat) :
    counit (X ⊗ Y) = (counit X ⊗ₘ counit Y) ≫ (λ_ (𝟙_ OpenNetCat)).hom := by
  rw [left_hom, equiv_backward, counit, counit, counit, tensor_backward, backward_comp]
  apply back_ext; intro x; exact x.elim

theorem unit_empty : unit (𝟙_ OpenNetCat) = 𝟙 _ := by
  change forward (X := unitObj) (Y := unitObj) Empty.elim = forward id
  apply fwd_ext; intro x; exact x.elim

theorem counit_empty : counit (𝟙_ OpenNetCat) = 𝟙 _ := by
  change backward (X := unitObj) (Y := unitObj) Empty.elim = backward id
  apply back_ext; intro x; exact x.elim

end
end ChemPaperLib.Composition.SymmetricMonoidalNetworks
