import Conjectures.FancherHorowitz.Defs
import Conjectures.FancherHorowitz.GeneralTheorems
import Conjectures.FancherHorowitz.RefutationAB_N5

/-!
Theorem 1.4 of the Fancher–Horowitz analysis, in the vertex labels of `G_n5`.
The vertex permutation from the analysis is (0, 2, 4, 1, 3).
-/

open scoped BigOperators

namespace FancherHorowitz

private abbrev Vertex := Fin 5
private abbrev Edge := Vertex × Vertex
private abbrev FamilyIndex := Fin 4 × Fin 5 × Fin 2 × Fin 7

/-- Parent vectors in the same order as the enumeration in `RefutationAB_N5`. -/
private def parents (r : Vertex) : List (Vertex → Vertex) := ![
  [![0, 3, 4, 0, 1]],
  [![1, 1, 4, 0, 1], ![1, 1, 4, 4, 1], ![2, 1, 4, 0, 1], ![2, 1, 4, 4, 1]],
  [![1, 2, 2, 0, 1], ![1, 2, 2, 4, 1], ![2, 2, 2, 0, 1], ![2, 2, 2, 4, 1],
   ![2, 3, 2, 0, 1]],
  [![1, 3, 4, 3, 1], ![2, 3, 4, 3, 1]],
  [![1, 2, 4, 0, 4], ![1, 2, 4, 4, 4], ![1, 3, 4, 4, 4], ![2, 2, 4, 0, 4],
   ![2, 2, 4, 4, 4], ![2, 3, 4, 0, 4], ![2, 3, 4, 4, 4]]
  ] r

private abbrev TreeIndex (r : Vertex) := Fin (parents r).length
private def parentAt (r : Vertex) (i : TreeIndex r) : Vertex → Vertex := (parents r).get i

private theorem parentAt_valid : ∀ r (i : TreeIndex r),
    let p := parentAt r i
    p r = r ∧ (∀ v, v ≠ r → G_n5 v (p v)) ∧ (∀ v, p (p (p (p (p v)))) = r) := by
  decide +kernel

private def treeAt (r : Vertex) (i : TreeIndex r) : RootedTree G_n5 r :=
  ⟨parentAt r i, (parentAt_valid r i).1, (parentAt_valid r i).2.1, (parentAt_valid r i).2.2⟩

private theorem parentAt_injective : ∀ r (i j : TreeIndex r),
    (∀ v, parentAt r i v = parentAt r j v) → i = j := by decide +kernel

private theorem treeAt_bijective (r : Vertex) : Function.Bijective (treeAt r) := by
  have hinj : Function.Injective (treeAt r) := by
    intro i j h
    exact parentAt_injective r i j (fun v => congrArg (fun t : RootedTree G_n5 r => t.parent v) h)
  have hsize : ∀ r : Vertex, (parents r).length = ![1, 4, 5, 2, 7] r := by decide +kernel
  have hcard : Fintype.card (TreeIndex r) = Fintype.card (RootedTree G_n5 r) := by
    rw [Fintype.card_fin, hsize, Fintype.card, enumeratedTrees_n5_complete,
      enumeratedTrees_n5_sizes]
  exact (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, hcard⟩

private def familyAt (i : FamilyIndex) : TreeFamily G_n5 :=
  Fin.cases (treeAt 0 ⟨0, by decide⟩) (Fin.cases (treeAt 1 i.1)
    (Fin.cases (treeAt 2 i.2.1) (Fin.cases (treeAt 3 i.2.2.1)
      (Fin.cases (treeAt 4 i.2.2.2) (fun z => Fin.elim0 z)))))

private theorem familyAt_bijective : Function.Bijective familyAt := by
  have hinj : Function.Injective familyAt := by
    intro i j h
    exact Prod.ext ((treeAt_bijective 1).1 (congrFun h 1))
      (Prod.ext ((treeAt_bijective 2).1 (congrFun h 2))
        (Prod.ext ((treeAt_bijective 3).1 (congrFun h 3))
          ((treeAt_bijective 4).1 (congrFun h 4))))
  exact (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨hinj, by
      rw [treeFamilies_G_n5_card]
      simp [Fintype.card_prod]⟩

private def uniqueIndex : Fin 12 → FamilyIndex := ![
  (0, 0, 0, 0), (0, 0, 0, 2), (0, 4, 0, 2), (0, 4, 0, 5),
  (1, 1, 0, 1), (1, 1, 0, 2), (1, 4, 0, 2), (2, 2, 1, 3),
  (2, 4, 1, 5), (3, 3, 1, 4), (3, 3, 1, 6), (3, 4, 1, 6)]

/-- Chords and the outgoing cycle edges they replace, in the analysis's order. -/
private def chord (j : Fin 3) : Edge := ![(0, 1), (1, 2), (3, 4)] j
private def cycleEdge (j : Fin 3) : Edge := ![(0, 2), (1, 3), (3, 0)] j

private abbrev Signature := ℕ × ℕ × ℕ
private def signature (i : FamilyIndex) : Signature :=
  let m := edgeMultiset (familyAt i)
  (m (chord 0), m (chord 1), m (chord 2))

/-- The two affected rows in the vertex labels of `G_n5` are 2 and 4. -/
private def shiftRows (k : Fin 8) (r : Vertex) : Bool :=
  ![r == 4, r == 2, r == 2, r == 4, r == 4, r == 2, r == 2 || r == 4, r == 2 || r == 4] k

private def shiftScalar {R : Type} [Ring R] (k : Fin 8) (a b c : R) : R :=
  ![a, -b, c, a + b, a + c, -(a + b), -b, a + b + c] k

private def differenceEntry (j : Fin 3) (e : Edge) : ℤ :=
  (if e = chord j then 1 else 0) - (if e = cycleEdge j then 1 else 0)

private def shiftEntry (k : Fin 8) (r : Vertex) (e : Edge) : ℤ :=
  if shiftRows k r then
    shiftScalar k (differenceEntry 0 e) (differenceEntry 1 e) (differenceEntry 2 e)
  else 0

private abbrev ClassIndex := Fin 50

private def classSignatures : List Signature := [
  (0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 1, 0), (0, 1, 1),
  (0, 1, 2), (0, 1, 3), (0, 2, 0), (0, 2, 1), (0, 2, 2),
  (0, 2, 3), (1, 0, 0), (1, 0, 1), (1, 0, 2), (1, 1, 0),
  (1, 1, 1), (1, 1, 2), (1, 1, 3), (1, 2, 0), (1, 2, 1),
  (1, 2, 2), (1, 2, 3), (2, 0, 0), (2, 0, 1), (2, 0, 2),
  (2, 1, 0), (2, 1, 1), (2, 1, 2), (2, 1, 3), (2, 2, 0),
  (2, 2, 1), (2, 2, 2), (2, 2, 3), (3, 0, 1), (3, 0, 2),
  (3, 1, 0), (3, 1, 1), (3, 1, 2), (3, 1, 3), (3, 2, 0),
  (3, 2, 1), (3, 2, 2), (3, 2, 3), (4, 1, 1), (4, 1, 2),
  (4, 1, 3), (4, 2, 0), (4, 2, 1), (4, 2, 2), (4, 2, 3)]

private def classSignature (c : ClassIndex) : Signature :=
  classSignatures.getD c.val (0, 0, 0)

private def classOf (i : FamilyIndex) : ClassIndex :=
  Fin.ofNat 50 (classSignatures.idxOf (signature i))

set_option maxRecDepth 4096 in
private theorem classOf_signature : ∀ i, classSignature (classOf i) = signature i := by
  decide +kernel

/-- The family indices grouped by chord multiplicities, in signature order. -/
private def classMemberLists : List (List FamilyIndex) := [
  [(2, 4, 1, 5)], -- (0, 0, 0)
  [(2, 4, 1, 6), (3, 4, 1, 5)], -- (0, 0, 1)
  [(3, 4, 1, 6)], -- (0, 0, 2)
  [(2, 2, 1, 5), (2, 4, 1, 3)], -- (0, 1, 0)
  [(2, 2, 1, 6), (2, 3, 1, 5), (2, 4, 1, 4), (3, 2, 1, 5), (3, 4, 1, 3)], -- (0, 1, 1)
  [(2, 3, 1, 6), (3, 2, 1, 6), (3, 3, 1, 5), (3, 4, 1, 4)], -- (0, 1, 2)
  [(3, 3, 1, 6)], -- (0, 1, 3)
  [(2, 2, 1, 3)], -- (0, 2, 0)
  [(2, 2, 1, 4), (2, 3, 1, 3), (3, 2, 1, 3)], -- (0, 2, 1)
  [(2, 3, 1, 4), (3, 2, 1, 4), (3, 3, 1, 3)], -- (0, 2, 2)
  [(3, 3, 1, 4)], -- (0, 2, 3)
  [(0, 4, 1, 5), (2, 4, 0, 5)], -- (1, 0, 0)
  [(0, 4, 1, 6), (1, 4, 1, 5), (2, 4, 0, 6), (2, 4, 1, 2), (3, 4, 0, 5)], -- (1, 0, 1)
  [(1, 4, 1, 6), (3, 4, 0, 6), (3, 4, 1, 2)], -- (1, 0, 2)
  [(0, 2, 1, 5), (0, 4, 1, 3), (2, 0, 1, 5), (2, 2, 0, 5), (2, 4, 0, 3),
   (2, 4, 1, 0)], -- (1, 1, 0)
  [(0, 2, 1, 6), (0, 3, 1, 5), (0, 4, 1, 4), (1, 2, 1, 5), (1, 4, 1, 3),
   (2, 0, 1, 6), (2, 1, 1, 5), (2, 2, 0, 6), (2, 2, 1, 2), (2, 3, 0, 5),
   (2, 4, 0, 4), (2, 4, 1, 1), (3, 0, 1, 5), (3, 2, 0, 5), (3, 4, 0, 3),
   (3, 4, 1, 0)], -- (1, 1, 1)
  [(0, 3, 1, 6), (1, 2, 1, 6), (1, 3, 1, 5), (1, 4, 1, 4), (2, 1, 1, 6),
   (2, 3, 0, 6), (2, 3, 1, 2), (3, 0, 1, 6), (3, 1, 1, 5), (3, 2, 0, 6),
   (3, 2, 1, 2), (3, 3, 0, 5), (3, 4, 0, 4), (3, 4, 1, 1)], -- (1, 1, 2)
  [(1, 3, 1, 6), (3, 1, 1, 6), (3, 3, 0, 6), (3, 3, 1, 2)], -- (1, 1, 3)
  [(0, 2, 1, 3), (2, 0, 1, 3), (2, 2, 0, 3), (2, 2, 1, 0)], -- (1, 2, 0)
  [(0, 2, 1, 4), (0, 3, 1, 3), (1, 2, 1, 3), (2, 0, 1, 4), (2, 1, 1, 3),
   (2, 2, 0, 4), (2, 2, 1, 1), (2, 3, 0, 3), (2, 3, 1, 0), (3, 0, 1, 3),
   (3, 2, 0, 3), (3, 2, 1, 0)], -- (1, 2, 1)
  [(0, 3, 1, 4), (1, 2, 1, 4), (1, 3, 1, 3), (2, 1, 1, 4), (2, 3, 0, 4),
   (2, 3, 1, 1), (3, 0, 1, 4), (3, 1, 1, 3), (3, 2, 0, 4), (3, 2, 1, 1),
   (3, 3, 0, 3), (3, 3, 1, 0)], -- (1, 2, 2)
  [(1, 3, 1, 4), (3, 1, 1, 4), (3, 3, 0, 4), (3, 3, 1, 1)], -- (1, 2, 3)
  [(0, 4, 0, 5)], -- (2, 0, 0)
  [(0, 4, 0, 6), (0, 4, 1, 2), (1, 4, 0, 5), (2, 4, 0, 2)], -- (2, 0, 1)
  [(1, 4, 0, 6), (1, 4, 1, 2), (3, 4, 0, 2)], -- (2, 0, 2)
  [(0, 0, 1, 5), (0, 2, 0, 5), (0, 4, 0, 3), (0, 4, 1, 0), (2, 0, 0, 5),
   (2, 4, 0, 0)], -- (2, 1, 0)
  [(0, 0, 1, 6), (0, 1, 1, 5), (0, 2, 0, 6), (0, 2, 1, 2), (0, 3, 0, 5),
   (0, 4, 0, 4), (0, 4, 1, 1), (1, 0, 1, 5), (1, 2, 0, 5), (1, 4, 0, 3),
   (1, 4, 1, 0), (2, 0, 0, 6), (2, 0, 1, 2), (2, 1, 0, 5), (2, 2, 0, 2),
   (2, 4, 0, 1), (3, 0, 0, 5), (3, 4, 0, 0)], -- (2, 1, 1)
  [(0, 1, 1, 6), (0, 3, 0, 6), (0, 3, 1, 2), (1, 0, 1, 6), (1, 1, 1, 5),
   (1, 2, 0, 6), (1, 2, 1, 2), (1, 3, 0, 5), (1, 4, 0, 4), (1, 4, 1, 1),
   (2, 1, 0, 6), (2, 1, 1, 2), (2, 3, 0, 2), (3, 0, 0, 6), (3, 0, 1, 2),
   (3, 1, 0, 5), (3, 2, 0, 2), (3, 4, 0, 1)], -- (2, 1, 2)
  [(1, 1, 1, 6), (1, 3, 0, 6), (1, 3, 1, 2), (3, 1, 0, 6), (3, 1, 1, 2),
   (3, 3, 0, 2)], -- (2, 1, 3)
  [(0, 0, 1, 3), (0, 2, 0, 3), (0, 2, 1, 0), (2, 0, 0, 3), (2, 0, 1, 0),
   (2, 2, 0, 0)], -- (2, 2, 0)
  [(0, 0, 1, 4), (0, 1, 1, 3), (0, 2, 0, 4), (0, 2, 1, 1), (0, 3, 0, 3),
   (0, 3, 1, 0), (1, 0, 1, 3), (1, 2, 0, 3), (1, 2, 1, 0), (2, 0, 0, 4),
   (2, 0, 1, 1), (2, 1, 0, 3), (2, 1, 1, 0), (2, 2, 0, 1), (2, 3, 0, 0),
   (3, 0, 0, 3), (3, 0, 1, 0), (3, 2, 0, 0)], -- (2, 2, 1)
  [(0, 1, 1, 4), (0, 3, 0, 4), (0, 3, 1, 1), (1, 0, 1, 4), (1, 1, 1, 3),
   (1, 2, 0, 4), (1, 2, 1, 1), (1, 3, 0, 3), (1, 3, 1, 0), (2, 1, 0, 4),
   (2, 1, 1, 1), (2, 3, 0, 1), (3, 0, 0, 4), (3, 0, 1, 1), (3, 1, 0, 3),
   (3, 1, 1, 0), (3, 2, 0, 1), (3, 3, 0, 0)], -- (2, 2, 2)
  [(1, 1, 1, 4), (1, 3, 0, 4), (1, 3, 1, 1), (3, 1, 0, 4), (3, 1, 1, 1),
   (3, 3, 0, 1)], -- (2, 2, 3)
  [(0, 4, 0, 2)], -- (3, 0, 1)
  [(1, 4, 0, 2)], -- (3, 0, 2)
  [(0, 0, 0, 5), (0, 4, 0, 0)], -- (3, 1, 0)
  [(0, 0, 0, 6), (0, 0, 1, 2), (0, 1, 0, 5), (0, 2, 0, 2), (0, 4, 0, 1),
   (1, 0, 0, 5), (1, 4, 0, 0), (2, 0, 0, 2)], -- (3, 1, 1)
  [(0, 1, 0, 6), (0, 1, 1, 2), (0, 3, 0, 2), (1, 0, 0, 6), (1, 0, 1, 2),
   (1, 1, 0, 5), (1, 2, 0, 2), (1, 4, 0, 1), (2, 1, 0, 2), (3, 0, 0, 2)], -- (3, 1, 2)
  [(1, 1, 0, 6), (1, 1, 1, 2), (1, 3, 0, 2), (3, 1, 0, 2)], -- (3, 1, 3)
  [(0, 0, 0, 3), (0, 0, 1, 0), (0, 2, 0, 0), (2, 0, 0, 0)], -- (3, 2, 0)
  [(0, 0, 0, 4), (0, 0, 1, 1), (0, 1, 0, 3), (0, 1, 1, 0), (0, 2, 0, 1),
   (0, 3, 0, 0), (1, 0, 0, 3), (1, 0, 1, 0), (1, 2, 0, 0), (2, 0, 0, 1),
   (2, 1, 0, 0), (3, 0, 0, 0)], -- (3, 2, 1)
  [(0, 1, 0, 4), (0, 1, 1, 1), (0, 3, 0, 1), (1, 0, 0, 4), (1, 0, 1, 1),
   (1, 1, 0, 3), (1, 1, 1, 0), (1, 2, 0, 1), (1, 3, 0, 0), (2, 1, 0, 1),
   (3, 0, 0, 1), (3, 1, 0, 0)], -- (3, 2, 2)
  [(1, 1, 0, 4), (1, 1, 1, 1), (1, 3, 0, 1), (3, 1, 0, 1)], -- (3, 2, 3)
  [(0, 0, 0, 2)], -- (4, 1, 1)
  [(0, 1, 0, 2), (1, 0, 0, 2)], -- (4, 1, 2)
  [(1, 1, 0, 2)], -- (4, 1, 3)
  [(0, 0, 0, 0)], -- (4, 2, 0)
  [(0, 0, 0, 1), (0, 1, 0, 0), (1, 0, 0, 0)], -- (4, 2, 1)
  [(0, 1, 0, 1), (1, 0, 0, 1), (1, 1, 0, 0)], -- (4, 2, 2)
  [(1, 1, 0, 1)]] -- (4, 2, 3)

private def classMemberList (c : ClassIndex) : List FamilyIndex :=
  classMemberLists.getD c.val []

private def classMembers (c : ClassIndex) : Finset FamilyIndex :=
  (classMemberList c).toFinset

set_option maxRecDepth 4096 in
private theorem classSignatures_injective : ∀ c k, classSignature c = classSignature k → c = k := by
  decide +kernel

set_option maxRecDepth 4096 in
private theorem classMembers_sound : ∀ c,
    (classMemberList c).all (fun i => signature i == classSignature c) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
private theorem classMembers_complete : ∀ i, i ∈ classMemberList (classOf i) := by
  decide +kernel

private theorem mem_classMembers (c : ClassIndex) (i : FamilyIndex) :
    i ∈ classMembers c ↔ classOf i = c := by
  rw [classMembers, List.mem_toFinset]
  constructor
  · intro hi
    apply classSignatures_injective
    rw [classOf_signature]
    exact beq_iff_eq.mp (List.all_eq_true.mp (classMembers_sound c) i hi)
  · intro hi
    rw [← hi]
    exact classMembers_complete i

private theorem uniqueClasses_checked : ∀ j,
    classMembers (classOf (uniqueIndex j)) = {uniqueIndex j} := by decide +kernel

private theorem uniqueFamily (j : Fin 12) : IsUniquelyConstructable G_n5 (familyAt (uniqueIndex j)) := by
  intro σ hσ
  obtain ⟨i, rfl⟩ := familyAt_bijective.2 σ
  have hi : classOf i = classOf (uniqueIndex j) := by
    apply classSignatures_injective
    simp only [classOf_signature, signature, hσ]
  have hm := (mem_classMembers _ _).mpr hi
  rw [uniqueClasses_checked, Finset.mem_singleton] at hm
  exact congrArg familyAt hm

private def classSize (c : ClassIndex) : ℕ := (classMembers c).card

private def classTotal (c : ClassIndex) (r : Vertex) (e : Edge) : ℕ :=
  ∑ i ∈ classMembers c, if (familyAt i r).usesEdge e then 1 else 0

private def classExcess (c : ClassIndex) : ℕ :=
  match classSignature c with
  | (2, 1, 2) => 2
  | (1, 1, 2) | (2, 1, 1) | (3, 1, 1) | (3, 1, 2) => 1
  | _ => 0

private structure Certificate where
  denominator : ℕ
  numerators : List ℕ
  deriving DecidableEq

private def Certificate.coeff (q : Certificate) (j : Fin 12) : ℕ :=
  q.numerators.getD j.val 0

/-- Exact convex coefficients on the twelve singleton families. A singleton
row is shared by all eight shifts when the class excess is zero. -/
private def certificates : List (List Certificate) := [
  [⟨1, [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0]⟩], -- (0, 0, 0)
  [⟨2, [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1]⟩], -- (0, 0, 1)
  [⟨1, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]⟩], -- (0, 0, 2)
  [⟨2, [0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0]⟩], -- (0, 1, 0)
  [⟨5, [0, 0, 0, 0, 0, 0, 0, 2, 1, 0, 1, 1]⟩], -- (0, 1, 1)
  [⟨4, [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 2, 1]⟩], -- (0, 1, 2)
  [⟨1, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0]⟩], -- (0, 1, 3)
  [⟨1, [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0]⟩], -- (0, 2, 0)
  [⟨3, [0, 0, 0, 0, 0, 0, 0, 2, 0, 1, 0, 0]⟩], -- (0, 2, 1)
  [⟨3, [0, 0, 0, 0, 0, 0, 0, 1, 0, 2, 0, 0]⟩], -- (0, 2, 2)
  [⟨1, [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0]⟩], -- (0, 2, 3)
  [⟨2, [0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0]⟩], -- (1, 0, 0)
  [⟨5, [0, 0, 1, 1, 0, 0, 0, 0, 1, 0, 0, 2]⟩], -- (1, 0, 1)
  [⟨3, [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 2]⟩], -- (1, 0, 2)
  [⟨6, [1, 0, 0, 1, 0, 0, 0, 2, 2, 0, 0, 0]⟩], -- (1, 1, 0)
  [⟨16, [0, 1, 0, 2, 0, 2, 0, 6, 1, 0, 1, 3]⟩], -- (1, 1, 1)
  [
    ⟨14, [0, 1, 0, 0, 0, 2, 1, 3, 0, 0, 5, 2]⟩,
    ⟨14, [0, 1, 0, 1, 0, 2, 0, 2, 0, 1, 4, 3]⟩,
    ⟨14, [0, 1, 0, 1, 0, 2, 0, 2, 0, 1, 5, 2]⟩,
    ⟨14, [0, 1, 0, 0, 0, 2, 1, 3, 0, 1, 4, 2]⟩,
    ⟨14, [0, 2, 0, 0, 0, 1, 1, 2, 0, 1, 5, 2]⟩,
    ⟨14, [0, 1, 0, 1, 0, 1, 1, 2, 0, 1, 5, 2]⟩,
    ⟨14, [0, 1, 0, 1, 0, 2, 0, 2, 0, 0, 5, 3]⟩,
    ⟨7, [0, 1, 0, 0, 0, 1, 0, 1, 0, 1, 2, 1]⟩
  ], -- (1, 1, 2)
  [⟨4, [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 3, 0]⟩], -- (1, 1, 3)
  [⟨4, [1, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0]⟩], -- (1, 2, 0)
  [⟨12, [0, 0, 0, 0, 3, 0, 0, 8, 0, 1, 0, 0]⟩], -- (1, 2, 1)
  [⟨12, [0, 0, 0, 0, 3, 0, 0, 4, 0, 5, 0, 0]⟩], -- (1, 2, 2)
  [⟨4, [0, 0, 0, 0, 1, 0, 0, 0, 0, 3, 0, 0]⟩], -- (1, 2, 3)
  [⟨1, [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0]⟩], -- (2, 0, 0)
  [⟨4, [0, 0, 2, 1, 0, 0, 0, 0, 0, 0, 0, 1]⟩], -- (2, 0, 1)
  [⟨3, [0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 1]⟩], -- (2, 0, 2)
  [⟨6, [2, 0, 0, 2, 0, 0, 0, 1, 1, 0, 0, 0]⟩], -- (2, 1, 0)
  [
    ⟨18, [1, 3, 0, 3, 0, 3, 1, 5, 0, 0, 0, 2]⟩,
    ⟨18, [1, 3, 0, 4, 1, 2, 0, 4, 0, 0, 0, 3]⟩,
    ⟨18, [0, 3, 0, 4, 1, 3, 0, 5, 0, 0, 0, 2]⟩,
    ⟨18, [1, 3, 0, 3, 1, 2, 1, 5, 0, 0, 0, 2]⟩,
    ⟨18, [0, 4, 0, 3, 1, 2, 1, 5, 0, 0, 0, 2]⟩,
    ⟨18, [0, 3, 0, 4, 1, 2, 1, 5, 0, 0, 0, 2]⟩,
    ⟨18, [1, 3, 0, 4, 0, 3, 0, 4, 0, 0, 0, 3]⟩,
    ⟨18, [0, 4, 0, 3, 2, 2, 0, 5, 0, 0, 0, 2]⟩
  ], -- (2, 1, 1)
  [
    ⟨18, [0, 3, 0, 0, 0, 5, 2, 3, 0, 0, 4, 1]⟩,
    ⟨18, [0, 3, 0, 2, 0, 5, 0, 1, 0, 2, 2, 3]⟩,
    ⟨18, [0, 3, 0, 2, 0, 5, 0, 1, 0, 2, 4, 1]⟩,
    ⟨18, [0, 3, 0, 0, 0, 5, 2, 3, 0, 2, 2, 1]⟩,
    ⟨18, [0, 5, 0, 0, 0, 3, 2, 1, 0, 2, 4, 1]⟩,
    ⟨18, [0, 3, 0, 2, 0, 3, 2, 1, 0, 2, 4, 1]⟩,
    ⟨18, [0, 3, 0, 2, 0, 5, 0, 1, 0, 0, 4, 3]⟩,
    ⟨18, [0, 5, 0, 0, 0, 5, 0, 1, 0, 4, 2, 1]⟩
  ], -- (2, 1, 2)
  [⟨2, [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0]⟩], -- (2, 1, 3)
  [⟨2, [1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0]⟩], -- (2, 2, 0)
  [⟨6, [1, 0, 0, 0, 2, 0, 0, 3, 0, 0, 0, 0]⟩], -- (2, 2, 1)
  [⟨6, [0, 0, 0, 0, 3, 0, 0, 2, 0, 1, 0, 0]⟩], -- (2, 2, 2)
  [⟨2, [0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0]⟩], -- (2, 2, 3)
  [⟨1, [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩], -- (3, 0, 1)
  [⟨1, [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0]⟩], -- (3, 0, 2)
  [⟨2, [1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0]⟩], -- (3, 1, 0)
  [
    ⟨8, [1, 3, 0, 1, 0, 1, 1, 1, 0, 0, 0, 0]⟩,
    ⟨8, [1, 3, 0, 2, 1, 0, 0, 0, 0, 0, 0, 1]⟩,
    ⟨8, [0, 3, 0, 2, 1, 1, 0, 1, 0, 0, 0, 0]⟩,
    ⟨8, [1, 3, 0, 1, 1, 0, 1, 1, 0, 0, 0, 0]⟩,
    ⟨8, [0, 4, 0, 1, 1, 0, 1, 1, 0, 0, 0, 0]⟩,
    ⟨8, [0, 3, 0, 2, 1, 0, 1, 1, 0, 0, 0, 0]⟩,
    ⟨8, [1, 3, 0, 2, 0, 1, 0, 0, 0, 0, 0, 1]⟩,
    ⟨8, [0, 4, 0, 1, 2, 0, 0, 1, 0, 0, 0, 0]⟩
  ], -- (3, 1, 1)
  [
    ⟨10, [0, 3, 0, 0, 0, 4, 1, 1, 0, 0, 1, 0]⟩,
    ⟨10, [0, 3, 0, 1, 0, 4, 0, 0, 0, 1, 0, 1]⟩,
    ⟨10, [0, 3, 0, 1, 0, 4, 0, 0, 0, 1, 1, 0]⟩,
    ⟨10, [0, 3, 0, 0, 0, 4, 1, 1, 0, 1, 0, 0]⟩,
    ⟨10, [0, 4, 0, 0, 0, 3, 1, 0, 0, 1, 1, 0]⟩,
    ⟨10, [0, 3, 0, 1, 0, 3, 1, 0, 0, 1, 1, 0]⟩,
    ⟨10, [0, 3, 0, 1, 0, 4, 0, 0, 0, 0, 1, 1]⟩,
    ⟨5, [0, 2, 0, 0, 0, 2, 0, 0, 0, 1, 0, 0]⟩
  ], -- (3, 1, 2)
  [⟨4, [0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 1, 0]⟩], -- (3, 1, 3)
  [⟨4, [3, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0]⟩], -- (3, 2, 0)
  [⟨12, [5, 0, 0, 0, 4, 0, 0, 3, 0, 0, 0, 0]⟩], -- (3, 2, 1)
  [⟨12, [1, 0, 0, 0, 8, 0, 0, 3, 0, 0, 0, 0]⟩], -- (3, 2, 2)
  [⟨4, [0, 0, 0, 0, 3, 0, 0, 0, 0, 1, 0, 0]⟩], -- (3, 2, 3)
  [⟨1, [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩], -- (4, 1, 1)
  [⟨2, [0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0]⟩], -- (4, 1, 2)
  [⟨1, [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0]⟩], -- (4, 1, 3)
  [⟨1, [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩], -- (4, 2, 0)
  [⟨3, [2, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0]⟩], -- (4, 2, 1)
  [⟨3, [1, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0]⟩], -- (4, 2, 2)
  [⟨1, [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0]⟩]] -- (4, 2, 3)

private def certificate (c : ClassIndex) (k : Fin 8) : Certificate :=
  let row := certificates.getD c.val []
  row.getD k.val (row.headD ⟨0, []⟩)

private theorem classSize_pos : ∀ c, 0 < classSize c := by decide +kernel

private def numeratorSum (c : ClassIndex) (k : Fin 8) (r : Vertex) (e : Edge) : ℕ :=
  ∑ j, if (familyAt (uniqueIndex j) r).usesEdge e then (certificate c k).coeff j else 0

private def checkCertificate (c : ClassIndex) (k : Fin 8) : Bool :=
  let q := certificate c k
  (0 < q.denominator) && ((∑ j, q.coeff j) == q.denominator) &&
    (List.finRange 5).all fun r =>
      (List.finRange 5).all fun u =>
        (List.finRange 5).all fun v =>
          let e := (u, v)
          if G_n5 u v then
            (classTotal c r e + (classExcess c : ℤ) * shiftEntry k r e) * q.denominator ==
              (classSize c : ℤ) * numeratorSum c k r e
          else true

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem certificates_checked : ∀ c,
    if classExcess c = 0 then checkCertificate c 0 = true
    else (List.finRange 8).all (checkCertificate c) = true := by
  decide +kernel

private theorem zeroExcess_certificate : ∀ c k, classExcess c = 0 →
    certificate c k = certificate c 0 := by decide +kernel

private theorem checkCertificate_true (c : ClassIndex) (k : Fin 8) :
    checkCertificate c k = true := by
  have h := certificates_checked c
  by_cases he : classExcess c = 0
  · rw [ite_eq_left he] at h
    simpa only [checkCertificate, zeroExcess_certificate c k he, he, Nat.cast_zero, zero_mul,
      add_zero, numeratorSum] using h
  · rw [ite_eq_right he] at h
    exact List.all_eq_true.mp h k (List.mem_finRange k)

private theorem usesEdge_false {r : Vertex} (T : RootedTree G_n5 r)
    (e : Edge) (he : ¬ G_n5 e.1 e.2) : T.usesEdge e = false := by
  have h : ¬ (e.1 ≠ r ∧ T.parent e.1 = e.2) :=
    fun ⟨hr, hp⟩ => he (hp ▸ T.valid_edge e.1 hr)
  simp [RootedTree.usesEdge, h]

private theorem shiftEntry_nonedge (k : Fin 8) (r : Vertex) (e : Edge)
    (he : ¬ G_n5 e.1 e.2) : shiftEntry k r e = 0 := by
  have hchord : ∀ j, G_n5 (chord j).1 (chord j).2 := by decide +kernel
  have hcycle : ∀ j, G_n5 (cycleEdge j).1 (cycleEdge j).2 := by decide +kernel
  have hdiff (j : Fin 3) : differenceEntry j e = 0 := by
    have hc : e ≠ chord j := fun h => he (h.symm ▸ hchord j)
    have hb : e ≠ cycleEdge j := fun h => he (h.symm ▸ hcycle j)
    simp [differenceEntry, hc, hb]
  have hzero : ∀ j : Fin 8, shiftScalar j (0 : ℤ) 0 0 = 0 := by decide +kernel
  simp [shiftEntry, hdiff, hzero]

private theorem certificate_valid (c : ClassIndex) (k : Fin 8) :
    let q := certificate c k
    0 < q.denominator ∧ (∑ j, q.coeff j) = q.denominator ∧
      ∀ (r : Vertex) (e : Edge),
        ((classTotal c r e : ℤ) + (classExcess c : ℤ) * shiftEntry k r e) * q.denominator =
          (classSize c : ℤ) * numeratorSum c k r e := by
  have h := checkCertificate_true c k
  simp only [checkCertificate, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
    List.mem_finRange, true_implies] at h
  refine ⟨h.1.1, h.1.2, fun r e => ?_⟩
  by_cases he : G_n5 e.1 e.2
  · simpa only [ite_eq_left he, beq_iff_eq] using h.2 r e.1 e.2
  · simp [classTotal, numeratorSum, usesEdge_false _ e he, shiftEntry_nonedge k r e he]

noncomputable section

private def ConvexWeights {ι : Type} [Fintype ι] (p : ι → ℝ) : Prop :=
  (∀ i, 0 ≤ p i) ∧ (∑ i, p i) = 1

private def mix {ι κ : Type} [Fintype ι] (p : ι → ℝ) (q : ι → κ → ℝ) (j : κ) : ℝ :=
  ∑ i, p i * q i j

private theorem mix_apply {ι κ : Type} [Fintype ι] [Fintype κ]
    (p : ι → ℝ) (q : ι → κ → ℝ) (f : κ → ℝ) :
    (∑ j, mix p q j * f j) = ∑ i, p i * (∑ j, q i j * f j) := by
  simp only [mix, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

private theorem mix_convex {ι κ : Type} [Fintype ι] [Fintype κ]
    {p : ι → ℝ} {q : ι → κ → ℝ} (hp : ConvexWeights p) (hq : ∀ i, ConvexWeights (q i)) :
    ConvexWeights (mix p q) := by
  refine ⟨fun j => Finset.sum_nonneg fun i _ => mul_nonneg (hp.1 i) ((hq i).1 j), ?_⟩
  simp only [mix, Finset.sum_comm (s := (Finset.univ : Finset κ)), ← Finset.mul_sum,
    fun i => (hq i).2, mul_one, hp.2]

private def shiftAction (k : Fin 8) (a b c : ℝ) (r : Vertex) : ℝ :=
  if shiftRows k r then shiftScalar k a b c else 0

/-- Two vectors on one line with scalar coefficients bracketing zero. -/
private theorem cancel_on_line (v : Fin 8 → Vertex → ℝ) (i j : Fin 8) (a b : ℝ)
    (ha : a ≤ 0) (hb : 0 ≤ b) (l : Vertex → ℝ)
    (hi : ∀ r, v i r = a * l r) (hj : ∀ r, v j r = b * l r) :
    ∃ p, ConvexWeights p ∧ ∀ r, ∑ k, p k * v k r = 0 := by
  by_cases hz : a = 0
  · refine ⟨fun k => if k = i then 1 else 0, ⟨?_, by simp⟩, fun r => ?_⟩
    · intro k
      change 0 ≤ (if k = i then (1 : ℝ) else 0)
      split <;> norm_num
    · simp [ite_mul, hi, hz]
  · have hden : 0 < b - a := sub_pos.mpr (lt_of_le_of_ne ha hz |>.trans_le hb)
    let x := b / (b - a)
    let y := -a / (b - a)
    have hx : 0 ≤ x := div_nonneg hb hden.le
    have hy : 0 ≤ y := div_nonneg (neg_nonneg.mpr ha) hden.le
    have hxy : x + y = 1 := by
      change b / (b - a) + -a / (b - a) = 1
      rw [← add_div, ← sub_eq_add_neg, div_self hden.ne']
    have hzero : x * a + y * b = 0 := by
      change b / (b - a) * a + -a / (b - a) * b = 0
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div]
      ring
    refine ⟨fun k => (if k = i then x else 0) + (if k = j then y else 0), ⟨?_, ?_⟩, ?_⟩
    · intro k
      exact add_nonneg (by split <;> positivity) (by split <;> positivity)
    · simpa only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true] using hxy
    · intro r
      simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true, hi, hj, ← mul_assoc]
      rw [← add_mul, hzero, zero_mul]

private def rowOneShifts (i : Fin 3) : Fin 8 := ![1, 2, 5] i

private def rowOneScalars (a b c : ℝ) (i : Fin 3) : ℝ := ![-b, c, -(a + b)] i

private theorem shift_rowOne (a b c : ℝ) (i : Fin 3) (r : Vertex) :
    shiftAction (rowOneShifts i) a b c r =
      rowOneScalars a b c i * (if r == 2 then 1 else 0) := by
  fin_cases i <;> simp [rowOneShifts, rowOneScalars, shiftAction, shiftRows, shiftScalar, mul_ite]

private theorem cancelShifts_positive (a b c : ℝ) (hb : 0 < -b) (hab : 0 < -(a + b)) :
    ∃ p, ConvexWeights p ∧ ∀ r, ∑ k, p k * shiftAction k a b c r = 0 := by
  have hrow : a + b ≤ 0 := by linarith
  have hshift₄ (r : Vertex) : shiftAction 3 a b c r = (a + b) * (if r == 4 then 1 else 0) := by
    simp [shiftAction, shiftRows, shiftScalar, mul_ite]
  by_cases ha : 0 ≤ a
  · apply cancel_on_line _ 3 0 (a + b) a hrow ha (fun r => if r == 4 then 1 else 0) hshift₄
    intro r
    simp [shiftAction, shiftRows, shiftScalar, mul_ite]
  by_cases hac : 0 ≤ a + c
  · apply cancel_on_line _ 3 4 (a + b) (a + c) hrow hac
      (fun r => if r == 4 then 1 else 0) hshift₄
    intro r
    simp [shiftAction, shiftRows, shiftScalar, mul_ite]
  · have hsum : a + b + c ≤ 0 := by linarith
    apply cancel_on_line _ 7 6 (a + b + c) (-b) hsum hb.le
      (fun r => if r == 2 || r == 4 then 1 else 0)
    all_goals intro r; simp [shiftAction, shiftRows, shiftScalar, mul_ite]

private theorem shiftAction_neg (k : Fin 8) (a b c : ℝ) (r : Vertex) :
    shiftAction k (-a) (-b) (-c) r = -shiftAction k a b c r := by
  unfold shiftAction
  split
  · fin_cases k <;> simp [shiftScalar] <;> ring
  · exact neg_zero.symm

private theorem cancelShifts (a b c : ℝ) :
    ∃ p, ConvexWeights p ∧ ∀ r, ∑ k, p k * shiftAction k a b c r = 0 := by
  by_cases hlo : ∃ i, rowOneScalars a b c i ≤ 0
  · by_cases hhi : ∃ j, 0 ≤ rowOneScalars a b c j
    · obtain ⟨i, hi⟩ := hlo
      obtain ⟨j, hj⟩ := hhi
      exact cancel_on_line _ (rowOneShifts i) (rowOneShifts j) _ _ hi hj
        (fun r => if r == 2 then 1 else 0) (shift_rowOne a b c i) (shift_rowOne a b c j)
    · push Not at hhi
      have hb : -b < 0 := hhi 0
      have hab : -(a + b) < 0 := hhi 2
      obtain ⟨p, hp, hz⟩ := cancelShifts_positive (-a) (-b) (-c) (by linarith) (by linarith)
      refine ⟨p, hp, fun r => ?_⟩
      simpa only [shiftAction_neg, mul_neg, Finset.sum_neg_distrib, neg_eq_zero] using hz r
  · push Not at hlo
    exact cancelShifts_positive a b c (hlo 0) (hlo 2)

private def certWeights (c : ClassIndex) (k : Fin 8) (j : Fin 12) : ℝ :=
  (certificate c k).coeff j / ((certificate c k).denominator : ℝ)

private def classAverage (c : ClassIndex) (r : Vertex) (e : Edge) : ℝ :=
  classTotal c r e / (classSize c : ℝ)

private def shiftScale (c : ClassIndex) : ℝ :=
  classExcess c / (classSize c : ℝ)

private def uniqueFactor (d : Edge → ℝ) (j : Fin 12) (r : Vertex) : ℝ :=
  G_factor d (familyAt (uniqueIndex j)) r

private theorem certWeights_convex (c : ClassIndex) (k : Fin 8) :
    ConvexWeights (certWeights c k) := by
  have h := certificate_valid c k
  have hden : 0 < ((certificate c k).denominator : ℝ) := by exact_mod_cast h.1
  refine ⟨fun j => div_nonneg (Nat.cast_nonneg _) hden.le, ?_⟩
  simp only [certWeights, ← Finset.sum_div, ← Nat.cast_sum, h.2.1, div_self hden.ne']

private theorem cert_matrix (c : ClassIndex) (k : Fin 8) (r : Vertex) (e : Edge) :
    (∑ j, certWeights c k j * M_mat (familyAt (uniqueIndex j)) r e) =
      classAverage c r e + shiftScale c * shiftEntry k r e := by
  have h := certificate_valid c k
  have hden : ((certificate c k).denominator : ℝ) ≠ 0 := by exact_mod_cast h.1.ne'
  have hsize : (classSize c : ℝ) ≠ 0 := by exact_mod_cast (classSize_pos c).ne'
  have hsum :
      (∑ j, ((certificate c k).coeff j : ℝ) * M_mat (familyAt (uniqueIndex j)) r e) =
        (numeratorSum c k r e : ℝ) := by
    simp only [M_mat, numeratorSum, mul_ite, mul_one, mul_zero, Nat.cast_sum, Nat.cast_ite,
      Nat.cast_zero]
  simp only [certWeights, div_mul_eq_mul_div, ← Finset.sum_div, hsum, classAverage, shiftScale,
    ← add_div]
  rw [div_eq_div_iff hden hsize, mul_comm (numeratorSum c k r e : ℝ)]
  exact_mod_cast (h.2.2 r e).symm

private def chordDifference (d : Edge → ℝ) (j : Fin 3) : ℝ := d (chord j) - d (cycleEdge j)

private theorem differenceEntry_apply (d : Edge → ℝ) (j : Fin 3) :
    (∑ e, (differenceEntry j e : ℝ) * d e) = chordDifference d j := by
  simp [differenceEntry, chordDifference, Int.cast_sub, Int.cast_ite, sub_mul, ite_mul,
    Finset.sum_sub_distrib]

private theorem shiftEntry_apply (d : Edge → ℝ) (k : Fin 8) (r : Vertex) :
    (∑ e, (shiftEntry k r e : ℝ) * d e) =
      shiftAction k (chordDifference d 0) (chordDifference d 1) (chordDifference d 2) r := by
  fin_cases k <;> simp [shiftEntry, shiftAction, shiftScalar, add_mul, neg_mul,
    Finset.sum_add_distrib, Finset.sum_neg_distrib, differenceEntry_apply]

private def classAction (c : ClassIndex) (d : Edge → ℝ) (r : Vertex) : ℝ :=
  ∑ e, classAverage c r e * d e

private theorem cert_action (c : ClassIndex) (k : Fin 8) (d : Edge → ℝ) (r : Vertex) :
    (∑ j, certWeights c k j * uniqueFactor d j r) =
      classAction c d r + shiftScale c *
        shiftAction k (chordDifference d 0) (chordDifference d 1) (chordDifference d 2) r := by
  calc
    (∑ j, certWeights c k j * uniqueFactor d j r) =
        ∑ e, (∑ j, certWeights c k j * M_mat (familyAt (uniqueIndex j)) r e) * d e := by
      simp only [uniqueFactor, G_factor, Finset.mul_sum, Finset.sum_mul, mul_assoc]
      exact Finset.sum_comm
    _ = _ := by
      simp only [cert_matrix, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum,
        classAction, shiftEntry_apply]

private theorem class_combination (c : ClassIndex) (d : Edge → ℝ) :
    ∃ q : Fin 12 → ℝ, ConvexWeights q ∧
      ∀ r, classAction c d r = ∑ j, q j * uniqueFactor d j r := by
  obtain ⟨p, hp, hz⟩ :=
    cancelShifts (chordDifference d 0) (chordDifference d 1) (chordDifference d 2)
  refine ⟨mix p (certWeights c), mix_convex hp (certWeights_convex c), fun r => ?_⟩
  rw [mix_apply]
  simp only [cert_action, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
    mul_left_comm _ (shiftScale c), ← Finset.mul_sum, hz r, hp.2, one_mul, mul_zero, add_zero]

private theorem incidence_count (σ : TreeFamily G_n5) (e : Edge) :
    edgeMultiset σ e = ∑ r, if (σ r).usesEdge e then 1 else 0 := by
  exact Finset.card_filter _ _

private theorem absent_edge (σ : TreeFamily G_n5) (e : Edge) (he : ¬ G_n5 e.1 e.2) :
    edgeMultiset σ e = 0 := by
  simp [incidence_count, usesEdge_false _ e he]

private theorem outgoing_count (σ : TreeFamily G_n5) (u v w : Vertex) (hd : v ≠ w)
    (hout : ∀ x, G_n5 u x → x = v ∨ x = w) :
    edgeMultiset σ (u, v) + edgeMultiset σ (u, w) = 4 := by
  rw [incidence_count, incidence_count, ← Finset.sum_add_distrib]
  have hfour : ∀ s : Vertex, (∑ r : Vertex, if s = r then 0 else 1 : ℕ) = 4 := by
    decide +kernel
  rw [← hfour u]
  apply Finset.sum_congr rfl
  intro r _
  by_cases hu : u = r
  · simp [RootedTree.usesEdge, hu]
  · rcases hout _ ((σ r).valid_edge u hu) with hv | hw
    · simp [RootedTree.usesEdge, hu, hv, hd]
    · simp [RootedTree.usesEdge, hu, hw, Ne.symm hd]

private theorem fixed_count (σ : TreeFamily G_n5) (u v : Vertex)
    (hout : ∀ x, G_n5 u x → x = v) : edgeMultiset σ (u, v) = 4 := by
  rw [incidence_count]
  have hfour : ∀ s : Vertex, (∑ r : Vertex, if s = r then 0 else 1 : ℕ) = 4 := by
    decide +kernel
  rw [← hfour u]
  apply Finset.sum_congr rfl
  intro r _
  by_cases hu : u = r
  · simp [RootedTree.usesEdge, hu]
  · simp [RootedTree.usesEdge, hu, hout _ ((σ r).valid_edge u hu)]

private theorem chord_cycle_count (σ : TreeFamily G_n5) (k : Fin 3) :
    edgeMultiset σ (chord k) + edgeMultiset σ (cycleEdge k) = 4 := by
  fin_cases k <;> exact outgoing_count σ _ _ _ (by decide) (by decide)

private theorem signature_multiset (i j : FamilyIndex) (h : signature i = signature j) :
    edgeMultiset (familyAt i) = edgeMultiset (familyAt j) := by
  have hchord (k : Fin 3) :
      edgeMultiset (familyAt i) (chord k) = edgeMultiset (familyAt j) (chord k) := by
    fin_cases k
    · exact congrArg Prod.fst h
    · exact congrArg (fun s => s.2.1) h
    · exact congrArg (fun s => s.2.2) h
  have hedges : ∀ e : Edge, G_n5 e.1 e.2 →
      (∃ k, e = chord k) ∨ (∃ k, e = cycleEdge k) ∨ e = (2, 4) ∨ e = (4, 1) := by
    decide +kernel
  funext e
  by_cases he : G_n5 e.1 e.2
  · rcases hedges e he with ⟨k, rfl⟩ | ⟨k, rfl⟩ | rfl | rfl
    · exact hchord k
    · have hi := chord_cycle_count (familyAt i) k
      have hj := chord_cycle_count (familyAt j) k
      rw [hchord k] at hi
      omega
    · rw [fixed_count (familyAt i) 2 4 (by decide), fixed_count (familyAt j) 2 4 (by decide)]
    · rw [fixed_count (familyAt i) 4 1 (by decide), fixed_count (familyAt j) 4 1 (by decide)]
  · rw [absent_edge _ e he, absent_edge _ e he]

private def familyWeight (W : Vertex → Vertex → ℝ) (σ : TreeFamily G_n5) : ℝ :=
  ∏ r, treeWeight W (σ r)

private theorem treeWeight_edges (W : Vertex → Vertex → ℝ) (r : Vertex) (T : RootedTree G_n5 r) :
    treeWeight W T = ∏ e : Edge, if T.usesEdge e then W e.1 e.2 else 1 := by
  rw [Fintype.prod_prod_type]
  have hrow (u : Vertex) :
      (∏ v : Vertex, if T.usesEdge (u, v) then W u v else 1) =
        if u ≠ r then W u (T.parent u) else 1 := by
    by_cases h : u = r
    · simp [RootedTree.usesEdge, h]
    · simp [RootedTree.usesEdge, h]
  simp only [hrow, treeWeight, ← Finset.prod_filter, Finset.filter_ne']

private theorem familyWeight_multiset (W : Vertex → Vertex → ℝ) (σ : TreeFamily G_n5) :
    familyWeight W σ = ∏ e : Edge, W e.1 e.2 ^ edgeMultiset σ e := by
  simp only [familyWeight, treeWeight_edges]
  rw [Finset.prod_comm]
  apply Finset.prod_congr rfl
  intro e _
  rw [← Finset.prod_filter, Finset.prod_const]
  rfl

private theorem treeWeight_pos_of_pos (W : Vertex → Vertex → ℝ)
    (hW : ∀ u v, G_n5 u v → 0 < W u v) {r : Vertex} (T : RootedTree G_n5 r) :
    0 < treeWeight W T := by
  unfold treeWeight
  exact Finset.prod_induction _ (0 < ·) (fun _ _ => mul_pos) zero_lt_one fun u hu =>
    hW u _ (T.valid_edge u (Finset.mem_erase.mp hu).1)

private theorem treeSum_pos_of_pos (W : Vertex → Vertex → ℝ)
    (hW : ∀ u v, G_n5 u v → 0 < W u v) (r : Vertex) : 0 < treeSum G_n5 W r := by
  have hcount : ∀ r : Vertex, 0 < (parents r).length := by decide +kernel
  unfold treeSum
  apply Finset.sum_pos
  · intro T _
    exact treeWeight_pos_of_pos W hW T
  · exact ⟨treeAt r ⟨0, hcount r⟩, Finset.mem_univ _⟩

private def familyProb (W : Vertex → Vertex → ℝ) (σ : TreeFamily G_n5) : ℝ :=
  ∏ r, treeWeight W (σ r) / treeSum G_n5 W r

private theorem familyProb_multiset (W : Vertex → Vertex → ℝ) (σ : TreeFamily G_n5) :
    familyProb W σ =
      (∏ e : Edge, W e.1 e.2 ^ edgeMultiset σ e) / ∏ r, treeSum G_n5 W r := by
  unfold familyProb
  rw [Finset.prod_div_distrib, ← familyWeight, familyWeight_multiset]

private theorem familyProb_nonneg (W : Vertex → Vertex → ℝ)
    (hW : ∀ u v, G_n5 u v → 0 < W u v) (σ : TreeFamily G_n5) : 0 ≤ familyProb W σ :=
  (Finset.prod_induction _ (0 < ·) (fun _ _ => mul_pos) zero_lt_one fun r _ =>
    div_pos (treeWeight_pos_of_pos W hW (σ r)) (treeSum_pos_of_pos W hW r)).le

private theorem familyProb_sum (W : Vertex → Vertex → ℝ)
    (hW : ∀ u v, G_n5 u v → 0 < W u v) : ∑ σ, familyProb W σ = 1 := by
  let f (r : Vertex) (T : RootedTree G_n5 r) := treeWeight W T / treeSum G_n5 W r
  have hsum (r : Vertex) : (∑ T, f r T) = 1 := by
    simp only [f, ← Finset.sum_div]
    change treeSum G_n5 W r / treeSum G_n5 W r = 1
    exact div_self (treeSum_pos_of_pos W hW r).ne'
  have hprod (σ : TreeFamily G_n5) : (∏ r, f r (σ r)) = familyProb W σ := rfl
  simpa only [hsum, hprod, Finset.prod_const_one] using (Fintype.prod_sum f).symm

/-- The root marginals of the product measure on tree families. -/
private theorem P_mat_family (W : Vertex → Vertex → ℝ)
    (hW : ∀ u v, G_n5 u v → 0 < W u v) (r : Vertex) (e : Edge) :
    P_mat G_n5 W r e = ∑ σ, familyProb W σ * M_mat σ r e := by
  let f (k : Vertex) (T : RootedTree G_n5 k) : ℝ :=
    (treeWeight W T / treeSum G_n5 W k) *
      (if k = r then (if T.usesEdge e then 1 else 0) else 1)
  have hsum (k : Vertex) :
      (∑ T, f k T) = if k = r then P_mat G_n5 W r e else 1 := by
    by_cases hk : k = r
    · subst k
      simp only [f, ite_true, div_mul_eq_mul_div, ← Finset.sum_div, P_mat]
      congr 1
      apply Finset.sum_congr rfl
      intro T _
      split <;> simp
    · simp only [f, ite_eq_right hk, mul_one, ← Finset.sum_div]
      change treeSum G_n5 W k / treeSum G_n5 W k = 1
      exact div_self (treeSum_pos_of_pos W hW k).ne'
  have hprod (σ : TreeFamily G_n5) : ∏ k, f k (σ k) = familyProb W σ * M_mat σ r e := by
    simp only [f, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ite_true,
      familyProb, M_mat]
  simpa only [hsum, hprod, Finset.prod_ite_eq', Finset.mem_univ, ite_true] using Fintype.prod_sum f

private theorem F_vec_family (W : Vertex → Vertex → ℝ)
    (hW : ∀ u v, G_n5 u v → 0 < W u v) (d : Edge → ℝ) (r : Vertex) :
    F_vec G_n5 W d r = ∑ σ, familyProb W σ * G_factor d σ r := by
  simp only [F_vec, G_factor, P_mat_family W hW, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

private def classRepresentative (c : ClassIndex) : FamilyIndex := (classMemberList c).headD (0, 0, 0, 0)

private theorem classRepresentative_mem : ∀ c, classRepresentative c ∈ classMembers c := by
  decide +kernel

private theorem familyProb_constant (W : Vertex → Vertex → ℝ) (c : ClassIndex)
    (i : FamilyIndex) (hi : i ∈ classMembers c) :
    familyProb W (familyAt i) = familyProb W (familyAt (classRepresentative c)) := by
  have h : classOf i = classOf (classRepresentative c) :=
    ((mem_classMembers c i).mp hi).trans ((mem_classMembers c _).mp (classRepresentative_mem c)).symm
  have hs := congrArg classSignature h
  rw [classOf_signature, classOf_signature] at hs
  simp only [familyProb_multiset, signature_multiset _ _ hs]

private theorem sum_classMembers (f : FamilyIndex → ℝ) :
    (∑ c, ∑ i ∈ classMembers c, f i) = ∑ i, f i := by
  have heq (c : ClassIndex) : classMembers c = Finset.univ.filter (fun i => classOf i = c) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_classMembers]
  simpa only [heq] using Finset.sum_fiberwise Finset.univ classOf f

private def classProb (W : Vertex → Vertex → ℝ) (c : ClassIndex) : ℝ :=
  classSize c * familyProb W (familyAt (classRepresentative c))

private theorem classProb_convex (W : Vertex → Vertex → ℝ)
    (hW : ∀ u v, G_n5 u v → 0 < W u v) : ConvexWeights (classProb W) := by
  refine ⟨fun c => mul_nonneg (Nat.cast_nonneg _) (familyProb_nonneg W hW _), ?_⟩
  have hclass (c : ClassIndex) :
      classProb W c = ∑ i ∈ classMembers c, familyProb W (familyAt i) := by
    calc
      _ = ∑ _ ∈ classMembers c, familyProb W (familyAt (classRepresentative c)) := by
        simp [classProb, classSize]
      _ = _ := Finset.sum_congr rfl fun i hi => (familyProb_constant W c i hi).symm
  rw [Finset.sum_congr rfl (fun c _ => hclass c), sum_classMembers,
    Fintype.sum_bijective familyAt familyAt_bijective _ _ (fun _ => rfl), familyProb_sum W hW]

private theorem classAction_sum (c : ClassIndex) (d : Edge → ℝ) (r : Vertex) :
    (classSize c : ℝ) * classAction c d r = ∑ i ∈ classMembers c, G_factor d (familyAt i) r := by
  have hsize : (classSize c : ℝ) ≠ 0 := by exact_mod_cast (classSize_pos c).ne'
  simp only [classAction, Finset.mul_sum, ← mul_assoc, classAverage, mul_div_cancel₀ _ hsize,
    classTotal, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, Finset.sum_mul, G_factor, M_mat]
  exact Finset.sum_comm

private theorem F_vec_classes (W : Vertex → Vertex → ℝ)
    (hW : ∀ u v, G_n5 u v → 0 < W u v) (d : Edge → ℝ) (r : Vertex) :
    F_vec G_n5 W d r = ∑ c, classProb W c * classAction c d r := by
  rw [F_vec_family W hW, ← Fintype.sum_bijective familyAt familyAt_bijective _ _ (fun _ => rfl),
    ← sum_classMembers]
  apply Finset.sum_congr rfl
  intro c _
  rw [classProb, mul_comm (classSize c : ℝ), mul_assoc, classAction_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i hi => by rw [familyProb_constant W c i hi]

/-- The uncentered response on `G_n5` lies in the unique-family hull
for every positive rate vector and every real perturbation. -/
theorem conjectureC_prime_G_n5 (W : Fin 5 → Fin 5 → ℝ)
    (hW : ∀ u v, G_n5 u v → 0 < W u v) (d : Fin 5 × Fin 5 → ℝ) :
    ∃ θ : TreeFamily G_n5 → ℝ, (∀ σ, 0 ≤ θ σ) ∧
      (∀ σ, ¬ IsUniquelyConstructable G_n5 σ → θ σ = 0) ∧ (∑ σ, θ σ = 1) ∧
      ∀ r, F_vec G_n5 W d r = ∑ σ, θ σ * G_factor d σ r := by
  classical
  choose q hq hclass using fun c => class_combination c d
  let p := mix (classProb W) q
  have hp : ConvexWeights p := mix_convex (classProb_convex W hW) hq
  let α (j : Fin 12) := familyAt (uniqueIndex j)
  let θ (σ : TreeFamily G_n5) : ℝ := ∑ j, if σ = α j then p j else 0
  have hsum (f : TreeFamily G_n5 → ℝ) :
      (∑ σ, θ σ * f σ) = ∑ j, p j * f (α j) := by
    simp only [θ, Finset.sum_mul, ite_mul, zero_mul]
    rw [Finset.sum_comm]
    simp
  refine ⟨θ, fun σ => Finset.sum_nonneg fun j _ => ?_, ?_, ?_, ?_⟩
  · split
    · exact hp.1 j
    · exact le_rfl
  · intro σ hn
    have hne (j : Fin 12) : σ ≠ α j := fun h => hn (h.symm ▸ uniqueFamily j)
    simp [θ, hne]
  · simpa only [mul_one, hp.2] using hsum (fun _ => 1)
  · intro r
    rw [hsum, F_vec_classes W hW]
    simp only [hclass]
    exact (mix_apply (classProb W) q (fun j => uniqueFactor d j r)).symm

/-- Conjecture C holds on `G_n5` for all positive rates and all perturbations. -/
theorem conjectureC_G_n5 (W : Fin 5 → Fin 5 → ℝ)
    (hW : ∀ u v, G_n5 u v → 0 < W u v) (d : Fin 5 × Fin 5 → ℝ) :
    ConjectureC G_n5 W d := by
  obtain ⟨θ, hn, hs, hsum, hF⟩ := conjectureC_prime_G_n5 W hW d
  refine (conjectureC_iff_diff (treeSum_pos_of_pos W hW) d).mpr ⟨θ, ⟨hn, hs, hsum⟩, fun r => ?_⟩
  simp only [hF, mul_sub, Finset.sum_sub_distrib]

/-- On a single loopless five-state graph, A and B fail at positive rates
while C holds at every positive rate vector. -/
theorem strict_separation_AB_vs_C :
    ∃ (G : Fin 5 → Fin 5 → Prop) (_ : DecidableRel G),
      (∀ u, ¬ G u u) ∧
      (∃ W, (∀ u v, G u v → 0 < W u v) ∧ (∀ r, 0 < treeSum G W r) ∧
        ¬ ConjectureA G W ∧ ¬ ConjectureB G W) ∧
      (∀ W, (∀ u v, G u v → 0 < W u v) → ∀ d, ConjectureC G W d) :=
  ⟨G_n5, inferInstance, G_n5_loopless,
    ⟨W_n5, W_n5_pos_on_edges, treeSum_G_n5_pos, not_conjectureA_G_n5, not_conjectureB_G_n5⟩,
    conjectureC_G_n5⟩

end

end FancherHorowitz
