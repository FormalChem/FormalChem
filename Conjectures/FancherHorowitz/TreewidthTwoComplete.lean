import Conjectures.FancherHorowitz.MultigraphLifting
import Conjectures.FancherHorowitz.OneSidedBinaryCutC
import Conjectures.FancherHorowitz.RefutationAB_N5
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.Card

/-!
# The treewidth-two case of Conjectures A, B, and C

The graph argument proves the low-degree lemma with a distinguished clique
of size at most two. A smallest separator can be completed to a clique by
contracting the opposite side. If there is no such separator, a triangle and
a component outside it form a minor. In a triangle-free graph, an edge
contraction preserves the degree lower bound needed by the induction.

For the balanced-flux argument, expand one symmetric pair at a time. The
residual term has fewer positive arcs. The term selecting the pair contracts
it and has fewer vertices. With no symmetric pair, a vertex of degree two
can be suppressed. Both reductions retain the original channels and use
the established parallel-channel lifting theorem.
-/

namespace FancherHorowitz

open Relation
open scoped BigOperators

/-- The simple undirected graph obtained by forgetting arc directions. -/
def underlyingUndir {N : ℕ} (G : Fin N → Fin N → Prop) (u v : Fin N) : Prop :=
  u ≠ v ∧ (G u v ∨ G v u)

/-- Reachability within a designated vertex set. -/
def InducedReachable {V : Type*} (U : V → V → Prop) (S : Set V) (u v : V) : Prop :=
  ReflTransGen (fun x y => x ∈ S ∧ y ∈ S ∧ U x y) u v

/-- A (K_4) minor given by its four connected branch sets. -/
def HasK4Minor {V : Type*} (U : V → V → Prop) : Prop :=
  ∃ B : Fin 4 → Finset V,
    (∀ i, (B i).Nonempty) ∧
    Pairwise (fun i j => Disjoint (B i) (B j)) ∧
    (∀ i, ∀ u ∈ B i, ∀ v ∈ B i, InducedReachable U (B i : Set V) u v) ∧
    (∀ i j, i ≠ j → ∃ u ∈ B i, ∃ v ∈ B j, U u v)

/-- Exclusion of the complete graph on four vertices as a minor. -/
def NoK4Minor {V : Type*} (U : V → V → Prop) : Prop := ¬ HasK4Minor U

theorem noK4Minor_of_subgraph {V : Type*} {U H : V → V → Prop}
    (hU : NoK4Minor U) (hsub : ∀ u v, H u v → U u v) : NoK4Minor H := by
  rintro ⟨B, hne, hdisj, hconn, hedge⟩
  refine hU ⟨B, hne, hdisj, ?_, ?_⟩
  · intro i u hu v hv
    exact ReflTransGen.mono (fun _ _ h => ⟨h.1, h.2.1, hsub _ _ h.2.2⟩) u v (hconn i u hu v hv)
  · intro i j hij
    obtain ⟨u, hu, v, hv, huv⟩ := hedge i j hij
    exact ⟨u, hu, v, hv, hsub u v huv⟩

theorem noK4Minor_of_contract {V W : Type*} [Fintype V] {U : V → V → Prop}
    {H : W → W → Prop} (hU : NoK4Minor U) (π : V → W)
    (hsurj : Function.Surjective π)
    (hfiber : ∀ x u v, π u = x → π v = x →
      InducedReachable U {z | π z = x} u v)
    (hedge : ∀ x y, H x y → ∃ u v, π u = x ∧ π v = y ∧ U u v) :
    NoK4Minor H := by
  classical
  rintro ⟨B, hne, hdisj, hconn, hadj⟩
  let A (i : Fin 4) := Finset.univ.filter fun u => π u ∈ B i
  have hmem (i : Fin 4) (u : V) : u ∈ A i ↔ π u ∈ B i := by simp [A]
  refine hU ⟨A, ?_, ?_, ?_, ?_⟩
  · intro i
    obtain ⟨x, hx⟩ := hne i
    obtain ⟨u, rfl⟩ := hsurj x
    exact ⟨u, (hmem i u).2 hx⟩
  · intro i j hij
    exact Finset.disjoint_left.mpr fun _ hu hv =>
      Finset.disjoint_left.mp (hdisj hij) ((hmem i _).1 hu) ((hmem j _).1 hv)
  · intro i u hu v hv
    have liftPath : ∀ {x y : W}, x ∈ B i →
        InducedReachable H (B i : Set W) x y →
        ∀ a b : V, π a = x → π b = y →
          InducedReachable U (A i : Set V) a b := by
      intro x y hx hxy
      induction hxy with
      | refl =>
        intro a b ha hb
        exact ReflTransGen.mono (fun _ _ h =>
          ⟨(hmem i _).2 (h.1 ▸ hx), (hmem i _).2 (h.2.1 ▸ hx), h.2.2⟩)
          a b (hfiber x a b ha hb)
      | tail _ hyz ih =>
        intro a b ha hb
        obtain ⟨c, d, hc, hd, hcd⟩ := hedge _ _ hyz.2.2
        refine ((ih a c ha hc).tail ⟨(hmem i c).2 (hc ▸ hyz.1),
          (hmem i d).2 (hd ▸ hyz.2.1), hcd⟩).trans ?_
        exact ReflTransGen.mono (fun _ _ h =>
          ⟨(hmem i _).2 (h.1 ▸ hyz.2.1), (hmem i _).2 (h.2.1 ▸ hyz.2.1), h.2.2⟩)
          d b (hfiber _ d b hd hb)
    exact liftPath ((hmem i u).1 hu) (hconn i _ ((hmem i u).1 hu) _ ((hmem i v).1 hv))
      u v rfl rfl
  · intro i j hij
    obtain ⟨x, hx, y, hy, hxy⟩ := hadj i j hij
    obtain ⟨u, v, hu, hv, huv⟩ := hedge x y hxy
    exact ⟨u, (hmem i u).2 (hu ▸ hx), v, (hmem j v).2 (hv ▸ hy), huv⟩

private theorem noK4Minor_of_embedding {V W : Type*} {U : V → V → Prop}
    {H : W → W → Prop} (hU : NoK4Minor U) (e : W ↪ V)
    (hedge : ∀ a b, H a b → U (e a) (e b)) : NoK4Minor H := by
  classical
  rintro ⟨B, hne, hd, hc, he⟩
  refine hU ⟨fun i => (B i).map e, ?_, ?_, ?_, ?_⟩
  · simpa using hne
  · intro i j hij
    rw [Finset.disjoint_map]
    exact hd hij
  · intro i a ha b hb
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp ha
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hb
    exact ReflTransGen.lift e (fun _ _ h =>
      ⟨Finset.mem_map_of_mem _ h.1, Finset.mem_map_of_mem _ h.2.1, hedge _ _ h.2.2⟩)
      x y (hc i x hx y hy)
  · intro i j hij
    obtain ⟨a, ha, b, hb, hab⟩ := he i j hij
    exact ⟨e a, Finset.mem_map_of_mem _ ha, e b, Finset.mem_map_of_mem _ hb, hedge _ _ hab⟩

section Separator

variable {V : Type*} {U : V → V → Prop}

private theorem inducedReachable_symm (hU : ∀ ⦃x y⦄, U x y → U y x) {S : Set V} {a b : V}
    (h : InducedReachable U S a b) : InducedReachable U S b a := by
  induction h with
  | refl => exact .refl
  | tail _ h ih => exact ih.head ⟨h.2.1, h.1, hU h.2.2⟩

private def ConnectedOutside (U : V → V → Prop) (S : Finset V) : Prop :=
  ∀ a ∉ S, ∀ b ∉ S, InducedReachable U {z | z ∉ S} a b

variable [Fintype V] [DecidableEq V]

private noncomputable def outsideComponent (U : V → V → Prop) (S : Finset V)
    (v : V) : Finset V := by
  classical
  exact Finset.univ.filter fun w => w ∉ S ∧ InducedReachable U {z | z ∉ S} v w

private theorem mem_outsideComponent {S : Finset V} {v w : V} :
    w ∈ outsideComponent U S v ↔ w ∉ S ∧ InducedReachable U {z | z ∉ S} v w := by
  classical
  simp [outsideComponent]

private theorem outsideComponent_step {S : Finset V} {v a b : V}
    (ha : a ∈ outsideComponent U S v) (hb : b ∉ S) (hab : U a b) :
    b ∈ outsideComponent U S v := by
  obtain ⟨haS, ha⟩ := mem_outsideComponent.mp ha
  exact mem_outsideComponent.mpr ⟨hb, ha.tail ⟨haS, hb, hab⟩⟩

private theorem outsideComponent_connected (hU : ∀ ⦃x y⦄, U x y → U y x) {S : Finset V} {v : V}
    {a b : V} (ha : a ∈ outsideComponent U S v)
    (hb : b ∈ outsideComponent U S v) :
    InducedReachable U (outsideComponent U S v : Set V) a b := by
  have liftPath (x : V) (hx : InducedReachable U {z | z ∉ S} v x) :
      InducedReachable U (outsideComponent U S v : Set V) v x := by
    induction hx with
    | refl => exact .refl
    | tail hp he ih =>
      exact ih.tail ⟨mem_outsideComponent.mpr ⟨he.1, hp⟩,
        mem_outsideComponent.mpr ⟨he.2.1, hp.tail he⟩, he.2.2⟩
  exact (inducedReachable_symm hU (liftPath a (mem_outsideComponent.mp ha).2)).trans
    (liftPath b (mem_outsideComponent.mp hb).2)

private theorem outsideComponent_attaches {S : Finset V} {v x : V}
    (hv : v ∉ S) (hx : x ∈ S) (hconn : ConnectedOutside U (S.erase x)) :
    ∃ a ∈ outsideComponent U S v, U a x := by
  by_contra! h
  have hp := hconn v (fun hv' => hv (Finset.mem_of_mem_erase hv')) x
    (Finset.notMem_erase x S)
  have hclosure (y : V) (hy : InducedReachable U {z | z ∉ S.erase x} v y) :
      y ∈ outsideComponent U S v := by
    induction hy with
    | refl => exact mem_outsideComponent.mpr ⟨hv, .refl⟩
    | @tail a b _ he ih =>
      by_cases hb : b ∈ S
      · have hb' : b = x := by
          by_contra hne
          exact he.2.1 (Finset.mem_erase.mpr ⟨hne, hb⟩)
        exact (h a ih (hb' ▸ he.2.2)).elim
      · exact outsideComponent_step ih hb he.2.2
  exact (mem_outsideComponent.mp (hclosure x hp)).1 hx

private theorem triangle_minor_of_connectedOutside (hU : ∀ ⦃x y⦄, U x y → U y x)
    {a b c v : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (eab : U a b) (eac : U a c) (ebc : U b c) (hv : v ∉ ({a, b, c} : Finset V))
    (hconn : ∀ S : Finset V, S.card ≤ 2 → ConnectedOutside U S) : HasK4Minor U := by
  classical
  let S : Finset V := {a, b, c}
  let C := outsideComponent U S v
  have hCa : a ∉ C := fun h => (mem_outsideComponent.mp h).1 (by simp [S])
  have hCb : b ∉ C := fun h => (mem_outsideComponent.mp h).1 (by simp [S])
  have hCc : c ∉ C := fun h => (mem_outsideComponent.mp h).1 (by simp [S])
  have hC (x : V) (hx : x ∈ S) : ∃ y ∈ C, U y x := by
    apply outsideComponent_attaches hv hx
    apply hconn
    rw [Finset.card_erase_of_mem hx]
    exact Nat.sub_le_iff_le_add.mpr Finset.card_le_three
  obtain ⟨ya, hya, hya'⟩ := hC a (by simp [S])
  obtain ⟨yb, hyb, hyb'⟩ := hC b (by simp [S])
  obtain ⟨yc, hyc, hyc'⟩ := hC c (by simp [S])
  let B : Fin 4 → Finset V := ![C, {a}, {b}, {c}]
  refine ⟨B, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> first | exact ⟨v, mem_outsideComponent.mpr ⟨hv, .refl⟩⟩ | simp [B]
  · intro i j hij
    fin_cases i <;> fin_cases j <;>
      simp_all [B, Finset.disjoint_singleton_left, Finset.disjoint_singleton_right,
        ne_comm]
  · intro i x hx y hy
    fin_cases i
    · exact outsideComponent_connected hU hx hy
    all_goals
      simp [B] at hx hy
      subst x
      subst y
      exact .refl
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp [B] at hij ⊢
    all_goals first
      | exact ⟨ya, hya, hya'⟩
      | exact ⟨yb, hyb, hyb'⟩
      | exact ⟨yc, hyc, hyc'⟩
      | exact ⟨ya, hya, hU hya'⟩
      | exact ⟨yb, hyb, hU hyb'⟩
      | exact ⟨yc, hyc, hU hyc'⟩
      | assumption
      | exact hU eab
      | exact hU eac
      | exact hU ebc

private theorem mem_outsideComponent_of_common (hU : ∀ ⦃x y⦄, U x y → U y x) {S : Finset V}
    {a b x : V} (hb : b ∉ S) (ha : x ∈ outsideComponent U S a)
    (hc : x ∈ outsideComponent U S b) : b ∈ outsideComponent U S a :=
  mem_outsideComponent.mpr ⟨hb, (mem_outsideComponent.mp ha).2.trans
    (inducedReachable_symm hU (mem_outsideComponent.mp hc).2)⟩

private theorem choose_separator_side (hU : ∀ ⦃x y⦄, U x y → U y x) {S K : Finset V}
    (hK : ∀ x ∈ K, ∀ y ∈ K, x ≠ y → U x y) (hS : ¬ ConnectedOutside U S) :
    ∃ a b, a ∉ S ∧ b ∉ S ∧ b ∉ outsideComponent U S a ∧
      Disjoint (outsideComponent U S a) K := by
  classical
  unfold ConnectedOutside at hS
  push Not at hS
  obtain ⟨a, ha, b, hb, hab⟩ := hS
  have hnot : b ∉ outsideComponent U S a := fun h => hab (mem_outsideComponent.mp h).2
  by_cases hd : Disjoint (outsideComponent U S a) K
  · exact ⟨a, b, ha, hb, hnot, hd⟩
  · rw [Finset.disjoint_left] at hd
    push Not at hd
    obtain ⟨x, hx, hxK⟩ := hd
    refine ⟨b, a, hb, ha, ?_, Finset.disjoint_left.mpr ?_⟩
    · exact fun h => hab (inducedReachable_symm hU (mem_outsideComponent.mp h).2)
    · intro y hy hyK
      have hyS := (mem_outsideComponent.mp hy).1
      have hne : x ≠ y := fun h =>
        hnot (mem_outsideComponent_of_common hU hb (h ▸ hx) hy)
      exact hnot (mem_outsideComponent_of_common hU hb
        (outsideComponent_step hx hyS (hK x hxK y hyK hne)) hy)

private theorem separator_side_minor (hU : ∀ ⦃x y⦄, U x y → U y x) (hminor : NoK4Minor U)
    {S : Finset V} (hS : S.card ≤ 2) {a b : V} (hb : b ∉ S)
    (hbc : b ∉ outsideComponent U S a)
    (hmin : ∀ x ∈ S, ConnectedOutside U (S.erase x)) :
    let C := outsideComponent U S a
    let J : {x // x ∈ C ∪ S} → {x // x ∈ C ∪ S} → Prop :=
      fun x y => U x.val y.val ∨ (x ≠ y ∧ x.val ∈ S ∧ y.val ∈ S)
    NoK4Minor J := by
  classical
  dsimp only
  let C := outsideComponent U S a
  let W := {x // x ∈ C ∪ S}
  let J (x y : W) := U x.val y.val ∨ (x ≠ y ∧ x.val ∈ S ∧ y.val ∈ S)
  change NoK4Minor J
  rcases S.eq_empty_or_nonempty with hSe | ⟨s, hs⟩
  · exact noK4Minor_of_embedding hminor (Function.Embedding.subtype _)
      (fun x y he => he.elim id (fun h => by simp [hSe] at h))
  · let rep : W := ⟨s, Finset.mem_union_right C hs⟩
    let π (x : V) : W := if h : x ∈ C ∪ S then ⟨x, h⟩ else rep
    have hπ (x : W) : π x.val = x := by
      simp only [π, dite_eq_left x.property, Subtype.eta]
    have hspecial (x : V) (hx : x ∉ C ∪ S) : π x = rep := dite_eq_right hx
    have reachRep (z : V) (hz : π z = rep) :
        InducedReachable U {x | π x = rep} z s := by
      by_cases hm : z ∈ C ∪ S
      · have he : z = s := congrArg Subtype.val (by simpa only [π, dite_eq_left hm] using hz)
        subst z
        exact .refl
      have hzS : z ∉ S := fun h => hm (Finset.mem_union_right _ h)
      have hD (x : V) (hx : x ∈ outsideComponent U S z) : π x = rep := by
        apply hspecial
        intro hm'
        rcases Finset.mem_union.mp hm' with hC | hS'
        · exact hm (Finset.mem_union_left _
            (mem_outsideComponent_of_common hU hzS hC hx))
        · exact (mem_outsideComponent.mp hx).1 hS'
      obtain ⟨y, hy, hys⟩ := outsideComponent_attaches hzS hs (hmin s hs)
      have hzD : z ∈ outsideComponent U S z := mem_outsideComponent.mpr ⟨hzS, .refl⟩
      have hp := outsideComponent_connected hU hzD hy
      apply ReflTransGen.tail _ ⟨hD y hy, hπ rep, hys⟩
      exact ReflTransGen.mono (fun _ _ h => ⟨hD _ h.1, hD _ h.2.1, h.2.2⟩) z y hp
    refine noK4Minor_of_contract hminor π (fun x => ⟨x.val, hπ x⟩) ?_ ?_
    · intro x u v hu hv
      by_cases hx : x = rep
      · rw [hx] at hu hv ⊢
        exact (reachRep u hu).trans (inducedReachable_symm hU (reachRep v hv))
      · have hu' : u ∈ C ∪ S := by
          by_contra h
          exact hx (hu.symm.trans (hspecial u h))
        have hv' : v ∈ C ∪ S := by
          by_contra h
          exact hx (hv.symm.trans (hspecial v h))
        have he : u = v := congrArg Subtype.val
          ((by simpa only [π, dite_eq_left hu'] using hu : (⟨u, hu'⟩ : W) = x).trans
            (by simpa only [π, dite_eq_left hv'] using hv : (⟨v, hv'⟩ : W) = x).symm)
        subst v
        exact .refl
    · intro x y he
      rcases he with he | ⟨hne, hx, hy⟩
      · exact ⟨x.val, y.val, hπ x, hπ y, he⟩
      · have hcases : x = rep ∨ y = rep := by
          by_contra! h
          have hxs : x.val ≠ s := fun e => h.1 (Subtype.ext e)
          have hys : y.val ≠ s := fun e => h.2 (Subtype.ext e)
          have hxy : x.val ≠ y.val := fun e => hne (Subtype.ext e)
          have hle : ({x.val, y.val, s} : Finset V).card ≤ S.card :=
            Finset.card_le_card (by simp [Finset.insert_subset_iff, hx, hy, hs])
          have hc : ({x.val, y.val, s} : Finset V).card = 3 := by
            simp [Finset.card_insert_of_notMem, hxy, hxs, hys]
          omega
        rcases hcases with rfl | rfl
        · obtain ⟨z, hz, hzy⟩ := outsideComponent_attaches hb hy (hmin y.val hy)
          have hzm : z ∉ C ∪ S := by
            intro h
            rcases Finset.mem_union.mp h with hzC | hzS
            · exact hbc (mem_outsideComponent_of_common hU hb hzC hz)
            · exact (mem_outsideComponent.mp hz).1 hzS
          exact ⟨z, y.val, hspecial z hzm, hπ y, hzy⟩
        · obtain ⟨z, hz, hzx⟩ := outsideComponent_attaches hb hx (hmin x.val hx)
          have hzm : z ∉ C ∪ S := by
            intro h
            rcases Finset.mem_union.mp h with hzC | hzS
            · exact hbc (mem_outsideComponent_of_common hU hb hzC hz)
            · exact (mem_outsideComponent.mp hz).1 hzS
          exact ⟨x.val, z, hπ x, hspecial z hzm, hU hzx⟩

end Separator

section Degree

variable {V : Type*} {U : V → V → Prop}

private def collapseVertex [DecidableEq V] {a b : V} (hab : a ≠ b) (x : V) :
    {z : V // z ≠ b} :=
  if hx : x = b then ⟨a, hab⟩ else ⟨x, hx⟩

private theorem collapseVertex_eq_iff [DecidableEq V] {a b x y : V} (hab : a ≠ b) :
    collapseVertex hab x = collapseVertex hab y ↔
      x = y ∨ (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
  by_cases hx : x = b <;> by_cases hy : y = b <;>
    simp [collapseVertex, hx, hy, Subtype.ext_iff]
  exact ⟨fun h => Or.inr h.symm, fun h => (h.resolve_left (Ne.symm hy)).symm⟩

private def quotientAdj {W : Type*} (π : V → W) (U : V → V → Prop) (x y : W) : Prop :=
  x ≠ y ∧ ∃ u v, π u = x ∧ π v = y ∧ U u v

private theorem quotientAdj_symm {W : Type*} (π : V → W)
    (hU : ∀ ⦃x y⦄, U x y → U y x) {x y : W} :
    quotientAdj π U x y → quotientAdj π U y x := by
  rintro ⟨hne, u, v, hu, hv, huv⟩
  exact ⟨hne.symm, v, u, hv, hu, hU huv⟩

private theorem noK4Minor_collapseVertex [Fintype V] [DecidableEq V]
    (hU : ∀ ⦃x y⦄, U x y → U y x) (hminor : NoK4Minor U) {a b : V}
    (hab : a ≠ b) (eab : U a b) : NoK4Minor (quotientAdj (collapseVertex hab) U) := by
  apply noK4Minor_of_contract hminor (collapseVertex hab)
  · intro x
    exact ⟨x.val, by simp [collapseVertex, x.property]⟩
  · intro x u v hu hv
    rcases (collapseVertex_eq_iff hab).1 (hu.trans hv.symm) with h | h | h
    · subst v
      exact .refl
    · exact ReflTransGen.single ⟨hu, hv, h.1 ▸ h.2 ▸ eab⟩
    · exact ReflTransGen.single ⟨hu, hv, h.1 ▸ h.2 ▸ hU eab⟩
  · exact fun _ _ h => h.2

private noncomputable def undirectedNeighbors [Fintype V] (U : V → V → Prop) (v : V) :
    Finset V := by
  classical
  exact Finset.univ.filter (U v)

private theorem mem_undirectedNeighbors [Fintype V] {v w : V} :
    w ∈ undirectedNeighbors U v ↔ U v w := by
  classical
  simp [undirectedNeighbors]

private theorem collapse_deg_ge [Fintype V] [DecidableEq V]
    (hloop : ∀ x, ¬ U x x) {a b : V}
    (hab : a ≠ b) (htriangle : ∀ x, U x a → U x b → False)
    (hcommon : ∀ x, U a x → U b x → False) {y : V} (hay : y ≠ a) (hby : U b y)
    (x : {z : V // z ≠ b}) :
    (undirectedNeighbors U x.val).card ≤
      (undirectedNeighbors (quotientAdj (collapseVertex hab) U) x).card := by
  let π := collapseVertex hab
  have hπx : π x.val = x := by simp [π, collapseVertex, x.property]
  have hyb : y ≠ b := fun h => hloop b (h ▸ hby)
  have one (z : V) (hz : z ≠ b) : (π z).val = z := by simp [π, collapseVertex, hz]
  by_cases hxa : x.val = a
  · let f (w : V) := if w = b then π y else π w
    apply Finset.card_le_card_of_injOn f
    · intro w hw
      have hxw := mem_undirectedNeighbors.mp hw
      apply mem_undirectedNeighbors.mpr
      by_cases hwb : w = b
      · have hxy : x ≠ π y := fun h => hay ((one y hyb).symm.trans ((congrArg Subtype.val h).symm.trans hxa))
        exact ⟨by simpa [f, hwb] using hxy, b, y,
          by simp [collapseVertex, Subtype.ext_iff, hxa],
          (ite_eq_left hwb).symm, hby⟩
      · have hne : x ≠ π w := by
          intro h
          have he := (congrArg Subtype.val h).trans (one w hwb)
          exact hloop x.val (by simpa only [← he] using hxw)
        exact ⟨by simpa [f, hwb] using hne, x.val, w, hπx, (ite_eq_right hwb).symm, hxw⟩
    · intro w hw z hz he
      have hxw := mem_undirectedNeighbors.mp hw
      have hxz := mem_undirectedNeighbors.mp hz
      by_cases hwb : w = b <;> by_cases hzb : z = b
      · exact hwb.trans hzb.symm
      · have h : y = z :=
          (one y hyb).symm.trans ((congrArg Subtype.val (by simpa [f, hwb, hzb] using he)).trans (one z hzb))
        exact (hcommon y (by simpa [hxa, h] using hxz) hby).elim
      · have h : w = y :=
          (one w hwb).symm.trans ((congrArg Subtype.val (by simpa [f, hwb, hzb] using he)).trans (one y hyb))
        exact (hcommon y (by simpa [hxa, h] using hxw) hby).elim
      · exact (one w hwb).symm.trans ((congrArg Subtype.val (by simpa [f, hwb, hzb] using he)).trans (one z hzb))
  · apply Finset.card_le_card_of_injOn π
    · intro w hw
      have hxw := mem_undirectedNeighbors.mp hw
      apply mem_undirectedNeighbors.mpr
      refine ⟨?_, x.val, w, hπx, rfl, hxw⟩
      intro he
      have he' := (collapseVertex_eq_iff hab).1 (hπx.trans he)
      rcases he' with h | h | h
      · exact hloop x.val (h ▸ hxw)
      · exact hxa h.1
      · exact x.property h.1
    · intro w hw z hz he
      have hxw := mem_undirectedNeighbors.mp hw
      have hxz := mem_undirectedNeighbors.mp hz
      rcases (collapseVertex_eq_iff hab).1 he with h | h | h
      · exact h
      · exact (htriangle x.val (h.1 ▸ hxw) (h.2 ▸ hxz)).elim
      · exact (htriangle x.val (h.2 ▸ hxz) (h.1 ▸ hxw)).elim



private theorem exists_small_degree_outside_clique (n : ℕ) :
    ∀ {V : Type*} [Fintype V] [DecidableEq V], Fintype.card V = n →
    ∀ (U : V → V → Prop), (∀ ⦃x y⦄, U x y → U y x) → (∀ x, ¬ U x x) →
      NoK4Minor U → ∀ K : Finset V, K.card ≤ 2 →
      (∀ x ∈ K, ∀ y ∈ K, x ≠ y → U x y) → (∃ v, v ∉ K) →
      ∃ v ∉ K, (undirectedNeighbors U v).card ≤ 2 := by
  classical
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ _ hn U hsym hloop hm K hK hk hedge
    obtain ⟨a, ha⟩ := hedge
    by_cases hsmall : n ≤ 3
    · refine ⟨a, ha, ?_⟩
      have hcard := Finset.card_le_card (show undirectedNeighbors U a ⊆ Finset.univ.erase a by
        intro x hx
        have hax := mem_undirectedNeighbors.mp hx
        exact Finset.mem_erase.mpr ⟨fun h => hloop a (h ▸ hax), Finset.mem_univ _⟩)
      rw [Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, hn] at hcard
      omega
    by_cases hsep : ∃ S : Finset V, S.card ≤ 2 ∧ ¬ ConnectedOutside U S
    · let P (k : ℕ) := ∃ S : Finset V, S.card = k ∧ ¬ ConnectedOutside U S
      have hP : ∃ k, P k := by
        obtain ⟨S, _, hS⟩ := hsep
        exact ⟨S.card, S, rfl, hS⟩
      obtain ⟨S, hScard, hS⟩ := Nat.find_spec hP
      have hS2 : S.card ≤ 2 := by
        obtain ⟨T, hT2, hT⟩ := hsep
        rw [hScard]
        exact (Nat.find_min' hP ⟨T, rfl, hT⟩).trans hT2
      have hmin (x : V) (hx : x ∈ S) : ConnectedOutside U (S.erase x) := by
        by_contra hh
        have hc := Nat.find_min' hP (show P (S.erase x).card from ⟨_, rfl, hh⟩)
        rw [← hScard, Finset.card_erase_of_mem hx] at hc
        have := Finset.card_pos.mpr ⟨x, hx⟩
        omega
      obtain ⟨v, w, hv, hw, hwC, hCK⟩ := choose_separator_side hsym hk hS
      let C := outsideComponent U S v
      let W := {x // x ∈ C ∪ S}
      let J (x y : W) := U x.val y.val ∨ (x ≠ y ∧ x.val ∈ S ∧ y.val ∈ S)
      let L : Finset W := Finset.univ.filter fun x => x.val ∈ S
      have hwW : w ∉ C ∪ S := fun h => (Finset.mem_union.mp h).elim hwC hw
      have hW : Fintype.card W < n := by
        rw [← hn]
        exact Fintype.card_subtype_lt hwW
      have hL (x : W) : x ∈ L ↔ x.val ∈ S := by simp [L]
      have hLcard : L.card ≤ 2 :=
        (Finset.card_le_card_of_injOn Subtype.val (fun x hx => (hL x).1 hx)
          (fun _ _ _ _ h => Subtype.ext h)).trans hS2
      let vW : W := ⟨v, Finset.mem_union_left _ (mem_outsideComponent.mpr ⟨hv, .refl⟩)⟩
      obtain ⟨x, hx, hd⟩ := ih (Fintype.card W) hW rfl J
        (fun {_ _} h => h.elim (fun h' => Or.inl (hsym h'))
          (fun h' => Or.inr ⟨h'.1.symm, h'.2.2, h'.2.1⟩))
        (fun x h => h.elim (hloop x.val) (fun h' => h'.1 rfl))
        (separator_side_minor hsym hm hS2 hw hwC hmin)
        L hLcard (fun x hx y hy hxy => Or.inr ⟨hxy, (hL x).1 hx, (hL y).1 hy⟩)
        ⟨vW, fun h => hv ((hL vW).1 h)⟩
      have hxS : x.val ∉ S := fun h => hx ((hL x).2 h)
      have hxC := (Finset.mem_union.mp x.property).resolve_right hxS
      refine ⟨x.val, Finset.disjoint_left.mp hCK hxC, le_trans ?_ hd⟩
      have hkeep (y : V) (hy : U x.val y) : y ∈ C ∪ S := by
        by_cases hyS : y ∈ S
        · exact Finset.mem_union_right _ hyS
        · exact Finset.mem_union_left _ (outsideComponent_step hxC hyS hy)
      let f (y : ↥(undirectedNeighbors U x.val)) : ↥(undirectedNeighbors J x) :=
        ⟨⟨y.val, hkeep y.val (mem_undirectedNeighbors.mp y.property)⟩,
          mem_undirectedNeighbors.mpr (Or.inl (mem_undirectedNeighbors.mp y.property))⟩
      exact Finset.card_le_card_of_injective (f := f)
        (fun y z h => Subtype.ext (congrArg (fun t => t.val.val) h))
    by_cases htriangle : ∃ a b c, U a b ∧ U a c ∧ U b c
    · obtain ⟨x, y, z, hxy, hxz, hyz⟩ := htriangle
      have hne {u v : V} (h : U u v) : u ≠ v := fun e => hloop u (e ▸ h)
      have hw : ∃ w : V, w ∉ ({x, y, z} : Finset V) := by
        by_contra! h
        have hc := Finset.card_le_card (show Finset.univ ⊆ ({x, y, z} : Finset V) from
          fun w _ => h w)
        rw [Finset.card_univ, hn] at hc
        exact hsmall (hc.trans Finset.card_le_three)
      obtain ⟨w, hw⟩ := hw
      exact (hm (triangle_minor_of_connectedOutside hsym (hne hxy) (hne hxz) (hne hyz)
        hxy hxz hyz hw (fun S hS => by
          by_contra h
          exact hsep ⟨S, hS, h⟩))).elim
    by_contra! hdegrees
    have hb : ∃ b, b ∉ K ∧ U a b := by
      by_contra! hh
      have hc := Finset.card_le_card (show undirectedNeighbors U a ⊆ K from
        fun b hb => by by_contra h; exact hh b h (mem_undirectedNeighbors.mp hb))
      exact (hdegrees a ha).not_ge (hc.trans hK)
    obtain ⟨b, hb, eab⟩ := hb
    have hab : a ≠ b := fun h => hloop a (h ▸ eab)
    have hy : ∃ y, y ≠ a ∧ U b y := by
      by_contra! hh
      have hc := Finset.card_le_card (show undirectedNeighbors U b ⊆ {a} from
        fun y hy => Finset.mem_singleton.mpr (by by_contra h; exact hh y h (mem_undirectedNeighbors.mp hy)))
      exact (hdegrees b hb).not_ge (hc.trans (by simp))
    obtain ⟨y, hay, hby⟩ := hy
    let π := collapseVertex hab
    let W := {z : V // z ≠ b}
    let J := quotientAdj π U
    have hW : Fintype.card W < n := by
      rw [← hn]
      exact Fintype.card_subtype_lt (show ¬ b ≠ b from not_not_intro rfl)
    have hπ (x : W) : π x.val = x := by simp [π, collapseVertex, x.property]
    have hQ (x : W) : x ∈ K.image π ↔ x.val ∈ K := by
      constructor
      · intro hx
        obtain ⟨z, hz, he⟩ := Finset.mem_image.mp hx
        have hz' : z ≠ b := fun h => hb (h ▸ hz)
        have he' : z = x.val := by
          simpa [π, collapseVertex, hz'] using congrArg Subtype.val he
        exact he' ▸ hz
      · intro hx
        exact Finset.mem_image.mpr ⟨x.val, hx, hπ x⟩
    obtain ⟨x, hx, hxdeg⟩ := ih (Fintype.card W) hW rfl J
      (fun {_ _} h => quotientAdj_symm π hsym h) (fun _ h => h.1 rfl)
      (noK4Minor_collapseVertex hsym hm hab eab) (K.image π)
      (Finset.card_image_le.trans hK)
      (fun x hx z hz hne => ⟨hne, x.val, z.val, hπ x, hπ z,
        hk _ ((hQ x).1 hx) _ ((hQ z).1 hz) (fun h => hne (Subtype.ext h))⟩)
      ⟨π a, fun h => ha ((by simpa [hQ, π, collapseVertex, hab] using h : a ∈ K))⟩
    have hc (w : V) (haw : U a w) (hbw : U b w) : False :=
      htriangle ⟨a, b, w, eab, haw, hbw⟩
    have hle := collapse_deg_ge hloop hab (fun w hwa hwb => hc w (hsym hwa) (hsym hwb))
      hc hay hby x
    exact (hdegrees x.val (fun h => hx ((hQ x).2 h))).not_ge (hle.trans hxdeg)

end Degree

/-- Every nonempty finite simple graph without a \(K_4\) minor has a vertex of degree at most two. -/
theorem noK4Minor_exists_deg_le_two {N : ℕ} (hN : 0 < N) {U : Fin N → Fin N → Prop}
    [DecidableRel U] (hsym : ∀ ⦃u v⦄, U u v → U v u) (hloop : ∀ u, ¬ U u u)
    (hminor : NoK4Minor U) :
    ∃ v : Fin N, (Finset.univ.filter (U v)).card ≤ 2 := by
  obtain ⟨v, _, hv⟩ := exists_small_degree_outside_clique N (by simp : Fintype.card (Fin N) = N)
    U hsym hloop hminor ∅ (by simp) (by simp) ⟨⟨0, hN⟩, by simp⟩
  have he : undirectedNeighbors U v = Finset.univ.filter (U v) := by
    ext w
    simp [mem_undirectedNeighbors]
  exact ⟨v, he ▸ hv⟩



theorem G_n5_hasK4Minor : HasK4Minor (underlyingUndir G_n5) := by
  let B : Fin 4 → Finset (Fin 5) := ![{0}, {1}, {2, 4}, {3}]
  let : DecidableRel (underlyingUndir G_n5) := fun u v =>
    inferInstanceAs (Decidable (u ≠ v ∧ (G_n5 u v ∨ G_n5 v u)))
  refine ⟨B, ?_, ?_, ?_, ?_⟩
  · decide +revert
  · change ∀ i j, i ≠ j → Disjoint (B i) (B j)
    decide +revert
  · intro i u hu v hv
    fin_cases i <;> fin_cases u <;> fin_cases v <;>
      first | exact ReflTransGen.refl | contradiction |
        exact ReflTransGen.single ⟨hu, hv, by decide⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> first | contradiction | decide


section BalancedRates

noncomputable section

variable {N : ℕ} {G : Fin N → Fin N → Prop} [DecidableRel G]
variable {q : Fin N → Fin N → ℝ}

private theorem exists_positive_tree {r : Fin N} (hq : ∀ u v, 0 ≤ q u v)
    (hr : 0 < treeSum G q r) :
    ∃ T : RootedTree G r, ∀ v, v ≠ r → 0 < q v (T.parent v) := by
  have hex : ∃ T : RootedTree G r, 0 < treeWeight q T := by
    by_contra! h
    exact hr.not_ge (Finset.sum_nonpos fun T _ => h T)
  obtain ⟨T, hT⟩ := hex
  refine ⟨T, fun v hv => lt_of_le_of_ne (hq _ _) ?_⟩
  intro he
  exact hT.ne' (Finset.prod_eq_zero
    (Finset.mem_erase.mpr ⟨hv, Finset.mem_univ _⟩) he.symm)

private theorem stationary_constant_on_positive_arcs
    (hq : ∀ u v, 0 ≤ q u v) (hb : ∀ u, ∑ v, q u v = ∑ v, q v u)
    (t : Fin N → ℝ) (ht : ∀ v, ∑ u, q u v * t u = (∑ u, q v u) * t v) :
    ∀ u v, 0 < q u v → t u = t v := by
  let total := ∑ v, (∑ u, q v u) * t v ^ 2
  have hout : (∑ u, ∑ v, q u v * t u ^ 2) = total := by
    simp only [← Finset.sum_mul, total]
  have hin : (∑ u, ∑ v, q u v * t v ^ 2) = total := by
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, total, ← hb]
  have hcross : (∑ u, ∑ v, q u v * t u * t v) = total := by
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, ht]
    simp [total, pow_two, mul_assoc]
  have henergy : ∑ u, ∑ v, q u v * (t u - t v) ^ 2 = 0 := by
    calc
      _ = (∑ u, ∑ v, q u v * t u ^ 2) +
          (∑ u, ∑ v, q u v * t v ^ 2) -
          2 * (∑ u, ∑ v, q u v * t u * t v) := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro u _
        apply Finset.sum_congr rfl
        intro v _
        ring
      _ = 0 := by rw [hout, hin, hcross]; ring
  have hn (u v : Fin N) : 0 ≤ q u v * (t u - t v) ^ 2 :=
    mul_nonneg (hq u v) (sq_nonneg _)
  have hz := (Finset.sum_eq_zero_iff_of_nonneg
    (fun u _ => Finset.sum_nonneg fun v _ => hn u v)).mp henergy
  intro u v huv
  have hz' := (Finset.sum_eq_zero_iff_of_nonneg (fun v _ => hn u v)).mp
    (hz u (Finset.mem_univ u)) v (Finset.mem_univ v)
  rcases mul_eq_zero.mp hz' with h | h
  · exact (huv.ne' h).elim
  · exact sub_eq_zero.mp (by rwa [pow_two, mul_self_eq_zero] at h)

private theorem balanced_treeSum_eq (hq : ∀ u v, 0 ≤ q u v)
    (hs : ∀ u v, ¬ G u v → q u v = 0) (hb : ∀ u, ∑ v, q u v = ∑ v, q v u)
    {r : Fin N} (hr : 0 < treeSum G q r) (u : Fin N) :
    treeSum G q u = treeSum G q r := by
  let t := treeSum G q
  have hflux (x y : Fin N) : balFlux G q x y = t x * q x y := by
    by_cases he : G x y
    · simp [balFlux, he, t]
    · simp [balFlux, he, hs x y he]
  have hstat (x : Fin N) : (∑ y, q y x * t y) = (∑ y, q x y) * t x := by
    simpa only [hflux, mul_comm (t _), ← Finset.sum_mul] using balFlux_stationary G q x
  have he := stationary_constant_on_positive_arcs hq hb t hstat
  obtain ⟨T, hT⟩ := exists_positive_tree hq hr
  have hparent (x : Fin N) : t x = t (T.parent x) := by
    by_cases hx : x = r
    · subst x
      rw [T.root_fixed]
    · exact he x _ (hT x hx)
  have hi (k : ℕ) : t u = t ((T.parent^[k]) u) := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply']; exact ih.trans (hparent _)
  simpa only [T.reaches_root] using hi N

/-- Multiplying rates by a positive factor at each source leaves the row marginals unchanged. -/
private theorem P_mat_mul_source (W : Fin N → Fin N → ℝ) (s : Fin N → ℝ)
    (hs : ∀ u, 0 < s u) (r : Fin N) (e : Fin N × Fin N) :
    P_mat G (fun u v => s u * W u v) r e = P_mat G W r e := by
  let k := ∏ u ∈ Finset.univ.erase r, s u
  have hw (T : RootedTree G r) :
      treeWeight (fun u v => s u * W u v) T = k * treeWeight W T := by
    simp [k, treeWeight, Finset.prod_mul_distrib]
  have hnum (T : RootedTree G r) :
      (if T.usesEdge e then treeWeight (fun u v => s u * W u v) T else 0) =
        k * (if T.usesEdge e then treeWeight W T else 0) := by
    split <;> simp_all
  unfold P_mat
  simp_rw [hnum]
  simp only [treeSum, hw, ← Finset.mul_sum]
  have hk : 0 < k := Finset.prod_pos fun u _ => hs u
  exact mul_div_mul_left _ _ hk.ne'

private theorem P_mat_congr_on_arcs (W V : Fin N → Fin N → ℝ)
    (h : ∀ x y, G x y → W x y = V x y) (r : Fin N) (e : Fin N × Fin N) :
    P_mat G W r e = P_mat G V r e := by
  have hw (T : RootedTree G r) : treeWeight W T = treeWeight V T := by
    apply Finset.prod_congr rfl
    intro x hx
    exact h x _ (T.valid_edge x (Finset.mem_erase.mp hx).1)
  simp [P_mat, treeSum, hw]

theorem P_mat_balFlux (W : Fin N → Fin N → ℝ)
    (hW : ∀ r, 0 < treeSum G W r) (r : Fin N) (e : Fin N × Fin N) :
    P_mat G (balFlux G W) r e = P_mat G W r e := by
  calc
    _ = P_mat G (fun x y => treeSum G W x * W x y) r e :=
      P_mat_congr_on_arcs _ _ (fun x y h => by simp [balFlux, h]) r e
    _ = _ := P_mat_mul_source W (treeSum G W) hW r e

private theorem balancedFlux_exists_suppressible (hN : 1 < N)
    (hloop : ∀ u, ¬ G u u) (hminor : NoK4Minor (underlyingUndir G))
    (hq : ∀ u v, 0 ≤ q u v) (hs : ∀ u v, ¬ G u v → q u v = 0)
    (hb : ∀ u, ∑ v, q u v = ∑ v, q v u)
    (hor : ∀ u v, 0 < q u v → ¬ 0 < q v u)
    {r : Fin N} (hr : 0 < treeSum G q r) :
    ∃ a v b, a ≠ b ∧ a ≠ v ∧ b ≠ v ∧ 0 < q a v ∧ q a v = q v b ∧
      (∀ x, 0 < q x v → x = a) ∧ (∀ x, 0 < q v x → x = b) := by
  classical
  let H (u v : Fin N) := 0 < q u v
  have hHG (u v : Fin N) (h : H u v) : G u v := by
    by_contra hnot
    exact h.ne' (hs u v hnot)
  have hHloop (x : Fin N) : ¬ H x x := fun h => hloop x (hHG x x h)
  have hOut (v : Fin N) : ∃ b, H v b := by
    have : Nontrivial (Fin N) := Fintype.one_lt_card_iff_nontrivial.mp (by simpa using hN)
    obtain ⟨w, hw⟩ := exists_ne v
    obtain ⟨T, hT⟩ := exists_positive_tree hq (by rwa [balanced_treeSum_eq hq hs hb hr w])
    exact ⟨T.parent v, hT v hw.symm⟩
  have hIn (v : Fin N) : ∃ a, H a v := by
    obtain ⟨b, hb'⟩ := hOut v
    have hpos : 0 < ∑ x, q v x :=
      hb'.trans_le (Finset.single_le_sum (fun x _ => hq v x) (Finset.mem_univ b))
    rw [hb v] at hpos
    by_contra! h
    exact hpos.not_ge (Finset.sum_nonpos fun x _ => le_of_not_gt (h x))
  have hmH : NoK4Minor (underlyingUndir H) :=
    noK4Minor_of_subgraph hminor fun x y h => ⟨h.1,
      h.2.elim (fun e => Or.inl (hHG x y e)) (fun e => Or.inr (hHG y x e))⟩
  obtain ⟨v, hv⟩ := noK4Minor_exists_deg_le_two (by omega)
    (U := underlyingUndir H) (fun {_ _} h => ⟨h.1.symm, h.2.symm⟩) (fun _ h => h.1 rfl) hmH
  obtain ⟨a, hav⟩ := hIn v
  obtain ⟨b, hvb⟩ := hOut v
  have hav' : a ≠ v := fun h => hHloop v (h ▸ hav)
  have hbv : b ≠ v := fun h => hHloop v (h ▸ hvb)
  have hab : a ≠ b := fun h => hor a v hav (h ▸ hvb)
  let neigh := Finset.univ.filter (underlyingUndir H v)
  have hpair : ({a, b} : Finset (Fin N)) = neigh :=
    Finset.eq_of_subset_of_card_le (by
      intro x hx
      rw [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hav'.symm, Or.inr hav⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbv.symm, Or.inl hvb⟩)
      (by simpa [Finset.card_pair hab] using hv)
  have hInUnique (x : Fin N) (hx : H x v) : x = a := by
    have hxv : v ≠ x := fun h => hHloop v (h ▸ hx)
    have hm : x ∈ neigh := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxv, Or.inr hx⟩
    rw [← hpair, Finset.mem_insert, Finset.mem_singleton] at hm
    exact hm.resolve_right fun he => hor v b hvb (he ▸ hx)
  have hOutUnique (x : Fin N) (hx : H v x) : x = b := by
    have hxv : v ≠ x := fun h => hHloop v (h ▸ hx)
    have hm : x ∈ neigh := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxv, Or.inl hx⟩
    rw [← hpair, Finset.mem_insert, Finset.mem_singleton] at hm
    exact hm.resolve_left fun he => hor a v hav (he ▸ hx)
  have hin : ∑ x, q x v = q a v :=
    Finset.sum_eq_single a
      (fun x _ hx => le_antisymm (le_of_not_gt fun hp => hx (hInUnique x hp)) (hq x v))
      (fun hn => (hn (Finset.mem_univ a)).elim)
  have hout : ∑ x, q v x = q v b :=
    Finset.sum_eq_single b
      (fun x _ hx => le_antisymm (le_of_not_gt fun hp => hx (hOutUnique x hp)) (hq v x))
      (fun hn => (hn (Finset.mem_univ b)).elim)
  exact ⟨a, v, b, hab, hav', hbv, hav, hin.symm.trans ((hb v).symm.trans hout),
    hInUnique, hOutUnique⟩

end
end BalancedRates

section TreeReduction

noncomputable section

variable {N : ℕ} {G : Fin N → Fin N → Prop} {q : Fin N → Fin N → ℝ}

private abbrev ContractedChannel {K : ℕ} (π : Fin N → Fin K) (q : Fin N → Fin N → ℝ) :=
  {e : Fin N × Fin N // 0 < q e.1 e.2 ∧ π e.1 ≠ π e.2}

private def contractedDigraph {K : ℕ} (π : Fin N → Fin K) (q : Fin N → Fin N → ℝ) :
    MultiDigraph K (ContractedChannel π q) where
  src c := π c.val.1
  tgt c := π c.val.2
  loopless c := c.property.2

private def contractedRates {K : ℕ} {π : Fin N → Fin K} {q : Fin N → Fin N → ℝ}
    (c : ContractedChannel π q) : ℝ := q c.val.1 c.val.2

private theorem aggRate_contractedDigraph {K : ℕ} (π : Fin N → Fin K)
    (hq : ∀ u v, 0 ≤ q u v) (a b : Fin K) :
    (contractedDigraph π q).aggRate contractedRates a b =
      ∑ e : Fin N × Fin N, if π e.1 = a ∧ π e.2 = b ∧ a ≠ b then q e.1 e.2 else 0 := by
  classical
  unfold MultiDigraph.aggRate MultiDigraph.channels
  rw [Finset.sum_filter]
  change (∑ c : ContractedChannel π q,
    if π c.val.1 = a ∧ π c.val.2 = b then q c.val.1 c.val.2 else 0) = _
  rw [← Finset.sum_subtype (Finset.univ.filter
    (fun e : Fin N × Fin N => 0 < q e.1 e.2 ∧ π e.1 ≠ π e.2)) (by
      simp) (fun e =>
      if π e.1 = a ∧ π e.2 = b then q e.1 e.2 else 0)]
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro e _
  by_cases he : π e.1 = a ∧ π e.2 = b
  · by_cases hab : a = b
    · simp [he, hab]
    · by_cases hq' : 0 < q e.1 e.2
      · simp [he, hq', hab]
      · have hz : q e.1 e.2 = 0 := le_antisymm (le_of_not_gt hq') (hq _ _)
        simp [hz]
  · simp [he, show ¬ (π e.1 = a ∧ π e.2 = b ∧ a ≠ b) from fun h => he ⟨h.1, h.2.1⟩]

private theorem contractedDigraph_balanced {K : ℕ} (π : Fin N → Fin K)
    (hq : ∀ u v, 0 ≤ q u v) (hb : ∀ u, ∑ v, q u v = ∑ v, q v u) (a : Fin K) :
    (∑ b, (contractedDigraph π q).aggRate contractedRates a b) =
      ∑ b, (contractedDigraph π q).aggRate contractedRates b a := by
  classical
  simp only [aggRate_contractedDigraph π hq]
  rw [Finset.sum_comm (f := fun b (e : Fin N × Fin N) =>
    if π e.1 = a ∧ π e.2 = b ∧ a ≠ b then q e.1 e.2 else 0),
    Finset.sum_comm (f := fun b (e : Fin N × Fin N) =>
      if π e.1 = b ∧ π e.2 = a ∧ b ≠ a then q e.1 e.2 else 0)]
  have hout (e : Fin N × Fin N) :
      (∑ b : Fin K, if π e.1 = a ∧ π e.2 = b ∧ a ≠ b then q e.1 e.2 else 0) =
        if π e.1 = a ∧ π e.2 ≠ a then q e.1 e.2 else 0 := by
    rw [Finset.sum_eq_single (π e.2)]
    · simp [ne_comm]
    · intro b _ hb
      simp [Ne.symm hb]
    · simp
  have hin (e : Fin N × Fin N) :
      (∑ b : Fin K, if π e.1 = b ∧ π e.2 = a ∧ b ≠ a then q e.1 e.2 else 0) =
        if π e.2 = a ∧ π e.1 ≠ a then q e.1 e.2 else 0 := by
    rw [Finset.sum_eq_single (π e.1)]
    · simp
    · intro b _ hb
      simp [Ne.symm hb]
    · simp
  simp only [hout, hin, Fintype.sum_prod_type]
  have hcutout (u v : Fin N) :
      (if π u = a ∧ π v ≠ a then q u v else 0) =
        (if π u = a then q u v else 0) - (if π u = a ∧ π v = a then q u v else 0) := by
    by_cases hu : π u = a <;> by_cases hv : π v = a <;> simp [hu, hv]
  have hcutin (u v : Fin N) :
      (if π v = a ∧ π u ≠ a then q u v else 0) =
        (if π v = a then q u v else 0) - (if π u = a ∧ π v = a then q u v else 0) := by
    by_cases hu : π u = a <;> by_cases hv : π v = a <;> simp [hu, hv]
  simp only [hcutout, hcutin, Finset.sum_sub_distrib, sub_left_inj]
  rw [Finset.sum_comm (f := fun u v : Fin N => if π v = a then q u v else 0)]
  apply Finset.sum_congr rfl
  intro u _
  by_cases hu : π u = a <;> simp [hu, hb u]

private theorem contractedDigraph_noK4Minor {K : ℕ} (π : Fin N → Fin K)
    (hminor : NoK4Minor (underlyingUndir G)) (hs : ∀ u v, ¬ G u v → q u v = 0)
    (hsurj : Function.Surjective π) (hfiber : ∀ x u v, π u = x → π v = x →
      InducedReachable (underlyingUndir G) {z | π z = x} u v) :
    NoK4Minor (underlyingUndir (contractedDigraph π q).underlying) := by
  apply noK4Minor_of_contract hminor π hsurj hfiber
  intro a b hab
  rcases hab.2 with ⟨c, ha, hb⟩ | ⟨c, hb, ha⟩
  · refine ⟨c.val.1, c.val.2, ha, hb, ?_, Or.inl ?_⟩
    · intro h
      exact c.property.2 (congrArg π h)
    · by_contra h
      exact c.property.1.ne' (hs _ _ h)
  · refine ⟨c.val.2, c.val.1, ha, hb, ?_, Or.inr ?_⟩
    · intro h
      exact c.property.2 (congrArg π h.symm)
    · by_contra h
      exact c.property.1.ne' (hs _ _ h)

private theorem contractedEdge_pos_of_support {K : ℕ} {π : Fin N → Fin K}
    (hs : ∀ u v, ¬ G u v → q u v = 0) (c : ContractedChannel π q) : G c.val.1 c.val.2 :=
  Classical.byContradiction fun h => c.property.1.ne' (hs _ _ h)

private structure PairFiber {K : ℕ} (π : Fin N → Fin K) (a b : Fin N) : Prop where
  surj : Function.Surjective π
  distinct : a ≠ b
  same : π a = π b
  cases : ∀ ⦃x y⦄, π x = π y → x = y ∨ (x = a ∧ y = b) ∨ (x = b ∧ y = a)

section TreeContraction

variable {K : ℕ} {π : Fin N → Fin K} {a b r : Fin N}

private def contractionMark (π : Fin N → Fin K) (T : RootedTree G r) (x : Fin N) : Prop :=
  x = r ∨ π (T.parent x) ≠ π x

private theorem exists_contractionMark (T : RootedTree G r) (hπ : Function.Surjective π)
    (i : Fin K) : ∃ x, π x = i ∧ contractionMark π T x := by
  obtain ⟨x, hx⟩ := hπ i
  have go (k : ℕ) (y : Fin N) (hy : π y = i) (he : (T.parent^[k]) y = r) :
      ∃ x, π x = i ∧ contractionMark π T x := by
    induction k generalizing y with
    | zero => exact ⟨y, hy, Or.inl he⟩
    | succ k ih =>
      by_cases h : π (T.parent y) = π y
      · exact ih _ (h.trans hy) (by simpa only [Function.iterate_succ_apply] using he)
      · exact ⟨y, hy, Or.inr h⟩
  exact go N x hx (T.reaches_root x)

private theorem contractionMark_unique (hπ : PairFiber π a b) (hl : ∀ x, ¬ G x x)
    (T : RootedTree G r) (hT : ∃ x, x ≠ r ∧ π (T.parent x) = π x) :
    ∀ ⦃x y⦄, π x = π y → contractionMark π T x → contractionMark π T y → x = y := by
  obtain ⟨z, hz, hp⟩ := hT
  have hzm : ¬ contractionMark π T z := fun h => h.elim hz (fun h => h hp)
  have hzab : z = a ∨ z = b := by
    rcases hπ.cases hp.symm with he | he | he
    · exact (hl z (by simpa only [← he] using T.valid_edge z hz)).elim
    · exact Or.inl he.1
    · exact Or.inr he.1
  intro x y hxy hx hy
  rcases hπ.cases hxy with he | he | he
  · exact he
  · exact (hzab.elim (fun h => hzm (he.1.trans h.symm ▸ hx))
      (fun h => hzm (he.2.trans h.symm ▸ hy))).elim
  · exact (hzab.elim (fun h => hzm (he.2.trans h.symm ▸ hy))
      (fun h => hzm (he.1.trans h.symm ▸ hx))).elim

private def expansionExit (T : MultiRootedTree (contractedDigraph π q) (π r)) (i : Fin K) :
    Fin N :=
  if hi : i = π r then r else (T.outChan ⟨i, hi⟩).val.1

private theorem expansionExit_project (T : MultiRootedTree (contractedDigraph π q) (π r))
    (i : Fin K) : π (expansionExit T i) = i := by
  by_cases hi : i = π r
  · simp [expansionExit, hi]
  · exact (congrArg π (dite_eq_right hi)).trans (T.src_outChan ⟨i, hi⟩)

private def expansionParent (T : MultiRootedTree (contractedDigraph π q) (π r))
    (x : Fin N) : Fin N :=
  if x = expansionExit T (π x) then
    if hi : π x = π r then r else (T.outChan ⟨π x, hi⟩).val.2
  else expansionExit T (π x)

private theorem expansionParent_at_exit
    (T : MultiRootedTree (contractedDigraph π q) (π r)) (i : Fin K) (hi : i ≠ π r) :
    expansionParent T (expansionExit T i) = (T.outChan ⟨i, hi⟩).val.2 := by
  unfold expansionParent
  have he := expansionExit_project T i
  split
  · split
    · next h => exact (hi (he.symm.trans h)).elim
    · rename_i h
      have hh : (⟨π (expansionExit T i), h⟩ : {i // i ≠ π r}) = ⟨i, hi⟩ := Subtype.ext he
      exact congrArg (fun j => (T.outChan j).val.2) hh
  · next h => exact (h (by rw [he])).elim

private def expandContractedTree (hπ : PairFiber π a b) (hab : G a b) (hba : G b a)
    (hs : ∀ u v, ¬ G u v → q u v = 0)
    (T : MultiRootedTree (contractedDigraph π q) (π r)) : RootedTree G r := by
  let p := expansionParent T
  have hr : p r = r := by simp [p, expansionParent, expansionExit]
  have hexRoot : expansionExit T (π r) = r := by simp [expansionExit]
  have hLocal (x : Fin N) : ∃ k, (p^[k]) x = expansionExit T (π x) := by
    by_cases h : x = expansionExit T (π x)
    · exact ⟨0, h⟩
    · exact ⟨1, by simp [p, expansionParent, h]⟩
  refine ⟨p, hr, ?_, fun x => iterate_eq_fixed_of_exists hr ?_⟩
  · intro x hxr
    by_cases hx : x = expansionExit T (π x)
    · have hi : π x ≠ π r := by
        intro h
        exact hxr (hx.trans ((congrArg (expansionExit T) h).trans hexRoot))
      have he : (T.outChan ⟨π x, hi⟩).val.1 = x := by
        simpa only [expansionExit, dite_eq_right hi] using hx.symm
      simpa only [p, expansionParent, ite_eq_left hx, dite_eq_right hi, he] using
        contractedEdge_pos_of_support hs (T.outChan ⟨π x, hi⟩)
    · have he := hπ.cases (expansionExit_project T (π x)).symm
      rcases he with h | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · exact (hx h).elim
      · rw [show p x = expansionExit T (π x) from ite_eq_right hx, h₂, h₁]
        exact hab
      · rw [show p x = expansionExit T (π x) from ite_eq_right hx, h₂, h₁]
        exact hba
  · have go (k : ℕ) (y : Fin N) (h : (T.toRootedTree.parent^[k]) (π y) = π r) :
        ∃ j, (p^[j]) y = r := by
      obtain ⟨j, hj⟩ := hLocal y
      induction k generalizing y j with
      | zero => exact ⟨j, hj.trans ((congrArg (expansionExit T) h).trans hexRoot)⟩
      | succ k ih =>
        by_cases hy : π y = π r
        · exact ⟨j, hj.trans ((congrArg (expansionExit T) hy).trans hexRoot)⟩
        let z := (T.outChan ⟨π y, hy⟩).val.2
        have hz : π z = T.toRootedTree.parent (π y) := T.tgt_outChan ⟨π y, hy⟩
        obtain ⟨l, hl⟩ := hLocal z
        obtain ⟨m, hm⟩ := ih z (by
          simpa only [hz, ← Function.iterate_succ_apply] using h) l hl
        exact ⟨m + (j + 1), by
          rw [Function.iterate_add_apply, Function.iterate_succ_apply', hj]
          rw [show p (expansionExit T (π y)) = z from expansionParent_at_exit T (π y) hy, hm]⟩
    exact go K x (T.toRootedTree.reaches_root (π x))

private theorem expansionMark_iff (hπ : PairFiber π a b) (hab : G a b) (hba : G b a)
    (hs : ∀ u v, ¬ G u v → q u v = 0) (T : MultiRootedTree (contractedDigraph π q) (π r))
    (x : Fin N) :
    contractionMark π (expandContractedTree hπ hab hba hs T) x ↔
      x = expansionExit T (π x) := by
  change (x = r ∨ π (expansionParent T x) ≠ π x) ↔ _
  by_cases hx : x = expansionExit T (π x)
  · refine ⟨fun _ => hx, fun _ => ?_⟩
    by_cases hi : π x = π r
    · exact Or.inl (hx.trans ((congrArg (expansionExit T) hi).trans (by simp [expansionExit])))
    · apply Or.inr
      have he := ((contractedDigraph π q).loopless (T.outChan ⟨π x, hi⟩)).symm
      rw [T.src_outChan] at he
      change π (T.outChan ⟨π x, hi⟩).val.2 ≠ π x at he
      simpa only [expansionParent, ite_eq_left hx, dite_eq_right hi] using he
  · have hxr : x ≠ r := fun h => hx (by simp [h, expansionExit])
    simp [hx, hxr, expansionParent, expansionExit_project]

private theorem expansion_has_innerArc (hπ : PairFiber π a b) (hab : G a b) (hba : G b a)
    (hs : ∀ u v, ¬ G u v → q u v = 0) (T : MultiRootedTree (contractedDigraph π q) (π r)) :
    ∃ x, x ≠ r ∧ π ((expandContractedTree hπ hab hba hs T).parent x) = π x := by
  let U := expandContractedTree hπ hab hba hs T
  have hex : ∃ x, x ≠ expansionExit T (π x) := by
    by_cases h : a = expansionExit T (π a)
    · refine ⟨b, fun h' => hπ.distinct ?_⟩
      rw [← hπ.same] at h'
      exact h.trans h'.symm
    · exact ⟨a, h⟩
  obtain ⟨x, hx⟩ := hex
  have hn : ¬ contractionMark π U x := fun hm => hx ((expansionMark_iff hπ hab hba hs T x).1 hm)
  exact ⟨x, fun h => hn (Or.inl h), Classical.byContradiction fun h => hn (Or.inr h)⟩

private def compressionExit (hπ : Function.Surjective π) (T : RootedTree G r) (i : Fin K) :
    Fin N := (exists_contractionMark T hπ i).choose

private theorem compressionExit_spec (hπ : Function.Surjective π) (T : RootedTree G r)
    (i : Fin K) : π (compressionExit hπ T i) = i ∧ contractionMark π T (compressionExit hπ T i) :=
  (exists_contractionMark T hπ i).choose_spec

private theorem compressionExit_eq_iff (hπ : PairFiber π a b)
    (hl : ∀ x, ¬ G x x) (T : RootedTree G r)
    (hT : ∃ x, x ≠ r ∧ π (T.parent x) = π x) (x : Fin N) :
    contractionMark π T x ↔ x = compressionExit hπ.surj T (π x) := by
  constructor
  · intro hx
    have he := compressionExit_spec hπ.surj T (π x)
    exact contractionMark_unique hπ hl T hT he.1.symm hx he.2
  · intro h
    exact h ▸ (compressionExit_spec hπ.surj T (π x)).2

private def compressionChannel (hπ : Function.Surjective π)
    (hq : ∀ u v, G u v → π u ≠ π v → 0 < q u v) (T : RootedTree G r) (i : {i : Fin K // i ≠ π r}) :
    ContractedChannel π q := by
  let x := compressionExit hπ T i.val
  have he := compressionExit_spec hπ T i.val
  have hxr : x ≠ r := fun h => i.property (he.1.symm.trans (congrArg π h))
  exact ⟨(x, T.parent x), hq x _ (T.valid_edge x hxr) (he.2.resolve_left hxr).symm, (he.2.resolve_left hxr).symm⟩

private def compressContractedTree (hπ : PairFiber π a b) (hl : ∀ x, ¬ G x x)
    (hq : ∀ u v, G u v → π u ≠ π v → 0 < q u v) (T : RootedTree G r)
    (hT : ∃ x, x ≠ r ∧ π (T.parent x) = π x) :
    MultiRootedTree (contractedDigraph π q) (π r) := by
  let exit := compressionExit hπ.surj T
  let p (i : Fin K) := π (T.parent (exit i))
  have hr : exit (π r) = r := ((compressionExit_eq_iff hπ hl T hT r).1 (Or.inl rfl)).symm
  have hp : p (π r) = π r := by simp [p, hr, T.root_fixed]
  let chan := compressionChannel hπ.surj hq T
  have he (i : {i : Fin K // i ≠ π r}) : (contractedDigraph π q).src (chan i) = i.val :=
    (compressionExit_spec hπ.surj T i.val).1
  refine ⟨⟨p, hp, fun i hi => ⟨chan ⟨i, hi⟩, he ⟨i, hi⟩, rfl⟩,
    fun i => iterate_eq_fixed_of_exists hp ?_⟩, fun i => ⟨chan i, MultiDigraph.mem_channels.mpr
      ⟨he i, rfl⟩⟩⟩
  have go (k : ℕ) (x : Fin N) (hx : (T.parent^[k]) x = r) : ∃ l, (p^[l]) (π x) = π r := by
    induction k generalizing x with
    | zero => exact ⟨0, congrArg π hx⟩
    | succ k ih =>
      obtain ⟨l, hl'⟩ := ih (T.parent x) (by simpa only [Function.iterate_succ_apply] using hx)
      by_cases h : π (T.parent x) = π x
      · exact ⟨l, h ▸ hl'⟩
      · have hm : x = exit (π x) := (compressionExit_eq_iff hπ hl T hT x).1 (Or.inr h)
        have hstep : p (π x) = π (T.parent x) := congrArg (fun y => π (T.parent y)) hm.symm
        exact ⟨l + 1, by rw [Function.iterate_succ_apply, hstep, hl']⟩
  obtain ⟨l, hl'⟩ := go N (exit i) (T.reaches_root _)
  exact ⟨l, (compressionExit_spec hπ.surj T i).1 ▸ hl'⟩

private theorem compress_outChan_val (hπ : PairFiber π a b) (hl : ∀ x, ¬ G x x)
    (hq : ∀ u v, G u v → π u ≠ π v → 0 < q u v) (T : RootedTree G r)
    (hT : ∃ x, x ≠ r ∧ π (T.parent x) = π x) (i : {i : Fin K // i ≠ π r}) :
    ((compressContractedTree hπ hl hq T hT).outChan i).val =
      (compressionExit hπ.surj T i.val, T.parent (compressionExit hπ.surj T i.val)) := rfl

private theorem contraction_expand_compress (hπ : PairFiber π a b) (hab : G a b) (hba : G b a)
    (hl : ∀ x, ¬ G x x) (hq : ∀ u v, G u v → π u ≠ π v → 0 < q u v)
    (hs : ∀ u v, ¬ G u v → q u v = 0)
    (T : RootedTree G r) (hT : ∃ x, x ≠ r ∧ π (T.parent x) = π x) :
    expandContractedTree hπ hab hba hs (compressContractedTree hπ hl hq T hT) = T := by
  let U := compressContractedTree hπ hl hq T hT
  let exit := compressionExit hπ.surj T
  have hExit (i : Fin K) : expansionExit U i = exit i := by
    by_cases hi : i = π r
    · subst i
      rw [expansionExit, dite_eq_left (show π r = π r from rfl)]
      exact (compressionExit_eq_iff hπ hl T hT r).1 (Or.inl rfl)
    · rw [expansionExit, dite_eq_right hi]
      rfl
  apply RootedTree.ext
  funext x
  change expansionParent U x = T.parent x
  by_cases hx : x = exit (π x)
  · have hx' : x = expansionExit U (π x) := hx.trans (hExit _).symm
    by_cases hi : π x = π r
    · have hroot : x = r := hx'.trans (by simp [expansionExit, hi])
      subst x
      rw [T.root_fixed]
      simp [expansionParent, expansionExit]
    · rw [expansionParent, ite_eq_left hx', dite_eq_right hi]
      change T.parent (exit (π x)) = T.parent x
      exact congrArg T.parent hx.symm
  · have hx' : x ≠ expansionExit U (π x) := fun h => hx (h.trans (hExit _))
    rw [expansionParent, ite_eq_right hx', hExit]
    have hm : ¬ contractionMark π T x := fun h => hx ((compressionExit_eq_iff hπ hl T hT x).1 h)
    have hxr : x ≠ r := fun h => hm (Or.inl h)
    have hp : π (T.parent x) = π x := Classical.byContradiction fun h => hm (Or.inr h)
    have hpx : x ≠ T.parent x := fun h =>
      hl x (by simpa only [← h] using T.valid_edge x hxr)
    have he := (compressionExit_spec hπ.surj T (π x)).1
    rcases hπ.cases hp.symm with hp' | hp' | hp'
    · exact (hpx hp').elim
    · rcases hπ.cases he.symm with h | h | h
      · exact (hx h).elim
      · exact h.2.trans hp'.2.symm
      · exact (hπ.distinct (hp'.1.symm.trans h.1)).elim
    · rcases hπ.cases he.symm with h | h | h
      · exact (hx h).elim
      · exact (hπ.distinct (h.1.symm.trans hp'.1)).elim
      · exact h.2.trans hp'.2.symm

private theorem contraction_compress_expand (hπ : PairFiber π a b) (hab : G a b) (hba : G b a)
    (hl : ∀ x, ¬ G x x) (hq : ∀ u v, G u v → π u ≠ π v → 0 < q u v)
    (hs : ∀ u v, ¬ G u v → q u v = 0)
    (T : MultiRootedTree (contractedDigraph π q) (π r)) :
    compressContractedTree hπ hl hq (expandContractedTree hπ hab hba hs T)
      (expansion_has_innerArc hπ hab hba hs T) = T := by
  let U := expandContractedTree hπ hab hba hs T
  have hInner := expansion_has_innerArc hπ hab hba hs T
  apply MultiRootedTree.ext
  intro i
  have hπi := expansionExit_project T i.val
  have hmark : contractionMark π U (expansionExit T i.val) :=
    (expansionMark_iff hπ hab hba hs T _).2 (by rw [hπi])
  have he : expansionExit T i.val = compressionExit hπ.surj U i.val :=
    (compressionExit_eq_iff hπ hl U hInner _).1 hmark |>.trans
      (congrArg (compressionExit hπ.surj U) hπi)
  apply Subtype.ext
  rw [compress_outChan_val, ← he]
  apply Prod.ext
  · exact dite_eq_right i.property
  · exact expansionParent_at_exit T i.val i.property

private def contractionTreeEquiv (hπ : PairFiber π a b) (hab : G a b) (hba : G b a)
    (hl : ∀ x, ¬ G x x) (hq : ∀ u v, G u v → π u ≠ π v → 0 < q u v)
    (hs : ∀ u v, ¬ G u v → q u v = 0) :
    MultiRootedTree (contractedDigraph π q) (π r) ≃
      {T : RootedTree G r // ∃ x, x ≠ r ∧ π (T.parent x) = π x} where
  toFun T := ⟨expandContractedTree hπ hab hba hs T, expansion_has_innerArc hπ hab hba hs T⟩
  invFun T := compressContractedTree hπ hl hq T.val T.property
  left_inv := contraction_compress_expand hπ hab hba hl hq hs
  right_inv T := Subtype.ext (contraction_expand_compress hπ hab hba hl hq hs T.val T.property)

private theorem contraction_innerTail_unique (hπ : PairFiber π a b) (hl : ∀ x, ¬ G x x)
    (T : RootedTree G r) {x y : Fin N}
    (hx : x ≠ r ∧ π (T.parent x) = π x) (hy : y ≠ r ∧ π (T.parent y) = π y) :
    x = y := by
  have hpair (z : Fin N) (hz : z ≠ r ∧ π (T.parent z) = π z) : z = a ∨ z = b := by
    rcases hπ.cases hz.2.symm with h | h | h
    · exact (hl z (by simpa only [← h] using T.valid_edge z hz.1)).elim
    · exact Or.inl h.1
    · exact Or.inr h.1
  by_contra hne
  have hab : (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
    rcases hpair x hx with h | h <;> rcases hpair y hy with h' | h'
    · exact (hne (h.trans h'.symm)).elim
    · exact Or.inl ⟨h, h'⟩
    · exact Or.inr ⟨h, h'⟩
    · exact (hne (h.trans h'.symm)).elim
  have hpx : π x = π a := (hpair x hx).elim (fun e => congrArg π e)
    (fun e => (congrArg π e).trans hπ.same.symm)
  obtain ⟨z, hz, hm⟩ := exists_contractionMark T hπ.surj (π a)
  rcases hπ.cases (hz.trans hpx.symm) with h | h | h
  · exact hm.elim (fun h' => hx.1 (h.symm.trans h')) (fun h' => h' (h.symm ▸ hx.2))
  · have he : z = y := hab.elim
      (fun h' => (hπ.distinct (h'.1.symm.trans h.2)).elim) (fun h' => h.1.trans h'.2.symm)
    exact hm.elim (fun h' => hy.1 (he.symm.trans h')) (fun h' => h' (he.symm ▸ hy.2))
  · have he : z = y := hab.elim
      (fun h' => h.1.trans h'.2.symm) (fun h' => (hπ.distinct (h.2.symm.trans h'.1)).elim)
    exact hm.elim (fun h' => hy.1 (he.symm.trans h')) (fun h' => h' (he.symm ▸ hy.2))

private theorem contraction_treeWeight (hπ : PairFiber π a b) (hl : ∀ x, ¬ G x x)
    (hq : ∀ u v, G u v → π u ≠ π v → 0 < q u v) (T : RootedTree G r)
    {z : Fin N} (hz : z ≠ r ∧ π (T.parent z) = π z)
    (w : Fin N → Fin N → ℝ) (w' : ContractedChannel π q → ℝ)
    (hw : ∀ c, w c.val.1 c.val.2 = w' c) :
    treeWeight w T = w z (T.parent z) *
      multiTreeWeight w' (compressContractedTree hπ hl hq T ⟨z, hz⟩) := by
  classical
  let S := Finset.univ.erase r
  let Inner (x : Fin N) := π (T.parent x) = π x
  have hi : S.filter Inner = {z} := by
    ext x
    constructor
    · intro hx
      obtain ⟨hx, hx'⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_singleton.mpr (contraction_innerTail_unique hπ hl T
        ⟨(Finset.mem_erase.mp hx).1, hx'⟩ hz)
    · intro hx
      obtain rfl := Finset.mem_singleton.mp hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hz.1, Finset.mem_univ _⟩, hz.2⟩
  change (∏ x ∈ S, w x (T.parent x)) = _
  rw [← Finset.prod_filter_mul_prod_filter_not S Inner, hi, Finset.prod_singleton]
  congr 1
  unfold multiTreeWeight
  let D := S.filter fun x => ¬ Inner x
  have hMark (x : Fin N) (hx : x ∈ D) : contractionMark π T x :=
    Or.inr (Finset.mem_filter.mp hx).2
  have hp (x : Fin N) (hx : x ∈ D) : π x ≠ π r := by
    intro he
    have h := contractionMark_unique hπ hl T ⟨z, hz⟩ he (hMark x hx) (Or.inl rfl)
    exact (Finset.mem_erase.mp (Finset.mem_filter.mp hx).1).1 h
  apply Finset.prod_bij (fun x hx => (⟨π x, hp x hx⟩ : {i // i ≠ π r}))
  · exact fun _ _ => Finset.mem_univ _
  · intro x hx y hy h
    exact contractionMark_unique hπ hl T ⟨z, hz⟩ (congrArg Subtype.val h) (hMark x hx) (hMark y hy)
  · intro i _
    let x := compressionExit hπ.surj T i.val
    have he := compressionExit_spec hπ.surj T i.val
    have hx : x ≠ r := fun h => i.property (he.1.symm.trans (congrArg π h))
    exact ⟨x, Finset.mem_filter.mpr
      ⟨Finset.mem_erase.mpr ⟨hx, Finset.mem_univ _⟩, he.2.resolve_left hx⟩, Subtype.ext he.1⟩
  · intro x hx
    have he := (compressionExit_eq_iff hπ hl T ⟨z, hz⟩ x).1 (hMark x hx)
    rw [← hw, compress_outChan_val, ← he]

end TreeContraction

section VertexSuppression

variable {K : ℕ} {π : Fin N → Fin K} {a b c r : Fin N}

private structure Suppressible (G : Fin N → Fin N → Prop) (a b c : Fin N) : Prop where
  incoming : G a b
  outgoing : G b c
  incoming_unique : ∀ x, G x b → x = a
  outgoing_unique : ∀ x, G b x → x = c
  ends_distinct : a ≠ c
  target_distinct : c ≠ b

private abbrev addReturnArc (G : Fin N → Fin N → Prop) (a b : Fin N) (x y : Fin N) : Prop :=
  G x y ∨ (x = b ∧ y = a)

private theorem tree_not_two_cycle {H : Fin N → Fin N → Prop}
    (T : RootedTree H r) {x y : Fin N} (hxy : x ≠ y)
    (hx : T.parent x = y) (hy : T.parent y = x) : False := by
  have hxr : x ≠ r := fun h =>
    hxy (h.trans (T.root_fixed.symm.trans ((congrArg T.parent h.symm).trans hx)))
  have hyr : y ≠ r := fun h =>
    hxy (hy.symm.trans ((congrArg T.parent h).trans (T.root_fixed.trans h.symm)))
  have h (k : ℕ) : (T.parent^[k]) x ≠ r ∧ (T.parent^[k]) y ≠ r := by
    induction k with
    | zero => exact ⟨hxr, hyr⟩
    | succ k ih => simpa only [Function.iterate_succ_apply, hx, hy] using ih.symm
  exact (h N).1 (T.reaches_root x)

private theorem tree_exists_parent_of_root {H : Fin N → Fin N → Prop}
    (T : RootedTree H r) {x : Fin N} (hx : x ≠ r) :
    ∃ v, v ≠ r ∧ T.parent v = r := by
  by_contra! h
  have hiter (k : ℕ) : (T.parent^[k]) x ≠ r := by
    induction k with
    | zero => exact hx
    | succ k ih => rw [Function.iterate_succ_apply']; exact h _ ih
  exact hiter N (T.reaches_root x)

private def redirectTreeLeaf {H J : Fin N → Fin N → Prop} (T : RootedTree H r)
    {v d : Fin N} (hvr : v ≠ r) (hn : ∀ x, x ≠ v → T.parent x ≠ v)
    (hd : d ≠ v) (hnew : J v d)
    (hkeep : ∀ x, x ≠ r → x ≠ v → J x (T.parent x)) : RootedTree J r := by
  let p (x : Fin N) := if x = v then d else T.parent x
  have hpr : p r = r := by simp [p, hvr.symm, T.root_fixed]
  have hiter (k : ℕ) (x : Fin N) (hx : x ≠ v) :
      (p^[k]) x = (T.parent^[k]) x := by
    induction k generalizing x with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
        show p x = T.parent x from ite_eq_right hx, ih _ (hn x hx)]
  refine ⟨p, hpr, fun x hx => ?_, fun x => ?_⟩
  · by_cases hxv : x = v
    · simpa [p, hxv] using hnew
    · simpa [p, hxv] using hkeep x hx hxv
  · by_cases hxv : x = v
    · exact iterate_eq_fixed_of_exists hpr ⟨N + 1, by
        rw [Function.iterate_succ_apply, show p x = d from ite_eq_left hxv,
          hiter N d hd, T.reaches_root d]⟩
    · rw [hiter N x hxv, T.reaches_root x]

private theorem innerArc_iff (hπ : PairFiber π a b) {H : Fin N → Fin N → Prop}
    (hl : ∀ x, ¬ H x x) (T : RootedTree H r) :
    (∃ x, x ≠ r ∧ π (T.parent x) = π x) ↔
      (a ≠ r ∧ T.parent a = b) ∨ (b ≠ r ∧ T.parent b = a) := by
  constructor
  · rintro ⟨x, hx, hp⟩
    rcases hπ.cases hp.symm with he | ⟨he, he'⟩ | ⟨he, he'⟩
    · exact (hl x (by simpa only [← he] using T.valid_edge x hx)).elim
    · exact Or.inl ⟨he ▸ hx, he ▸ he'⟩
    · exact Or.inr ⟨he ▸ hx, he ▸ he'⟩
  · rintro (⟨ha, hp⟩ | ⟨hb, hp⟩)
    · exact ⟨a, ha, hp ▸ hπ.same.symm⟩
    · exact ⟨b, hb, hp ▸ hπ.same⟩

private theorem returnGraph_loopless (hπ : PairFiber π a b) (hl : ∀ x, ¬ G x x) :
    ∀ x, ¬ addReturnArc G a b x x := by
  intro x h
  exact h.elim (hl x) (fun e => hπ.distinct (e.2.symm.trans e.1))

private def suppressionToSlice (hπ : PairFiber π a b)
    (hv : Suppressible G a b c) (T : RootedTree G r) :
    {U : RootedTree (addReturnArc G a b) r // ∃ x, x ≠ r ∧ π (U.parent x) = π x} := by
  classical
  by_cases hT : ∃ x, x ≠ r ∧ π (T.parent x) = π x
  · exact ⟨⟨T.parent, T.root_fixed, fun x hx => Or.inl (T.valid_edge x hx), T.reaches_root⟩, hT⟩
  · have hbr : b ≠ r := by
      intro he
      obtain ⟨x, hx, hp⟩ := tree_exists_parent_of_root T (hπ.distinct.trans_eq he)
      have hxa : x = a := hv.incoming_unique x (by simpa only [hp, ← he] using T.valid_edge x hx)
      exact hT ⟨x, hx, by rw [hp, hxa, ← he, hπ.same]⟩
    have hno (x : Fin N) (hxb : x ≠ b) : T.parent x ≠ b := by
      intro hp
      have hxr : x ≠ r := fun h => hxb (h.trans ((T.root_fixed.symm.trans (congrArg T.parent h.symm)).trans hp))
      have hxa : x = a := hv.incoming_unique x (by simpa only [hp] using T.valid_edge x hxr)
      exact hT ⟨x, hxr, by rw [hp, hxa, hπ.same]⟩
    let U : RootedTree (addReturnArc G a b) r :=
      redirectTreeLeaf T hbr hno hπ.distinct (Or.inr ⟨rfl, rfl⟩)
      (fun x hx _ => Or.inl (T.valid_edge x hx))
    exact ⟨U, b, hbr, by change π (if b = b then a else T.parent b) = π b; simp [hπ.same]⟩

private theorem suppressionToSlice_parent (hπ : PairFiber π a b)
    (hv : Suppressible G a b c) (T : RootedTree G r) (x : Fin N) :
    (suppressionToSlice hπ hv T).val.parent x =
      if (∃ z, z ≠ r ∧ π (T.parent z) = π z) then T.parent x
      else if x = b then a else T.parent x := by
  classical
  unfold suppressionToSlice
  split <;> rfl

private def suppressionFromSlice (hπ : PairFiber π a b) (hv : Suppressible G a b c)
    (U : RootedTree (addReturnArc G a b) r) : RootedTree G r := by
  classical
  by_cases hp : U.parent b = a
  · have hbr : b ≠ r := fun h =>
      hπ.distinct (hp.symm.trans ((congrArg U.parent h).trans (U.root_fixed.trans h.symm)))
    have hno (x : Fin N) (hxb : x ≠ b) : U.parent x ≠ b := by
      intro hx
      have hxr : x ≠ r := fun h => hxb (h.trans ((U.root_fixed.symm.trans (congrArg U.parent h.symm)).trans hx))
      have hvalid : addReturnArc G a b x b := by simpa only [hx] using U.valid_edge x hxr
      have hxa : x = a := hv.incoming_unique x (hvalid.resolve_right fun h => hxb h.1)
      exact tree_not_two_cycle U hxb hx (hp.trans hxa.symm)
    exact redirectTreeLeaf U hbr hno hv.target_distinct hv.outgoing
      (fun x hx hxb => (U.valid_edge x hx).resolve_right fun he => hxb he.1)
  · exact ⟨U.parent, U.root_fixed, fun x hx => (U.valid_edge x hx).resolve_right
      (fun he => hp (he.1 ▸ he.2)), U.reaches_root⟩

private theorem suppressionFromSlice_parent (hπ : PairFiber π a b) (hv : Suppressible G a b c)
    (U : RootedTree (addReturnArc G a b) r) (x : Fin N) :
    (suppressionFromSlice hπ hv U).parent x =
      if U.parent b = a ∧ x = b then c else U.parent x := by
  classical
  unfold suppressionFromSlice
  split <;> simp_all [redirectTreeLeaf]

private def suppressionSliceEquiv (hπ : PairFiber π a b) (hl : ∀ x, ¬ G x x)
    (hv : Suppressible G a b c) :
    RootedTree G r ≃
      {T : RootedTree (addReturnArc G a b) r // ∃ x, x ≠ r ∧ π (T.parent x) = π x} where
  toFun := suppressionToSlice hπ hv
  invFun T := suppressionFromSlice hπ hv T.val
  left_inv T := by
    classical
    apply RootedTree.ext
    funext x
    rw [suppressionFromSlice_parent, suppressionToSlice_parent, suppressionToSlice_parent]
    split
    · have hba : T.parent b ≠ a := by
        by_cases hbr : b = r
        · simpa only [hbr, T.root_fixed] using hπ.distinct.symm
        · rw [hv.outgoing_unique _ (T.valid_edge b hbr)]
          exact hv.ends_distinct.symm
      rw [ite_eq_right (fun he => hba he.1)]
    · rename_i h
      by_cases hxb : x = b
      · have hbr : b ≠ r := by
          intro he
          obtain ⟨y, hy, hp⟩ := tree_exists_parent_of_root T (hπ.distinct.trans_eq he)
          have hya : y = a := hv.incoming_unique y
            (by simpa only [hp, ← he] using T.valid_edge y hy)
          exact h ⟨y, hy, by rw [hp, hya, ← he, hπ.same]⟩
        simpa [h, hxb] using (hv.outgoing_unique _ (T.valid_edge b hbr)).symm
      · simp [hxb]
  right_inv U := by
    classical
    apply Subtype.ext
    apply RootedTree.ext
    funext x
    rw [suppressionToSlice_parent]
    by_cases hba : U.val.parent b = a
    · have hno : ¬ (∃ y, y ≠ r ∧ π ((suppressionFromSlice hπ hv U.val).parent y) = π y) := by
        rw [innerArc_iff hπ hl]
        rintro (⟨_, hp⟩ | ⟨_, hp⟩)
        · rw [suppressionFromSlice_parent, ite_eq_right (fun h => hπ.distinct h.2)] at hp
          exact tree_not_two_cycle U.val hπ.distinct hp hba
        · rw [suppressionFromSlice_parent, ite_eq_left ⟨hba, rfl⟩] at hp
          exact hv.ends_distinct hp.symm
      rw [ite_eq_right hno]
      by_cases hxb : x = b
      · rw [ite_eq_left hxb, hxb, hba]
      · rw [ite_eq_right hxb, suppressionFromSlice_parent, ite_eq_right (fun h => hxb h.2)]
    · have hp (y : Fin N) : (suppressionFromSlice hπ hv U.val).parent y = U.val.parent y := by
        simp [suppressionFromSlice_parent, hba]
      have hinner : ∃ y, y ≠ r ∧ π ((suppressionFromSlice hπ hv U.val).parent y) = π y := by
        simpa only [hp] using U.property
      rw [ite_eq_left hinner, hp]

private def returnArcWeight (a b c : Fin N) (w : Fin N → Fin N → ℝ)
    (x y : Fin N) : ℝ :=
  if x = b then (if y = a then w b c else w a b)
  else if x = a ∧ y = b then w b c else w x y

private theorem suppression_treeWeight_identity (hπ : PairFiber π a b) (hl : ∀ x, ¬ G x x)
    (hv : Suppressible G a b c) (w : Fin N → Fin N → ℝ) (T : RootedTree G r) :
    (if r = b then w b c else 1) * treeWeight w T =
      (if r = b then w a b else 1) *
        treeWeight (returnArcWeight a b c w) (suppressionToSlice hπ hv T).val := by
  classical
  let U := (suppressionToSlice hπ hv T).val
  let S := Finset.univ.erase r
  by_cases hT : ∃ x, x ≠ r ∧ π (T.parent x) = π x
  · have hp (x : Fin N) : U.parent x = T.parent x := by
      rw [suppressionToSlice_parent, ite_eq_left hT]
    have hab := ((innerArc_iff hπ hl T).1 hT).resolve_right (fun h =>
      hv.ends_distinct ((hv.outgoing_unique _ (T.valid_edge b h.1)).symm.trans h.2).symm)
    have haS : a ∈ S := Finset.mem_erase.mpr ⟨hab.1, Finset.mem_univ _⟩
    have hab' : returnArcWeight a b c w a (U.parent a) = w b c := by
      simp [returnArcWeight, hp, hab.2, hπ.distinct]
    have hrest : ∀ x ∈ (S.erase a).erase b,
        w x (T.parent x) = returnArcWeight a b c w x (U.parent x) := by
      intro x hx
      have hxB := (Finset.mem_erase.mp hx).1
      have hxA := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
      simp [returnArcWeight, hp, hxA, hxB]
    change (if r = b then w b c else 1) * (∏ x ∈ S, w x (T.parent x)) = _
    change _ = (if r = b then w a b else 1) *
      (∏ x ∈ S, returnArcWeight a b c w x (U.parent x))
    rw [← Finset.prod_erase_mul _ _ haS, ← Finset.prod_erase_mul _ _ haS, hab.2, hab']
    by_cases hr : r = b
    · have hbS : b ∉ S.erase a := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).1 hr.symm
      rw [Finset.erase_eq_of_notMem hbS] at hrest
      rw [Finset.prod_congr rfl hrest, ite_eq_left hr, ite_eq_left hr]
      ring
    · have hr' : b ≠ r := Ne.symm hr
      have hbS : b ∈ S.erase a := Finset.mem_erase.mpr
        ⟨hπ.distinct.symm, Finset.mem_erase.mpr ⟨hr', Finset.mem_univ _⟩⟩
      have hbc : T.parent b = c := hv.outgoing_unique _ (T.valid_edge b hr')
      have hbc' : returnArcWeight a b c w b (U.parent b) = w a b := by
        simp [returnArcWeight, hp, hbc, hv.ends_distinct.symm]
      rw [← Finset.prod_erase_mul _ _ hbS, ← Finset.prod_erase_mul _ _ hbS, hbc, hbc',
        Finset.prod_congr rfl hrest, ite_eq_right hr, ite_eq_right hr]
      ring
  · have hr : r ≠ b := by
      intro h
      obtain ⟨x, hx, hp⟩ := tree_exists_parent_of_root T (hπ.distinct.trans_eq h.symm)
      have hxa : x = a := hv.incoming_unique x (by simpa only [hp, h] using T.valid_edge x hx)
      exact hT ⟨x, hx, by rw [hp, hxa, h, hπ.same]⟩
    rw [ite_eq_right hr, ite_eq_right hr, one_mul, one_mul]
    apply Finset.prod_congr rfl
    intro x hx
    have hxR := (Finset.mem_erase.mp hx).1
    have hp : U.parent x = if x = b then a else T.parent x := by
      rw [suppressionToSlice_parent, ite_eq_right hT]
    by_cases hxB : x = b
    · subst x
      change w b (T.parent b) = returnArcWeight a b c w b (U.parent b)
      rw [hp, ite_eq_left (show b = b from rfl)]
      simpa [returnArcWeight] using congrArg (w b) (hv.outgoing_unique _ (T.valid_edge b hr.symm))
    · have hnot : ¬ (x = a ∧ T.parent x = b) := fun h =>
        hT ⟨x, hxR, by rw [h.2, h.1, hπ.same]⟩
      rw [hp, ite_eq_right hxB, returnArcWeight, ite_eq_right hxB, ite_eq_right hnot]

private def suppressionTreeEquiv (hπ : PairFiber π a b) (hl : ∀ x, ¬ G x x)
    (hv : Suppressible G a b c) (hq : ∀ u v, G u v → π u ≠ π v → 0 < q u v)
    (hs : ∀ u v, ¬ G u v → q u v = 0) :
    MultiRootedTree (contractedDigraph π q) (π r) ≃ RootedTree G r :=
  (contractionTreeEquiv hπ (Or.inl hv.incoming) (Or.inr ⟨rfl, rfl⟩)
    (returnGraph_loopless hπ hl)
    (fun x y he hxy => hq x y (he.resolve_right (fun h => hxy (by rw [h.1, h.2, hπ.same]))) hxy)
    (fun x y h => hs x y fun h' => h (Or.inl h'))).trans (suppressionSliceEquiv hπ hl hv).symm

end VertexSuppression

section Mixtures

variable [DecidableRel G]

private def treeIncidence {r : Fin N} (T : RootedTree G r) (e : Fin N × Fin N) : ℝ :=
  if T.usesEdge e then 1 else 0

private def DominantMass (G : Fin N → Fin N → Prop) [DecidableRel G]
    (m : ∀ r, RootedTree G r → ℝ) : Prop :=
  ∃ θ : TreeFamily G → ℝ, (∀ α, 0 ≤ θ α) ∧
    (∀ α, θ α ≠ 0 → IsDominant G α) ∧
    (∀ r, (∑ T, m r T) = ∑ α, θ α) ∧
    ∀ r e, (∑ T, m r T * treeIncidence T e) = ∑ α, θ α * M_mat α r e

private theorem dominantMass_of_indexed {I : Type} [Fintype I]
    {m : ∀ r, RootedTree G r → ℝ} (F : I → TreeFamily G) (w : I → ℝ)
    (hn : ∀ i, 0 ≤ w i) (hs : ∀ i, w i ≠ 0 → IsDominant G (F i))
    (ht : ∀ r, (∑ T, m r T) = ∑ i, w i)
    (hm : ∀ r e, (∑ T, m r T * treeIncidence T e) = ∑ i, w i * M_mat (F i) r e) :
    DominantMass G m := by
  classical
  let θ (α : TreeFamily G) := ∑ i, if F i = α then w i else 0
  have hp (f : TreeFamily G → ℝ) : (∑ α, θ α * f α) = ∑ i, w i * f (F i) := by
    simp only [θ, Finset.sum_mul, ite_mul, zero_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => by simp
  refine ⟨θ, fun α => Finset.sum_nonneg fun i _ => by split <;> simp [hn], ?_, ?_, ?_⟩
  · intro α hα
    by_contra hh
    apply hα
    apply Finset.sum_eq_zero
    intro i _
    split
    · rename_i he
      by_contra h
      exact hh (he ▸ hs i h)
    · rfl
  · intro r
    rw [ht]
    simpa only [mul_one] using (hp (fun _ => 1)).symm
  · intro r e
    rw [hm, hp]

private theorem DominantMass.add {m₁ m₂ : ∀ r, RootedTree G r → ℝ}
    (h₁ : DominantMass G m₁) (h₂ : DominantMass G m₂) :
    DominantMass G (fun r T => m₁ r T + m₂ r T) := by
  obtain ⟨θ₁, h₁n, h₁s, h₁t, h₁m⟩ := h₁
  obtain ⟨θ₂, h₂n, h₂s, h₂t, h₂m⟩ := h₂
  refine ⟨fun α => θ₁ α + θ₂ α, fun α => add_nonneg (h₁n α) (h₂n α), ?_, ?_, ?_⟩
  · intro α h
    by_cases h' : θ₁ α = 0
    · exact h₂s α (by simpa [h'] using h)
    · exact h₁s α h'
  · intro r
    simp [Finset.sum_add_distrib, h₁t r, h₂t r]
  · intro r e
    simp only [add_mul, Finset.sum_add_distrib, h₁m r e, h₂m r e]

private theorem dominantMass_zero {m : ∀ r, RootedTree G r → ℝ}
    (h : ∀ r T, m r T = 0) : DominantMass G m :=
  ⟨fun _ => 0, fun _ => le_rfl, fun _ hn => (hn rfl).elim,
    fun _ => by simp [h], fun _ _ => by simp [h]⟩

private theorem DominantMass.normalize {W : Fin N → Fin N → ℝ}
    (h : DominantMass G fun _ T => treeWeight W T) {r₀ : Fin N}
    (hr : 0 < treeSum G W r₀) : ConjectureADom G W := by
  obtain ⟨θ, hn, hs, ht, hm⟩ := h
  let Z := ∑ α, θ α
  have hZ : 0 < Z := by simpa only [Z, ← ht r₀, treeSum] using hr
  refine ⟨fun α => θ α / Z, fun α => div_nonneg (hn α) hZ.le, ?_, ?_, ?_⟩
  · intro α ha
    have he : θ α = 0 := Classical.byContradiction fun h => ha (hs α h)
    simp [he]
  · rw [← Finset.sum_div]
    exact div_self hZ.ne'
  · intro r e
    have hnum (T : RootedTree G r) :
        (if T.usesEdge e then treeWeight W T else 0) = treeWeight W T * treeIncidence T e := by
      simp [treeIncidence, mul_ite]
    simp only [P_mat, treeSum, hnum, hm, ht, div_mul_eq_mul_div, Finset.sum_div, Z]

private theorem dominant_from_lexicographic (α : TreeFamily G) (A B : Fin N × Fin N → ℝ)
    (hA : ∀ r (T : RootedTree G r), cutTreeScore T A ≤ cutTreeScore (α r) A)
    (hB : ∀ r T, cutTreeScore T A = cutTreeScore (α r) A → T ≠ α r →
      cutTreeScore T B < cutTreeScore (α r) B) : IsDominant G α := by
  obtain ⟨β, hd, ho⟩ := lexicographic_dominance (fun r => ⟨α r⟩) A B (fun _ => 0)
  have he : β = α := by
    funext r
    by_contra hn
    have ha := le_antisymm (hA r (β r)) (ho r (α r)).1
    exact not_lt_of_ge ((ho r (α r)).2.1 ha.symm) (hB r (β r) ha hn)
  exact he ▸ hd

omit [DecidableRel G] in
private theorem treeWeight_exp_score (W : Fin N → Fin N → ℝ)
    (hW : ∀ x y, G x y → 0 < W x y) {r : Fin N} (T : RootedTree G r) :
    Real.exp (cutTreeScore T (fun e => Real.log (W e.1 e.2))) = treeWeight W T := by
  rw [cutTreeScore, Real.exp_sum, treeWeight]
  apply Finset.prod_congr rfl
  intro x hx
  exact Real.exp_log (hW x _ (T.valid_edge x (Finset.mem_erase.mp hx).1))

private theorem multi_observation_mixture {K : ℕ} {C : Type*} [Fintype C] [DecidableEq C]
    {M : MultiDigraph K C} {W : C → ℝ} {θ : MultiTreeFamily M → ℝ}
    (ht : ∑ β, θ β = 1) (hm : ∀ r c, multiP_mat M W r c = ∑ β, θ β * MultiM_mat β r c)
    {r : Fin K} (hZ : 0 < multiTreeSum M W r)
    (F : MultiRootedTree M r → ℝ)
    (hF : (∃ k, ∀ T, F T = k) ∨
      ∃ i : {i // i ≠ r}, ∃ g : C → ℝ, ∀ T, F T = g (T.outChan i)) :
    (∑ T, multiTreeWeight W T * F T) =
      multiTreeSum M W r * ∑ β, θ β * F (β r) := by
  classical
  rcases hF with ⟨k, hk⟩ | ⟨i, g, hg⟩
  · simp_rw [hk, ← Finset.sum_mul, ht, one_mul, multiTreeSum]
  · let φ (c : C) := if M.src c = i.val then g c else 0
    have hf (T : MultiRootedTree M r) :
        F T = ∑ c, if T.multiUsesChan c then φ c else 0 := by
      rw [hg, Finset.sum_eq_single (T.outChan i)]
      · simp [φ, T.src_outChan]
      · intro c _ hc
        by_cases he : T.multiUsesChan c = true
        · obtain ⟨j, rfl⟩ := MultiRootedTree.multiUsesChan_iff.mp he
          have hj : M.src (T.outChan j) ≠ i.val :=
            fun h => hc (congrArg T.outChan (Subtype.ext ((T.src_outChan j).symm.trans h)))
          simp [φ, hj]
        · simp [he]
      · simp
    have hnum (c : C) :
        (∑ T : MultiRootedTree M r, if T.multiUsesChan c then multiTreeWeight W T else 0) =
          multiTreeSum M W r * ∑ β, θ β * MultiM_mat β r c := by
      have he := (div_eq_iff hZ.ne').mp (hm r c)
      simpa only [multiP_mat, mul_comm] using he
    simp_rw [hf, Finset.mul_sum]
    rw [Finset.sum_comm, Finset.sum_comm (f := fun β c =>
      multiTreeSum M W r * (θ β * (if (β r).multiUsesChan c then φ c else 0)))]
    apply Finset.sum_congr rfl
    intro c _
    have hleft (T : MultiRootedTree M r) :
        multiTreeWeight W T * (if T.multiUsesChan c then φ c else 0) =
          (if T.multiUsesChan c then multiTreeWeight W T else 0) * φ c := by
      split <;> simp
    have hright (β : MultiTreeFamily M) :
        θ β * (if (β r).multiUsesChan c then φ c else 0) =
          (θ β * MultiM_mat β r c) * φ c := by
      simp [MultiM_mat, mul_ite, ite_mul]
    simp_rw [hleft, hright]
    rw [← Finset.mul_sum, ← Finset.sum_mul, ← Finset.sum_mul, hnum, mul_assoc]

private def supportTree {H : Fin N → Fin N → Prop} (hsub : ∀ x y, H x y → G x y)
    (r : Fin N) : RootedTree H r ↪ RootedTree G r where
  toFun T := ⟨T.parent, T.root_fixed, fun x hx => hsub x _ (T.valid_edge x hx), T.reaches_root⟩
  inj' := fun _ _ h => RootedTree.ext (congrArg (RootedTree.parent : RootedTree G r → _) h)

private theorem supportFamily_dominant {H : Fin N → Fin N → Prop} [DecidableRel H]
    (hsub : ∀ x y, H x y → G x y) {α : TreeFamily H} (ha : IsDominant H α) :
    IsDominant G (fun r => supportTree hsub r (α r)) := by
  classical
  obtain ⟨w, hw, hmax⟩ := ha
  let A (e : Fin N × Fin N) : ℝ := if H e.1 e.2 then 0 else -1
  let B (e : Fin N × Fin N) : ℝ := Real.log (w e.1 e.2)
  have ha0 (r : Fin N) : cutTreeScore (supportTree hsub r (α r)) A = 0 :=
    Finset.sum_eq_zero fun x hx => ite_eq_left ((α r).valid_edge x (Finset.mem_erase.mp hx).1)
  apply dominant_from_lexicographic _ A B
  · intro r T
    rw [ha0]
    exact Finset.sum_nonpos fun x _ => by unfold A; split <;> norm_num
  · intro r T hA hne
    rw [ha0] at hA
    have hneg (x : Fin N) (_ : x ∈ Finset.univ.erase r) : A (x, T.parent x) ≤ 0 := by
      unfold A
      split <;> norm_num
    have hzero := (Finset.sum_eq_zero_iff_of_nonpos hneg).mp hA
    let T' : RootedTree H r := ⟨T.parent, T.root_fixed, fun x hx => by
      have hc := hzero x (Finset.mem_erase.mpr ⟨hx, Finset.mem_univ _⟩)
      by_contra hn
      simp [A, hn] at hc, T.reaches_root⟩
    have hn : T' ≠ α r := fun h => hne (congrArg (supportTree hsub r) h)
    have hlt := hmax r T' hn
    apply Real.exp_lt_exp.mp
    change Real.exp (cutTreeScore T' B) < Real.exp (cutTreeScore (α r) B)
    rw [treeWeight_exp_score w hw, treeWeight_exp_score w hw]
    exact hlt

private theorem dominantMass_of_support {H : Fin N → Fin N → Prop} [DecidableRel H]
    (hsub : ∀ x y, H x y → G x y) (hs : ∀ x y, ¬ H x y → q x y = 0)
    (h : DominantMass H (fun _ T => treeWeight q T)) :
    DominantMass G (fun _ T => treeWeight q T) := by
  classical
  obtain ⟨θ, hn, hD, ht, hm⟩ := h
  have hsum (r : Fin N) (f : RootedTree G r → ℝ) :
      (∑ T, treeWeight q T * f T) =
        ∑ T : RootedTree H r, treeWeight q T * f (supportTree hsub r T) := by
    let E := supportTree hsub r
    have he : (∑ T ∈ Finset.univ.map E, treeWeight q T * f T) =
        ∑ T : RootedTree H r, treeWeight q T * f (E T) := by rw [Finset.sum_map]; rfl
    rw [← he]
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro T _ hT
    have hp : ¬ ∀ x, x ≠ r → H x (T.parent x) := fun hh =>
      hT (Finset.mem_map.mpr ⟨⟨T.parent, T.root_fixed, hh, T.reaches_root⟩,
        Finset.mem_univ _, RootedTree.ext rfl⟩)
    push Not at hp
    obtain ⟨x, hx, hx'⟩ := hp
    rw [show treeWeight q T = 0 from Finset.prod_eq_zero
      (Finset.mem_erase.mpr ⟨hx, Finset.mem_univ _⟩) (hs _ _ hx'), zero_mul]
  apply dominantMass_of_indexed (fun α r => supportTree hsub r (α r)) θ hn
    (fun α hα => supportFamily_dominant hsub (α := α) (hD α hα))
  · intro r
    simpa only [mul_one] using (hsum r (fun _ => 1)).trans (by simpa only [mul_one] using ht r)
  · intro r e
    exact (hsum r (fun T => treeIncidence T e)).trans (hm r e)

private theorem dominantMass_of_tiny (hN : N ≤ 1) (q : Fin N → Fin N → ℝ) :
    DominantMass G (fun _ T => treeWeight q T) := by
  classical
  let : Subsingleton (Fin N) := Fintype.card_le_one_iff_subsingleton.mp (by simpa using hN)
  let α (r : Fin N) : RootedTree G r :=
    ⟨fun _ => r, rfl, fun x h => (h (Subsingleton.elim x r)).elim,
      fun _ => Subsingleton.elim _ _⟩
  have huniq (r : Fin N) (T : RootedTree G r) : T = α r :=
    RootedTree.ext (funext fun _ => Subsingleton.elim _ _)
  have hpos (r : Fin N) : treeWeight q (α r) = 1 := by
    have he : (Finset.univ.erase r : Finset (Fin N)) = ∅ := by
      ext x
      simp [Subsingleton.elim x r]
    simp [treeWeight, he]
  apply dominantMass_of_indexed (fun _ : Unit => α) (fun _ => 1)
    (fun _ => zero_le_one)
    (fun _ _ => ⟨fun _ _ => 1, fun _ _ _ => zero_lt_one, fun r T h => (h (huniq r T)).elim⟩)
  · intro r
    rw [Finset.sum_eq_single (α r)]
    · simp [hpos r]
    · intro T _ h
      exact (h (huniq r T)).elim
    · simp
  · intro r e
    rw [Finset.sum_eq_single (α r)]
    · simp [hpos r, treeIncidence, M_mat]
    · intro T _ h
      exact (h (huniq r T)).elim
    · simp

end Mixtures

section WeightedReduction

variable {K : ℕ} {π : Fin N → Fin K} {a b c r : Fin N}

private def expandRate (W : ContractedChannel π q → ℝ) (u v : Fin N) : ℝ :=
  if h : 0 < q u v ∧ π u ≠ π v then W ⟨(u, v), h⟩ else 1

private theorem expandRate_channel (W : ContractedChannel π q → ℝ)
    (d : ContractedChannel π q) : expandRate W d.val.1 d.val.2 = W d := by
  simp only [expandRate, dite_eq_left d.property, Prod.eta, Subtype.eta]

private theorem expandRate_pos {W : ContractedChannel π q → ℝ} (hW : ∀ d, 0 < W d)
    (x y : Fin N) : 0 < expandRate W x y := by
  unfold expandRate
  split
  · exact hW _
  · exact zero_lt_one

private theorem contractedTree_weight_expand (hπ : PairFiber π a b) (hab : G a b) (hba : G b a)
    (hl : ∀ x, ¬ G x x) (hq : ∀ u v, G u v → π u ≠ π v → 0 < q u v)
    (hs : ∀ u v, ¬ G u v → q u v = 0)
    (T : MultiRootedTree (contractedDigraph π q) (π r)) (W : ContractedChannel π q → ℝ) :
    treeWeight (expandRate W) (expandContractedTree hπ hab hba hs T) = multiTreeWeight W T := by
  obtain ⟨z, hz⟩ := expansion_has_innerArc hπ hab hba hs T
  rw [contraction_treeWeight hπ hl hq _ hz _ _ (expandRate_channel W),
    contraction_compress_expand hπ hab hba hl hq hs T]
  have he : expandRate W z ((expandContractedTree hπ hab hba hs T).parent z) = 1 :=
    dite_eq_right fun h => h.2 hz.2.symm
  rw [he, one_mul]

private theorem score_innerArc (hπ : PairFiber π a b) (hl : ∀ x, ¬ G x x)
    (T : RootedTree G r) :
    cutTreeScore T (fun e => if π e.2 = π e.1 then 1 else 0) =
      if ∃ x, x ≠ r ∧ π (T.parent x) = π x then 1 else 0 := by
  classical
  let I := (Finset.univ.erase r).filter fun x => π (T.parent x) = π x
  change (∑ x ∈ Finset.univ.erase r, if π (T.parent x) = π x then (1 : ℝ) else 0) = _
  rw [← Finset.sum_filter]
  change (∑ _ ∈ I, (1 : ℝ)) = _
  by_cases hi : ∃ x, x ≠ r ∧ π (T.parent x) = π x
  · obtain ⟨z, hz⟩ := hi
    have hI : I = {z} := by
      ext x
      constructor
      · intro hx
        obtain ⟨hm, hp⟩ := Finset.mem_filter.mp hx
        exact Finset.mem_singleton.mpr (contraction_innerTail_unique hπ hl T
          ⟨(Finset.mem_erase.mp hm).1, hp⟩ hz)
      · intro hx
        obtain rfl := Finset.mem_singleton.mp hx
        exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hz.1, Finset.mem_univ _⟩, hz.2⟩
    rw [hI, Finset.sum_singleton, ite_eq_left ⟨z, hz⟩]
  · have hI : I = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun x hx =>
      hi ⟨x, (Finset.mem_erase.mp (Finset.mem_filter.mp hx).1).1, (Finset.mem_filter.mp hx).2⟩
    simp [hI, hi]

private theorem contraction_dominant [DecidableRel G] (hπ : PairFiber π a b)
    (hab : G a b) (hba : G b a) (hl : ∀ x, ¬ G x x)
    (hq : ∀ u v, G u v → π u ≠ π v → 0 < q u v)
    (hs : ∀ u v, ¬ G u v → q u v = 0)
    {β : MultiTreeFamily (contractedDigraph π q)}
    (hd : MultiIsDominant (contractedDigraph π q) β) :
    IsDominant G (fun r => expandContractedTree hπ hab hba hs (β (π r))) := by
  classical
  obtain ⟨W, hWp, hWm⟩ := hd
  let A (e : Fin N × Fin N) : ℝ := if π e.2 = π e.1 then 1 else 0
  let B (e : Fin N × Fin N) : ℝ := Real.log (expandRate W e.1 e.2)
  apply dominant_from_lexicographic _ A B
  · intro r T
    rw [score_innerArc hπ hl, score_innerArc hπ hl,
      ite_eq_left (expansion_has_innerArc hπ hab hba hs (β (π r)))]
    split <;> norm_num
  · intro r T he hne
    rw [score_innerArc hπ hl, score_innerArc hπ hl,
      ite_eq_left (expansion_has_innerArc hπ hab hba hs (β (π r)))] at he
    have hT : ∃ x, x ≠ r ∧ π (T.parent x) = π x := by
      by_contra hn
      simp [hn] at he
    let U := compressContractedTree hπ hl hq T hT
    have hTU : expandContractedTree hπ hab hba hs U = T :=
      contraction_expand_compress hπ hab hba hl hq hs T hT
    have hneq : U ≠ β (π r) := fun h => hne (h ▸ hTU.symm)
    apply Real.exp_lt_exp.mp
    have hp x y (_ : G x y) := expandRate_pos hWp x y
    rw [treeWeight_exp_score _ hp, treeWeight_exp_score _ hp, ← hTU,
      contractedTree_weight_expand hπ hab hba hl hq hs,
      contractedTree_weight_expand hπ hab hba hl hq hs]
    exact hWm _ _ hneq

private theorem suppression_weight_transport (hπ : PairFiber π a b) (hl : ∀ x, ¬ G x x)
    (hv : Suppressible G a b c) (hq : ∀ u v, G u v → π u ≠ π v → 0 < q u v)
    (hs : ∀ u v, ¬ G u v → q u v = 0) (w : Fin N → Fin N → ℝ)
    (hw : w b c ≠ 0) (W : ContractedChannel π q → ℝ)
    (he : ∀ d, returnArcWeight a b c w d.val.1 d.val.2 = W d)
    (T : MultiRootedTree (contractedDigraph π q) (π r)) :
    treeWeight w (suppressionTreeEquiv hπ hl hv hq hs T) =
      (if r = b then w a b else w b c) * multiTreeWeight W T := by
  classical
  let U := suppressionTreeEquiv hπ hl hv hq hs T
  let S := suppressionToSlice hπ hv U
  have hbpos (x y : Fin N) (h : addReturnArc G a b x y) (hn : π x ≠ π y) :
      0 < q x y :=
    hq x y (h.resolve_right (fun h' => hn (by rw [h'.1, h'.2, hπ.same]))) hn
  have hsup (x y : Fin N) (h : ¬ addReturnArc G a b x y) : q x y = 0 :=
    hs x y fun h' => h (Or.inl h')
  let E := contractionTreeEquiv (r := r) hπ (Or.inl hv.incoming) (Or.inr ⟨rfl, rfl⟩)
    (returnGraph_loopless hπ hl) hbpos hsup
  have hE : S = E T := (suppressionSliceEquiv hπ hl hv).apply_symm_apply (E T)
  obtain ⟨z, hz⟩ := S.property
  have hp : returnArcWeight a b c w z (S.val.parent z) = w b c := by
    rcases hπ.cases hz.2.symm with h | h | h
    · exact (returnGraph_loopless hπ hl z
        (by simpa only [← h] using S.val.valid_edge z hz.1)).elim
    · rw [h.2, h.1]
      simp [returnArcWeight, hπ.distinct]
    · rw [h.2, h.1]
      simp [returnArcWeight]
  have hweight := contraction_treeWeight hπ (returnGraph_loopless hπ hl) hbpos S.val hz
    (returnArcWeight a b c w) W he
  have hcomp : compressContractedTree hπ (returnGraph_loopless hπ hl) hbpos S.val ⟨z, hz⟩ = T := by
    change E.symm S = T
    rw [hE, E.symm_apply_apply]
  rw [hp, hcomp] at hweight
  have hid := suppression_treeWeight_identity hπ hl hv w U
  change _ * treeWeight w U = _ * treeWeight (returnArcWeight a b c w) S.val at hid
  rw [hweight] at hid
  change treeWeight w U = _
  by_cases hr : r = b
  · rw [ite_eq_left hr, ite_eq_left hr, mul_left_comm] at hid
    exact (ite_eq_left hr).symm ▸ mul_left_cancel₀ hw hid
  · simpa [hr] using hid

private def suppressionExposeRate (a b : Fin N) (W : ContractedChannel π q → ℝ)
    (virtual : ContractedChannel π q) (x y : Fin N) : ℝ :=
  if x = b then 1 else if x = a ∧ y = b then W virtual else expandRate W x y

private theorem suppression_dominant (hπ : PairFiber π a b) (hl : ∀ x, ¬ G x x)
    (hv : Suppressible G a b c) (hq : ∀ u v, G u v → π u ≠ π v → 0 < q u v)
    (hs : ∀ u v, ¬ G u v → q u v = 0)
    {β : MultiTreeFamily (contractedDigraph π q)}
    (hd : MultiIsDominant (contractedDigraph π q) β) :
    IsDominant G (fun r => suppressionTreeEquiv hπ hl hv hq hs (β (π r))) := by
  obtain ⟨W, hWp, hWm⟩ := hd
  have hbc : π b ≠ π c := by
    intro h
    rcases hπ.cases h with he | he | he
    · exact hv.target_distinct he.symm
    · exact hπ.distinct he.1.symm
    · exact hv.ends_distinct he.2.symm
  let virtual : ContractedChannel π q := ⟨(b, c), hq b c hv.outgoing hbc, hbc⟩
  let w := suppressionExposeRate a b W virtual
  have hwb : w b c = 1 := by simp [w, suppressionExposeRate]
  have hwa : w a b = W virtual := by simp [w, suppressionExposeRate, hπ.distinct]
  have hw (x y : Fin N) : 0 < w x y := by
    unfold w suppressionExposeRate
    split
    · exact zero_lt_one
    · split
      · exact hWp _
      · exact expandRate_pos hWp _ _
  have he (d : ContractedChannel π q) : returnArcWeight a b c w d.val.1 d.val.2 = W d := by
    obtain ⟨⟨x, y⟩, hd⟩ := d
    by_cases hxb : x = b
    · subst x
      have hy : y = c := hv.outgoing_unique y (contractedEdge_pos_of_support hs ⟨(b, y), hd⟩)
      subst y
      simp [returnArcWeight, hv.ends_distinct.symm, hwa, virtual]
    · have hc : ¬ (x = a ∧ y = b) := fun h => hd.2 (by rw [h.1, h.2, hπ.same])
      simp only [returnArcWeight, ite_eq_right hxb, ite_eq_right hc, w, suppressionExposeRate]
      exact expandRate_channel W ⟨(x, y), hd⟩
  refine ⟨w, fun x y _ => hw x y, ?_⟩
  intro r T hT
  let E := suppressionTreeEquiv (r := r) hπ hl hv hq hs
  obtain ⟨S, rfl⟩ := E.surjective T
  have hne : S ≠ β (π r) := fun h => hT (congrArg E h)
  rw [suppression_weight_transport hπ hl hv hq hs w (hw _ _).ne' W he,
    suppression_weight_transport hπ hl hv hq hs w (hw _ _).ne' W he]
  refine mul_lt_mul_of_pos_left (hWm _ _ hne) ?_
  split <;> exact hw _ _

end WeightedReduction

section TransportMixtures

variable [DecidableRel G]
variable {K : ℕ} {π : Fin N → Fin K} {a b c r : Fin N}

private def LocalObservation {C : Type*} [Fintype C] [DecidableEq C] {M : MultiDigraph K C}
    {i : Fin K} (f : MultiRootedTree M i → ℝ) : Prop :=
  (∃ k, ∀ T, f T = k) ∨ ∃ j : {j // j ≠ i}, ∃ g : C → ℝ, ∀ T, f T = g (T.outChan j)

private theorem expansion_localObservation (x : Fin N) (f : Fin N → ℝ) :
    LocalObservation fun T : MultiRootedTree (contractedDigraph π q) (π r) =>
      f (expansionParent T x) := by
  by_cases hx : π x = π r
  · refine Or.inl ⟨f r, fun T => congrArg f ?_⟩
    simp [expansionParent, expansionExit, hx]
  · refine Or.inr ⟨⟨π x, hx⟩, fun d => f (if x = d.val.1 then d.val.2 else d.val.1), ?_⟩
    intro T
    simp only [expansionParent, expansionExit, dite_eq_right hx]

omit [DecidableRel G] in
private theorem suppression_localObservation (hπ : PairFiber π a b) (hl : ∀ x, ¬ G x x)
    (hv : Suppressible G a b c) (hq : ∀ u v, G u v → π u ≠ π v → 0 < q u v)
    (hs : ∀ u v, ¬ G u v → q u v = 0) (x : Fin N) (f : Fin N → ℝ) :
    LocalObservation fun T : MultiRootedTree (contractedDigraph π q) (π r) =>
      f ((suppressionTreeEquiv hπ hl hv hq hs T).parent x) := by
  classical
  let g (y : Fin N) := f (if y = a ∧ x = b then c else y)
  rcases expansion_localObservation (π := π) (q := q) (r := r) x g with h | h
  · obtain ⟨z, hz⟩ := h
    refine Or.inl ⟨z, fun T => ?_⟩
    change f ((suppressionFromSlice hπ hv (expandContractedTree hπ (Or.inl hv.incoming)
      (Or.inr ⟨rfl, rfl⟩) (fun x y h => hs x y fun he => h (Or.inl he)) T)).parent x) = z
    rw [suppressionFromSlice_parent]
    change f (if expansionParent T b = a ∧ x = b then c else expansionParent T x) = _
    by_cases hxb : x = b
    · subst x
      simpa [g] using hz T
    · simpa [g, hxb] using hz T
  · obtain ⟨j, g', hg⟩ := h
    refine Or.inr ⟨j, g', fun T => ?_⟩
    change f ((suppressionFromSlice hπ hv (expandContractedTree hπ (Or.inl hv.incoming)
      (Or.inr ⟨rfl, rfl⟩) (fun x y h => hs x y fun he => h (Or.inl he)) T)).parent x) = _
    rw [suppressionFromSlice_parent]
    change f (if expansionParent T b = a ∧ x = b then c else expansionParent T x) = _
    by_cases hxb : x = b
    · subst x
      simpa [g] using hg T
    · simpa [g, hxb] using hg T

private theorem dominantMass_via_contractedDigraph
    (hq : ∀ x y, 0 ≤ q x y) (hb : ∀ x, ∑ y, q x y = ∑ y, q y x)
    (hIH : DominantMass (contractedDigraph π q).underlying
      (fun _ T => treeWeight ((contractedDigraph π q).aggRate contractedRates) T))
    (L : ∀ r : Fin N, MultiRootedTree (contractedDigraph π q) (π r) → RootedTree G r)
    (k : ℝ) (hk : 0 ≤ k) (m : ∀ r, RootedTree G r → ℝ)
    (hdom : ∀ β, MultiIsDominant (contractedDigraph π q) β → IsDominant G (fun r => L r (β (π r))))
    (hobs : ∀ r x (f : Fin N → ℝ), LocalObservation (fun T => f ((L r T).parent x)))
    (hrow : ∀ r (f : RootedTree G r → ℝ), (∑ T, m r T * f T) =
      k * ∑ T, multiTreeWeight contractedRates T * f (L r T)) : DominantMass G m := by
  let M := contractedDigraph π q
  let W (d : ContractedChannel π q) := contractedRates d
  have hWp (d : ContractedChannel π q) : 0 < W d := d.property.1
  by_cases hpos : ∃ j, 0 < treeSum M.underlying (M.aggRate W) j
  · obtain ⟨j, hj⟩ := hpos
    let Z := treeSum M.underlying (M.aggRate W) j
    have hZ (r : Fin K) : multiTreeSum M W r = Z := by
      rw [multiTreeSum_eq_agg]
      exact balanced_treeSum_eq
        (fun u v => Finset.sum_nonneg fun d _ => (hWp d).le)
        (fun x y h => Finset.sum_eq_zero fun d hd => (h ⟨d, MultiDigraph.mem_channels.mp hd⟩).elim)
        (contractedDigraph_balanced π hq hb) hj r
    obtain ⟨θ, hn, hd, ht, hm⟩ := multiConjectureADom_of_underlying M W hWp (hIH.normalize hj)
    apply dominantMass_of_indexed (fun β r => L r (β (π r))) (fun β => (k * Z) * θ β)
      (fun β => mul_nonneg (mul_nonneg hk hj.le) (hn β))
      (fun β hβ => hdom β (Classical.byContradiction fun h =>
        hβ (by rw [hd β h, mul_zero])))
    · intro r
      have he := hrow r (fun _ => 1)
      simp only [mul_one, ← Finset.mul_sum, ht] at he ⊢
      exact he.trans (by rw [← hZ (π r)]; rfl)
    · intro r e
      let F := fun T => treeIncidence (L r T) e
      have he : LocalObservation F := by
        let f (x : Fin N) : ℝ := if e.1 ≠ r ∧ x = e.2 then 1 else 0
        simpa only [F, f, treeIncidence, RootedTree.usesEdge, decide_eq_true_eq] using
          hobs r e.1 f
      have hh := multi_observation_mixture ht hm (by rw [hZ (π r)]; exact hj) F he
      rw [hrow, hh, hZ (π r)]
      simp only [F, treeIncidence, M_mat, mul_assoc, ← Finset.mul_sum]
  · have hempty (j : Fin K) (T : MultiRootedTree M j) : False := by
      apply hpos
      refine ⟨j, ?_⟩
      rw [← multiTreeSum_eq_agg]
      exact Finset.sum_pos (fun T _ => Finset.prod_pos fun _ _ => hWp _) ⟨T, Finset.mem_univ _⟩
    have he (r : Fin N) (f : RootedTree G r → ℝ) : ∑ T, m r T * f T = 0 := by
      rw [hrow, Finset.sum_eq_zero (fun T _ => (hempty (π r) T).elim), mul_zero]
    refine ⟨fun _ => 0, fun _ => le_rfl, fun _ h => (h rfl).elim, ?_, ?_⟩
    · intro r
      simpa only [mul_one, Finset.sum_const_zero] using he r (fun _ => 1)
    · intro r e
      simpa only [zero_mul, Finset.sum_const_zero] using he r (fun T => treeIncidence T e)

private def contractionSliceWeight (hπ : PairFiber π a b) (hl : ∀ x, ¬ G x x)
    (hq : ∀ u v, G u v → π u ≠ π v → 0 < q u v)
    (k : ℝ) (T : RootedTree G r) : ℝ :=
  if h : ∃ x, x ≠ r ∧ π (T.parent x) = π x then
    k * multiTreeWeight contractedRates (compressContractedTree hπ hl hq T h)
  else 0

private theorem dominantMass_contractionSlice (hπ : PairFiber π a b) (hl : ∀ x, ¬ G x x)
    (hab : G a b) (hba : G b a) (hqp : ∀ u v, G u v → 0 < q u v)
    (hq : ∀ x y, 0 ≤ q x y) (hb : ∀ x, ∑ y, q x y = ∑ y, q y x)
    (hs : ∀ u v, ¬ G u v → q u v = 0) (k : ℝ) (hk : 0 ≤ k)
    (hIH : DominantMass (contractedDigraph π q).underlying
      (fun _ T => treeWeight ((contractedDigraph π q).aggRate contractedRates) T)) :
    DominantMass G fun _ T => contractionSliceWeight hπ hl (fun u v he _ => hqp u v he) k T := by
  classical
  have hq' u v (he : G u v) (_ : π u ≠ π v) := hqp u v he
  refine dominantMass_via_contractedDigraph hq hb hIH
    (fun _ T => expandContractedTree hπ hab hba hs T) k hk _ (fun _ => contraction_dominant hπ hab hba hl hq' hs)
    (fun r x f => expansion_localObservation x f) ?_
  intro r f
  let E := contractionTreeEquiv (r := r) hπ hab hba hl hq' hs
  let P (T : RootedTree G r) := ∃ x, x ≠ r ∧ π (T.parent x) = π x
  let F (T : RootedTree G r) := contractionSliceWeight hπ hl hq' k T * f T
  have hz (T : RootedTree G r) (h : ¬ P T) : F T = 0 := by
    change ¬ (∃ x, x ≠ r ∧ π (T.parent x) = π x) at h
    simp only [F, contractionSliceWeight, dite_eq_right h, zero_mul]
  change (∑ T, F T) = _
  rw [← Finset.sum_subset (Finset.filter_subset P Finset.univ)
    (fun T _ h => hz T (fun h' => h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h'⟩))),
    Finset.sum_subtype (p := P) (Finset.univ.filter P) (by simp) F,
    ← E.sum_comp (fun U => F U.val)]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro T _
  change F (expandContractedTree hπ hab hba hs T) = _
  simp only [F, contractionSliceWeight, dite_eq_left (expansion_has_innerArc hπ hab hba hs T),
    contraction_compress_expand hπ hab hba hl hq' hs T, mul_assoc]

private theorem dominantMass_suppression (hπ : PairFiber π a b) (hl : ∀ x, ¬ G x x)
    (hv : Suppressible G a b c) (hqp : ∀ u v, G u v → 0 < q u v)
    (hq : ∀ x y, 0 ≤ q x y) (hb : ∀ x, ∑ y, q x y = ∑ y, q y x)
    (hs : ∀ u v, ¬ G u v → q u v = 0) (hk : q a b = q b c)
    (hIH : DominantMass (contractedDigraph π q).underlying
      (fun _ T => treeWeight ((contractedDigraph π q).aggRate contractedRates) T)) :
    DominantMass G fun _ T => treeWeight q T := by
  classical
  have hq' u v (he : G u v) (_ : π u ≠ π v) := hqp u v he
  refine dominantMass_via_contractedDigraph hq hb hIH
    (fun _ T => suppressionTreeEquiv hπ hl hv hq' hs T) (q b c) (hq _ _) _
    (fun _ => suppression_dominant hπ hl hv hq' hs)
    (fun _ x f => suppression_localObservation hπ hl hv hq' hs x f) ?_
  intro r f
  have he (d : ContractedChannel π q) :
      returnArcWeight a b c q d.val.1 d.val.2 = contractedRates d := by
    obtain ⟨⟨x, y⟩, hd⟩ := d
    have hxy : G x y := contractedEdge_pos_of_support hs ⟨(x, y), hd⟩
    by_cases hxb : x = b
    · subst x
      have hy := hv.outgoing_unique y hxy
      subst y
      simp [returnArcWeight, hv.ends_distinct.symm, contractedRates, hk]
    · have hc : ¬ (x = a ∧ y = b) := fun h => hd.2 (by rw [h.1, h.2, hπ.same])
      simp [returnArcWeight, hxb, hc, contractedRates]
  let E := suppressionTreeEquiv (r := r) hπ hl hv hq' hs
  rw [← E.sum_comp, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro T _
  rw [suppression_weight_transport hπ hl hv hq' hs q (hqp _ _ hv.outgoing).ne' _ he,
    hk, ite_self, mul_assoc]

end TransportMixtures

section Induction

private def positiveArcCount (q : Fin N → Fin N → ℝ) : ℕ :=
  (Finset.univ.filter (fun e : Fin N × Fin N => 0 < q e.1 e.2)).card

private theorem exists_pairFiber {a b : Fin N} (hab : a ≠ b) :
    ∃ K < N, ∃ π : Fin N → Fin K, PairFiber π a b := by
  let V := {z : Fin N // z ≠ b}
  let E : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let π := E ∘ collapseVertex hab
  have hK : Fintype.card V < N := by
    simpa only [Fintype.card_fin] using
      (Fintype.card_subtype_lt (p := fun z : Fin N => z ≠ b) (x := b) (fun h => h rfl))
  refine ⟨Fintype.card V, hK, π, ⟨?_, hab, ?_, ?_⟩⟩
  · intro i
    exact ⟨(E.symm i).val, by simp [π, collapseVertex, (E.symm i).property]⟩
  · exact congrArg E ((collapseVertex_eq_iff hab).2 (Or.inr (Or.inl ⟨rfl, rfl⟩)))
  · intro x y h
    exact (collapseVertex_eq_iff hab).1 (E.injective h)

private theorem PairFiber.connected {K : ℕ} {π : Fin N → Fin K} {a b : Fin N}
    (hπ : PairFiber π a b) (hab : G a b) :
    ∀ i x y, π x = i → π y = i → InducedReachable (underlyingUndir G) {z | π z = i} x y := by
  intro i x y hx hy
  rcases hπ.cases (hx.trans hy.symm) with h | h | h
  · subst y
    exact .refl
  · exact ReflTransGen.single ⟨hx, hy, fun e => hπ.distinct (h.1.symm.trans (e.trans h.2)),
      Or.inl (by simpa only [h.1, h.2] using hab)⟩
  · exact ReflTransGen.single ⟨hx, hy, fun e => hπ.distinct (h.2.symm.trans (e.symm.trans h.1)),
      Or.inr (by simpa only [h.1, h.2] using hab)⟩

private def subtractPair {K : ℕ} (π : Fin N → Fin K) (k : ℝ)
    (q : Fin N → Fin N → ℝ) (x y : Fin N) : ℝ :=
  q x y - if π x = π y ∧ x ≠ y then k else 0

private theorem subtractPair_le {K : ℕ} (π : Fin N → Fin K) {k : ℝ} (hk : 0 ≤ k)
    (q : Fin N → Fin N → ℝ) (x y : Fin N) : subtractPair π k q x y ≤ q x y :=
  sub_le_self _ (by split <;> simp [hk])

private theorem subtractPair_nonneg {K : ℕ} {π : Fin N → Fin K} {a b : Fin N}
    (hπ : PairFiber π a b) (hq : ∀ x y, 0 ≤ q x y) :
    ∀ x y, 0 ≤ subtractPair π (min (q a b) (q b a)) q x y := by
  intro x y
  unfold subtractPair
  split
  · rename_i h
    rcases (hπ.cases h.1).resolve_left h.2 with he | he
    · simpa only [he.1, he.2, sub_nonneg] using min_le_left (q a b) (q b a)
    · simpa only [he.1, he.2, sub_nonneg] using min_le_right (q a b) (q b a)
  · simpa only [sub_zero] using hq x y

private theorem subtractPair_balanced {K : ℕ} (π : Fin N → Fin K) (k : ℝ)
    (hb : ∀ x, ∑ y, q x y = ∑ y, q y x) (x : Fin N) :
    (∑ y, subtractPair π k q x y) = ∑ y, subtractPair π k q y x := by
  have he (y : Fin N) : (if π y = π x ∧ y ≠ x then k else 0) =
      if π x = π y ∧ x ≠ y then k else 0 := by
    congr 1
    exact propext (and_congr eq_comm ne_comm)
  simp only [subtractPair, Finset.sum_sub_distrib, hb x, he]

private theorem subtractPair_count_lt {K : ℕ} {π : Fin N → Fin K} {a b : Fin N}
    (hπ : PairFiber π a b) (hab : 0 < q a b) (hba : 0 < q b a) :
    positiveArcCount (subtractPair π (min (q a b) (q b a)) q) < positiveArcCount q := by
  unfold positiveArcCount
  apply Finset.card_lt_card
  have hle (x y : Fin N) := subtractPair_le π (le_min hab.le hba.le) q x y
  have hsub : (Finset.univ.filter fun e : Fin N × Fin N =>
      0 < subtractPair π (min (q a b) (q b a)) q e.1 e.2) ⊆
      (Finset.univ.filter fun e => 0 < q e.1 e.2) := by
    intro e he
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2.trans_le (hle _ _)⟩
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨hsub, fun he => ?_⟩
  by_cases h : q a b ≤ q b a
  · have hp : (a, b) ∈ Finset.univ.filter (fun e : Fin N × Fin N => 0 < q e.1 e.2) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩
    rw [← he] at hp
    simpa [subtractPair, hπ.same, hπ.distinct, min_eq_left h] using (Finset.mem_filter.mp hp).2
  · have hp : (b, a) ∈ Finset.univ.filter (fun e : Fin N × Fin N => 0 < q e.1 e.2) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hba⟩
    rw [← he] at hp
    simpa [subtractPair, hπ.same.symm, hπ.distinct.symm, min_eq_right (le_of_not_ge h)] using
      (Finset.mem_filter.mp hp).2

private theorem treeWeight_subtractPair {K : ℕ} {π : Fin N → Fin K} {a b r : Fin N}
    (hπ : PairFiber π a b) (hl : ∀ x, ¬ G x x) (hq : ∀ u v, G u v → 0 < q u v)
    (k : ℝ) (T : RootedTree G r) :
    treeWeight q T = treeWeight (subtractPair π k q) T +
      contractionSliceWeight hπ hl (fun u v h _ => hq u v h) k T := by
  classical
  have hp u v (h : G u v) (_ : π u ≠ π v) := hq u v h
  by_cases ht : ∃ x, x ≠ r ∧ π (T.parent x) = π x
  · obtain ⟨z, hz⟩ := ht
    have hzp : z ≠ T.parent z := fun h => hl z (by simpa only [← h] using T.valid_edge z hz.1)
    have hw (c : ContractedChannel π q) :
        subtractPair π k q c.val.1 c.val.2 = contractedRates c := by
      simp [subtractPair, c.property.2, contractedRates]
    rw [contraction_treeWeight hπ hl hp T hz q contractedRates (fun _ => rfl),
      contraction_treeWeight hπ hl hp T hz _ contractedRates hw]
    have hT : ∃ x, x ≠ r ∧ π (T.parent x) = π x := ⟨z, hz⟩
    rw [contractionSliceWeight, dite_eq_left hT, subtractPair, ite_eq_left ⟨hz.2.symm, hzp⟩]
    ring
  · rw [contractionSliceWeight, dite_eq_right ht, add_zero]
    apply Finset.prod_congr rfl
    intro x hx
    simp [subtractPair, show π x ≠ π (T.parent x) from fun h =>
      ht ⟨x, (Finset.mem_erase.mp hx).1, h.symm⟩]

private theorem dominantMass_noK4Minor (N : ℕ) :
    ∀ (G : Fin N → Fin N → Prop) [DecidableRel G] (q : Fin N → Fin N → ℝ),
      (∀ x, ¬ G x x) → NoK4Minor (underlyingUndir G) →
      (∀ x y, 0 ≤ q x y) → (∀ x y, ¬ G x y → q x y = 0) →
      (∀ x, ∑ y, q x y = ∑ y, q y x) → DominantMass G (fun _ T => treeWeight q T) := by
  classical
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    have aux (m : ℕ) : ∀ (G : Fin N → Fin N → Prop) [DecidableRel G] (q : Fin N → Fin N → ℝ),
        positiveArcCount q = m → (∀ x, ¬ G x x) → NoK4Minor (underlyingUndir G) →
        (∀ x y, 0 ≤ q x y) → (∀ x y, ¬ G x y → q x y = 0) →
        (∀ x, ∑ y, q x y = ∑ y, q y x) →
        DominantMass G (fun _ T => treeWeight q T) := by
      induction m using Nat.strong_induction_on with
      | ind m im =>
        intro G _ q hcount hl hm hq hs hb
        by_cases hN : N ≤ 1
        · exact dominantMass_of_tiny hN q
        let H (u v : Fin N) := 0 < q u v
        let : DecidableRel H := fun _ _ => inferInstanceAs (Decidable (0 < q _ _))
        have hsub (u v : Fin N) (h : H u v) : G u v := Classical.byContradiction fun he =>
          h.ne' (hs u v he)
        have hH (u v : Fin N) (h : ¬ H u v) : q u v = 0 := le_antisymm (le_of_not_gt h) (hq u v)
        have hlH (x : Fin N) : ¬ H x x := fun h => hl x (hsub x x h)
        have hmH : NoK4Minor (underlyingUndir H) :=
          noK4Minor_of_subgraph hm fun u v h => ⟨h.1,
            h.2.elim (fun h => Or.inl (hsub u v h)) (fun h => Or.inr (hsub v u h))⟩
        apply dominantMass_of_support hsub hH
        by_cases hpos : ∃ r, 0 < treeSum H q r
        · obtain ⟨r, hr⟩ := hpos
          have smaller {K : ℕ} (hK : K < N) {π : Fin N → Fin K} {a b : Fin N}
              (hπ : PairFiber π a b) (hab : H a b) :
              DominantMass (contractedDigraph π q).underlying
                (fun _ T => treeWeight ((contractedDigraph π q).aggRate contractedRates) T) := by
            let M := contractedDigraph π q
            exact ih K hK M.underlying (M.aggRate contractedRates) M.underlying_loopless
              (contractedDigraph_noK4Minor π hmH hH hπ.surj (hπ.connected hab))
              (fun _ _ => Finset.sum_nonneg fun d _ => d.property.1.le)
              (fun _ _ h => Finset.sum_eq_zero fun d hd =>
                (h ⟨d, MultiDigraph.mem_channels.mp hd⟩).elim)
              (contractedDigraph_balanced π hq hb)
          by_cases hpair : ∃ a b, H a b ∧ H b a
          · obtain ⟨a, b, hab, hba⟩ := hpair
            obtain ⟨K, hK, π, hπ⟩ := exists_pairFiber (show a ≠ b from fun h => hlH a (h ▸ hab))
            let k := min (q a b) (q b a)
            let q₀ := subtractPair π k q
            have hk : 0 ≤ k := le_min (hq _ _) (hq _ _)
            have hq₀ := subtractPair_nonneg hπ hq
            have hs₀ (x y : Fin N) (h : ¬ H x y) : q₀ x y = 0 :=
              le_antisymm ((subtractPair_le π hk q x y).trans (le_of_eq (hH x y h))) (hq₀ x y)
            have hlt := subtractPair_count_lt hπ hab hba
            rw [hcount] at hlt
            have hd := (im (positiveArcCount q₀) hlt H q₀ rfl hlH hmH hq₀ hs₀
              (subtractPair_balanced π k hb)).add
              (dominantMass_contractionSlice hπ hlH hab hba (fun _ _ h => h) hq hb hH k hk
                (smaller hK hπ hab))
            convert hd using 1
            funext r T
            exact treeWeight_subtractPair hπ hlH (fun _ _ h => h) k T
          · have hor (u v : Fin N) (he : 0 < q u v) (he' : 0 < q v u) : False :=
              hpair ⟨u, v, he, he'⟩
            obtain ⟨a, b, c, hac, hab, hcb, hep, heq, hin, hout⟩ :=
              balancedFlux_exists_suppressible (G := H) (by omega) hlH hmH hq hH hb hor hr
            obtain ⟨K, hK, π, hπ⟩ := exists_pairFiber hab
            have hv : Suppressible H a b c := ⟨hep, (show 0 < q b c by rwa [← heq]), hin, hout, hac, hcb⟩
            exact dominantMass_suppression hπ hlH hv (fun _ _ h => h) hq hb hH heq (smaller hK hπ hep)
        · apply dominantMass_zero
          intro r T
          exact le_antisymm
            ((Finset.single_le_sum (fun U _ => Finset.prod_nonneg fun x _ => hq x (U.parent x))
              (Finset.mem_univ T)).trans (le_of_not_gt fun h => hpos ⟨r, h⟩))
            (Finset.prod_nonneg fun x _ => hq x (T.parent x))
    intro G _ q hl hm hq hs hb
    exact aux (positiveArcCount q) G q rfl hl hm hq hs hb

end Induction

end
end TreeReduction


noncomputable section

variable {N : ℕ} {G : Fin N → Fin N → Prop} [DecidableRel G]

/-- Balanced nonnegative flux admits a convex mixture of dominant families on a
loopless digraph whose undirected graph excludes the \(K_4\) minor. -/
theorem balancedFlux_conjectureADom_noK4Minor (q : Fin N → Fin N → ℝ)
    (hl : ∀ x, ¬ G x x) (hm : NoK4Minor (underlyingUndir G))
    (hq : ∀ x y, 0 ≤ q x y) (hs : ∀ x y, ¬ G x y → q x y = 0)
    (hb : ∀ x, ∑ y, q x y = ∑ y, q y x)
    (hpos : ∃ r, 0 < treeSum G q r) :
    ∃ θ : TreeFamily G → ℝ, (∀ α, 0 ≤ θ α) ∧
      (∀ α, θ α ≠ 0 → IsDominant G α) ∧ (∑ α, θ α = 1) ∧
      ∀ r u v, P_mat G q r (u, v) = ∑ α, θ α * M_mat α r (u, v) := by
  obtain ⟨r, hr⟩ := hpos
  obtain ⟨θ, hn, hd, ht, hP⟩ := (dominantMass_noK4Minor N G q hl hm hq hs hb).normalize hr
  exact ⟨θ, hn, fun α hα => Classical.byContradiction fun h => hα (hd α h), ht,
    fun r u v => hP r (u, v)⟩

private theorem treeSum_pos_of_connected (hc : ∀ x y, ReflTransGen G x y)
    {W : Fin N → Fin N → ℝ} (hW : ∀ x y, G x y → 0 < W x y) (r : Fin N) :
    0 < treeSum G W r := by
  obtain ⟨T⟩ := trees_of_strongly_connected hc r
  exact Finset.sum_pos (fun U _ => Finset.prod_pos fun x hx =>
    hW x _ (U.valid_edge x (Finset.mem_erase.mp hx).1)) ⟨T, Finset.mem_univ _⟩

/-- Dominant-family Conjecture A holds at positive rates on every strongly
connected loopless digraph with \(K_4\)-minor-free underlying graph. -/
theorem conjectureADom_noK4Minor (hl : ∀ x, ¬ G x x)
    (hc : ∀ x y, ReflTransGen G x y) (hm : NoK4Minor (underlyingUndir G))
    (W : Fin N → Fin N → ℝ) (hW : ∀ x y, G x y → 0 < W x y) :
    ConjectureADom G W := by
  classical
  by_cases hN : N = 0
  · subst N
    exact ⟨fun _ => 1, fun _ => zero_le_one,
      fun _ h => (h ⟨fun _ _ => 1, fun _ _ _ => zero_lt_one, fun r => r.elim0⟩).elim,
      by simp, fun r => r.elim0⟩
  have ht := treeSum_pos_of_connected hc hW
  let q := balFlux G W
  have hq (x y : Fin N) : 0 ≤ q x y := by
    by_cases he : G x y
    · simpa [q, balFlux, he] using mul_nonneg (ht x).le (hW x y he).le
    · simp [q, balFlux, he]
  have hs (x y : Fin N) (h : ¬ G x y) : q x y = 0 := by simp [q, balFlux, h]
  have hb (x : Fin N) : ∑ y, q x y = ∑ y, q y x := (balFlux_stationary G W x).symm
  let r : Fin N := ⟨0, Nat.pos_of_ne_zero hN⟩
  have hp : 0 < treeSum G q r := by
    obtain ⟨T⟩ := trees_of_strongly_connected hc r
    exact Finset.sum_pos (fun U _ => Finset.prod_pos fun x hx => by
      have he := U.valid_edge x (Finset.mem_erase.mp hx).1
      simpa [q, balFlux, he] using mul_pos (ht x) (hW x _ he)) ⟨T, Finset.mem_univ _⟩
  obtain ⟨θ, hn, hd, hz, hP⟩ := (dominantMass_noK4Minor N G q hl hm hq hs hb).normalize hp
  exact ⟨θ, hn, hd, hz, fun r e => (P_mat_balFlux W ht r e).symm.trans (hP r e)⟩

theorem conjectures_noK4Minor (hl : ∀ x, ¬ G x x)
    (hc : ∀ x y, ReflTransGen G x y) (hm : NoK4Minor (underlyingUndir G))
    (W : Fin N → Fin N → ℝ) (hW : ∀ x y, G x y → 0 < W x y) :
    ConjectureA G W ∧ ConjectureB G W ∧ ∀ d, ConjectureC G W d := by
  have hA := (conjectureADom_noK4Minor hl hc hm W hW).toConjectureA
  have hB := (conjectureA_iff_conjectureB (treeSum_pos_of_connected hc hW)).mp hA
  refine ⟨hA, hB, fun d => ?_⟩
  obtain ⟨θ, hθ, hlog⟩ := hB
  exact ⟨θ, hθ, hlog d⟩

theorem multiConjectures_noK4Minor {C : Type*} [Fintype C] [DecidableEq C]
    (M : MultiDigraph N C) (hc : ∀ x y, ReflTransGen M.underlying x y)
    (hm : NoK4Minor (underlyingUndir M.underlying)) (W : C → ℝ) (hW : ∀ c, 0 < W c) :
    MultiConjectureA M W ∧ MultiConjectureB M W ∧ ∀ d, MultiConjectureC M W d :=
  multiConjectureA_of_underlying M W hW
    (conjectures_noK4Minor M.underlying_loopless hc hm (M.aggRate W)
      (fun _ _ h => M.aggRate_pos hW h)).1

/-- Both conjectures hold on \(K_4\)-minor-free multigraphs. The five-state
counterexample contains a \(K_4\) minor. -/
theorem sharp_minor_threshold_AB :
    (∀ (n : ℕ) (C : Type*) [Fintype C] [DecidableEq C] (M : MultiDigraph n C),
      (∀ x y, ReflTransGen M.underlying x y) →
      NoK4Minor (underlyingUndir M.underlying) →
      ∀ W : C → ℝ, (∀ c, 0 < W c) → MultiConjectureA M W ∧ MultiConjectureB M W) ∧
    (∃ (H : Fin 5 → Fin 5 → Prop) (dH : DecidableRel H) (W : Fin 5 → Fin 5 → ℝ),
      (∀ x, ¬ H x x) ∧ (∀ x y, ReflTransGen H x y) ∧ HasK4Minor (underlyingUndir H) ∧
      (∀ x y, H x y → 0 < W x y) ∧ ¬ @ConjectureA 5 H dH W ∧ ¬ @ConjectureB 5 H dH W) := by
  refine ⟨?_, ⟨G_n5, inferInstance, W_n5, G_n5_loopless, G_n5_strongly_connected,
    G_n5_hasK4Minor, W_n5_pos_on_edges, not_conjectureA_G_n5, not_conjectureB_G_n5⟩⟩
  intro n C _ _ M hc hm W hW
  obtain ⟨hA, hB, _⟩ := multiConjectures_noK4Minor M hc hm W hW
  exact ⟨hA, hB⟩

end

end FancherHorowitz
