module

public import Chemlib.Structure.MatchingPolynomial
public import Mathlib.Data.Nat.Fib.Basic

/-!
# Hosoya index of a molecular graph

## Physical Scope

A molecular skeleton is a finite simple undirected graph. A matching is a set of
bonds with pairwise disjoint endpoints, and the empty set counts once. The tree
bounds concern skeletons of fixed order. Boiling-point correlations and the
complexity of enumeration are outside the model.

Reference: *Topological index*, Bull. Chem. Soc. Japan 44 (1971), 2332–2339.
- Quantities use the units and types declared by this module.
- Positivity and regularity hypotheses mark its admissible regime.
- Equations follow the stated coordinates and constitutive conventions.
- Results cover the finite or asymptotic regime in their hypotheses.
- Behavior outside those hypotheses is not inferred by these results.
-/

@[expose] public section

namespace FormalChem.Structure.HosoyaIndex

open Finset SimpleGraph Polynomial
open Chemlib.Structure.SachsTheorem Chemlib.Structure.MatchingPolynomial

variable {V W : Type*} [DecidableEq V] [DecidableEq W]

/-- All subsets of the edge set with pairwise disjoint endpoints. -/
def matchings (E : Finset (Sym2 V)) : Finset (Finset (Sym2 V)) :=
  E.powerset.filter fun M => ∀ e ∈ M, ∀ d ∈ M, e ≠ d → Disjoint e.toFinset d.toFinset

private theorem mem_matchings {M E : Finset (Sym2 V)} :
    M ∈ matchings E ↔ M ⊆ E ∧ (M : Set (Sym2 V)).PairwiseDisjoint Sym2.toFinset := by
  simp only [matchings, mem_filter, mem_powerset]
  rfl

variable [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Total number of matchings, including the empty matching. -/
@[no_expose] noncomputable def hosoyaIndex {A : Type*} [Finite A] (H : SimpleGraph A) : ℕ := by
  classical
  letI := Fintype.ofFinite A
  exact (matchings H.edgeFinset).card

private theorem index_eq_card : hosoyaIndex G = (matchings G.edgeFinset).card := by
  unfold hosoyaIndex
  congr!

/-- The index sums matching counts over all sizes. -/
theorem hosoyaIndex_eq_sum_matchingCount :
    hosoyaIndex G = ∑ k ∈ range (Fintype.card V / 2 + 1), matchingCount G k := by
  classical
  have hf (k : ℕ) : ((matchings G.edgeFinset).filter (fun M => M.card = k)).card =
      matchingCount G k := by
    rw [matchingCount_eq_edge_sets]
    congr 1
    ext M
    simp [mem_matchings, and_assoc, and_comm]
  simp_rw [← hf]
  rw [index_eq_card]
  apply card_eq_sum_card_fiberwise
  intro M hM
  obtain ⟨hsub, hd⟩ := mem_matchings.mp hM
  have hb := (M.biUnion Sym2.toFinset).card_le_univ
  rw [card_biUnion hd, sum_const_nat (m := 2)
    (fun e he => G.card_toFinset_mem_edgeFinset ⟨e, hsub he⟩)] at hb
  exact mem_range.mpr (by omega)

/-- The unsigned generating polynomial records the matching size in the exponent. -/
noncomputable def matchingGeneratingPoly : ℕ[X] :=
  ∑ k ∈ range (Fintype.card V / 2 + 1), C (matchingCount G k) * X ^ k

/-- The coefficient at size `k` counts matchings, including zero beyond half the order. -/
theorem matchingCount_halfOrder (k : ℕ) :
    (matchingGeneratingPoly G).coeff k = matchingCount G k := by
  rw [matchingGeneratingPoly, finsetSum_coeff, sum_eq_single k]
  · simp only [coeff_C_mul_X_pow, ite_true]
  · intro j _ hj
    rw [coeff_C_mul_X_pow, ite_eq_right (Ne.symm hj)]
  · intro hk
    rw [mem_range] at hk
    rw [coeff_C_mul_X_pow, ite_eq_left rfl, matchingCount_eq_zero_of_lt G (k := k) (by omega)]

/-- The unsigned size-`k` coefficient is the magnitude at even offset `2 * k`. -/
theorem matchingCoeff (k : ℕ) (hk : k ≤ Fintype.card V / 2) :
    |(matchingPoly G).coeff (Fintype.card V - 2 * k)| =
      ((matchingGeneratingPoly G).coeff k : ℝ) := by
  rw [matchingPoly_coeff_even G k (by omega), matchingCount_halfOrder, abs_mul, abs_pow]
  simp

/-- Evaluation of the matching generating polynomial at one. -/
theorem matchingGeneratingPoly_eval_one : (matchingGeneratingPoly G).eval 1 = hosoyaIndex G := by
  simp [matchingGeneratingPoly, eval_finsetSum, hosoyaIndex_eq_sum_matchingCount]

-- The graph identities retain the original enumeration and decidability parameters.
set_option linter.unusedDecidableInType false in
/-- Lower bound from empty and singleton matchings. -/
theorem card_edges_add_one_le : G.edgeFinset.card + 1 ≤ hosoyaIndex G := by
  classical
  let S := G.edgeFinset.map (⟨_, Finset.singleton_injective⟩ : Sym2 V ↪ Finset (Sym2 V))
  have h : insert ∅ S ⊆ matchings G.edgeFinset := by
    intro M hm
    rcases mem_insert.mp hm with rfl | hm
    · simp [mem_matchings]
    · obtain ⟨e, he, rfl⟩ := mem_map.mp hm
      simpa [mem_matchings] using he
  have hn : ∅ ∉ S := by simp [S, mem_map]
  simpa [index_eq_card, card_insert_of_notMem hn, S] using card_le_card h

set_option linter.unusedDecidableInType false in
set_option linter.unusedFintypeInType false in
/-- The empty matching contributes one. -/
theorem one_le_hosoyaIndex : 1 ≤ hosoyaIndex G := by
  classical
  have := card_edges_add_one_le G
  omega

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private theorem index_one_of_bot [Finite V] (h : G = ⊥) : hosoyaIndex G = 1 := by
  classical
  let := Fintype.ofFinite V
  have he : G.edgeFinset = ∅ := G.edgeFinset_eq_empty.mpr h
  rw [index_eq_card, he]
  have hm : matchings (∅ : Finset (Sym2 V)) = {∅} := by
    ext M
    simp only [mem_matchings, subset_empty, mem_singleton]
    constructor
    · exact And.left
    · rintro rfl
      simp
  simp [hm]

set_option linter.unusedDecidableInType false in
set_option linter.unusedFintypeInType false in
/-- Index of the edgeless graph. -/
@[simp, nolint unusedArguments]
theorem hosoyaIndex_bot {V : Type*} [DecidableEq V] [Fintype V] :
    hosoyaIndex (⊥ : SimpleGraph V) = 1 := index_one_of_bot _ rfl

set_option linter.unusedDecidableInType false in
set_option linter.unusedFintypeInType false in
/-- Criterion for index one. -/
theorem hosoyaIndex_eq_one_iff : hosoyaIndex G = 1 ↔ G = ⊥ := by
  classical
  constructor
  · intro h
    have := card_edges_add_one_le G
    exact G.edgeFinset_eq_empty.mp (card_eq_zero.mp (by omega))
  · exact index_one_of_bot G

omit [Fintype V] in
private theorem endpoint_map (f : V ↪ W) (e : Sym2 V) :
    (f.sym2Map e).toFinset = e.toFinset.map f := by
  induction e using Sym2.inductionOn with
  | _ x y => simp [Sym2.toFinset_mk_eq]

omit [Fintype V] in
private theorem matchings_map (f : V ↪ W) (E : Finset (Sym2 V)) :
    matchings (E.map f.sym2Map) = (matchings E).map (mapEmbedding f.sym2Map).toEmbedding := by
  classical
  have hd (M : Finset (Sym2 V)) :
      ((M.map f.sym2Map : Finset (Sym2 W)) : Set (Sym2 W)).PairwiseDisjoint Sym2.toFinset ↔
        (M : Set (Sym2 V)).PairwiseDisjoint Sym2.toFinset := by
    unfold Set.PairwiseDisjoint Set.Pairwise
    simp only [mem_coe, mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
      Function.onFun, endpoint_map, disjoint_map, ne_eq, EmbeddingLike.apply_eq_iff_eq]
  ext M
  simp only [mem_matchings, mem_map, RelEmbedding.coe_toEmbedding, mapEmbedding_apply]
  constructor
  · rintro ⟨hs, hp⟩
    obtain ⟨N, hN, rfl⟩ := subset_map_iff.mp hs
    exact ⟨N, ⟨hN, (hd N).mp hp⟩, rfl⟩
  · rintro ⟨N, ⟨hs, hp⟩, rfl⟩
    exact ⟨map_subset_map.mpr hs, (hd N).mpr hp⟩

set_option linter.unusedDecidableInType false in
set_option linter.unusedFintypeInType false in
/-- Isomorphisms preserve the Hosoya index. -/
theorem hosoyaIndex_iso [Fintype W] {H : SimpleGraph W} [DecidableRel H.Adj] (f : G ≃g H) :
    hosoyaIndex G = hosoyaIndex H := by
  classical
  let e := f.toEquiv.toEmbedding
  have hg : G.map e = H := by
    ext x y
    obtain ⟨x, rfl⟩ := f.surjective x
    obtain ⟨y, rfl⟩ := f.surjective y
    exact (map_adj_apply (f := e)).trans f.map_adj_iff.symm
  have he : G.edgeFinset.map e.sym2Map = H.edgeFinset := by
    classical
    rw [← edgeFinset_map]
    ext d
    simp only [mem_edgeFinset, hg]
  simp only [index_eq_card, ← he, matchings_map, card_map]

/-- Evaluation at the imaginary unit removes the alternating signs of the
matching polynomial after factoring out one power of the unit per vertex. -/
theorem matchingPoly_eval_I :
    (matchingPoly G).eval₂ (algebraMap ℝ ℂ) Complex.I =
      Complex.I ^ Fintype.card V * (hosoyaIndex G : ℂ) := by
  rw [matchingPoly_eq_sum, eval₂_finsetSum, hosoyaIndex_eq_sum_matchingCount, Nat.cast_sum, mul_sum]
  apply sum_congr rfl
  intro k hk
  have hk' := mem_range.mp hk
  have hpow : Complex.I ^ (Fintype.card V) =
      Complex.I ^ (Fintype.card V - 2*k) * (-1)^k := by
    conv_lhs => rw [show Fintype.card V = (Fintype.card V - 2*k) + 2*k by omega, pow_add,
      pow_mul, Complex.I_sq]
  simp [eval₂_mul, eval₂_pow, hpow]
  ring

/-- Induced graph after removing a finite set of vertices. -/
abbrev deleteVertices (s : Finset V) := G.induce ((univ \ s : Finset V) : Set V)

private theorem card_after_delete (s : Finset V) :
    Fintype.card ↥((univ \ s : Finset V) : Set V) + s.card = Fintype.card V := by
  rw [show Fintype.card ↥((univ \ s : Finset V) : Set V) = (univ \ s).card from Fintype.card_coe _,
    card_sdiff_add_card_eq_card (subset_univ _), card_univ]

private theorem I_pow_delete_pair {v w : V} (hne : v ≠ w) :
    Complex.I ^ Fintype.card ↥((univ \ {v,w} : Finset V) : Set V) =
      -(Complex.I ^ Fintype.card V) := by
  have h := card_after_delete ({v,w} : Finset V)
  rw [card_pair hne] at h
  rw [← h, pow_add, Complex.I_sq]
  ring

set_option linter.unusedDecidableInType false in
/-- Edge deletion recurrence. -/
theorem hosoyaIndex_delete_edge {v w : V} (h : G.Adj v w) :
    hosoyaIndex G = hosoyaIndex (G.deleteEdges {s(v,w)}) +
      hosoyaIndex (deleteVertices G {v,w}) := by
  have he := congrArg (eval₂ (algebraMap ℝ ℂ) Complex.I) (matchingPoly_delete_edge G h)
  simp only [eval₂_sub, matchingPoly_eval_I, I_pow_delete_pair h.ne, neg_mul, sub_neg_eq_add,
    ← mul_add] at he
  exact_mod_cast mul_left_cancel₀ (pow_ne_zero _ Complex.I_ne_zero) he

/-- Vertex deletion recurrence. -/
theorem hosoyaIndex_delete_vertex (v : V) :
    hosoyaIndex G = hosoyaIndex (deleteVertices G {v}) +
      ∑ w ∈ G.neighborFinset v, hosoyaIndex (deleteVertices G {v,w}) := by
  have he := congrArg (eval₂ (algebraMap ℝ ℂ) Complex.I) (matchingPoly_delete_vertex G v)
  have hn := card_after_delete ({v} : Finset V)
  rw [card_singleton] at hn
  simp only [eval₂_sub, eval₂_mul, eval₂_X, eval₂_finsetSum, matchingPoly_eval_I,
    ← mul_assoc, ← pow_succ', hn] at he
  have hs := sum_congr (s₁ := G.neighborFinset v) (s₂ := G.neighborFinset v) rfl
    (fun w hw => congrArg (· * (hosoyaIndex (deleteVertices G {v,w}) : ℂ))
      (I_pow_delete_pair ((G.mem_neighborFinset v w).mp hw).ne))
  rw [hs, ← mul_sum, neg_mul, sub_neg_eq_add, ← mul_add] at he
  exact_mod_cast mul_left_cancel₀ (pow_ne_zero _ Complex.I_ne_zero) he

/-- Recurrence at a leaf. -/
theorem hosoyaIndex_leaf {v w : V} (h : G.neighborFinset v = {w}) :
    hosoyaIndex G = hosoyaIndex (deleteVertices G {v}) + hosoyaIndex (deleteVertices G {v,w}) := by
  simpa [h] using hosoyaIndex_delete_vertex G v

set_option linter.unusedDecidableInType false in
set_option linter.unusedFintypeInType false in
/-- Multiplicativity on disjoint unions. -/
theorem hosoyaIndex_disjoint_union [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj] :
    hosoyaIndex (G ⊕g H) = hosoyaIndex G * hosoyaIndex H := by
  have he := congrArg (eval₂ (algebraMap ℝ ℂ) Complex.I) (matchingPoly_disjoint_union G H)
  simp only [eval₂_mul, matchingPoly_eval_I, Fintype.card_sum, pow_add] at he
  have hc : Complex.I ^ (Fintype.card V + Fintype.card W) * (hosoyaIndex (G ⊕g H) : ℂ) =
      Complex.I ^ (Fintype.card V + Fintype.card W) * ((hosoyaIndex G : ℂ) * hosoyaIndex H) := by
    rw [pow_add, he]
    ring
  exact_mod_cast mul_left_cancel₀ (pow_ne_zero _ Complex.I_ne_zero) hc

private noncomputable abbrev indexOn (s : Set V) := hosoyaIndex (G.induce s)

omit [DecidableEq V] [DecidableRel G.Adj] in
private theorem indexOn_union (s t : Set V) (hd : Disjoint s t)
    (ha : ∀ x ∈ s, ∀ y ∈ t, ¬G.Adj x y) :
    indexOn G (s ∪ t) = indexOn G s * indexOn G t := by
  classical
  let f : (G.induce s ⊕g G.induce t) ≃g G.induce (s ∪ t) := {
    (Equiv.Set.union hd).symm with
    map_rel_iff' := by
      rintro (x | x) (y | y)
      · rfl
      · exact iff_of_false (ha _ x.prop _ y.prop) (not_adj_sum_inl_inr _ _)
      · exact iff_of_false (fun h => ha _ y.prop _ x.prop h.symm) (fun h =>
        not_adj_sum_inl_inr _ _ h.symm)
      · rfl }
  exact (hosoyaIndex_iso _ f).symm.trans (hosoyaIndex_disjoint_union _ _)

/-- All components participate, including singleton components and the empty product. -/
theorem hosoyaIndex_connectedComponents :
    hosoyaIndex G = ∏ c : G.ConnectedComponent, hosoyaIndex c.toSimpleGraph := by
  classical
  let U (s : Finset G.ConnectedComponent) : Set V := {v | G.connectedComponentMk v ∈ s}
  have h (s : Finset G.ConnectedComponent) :
      indexOn G (U s) = ∏ c ∈ s, hosoyaIndex c.toSimpleGraph := by
    induction s using Finset.induction_on with
    | empty =>
      have hu : U ∅ = ∅ := by ext; simp [U]
      rw [hu, prod_empty]
      apply (hosoyaIndex_eq_one_iff _).mpr
      exact Subsingleton.elim _ _
    | @insert c s hc ih =>
      have hu : U (insert c s) = c.supp ∪ U s := by ext; simp [U]
      have hd : Disjoint c.supp (U s) := Set.disjoint_left.mpr fun x hx hs =>
        hc ((ConnectedComponent.mem_supp_iff _ _).mp hx ▸ hs)
      have ha (x : V) (hx : x ∈ c.supp) (y : V) (hy : y ∈ U s) (hadj : G.Adj x y) : False :=
        Set.disjoint_left.mp hd (c.mem_supp_of_adj_mem_supp hx hadj) hy
      rw [hu, indexOn_union _ _ _ hd ha, prod_insert hc, ← ih]
      rfl
  have hu : U univ = Set.univ := by ext; simp [U]
  have hh := h univ
  rw [hu] at hh
  exact (hosoyaIndex_iso _ (induceUnivIso G)).symm.trans hh

private def initialPathIso {n k : ℕ} (s : Finset (Fin n)) (hk : k ≤ n)
    (hs : ∀ i : Fin n, i ∈ s ↔ i.val < k) :
    (pathGraph n).induce (s : Set (Fin n)) ≃g pathGraph k where
  toFun x := ⟨x.val.val, (hs _).mp x.prop⟩
  invFun y := ⟨⟨y.val, lt_of_lt_of_le y.isLt hk⟩, (hs _).mpr y.isLt⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := by intro a b; simp only [induce_adj, pathGraph_adj]; rfl

private theorem path_recurrence (n : ℕ) :
    hosoyaIndex (pathGraph (n + 2)) =
      hosoyaIndex (pathGraph (n + 1)) + hosoyaIndex (pathGraph n) := by
  let a : Fin (n + 2) := ⟨n + 1, by omega⟩
  let b : Fin (n + 2) := ⟨n, by omega⟩
  have hn : (pathGraph (n + 2)).neighborFinset a = {b} := by
    ext i
    simp [pathGraph_adj, a, b, Fin.ext_iff]
    omega
  rw [hosoyaIndex_leaf _ hn]
  congr 1
  · apply hosoyaIndex_iso _ (initialPathIso _ (by omega) ?_)
    intro i
    simp [a, Fin.ext_iff]
    omega
  · apply hosoyaIndex_iso _ (initialPathIso _ (by omega) ?_)
    intro i
    simp [a, b, Fin.ext_iff]
    omega

/-- Index of a path. -/
theorem hosoyaIndex_path (n : ℕ) : hosoyaIndex (pathGraph n) = Nat.fib (n + 1) := by
  induction n using Nat.twoStepInduction with
  | zero => rw [index_eq_card]; decide
  | one => rw [index_eq_card]; decide
  | more n h₀ h₁ => rw [path_recurrence, h₀, h₁, Nat.fib_add_two (n := n + 1), Nat.add_comm]

private theorem cycle_adj_ends (n : ℕ) (x y : Fin (n + 3)) :
    (cycleGraph (n + 3)).Adj x y ↔ (pathGraph (n + 3)).Adj x y ∨
      (x.val = 0 ∧ y.val = n + 2) ∨ (y.val = 0 ∧ x.val = n + 2) := by
  rw [cycleGraph_adj', pathGraph_adj]
  have hxy := Fin.coe_int_sub_eq_ite x y
  have hyx := Fin.coe_int_sub_eq_ite y x
  simp only [Fin.le_def] at hxy hyx
  split_ifs at hxy hyx <;> omega

private def cycleInteriorIso (n : ℕ) :
    deleteVertices (cycleGraph (n + 3)) {0, Fin.last (n + 2)} ≃g pathGraph (n + 1) := by
  let S := (univ \ {0, Fin.last (n + 2)} : Finset (Fin (n + 3)))
  have hs (i : Fin (n + 3)) : i ∈ S ↔ 0 < i.val ∧ i.val < n + 2 := by
    simp only [S, mem_sdiff, mem_univ, true_and, mem_insert, mem_singleton, Fin.ext_iff,
      Fin.val_zero, Fin.val_last]
    omega
  change (cycleGraph (n + 3)).induce (S : Set _) ≃g _
  refine {
    toFun := fun x => ⟨x.val.val - 1, by have := (hs _).mp x.prop; omega⟩
    invFun := fun y => ⟨⟨y.val + 1, by omega⟩, (hs _).mpr (by dsimp; omega)⟩
    left_inv := ?_
    right_inv := ?_
    map_rel_iff' := ?_ }
  · intro x
    apply Subtype.ext
    apply Fin.ext
    change x.val.val - 1 + 1 = x.val.val
    have := (hs _).mp x.prop
    omega
  · intro x
    apply Fin.ext
    exact Nat.add_sub_cancel _ _
  · intro x y
    have hx := (hs _).mp x.prop
    have hy := (hs _).mp y.prop
    simp only [pathGraph_adj, induce_adj, cycle_adj_ends, Equiv.coe_fn_mk]
    omega

/-- Removing the closing edge leaves a path, and using it leaves the interior path. -/
theorem hosoyaIndex_cycle (n : ℕ) (hn : 3 ≤ n) :
    hosoyaIndex (cycleGraph n) = Nat.fib (n + 1) + Nat.fib (n-1) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k+3 := ⟨n-3, by omega⟩
  let z : Fin (k+3) := 0
  let l := Fin.last (k+2)
  have he : (cycleGraph (k+3)).Adj z l := (cycle_adj_ends ..).mpr (Or.inr (Or.inl ⟨rfl,rfl⟩))
  have hp : (cycleGraph (k+3)).deleteEdges {s(z,l)} = pathGraph (k+3) := by
    ext x y
    simp only [deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff, cycle_adj_ends,
      pathGraph_adj, Fin.ext_iff]
    simp only [z, l, Fin.val_zero, Fin.val_last]
    omega
  rw [hosoyaIndex_delete_edge _ he, hp, hosoyaIndex_iso _ (cycleInteriorIso k),
    hosoyaIndex_path, hosoyaIndex_path]
  rfl

set_option linter.unusedDecidableInType false in
/-- Index of a star. -/
theorem hosoyaIndex_star (v : V) : hosoyaIndex (starGraph v) = Fintype.card V := by
  classical
  have hh (s : Finset V) (hv : v ∈ s) : hosoyaIndex (deleteVertices (starGraph v) s) = 1 := by
    apply (hosoyaIndex_eq_one_iff _).mpr
    ext x y
    have hx : x.val ≠ v := fun h => (mem_sdiff.mp x.prop).2 (h ▸ hv)
    have hy : y.val ≠ v := fun h => (mem_sdiff.mp y.prop).2 (h ▸ hv)
    simp [deleteVertices, starGraph_adj, hx, hy]
  have hn : (starGraph v).neighborFinset v = univ.erase v := by
    ext x
    simp [ne_comm]
  rw [hosoyaIndex_delete_vertex _ v, hh _ (mem_singleton_self _), hn]
  simp_rw [hh _ (mem_insert_self ..)]
  rw [sum_const, smul_eq_mul, mul_one, card_erase_of_mem (mem_univ _), card_univ]
  have := Fintype.card_pos_iff.mpr ⟨v⟩
  omega

universe u

/-- Deleting a leaf and its neighbor can disconnect a tree, so the induction
bounds all forests. A spanning tree of the complete graph extending the forest
provides a vertex of degree at most one, even when the forest is disconnected. -/
private theorem forest_bound (n : ℕ) :
    ∀ {A : Type u} [Fintype A] (H : SimpleGraph A),
      Fintype.card A = n → H.IsAcyclic → hosoyaIndex H ≤ Nat.fib (n + 1) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro A _ H hn hF
    classical
    by_cases hsmall : n ≤ 1
    · have : Subsingleton A := Fintype.card_le_one_iff_subsingleton.mp (hn ▸ hsmall)
      rw [(hosoyaIndex_eq_one_iff H).mpr (Subsingleton.elim H ⊥)]
      exact Nat.fib_pos.mpr (by omega)
    obtain ⟨k, rfl⟩ : ∃ k, n = k+2 := ⟨n-2, by omega⟩
    have : Nontrivial A := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨T, hHT, _, hT⟩ :=
      (connected_top (V := A)).exists_isTree_le_of_le_of_isAcyclic (le_top (a := H)) hF
    obtain ⟨v, hv⟩ := hT.exists_vert_degree_one_of_nontrivial
    have hd : (H.neighborFinset v).card ≤ 1 := by
      rw [← hv, ← card_neighborFinset_eq_degree]
      exact card_le_card fun w hw => (T.mem_neighborFinset v w).mpr
        (hHT ((H.mem_neighborFinset v w).mp hw))
    have h1 := card_after_delete ({v} : Finset A)
    rw [card_singleton] at h1
    have hb := ih (k+1) (by omega) (deleteVertices H {v}) (by omega) (hF.induce _)
    have hm (w : A) (hw : w ∈ H.neighborFinset v) :
        hosoyaIndex (deleteVertices H {v,w}) ≤ Nat.fib (k+1) := by
      have h2 := card_after_delete ({v,w} : Finset A)
      rw [card_pair ((H.mem_neighborFinset v w).mp hw).ne] at h2
      exact ih k (by omega) _ (by omega) (hF.induce _)
    have hs := sum_le_sum hm
    simp only [sum_const, smul_eq_mul] at hs
    have hl := Nat.mul_le_mul_right (Nat.fib (k+1)) hd
    rw [hosoyaIndex_delete_vertex H v, Nat.fib_add_two (n := k+1)]
    omega

set_option linter.unusedDecidableInType false in
/-- Fibonacci upper bound for forests. -/
@[nolint unusedArguments]
theorem hosoyaIndex_le_fib_of_isAcyclic {V : Type*} [DecidableEq V] [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (h : G.IsAcyclic) :
    hosoyaIndex G ≤ Nat.fib (Fintype.card V + 1) := forest_bound _ _ rfl h

set_option linter.unusedDecidableInType false in
/-- Lower and upper bounds for trees. -/
theorem hosoyaIndex_tree_bounds (h : G.IsTree) :
    Fintype.card V ≤ hosoyaIndex G ∧ hosoyaIndex G ≤ Nat.fib (Fintype.card V + 1) :=
  ⟨h.card_edgeFinset ▸ card_edges_add_one_le G, hosoyaIndex_le_fib_of_isAcyclic G h.isAcyclic⟩

private theorem lt_fib_succ_of_four_le (n : ℕ) (hn : 4 ≤ n) : n < Nat.fib (n + 1) := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have hp : 0 < Nat.fib k := Nat.fib_pos.mpr (by omega)
    rw [Nat.fib_add_two]
    omega

set_option linter.unusedDecidableInType false in
/-- The star has smaller index than the path. -/
theorem hosoyaIndex_star_lt_path (v : V) (hn : 4 ≤ Fintype.card V) :
    hosoyaIndex (starGraph v) < hosoyaIndex (pathGraph (Fintype.card V)) := by
  rw [hosoyaIndex_star, hosoyaIndex_path]
  exact lt_fib_succ_of_four_le _ hn

/-- 2-methylbutane has a central carbon bonded to two methyl groups and an ethyl group. -/
def isopentaneGraph : SimpleGraph (Fin 5) :=
  fromRel fun x y => (x = 0 ∧ (y = 1 ∨ y = 2 ∨ y = 3)) ∨ (x = 3 ∧ y = 4)

instance : DecidableRel isopentaneGraph.Adj := by unfold isopentaneGraph; infer_instance

/-- Hosoya indices of the butane isomers. -/
theorem butane_isomers :
    hosoyaIndex (pathGraph 4) = 5 ∧ hosoyaIndex (starGraph (0 : Fin 4)) = 4 := by
  rw [hosoyaIndex_path, hosoyaIndex_star]
  decide

/-- Hosoya indices of the pentane isomers. -/
theorem pentane_isomers :
    hosoyaIndex (pathGraph 5) = 8 ∧ hosoyaIndex isopentaneGraph = 7 ∧
      hosoyaIndex (starGraph (0 : Fin 5)) = 5 := by
  rw [hosoyaIndex_path, hosoyaIndex_star, index_eq_card]
  decide

end FormalChem.Structure.HosoyaIndex
