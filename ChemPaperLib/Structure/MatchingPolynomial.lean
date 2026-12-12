import ChemPaperLib.Structure.SachsTheorem
import Mathlib.Combinatorics.SimpleGraph.Star
import Mathlib.Combinatorics.SimpleGraph.Sum

/-!
# Matching and acyclic polynomials of molecular graphs

## ModelAssumptions

The molecular skeleton is a finite simple undirected graph. Each unordered edge
represents one bond, independently of bond order. Each matching contributes a
factor of `-1` per occupied edge and a factor of `X` per uncovered vertex.
Only the identification with the adjacency characteristic polynomial requires
acyclicity. All coefficients and polynomial identities are over the real numbers.

Reference: I. Gutman, *The acyclic polynomial of a graph*, Publ. Inst. Math.
(Beograd) 22 (1977), 63–69.
-/

namespace ChemPaperLib.Structure.MatchingPolynomial

open Finset SimpleGraph Polynomial
open scoped Classical
open ChemPaperLib.Structure.SachsTheorem

noncomputable section

variable {V W : Type*} [DecidableEq V] [DecidableEq W]

private def separated (M : Finset (Sym2 V)) : Prop :=
  (M : Set (Sym2 V)).PairwiseDisjoint Sym2.toFinset

private def families (E : Finset (Sym2 V)) : Finset (Finset (Sym2 V)) := by
  classical exact E.powerset.filter separated

private theorem mem_families {E M : Finset (Sym2 V)} :
    M ∈ families E ↔ M ⊆ E ∧ separated M := by
  classical simp [families]

private def covered (M : Finset (Sym2 V)) := M.biUnion Sym2.toFinset

private def term (n k : ℕ) : ℝ[X] := C ((-1 : ℝ) ^ k) * X ^ (n - 2 * k)

private def enumerator (n : ℕ) (E : Finset (Sym2 V)) : ℝ[X] :=
  ∑ M ∈ families E, term n M.card

variable [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The additional graph hypothesis for the forest characteristic-polynomial identity. -/
abbrev ModelAssumptions (F : SimpleGraph V) : Prop := F.IsAcyclic

/-- Sum of the signed monomials of the disjoint edge sets. -/
def matchingPoly : ℝ[X] := enumerator (Fintype.card V) G.edgeFinset

private theorem covered_card {M : Finset (Sym2 V)} (h : M ∈ families G.edgeFinset) :
    (covered M).card = 2 * M.card := by
  obtain ⟨hsub, hd⟩ := mem_families.mp h
  rw [covered, card_biUnion hd, sum_const_nat (m := 2)
    (fun e he => G.card_toFinset_mem_edgeFinset ⟨e, hsub he⟩), Nat.mul_comm]

omit [Fintype V] in
private theorem endpoint_map (f : V ↪ W) (e : Sym2 V) :
    (f.sym2Map e).toFinset = e.toFinset.map f := by
  induction e using Sym2.inductionOn with
  | _ x y => simp [Sym2.toFinset_mk_eq]

omit [Fintype V] in
private theorem separated_map (f : V ↪ W) (M : Finset (Sym2 V)) :
    separated (M.map f.sym2Map) ↔ separated M := by
  unfold separated Set.PairwiseDisjoint Set.Pairwise
  simp only [mem_coe, mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
    Function.onFun, endpoint_map, disjoint_map, ne_eq, EmbeddingLike.apply_eq_iff_eq]

omit [Fintype V] in
private theorem families_map (f : V ↪ W) (E : Finset (Sym2 V)) :
    families (E.map f.sym2Map) = (families E).map (mapEmbedding f.sym2Map).toEmbedding := by
  classical
  ext M
  simp only [mem_families, mem_map, RelEmbedding.coe_toEmbedding, mapEmbedding_apply]
  constructor
  · rintro ⟨hs, hd⟩
    obtain ⟨N, hN, rfl⟩ := subset_map_iff.mp hs
    exact ⟨N, ⟨hN, (separated_map f N).mp hd⟩, rfl⟩
  · rintro ⟨N, ⟨hs, hd⟩, rfl⟩
    exact ⟨map_subset_map.mpr hs, (separated_map f N).mpr hd⟩

omit [Fintype V] in
private theorem enumerator_map (f : V ↪ W) (E : Finset (Sym2 V)) (n : ℕ) :
    enumerator n (E.map f.sym2Map) = enumerator n E := by
  classical simp [enumerator, families_map]

private theorem induced_edges (s : Finset V) :
    (G.induce (s : Set V)).edgeFinset.map
      (Function.Embedding.subtype (· ∈ (s : Set V))).sym2Map = G.edgeFinset ∩ s.sym2 := by
  classical
  ext e
  induction e using Sym2.inductionOn with
  | _ x y =>
    simp [Finset.mem_map, Sym2.exists]
    grind [Adj.symm]

private theorem matchingPoly_induce (s : Finset V) :
    matchingPoly (G.induce (s : Set V)) = enumerator s.card (G.edgeFinset ∩ s.sym2) := by
  classical
  rw [matchingPoly, show Fintype.card ↥(s : Set V) = s.card from Fintype.card_coe _,
    ← enumerator_map (Function.Embedding.subtype (· ∈ (s : Set V))), induced_edges]

omit [Fintype V] in
private theorem mem_covered {M : Finset (Sym2 V)} {x : V} :
    x ∈ covered M ↔ ∃ e ∈ M, x ∈ e := by
  simp [covered, Sym2.mem_toFinset]

omit [Fintype V] in
private theorem covered_map (f : V ↪ W) (M : Finset (Sym2 V)) :
    covered (M.map f.sym2Map) = (covered M).map f := by
  classical
  ext y
  simp [covered, mem_map, mem_biUnion]
  grind

/-! ## Correspondence with Sachs figures -/

private abbrev Full := ↥((families G.edgeFinset).filter (fun M => covered M = univ))

private def fullSubgraph (M : Full G) : G.Subgraph where
  verts := Set.univ
  Adj x y := s(x,y) ∈ M.val
  adj_sub h := G.mem_edgeSet.mp (G.mem_edgeFinset.mp
    ((mem_families.mp (mem_filter.mp M.prop).1).1 h))
  edge_vert _ := trivial
  symm := ⟨fun _ _ h => Sym2.eq_swap ▸ h⟩

private theorem fullSubgraph_perfect (M : Full G) : (fullSubgraph G M).IsPerfectMatching := by
  apply Subgraph.isPerfectMatching_iff.mpr
  intro x
  have hx : x ∈ covered M.val := by rw [(mem_filter.mp M.prop).2]; exact mem_univ x
  obtain ⟨e, he, hx⟩ := mem_covered.mp hx
  obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.mp hx
  refine ⟨y, he, fun z hz => ?_⟩
  change s(x,z) ∈ M.val at hz
  have hpair : s(x,z) = s(x,y) := by
    by_contra hn
    have hd := (mem_families.mp (mem_filter.mp M.prop).1).2 hz he hn
    exact disjoint_left.mp hd (Sym2.mem_toFinset.mpr (Sym2.mem_mk_left ..))
      (Sym2.mem_toFinset.mpr (Sym2.mem_mk_left ..))
  grind [Sym2.eq_iff]

private def fullEquiv : Full G ≃ {N : G.Subgraph // N.IsPerfectMatching} := by
  classical
  apply Equiv.ofBijective (fun M => ⟨fullSubgraph G M, fullSubgraph_perfect G M⟩)
  constructor
  · intro M N h
    have he := congrArg Subtype.val h
    apply Subtype.ext
    ext e
    induction e using Sym2.inductionOn with
    | _ x y => exact (congrArg (fun K : G.Subgraph => K.Adj x y) he).to_iff
  · rintro ⟨N, hN⟩
    let M := N.edgeSet.toFinset
    have hm : M ∈ families G.edgeFinset := by
      apply mem_families.mpr
      constructor
      · intro e he
        exact G.mem_edgeFinset.mpr (N.edgeSet_subset (Set.mem_toFinset.mp he))
      · intro e he d hd hne
        apply Finset.disjoint_left.mpr
        intro x hx hy
        obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.mp (Sym2.mem_toFinset.mp hx)
        obtain ⟨z, rfl⟩ := Sym2.mem_iff_exists.mp (Sym2.mem_toFinset.mp hy)
        have hxy : N.Adj x y := Set.mem_toFinset.mp he
        have hxz : N.Adj x z := Set.mem_toFinset.mp hd
        exact hne (congrArg (fun t => s(x,t)) (hN.1.eq_of_adj_left hxy hxz))
    have hc : covered M = univ := by
      apply eq_univ_iff_forall.mpr
      intro x
      obtain ⟨y, hy, _⟩ := Subgraph.isPerfectMatching_iff.mp hN x
      exact mem_covered.mpr ⟨s(x,y), Set.mem_toFinset.mpr hy, Sym2.mem_mk_left ..⟩
    refine ⟨⟨M, mem_filter.mpr ⟨hm, hc⟩⟩, Subtype.ext (Subgraph.ext hN.2.verts_eq_univ.symm ?_)⟩
    exact funext₂ fun x y => propext Set.mem_toFinset

omit [Fintype V] in
private theorem covered_subset_iff {M : Finset (Sym2 V)} {s : Finset V} :
    covered M ⊆ s ↔ M ⊆ s.sym2 := by
  constructor
  · intro h e he
    exact mem_sym2_iff.mpr fun x hx => h (mem_covered.mpr ⟨e, he, hx⟩)
  · intro h x hx
    obtain ⟨e, he, hx⟩ := mem_covered.mp hx
    exact mem_sym2_iff.mp (h he) x hx

private theorem support_fiber (s : Finset V) :
    ((families G.edgeFinset).filter (fun M => covered M = s)).card =
      ((sachsFigures (G.induce (s : Set V))).filter (fun F => cycleCount F = 0)).card := by
  classical
  let H := G.induce (s : Set V)
  let f := Function.Embedding.subtype (· ∈ (s : Set V))
  have hu : (univ : Finset ↥(s : Set V)).map f = s := by ext; simp [f]
  have hE : H.edgeFinset.map f.sym2Map = G.edgeFinset ∩ s.sym2 := by
    simpa [H, f] using induced_edges G s
  have he : (families G.edgeFinset).filter (fun M => covered M = s) =
      ((families H.edgeFinset).filter (fun M => covered M = univ)).map
        (mapEmbedding f.sym2Map).toEmbedding := by
    ext M
    simp only [mem_filter, mem_map, RelEmbedding.coe_toEmbedding, mapEmbedding_apply]
    constructor
    · rintro ⟨hm, hc⟩
      have hh : M ∈ families (H.edgeFinset.map f.sym2Map) := by
        rw [hE]
        exact mem_families.mpr ⟨subset_inter (mem_families.mp hm).1
          (covered_subset_iff.mp hc.le), (mem_families.mp hm).2⟩
      rw [families_map] at hh
      obtain ⟨N, hN, rfl⟩ := mem_map.mp hh
      change covered (N.map f.sym2Map) = s at hc
      rw [covered_map] at hc
      exact ⟨N, ⟨hN, map_injective _ (hc.trans hu.symm)⟩, rfl⟩
    · rintro ⟨N, ⟨hN, hc⟩, rfl⟩
      have hh : N.map f.sym2Map ∈ families (H.edgeFinset.map f.sym2Map) := by
        rw [families_map]
        exact mem_map_of_mem _ hN
      rw [hE] at hh
      exact ⟨mem_families.mpr ⟨(mem_families.mp hh).1.trans inter_subset_left,
        (mem_families.mp hh).2⟩, by rw [covered_map, hc, hu]⟩
  rw [he, card_map, ← Fintype.card_coe, ← Fintype.card_coe]
  exact Fintype.card_congr ((fullEquiv H).trans (perfectMatchingEquiv H).symm)

/-- Sachs's count is the number of size-`k` subsets of the edge set whose
unordered pairs of endpoints are pairwise disjoint. -/
theorem matchingCount_eq_edge_sets (k : ℕ) :
    matchingCount G k = ((G.edgeFinset.powersetCard k).filter
      (fun (M : Finset (Sym2 V)) => (M : Set (Sym2 V)).PairwiseDisjoint Sym2.toFinset)).card := by
  classical
  let D := (families G.edgeFinset).filter (fun M => M.card = k)
  have hD : D = (G.edgeFinset.powersetCard k).filter
      (fun (M : Finset (Sym2 V)) => (M : Set (Sym2 V)).PairwiseDisjoint Sym2.toFinset) := by
    ext M
    simp [D, mem_families, separated, and_assoc, and_comm]
  rw [← hD, matchingCount]
  have hf (s : Finset V) (hs : s ∈ univ.powersetCard (2 * k)) :
      (families G.edgeFinset).filter (fun M => covered M = s) =
        D.filter (fun M => covered M = s) := by
    ext M
    simp only [D, mem_filter]
    have hh := (mem_powersetCard.mp hs).2
    constructor
    · rintro ⟨hm, hc⟩
      have := covered_card G hm
      rw [hc] at this
      exact ⟨⟨hm, by omega⟩, hc⟩
    · exact fun h => ⟨h.1.1, h.2⟩
  simp_rw [← support_fiber]
  calc
    _ = ∑ s ∈ univ.powersetCard (2 * k), (D.filter (fun M => covered M = s)).card :=
      sum_congr rfl fun s hs => congrArg card (hf s hs)
    _ = _ := by
      simpa using sum_fiberwise_of_maps_to (s := D) (t := univ.powersetCard (2 * k))
        (g := covered) (fun M hM => mem_powersetCard.mpr ⟨subset_univ _, by
          have h := mem_filter.mp hM
          rw [covered_card G h.1, h.2]⟩) (fun _ => (1 : ℕ))

private theorem count_fiber (k : ℕ) :
    ((families G.edgeFinset).filter (fun M => M.card = k)).card = matchingCount G k := by
  rw [matchingCount_eq_edge_sets]
  congr 1
  ext M
  simp [mem_families, separated, and_assoc, and_comm]

@[simp] theorem matchingCount_zero : matchingCount G 0 = 1 := by
  rw [matchingCount_eq_edge_sets, powersetCard_zero, filter_true_of_mem]
  · simp
  · intro M hm
    obtain rfl := mem_singleton.mp hm
    simp

@[simp] theorem matchingCount_one : matchingCount G 1 = G.edgeFinset.card := by
  rw [matchingCount_eq_edge_sets, powersetCard_one, filter_true_of_mem]
  · simp
  · intro M hM
    obtain ⟨e, _, rfl⟩ := mem_map.mp hM
    simp

theorem matchingCount_eq_zero_of_lt {k : ℕ} (hk : Fintype.card V < 2 * k) :
    matchingCount G k = 0 := by
  rw [← count_fiber, card_eq_zero, eq_empty_iff_forall_notMem]
  intro M hM
  obtain ⟨hm, hc⟩ := mem_filter.mp hM
  have := (covered M).card_le_univ
  rw [covered_card G hm, hc] at this
  omega

/-! ## Coefficients and the forest identity -/

/-- The acyclic polynomial, grouped by the number of occupied edges. -/
theorem matchingPoly_eq_sum :
    matchingPoly G = ∑ k ∈ range (Fintype.card V / 2 + 1),
      C ((-1 : ℝ) ^ k * matchingCount G k) * X ^ (Fintype.card V - 2 * k) := by
  classical
  unfold matchingPoly enumerator
  rw [← sum_fiberwise_of_maps_to (g := card) (t := range (Fintype.card V / 2 + 1))
    (fun M hM => mem_range.mpr (by
      have := (covered M).card_le_univ
      rw [covered_card G hM] at this
      omega)) ]
  apply sum_congr rfl
  intro k hk
  calc
    _ = ∑ _M ∈ (families G.edgeFinset).filter (fun M => M.card = k), term (Fintype.card V) k :=
      sum_congr rfl fun M hm => by rw [(mem_filter.mp hm).2]
    _ = _ := by simp [count_fiber, term, nsmul_eq_mul, mul_assoc, mul_left_comm, mul_comm]

/-- Equal vertex counts and equal matching counts through half the order
determine the same polynomial, also for graphs on different vertex types. -/
theorem matchingPoly_eq_of_matchingCounts [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj]
    (hn : Fintype.card V = Fintype.card W)
    (hc : ∀ k ≤ Fintype.card W / 2, matchingCount G k = matchingCount H k) :
    matchingPoly G = matchingPoly H := by
  rw [matchingPoly_eq_sum, matchingPoly_eq_sum, hn]
  apply sum_congr rfl
  intro k hk
  rw [hc k (Nat.le_of_lt_succ (mem_range.mp hk))]

theorem matchingPoly_coeff_even (k : ℕ) (hk : 2 * k ≤ Fintype.card V) :
    (matchingPoly G).coeff (Fintype.card V - 2 * k) = (-1 : ℝ) ^ k * matchingCount G k := by
  rw [matchingPoly_eq_sum, finsetSum_coeff, sum_eq_single k]
  · simp only [coeff_C_mul_X_pow, ite_true]
  · intro j hj hjk
    rw [mem_range] at hj
    rw [coeff_C_mul_X_pow]
    split <;> first | omega | rfl
  · intro h
    exact False.elim (h (mem_range.mpr (by omega)))

theorem matchingPoly_coeff_odd {j : ℕ} (hj : j ≤ Fintype.card V) (ho : Odd j) :
    (matchingPoly G).coeff (Fintype.card V - j) = 0 := by
  obtain ⟨a, ha⟩ := ho
  rw [matchingPoly_eq_sum, finsetSum_coeff]
  apply sum_eq_zero
  intro k hk
  rw [mem_range] at hk
  rw [coeff_C_mul_X_pow]
  split <;> first | omega | rfl

private theorem degree_bound : (matchingPoly G).natDegree ≤ Fintype.card V := by
  rw [matchingPoly_eq_sum]
  apply natDegree_sum_le_of_forall_le
  intro k _
  exact (natDegree_C_mul_X_pow_le ..).trans (Nat.sub_le ..)

theorem matchingPoly_natDegree : (matchingPoly G).natDegree = Fintype.card V := by
  apply natDegree_eq_of_le_of_coeff_ne_zero (degree_bound G)
  have h := matchingPoly_coeff_even G 0 (by simp)
  rw [show (matchingPoly G).coeff (Fintype.card V) = 1 by simpa using h]
  exact one_ne_zero

theorem matchingPoly_monic : (matchingPoly G).Monic := by
  apply monic_of_natDegree_le_of_coeff_eq_one _ (degree_bound G)
  simpa using matchingPoly_coeff_even G 0 (by simp)

/-- Reflection in the origin gives the parity of the vertex count. -/
theorem matchingPoly_eval_neg (x : ℝ) :
    (matchingPoly G).eval (-x) = (-1 : ℝ) ^ (Fintype.card V) * (matchingPoly G).eval x := by
  rw [matchingPoly_eq_sum, eval_finsetSum, eval_finsetSum, mul_sum]
  apply sum_congr rfl
  intro k hk
  rw [mem_range] at hk
  have hs : (-1 : ℝ) ^ (Fintype.card V) = (-1 : ℝ) ^ (Fintype.card V - 2 * k) := by
    conv_lhs => rw [show Fintype.card V = (Fintype.card V - 2 * k) + 2 * k by omega, pow_add, pow_mul]
    norm_num
  simp only [eval_mul, eval_C, eval_pow, eval_X]
  rw [show -x = (-1) * x by ring, mul_pow, hs]
  ring

/-- In a forest the Sachs coefficient theorem counts only edge components. -/
theorem matchingPoly_eq_charPoly_of_isAcyclic (h : ModelAssumptions G) :
    matchingPoly G = charPoly G := by
  ext d
  by_cases hd : d ≤ Fintype.card V
  · let j := Fintype.card V - d
    have hj : j ≤ Fintype.card V := Nat.sub_le ..
    have he : d = Fintype.card V - j := by dsimp [j]; omega
    rw [he]
    rcases Nat.even_or_odd j with ⟨k, hk⟩ | ho
    · have h2 : j = 2 * k := by omega
      rw [h2] at hj ⊢
      rw [matchingPoly_coeff_even G k hj, forest_coeff_even G h k hj]
    · rw [matchingPoly_coeff_odd G hj ho, forest_coeff_odd G h hj ho]
  · rw [coeff_eq_zero_of_natDegree_lt (by rw [matchingPoly_natDegree]; omega),
      coeff_eq_zero_of_natDegree_lt (by rw [charPoly_natDegree]; omega)]

/-! ## Edge and vertex deletion -/

section Deletion

variable {A : Type*} [AddCommMonoid A]

private def avoiding (E : Finset (Sym2 V)) (s : Finset V) :=
  E.filter fun e => Disjoint s e.toFinset

private theorem avoiding_eq (E : Finset (Sym2 V)) (s : Finset V) :
    avoiding E s = E ∩ (univ \ s).sym2 := by
  ext e
  simp only [avoiding, mem_filter, mem_inter, mem_sym2_iff, mem_sdiff, mem_univ, true_and,
    Finset.disjoint_left, Sym2.mem_toFinset]
  grind

omit [Fintype V] in
private theorem edge_not_mem {E M : Finset (Sym2 V)} {e : Sym2 V}
    (h : M ∈ families (avoiding E e.toFinset)) : e ∉ M := by
  intro he
  have hd := (mem_filter.mp ((mem_families.mp h).1 he)).2
  exact (Sym2.toFinset_ne_empty e) (disjoint_self.mp hd)

omit [Fintype V] in
private theorem sum_containing (E : Finset (Sym2 V)) (e : Sym2 V) (he : e ∈ E)
    (f : Finset (Sym2 V) → A) :
    ∑ M ∈ (families E).filter (e ∈ ·), f M =
      ∑ M ∈ families (avoiding E e.toFinset), f (insert e M) := by
  classical
  symm
  apply sum_nbij' (insert e) (fun M => M.erase e)
  · intro M hm
    obtain ⟨hs, hd⟩ := mem_families.mp hm
    refine mem_filter.mpr ⟨mem_families.mpr ⟨insert_subset he
      (hs.trans (filter_subset ..)), ?_⟩, mem_insert_self ..⟩
    rw [separated, coe_insert, Set.pairwiseDisjoint_insert]
    exact ⟨hd, fun d hd _ => (mem_filter.mp (hs hd)).2⟩
  · intro M hm
    obtain ⟨hM, heM⟩ := mem_filter.mp hm
    obtain ⟨hs, hd⟩ := mem_families.mp hM
    apply mem_families.mpr
    refine ⟨?_, fun _ ha _ hb hn => hd (mem_of_mem_erase ha) (mem_of_mem_erase hb) hn⟩
    intro d hd'
    obtain ⟨hne, hmem⟩ := mem_erase.mp hd'
    exact mem_filter.mpr ⟨hs hmem, hd heM hmem hne.symm⟩
  · intro M hm
    exact erase_insert (edge_not_mem hm)
  · intro M hm
    exact insert_erase (mem_filter.mp hm).2
  · intro _ _
    rfl

omit [Fintype V] in
private theorem sum_omitting (E : Finset (Sym2 V)) (e : Sym2 V)
    (f : Finset (Sym2 V) → A) :
    ∑ M ∈ (families E).filter (e ∉ ·), f M = ∑ M ∈ families (E.erase e), f M := by
  congr 1
  ext M
  simp only [mem_filter, mem_families, subset_erase]
  tauto

private theorem size_after_delete (e : Sym2 V) (he : e ∈ G.edgeFinset) :
    (univ \ e.toFinset).card = Fintype.card V - 2 := by
  rw [card_sdiff_of_subset (subset_univ _), card_univ, G.card_toFinset_mem_edgeFinset ⟨e, he⟩]

private theorem induced_avoiding (s : Finset V) :
    matchingPoly (G.induce ((univ \ s : Finset V) : Set V)) =
      enumerator (univ \ s).card (avoiding G.edgeFinset s) := by
  rw [matchingPoly_induce, avoiding_eq]

private theorem containing_terms (e : Sym2 V) (he : e ∈ G.edgeFinset) :
    ∑ M ∈ (families G.edgeFinset).filter (e ∈ ·), term (Fintype.card V) M.card =
      -matchingPoly (G.induce ((univ \ e.toFinset : Finset V) : Set V)) := by
  classical
  rw [sum_containing _ _ he, induced_avoiding, size_after_delete _ _ he, enumerator, ← sum_neg_distrib]
  apply sum_congr rfl
  intro M hm
  rw [card_insert_of_notMem (edge_not_mem hm)]
  simp only [term, pow_succ, mul_neg_one, map_neg, neg_mul]
  congr 3
  omega

/-- Partition by use of an edge. Using it removes both of its endpoints. -/
theorem matchingPoly_delete_edge {u v : V} (h : G.Adj u v) :
    matchingPoly G = matchingPoly (G.deleteEdges {s(u,v)}) -
      matchingPoly (G.induce ((univ \ {u,v} : Finset V) : Set V)) := by
  classical
  have he : s(u,v) ∈ G.edgeFinset := G.mem_edgeFinset.mpr h
  have hE : (G.deleteEdges {s(u,v)}).edgeFinset = G.edgeFinset.erase s(u,v) := by
    ext d
    simp [SimpleGraph.edgeSet_deleteEdges, and_comm]
  have hsum := sum_filter_add_sum_filter_not (families G.edgeFinset) (s(u,v) ∈ ·)
    (fun M => term (Fintype.card V) M.card)
  rw [containing_terms G _ he, sum_omitting, Sym2.toFinset_mk_eq, ← hE] at hsum
  change -matchingPoly _ + matchingPoly (G.deleteEdges {s(u,v)}) = matchingPoly G at hsum
  rw [← hsum]
  abel

/-- The size-`k + 1` recurrence includes the empty remainder when `k = 0`. -/
theorem matchingCount_delete_edge {u v : V} (h : G.Adj u v) (k : ℕ) :
    matchingCount G (k + 1) = matchingCount (G.deleteEdges {s(u,v)}) (k + 1) +
      matchingCount (G.induce ((univ \ {u,v} : Finset V) : Set V)) k := by
  classical
  let S := (univ \ {u,v} : Finset V)
  let H := G.induce (S : Set V)
  have hn : Fintype.card ↥(S : Set V) = Fintype.card V - 2 :=
    (Fintype.card_coe S).trans (by
      simpa only [S, Sym2.toFinset_mk_eq] using size_after_delete G s(u,v) (G.mem_edgeFinset.mpr h))
  have htwo : 2 ≤ Fintype.card V := by
    have := (s(u,v).toFinset).card_le_univ
    rwa [G.card_toFinset_mem_edgeFinset ⟨_, G.mem_edgeFinset.mpr h⟩] at this
  by_cases hk : 2 * (k + 1) ≤ Fintype.card V
  · have hsmall : 2 * k ≤ Fintype.card ↥(S : Set V) := by omega
    have hx := congrArg (fun P : ℝ[X] => P.coeff (Fintype.card V - 2 * (k + 1)))
      (matchingPoly_delete_edge G h)
    change (matchingPoly G).coeff _ = (matchingPoly (G.deleteEdges {s(u,v)}) - matchingPoly H).coeff _ at hx
    rw [coeff_sub, matchingPoly_coeff_even _ _ hk, matchingPoly_coeff_even _ _ hk,
      show Fintype.card V - 2 * (k + 1) = Fintype.card ↥(S : Set V) - 2 * k by omega,
      matchingPoly_coeff_even H _ hsmall, pow_succ] at hx
    have hnz : (-1 : ℝ) ^ k ≠ 0 := pow_ne_zero _ (by norm_num)
    change matchingCount G (k + 1) = matchingCount _ (k + 1) + matchingCount H k
    exact_mod_cast (mul_left_cancel₀ hnz (by linear_combination -hx) :
      (matchingCount G (k + 1) : ℝ) = matchingCount (G.deleteEdges {s(u,v)}) (k + 1) + matchingCount H k)
  · change matchingCount G (k + 1) = matchingCount _ (k + 1) + matchingCount H k
    rw [matchingCount_eq_zero_of_lt _ (by omega : Fintype.card V < 2 * (k + 1)),
      matchingCount_eq_zero_of_lt _ (by omega : Fintype.card V < 2 * (k + 1)),
      matchingCount_eq_zero_of_lt H (by omega : Fintype.card ↥(S : Set V) < 2 * k), add_zero]

private theorem unique_partner {M : Finset (Sym2 V)} (hm : M ∈ families G.edgeFinset)
    {v : V} (hv : v ∈ covered M) : ∃! w, s(v,w) ∈ M := by
  obtain ⟨e, he, hx⟩ := mem_covered.mp hv
  obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp hx
  refine ⟨w, he, fun z hz => ?_⟩
  have hs : s(v,z) = s(v,w) := by
    by_contra hn
    exact Finset.disjoint_left.mp ((mem_families.mp hm).2 hz he hn)
      (Sym2.mem_toFinset.mpr (Sym2.mem_mk_left ..)) (Sym2.mem_toFinset.mpr (Sym2.mem_mk_left ..))
  grind [Sym2.eq_iff]

private theorem partner_indicator (v : V) (M : Finset (Sym2 V))
    (hM : M ∈ families G.edgeFinset) (a : A) :
    (if v ∈ covered M then a else 0) =
      ∑ w ∈ G.neighborFinset v, if s(v,w) ∈ M then a else 0 := by
  classical
  split_ifs with hv
  · obtain ⟨w, hw, hu⟩ := unique_partner G hM hv
    have hn : w ∈ G.neighborFinset v := (G.mem_neighborFinset v w).mpr
      (G.mem_edgeFinset.mp ((mem_families.mp hM).1 hw))
    rw [sum_eq_single w]
    · simp [hw]
    · intro z _ hzw
      have hz : s(v,z) ∉ M := fun h => hzw (hu z h)
      simp [hz]
    · exact fun h => (h hn).elim
  · symm
    apply sum_eq_zero
    intro w _
    have hnot : s(v,w) ∉ M := fun h => hv (mem_covered.mpr ⟨_, h, Sym2.mem_mk_left ..⟩)
    simp [hnot]

private theorem sum_by_partner (v : V) (f : Finset (Sym2 V) → A) :
    ∑ M ∈ (families G.edgeFinset).filter (v ∈ covered ·), f M =
      ∑ w ∈ G.neighborFinset v, ∑ M ∈ (families G.edgeFinset).filter (s(v,w) ∈ ·), f M := by
  classical
  simp only [sum_filter]
  rw [sum_comm]
  exact sum_congr rfl fun M hm => partner_indicator G v M hm (f M)

private theorem covered_terms (v : V) :
    ∑ M ∈ (families G.edgeFinset).filter (v ∈ covered ·), term (Fintype.card V) M.card =
      ∑ w ∈ G.neighborFinset v, -matchingPoly (G.induce ((univ \ {v,w} : Finset V) : Set V)) := by
  rw [sum_by_partner G]
  apply sum_congr rfl
  intro w hw
  have h := containing_terms G s(v,w) (G.mem_edgeFinset.mpr ((G.mem_neighborFinset v w).mp hw))
  rw [Sym2.toFinset_mk_eq] at h
  exact h

private theorem uncovered_terms (v : V) :
    ∑ M ∈ (families G.edgeFinset).filter (v ∉ covered ·), term (Fintype.card V) M.card =
      X * matchingPoly (G.induce ((univ \ {v} : Finset V) : Set V)) := by
  classical
  have he : (families G.edgeFinset).filter (v ∉ covered ·) = families (avoiding G.edgeFinset {v}) := by
    ext M
    simp only [mem_families, mem_filter, mem_covered, avoiding, subset_iff, disjoint_singleton_left,
      Sym2.mem_toFinset]
    grind
  rw [he, induced_avoiding, enumerator, mul_sum]
  apply sum_congr rfl
  intro M hm
  have hsub := (mem_families.mp hm).1
  have hG := mem_families.mpr ⟨hsub.trans (filter_subset ..), (mem_families.mp hm).2⟩
  have hS : covered M ⊆ (univ \ {v} : Finset V) := by
    apply covered_subset_iff.mpr
    rw [avoiding_eq] at hsub
    exact hsub.trans inter_subset_right
  have hb := card_le_card hS
  rw [covered_card G hG] at hb
  have hn := card_sdiff_add_card_eq_card (s := ({v} : Finset V)) (t := univ) (subset_univ _)
  simp only [card_singleton, card_univ] at hn
  rw [term, term, show Fintype.card V - 2 * M.card = ((univ \ {v} : Finset V).card - 2 * M.card) + 1 by omega, pow_succ]
  ring

/-- At a vertex a matching either leaves it uncovered or chooses a unique neighbor. -/
theorem matchingPoly_delete_vertex (v : V) :
    matchingPoly G = X * matchingPoly (G.induce ((univ \ {v} : Finset V) : Set V)) -
      ∑ w ∈ G.neighborFinset v, matchingPoly (G.induce ((univ \ {v,w} : Finset V) : Set V)) := by
  classical
  have h := sum_filter_add_sum_filter_not (families G.edgeFinset) (v ∈ covered ·)
    (fun M => term (Fintype.card V) M.card)
  rw [covered_terms, uncovered_terms, sum_neg_distrib] at h
  change _ = matchingPoly G at h
  rw [← h]
  abel

end Deletion

/-! ## Disjoint unions -/

omit [Fintype V] in
private theorem enumerator_union (E D : Finset (Sym2 V)) (n m : ℕ)
    (hc : ∀ e ∈ E, ∀ d ∈ D, Disjoint e.toFinset d.toFinset)
    (hn : ∀ M ∈ families E, 2 * M.card ≤ n) (hm : ∀ M ∈ families D, 2 * M.card ≤ m) :
    enumerator (n + m) (E ∪ D) = enumerator n E * enumerator m D := by
  classical
  have hED : Disjoint E D := Finset.disjoint_left.mpr fun _ he hd =>
    (Sym2.toFinset_ne_empty _) (disjoint_self.mp (hc _ he _ hd))
  unfold enumerator
  rw [sum_mul_sum]
  symm
  rw [← sum_product']
  apply sum_nbij' (fun p => p.1 ∪ p.2) (fun M => (M ∩ E, M ∩ D))
  · rintro ⟨L,R⟩ hp
    obtain ⟨hl, hr⟩ := mem_product.mp hp
    obtain ⟨hL, hl'⟩ := mem_families.mp hl
    obtain ⟨hR, hr'⟩ := mem_families.mp hr
    apply mem_families.mpr
    refine ⟨union_subset_union hL hR, ?_⟩
    rw [separated, coe_union, Set.pairwiseDisjoint_union]
    exact ⟨hl', hr', fun e he d hd _ => hc e (hL he) d (hR hd)⟩
  · intro M hM
    obtain ⟨_, hd⟩ := mem_families.mp hM
    apply mem_product.mpr
    exact ⟨mem_families.mpr ⟨inter_subset_right, fun _ ha _ hb hne =>
      hd (mem_inter.mp ha).1 (mem_inter.mp hb).1 hne⟩,
      mem_families.mpr ⟨inter_subset_right, fun _ ha _ hb hne =>
      hd (mem_inter.mp ha).1 (mem_inter.mp hb).1 hne⟩⟩
  · rintro ⟨L,R⟩ hp
    obtain ⟨hl, hr⟩ := mem_product.mp hp
    have hL := (mem_families.mp hl).1
    have hR := (mem_families.mp hr).1
    apply Prod.ext
    · change (L ∪ R) ∩ E = L
      rw [union_inter_distrib_right, inter_eq_left.mpr hL, disjoint_iff_inter_eq_empty.mp
        (hED.symm.mono_left hR), union_empty]
    · change (L ∪ R) ∩ D = R
      rw [union_inter_distrib_right, inter_eq_left.mpr hR, disjoint_iff_inter_eq_empty.mp
        (hED.mono_left hL), empty_union]
  · intro M hM
    exact (inter_union_distrib_left M E D).symm.trans (inter_eq_left.mpr (mem_families.mp hM).1)
  · rintro ⟨L,R⟩ hp
    obtain ⟨hl, hr⟩ := mem_product.mp hp
    have hdis := hED.mono (mem_families.mp hl).1 (mem_families.mp hr).1
    change term n L.card * term m R.card = term (n + m) (L ∪ R).card
    rw [card_union_of_disjoint hdis]
    have hl' := hn L hl
    have hr' := hm R hr
    simp only [term, pow_add, map_mul, show n + m - 2 * (L.card + R.card) = (n - 2 * L.card) + (m - 2 * R.card) by omega]
    ring

private theorem mapped_bound (f : V ↪ W) (M : Finset (Sym2 W))
    (h : M ∈ families (G.edgeFinset.map f.sym2Map)) : 2 * M.card ≤ Fintype.card V := by
  rw [families_map] at h
  obtain ⟨N, hN, rfl⟩ := mem_map.mp h
  simpa only [RelEmbedding.coe_toEmbedding, mapEmbedding_apply, card_map, ← covered_card G hN]
    using (covered N).card_le_univ

/-- Choosing a matching independently in each summand gives every matching
of the disjoint union exactly once. -/
theorem matchingPoly_disjoint_union [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj] :
    matchingPoly (G ⊕g H) = matchingPoly G * matchingPoly H := by
  classical
  let l : V ↪ V ⊕ W := Function.Embedding.inl
  let r : W ↪ V ⊕ W := Function.Embedding.inr
  have hE : (G ⊕g H).edgeFinset = G.edgeFinset.map l.sym2Map ∪ H.edgeFinset.map r.sym2Map := by
    calc
      _ = (G.map l ⊔ H.map r).edgeFinset := by
        have he : G.map l ⊔ H.map r = G ⊕g H := map_inl_sup_map_inr
        ext d
        simp only [mem_edgeFinset, he]
      _ = _ := by rw [edgeFinset_sup, edgeFinset_map, edgeFinset_map]
  unfold matchingPoly
  rw [Fintype.card_sum, hE, enumerator_union _ _ _ _ _ (mapped_bound G l) (mapped_bound H r),
    enumerator_map, enumerator_map]
  intro e he d hd
  obtain ⟨a, _, rfl⟩ := mem_map.mp he
  obtain ⟨b, _, rfl⟩ := mem_map.mp hd
  rw [endpoint_map, endpoint_map]
  apply Finset.disjoint_left.mpr
  intro x hx hy
  obtain ⟨i, _, rfl⟩ := mem_map.mp hx
  obtain ⟨j, _, hj⟩ := mem_map.mp hy
  cases hj

/-! ## Carbon skeletons -/

theorem butane_matchingPoly : matchingPoly (pathGraph 4) = X ^ 4 - 3 * X ^ 2 + 1 := by
  rw [matchingPoly_eq_charPoly_of_isAcyclic _ (isAcyclic_pathGraph 4), butadiene_charPoly]

theorem triangle_matchingPoly : matchingPoly (cycleGraph 3) = X ^ 3 - 3 * X := by
  rw [matchingPoly_eq_sum]
  have he : (cycleGraph 3).edgeFinset.card = 3 := by decide
  simp [Fintype.card_fin, sum_range_succ, he]
  ring

theorem triangle_matchingPoly_ne_charPoly : matchingPoly (cycleGraph 3) ≠ charPoly (cycleGraph 3) := by
  rw [triangle_matchingPoly, triangle_charPoly]
  intro h
  have := congrArg (eval (0 : ℝ)) h
  norm_num at this

theorem isobutane_matchingPoly : matchingPoly (starGraph (0 : Fin 4)) = X ^ 4 - 3 * X ^ 2 := by
  rw [matchingPoly_eq_charPoly_of_isAcyclic _ (isAcyclic_starGraph _),
    charPoly, Matrix.charpoly, Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_four, Matrix.det_fin_three, Matrix.submatrix_apply,
    Matrix.charmatrix_apply, adjMatrix_apply, starGraph_adj]
  norm_num [Fin.succAbove]
  ring

end
end ChemPaperLib.Structure.MatchingPolynomial
