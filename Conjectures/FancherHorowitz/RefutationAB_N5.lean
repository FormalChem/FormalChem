import Conjectures.FancherHorowitz.GeneralTheorems
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open scoped BigOperators

namespace FancherHorowitz
private abbrev Vertex := Fin 5
private abbrev Parents := Vertex → Vertex

private def outgoingChoice (v : Vertex) (b : Bool) : Vertex :=
  if b then ![2, 3, 4, 4, 1] v else ![1, 2, 4, 0, 1] v

/-- The outgoing neighbors of vertices 2 and 4 coincide in the two choice vectors. -/
def G_n5 (u v : Fin 5) : Prop :=
  v = outgoingChoice u false ∨ v = outgoingChoice u true

instance : DecidableRel G_n5 := fun u v => inferInstanceAs
  (Decidable (v = outgoingChoice u false ∨ v = outgoingChoice u true))

theorem G_n5_loopless : ∀ u, ¬ G_n5 u u := by decide +kernel

private def rate (u v : Vertex) : ℕ :=
  if (u, v) = (0, 1) ∨ (u, v) = (1, 2) ∨ (u, v) = (3, 4) then 2 else if G_n5 u v then 1 else 0

def W_n5 (u v : Fin 5) : ℝ := rate u v

private theorem rate_pos_on_edges : ∀ u v, G_n5 u v → 0 < rate u v := by decide +kernel

theorem W_n5_pos_on_edges (u v : Fin 5) (h : G_n5 u v) : 0 < W_n5 u v := by
  change (0 : ℝ) < (rate u v : ℝ)
  exact_mod_cast rate_pos_on_edges u v h

/-- Parent vectors in order of the root, with coordinates ordered from 0 to 4. -/
private def parentLists (r : Vertex) : List Parents := ![
  [![0, 3, 4, 0, 1]],
  [![1, 1, 4, 0, 1], ![1, 1, 4, 4, 1], ![2, 1, 4, 0, 1], ![2, 1, 4, 4, 1]],
  [![1, 2, 2, 0, 1], ![1, 2, 2, 4, 1], ![2, 2, 2, 0, 1], ![2, 2, 2, 4, 1],
   ![2, 3, 2, 0, 1]],
  [![1, 3, 4, 3, 1], ![2, 3, 4, 3, 1]],
  [![1, 2, 4, 0, 4], ![1, 2, 4, 4, 4], ![1, 3, 4, 4, 4], ![2, 2, 4, 0, 4],
   ![2, 2, 4, 4, 4], ![2, 3, 4, 0, 4], ![2, 3, 4, 4, 4]]
  ] r

private abbrev TreeIndex (r : Vertex) := Fin (parentLists r).length
private def listedParents (r : Vertex) (i : TreeIndex r) : Parents := (parentLists r).get i
private abbrev ReachesRoot (r : Vertex) (p : Parents) := ∀ v, (p^[5]) v = r

/-- Follow at most the given number of parent edges, stopping at the root. -/
private def reachesWithin (p : Parents) (r : Vertex) : ℕ → Vertex → Bool
  | 0, v => v == r
  | n + 1, v => (v == r) || reachesWithin p r n (p v)

private theorem reachesWithin_iff {p : Parents} {r : Vertex} (hroot : p r = r)
    (n : ℕ) (v : Vertex) : reachesWithin p r n v = true ↔ (p^[n]) v = r := by
  induction n generalizing v with
  | zero => simp [reachesWithin]
  | succ n ih =>
    by_cases hv : v = r
    · subst v
      simp [reachesWithin, Function.iterate_fixed hroot]
    · simpa [reachesWithin, hv, Function.iterate_succ_apply] using ih (p v)

private def checkRoot (r : Vertex) (p : Parents) : Bool :=
  (p r == r) && (List.finRange 5).all (reachesWithin p r 5)

private theorem checkRoot_iff (r : Vertex) (p : Parents) :
    checkRoot r p = true ↔ p r = r ∧ ReachesRoot r p := by
  simp only [checkRoot, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_finRange,
    true_implies]
  exact and_congr_right fun hroot => forall_congr' (reachesWithin_iff hroot 5)

private theorem listedParents_checked : ∀ r (i : TreeIndex r),
    checkRoot r (listedParents r i) = true ∧
    (∀ v, v ≠ r → G_n5 v (listedParents r i v)) := by decide +kernel

private theorem listedParents_valid : ∀ r (i : TreeIndex r),
    listedParents r i r = r ∧
    (∀ v, v ≠ r → G_n5 v (listedParents r i v)) ∧
    ReachesRoot r (listedParents r i) := by
  intro r i
  obtain ⟨hroot, hreach⟩ := (checkRoot_iff r _).mp (listedParents_checked r i).1
  exact ⟨hroot, (listedParents_checked r i).2, hreach⟩

private def listedTree (r : Vertex) (i : TreeIndex r) : RootedTree G_n5 r :=
  ⟨listedParents r i, (listedParents_valid r i).1, (listedParents_valid r i).2.1,
    (listedParents_valid r i).2.2⟩

/-- Only vertices 0, 1 and 3 have a choice of outgoing edge. -/
private def candidate (r : Vertex) (a b d : Bool) : Parents :=
  fun v => if v = r then r else outgoingChoice v (![a, b, false, d, false] v)

private theorem outgoingChoice_eq {r : Vertex} (v : Vertex) (T : RootedTree G_n5 r) (hv : v ≠ r) :
    outgoingChoice v (decide (T.parent v = outgoingChoice v true)) = T.parent v := by
  have he := T.valid_edge v hv
  rw [G_n5] at he
  by_cases hp : T.parent v = outgoingChoice v true
  · rw [decide_eq_true hp]
    exact hp.symm
  · rw [decide_eq_false hp]
    exact (he.resolve_right hp).symm

private theorem candidate_eq (r : Vertex) (T : RootedTree G_n5 r) :
    candidate r
      (decide (T.parent 0 = outgoingChoice 0 true))
      (decide (T.parent 1 = outgoingChoice 1 true))
      (decide (T.parent 3 = outgoingChoice 3 true)) = T.parent := by
  funext v
  by_cases hv : v = r
  · subst v
    simpa [candidate] using T.root_fixed.symm
  have hchoice := outgoingChoice_eq v T hv
  rw [candidate, ite_eq_right hv]
  have he := T.valid_edge v hv
  change T.parent v = outgoingChoice v false ∨ T.parent v = outgoingChoice v true at he
  fin_cases v
  · exact hchoice
  · exact hchoice
  · exact he.elim Eq.symm Eq.symm
  · exact hchoice
  · exact he.elim Eq.symm Eq.symm

private def sameParents (p q : Parents) : Bool :=
  (List.finRange 5).all (fun v => p v == q v)

private theorem sameParents_iff (p q : Parents) : sameParents p q = true ↔ p = q := by
  simp only [sameParents, List.all_eq_true, List.mem_finRange, true_implies, beq_iff_eq]
  exact ⟨funext, fun h v => congrFun h v⟩

private theorem candidate_listed : ∀ (r : Vertex) (a b d : Bool),
    checkRoot r (candidate r a b d) = true →
    ∃ i : TreeIndex r, sameParents (listedParents r i) (candidate r a b d) = true := by
  decide +kernel

private theorem listedTree_surjective (r : Vertex) : Function.Surjective (listedTree r) := by
  intro T
  have h := candidate_eq r T
  have hcheck := (checkRoot_iff r T.parent).mpr ⟨T.root_fixed, T.reaches_root⟩
  obtain ⟨i, hi⟩ := candidate_listed r _ _ _ (h.symm ▸ hcheck)
  exact ⟨i, RootedTree.ext (((sameParents_iff _ _).mp hi).trans h)⟩

private theorem listedParents_distinct : ∀ r (i j : TreeIndex r),
    sameParents (listedParents r i) (listedParents r j) = true → i = j := by decide +kernel

private theorem listedTree_injective (r : Vertex) : Function.Injective (listedTree r) :=
  fun i j h => listedParents_distinct r i j ((sameParents_iff _ _).mpr
    (congrArg RootedTree.parent h))

private theorem listedTree_bijective (r : Vertex) : Function.Bijective (listedTree r) :=
  ⟨listedTree_injective r, listedTree_surjective r⟩

def enumeratedTrees_n5 (r : Fin 5) : Finset (RootedTree G_n5 r) :=
  Finset.univ.map ⟨listedTree r, listedTree_injective r⟩

theorem enumeratedTrees_n5_complete (r : Fin 5) : Finset.univ = enumeratedTrees_n5 r := by
  ext T
  obtain ⟨i, rfl⟩ := listedTree_surjective r T
  exact iff_of_true (Finset.mem_univ _) (Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩)

theorem enumeratedTrees_n5_sizes (r : Fin 5) :
    (enumeratedTrees_n5 r).card = ![1, 4, 5, 2, 7] r := by
  have h : ∀ r : Vertex, (parentLists r).length = ![1, 4, 5, 2, 7] r := by decide +kernel
  simpa [enumeratedTrees_n5] using h r

theorem enumeratedTrees_n5_total : (∑ r, (enumeratedTrees_n5 r).card) = 19 := by
  simp only [enumeratedTrees_n5_sizes]
  decide +kernel

private theorem tree_reaches (r : Vertex) (T : RootedTree G_n5 r) (n : ℕ) (v : Vertex)
    (h : (T.parent^[n]) v = r) : Relation.ReflTransGen G_n5 v r := by
  induction n generalizing v with
  | zero =>
    change v = r at h
    exact h ▸ Relation.ReflTransGen.refl
  | succ n ih =>
    by_cases hv : v = r
    · exact hv ▸ Relation.ReflTransGen.refl
    · rw [Function.iterate_succ_apply] at h
      exact (ih (T.parent v) h).head (T.valid_edge v hv)

theorem G_n5_strongly_connected (u v : Fin 5) : Relation.ReflTransGen G_n5 u v := by
  have h : ∀ r : Vertex, 0 < (parentLists r).length := by decide +kernel
  let T := listedTree v ⟨0, h v⟩
  exact tree_reaches v T 5 u (T.reaches_root u)

private def weight (r : Vertex) (i : TreeIndex r) : ℕ :=
  ∏ v ∈ Finset.univ.erase r, rate v (listedParents r i v)

def treeWeightTotals_G_n5 (r : Fin 5) : ℕ := ![1, 9, 19, 3, 25] r

private theorem weight_sum_checked : ∀ r, (∑ i : TreeIndex r, weight r i) = treeWeightTotals_G_n5 r := by
  decide +kernel

theorem treeSum_G_n5_eq (r : Fin 5) : treeSum G_n5 W_n5 r = (treeWeightTotals_G_n5 r : ℝ) := by
  unfold treeSum
  rw [← Fintype.sum_bijective (listedTree r) (listedTree_bijective r)
    (fun i => treeWeight W_n5 (listedTree r i)) (treeWeight W_n5) (fun _ => rfl)]
  rw [← weight_sum_checked r, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [treeWeight, weight, Nat.cast_prod]
  rfl

theorem treeSum_G_n5_pos (r : Fin 5) : 0 < treeSum G_n5 W_n5 r := by
  have h : ∀ r, 0 < treeWeightTotals_G_n5 r := by decide +kernel
  rw [treeSum_G_n5_eq]
  exact_mod_cast h r

theorem steadyState_G_n5_eq (r : Fin 5) : steadyState G_n5 W_n5 r = (treeWeightTotals_G_n5 r : ℝ) / 57 := by
  have h : (∑ k : Vertex, treeWeightTotals_G_n5 k) = 57 := by decide +kernel
  simp only [steadyState, treeSum_G_n5_eq, ← Nat.cast_sum, h, Nat.cast_ofNat]

private theorem stationary_counts : ∀ i : Vertex,
    (∑ j : Vertex, rate j i * treeWeightTotals_G_n5 j) = (∑ j : Vertex, rate i j) * treeWeightTotals_G_n5 i := by
  decide +kernel

theorem steadyState_G_n5_stationary (i : Fin 5) :
    (∑ j : Fin 5, W_n5 j i * steadyState G_n5 W_n5 j) -
      (∑ j : Fin 5, W_n5 i j) * steadyState G_n5 W_n5 i = 0 := by
  apply sub_eq_zero.mpr
  simp only [steadyState_G_n5_eq, W_n5, ← mul_div_assoc, ← Finset.sum_div,
    ← Nat.cast_mul, ← Nat.cast_sum, stationary_counts]

private theorem sum_five (f : Vertex → ℝ) :
    (∑ i, f i) = f 0 + (f 1 + (f 2 + (f 3 + f 4))) := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  rfl

theorem steadyState_G_n5_unique (x : Fin 5 → ℝ) (hnorm : ∑ i, x i = 1)
    (h : ∀ i : Fin 5, (∑ j : Fin 5, W_n5 j i * x j) -
      (∑ j : Fin 5, W_n5 i j) * x i = 0) : x = steadyState G_n5 W_n5 := by
  have h0 := h 0
  have h2 := h 2
  have h3 := h 3
  have h4 := h 4
  simp only [sum_five] at hnorm h0 h2 h3 h4
  norm_num [W_n5, rate, G_n5, outgoingChoice] at h0 h2 h3 h4
  funext i
  rw [steadyState_G_n5_eq]
  fin_cases i <;> norm_num [treeWeightTotals_G_n5] <;>
    linarith only [hnorm, h0, h2, h3, h4]

/-- The separating functional multiplied by five, with the two occurrences
of the root-0 coordinate for edge (0, 2) canceled. -/
def L_n5 (X : Fin 5 → (Fin 5 × Fin 5) → ℝ) : ℝ :=
  -X 1 (0, 2) + (X 1 (3, 4) - X 0 (3, 4)) + (X 2 (1, 2) - X 0 (1, 2)) +
    (X 2 (3, 0) - X 0 (3, 0)) + X 4 (0, 2)

private def edgeWeightSum (r : Vertex) (e : Vertex × Vertex) : ℕ :=
  ∑ i : TreeIndex r, if e.1 ≠ r ∧ listedParents r i e.1 = e.2 then weight r i else 0

private theorem P_mat_G_n5_eq (r : Vertex) (e : Vertex × Vertex) :
    P_mat G_n5 W_n5 r e = (edgeWeightSum r e : ℝ) / treeWeightTotals_G_n5 r := by
  unfold P_mat
  rw [treeSum_G_n5_eq]
  congr 1
  rw [← Fintype.sum_bijective (listedTree r) (listedTree_bijective r)
    (fun i => if (listedTree r i).usesEdge e then treeWeight W_n5 (listedTree r i) else 0)
    (fun T => if T.usesEdge e then treeWeight W_n5 T else 0) (fun _ => rfl)]
  simp only [edgeWeightSum, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : e.1 ≠ r ∧ listedParents r i e.1 = e.2 <;>
    simp [RootedTree.usesEdge, listedTree, treeWeight, weight, Nat.cast_prod, W_n5, h]

theorem L_n5_P_mat_G_n5 : L_n5 (P_mat G_n5 W_n5) = 1438 / 1425 := by
  have h₁ : edgeWeightSum 1 (0, 2) = 3 := by decide +kernel
  have h₂ : edgeWeightSum 1 (3, 4) = 6 := by decide +kernel
  have h₃ : edgeWeightSum 0 (3, 4) = 0 := by decide +kernel
  have h₄ : edgeWeightSum 2 (1, 2) = 18 := by decide +kernel
  have h₅ : edgeWeightSum 0 (1, 2) = 0 := by decide +kernel
  have h₆ : edgeWeightSum 2 (3, 0) = 7 := by decide +kernel
  have h₇ : edgeWeightSum 0 (3, 0) = 1 := by decide +kernel
  have h₈ : edgeWeightSum 4 (0, 2) = 9 := by decide +kernel
  simp only [L_n5, P_mat_G_n5_eq, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈]
  norm_num [treeWeightTotals_G_n5]

theorem L_n5_separation_gap : (L_n5 (P_mat G_n5 W_n5) - 1) / 5 = 13 / 7125 := by
  rw [L_n5_P_mat_G_n5]
  norm_num

/-- Exchange the parents of the selected vertices between two trees. -/
private def swapParents (select : Vertex → Bool) (p q : Parents) : Parents :=
  fun v => if select v then q v else p v

private abbrev ValidSwap (a b : Vertex) (select : Vertex → Bool) (p q : Parents) : Prop :=
  ReachesRoot a (swapParents select p q) ∧ ReachesRoot b (swapParents select q p) ∧
    swapParents select p q ≠ p

private def checkSwap (a b : Vertex) (select : Vertex → Bool) (p q : Parents) : Bool :=
  let p' := swapParents select p q
  let q' := swapParents select q p
  checkRoot a p' && checkRoot b q' && !sameParents p' p

private theorem checkSwap_sound {a b : Vertex} {select : Vertex → Bool} {p q : Parents}
    (h : checkSwap a b select p q = true) : ValidSwap a b select p q := by
  simp only [checkSwap, Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨hp, hq⟩, hne⟩ := h
  refine ⟨((checkRoot_iff a _).mp hp).2, ((checkRoot_iff b _).mp hq).2, ?_⟩
  intro he
  rw [(sameParents_iff _ _).mpr he] at hne
  cases hne

private def select0 (v : Vertex) : Bool := decide (v = 0)
private def select1 (v : Vertex) : Bool := decide (v = 1)
private def select3 (v : Vertex) : Bool := decide (v = 3)
private def select01 (v : Vertex) : Bool := decide (v = 0 ∨ v = 1)

private def indicator (p : Parents) (u v : Vertex) : ℤ := if p u = v then 1 else 0

private def score (p q s t : Parents) : ℤ :=
  -indicator q 0 2 + (indicator q 3 4 - indicator p 3 4) +
    (indicator s 1 2 - indicator p 1 2) + (indicator s 3 0 - indicator p 3 0) +
    indicator t 0 2

private theorem score_eq (α : TreeFamily G_n5) :
    L_n5 (M_mat α) = (score (α 0).parent (α 1).parent (α 2).parent (α 4).parent : ℝ) := by
  norm_num [L_n5, M_mat, RootedTree.usesEdge, score, indicator, Int.cast_ite]

private def swapTree {a b : Vertex} (select : Vertex → Bool)
    (T : RootedTree G_n5 a) (U : RootedTree G_n5 b)
    (ha : select a = false) (hb : select b = false)
    (hreaches : ReachesRoot a (swapParents select T.parent U.parent)) : RootedTree G_n5 a where
  parent := swapParents select T.parent U.parent
  root_fixed := by simp [swapParents, ha, T.root_fixed]
  valid_edge v hv := by
    by_cases h : select v = true
    · have hvb : v ≠ b := by
        intro he
        subst v
        simp [hb] at h
      simpa [swapParents, h] using U.valid_edge v hvb
    · simpa [swapParents, h] using T.valid_edge v hv
  reaches_root := hreaches

private theorem not_unique_of_swap {α : TreeFamily G_n5} {a b : Vertex} (hab : a ≠ b)
    (select : Vertex → Bool) (ha : select a = false) (hb : select b = false)
    (hswap : ValidSwap a b select (α a).parent (α b).parent) :
    ¬ IsUniquelyConstructable G_n5 α := by
  intro hUnique
  let T := swapTree select (α a) (α b) ha hb hswap.1
  let U := swapTree select (α b) (α a) hb ha hswap.2.1
  let β : TreeFamily G_n5 := Function.update (Function.update α a T) b U
  have hβa : β a = T := by
    unfold β
    rw [Function.update_of_ne hab]
    exact Function.update_self a T α
  have hβb : β b = U := by simp [β]
  have hm : edgeMultiset β = edgeMultiset α := by
    funext e
    let count (σ : TreeFamily G_n5) (r : Vertex) : ℕ := if (σ r).usesEdge e then 1 else 0
    let rest := (Finset.univ.erase a).erase b
    have hsplit (σ : TreeFamily G_n5) :
        edgeMultiset σ e = (∑ r ∈ rest, count σ r) + count σ b + count σ a := by
      unfold edgeMultiset
      rw [Finset.card_filter]
      change (∑ r, count σ r) = _
      rw [← Finset.sum_erase_add Finset.univ (count σ) (Finset.mem_univ a),
        ← Finset.sum_erase_add (Finset.univ.erase a) (count σ)
          (Finset.mem_erase.mpr ⟨Ne.symm hab, Finset.mem_univ b⟩)]
    have hrest : (∑ r ∈ rest, count β r) = ∑ r ∈ rest, count α r := by
      apply Finset.sum_congr rfl
      intro r hr
      obtain ⟨hrb, hr⟩ := Finset.mem_erase.mp hr
      have hra := (Finset.mem_erase.mp hr).1
      unfold count β
      rw [Function.update_of_ne hrb, Function.update_of_ne hra]
    have hpair : count β b + count β a = count α b + count α a := by
      by_cases he : select e.1 = true
      · have hea : e.1 ≠ a := by
          intro h
          simp [h, ha] at he
        have heb : e.1 ≠ b := by
          intro h
          simp [h, hb] at he
        simp [count, hβa, hβb, T, U, swapTree, swapParents, RootedTree.usesEdge, he, hea, heb,
          add_comm]
      · simp [count, hβa, hβb, T, U, swapTree, swapParents, RootedTree.usesEdge, he]
    rw [hsplit β, hsplit α, hrest, add_assoc, add_assoc, hpair]
  have hp := congrArg (fun σ : TreeFamily G_n5 => (σ a).parent) (hUnique β hm)
  change (β a).parent = (α a).parent at hp
  rw [hβa] at hp
  exact hswap.2.2 hp

/-- The root-0 tree is fixed, so a family is specified by the other four indices. -/
private abbrev FamilyIndex := Fin 4 × Fin 5 × Fin 2 × Fin 7

private def rootZeroIndex : TreeIndex 0 := ⟨0, by decide⟩

private def indexedFamily (i : FamilyIndex) : TreeFamily G_n5 :=
  Fin.cases (listedTree 0 rootZeroIndex) (Fin.cases (listedTree 1 i.1)
    (Fin.cases (listedTree 2 i.2.1) (Fin.cases (listedTree 3 i.2.2.1)
      (Fin.cases (listedTree 4 i.2.2.2) (fun z => Fin.elim0 z)))))

private theorem indexedFamily_bijective : Function.Bijective indexedFamily := by
  constructor
  · intro i j h
    exact Prod.ext (listedTree_injective 1 (congrFun h 1))
      (Prod.ext (listedTree_injective 2 (congrFun h 2))
        (Prod.ext (listedTree_injective 3 (congrFun h 3))
          (listedTree_injective 4 (congrFun h 4))))
  · intro σ
    obtain ⟨i, hi⟩ := listedTree_surjective 0 (σ 0)
    obtain ⟨j, hj⟩ := listedTree_surjective 1 (σ 1)
    obtain ⟨k, hk⟩ := listedTree_surjective 2 (σ 2)
    obtain ⟨l, hl⟩ := listedTree_surjective 3 (σ 3)
    obtain ⟨m, hm⟩ := listedTree_surjective 4 (σ 4)
    have h0 : i = rootZeroIndex := Fin.ext (Nat.lt_one_iff.mp i.isLt)
    rw [h0] at hi
    refine ⟨(j, k, l, m), funext fun r => ?_⟩
    fin_cases r
    · exact hi
    · exact hj
    · exact hk
    · exact hl
    · exact hm

theorem treeFamilies_G_n5_card : Fintype.card (TreeFamily G_n5) = 280 := by
  rw [← Fintype.card_congr (Equiv.ofBijective indexedFamily indexedFamily_bijective)]
  simp [Fintype.card_prod]

private def uniqueIndex : Fin 12 → FamilyIndex := ![
  (0, 0, 0, 0), (0, 0, 0, 2), (0, 4, 0, 2), (0, 4, 0, 5),
  (1, 1, 0, 1), (1, 1, 0, 2), (1, 4, 0, 2), (2, 2, 1, 3),
  (2, 4, 1, 5), (3, 3, 1, 4), (3, 3, 1, 6), (3, 4, 1, 6)
  ]

/-- These three counts distinguish each of the singleton classes from
all other families. They are the counts of the second outgoing choices
at vertices 0, 1 and 3. -/
private def signature (i : FamilyIndex) : ℕ × ℕ × ℕ :=
  let m := edgeMultiset (indexedFamily i)
  (m (0, 2), m (1, 3), m (3, 4))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
private theorem uniqueIndex_checked : ∀ (i : Fin 12) (j : FamilyIndex),
    signature j = signature (uniqueIndex i) → j = uniqueIndex i := by
  decide +kernel

private theorem uniqueIndex_unique (i : Fin 12) :
    IsUniquelyConstructable G_n5 (indexedFamily (uniqueIndex i)) := by
  intro σ hσ
  obtain ⟨j, rfl⟩ := indexedFamily_bijective.2 σ
  congr 1
  exact uniqueIndex_checked i j (by
    unfold signature
    rw [hσ])

private theorem uniqueIndex_distinct : ∀ (i j : Fin 12), uniqueIndex i = uniqueIndex j → i = j := by
  decide +kernel

/-- Each remaining index admits a parent exchange between two roots. -/
private theorem uniqueIndex_complete_checked : ∀ i : FamilyIndex,
    let q := listedParents 1 i.1
    let s := listedParents 2 i.2.1
    let u := listedParents 3 i.2.2.1
    let t := listedParents 4 i.2.2.2
    (∃ j, uniqueIndex j = i) ∨ checkSwap 1 3 select0 q u = true ∨
      checkSwap 1 4 select3 q t = true ∨ checkSwap 3 4 select0 u t = true ∨
      checkSwap 1 2 select3 q s = true ∨ checkSwap 2 3 select0 s u = true ∨
      checkSwap 2 4 select1 s t = true ∨ checkSwap 2 4 select01 s t = true := by
  decide +kernel

private theorem uniqueIndex_complete (i : FamilyIndex)
    (hi : IsUniquelyConstructable G_n5 (indexedFamily i)) : ∃ j, uniqueIndex j = i := by
  rcases uniqueIndex_complete_checked i with h | h | h | h | h | h | h | h
  · exact h
  · exact (not_unique_of_swap (α := indexedFamily i) (by decide : (1 : Vertex) ≠ 3) select0 rfl rfl
      (checkSwap_sound h) hi).elim
  · exact (not_unique_of_swap (α := indexedFamily i) (by decide : (1 : Vertex) ≠ 4) select3 rfl rfl
      (checkSwap_sound h) hi).elim
  · exact (not_unique_of_swap (α := indexedFamily i) (by decide : (3 : Vertex) ≠ 4) select0 rfl rfl
      (checkSwap_sound h) hi).elim
  · exact (not_unique_of_swap (α := indexedFamily i) (by decide : (1 : Vertex) ≠ 2) select3 rfl rfl
      (checkSwap_sound h) hi).elim
  · exact (not_unique_of_swap (α := indexedFamily i) (by decide : (2 : Vertex) ≠ 3) select0 rfl rfl
      (checkSwap_sound h) hi).elim
  · exact (not_unique_of_swap (α := indexedFamily i) (by decide : (2 : Vertex) ≠ 4) select1 rfl rfl
      (checkSwap_sound h) hi).elim
  · exact (not_unique_of_swap (α := indexedFamily i) (by decide : (2 : Vertex) ≠ 4) select01 rfl rfl
      (checkSwap_sound h) hi).elim

theorem uniqueFamilies_G_n5_card :
    Nat.card {σ : TreeFamily G_n5 // IsUniquelyConstructable G_n5 σ} = 12 := by
  let f (i : Fin 12) : {σ : TreeFamily G_n5 // IsUniquelyConstructable G_n5 σ} :=
    ⟨indexedFamily (uniqueIndex i), uniqueIndex_unique i⟩
  have hf : Function.Bijective f := by
    constructor
    · intro i j hij
      exact uniqueIndex_distinct i j (indexedFamily_bijective.1 (congrArg Subtype.val hij))
    · rintro ⟨σ, hσ⟩
      obtain ⟨i, rfl⟩ := indexedFamily_bijective.2 σ
      obtain ⟨j, rfl⟩ := uniqueIndex_complete i hσ
      exact ⟨j, rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective f hf), Nat.card_fin]

theorem L_n5_M_mat_le_one (α : TreeFamily G_n5) (hα : IsUniquelyConstructable G_n5 α) :
    L_n5 (M_mat α) ≤ 1 := by
  obtain ⟨i, rfl⟩ := indexedFamily_bijective.2 α
  obtain ⟨j, rfl⟩ := uniqueIndex_complete i hα
  have h : ∀ k : Fin 12,
      let σ := indexedFamily (uniqueIndex k)
      score (σ 0).parent (σ 1).parent (σ 2).parent (σ 4).parent ≤ 1 := by decide +kernel
  rw [score_eq]
  exact_mod_cast h j

theorem L_n5_support_attained :
    ∃ α : TreeFamily G_n5, IsUniquelyConstructable G_n5 α ∧ L_n5 (M_mat α) = 1 := by
  let α := indexedFamily (uniqueIndex 0)
  refine ⟨α, uniqueIndex_unique 0, ?_⟩
  have h : score (α 0).parent (α 1).parent (α 2).parent (α 4).parent = 1 := by decide +kernel
  rw [score_eq]
  exact_mod_cast h

theorem not_conjectureA_G_n5 : ¬ ConjectureA G_n5 W_n5 := by
  classical
  rintro ⟨θ, ⟨hθ_nonneg, hθ_support, hθ_sum⟩, hP⟩
  have hlin : L_n5 (P_mat G_n5 W_n5) = ∑ σ, θ σ * L_n5 (M_mat σ) := by
    simp only [L_n5, hP, mul_add, mul_sub, mul_neg, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  have hle : (∑ σ, θ σ * L_n5 (M_mat σ)) ≤ ∑ σ, θ σ := by
    apply Finset.sum_le_sum
    intro σ _
    by_cases hσ : IsUniquelyConstructable G_n5 σ
    · simpa only [mul_one] using mul_le_mul_of_nonneg_left (L_n5_M_mat_le_one σ hσ) (hθ_nonneg σ)
    · simp [hθ_support σ hσ]
  rw [← hlin, hθ_sum, L_n5_P_mat_G_n5] at hle
  norm_num at hle

theorem not_conjectureB_G_n5 : ¬ ConjectureB G_n5 W_n5 :=
  fun h => not_conjectureA_G_n5 ((conjectureA_iff_conjectureB treeSum_G_n5_pos).mpr h)

theorem exists_counterexample_conjectureB_five_state :
    ∃ (G : Fin 5 → Fin 5 → Prop) (_ : DecidableRel G) (W : Fin 5 → Fin 5 → ℝ),
      (∀ u, ¬ G u u) ∧ (∀ u v, G u v → 0 < W u v) ∧
      (∀ r, 0 < treeSum G W r) ∧ ¬ ConjectureB G W :=
  ⟨G_n5, inferInstance, W_n5, G_n5_loopless,
    W_n5_pos_on_edges, treeSum_G_n5_pos, not_conjectureB_G_n5⟩

end FancherHorowitz
