import Conjectures.FancherHorowitz.GeneralTheorems
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open scoped BigOperators

namespace FancherHorowitz
private abbrev Vertex := Fin 6
private abbrev Parents := Vertex → Vertex

private def outgoingChoice (v : Vertex) (b : Bool) : Vertex :=
  if b then ![3, 5, 1, 4, 0, 4] v else ![1, 4, 0, 2, 0, 1] v

/-- The outgoing neighbors of vertex 4 coincide in the two choice vectors. -/
def G_ce (u v : Fin 6) : Prop :=
  v = outgoingChoice u false ∨ v = outgoingChoice u true

instance : DecidableRel G_ce := fun u v => inferInstanceAs
  (Decidable (v = outgoingChoice u false ∨ v = outgoingChoice u true))

theorem G_ce_loopless : ∀ u, ¬ G_ce u u := by decide +kernel

private def rate (u v : Vertex) : ℕ :=
  if (u, v) = (0, 1) ∨ (u, v) = (2, 0) then 2 else if G_ce u v then 1 else 0

def W_ce (u v : Fin 6) : ℝ := rate u v

private theorem rate_pos_on_edges : ∀ u v, G_ce u v → 0 < rate u v := by decide +kernel

theorem W_ce_pos_on_edges (u v : Fin 6) (h : G_ce u v) : 0 < W_ce u v := by
  change (0 : ℝ) < (rate u v : ℝ)
  exact_mod_cast rate_pos_on_edges u v h

/-- Parent vectors in order of the root, with coordinates ordered from 0 to 5. -/
private def parentLists (r : Vertex) : List Parents := ![
  [![0, 4, 0, 2, 0, 1], ![0, 4, 0, 2, 0, 4], ![0, 4, 0, 4, 0, 1],
   ![0, 4, 0, 4, 0, 4], ![0, 4, 1, 2, 0, 1], ![0, 4, 1, 2, 0, 4],
   ![0, 4, 1, 4, 0, 1], ![0, 4, 1, 4, 0, 4], ![0, 5, 0, 2, 0, 4],
   ![0, 5, 0, 4, 0, 4], ![0, 5, 1, 2, 0, 4], ![0, 5, 1, 4, 0, 4]],
  [![1, 1, 0, 2, 0, 1], ![1, 1, 0, 2, 0, 4], ![1, 1, 0, 4, 0, 1],
   ![1, 1, 0, 4, 0, 4], ![1, 1, 1, 2, 0, 1], ![1, 1, 1, 2, 0, 4],
   ![1, 1, 1, 4, 0, 1], ![1, 1, 1, 4, 0, 4], ![3, 1, 1, 2, 0, 1],
   ![3, 1, 1, 2, 0, 4]],
  [![3, 4, 2, 2, 0, 1], ![3, 4, 2, 2, 0, 4], ![3, 5, 2, 2, 0, 4]],
  [![3, 4, 0, 3, 0, 1], ![3, 4, 0, 3, 0, 4], ![3, 4, 1, 3, 0, 1],
   ![3, 4, 1, 3, 0, 4], ![3, 5, 0, 3, 0, 4], ![3, 5, 1, 3, 0, 4]],
  [![1, 4, 0, 2, 4, 1], ![1, 4, 0, 2, 4, 4], ![1, 4, 0, 4, 4, 1],
   ![1, 4, 0, 4, 4, 4], ![1, 4, 1, 2, 4, 1], ![1, 4, 1, 2, 4, 4],
   ![1, 4, 1, 4, 4, 1], ![1, 4, 1, 4, 4, 4], ![1, 5, 0, 2, 4, 4],
   ![1, 5, 0, 4, 4, 4], ![1, 5, 1, 2, 4, 4], ![1, 5, 1, 4, 4, 4],
   ![3, 4, 0, 4, 4, 1], ![3, 4, 0, 4, 4, 4], ![3, 4, 1, 2, 4, 1],
   ![3, 4, 1, 2, 4, 4], ![3, 4, 1, 4, 4, 1], ![3, 4, 1, 4, 4, 4],
   ![3, 5, 0, 4, 4, 4], ![3, 5, 1, 2, 4, 4], ![3, 5, 1, 4, 4, 4]],
  [![1, 5, 0, 2, 0, 5], ![1, 5, 0, 4, 0, 5], ![1, 5, 1, 2, 0, 5],
   ![1, 5, 1, 4, 0, 5], ![3, 5, 1, 2, 0, 5]]
  ] r

private abbrev TreeIndex (r : Vertex) := Fin (parentLists r).length
private def listedParents (r : Vertex) (i : TreeIndex r) : Parents := (parentLists r).get i
private abbrev ReachesRoot (r : Vertex) (p : Parents) := ∀ v, (p^[6]) v = r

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
  (p r == r) && (List.finRange 6).all (reachesWithin p r 6)

private theorem checkRoot_iff (r : Vertex) (p : Parents) :
    checkRoot r p = true ↔ p r = r ∧ ReachesRoot r p := by
  simp only [checkRoot, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_finRange,
    true_implies]
  exact and_congr_right fun hroot => forall_congr' (reachesWithin_iff hroot 6)

private theorem listedParents_checked : ∀ r (i : TreeIndex r),
    checkRoot r (listedParents r i) = true ∧
    (∀ v, v ≠ r → G_ce v (listedParents r i v)) := by decide +kernel

private theorem listedParents_valid : ∀ r (i : TreeIndex r),
    listedParents r i r = r ∧
    (∀ v, v ≠ r → G_ce v (listedParents r i v)) ∧
    ReachesRoot r (listedParents r i) := by
  intro r i
  obtain ⟨hroot, hreach⟩ := (checkRoot_iff r _).mp (listedParents_checked r i).1
  exact ⟨hroot, (listedParents_checked r i).2, hreach⟩

private def listedTree (r : Vertex) (i : TreeIndex r) : RootedTree G_ce r :=
  ⟨listedParents r i, (listedParents_valid r i).1, (listedParents_valid r i).2.1,
    (listedParents_valid r i).2.2⟩

/-- All parent maps with admissible outgoing edges are determined by five
Boolean choices and the fixed point at the root. -/
private def candidate (r : Vertex) (a b c d f : Bool) : Parents :=
  fun v => if v = r then r else outgoingChoice v (![a, b, c, d, false, f] v)

private theorem candidate_eq (r : Vertex) (T : RootedTree G_ce r) :
    candidate r
      (decide (T.parent 0 = outgoingChoice 0 true))
      (decide (T.parent 1 = outgoingChoice 1 true))
      (decide (T.parent 2 = outgoingChoice 2 true))
      (decide (T.parent 3 = outgoingChoice 3 true))
      (decide (T.parent 5 = outgoingChoice 5 true)) = T.parent := by
  funext v
  by_cases hv : v = r
  · subst v
    simpa [candidate] using T.root_fixed.symm
  have he := T.valid_edge v hv
  rw [G_ce] at he
  have hchoice :
      outgoingChoice v (decide (T.parent v = outgoingChoice v true)) = T.parent v := by
    by_cases hp : T.parent v = outgoingChoice v true
    · rw [decide_eq_true hp]
      exact hp.symm
    · rw [decide_eq_false hp]
      exact (he.resolve_right hp).symm
  have hbit :
      ![decide (T.parent 0 = outgoingChoice 0 true),
        decide (T.parent 1 = outgoingChoice 1 true),
        decide (T.parent 2 = outgoingChoice 2 true),
        decide (T.parent 3 = outgoingChoice 3 true), false,
        decide (T.parent 5 = outgoingChoice 5 true)] v =
        (if v = 4 then false else decide (T.parent v = outgoingChoice v true)) := by
    fin_cases v <;> rfl
  rw [candidate, ite_eq_right hv, hbit]
  by_cases h4 : v = 4
  · subst v
    rw [ite_eq_left rfl]
    exact he.elim Eq.symm Eq.symm
  · rw [ite_eq_right h4]
    exact hchoice

private def sameParents (p q : Parents) : Bool :=
  (List.finRange 6).all (fun v => p v == q v)

private theorem sameParents_iff (p q : Parents) : sameParents p q = true ↔ p = q := by
  simp only [sameParents, List.all_eq_true, List.mem_finRange, true_implies, beq_iff_eq]
  exact ⟨funext, fun h v => congrFun h v⟩

private theorem candidate_listed : ∀ (r : Vertex) (a b c d f : Bool),
    checkRoot r (candidate r a b c d f) = true →
    ∃ i : TreeIndex r, sameParents (listedParents r i) (candidate r a b c d f) = true := by
  decide +kernel

private theorem listedTree_surjective (r : Vertex) : Function.Surjective (listedTree r) := by
  intro T
  have h := candidate_eq r T
  have hcheck := (checkRoot_iff r T.parent).mpr ⟨T.root_fixed, T.reaches_root⟩
  obtain ⟨i, hi⟩ := candidate_listed r _ _ _ _ _ (h.symm ▸ hcheck)
  exact ⟨i, RootedTree.ext (((sameParents_iff _ _).mp hi).trans h)⟩

private theorem listedParents_distinct : ∀ r (i j : TreeIndex r),
    sameParents (listedParents r i) (listedParents r j) = true → i = j := by decide +kernel

private theorem listedTree_injective (r : Vertex) : Function.Injective (listedTree r) :=
  fun i j h => listedParents_distinct r i j ((sameParents_iff _ _).mpr
    (congrArg RootedTree.parent h))

private theorem listedTree_bijective (r : Vertex) : Function.Bijective (listedTree r) :=
  ⟨listedTree_injective r, listedTree_surjective r⟩

def enumeratedTrees (r : Fin 6) : Finset (RootedTree G_ce r) :=
  Finset.univ.map ⟨listedTree r, listedTree_injective r⟩

theorem enumeratedTrees_complete (r : Fin 6) : Finset.univ = enumeratedTrees r := by
  ext T
  obtain ⟨i, rfl⟩ := listedTree_surjective r T
  exact iff_of_true (Finset.mem_univ _) (Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩)

theorem enumeratedTrees_sizes (r : Fin 6) :
    (enumeratedTrees r).card = ![12, 10, 3, 6, 21, 5] r := by
  have h : ∀ r : Vertex, (parentLists r).length = ![12, 10, 3, 6, 21, 5] r := by decide +kernel
  simpa [enumeratedTrees] using h r

private theorem tree_reaches (r : Vertex) (T : RootedTree G_ce r) (n : ℕ) (v : Vertex)
    (h : (T.parent^[n]) v = r) : Relation.ReflTransGen G_ce v r := by
  induction n generalizing v with
  | zero =>
    change v = r at h
    exact h ▸ Relation.ReflTransGen.refl
  | succ n ih =>
    by_cases hv : v = r
    · exact hv ▸ Relation.ReflTransGen.refl
    · rw [Function.iterate_succ_apply] at h
      exact (ih (T.parent v) h).head (T.valid_edge v hv)

theorem G_ce_strongly_connected (u v : Fin 6) : Relation.ReflTransGen G_ce u v := by
  have h : ∀ r : Vertex, 0 < (parentLists r).length := by decide +kernel
  let T := listedTree v ⟨0, h v⟩
  exact tree_reaches v T 6 u (T.reaches_root u)

private def weight (r : Vertex) (i : TreeIndex r) : ℕ :=
  ∏ v ∈ Finset.univ.erase r, rate v (listedParents r i v)

def treeWeightTotals_G_ce (r : Fin 6) : ℕ := ![18, 26, 3, 9, 48, 13] r

private theorem weight_sum_checked : ∀ r, (∑ i : TreeIndex r, weight r i) = treeWeightTotals_G_ce r := by
  decide +kernel

theorem treeSum_G_ce_eq (r : Fin 6) : treeSum G_ce W_ce r = (treeWeightTotals_G_ce r : ℝ) := by
  unfold treeSum
  rw [← Fintype.sum_bijective (listedTree r) (listedTree_bijective r)
    (fun i => treeWeight W_ce (listedTree r i)) (treeWeight W_ce) (fun _ => rfl)]
  rw [← weight_sum_checked r, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [treeWeight, weight, Nat.cast_prod]
  rfl

theorem treeSum_G_ce_pos (r : Fin 6) : 0 < treeSum G_ce W_ce r := by
  have h : ∀ r, 0 < treeWeightTotals_G_ce r := by decide +kernel
  rw [treeSum_G_ce_eq]
  exact_mod_cast h r

theorem steadyState_G_ce_eq (r : Fin 6) : steadyState G_ce W_ce r = (treeWeightTotals_G_ce r : ℝ) / 117 := by
  have h : (∑ k : Vertex, treeWeightTotals_G_ce k) = 117 := by decide +kernel
  simp only [steadyState, treeSum_G_ce_eq, ← Nat.cast_sum, h, Nat.cast_ofNat]

private theorem stationary_counts : ∀ i : Vertex,
    (∑ j : Vertex, rate j i * treeWeightTotals_G_ce j) = (∑ j : Vertex, rate i j) * treeWeightTotals_G_ce i := by
  decide +kernel

theorem steadyState_G_ce_stationary (i : Fin 6) :
    (∑ j : Fin 6, W_ce j i * steadyState G_ce W_ce j) -
      (∑ j : Fin 6, W_ce i j) * steadyState G_ce W_ce i = 0 := by
  apply sub_eq_zero.mpr
  simp only [steadyState_G_ce_eq, W_ce, ← mul_div_assoc, ← Finset.sum_div,
    ← Nat.cast_mul, ← Nat.cast_sum, stationary_counts]

private theorem sum_six (f : Vertex → ℝ) :
    (∑ i, f i) = f 0 + (f 1 + (f 2 + (f 3 + (f 4 + f 5)))) := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  rfl

theorem steadyState_G_ce_unique (x : Fin 6 → ℝ) (hnorm : ∑ i, x i = 1)
    (h : ∀ i : Fin 6, (∑ j : Fin 6, W_ce j i * x j) -
      (∑ j : Fin 6, W_ce i j) * x i = 0) : x = steadyState G_ce W_ce := by
  have h0 := h 0
  have h2 := h 2
  have h3 := h 3
  have h4 := h 4
  have h5 := h 5
  simp only [sum_six] at hnorm h0 h2 h3 h4 h5
  norm_num [W_ce, rate, G_ce, outgoingChoice] at h0 h2 h3 h4 h5
  funext i
  rw [steadyState_G_ce_eq]
  fin_cases i <;> norm_num [treeWeightTotals_G_ce] <;>
    linarith only [hnorm, h0, h2, h3, h4, h5]

/-- The separating functional on uncentered tree marginals. -/
def L_func (X : Fin 6 → (Fin 6 × Fin 6) → ℝ) : ℝ :=
  (X 1 (3, 2) - X 0 (3, 2)) - X 1 (0, 3) + (X 4 (2, 1) - X 0 (2, 1))

private def edgeWeightSum (r : Vertex) (e : Vertex × Vertex) : ℕ :=
  ∑ i : TreeIndex r, if e.1 ≠ r ∧ listedParents r i e.1 = e.2 then weight r i else 0

private theorem P_mat_G_ce_eq (r : Vertex) (e : Vertex × Vertex) :
    P_mat G_ce W_ce r e = (edgeWeightSum r e : ℝ) / treeWeightTotals_G_ce r := by
  unfold P_mat
  rw [treeSum_G_ce_eq]
  congr 1
  rw [← Fintype.sum_bijective (listedTree r) (listedTree_bijective r)
    (fun i => if (listedTree r i).usesEdge e then treeWeight W_ce (listedTree r i) else 0)
    (fun T => if T.usesEdge e then treeWeight W_ce T else 0) (fun _ => rfl)]
  simp only [edgeWeightSum, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : e.1 ≠ r ∧ listedParents r i e.1 = e.2 <;>
    simp [RootedTree.usesEdge, listedTree, treeWeight, weight, Nat.cast_prod, W_ce, h]

theorem L_func_P_mat_G_ce : L_func (P_mat G_ce W_ce) = 1 / 312 := by
  have h₁ : edgeWeightSum 1 (3, 2) = 14 := by decide +kernel
  have h₂ : edgeWeightSum 0 (3, 2) = 9 := by decide +kernel
  have h₃ : edgeWeightSum 1 (0, 3) = 2 := by decide +kernel
  have h₄ : edgeWeightSum 4 (2, 1) = 18 := by decide +kernel
  have h₅ : edgeWeightSum 0 (2, 1) = 6 := by decide +kernel
  rw [L_func, P_mat_G_ce_eq, P_mat_G_ce_eq, P_mat_G_ce_eq, P_mat_G_ce_eq, P_mat_G_ce_eq,
    h₁, h₂, h₃, h₄, h₅]
  change (14 : ℝ) / 26 - 9 / 18 - 2 / 26 + (18 / 48 - 6 / 18) = 1 / 312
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

private def select04 (v : Vertex) : Bool := decide (v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 5)
private def select14 (v : Vertex) : Bool := decide (v = 0 ∨ v = 2)
private def select01 (v : Vertex) : Bool := decide (v = 3)

private def hasParent (p : Parents) (u v : Vertex) : Bool := decide (p u = v)

private def bitScore (p32 p21 q32 q03 t21 : Bool) : ℤ :=
  let z := fun b : Bool => if b then (1 : ℤ) else 0
  (z q32 - z p32) - z q03 + (z t21 - z p21)

private def score (p q t : Parents) : ℤ :=
  bitScore (hasParent p 3 2) (hasParent p 2 1) (hasParent q 3 2)
    (hasParent q 0 3) (hasParent t 2 1)

private theorem score_eq (α : TreeFamily G_ce) :
    L_func (M_mat α) = (score (α 0).parent (α 1).parent (α 4).parent : ℝ) := by
  norm_num [L_func, M_mat, RootedTree.usesEdge, score, bitScore, hasParent, Int.cast_ite]

/- In the predicates below, p, q and t denote the trees rooted at 0, 1 and 4.
A flag such as p32 records whether p contains the edge from 3 to 2. -/
private def canSwap04 (p32 p21 t03 t32 t21 : Bool) : Bool :=
  (!t03 || p21 || !p32) && ((p32 != t32) || (p21 != t21))

private def canSwap14 (q03 q21 q32 t03 t21 : Bool) : Bool :=
  (!t03 && (q03 || (q21 != t21))) || (!q03 && q32 && t03 && t21)

private def canSwap01 (p32 q32 q03 : Bool) : Bool :=
  !q03 && (p32 != q32)

private theorem swap04_checked : ∀ (i : TreeIndex 0) (k : TreeIndex 4),
    let p := listedParents 0 i
    let t := listedParents 4 k
    canSwap04 (hasParent p 3 2) (hasParent p 2 1) (hasParent t 0 3)
        (hasParent t 3 2) (hasParent t 2 1) = true →
      checkSwap 0 4 select04 p t = true := by decide +kernel

private theorem swap14_checked : ∀ (j : TreeIndex 1) (k : TreeIndex 4),
    let q := listedParents 1 j
    let t := listedParents 4 k
    canSwap14 (hasParent q 0 3) (hasParent q 2 1) (hasParent q 3 2)
        (hasParent t 0 3) (hasParent t 2 1) = true →
      checkSwap 1 4 select14 q t = true := by decide +kernel

private theorem swap01_checked : ∀ (i : TreeIndex 0) (j : TreeIndex 1),
    let p := listedParents 0 i
    let q := listedParents 1 j
    canSwap01 (hasParent p 3 2) (hasParent q 3 2) (hasParent q 0 3) = true →
      checkSwap 0 1 select01 p q = true := by decide +kernel

/-- The three exchange predicates cover every positive incidence pattern. -/
private theorem incidence_cover : ∀ p32 p21 q32 q03 q21 t03 t32 t21 : Bool,
    0 < bitScore p32 p21 q32 q03 t21 →
    canSwap04 p32 p21 t03 t32 t21 = true ∨ canSwap14 q03 q21 q32 t03 t21 = true ∨
      canSwap01 p32 q32 q03 = true := by decide +kernel

private theorem swaps_cover (i : TreeIndex 0) (j : TreeIndex 1) (k : TreeIndex 4) :
    let p := listedParents 0 i
    let q := listedParents 1 j
    let t := listedParents 4 k
    0 < score p q t →
      ValidSwap 0 4 select04 p t ∨ ValidSwap 1 4 select14 q t ∨ ValidSwap 0 1 select01 p q := by
  intro p q t hscore
  rcases incidence_cover (hasParent p 3 2) (hasParent p 2 1) (hasParent q 3 2)
    (hasParent q 0 3) (hasParent q 2 1) (hasParent t 0 3) (hasParent t 3 2)
    (hasParent t 2 1) hscore with h | h | h
  · exact Or.inl (checkSwap_sound (swap04_checked i k h))
  · exact Or.inr (Or.inl (checkSwap_sound (swap14_checked j k h)))
  · exact Or.inr (Or.inr (checkSwap_sound (swap01_checked i j h)))

private def swapTree {a b : Vertex} (select : Vertex → Bool)
    (T : RootedTree G_ce a) (U : RootedTree G_ce b)
    (ha : select a = false) (hb : select b = false)
    (hreaches : ReachesRoot a (swapParents select T.parent U.parent)) : RootedTree G_ce a where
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

private theorem not_unique_of_swap {α : TreeFamily G_ce} {a b : Vertex} (hab : a ≠ b)
    (select : Vertex → Bool) (ha : select a = false) (hb : select b = false)
    (hswap : ValidSwap a b select (α a).parent (α b).parent) :
    ¬ IsUniquelyConstructable G_ce α := by
  intro hUnique
  let T := swapTree select (α a) (α b) ha hb hswap.1
  let U := swapTree select (α b) (α a) hb ha hswap.2.1
  let β : TreeFamily G_ce := Function.update (Function.update α a T) b U
  have hβa : β a = T := by
    unfold β
    rw [Function.update_of_ne hab]
    exact Function.update_self a T α
  have hβb : β b = U := by simp [β]
  have hm : edgeMultiset β = edgeMultiset α := by
    funext e
    let count (σ : TreeFamily G_ce) (r : Vertex) : ℕ := if (σ r).usesEdge e then 1 else 0
    let rest := (Finset.univ.erase a).erase b
    have hsplit (σ : TreeFamily G_ce) :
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
  have hp := congrArg (fun σ : TreeFamily G_ce => (σ a).parent) (hUnique β hm)
  change (β a).parent = (α a).parent at hp
  rw [hβa] at hp
  exact hswap.2.2 hp

theorem L_func_M_mat_le_zero (α : TreeFamily G_ce) (hα : IsUniquelyConstructable G_ce α) :
    L_func (M_mat α) ≤ 0 := by
  by_contra! hpos
  obtain ⟨i, hi⟩ := listedTree_surjective 0 (α 0)
  obtain ⟨j, hj⟩ := listedTree_surjective 1 (α 1)
  obtain ⟨k, hk⟩ := listedTree_surjective 4 (α 4)
  have hp : listedParents 0 i = (α 0).parent := congrArg RootedTree.parent hi
  have hq : listedParents 1 j = (α 1).parent := congrArg RootedTree.parent hj
  have ht : listedParents 4 k = (α 4).parent := congrArg RootedTree.parent hk
  rw [score_eq] at hpos
  have hscore : 0 < score (listedParents 0 i) (listedParents 1 j) (listedParents 4 k) := by
    rw [hp, hq, ht]
    exact_mod_cast hpos
  have hswap := swaps_cover i j k hscore
  rw [hp, hq, ht] at hswap
  rcases hswap with h | h | h
  · exact not_unique_of_swap (by decide : (0 : Vertex) ≠ 4) select04 rfl rfl h hα
  · exact not_unique_of_swap (by decide : (1 : Vertex) ≠ 4) select14 rfl rfl h hα
  · exact not_unique_of_swap (by decide : (0 : Vertex) ≠ 1) select01 rfl rfl h hα

theorem not_conjectureA_G_ce : ¬ ConjectureA G_ce W_ce := by
  classical
  rintro ⟨θ, ⟨hθ_nonneg, hθ_support, _⟩, hP⟩
  have hlin : L_func (P_mat G_ce W_ce) = ∑ σ, θ σ * L_func (M_mat σ) := by
    simp only [L_func, hP, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hle : (∑ σ, θ σ * L_func (M_mat σ)) ≤ 0 := by
    apply Finset.sum_nonpos
    intro σ _
    by_cases hσ : IsUniquelyConstructable G_ce σ
    · exact mul_nonpos_of_nonneg_of_nonpos (hθ_nonneg σ) (L_func_M_mat_le_zero σ hσ)
    · simp [hθ_support σ hσ]
  rw [← hlin, L_func_P_mat_G_ce] at hle
  norm_num at hle

theorem not_conjectureB_G_ce : ¬ ConjectureB G_ce W_ce :=
  fun h => not_conjectureA_G_ce ((conjectureA_iff_conjectureB treeSum_G_ce_pos).mpr h)

theorem exists_counterexample_conjectureB_six_state :
    ∃ (G : Fin 6 → Fin 6 → Prop) (_ : DecidableRel G) (W : Fin 6 → Fin 6 → ℝ),
      (∀ u (_v : Fin 6), ¬ G u u) ∧ (∀ u v, G u v → 0 < W u v) ∧
      (∀ r, 0 < treeSum G W r) ∧ ¬ ConjectureB G W :=
  ⟨G_ce, inferInstance, W_ce, fun u _ => G_ce_loopless u,
    W_ce_pos_on_edges, treeSum_G_ce_pos, not_conjectureB_G_ce⟩

end FancherHorowitz
