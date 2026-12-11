import Conjectures.FancherHorowitz.CactusClosure
import Conjectures.FancherHorowitz.N3Complete
import Mathlib.Data.Vector.Basic
import Mathlib.Data.List.Sort
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases

open scoped BigOperators

namespace FancherHorowitz

private abbrev Vertex := Fin 4
private abbrev K4 := completeDigraph 4
private abbrev Parents := Vertex → Vertex

/-- Parent maps in lexicographic order, grouped by root. -/
private def k4Parents (r : Vertex) (i : Fin 16) : Parents :=
  (#v[
    #v[
      #v[0, 0, 0, 0], #v[0, 0, 0, 1], #v[0, 0, 0, 2], #v[0, 0, 1, 0],
      #v[0, 0, 1, 1], #v[0, 0, 1, 2], #v[0, 0, 3, 0], #v[0, 0, 3, 1],
      #v[0, 2, 0, 0], #v[0, 2, 0, 1], #v[0, 2, 0, 2], #v[0, 2, 3, 0],
      #v[0, 3, 0, 0], #v[0, 3, 0, 2], #v[0, 3, 1, 0], #v[0, 3, 3, 0]
    ],
    #v[
      #v[1, 1, 0, 0], #v[1, 1, 0, 1], #v[1, 1, 0, 2], #v[1, 1, 1, 0],
      #v[1, 1, 1, 1], #v[1, 1, 1, 2], #v[1, 1, 3, 0], #v[1, 1, 3, 1],
      #v[2, 1, 1, 0], #v[2, 1, 1, 1], #v[2, 1, 1, 2], #v[2, 1, 3, 1],
      #v[3, 1, 0, 1], #v[3, 1, 1, 1], #v[3, 1, 1, 2], #v[3, 1, 3, 1]
    ],
    #v[
      #v[1, 2, 2, 0], #v[1, 2, 2, 1], #v[1, 2, 2, 2], #v[1, 3, 2, 2],
      #v[2, 0, 2, 0], #v[2, 0, 2, 1], #v[2, 0, 2, 2], #v[2, 2, 2, 0],
      #v[2, 2, 2, 1], #v[2, 2, 2, 2], #v[2, 3, 2, 0], #v[2, 3, 2, 2],
      #v[3, 0, 2, 2], #v[3, 2, 2, 1], #v[3, 2, 2, 2], #v[3, 3, 2, 2]
    ],
    #v[
      #v[1, 2, 3, 3], #v[1, 3, 0, 3], #v[1, 3, 1, 3], #v[1, 3, 3, 3],
      #v[2, 0, 3, 3], #v[2, 2, 3, 3], #v[2, 3, 1, 3], #v[2, 3, 3, 3],
      #v[3, 0, 0, 3], #v[3, 0, 1, 3], #v[3, 0, 3, 3], #v[3, 2, 0, 3],
      #v[3, 2, 3, 3], #v[3, 3, 0, 3], #v[3, 3, 1, 3], #v[3, 3, 3, 3]
    ]
  ]).get r |>.get i |>.get

private abbrev ValidK4Parents (r : Vertex) (p : Parents) : Prop :=
  p r = r ∧ (∀ v, v ≠ r → K4 v (p v)) ∧ (∀ v, (p^[4]) v = r)

private theorem k4Parents_valid : ∀ r i, ValidK4Parents r (k4Parents r i) := by
  decide +kernel

/-- The indexed spanning tree at a root of the complete four-state graph. -/
def rootedTreeK4 (r : Fin 4) (i : Fin 16) : RootedTree (completeDigraph 4) r :=
  ⟨k4Parents r i, (k4Parents_valid r i).1, (k4Parents_valid r i).2.1,
    (k4Parents_valid r i).2.2⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem k4Parents_complete : ∀ (r a b c d : Vertex),
    ValidK4Parents r ![a, b, c, d] → ∃ i, ∀ v, k4Parents r i v = ![a, b, c, d] v := by
  decide +kernel

private theorem k4Parents_injective : ∀ r (i j : Fin 16),
    (∀ v, k4Parents r i v = k4Parents r j v) → i = j := by
  decide +kernel

private noncomputable def k4TreeEquiv (r : Vertex) : Fin 16 ≃ RootedTree K4 r :=
  Equiv.ofBijective (rootedTreeK4 r) ⟨
    fun i j h => k4Parents_injective r i j (congrFun (congrArg RootedTree.parent h)),
    fun T => by
      have he : ![T.parent 0, T.parent 1, T.parent 2, T.parent 3] = T.parent := by
        funext v
        fin_cases v <;> rfl
      have hv : ValidK4Parents r ![T.parent 0, T.parent 1, T.parent 2, T.parent 3] := by
        rw [he]
        exact ⟨T.root_fixed, T.valid_edge, T.reaches_root⟩
      obtain ⟨i, hi⟩ := k4Parents_complete r _ _ _ _ hv
      exact ⟨i, RootedTree.ext ((funext hi).trans he)⟩⟩

/-- The explicit table enumerates all 16 trees at each root. -/
theorem univ_rootedTrees_K4 (r : Fin 4) :
    (Finset.univ : Finset (RootedTree (completeDigraph 4) r)) =
      (List.ofFn (rootedTreeK4 r)).toFinset := by
  ext T
  simp only [Finset.mem_univ, List.mem_toFinset, List.mem_ofFn, true_iff]
  exact (k4TreeEquiv r).surjective T

noncomputable section

private theorem k4TreeWeight (W : Vertex → Vertex → ℝ) (r : Vertex) (i : Fin 16) :
    treeWeight W (rootedTreeK4 r i) =
      W (r.succAbove 0) (k4Parents r i (r.succAbove 0)) *
      W (r.succAbove 1) (k4Parents r i (r.succAbove 1)) *
      W (r.succAbove 2) (k4Parents r i (r.succAbove 2)) := by
  unfold treeWeight
  have h : (∏ v ∈ Finset.univ.erase r, W v ((rootedTreeK4 r i).parent v)) =
      ∏ j : Fin 3, W (r.succAbove j) ((rootedTreeK4 r i).parent (r.succAbove j)) := by
    symm
    apply Finset.prod_bij (fun j _ => r.succAbove j)
    · intro j _
      simp
    · intro a _ b _ hab
      exact Fin.succAbove_right_injective hab
    · intro v hv
      obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq (Finset.mem_erase.mp hv).1
      exact ⟨j, Finset.mem_univ _, rfl⟩
    · intros
      rfl
  rw [h, Fin.prod_univ_three]
  rfl

private abbrev Arc := Vertex × Vertex

private def treeArc (r : Vertex) (i : Fin 16) (j : Fin 3) : Arc :=
  (r.succAbove j, k4Parents r i (r.succAbove j))

private theorem treeSum_K4_rows (W : Vertex → Vertex → ℝ) (r : Vertex) :
    treeSum K4 W r = ∑ i : Fin 16, treeWeight W (rootedTreeK4 r i) :=
  ((k4TreeEquiv r).sum_comp (treeWeight W)).symm

private theorem treeWeight_scale {n : ℕ} {G : Fin n → Fin n → Prop} {r : Fin n}
    (W : Fin n → Fin n → ℝ) (τ : Fin n → ℝ) (T : RootedTree G r) :
    treeWeight (fun u v => τ u * W u v) T =
      (∏ u ∈ Finset.univ.erase r, τ u) * treeWeight W T := by
  simp [treeWeight, Finset.prod_mul_distrib]

private theorem treeSum_scale {n : ℕ} (G : Fin n → Fin n → Prop) [DecidableRel G]
    (W : Fin n → Fin n → ℝ) (τ : Fin n → ℝ) (r : Fin n) :
    treeSum G (fun u v => τ u * W u v) r =
      (∏ u ∈ Finset.univ.erase r, τ u) * treeSum G W r := by
  simp only [treeSum, treeWeight_scale, Finset.mul_sum]

private theorem P_mat_scale {n : ℕ} (G : Fin n → Fin n → Prop) [DecidableRel G]
    (W : Fin n → Fin n → ℝ) (τ : Fin n → ℝ) (hτ : ∀ u, 0 < τ u) (r : Fin n) (e : Fin n × Fin n) :
    P_mat G (fun u v => τ u * W u v) r e = P_mat G W r e := by
  rw [P_mat, treeSum_scale, P_mat]
  let c := ∏ u ∈ Finset.univ.erase r, τ u
  have h (T : RootedTree G r) :
      (if T.usesEdge e then treeWeight (fun u v => τ u * W u v) T else 0) =
        c * (if T.usesEdge e then treeWeight W T else 0) := by
    split <;> simp [*, c, treeWeight_scale]
  simp only [h, ← Finset.mul_sum]
  exact mul_div_mul_left _ _ (ne_of_gt (Finset.prod_pos (fun u _ => hτ u)))

/-- Exit-rate scaling by the rooted-tree sums gives a common denominator. -/
theorem treeSum_K4_balanced_flux (W : Vertex → Vertex → ℝ) (r : Vertex) :
    treeSum K4 (fun u v => treeSum K4 W u * W u v) r = ∏ u, treeSum K4 W u := by
  rw [treeSum_scale, mul_comm, ← Finset.prod_insert (Finset.notMem_erase r Finset.univ)]
  simp

end

-- Sorting variables within monomials and then the monomials themselves
-- compares coefficients with multiplicities, over any real substitution.
private def sortedMonomial {ι : Type} (key : ι → ℕ) (m : List ι) : List ι :=
  m.insertionSort (fun a b => key a ≤ key b)

private def monomialKey {ι : Type} (base : ℕ) (key : ι → ℕ) (m : List ι) : ℕ :=
  m.foldl (fun a i => base * a + key i) 0

private def sortedPolynomial {ι : Type} (base : ℕ) (key : ι → ℕ)
    (terms : List (List ι)) : List (List ι) :=
  (terms.map (sortedMonomial key)).insertionSort
    (fun a b => monomialKey base key a ≤ monomialKey base key b)

private def arcKey (e : Arc) : ℕ := 4 * e.1.val + e.2.val

private def fluxTerms (r : Vertex) (outgoing : Bool) : List (List Arc) :=
  (List.finRange 4).flatMap fun v =>
    let root := if outgoing then r else v
    let edge := if outgoing then (r, v) else (v, r)
    (List.finRange 16).map fun i => [treeArc root i 0, treeArc root i 1, treeArc root i 2, edge]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem flux_coefficients : ∀ r : Vertex,
    sortedPolynomial 16 arcKey (fluxTerms r true) =
    sortedPolynomial 16 arcKey (fluxTerms r false) := by
  decide +kernel

noncomputable section

private def evalMonomial {ι : Type} (x : ι → ℝ) (m : List ι) : ℝ :=
  (m.map x).prod

private def evalPolynomial {ι : Type} (x : ι → ℝ) (terms : List (List ι)) : ℝ :=
  (terms.map (evalMonomial x)).sum

private theorem eval_sortedPolynomial {ι : Type} (x : ι → ℝ)
    (base : ℕ) (key : ι → ℕ) (terms : List (List ι)) :
    evalPolynomial x (sortedPolynomial base key terms) = evalPolynomial x terms := by
  unfold evalPolynomial sortedPolynomial
  rw [((List.perm_insertionSort _ _).map (evalMonomial x)).sum_eq, List.map_map]
  congr 1
  apply List.map_congr_left
  intro m _
  exact ((List.perm_insertionSort _ m).map x).prod_eq

private theorem sum_flatMap {ι : Type} (l : List ι) (f : ι → List ℝ) :
    (l.flatMap f).sum = (l.map fun i => (f i).sum).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.sum_append, ih]

private theorem eval_fluxTerms (W : Vertex → Vertex → ℝ) (r : Vertex) (outgoing : Bool) :
    evalPolynomial (fun e : Arc => W e.1 e.2) (fluxTerms r outgoing) =
      ∑ v, treeSum K4 W (if outgoing then r else v) *
        (if outgoing then W r v else W v r) := by
  unfold evalPolynomial fluxTerms
  rw [Fin.sum_univ_def, List.map_flatMap, sum_flatMap]
  congr 1
  apply List.map_congr_left
  intro v _
  rw [treeSum_K4_rows, Finset.sum_mul, Fin.sum_univ_def, List.map_map]
  congr 1
  apply List.map_congr_left
  intro i _
  rw [k4TreeWeight]
  cases outgoing <;> simp [treeArc, evalMonomial, mul_assoc]

/-- The rooted-tree gauge produces a balanced flux for arbitrary real rates. -/
theorem kirchhoff_balanced_flux_K4 (W : Vertex → Vertex → ℝ) (r : Vertex) :
    (∑ v, treeSum K4 W r * W r v) = ∑ v, treeSum K4 W v * W v r := by
  simpa only [eval_sortedPolynomial, eval_fluxTerms, Bool.true_eq, ite_true, Bool.false_eq_true,
    ite_false] using congrArg (evalPolynomial (fun e : Arc => W e.1 e.2)) (flux_coefficients r)

end

private abbrev ChartVars := Fin 9 → ℝ

/-- The variables on each arc are the symmetric pair followed by the
cycles 012, 013, and 0123 that use that arc. -/
private def chartArcs (u v : Vertex) : List (Fin 9) := ![
  ![[], [0, 6, 7, 8], [1], [2]],
  ![[0], [], [3, 6, 8], [4, 7]],
  ![[1, 6], [3], [], [5, 8]],
  ![[2, 7, 8], [4], [5], []]] u v

private def pairIndex (u v : Vertex) : Fin 6 := ![
  ![0, 0, 1, 2], ![0, 0, 3, 4], ![1, 3, 0, 5], ![2, 4, 5, 0]] u v

private def pairLow (j : Fin 6) : Vertex := ![0, 0, 0, 1, 1, 2] j

private def pairHigh (j : Fin 6) : Vertex := ![1, 2, 3, 2, 3, 3] j

private def orientation (t : Fin 6 → Bool) (u v : Vertex) : Bool :=
  if u < v then t (pairIndex u v) else !t (pairIndex u v)

private theorem pairIndex_order : ∀ u v : Vertex, u < v →
    (pairLow (pairIndex u v) = u ∧ pairHigh (pairIndex u v) = v) ∧
      (pairLow (pairIndex v u) = u ∧ pairHigh (pairIndex v u) = v) := by
  decide +kernel

private def permutationRow (i : Fin 24) : Vertex → Vertex := (#v[
  #v[0, 1, 2, 3], #v[0, 1, 3, 2], #v[0, 2, 1, 3], #v[0, 2, 3, 1],
  #v[0, 3, 1, 2], #v[0, 3, 2, 1], #v[1, 0, 2, 3], #v[1, 0, 3, 2],
  #v[1, 2, 0, 3], #v[1, 2, 3, 0], #v[1, 3, 0, 2], #v[1, 3, 2, 0],
  #v[2, 0, 1, 3], #v[2, 0, 3, 1], #v[2, 1, 0, 3], #v[2, 1, 3, 0],
  #v[2, 3, 0, 1], #v[2, 3, 1, 0], #v[3, 0, 1, 2], #v[3, 0, 2, 1],
  #v[3, 1, 0, 2], #v[3, 1, 2, 0], #v[3, 2, 0, 1], #v[3, 2, 1, 0]]).get i |>.get

private theorem permutationRow_injective : ∀ i u v,
    permutationRow i u = permutationRow i v → u = v := by
  decide +kernel

/-- Forward signs on 01, 02, 03, 12, 13, 23. The middle two rows
have a directed triangle and an isolated source or sink in the circulation. -/
private def tournamentShape (k : Fin 4) : Fin 6 → Bool := ![
  ![true, true, true, true, true, true],
  ![true, false, true, true, true, true],
  ![true, false, false, true, false, false],
  ![true, false, false, true, true, true]] k

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem tournament_classification : ∀ (a b c d e f : Bool),
    ∃ (i : Fin 24) (k : Fin 4), ∀ j : Fin 6,
      orientation ![a, b, c, d, e, f] (permutationRow i (pairLow j))
        (permutationRow i (pairHigh j)) = tournamentShape k j := by
  decide +kernel

noncomputable section

/-- The chart with six symmetric pair rates and weights for cycles
`0 → 1 → 2 → 0`, `0 → 1 → 3 → 0`, and `0 → 1 → 2 → 3 → 0`. -/
def balancedFluxChartK4 (x : Fin 9 → ℝ) (u v : Fin 4) : ℝ :=
  ((chartArcs u v).map x).sum

private def skew (q : Vertex → Vertex → ℝ) (j : Fin 6) : ℝ :=
  q (pairLow j) (pairHigh j) - q (pairHigh j) (pairLow j)

private theorem orientation_spec (q : Vertex → Vertex → ℝ) (u v : Vertex) (h : u ≠ v) :
    if orientation (fun j => decide (0 ≤ skew q j)) u v
      then 0 ≤ q u v - q v u
      else q u v - q v u ≤ 0 := by
  by_cases huv : u < v
  · have hp := (pairIndex_order u v huv).1
    simp only [orientation, ite_eq_left huv, skew, hp.1, hp.2]
    split <;> rename_i hs
    · exact of_decide_eq_true hs
    · exact le_of_not_ge (by simpa using hs)
  · have hvu : v < u := lt_of_le_of_ne (le_of_not_gt huv) h.symm
    have hp := (pairIndex_order v u hvu).2
    simp only [orientation, ite_eq_right huv, skew, hp.1, hp.2]
    by_cases hs : 0 ≤ q v u - q u v
    · simp [hs]
      linarith
    · simp [hs]
      linarith

private theorem shape_circulation (k : Fin 4) (a b c d e f : ℝ)
    (h : ∀ j : Fin 6, if tournamentShape k j then 0 ≤ ![a, b, c, d, e, f] j
      else ![a, b, c, d, e, f] j ≤ 0)
    (h0 : a + b + c = 0) (h1 : d + e = a) (h2 : f = b + d) :
    ∃ x y z : ℝ, 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧
      a = x + y + z ∧ b = -x ∧ c = -(y + z) ∧ d = x + z ∧ e = y ∧ f = z := by
  have ha := h 0
  have hb := h 1
  have hc := h 2
  have hd := h 3
  have he := h 4
  have hf := h 5
  fin_cases k
  · change 0 ≤ a at ha
    change 0 ≤ b at hb
    change 0 ≤ c at hc
    change 0 ≤ d at hd
    change 0 ≤ e at he
    change 0 ≤ f at hf
    refine ⟨0, 0, 0, le_rfl, le_rfl, le_rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  · change 0 ≤ c at hc
    change b ≤ 0 at hb
    change 0 ≤ e at he
    change 0 ≤ f at hf
    refine ⟨-b, 0, 0, by linarith, le_rfl, le_rfl, ?_, by simp, ?_, ?_, ?_, ?_⟩ <;> linarith
  · change c ≤ 0 at hc
    change b ≤ 0 at hb
    change e ≤ 0 at he
    change f ≤ 0 at hf
    refine ⟨-b, 0, 0, by linarith, le_rfl, le_rfl, ?_, by simp, ?_, ?_, ?_, ?_⟩ <;> linarith
  · change b ≤ 0 at hb
    change 0 ≤ e at he
    change 0 ≤ f at hf
    refine ⟨-b, e, f, by linarith, he, hf, ?_, by simp, ?_, ?_, rfl, rfl⟩ <;> linarith

private theorem split_pair (p q x y : ℝ) (h : p - q = x - y)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : x = 0 ∨ y = 0) :
    p = min p q + x ∧ q = min p q + y := by
  rcases hz with rfl | rfl
  · rw [min_eq_left (show p ≤ q by linarith)]
    constructor <;> linarith
  · rw [min_eq_right (show q ≤ p by linarith)]
    constructor <;> linarith

/-- Every nonnegative balanced flux on the off-diagonal arcs of `K4`
is a relabeling of the symmetric-pair and three-cycle chart. -/
theorem balanced_flux_normal_form_K4 (q : Fin 4 → Fin 4 → ℝ)
    (hn : ∀ u v, u ≠ v → 0 ≤ q u v) (hb : ∀ u, ∑ v, q u v = ∑ v, q v u) :
    ∃ π : Equiv.Perm (Fin 4), ∃ x : Fin 9 → ℝ, (∀ i, 0 ≤ x i) ∧
      ∀ u v, u ≠ v → q (π u) (π v) = balancedFluxChartK4 x u v := by
  let t (j : Fin 6) := decide (0 ≤ skew q j)
  have ht : ![t 0, t 1, t 2, t 3, t 4, t 5] = t := by
    funext j
    fin_cases j <;> rfl
  obtain ⟨i, k, hik⟩ := tournament_classification (t 0) (t 1) (t 2) (t 3) (t 4) (t 5)
  rw [ht] at hik
  have hi : Function.Injective (permutationRow i) := permutationRow_injective i
  let π : Equiv.Perm Vertex := Equiv.ofBijective _ ⟨hi, Finite.surjective_of_injective hi⟩
  let Q (u v : Vertex) := q (π u) (π v)
  have hbal (u : Vertex) : ∑ v, Q u v = ∑ v, Q v u := by
    exact (Equiv.sum_comp π (fun v => q (π u) v)).trans
      ((hb (π u)).trans (Equiv.sum_comp π (fun v => q v (π u))).symm)
  have hsign (j : Fin 6) : if tournamentShape k j then 0 ≤ skew Q j else skew Q j ≤ 0 := by
    rw [← hik j]
    have hne : ∀ j : Fin 6, pairLow j ≠ pairHigh j := by decide +kernel
    exact orientation_spec q _ _ (π.injective.ne (hne j))
  have h0 := hbal 0
  have h1 := hbal 1
  have h2 := hbal 2
  simp only [Fin.sum_univ_four] at h0 h1 h2
  have hz : ![skew Q 0, skew Q 1, skew Q 2, skew Q 3, skew Q 4, skew Q 5] = skew Q := by
    funext j
    fin_cases j <;> rfl
  obtain ⟨x, y, z, hx, hy, hz', h01, h02, h03, h12, h13, h23⟩ :=
    shape_circulation k (skew Q 0) (skew Q 1) (skew Q 2) (skew Q 3) (skew Q 4) (skew Q 5)
      (by rw [hz]; exact hsign)
      (by change (Q 0 1 - Q 1 0) + (Q 0 2 - Q 2 0) + (Q 0 3 - Q 3 0) = 0; linarith)
      (by change (Q 1 2 - Q 2 1) + (Q 1 3 - Q 3 1) = Q 0 1 - Q 1 0; linarith)
      (by change Q 2 3 - Q 3 2 = (Q 0 2 - Q 2 0) + (Q 1 2 - Q 2 1); linarith)
  let s (j : Fin 6) := min (Q (pairLow j) (pairHigh j)) (Q (pairHigh j) (pairLow j))
  let xs : ChartVars := ![s 0, s 1, s 2, s 3, s 4, s 5, x, y, z]
  refine ⟨π, xs, ?_, ?_⟩
  · have hs (j : Fin 6) : 0 ≤ s j := by
      have hne : ∀ j : Fin 6, pairLow j ≠ pairHigh j := by decide +kernel
      exact le_min (hn _ _ (π.injective.ne (hne j))) (hn _ _ (π.injective.ne (hne j).symm))
    intro j
    fin_cases j <;> first | exact hs _ | exact hx | exact hy | exact hz'
  · have p01 := split_pair (Q 0 1) (Q 1 0) (x + y + z) 0
      (by rw [sub_zero]; exact h01) (by positivity) le_rfl (Or.inr rfl)
    have p02 := split_pair (Q 0 2) (Q 2 0) 0 x
      (by rw [zero_sub]; exact h02) le_rfl hx (Or.inl rfl)
    have p03 := split_pair (Q 0 3) (Q 3 0) 0 (y + z)
      (by rw [zero_sub]; exact h03) le_rfl (by positivity) (Or.inl rfl)
    have p12 := split_pair (Q 1 2) (Q 2 1) (x + z) 0
      (by rw [sub_zero]; exact h12) (by positivity) le_rfl (Or.inr rfl)
    have p13 := split_pair (Q 1 3) (Q 3 1) y 0
      (by rw [sub_zero]; exact h13) hy le_rfl (Or.inr rfl)
    have p23 := split_pair (Q 2 3) (Q 3 2) z 0
      (by rw [sub_zero]; exact h23) hz' le_rfl (Or.inr rfl)
    intro u v huv
    change Q u v = balancedFluxChartK4 xs u v
    fin_cases u <;> fin_cases v <;> try exact (huv rfl).elim
    · change Q 0 1 = min (Q 0 1) (Q 1 0) + (x + (y + (z + (0))))
      simpa only [add_zero, add_assoc] using p01.1
    · change Q 0 2 = min (Q 0 2) (Q 2 0) + (0)
      simpa only [add_zero, add_assoc] using p02.1
    · change Q 0 3 = min (Q 0 3) (Q 3 0) + (0)
      simpa only [add_zero, add_assoc] using p03.1
    · change Q 1 0 = min (Q 0 1) (Q 1 0) + (0)
      simpa only [add_zero, add_assoc] using p01.2
    · change Q 1 2 = min (Q 1 2) (Q 2 1) + (x + (z + (0)))
      simpa only [add_zero, add_assoc] using p12.1
    · change Q 1 3 = min (Q 1 3) (Q 3 1) + (y + (0))
      simpa only [add_zero, add_assoc] using p13.1
    · change Q 2 0 = min (Q 0 2) (Q 2 0) + (x + (0))
      simpa only [add_zero, add_assoc] using p02.2
    · change Q 2 1 = min (Q 1 2) (Q 2 1) + (0)
      simpa only [add_zero, add_assoc] using p12.2
    · change Q 2 3 = min (Q 2 3) (Q 3 2) + (z + (0))
      simpa only [add_zero, add_assoc] using p23.1
    · change Q 3 0 = min (Q 0 3) (Q 3 0) + (y + (z + (0)))
      simpa only [add_zero, add_assoc] using p03.2
    · change Q 3 1 = min (Q 1 3) (Q 3 1) + (0)
      simpa only [add_zero, add_assoc] using p13.2
    · change Q 3 2 = min (Q 2 3) (Q 3 2) + (0)
      simpa only [add_zero, add_assoc] using p23.2

end

private abbrev FamilyIndex := Fin 78

/-- The 78 multiset classes occurring in the certificate, in ascending class ID
order. Entries are indices into the four rooted-tree tables. -/
private def familyRow (i : FamilyIndex) : Vertex → Fin 16 := (#v[
  #v[15, 15, 15, 15],
  #v[15, 15, 13, 15],
  #v[14, 13, 13, 14],
  #v[12, 12, 13, 13],
  #v[11, 14, 14, 12],
  #v[12, 12, 10, 13],
  #v[8, 8, 7, 11],
  #v[13, 11, 11, 7],
  #v[9, 11, 8, 7],
  #v[9, 9, 8, 6],
  #v[8, 8, 7, 6],
  #v[10, 10, 9, 5],
  #v[8, 8, 7, 5],
  #v[15, 6, 15, 15],
  #v[11, 6, 14, 12],
  #v[6, 6, 12, 10],
  #v[12, 0, 10, 13],
  #v[8, 0, 7, 11],
  #v[0, 0, 4, 8],
  #v[13, 2, 11, 7],
  #v[12, 0, 10, 7],
  #v[10, 2, 9, 5],
  #v[8, 0, 7, 5],
  #v[2, 2, 6, 4],
  #v[0, 0, 4, 4],
  #v[15, 6, 0, 15],
  #v[14, 3, 0, 14],
  #v[12, 0, 0, 13],
  #v[11, 6, 0, 12],
  #v[11, 3, 0, 12],
  #v[8, 3, 0, 11],
  #v[8, 0, 0, 11],
  #v[6, 6, 0, 10],
  #v[3, 3, 0, 9],
  #v[0, 0, 0, 8],
  #v[12, 1, 10, 1],
  #v[12, 0, 10, 1],
  #v[9, 1, 8, 1],
  #v[8, 0, 7, 1],
  #v[1, 1, 5, 1],
  #v[0, 0, 4, 1],
  #v[15, 7, 3, 3],
  #v[15, 6, 3, 3],
  #v[13, 7, 3, 3],
  #v[13, 2, 3, 3],
  #v[15, 7, 1, 3],
  #v[15, 6, 0, 3],
  #v[14, 4, 1, 2],
  #v[14, 3, 0, 2],
  #v[12, 1, 1, 1],
  #v[12, 0, 0, 1],
  #v[9, 7, 1, 3],
  #v[9, 4, 1, 2],
  #v[8, 3, 0, 2],
  #v[9, 1, 1, 1],
  #v[8, 0, 0, 1],
  #v[11, 6, 2, 0],
  #v[11, 6, 0, 0],
  #v[11, 5, 2, 0],
  #v[11, 3, 0, 0],
  #v[10, 5, 2, 0],
  #v[8, 3, 0, 0],
  #v[10, 2, 2, 0],
  #v[8, 0, 0, 0],
  #v[7, 7, 3, 3],
  #v[6, 6, 3, 3],
  #v[7, 7, 1, 3],
  #v[6, 6, 0, 3],
  #v[4, 4, 1, 2],
  #v[3, 3, 0, 2],
  #v[1, 1, 1, 1],
  #v[0, 0, 0, 1],
  #v[6, 6, 2, 0],
  #v[6, 6, 0, 0],
  #v[5, 5, 2, 0],
  #v[3, 3, 0, 0],
  #v[2, 2, 2, 0],
  #v[0, 0, 0, 0]]).get i |>.get

private def certificateFamily (i : FamilyIndex) : TreeFamily K4 :=
  fun r => rootedTreeK4 r (familyRow i r)

/-- Nonnegative integer log-weights for strict dominance, one row per family.
Arc coordinates are in row-major order with zero diagonal entries. -/
private def logRate (i : FamilyIndex) (e : Arc) : ℕ :=
  let j : Fin 16 := ⟨arcKey e, by unfold arcKey; omega⟩
  (#v[
  #v[0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0],
  #v[0, 0, 0, 1, 0, 0, 1, 2, 0, 0, 0, 1, 1, 2, 0, 0],
  #v[0, 0, 0, 1, 0, 0, 1, 1, 0, 1, 0, 0, 1, 1, 0, 0],
  #v[0, 0, 0, 2, 0, 0, 0, 1, 1, 0, 0, 0, 2, 2, 0, 0],
  #v[0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0],
  #v[0, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0],
  #v[0, 0, 1, 1, 0, 0, 1, 0, 1, 1, 0, 0, 1, 0, 0, 0],
  #v[0, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 1, 0, 1, 1, 0],
  #v[0, 0, 1, 0, 0, 0, 1, 2, 1, 0, 0, 1, 0, 2, 0, 0],
  #v[0, 0, 1, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 1, 0, 0],
  #v[0, 0, 2, 0, 0, 0, 1, 0, 2, 2, 0, 0, 1, 0, 0, 0],
  #v[0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0],
  #v[0, 0, 2, 0, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0],
  #v[0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 2, 2, 0, 2, 0],
  #v[0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 2, 2, 0, 2, 0],
  #v[0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 0],
  #v[0, 0, 0, 1, 0, 0, 0, 1, 1, 0, 0, 0, 2, 0, 0, 0],
  #v[0, 0, 1, 0, 0, 0, 1, 0, 2, 0, 0, 0, 1, 0, 0, 0],
  #v[0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0],
  #v[0, 0, 1, 0, 0, 0, 0, 1, 2, 0, 0, 2, 0, 0, 2, 0],
  #v[0, 0, 2, 0, 0, 0, 0, 1, 3, 0, 0, 2, 2, 0, 0, 0],
  #v[0, 1, 2, 0, 0, 0, 1, 0, 2, 0, 0, 1, 0, 0, 1, 0],
  #v[0, 1, 2, 0, 0, 0, 1, 0, 2, 0, 0, 1, 1, 0, 0, 0],
  #v[0, 1, 1, 0, 1, 0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0],
  #v[0, 2, 2, 0, 2, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0],
  #v[0, 2, 0, 3, 0, 0, 0, 1, 0, 0, 0, 1, 3, 0, 0, 0],
  #v[0, 1, 0, 2, 0, 0, 1, 1, 0, 1, 0, 0, 2, 0, 0, 0],
  #v[0, 2, 0, 3, 0, 0, 0, 1, 1, 0, 0, 0, 3, 0, 0, 0],
  #v[0, 1, 0, 2, 0, 0, 1, 0, 0, 0, 0, 1, 2, 0, 0, 0],
  #v[0, 1, 0, 2, 0, 0, 2, 0, 0, 2, 0, 1, 2, 0, 0, 0],
  #v[0, 1, 0, 1, 0, 0, 2, 0, 1, 2, 0, 0, 1, 0, 0, 0],
  #v[0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0],
  #v[0, 2, 0, 2, 1, 0, 0, 0, 0, 0, 0, 1, 2, 0, 0, 0],
  #v[0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 0],
  #v[0, 2, 0, 1, 2, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0],
  #v[0, 1, 1, 0, 0, 0, 0, 2, 1, 0, 0, 0, 1, 2, 0, 0],
  #v[0, 1, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 0, 0],
  #v[0, 1, 2, 0, 0, 0, 1, 1, 2, 0, 0, 0, 0, 1, 0, 0],
  #v[0, 2, 3, 0, 0, 0, 1, 0, 3, 0, 0, 0, 1, 0, 0, 0],
  #v[0, 1, 1, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 1, 0, 0],
  #v[0, 2, 1, 0, 2, 0, 0, 1, 1, 0, 0, 0, 1, 0, 0, 0],
  #v[0, 1, 0, 0, 0, 0, 0, 2, 0, 0, 0, 1, 0, 1, 0, 0],
  #v[0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 1, 0, 1, 0],
  #v[0, 1, 0, 0, 0, 0, 0, 2, 0, 0, 0, 1, 0, 2, 2, 0],
  #v[0, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0, 2, 0, 0, 2, 0],
  #v[0, 1, 0, 0, 0, 0, 1, 2, 0, 0, 0, 1, 1, 2, 0, 0],
  #v[0, 2, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 2, 0, 0, 0],
  #v[0, 1, 0, 0, 0, 0, 2, 2, 0, 2, 0, 0, 0, 1, 0, 0],
  #v[0, 1, 0, 0, 0, 0, 1, 1, 0, 1, 0, 0, 1, 0, 0, 0],
  #v[0, 2, 0, 0, 0, 0, 0, 2, 1, 0, 0, 0, 2, 3, 0, 0],
  #v[0, 2, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 2, 0, 0, 0],
  #v[0, 1, 0, 0, 0, 0, 2, 3, 0, 0, 0, 1, 0, 3, 0, 0],
  #v[0, 1, 0, 0, 0, 0, 2, 2, 0, 1, 0, 0, 0, 2, 0, 0],
  #v[0, 2, 0, 0, 0, 0, 2, 0, 2, 3, 0, 0, 1, 0, 0, 0],
  #v[0, 1, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 1, 0, 0],
  #v[0, 2, 0, 0, 0, 0, 1, 0, 2, 0, 0, 0, 1, 0, 0, 0],
  #v[0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 2, 1, 0, 2, 0],
  #v[0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0],
  #v[0, 1, 0, 0, 0, 0, 2, 0, 0, 2, 0, 2, 0, 0, 1, 0],
  #v[0, 1, 0, 0, 0, 0, 2, 0, 0, 2, 0, 1, 1, 0, 0, 0],
  #v[0, 1, 0, 0, 0, 0, 2, 0, 0, 1, 0, 0, 0, 0, 1, 0],
  #v[0, 2, 0, 0, 0, 0, 3, 0, 1, 2, 0, 0, 1, 0, 0, 0],
  #v[0, 1, 0, 0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 0, 1, 0],
  #v[0, 2, 0, 0, 0, 0, 2, 0, 1, 0, 0, 0, 1, 0, 0, 0],
  #v[0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 0, 1, 0, 1, 1, 0],
  #v[0, 2, 0, 0, 2, 0, 0, 1, 0, 0, 0, 1, 1, 0, 1, 0],
  #v[0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 2, 0, 0],
  #v[0, 3, 0, 0, 2, 0, 0, 1, 0, 0, 0, 1, 2, 0, 0, 0],
  #v[0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0],
  #v[0, 2, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0],
  #v[0, 2, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0],
  #v[0, 2, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0],
  #v[0, 2, 0, 0, 2, 0, 1, 0, 0, 0, 0, 2, 1, 0, 2, 0],
  #v[0, 2, 0, 0, 2, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0],
  #v[0, 1, 0, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 1, 0],
  #v[0, 2, 0, 0, 2, 0, 2, 0, 0, 1, 0, 0, 1, 0, 0, 0],
  #v[0, 2, 0, 0, 2, 0, 1, 0, 1, 0, 0, 1, 0, 0, 1, 0],
  #v[0, 3, 0, 0, 3, 0, 2, 0, 1, 0, 0, 0, 1, 0, 0, 0]]).get i |>.get j

private def logScore (i : FamilyIndex) (r : Vertex) (j : Fin 16) : ℕ :=
  logRate i (treeArc r j 0) + logRate i (treeArc r j 1) + logRate i (treeArc r j 2)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem logScore_strict : ∀ (i : FamilyIndex) (r : Vertex) (j : Fin 16),
    j ≠ familyRow i r → logScore i r j < logScore i r (familyRow i r) := by
  decide +kernel

/-- The 93 cubics for the complete four-state graph. Each entry contains the three
variable indices and the family indices with coefficient one for that monomial. -/
private def chartCertificate : List (List (Fin 9) × List FamilyIndex) := [
  ([8, 8, 8], [57]),
  ([7, 8, 8], [46, 57]),
  ([7, 7, 8], [46]),
  ([6, 8, 8], [57, 63]),
  ([6, 7, 8], [46, 55, 63]),
  ([6, 7, 7], [50]),
  ([6, 6, 8], [63]),
  ([6, 6, 7], [55]),
  ([5, 8, 8], [56]),
  ([5, 7, 8], [42, 56]),
  ([5, 7, 7], [42]),
  ([5, 6, 8], [56, 62]),
  ([5, 6, 7], [44, 56]),
  ([5, 6, 6], [62]),
  ([4, 8, 8], [45]),
  ([4, 7, 8], [45]),
  ([4, 6, 8], [49, 51]),
  ([4, 6, 7], [49]),
  ([4, 6, 6], [54]),
  ([4, 5, 8], [41]),
  ([4, 5, 7], [41]),
  ([4, 5, 6], [43]),
  ([3, 8, 8], [59]),
  ([3, 7, 8], [48, 59]),
  ([3, 7, 7], [48]),
  ([3, 6, 8], [61]),
  ([3, 6, 7], [53]),
  ([3, 5, 8], [58]),
  ([3, 5, 7], [58]),
  ([3, 5, 6], [60]),
  ([3, 4, 8], [47]),
  ([3, 4, 7], [47]),
  ([3, 4, 6], [52]),
  ([2, 8, 8], [28]),
  ([2, 7, 8], [25]),
  ([2, 6, 8], [28, 31]),
  ([2, 6, 7], [27]),
  ([2, 6, 6], [31]),
  ([2, 5, 8], [14]),
  ([2, 5, 7], [13]),
  ([2, 5, 6], [14]),
  ([2, 4, 8], [1]),
  ([2, 4, 6], [3]),
  ([2, 4, 5], [0]),
  ([2, 3, 8], [29]),
  ([2, 3, 7], [26]),
  ([2, 3, 6], [30]),
  ([2, 3, 5], [4]),
  ([2, 3, 4], [2]),
  ([1, 8, 8], [22]),
  ([1, 7, 8], [20, 38]),
  ([1, 7, 7], [36]),
  ([1, 6, 8], [22]),
  ([1, 6, 7], [38]),
  ([1, 5, 8], [21]),
  ([1, 5, 7], [19]),
  ([1, 5, 6], [21]),
  ([1, 4, 8], [8, 35]),
  ([1, 4, 7], [35]),
  ([1, 4, 6], [37]),
  ([1, 4, 5], [7]),
  ([1, 3, 8], [12]),
  ([1, 3, 7], [10]),
  ([1, 3, 5], [11]),
  ([1, 3, 4], [9]),
  ([1, 2, 8], [17]),
  ([1, 2, 7], [16]),
  ([1, 2, 6], [17]),
  ([1, 2, 4], [5]),
  ([1, 2, 3], [6]),
  ([0, 8, 8], [73]),
  ([0, 7, 8], [67]),
  ([0, 6, 8], [77]),
  ([0, 6, 7], [71]),
  ([0, 5, 8], [72]),
  ([0, 5, 7], [65]),
  ([0, 5, 6], [76]),
  ([0, 4, 8], [66]),
  ([0, 4, 6], [70]),
  ([0, 4, 5], [64]),
  ([0, 3, 8], [75]),
  ([0, 3, 7], [69]),
  ([0, 3, 5], [74]),
  ([0, 3, 4], [68]),
  ([0, 2, 8], [32]),
  ([0, 2, 6], [34]),
  ([0, 2, 5], [15]),
  ([0, 2, 3], [33]),
  ([0, 1, 8], [24]),
  ([0, 1, 7], [40]),
  ([0, 1, 5], [23]),
  ([0, 1, 4], [39]),
  ([0, 1, 2], [18]) ]

private abbrev CertificateTerm := FamilyIndex × List (Fin 9)

private def certificateTerms : List CertificateTerm :=
  chartCertificate.flatMap fun (m, indices) => indices.map fun i => (i, m)

private def selectTerms (terms : List CertificateTerm) (p : FamilyIndex → Bool) :
    List (List (Fin 9)) :=
  terms.filterMap fun (i, m) => if p i then some m else none

private def treeSelected (r : Vertex) (j : Fin 16) (e : Option Arc) : Bool :=
  match e with
  | none => true
  | some e => decide (e.1 ≠ r ∧ k4Parents r j e.1 = e.2)

private def familySelected (r : Vertex) (e : Option Arc) (i : FamilyIndex) : Bool :=
  treeSelected r (familyRow i r) e

private def expandCubic (a b c : List (Fin 9)) : List (List (Fin 9)) :=
  a.flatMap fun i => b.flatMap fun j => c.map fun k => [i, j, k]

private def treeExpansion (r : Vertex) (j : Fin 16) : List (List (Fin 9)) :=
  let vars (k : Fin 3) := chartArcs (treeArc r j k).1 (treeArc r j k).2
  expandCubic (vars 0) (vars 1) (vars 2)

private def chartExpansion (r : Vertex) (e : Option Arc) : List (List (Fin 9)) :=
  (List.finRange 16).flatMap fun j => if treeSelected r j e then treeExpansion r j else []

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem chart_coefficients (r : Vertex) :
    (∀ u v : Vertex,
      sortedPolynomial 9 Fin.val (selectTerms certificateTerms (familySelected r (some (u, v)))) =
        sortedPolynomial 9 Fin.val (chartExpansion r (some (u, v)))) ∧
    sortedPolynomial 9 Fin.val (selectTerms certificateTerms (familySelected r none)) =
      sortedPolynomial 9 Fin.val (chartExpansion r none) := by
  fin_cases r <;> decide +kernel

noncomputable section

private theorem certificateFamily_dominant (i : FamilyIndex) :
    IsDominant K4 (certificateFamily i) := by
  let W (u v : Vertex) : ℝ := 2 ^ logRate i (u, v)
  refine ⟨W, fun u v _ => pow_pos (by norm_num) _, ?_⟩
  intro r T hT
  obtain ⟨j, rfl⟩ := (k4TreeEquiv r).surjective T
  have hj : j ≠ familyRow i r := fun h => hT (congrArg (rootedTreeK4 r) h)
  have hweight (j : Fin 16) : treeWeight W (rootedTreeK4 r j) = (2 : ℝ) ^ logScore i r j := by
    rw [k4TreeWeight]
    simp only [W, logScore, treeArc, pow_add]
  change treeWeight W (rootedTreeK4 r j) < treeWeight W (rootedTreeK4 r (familyRow i r))
  rw [hweight, hweight]
  exact pow_lt_pow_right₀ (by norm_num) (logScore_strict i r j hj)

private theorem eval_selected (x : ChartVars) (terms : List CertificateTerm)
    (p : FamilyIndex → Bool) :
    evalPolynomial x (selectTerms terms p) =
      (terms.map fun (i, m) => if p i then evalMonomial x m else 0).sum := by
  induction terms with
  | nil => rfl
  | cons a ts ih =>
    obtain ⟨i, m⟩ := a
    cases hp : p i <;>
      simp [selectTerms, evalPolynomial, hp, ← ih]

private def thetaNumerator (x : ChartVars) (i : FamilyIndex) : ℝ :=
  evalPolynomial x (selectTerms certificateTerms (fun j => decide (j = i)))

private theorem thetaNumerator_nonneg (x : ChartVars) (hx : ∀ i, 0 ≤ x i) (i : FamilyIndex) :
    0 ≤ thetaNumerator x i := by
  have hm (m : List (Fin 9)) : 0 ≤ evalMonomial x m := by
    induction m with
    | nil => exact zero_le_one
    | cons a m ih => exact mul_nonneg (hx a) ih
  unfold thetaNumerator evalPolynomial
  generalize selectTerms certificateTerms (fun j => decide (j = i)) = terms
  induction terms with
  | nil => exact le_rfl
  | cons a ts ih => exact add_nonneg (hm a) ih

set_option maxRecDepth 4096 in
private theorem sum_families (x : ChartVars) (p : FamilyIndex → Bool) :
    (∑ i, thetaNumerator x i * (if p i then 1 else 0)) =
      evalPolynomial x (selectTerms certificateTerms p) := by
  simp only [thetaNumerator, eval_selected, decide_eq_true_eq]
  generalize certificateTerms = ts
  induction ts with
  | nil => simp
  | cons a ts ih =>
    obtain ⟨i, m⟩ := a
    simp only [List.map_cons, List.sum_cons, add_mul, Finset.sum_add_distrib, ih]
    congr 1
    have h (j : FamilyIndex) :
        (if i = j then evalMonomial x m else 0) * (if p j then 1 else 0) =
          if j = i then (if p i then evalMonomial x m else 0) else 0 := by
      by_cases hj : j = i
      · subst j
        cases p i <;> simp
      · simp [hj, Ne.symm hj]
    simp [h]

private theorem eval_expandCubic (x : ChartVars) (a b c : List (Fin 9)) :
    evalPolynomial x (expandCubic a b c) = (a.map x).sum * (b.map x).sum * (c.map x).sum := by
  simp only [evalPolynomial, expandCubic, List.map_flatMap, sum_flatMap, List.map_map,
    Function.comp_def, evalMonomial, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, mul_one, List.sum_map_mul_left, List.sum_map_mul_right, mul_assoc]

private theorem eval_treeExpansion (x : ChartVars) (r : Vertex) (j : Fin 16) :
    evalPolynomial x (treeExpansion r j) = treeWeight (balancedFluxChartK4 x) (rootedTreeK4 r j) := by
  rw [treeExpansion, eval_expandCubic, k4TreeWeight]
  rfl

private theorem eval_chartExpansion (x : ChartVars) (r : Vertex) (e : Option Arc) :
    evalPolynomial x (chartExpansion r e) =
      ∑ j : Fin 16, if treeSelected r j e then treeWeight (balancedFluxChartK4 x) (rootedTreeK4 r j) else 0 := by
  unfold evalPolynomial chartExpansion
  rw [List.map_flatMap, sum_flatMap, Fin.sum_univ_def]
  congr 1
  apply List.map_congr_left
  intro j _
  split
  · exact eval_treeExpansion x r j
  · rfl

private theorem chart_identity (x : ChartVars) (r : Vertex) (e : Option Arc) :
    (∑ i, thetaNumerator x i * (if familySelected r e i then 1 else 0)) =
      ∑ T : RootedTree K4 r,
        if e.elim true T.usesEdge then treeWeight (balancedFluxChartK4 x) T else 0 := by
  have h : sortedPolynomial 9 Fin.val (selectTerms certificateTerms (familySelected r e)) =
      sortedPolynomial 9 Fin.val (chartExpansion r e) := by
    rcases e with _ | ⟨u, v⟩
    · exact (chart_coefficients r).2
    · exact (chart_coefficients r).1 u v
  have he := congrArg (evalPolynomial x) h
  rw [eval_sortedPolynomial, eval_sortedPolynomial] at he
  rw [sum_families, he, eval_chartExpansion, ← (k4TreeEquiv r).sum_comp]
  apply Finset.sum_congr rfl
  intro j _
  cases e <;> rfl

private theorem chart_mass (x : ChartVars) (r : Vertex) :
    (∑ i, thetaNumerator x i) = treeSum K4 (balancedFluxChartK4 x) r := by
  simpa [familySelected, treeSelected, treeSum] using chart_identity x r none

private theorem chart_marginal (x : ChartVars) (r : Vertex) (e : Arc) :
    (∑ i, thetaNumerator x i * M_mat (certificateFamily i) r e) =
      ∑ T : RootedTree K4 r, if T.usesEdge e then treeWeight (balancedFluxChartK4 x) T else 0 :=
  chart_identity x r (some e)

private theorem prod_tree_pos {n : ℕ} {G : Fin n → Fin n → Prop}
    {W : Fin n → Fin n → ℝ} (hW : ∀ u v, G u v → 0 < W u v) {r : Fin n}
    (T : RootedTree G r) : 0 < treeWeight W T :=
  Finset.prod_pos fun u hu => hW u _ (T.valid_edge u (Finset.mem_erase.mp hu).1)

private theorem treeSum_pos_from_tree {n : ℕ} {G : Fin n → Fin n → Prop} [DecidableRel G]
    {W : Fin n → Fin n → ℝ} (hW : ∀ u v, G u v → 0 < W u v) {r : Fin n}
    (hT : Nonempty (RootedTree G r)) : 0 < treeSum G W r := by
  obtain ⟨T⟩ := hT
  exact Finset.sum_pos (fun U _ => prod_tree_pos hW U) ⟨T, Finset.mem_univ _⟩

private theorem treeSum_K4_pos {W : Vertex → Vertex → ℝ} (hW : ∀ u v, K4 u v → 0 < W u v)
    (r : Vertex) : 0 < treeSum K4 W r :=
  treeSum_pos_from_tree hW ⟨rootedTreeK4 r 0⟩

private theorem P_mat_K4_congr {U W : Vertex → Vertex → ℝ}
    (h : ∀ u v, u ≠ v → U u v = W u v) (r : Vertex) (e : Arc) :
    P_mat K4 U r e = P_mat K4 W r e := by
  have hw (T : RootedTree K4 r) : treeWeight U T = treeWeight W T := by
    apply Finset.prod_congr rfl
    intro u hu
    exact h u _ (T.valid_edge u (Finset.mem_erase.mp hu).1)
  simp only [P_mat, treeSum, hw]

private theorem iterate_conjugate (π : Equiv.Perm Vertex) (p : Parents) (u : Vertex) :
    ((fun v => π (p (π.symm v)))^[4]) u = π ((p^[4]) (π.symm u)) := by
  have h : Function.Semiconj π p (fun v => π (p (π.symm v))) := by
    intro v
    simp
  simpa only [Equiv.apply_symm_apply] using (h.iterate_right 4 (π.symm u)).symm

private def relabelK4Tree (π : Equiv.Perm Vertex) (r : Vertex) :
    RootedTree K4 (π.symm r) ≃ RootedTree K4 r where
  toFun T := ⟨fun u => π (T.parent (π.symm u)),
    by simp [T.root_fixed],
    fun u hu => by
      have h := T.valid_edge (π.symm u) (π.symm.injective.ne hu)
      change π.symm u ≠ T.parent (π.symm u) at h
      change u ≠ π (T.parent (π.symm u))
      simpa using π.injective.ne h,
    fun u => by simp [iterate_conjugate, T.reaches_root]⟩
  invFun T := ⟨fun u => π.symm (T.parent (π u)),
    by simp [T.root_fixed],
    fun u hu => by
      have h := T.valid_edge (π u) (by simpa using π.injective.ne hu)
      change π u ≠ T.parent (π u) at h
      change u ≠ π.symm (T.parent (π u))
      simpa using π.symm.injective.ne h,
    fun u => by
      exact (iterate_conjugate π.symm T.parent u).trans
        (congrArg π.symm (T.reaches_root (π u)))⟩
  left_inv T := RootedTree.ext (by funext u; simp)
  right_inv T := RootedTree.ext (by funext u; simp)

private theorem relabelK4Tree_usesEdge (π : Equiv.Perm Vertex) {r : Vertex}
    (T : RootedTree K4 (π.symm r)) (u v : Vertex) :
    ((relabelK4Tree π r) T).usesEdge (u, v) = T.usesEdge (π.symm u, π.symm v) := by
  simp only [RootedTree.usesEdge, relabelK4Tree, Equiv.coe_fn_mk, π.symm.injective.ne_iff]
  congr 1
  rw [← π.eq_symm_apply]

private theorem relabelK4Tree_weight (π : Equiv.Perm Vertex) {r : Vertex}
    (T : RootedTree K4 (π.symm r)) (W : Vertex → Vertex → ℝ) :
    treeWeight W ((relabelK4Tree π r) T) = treeWeight (fun u v => W (π u) (π v)) T := by
  unfold treeWeight
  refine Finset.prod_equiv π.symm (fun u => ?_) (fun u _ => ?_)
  · simp [π.symm.injective.ne_iff]
  · simp [relabelK4Tree]

private def relabelK4Family (π : Equiv.Perm Vertex) (α : TreeFamily K4) :
    TreeFamily K4 := fun r => relabelK4Tree π r (α (π.symm r))

private theorem relabelK4Family_dominant (π : Equiv.Perm Vertex) {α : TreeFamily K4}
    (h : IsDominant K4 α) : IsDominant K4 (relabelK4Family π α) := by
  obtain ⟨W, hp, hm⟩ := h
  refine ⟨fun u v => W (π.symm u) (π.symm v),
    fun u v huv => hp _ _ (π.symm.injective.ne huv), ?_⟩
  intro r T hT
  obtain ⟨U, rfl⟩ := (relabelK4Tree π r).surjective T
  have hne : U ≠ α (π.symm r) := fun h => hT (congrArg (relabelK4Tree π r) h)
  simpa only [relabelK4Family, relabelK4Tree_weight, Equiv.symm_apply_apply]
    using hm (π.symm r) U hne

private theorem P_mat_K4_relabel (π : Equiv.Perm Vertex) (W : Vertex → Vertex → ℝ)
    (r u v : Vertex) :
    P_mat K4 W r (u, v) =
      P_mat K4 (fun a b => W (π a) (π b)) (π.symm r) (π.symm u, π.symm v) := by
  unfold P_mat treeSum
  rw [← (relabelK4Tree π r).sum_comp, ← (relabelK4Tree π r).sum_comp]
  simp only [relabelK4Tree_usesEdge, relabelK4Tree_weight]

private theorem dom_mixture_K4 {W : Vertex → Vertex → ℝ}
    (F : FamilyIndex → TreeFamily K4) (w : FamilyIndex → ℝ)
    (hn : ∀ i, 0 ≤ w i) (ht : ∑ i, w i = 1) (hd : ∀ i, IsDominant K4 (F i))
    (hm : ∀ r e, P_mat K4 W r e = ∑ i, w i * M_mat (F i) r e) : ConjectureADom K4 W := by
  classical
  let θ (α : TreeFamily K4) := ∑ i, if F i = α then w i else 0
  have hsum (f : TreeFamily K4 → ℝ) : (∑ α, θ α * f α) = ∑ i, w i * f (F i) := by
    simp only [θ, Finset.sum_mul, ite_mul, zero_mul]
    rw [Finset.sum_comm]
    simp
  refine ⟨θ, fun α => Finset.sum_nonneg fun i _ => by split <;> simp [hn], ?_, ?_, ?_⟩
  · intro α hα
    have h (i : FamilyIndex) : F i ≠ α := fun he => hα (he ▸ hd i)
    simp [θ, h]
  · simpa only [mul_one, ht] using hsum (fun _ => 1)
  · intro r e
    exact (hm r e).trans (hsum fun α => M_mat α r e).symm

attribute [local irreducible] treeSum thetaNumerator

/-- At arbitrary positive rates on the complete four-state graph, the tree-edge
marginals are a convex mixture of strictly dominant tree families. -/
theorem conjectureADom_K4 (W : Fin 4 → Fin 4 → ℝ)
    (hW : ∀ u v, completeDigraph 4 u v → 0 < W u v) :
    ConjectureADom (completeDigraph 4) W := by
  let q (u v : Vertex) := treeSum K4 W u * W u v
  have hq (u v : Vertex) (huv : u ≠ v) : 0 < q u v :=
    mul_pos (treeSum_K4_pos hW u) (hW u v huv)
  obtain ⟨π, x, hx, hchart⟩ := balanced_flux_normal_form_K4 q
    (fun u v h => (hq u v h).le) (kirchhoff_balanced_flux_K4 W)
  have hxpos : ∀ u v, K4 u v → 0 < balancedFluxChartK4 x u v := by
    intro u v huv
    rw [← hchart u v huv]
    exact hq _ _ (π.injective.ne huv)
  let A := ∑ i, thetaNumerator x i
  have hA : 0 < A := by
    rw [show A = treeSum K4 (balancedFluxChartK4 x) 0 from chart_mass x 0]
    exact treeSum_K4_pos hxpos 0
  let w (i : FamilyIndex) := thetaNumerator x i / A
  have hmass : ∑ i, w i = 1 := by
    simp only [w, ← Finset.sum_div]
    exact div_self hA.ne'
  have hmix (r : Vertex) (e : Arc) :
      P_mat K4 (balancedFluxChartK4 x) r e = ∑ i, w i * M_mat (certificateFamily i) r e := by
    rw [P_mat, ← chart_marginal, ← chart_mass]
    simp only [w, div_mul_eq_mul_div, Finset.sum_div, A]
  refine dom_mixture_K4 (fun i => relabelK4Family π (certificateFamily i)) w
    (fun i => div_nonneg (thetaNumerator_nonneg x hx i) hA.le) hmass
    (fun i => relabelK4Family_dominant π (certificateFamily_dominant i)) ?_
  rintro r ⟨u, v⟩
  rw [← P_mat_scale K4 W (treeSum K4 W) (treeSum_K4_pos hW),
    P_mat_K4_relabel π q r u v, P_mat_K4_congr hchart, hmix]
  simp only [M_mat, relabelK4Family, relabelK4Tree_usesEdge]

theorem conjectureA_K4 (W : Fin 4 → Fin 4 → ℝ)
    (hW : ∀ u v, completeDigraph 4 u v → 0 < W u v) : ConjectureA (completeDigraph 4) W :=
  (conjectureADom_K4 W hW).toConjectureA

theorem conjectureB_K4 (W : Fin 4 → Fin 4 → ℝ)
    (hW : ∀ u v, completeDigraph 4 u v → 0 < W u v) : ConjectureB (completeDigraph 4) W :=
  (conjectureA_iff_conjectureB (treeSum_K4_pos hW)).mp (conjectureA_K4 W hW)

theorem conjectureC_K4 (W : Fin 4 → Fin 4 → ℝ)
    (hW : ∀ u v, completeDigraph 4 u v → 0 < W u v) (d : Fin 4 × Fin 4 → ℝ) :
    ConjectureC (completeDigraph 4) W d := by
  obtain ⟨θ, hθ, h⟩ := conjectureB_K4 W hW
  exact ⟨θ, hθ, h d⟩

private theorem sub_complete_of_loopless {n : ℕ} {G : Fin n → Fin n → Prop}
    (hloop : ∀ u, ¬ G u u) (u v : Fin n) (huv : G u v) : completeDigraph n u v := by
  intro he
  subst v
  exact hloop u huv

private theorem conjectures_of_complete {n : ℕ} {G : Fin n → Fin n → Prop} [DecidableRel G]
    (hK : ∀ W : Fin n → Fin n → ℝ, (∀ u v, completeDigraph n u v → 0 < W u v) →
      ConjectureA (completeDigraph n) W)
    (hloop : ∀ u, ¬ G u u) (hc : ∀ u v, Relation.ReflTransGen G u v)
    (W : Fin n → Fin n → ℝ) (hW : ∀ u v, G u v → 0 < W u v) :
    ConjectureA G W ∧ ConjectureB G W ∧ ∀ d, ConjectureC G W d := by
  have hT := trees_of_strongly_connected hc
  have hA := conjectureA_of_spanning_supergraph
    (sub_complete_of_loopless hloop) hT hK W hW
  have hB := (conjectureA_iff_conjectureB (fun r => treeSum_pos_from_tree hW (hT r))).mp hA
  exact ⟨hA, hB, fun d => by obtain ⟨θ, hθ, h⟩ := hB; exact ⟨θ, hθ, h d⟩⟩

/-- The result holds on every loopless strongly connected four-state digraph. -/
theorem conjectures_four_state_of_strongly_connected
    (G : Fin 4 → Fin 4 → Prop) [DecidableRel G]
    (hloop : ∀ u, ¬ G u u) (hc : ∀ u v, Relation.ReflTransGen G u v)
    (W : Fin 4 → Fin 4 → ℝ) (hW : ∀ u v, G u v → 0 < W u v) :
    ConjectureA G W ∧ ConjectureB G W ∧ ∀ d, ConjectureC G W d :=
  conjectures_of_complete conjectureA_K4 hloop hc W hW

private theorem conjectures_empty_state (G : Fin 0 → Fin 0 → Prop) [DecidableRel G]
    (W : Fin 0 → Fin 0 → ℝ) :
    ConjectureA G W ∧ ConjectureB G W ∧ ∀ d, ConjectureC G W d := by
  let α : TreeFamily G := fun r => r.elim0
  have hu (β γ : TreeFamily G) : β = γ := funext fun r => r.elim0
  have hθ : UniqueWeights G (fun _ => 1) := by
    refine ⟨fun _ => zero_le_one, fun β hb => (hb (fun γ _ => hu γ β)).elim, ?_⟩
    rw [Finset.sum_eq_single α]
    · intro β _ hβ
      exact (hβ (hu β α)).elim
    · intro hα
      exact (hα (Finset.mem_univ α)).elim
  exact ⟨⟨_, hθ, fun r => r.elim0⟩, ⟨_, hθ, fun _ r => r.elim0⟩,
    fun _ => ⟨_, hθ, fun r => r.elim0⟩⟩

/-- Universal validity of A and B on strongly connected loopless digraphs
has threshold four. Every larger complete digraph has a common counterexample. -/
theorem sharp_dimension_threshold_AB (N : ℕ) :
    (N ≤ 4 ↔ ∀ (G : Fin N → Fin N → Prop) [DecidableRel G],
      (∀ u, ¬ G u u) → (∀ u v, Relation.ReflTransGen G u v) →
      ∀ W : Fin N → Fin N → ℝ, (∀ u v, G u v → 0 < W u v) →
        ConjectureA G W ∧ ConjectureB G W) ∧
    (5 ≤ N → ∃ W : Fin N → Fin N → ℝ, (∀ u v, completeDigraph N u v → 0 < W u v) ∧
      (∀ r, 0 < treeSum (completeDigraph N) W r) ∧
      ¬ ConjectureA (completeDigraph N) W ∧ ¬ ConjectureB (completeDigraph N) W) := by
  refine ⟨⟨?_, ?_⟩, not_conjectureB_completeGraph_all_ge_five N⟩
  · intro hN G dG hloop hc W hW
    have hall : ConjectureA G W ∧ ConjectureB G W ∧ ∀ d, ConjectureC G W d := by
      interval_cases N
      · exact conjectures_empty_state G W
      · exact conjectures_cactus_spanning_subgraph BuiltFromCactusBlocks.singleton G
          (sub_complete_of_loopless hloop) hc W hW
      · exact conjectures_of_complete (fun V hV => (conjectureADom_twoState V hV).toConjectureA)
          hloop hc W hW
      · exact conjectures_three_state_of_strongly_connected hloop hc hW
      · exact conjectures_four_state_of_strongly_connected G hloop hc W hW
    exact ⟨hall.1, hall.2.1⟩
  · intro h
    by_contra! hN
    obtain ⟨W, hW, _, hnA, _⟩ := not_conjectureB_completeGraph_all_ge_five N hN
    have hc (u v : Fin N) : Relation.ReflTransGen (completeDigraph N) u v := by
      by_cases he : u = v
      · subst v
        exact .refl
      · exact .single he
    exact hnA (h (completeDigraph N) (fun _ he => he rfl) hc W hW).1

end

end FancherHorowitz
