import Conjectures.FancherHorowitz.GeneralTheorems
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

open scoped BigOperators

namespace FancherHorowitz

def K3 : Fin 3 → Fin 3 → Prop := fun u v => u ≠ v

instance : DecidableRel K3 := fun u v => inferInstanceAs (Decidable (u ≠ v))

private abbrev Vertex := Fin 3
private abbrev Rows := Fin 3 × Fin 3 × Fin 3
private abbrev Parents := Vertex → Vertex

/-- The parent maps of the three trees for each root, in the row order of
Fig. S.1. The library indexes each arc by source then destination. -/
private def treeParents (r i : Fin 3) : Parents := ![
  ![![0, 0, 0], ![0, 2, 0], ![0, 0, 1]],
  ![![1, 1, 0], ![2, 1, 1], ![1, 1, 1]],
  ![![2, 0, 2], ![2, 2, 2], ![1, 2, 2]]
  ] r i

private abbrev ValidParents (r : Vertex) (p : Parents) : Prop :=
  p r = r ∧ (∀ v, v ≠ r → K3 v (p v)) ∧ (∀ v, (p^[3]) v = r)

private theorem treeParents_valid : ∀ r i, ValidParents r (treeParents r i) := by
  decide +kernel

private def triangleTree (r i : Fin 3) : RootedTree K3 r :=
  ⟨treeParents r i, (treeParents_valid r i).1, (treeParents_valid r i).2.1,
    (treeParents_valid r i).2.2⟩

private theorem parent_vectors_complete : ∀ (r a b c : Fin 3),
    ValidParents r ![a, b, c] → ∃ i, ∀ v, treeParents r i v = ![a, b, c] v := by
  decide +kernel

private theorem triangleTree_bijective (r : Fin 3) : Function.Bijective (triangleTree r) := by
  have hdist : ∀ (r i j : Fin 3), (∀ v, treeParents r i v = treeParents r j v) → i = j := by
    decide +kernel
  refine ⟨fun i j h => hdist r i j (congrFun (congrArg RootedTree.parent h)), ?_⟩
  intro T
  have hp : ![T.parent 0, T.parent 1, T.parent 2] = T.parent := by
    funext v
    fin_cases v <;> rfl
  have hvalid : ValidParents r ![T.parent 0, T.parent 1, T.parent 2] := by
    rw [hp]
    exact ⟨T.root_fixed, T.valid_edge, T.reaches_root⟩
  obtain ⟨i, hi⟩ := parent_vectors_complete r _ _ _ hvalid
  exact ⟨i, RootedTree.ext ((funext hi).trans hp)⟩

/-- The family numbering of Figs. S.2–S.4, with row indices starting at zero. -/
private def familyRows : Fin 27 → Rows := ![
  (2, 1, 0), (2, 2, 0), (2, 1, 1), (0, 1, 0), (0, 0, 0), (2, 2, 2),
  (1, 1, 1), (1, 0, 1), (0, 0, 2), (1, 2, 2), (1, 0, 2),
  (1, 1, 0), (0, 1, 1), (2, 0, 0), (0, 2, 0), (2, 2, 1), (2, 1, 2),
  (2, 0, 2), (0, 2, 2), (1, 2, 1), (1, 1, 2), (1, 0, 0), (0, 0, 1),
  (1, 2, 0), (2, 0, 1), (0, 1, 2), (0, 2, 1)
  ]

private theorem familyRows_bijective : Function.Bijective familyRows := by
  change (∀ i j, familyRows i = familyRows j → i = j) ∧ (∀ x, ∃ i, familyRows i = x)
  decide +kernel

private def rowAt (x : Rows) (r : Vertex) : Fin 3 := ![x.1, x.2.1, x.2.2] r

private def family (i : Fin 27) : TreeFamily K3 := fun r => triangleTree r (rowAt (familyRows i) r)

private theorem family_bijective : Function.Bijective family := by
  constructor
  · intro i j h
    apply familyRows_bijective.1
    have hr (r : Vertex) := (triangleTree_bijective r).1 (congrFun h r)
    exact Prod.ext (hr 0) (Prod.ext (hr 1) (hr 2))
  · intro σ
    choose i hi using fun r => (triangleTree_bijective r).2 (σ r)
    obtain ⟨j, hj⟩ := familyRows_bijective.2 (i 0, i 1, i 2)
    refine ⟨j, funext fun r => ?_⟩
    unfold family
    rw [hj]
    fin_cases r <;> exact hi _

private def singletonId (i : Fin 11) : Fin 27 := i.castLE (by decide)

private def incidence (i : Fin 27) (r : Vertex) (e : Vertex × Vertex) : ℕ :=
  if (family i r).usesEdge e then 1 else 0

private theorem incidence_cast (i : Fin 27) (r : Vertex) (e : Vertex × Vertex) :
    (incidence i r e : ℝ) = M_mat (family i) r e := by
  simp [incidence, M_mat, Nat.cast_ite]

private theorem edgeMultiset_family (i : Fin 27) (e : Vertex × Vertex) :
    edgeMultiset (family i) e = ∑ r, incidence i r e := by
  unfold edgeMultiset
  rw [Finset.card_filter]
  rfl

private theorem singleton_checked : ∀ (i : Fin 11) (j : Fin 27),
    (∀ e, (∑ r, incidence j r e) = ∑ r, incidence (singletonId i) r e) →
      j = singletonId i := by
  decide +kernel

private theorem singleton_unique (i : Fin 11) : IsUniquelyConstructable K3 (family (singletonId i)) := by
  intro σ h
  obtain ⟨j, rfl⟩ := family_bijective.2 σ
  congr 1
  apply singleton_checked i j
  intro e
  simpa only [edgeMultiset_family] using congrFun h e

private def familyWeight (W : Vertex → Vertex → ℝ) (i : Fin 27) : ℝ :=
  ∏ r, treeWeight W (family i r)

private theorem treeWeight_triangle (W : Vertex → Vertex → ℝ) (r i : Fin 3) :
    treeWeight W (triangleTree r i) = ![
      W 1 (treeParents 0 i 1) * W 2 (treeParents 0 i 2),
      W 0 (treeParents 1 i 0) * W 2 (treeParents 1 i 2),
      W 0 (treeParents 2 i 0) * W 1 (treeParents 2 i 1)
    ] r := by
  have h0 : Finset.univ.erase (0 : Vertex) = {1, 2} := by decide +kernel
  have h1 : Finset.univ.erase (1 : Vertex) = {0, 2} := by decide +kernel
  have h2 : Finset.univ.erase (2 : Vertex) = {0, 1} := by decide +kernel
  fin_cases r <;>
    simp [treeWeight, triangleTree, h0, h1, h2, Finset.prod_insert,
      show (1 : Vertex) ≠ 2 by decide, show (0 : Vertex) ≠ 2 by decide,
      show (0 : Vertex) ≠ 1 by decide]

private def forwardCycle (W : Vertex → Vertex → ℝ) : ℝ := W 0 1 * W 1 2 * W 2 0
private def reverseCycle (W : Vertex → Vertex → ℝ) : ℝ := W 0 2 * W 2 1 * W 1 0
private def cycleProduct (W : Vertex → Vertex → ℝ) : ℝ := forwardCycle W * reverseCycle W

/-- The two-family classes have equal weights, and each member of the
four-family class uses the six distinct arcs. -/
private theorem class_weights (W : Vertex → Vertex → ℝ) :
    let w := familyWeight W
    let c := cycleProduct W
    w 12 = w 11 ∧ w 14 = w 13 ∧ w 16 = w 15 ∧ w 18 = w 17 ∧ w 20 = w 19 ∧ w 22 = w 21 ∧
    w 23 = c ∧ w 24 = c ∧ w 25 = c ∧ w 26 = c ∧
    w 0 = reverseCycle W ^ 2 ∧ w 10 = forwardCycle W ^ 2 := by
  dsimp only
  let t := fun r i => treeWeight W (triangleTree r i)
  let c := cycleProduct W
  have expand (i : Fin 27) : familyWeight W i =
      t 0 (familyRows i).1 * t 1 (familyRows i).2.1 * t 2 (familyRows i).2.2 :=
    Fin.prod_univ_three _
  simp only [expand]
  change t 0 0 * t 1 1 * t 2 1 = t 0 1 * t 1 1 * t 2 0 ∧
    t 0 0 * t 1 2 * t 2 0 = t 0 2 * t 1 0 * t 2 0 ∧
    t 0 2 * t 1 1 * t 2 2 = t 0 2 * t 1 2 * t 2 1 ∧
    t 0 0 * t 1 2 * t 2 2 = t 0 2 * t 1 0 * t 2 2 ∧
    t 0 1 * t 1 1 * t 2 2 = t 0 1 * t 1 2 * t 2 1 ∧
    t 0 0 * t 1 0 * t 2 1 = t 0 1 * t 1 0 * t 2 0 ∧
    t 0 1 * t 1 2 * t 2 0 = c ∧
    t 0 2 * t 1 0 * t 2 1 = c ∧
    t 0 0 * t 1 1 * t 2 2 = c ∧
    t 0 0 * t 1 2 * t 2 1 = c ∧
    t 0 2 * t 1 1 * t 2 0 = (reverseCycle W) ^ 2 ∧
    t 0 1 * t 1 0 * t 2 2 = (forwardCycle W) ^ 2
  clear expand
  dsimp only [t, c]
  simp only [treeWeight_triangle, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
    treeParents, cycleProduct, forwardCycle, reverseCycle]
  repeat' apply And.intro
  all_goals ring

private def pairDonors : Fin 11 → List (Fin 27) :=
  ![[], [13], [15], [11], [13, 21], [15, 17], [11, 19], [21], [17], [19], []]

private def quartetCoefficient : Fin 11 → ℝ := ![-1, 1, 1, 1, 0, 0, 0, 1, 1, 1, -1]
private def zeroCoefficient : Fin 11 → ℝ := ![2, -1, -1, -1, 0, 0, 0, 1, 1, 1, -2]

/-- The unnormalized coefficients of (S.21). -/
private def adjustedWeight (w : Fin 27 → ℝ) (c η : ℝ) (i : Fin 11) : ℝ :=
  w (singletonId i) + ((pairDonors i).map w).sum +
    quartetCoefficient i * c + zeroCoefficient i * η

/-- Choose the point of the interval in (S.22)–(S.24) closest to zero. -/
private noncomputable def correction (w : Fin 27 → ℝ) (c : ℝ) : ℝ :=
  max ((c - w 0) / 2) (min 0 ((w 10 - c) / 2))

private theorem correction_bounds (w : Fin 27 → ℝ) (c : ℝ)
    (hw0 : 0 ≤ w 0) (hw10 : 0 ≤ w 10) (hc : 0 ≤ c) (hamgm : 2 * c ≤ w 0 + w 10) :
    (c - w 0) / 2 ≤ correction w c ∧ correction w c ≤ (w 10 - c) / 2 ∧
      -c / 2 ≤ correction w c ∧ correction w c ≤ c / 2 := by
  unfold correction
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _),
    le_trans (le_min (by linarith) (by linarith)) (le_max_right _ _),
    max_le (by linarith) (le_trans (min_le_left _ _) (by linarith))⟩

private theorem correction_zero (w : Fin 27 → ℝ) (hw0 : 0 ≤ w 0) (hw10 : 0 ≤ w 10) :
    correction w 0 = 0 := by
  unfold correction
  rw [min_eq_left (by linarith), max_eq_right (by linarith)]

private theorem adjustedWeight_nonneg (w : Fin 27 → ℝ) (c : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hc : 0 ≤ c) (hamgm : 2 * c ≤ w 0 + w 10) (i : Fin 11) :
    0 ≤ adjustedWeight w c (correction w c) i := by
  obtain ⟨hlo, hhi, hneg, hpos⟩ := correction_bounds w c (hw 0) (hw 10) hc hamgm
  fin_cases i <;>
    simp [adjustedWeight, singletonId, pairDonors, quartetCoefficient, zeroCoefficient] <;>
    first | linarith only [hlo, hhi] |
      linarith only [hneg, hpos, hc, hw 1, hw 2, hw 3, hw 4, hw 5, hw 6, hw 7, hw 8, hw 9,
        hw 11, hw 13, hw 15, hw 17, hw 19, hw 21]

private def rowwiseCongruent (l m : List (Fin 27)) : Prop :=
  ∀ r e, (l.map fun i => incidence i r e).sum = (m.map fun i => incidence i r e).sum

/-- The six pair replacements, the four-member replacement, and the
zero identity from (S.15), (S.17), and (S.19). -/
private theorem triangle_congruences :
    rowwiseCongruent [11, 12] [3, 6] ∧ rowwiseCongruent [13, 14] [1, 4] ∧
    rowwiseCongruent [15, 16] [2, 5] ∧ rowwiseCongruent [17, 18] [5, 8] ∧
    rowwiseCongruent [19, 20] [6, 9] ∧ rowwiseCongruent [21, 22] [4, 7] ∧
    rowwiseCongruent [0, 10, 23, 24, 25, 26] [1, 2, 3, 7, 8, 9] ∧
    rowwiseCongruent [0, 0, 7, 8, 9] [1, 2, 3, 10, 10] := by
  unfold rowwiseCongruent
  decide +kernel

private def congruentFor (x : Fin 27 → ℝ) (l m : List (Fin 27)) : Prop :=
  (l.map x).sum = (m.map x).sum

private theorem congruence_incidence {l m : List (Fin 27)} (h : rowwiseCongruent l m)
    (r : Vertex) (e : Vertex × Vertex) : congruentFor (fun i => M_mat (family i) r e) l m := by
  have he := congrArg (fun n : ℕ => (n : ℝ)) (h r e)
  simpa only [congruentFor, Nat.cast_list_sum, List.map_map, Function.comp_def,
    incidence_cast] using he

private theorem congruence_mass {l m : List (Fin 27)} (h : l.length = m.length) :
    congruentFor (fun _ => 1) l m := by
  simp [congruentFor, h]

private theorem sum11 (f : Fin 11 → ℝ) :
    (∑ i, f i) = f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 +
      (f 6 + (f 7 + (f 8 + (f 9 + f 10))))))))) := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  rfl

private theorem sum27 (f : Fin 27 → ℝ) :
    (∑ i, f i) = f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 +
      (f 6 + (f 7 + (f 8 + (f 9 + (f 10 + (f 11 +
      (f 12 + (f 13 + (f 14 + (f 15 + (f 16 + (f 17 +
      (f 18 + (f 19 + (f 20 + (f 21 + (f 22 + (f 23 +
      (f 24 + (f 25 + f 26))))))))))))))))))))))))) := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  rfl

/-- The redistribution preserves both total mass and the incidence of
every edge at each root. -/
private theorem redistribute (W : Vertex → Vertex → ℝ) (η : ℝ) (x : Fin 27 → ℝ)
    (h₁ : congruentFor x [11, 12] [3, 6]) (h₂ : congruentFor x [13, 14] [1, 4])
    (h₃ : congruentFor x [15, 16] [2, 5]) (h₄ : congruentFor x [17, 18] [5, 8])
    (h₅ : congruentFor x [19, 20] [6, 9]) (h₆ : congruentFor x [21, 22] [4, 7])
    (h₇ : congruentFor x [0, 10, 23, 24, 25, 26] [1, 2, 3, 7, 8, 9])
    (h₈ : congruentFor x [0, 0, 7, 8, 9] [1, 2, 3, 10, 10]) :
    let w := familyWeight W
    let c := cycleProduct W
    (∑ i : Fin 27, w i * x i) = ∑ i : Fin 11, adjustedWeight w c η i * x (singletonId i) := by
  let w := familyWeight W
  let c := cycleProduct W
  change (∑ i : Fin 27, w i * x i) = _
  obtain ⟨hw₁, hw₂, hw₃, hw₄, hw₅, hw₆, hw₂₃, hw₂₄, hw₂₅, hw₂₆, _, _⟩ := class_weights W
  change w 12 = w 11 at hw₁
  change w 14 = w 13 at hw₂
  change w 16 = w 15 at hw₃
  change w 18 = w 17 at hw₄
  change w 20 = w 19 at hw₅
  change w 22 = w 21 at hw₆
  change w 23 = c at hw₂₃
  change w 24 = c at hw₂₄
  change w 25 = c at hw₂₅
  change w 26 = c at hw₂₆
  simp only [sum27, sum11, hw₁, hw₂, hw₃, hw₄, hw₅, hw₆, hw₂₃, hw₂₄, hw₂₅, hw₂₆]
  simp only [congruentFor, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, add_zero] at h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
  change _ = (w 0 + 0 + (-1) * c + 2 * η) * x 0 +
    ((w 1 + (w 13 + 0) + 1 * c + (-1) * η) * x 1 +
    ((w 2 + (w 15 + 0) + 1 * c + (-1) * η) * x 2 +
    ((w 3 + (w 11 + 0) + 1 * c + (-1) * η) * x 3 +
    ((w 4 + (w 13 + (w 21 + 0)) + 0 * c + 0 * η) * x 4 +
    ((w 5 + (w 15 + (w 17 + 0)) + 0 * c + 0 * η) * x 5 +
    ((w 6 + (w 11 + (w 19 + 0)) + 0 * c + 0 * η) * x 6 +
    ((w 7 + (w 21 + 0) + 1 * c + 1 * η) * x 7 +
    ((w 8 + (w 17 + 0) + 1 * c + 1 * η) * x 8 +
    ((w 9 + (w 19 + 0) + 1 * c + 1 * η) * x 9 +
    (w 10 + 0 + (-1) * c + (-2) * η) * x 10)))))))))
  simp only [add_zero, zero_mul, one_mul, neg_one_mul]
  linear_combination w 11 * h₁ + w 13 * h₂ + w 15 * h₃ + w 17 * h₄ + w 19 * h₅ +
    w 21 * h₆ + c * h₇ - η * h₈

private theorem triangleTreeSum (W : Vertex → Vertex → ℝ) (r : Vertex) :
    treeSum K3 W r = ∑ i : Fin 3, treeWeight W (triangleTree r i) := by
  symm
  exact Fintype.sum_bijective (triangleTree r) (triangleTree_bijective r) _ _ (fun _ => rfl)

private theorem sum_over_rows (f₀ f₁ f₂ : Fin 3 → ℝ) :
    (∑ i : Fin 27, f₀ (familyRows i).1 * f₁ (familyRows i).2.1 * f₂ (familyRows i).2.2) =
      (∑ i, f₀ i) * (∑ i, f₁ i) * (∑ i, f₂ i) := by
  rw [Fintype.sum_bijective familyRows familyRows_bijective _
    (fun x => f₀ x.1 * f₁ x.2.1 * f₂ x.2.2) (fun _ => rfl)]
  simp only [Fintype.sum_prod_type, ← Finset.mul_sum, ← Finset.sum_mul]

private noncomputable def normalizer (W : Vertex → Vertex → ℝ) : ℝ :=
  ∏ r, treeSum K3 W r

private theorem familyWeight_sum (W : Vertex → Vertex → ℝ) :
    (∑ i : Fin 27, familyWeight W i) = normalizer W := by
  simp only [familyWeight, normalizer, Fin.prod_univ_three, triangleTreeSum]
  exact sum_over_rows (fun i => treeWeight W (triangleTree 0 i))
    (fun i => treeWeight W (triangleTree 1 i)) (fun i => treeWeight W (triangleTree 2 i))

private theorem reindexed_marginal (W : Vertex → Vertex → ℝ) (r : Vertex) (e : Vertex × Vertex) :
    P_mat K3 W r e =
      (∑ j : Fin 3, treeWeight W (triangleTree r j) *
        (if (triangleTree r j).usesEdge e then 1 else 0)) / treeSum K3 W r := by
  unfold P_mat
  congr 1
  rw [← Fintype.sum_bijective (triangleTree r) (triangleTree_bijective r) _
    (fun T => if T.usesEdge e then treeWeight W T else 0) (fun _ => rfl)]
  apply Finset.sum_congr rfl
  intro j _
  cases (triangleTree r j).usesEdge e <;> simp

private theorem familyWeight_marginal (W : Vertex → Vertex → ℝ)
    (hW : ∀ r, 0 < treeSum K3 W r) (r : Vertex) (e : Vertex × Vertex) :
    (∑ i : Fin 27, familyWeight W i * M_mat (family i) r e) =
      normalizer W * P_mat K3 W r e := by
  let t := fun r j => treeWeight W (triangleTree r j)
  let s := fun r j => if (triangleTree r j).usesEdge e then (1 : ℝ) else 0
  have h (r : Vertex) : treeSum K3 W r = ∑ j, t r j := triangleTreeSum W r
  have hne (r : Vertex) : (∑ j, t r j) ≠ 0 := by rw [← h r]; exact (hW r).ne'
  rw [reindexed_marginal]
  simp only [normalizer, Fin.prod_univ_three, familyWeight, h]
  fin_cases r
  · change (∑ i : Fin 27, t 0 (familyRows i).1 * t 1 (familyRows i).2.1 * t 2 (familyRows i).2.2 * s 0 (familyRows i).1) =
      ((∑ j, t 0 j) * (∑ j, t 1 j) * (∑ j, t 2 j)) *
        ((∑ j, t 0 j * s 0 j) / ∑ j, t 0 j)
    calc
      _ = ∑ i : Fin 27, (t 0 (familyRows i).1 * s 0 (familyRows i).1) * t 1 (familyRows i).2.1 * t 2 (familyRows i).2.2 := by
        exact Finset.sum_congr rfl fun _ _ => by ring
      _ = _ := by
        rw [sum_over_rows (fun j => t 0 j * s 0 j) (t 1) (t 2)]
        field_simp [hne 0]
  · change (∑ i : Fin 27, t 0 (familyRows i).1 * t 1 (familyRows i).2.1 * t 2 (familyRows i).2.2 * s 1 (familyRows i).2.1) =
      ((∑ j, t 0 j) * (∑ j, t 1 j) * (∑ j, t 2 j)) *
        ((∑ j, t 1 j * s 1 j) / ∑ j, t 1 j)
    calc
      _ = ∑ i : Fin 27, t 0 (familyRows i).1 * (t 1 (familyRows i).2.1 * s 1 (familyRows i).2.1) * t 2 (familyRows i).2.2 := by
        exact Finset.sum_congr rfl fun _ _ => by ring
      _ = _ := by
        rw [sum_over_rows (t 0) (fun j => t 1 j * s 1 j) (t 2)]
        field_simp [hne 1]
  · change (∑ i : Fin 27, t 0 (familyRows i).1 * t 1 (familyRows i).2.1 * t 2 (familyRows i).2.2 * s 2 (familyRows i).2.2) =
      ((∑ j, t 0 j) * (∑ j, t 1 j) * (∑ j, t 2 j)) *
        ((∑ j, t 2 j * s 2 j) / ∑ j, t 2 j)
    calc
      _ = ∑ i : Fin 27, t 0 (familyRows i).1 * t 1 (familyRows i).2.1 * (t 2 (familyRows i).2.2 * s 2 (familyRows i).2.2) := by
        exact Finset.sum_congr rfl fun _ _ => by ring
      _ = _ := by
        rw [sum_over_rows (t 0) (t 1) (fun j => t 2 j * s 2 j)]
        field_simp [hne 2]

private theorem treeWeight_nonneg {G : Vertex → Vertex → Prop} (W : Vertex → Vertex → ℝ)
    (hW : ∀ u v, G u v → 0 ≤ W u v) {r : Vertex} (T : RootedTree G r) :
    0 ≤ treeWeight W T := by
  exact Finset.prod_nonneg fun v hv => hW v _ (T.valid_edge v (Finset.mem_erase.mp hv).1)

private theorem treeWeight_zero {G : Vertex → Vertex → Prop} {W : Vertex → Vertex → ℝ}
    {r v : Vertex} (T : RootedTree G r) (hv : v ≠ r) (hz : W v (T.parent v) = 0) :
    treeWeight W T = 0 :=
  Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hv, Finset.mem_univ _⟩) hz

private theorem weight_nonneg (W : Vertex → Vertex → ℝ)
    (hW : ∀ u v, u ≠ v → 0 ≤ W u v) (i : Fin 27) : 0 ≤ familyWeight W i :=
  Finset.prod_nonneg fun r _ => treeWeight_nonneg W hW (family i r)

private theorem cycle_nonneg (W : Vertex → Vertex → ℝ) (hW : ∀ u v, u ≠ v → 0 ≤ W u v) :
    0 ≤ cycleProduct W := by
  have h₁ := hW 0 1 (by decide)
  have h₂ := hW 1 2 (by decide)
  have h₃ := hW 2 0 (by decide)
  have h₄ := hW 0 2 (by decide)
  have h₅ := hW 2 1 (by decide)
  have h₆ := hW 1 0 (by decide)
  unfold cycleProduct forwardCycle reverseCycle
  positivity

private theorem cycle_zero {W : Vertex → Vertex → ℝ} {u v : Vertex}
    (hne : u ≠ v) (hz : W u v = 0) : cycleProduct W = 0 := by
  revert hne hz
  fin_cases u <;> fin_cases v <;> intro hne hz <;>
    first | exact (hne rfl).elim |
      (simp only [cycleProduct, forwardCycle, reverseCycle, mul_eq_zero]
       first | exact Or.inl (Or.inl (Or.inl hz)) | exact Or.inl (Or.inl (Or.inr hz)) |
         exact Or.inl (Or.inr hz) | exact Or.inr (Or.inl (Or.inl hz)) |
         exact Or.inr (Or.inl (Or.inr hz)) | exact Or.inr (Or.inr hz))

private theorem triangle_amgm (W : Vertex → Vertex → ℝ) (hc : 0 ≤ cycleProduct W) :
    Real.sqrt (familyWeight W 0 * familyWeight W 10) = cycleProduct W ∧
      2 * cycleProduct W ≤ familyWeight W 0 + familyWeight W 10 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, h₀, h₁₀⟩ := class_weights W
  rw [h₀, h₁₀]
  constructor
  · rw [mul_comm, ← mul_pow]
    exact Real.sqrt_sq hc
  · rw [cycleProduct]
    nlinarith only [sq_nonneg (forwardCycle W - reverseCycle W)]

private theorem pair_donor_edges : ∀ (i : Fin 11) (r : Vertex) (e : Vertex × Vertex),
    (family (singletonId i) r).usesEdge e = true →
      ∀ j : Fin 27, j ∈ pairDonors i → ∃ s : Vertex, (family j s).usesEdge e = true := by
  decide +kernel

/-- A zero-rate arc used by a surviving family kills its own monomial and
all its pair contributions. It also gives c = η = 0. -/
private theorem adjustedWeight_zero (W : Vertex → Vertex → ℝ)
    (hW : ∀ u v, u ≠ v → 0 ≤ W u v) (i : Fin 11) (r v : Vertex) (hv : v ≠ r)
    (hz : W v ((family (singletonId i) r).parent v) = 0) :
    adjustedWeight (familyWeight W) (cycleProduct W)
      (correction (familyWeight W) (cycleProduct W)) i = 0 := by
  let w := familyWeight W
  let u := (family (singletonId i) r).parent v
  have hc := cycle_zero ((family (singletonId i) r).valid_edge v hv) hz
  have hself : w (singletonId i) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ r) (treeWeight_zero _ hv hz)
  have hu : (family (singletonId i) r).usesEdge (v, u) = true := by
    simp [RootedTree.usesEdge, hv, u]
  have hpair : ((pairDonors i).map w).sum = 0 := by
    apply List.sum_eq_zero
    intro z hz'
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hz'
    obtain ⟨s, hs⟩ := pair_donor_edges i r (v, u) hu j hj
    have hs' : v ≠ s ∧ (family j s).parent v = u := of_decide_eq_true hs
    apply Finset.prod_eq_zero (Finset.mem_univ s)
    apply treeWeight_zero _ hs'.1
    rwa [hs'.2]
  simp only [adjustedWeight, ← show w = familyWeight W from rfl, hc,
    correction_zero w (weight_nonneg W hW 0) (weight_nonneg W hW 10),
    hself, hpair, mul_zero, add_zero]

private theorem sum_embedding {α β : Type} [Fintype α] [Fintype β]
    (emb : α ↪ β) (f : β → ℝ) (hz : ∀ b, b ∉ Set.range emb → f b = 0) :
    (∑ a, f (emb a)) = ∑ b, f b := by
  rw [← Finset.sum_map]
  apply Finset.sum_subset (Finset.subset_univ _)
  intro b _ hb
  apply hz
  rintro ⟨a, rfl⟩
  exact hb (Finset.mem_map.mpr ⟨a, Finset.mem_univ _, rfl⟩)

private def singletonFamily : Fin 11 ↪ TreeFamily K3 where
  toFun i := family (singletonId i)
  inj' := fun _ _ h => Fin.ext (congrArg (fun k : Fin 27 => k.val) (family_bijective.1 h))

private theorem triangle_mixture (W : Vertex → Vertex → ℝ)
    (hW : ∀ u v, u ≠ v → 0 ≤ W u v) (hT : ∀ r, 0 < treeSum K3 W r) :
    ∃ θ : TreeFamily K3 → ℝ, UniqueWeights K3 θ ∧
      (∀ r e, P_mat K3 W r e = ∑ σ, θ σ * M_mat σ r e) ∧
      (∀ σ r v, v ≠ r → W v ((σ r).parent v) = 0 → θ σ = 0) := by
  let w := familyWeight W
  let c := cycleProduct W
  let η := correction w c
  let z := normalizer W
  let a := adjustedWeight w c η
  let θ := Function.extend singletonFamily a (fun _ => 0)
  have hc := cycle_nonneg W hW
  have hz : 0 < z := Finset.prod_pos fun r _ => hT r
  have hin (i : Fin 11) : θ (singletonFamily i) = a i :=
    singletonFamily.injective.extend_apply _ _ i
  have hout (σ : TreeFamily K3) (hσ : σ ∉ Set.range singletonFamily) : θ σ = 0 :=
    Function.extend_apply' _ _ _ hσ
  refine ⟨fun σ => θ σ / z, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro σ
    change 0 ≤ θ σ / z
    by_cases hσ : σ ∈ Set.range singletonFamily
    · obtain ⟨i, rfl⟩ := hσ
      rw [hin]
      exact div_nonneg
        (adjustedWeight_nonneg w c (weight_nonneg W hW) hc (triangle_amgm W hc).2 i)
        hz.le
    · rw [hout σ hσ, zero_div]
  · intro σ hσ
    apply (div_eq_zero_iff).2
    left
    apply hout
    rintro ⟨i, rfl⟩
    exact hσ (singleton_unique i)
  · have h := redistribute W η (fun _ => 1)
        (congruence_mass rfl) (congruence_mass rfl) (congruence_mass rfl) (congruence_mass rfl)
        (congruence_mass rfl) (congruence_mass rfl) (congruence_mass rfl) (congruence_mass rfl)
    dsimp only at h
    simp only [mul_one, familyWeight_sum] at h
    rw [← Finset.sum_div,
      ← sum_embedding singletonFamily θ hout]
    simp only [hin]
    change (∑ i, a i) / z = 1
    rw [← h, div_self hz.ne']
  · intro r e
    obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩ := triangle_congruences
    have h := redistribute W η (fun i => M_mat (family i) r e)
        (congruence_incidence h₁ r e) (congruence_incidence h₂ r e)
        (congruence_incidence h₃ r e) (congruence_incidence h₄ r e)
        (congruence_incidence h₅ r e) (congruence_incidence h₆ r e)
        (congruence_incidence h₇ r e) (congruence_incidence h₈ r e)
    dsimp only at h
    rw [familyWeight_marginal W hT] at h
    simp only [div_mul_eq_mul_div, ← Finset.sum_div]
    rw [← sum_embedding singletonFamily (fun σ => θ σ * M_mat σ r e)
      (fun σ hσ => by rw [hout σ hσ, zero_mul])]
    simp only [hin]
    change P_mat K3 W r e = (∑ i, a i * M_mat (family (singletonId i)) r e) / z
    rw [← h]
    exact (mul_div_cancel_left₀ _ hz.ne').symm
  · intro σ r v hv hzero
    change θ σ / z = 0
    by_cases hσ : σ ∈ Set.range singletonFamily
    · obtain ⟨i, rfl⟩ := hσ
      have ha : a i = 0 := adjustedWeight_zero W hW i r v hv hzero
      rw [hin, ha, zero_div]
    · rw [hout σ hσ, zero_div]

/-- The triangle theorem also permits zero arc rates whenever the three
tree sums remain positive. -/
theorem conjectureA_K3_nonneg (W : Fin 3 → Fin 3 → ℝ)
    (hW : ∀ u v, u ≠ v → 0 ≤ W u v) (hT : ∀ r, 0 < treeSum K3 W r) :
    ConjectureA K3 W := by
  obtain ⟨θ, hθ, hP, _⟩ := triangle_mixture W hW hT
  exact ⟨θ, hθ, hP⟩

private theorem treeSum_K3_pos (W : Vertex → Vertex → ℝ)
    (hW : ∀ u v, u ≠ v → 0 < W u v) (r : Vertex) : 0 < treeSum K3 W r := by
  unfold treeSum
  exact Finset.sum_pos (fun T _ =>
    Finset.prod_pos fun v hv => hW v _ (T.valid_edge v (Finset.mem_erase.mp hv).1))
    ⟨triangleTree r 0, Finset.mem_univ _⟩

theorem conjectureA_K3 (W : Fin 3 → Fin 3 → ℝ)
    (hW : ∀ u v, u ≠ v → 0 < W u v) : ConjectureA K3 W :=
  conjectureA_K3_nonneg W (fun u v huv => (hW u v huv).le) (treeSum_K3_pos W hW)

theorem conjectureB_K3 (W : Fin 3 → Fin 3 → ℝ)
    (hW : ∀ u v, u ≠ v → 0 < W u v) : ConjectureB K3 W :=
  (conjectureA_iff_conjectureB (treeSum_K3_pos W hW)).mp (conjectureA_K3 W hW)

theorem conjectureC_K3 (W : Fin 3 → Fin 3 → ℝ)
    (hW : ∀ u v, u ≠ v → 0 < W u v) (d : Fin 3 × Fin 3 → ℝ) : ConjectureC K3 W d := by
  obtain ⟨θ, hθ, h⟩ := conjectureB_K3 W hW
  exact ⟨θ, hθ, h d⟩

section Subgraph

variable {G : Fin 3 → Fin 3 → Prop}
variable (hloop : ∀ u, ¬ G u u)

private def liftTree (r : Vertex) : RootedTree G r ↪ RootedTree K3 r where
  toFun T := ⟨T.parent, T.root_fixed, fun v hv h => by
    have he := T.valid_edge v hv
    rw [← h] at he
    exact hloop v he, T.reaches_root⟩
  inj' := fun _ _ h => RootedTree.ext (congrArg (fun T : RootedTree K3 r => T.parent) h)

private theorem liftTree_range (r : Vertex) (T : RootedTree K3 r) :
    T ∈ Set.range (liftTree hloop r) ↔ ∀ v, v ≠ r → G v (T.parent v) := by
  constructor
  · rintro ⟨U, rfl⟩
    exact U.valid_edge
  · intro h
    exact ⟨⟨T.parent, T.root_fixed, h, T.reaches_root⟩, RootedTree.ext rfl⟩

private def liftFamily : TreeFamily G ↪ TreeFamily K3 where
  toFun σ r := liftTree hloop r (σ r)
  inj' := fun _ _ h => funext fun r => (liftTree hloop r).injective (congrFun h r)

private theorem liftFamily_range (σ : TreeFamily K3) :
    σ ∈ Set.range (liftFamily hloop) ↔ ∀ r v, v ≠ r → G v ((σ r).parent v) := by
  constructor
  · rintro ⟨τ, rfl⟩ r
    exact (τ r).valid_edge
  · intro h
    exact ⟨fun r => ⟨(σ r).parent, (σ r).root_fixed, h r, (σ r).reaches_root⟩,
      funext fun _ => RootedTree.ext rfl⟩

private theorem unique_of_lift (σ : TreeFamily G)
    (h : IsUniquelyConstructable K3 (liftFamily hloop σ)) : IsUniquelyConstructable G σ :=
  fun τ he => (liftFamily hloop).injective (h (liftFamily hloop τ) he)

variable [DecidableRel G]

private def maskedRates (W : Vertex → Vertex → ℝ) (u v : Vertex) : ℝ :=
  if G u v then W u v else 0

private theorem weight_lift (W : Vertex → Vertex → ℝ) (r : Vertex) (T : RootedTree G r) :
    treeWeight (maskedRates (G := G) W) (liftTree hloop r T) = treeWeight W T := by
  unfold treeWeight
  apply Finset.prod_congr rfl
  intro v hv
  exact ite_eq_left (T.valid_edge v (Finset.mem_erase.mp hv).1)

private theorem weight_outside_range (W : Vertex → Vertex → ℝ) (r : Vertex) (T : RootedTree K3 r)
    (h : T ∉ Set.range (liftTree hloop r)) : treeWeight (maskedRates (G := G) W) T = 0 := by
  rw [liftTree_range] at h
  push Not at h
  obtain ⟨v, hv, hmissing⟩ := h
  exact treeWeight_zero T hv (ite_eq_right hmissing)

include hloop

private theorem treeSum_lift (W : Vertex → Vertex → ℝ) (r : Vertex) :
    treeSum G W r = treeSum K3 (maskedRates (G := G) W) r := by
  unfold treeSum
  rw [← sum_embedding (liftTree hloop r) (treeWeight (maskedRates (G := G) W))
    (weight_outside_range hloop W r)]
  simp only [weight_lift]

private theorem marginal_lift (W : Vertex → Vertex → ℝ) (r : Vertex) (e : Vertex × Vertex) :
    P_mat G W r e = P_mat K3 (maskedRates (G := G) W) r e := by
  unfold P_mat
  rw [treeSum_lift hloop]
  congr 1
  rw [← sum_embedding (liftTree hloop r)
    (fun T => if T.usesEdge e then treeWeight (maskedRates (G := G) W) T else 0)
    (fun T hT => by simp [weight_outside_range hloop W r T hT])]
  apply Finset.sum_congr rfl
  intro T _
  change (if T.usesEdge e then treeWeight W T else 0) =
    (if T.usesEdge e then treeWeight (maskedRates (G := G) W) (liftTree hloop r T) else 0)
  rw [weight_lift]

variable {W : Fin 3 → Fin 3 → ℝ}

/-- The triangle mixture restricts to any loopless subgraph with positive
tree sums. Rates on missing arcs are ignored. -/
theorem conjectureA_three_state
    (hW : ∀ u v, G u v → 0 < W u v) (hT : ∀ r, 0 < treeSum G W r) : ConjectureA G W := by
  let W' := maskedRates (G := G) W
  have hW' : ∀ u v, u ≠ v → 0 ≤ W' u v := by
    intro u v _
    by_cases h : G u v
    · simpa [W', maskedRates, h] using (hW u v h).le
    · simp [W', maskedRates, h]
  have hT' (r : Vertex) : 0 < treeSum K3 W' r := by rw [← treeSum_lift hloop]; exact hT r
  obtain ⟨θ, hθ, hP, hs⟩ := triangle_mixture W' hW' hT'
  have hzero (σ : TreeFamily K3) (hσ : σ ∉ Set.range (liftFamily hloop)) : θ σ = 0 := by
    rw [liftFamily_range] at hσ
    push Not at hσ
    obtain ⟨r, v, hv, he⟩ := hσ
    exact hs σ r v hv (ite_eq_right he)
  refine ⟨fun σ => θ (liftFamily hloop σ), ⟨fun σ => hθ.1 _, ?_, ?_⟩, ?_⟩
  · intro σ hσ
    exact hθ.2.1 _ (fun hu => hσ (unique_of_lift hloop σ hu))
  · rw [sum_embedding (liftFamily hloop) θ hzero, hθ.2.2]
  · intro r e
    rw [marginal_lift hloop, hP]
    exact (sum_embedding (liftFamily hloop) (fun σ => θ σ * M_mat σ r e)
      (fun σ hσ => by rw [hzero σ hσ, zero_mul])).symm

theorem conjectureB_three_state
    (hW : ∀ u v, G u v → 0 < W u v) (hT : ∀ r, 0 < treeSum G W r) : ConjectureB G W :=
  (conjectureA_iff_conjectureB hT).mp (conjectureA_three_state hloop hW hT)

theorem conjectureC_three_state
    (hW : ∀ u v, G u v → 0 < W u v) (hT : ∀ r, 0 < treeSum G W r) :
    ∀ d, ConjectureC G W d := by
  obtain ⟨θ, hθ, h⟩ := conjectureB_three_state hloop hW hT
  exact fun d => ⟨θ, hθ, h d⟩

omit hloop [DecidableRel G] in
/-- In a three-vertex graph a reachable vertex can be reached in at most
two edges. This follows by induction on a walk. -/
private theorem short_path {u v : Vertex} (h : Relation.ReflTransGen G u v) :
    u = v ∨ G u v ∨ ∃ k, G u k ∧ G k v := by
  have triple (a b c d : Vertex) : a ≠ b → a ≠ c → a ≠ d →
      b ≠ c → b ≠ d → c ≠ d → False := by
    revert a b c d
    decide +kernel
  induction h with
  | refl => exact Or.inl rfl
  | @tail v w _ hvw ih =>
    rcases ih with huv | huv | ⟨k, huk, hkv⟩
    · exact Or.inr (Or.inl (huv.symm ▸ hvw))
    · exact Or.inr (Or.inr ⟨v, huv, hvw⟩)
    · by_cases huw : u = w
      · exact Or.inl huw
      by_cases huk' : u = k
      · exact Or.inr (Or.inr ⟨v, huk'.symm ▸ hkv, hvw⟩)
      by_cases huv : u = v
      · exact Or.inr (Or.inl (huv.symm ▸ hvw))
      by_cases hkw : k = w
      · exact Or.inr (Or.inl (hkw ▸ huk))
      by_cases hkv' : k = v
      · exact Or.inr (Or.inr ⟨v, hkv' ▸ huk, hvw⟩)
      by_cases hvw' : v = w
      · exact Or.inr (Or.inr ⟨k, huk, hvw' ▸ hkv⟩)
      exact (triple u k v w huk' huv huw hkv' hkw hvw').elim

omit hloop in
/-- Positive rates on a strongly connected three-state graph give a
positive rooted tree sum at every vertex. -/
theorem treeSum_three_state_pos (hc : ∀ u v, Relation.ReflTransGen G u v)
    (hW : ∀ u v, G u v → 0 < W u v) (r : Fin 3) : 0 < treeSum G W r := by
  classical
  have hstep (v : Vertex) (hv : v ≠ r) (hvr : ¬ G v r) : ∃ k, G v k ∧ G k r :=
    ((short_path (hc v r)).resolve_left hv).resolve_left hvr
  let p : Vertex → Vertex := fun v =>
    if hv : v = r then r else if hvr : G v r then r else (hstep v hv hvr).choose
  have hp₀ : p r = r := dite_eq_left rfl
  have hp₁ (v : Vertex) (hvr : G v r) : p v = r := by
    by_cases hv : v = r
    · rw [hv, hp₀]
    · simp [p, hv, hvr]
  have hp₂ (v : Vertex) (hv : v ≠ r) (hvr : ¬ G v r) :
      G v (p v) ∧ G (p v) r := by
    simpa only [p, dite_eq_right hv, dite_eq_right hvr] using (hstep v hv hvr).choose_spec
  have hp (v : Vertex) : p (p v) = r := by
    by_cases hv : v = r
    · simp [hv, hp₀]
    by_cases hvr : G v r
    · rw [hp₁ v hvr, hp₀]
    · exact hp₁ _ (hp₂ v hv hvr).2
  let T : RootedTree G r :=
    ⟨p, hp₀, fun v hv => by
      by_cases hvr : G v r
      · simpa only [hp₁ v hvr] using hvr
      · exact (hp₂ v hv hvr).1,
      fun v => by
        change p (p (p v)) = r
        rw [hp v, hp₀]⟩
  unfold treeSum
  exact Finset.sum_pos (fun U _ =>
    Finset.prod_pos fun v hv => hW v _ (U.valid_edge v (Finset.mem_erase.mp hv).1))
    ⟨T, Finset.mem_univ _⟩

theorem conjectures_three_state_of_strongly_connected
    (hc : ∀ u v, Relation.ReflTransGen G u v) (hW : ∀ u v, G u v → 0 < W u v) :
    ConjectureA G W ∧ ConjectureB G W ∧ ∀ d, ConjectureC G W d := by
  have hT := treeSum_three_state_pos hc hW
  exact ⟨conjectureA_three_state hloop hW hT, conjectureB_three_state hloop hW hT,
    conjectureC_three_state hloop hW hT⟩

end Subgraph

end FancherHorowitz
