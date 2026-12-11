import Conjectures.FancherHorowitz.RefutationCompleteGraphs
import Mathlib.Tactic.FieldSimp

open scoped BigOperators

namespace FancherHorowitz

noncomputable section

variable {N : ℕ} {G : Fin N → Fin N → Prop}

/-- A single positive rate vector makes the selected tree strictly heaviest
at every root. -/
def IsDominant (G : Fin N → Fin N → Prop) (α : TreeFamily G) : Prop :=
  ∃ W : Fin N → Fin N → ℝ, (∀ u v, G u v → 0 < W u v) ∧
    ∀ r (T : RootedTree G r), T ≠ α r → treeWeight W T < treeWeight W (α r)

private theorem familyWeight_edgeMultiset (W : Fin N → Fin N → ℝ) (α : TreeFamily G) :
    (∏ r, treeWeight W (α r)) = ∏ e : Fin N × Fin N, W e.1 e.2 ^ edgeMultiset α e := by
  classical
  let f (r : Fin N) (e : Fin N × Fin N) : ℝ := if (α r).usesEdge e then W e.1 e.2 else 1
  have htree (r : Fin N) : treeWeight W (α r) = ∏ e, f r e := by
    rw [Fintype.prod_prod_type, treeWeight]
    have he : Finset.univ.erase r = Finset.univ.filter (fun v => v ≠ r) := by ext; simp
    rw [he, Finset.prod_filter]
    apply Finset.prod_congr rfl
    intro v _
    by_cases hv : v = r
    · simp [f, RootedTree.usesEdge, hv]
    · simp [f, RootedTree.usesEdge, hv]
  simp_rw [htree]
  rw [Finset.prod_comm]
  apply Finset.prod_congr rfl
  intro e _
  simp only [f, edgeMultiset, ← Finset.prod_filter, Finset.prod_const]

private theorem treeWeight_pos {r : Fin N} {W : Fin N → Fin N → ℝ}
    (hW : ∀ u v, G u v → 0 < W u v) (T : RootedTree G r) : 0 < treeWeight W T :=
  Finset.prod_pos fun _ hv => hW _ _ (T.valid_edge _ (Finset.mem_erase.mp hv).1)

theorem IsDominant.isUniquelyConstructable {α : TreeFamily G} (hα : IsDominant G α) :
    IsUniquelyConstructable G α := by
  classical
  obtain ⟨W, hW, hmax⟩ := hα
  intro β hmult
  by_contra hne
  have hex : ∃ r, β r ≠ α r := by simpa only [funext_iff, not_forall] using hne
  have hlt : (∏ r, treeWeight W (β r)) < ∏ r, treeWeight W (α r) := by
    refine Finset.prod_lt_prod₀ (fun r _ => treeWeight_pos hW _) (fun r _ => ?_) ?_
    · by_cases h : β r = α r
      · simp [h]
      · exact (hmax r _ h).le
    · obtain ⟨r, hr⟩ := hex
      exact ⟨r, Finset.mem_univ _, hmax r _ hr⟩
  rw [familyWeight_edgeMultiset, familyWeight_edgeMultiset, hmult] at hlt
  exact (lt_irrefl _) hlt

theorem isDominant_implies_unique {α : TreeFamily G} (hα : IsDominant G α) :
    IsUniquelyConstructable G α :=
  hα.isUniquelyConstructable

/-- The tree-edge marginals are a convex mixture of strictly dominant families. -/
def ConjectureADom (G : Fin N → Fin N → Prop) [DecidableRel G]
    (W : Fin N → Fin N → ℝ) : Prop :=
  ∃ θ : TreeFamily G → ℝ, (∀ α, 0 ≤ θ α) ∧
    (∀ α, ¬ IsDominant G α → θ α = 0) ∧ (∑ α, θ α = 1) ∧
    ∀ r e, P_mat G W r e = ∑ α, θ α * M_mat α r e

theorem ConjectureADom.toConjectureA [DecidableRel G] {W : Fin N → Fin N → ℝ}
    (h : ConjectureADom G W) : ConjectureA G W := by
  obtain ⟨θ, hn, hs, ht, hm⟩ := h
  exact ⟨θ, ⟨hn, fun α hα => hs α fun hd => hα hd.isUniquelyConstructable, ht⟩, hm⟩

theorem conjectureADom_to_conjectureA [DecidableRel G] {W : Fin N → Fin N → ℝ}
    (h : ConjectureADom G W) : ConjectureA G W :=
  h.toConjectureA

private theorem conjectureADom_of_mixture [DecidableRel G] {W : Fin N → Fin N → ℝ}
    {I : Type} [Fintype I] (F : I → TreeFamily G) (w : I → ℝ)
    (hn : ∀ i, 0 ≤ w i) (ht : ∑ i, w i = 1)
    (hs : ∀ i, w i ≠ 0 → IsDominant G (F i))
    (hm : ∀ r e, P_mat G W r e = ∑ i, w i * M_mat (F i) r e) :
    ConjectureADom G W := by
  classical
  let θ (α : TreeFamily G) : ℝ := ∑ i, if F i = α then w i else 0
  have hmap (q : TreeFamily G → ℝ) : (∑ α, θ α * q α) = ∑ i, w i * q (F i) := by
    simp only [θ, Finset.sum_mul, ite_mul, zero_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    simp
  refine ⟨θ, fun α => Finset.sum_nonneg (fun i _ => by split <;> simp [hn]),
    fun α hα => ?_, ?_, fun r e => (hm r e).trans (hmap (fun α => M_mat α r e)).symm⟩
  · apply Finset.sum_eq_zero
    intro i _
    split
    · rename_i he
      by_contra hw
      exact hα (he ▸ hs i hw)
    · rfl
  · simpa only [mul_one, ht] using hmap (fun _ => 1)

private def edgeFamily : TreeFamily (completeDigraph 2) := fun r =>
  ⟨fun _ => r, rfl, fun _ hv => hv, by simp [Function.iterate_succ_apply]⟩

private theorem edgeTree_eq (r : Fin 2) (T : RootedTree (completeDigraph 2) r) :
    T = edgeFamily r := by
  apply RootedTree.ext
  funext v
  change T.parent v = r
  by_cases hv : v = r
  · simpa [hv] using T.root_fixed
  · have he : v ≠ T.parent v := T.valid_edge v hv
    revert he hv
    generalize T.parent v = u
    fin_cases r <;> fin_cases v <;> fin_cases u <;> decide

private theorem conjectureADom_of_uniqueTrees [DecidableRel G] (α : TreeFamily G)
    (hα : ∀ r (T : RootedTree G r), T = α r) (W : Fin N → Fin N → ℝ)
    (hW : ∀ u v, G u v → 0 < W u v) : ConjectureADom G W := by
  let (r : Fin N) : Unique (RootedTree G r) := ⟨⟨α r⟩, hα r⟩
  refine conjectureADom_of_mixture (I := Unit) (fun _ => α) (fun _ => 1)
    (by simp) (by simp) (fun _ _ => ⟨W, hW, fun r T h => (h (hα r T)).elim⟩) ?_
  intro r e
  have hp : treeWeight W (α r) ≠ 0 := (treeWeight_pos hW _).ne'
  have hd : (default : RootedTree G r) = α r := hα r _
  cases he : (α r).usesEdge e <;> simp [P_mat, treeSum, M_mat, hd, he, hp]

theorem conjectureADom_twoState (W : Fin 2 → Fin 2 → ℝ)
    (hW : ∀ u v, completeDigraph 2 u v → 0 < W u v) :
    ConjectureADom (completeDigraph 2) W :=
  conjectureADom_of_uniqueTrees edgeFamily edgeTree_eq W hW

private def cycleNext {n : ℕ} (i : Fin n) : Fin n :=
  ⟨(i.val + 1) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

private theorem cycleNext_not_back {n : ℕ} (hn : 3 ≤ n) (i : Fin n) :
    cycleNext (cycleNext i) ≠ i := by
  intro h
  have he := congrArg Fin.val h
  change (((i.val + 1) % n + 1) % n) = i.val at he
  rw [Nat.mod_add_mod] at he
  have hi := i.isLt
  by_cases hs : i.val + 1 + 1 < n
  · rw [Nat.mod_eq_of_lt hs] at he
    omega
  · have he' : i.val + 1 + 1 = i.val + 1 + 1 - n + n := by omega
    rw [he', Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at he
    omega

-- A large common multiplier in both directions makes omitting a gap outside
-- S too expensive for either orientation to compensate.
private def gapScale {n : ℕ} (S : Finset (Fin n)) (i : Fin n) : ℝ :=
  if i ∈ S then 1 else (2 : ℝ) ^ (n + 1)

private theorem gapScale_pos {n : ℕ} (S : Finset (Fin n)) (i : Fin n) :
    0 < gapScale S i := by unfold gapScale; split <;> positivity

private def exposingCycleRates {n : ℕ} (S : Finset (Fin n)) (q : ℝ)
    (u v : Fin n) : ℝ :=
  if cycleNext u = v then q * gapScale S u else gapScale S v

private theorem exposingCycleRates_pos {n : ℕ} (S : Finset (Fin n)) {q : ℝ}
    (hq : 0 < q) (u v : Fin n) : 0 < exposingCycleRates S q u v := by
  unfold exposingCycleRates
  split
  · exact mul_pos hq (gapScale_pos S _)
  · exact gapScale_pos S _

private theorem cycleRates_ratio {n : ℕ} (hn : 3 ≤ n) (S : Finset (Fin n)) (q : ℝ)
    (i : Fin n) :
    exposingCycleRates S q i (cycleNext i) / exposingCycleRates S q (cycleNext i) i = q := by
  simp only [exposingCycleRates, ite_eq_right (cycleNext_not_back hn i), ite_true]
  exact mul_div_cancel_right₀ _ (gapScale_pos S i).ne'

private theorem exposingCycle_affinity {n : ℕ} (hn : 3 ≤ n) (S : Finset (Fin n)) (q : ℝ) :
    cycleAffinity (exposingCycleRates S q) = q ^ n := by
  change (∏ i, exposingCycleRates S q i (cycleNext i)) /
    (∏ i, exposingCycleRates S q (cycleNext i) i) = _
  rw [← Finset.prod_div_distrib]
  simp [cycleRates_ratio hn]

private theorem exposingCycle_gapWeight {n : ℕ} (hn : 3 ≤ n) (S : Finset (Fin n))
    (q : ℝ) (k : Fin n) :
    cycleGapWeight (exposingCycleRates S q) k = (gapScale S k * q ^ (k.val + 1))⁻¹ := by
  change (exposingCycleRates S q (cycleNext k) k *
    ∏ i : Fin n, if i.val < k.val + 1 then
      exposingCycleRates S q i (cycleNext i) / exposingCycleRates S q (cycleNext i) i
      else 1)⁻¹ = _
  have hb : exposingCycleRates S q (cycleNext k) k = gapScale S k :=
    ite_eq_right (cycleNext_not_back hn k)
  simp_rw [hb, cycleRates_ratio hn S q]
  rw [← Finset.prod_filter, Finset.prod_const, Fin.card_filter_val_lt,
    min_eq_right (Nat.succ_le_of_lt k.isLt)]

private def cycleOffset {n : ℕ} (r k : Fin n) : ℕ := (k.val + n - r.val) % n

private theorem cycleOffset_eq {n : ℕ} (r k : Fin n) :
    cycleOffset r k = if r ≤ k then k.val - r.val else k.val + n - r.val := by
  have hr := r.isLt
  have hk := k.isLt
  unfold cycleOffset
  split
  · rename_i h
    change r.val ≤ k.val at h
    rw [show k.val + n - r.val = k.val - r.val + n by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
  · rename_i h
    change ¬r.val ≤ k.val at h
    rw [Nat.mod_eq_of_lt (by omega)]

private theorem cycleOffset_injective {n : ℕ} (r : Fin n) :
    Function.Injective (cycleOffset r) := by
  intro i j h
  have hi := i.isLt
  have hj := j.isLt
  rw [cycleOffset_eq, cycleOffset_eq] at h
  apply Fin.ext
  split_ifs at h with h₁ h₂ h₂ <;> simp only [Fin.le_def] at * <;> omega

private theorem cycleScore_factor {n : ℕ} (S : Finset (Fin n)) {q : ℝ} (hq : 0 < q)
    (r k : Fin n) :
    (gapScale S k * q ^ (k.val + 1))⁻¹ * (if r ≤ k then q ^ n else 1) =
      (q ^ r.val)⁻¹ * (q ^ (n - 1 - cycleOffset r k) / gapScale S k) := by
  have hk := k.isLt
  have hr := r.isLt
  rw [cycleOffset_eq]
  split_ifs with h
  · change r.val ≤ k.val at h
    have he : n = (k.val + 1 - r.val) + (n - 1 - (k.val - r.val)) := by omega
    have hf : k.val + 1 = r.val + (k.val + 1 - r.val) := by omega
    rw [congrArg (fun m : ℕ => q ^ m) he, congrArg (fun m : ℕ => q ^ m) hf,
      pow_add, pow_add]
    field_simp [hq.ne', (gapScale_pos S k).ne']
  · change ¬r.val ≤ k.val at h
    have he : r.val = k.val + 1 + (n - 1 - (k.val + n - r.val)) := by omega
    rw [congrArg (fun m : ℕ => q ^ m) he, pow_add]
    field_simp [hq.ne', (gapScale_pos S k).ne']
    simp only [pow_add, pow_one]

private theorem lt_treeWeight_of_cycleScore {n : ℕ} (hn : 3 ≤ n)
    (S : Finset (Fin n)) {q : ℝ} (hq : 0 < q) (r i j : Fin n)
    (h : q ^ (n - 1 - cycleOffset r i) / gapScale S i <
      q ^ (n - 1 - cycleOffset r j) / gapScale S j) :
    treeWeight (exposingCycleRates S q) (cycleTree hn r i) <
      treeWeight (exposingCycleRates S q) (cycleTree hn r j) := by
  let W := exposingCycleRates S q
  have hW (u v : Fin n) (_ : bidirCycle n u v) : 0 < W u v := exposingCycleRates_pos S hq u v
  have hsum : 0 < treeSum (bidirCycle n) W r :=
    Finset.sum_pos (fun T _ => treeWeight_pos hW T) ⟨cycleTree hn r r, Finset.mem_univ _⟩
  have hg (k : Fin n) : 0 < cycleGapWeight W k := by
    rw [exposingCycle_gapWeight hn]
    exact inv_pos.mpr (mul_pos (gapScale_pos S k) (pow_pos hq _))
  let Z := ∑ k, cycleGapWeight W k
  have hZ : 0 < Z := Finset.sum_pos (fun k _ => hg k) ⟨r, Finset.mem_univ _⟩
  have htilt (k : Fin n) : 0 < if r ≤ k then q ^ n else (1 : ℝ) := by
    split <;> positivity
  have hnum (k : Fin n) :
      cycleGapProbability W k * (if r ≤ k then cycleAffinity W else 1) =
        ((q ^ r.val)⁻¹ * (q ^ (n - 1 - cycleOffset r k) / gapScale S k)) / Z := by
    rw [cycleGapProbability, exposingCycle_affinity hn, div_mul_eq_mul_div,
      exposingCycle_gapWeight hn, cycleScore_factor S hq]
  have hden : 0 <
      (∑ k ∈ Finset.univ.filter (fun k : Fin n => k < r), cycleGapProbability W k) +
        cycleAffinity W *
          ∑ k ∈ Finset.univ.filter (fun k : Fin n => r ≤ k), cycleGapProbability W k := by
    have he :
        (∑ k ∈ Finset.univ.filter (fun k : Fin n => k < r), cycleGapProbability W k) +
          cycleAffinity W *
            (∑ k ∈ Finset.univ.filter (fun k : Fin n => r ≤ k), cycleGapProbability W k) =
          ∑ k : Fin n, cycleGapProbability W k * (if r ≤ k then q ^ n else 1) := by
      rw [exposingCycle_affinity hn]
      simp only [Finset.sum_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro k _
      by_cases hk : r ≤ k <;> simp [hk, not_lt_of_ge, lt_of_not_ge, mul_comm]
    rw [he]
    exact Finset.sum_pos (fun k _ => mul_pos (div_pos (hg k) hZ) (htilt k))
      ⟨r, Finset.mem_univ _⟩
  apply (div_lt_div_iff_of_pos_right hsum).mp
  rw [cycleTree_probability_factorization hn hW, cycleTree_probability_factorization hn hW,
    hnum, hnum]
  exact (div_lt_div_iff_of_pos_right hden).mpr ((div_lt_div_iff_of_pos_right hZ).mpr
    (mul_lt_mul_of_pos_left h (inv_pos.mpr (pow_pos hq _))))

private theorem cycleExponent_lt {n : ℕ} {r i j : Fin n}
    (h : cycleOffset r j < cycleOffset r i) :
    n - 1 - cycleOffset r i < n - 1 - cycleOffset r j := by
  have hlt : cycleOffset r i < n := Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)
  omega

private theorem alphaPlus_isDominant {n : ℕ} (hn : 3 ≤ n) (S : Finset (Fin n))
    (hS : S.Nonempty) : IsDominant _ (alphaPlus hn S hS) := by
  refine ⟨exposingCycleRates S 2, fun u v _ => exposingCycleRates_pos S (by norm_num) u v,
    fun r T hT => ?_⟩
  obtain ⟨i, rfl⟩ := (cycleTree_bijective hn r).surjective T
  let j := (S.exists_min_image (cycleOffset r) hS).choose
  change treeWeight _ (cycleTree hn r i) < treeWeight _ (cycleTree hn r j)
  have hj := (S.exists_min_image (cycleOffset r) hS).choose_spec
  have hjS : j ∈ S := hj.1
  have hne : i ≠ j := fun h => hT (congrArg (cycleTree hn r) h)
  apply lt_treeWeight_of_cycleScore hn S (by norm_num)
  by_cases hi : i ∈ S
  · have hlt := (hj.2 i hi).lt_of_ne ((cycleOffset_injective r).ne hne.symm)
    simpa [gapScale, hi, hjS] using pow_lt_pow_right₀ (by norm_num : (1 : ℝ) < 2)
      (cycleExponent_lt hlt)
  · simp only [gapScale, hi, hjS, ite_false, ite_true, div_one]
    have hlo : (1 : ℝ) ≤ 2 ^ (n - 1 - cycleOffset r j) := one_le_pow₀ (by norm_num)
    apply lt_of_lt_of_le _ hlo
    apply (div_lt_iff₀ (by positivity)).mpr
    simpa only [one_mul] using pow_lt_pow_right₀ (by norm_num : (1 : ℝ) < 2)
      (show n - 1 - cycleOffset r i < n + 1 by omega)

private theorem alphaMinus_isDominant {n : ℕ} (hn : 3 ≤ n) (S : Finset (Fin n))
    (hS : S.Nonempty) : IsDominant _ (alphaMinus hn S hS) := by
  refine ⟨exposingCycleRates S (1 / 2),
    fun u v _ => exposingCycleRates_pos S (by norm_num) u v, fun r T hT => ?_⟩
  obtain ⟨i, rfl⟩ := (cycleTree_bijective hn r).surjective T
  let j := (S.exists_max_image (cycleOffset r) hS).choose
  change treeWeight _ (cycleTree hn r i) < treeWeight _ (cycleTree hn r j)
  have hj := (S.exists_max_image (cycleOffset r) hS).choose_spec
  have hjS : j ∈ S := hj.1
  have hne : i ≠ j := fun h => hT (congrArg (cycleTree hn r) h)
  apply lt_treeWeight_of_cycleScore hn S (by norm_num)
  by_cases hi : i ∈ S
  · have hlt := (hj.2 i hi).lt_of_ne ((cycleOffset_injective r).ne hne)
    simp only [gapScale, hi, hjS, ite_true, div_one, one_div_pow]
    exact one_div_lt_one_div_of_lt (by positivity)
      (pow_lt_pow_right₀ (by norm_num : (1 : ℝ) < 2) (cycleExponent_lt hlt))
  · simp only [gapScale, hi, hjS, ite_false, ite_true, div_one, one_div_pow]
    have hi' : (1 / (2 : ℝ) ^ (n - 1 - cycleOffset r i)) ≤ 1 :=
      (div_le_iff₀ (by positivity)).mpr (by simpa using one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
    apply lt_of_le_of_lt (div_le_div_of_nonneg_right hi' (by positivity))
    exact one_div_lt_one_div_of_lt (by positivity)
      (pow_lt_pow_right₀ (by norm_num : (1 : ℝ) < 2)
        (show n - 1 - cycleOffset r j < n + 1 by omega))

theorem conjectureADom_bidirCycle (N : ℕ) (hN : 3 ≤ N) (W : Fin N → Fin N → ℝ)
    (hW : ∀ u v, bidirCycle N u v → 0 < W u v) : ConjectureADom (bidirCycle N) W := by
  classical
  obtain ⟨hn, ht, hu, hm⟩ := cycle_gap_mixture hN W hW
  let f (S : Finset (Fin N)) (r : Fin N) := cycleSubsetGap W S r
  let F (S : Finset (Fin N)) : TreeFamily (bidirCycle N) := fun r => cycleTree hN r (f S r)
  refine conjectureADom_of_mixture F (cycleSubsetWeight W) hn ht (fun S hS => ?_) ?_
  · obtain ⟨A, hA, he | he⟩ := (isUniquelyConstructable_bidirCycle_iff hN (F S)).mp (hu S hS)
    · rw [he]; exact alphaPlus_isDominant hN A hA
    · rw [he]; exact alphaMinus_isDominant hN A hA
  · intro r e
    let q (k : Fin N) : ℝ := if (cycleTree hN r k).usesEdge e then 1 else 0
    calc
      P_mat (bidirCycle N) W r e =
          ∑ k, (treeWeight W (cycleTree hN r k) / treeSum (bidirCycle N) W r) * q k := by
        unfold P_mat
        rw [← (cycleTreeEquiv hN r).sum_comp, Finset.sum_div]
        apply Finset.sum_congr rfl
        intro k _
        cases he : (cycleTree hN r k).usesEdge e <;> simp [cycleTreeEquiv, q, he]
      _ = ∑ k, (∑ S, if f S r = k then cycleSubsetWeight W S else 0) * q k := by
        simp only [f, hm]
      _ = _ := by
        simp only [Finset.sum_mul, ite_mul, zero_mul]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro S _
        simp [F, q, M_mat]

private structure Cut (a b n : ℕ) where
  left : Fin (a + 1) ↪ Fin (n + 1)
  right : Fin (b + 1) ↪ Fin (n + 1)
  left_zero : left 0 = 0
  right_zero : right 0 = 0
  cover : ∀ v, v ∈ Set.range left ∨ v ∈ Set.range right
  meet : ∀ u v, left u = right v → left u = 0

private def wedgeCut (a b : ℕ) : Cut a b (a + b) where
  left := ⟨Fin.cases 0 (fun i => (Fin.castAdd b i).succ), by
    intro u v
    cases u using Fin.cases <;> cases v using Fin.cases <;> simp [eq_comm (a := (0 : Fin (_ + 1)))]⟩
  right := ⟨Fin.cases 0 (fun i => (Fin.natAdd a i).succ), by
    intro u v
    cases u using Fin.cases <;> cases v using Fin.cases <;> simp [eq_comm (a := (0 : Fin (_ + 1)))]⟩
  left_zero := rfl
  right_zero := rfl
  cover := Fin.cases (Or.inl ⟨0, rfl⟩) (Fin.addCases (fun u => Or.inl ⟨u.succ, rfl⟩)
    (fun v => Or.inr ⟨v.succ, rfl⟩))
  meet := by
    intro u v h
    cases u using Fin.cases
    · rfl
    cases v using Fin.cases
    · exact h
    rename_i u v
    have he := congrArg Fin.val h
    change u.val + 1 = a + v.val + 1 at he
    have hu := u.isLt
    omega

namespace Cut

variable {a b n : ℕ} (C : Cut a b n)
variable {G₁ : Fin (a + 1) → Fin (a + 1) → Prop}
variable {G₂ : Fin (b + 1) → Fin (b + 1) → Prop}

private def swap : Cut b a n :=
  ⟨C.right, C.left, C.right_zero, C.left_zero, fun v => (C.cover v).symm,
    fun u v h => h.trans (C.meet v u h.symm)⟩

private def Graph (G₁ : Fin (a + 1) → Fin (a + 1) → Prop)
    (G₂ : Fin (b + 1) → Fin (b + 1) → Prop) (u v : Fin (n + 1)) : Prop :=
  (∃ x y, C.left x = u ∧ C.left y = v ∧ G₁ x y) ∨
    (∃ x y, C.right x = u ∧ C.right y = v ∧ G₂ x y)

private theorem graph_swap {u v : Fin (n + 1)} :
    C.swap.Graph G₂ G₁ u v ↔ C.Graph G₁ G₂ u v := or_comm

private theorem edge_left {u v : Fin (a + 1)} (h : G₁ u v) :
    C.Graph G₁ G₂ (C.left u) (C.left v) :=
  Or.inl ⟨u, v, rfl, rfl, h⟩

private theorem edge_right {u v : Fin (b + 1)} (h : G₂ u v) :
    C.Graph G₁ G₂ (C.right u) (C.right v) :=
  Or.inr ⟨u, v, rfl, rfl, h⟩

private theorem graph_loopless (h₁ : ∀ v, ¬G₁ v v) (h₂ : ∀ v, ¬G₂ v v)
    (u : Fin (n + 1)) : ¬C.Graph G₁ G₂ u u := by
  rintro (⟨x, y, hx, hy, he⟩ | ⟨x, y, hx, hy, he⟩)
  · exact h₁ x (C.left.injective (hy.trans hx.symm) ▸ he)
  · exact h₂ x (C.right.injective (hy.trans hx.symm) ▸ he)

private theorem left_ne_right {u : Fin (a + 1)} (hu : u ≠ 0) (v : Fin (b + 1)) :
    C.left u ≠ C.right v :=
  fun h => hu (C.left.injective ((C.meet u v h).trans C.left_zero.symm))

private def leftRoot (v : Fin (n + 1)) : Fin (a + 1) :=
  if h : v ∈ Set.range C.left then h.choose else 0

private def rightRoot (v : Fin (n + 1)) : Fin (b + 1) := C.swap.leftRoot v

private theorem leftRoot_spec {v : Fin (n + 1)} (h : v ∈ Set.range C.left) :
    C.left (C.leftRoot v) = v := by
  simpa only [leftRoot, dite_eq_left h] using h.choose_spec

@[simp] private theorem leftRoot_left (u : Fin (a + 1)) : C.leftRoot (C.left u) = u :=
  C.left.injective (C.leftRoot_spec ⟨u, rfl⟩)

@[simp] private theorem rightRoot_right (u : Fin (b + 1)) : C.rightRoot (C.right u) = u :=
  C.swap.leftRoot_left u

private theorem leftRoot_right (v : Fin (b + 1)) : C.leftRoot (C.right v) = 0 := by
  by_cases h : C.right v ∈ Set.range C.left
  · exact C.left.injective ((C.meet _ _ (C.leftRoot_spec h)).trans C.left_zero.symm)
  · exact dite_eq_right h

private theorem rightRoot_left (v : Fin (a + 1)) : C.rightRoot (C.left v) = 0 :=
  C.swap.leftRoot_right v

private theorem leftRoot_eq_of_image_eq {v : Fin (n + 1)} {u : Fin (a + 1)}
    (h : C.left u = v) : u = C.leftRoot v := by rw [← h, leftRoot_left]

private theorem left_active_ne_right_active {r : Fin (n + 1)} {u : Fin (a + 1)}
    {v : Fin (b + 1)} (hu : u ≠ C.leftRoot r) (hv : v ≠ C.rightRoot r) :
    C.left u ≠ C.right v := by
  intro he
  have hz := C.meet _ _ he
  have hu0 : u = 0 := C.left.injective (hz.trans C.left_zero.symm)
  have hv0 : v = 0 := C.right.injective (he.symm.trans (hz.trans C.right_zero.symm))
  rcases C.cover r with ⟨x, rfl⟩ | ⟨x, rfl⟩
  · exact hv (hv0.trans (C.rightRoot_left x).symm)
  · exact hu (hu0.trans (C.leftRoot_right x).symm)

-- Each nonroot vertex supplies one parent edge in exactly one block.
-- At the cut, this is the block containing the root.
private theorem active_cover {r v : Fin (n + 1)} (hv : v ≠ r) :
    (∃ u, C.left u = v ∧ u ≠ C.leftRoot r) ∨
      (∃ u, C.right u = v ∧ u ≠ C.rightRoot r) := by
  rcases C.cover r with ⟨x, rfl⟩ | ⟨x, rfl⟩
  · rcases C.cover v with ⟨u, rfl⟩ | ⟨u, rfl⟩
    · exact Or.inl ⟨u, rfl, by simpa using fun h : u = x => hv (congrArg C.left h)⟩
    · by_cases hu : u = 0
      · exact Or.inl ⟨0, by simp [hu, C.left_zero, C.right_zero],
          by simpa [hu, C.left_zero, C.right_zero] using
            fun h : (0 : Fin (a + 1)) = x => hv (by simp [← h, hu, C.left_zero, C.right_zero])⟩
      · exact Or.inr ⟨u, rfl, by simpa [C.rightRoot_left] using hu⟩
  · rcases C.cover v with ⟨u, rfl⟩ | ⟨u, rfl⟩
    · by_cases hu : u = 0
      · exact Or.inr ⟨0, by simp [hu, C.left_zero, C.right_zero],
          by simpa [hu, C.left_zero, C.right_zero] using
            fun h : (0 : Fin (b + 1)) = x => hv (by simp [← h, hu, C.left_zero, C.right_zero])⟩
      · exact Or.inl ⟨u, rfl, by simpa [C.leftRoot_right] using hu⟩
    · exact Or.inr ⟨u, rfl, by simpa using fun h : u = x => hv (congrArg C.right h)⟩

private def combinedParent {r : Fin (n + 1)}
    (T₁ : RootedTree G₁ (C.leftRoot r)) (T₂ : RootedTree G₂ (C.rightRoot r))
    (v : Fin (n + 1)) : Fin (n + 1) :=
  if C.left (C.leftRoot v) = v ∧ C.leftRoot v ≠ C.leftRoot r then
    C.left (T₁.parent (C.leftRoot v))
  else if C.right (C.rightRoot v) = v ∧ C.rightRoot v ≠ C.rightRoot r then
    C.right (T₂.parent (C.rightRoot v))
  else v

private theorem combinedParent_left {r : Fin (n + 1)}
    (T₁ : RootedTree G₁ (C.leftRoot r)) (T₂ : RootedTree G₂ (C.rightRoot r))
    {u : Fin (a + 1)} (hu : u ≠ C.leftRoot r) :
    C.combinedParent T₁ T₂ (C.left u) = C.left (T₁.parent u) := by
  simp [combinedParent, hu]

private theorem combinedParent_right {r : Fin (n + 1)}
    (T₁ : RootedTree G₁ (C.leftRoot r)) (T₂ : RootedTree G₂ (C.rightRoot r))
    {u : Fin (b + 1)} (hu : u ≠ C.rightRoot r) :
    C.combinedParent T₁ T₂ (C.right u) = C.right (T₂.parent u) := by
  have he : ¬ (C.left (C.leftRoot (C.right u)) = C.right u ∧
      C.leftRoot (C.right u) ≠ C.leftRoot r) :=
    fun h => C.left_active_ne_right_active h.2 hu h.1
  simp [combinedParent, he, hu]

private theorem transfer_reaches {A B : Type} {p : A → A} {q : B → B} (e : A → B)
    (r v : A) (hstep : ∀ u, u ≠ r → q (e u) = e (p u)) {k : ℕ}
    (hk : (p^[k]) v = r) : ∃ j, (q^[j]) (e v) = e r := by
  induction k generalizing v with
  | zero => exact ⟨0, congrArg e hk⟩
  | succ k ih =>
    by_cases he : v = r
    · exact ⟨0, congrArg e he⟩
    · obtain ⟨j, hj⟩ := ih (v := p v) hk
      exact ⟨j + 1, by rwa [Function.iterate_succ_apply, hstep v he]⟩

private def glue {r : Fin (n + 1)}
    (T₁ : RootedTree G₁ (C.leftRoot r)) (T₂ : RootedTree G₂ (C.rightRoot r)) :
    RootedTree (C.Graph G₁ G₂) r where
  parent := C.combinedParent T₁ T₂
  root_fixed := by simp [combinedParent]
  valid_edge := by
    intro v hv
    rcases C.active_cover hv with ⟨u, rfl, hu⟩ | ⟨u, rfl, hu⟩
    · rw [C.combinedParent_left T₁ T₂ hu]
      exact C.edge_left (T₁.valid_edge u hu)
    · rw [C.combinedParent_right T₁ T₂ hu]
      exact C.edge_right (T₂.valid_edge u hu)
  reaches_root := by
    intro v
    apply iterate_eq_fixed_of_exists (by simp [combinedParent])
    have hl (u : Fin (a + 1)) : ∃ k, ((C.combinedParent T₁ T₂)^[k]) (C.left u) =
        C.left (C.leftRoot r) :=
      transfer_reaches C.left _ _ (fun _ => C.combinedParent_left T₁ T₂) (T₁.reaches_root u)
    have hr (u : Fin (b + 1)) : ∃ k, ((C.combinedParent T₁ T₂)^[k]) (C.right u) =
        C.right (C.rightRoot r) :=
      transfer_reaches C.right _ _ (fun _ => C.combinedParent_right T₁ T₂) (T₂.reaches_root u)
    rcases C.cover r with ⟨x, hx⟩ | ⟨x, hx⟩
    · have he := C.leftRoot_spec ⟨x, hx⟩
      rcases C.cover v with ⟨u, rfl⟩ | ⟨u, rfl⟩
      · simpa only [he] using hl u
      · obtain ⟨i, hi⟩ := hr u
        obtain ⟨j, hj⟩ := hl 0
        have hzero : C.rightRoot r = 0 := hx ▸ C.rightRoot_left x
        exact ⟨j + i, by
          rw [Function.iterate_add_apply, hi, hzero, C.right_zero, ← C.left_zero, hj, he]⟩
    · have he := C.swap.leftRoot_spec ⟨x, hx⟩
      change C.right (C.rightRoot r) = r at he
      rcases C.cover v with ⟨u, rfl⟩ | ⟨u, rfl⟩
      · obtain ⟨i, hi⟩ := hl u
        obtain ⟨j, hj⟩ := hr 0
        have hzero : C.leftRoot r = 0 := hx ▸ C.leftRoot_right x
        exact ⟨j + i, by
          rw [Function.iterate_add_apply, hi, hzero, C.left_zero, ← C.right_zero, hj, he]⟩
      · simpa only [he] using hr u

-- If the root is on the left away from the cut, a tree cannot leave the cut
-- toward the right: its subsequent orbit would stay in the right block.
private theorem parent_cut_not_right {r : Fin (n + 1)} (T : RootedTree (C.Graph G₁ G₂) r)
    (hr : C.leftRoot r ≠ 0) : T.parent 0 ∉ Set.range C.right := by
  intro h
  have hroot : r ∉ Set.range C.right := by
    rintro ⟨x, rfl⟩
    exact hr (C.leftRoot_right x)
  have hstay (v : Fin (n + 1)) (hv : v ∈ Set.range C.right) :
      T.parent v ∈ Set.range C.right := by
    have hne : v ≠ r := fun he => hroot (he ▸ hv)
    rcases T.valid_edge v hne with ⟨x, y, hx, _, _⟩ | ⟨_, y, _, hy, _⟩
    · obtain ⟨z, hz⟩ := hv
      have hv0 : v = 0 := hx.symm.trans (C.meet x z (hx.trans hz.symm))
      rwa [hv0]
    · exact ⟨y, hy⟩
  have hi (k : ℕ) : (T.parent^[k]) 0 ∈ Set.range C.right := by
    induction k with
    | zero => exact ⟨0, C.right_zero⟩
    | succ k ih => rw [Function.iterate_succ_apply']; exact hstay _ ih
  exact hroot (T.reaches_root 0 ▸ hi (n + 1))

private theorem left_parent_edge {r : Fin (n + 1)} (T : RootedTree (C.Graph G₁ G₂) r)
    {u : Fin (a + 1)} (hu : u ≠ C.leftRoot r) :
    ∃ v, C.left v = T.parent (C.left u) ∧ G₁ u v := by
  have hne : C.left u ≠ r := fun h => hu (C.leftRoot_eq_of_image_eq h)
  rcases T.valid_edge (C.left u) hne with ⟨x, y, hx, hy, he⟩ | ⟨x, y, hx, hy, _⟩
  · exact ⟨y, hy, C.left.injective hx ▸ he⟩
  · have hz := C.meet u x hx.symm
    have hu0 : u = 0 := C.left.injective (hz.trans C.left_zero.symm)
    exact (C.parent_cut_not_right T (Ne.symm (hu0 ▸ hu)) ⟨y, hz ▸ hy⟩).elim

private def restrictedParent {r : Fin (n + 1)} (T : RootedTree (C.Graph G₁ G₂) r)
    (u : Fin (a + 1)) : Fin (a + 1) :=
  if u = C.leftRoot r then u else C.leftRoot (T.parent (C.left u))

private theorem restrictedParent_spec {r : Fin (n + 1)} (T : RootedTree (C.Graph G₁ G₂) r)
    {u : Fin (a + 1)} (hu : u ≠ C.leftRoot r) :
    C.left (C.restrictedParent T u) = T.parent (C.left u) ∧ G₁ u (C.restrictedParent T u) := by
  obtain ⟨v, he, hv⟩ := C.left_parent_edge T hu
  simp [restrictedParent, hu, ← he, hv]

private def restrictLeft {r : Fin (n + 1)} (T : RootedTree (C.Graph G₁ G₂) r) :
    RootedTree G₁ (C.leftRoot r) where
  parent := C.restrictedParent T
  root_fixed := by simp [restrictedParent]
  valid_edge := fun _ hu => (C.restrictedParent_spec T hu).2
  reaches_root := by
    intro u
    apply iterate_eq_fixed_of_exists (by simp [restrictedParent])
    let p := C.restrictedParent T
    have step (k : ℕ) : (p^[k]) u = C.leftRoot r ∨
        C.left ((p^[k]) u) = (T.parent^[k]) (C.left u) := by
      induction k with
      | zero => exact Or.inr rfl
      | succ k ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        by_cases he : (p^[k]) u = C.leftRoot r
        · left
          rw [he]
          simp [p, restrictedParent]
        · exact Or.inr ((C.restrictedParent_spec T he).1.trans
            (congrArg T.parent (ih.resolve_left he)))
    rcases step (n + 1) with h | h
    · exact ⟨n + 1, h⟩
    · exact ⟨n + 1, C.leftRoot_eq_of_image_eq (h.trans (T.reaches_root _))⟩

private def swappedTree {r : Fin (n + 1)} (T : RootedTree (C.Graph G₁ G₂) r) :
    RootedTree (C.swap.Graph G₂ G₁) r :=
  ⟨T.parent, T.root_fixed, fun u h => C.graph_swap.mpr (T.valid_edge u h), T.reaches_root⟩

private def restrictRight {r : Fin (n + 1)} (T : RootedTree (C.Graph G₁ G₂) r) :
    RootedTree G₂ (C.rightRoot r) :=
  C.swap.restrictLeft (C.swappedTree T)

private theorem restrictLeft_spec {r : Fin (n + 1)} (T : RootedTree (C.Graph G₁ G₂) r)
    {u : Fin (a + 1)} (hu : u ≠ C.leftRoot r) :
    C.left ((C.restrictLeft T).parent u) = T.parent (C.left u) :=
  (C.restrictedParent_spec T hu).1

private theorem restrictRight_spec {r : Fin (n + 1)} (T : RootedTree (C.Graph G₁ G₂) r)
    {u : Fin (b + 1)} (hu : u ≠ C.rightRoot r) :
    C.right ((C.restrictRight T).parent u) = T.parent (C.right u) :=
  C.swap.restrictLeft_spec (C.swappedTree T) hu

private theorem glue_restrict {r : Fin (n + 1)} (T : RootedTree (C.Graph G₁ G₂) r) :
    C.glue (C.restrictLeft T) (C.restrictRight T) = T := by
  apply RootedTree.ext
  funext v
  by_cases hv : v = r
  · rw [hv, RootedTree.root_fixed, T.root_fixed]
  rcases C.active_cover hv with ⟨u, rfl, hu⟩ | ⟨u, rfl, hu⟩
  · exact (C.combinedParent_left _ _ hu).trans (C.restrictLeft_spec T hu)
  · exact (C.combinedParent_right _ _ hu).trans (C.restrictRight_spec T hu)

private def treeEquiv (G₁ : Fin (a + 1) → Fin (a + 1) → Prop)
    (G₂ : Fin (b + 1) → Fin (b + 1) → Prop) (r : Fin (n + 1)) :
    (RootedTree G₁ (C.leftRoot r) × RootedTree G₂ (C.rightRoot r)) ≃
      RootedTree (C.Graph G₁ G₂) r where
  toFun T := C.glue T.1 T.2
  invFun T := (C.restrictLeft T, C.restrictRight T)
  right_inv := C.glue_restrict
  left_inv := by
    rintro ⟨T₁, T₂⟩
    apply Prod.ext <;> apply RootedTree.ext <;> funext u
    · change (C.restrictLeft (C.glue T₁ T₂)).parent u = T₁.parent u
      by_cases hu : u = C.leftRoot r
      · rw [hu, RootedTree.root_fixed, T₁.root_fixed]
      · exact C.left.injective ((C.restrictLeft_spec _ hu).trans (C.combinedParent_left _ _ hu))
    · change (C.restrictRight (C.glue T₁ T₂)).parent u = T₂.parent u
      by_cases hu : u = C.rightRoot r
      · rw [hu, RootedTree.root_fixed, T₂.root_fixed]
      · exact C.right.injective ((C.restrictRight_spec _ hu).trans (C.combinedParent_right _ _ hu))

private theorem erase_eq_blocks (r : Fin (n + 1)) :
    Finset.univ.erase r =
      (Finset.univ.erase (C.leftRoot r)).map C.left ∪
        (Finset.univ.erase (C.rightRoot r)).map C.right := by
  ext v
  simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union, Finset.mem_map]
  constructor
  · intro hv
    rcases C.active_cover hv with ⟨u, he, hu⟩ | ⟨u, he, hu⟩
    · exact Or.inl ⟨u, hu, he⟩
    · exact Or.inr ⟨u, hu, he⟩
  · rintro (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩) he
    · exact hu (C.leftRoot_eq_of_image_eq he)
    · exact hu (C.swap.leftRoot_eq_of_image_eq he)

private theorem disjoint_blocks (r : Fin (n + 1)) :
    Disjoint ((Finset.univ.erase (C.leftRoot r)).map C.left)
      ((Finset.univ.erase (C.rightRoot r)).map C.right) := by
  apply Finset.disjoint_left.mpr
  simp only [Finset.mem_map, Finset.mem_erase, Finset.mem_univ, and_true]
  rintro _ ⟨u, hu, rfl⟩ ⟨v, hv, he⟩
  exact C.left_active_ne_right_active hu hv he.symm

private def ratesLeft (W : Fin (n + 1) → Fin (n + 1) → ℝ) (u v : Fin (a + 1)) : ℝ :=
  W (C.left u) (C.left v)

private def ratesRight (W : Fin (n + 1) → Fin (n + 1) → ℝ) (u v : Fin (b + 1)) : ℝ :=
  W (C.right u) (C.right v)

private theorem weight_glue {r : Fin (n + 1)} (W : Fin (n + 1) → Fin (n + 1) → ℝ)
    (T₁ : RootedTree G₁ (C.leftRoot r)) (T₂ : RootedTree G₂ (C.rightRoot r)) :
    treeWeight W (C.glue T₁ T₂) =
      treeWeight (C.ratesLeft W) T₁ * treeWeight (C.ratesRight W) T₂ := by
  simp only [treeWeight]
  rw [C.erase_eq_blocks, Finset.prod_union (C.disjoint_blocks r), Finset.prod_map, Finset.prod_map]
  congr 1
  · apply Finset.prod_congr rfl
    intro u hu
    change W (C.left u) (C.combinedParent T₁ T₂ (C.left u)) = _
    rw [C.combinedParent_left _ _ (Finset.mem_erase.mp hu).1]
    rfl
  · apply Finset.prod_congr rfl
    intro u hu
    change W (C.right u) (C.combinedParent T₁ T₂ (C.right u)) = _
    rw [C.combinedParent_right _ _ (Finset.mem_erase.mp hu).1]
    rfl

private theorem usesEdge_of_not_edge {r : Fin N} (T : RootedTree G r) {u v : Fin N}
    (he : ¬ G u v) : T.usesEdge (u, v) = false := by
  simp only [RootedTree.usesEdge, decide_eq_false_iff_not]
  rintro ⟨hu, hv⟩
  exact he (hv ▸ T.valid_edge u hu)

private theorem usesEdge_left {r : Fin (n + 1)} (T : RootedTree (C.Graph G₁ G₂) r)
    {u v : Fin (a + 1)} (hne : u ≠ v) :
    T.usesEdge (C.left u, C.left v) = (C.restrictLeft T).usesEdge (u, v) := by
  simp only [RootedTree.usesEdge]
  congr 1
  apply propext
  constructor
  · rintro ⟨hu, he⟩
    have hl : u ≠ C.leftRoot r := by
      intro h
      rcases C.active_cover hu with ⟨x, hx, hxa⟩ | ⟨x, hx, hxa⟩
      · exact hxa ((C.left.injective hx).trans h)
      · have hz := C.meet _ _ hx.symm
        have hp := (C.restrictRight_spec T hxa).trans ((congrArg T.parent hx).trans he)
        exact hne (C.left.injective (hz.trans (C.meet _ _ hp.symm).symm))
    exact ⟨hl, C.left.injective ((C.restrictLeft_spec T hl).trans he)⟩
  · rintro ⟨hu, he⟩
    exact ⟨fun h => hu (C.leftRoot_eq_of_image_eq h),
      (C.restrictLeft_spec T hu).symm.trans (congrArg C.left he)⟩

private theorem usesEdge_glue_left {r : Fin (n + 1)}
    (T₁ : RootedTree G₁ (C.leftRoot r)) (T₂ : RootedTree G₂ (C.rightRoot r))
    {u v : Fin (a + 1)} (hne : u ≠ v) :
    (C.glue T₁ T₂).usesEdge (C.left u, C.left v) = T₁.usesEdge (u, v) := by
  have he := congrArg Prod.fst ((C.treeEquiv G₁ G₂ r).symm_apply_apply (T₁, T₂))
  change C.restrictLeft (C.glue T₁ T₂) = T₁ at he
  rw [C.usesEdge_left _ hne, he]

private theorem usesEdge_glue_right {r : Fin (n + 1)}
    (T₁ : RootedTree G₁ (C.leftRoot r)) (T₂ : RootedTree G₂ (C.rightRoot r))
    {u v : Fin (b + 1)} (hne : u ≠ v) :
    (C.glue T₁ T₂).usesEdge (C.right u, C.right v) = T₂.usesEdge (u, v) := by
  have he := congrArg Prod.snd ((C.treeEquiv G₁ G₂ r).symm_apply_apply (T₁, T₂))
  change C.restrictRight (C.glue T₁ T₂) = T₂ at he
  change (C.swappedTree (C.glue T₁ T₂)).usesEdge (C.swap.left u, C.swap.left v) = _
  rw [C.swap.usesEdge_left _ hne]
  change (C.restrictRight (C.glue T₁ T₂)).usesEdge (u, v) = _
  rw [he]

private theorem sum_product {A B : Type} [Fintype A] [Fintype B] (f : A → ℝ) (g : B → ℝ) :
    (∑ x : A × B, f x.1 * g x.2) = (∑ x, f x) * ∑ y, g y := by
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  simp only [Finset.mul_sum]

variable [DecidableRel G₁] [DecidableRel G₂] [DecidableRel (C.Graph G₁ G₂)]

private theorem treeSum_glue (W : Fin (n + 1) → Fin (n + 1) → ℝ) (r : Fin (n + 1)) :
    treeSum (C.Graph G₁ G₂) W r =
      treeSum G₁ (C.ratesLeft W) (C.leftRoot r) * treeSum G₂ (C.ratesRight W) (C.rightRoot r) := by
  unfold treeSum
  rw [← (C.treeEquiv G₁ G₂ r).sum_comp]
  simpa only [treeEquiv, Equiv.coe_fn_mk, weight_glue] using
    sum_product (fun T : RootedTree G₁ (C.leftRoot r) => treeWeight (C.ratesLeft W) T)
      (fun T : RootedTree G₂ (C.rightRoot r) => treeWeight (C.ratesRight W) T)

private theorem P_left (W : Fin (n + 1) → Fin (n + 1) → ℝ) (r : Fin (n + 1))
    (u v : Fin (a + 1)) (hne : u ≠ v)
    (hs : treeSum G₂ (C.ratesRight W) (C.rightRoot r) ≠ 0) :
    P_mat (C.Graph G₁ G₂) W r (C.left u, C.left v) =
      P_mat G₁ (C.ratesLeft W) (C.leftRoot r) (u, v) := by
  unfold P_mat
  rw [C.treeSum_glue, ← (C.treeEquiv G₁ G₂ r).sum_comp]
  simp only [treeEquiv, Equiv.coe_fn_mk, C.usesEdge_glue_left _ _ hne, C.weight_glue]
  have he := sum_product (fun T : RootedTree G₁ (C.leftRoot r) =>
    if T.usesEdge (u, v) then treeWeight (C.ratesLeft W) T else 0)
    (fun T : RootedTree G₂ (C.rightRoot r) => treeWeight (C.ratesRight W) T)
  simp only [ite_mul, zero_mul] at he
  rw [he]
  exact mul_div_mul_right _ _ hs

private theorem P_right (W : Fin (n + 1) → Fin (n + 1) → ℝ) (r : Fin (n + 1))
    (u v : Fin (b + 1)) (hne : u ≠ v)
    (hs : treeSum G₁ (C.ratesLeft W) (C.leftRoot r) ≠ 0) :
    P_mat (C.Graph G₁ G₂) W r (C.right u, C.right v) =
      P_mat G₂ (C.ratesRight W) (C.rightRoot r) (u, v) := by
  unfold P_mat
  rw [C.treeSum_glue, ← (C.treeEquiv G₁ G₂ r).sum_comp]
  simp only [treeEquiv, Equiv.coe_fn_mk, C.usesEdge_glue_right _ _ hne, C.weight_glue]
  have he := sum_product (fun T : RootedTree G₁ (C.leftRoot r) => treeWeight (C.ratesLeft W) T)
    (fun T : RootedTree G₂ (C.rightRoot r) =>
      if T.usesEdge (u, v) then treeWeight (C.ratesRight W) T else 0)
  simp only [mul_ite, mul_zero] at he
  rw [he]
  exact mul_div_mul_left _ _ hs

end Cut

/-- Glue the two graphs at zero, keeping each graph's positive indices in a
separate consecutive interval. -/
def wedgeDigraph {n₁ n₂ : ℕ} (G₁ : Fin (n₁ + 1) → Fin (n₁ + 1) → Prop)
    (G₂ : Fin (n₂ + 1) → Fin (n₂ + 1) → Prop) :
    Fin (n₁ + n₂ + 1) → Fin (n₁ + n₂ + 1) → Prop :=
  (wedgeCut n₁ n₂).Graph G₁ G₂

instance {n₁ n₂ : ℕ} (G₁ : Fin (n₁ + 1) → Fin (n₁ + 1) → Prop)
    (G₂ : Fin (n₂ + 1) → Fin (n₂ + 1) → Prop) : DecidableRel (wedgeDigraph G₁ G₂) :=
  fun _ _ => Classical.propDecidable _

namespace Cut

variable {a b n : ℕ} (C : Cut a b n)
variable {G₁ : Fin (a + 1) → Fin (a + 1) → Prop}
variable {G₂ : Fin (b + 1) → Fin (b + 1) → Prop}

private def combinedRates (W₁ : Fin (a + 1) → Fin (a + 1) → ℝ)
    (W₂ : Fin (b + 1) → Fin (b + 1) → ℝ) (u v : Fin (n + 1)) : ℝ :=
  if u ∈ Set.range C.left ∧ v ∈ Set.range C.left then
    W₁ (C.leftRoot u) (C.leftRoot v)
  else W₂ (C.rightRoot u) (C.rightRoot v)

private theorem combinedRates_left (W₁ : Fin (a + 1) → Fin (a + 1) → ℝ)
    (W₂ : Fin (b + 1) → Fin (b + 1) → ℝ) (u v : Fin (a + 1)) :
    C.ratesLeft (C.combinedRates W₁ W₂) u v = W₁ u v := by
  simp [ratesLeft, combinedRates]

private theorem combinedRates_right (W₁ : Fin (a + 1) → Fin (a + 1) → ℝ)
    (W₂ : Fin (b + 1) → Fin (b + 1) → ℝ) {u v : Fin (b + 1)} (huv : u ≠ v) :
    C.ratesRight (C.combinedRates W₁ W₂) u v = W₂ u v := by
  have hn : ¬ (C.right u ∈ Set.range C.left ∧ C.right v ∈ Set.range C.left) := by
    rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
    have hu : C.right u = 0 := hx.symm.trans (C.meet x u hx)
    have hv : C.right v = 0 := hy.symm.trans (C.meet y v hy)
    exact huv (C.right.injective (hu.trans hv.symm))
  simp only [ratesRight, combinedRates, ite_eq_right hn, rightRoot_right]

private def glueFamily (α₁ : TreeFamily G₁) (α₂ : TreeFamily G₂) : TreeFamily (C.Graph G₁ G₂) :=
  fun r => C.glue (α₁ (C.leftRoot r)) (α₂ (C.rightRoot r))

private theorem weight_eq_of_agree {r : Fin N} (T : RootedTree G r)
    {W V : Fin N → Fin N → ℝ} (he : ∀ u v, G u v → W u v = V u v) :
    treeWeight W T = treeWeight V T := by
  apply Finset.prod_congr rfl
  intro u hu
  exact he _ _ (T.valid_edge _ (Finset.mem_erase.mp hu).1)

private theorem glueFamily_dominant (h₂ : ∀ v, ¬ G₂ v v)
    {α₁ : TreeFamily G₁} {α₂ : TreeFamily G₂}
    (hd₁ : IsDominant G₁ α₁) (hd₂ : IsDominant G₂ α₂) :
    IsDominant (C.Graph G₁ G₂) (C.glueFamily α₁ α₂) := by
  obtain ⟨W₁, hp₁, hm₁⟩ := hd₁
  obtain ⟨W₂, hp₂, hm₂⟩ := hd₂
  have hwl : ∀ u v, G₁ u v → C.ratesLeft (C.combinedRates W₁ W₂) u v = W₁ u v :=
    fun u v _ => C.combinedRates_left W₁ W₂ u v
  have hwr : ∀ u v, G₂ u v → C.ratesRight (C.combinedRates W₁ W₂) u v = W₂ u v :=
    fun u v h => C.combinedRates_right W₁ W₂ (fun he => h₂ u (he.symm ▸ h))
  refine ⟨C.combinedRates W₁ W₂, fun u v he => ?_, fun r T hT => ?_⟩
  · rcases he with ⟨x, y, rfl, rfl, he⟩ | ⟨x, y, rfl, rfl, he⟩
    · change 0 < C.ratesLeft (C.combinedRates W₁ W₂) x y
      rw [hwl _ _ he]; exact hp₁ _ _ he
    · change 0 < C.ratesRight (C.combinedRates W₁ W₂) x y
      rw [hwr _ _ he]; exact hp₂ _ _ he
  · obtain ⟨⟨T₁, T₂⟩, rfl⟩ := (C.treeEquiv G₁ G₂ r).surjective T
    change treeWeight _ (C.glue T₁ T₂) < treeWeight _ (C.glue (α₁ _) (α₂ _))
    rw [C.weight_glue, C.weight_glue]
    simp only [weight_eq_of_agree _ hwl, weight_eq_of_agree _ hwr]
    by_cases he₁ : T₁ = α₁ (C.leftRoot r)
    · have he₂ : T₂ ≠ α₂ (C.rightRoot r) := fun he => hT (by simp [treeEquiv, glueFamily, he₁, he])
      rw [he₁]
      exact mul_lt_mul_of_pos_left (hm₂ _ _ he₂) (treeWeight_pos hp₁ _)
    · have hle₂ : treeWeight W₂ T₂ ≤ treeWeight W₂ (α₂ (C.rightRoot r)) := by
        by_cases he₂ : T₂ = α₂ (C.rightRoot r)
        · rw [he₂]
        · exact (hm₂ _ _ he₂).le
      exact mul_lt_mul_of_pos_of_nonneg' (hm₁ _ _ he₁) hle₂ (treeWeight_pos hp₂ _) (treeWeight_pos hp₁ _).le

private theorem treeSum_pos_of_dom [DecidableRel G] {W : Fin N → Fin N → ℝ}
    (hW : ∀ u v, G u v → 0 < W u v) (h : ConjectureADom G W) (r : Fin N) :
    0 < treeSum G W r := by
  obtain ⟨θ, _, _, ht, _⟩ := h
  have h' : ∃ α, θ α ≠ 0 := by
    by_contra! hz
    simp [hz] at ht
  obtain ⟨α, _⟩ := h'
  exact Finset.sum_pos (fun T _ => treeWeight_pos hW T) ⟨α r, Finset.mem_univ _⟩

variable [DecidableRel G₁] [DecidableRel G₂] [DecidableRel (C.Graph G₁ G₂)]

private theorem conjectureADom_glue (h₁ : ∀ v, ¬ G₁ v v) (h₂ : ∀ v, ¬ G₂ v v)
    (W : Fin (n + 1) → Fin (n + 1) → ℝ)
    (hW : ∀ u v, C.Graph G₁ G₂ u v → 0 < W u v)
    (hA₁ : ConjectureADom G₁ (C.ratesLeft W)) (hA₂ : ConjectureADom G₂ (C.ratesRight W)) :
    ConjectureADom (C.Graph G₁ G₂) W := by
  have hs₁ := treeSum_pos_of_dom (fun u v he => hW (C.left u) (C.left v) (C.edge_left he)) hA₁
  have hs₂ := treeSum_pos_of_dom (fun u v he => hW (C.right u) (C.right v) (C.edge_right he)) hA₂
  obtain ⟨θ₁, hn₁, hd₁, ht₁, hm₁⟩ := hA₁
  obtain ⟨θ₂, hn₂, hd₂, ht₂, hm₂⟩ := hA₂
  refine conjectureADom_of_mixture (I := TreeFamily G₁ × TreeFamily G₂)
    (fun α => C.glueFamily α.1 α.2) (fun α => θ₁ α.1 * θ₂ α.2)
    (fun α => mul_nonneg (hn₁ _) (hn₂ _)) (by rw [sum_product, ht₁, ht₂, mul_one])
    (fun α hα => C.glueFamily_dominant h₂ ?_ ?_) ?_
  · by_contra h
    exact hα (by rw [hd₁ _ h, zero_mul])
  · by_contra h
    exact hα (by rw [hd₂ _ h, mul_zero])
  · rintro r ⟨u, v⟩
    by_cases he : C.Graph G₁ G₂ u v
    · rcases he with ⟨x, y, rfl, rfl, he⟩ | ⟨x, y, rfl, rfl, he⟩
      · have hne : x ≠ y := fun h => h₁ x (h.symm ▸ he)
        rw [C.P_left W r x y hne (hs₂ _).ne', hm₁]
        simp only [M_mat, glueFamily, C.usesEdge_glue_left _ _ hne]
        simp_rw [mul_right_comm (θ₁ _) (θ₂ _)]
        have hsum := sum_product (fun α => θ₁ α * M_mat α (C.leftRoot r) (x, y)) θ₂
        simp only [M_mat, ht₂, mul_one] at hsum
        exact hsum.symm
      · have hne : x ≠ y := fun h => h₂ x (h.symm ▸ he)
        rw [C.P_right W r x y hne (hs₁ _).ne', hm₂]
        simp only [M_mat, glueFamily, C.usesEdge_glue_right _ _ hne, mul_assoc]
        have hsum := sum_product θ₁ (fun α => θ₂ α * M_mat α (C.rightRoot r) (x, y))
        simp only [M_mat, ht₁, one_mul] at hsum
        exact hsum.symm
    · simp [P_mat, M_mat, usesEdge_of_not_edge _ he]

end Cut

section Wedge

variable {n₁ n₂ : ℕ} {G₁ : Fin (n₁ + 1) → Fin (n₁ + 1) → Prop}
variable {G₂ : Fin (n₂ + 1) → Fin (n₂ + 1) → Prop}

theorem wedgeDigraph_loopless (h₁ : ∀ v, ¬ G₁ v v) (h₂ : ∀ v, ¬ G₂ v v)
    (v : Fin (n₁ + n₂ + 1)) : ¬ wedgeDigraph G₁ G₂ v v :=
  (wedgeCut n₁ n₂).graph_loopless h₁ h₂ v

variable [DecidableRel G₁] [DecidableRel G₂]

/-- Positive-rate validity of the dominant mixture is closed under cut-vertex
gluing (Theorem 4.1(1)). -/
theorem conjectureADom_wedge (h₁ : ∀ v, ¬ G₁ v v) (h₂ : ∀ v, ¬ G₂ v v)
    (hA₁ : ∀ W, (∀ u v, G₁ u v → 0 < W u v) → ConjectureADom G₁ W)
    (hA₂ : ∀ W, (∀ u v, G₂ u v → 0 < W u v) → ConjectureADom G₂ W)
    (W : Fin (n₁ + n₂ + 1) → Fin (n₁ + n₂ + 1) → ℝ)
    (hW : ∀ u v, wedgeDigraph G₁ G₂ u v → 0 < W u v) :
    ConjectureADom (wedgeDigraph G₁ G₂) W := by
  exact @Cut.conjectureADom_glue n₁ n₂ (n₁ + n₂) (wedgeCut n₁ n₂) G₁ G₂ _ _
    (inferInstance : DecidableRel (wedgeDigraph G₁ G₂)) h₁ h₂ W hW
    (hA₁ _ fun _ _ h => hW _ _ ((wedgeCut n₁ n₂).edge_left h))
    (hA₂ _ fun _ _ h => hW _ _ ((wedgeCut n₁ n₂).edge_right h))

theorem conjectureA_wedge_of_dom (h₁ : ∀ v, ¬ G₁ v v) (h₂ : ∀ v, ¬ G₂ v v)
    (hA₁ : ∀ W, (∀ u v, G₁ u v → 0 < W u v) → ConjectureADom G₁ W)
    (hA₂ : ∀ W, (∀ u v, G₂ u v → 0 < W u v) → ConjectureADom G₂ W)
    (W : Fin (n₁ + n₂ + 1) → Fin (n₁ + n₂ + 1) → ℝ)
    (hW : ∀ u v, wedgeDigraph G₁ G₂ u v → 0 < W u v) :
    ConjectureA (wedgeDigraph G₁ G₂) W :=
  (conjectureADom_wedge h₁ h₂ hA₁ hA₂ W hW).toConjectureA

theorem conjectureB_wedge_of_dom (h₁ : ∀ v, ¬ G₁ v v) (h₂ : ∀ v, ¬ G₂ v v)
    (hA₁ : ∀ W, (∀ u v, G₁ u v → 0 < W u v) → ConjectureADom G₁ W)
    (hA₂ : ∀ W, (∀ u v, G₂ u v → 0 < W u v) → ConjectureADom G₂ W)
    (W : Fin (n₁ + n₂ + 1) → Fin (n₁ + n₂ + 1) → ℝ)
    (hW : ∀ u v, wedgeDigraph G₁ G₂ u v → 0 < W u v) :
    ConjectureB (wedgeDigraph G₁ G₂) W := by
  have hd := conjectureADom_wedge h₁ h₂ hA₁ hA₂ W hW
  exact (conjectureA_iff_conjectureB (Cut.treeSum_pos_of_dom hW hd)).mp hd.toConjectureA

theorem conjectureC_wedge_of_dom (h₁ : ∀ v, ¬ G₁ v v) (h₂ : ∀ v, ¬ G₂ v v)
    (hA₁ : ∀ W, (∀ u v, G₁ u v → 0 < W u v) → ConjectureADom G₁ W)
    (hA₂ : ∀ W, (∀ u v, G₂ u v → 0 < W u v) → ConjectureADom G₂ W)
    (W : Fin (n₁ + n₂ + 1) → Fin (n₁ + n₂ + 1) → ℝ)
    (hW : ∀ u v, wedgeDigraph G₁ G₂ u v → 0 < W u v)
    (d : Fin (n₁ + n₂ + 1) × Fin (n₁ + n₂ + 1) → ℝ) :
    ConjectureC (wedgeDigraph G₁ G₂) W d := by
  obtain ⟨θ, hθ, hB⟩ := conjectureB_wedge_of_dom h₁ h₂ hA₁ hA₂ W hW
  exact ⟨θ, hθ, hB d⟩

end Wedge

private theorem conjectures_of_dom [DecidableRel G] {W : Fin N → Fin N → ℝ}
    (hW : ∀ u v, G u v → 0 < W u v) (hd : ConjectureADom G W) :
    ConjectureADom G W ∧ ConjectureA G W ∧ ConjectureB G W ∧
      ∀ d, ConjectureC G W d := by
  have hA := hd.toConjectureA
  have hB := (conjectureA_iff_conjectureB (Cut.treeSum_pos_of_dom hW hd)).mp hA
  refine ⟨hd, hA, hB, fun d => ?_⟩
  obtain ⟨θ, hθ, hB⟩ := hB
  exact ⟨θ, hθ, hB d⟩

/-- Attaching a bidirected edge preserves the dominant mixture and all
three conjectures. -/
theorem conjectureA_bidirTree_induction {n : ℕ} {H : Fin (n + 1) → Fin (n + 1) → Prop}
    [DecidableRel H] (hH : ∀ v, ¬ H v v)
    (hDom : ∀ W, (∀ u v, H u v → 0 < W u v) → ConjectureADom H W)
    (W : Fin (n + 1 + 1) → Fin (n + 1 + 1) → ℝ)
    (hW : ∀ u v, wedgeDigraph H (completeDigraph 2) u v → 0 < W u v) :
    ConjectureADom (wedgeDigraph H (completeDigraph 2)) W ∧
      ConjectureA (wedgeDigraph H (completeDigraph 2)) W ∧
      ConjectureB (wedgeDigraph H (completeDigraph 2)) W ∧
      ∀ d, ConjectureC (wedgeDigraph H (completeDigraph 2)) W d :=
  conjectures_of_dom hW (conjectureADom_wedge hH (fun _ h => h rfl) hDom
    conjectureADom_twoState W hW)

/-- Attaching a bidirected cycle of any order at least three preserves the
dominant mixture and all three conjectures. -/
theorem conjectureA_cactus_step {n m : ℕ} {H : Fin (n + 1) → Fin (n + 1) → Prop}
    [DecidableRel H] (hm : 3 ≤ m + 1) (hH : ∀ v, ¬ H v v)
    (hDom : ∀ W, (∀ u v, H u v → 0 < W u v) → ConjectureADom H W)
    (W : Fin (n + m + 1) → Fin (n + m + 1) → ℝ)
    (hW : ∀ u v, wedgeDigraph H (bidirCycle (m + 1)) u v → 0 < W u v) :
    ConjectureADom (wedgeDigraph H (bidirCycle (m + 1))) W ∧
      ConjectureA (wedgeDigraph H (bidirCycle (m + 1))) W ∧
      ConjectureB (wedgeDigraph H (bidirCycle (m + 1))) W ∧
      ∀ d, ConjectureC (wedgeDigraph H (bidirCycle (m + 1))) W d :=
  conjectures_of_dom hW (conjectureADom_wedge hH (bidirCycle_loopless hm) hDom
    (conjectureADom_bidirCycle _ hm) W hW)

/-- Transport the vertex labels along a permutation. -/
def relabelDigraph (e : Equiv.Perm (Fin N)) (G : Fin N → Fin N → Prop) (u v : Fin N) : Prop :=
  G (e.symm u) (e.symm v)

instance [DecidableRel G] (e : Equiv.Perm (Fin N)) : DecidableRel (relabelDigraph e G) :=
  fun u v => inferInstanceAs (Decidable (G (e.symm u) (e.symm v)))

private theorem iterate_relabel (e : Equiv.Perm (Fin N)) (p : Fin N → Fin N) (k : ℕ) (v : Fin N) :
    ((fun u => e (p (e.symm u)))^[k]) v = e ((p^[k]) (e.symm v)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    simp

private def relabelTreeEquiv (e : Equiv.Perm (Fin N)) (r : Fin N) :
    RootedTree G (e.symm r) ≃ RootedTree (relabelDigraph e G) r where
  toFun T :=
    ⟨fun u => e (T.parent (e.symm u)), by simp [T.root_fixed],
      fun u hu => by simpa [relabelDigraph] using T.valid_edge (e.symm u) (e.symm.injective.ne hu),
      fun u => by simp [iterate_relabel, T.reaches_root]⟩
  invFun T :=
    ⟨fun u => e.symm (T.parent (e u)), by simp [T.root_fixed],
      fun u hu => by
        have h := T.valid_edge (e u) (fun he => hu (e.injective (he.trans (e.apply_symm_apply r).symm)))
        simpa [relabelDigraph] using h,
      fun u => (iterate_relabel e.symm T.parent N u).trans
        (congrArg e.symm (T.reaches_root (e u)))⟩
  left_inv T := RootedTree.ext (by funext u; simp)
  right_inv T := RootedTree.ext (by funext u; simp)

private theorem relabelTree_usesEdge (e : Equiv.Perm (Fin N)) {r : Fin N}
    (T : RootedTree G (e.symm r)) (u v : Fin N) :
    ((relabelTreeEquiv e r) T).usesEdge (u, v) = T.usesEdge (e.symm u, e.symm v) := by
  simp only [RootedTree.usesEdge, relabelTreeEquiv, Equiv.coe_fn_mk, e.symm.injective.ne_iff]
  congr 1
  rw [← e.eq_symm_apply]

private theorem relabelTree_weight (e : Equiv.Perm (Fin N)) {r : Fin N}
    (T : RootedTree G (e.symm r)) (W : Fin N → Fin N → ℝ) :
    treeWeight W ((relabelTreeEquiv e r) T) = treeWeight (fun u v => W (e u) (e v)) T := by
  unfold treeWeight
  refine Finset.prod_equiv e.symm (fun u => ?_) (fun u _ => ?_)
  · simp [e.symm.injective.ne_iff]
  · simp [relabelTreeEquiv]

private def relabelFamily (e : Equiv.Perm (Fin N)) (α : TreeFamily G) :
    TreeFamily (relabelDigraph e G) := fun r => relabelTreeEquiv e r (α (e.symm r))

private theorem relabelFamily_dominant (e : Equiv.Perm (Fin N)) {α : TreeFamily G}
    (h : IsDominant G α) : IsDominant (relabelDigraph e G) (relabelFamily e α) := by
  obtain ⟨W, hp, hm⟩ := h
  refine ⟨fun u v => W (e.symm u) (e.symm v), fun u v => hp (e.symm u) (e.symm v), ?_⟩
  intro r T hT
  obtain ⟨U, rfl⟩ := (relabelTreeEquiv e r).surjective T
  have hne : U ≠ α (e.symm r) := fun h => hT (congrArg (relabelTreeEquiv e r) h)
  simpa [relabelFamily, relabelTree_weight] using hm (e.symm r) U hne

private theorem conjectureADom_relabel [DecidableRel G] (e : Equiv.Perm (Fin N))
    (W : Fin N → Fin N → ℝ) (h : ConjectureADom G (fun u v => W (e u) (e v))) :
    ConjectureADom (relabelDigraph e G) W := by
  obtain ⟨θ, hn, hs, ht, hm⟩ := h
  refine conjectureADom_of_mixture (relabelFamily e) θ hn ht (fun α hα => ?_) ?_
  · exact relabelFamily_dominant e (Classical.byContradiction fun h => hα (hs α h))
  · rintro r ⟨u, v⟩
    have hP : P_mat (relabelDigraph e G) W r (u, v) =
        P_mat G (fun u v => W (e u) (e v)) (e.symm r) (e.symm u, e.symm v) := by
      unfold P_mat treeSum
      rw [← (relabelTreeEquiv (G := G) e r).sum_comp,
        ← (relabelTreeEquiv (G := G) e r).sum_comp]
      simp only [relabelTree_usesEdge, relabelTree_weight]
    rw [hP, hm]
    simp only [M_mat, relabelFamily, relabelTree_usesEdge]

/-- Bidirected graphs formed from singleton, edge, and cycle blocks by
cut-vertex gluing and arbitrary changes of labels. -/
inductive BuiltFromCactusBlocks : {N : ℕ} → (Fin N → Fin N → Prop) → Prop
  | singleton : BuiltFromCactusBlocks (completeDigraph 1)
  | edge : BuiltFromCactusBlocks (completeDigraph 2)
  | cycle (N : ℕ) (hN : 3 ≤ N) : BuiltFromCactusBlocks (bidirCycle N)
  | wedge {a b : ℕ} {G₁ : Fin (a + 1) → Fin (a + 1) → Prop}
      {G₂ : Fin (b + 1) → Fin (b + 1) → Prop} :
      BuiltFromCactusBlocks G₁ → BuiltFromCactusBlocks G₂ →
      BuiltFromCactusBlocks (wedgeDigraph G₁ G₂)
  | relabel {N : ℕ} {G : Fin N → Fin N → Prop} (e : Equiv.Perm (Fin N)) :
      BuiltFromCactusBlocks G → BuiltFromCactusBlocks (relabelDigraph e G)

private theorem BuiltFromCactusBlocks.loopless (h : BuiltFromCactusBlocks G) :
    ∀ v, ¬ G v v := by
  induction h with
  | singleton | edge => exact fun _ h => h rfl
  | cycle _ hN => exact bidirCycle_loopless hN
  | wedge _ _ h₁ h₂ => exact wedgeDigraph_loopless h₁ h₂
  | relabel e _ ih => exact fun v => ih (e.symm v)

private theorem conjectureADom_singleton (W : Fin 1 → Fin 1 → ℝ)
    (hW : ∀ u v, completeDigraph 1 u v → 0 < W u v) :
    ConjectureADom (completeDigraph 1) W := by
  let α : TreeFamily (completeDigraph 1) := fun r =>
    ⟨id, rfl, fun u hu => (hu (Subsingleton.elim u r)).elim,
      fun u => Subsingleton.elim _ _⟩
  exact conjectureADom_of_uniqueTrees α (fun _ _ => RootedTree.ext (Subsingleton.elim _ _)) W hW

private theorem conjectureADom_changeInstance {d₁ d₂ : DecidableRel G}
    {W : Fin N → Fin N → ℝ} (h : @ConjectureADom N G d₁ W) :
    @ConjectureADom N G d₂ W :=
  (Subsingleton.elim d₁ d₂) ▸ h

/-- Every finite construction with cactus blocks satisfies the dominant
mixture property at positive rates. -/
theorem conjectureADom_of_cactus_blocks (h : BuiltFromCactusBlocks G) :
    ∀ [DecidableRel G] (W : Fin N → Fin N → ℝ), (∀ u v, G u v → 0 < W u v) →
      ConjectureADom G W := by
  induction h with
  | singleton =>
    intro _ W hW
    exact conjectureADom_changeInstance (conjectureADom_singleton W hW)
  | edge =>
    intro _ W hW
    exact conjectureADom_changeInstance (conjectureADom_twoState W hW)
  | cycle N hN =>
    intro _ W hW
    exact conjectureADom_changeInstance (conjectureADom_bidirCycle N hN W hW)
  | @wedge a b G₁ G₂ h₁ h₂ ih₁ ih₂ =>
    intro _ W hW
    let : DecidableRel G₁ := fun _ _ => Classical.propDecidable _
    let : DecidableRel G₂ := fun _ _ => Classical.propDecidable _
    exact conjectureADom_changeInstance
      (conjectureADom_wedge h₁.loopless h₂.loopless ih₁ ih₂ W hW)
  | @relabel N G e _ ih =>
    intro _ W hW
    let : DecidableRel G := fun _ _ => Classical.propDecidable _
    exact conjectureADom_changeInstance (conjectureADom_relabel e W
      (ih _ fun u v h => hW (e u) (e v) (by simpa [relabelDigraph])))

/-- All three conjectures hold on any strongly connected spanning subgraph of
a graph formed from bidirected cactus blocks. -/
theorem conjectures_cactus_spanning_subgraph (h : BuiltFromCactusBlocks G) [DecidableRel G]
    (H : Fin N → Fin N → Prop) [DecidableRel H] (hSub : ∀ u v, H u v → G u v)
    (hConn : ∀ u v, Relation.ReflTransGen H u v)
    (W : Fin N → Fin N → ℝ) (hW : ∀ u v, H u v → 0 < W u v) :
    ConjectureA H W ∧ ConjectureB H W ∧ ∀ d, ConjectureC H W d := by
  have hTree := trees_of_strongly_connected hConn
  have hA := conjectureA_of_spanning_supergraph hSub hTree
    (fun V hV => (conjectureADom_of_cactus_blocks h V hV).toConjectureA) W hW
  have hSum (r : Fin N) : 0 < treeSum H W r := by
    obtain ⟨T⟩ := hTree r
    exact Finset.sum_pos (fun U _ => treeWeight_pos hW U) ⟨T, Finset.mem_univ _⟩
  have hB := (conjectureA_iff_conjectureB hSum).mp hA
  exact ⟨hA, hB, fun d => by obtain ⟨θ, hθ, hm⟩ := hB; exact ⟨θ, hθ, hm d⟩⟩

end

end FancherHorowitz
