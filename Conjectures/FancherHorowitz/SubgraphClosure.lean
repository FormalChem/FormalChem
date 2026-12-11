import Conjectures.FancherHorowitz.Defs
import Conjectures.FancherHorowitz.GeneralTheorems

open scoped BigOperators

namespace FancherHorowitz

noncomputable section

private theorem real_prod_pos {ι : Type} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 < f i) : 0 < ∏ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi]
    exact mul_pos (hf i (Finset.mem_insert_self _ _))
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))


variable {N : ℕ} {H G : Fin N → Fin N → Prop}

/-- Regard an H-tree as a G-tree along the spanning inclusion. -/
private def includeTree (hSub : ∀ u v, H u v → G u v) (r : Fin N) :
    RootedTree H r ↪ RootedTree G r where
  toFun t := ⟨t.parent, t.root_fixed, fun v hv => hSub _ _ (t.valid_edge v hv), t.reaches_root⟩
  inj' := fun _ _ h => RootedTree.ext (congrArg (RootedTree.parent : RootedTree G r → _) h)

private def includeFamily (hSub : ∀ u v, H u v → G u v) :
    TreeFamily H ↪ TreeFamily G where
  toFun α r := includeTree hSub r (α r)
  inj' := fun _ _ h => funext fun r => (includeTree hSub r).injective (congrFun h r)

private theorem includeFamily_multiset (hSub : ∀ u v, H u v → G u v) (α : TreeFamily H) :
    edgeMultiset (includeFamily hSub α) = edgeMultiset α := rfl

private theorem includeFamily_unique (hSub : ∀ u v, H u v → G u v) (α : TreeFamily H)
    (h : IsUniquelyConstructable G (includeFamily hSub α)) :
    IsUniquelyConstructable H α := by
  intro β hβ
  apply (includeFamily hSub).injective
  exact h (includeFamily hSub β) (by simpa only [includeFamily_multiset] using hβ)

private theorem exists_includeFamily (hSub : ∀ u v, H u v → G u v) (α : TreeFamily G)
    (h : ∀ r v, v ≠ r → H v ((α r).parent v)) :
    ∃ β : TreeFamily H, includeFamily hSub β = α :=
  ⟨fun r => ⟨(α r).parent, (α r).root_fixed, h r, (α r).reaches_root⟩, rfl⟩

private def extendRates [DecidableRel H] (W : Fin N → Fin N → ℝ) (ε : ℝ) :
    Fin N → Fin N → ℝ := fun u v => if H u v then W u v else ε

private theorem extendRates_pos [DecidableRel H] {W : Fin N → Fin N → ℝ}
    (hW : ∀ u v, H u v → 0 < W u v) {ε : ℝ} (hε : 0 < ε) (u v : Fin N) :
    0 < extendRates (H := H) W ε u v := by
  unfold extendRates
  split
  · exact hW _ _ ‹_›
  · exact hε

private theorem treeWeight_pos_of_rates {W : Fin N → Fin N → ℝ}
    (hW : ∀ u v, H u v → 0 < W u v) {r : Fin N} (T : RootedTree H r) :
    0 < treeWeight W T :=
  real_prod_pos _ _ fun _ hv => hW _ _ (T.valid_edge _ (Finset.mem_erase.mp hv).1)

private theorem treeSum_pos_of_tree [DecidableRel H] {W : Fin N → Fin N → ℝ}
    (hW : ∀ u v, H u v → 0 < W u v) {r : Fin N} (hr : Nonempty (RootedTree H r)) :
    0 < treeSum H W r :=
  Finset.sum_pos (fun T _ => treeWeight_pos_of_rates hW T)
    ⟨hr.some, Finset.mem_univ _⟩

private theorem tree_exists_of_treeSum [DecidableRel H] {W : Fin N → Fin N → ℝ}
    {r : Fin N} (hr : 0 < treeSum H W r) : Nonempty (RootedTree H r) := by
  by_contra! h
  let _ : IsEmpty (RootedTree H r) := h
  simp [treeSum] at hr

private theorem extend_zero_sum [DecidableRel H] [DecidableRel G]
    (hSub : ∀ u v, H u v → G u v) (W : Fin N → Fin N → ℝ) (r : Fin N)
    (f : (Fin N → Fin N) → ℝ) :
    (∑ t : RootedTree G r, treeWeight (extendRates (H := H) W 0) t * f t.parent) =
      ∑ t : RootedTree H r, treeWeight W t * f t.parent := by
  classical
  let E := includeTree hSub r
  have heq : (∑ t ∈ Finset.univ.map E,
      treeWeight (extendRates (H := H) W 0) t * f t.parent) =
      ∑ t : RootedTree H r, treeWeight W t * f t.parent := by
    rw [Finset.sum_map]
    apply Finset.sum_congr rfl
    intro t _
    change treeWeight (extendRates (H := H) W 0) (E t) * f t.parent =
      treeWeight W (E t) * f t.parent
    congr 1
    apply Finset.prod_congr rfl
    intro v hv
    exact ite_eq_left (t.valid_edge v (Finset.mem_erase.mp hv).1)
  rw [← heq]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro t _ ht
  have hb : ¬ ∀ v, v ≠ r → H v (t.parent v) := by
    intro h
    exact ht (Finset.mem_map.mpr
      ⟨⟨t.parent, t.root_fixed, h, t.reaches_root⟩, Finset.mem_univ _, rfl⟩)
  push Not at hb
  obtain ⟨v, hv, hv'⟩ := hb
  have hz : treeWeight (extendRates (H := H) W 0) t = 0 :=
    Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hv, Finset.mem_univ _⟩) (ite_eq_right hv')
  rw [hz, zero_mul]

private theorem extend_zero_treeSum [DecidableRel H] [DecidableRel G]
    (hSub : ∀ u v, H u v → G u v) (W : Fin N → Fin N → ℝ) (r : Fin N) :
    treeSum G (extendRates (H := H) W 0) r = treeSum H W r := by
  simpa only [treeSum, mul_one] using extend_zero_sum hSub W r (fun _ => 1)

private theorem extend_zero_P [DecidableRel H] [DecidableRel G]
    (hSub : ∀ u v, H u v → G u v) (W : Fin N → Fin N → ℝ) (r : Fin N)
    (e : Fin N × Fin N) :
    P_mat G (extendRates (H := H) W 0) r e = P_mat H W r e := by
  unfold P_mat
  rw [extend_zero_treeSum hSub]
  congr 1
  simpa only [RootedTree.usesEdge, decide_eq_true_eq, mul_ite, mul_one, mul_zero] using
    extend_zero_sum hSub W r (fun p => if decide (e.1 ≠ r ∧ p e.1 = e.2) then 1 else 0)

/-- An epsilon-delta limit from the right, stated using the real ordered field. -/
private def RightLimit (f : ℝ → ℝ) (a : ℝ) : Prop :=
  ∀ δ > 0, ∃ η > 0, ∀ ε, 0 < ε → ε < η → |f ε - a| < δ

private theorem RightLimit.const (a : ℝ) : RightLimit (fun _ => a) a := by
  intro δ hδ
  exact ⟨1, zero_lt_one, fun _ _ _ => by simpa using hδ⟩

private theorem RightLimit.id : RightLimit (fun ε => ε) 0 := by
  intro δ hδ
  exact ⟨δ, hδ, fun ε hε he => by simpa [abs_of_pos hε] using he⟩

private theorem RightLimit.add {f g : ℝ → ℝ} {a b : ℝ}
    (hf : RightLimit f a) (hg : RightLimit g b) :
    RightLimit (fun ε => f ε + g ε) (a + b) := by
  intro δ hδ
  obtain ⟨ηf, hfpos, hηf⟩ := hf (δ / 2) (by linarith)
  obtain ⟨ηg, hgpos, hηg⟩ := hg (δ / 2) (by linarith)
  refine ⟨min ηf ηg, lt_min hfpos hgpos, fun ε he hε => ?_⟩
  have h1 := hηf ε he (hε.trans_le (min_le_left _ _))
  have h2 := hηg ε he (hε.trans_le (min_le_right _ _))
  have heq : f ε + g ε - (a + b) = (f ε - a) + (g ε - b) := by ring
  rw [heq]
  exact (abs_add_le _ _).trans_lt (by linarith)

private theorem RightLimit.mul {f g : ℝ → ℝ} {a b : ℝ}
    (hf : RightLimit f a) (hg : RightLimit g b) :
    RightLimit (fun ε => f ε * g ε) (a * b) := by
  intro δ hδ
  let K := |a| + |b| + 1
  have hK : 0 < K := by dsimp [K]; linarith [abs_nonneg a, abs_nonneg b]
  let d := δ / (2 * K)
  have hd : 0 < d := div_pos hδ (by linarith)
  obtain ⟨ηf, hfpos, hηf⟩ := hf d hd
  obtain ⟨ηg, hgpos, hηg⟩ := hg (min 1 d) (lt_min zero_lt_one hd)
  refine ⟨min ηf ηg, lt_min hfpos hgpos, fun ε he hε => ?_⟩
  have h1 := hηf ε he (hε.trans_le (min_le_left _ _))
  have h2 := hηg ε he (hε.trans_le (min_le_right _ _))
  have hab : |g ε| ≤ K := calc
    _ = |(g ε - b) + b| := by rw [sub_add_cancel]
    _ ≤ |g ε - b| + |b| := abs_add_le _ _
    _ ≤ K := by
      have := h2.trans_le (min_le_left _ _)
      dsimp [K]
      linarith [abs_nonneg a]
  have hac : |a| ≤ K := by dsimp [K]; linarith [abs_nonneg b]
  have hδ' : d * K = δ / 2 := by
    dsimp [d]
    calc
      _ = (δ / 2) / K * K := by rw [div_div]
      _ = δ / 2 := div_mul_cancel₀ _ hK.ne'
  have heq : f ε * g ε - a * b = (f ε - a) * g ε + a * (g ε - b) := by ring
  rw [heq]
  apply (abs_add_le _ _).trans_lt
  rw [abs_mul, abs_mul]
  have hfirst := (mul_le_mul_of_nonneg_left hab (abs_nonneg (f ε - a))).trans_lt
    (mul_lt_mul_of_pos_right h1 hK)
  have hsecond := (mul_le_mul_of_nonneg_right hac (abs_nonneg (g ε - b))).trans_lt
    (mul_lt_mul_of_pos_left (h2.trans_le (min_le_right _ _)) hK)
  rw [hδ'] at hfirst
  rw [mul_comm K d, hδ'] at hsecond
  linarith

private theorem RightLimit.inv {f : ℝ → ℝ} {a : ℝ} (hf : RightLimit f a)
    (ha : 0 < a) : RightLimit (fun ε => (f ε)⁻¹) a⁻¹ := by
  intro δ hδ
  have ha2 : 0 < a / 2 := by linarith
  have hp : 0 < δ * (a / 2 * a) := mul_pos hδ (mul_pos ha2 ha)
  obtain ⟨η, hη, hclose⟩ := hf (min (a / 2) (δ * (a / 2 * a))) (lt_min ha2 hp)
  refine ⟨η, hη, fun ε he hε => ?_⟩
  have hc := hclose ε he hε
  have ht := abs_lt.mp (hc.trans_le (min_le_left _ _))
  have hl : a / 2 < f ε := by linarith [ht.1]
  have hfpos := ha2.trans hl
  have hident : (f ε)⁻¹ - a⁻¹ = (a - f ε) / (f ε * a) := by
    apply (eq_div_iff (mul_ne_zero hfpos.ne' ha.ne')).2
    rw [sub_mul]
    congr 1
    · rw [← mul_assoc, inv_mul_cancel₀ hfpos.ne', one_mul]
    · rw [mul_comm (f ε), ← mul_assoc, inv_mul_cancel₀ ha.ne', one_mul]
  rw [hident, abs_div, abs_of_pos (mul_pos hfpos ha), abs_sub_comm]
  apply (div_lt_iff₀ (mul_pos hfpos ha)).2
  exact (hc.trans_le (min_le_right _ _)).trans
    (mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right hl ha) hδ)

private theorem RightLimit.sum {ι : Type} (s : Finset ι) (f : ι → ℝ → ℝ) (a : ι → ℝ)
    (h : ∀ i ∈ s, RightLimit (f i) (a i)) :
    RightLimit (fun ε => ∑ i ∈ s, f i ε) (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using RightLimit.const 0
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

private theorem RightLimit.prod {ι : Type} (s : Finset ι) (f : ι → ℝ → ℝ) (a : ι → ℝ)
    (h : ∀ i ∈ s, RightLimit (f i) (a i)) :
    RightLimit (fun ε => ∏ i ∈ s, f i ε) (∏ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using RightLimit.const 1
  | insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).mul
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

private theorem treeWeight_limit [DecidableRel H] (W : Fin N → Fin N → ℝ)
    {r : Fin N} (T : RootedTree G r) :
    RightLimit (fun ε => treeWeight (extendRates (H := H) W ε) T)
      (treeWeight (extendRates (H := H) W 0) T) := by
  apply RightLimit.prod
  intro v _
  by_cases h : H v (T.parent v)
  · simpa only [extendRates, ite_eq_left h] using RightLimit.const (W v (T.parent v))
  · simpa only [extendRates, ite_eq_right h] using RightLimit.id

private theorem spanning_P_limit [DecidableRel H] [DecidableRel G]
    (hSub : ∀ u v, H u v → G u v) {W : Fin N → Fin N → ℝ}
    (hSum : ∀ r, 0 < treeSum H W r) (r : Fin N) (e : Fin N × Fin N) :
    RightLimit (fun ε => P_mat G (extendRates (H := H) W ε) r e) (P_mat H W r e) := by
  rw [← extend_zero_P hSub]
  unfold P_mat
  simp only [div_eq_mul_inv]
  apply RightLimit.mul
  · apply RightLimit.sum
    intro t _
    cases he : t.usesEdge e
    · simpa only [he, Bool.false_eq_true, ite_false] using RightLimit.const 0
    · simpa only [he, ite_true] using treeWeight_limit (H := H) W t
  · apply RightLimit.inv
    · exact RightLimit.sum _ _ _ fun t _ => treeWeight_limit (H := H) W t
    · rw [extend_zero_treeSum hSub]
      exact hSum r

/-- Evaluation of a linear functional with coefficients indexed by root and edge. -/
def incidenceFunctional (c : Fin N → Fin N × Fin N → ℝ)
    (X : Fin N → Fin N × Fin N → ℝ) : ℝ :=
  ∑ r, ∑ e, c r e * X r e

private theorem M_mat_range (α : TreeFamily G) (r : Fin N) (e : Fin N × Fin N) :
    0 ≤ M_mat α r e ∧ M_mat α r e ≤ 1 := by
  unfold M_mat
  split <;> norm_num

private theorem M_mat_zero_of_not_edge {r : Fin N} (α : TreeFamily H)
    (e : Fin N × Fin N) (he : ¬ H e.1 e.2) : M_mat α r e = 0 := by
  unfold M_mat
  split
  · rename_i hm
    obtain ⟨hr, hp⟩ := of_decide_eq_true hm
    exact (he (hp ▸ (α r).valid_edge _ hr)).elim
  · rfl

private theorem P_mat_zero_of_not_edge [DecidableRel H] (W : Fin N → Fin N → ℝ)
    (r : Fin N) (e : Fin N × Fin N) (he : ¬ H e.1 e.2) : P_mat H W r e = 0 := by
  have hu (t : RootedTree H r) : t.usesEdge e = false := by
    apply Bool.eq_false_iff.mpr
    intro ht
    obtain ⟨hr, hp⟩ := of_decide_eq_true ht
    exact he (hp ▸ t.valid_edge _ hr)
  simp [P_mat, hu]

private theorem functional_bound_of_conjectureA [DecidableRel G] {W : Fin N → Fin N → ℝ}
    (hA : ConjectureA G W) (c : Fin N → Fin N × Fin N → ℝ) (B : ℝ)
    (hB : ∀ α : TreeFamily G, IsUniquelyConstructable G α →
      incidenceFunctional c (M_mat α) ≤ B) :
    incidenceFunctional c (P_mat G W) ≤ B := by
  obtain ⟨θ, ⟨hn, hs, htotal⟩, hP⟩ := hA
  have heq : incidenceFunctional c (P_mat G W) =
      ∑ α, θ α * incidenceFunctional c (M_mat α) := by
    unfold incidenceFunctional
    simp only [hP, Finset.mul_sum]
    simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin N × Fin N)))
      (t := (Finset.univ : Finset (TreeFamily G)))]
    rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin N)))]
    apply Finset.sum_congr rfl
    intro α _
    apply Finset.sum_congr rfl
    intro r _
    apply Finset.sum_congr rfl
    intro e _
    ring
  rw [heq, ← one_mul B, ← htotal, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro α _
  by_cases h : IsUniquelyConstructable G α
  · exact mul_le_mul_of_nonneg_left (hB α h) (hn α)
  · simp [hs α h]

/-- A strict separator on a spanning subgraph lifts to positive rates on the supergraph. -/
theorem not_conjectureA_of_subgraph_witness [DecidableRel H] [DecidableRel G]
    (hSub : ∀ u v, H u v → G u v)
    (W : Fin N → Fin N → ℝ) (hW : ∀ u v, H u v → 0 < W u v)
    (hSum : ∀ r, 0 < treeSum H W r)
    (c : Fin N → Fin N × Fin N → ℝ) (B : ℝ)
    (hStrict : B < incidenceFunctional c (P_mat H W))
    (hBound : ∀ α : TreeFamily H, IsUniquelyConstructable H α →
      incidenceFunctional c (M_mat α) ≤ B) :
    ∃ W' : Fin N → Fin N → ℝ, (∀ u v, G u v → 0 < W' u v) ∧
      (∀ r, 0 < treeSum G W' r) ∧ ¬ConjectureA G W' ∧ ¬ConjectureB G W' := by
  classical
  let A := ∑ r, ∑ e, |c r e|
  let C := A + |B| + 1
  let penalty (r : Fin N) (e : Fin N × Fin N) := c r e - if H e.1 e.2 then 0 else C
  have hC : 0 ≤ C := by
    have hA : 0 ≤ A := Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => abs_nonneg _
    dsimp [C]
    linarith [abs_nonneg B]
  have hpen (X : Fin N → Fin N × Fin N → ℝ) :
      incidenceFunctional penalty X =
        incidenceFunctional c X - ∑ r, ∑ e, (if H e.1 e.2 then 0 else C) * X r e := by
    simp only [incidenceFunctional, penalty, sub_mul, Finset.sum_sub_distrib]
  have hpenH : incidenceFunctional penalty (P_mat H W) = incidenceFunctional c (P_mat H W) := by
    rw [hpen]
    have hz (r : Fin N) (e : Fin N × Fin N) :
        (if H e.1 e.2 then 0 else C) * P_mat H W r e = 0 := by
      split
      · exact zero_mul _
      · rw [P_mat_zero_of_not_edge W r e ‹_›, mul_zero]
    simp [hz]
  have hpenBound (α : TreeFamily G) (hα : IsUniquelyConstructable G α) :
      incidenceFunctional penalty (M_mat α) ≤ B := by
    rw [hpen]
    by_cases hgood : ∀ r v, v ≠ r → H v ((α r).parent v)
    · obtain ⟨β, rfl⟩ := exists_includeFamily hSub α hgood
      have hz (r : Fin N) (e : Fin N × Fin N) :
          (if H e.1 e.2 then 0 else C) * M_mat β r e = 0 := by
        split
        · exact zero_mul _
        · rw [M_mat_zero_of_not_edge β e ‹_›, mul_zero]
      change incidenceFunctional c (M_mat β) - _ ≤ B
      simpa only [show M_mat (includeFamily hSub β) = M_mat β from rfl, hz,
        Finset.sum_const_zero, sub_zero] using hBound β (includeFamily_unique hSub β hα)
    · push Not at hgood
      obtain ⟨r, v, hv, he⟩ := hgood
      let edge := (v, (α r).parent v)
      have hA : incidenceFunctional c (M_mat α) ≤ A := by
        apply Finset.sum_le_sum
        intro r _
        apply Finset.sum_le_sum
        intro e _
        exact (mul_le_mul_of_nonneg_right (le_abs_self _) (M_mat_range α r e).1).trans
          (by simpa using mul_le_mul_of_nonneg_left (M_mat_range α r e).2 (abs_nonneg (c r e)))
      have hnon (r : Fin N) (e : Fin N × Fin N) :
          0 ≤ (if H e.1 e.2 then 0 else C) * M_mat α r e :=
        mul_nonneg (by split <;> simp [hC]) (M_mat_range α r e).1
      have hused : M_mat α r edge = 1 := by simp [M_mat, RootedTree.usesEdge, edge, hv]
      have hforce : C ≤ ∑ r, ∑ e, (if H e.1 e.2 then 0 else C) * M_mat α r e := by
        calc
          C = (if H edge.1 edge.2 then 0 else C) * M_mat α r edge := by
            rw [hused, mul_one, ite_eq_right he]
          _ ≤ ∑ e, (if H e.1 e.2 then 0 else C) * M_mat α r e :=
            Finset.single_le_sum (fun e _ => hnon r e) (Finset.mem_univ edge)
          _ ≤ _ := Finset.single_le_sum
            (fun k _ => Finset.sum_nonneg fun e _ => hnon k e) (Finset.mem_univ r)
      dsimp [C] at hforce
      linarith [neg_abs_le B]
  have hl : RightLimit
      (fun ε => incidenceFunctional penalty (P_mat G (extendRates (H := H) W ε)))
      (incidenceFunctional penalty (P_mat H W)) := by
    apply RightLimit.sum
    intro r _
    apply RightLimit.sum
    intro e _
    exact (RightLimit.const (penalty r e)).mul (spanning_P_limit hSub hSum r e)
  have hpos : 0 < incidenceFunctional penalty (P_mat H W) - B := by
    rw [hpenH]
    exact sub_pos.mpr hStrict
  obtain ⟨η, hη, hclose⟩ := hl _ hpos
  let ε := η / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  let W' := extendRates (H := H) W ε
  have hstrict' : B < incidenceFunctional penalty (P_mat G W') := by
    have hh := abs_lt.mp (hclose ε hε (by dsimp [ε]; linarith))
    dsimp [W']
    linarith [hh.1]
  have hsum' (r : Fin N) : 0 < treeSum G W' r :=
    treeSum_pos_of_tree (fun u v _ => extendRates_pos hW hε u v)
      ⟨includeTree hSub r (tree_exists_of_treeSum (hSum r)).some⟩
  have hn : ¬ ConjectureA G W' := fun ha =>
    (not_le_of_gt hstrict') (functional_bound_of_conjectureA ha penalty B hpenBound)
  exact ⟨W', fun u v _ => extendRates_pos hW hε u v, hsum', hn,
    fun hb => hn ((conjectureA_iff_conjectureB hsum').mpr hb)⟩


local instance sumFintype (A B : Type) [Fintype A] [Fintype B] : Fintype (A ⊕ B) := by
  classical
  refine ⟨(Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩) ∪
    (Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩), ?_⟩
  intro a
  cases a with
  | inl a => exact Finset.mem_union_left _ (Finset.mem_map.mpr ⟨a, Finset.mem_univ _, rfl⟩)
  | inr b => exact Finset.mem_union_right _ (Finset.mem_map.mpr ⟨b, Finset.mem_univ _, rfl⟩)

/-- A finite collection of lower and upper bounds has a common point when
every lower bound is below every upper bound. -/
private theorem exists_between_bounds {J : Type} [Fintype J]
    (a l u : J → ℝ) (h : ∀ j k, a j < 0 → 0 < a k → l j ≤ u k) :
    ∃ x, (∀ j, a j < 0 → l j ≤ x) ∧ (∀ k, 0 < a k → x ≤ u k) := by
  classical
  let lows := Finset.univ.filter fun j => a j < 0
  let highs := Finset.univ.filter fun j => 0 < a j
  by_cases hl : lows.Nonempty
  · obtain ⟨j, hj, hmax⟩ := lows.exists_max_image l hl
    exact ⟨l j, fun i hi => hmax i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩),
      fun k hk => h j k (Finset.mem_filter.mp hj).2 hk⟩
  · by_cases hu : highs.Nonempty
    · obtain ⟨k, _, hmin⟩ := highs.exists_min_image u hu
      exact ⟨u k, fun j hj => (hl ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩).elim,
        fun i hi => hmin i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)⟩
    · exact ⟨0, fun j hj => (hl ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩).elim,
        fun k hk => (hu ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩⟩).elim⟩

/-- Closure of a finitely specified system under limits of its right-hand sides.
Eliminating one coordinate gives the zero-coefficient rows and the pairwise
comparisons between lower and upper bounds. -/
private theorem finiteSystem_limit {I : Type} (s : Finset I) :
    ∀ (J : Type) [Fintype J] (a : J → I → ℝ) (b : J → ℝ) (f : J → ℝ → ℝ),
      (∀ j, RightLimit (f j) (b j)) →
      (∃ η > 0, ∀ ε, 0 < ε → ε < η →
        ∃ x : I → ℝ, ∀ j, (∑ i ∈ s, a j i * x i) ≤ f j ε) →
      ∃ x : I → ℝ, ∀ j, (∑ i ∈ s, a j i * x i) ≤ b j := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro J _ a b f hf happ
    obtain ⟨η, hη, happ⟩ := happ
    refine ⟨fun _ => 0, fun j => ?_⟩
    simp only [Finset.sum_empty]
    by_contra! h
    obtain ⟨ν, hν, hcl⟩ := hf j (-b j) (by linarith)
    let ε := min η ν / 2
    have hε : 0 < ε := div_pos (lt_min hη hν) (by norm_num)
    have hle : ε < min η ν := by dsimp [ε]; linarith [lt_min hη hν]
    obtain ⟨x, hx⟩ := happ ε hε (hle.trans_le (min_le_left _ _))
    have hu := (abs_lt.mp (hcl ε hε (hle.trans_le (min_le_right _ _)))).2
    simp only [Finset.sum_empty] at hx
    linarith [hx j]
  | @insert i s hi ih =>
    intro J _ a b f hf happ
    let A (j : J) := a j i
    let keep : J ⊕ (J × J) → Prop
      | Sum.inl j => A j = 0
      | Sum.inr (j, k) => A j < 0 ∧ 0 < A k
    let row (q : J ⊕ (J × J)) (v : I) := if keep q then
      match q with
      | Sum.inl j => a j v
      | Sum.inr (j, k) => A k * a j v + (-A j) * a k v
      else 0
    let rhs (g : J → ℝ) (q : J ⊕ (J × J)) := if keep q then
      match q with
      | Sum.inl j => g j
      | Sum.inr (j, k) => A k * g j + (-A j) * g k
      else 0
    have hlim (q : J ⊕ (J × J)) :
        RightLimit (fun ε => rhs (fun j => f j ε) q) (rhs b q) := by
      by_cases hh : keep q
      · rcases q with j | ⟨j, k⟩
        · simpa only [rhs, ite_eq_left hh] using hf j
        · simpa only [rhs, ite_eq_left hh] using
            ((RightLimit.const (A k)).mul (hf j)).add ((RightLimit.const (-A j)).mul (hf k))
      · simpa only [rhs, ite_eq_right hh] using RightLimit.const 0
    have hrow (j k : J) (x : I → ℝ) :
        (∑ v ∈ s, (A k * a j v + (-A j) * a k v) * x v) =
        A k * (∑ v ∈ s, a j v * x v) + (-A j) * (∑ v ∈ s, a k v * x v) := by
      simp only [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
    obtain ⟨η, hη, happrox⟩ := happ
    have hsub : ∃ ν > 0, ∀ ε, 0 < ε → ε < ν →
        ∃ x : I → ℝ, ∀ q, (∑ v ∈ s, row q v * x v) ≤ rhs (fun j => f j ε) q := by
      refine ⟨η, hη, fun ε hε hε' => ?_⟩
      obtain ⟨x, hx⟩ := happrox ε hε hε'
      simp only [Finset.sum_insert hi] at hx
      refine ⟨x, fun q => ?_⟩
      by_cases hq : keep q
      · rcases q with j | ⟨j, k⟩
        · have h0 : a j i = 0 := hq
          simpa only [row, rhs, ite_eq_left hq, h0, zero_mul, zero_add] using hx j
        · have hj : A j < 0 := hq.1
          have hk : 0 < A k := hq.2
          have hj' := mul_le_mul_of_nonneg_left (hx j) hk.le
          have hk' := mul_le_mul_of_nonneg_left (hx k) (neg_nonneg.mpr hj.le)
          simp only [row, rhs, ite_eq_left hq, hrow]
          have he : A k * (a j i * x i) + (-A j) * (a k i * x i) = 0 := by dsimp [A]; ring
          rw [mul_add] at hj' hk'
          linarith only [hj', hk', he]
      · simp [row, rhs, hq]
    obtain ⟨x, hx⟩ := ih _ row (rhs b) (fun q ε => rhs (fun j => f j ε) q) hlim hsub
    let t (j : J) := b j - ∑ v ∈ s, a j v * x v
    have hpair (j k : J) (hj : A j < 0) (hk : 0 < A k) : t j / A j ≤ t k / A k := by
      have hq : keep (Sum.inr (j, k)) := ⟨hj, hk⟩
      have hh := hx (Sum.inr (j, k))
      simp only [row, rhs, ite_eq_left hq, hrow] at hh
      apply (div_le_iff_of_neg hj).2
      rw [mul_comm, ← mul_div_assoc]
      apply (div_le_iff₀ hk).2
      dsimp [t]
      linarith only [hh]
    obtain ⟨y, hy, hy'⟩ := exists_between_bounds A (fun j => t j / A j) _ hpair
    refine ⟨Function.update x i y, fun j => ?_⟩
    have ho : (∑ v ∈ s, a j v * Function.update x i y v) = ∑ v ∈ s, a j v * x v := by
      exact Finset.sum_congr rfl fun v hv => by
        have hn : v ≠ i := fun he => hi (he ▸ hv)
        rw [Function.update_of_ne hn]
    rw [Finset.sum_insert hi, Function.update_self, ho]
    rcases lt_trichotomy (A j) 0 with hj | hj | hj
    · have h := (div_le_iff_of_neg hj).1 (hy j hj)
      change t j ≥ y * A j at h
      dsimp [t, A] at h
      rw [mul_comm] at h
      linarith only [h]
    · have hq : keep (Sum.inl j) := hj
      have he := hx (Sum.inl j)
      simp only [row, rhs, ite_eq_left hq] at he
      change a j i = 0 at hj
      simpa only [hj, zero_mul, zero_add] using he
    · have h := (le_div_iff₀ hj).1 (hy' j hj)
      dsimp [t, A] at h
      rw [mul_comm] at h
      linarith only [h]

private theorem finite_mixture_limit {I J : Type} [Fintype I] [Fintype J]
    (s : Finset I) (M : I → J → ℝ) (P : J → ℝ) (f : J → ℝ → ℝ)
    (hlim : ∀ j, RightLimit (f j) (P j))
    (h : ∃ η > 0, ∀ ε, 0 < ε → ε < η → ∃ θ : I → ℝ,
      (∀ i, 0 ≤ θ i) ∧ (∑ i ∈ s, θ i) = 1 ∧
      ∀ j, (∑ i ∈ s, θ i * M i j) = f j ε) :
    ∃ θ : I → ℝ, (∀ i ∈ s, 0 ≤ θ i) ∧ (∑ i ∈ s, θ i) = 1 ∧
      ∀ j, (∑ i ∈ s, θ i * M i j) = P j := by
  classical
  let a : I ⊕ (Bool × (Unit ⊕ J)) → I → ℝ
    | Sum.inl i, k => if k = i then -1 else 0
    | Sum.inr (sign, j), k => (if sign then 1 else -1) *
      (match j with | Sum.inl _ => 1 | Sum.inr j => M k j)
  let rhs (F : J → ℝ) : I ⊕ (Bool × (Unit ⊕ J)) → ℝ
    | Sum.inl _ => 0
    | Sum.inr (sign, j) => (if sign then 1 else -1) *
      (match j with | Sum.inl _ => 1 | Sum.inr j => F j)
  have hR (q : I ⊕ (Bool × (Unit ⊕ J))) :
      RightLimit (fun ε => rhs (fun j => f j ε) q) (rhs P q) := by
    rcases q with i | ⟨b, j | j⟩
    · exact RightLimit.const 0
    · exact RightLimit.const ((if b then 1 else -1) * 1)
    · exact (RightLimit.const (if b then 1 else -1)).mul (hlim j)
  obtain ⟨η, hη, h⟩ := h
  have hsum (x : I → ℝ) (b : Bool) (j : Unit ⊕ J) :
      (∑ i ∈ s, a (Sum.inr (b, j)) i * x i) =
        (if b then 1 else -1) * ∑ i ∈ s, x i *
          (match j with | Sum.inl _ => 1 | Sum.inr j => M i j) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    dsimp [a]
    ring
  have hsingle (x : I → ℝ) (i : I) :
      (∑ k ∈ s, a (Sum.inl i) k * x k) = if i ∈ s then -x i else 0 := by
    simp only [a, ite_mul, neg_one_mul, zero_mul, Finset.sum_ite_eq']
  obtain ⟨x, hx⟩ := finiteSystem_limit s _ a (rhs P) (fun q ε => rhs (fun j => f j ε) q) hR
    ⟨η, hη, fun ε hε he => by
      obtain ⟨θ, hn, ht, hm⟩ := h ε hε he
      refine ⟨θ, fun q => ?_⟩
      rcases q with i | ⟨b, j | j⟩
      · rw [hsingle]
        change _ ≤ 0
        split <;> simp [hn]
      · rw [hsum θ b (Sum.inl j)]
        simp [rhs, ht]
      · rw [hsum θ b (Sum.inr j)]
        simp [rhs, hm]⟩
  refine ⟨x, fun i hi => ?_, ?_, fun j => ?_⟩
  · have hc := hx (Sum.inl i)
    rw [hsingle, ite_eq_left hi] at hc
    exact neg_nonpos.mp hc
  · have hpos := hx (Sum.inr (true, Sum.inl ()))
    have hneg := hx (Sum.inr (false, Sum.inl ()))
    simp only [hsum, rhs, ite_true, Bool.false_eq_true, ite_false, mul_one, one_mul,
      neg_one_mul] at hpos hneg
    linarith only [hpos, hneg]
  · have hpos := hx (Sum.inr (true, Sum.inr j))
    have hneg := hx (Sum.inr (false, Sum.inr j))
    simp only [hsum, rhs, ite_true, Bool.false_eq_true, ite_false, one_mul,
      neg_one_mul] at hpos hneg
    linarith only [hpos, hneg]

/-- Universal validity on a supergraph implies universal validity on its
spanning subgraph whenever the latter has an in-tree at each root. -/
theorem conjectureA_of_spanning_supergraph [DecidableRel H] [DecidableRel G]
    (hSub : ∀ u v, H u v → G u v) (hTree : ∀ r, Nonempty (RootedTree H r))
    (hG : ∀ W : Fin N → Fin N → ℝ, (∀ u v, G u v → 0 < W u v) → ConjectureA G W)
    (W : Fin N → Fin N → ℝ) (hW : ∀ u v, H u v → 0 < W u v) : ConjectureA H W := by
  classical
  let s := Finset.univ.filter (IsUniquelyConstructable G)
  let P (j : Fin N × (Fin N × Fin N)) := P_mat H W j.1 j.2
  let F (j : Fin N × (Fin N × Fin N)) (ε : ℝ) :=
    P_mat G (extendRates (H := H) W ε) j.1 j.2
  have hSum (r : Fin N) : 0 < treeSum H W r := treeSum_pos_of_tree hW (hTree r)
  have hlim (j : Fin N × (Fin N × Fin N)) : RightLimit (F j) (P j) :=
    spanning_P_limit hSub hSum j.1 j.2
  have hre (θ : TreeFamily G → ℝ) (hs : ∀ α, ¬ IsUniquelyConstructable G α → θ α = 0)
      (f : TreeFamily G → ℝ) :
      (∑ α ∈ s, θ α * f α) = ∑ α, θ α * f α := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro α _ h
    rw [hs α (by simpa [s] using h), zero_mul]
  obtain ⟨x, hx, hsum, hm⟩ := finite_mixture_limit s
    (fun α (j : Fin N × (Fin N × Fin N)) => M_mat α j.1 j.2) P F hlim
    ⟨1, zero_lt_one, fun ε hε _ => by
      obtain ⟨θ, ⟨hn, hs, ht⟩, hmat⟩ := hG _ (fun u v _ => extendRates_pos hW hε u v)
      exact ⟨θ, hn, (by simpa only [mul_one] using hre θ hs (fun _ => 1) : (∑ α ∈ s, θ α) = _).trans ht,
        fun j => (hre θ hs _).trans (hmat j.1 j.2).symm⟩⟩
  let θ (α : TreeFamily G) := if α ∈ s then x α else 0
  have hnon (α : TreeFamily G) : 0 ≤ θ α := by
    unfold θ
    by_cases h : α ∈ s <;> simp [h, hx]
  have hsupport (α : TreeFamily G) (h : ¬ IsUniquelyConstructable G α) : θ α = 0 := by
    simp [θ, s, h]
  have hs_filter : (Finset.univ.filter fun α => α ∈ s) = s := by
    ext α
    simp
  have ht (r : Fin N) (e : Fin N × Fin N) :
      (∑ α, θ α * M_mat α r e) = P_mat H W r e := by
    simpa only [θ, ite_mul, zero_mul, ← Finset.sum_filter, hs_filter] using hm (r, e)
  have hθ : (∑ α, θ α) = 1 := by
    simpa only [θ, ← Finset.sum_filter, hs_filter] using hsum
  have hrange (α : TreeFamily G) (hα : θ α ≠ 0) : α ∈ Set.range (includeFamily hSub) := by
    apply exists_includeFamily hSub
    intro r v hv
    by_contra he
    let e := (v, (α r).parent v)
    have h0 := ht r e
    rw [P_mat_zero_of_not_edge W r e he] at h0
    have hz := (Finset.sum_eq_zero_iff_of_nonneg
      (fun β _ => mul_nonneg (hnon β) (M_mat_range β r e).1)).mp h0 α (Finset.mem_univ _)
    have h1 : M_mat α r e = 1 := by simp [M_mat, e, RootedTree.usesEdge, hv]
    exact hα (by simpa [h1] using hz)
  have htransfer (f : TreeFamily G → ℝ) :
      (∑ β, θ (includeFamily hSub β) * f (includeFamily hSub β)) =
        ∑ α, θ α * f α := by
    rw [← Finset.sum_map Finset.univ (includeFamily hSub) (fun α => θ α * f α)]
    apply Finset.sum_subset (Finset.subset_univ _)
    intro α _ hα
    have hz : θ α = 0 := by
      by_contra h
      obtain ⟨β, hβ⟩ := hrange α h
      exact hα (Finset.mem_map.mpr ⟨β, Finset.mem_univ _, hβ⟩)
    rw [hz, zero_mul]
  refine ⟨fun β => θ (includeFamily hSub β), ⟨fun _ => hnon _, fun β hb => ?_, ?_⟩,
    fun r e => ?_⟩
  · exact hsupport _ (fun hu => hb (includeFamily_unique hSub β hu))
  · have he : (∑ β, θ (includeFamily hSub β)) = ∑ α, θ α := by
      simpa only [mul_one] using htransfer (fun _ => 1)
    exact he.trans hθ
  · exact ((htransfer fun α => M_mat α r e).trans (ht r e)).symm

private theorem fixed_reached_by_card (p : Fin N → Fin N) (r v : Fin N)
    (hr : p r = r) (h : ∃ m, (p^[m]) v = r) : (p^[N]) v = r := by
  classical
  let m := Nat.find h
  have hm : (p^[m]) v = r := Nat.find_spec h
  have hmle : m ≤ N := by
    by_contra! hlt
    have hinj : Function.Injective (fun i : Fin (N + 1) => (p^[i.val]) v) := by
      intro i j hij
      apply Fin.ext
      by_contra hne
      wlog hij' : i.val < j.val generalizing i j
      · exact this hij.symm (Ne.symm hne) (by omega)
      have hj := j.isLt
      have he : m - j.val + j.val = m := by omega
      have ht := congrArg (p^[m - j.val]) hij
      rw [← Function.iterate_add_apply, ← Function.iterate_add_apply, he, hm] at ht
      exact (Nat.not_lt_of_ge (Nat.find_min' h ht)) (by omega)
    have hc := Fintype.card_le_of_injective _ hinj
    simp at hc
  calc
    _ = (p^[N - m + m]) v := congrArg (fun k => (p^[k]) v) (Nat.sub_add_cancel hmle).symm
    _ = r := by rw [Function.iterate_add_apply, hm, Function.iterate_fixed hr]

/-- Extend a digraph by a new vertex, adjacent in both directions to vertex zero. -/
def attachVertex {N : ℕ} [NeZero N] (H : Fin N → Fin N → Prop) :
    Fin (N + 1) → Fin (N + 1) → Prop :=
  Fin.lastCases (Fin.lastCases False (fun v => v = 0))
    (fun u => Fin.lastCases (u = 0) (H u))

instance {N : ℕ} [NeZero N] (H : Fin N → Fin N → Prop) [DecidableRel H] :
    DecidableRel (attachVertex H) := by
  intro u v
  refine Fin.lastCases (motive := fun u => Decidable (attachVertex H u v)) ?_ (fun i => ?_) u
  · refine Fin.lastCases (motive := fun v => Decidable (attachVertex H (Fin.last N) v))
      ?_ (fun j => ?_) v
    · simpa only [attachVertex, Fin.lastCases_last] using (isFalse (fun h : False => h))
    · simpa only [attachVertex, Fin.lastCases_last, Fin.lastCases_castSucc] using
        (inferInstance : Decidable (j = 0))
  · refine Fin.lastCases (motive := fun v => Decidable (attachVertex H i.castSucc v))
      ?_ (fun j => ?_) v
    · simpa only [attachVertex, Fin.lastCases_last, Fin.lastCases_castSucc] using
        (inferInstance : Decidable (i = 0))
    · simpa only [attachVertex, Fin.lastCases_castSucc] using (inferInstance : Decidable (H i j))

/-- Give each new arc rate one and preserve all old rates. -/
def attachVertexRates (W : Fin N → Fin N → ℝ) : Fin (N + 1) → Fin (N + 1) → ℝ :=
  Fin.lastCases (fun _ => 1) (fun u => Fin.lastCases 1 (W u))

private theorem attached_loopless [NeZero N] (hH : ∀ v, ¬ H v v) :
    ∀ v, ¬ attachVertex H v v := by
  intro v
  refine Fin.lastCases ?_ (fun u => ?_) v
  · simp [attachVertex]
  · simpa [attachVertex] using hH u

private theorem attachVertexRates_pos [NeZero N] {W : Fin N → Fin N → ℝ}
    (hW : ∀ u v, H u v → 0 < W u v) :
    ∀ u v, attachVertex H u v → 0 < attachVertexRates W u v := by
  intro u v
  refine Fin.lastCases (by simp [attachVertexRates]) (fun i => ?_) u
  refine Fin.lastCases (by simp [attachVertexRates]) (fun j => ?_) v
  simpa [attachVertex, attachVertexRates] using hW i j

private def attachTree [NeZero N] {r : Fin N} (T : RootedTree H r) :
    RootedTree (attachVertex H) r.castSucc where
  parent := Fin.lastCases (Fin.castSucc (0 : Fin N)) (fun v => (T.parent v).castSucc)
  root_fixed := by simp [T.root_fixed]
  valid_edge := by
    intro v
    refine Fin.lastCases (by simp only [Fin.lastCases_last, attachVertex,
      Fin.lastCases_castSucc]; exact fun _ => True.intro) (fun i hi => ?_) v
    simpa [attachVertex] using T.valid_edge i (fun he => hi (congrArg Fin.castSucc he))
  reaches_root := by
    let p (v : Fin (N + 1)) := Fin.lastCases (motive := fun _ => Fin (N + 1)) (Fin.castSucc (0 : Fin N))
      (fun i => (T.parent i).castSucc) v
    have hcomm : Function.Semiconj Fin.castSucc T.parent p := by intro v; simp [p]
    intro v
    change (p^[N + 1]) v = _
    refine Fin.lastCases ?_ (fun i => ?_) v
    · rw [Function.iterate_succ_apply]
      simp only [p, Fin.lastCases_last]
      change (p^[N]) (Fin.castSucc (0 : Fin N)) = _
      rw [← hcomm.iterate_right N _, T.reaches_root]
    · rw [Function.iterate_succ_apply', ← hcomm.iterate_right N _, T.reaches_root]
      simp [p, T.root_fixed]

private theorem attachTree_last_parent [NeZero N] {r : Fin N}
    (T : RootedTree (attachVertex H) r.castSucc) :
    T.parent (Fin.last N) = Fin.castSucc (0 : Fin N) := by
  have he := T.valid_edge (Fin.last N) (Ne.symm (Fin.castSucc_ne_last _))
  refine Fin.lastCases ?_ (fun i => ?_) (T.parent (Fin.last N)) he
  · simp [attachVertex]
  · simp [attachVertex]

private theorem attachTree_parent_ne_last [NeZero N] {r : Fin N}
    (T : RootedTree (attachVertex H) r.castSucc) (v : Fin N) :
    T.parent v.castSucc ≠ Fin.last N := by
  intro hp
  have hv : v.castSucc ≠ r.castSucc := fun he => by
    rw [he, T.root_fixed] at hp
    exact Fin.castSucc_ne_last _ hp
  have he := T.valid_edge v.castSucc hv
  rw [hp] at he
  have hv0 : v = 0 := by simpa [attachVertex] using he
  have hback : T.parent (Fin.last N) = v.castSucc := by rw [hv0, attachTree_last_parent T]
  have hiter (k : ℕ) :
      (T.parent^[k]) v.castSucc ≠ r.castSucc ∧ (T.parent^[k]) (Fin.last N) ≠ r.castSucc := by
    induction k with
    | zero => exact ⟨hv, Ne.symm (Fin.castSucc_ne_last _)⟩
    | succ k ih => simpa only [Function.iterate_succ_apply, hp, hback] using ih.symm
  exact (hiter _).1 (T.reaches_root _)

private def restrictParent [NeZero N] {r : Fin N}
    (T : RootedTree (attachVertex H) r.castSucc) (v : Fin N) : Fin N :=
  Fin.lastCases 0 id (T.parent v.castSucc)

private theorem restrictParent_cast [NeZero N] {r : Fin N}
    (T : RootedTree (attachVertex H) r.castSucc) (v : Fin N) :
    (restrictParent T v).castSucc = T.parent v.castSucc := by
  have he := attachTree_parent_ne_last T v
  unfold restrictParent
  refine Fin.lastCases (fun h => (h rfl).elim) (fun i _ => ?_) (T.parent v.castSucc) he
  simp

private def restrictTree [NeZero N] {r : Fin N}
    (T : RootedTree (attachVertex H) r.castSucc) : RootedTree H r where
  parent := restrictParent T
  root_fixed := Fin.castSucc_injective _ (by rw [restrictParent_cast, T.root_fixed])
  valid_edge := by
    intro v hv
    have ht := T.valid_edge v.castSucc (fun he => hv (Fin.castSucc_injective _ he))
    rw [← restrictParent_cast] at ht
    simpa [attachVertex] using ht
  reaches_root := by
    intro v
    have hc : Function.Semiconj Fin.castSucc (restrictParent T) T.parent := restrictParent_cast T
    have hr : restrictParent T r = r :=
      Fin.castSucc_injective _ (by rw [restrictParent_cast, T.root_fixed])
    refine fixed_reached_by_card _ _ _ hr ⟨N + 1, Fin.castSucc_injective _ ?_⟩
    rw [hc.iterate_right, T.reaches_root]

private def attachTreeEquiv [NeZero N] (r : Fin N) :
    RootedTree H r ≃ RootedTree (attachVertex H) r.castSucc where
  toFun := attachTree
  invFun := restrictTree
  left_inv T := RootedTree.ext (funext fun v => by
    apply Fin.castSucc_injective _
    simpa only [restrictTree, attachTree, Fin.lastCases_castSucc] using
      restrictParent_cast (attachTree T) v)
  right_inv T := RootedTree.ext (funext fun v => by
    refine Fin.lastCases ?_ (fun i => ?_) v
    · simpa [attachTree] using (attachTree_last_parent T).symm
    · simpa only [attachTree, restrictTree, Fin.lastCases_castSucc] using restrictParent_cast T i)

private def treeAtNewVertex [NeZero N] (T : RootedTree H 0) :
    RootedTree (attachVertex H) (Fin.last N) where
  parent := Fin.lastCases (Fin.last N)
    (fun v => if v = 0 then Fin.last N else (T.parent v).castSucc)
  root_fixed := by simp
  valid_edge := by
    intro v
    refine Fin.lastCases (by simp) (fun i _ => ?_) v
    by_cases hi : i = 0
    · simp only [Fin.lastCases_castSucc, hi, ite_true, attachVertex, Fin.lastCases_last]
    · simpa only [Fin.lastCases_castSucc, hi, ite_false, attachVertex] using T.valid_edge i hi
  reaches_root := by
    let p (v : Fin (N + 1)) := Fin.lastCases (motive := fun _ => Fin (N + 1)) (Fin.last N)
      (fun i : Fin N => if i = 0 then Fin.last N else (T.parent i).castSucc) v
    let q (v : Fin (N + 1)) : Fin N := Fin.lastCases 0 id v
    have hc : Function.Semiconj q p T.parent := by
      intro v
      refine Fin.lastCases ?_ (fun i => ?_) v
      · simpa [p, q] using T.root_fixed.symm
      · by_cases hi : i = 0
        · simp only [p, q, Fin.lastCases_castSucc, Fin.lastCases_last, id_eq, hi, ite_true,
            T.root_fixed]
        · simp only [p, q, Fin.lastCases_castSucc, id_eq, hi, ite_false]
    intro v
    change (p^[N + 1]) v = _
    rw [Function.iterate_succ_apply']
    have h := hc.iterate_right N v
    rw [T.reaches_root] at h
    refine Fin.lastCases (fun _ => by simp [p]) (fun i hi => ?_) ((p^[N]) v) h
    simp only [q, Fin.lastCases_castSucc, id_eq] at hi
    simp only [p, Fin.lastCases_castSucc, hi, ite_true]

private theorem sum_attached {α : Type} [AddCommMonoid α] (f : Fin (N + 1) → α) :
    (∑ i, f i) = (∑ i : Fin N, f i.castSucc) + f (Fin.last N) := by
  classical
  let E : Fin N ↪ Fin (N + 1) := ⟨Fin.castSucc, Fin.castSucc_injective _⟩
  have he : Finset.univ.map E = Finset.univ.erase (Fin.last N) := by
    ext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [E, Finset.mem_map]
    · simp [E, Fin.castSucc_ne_last]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (Fin.last N)), ← he, Finset.sum_map]
  rfl

private theorem prod_attached {α : Type} [CommMonoid α] (f : Fin (N + 1) → α) :
    (∏ i, f i) = (∏ i : Fin N, f i.castSucc) * f (Fin.last N) :=
  sum_attached (α := Additive α) f

private theorem attachTree_weight [NeZero N] (W : Fin N → Fin N → ℝ)
    {r : Fin N} (T : RootedTree H r) :
    treeWeight (attachVertexRates W) (attachTree T) = treeWeight W T := by
  have h (m : ℕ) (rr : Fin m) (f : Fin m → ℝ) :
      (∏ i ∈ Finset.univ.erase rr, f i) = ∏ i, if i = rr then 1 else f i := by
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ rr), ite_eq_left rfl, mul_one]
    apply Finset.prod_congr rfl
    intro i hi
    exact (ite_eq_right (Finset.mem_erase.mp hi).1).symm
  unfold treeWeight
  rw [h, h, prod_attached]
  simp only [ite_self, attachTree, attachVertexRates,
    Fin.lastCases_last, mul_one, Fin.lastCases_castSucc]
  apply Finset.prod_congr rfl
  intro i _
  simp

private theorem attachTree_usesEdge [NeZero N] {r : Fin N} (T : RootedTree H r)
    (e : Fin N × Fin N) :
    (attachTree T).usesEdge (e.1.castSucc, e.2.castSucc) = T.usesEdge e := by
  simp [RootedTree.usesEdge, attachTree]

private theorem attachVertex_P [NeZero N] [DecidableRel H] (W : Fin N → Fin N → ℝ)
    (r : Fin N) (e : Fin N × Fin N) :
    P_mat (attachVertex H) (attachVertexRates W) r.castSucc (e.1.castSucc, e.2.castSucc) =
      P_mat H W r e := by
  unfold P_mat treeSum
  rw [← (attachTreeEquiv (H := H) r).sum_comp, ← (attachTreeEquiv (H := H) r).sum_comp]
  simp only [attachTreeEquiv, Equiv.coe_fn_mk, attachTree_weight, attachTree_usesEdge]

private theorem restrictFamily_unique [NeZero N] (α : TreeFamily (attachVertex H))
    (hα : IsUniquelyConstructable _ α) :
    IsUniquelyConstructable H (fun r => restrictTree (α r.castSucc)) := by
  classical
  intro β hβ
  let β' : TreeFamily (attachVertex H) := Fin.lastCases (α (Fin.last N)) (fun r => attachTree (β r))
  have hα' (r : Fin N) : attachTree (restrictTree (α r.castSucc)) = α r.castSucc :=
    (attachTreeEquiv r).apply_symm_apply _
  have hmult : edgeMultiset β' = edgeMultiset α := by
    funext e
    have hc (F : TreeFamily (attachVertex H)) :
        edgeMultiset F e =
          (∑ r : Fin N, if (F r.castSucc).usesEdge e then 1 else 0) +
          (if (F (Fin.last N)).usesEdge e then 1 else 0) := by
      unfold edgeMultiset
      rw [Finset.card_filter, sum_attached]
    rw [hc, hc]
    congr 1
    swap
    · simp only [β', Fin.lastCases_last]
    rcases e with ⟨u, v⟩
    refine Fin.lastCases ?_ (fun i => ?_) u
    · refine Fin.lastCases ?_ (fun j => ?_) v
      all_goals
        apply Finset.sum_congr rfl
        intro r _
        simp [RootedTree.usesEdge, β', attachTree, attachTree_last_parent]
    · refine Fin.lastCases ?_ (fun j => ?_) v
      · apply Finset.sum_congr rfl
        intro r _
        simp [RootedTree.usesEdge, β', attachTree, attachTree_parent_ne_last]
      · have he := congrFun hβ (i, j)
        rw [edgeMultiset, edgeMultiset, Finset.card_filter, Finset.card_filter] at he
        simp only [β', Fin.lastCases_castSucc]
        have hb (r : Fin N) : (attachTree (β r)).usesEdge (i.castSucc, j.castSucc) =
            (β r).usesEdge (i, j) := attachTree_usesEdge (β r) (i, j)
        simp only [hb]
        refine he.trans ?_
        apply Finset.sum_congr rfl
        intro r _
        have hu := attachTree_usesEdge (restrictTree (α r.castSucc)) (i, j)
        rw [hα' r] at hu
        rw [hu]
  have he := hα β' hmult
  funext r
  apply (attachTreeEquiv r).injective
  have hr := (congrFun he r.castSucc).trans (hα' r).symm
  simpa only [β', Fin.lastCases_castSucc, attachTreeEquiv, Equiv.coe_fn_mk] using hr

def attachCoefficients [NeZero N] (c : Fin N → Fin N × Fin N → ℝ)
    (r : Fin (N + 1)) (e : Fin (N + 1) × Fin (N + 1)) : ℝ :=
  Fin.lastCases 0 (fun k => Fin.lastCases 0
    (fun i => Fin.lastCases 0 (fun j => c k (i, j)) e.2) e.1) r

private theorem attachFunctional [NeZero N] (c : Fin N → Fin N × Fin N → ℝ)
    (X : Fin (N + 1) → Fin (N + 1) × Fin (N + 1) → ℝ) :
    incidenceFunctional (attachCoefficients c) X =
      incidenceFunctional c (fun r e => X r.castSucc (e.1.castSucc, e.2.castSucc)) := by
  unfold incidenceFunctional
  rw [sum_attached]
  simp only [attachCoefficients, Fin.lastCases_last, Fin.lastCases_castSucc, zero_mul,
    Finset.sum_const_zero, add_zero]
  apply Finset.sum_congr rfl
  intro r _
  change (∑ e ∈ (Finset.univ : Finset (Fin (N + 1))) ×ˢ Finset.univ, _) =
    ∑ e ∈ (Finset.univ : Finset (Fin N)) ×ˢ Finset.univ, _
  rw [Finset.sum_product, Finset.sum_product]
  rw [sum_attached]
  simp only [Fin.lastCases_last, Fin.lastCases_castSucc, zero_mul, Finset.sum_const_zero, add_zero]
  apply Finset.sum_congr rfl
  intro i _
  rw [sum_attached]
  simp

/-- The pendant two-cycle preserves a strict separator, with zero coefficients
at the new root and on the new edges. -/
theorem subgraph_witness_lift_succ [NeZero N] [DecidableRel H]
    (W : Fin N → Fin N → ℝ) (hW : ∀ u v, H u v → 0 < W u v)
    (hSum : ∀ r, 0 < treeSum H W r)
    (c : Fin N → Fin N × Fin N → ℝ) (B : ℝ)
    (hStrict : B < incidenceFunctional c (P_mat H W))
    (hBound : ∀ α : TreeFamily H, IsUniquelyConstructable H α →
      incidenceFunctional c (M_mat α) ≤ B) :
    (∀ u v, attachVertex H u v → 0 < attachVertexRates W u v) ∧
    (∀ r, 0 < treeSum (attachVertex H) (attachVertexRates W) r) ∧
    B < incidenceFunctional (attachCoefficients c) (P_mat (attachVertex H) (attachVertexRates W)) ∧
    (∀ α : TreeFamily (attachVertex H), IsUniquelyConstructable _ α →
      incidenceFunctional (attachCoefficients c) (M_mat α) ≤ B) := by
  refine ⟨attachVertexRates_pos hW, fun r => treeSum_pos_of_tree (attachVertexRates_pos hW) ?_,
    ?_, ?_⟩
  · exact Fin.lastCases ⟨treeAtNewVertex (tree_exists_of_treeSum (hSum 0)).some⟩
      (fun i => ⟨attachTree (tree_exists_of_treeSum (hSum i)).some⟩) r
  · rw [attachFunctional]
    simp only [attachVertex_P]
    exact hStrict
  · intro α hα
    rw [attachFunctional]
    have hM (r : Fin N) (e : Fin N × Fin N) :
        M_mat α r.castSucc (e.1.castSucc, e.2.castSucc) =
          M_mat (fun k => restrictTree (α k.castSucc)) r e := by
      have he := attachTree_usesEdge (restrictTree (α r.castSucc)) e
      have ht : attachTree (restrictTree (α r.castSucc)) = α r.castSucc :=
        (attachTreeEquiv r).apply_symm_apply _
      rw [ht] at he
      simp [M_mat, he]
    simpa only [hM] using hBound _ (restrictFamily_unique α hα)

def completeDigraph (N : ℕ) (u v : Fin N) : Prop := u ≠ v

instance (N : ℕ) : DecidableRel (completeDigraph N) := fun u v =>
  inferInstanceAs (Decidable (u ≠ v))

private theorem witness_at_larger_order {N₀ n : ℕ} (hn₀ : 0 < N₀) (hn : N₀ ≤ n)
    {H₀ : Fin N₀ → Fin N₀ → Prop} [DecidableRel H₀]
    (hLoop : ∀ v, ¬ H₀ v v)
    (W : Fin N₀ → Fin N₀ → ℝ) (hW : ∀ u v, H₀ u v → 0 < W u v)
    (hSum : ∀ r, 0 < treeSum H₀ W r)
    (c : Fin N₀ → Fin N₀ × Fin N₀ → ℝ) (B : ℝ)
    (hStrict : B < incidenceFunctional c (P_mat H₀ W))
    (hBound : ∀ α : TreeFamily H₀, IsUniquelyConstructable H₀ α →
      incidenceFunctional c (M_mat α) ≤ B) :
    ∃ (H : Fin n → Fin n → Prop) (dH : DecidableRel H)
      (W' : Fin n → Fin n → ℝ) (c' : Fin n → Fin n × Fin n → ℝ),
      (∀ v, ¬ H v v) ∧ (∀ u v, H u v → 0 < W' u v) ∧
      (∀ r, 0 < @treeSum n H dH W' r) ∧
      B < incidenceFunctional c' (@P_mat n H dH W') ∧
      (∀ α : TreeFamily H, IsUniquelyConstructable H α →
        incidenceFunctional c' (M_mat α) ≤ B) := by
  induction hn with
  | refl => exact ⟨H₀, inferInstance, W, c, hLoop, hW, hSum, hStrict, hBound⟩
  | @step n hn ih =>
    obtain ⟨H, dH, W', c', hL, hp, hs, hst, hb⟩ := ih
    let _ : DecidableRel H := dH
    let _ : NeZero n := ⟨(hn₀.trans_le hn).ne'⟩
    exact ⟨attachVertex H, inferInstance, attachVertexRates W', attachCoefficients c',
      attached_loopless hL, subgraph_witness_lift_succ W' hp hs c' B hst hb⟩

/-- A strict witness at order N₀ refutes A and B on every complete digraph of
order at least N₀. -/
theorem exists_not_conjectureB_completeGraph_of_witness {N₀ n : ℕ}
    (hn₀ : 0 < N₀) (hn : N₀ ≤ n) {H₀ : Fin N₀ → Fin N₀ → Prop} [DecidableRel H₀]
    (hLoop : ∀ v, ¬ H₀ v v)
    (W : Fin N₀ → Fin N₀ → ℝ) (hW : ∀ u v, H₀ u v → 0 < W u v)
    (hSum : ∀ r, 0 < treeSum H₀ W r)
    (c : Fin N₀ → Fin N₀ × Fin N₀ → ℝ) (B : ℝ)
    (hStrict : B < incidenceFunctional c (P_mat H₀ W))
    (hBound : ∀ α : TreeFamily H₀, IsUniquelyConstructable H₀ α →
      incidenceFunctional c (M_mat α) ≤ B) :
    ∃ W' : Fin n → Fin n → ℝ, (∀ u v, completeDigraph n u v → 0 < W' u v) ∧
      (∀ r, 0 < treeSum (completeDigraph n) W' r) ∧
      ¬ConjectureA (completeDigraph n) W' ∧ ¬ConjectureB (completeDigraph n) W' := by
  obtain ⟨H, dH, W', c', hL, hp, hs, hst, hb⟩ :=
    witness_at_larger_order hn₀ hn hLoop W hW hSum c B hStrict hBound
  let _ : DecidableRel H := dH
  exact not_conjectureA_of_subgraph_witness (H := H) (G := completeDigraph n)
    (fun u v huv he => hL u (he.symm ▸ huv)) W' hp hs c' B hst hb

end

end FancherHorowitz
