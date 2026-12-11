import Conjectures.FancherHorowitz.Defs
import Conjectures.FancherHorowitz.GeneralTheorems

open scoped BigOperators

namespace FancherHorowitz

def bidirCycle (N : ℕ) (u v : Fin N) : Prop :=
  v.val = (u.val + 1) % N ∨ u.val = (v.val + 1) % N

instance (N : ℕ) : DecidableRel (bidirCycle N) := fun u v =>
  inferInstanceAs (Decidable (v.val = (u.val + 1) % N ∨ u.val = (v.val + 1) % N))

private def cw {N : ℕ} (v : Fin N) : Fin N :=
  ⟨(v.val + 1) % N, Nat.mod_lt _ (Nat.zero_lt_of_lt v.isLt)⟩

private def ccw {N : ℕ} (v : Fin N) : Fin N :=
  ⟨(v.val + N - 1) % N, Nat.mod_lt _ (Nat.zero_lt_of_lt v.isLt)⟩

private theorem cw_val {N : ℕ} (v : Fin N) :
    (cw v).val = if v.val + 1 < N then v.val + 1 else 0 := by
  unfold cw
  split
  · exact Nat.mod_eq_of_lt ‹_›
  · have hv := v.isLt
    have hn : v.val + 1 = N := by omega
    simp [hn]

private theorem ccw_val {N : ℕ} (v : Fin N) :
    (ccw v).val = if v.val = 0 then N - 1 else v.val - 1 := by
  have hv := v.isLt
  unfold ccw
  change (v.val + N - 1) % N = _
  split
  · rename_i h
    rw [h]
    simpa only [Nat.zero_add] using Nat.mod_eq_of_lt (show N - 1 < N by omega)
  · have h : v.val + N - 1 = (v.val - 1) + N := by omega
    rw [h, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

private theorem cw_ccw {N : ℕ} (v : Fin N) : cw (ccw v) = v := by
  apply Fin.ext
  rw [cw_val, ccw_val]
  have hv := v.isLt
  split_ifs <;> omega

private theorem ccw_cw {N : ℕ} (v : Fin N) : ccw (cw v) = v := by
  apply Fin.ext
  rw [ccw_val, cw_val]
  have hv := v.isLt
  by_cases hs : v.val + 1 < N <;> simp [hs]
  omega

private theorem cw_ne_ccw {N : ℕ} (hN : 3 ≤ N) (v : Fin N) : cw v ≠ ccw v := by
  intro h
  have h' := congrArg Fin.val h
  rw [cw_val, ccw_val] at h'
  have hv := v.isLt
  split_ifs at h' <;> omega

private theorem cycle_edge_iff {N : ℕ} (u v : Fin N) :
    bidirCycle N u v ↔ v = cw u ∨ v = ccw u := by
  change (v.val = (cw u).val ∨ u.val = (cw v).val) ↔ _
  constructor
  · rintro (h | h)
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (by rw [Fin.ext h, ccw_cw])
  · rintro (rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr (by rw [cw_ccw])

theorem bidirCycle_loopless {N : ℕ} (hN : 3 ≤ N) (v : Fin N) : ¬ bidirCycle N v v := by
  rintro (h | h) <;> change v.val = (cw v).val at h <;> rw [cw_val] at h <;>
    split_ifs at h <;> omega

private def offset {N : ℕ} (r v : Fin N) : ℕ := (v.val + N - r.val) % N

private theorem offset_eq {N : ℕ} (r v : Fin N) :
    offset r v = if r.val ≤ v.val then v.val - r.val else v.val + N - r.val := by
  have hr := r.isLt
  have hv := v.isLt
  unfold offset
  split
  · have h : v.val + N - r.val = (v.val - r.val) + N := by omega
    rw [h, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · exact Nat.mod_eq_of_lt (by omega)

private theorem offset_lt {N : ℕ} (r v : Fin N) : offset r v < N :=
  Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt)

private theorem offset_zero_iff {N : ℕ} (r v : Fin N) : offset r v = 0 ↔ v = r := by
  rw [← Fin.val_inj, offset_eq]
  have hr := r.isLt
  have hv := v.isLt
  split_ifs <;> omega

private theorem offset_injective {N : ℕ} (r : Fin N) : Function.Injective (offset r) := by
  intro u v h
  rw [offset_eq, offset_eq] at h
  apply Fin.ext
  have hr := r.isLt
  have hu := u.isLt
  have hv := v.isLt
  split_ifs at h <;> omega

private theorem offset_cw {N : ℕ} (r v : Fin N) :
    offset r (cw v) = if offset r v + 1 < N then offset r v + 1 else 0 := by
  have hr := r.isLt
  have hv := v.isLt
  rw [offset_eq r (cw v), cw_val, offset_eq r v]
  split_ifs <;> omega

private theorem offset_ccw_of_ne {N : ℕ} {r v : Fin N} (h : v ≠ r) :
    offset r (ccw v) = offset r v - 1 := by
  have hpos : 0 < offset r v := Nat.pos_of_ne_zero (mt (offset_zero_iff r v).mp h)
  have hcw := offset_cw r (ccw v)
  rw [cw_ccw] at hcw
  split_ifs at hcw <;> omega

private def atOffset {N : ℕ} (r : Fin N) (i : ℕ) : Fin N :=
  ⟨(r.val + i) % N, Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt)⟩

private theorem offset_atOffset {N : ℕ} (r : Fin N) {i : ℕ} (hi : i < N) :
    offset r (atOffset r i) = i := by
  have hr := r.isLt
  have he : (atOffset r i).val =
      if r.val + i < N then r.val + i else r.val + i - N := by
    change (r.val + i) % N = _
    split
    · exact Nat.mod_eq_of_lt ‹_›
    · have h : r.val + i = (r.val + i - N) + N := by omega
      conv_lhs => rw [h, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  rw [offset_eq, he]
  split_ifs <;> omega

private def cycleParent {N : ℕ} (r k v : Fin N) : Fin N :=
  if v = r then r else if offset r v ≤ offset r k then ccw v else cw v

private def cycleDepth {N : ℕ} (r k v : Fin N) : ℕ :=
  if offset r v ≤ offset r k then offset r v else N - offset r v

private theorem cycleDepth_step {N : ℕ} {r k v : Fin N} (hv : v ≠ r) :
    cycleDepth r k (cycleParent r k v) < cycleDepth r k v := by
  have hvlt := offset_lt r v
  have hklt := offset_lt r k
  simp only [cycleParent, hv, ite_false, cycleDepth]
  split
  · rename_i h
    rw [offset_ccw_of_ne hv, ite_eq_left (by omega)]
    have hpos : offset r v ≠ 0 := mt (offset_zero_iff r v).mp hv
    omega
  · rename_i h
    rw [offset_cw]
    split
    · rename_i hs
      rw [ite_eq_right (by omega)]
      omega
    · rw [ite_eq_left (Nat.zero_le _)]
      omega

private theorem reaches_of_depth {α : Type} (p : α → α) (d : α → ℕ) (r : α)
    (hr : p r = r) (hd : ∀ x, x ≠ r → d (p x) < d x) :
    ∀ n x, d x ≤ n → (p^[n]) x = r := by
  intro n
  induction n with
  | zero =>
    intro x hx
    by_contra h
    have := hd x (by simpa using h)
    omega
  | succ n ih =>
    intro x hx
    by_cases h : x = r
    · subst x
      exact Function.iterate_fixed hr _
    · rw [Function.iterate_succ_apply]
      exact ih _ (by have := hd x h; omega)

/-- The in-tree whose underlying path omits the gap from k to its clockwise neighbor. -/
def cycleTree {N : ℕ} (_hN : 3 ≤ N) (r k : Fin N) : RootedTree (bidirCycle N) r where
  parent := cycleParent r k
  root_fixed := by simp [cycleParent]
  valid_edge := by
    intro v hv
    rw [cycle_edge_iff]
    simp only [cycleParent, hv, ite_false]
    split <;> simp
  reaches_root := fun v =>
    reaches_of_depth _ _ r (by simp [cycleParent]) (fun _ => cycleDepth_step) N v (by
      unfold cycleDepth
      split
      · exact (offset_lt r v).le
      · omega)

private theorem rootedTree_no_two_cycle {N : ℕ} {G : Fin N → Fin N → Prop} {r : Fin N}
    (T : RootedTree G r) {u v : Fin N} (hu : u ≠ r) (hv : v ≠ r)
    (h₁ : T.parent u = v) (h₂ : T.parent v = u) : False := by
  have h (n : ℕ) : (T.parent^[n]) u ≠ r ∧ (T.parent^[n]) v ≠ r := by
    induction n with
    | zero => exact ⟨hu, hv⟩
    | succ n ih => simpa only [Function.iterate_succ_apply, h₁, h₂] using ih.symm
  exact (h N).1 (T.reaches_root u)

private theorem cycleTree_injective {N : ℕ} (hN : 3 ≤ N) (r : Fin N) :
    Function.Injective (cycleTree hN r) := by
  intro k l h
  apply offset_injective r
  by_contra hn
  wlog hlt : offset r k < offset r l generalizing k l
  · exact this h.symm (Ne.symm hn) (by omega)
  have hl : l ≠ r := fun he => by
    have := (offset_zero_iff r l).mpr he
    omega
  have hp := congrArg (fun T : RootedTree (bidirCycle N) r => T.parent l) h
  change cycleParent r k l = cycleParent r l l at hp
  simp [cycleParent, hl, show ¬offset r l ≤ offset r k by omega] at hp
  exact cw_ne_ccw hN l hp

private theorem cycleTree_surjective {N : ℕ} (hN : 3 ≤ N) (r : Fin N) :
    Function.Surjective (cycleTree hN r) := by
  classical
  intro T
  let s := Finset.univ.filter (fun v => v = r ∨ T.parent v = ccw v)
  obtain ⟨k, hk, hmax⟩ := s.exists_max_image (offset r)
    (show s.Nonempty from ⟨r, by simp [s]⟩)
  refine ⟨k, RootedTree.ext (funext fun v => ?_)⟩
  change cycleParent r k v = T.parent v
  by_cases hv : v = r
  · subst v
    simpa [cycleParent] using T.root_fixed.symm
  have hp := (cycle_edge_iff _ _).mp (T.valid_edge v hv)
  by_cases hle : offset r v ≤ offset r k
  · have hdown (i : ℕ) (hvi : offset r v ≤ i) (hik : i ≤ offset r k) :
        T.parent (atOffset r i) = ccw (atOffset r i) := by
      have hklt := offset_lt r k
      induction hik using Nat.decreasingInduction with
      | self =>
        have he : atOffset r (offset r k) = k :=
          offset_injective r (offset_atOffset r hklt)
        have hkn : k ≠ r := fun he => by
          have h0 := (offset_zero_iff r k).mpr he
          exact hv ((offset_zero_iff r v).mp (by omega))
        rw [he]
        exact ((Finset.mem_filter.mp hk).2).resolve_left hkn
      | of_succ i hi ih =>
        have hi' : i < N := by omega
        have hi'' : i + 1 < N := by omega
        have h0 : offset r v ≠ 0 := mt (offset_zero_iff r v).mp hv
        have hne : atOffset r i ≠ r := fun he => by
          have := (offset_zero_iff r _).mpr he
          rw [offset_atOffset r hi'] at this
          omega
        have hn : atOffset r (i + 1) = cw (atOffset r i) := by
          apply offset_injective r
          rw [offset_atOffset r hi'', offset_cw, offset_atOffset r hi', ite_eq_left hi'']
        have hne' : atOffset r (i + 1) ≠ r := fun he => by
          have := (offset_zero_iff r _).mpr he
          rw [offset_atOffset r hi''] at this
          omega
        have hback := ih (by omega)
        rw [hn, ccw_cw] at hback
        exact ((cycle_edge_iff _ _).mp (T.valid_edge _ hne)).resolve_left (fun hf =>
          rootedTree_no_two_cycle T hne hne' (hf.trans hn.symm) (by rwa [hn]))
    have he : atOffset r (offset r v) = v :=
      offset_injective r (offset_atOffset r (offset_lt r v))
    have hh := hdown (offset r v) le_rfl hle
    simpa [cycleParent, hv, hle, he] using hh.symm
  · have hne : T.parent v ≠ ccw v := fun he =>
      hle (hmax v (by simp [s, he]))
    simpa [cycleParent, hv, hle] using (hp.resolve_right hne).symm

theorem cycleTree_bijective {N : ℕ} (hN : 3 ≤ N) (r : Fin N) :
    Function.Bijective (cycleTree hN r) :=
  ⟨cycleTree_injective hN r, cycleTree_surjective hN r⟩

noncomputable def cycleTreeEquiv {N : ℕ} (hN : 3 ≤ N) (r : Fin N) :
    Fin N ≃ RootedTree (bidirCycle N) r :=
  Equiv.ofBijective _ (cycleTree_bijective hN r)


private theorem uses_cw {N : ℕ} (hN : 3 ≤ N) (r k i : Fin N) :
    (cycleTree hN r k).usesEdge (i, cw i) = true ↔ offset r k < offset r i := by
  simp only [RootedTree.usesEdge, decide_eq_true_eq]
  change (i ≠ r ∧ cycleParent r k i = cw i) ↔ _
  by_cases hi : i = r
  · subst i
    simp [(offset_zero_iff r r).mpr rfl]
  · simp only [cycleParent, hi, ite_false]
    split
    · simp [Ne.symm (cw_ne_ccw hN i), not_lt_of_ge ‹_›]
    · simp [hi, Nat.lt_of_not_ge ‹_›]

private theorem uses_ccw {N : ℕ} (hN : 3 ≤ N) (r k i : Fin N) :
    (cycleTree hN r k).usesEdge (cw i, i) = true ↔ offset r i < offset r k := by
  simp only [RootedTree.usesEdge, decide_eq_true_eq]
  change (cw i ≠ r ∧ cycleParent r k (cw i) = i) ↔ _
  have hk := offset_lt r k
  have hi := offset_lt r i
  have hstep := offset_cw r i
  by_cases h : cw i = r
  · have hz := (offset_zero_iff r (cw i)).mpr h
    simp only [h]
    split_ifs at hstep <;> omega
  · have hz := mt (offset_zero_iff r (cw i)).mp h
    have he : offset r (cw i) = offset r i + 1 := by
      split_ifs at hstep
      all_goals omega
    have hn : cw (cw i) ≠ i := by
      simpa only [ccw_cw] using cw_ne_ccw hN (cw i)
    simp [cycleParent, h, ccw_cw, hn, he, Nat.succ_le_iff]

private noncomputable def firstGap {N : ℕ} (r : Fin N) (S : Finset (Fin N))
    (hS : S.Nonempty) : Fin N :=
  (S.exists_min_image (offset r) hS).choose

private theorem firstGap_mem {N : ℕ} (r : Fin N) (S : Finset (Fin N))
    (hS : S.Nonempty) : firstGap r S hS ∈ S :=
  (S.exists_min_image (offset r) hS).choose_spec.1

private theorem firstGap_min {N : ℕ} (r : Fin N) (S : Finset (Fin N))
    (hS : S.Nonempty) (k : Fin N) (hk : k ∈ S) :
    offset r (firstGap r S hS) ≤ offset r k :=
  (S.exists_min_image (offset r) hS).choose_spec.2 k hk

private noncomputable def lastGap {N : ℕ} (r : Fin N) (S : Finset (Fin N))
    (hS : S.Nonempty) : Fin N :=
  (S.exists_max_image (offset r) hS).choose

private theorem lastGap_mem {N : ℕ} (r : Fin N) (S : Finset (Fin N))
    (hS : S.Nonempty) : lastGap r S hS ∈ S :=
  (S.exists_max_image (offset r) hS).choose_spec.1

private theorem lastGap_max {N : ℕ} (r : Fin N) (S : Finset (Fin N))
    (hS : S.Nonempty) (k : Fin N) (hk : k ∈ S) :
    offset r k ≤ offset r (lastGap r S hS) :=
  (S.exists_max_image (offset r) hS).choose_spec.2 k hk

noncomputable def alphaPlus {N : ℕ} (hN : 3 ≤ N) (S : Finset (Fin N))
    (hS : S.Nonempty) : TreeFamily (bidirCycle N) :=
  fun r => cycleTree hN r (firstGap r S hS)

noncomputable def alphaMinus {N : ℕ} (hN : 3 ≤ N) (S : Finset (Fin N))
    (hS : S.Nonempty) : TreeFamily (bidirCycle N) :=
  fun r => cycleTree hN r (lastGap r S hS)

private theorem gap_counts {N : ℕ} (hN : 3 ≤ N) (f : Fin N → Fin N) (i : Fin N) :
    edgeMultiset (fun r => cycleTree hN r (f r)) (i, cw i) +
    edgeMultiset (fun r => cycleTree hN r (f r)) (cw i, i) =
    (Finset.univ.filter fun r => f r ≠ i).card := by
  unfold edgeMultiset
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext r
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      uses_cw, uses_ccw]
    have he := (offset_injective r).eq_iff (a := f r) (b := i)
    omega
  · rw [Finset.disjoint_left]
    intro r h₁ h₂
    have h₁' := (uses_cw hN r (f r) i).mp (Finset.mem_filter.mp h₁).2
    have h₂' := (uses_ccw hN r (f r) i).mp (Finset.mem_filter.mp h₂).2
    omega

private theorem same_gaps {N : ℕ} (hN : 3 ≤ N) {f g : Fin N → Fin N}
    (h : edgeMultiset (fun r => cycleTree hN r (f r)) =
      edgeMultiset (fun r => cycleTree hN r (g r))) (r : Fin N) :
    ∃ s, g s = f r := by
  classical
  by_contra! hnone
  have hs : (Finset.univ.filter fun s => g s ≠ f r) = Finset.univ := by simp [hnone]
  have he := gap_counts hN f (f r)
  rw [h, gap_counts hN g, hs] at he
  have hlt : (Finset.univ.filter fun s => f s ≠ f r).card <
      (Finset.univ : Finset (Fin N)).card :=
    Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.filter_subset _ _, fun he' => by
        have hr : r ∈ (Finset.univ : Finset (Fin N)) := Finset.mem_univ _
        rw [← he'] at hr
        simp at hr⟩)
  omega

private theorem unique_of_extreme {N : ℕ} (hN : 3 ≤ N) (S : Finset (Fin N))
    (g : Fin N → Fin N) (hg : ∀ r, g r ∈ S)
    (hdir : (∀ r k, k ∈ S → offset r (g r) ≤ offset r k) ∨
      (∀ r k, k ∈ S → offset r k ≤ offset r (g r))) :
    IsUniquelyConstructable (bidirCycle N) (fun r => cycleTree hN r (g r)) := by
  classical
  intro σ h
  let f (r : Fin N) := (cycleTreeEquiv hN r).symm (σ r)
  have hσ : (fun r => cycleTree hN r (f r)) = σ := by
    funext r
    exact (cycleTreeEquiv hN r).apply_symm_apply (σ r)
  rw [← hσ] at h ⊢
  have hf (r : Fin N) : f r ∈ S := by
    obtain ⟨s, hs⟩ := same_gaps hN h r
    rw [← hs]
    exact hg s
  have hfilters (i : Fin N) (he : Fin N × Fin N)
      (hsub : ∀ s, (cycleTree hN s (f s)).usesEdge he = true →
        (cycleTree hN s (g s)).usesEdge he = true) :
      (cycleTree hN i (g i)).usesEdge he = true →
        (cycleTree hN i (f i)).usesEdge he = true := by
    have hcard := congrFun h he
    unfold edgeMultiset at hcard
    have hsub' : (Finset.univ.filter fun s => (cycleTree hN s (f s)).usesEdge he) ⊆
        (Finset.univ.filter fun s => (cycleTree hN s (g s)).usesEdge he) := by
      intro s hs
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsub s (Finset.mem_filter.mp hs).2⟩
    have heq := Finset.eq_of_subset_of_card_le hsub' hcard.ge
    intro hi
    have hi' : i ∈ Finset.univ.filter (fun s => (cycleTree hN s (g s)).usesEdge he) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
    rw [← heq] at hi'
    exact (Finset.mem_filter.mp hi').2
  funext r
  congr 1
  apply offset_injective r
  rcases hdir with hmin | hmax
  · have hle := hmin r (f r) (hf r)
    by_contra hn
    have hlt : offset r (g r) < offset r (f r) := by omega
    have hh := hfilters r (f r, cw (f r)) (fun s hs =>
      (uses_cw hN _ _ _).mpr ((hmin s (f s) (hf s)).trans_lt ((uses_cw hN _ _ _).mp hs)))
      ((uses_cw hN _ _ _).mpr hlt)
    exact (lt_irrefl _ ((uses_cw hN _ _ _).mp hh))
  · have hle := hmax r (f r) (hf r)
    by_contra hn
    have hlt : offset r (f r) < offset r (g r) := by omega
    have hh := hfilters r (cw (f r), f r) (fun s hs =>
      (uses_ccw hN _ _ _).mpr (((uses_ccw hN _ _ _).mp hs).trans_le (hmax s (f s) (hf s))))
      ((uses_ccw hN _ _ _).mpr hlt)
    exact (lt_irrefl _ ((uses_ccw hN _ _ _).mp hh))

theorem alphaPlus_isUniquelyConstructable {N : ℕ} (hN : 3 ≤ N) (S : Finset (Fin N))
    (hS : S.Nonempty) : IsUniquelyConstructable _ (alphaPlus hN S hS) :=
  unique_of_extreme hN S _ (fun r => firstGap_mem r S hS) (Or.inl fun r => firstGap_min r S hS)

theorem alphaMinus_isUniquelyConstructable {N : ℕ} (hN : 3 ≤ N) (S : Finset (Fin N))
    (hS : S.Nonempty) : IsUniquelyConstructable _ (alphaMinus hN S hS) :=
  unique_of_extreme hN S _ (fun r => lastGap_mem r S hS) (Or.inr fun r => lastGap_max r S hS)


private theorem cw_ne_self {N : ℕ} (hN : 3 ≤ N) (r : Fin N) : cw r ≠ r :=
  fun h => bidirCycle_loopless hN r (Or.inl (congrArg Fin.val h.symm))

private theorem shifted_offset {N : ℕ} (r j : Fin N) :
    offset (cw r) j = if j = r then N - 1 else offset r j - 1 := by
  rw [offset_eq (cw r) j, offset_eq r j, cw_val]
  have hr := r.isLt
  have hj := j.isLt
  by_cases h : j = r
  · subst j
    simp only [ite_true, le_refl, Nat.sub_self]
    split_ifs <;> omega
  · have hne : j.val ≠ r.val := fun he => h (Fin.ext he)
    simp only [h, ite_false]
    split_ifs <;> omega

private theorem cw_iterate_offset {N : ℕ} (r : Fin N) {n : ℕ} (hn : n < N) :
    offset r ((cw^[n]) r) = n := by
  induction n with
  | zero => exact (offset_zero_iff r r).mpr rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', offset_cw, ih (by omega), ite_eq_left hn]

private theorem cw_iterate_reaches {N : ℕ} (r s : Fin N) : (cw^[offset r s]) r = s :=
  offset_injective r (cw_iterate_offset r (offset_lt r s))

private theorem swap_gap_counts {N : ℕ} (hN : 3 ≤ N) (f : Fin N → Fin N) (r : Fin N)
    (hr : f r ≠ r) (hs : f (cw r) ≠ r) :
    edgeMultiset (fun v => cycleTree hN v (if v = r then f (cw r) else
      if v = cw r then f r else f v)) = edgeMultiset (fun v => cycleTree hN v (f v)) := by
  classical
  let s := cw r
  have hsr : s ≠ r := cw_ne_self hN r
  let g (v : Fin N) := if v = r then f s else if v = s then f r else f v
  funext e
  let m (v k : Fin N) : ℕ := if (cycleTree hN v k).usesEdge e then 1 else 0
  have hp : m r (f s) + m s (f r) = m r (f r) + m s (f s) := by
    rcases e with ⟨u, v⟩
    by_cases h : bidirCycle N u v
    · rcases (cycle_edge_iff u v).mp h with h | h
      · subst v
        simp only [m, uses_cw]
        by_cases hu : u = r
        · subst u
          have hfr := (offset_lt r (f r))
          have hfs := offset_lt r (f (cw r))
          have hz := (offset_zero_iff r r).mpr rfl
          simp only [s, shifted_offset, hr, hs, ite_false, hz]
          split_ifs <;> omega
        · have hfr := mt (offset_zero_iff r (f r)).mp hr
          have hfs := mt (offset_zero_iff r (f (cw r))).mp hs
          have hfu := mt (offset_zero_iff r u).mp hu
          simp only [s, shifted_offset, hu, hr, hs, ite_false]
          split_ifs <;> omega
      · subst v
        let i := ccw u
        have hi : u = cw i := (cw_ccw u).symm
        have hU (v k : Fin N) :
            (cycleTree hN v k).usesEdge (u, ccw u) = true ↔ offset v i < offset v k := by
          have h := uses_ccw hN v k i
          rwa [← hi] at h
        simp only [m, hU]
        by_cases hir : i = r
        · have h0 : offset r i = 0 := (offset_zero_iff r i).mpr hir
          have hmax : offset s i = N - 1 := by
            rw [hir]
            exact (shifted_offset r r).trans (ite_eq_left rfl)
          have hnot (k : Fin N) : ¬ offset s i < offset s k := by
            rw [hmax]
            have := offset_lt s k
            omega
          have hpos (k : Fin N) (hk : k ≠ r) : offset r i < offset r k := by
            rw [h0]
            exact Nat.pos_of_ne_zero (mt (offset_zero_iff r k).mp hk)
          simp [hnot, hpos _ hr, hpos (f s) (show f s ≠ r from hs)]
        · have hfr := mt (offset_zero_iff r (f r)).mp hr
          have hfs := mt (offset_zero_iff r (f (cw r))).mp hs
          have hfi := mt (offset_zero_iff r i).mp hir
          simp only [s, shifted_offset, hir, hr, hs, ite_false]
          split_ifs <;> omega
    · have hz (v' k : Fin N) : m v' k = 0 := by
        unfold m
        split
        · rename_i ht
          obtain ⟨hu, hp⟩ := of_decide_eq_true ht
          have hh := (cycleTree hN v' k).valid_edge u hu
          change (cycleTree hN v' k).parent u = v at hp
          exact (h (hp ▸ hh)).elim
        · rfl
      simp only [hz]
  have hg (v : Fin N) (hr : v ≠ r) (hs : v ≠ s) : g v = f v := by simp [g, hr, hs]
  change edgeMultiset (fun v => cycleTree hN v (g v)) e =
    edgeMultiset (fun v => cycleTree hN v (f v)) e
  simp only [edgeMultiset, Finset.card_filter]
  change (∑ v, m v (g v)) = ∑ v, m v (f v)
  have hcut (a : Fin N → Fin N) : (∑ v, m v (a v)) =
      (∑ v ∈ (Finset.univ.erase r).erase s, m v (a v)) + (m r (a r) + m s (a s)) := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ r),
      ← Finset.sum_erase_add _ _ (Finset.mem_erase.mpr ⟨hsr, Finset.mem_univ s⟩)]
    omega
  rw [hcut g, hcut f]
  have he : (∑ v ∈ (Finset.univ.erase r).erase s, m v (g v)) =
      ∑ v ∈ (Finset.univ.erase r).erase s, m v (f v) := by
    apply Finset.sum_congr rfl
    intro v hv
    obtain ⟨hv', hv⟩ := Finset.mem_erase.mp hv
    rw [hg v (Finset.mem_erase.mp hv).1 hv']
  rw [he]
  have hr' : g r = f s := by simp [g]
  have hs' : g s = f r := by simp [g, hsr]
  rw [hr', hs', hp]

private theorem cycle_unique_change {N : ℕ} (hN : 3 ≤ N) (f : Fin N → Fin N)
    (hu : IsUniquelyConstructable _ (fun r => cycleTree hN r (f r))) (r : Fin N)
    (hchange : f r ≠ f (cw r)) : f r = r ∨ f (cw r) = r := by
  by_contra! h
  have he := congrFun (hu _ (swap_gap_counts hN f r h.1 h.2)) r
  have ht := cycleTree_injective hN r he
  exact hchange (by simpa using ht.symm)

private theorem lastGap_at_next {N : ℕ} (r : Fin N) (S : Finset (Fin N))
    (hS : S.Nonempty) (hr : r ∈ S) :
    lastGap (cw r) S hS = r := by
  apply offset_injective (cw r)
  apply le_antisymm
  · have ht := offset_lt (cw r) (lastGap (cw r) S hS)
    rw [shifted_offset r r, ite_eq_left rfl]
    omega
  · exact lastGap_max (cw r) S hS r hr

private theorem lastGap_shift {N : ℕ} (r : Fin N) (S : Finset (Fin N))
    (hS : S.Nonempty) (hr : r ∉ S) : lastGap (cw r) S hS = lastGap r S hS := by
  let a := lastGap (cw r) S hS
  let b := lastGap r S hS
  have ha : a ≠ r := fun he => hr (he ▸ lastGap_mem (cw r) S hS)
  have hb : b ≠ r := fun he => hr (he ▸ lastGap_mem r S hS)
  have hmax : offset (cw r) b ≤ offset (cw r) a :=
    lastGap_max (cw r) S hS b (lastGap_mem r S hS)
  have hmax' : offset r b - 1 ≤ offset r a - 1 := by
    simpa only [shifted_offset, ha, hb, ite_false] using hmax
  have h0 : 0 < offset r a := Nat.pos_of_ne_zero (mt (offset_zero_iff r a).mp ha)
  have hle : offset r b ≤ offset r a := Nat.le_of_sub_le_sub_right h0 hmax'
  apply offset_injective r
  exact le_antisymm (lastGap_max r S hS a (lastGap_mem (cw r) S hS)) hle

private theorem extreme_of_cycle_unique {N : ℕ} (hN : 3 ≤ N) (f : Fin N → Fin N)
    (huniq : IsUniquelyConstructable _ (fun r => cycleTree hN r (f r))) :
    ∃ (S : Finset (Fin N)) (hS : S.Nonempty),
      (∀ r, f r = firstGap r S hS) ∨ (∀ r, f r = lastGap r S hS) := by
  classical
  let _ : NeZero N := ⟨by omega⟩
  let S := Finset.univ.image f
  have hf (r : Fin N) : f r ∈ S := Finset.mem_image_of_mem f (Finset.mem_univ r)
  have hS : S.Nonempty := ⟨f 0, hf 0⟩
  refine ⟨S, hS, ?_⟩
  by_cases hconst : ∀ v, f v = f 0
  · left
    intro r
    obtain ⟨v, _, hv⟩ := Finset.mem_image.mp (firstGap_mem r S hS)
    rw [← hv, hconst r, hconst v]
  let C := Finset.univ.filter fun v => f v ≠ f (cw v)
  have hcsub : C ⊆ S := by
    intro v hv
    rcases cycle_unique_change hN f huniq v (Finset.mem_filter.mp hv).2 with h | h
    · exact h ▸ hf v
    · exact h ▸ hf (cw v)
  have hexit (k : Fin N) (hk : k ∈ S) : k ∈ C.image f := by
    obtain ⟨v, _, hv⟩ := Finset.mem_image.mp hk
    by_contra hn
    have hstep (u : Fin N) (hu : f u = k) : f (cw u) = k := by
      by_contra h
      exact hn (Finset.mem_image.mpr
        ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, fun he => h (he ▸ hu)⟩, hu⟩)
    have hiter (n : ℕ) : f ((cw^[n]) v) = k := by
      induction n with
      | zero => exact hv
      | succ n ih => rw [Function.iterate_succ_apply']; exact hstep _ ih
    have hall (u : Fin N) : f u = k := by
      rw [← cw_iterate_reaches v u]
      exact hiter _
    exact hconst (fun u => (hall u).trans (hall 0).symm)
  have hc : C = S := Finset.eq_of_subset_of_card_le hcsub
    ((Finset.card_le_card hexit).trans Finset.card_image_le)
  have hchange (v : Fin N) : f v ≠ f (cw v) ↔ v ∈ S := by
    rw [← hc]
    simp [C]
  by_cases hminus : ∃ v, v ∈ S ∧ f (cw v) = v
  · right
    obtain ⟨v, hv, hfv⟩ := hminus
    have hstart : f (cw v) = lastGap (cw v) S hS := hfv.trans (lastGap_at_next v S hS hv).symm
    have hstep (u : Fin N) (hu : f u = lastGap u S hS) : f (cw u) = lastGap (cw u) S hS := by
      by_cases hs : u ∈ S
      · have hlast : lastGap u S hS ≠ u := by
          intro he
          have hzero := (offset_zero_iff u u).mpr rfl
          apply hconst
          intro a
          have hval (b : Fin N) : f b = u :=
            (offset_zero_iff u (f b)).mp (by
              have hh := lastGap_max u S hS (f b) (hf b)
              rw [he, hzero] at hh
              omega)
          exact (hval a).trans (hval 0).symm
        have h := (cycle_unique_change hN f huniq u ((hchange u).mpr hs)).resolve_left
          (fun he => hlast (hu.symm.trans he))
        exact h.trans (lastGap_at_next u S hS hs).symm
      · have h := not_not.mp (mt (hchange u).mp hs)
        rw [← h, hu, lastGap_shift u S hS hs]
    have hi (n : ℕ) : f ((cw^[n]) (cw v)) = lastGap ((cw^[n]) (cw v)) S hS := by
      induction n with
      | zero => exact hstart
      | succ n ih => rw [Function.iterate_succ_apply']; exact hstep _ ih
    intro r
    rw [← cw_iterate_reaches (cw v) r]
    exact hi _
  · left
    intro r
    let k := firstGap r S hS
    have hk : k ∈ S := firstGap_mem r S hS
    have hfixed : f k = k := (cycle_unique_change hN f huniq k ((hchange k).mpr hk)).resolve_right
      (fun he => hminus ⟨k, hk, he⟩)
    have hiter (n : ℕ) (hn : n ≤ offset r k) : f ((cw^[n]) r) = f r := by
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [Function.iterate_succ_apply']
        have hnk : n < offset r k := by omega
        have hv : (cw^[n]) r ∉ S := by
          intro hh
          have hle := firstGap_min r S hS _ hh
          change offset r k ≤ offset r ((cw^[n]) r) at hle
          rw [cw_iterate_offset r (hnk.trans (offset_lt r k))] at hle
          omega
        exact (not_not.mp (mt (hchange _).mp hv)).symm.trans (ih (by omega))
    have hh := hiter (offset r k) le_rfl
    rw [cw_iterate_reaches, hfixed] at hh
    exact hh.symm

/-- The only uniquely constructable families choose the first available gap
in one of the two cyclic orientations. -/
theorem isUniquelyConstructable_bidirCycle_iff {N : ℕ} (hN : 3 ≤ N)
    (α : TreeFamily (bidirCycle N)) :
    IsUniquelyConstructable _ α ↔
      ∃ (S : Finset (Fin N)) (hS : S.Nonempty),
        α = alphaPlus hN S hS ∨ α = alphaMinus hN S hS := by
  constructor
  · intro h
    let f (r : Fin N) := (cycleTreeEquiv hN r).symm (α r)
    have he : (fun r => cycleTree hN r (f r)) = α :=
      funext fun r => (cycleTreeEquiv hN r).apply_symm_apply (α r)
    rw [← he] at h ⊢
    obtain ⟨S, hS, H⟩ := extreme_of_cycle_unique hN f h
    refine ⟨S, hS, H.imp (fun h => ?_) (fun h => ?_)⟩
    · funext r; simp only [alphaPlus, h r]
    · funext r; simp only [alphaMinus, h r]
  · rintro ⟨S, hS, h | h⟩ <;> subst α
    · exact alphaPlus_isUniquelyConstructable hN S hS
    · exact alphaMinus_isUniquelyConstructable hN S hS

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


private def clockwiseRate {N : ℕ} (W : Fin N → Fin N → ℝ) (i : Fin N) := W i (cw i)

private def counterclockwiseRate {N : ℕ} (W : Fin N → Fin N → ℝ) (i : Fin N) := W (cw i) i

private def ratioPrefix {N : ℕ} (W : Fin N → Fin N → ℝ) (m : ℕ) : ℝ :=
  ∏ i : Fin N, if i.val < m then clockwiseRate W i / counterclockwiseRate W i else 1

def cycleAffinity {N : ℕ} (W : Fin N → Fin N → ℝ) : ℝ :=
  (∏ i, clockwiseRate W i) / (∏ i, counterclockwiseRate W i)

def cycleGapWeight {N : ℕ} (W : Fin N → Fin N → ℝ) (k : Fin N) : ℝ :=
  (counterclockwiseRate W k * ratioPrefix W (k.val + 1))⁻¹

private theorem ratioPrefix_pos {N : ℕ} {W : Fin N → Fin N → ℝ}
    (hW : ∀ u v, bidirCycle N u v → 0 < W u v) (m : ℕ) :
    0 < ratioPrefix W m := by
  apply real_prod_pos
  intro i _
  split
  · exact div_pos (hW _ _ (Or.inl rfl)) (hW _ _ (Or.inr rfl))
  · exact zero_lt_one

private theorem affinity_pos {N : ℕ} {W : Fin N → Fin N → ℝ}
    (hW : ∀ u v, bidirCycle N u v → 0 < W u v) :
    0 < cycleAffinity W :=
  div_pos (real_prod_pos _ _ fun _ _ => hW _ _ (Or.inl rfl))
    (real_prod_pos _ _ fun _ _ => hW _ _ (Or.inr rfl))

private theorem gapWeight_pos {N : ℕ} {W : Fin N → Fin N → ℝ}
    (hW : ∀ u v, bidirCycle N u v → 0 < W u v) (k : Fin N) :
    0 < cycleGapWeight W k :=
  inv_pos.mpr (mul_pos (hW _ _ (Or.inr rfl)) (ratioPrefix_pos hW _))

private theorem cycleTree_weight_edges {N : ℕ} (hN : 3 ≤ N) (W : Fin N → Fin N → ℝ)
    (r k : Fin N) :
    treeWeight W (cycleTree hN r k) =
      (∏ i, if offset r k < offset r i then clockwiseRate W i else 1) *
      (∏ i, if offset r i < offset r k then counterclockwiseRate W i else 1) := by
  let q (i : Fin N) := if offset r k < offset r i then clockwiseRate W i else 1
  let t (i : Fin N) := if offset r i < offset r k then counterclockwiseRate W i else 1
  let c : Fin N ≃ Fin N := ⟨cw, ccw, ccw_cw, cw_ccw⟩
  have hre : (∏ i, t i) = ∏ i, t (ccw i) :=
    Fintype.prod_equiv c t _ (fun i => by change t i = t (ccw (cw i)); rw [ccw_cw])
  change _ = (∏ i, q i) * ∏ i, t i
  rw [hre, ← Finset.prod_mul_distrib]
  have hroot : q r * t (ccw r) = 1 := by
    have h0 := (offset_zero_iff r r).mpr rfl
    have hstep := offset_cw r (ccw r)
    rw [cw_ccw, h0] at hstep
    have hh : ¬offset r (ccw r) < offset r k := by
      have := offset_lt r k
      split_ifs at hstep
      omega
    simp [q, t, h0, hh]
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ r), hroot, mul_one]
  unfold treeWeight
  apply Finset.prod_congr rfl
  intro i hi
  have hir := (Finset.mem_erase.mp hi).1
  have ho := offset_ccw_of_ne hir
  have hop : offset r i ≠ 0 := mt (offset_zero_iff r i).mp hir
  change W i (cycleParent r k i) = q i * t (ccw i)
  by_cases h : offset r i ≤ offset r k
  · have ht : offset r (ccw i) < offset r k := by omega
    simp [cycleParent, hir, q, t, h, not_lt_of_ge h, ht, counterclockwiseRate, cw_ccw]
  · have ht : ¬offset r (ccw i) < offset r k := by omega
    simp [cycleParent, hir, q, t, h, Nat.lt_of_not_ge h, ht, clockwiseRate]

private theorem cycleTree_weight_factor {N : ℕ} (hN : 3 ≤ N) {W : Fin N → Fin N → ℝ}
    (hW : ∀ u v, bidirCycle N u v → 0 < W u v) (r k : Fin N) :
    treeWeight W (cycleTree hN r k) =
      ((∏ i, counterclockwiseRate W i) * ratioPrefix W r.val) *
      (cycleGapWeight W k * if r ≤ k then cycleAffinity W else 1) := by
  let z (i : Fin N) := clockwiseRate W i / counterclockwiseRate W i
  let p (i : Fin N) := if offset r k < offset r i then z i else 1
  have hz (i : Fin N) : counterclockwiseRate W i ≠ 0 := (hW _ _ (Or.inr rfl)).ne'
  have hparts :
      treeWeight W (cycleTree hN r k) * counterclockwiseRate W k =
        (∏ i, counterclockwiseRate W i) * ∏ i, p i := by
    have hk : (∏ i : Fin N, if i = k then counterclockwiseRate W i else 1) =
        counterclockwiseRate W k := by simp
    rw [cycleTree_weight_edges, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    conv_lhs => rw [← hk, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    by_cases hki : i = k
    · subst i
      simp [p]
    have hi : offset r i ≠ offset r k := (offset_injective r).ne hki
    by_cases h : offset r k < offset r i
    · simp [p, z, h, not_lt_of_ge h.le, hki, hz,
        mul_comm (counterclockwiseRate W i)]
    · simp [p, h, show offset r i < offset r k by omega, hki]
  have hr : (∏ i, z i) = cycleAffinity W := by
    rw [cycleAffinity, ← Finset.prod_div_distrib]
  have hprefix : (∏ i, p i) * ratioPrefix W (k.val + 1) =
      ratioPrefix W r.val * (if r ≤ k then cycleAffinity W else 1) := by
    have he : (if r ≤ k then cycleAffinity W else 1) =
        ∏ i, if r.val ≤ k.val then z i else 1 := by
      change (if r.val ≤ k.val then cycleAffinity W else 1) = _
      split <;> simp [*]
    rw [he, ratioPrefix, ratioPrefix, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    change p i * (if i.val < k.val + 1 then z i else 1) =
      (if i.val < r.val then z i else 1) * (if r.val ≤ k.val then z i else 1)
    simp only [p, offset_eq r i, offset_eq r k]
    have hi := i.isLt
    have hr := r.isLt
    have hk := k.isLt
    split_ifs <;> first | omega | ring
  let b := ∏ i, counterclockwiseRate W i
  let d := counterclockwiseRate W k * ratioPrefix W (k.val + 1)
  have hd : d ≠ 0 := mul_ne_zero (hz k) (ratioPrefix_pos hW _).ne'
  apply (mul_right_inj' hd).mp
  change d * treeWeight W (cycleTree hN r k) =
    d * ((b * ratioPrefix W r.val) * (d⁻¹ * if r ≤ k then cycleAffinity W else 1))
  calc
    _ = b * ((∏ i, p i) * ratioPrefix W (k.val + 1)) := by
      dsimp only [d, b]
      calc
        _ = (treeWeight W (cycleTree hN r k) * counterclockwiseRate W k) *
            ratioPrefix W (k.val + 1) := by ring
        _ = _ := by rw [hparts]; ring
    _ = _ := by
      rw [hprefix]
      calc
        _ = (d * d⁻¹) * (b * (ratioPrefix W r.val *
             if r ≤ k then cycleAffinity W else 1)) := by rw [mul_inv_cancel₀ hd, one_mul]
        _ = _ := by ring

def cycleGapProbability {N : ℕ} (W : Fin N → Fin N → ℝ) (k : Fin N) : ℝ :=
  cycleGapWeight W k / ∑ j, cycleGapWeight W j

private theorem cycle_treeSum_pos {N : ℕ} (hN : 3 ≤ N) {W : Fin N → Fin N → ℝ}
    (hW : ∀ u v, bidirCycle N u v → 0 < W u v) (r : Fin N) :
    0 < treeSum (bidirCycle N) W r := by
  apply Finset.sum_pos _ ⟨cycleTree hN r r, Finset.mem_univ _⟩
  intro T _
  apply real_prod_pos
  intro u hu
  exact hW _ _ (T.valid_edge u (Finset.mem_erase.mp hu).1)

private theorem cycleTree_probability_factorization_sum {N : ℕ} (hN : 3 ≤ N)
    {W : Fin N → Fin N → ℝ} (hW : ∀ u v, bidirCycle N u v → 0 < W u v) (r k : Fin N) :
    treeWeight W (cycleTree hN r k) / treeSum (bidirCycle N) W r =
      (cycleGapProbability W k * if r ≤ k then cycleAffinity W else 1) /
        (∑ j, cycleGapProbability W j * if r ≤ j then cycleAffinity W else 1) := by
  let b := (∏ i, counterclockwiseRate W i) * ratioPrefix W r.val
  let s := ∑ j, cycleGapWeight W j
  have hb : b ≠ 0 := (mul_pos (real_prod_pos _ _ fun _ _ => hW _ _ (Or.inr rfl))
    (ratioPrefix_pos hW _)).ne'
  have hs : s ≠ 0 :=
    (Finset.sum_pos (fun j _ => gapWeight_pos hW j) ⟨r, Finset.mem_univ _⟩).ne'
  have hsum : treeSum (bidirCycle N) W r =
      b * ∑ j, cycleGapWeight W j * if r ≤ j then cycleAffinity W else 1 := by
    unfold treeSum
    rw [← (cycleTreeEquiv hN r).sum_comp, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => cycleTree_weight_factor hN hW r j
  rw [cycleTree_weight_factor hN hW, hsum, mul_div_mul_left _ _ hb]
  unfold cycleGapProbability
  simp only [div_mul_eq_mul_div, ← Finset.sum_div]
  rw [div_div_div_cancel_right₀ hs]


/-- The probability of an omitted gap, factored by the cycle affinity and
the normalized gap weights. -/
theorem cycleTree_probability_factorization {N : ℕ} (hN : 3 ≤ N)
    {W : Fin N → Fin N → ℝ} (hW : ∀ u v, bidirCycle N u v → 0 < W u v) (r k : Fin N) :
    treeWeight W (cycleTree hN r k) / treeSum (bidirCycle N) W r =
      (cycleGapProbability W k * if r ≤ k then cycleAffinity W else 1) /
        ((∑ j ∈ Finset.univ.filter (fun j : Fin N => j < r), cycleGapProbability W j) +
         cycleAffinity W *
           ∑ j ∈ Finset.univ.filter (fun j : Fin N => r ≤ j), cycleGapProbability W j) := by
  rw [cycleTree_probability_factorization_sum hN hW]
  congr 1
  simp only [Finset.sum_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : r ≤ j
  · simp [h, not_lt_of_ge h, mul_comm]
  · simp [h, lt_of_not_ge h]

private def survivalPrefix {N : ℕ} (U : Fin N → ℝ) (L : ℝ) (m : ℕ) : ℝ :=
  1 - (1 - L⁻¹) * ∑ i : Fin N, if i.val < m then U i else 0

private theorem prefix_pos {N : ℕ} {U : Fin N → ℝ} {L : ℝ}
    (hU : ∀ i, 0 < U i) (h1 : ∑ i, U i = 1) (hL : 1 < L) (m : ℕ) :
    0 < survivalPrefix U L m := by
  have hl : 0 < L := zero_lt_one.trans hL
  have hi : L⁻¹ < 1 := inv_lt_one_of_one_lt₀ hL
  have hle : (∑ i : Fin N, if i.val < m then U i else 0) ≤ 1 := by
    rw [← h1]
    exact Finset.sum_le_sum fun i _ => by split <;> first | exact le_rfl | exact (hU i).le
  have hm := mul_le_mul_of_nonneg_left hle (sub_nonneg.mpr hi.le)
  rw [mul_one] at hm
  unfold survivalPrefix
  linarith [inv_pos.mpr hl]

private theorem prefix_succ {N : ℕ} (U : Fin N → ℝ) (L : ℝ) (k : Fin N) :
    survivalPrefix U L (k.val + 1) = survivalPrefix U L k.val - (1 - L⁻¹) * U k := by
  have he (i : Fin N) : (if i.val < k.val + 1 then U i else 0) =
      (if i.val < k.val then U i else 0) + (if i = k then U i else 0) := by
    have heq : i = k ↔ i.val = k.val := Fin.val_inj.symm
    simp only [heq]
    split_ifs <;> first | omega | ring
  simp only [survivalPrefix, he, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

private def success {N : ℕ} (U : Fin N → ℝ) (L : ℝ) (k : Fin N) : ℝ :=
  (1 - L⁻¹) * U k / survivalPrefix U L k.val

private def failure {N : ℕ} (U : Fin N → ℝ) (L : ℝ) (k : Fin N) : ℝ :=
  1 - success U L k

private theorem failure_step {N : ℕ} {U : Fin N → ℝ} {L : ℝ}
    (hU : ∀ i, 0 < U i) (h1 : ∑ i, U i = 1) (hL : 1 < L) (k : Fin N) :
    failure U L k * survivalPrefix U L k.val = survivalPrefix U L (k.val + 1) := by
  unfold failure success
  rw [sub_mul, one_mul, div_mul_cancel₀ _ (prefix_pos hU h1 hL _).ne', prefix_succ]

private theorem failure_product {N : ℕ} {U : Fin N → ℝ} {L : ℝ}
    (hU : ∀ i, 0 < U i) (h1 : ∑ i, U i = 1) (hL : 1 < L) :
    ∀ m ≤ N, (∏ i : Fin N, if i.val < m then failure U L i else 1) = survivalPrefix U L m := by
  intro m
  induction m with
  | zero => simp [survivalPrefix]
  | succ m ih =>
    intro hm
    let k : Fin N := ⟨m, by omega⟩
    have he (i : Fin N) : (if i.val < m + 1 then failure U L i else 1) =
        (if i.val < m then failure U L i else 1) * (if i = k then failure U L i else 1) := by
      have heq : i = k ↔ i.val = m := Fin.val_inj.symm
      simp only [heq]
      split_ifs <;> first | omega | ring
    simp only [he, Finset.prod_mul_distrib]
    rw [ih (by omega)]
    have hk : (∏ i : Fin N, if i = k then failure U L i else 1) = failure U L k := by simp
    rw [hk, mul_comm]
    exact failure_step hU h1 hL k

private theorem prefix_full {N : ℕ} {U : Fin N → ℝ} {L : ℝ}
    (h1 : ∑ i, U i = 1) : survivalPrefix U L N = L⁻¹ := by
  simp [survivalPrefix, h1]

private def independentMass {ι : Type} [Fintype ι] [DecidableEq ι]
    (a b : ι → ℝ) (S : Finset ι) : ℝ :=
  ∏ j, if j ∈ S then a j else b j

private theorem sum_independentMass {ι : Type} [Fintype ι] [DecidableEq ι] (a b : ι → ℝ) :
    (∑ S, independentMass a b S) = ∏ j, (a j + b j) := by
  rw [Fintype.prod_add]
  apply Finset.sum_congr rfl
  intro S _
  unfold independentMass
  have he : (∏ j ∈ S, a j) * (∏ j ∈ Sᶜ, b j) =
      ∏ j, (if j ∈ S then a j else 1) * (if j ∈ S then 1 else b j) := by
    simp only [Finset.prod_mul_distrib]
    congr 1
    · rw [← Finset.prod_filter]
      simp
    · have hh (j : ι) : (if j ∈ S then 1 else b j) =
          if j ∉ S then b j else 1 := by split <;> simp [*]
      simp_rw [hh]
      rw [← Finset.prod_filter]
      congr 1
      ext j
      simp
  rw [he]
  exact Finset.prod_congr rfl fun j _ => by split <;> simp [*]

private def conditionedMass {N : ℕ} (U : Fin N → ℝ) (L : ℝ) (S : Finset (Fin N)) : ℝ :=
  if S.Nonempty then independentMass (success U L) (failure U L) S / (1 - L⁻¹) else 0

private theorem conditionedMass_nonneg {N : ℕ} {U : Fin N → ℝ} {L : ℝ}
    (hU : ∀ i, 0 < U i) (h1 : ∑ i, U i = 1) (hL : 1 < L) (S : Finset (Fin N)) :
    0 ≤ conditionedMass U L S := by
  by_cases hs : S.Nonempty
  · have hd : 0 < 1 - L⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hL)
    simp only [conditionedMass, hs, ite_true]
    apply (div_pos _ hd).le
    apply real_prod_pos
    intro i _
    split
    · exact div_pos (mul_pos hd (hU i)) (prefix_pos hU h1 hL _)
    · have he := failure_step hU h1 hL i
      exact pos_of_mul_pos_left (by rw [he]; exact prefix_pos hU h1 hL _)
        (prefix_pos hU h1 hL _).le
  · simp [conditionedMass, hs]

private theorem conditionedMass_total {N : ℕ} {U : Fin N → ℝ} {L : ℝ}
    (hU : ∀ i, 0 < U i) (h1 : ∑ i, U i = 1) (hL : 1 < L) :
    (∑ S, conditionedMass U L S) = 1 := by
  have hd : 1 - L⁻¹ ≠ 0 := (sub_pos.mpr (inv_lt_one_of_one_lt₀ hL)).ne'
  have hall : (∑ S, independentMass (success U L) (failure U L) S) = 1 := by
    rw [sum_independentMass]
    simp [failure]
  have hempty : independentMass (success U L) (failure U L) ∅ = L⁻¹ := by
    simpa only [independentMass, Finset.notMem_empty, ite_false, Fin.isLt, ite_true,
      prefix_full h1] using failure_product hU h1 hL N le_rfl
  have he (S : Finset (Fin N)) : conditionedMass U L S =
      (independentMass (success U L) (failure U L) S - if S = ∅ then L⁻¹ else 0) /
        (1 - L⁻¹) := by
    by_cases h : S = ∅
    · subst S
      simp [conditionedMass, hempty]
    · simp [conditionedMass, Finset.nonempty_iff_ne_empty.mpr h, h]
  simp only [he, ← Finset.sum_div, Finset.sum_sub_distrib, hall, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, div_self hd]

private def preceding {N : ℕ} (r k j : Fin N) : Prop := offset r j < offset r k

private instance {N : ℕ} (r k j : Fin N) : Decidable (preceding r k j) :=
  inferInstanceAs (Decidable (offset r j < offset r k))

private theorem firstGap_eq_iff {N : ℕ} (r k : Fin N) (S : Finset (Fin N))
    (hS : S.Nonempty) :
    firstGap r S hS = k ↔ k ∈ S ∧ ∀ j ∈ S, ¬ preceding r k j := by
  constructor
  · rintro rfl
    exact ⟨firstGap_mem r S hS, fun j hj => not_lt_of_ge (firstGap_min r S hS j hj)⟩
  · rintro ⟨hk, h⟩
    apply offset_injective r
    exact le_antisymm (firstGap_min r S hS k hk)
      (le_of_not_gt (h _ (firstGap_mem r S hS)))

private theorem forced_mass {N : ℕ} (a b : Fin N → ℝ)
    (hab : ∀ j, a j + b j = 1) (r k : Fin N) :
    (∑ S : Finset (Fin N), if k ∈ S ∧ (∀ j ∈ S, ¬ preceding r k j) then
      independentMass a b S else 0) =
      a k * ∏ j : Fin N, if preceding r k j then b j else 1 := by
  classical
  let p (j : Fin N) := if preceding r k j then 0 else a j
  let q (j : Fin N) := if j = k then 0 else b j
  have he (S : Finset (Fin N)) :
      (if k ∈ S ∧ (∀ j ∈ S, ¬ preceding r k j) then independentMass a b S else 0) =
        independentMass p q S := by
    split
    · rename_i h
      unfold independentMass
      apply Finset.prod_congr rfl
      intro j _
      by_cases hj : j ∈ S
      · simp [p, hj, h.2 j hj]
      · have hne : j ≠ k := fun he => hj (he ▸ h.1)
        simp [q, hj, hne]
    · rename_i h
      symm
      unfold independentMass
      by_cases hk : k ∈ S
      · have hf : ¬ ∀ j ∈ S, ¬ preceding r k j := fun hh => h ⟨hk, hh⟩
        push Not at hf
        obtain ⟨j, hj, hh⟩ := hf
        exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [p, hj, hh])
      · exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [q, hk])
  simp_rw [he]
  rw [sum_independentMass, ← Finset.prod_erase_mul _ _ (Finset.mem_univ k)]
  have hkk : ¬ preceding r k k := lt_irrefl _
  simp only [p, q, hkk, ite_false, ite_true, add_zero]
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ k), ite_eq_right hkk, mul_one, mul_comm]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  simp only [Finset.mem_erase] at hj
  by_cases hs : preceding r k j <;> simp [hs, hj.1, hab]

private theorem preceding_product {N : ℕ} {U : Fin N → ℝ} {L : ℝ}
    (hU : ∀ i, 0 < U i) (h1 : ∑ i, U i = 1) (hL : 1 < L) (r k : Fin N) :
    (∏ j : Fin N, if preceding r k j then failure U L j else 1) * survivalPrefix U L r.val =
      survivalPrefix U L k.val * (if k < r then L⁻¹ else 1) := by
  have hprod : (∏ j : Fin N, if k < r then failure U L j else 1) =
      (if k < r then L⁻¹ else 1) := by
    by_cases h : k < r
    · simpa only [h, ite_true, Fin.isLt, prefix_full h1] using failure_product hU h1 hL N le_rfl
    · simp [h]
  rw [← hprod, ← failure_product hU h1 hL _ r.isLt.le,
    ← failure_product hU h1 hL _ k.isLt.le, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j _
  change (if offset r j < offset r k then _ else 1) * (if j.val < r.val then _ else 1) =
    (if j.val < k.val then _ else 1) * (if k.val < r.val then _ else 1)
  have hj := j.isLt
  have hk := k.isLt
  have hr := r.isLt
  rw [offset_eq r j, offset_eq r k]
  split_ifs <;> first | omega | ring

private def tilted {N : ℕ} (U : Fin N → ℝ) (L : ℝ) (r k : Fin N) : ℝ :=
  (U k * if r ≤ k then L else 1) / ∑ j, U j * if r ≤ j then L else 1

private theorem conditionedMass_marginal {N : ℕ} {U : Fin N → ℝ} {L : ℝ}
    (hU : ∀ i, 0 < U i) (h1 : ∑ i, U i = 1) (hL : 1 < L) (r k : Fin N) :
    (∑ S : Finset (Fin N), if hS : S.Nonempty then
      (if firstGap r S hS = k then conditionedMass U L S else 0) else 0) = tilted U L r k := by
  classical
  have hl : 0 < L := zero_lt_one.trans hL
  have hd : 1 - L⁻¹ ≠ 0 := (sub_pos.mpr (inv_lt_one_of_one_lt₀ hL)).ne'
  have hp := prefix_pos hU h1 hL r.val
  have hpk := prefix_pos hU h1 hL k.val
  have he (S : Finset (Fin N)) :
      (if hS : S.Nonempty then (if firstGap r S hS = k then conditionedMass U L S else 0) else 0) =
      (if k ∈ S ∧ (∀ j ∈ S, ¬ preceding r k j) then
        independentMass (success U L) (failure U L) S else 0) / (1 - L⁻¹) := by
    by_cases hs : S.Nonempty
    · simp only [dite_eq_left hs, firstGap_eq_iff, conditionedMass, ite_eq_left hs]
      split <;> simp [*]
    · have hn : k ∉ S := fun hk => hs ⟨k, hk⟩
      simp [hs, hn]
  simp only [he, ← Finset.sum_div]
  rw [forced_mass (success U L) (failure U L) (fun _ => add_sub_cancel _ _) r k]
  have hp' := preceding_product hU h1 hL r k
  have hA : (∑ j : Fin N, U j * if r ≤ j then L else 1) = L * survivalPrefix U L r.val := by
    have hs (j : Fin N) : U j * (if r ≤ j then L else 1) =
        L * U j - (L - 1) * (if j.val < r.val then U j else 0) := by
      change U j * (if r.val ≤ j.val then L else 1) = _
      split_ifs <;> first | omega | ring
    simp only [hs, Finset.sum_sub_distrib, ← Finset.mul_sum, h1, mul_one, survivalPrefix]
    have hl' := mul_inv_cancel₀ hl.ne'
    rw [mul_sub, mul_one, ← mul_assoc, mul_sub, mul_one, hl']
  have hsucc : success U L k * survivalPrefix U L k.val = (1 - L⁻¹) * U k :=
    div_mul_cancel₀ _ hpk.ne'
  have halt : (if k < r then L⁻¹ else 1) * L = if r ≤ k then L else 1 := by
    by_cases h : r ≤ k
    · simp [h, not_lt_of_ge h]
    · simp [h, lt_of_not_ge h, inv_mul_cancel₀ hl.ne']
  unfold tilted
  rw [hA]
  apply (div_eq_div_iff hd (mul_ne_zero hl.ne' hp.ne')).2
  calc
    _ = success U L k * ((∏ j : Fin N, if preceding r k j then failure U L j else 1) *
          survivalPrefix U L r.val) * L := by ring
    _ = (U k * if r ≤ k then L else 1) * (1 - L⁻¹) := by
      rw [hp']
      calc
        _ = (success U L k * survivalPrefix U L k.val) * ((if k < r then L⁻¹ else 1) * L) := by ring
        _ = _ := by rw [hsucc, halt]; ring


private def reverseGap {N : ℕ} : Fin N ≃ Fin N where
  toFun k := ⟨N - 1 - k.val, by have := k.isLt; omega⟩
  invFun k := ⟨N - 1 - k.val, by have := k.isLt; omega⟩
  left_inv k := Fin.ext (by change N - 1 - (N - 1 - k.val) = k.val; have := k.isLt; omega)
  right_inv k := Fin.ext (by change N - 1 - (N - 1 - k.val) = k.val; have := k.isLt; omega)

private def reverseRoot {N : ℕ} (r : Fin N) : Fin N := cw (reverseGap r)

private theorem reverseRoot_val {N : ℕ} (r : Fin N) :
    (reverseRoot r).val = if r.val = 0 then 0 else N - r.val := by
  rw [reverseRoot, cw_val]
  change (if N - 1 - r.val + 1 < N then N - 1 - r.val + 1 else 0) = _
  have hr := r.isLt
  split_ifs <;> omega

private theorem reverse_offset {N : ℕ} (r k : Fin N) :
    offset (reverseRoot r) (reverseGap k) = N - 1 - offset r k := by
  rw [offset_eq, offset_eq r k, reverseRoot_val]
  change (if (if r.val = 0 then 0 else N - r.val) ≤ N - 1 - k.val then
      N - 1 - k.val - (if r.val = 0 then 0 else N - r.val)
    else N - 1 - k.val + N - (if r.val = 0 then 0 else N - r.val)) =
      N - 1 - (if r.val ≤ k.val then k.val - r.val else k.val + N - r.val)
  have hr := r.isLt
  have hk := k.isLt
  split_ifs <;> omega

private theorem reverse_firstGap {N : ℕ} (r : Fin N) (S : Finset (Fin N))
    (hS : S.Nonempty) :
    reverseGap.symm (firstGap (reverseRoot r) S hS) =
      lastGap r (S.map reverseGap.symm.toEmbedding) hS.map := by
  let x := firstGap (reverseRoot r) S hS
  let T := S.map reverseGap.symm.toEmbedding
  have hT : T.Nonempty := hS.map
  apply offset_injective r
  apply le_antisymm
  · exact lastGap_max r T hT _ (Finset.mem_map.mpr
      ⟨x, firstGap_mem (reverseRoot r) S hS, rfl⟩)
  · obtain ⟨j, hj, hj'⟩ := Finset.mem_map.mp (lastGap_mem r T hT)
    have hr := firstGap_min (reverseRoot r) S hS j hj
    have hx : reverseGap (reverseGap.symm x) = x := reverseGap.apply_symm_apply x
    have hj'' : reverseGap (lastGap r T hT) = j := by
      rw [← hj']
      exact reverseGap.apply_symm_apply j
    change offset (reverseRoot r) x ≤ offset (reverseRoot r) j at hr
    rw [← hj'', ← hx, reverse_offset, reverse_offset] at hr
    have hi := offset_lt r (reverseGap.symm x)
    have hl := offset_lt r (lastGap r T hT)
    exact (show offset r (lastGap r T hT) ≤ offset r (reverseGap.symm x) by omega)

private theorem tilted_reverse {N : ℕ} (U : Fin N → ℝ) (L : ℝ) (hL : L ≠ 0)
    (r k : Fin N) :
    tilted (fun j => U (reverseGap.symm j)) L⁻¹ (reverseRoot r) (reverseGap k) =
      tilted U L r k := by
  unfold tilted
  simp only [Equiv.symm_apply_apply]
  rw [← reverseGap.sum_comp]
  simp only [Equiv.symm_apply_apply]
  by_cases h : r.val = 0
  · have hr (j : Fin N) : r ≤ j := by change r.val ≤ j.val; omega
    have hrr (j : Fin N) : reverseRoot r ≤ reverseGap j := by
      change (reverseRoot r).val ≤ _
      rw [reverseRoot_val, ite_eq_left h]
      omega
    simp only [hr, hrr, ite_true, ← Finset.sum_mul]
    rw [mul_div_mul_right _ _ (inv_ne_zero hL), mul_div_mul_right _ _ hL]
  · have he (j : Fin N) : (if reverseRoot r ≤ reverseGap j then L⁻¹ else 1) =
        (if r ≤ j then L else 1) * L⁻¹ := by
      change (if (reverseRoot r).val ≤ N - 1 - j.val then _ else _) =
        (if r.val ≤ j.val then _ else _) * _
      rw [reverseRoot_val, ite_eq_right h]
      have hj := j.isLt
      have hr := r.isLt
      split_ifs <;> first | omega | simp [hL]
    simp only [he, ← mul_assoc, ← Finset.sum_mul]
    exact mul_div_mul_right _ _ (inv_ne_zero hL)

private theorem conjectureA_of_gap_mixture {N : ℕ} (hN : 3 ≤ N)
    (W : Fin N → Fin N → ℝ) {I : Type} [Fintype I]
    (f : I → Fin N → Fin N) (w : I → ℝ)
    (hn : ∀ i, 0 ≤ w i) (ht : ∑ i, w i = 1)
    (hu : ∀ i, w i ≠ 0 → IsUniquelyConstructable _ (fun r => cycleTree hN r (f i r)))
    (hm : ∀ r k, (∑ i, if f i r = k then w i else 0) =
      treeWeight W (cycleTree hN r k) / treeSum (bidirCycle N) W r) :
    ConjectureA (bidirCycle N) W := by
  classical
  let F (i : I) : TreeFamily (bidirCycle N) := fun r => cycleTree hN r (f i r)
  let θ (α : TreeFamily (bidirCycle N)) : ℝ := ∑ i, if F i = α then w i else 0
  have hmap (q : TreeFamily (bidirCycle N) → ℝ) :
      (∑ α, θ α * q α) = ∑ i, w i * q (F i) := by
    simp only [θ, Finset.sum_mul, ite_mul, zero_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    simp
  refine ⟨θ, ⟨fun α => Finset.sum_nonneg (fun i _ => by
    by_cases h : F i = α <;> simp [h, hn]),
    fun α ha => ?_, ?_⟩, fun r e => ?_⟩
  · apply Finset.sum_eq_zero
    intro i _
    split
    · rename_i hi
      exact Classical.byContradiction (fun hw => ha (hi ▸ hu i hw))
    · rfl
  · have hsum : (∑ α, θ α) = ∑ i, w i := by
      simpa only [mul_one] using hmap (fun _ => 1)
    exact hsum.trans ht
  · rw [hmap]
    let q (k : Fin N) : ℝ := if (cycleTree hN r k).usesEdge e then 1 else 0
    calc
      P_mat (bidirCycle N) W r e =
          ∑ k, (treeWeight W (cycleTree hN r k) / treeSum (bidirCycle N) W r) * q k := by
        unfold P_mat
        rw [← (cycleTreeEquiv hN r).sum_comp, Finset.sum_div]
        apply Finset.sum_congr rfl
        intro k _
        cases he : (cycleTree hN r k).usesEdge e <;> simp [cycleTreeEquiv, q, he]
      _ = ∑ k, (∑ i, if f i r = k then w i else 0) * q k := by
        simp only [hm]
      _ = _ := by
        simp only [Finset.sum_mul, ite_mul, zero_mul]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro i _
        simp [F, q, M_mat]

/-- The selected gap for a subset in the orientation of the affinity.
For affinity below one, the subset is indexed in the reflected cycle. -/
def cycleSubsetGap {N : ℕ} (W : Fin N → Fin N → ℝ)
    (S : Finset (Fin N)) (r : Fin N) : Fin N :=
  if hs : S.Nonempty then
    if cycleAffinity W < 1 then reverseGap.symm (firstGap (reverseRoot r) S hs)
    else firstGap r S hs
  else r

/-- Conditioned Bernoulli weights, with singleton weights at affinity one. -/
def cycleSubsetWeight {N : ℕ} (W : Fin N → Fin N → ℝ) (S : Finset (Fin N)) : ℝ :=
  if 1 < cycleAffinity W then
    conditionedMass (cycleGapProbability W) (cycleAffinity W) S
  else if cycleAffinity W < 1 then
    conditionedMass (fun j => cycleGapProbability W (reverseGap.symm j)) (cycleAffinity W)⁻¹ S
  else ∑ k, if S = {k} then cycleGapProbability W k else 0

/-- The explicit rational weights sum to one and reproduce every tree
probability. Every positive-weight subset selects a uniquely constructable family. -/
theorem cycle_gap_mixture {N : ℕ} (hN : 3 ≤ N)
    (W : Fin N → Fin N → ℝ) (hW : ∀ u v, bidirCycle N u v → 0 < W u v) :
      (∀ S, 0 ≤ cycleSubsetWeight W S) ∧ (∑ S, cycleSubsetWeight W S) = 1 ∧
      (∀ S, cycleSubsetWeight W S ≠ 0 →
        IsUniquelyConstructable _ (fun r => cycleTree hN r (cycleSubsetGap W S r))) ∧
      ∀ r k, (∑ S, if cycleSubsetGap W S r = k then cycleSubsetWeight W S else 0) =
        treeWeight W (cycleTree hN r k) / treeSum (bidirCycle N) W r := by
  classical
  let U := cycleGapProbability W
  let L := cycleAffinity W
  have hL : 0 < L := affinity_pos hW
  have hp (r k : Fin N) :
      treeWeight W (cycleTree hN r k) / treeSum (bidirCycle N) W r = tilted U L r k :=
    cycleTree_probability_factorization_sum hN hW r k
  let _ : NeZero N := ⟨by omega⟩
  have hs : 0 < ∑ j, cycleGapWeight W j :=
    Finset.sum_pos (fun j _ => gapWeight_pos hW j) ⟨0, Finset.mem_univ _⟩
  have hU (j : Fin N) : 0 < U j := div_pos (gapWeight_pos hW j) hs
  have h1 : ∑ j, U j = 1 := by simp only [U, cycleGapProbability, ← Finset.sum_div, div_self hs.ne']
  rcases lt_trichotomy (cycleAffinity W) 1 with hlo | heq | hhi
  · let V (j : Fin N) := U (reverseGap.symm j)
    have hV (j : Fin N) : 0 < V j := hU _
    have hV1 : ∑ j, V j = 1 := ((reverseGap.symm).sum_comp U).trans h1
    have hLi : 1 < L⁻¹ := (one_lt_inv₀ hL).2 hlo
    simp only [cycleSubsetWeight, not_lt_of_ge hlo.le, ite_false, ite_eq_left hlo]
    change (∀ S, 0 ≤ conditionedMass V L⁻¹ S) ∧ (∑ S, conditionedMass V L⁻¹ S) = 1 ∧ _
    refine ⟨conditionedMass_nonneg hV hV1 hLi, conditionedMass_total hV hV1 hLi,
      fun S hw => ?_, fun r k => ?_⟩
    · have hs : S.Nonempty := by
        by_contra h
        exact hw (by simp [conditionedMass, h])
      have he : (fun r => cycleTree hN r (cycleSubsetGap W S r)) =
          alphaMinus hN (S.map reverseGap.symm.toEmbedding) hs.map := by
        funext r
        simp only [cycleSubsetGap, dite_eq_left hs, ite_eq_left hlo, alphaMinus, reverse_firstGap]
      rw [he]
      exact alphaMinus_isUniquelyConstructable _ _ _
    · rw [hp, ← tilted_reverse U L hL.ne', ← conditionedMass_marginal hV hV1 hLi]
      apply Finset.sum_congr rfl
      intro S _
      by_cases hs : S.Nonempty
      · simp [cycleSubsetGap, hs, hlo, Equiv.symm_apply_eq, V, U, L]
      · simp [cycleSubsetGap, hs, conditionedMass]
  · simp only [cycleSubsetWeight, heq, lt_irrefl, ite_false]
    have hone (k : Fin N) : cycleSubsetGap W {k} = fun _ => k := by
      funext r
      have hS : ({k} : Finset (Fin N)).Nonempty := ⟨k, Finset.mem_singleton_self k⟩
      have hk : firstGap r {k} hS = k := Finset.mem_singleton.mp (firstGap_mem r {k} hS)
      simp [cycleSubsetGap, hS, heq, hk]
    refine ⟨fun S => Finset.sum_nonneg (fun k _ => by split <;> first | exact (hU k).le | exact le_rfl),
      ?_, fun S hw => ?_, fun r k => ?_⟩
    · rw [Finset.sum_comm]
      simpa only [Finset.sum_ite_eq', Finset.mem_univ, ite_true] using h1
    · have hex : ∃ k : Fin N, S = {k} := by
        by_contra! h
        exact hw (by simp [h])
      obtain ⟨k, rfl⟩ := hex
      have hS : ({k} : Finset (Fin N)).Nonempty := ⟨k, Finset.mem_singleton_self k⟩
      have he : alphaPlus hN {k} hS = fun r => cycleTree hN r (cycleSubsetGap W {k} r) := by
        funext r
        have hk : firstGap r {k} hS = k := Finset.mem_singleton.mp (firstGap_mem r {k} hS)
        simp [alphaPlus, hone, hk]
      exact he ▸ alphaPlus_isUniquelyConstructable hN {k} hS
    · rw [hp]
      have hl (j : Fin N) : (if r ≤ j then L else 1) = 1 := by
        change (if r ≤ j then cycleAffinity W else 1) = 1
        simp [heq]
      rw [tilted]
      simp only [hl, mul_one, h1, div_one]
      have hdistrib (S : Finset (Fin N)) :
          (if cycleSubsetGap W S r = k then ∑ j, if S = {j} then U j else 0 else 0) =
            ∑ j, if S = {j} then if j = k then U j else 0 else 0 := by
        by_cases h : cycleSubsetGap W S r = k
        · simp only [h, ite_true]
          apply Finset.sum_congr rfl
          intro j _
          by_cases hj : S = {j}
          · subst S
            have hj' : j = k := by simpa only [hone] using h
            simp [hj']
          · simp [hj]
        · simp only [h, ite_false]
          symm
          apply Finset.sum_eq_zero
          intro j _
          by_cases hj : S = {j}
          · subst S
            have hj' : j ≠ k := by simpa only [hone] using h
            simp [hj']
          · simp [hj]
      calc
        _ = ∑ S : Finset (Fin N), ∑ j, if S = {j} then if j = k then U j else 0 else 0 :=
          Finset.sum_congr rfl (fun S _ => hdistrib S)
        _ = _ := by
          rw [Finset.sum_comm]
          simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  · simp only [cycleSubsetWeight, ite_eq_left hhi]
    refine ⟨conditionedMass_nonneg hU h1 hhi, conditionedMass_total hU h1 hhi,
      fun S hw => ?_, fun r k => ?_⟩
    · have hs : S.Nonempty := by
        by_contra h
        exact hw (by simp [conditionedMass, h])
      change IsUniquelyConstructable _ (fun r => cycleTree hN r (cycleSubsetGap W S r))
      simp only [cycleSubsetGap, dite_eq_left hs, not_lt_of_ge hhi.le, ite_false]
      exact alphaPlus_isUniquelyConstructable hN S hs
    · rw [hp, ← conditionedMass_marginal hU h1 hhi]
      apply Finset.sum_congr rfl
      intro S _
      by_cases hs : S.Nonempty
      · simp [cycleSubsetGap, hs, not_lt_of_ge hhi.le, U]
      · simp [cycleSubsetGap, hs, conditionedMass]

theorem conjectureA_bidirCycle (N : ℕ) (hN : 3 ≤ N)
    (W : Fin N → Fin N → ℝ) (hW : ∀ u v, bidirCycle N u v → 0 < W u v) :
    ConjectureA (bidirCycle N) W := by
  obtain ⟨hn, ht, hu, hm⟩ := cycle_gap_mixture hN W hW
  exact conjectureA_of_gap_mixture hN W (cycleSubsetGap W) (cycleSubsetWeight W) hn ht hu hm

theorem conjectureB_bidirCycle (N : ℕ) (hN : 3 ≤ N)
    (W : Fin N → Fin N → ℝ) (hW : ∀ u v, bidirCycle N u v → 0 < W u v) :
    ConjectureB (bidirCycle N) W :=
  (conjectureA_iff_conjectureB (cycle_treeSum_pos hN hW)).mp (conjectureA_bidirCycle N hN W hW)

theorem conjectureC_bidirCycle (N : ℕ) (hN : 3 ≤ N)
    (W : Fin N → Fin N → ℝ) (hW : ∀ u v, bidirCycle N u v → 0 < W u v)
    (d : Fin N × Fin N → ℝ) : ConjectureC (bidirCycle N) W d := by
  obtain ⟨θ, hθ, hb⟩ := conjectureB_bidirCycle N hN W hW
  exact ⟨θ, hθ, hb d⟩

end

end FancherHorowitz
