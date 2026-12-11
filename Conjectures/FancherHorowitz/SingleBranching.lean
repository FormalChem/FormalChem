import Conjectures.FancherHorowitz.MultigraphLifting
import Mathlib.GroupTheory.Perm.Fin

/-! Plackett–Luce
weights give an explicit mixture of strictly dominant tree families. -/

open scoped BigOperators

namespace FancherHorowitz

noncomputable section

section PlackettLuce

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {k : ℕ}

/-- The product of the successive probabilities of drawing the next item. -/
def plWeight (w : Fin k → K) (σ : Equiv.Perm (Fin k)) : K :=
  ∏ t, w (σ t) / ∑ j, if t ≤ j then w (σ j) else 0

theorem plWeight_pos (w : Fin k → K) (hw : ∀ i, 0 < w i) (σ : Equiv.Perm (Fin k)) :
    0 < plWeight w σ := by
  refine Finset.prod_pos fun t _ => div_pos (hw _) ?_
  rw [← Finset.sum_filter]
  exact Finset.sum_pos (fun j _ => hw _) ⟨t, by simp⟩

private def hitPos (σ : Equiv.Perm (Fin k)) (S : Finset (Fin k)) (hS : S.Nonempty) : Fin k :=
  (Finset.univ.filter fun t => σ t ∈ S).min' (by
    obtain ⟨a, ha⟩ := hS
    exact ⟨σ.symm a, by simp [ha]⟩)

/-- The first item of a nonempty set in the ordering given by a permutation. -/
def firstHit (σ : Equiv.Perm (Fin k)) (S : Finset (Fin k)) (hS : S.Nonempty) : Fin k :=
  σ (hitPos σ S hS)

private theorem firstHit_mem (σ : Equiv.Perm (Fin k)) (S : Finset (Fin k)) (hS : S.Nonempty) :
    firstHit σ S hS ∈ S := by
  exact (Finset.mem_filter.mp (Finset.min'_mem (Finset.univ.filter fun t => σ t ∈ S) _)).2

private theorem hitPos_le (σ : Equiv.Perm (Fin k)) (S : Finset (Fin k)) (hS : S.Nonempty)
    {t : Fin k} (ht : σ t ∈ S) : hitPos σ S hS ≤ t :=
  Finset.min'_le _ _ (by simp [ht])

private theorem firstHit_eq (σ : Equiv.Perm (Fin k)) {S : Finset (Fin k)} (hS : S.Nonempty)
    {t : Fin k} (ht : σ t ∈ S) (hle : ∀ j, σ j ∈ S → t ≤ j) :
    firstHit σ S hS = σ t :=
  congrArg σ (le_antisymm (hitPos_le σ S hS ht) (hle _ (firstHit_mem σ S hS)))

private abbrev plCons {n : ℕ} (a : Fin (n + 1)) (τ : Equiv.Perm (Fin n)) :=
  Equiv.Perm.decomposeFin.symm (a, τ)

private abbrev plTail {n : ℕ} (a : Fin (n + 1)) (j : Fin n) :=
  Equiv.swap 0 a j.succ

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem plWeight_cons {n : ℕ} (w : Fin (n + 1) → K) (a : Fin (n + 1))
    (τ : Equiv.Perm (Fin n)) :
    plWeight w (plCons a τ) = (w a / ∑ j, w j) * plWeight (w ∘ plTail a) τ := by
  unfold plWeight
  rw [Fin.prod_univ_succ]
  simp only [Fin.zero_le, ite_true, Equiv.Perm.decomposeFin_symm_apply_zero,
    Equiv.sum_comp (plCons a τ) w]
  congr 1
  apply Finset.prod_congr rfl
  intro t _
  rw [Fin.sum_univ_succ]
  simp [Equiv.Perm.decomposeFin_symm_apply_succ, Fin.succ_le_succ_iff]

theorem sum_plWeight_eq_one (w : Fin k → K) (hw : ∀ i, 0 < w i) :
    ∑ σ : Equiv.Perm (Fin k), plWeight w σ = 1 := by
  induction k with
  | zero => simp [plWeight]
  | succ n ih =>
    rw [← Equiv.Perm.decomposeFin.symm.sum_comp (plWeight w), Fintype.sum_prod_type]
    simp only [plWeight_cons, ← Finset.mul_sum]
    have h (a : Fin (n + 1)) := ih (w ∘ plTail a) (fun j => hw (plTail a j))
    simp only [h, mul_one, ← Finset.sum_div]
    exact div_self (Finset.sum_pos (fun i _ => hw i) Finset.univ_nonempty).ne'

private theorem tail_cover {n : ℕ} (a i : Fin (n + 1)) (hai : a ≠ i) :
    ∃ j, plTail a j = i := by
  let σ := plCons a (Equiv.refl _)
  have hi := σ.apply_symm_apply i
  revert hi
  refine Fin.cases ?_ ?_ (σ.symm i)
  · intro h
    exact (hai (by simpa [σ, Equiv.Perm.decomposeFin_symm_apply_zero] using h)).elim
  · intro j hj
    exact ⟨j, by simpa [σ, Equiv.Perm.decomposeFin_symm_apply_succ] using hj⟩

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem sum_tail_filter {n : ℕ} (w : Fin (n + 1) → K) (a : Fin (n + 1))
    (S : Finset (Fin (n + 1))) (ha : a ∉ S) :
    ∑ j ∈ (Finset.univ.filter fun j : Fin n => plTail a j ∈ S), w (plTail a j) = ∑ j ∈ S, w j := by
  let σ := plCons a (Equiv.refl _)
  have h := Equiv.sum_comp σ (fun j => if j ∈ S then w j else 0)
  rw [Fin.sum_univ_succ] at h
  have hfilter : Finset.univ.filter (fun j => j ∈ S) = S := by ext; simp
  simpa [σ, Equiv.Perm.decomposeFin_symm_apply_zero, Equiv.Perm.decomposeFin_symm_apply_succ,
    ha, ← Finset.sum_filter, hfilter] using h

/-- The first item in any nonempty subset has mass proportional to its weight
within that subset. The identity holds over any linearly ordered field. -/
theorem pl_first_hit_prob (w : Fin k → K) (hw : ∀ i, 0 < w i) (S : Finset (Fin k))
    (i : Fin k) (hi : i ∈ S) :
    ∑ σ : Equiv.Perm (Fin k), (if firstHit σ S ⟨i, hi⟩ = i then plWeight w σ else 0) =
      w i / ∑ j ∈ S, w j := by
  induction k with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    let total := ∑ j, w j
    let sub := ∑ j ∈ S, w j
    have ht : 0 < total := Finset.sum_pos (fun j _ => hw j) Finset.univ_nonempty
    have hs : 0 < sub := Finset.sum_pos (fun j _ => hw j) ⟨i, hi⟩
    rw [← Equiv.Perm.decomposeFin.symm.sum_comp
      (fun σ => if firstHit σ S ⟨i, hi⟩ = i then plWeight w σ else 0), Fintype.sum_prod_type]
    have hterm (a : Fin (n + 1)) :
        (∑ τ : Equiv.Perm (Fin n),
          (if firstHit (plCons a τ) S ⟨i, hi⟩ = i then plWeight w (plCons a τ) else 0)) =
        if a ∈ S then (if a = i then w i / total else 0) else w a / total * (w i / sub) := by
      by_cases ha : a ∈ S
      · have hit (τ : Equiv.Perm (Fin n)) : firstHit (plCons a τ) S ⟨i, hi⟩ = a := by
          simpa only [Equiv.Perm.decomposeFin_symm_apply_zero] using
            firstHit_eq (plCons a τ) ⟨i, hi⟩ (t := 0)
              (by simpa only [Equiv.Perm.decomposeFin_symm_apply_zero] using ha)
              (fun _ _ => Fin.zero_le _)
        by_cases hai : a = i
        · subst a
          simp only [hit, ite_true, hi, plWeight_cons, ← Finset.mul_sum,
            sum_plWeight_eq_one (w ∘ plTail i) (fun j => hw (plTail i j)), mul_one, total]
        · simp [hit, ha, hai]
      · obtain ⟨b, hb⟩ := tail_cover a i (fun h => ha (h.symm ▸ hi))
        let U : Finset (Fin n) := Finset.univ.filter fun j => plTail a j ∈ S
        have hU : b ∈ U := by simp [U, hb, hi]
        have hit (τ : Equiv.Perm (Fin n)) :
            firstHit (plCons a τ) S ⟨i, hi⟩ = plTail a (firstHit τ U ⟨b, hU⟩) := by
          let t := hitPos τ U ⟨b, hU⟩
          have hmem : τ t ∈ U := firstHit_mem τ U ⟨b, hU⟩
          have hsucc (j : Fin n) : plCons a τ j.succ = plTail a (τ j) :=
            Equiv.Perm.decomposeFin_symm_apply_succ τ a j
          refine Eq.trans (firstHit_eq (plCons a τ) ⟨i, hi⟩ (t := t.succ)
            (by rw [hsucc]; exact (Finset.mem_filter.mp hmem).2) ?_) (hsucc t)
          refine Fin.cases (fun h => (ha (by simpa only
            [Equiv.Perm.decomposeFin_symm_apply_zero] using h)).elim) (fun j hj => ?_)
          rw [hsucc] at hj
          exact Fin.succ_le_succ_iff.mpr
            (hitPos_le τ U ⟨b, hU⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩))
        simp only [hit, ← hb, (Equiv.swap 0 a).injective.eq_iff, Fin.succ_inj,
          plWeight_cons, ha, ite_false]
        have he (τ : Equiv.Perm (Fin n)) :
            (if firstHit τ U ⟨b, hU⟩ = b then (w a / total) * plWeight (w ∘ plTail a) τ else 0) =
              (w a / total) * (if firstHit τ U ⟨b, hU⟩ = b then
                plWeight (w ∘ plTail a) τ else 0) := by simp [mul_ite]
        simp only [← show total = ∑ j, w j from rfl, he,
          ← Finset.mul_sum, ih (w ∘ plTail a) (fun j => hw _) U b hU,
          Function.comp_apply, U, sum_tail_filter w a S ha, sub]
    simp only [hterm]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun a => a ∈ S)]
    have hfilter : Finset.univ.filter (fun a => a ∈ S) = S := by ext; simp
    have hleft : (∑ a ∈ S, (if a = i then w i / total else 0)) = w i / total := by
      rw [Finset.sum_eq_single_of_mem i hi (fun a _ ha => ite_eq_right ha), ite_eq_left rfl]
    have hright : ∑ a ∈ Finset.univ.filter (fun a => a ∉ S), w a = total - sub := by
      apply eq_sub_of_add_eq
      rw [add_comm]
      simpa only [hfilter] using
        Finset.sum_filter_add_sum_filter_not Finset.univ (fun a => a ∈ S) w
    calc
      _ = w i / total + (total - sub) / total * (w i / sub) := by
        congr 1
        · refine (Finset.sum_congr rfl (fun a ha => ite_eq_left (Finset.mem_filter.mp ha).2)).trans ?_
          rw [hfilter, hleft]
        · rw [← hright, Finset.sum_div, Finset.sum_mul]
          exact Finset.sum_congr rfl (fun a ha => ite_eq_right (Finset.mem_filter.mp ha).2)
      _ = w i / sub := by field_simp; ring

end PlackettLuce

section SingleBranching

variable {N k : ℕ} {G : Fin N → Fin N → Prop} [DecidableRel G] {s r : Fin N}

/-- Out-neighbors of a vertex in a finite simple digraph. -/
def outNeighbors (G : Fin N → Fin N → Prop) [DecidableRel G] (v : Fin N) : Finset (Fin N) :=
  Finset.univ.filter (G v)

@[simp] theorem mem_outNeighbors {u v : Fin N} : u ∈ outNeighbors G v ↔ G v u := by
  simp [outNeighbors]

variable (hSingle : ∀ v, v ≠ s → (outNeighbors G v).card ≤ 1)

include hSingle in
private theorem deterministic_parent {v u u' : Fin N} (hv : v ≠ s) (hu : G v u) (hu' : G v u') :
    u = u' :=
  Finset.card_le_one.mp (hSingle v hv) _ (mem_outNeighbors.mpr hu) _ (mem_outNeighbors.mpr hu')

include hSingle in
private theorem tree_eq_of_branch_parent {T U : RootedTree G r} (h : T.parent s = U.parent s) :
    T = U := by
  apply RootedTree.ext
  funext v
  by_cases hv : v = r
  · subst v
    rw [T.root_fixed, U.root_fixed]
  · by_cases hs : v = s
    · simpa [hs] using h
    · exact deterministic_parent hSingle hs (T.valid_edge _ hv) (U.valid_edge _ hv)

private theorem singleBranching_treeSum_pos {W : Fin N → Fin N → ℝ}
    (hW : ∀ u v, G u v → 0 < W u v) (base : TreeFamily G) (r : Fin N) :
    0 < treeSum G W r :=
  Finset.sum_pos (fun T _ => Finset.prod_pos fun _ hv =>
    hW _ _ (T.valid_edge _ (Finset.mem_erase.mp hv).1)) ⟨base r, Finset.mem_univ _⟩

include hSingle in
private theorem treeWeight_branch (base : RootedTree G s) (hr : r ≠ s)
    (W : Fin N → Fin N → ℝ) (T : RootedTree G r) :
    treeWeight W T =
      (∏ v ∈ (Finset.univ.erase r).erase s, W v (base.parent v)) * W s (T.parent s) := by
  rw [treeWeight, ← Finset.prod_erase_mul _ _ (Finset.mem_erase.mpr ⟨Ne.symm hr, Finset.mem_univ _⟩)]
  congr 1
  apply Finset.prod_congr rfl
  intro v hv
  obtain ⟨hvs, hvr⟩ := Finset.mem_erase.mp hv
  rw [deterministic_parent hSingle hvs (T.valid_edge _ (Finset.mem_erase.mp hvr).1)
    (base.valid_edge _ hvs)]

variable (enum : Fin k ≃ ↥(outNeighbors G s)) (hr : r ≠ s)

private def branchIndex (T : RootedTree G r) : Fin k :=
  enum.symm ⟨T.parent s, mem_outNeighbors.mpr (T.valid_edge s (Ne.symm hr))⟩

private theorem branchIndex_spec (T : RootedTree G r) :
    (enum (branchIndex enum hr T)).val = T.parent s :=
  congrArg Subtype.val (enum.apply_symm_apply _)

include hSingle in
private theorem branchIndex_injective : Function.Injective (branchIndex enum hr) :=
  fun T U h => tree_eq_of_branch_parent hSingle
    (by rw [← branchIndex_spec enum hr T, ← branchIndex_spec enum hr U, h])

private def feasibleBranches : Finset (Fin k) :=
  Finset.univ.image (branchIndex enum hr)

private theorem branchIndex_mem (T : RootedTree G r) :
    branchIndex enum hr T ∈ feasibleBranches enum hr :=
  Finset.mem_image_of_mem _ (Finset.mem_univ _)

private def branchTreeEquiv : RootedTree G r ≃ ↥(feasibleBranches enum hr) :=
  Equiv.ofBijective (fun T => ⟨branchIndex enum hr T, branchIndex_mem enum hr T⟩)
    ⟨fun _ _ h => branchIndex_injective hSingle enum hr (congrArg Subtype.val h),
      fun ⟨i, hi⟩ => by
        obtain ⟨T, _, he⟩ := Finset.mem_image.mp hi
        exact ⟨T, Subtype.ext he⟩⟩

private def permutationFamily (base : TreeFamily G) (σ : Equiv.Perm (Fin k)) : TreeFamily G :=
  fun r => if hr : r ≠ s then
    (branchTreeEquiv hSingle enum hr).symm
      ⟨firstHit σ _ ⟨_, branchIndex_mem enum hr (base r)⟩, firstHit_mem σ _ _⟩
    else base r

private theorem permutationFamily_index (base : TreeFamily G) (σ : Equiv.Perm (Fin k)) :
    branchIndex enum hr (permutationFamily hSingle enum base σ r) =
      firstHit σ _ ⟨_, branchIndex_mem enum hr (base r)⟩ := by
  simp only [permutationFamily, dite_eq_left hr]
  exact congrArg Subtype.val ((branchTreeEquiv hSingle enum hr).apply_symm_apply _)

private theorem permutationFamily_dominant (base : TreeFamily G) (σ : Equiv.Perm (Fin k)) :
    IsDominant G (permutationFamily hSingle enum base σ) := by
  let V (v u : Fin N) : ℝ := if v = s then
    if hu : u ∈ outNeighbors G s then (2 : ℝ) ^ (k - 1 - (σ.symm (enum.symm ⟨u, hu⟩)).val)
    else 1 else 1
  refine ⟨V, fun v u _ => ?_, fun r T hT => ?_⟩
  · unfold V
    split
    · split
      · exact pow_pos (by norm_num) _
      · exact zero_lt_one
    · exact zero_lt_one
  · by_cases hr : r = s
    · subst r
      exact (hT (tree_eq_of_branch_parent hSingle (by rw [RootedTree.root_fixed,
        RootedTree.root_fixed]))).elim
    have hWeight (U : RootedTree G r) :
        treeWeight V U = 2 ^ (k - 1 - (σ.symm (branchIndex enum hr U)).val) := by
      rw [treeWeight_branch hSingle (base s) hr]
      have hprod : ∏ v ∈ (Finset.univ.erase r).erase s, V v ((base s).parent v) = 1 :=
        Finset.prod_eq_one fun v hv => by simp [V, (Finset.mem_erase.mp hv).1]
      simp only [hprod, one_mul, V, ite_true, dite_eq_left
        (mem_outNeighbors.mpr (U.valid_edge s (Ne.symm hr))), branchIndex]
    rw [hWeight, hWeight, permutationFamily_index hSingle enum hr]
    let S := feasibleBranches enum hr
    let hS : S.Nonempty := ⟨_, branchIndex_mem enum hr (base r)⟩
    have hle : hitPos σ S hS ≤ σ.symm (branchIndex enum hr T) :=
      hitPos_le σ S hS (by simpa using branchIndex_mem enum hr T)
    have hne : hitPos σ S hS ≠ σ.symm (branchIndex enum hr T) := by
      intro he
      apply hT (branchIndex_injective hSingle enum hr ?_)
      rw [permutationFamily_index hSingle enum hr]
      simpa [firstHit, ← he, S, hS] using (σ.apply_symm_apply (branchIndex enum hr T)).symm
    have hlt := lt_of_le_of_ne hle hne
    change (hitPos σ S hS).val < (σ.symm (branchIndex enum hr T)).val at hlt
    simp only [firstHit, Equiv.symm_apply_apply]
    apply pow_lt_pow_right₀ (by norm_num)
    change k - 1 - (σ.symm (branchIndex enum hr T)).val < k - 1 - (hitPos σ S hS).val
    have := (σ.symm (branchIndex enum hr T)).isLt
    omega

/-- Each tree is drawn with its normalized weight at a fixed root. -/
private theorem permutationFamily_tree_mass (base : TreeFamily G) (W : Fin N → Fin N → ℝ)
    (hW : ∀ u v, G u v → 0 < W u v) (T : RootedTree G r) :
    (∑ σ : Equiv.Perm (Fin k), if permutationFamily hSingle enum base σ r = T
      then plWeight (fun i => W s (enum i).val) σ else 0) = treeWeight W T / treeSum G W r := by
  let w (i : Fin k) := W s (enum i).val
  have hw (i : Fin k) : 0 < w i := hW _ _ (mem_outNeighbors.mp (enum i).property)
  by_cases hr : r = s
  · subst r
    have hEq (U : RootedTree G s) : U = T :=
      tree_eq_of_branch_parent hSingle (by rw [U.root_fixed, T.root_fixed])
    have hSum : treeSum G W s = treeWeight W T :=
      Finset.sum_eq_single_of_mem T (Finset.mem_univ _) (fun U _ h => (h (hEq U)).elim)
    have hpos := singleBranching_treeSum_pos hW base s
    rw [hSum] at hpos
    rw [hSum, div_self hpos.ne']
    simpa only [hEq, ite_true] using sum_plWeight_eq_one w hw
  · let S := feasibleBranches enum hr
    let common := ∏ v ∈ (Finset.univ.erase r).erase s, W v ((base s).parent v)
    have hcommon : 0 < common := Finset.prod_pos fun v hv =>
      hW _ _ ((base s).valid_edge v (Finset.mem_erase.mp hv).1)
    have hweight (U : RootedTree G r) :
        treeWeight W U = common * w (branchIndex enum hr U) := by
      rw [treeWeight_branch hSingle (base s) hr]
      simp only [common, w, branchIndex_spec]
    have hsum : treeSum G W r = common * ∑ i ∈ S, w i := by
      simp only [treeSum, hweight, ← Finset.mul_sum]
      congr 1
      exact ((branchTreeEquiv hSingle enum hr).sum_comp
        (fun i : ↥S => w i.val)).trans (Finset.sum_coe_sort S w)
    have heq (σ : Equiv.Perm (Fin k)) :
        permutationFamily hSingle enum base σ r = T ↔
          firstHit σ S ⟨_, branchIndex_mem enum hr T⟩ = branchIndex enum hr T := by
      rw [← (branchIndex_injective hSingle enum hr).eq_iff,
        permutationFamily_index hSingle enum hr]
    rw [hweight, hsum, mul_div_mul_left _ _ hcommon.ne']
    simpa only [heq] using pl_first_hit_prob w hw S (branchIndex enum hr T)
      (branchIndex_mem enum hr T)

/-- Plackett–Luce permutations give a dominant mixture on a strongly connected
loopless digraph with at most one vertex of out-degree greater than one. -/
theorem conjectureADom_singleBranching (G : Fin N → Fin N → Prop) [DecidableRel G]
    (_hLoop : ∀ u, ¬ G u u) (hSC : ∀ u v, Relation.ReflTransGen G u v)
    (s : Fin N) (hSingle : ∀ v, v ≠ s → (outNeighbors G v).card ≤ 1)
    (W : Fin N → Fin N → ℝ) (hW : ∀ u v, G u v → 0 < W u v) : ConjectureADom G W := by
  classical
  let base (r : Fin N) := (trees_of_strongly_connected hSC r).some
  let enum := (outNeighbors G s).equivFin.symm
  let family := permutationFamily hSingle enum base
  let w := fun i => W s (enum i).val
  let θ (α : TreeFamily G) := ∑ σ, if family σ = α then plWeight w σ else 0
  have hw (i : Fin _) : 0 < w i := hW _ _ (mem_outNeighbors.mp (enum i).property)
  have hpush (q : TreeFamily G → ℝ) : (∑ α, θ α * q α) = ∑ σ, plWeight w σ * q (family σ) := by
    simp only [θ, Finset.sum_mul, ite_mul, zero_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun σ _ => by simp
  refine ⟨θ, fun α => Finset.sum_nonneg (fun σ _ => by split <;> simp [(plWeight_pos w hw σ).le]),
    fun α hα => ?_, by simpa only [mul_one, sum_plWeight_eq_one w hw] using hpush (fun _ => 1),
    fun r e => ?_⟩
  · have h (σ) : family σ ≠ α := fun he => hα (he ▸ permutationFamily_dominant hSingle enum base σ)
    simp [θ, h]
  · rw [hpush (fun α => M_mat α r e)]
    calc
      P_mat G W r e =
          ∑ T : RootedTree G r, (∑ σ, if family σ r = T then plWeight w σ else 0) *
            (if T.usesEdge e then 1 else 0) := by
        simp only [P_mat, Finset.sum_div]
        exact Finset.sum_congr rfl fun T _ => by
          have h : (∑ σ, if family σ r = T then plWeight w σ else 0) =
              treeWeight W T / treeSum G W r :=
            permutationFamily_tree_mass hSingle enum base W hW T
          rw [h]
          split <;> simp
      _ = _ := by
        simp only [Finset.sum_mul, ite_mul, zero_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun σ _ => by simp [M_mat]

theorem conjectures_singleBranching (G : Fin N → Fin N → Prop) [DecidableRel G]
    (hLoop : ∀ u, ¬ G u u) (hSC : ∀ u v, Relation.ReflTransGen G u v)
    (s : Fin N) (hSingle : ∀ v, v ≠ s → (outNeighbors G v).card ≤ 1)
    (W : Fin N → Fin N → ℝ) (hW : ∀ u v, G u v → 0 < W u v) :
    ConjectureA G W ∧ ConjectureB G W ∧ ∀ d, ConjectureC G W d := by
  have hA := (conjectureADom_singleBranching G hLoop hSC s hSingle W hW).toConjectureA
  have hB := (conjectureA_iff_conjectureB (singleBranching_treeSum_pos hW
    (fun r => (trees_of_strongly_connected hSC r).some))).mp hA
  exact ⟨hA, hB, fun d => by obtain ⟨θ, hθ, hm⟩ := hB; exact ⟨θ, hθ, hm d⟩⟩

/-- A single-branching block can be joined at a cut vertex to any block with
the dominant mixture property for all positive rates. -/
theorem conjectureADom_wedge_singleBranching {a b : ℕ}
    (G₁ : Fin (a + 1) → Fin (a + 1) → Prop) (G₂ : Fin (b + 1) → Fin (b + 1) → Prop)
    [DecidableRel G₁] [DecidableRel G₂] (hLoop₁ : ∀ u, ¬ G₁ u u) (hLoop₂ : ∀ u, ¬ G₂ u u)
    (hSC : ∀ u v, Relation.ReflTransGen G₁ u v) (s : Fin (a + 1))
    (hSingle : ∀ v, v ≠ s → (outNeighbors G₁ v).card ≤ 1)
    (h₂ : ∀ V, (∀ u v, G₂ u v → 0 < V u v) → ConjectureADom G₂ V)
    (W : Fin (a + b + 1) → Fin (a + b + 1) → ℝ)
    (hW : ∀ u v, wedgeDigraph G₁ G₂ u v → 0 < W u v) : ConjectureADom (wedgeDigraph G₁ G₂) W :=
  conjectureADom_wedge hLoop₁ hLoop₂ (conjectureADom_singleBranching G₁ hLoop₁ hSC s hSingle) h₂ W hW

theorem multiConjectures_singleBranching_all_multigraphs {C : Type*} [Fintype C] [DecidableEq C]
    (M : MultiDigraph N C) (hSC : ∀ u v, Relation.ReflTransGen M.underlying u v)
    (s : Fin N) (hSingle : ∀ v, v ≠ s → (outNeighbors M.underlying v).card ≤ 1)
    (W : C → ℝ) (hW : ∀ c, 0 < W c) :
    MultiConjectureADom M W ∧ MultiConjectureA M W ∧ MultiConjectureB M W ∧
      ∀ d, MultiConjectureC M W d := by
  have hd := multiConjectureADom_of_underlying M W hW
    (conjectureADom_singleBranching M.underlying M.underlying_loopless hSC s hSingle
      (M.aggRate W) (fun _ _ => M.aggRate_pos hW))
  have hA := multiConjectureADom_to_A hd
  exact ⟨hd, hA, (multiConjectureA_iff_multiConjectureB M W).mp hA, multiConjectureA_to_C hA⟩

private theorem exists_singleBranching_of_excess (G : Fin N → Fin N → Prop) [DecidableRel G]
    (hN : 2 ≤ N) (hExcess : ∑ v, ((outNeighbors G v).card - 1) ≤ 1) :
    ∃ s, ∀ v, v ≠ s → (outNeighbors G v).card ≤ 1 := by
  by_cases h : ∃ s, 1 < (outNeighbors G s).card
  · obtain ⟨s, hs⟩ := h
    refine ⟨s, fun v hv => ?_⟩
    have h := Finset.single_le_sum (fun (x : Fin N) (_ : x ∈ Finset.univ.erase s) =>
      Nat.zero_le ((outNeighbors G x).card - 1)) (Finset.mem_erase.mpr ⟨hv, Finset.mem_univ _⟩)
    rw [← Finset.sum_erase_add Finset.univ (fun x => (outNeighbors G x).card - 1)
      (Finset.mem_univ s)] at hExcess
    omega
  · exact ⟨⟨0, by omega⟩, fun v _ => le_of_not_gt (fun hv => h ⟨v, hv⟩)⟩

/-- The degree-excess bound includes every strongly connected bicyclic digraph,
with any cut-vertex structure. -/
theorem conjectureADom_bicyclic_no_cut (G : Fin N → Fin N → Prop) [DecidableRel G]
    (hN : 2 ≤ N) (hLoop : ∀ u, ¬ G u u) (hSC : ∀ u v, Relation.ReflTransGen G u v)
    (hExcess : ∑ v, ((outNeighbors G v).card - 1) ≤ 1)
    (W : Fin N → Fin N → ℝ) (hW : ∀ u v, G u v → 0 < W u v) : ConjectureADom G W := by
  obtain ⟨s, hs⟩ := exists_singleBranching_of_excess G hN hExcess
  exact conjectureADom_singleBranching G hLoop hSC s hs W hW

private theorem excess_le_one_of_edge_count (G : Fin N → Fin N → Prop) [DecidableRel G]
    (hN : 2 ≤ N) (hSC : ∀ u v, Relation.ReflTransGen G u v)
    (hEdges : ∑ v, (outNeighbors G v).card ≤ N + 1) :
    ∑ v, ((outNeighbors G v).card - 1) ≤ 1 := by
  have hpos (v : Fin N) : 1 ≤ (outNeighbors G v).card := by
    obtain ⟨r, hr⟩ := @exists_ne (Fin N) (Fin.nontrivial_iff_two_le.mpr hN) v
    obtain ⟨T⟩ := trees_of_strongly_connected hSC r
    exact Finset.card_pos.mpr ⟨_, mem_outNeighbors.mpr (T.valid_edge v hr.symm)⟩
  have hsum : (∑ v, ((outNeighbors G v).card - 1)) + N = ∑ v, (outNeighbors G v).card := by
    calc
      _ = (∑ v, ((outNeighbors G v).card - 1)) + ∑ _ : Fin N, 1 := by simp
      _ = _ := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun v _ => Nat.sub_add_cancel (hpos v)
  omega

theorem conjectureADom_of_edge_count_le (G : Fin N → Fin N → Prop) [DecidableRel G]
    (hN : 2 ≤ N) (hLoop : ∀ u, ¬ G u u) (hSC : ∀ u v, Relation.ReflTransGen G u v)
    (hEdges : ∑ v, (outNeighbors G v).card ≤ N + 1)
    (W : Fin N → Fin N → ℝ) (hW : ∀ u v, G u v → 0 < W u v) : ConjectureADom G W :=
  conjectureADom_bicyclic_no_cut G hN hLoop hSC (excess_le_one_of_edge_count G hN hSC hEdges) W hW

/-- The bicyclic bound may count the individual channels of a multigraph. -/
theorem multiConjectures_bicyclic {C : Type*} [Fintype C] [DecidableEq C] (M : MultiDigraph N C)
    (hN : 2 ≤ N) (hSC : ∀ u v, Relation.ReflTransGen M.underlying u v)
    (hEdges : Fintype.card C ≤ N + 1) (W : C → ℝ) (hW : ∀ c, 0 < W c) :
    MultiConjectureADom M W ∧ MultiConjectureA M W ∧ MultiConjectureB M W ∧
      ∀ d, MultiConjectureC M W d := by
  have hcard (v : Fin N) :
      (outNeighbors M.underlying v).card ≤ (Finset.univ.filter fun c => M.src c = v).card := by
    have he : outNeighbors M.underlying v =
        (Finset.univ.filter fun c => M.src c = v).image M.tgt := by
      ext u
      simp [MultiDigraph.underlying]
    rw [he]
    exact Finset.card_image_le
  have hTotal : ∑ v, (outNeighbors M.underlying v).card ≤ N + 1 := by
    calc
      _ ≤ ∑ v, (Finset.univ.filter fun c => M.src c = v).card :=
        Finset.sum_le_sum fun v _ => hcard v
      _ = Fintype.card C := by rw [Finset.sum_card_fiberwise_eq_card_filter]; simp
      _ ≤ _ := hEdges
  obtain ⟨s, hs⟩ := exists_singleBranching_of_excess M.underlying hN
    (excess_le_one_of_edge_count M.underlying hN hSC hTotal)
  exact multiConjectures_singleBranching_all_multigraphs M hSC s hs W hW

end SingleBranching

end

end FancherHorowitz
