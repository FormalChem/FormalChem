import Conjectures.FancherHorowitz.BinaryCutConjectureC
import Conjectures.FancherHorowitz.MultigraphLifting
import Mathlib.Dynamics.PeriodicPts.Defs

open scoped BigOperators
open Function Relation

namespace FancherHorowitz

noncomputable section

variable {N : ℕ} {G : Fin N → Fin N → Prop}

/-- The successor permutation of a simple directed cycle has a single orbit. -/
structure SimpleDirectedCycle (G : Fin N → Fin N → Prop) where
  vertices : Finset (Fin N)
  nonempty : vertices.Nonempty
  next : Equiv.Perm ↥vertices
  edge : ∀ x : ↥vertices, G x (next x)
  orbit : ∀ x y : ↥vertices, ∃ k : ℕ, (next^[k]) x = y

private theorem positive_cycle (q : Fin N → Fin N → ℝ)
    (hq : ∀ x y, 0 ≤ q x y) (hs : ∀ x y, ¬ G x y → q x y = 0)
    (hb : ∀ x, ∑ y, q x y = ∑ y, q y x)
    (hne : ∃ x y, 0 < q x y) :
    ∃ C : SimpleDirectedCycle G, ∀ x : ↥C.vertices, 0 < q x (C.next x) := by
  classical
  let active (x : Fin N) := ∃ y, 0 < q x y
  have step (x : Fin N) (hx : active x) : ∃ y, 0 < q x y ∧ active y := by
    obtain ⟨y, hy⟩ := hx
    have hp : 0 < ∑ z, q y z := by
      rw [hb y]
      exact hy.trans_le (Finset.single_le_sum (fun z _ => hq z y) (Finset.mem_univ x))
    have ha : active y := by
      by_contra hh
      exact (not_lt_of_ge (Finset.sum_nonpos fun z _ => le_of_not_gt (fun hz => hh ⟨z, hz⟩))) hp
    exact ⟨y, hy, ha⟩
  let p (x : Fin N) := if h : active x then (step x h).choose else x
  have hp (x) (hx : active x) : 0 < q x (p x) ∧ active (p x) := by
    simpa only [p, dite_eq_left hx] using (step x hx).choose_spec
  have hactive (x) (hx : active x) (k : ℕ) : active ((p^[k]) x) := by
    induction k with
    | zero => exact hx
    | succ k ih => rw [iterate_succ_apply']; exact (hp _ ih).2
  obtain ⟨a, ha⟩ := hne
  obtain ⟨i, j, hij, he⟩ := Finite.exists_ne_map_eq_of_infinite (fun k : ℕ => (p^[k]) a)
  have repeatPoint {i j : ℕ} (hij : i < j) (he : (p^[i]) a = (p^[j]) a) :
      ∃ z, active z ∧ z ∈ periodicPts p := by
    refine ⟨(p^[i]) a, hactive a ha _, mk_mem_periodicPts (n := j - i) (by omega) ?_⟩
    change (p^[j - i]) ((p^[i]) a) = (p^[i]) a
    rwa [← iterate_add_apply, Nat.sub_add_cancel hij.le, eq_comm]
  obtain ⟨z, hz, hper⟩ := (lt_or_gt_of_ne hij).elim
    (fun h => repeatPoint h he) (fun h => repeatPoint h he.symm)
  let s := Finset.univ.filter fun x => x ∈ periodicOrbit p z
  have hs' (x : Fin N) : x ∈ s ↔ x ∈ periodicOrbit p z := by simp [s]
  let f (x : ↥s) : ↥s :=
    ⟨p x, (hs' _).mpr (by
      have hx := (hs' _).mp x.property
      obtain ⟨k, hk⟩ := (mem_periodicOrbit_iff hper).mp hx
      exact (mem_periodicOrbit_iff hper).mpr ⟨k + 1, by rw [iterate_succ_apply', hk]⟩)⟩
  -- Membership can be read from any starting point on the same orbit.
  have reachOrbit (x y : ↥s) : ∃ k, (p^[k]) x.val = y.val := by
    obtain ⟨i, hi⟩ := (mem_periodicOrbit_iff hper).mp ((hs' _).mp x.property)
    have hy := (hs' _).mp y.property
    rw [← periodicOrbit_apply_iterate_eq hper i, hi] at hy
    have hperx : x.val ∈ periodicPts p := by
      obtain ⟨n, hn, hp⟩ := hper
      rw [← hi]
      exact mk_mem_periodicPts hn (hp.apply_iterate i)
    exact (mem_periodicOrbit_iff hperx).mp hy
  have hsurj : Surjective f := by
    intro y
    obtain ⟨k, hk⟩ := reachOrbit (f y) y
    refine ⟨⟨(p^[k]) y.val, (hs' _).mpr ?_⟩, Subtype.ext ?_⟩
    · obtain ⟨i, hi⟩ := (mem_periodicOrbit_iff hper).mp ((hs' _).mp y.property)
      exact (mem_periodicOrbit_iff hper).mpr ⟨k + i, by rw [iterate_add_apply, hi]⟩
    · change p ((p^[k]) y.val) = y.val
      rw [← iterate_succ_apply' p k y.val, iterate_succ_apply]
      exact hk
  let perm := Equiv.ofBijective f ⟨Finite.injective_iff_surjective.mpr hsurj, hsurj⟩
  have hpos (x : ↥s) : 0 < q x (perm x) := by
    obtain ⟨k, hk⟩ := (mem_periodicOrbit_iff hper).mp ((hs' _).mp x.property)
    exact (hp x (hk ▸ hactive z hz k)).1
  refine ⟨⟨s, ⟨z, (hs' _).mpr (self_mem_periodicOrbit hper)⟩, perm,
    fun x => by by_contra h; exact (hpos x).ne' (hs _ _ h), ?_⟩, hpos⟩
  intro x y
  obtain ⟨k, hk⟩ := reachOrbit x y
  have hiter (k : ℕ) : ((perm^[k]) x).val = (p^[k]) x.val := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [iterate_succ_apply', iterate_succ_apply']
      change p (((perm^[k]) x).val) = _
      rw [ih]
  exact ⟨k, Subtype.ext ((hiter k).trans hk)⟩

private def cycleFlux (C : SimpleDirectedCycle G) (a b : Fin N) : ℝ :=
  if ha : a ∈ C.vertices then if (C.next ⟨a, ha⟩).val = b then 1 else 0 else 0

private theorem cycleFlux_sum (C : SimpleDirectedCycle G) (c : Fin N → Fin N → ℝ) :
    (∑ a, ∑ b, cycleFlux C a b * c a b) = ∑ x : ↥C.vertices, c x (C.next x) := by
  classical
  calc
    _ = ∑ a ∈ C.vertices, (∑ b, cycleFlux C a b * c a b) := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro a _ ha
      simp [cycleFlux, ha]
    _ = _ := by
      rw [← Finset.sum_coe_sort]
      apply Finset.sum_congr rfl
      intro x _
      simp [cycleFlux, x.property]

private theorem cycleFlux_balanced (C : SimpleDirectedCycle G) (a : Fin N) :
    ∑ b, cycleFlux C a b = ∑ b, cycleFlux C b a := by
  classical
  have hcol : (∑ b, cycleFlux C b a) = ∑ x : ↥C.vertices,
      if (C.next x).val = a then (1 : ℝ) else 0 := by
    calc
      _ = ∑ b ∈ C.vertices, cycleFlux C b a := by
        symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro b _ hb
        simp [cycleFlux, hb]
      _ = _ := by
        rw [← Finset.sum_coe_sort]
        exact Finset.sum_congr rfl fun x _ => by simp [cycleFlux, x.property]
  rw [hcol, ← C.next.symm.sum_comp]
  simp only [Equiv.apply_symm_apply]
  by_cases ha : a ∈ C.vertices
  · have he (x : ↥C.vertices) : x.val = a ↔ x = ⟨a, ha⟩ := ⟨fun h => Subtype.ext h, congrArg Subtype.val⟩
    simp [cycleFlux, ha, he]
  · have he (x : ↥C.vertices) : x.val ≠ a := fun h => ha (h ▸ x.property)
    simp [cycleFlux, ha, he]

/-- A nonnegative circulation has nonnegative cost if every simple directed cycle does. -/
theorem circulation_sum_nonneg_of_cycles (G : Fin N → Fin N → Prop)
    (q c : Fin N → Fin N → ℝ) (hq : ∀ a b, 0 ≤ q a b)
    (hs : ∀ a b, ¬ G a b → q a b = 0)
    (hb : ∀ a, ∑ b, q a b = ∑ b, q b a)
    (hc : ∀ C : SimpleDirectedCycle G, 0 ≤ ∑ x : ↥C.vertices, c x (C.next x)) :
    0 ≤ ∑ a, ∑ b, q a b * c a b := by
  classical
  let support (q : Fin N → Fin N → ℝ) : Finset (Fin N × Fin N) :=
    Finset.univ.filter fun e => 0 < q e.1 e.2
  generalize hk : (support q).card = k
  induction k using Nat.strong_induction_on generalizing q with
  | ind k ih =>
    by_cases he : ∃ a b, 0 < q a b
    · obtain ⟨C, hC⟩ := positive_cycle q hq hs hb he
      let : Nonempty ↥C.vertices := ⟨⟨C.nonempty.choose, C.nonempty.choose_spec⟩⟩
      obtain ⟨v, _, hv⟩ := Finset.exists_min_image Finset.univ
        (fun x : ↥C.vertices => q x (C.next x)) Finset.univ_nonempty
      let m := q v (C.next v)
      let q' (a b : Fin N) := q a b - m * cycleFlux C a b
      have arc (a b) (ha : a ∈ C.vertices) (h : (C.next ⟨a, ha⟩).val = b) :
          m ≤ q a b ∧ G a b := by
        subst b
        exact ⟨hv ⟨a, ha⟩ (Finset.mem_univ _), C.edge ⟨a, ha⟩⟩
      have hnn (a b) : 0 ≤ q' a b := by
        unfold q' cycleFlux
        split
        · rename_i ha
          split
          · rename_i h
            simpa using sub_nonneg.mpr (arc a b ha h).1
          · simpa using hq a b
        · simpa using hq a b
      have hle (a b) : q' a b ≤ q a b := by
        have h : 0 ≤ cycleFlux C a b := by
          unfold cycleFlux
          split <;> (try split) <;> norm_num
        exact sub_le_self _ (mul_nonneg (hC v).le h)
      have hzero (a b) (h : ¬ G a b) : q' a b = 0 :=
        le_antisymm ((hle a b).trans_eq (hs a b h)) (hnn a b)
      have hbal (a) : ∑ b, q' a b = ∑ b, q' b a := by
        simp only [q', Finset.sum_sub_distrib, ← Finset.mul_sum, hb a, cycleFlux_balanced C a]
      have hlt : (support q').card < k := by
        rw [← hk]
        apply Finset.card_lt_card
        refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
        · intro e he
          simp only [support, Finset.mem_filter, Finset.mem_univ, true_and] at *
          exact he.trans_le (hle _ _)
        · intro h
          have hm : (v.val, (C.next v).val) ∈ support q := by simp [support, hC v]
          rw [← h] at hm
          simp [support, q', m, cycleFlux, v.property] at hm
      have hres := ih _ hlt q' hnn hzero hbal rfl
      have hsub : (∑ a, ∑ b, q' a b * c a b) =
          (∑ a, ∑ b, q a b * c a b) - m * ∑ x : ↥C.vertices, c x (C.next x) := by
        simp only [q', sub_mul, mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum, cycleFlux_sum]
      rw [hsub] at hres
      exact (mul_nonneg (hC v).le (hc C)).trans (sub_nonneg.mp hres)
    · push Not at he
      have hz (a b) : q a b = 0 := le_antisymm (he a b) (hq a b)
      simp [hz]

def cutTreeScore {r : Fin N} (T : RootedTree G r) (d : Fin N × Fin N → ℝ) : ℝ :=
  ∑ x ∈ Finset.univ.erase r, d (x, T.parent x)

theorem G_factor_eq_cutTreeScore (d : Fin N × Fin N → ℝ) (α : TreeFamily G) (r : Fin N) :
    G_factor d α r = cutTreeScore (α r) d := by
  rw [G_factor, Fintype.sum_prod_type]
  unfold cutTreeScore
  rw [show Finset.univ.erase r = Finset.univ.filter (· ≠ r) by ext; simp, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : x = r <;> simp [M_mat, RootedTree.usesEdge, hx, eq_comm]

private theorem cutTreeScore_add {r : Fin N} (T : RootedTree G r)
    (A B : Fin N × Fin N → ℝ) (t : ℝ) :
    cutTreeScore T (fun e => A e + t * B e) = cutTreeScore T A + t * cutTreeScore T B := by
  simp only [cutTreeScore, Finset.sum_add_distrib, Finset.mul_sum]

/-- A finite collection of strict score comparisons survives a positive perturbation. -/
private theorem finite_perturbation {I : Type*} [Fintype I] (A B : I → ℝ) :
    ∃ t : ℝ, 0 < t ∧ ∀ i j, A i < A j → A i + t * B i < A j + t * B j := by
  classical
  let bound : Option (I × I) → ℝ := fun x => x.elim 1 fun (i, j) =>
    if A i < A j then (A j - A i) / (|B i - B j| + 1) else 1
  have hpos (x) : 0 < bound x := by
    rcases x with _ | ⟨i, j⟩
    · norm_num [bound]
    · by_cases h : A i < A j
      · simpa [bound, h] using div_pos (sub_pos.mpr h)
          (show 0 < |B i - B j| + 1 by positivity)
      · simp [bound, h]
  obtain ⟨x, _, hx⟩ := Finset.exists_min_image Finset.univ bound ⟨none, Finset.mem_univ _⟩
  refine ⟨bound x, hpos x, fun i j hij => ?_⟩
  have hle : bound x ≤ (A j - A i) / (|B i - B j| + 1) := by
    simpa [bound, hij] using hx (some (i, j)) (Finset.mem_univ _)
  have hmul := (le_div_iff₀ (show 0 < |B i - B j| + 1 by positivity)).mp hle
  have habs := mul_le_mul_of_nonneg_left (le_abs_self (B i - B j)) (hpos x).le
  nlinarith only [hmul, habs, hpos x]

private def cutEdgeIndex (N : ℕ) : (Fin N × Fin N) ↪ ℕ :=
  (finProdFinEquiv : (Fin N × Fin N) ≃ Fin (N * N)).toEmbedding.trans
    ⟨Fin.val, fun _ _ => Fin.ext⟩

private def cutBinaryData (e : Fin N × Fin N) : ℝ := (2 : ℝ) ^ cutEdgeIndex N e

private theorem cutBinaryScore_injective {r : Fin N} :
    Injective (fun T : RootedTree G r => cutTreeScore T cutBinaryData) := by
  intro T U h
  let edges (V : RootedTree G r) := (Finset.univ.erase r).map
    (⟨fun x => (x, V.parent x), fun _ _ hh => congrArg Prod.fst hh⟩ :
      Fin N ↪ Fin N × Fin N)
  have he : edges T = edges U := by
    apply Finset.map_injective (cutEdgeIndex N)
    apply Finset.geomSum_injective (n := 2) le_rfl
    simp only [edges, Finset.sum_map]
    change cutTreeScore T cutBinaryData = cutTreeScore U cutBinaryData at h
    simp only [cutTreeScore, cutBinaryData] at h
    exact_mod_cast h
  apply RootedTree.ext
  funext x
  by_cases hx : x = r
  · subst x
    rw [T.root_fixed, U.root_fixed]
  · have hm : (x, T.parent x) ∈ edges U := he ▸
      Finset.mem_map.mpr ⟨x, Finset.mem_erase.mpr ⟨hx, Finset.mem_univ _⟩, rfl⟩
    obtain ⟨y, _, hy⟩ := Finset.mem_map.mp hm
    change (y, U.parent y) = (x, T.parent x) at hy
    have hyx := congrArg Prod.fst hy
    change y = x at hyx
    subst y
    exact (congrArg Prod.snd hy).symm

theorem lexicographic_dominance [DecidableRel G]
    (hTree : ∀ r, Nonempty (RootedTree G r)) (A B D : Fin N × Fin N → ℝ) :
    ∃ α : TreeFamily G, IsDominant G α ∧ ∀ r (T : RootedTree G r),
      cutTreeScore T A ≤ cutTreeScore (α r) A ∧
      (cutTreeScore T A = cutTreeScore (α r) A →
        cutTreeScore T B ≤ cutTreeScore (α r) B) ∧
      (cutTreeScore T A = cutTreeScore (α r) A →
        cutTreeScore T B = cutTreeScore (α r) B →
        cutTreeScore T D ≤ cutTreeScore (α r) D) := by
  classical
  let I := Σ r, RootedTree G r
  let a (i : I) := cutTreeScore i.2 A
  let b (i : I) := cutTreeScore i.2 B
  let d (i : I) := cutTreeScore i.2 D
  let z (i : I) := cutTreeScore i.2 cutBinaryData
  obtain ⟨t, ht, h₁⟩ := finite_perturbation a b
  let first (i : I) := a i + t * b i
  obtain ⟨u, hu, h₂⟩ := finite_perturbation first d
  let second (i : I) := first i + u * d i
  obtain ⟨v, hv, h₃⟩ := finite_perturbation second z
  let score (i : I) := second i + v * z i
  let x (e : Fin N × Fin N) := ((A e + t * B e) + u * D e) + v * cutBinaryData e
  have hx (r) (T : RootedTree G r) : cutTreeScore T x = score ⟨r, T⟩ := by
    simp only [x, score, second, first, a, b, d, z, cutTreeScore_add]
  have first_lt {i j} (h : first i < first j) : score i < score j := h₃ _ _ (h₂ _ _ h)
  have second_lt {i j} (h : second i < second j) : score i < score j := h₃ _ _ h
  have hinj (r) : Injective (fun T : RootedTree G r => score ⟨r, T⟩) := by
    intro T U h
    have he : second ⟨r, T⟩ = second ⟨r, U⟩ := le_antisymm
      (le_of_not_gt fun hh => (second_lt hh).ne h.symm)
      (le_of_not_gt fun hh => (second_lt hh).ne h)
    apply cutBinaryScore_injective
    change z ⟨r, T⟩ = z ⟨r, U⟩
    simpa only [score, he, add_right_inj, mul_right_inj' hv.ne'] using h
  have hmax (r) : ∃ T : RootedTree G r, ∀ U : RootedTree G r, score ⟨r, U⟩ ≤ score ⟨r, T⟩ := by
    obtain ⟨T⟩ := hTree r
    obtain ⟨U, _, hU⟩ := Finset.exists_max_image Finset.univ
      (fun V : RootedTree G r => score ⟨r, V⟩) ⟨T, Finset.mem_univ _⟩
    exact ⟨U, fun V => hU V (Finset.mem_univ _)⟩
  choose α hα using hmax
  refine ⟨α, ⟨fun x₁ x₂ => Real.exp (x (x₁, x₂)), fun _ _ _ => Real.exp_pos _, ?_⟩, ?_⟩
  · intro r T hne
    simp only [treeWeight, ← Real.exp_sum, Real.exp_lt_exp]
    change cutTreeScore T x < cutTreeScore (α r) x
    rw [hx, hx]
    exact lt_of_le_of_ne (hα r T) (fun h => hne (hinj r h))
  · intro r T
    have hb : first ⟨r, T⟩ ≤ first ⟨r, α r⟩ :=
      le_of_not_gt fun h => (not_lt_of_ge (hα r T)) (first_lt h)
    have hd : second ⟨r, T⟩ ≤ second ⟨r, α r⟩ :=
      le_of_not_gt fun h => (not_lt_of_ge (hα r T)) (second_lt h)
    refine ⟨le_of_not_gt (fun h => (not_lt_of_ge hb) (h₁ _ _ h)), ?_, ?_⟩
    · intro he
      change a ⟨r, T⟩ = a ⟨r, α r⟩ at he
      simpa only [first, he, add_le_add_iff_left, mul_le_mul_iff_right₀ ht] using hb
    · intro ha' hb'
      change a ⟨r, T⟩ = a ⟨r, α r⟩ at ha'
      change b ⟨r, T⟩ = b ⟨r, α r⟩ at hb'
      simpa only [second, first, ha', hb', add_le_add_iff_left, mul_le_mul_iff_right₀ hu] using hd

private def cutExits (S : Finset (Fin N)) {r : Fin N} (T : RootedTree G r) : Finset (Fin N) :=
  (S.erase r).filter fun x => T.parent x ∉ S

private def exitPenalty (S : Finset (Fin N)) (e : Fin N × Fin N) : ℝ :=
  if e.1 ∈ S ∧ e.2 ∉ S then -1 else 0

private theorem exitPenalty_score (S : Finset (Fin N)) {r : Fin N} (T : RootedTree G r) :
    cutTreeScore T (exitPenalty S) = -(cutExits S T).card := by
  have hf : cutExits S T = (Finset.univ.erase r).filter
      (fun x => x ∈ S ∧ T.parent x ∉ S) := by
    ext x
    simp [cutExits, and_assoc]
  rw [hf, ← Finset.sum_boole (R := ℝ), ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun x _ => by by_cases h : x ∈ S ∧ T.parent x ∉ S <;> simp [exitPenalty, h]

private def tailData (S : Finset (Fin N)) (d : Fin N × Fin N → ℝ) (e : Fin N × Fin N) : ℝ :=
  if e.1 ∈ S then d e else 0

private theorem cutTreeScore_split (S : Finset (Fin N)) {r : Fin N}
    (T : RootedTree G r) (d : Fin N × Fin N → ℝ) :
    cutTreeScore T d = cutTreeScore T (tailData S d) + cutTreeScore T (tailData Sᶜ d) := by
  simp only [cutTreeScore, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun x _ => by by_cases hx : x ∈ S <;> simp [tailData, hx]

private theorem tailScore_eq_of_agree (S : Finset (Fin N)) {r : Fin N}
    (T U : RootedTree G r) (d : Fin N × Fin N → ℝ)
    (h : ∀ x ∈ S, x ≠ r → T.parent x = U.parent x) :
    cutTreeScore T (tailData S d) = cutTreeScore U (tailData S d) := by
  apply Finset.sum_congr rfl
  intro x hx
  by_cases hs : x ∈ S
  · rw [h x hs (Finset.mem_erase.mp hx).1]
  · simp [tailData, hs]

private theorem tailScore_changeRoot (S : Finset (Fin N)) {a c : Fin N}
    (T : RootedTree G a) (U : RootedTree G c) (d : Fin N × Fin N → ℝ)
    (ha : a ∈ S) (hc : c ∉ S) (h : ∀ x ∈ S, x ≠ a → T.parent x = U.parent x) :
    cutTreeScore U (tailData S d) = cutTreeScore T (tailData S d) + d (a, U.parent a) := by
  have hs (r : Fin N) (V : RootedTree G r) :
      cutTreeScore V (tailData S d) = ∑ x ∈ S.erase r, d (x, V.parent x) := by
    rw [cutTreeScore, show S.erase r = (Finset.univ.erase r).filter (· ∈ S) by ext; simp,
      Finset.sum_filter]
    rfl
  rw [hs, hs, Finset.erase_eq_of_notMem hc, ← Finset.sum_erase_add _ _ ha]
  congr 1
  exact Finset.sum_congr rfl fun x hx => by
    rw [h x (Finset.mem_erase.mp hx).2 (Finset.mem_erase.mp hx).1]

theorem iterate_reaches_of_agree {p p' : Fin N → Fin N} {x r : Fin N} {k : ℕ} {S : Finset (Fin N)}
    (hxS : x ∈ S) (hk : (p^[k]) x = r)
    (h : ∀ y ∈ S, y ≠ r → p' y = p y ∧ p y ∈ S) :
    ∃ j, (p'^[j]) x = r := by
  induction k generalizing x with
  | zero => exact ⟨0, hk⟩
  | succ k ih =>
    by_cases hx : x = r
    · exact ⟨0, hx⟩
    · obtain ⟨j, hj⟩ := ih (h x hxS hx).2 (by simpa only [iterate_succ_apply] using hk)
      exact ⟨j + 1, by rwa [iterate_succ_apply, (h x hxS hx).1]⟩

/-- Only reachability to the desired root is needed when prescribing tree arcs. -/
theorem tree_of_reaches_root {R : Fin N → Fin N → Prop} {r : Fin N}
    (hR : ∀ v, ReflTransGen R v r) : Nonempty (RootedTree R r) := by
  let R' (x y : Fin N) := R x y ∨ x = r
  have hConn (x y : Fin N) : ReflTransGen R' x y :=
    (ReflTransGen.mono (p := R') (fun _ _ h => Or.inl h) x r (hR x)).tail (Or.inr rfl)
  obtain ⟨T⟩ := trees_of_strongly_connected hConn r
  exact ⟨⟨T.parent, T.root_fixed, fun v hv => (T.valid_edge v hv).resolve_right hv,
    T.reaches_root⟩⟩

private abbrev OutsideArc (G : Fin N → Fin N → Prop) (S : Finset (Fin N)) (x y : Fin N) :=
  x ∉ S ∧ y ∉ S ∧ G x y

private theorem last_exit {S : Finset (Fin N)} {a c : Fin N}
    (ha : a ∈ S) (hc : c ∉ S) (h : ReflTransGen G a c) :
    ∃ u ∈ S, ∃ b ∉ S, G u b ∧ ReflTransGen (OutsideArc G S) b c := by
  have aux (v) (h : ReflTransGen G a v) : v ∈ S ∨
      ∃ u ∈ S, ∃ b ∉ S, G u b ∧ ReflTransGen (OutsideArc G S) b v := by
    induction h with
    | refl => exact Or.inl ha
    | @tail x y _ hxy ih =>
      by_cases hy : y ∈ S
      · exact Or.inl hy
      · obtain hx | ⟨u, hu, b, hb, hub, hp⟩ := ih
        · exact Or.inr ⟨x, hx, y, hy, hxy, .refl⟩
        · by_cases hx : x ∈ S
          · exact Or.inr ⟨x, hx, y, hy, hxy, .refl⟩
          · exact Or.inr ⟨u, hu, b, hb, hub, hp.tail ⟨hx, hy, hxy⟩⟩
  exact (aux c h).resolve_left hc

theorem induced_path {S : Finset (Fin N)} {a x : Fin N}
    (A : InducedInTree G S a) (hx : x ∈ S) {R : Fin N → Fin N → Prop}
    (h : ∀ v ∈ S, v ≠ a → R v (A.parent v)) : ReflTransGen R x a := by
  obtain ⟨k, hk⟩ := A.reaches_root x hx
  induction k generalizing x with
  | zero =>
    change x = a at hk
    subst x
    exact .refl
  | succ k ih =>
    by_cases he : x = a
    · subst x
      exact .refl
    · exact (ih (A.valid_edge x hx he).2 (by simpa only [iterate_succ_apply] using hk)).head
        (h x hx he)

private theorem prescribe_inside {S : Finset (Fin N)} {a c : Fin N}
    (hConn : ∀ x y, ReflTransGen G x y) (A : InducedInTree G S a)
    (p : Fin N → Fin N)
    (hAgree : ∀ x ∈ S, x ≠ a → A.parent x = p x)
    (hFrom : ReflTransGen (fun x y => G x y ∧ (x ∈ S → y = p x)) a c) :
    ∃ T : RootedTree G c, ∀ x ∈ S, x ≠ c → T.parent x = p x := by
  let R (x y : Fin N) := G x y ∧ (x ∈ S → y = p x)
  have hS (x) (hx : x ∈ S) : ReflTransGen R x c :=
    (induced_path A hx (fun v hv hne => ⟨(A.valid_edge v hv hne).1, fun _ => hAgree v hv hne⟩)).trans hFrom
  have hReach (x) : ReflTransGen R x c := by
    induction hConn x a using ReflTransGen.head_induction_on with
    | refl => exact hFrom
    | @head v u he _ ih =>
      by_cases hv : v ∈ S
      · exact hS v hv
      · exact ih.head ⟨he, fun h => (hv h).elim⟩
  obtain ⟨T⟩ := tree_of_reaches_root hReach
  exact ⟨⟨T.parent, T.root_fixed, fun x hx => (T.valid_edge x hx).1, T.reaches_root⟩,
    fun x hx hxc => (T.valid_edge x hxc).2 hx⟩

private theorem outsideTree_with_exit {S : Finset (Fin N)} {a b c : Fin N}
    (hConn : ∀ x y, ReflTransGen G x y)
    (ha : a ∈ S) (hc : c ∉ S) (he : G a b)
    (hPath : ReflTransGen (OutsideArc G S) b c) (A : InducedInTree G S a) :
    ∃ T : RootedTree G c, T.parent a = b ∧
      ∀ x ∈ S, x ≠ a → T.parent x = A.parent x := by
  let p := update A.parent a b
  have hFrom : ReflTransGen (fun x y => G x y ∧ (x ∈ S → y = p x)) a c :=
    (ReflTransGen.mono (p := fun x y => G x y ∧ (x ∈ S → y = p x))
      (fun _ _ (h : OutsideArc G S _ _) => ⟨h.2.2, fun hx => (h.1 hx).elim⟩) b c hPath).head
      ⟨he, fun _ => (update_self a b A.parent).symm⟩
  obtain ⟨T, hT⟩ := prescribe_inside hConn A p
    (fun _ _ hx => (update_of_ne hx _ _).symm) hFrom
  exact ⟨T, (hT a ha (ne_of_mem_of_not_mem ha hc)).trans (update_self _ _ _),
    fun x hx hxa => (hT x hx (ne_of_mem_of_not_mem hx hc)).trans (update_of_ne hxa _ _)⟩

private theorem cutExits_nonempty {S : Finset (Fin N)} {c : Fin N}
    (ha : S.Nonempty) (hc : c ∉ S) (T : RootedTree G c) : (cutExits S T).Nonempty := by
  obtain ⟨a, ha⟩ := ha
  have h (k : ℕ) (u : Fin N) (hu : u ∈ S) (hk : (T.parent^[k]) u = c) :
      (cutExits S T).Nonempty := by
    induction k generalizing u with
    | zero => exact (hc (hk ▸ hu)).elim
    | succ k ih =>
      by_cases hp : T.parent u ∈ S
      · exact ih (T.parent u) hp (by simpa only [iterate_succ_apply] using hk)
      · exact ⟨u, by simp [cutExits, hu, hp, ne_of_mem_of_not_mem hu hc]⟩
  exact h N a ha (T.reaches_root a)

private theorem cutExits_eq_singleton {S : Finset (Fin N)} {a b c : Fin N}
    (ha : a ∈ S) (hb : b ∉ S) (hc : c ∉ S)
    (T : RootedTree G c) (hpa : T.parent a = b)
    (hStay : ∀ x ∈ S, x ≠ a → T.parent x ∈ S) :
    cutExits S T = {a} := by
  ext x
  by_cases hx : x = a
  · subst x
    simp [cutExits, ha, hb, hpa, ne_of_mem_of_not_mem ha hc]
  · by_cases hs : x ∈ S
    · simp [cutExits, hx, hs, hStay x hs hx]
    · simp [cutExits, hx, hs]

private theorem zero_or_one_exit {S : Finset (Fin N)}
    (hS : S.Nonempty) (hConn : ∀ x y, ReflTransGen G x y)
    (hTree : ∀ a ∈ S, Nonempty (InducedInTree G S a)) (r : Fin N) :
    ∃ T : RootedTree G r, (cutExits S T).card = if r ∈ S then 0 else 1 := by
  by_cases hr : r ∈ S
  · obtain ⟨A⟩ := hTree r hr
    obtain ⟨T, hT⟩ := prescribe_inside hConn A A.parent (fun _ _ _ => rfl) .refl
    refine ⟨T, ?_⟩
    rw [ite_eq_left hr, Finset.card_eq_zero]
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨hxr, hxS, hxp⟩ : x ≠ r ∧ x ∈ S ∧ T.parent x ∉ S := by
      simpa [cutExits, and_assoc] using hx
    exact hxp (hT x hxS hxr ▸ (A.valid_edge x hxS hxr).2)
  · obtain ⟨v, hv⟩ := hS
    obtain ⟨a, ha, b, hb, he, hp⟩ := last_exit hv hr (hConn v r)
    obtain ⟨A⟩ := hTree a ha
    obtain ⟨T, hpa, hrest⟩ := outsideTree_with_exit hConn ha hr he hp A
    refine ⟨T, ?_⟩
    rw [ite_eq_right hr, cutExits_eq_singleton ha hb hr T hpa, Finset.card_singleton]
    intro x hx hxa
    rw [hrest x hx hxa]
    exact (A.valid_edge x hx hxa).2

private def induced_of_no_exit {S : Finset (Fin N)} {r : Fin N} (T : RootedTree G r)
    (hT : cutExits S T = ∅) : InducedInTree G S r where
  parent := T.parent
  root_fixed := T.root_fixed
  valid_edge x hx hxr := ⟨T.valid_edge x hxr, by
    by_contra hp
    have : x ∈ cutExits S T := by simp [cutExits, hxr, hx, hp]
    simp [hT] at this⟩
  reaches_root x _ := ⟨N, T.reaches_root x⟩

/-- Keep the outside parents, attach the old root to the entry arc, and
use the prescribed internal tree once the path enters the cut. -/
private def rerootInside {S : Finset (Fin N)} {a c y : Fin N}
    (ha : a ∈ S) (hc : c ∉ S) (hy : y ∈ S) (he : G c y)
    (A : InducedInTree G S a) (B : RootedTree G c) : RootedTree G a := by
  let p (x : Fin N) := if x ∈ S then A.parent x else update B.parent c y x
  have hroot : p a = a := by simp [p, ha, A.root_fixed]
  have hinside (x : Fin N) (hx : x ∈ S) : ∃ k, (p^[k]) x = a := by
    obtain ⟨k, hk⟩ := A.reaches_root x hx
    exact iterate_reaches_of_agree hx hk fun v hv hva =>
      ⟨ite_eq_left hv, (A.valid_edge v hv hva).2⟩
  have hcstep : p c = y := by simp [p, hc]
  have hentry : ∃ k, (p^[k]) c = a := by
    obtain ⟨k, hk⟩ := hinside y hy
    exact ⟨k + 1, by rwa [iterate_succ_apply, hcstep]⟩
  have hreach (k : ℕ) (x : Fin N) (hk : (B.parent^[k]) x = c) :
      ∃ j, (p^[j]) x = a := by
    induction k generalizing x with
    | zero => exact (show x = c from hk).symm ▸ hentry
    | succ k ih =>
      by_cases hx : x ∈ S
      · exact hinside x hx
      · by_cases hxc : x = c
        · exact hxc.symm ▸ hentry
        · obtain ⟨j, hj⟩ := ih (B.parent x) (by simpa only [iterate_succ_apply] using hk)
          exact ⟨j + 1, by rwa [iterate_succ_apply, show p x = B.parent x by simp [p, hx, hxc]]⟩
  refine ⟨p, hroot, ?_, fun x => iterate_eq_fixed_of_exists hroot (hreach N x (B.reaches_root x))⟩
  intro x hxa
  by_cases hx : x ∈ S
  · simpa [p, hx] using (A.valid_edge x hx hxa).1
  · by_cases hxc : x = c
    · subst x
      simpa only [hcstep] using he
    · simpa [p, hx, hxc] using B.valid_edge x hxc

private theorem cutTreeScore_neg {r : Fin N} (T : RootedTree G r) (d : Fin N × Fin N → ℝ) :
    cutTreeScore T (fun e => -d e) = -cutTreeScore T d :=
  Finset.sum_neg_distrib _

private def cutCost (S : Finset (Fin N)) (d : Fin N × Fin N → ℝ)
    (α : TreeFamily G) (a b : Fin N) : ℝ :=
  (cutIndicator S a - cutIndicator S b) * (G_factor d α a + d (a, b))

private theorem connectedSide_excursion [DecidableRel G] (S : Finset (Fin N))
    (hS : S.Nonempty) (hConn : ∀ x y, ReflTransGen G x y)
    (hTree : ∀ a ∈ S, Nonempty (InducedInTree G S a))
    (d : Fin N × Fin N → ℝ) :
    ∃ α : TreeFamily G, IsDominant G α ∧
      ∀ {a b c y}, a ∈ S → b ∉ S → c ∉ S → y ∈ S → G a b → G c y →
        ReflTransGen (OutsideArc G S) b c →
        G_factor d α c + d (c, y) ≤ G_factor d α a + d (a, b) := by
  let inner := tailData S d
  let outer := tailData Sᶜ d
  -- Per root, minimizing exits maximizes the count of internal arcs.
  -- Then minimize the data of the internal tree plus its exit, and maximize outside data.
  obtain ⟨α, hα, hopt⟩ := lexicographic_dominance (trees_of_strongly_connected hConn)
    (exitPenalty S) (fun e => -inner e) outer
  have hexits (r) : (cutExits S (α r)).card = if r ∈ S then 0 else 1 := by
    obtain ⟨T, hT⟩ := zero_or_one_exit hS hConn hTree r
    have h := (hopt r T).1
    rw [exitPenalty_score, exitPenalty_score, neg_le_neg_iff] at h
    have hle : (cutExits S (α r)).card ≤ (cutExits S T).card := by exact_mod_cast h
    rw [hT] at hle
    by_cases hr : r ∈ S
    · rw [ite_eq_left hr] at *
      omega
    · rw [ite_eq_right hr] at *
      have hpos := Finset.card_pos.mpr (cutExits_nonempty hS hr (α r))
      omega
  refine ⟨α, hα, fun {a b c y} ha hb hc hy he hf hp => ?_⟩
  have hzero : cutExits S (α a) = ∅ := Finset.card_eq_zero.mp (by simpa [ha] using hexits a)
  let A := induced_of_no_exit (α a) hzero
  obtain ⟨U, hU, hUrest⟩ := outsideTree_with_exit hConn ha hc he hp A
  have hUc : (cutExits S U).card = 1 := by
    rw [cutExits_eq_singleton ha hb hc U hU, Finset.card_singleton]
    exact fun x hx hxa => hUrest x hx hxa ▸ (A.valid_edge x hx hxa).2
  have hin := (hopt c U).2.1 (by
    rw [exitPenalty_score, exitPenalty_score, hexits, ite_eq_right hc, hUc])
  rw [cutTreeScore_neg, cutTreeScore_neg, neg_le_neg_iff] at hin
  have hUdata := tailScore_changeRoot S (α a) U d ha hc (fun x hx hxa => (hUrest x hx hxa).symm)
  change cutTreeScore U inner = cutTreeScore (α a) inner + d (a, U.parent a) at hUdata
  rw [hUdata, hU] at hin
  let V := rerootInside ha hc hy hf A (α c)
  have hVeq (x) (hx : x ∈ S) : V.parent x = (α a).parent x := by
    change (if x ∈ S then (α a).parent x else update (α c).parent c y x) = _
    rw [ite_eq_left hx]
  have hVexit : cutExits S V = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨hxa, hxS, hxp⟩ : x ≠ a ∧ x ∈ S ∧ V.parent x ∉ S := by
      simpa [cutExits, and_assoc] using hx
    exact hxp (hVeq x hxS ▸ (A.valid_edge x hxS hxa).2)
  have hVinner : cutTreeScore V inner = cutTreeScore (α a) inner :=
    tailScore_eq_of_agree S V (α a) d (fun x hx _ => hVeq x hx)
  have hout := (hopt a V).2.2 (by simp [exitPenalty_score, hVexit, hzero])
    (by rw [cutTreeScore_neg, cutTreeScore_neg, hVinner])
  have hVout := tailScore_changeRoot Sᶜ (α c) V d
    (Finset.mem_compl.mpr hc) (by simpa using ha) (by
      intro x hx hxc
      change (α c).parent x = (if x ∈ S then (α a).parent x else update (α c).parent c y x)
      rw [ite_eq_right (Finset.mem_compl.mp hx), update_of_ne hxc])
  have hVc : V.parent c = y := by
    change (if c ∈ S then (α a).parent c else update (α c).parent c y c) = _
    simp [hc]
  change cutTreeScore V outer = cutTreeScore (α c) outer + d (c, V.parent c) at hVout
  rw [hVout, hVc] at hout
  rw [G_factor_eq_cutTreeScore, G_factor_eq_cutTreeScore,
    cutTreeScore_split S (α c) d, cutTreeScore_split S (α a) d]
  change cutTreeScore (α c) inner + cutTreeScore (α c) outer + d (c, y) ≤
    cutTreeScore (α a) inner + cutTreeScore (α a) outer + d (a, b)
  linarith only [hin, hout]

private theorem cut_potential_of_connectedSide [DecidableRel G] (S : Finset (Fin N))
    (hS : S.Nonempty) (hConn : ∀ x y, ReflTransGen G x y)
    (hTree : ∀ a ∈ S, Nonempty (InducedInTree G S a)) (d : Fin N × Fin N → ℝ) :
    ∃ α : TreeFamily G, IsDominant G α ∧ ∃ φ : Fin N → ℝ,
      ∀ a b, G a b → φ a - φ b ≤ cutCost S d α a b := by
  classical
  obtain ⟨α, hα, hex⟩ := connectedSide_excursion S hS hConn hTree d
  let returns (x : Fin N) := Finset.univ.filter fun e : Fin N × Fin N =>
    e.1 ∉ S ∧ e.2 ∈ S ∧ G e.1 e.2 ∧ ReflTransGen (OutsideArc G S) x e.1
  let g (e : Fin N × Fin N) := G_factor d α e.1 + d e
  have hreturns (x) (hx : x ∉ S) : (returns x).Nonempty := by
    obtain ⟨a, ha⟩ := hS
    have firstEntry (u : Fin N) (p : ReflTransGen G u a) : u ∈ S ∨
        ∃ e : Fin N × Fin N, e.1 ∉ S ∧ e.2 ∈ S ∧ G e.1 e.2 ∧
          ReflTransGen (OutsideArc G S) u e.1 := by
      induction p using ReflTransGen.head_induction_on with
      | refl => exact Or.inl ha
      | @head z v he _ ih =>
        by_cases hz : z ∈ S
        · exact Or.inl hz
        · by_cases hv : v ∈ S
          · exact Or.inr ⟨(z, v), hz, hv, he, .refl⟩
          · obtain ⟨e, hs, ht, he', hp⟩ := ih.resolve_left hv
            exact Or.inr ⟨e, hs, ht, he', hp.head ⟨hz, hv, he⟩⟩
    obtain ⟨e, h⟩ := (firstEntry x (hConn x a)).resolve_left hx
    exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
  -- The potential records the best reachable return along the outside subgraph.
  let φ (x : Fin N) : ℝ := if hx : x ∉ S then -(returns x).sup' (hreturns x hx) g else 0
  refine ⟨α, hα, φ, fun a b he => ?_⟩
  by_cases ha : a ∈ S <;> by_cases hb : b ∈ S
  · simp [φ, cutCost, cutIndicator, ha, hb]
  · have hsup : (returns b).sup' (hreturns b hb) g ≤ g (a, b) := by
      apply Finset.sup'_le
      intro e hm
      obtain ⟨hc, hy, hf, hp⟩ := (Finset.mem_filter.mp hm).2
      exact hex ha hb hc hy he hf hp
    simpa [φ, cutCost, cutIndicator, ha, hb, g] using hsup
  · have hm : (a, b) ∈ returns a :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha, hb, he, .refl⟩
    have hsup := Finset.le_sup' g hm
    simpa only [φ, dite_eq_left ha, dite_eq_right (not_not_intro hb), cutCost,
      cutIndicator, ite_eq_right ha, ite_eq_left hb, zero_sub, sub_zero, neg_one_mul, g] using
      neg_le_neg hsup
  · have hsup : (returns b).sup' (hreturns b hb) g ≤ (returns a).sup' (hreturns a ha) g := by
      apply Finset.sup'_le
      intro e hm
      obtain ⟨hc, hy, hf, hp⟩ := (Finset.mem_filter.mp hm).2
      exact Finset.le_sup' g (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hc, hy, hf, hp.head ⟨ha, hb, he⟩⟩ : e ∈ returns a)
    simpa [φ, cutCost, cutIndicator, ha, hb, sub_nonpos] using hsup

private theorem cutCost_compl_neg (S : Finset (Fin N)) (d : Fin N × Fin N → ℝ)
    (α : TreeFamily G) (a b : Fin N) :
    cutCost Sᶜ (fun e => -d e) α a b = cutCost S d α a b := by
  have hneg : G_factor (fun e => -d e) α a = -G_factor d α a := by
    simp only [G_factor, mul_neg, Finset.sum_neg_distrib]
  rw [cutCost, hneg]
  by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;>
    simp [cutCost, cutIndicator, ha, hb, add_comm]

private theorem cut_potential [DecidableRel G] (S : Finset (Fin N))
    (hS : S.Nonempty) (hSc : Sᶜ.Nonempty) (hConn : ∀ x y, ReflTransGen G x y)
    (hSide : (∀ a ∈ S, Nonempty (InducedInTree G S a)) ∨
      (∀ a ∈ Sᶜ, Nonempty (InducedInTree G Sᶜ a))) (d : Fin N × Fin N → ℝ) :
    ∃ α : TreeFamily G, IsDominant G α ∧ ∃ φ : Fin N → ℝ,
      ∀ a b, G a b → φ a - φ b ≤ cutCost S d α a b := by
  rcases hSide with h | h
  · exact cut_potential_of_connectedSide S hS hConn h d
  · obtain ⟨α, hα, φ, hφ⟩ := cut_potential_of_connectedSide Sᶜ hSc hConn h (fun e => -d e)
    exact ⟨α, hα, φ, fun a b he => cutCost_compl_neg S d α a b ▸ hφ a b he⟩

private theorem flux_nonneg [DecidableRel G] (W : Fin N → Fin N → ℝ)
    (hW : ∀ a b, G a b → 0 ≤ W a b) (a b : Fin N) : 0 ≤ balFlux G W a b := by
  unfold balFlux
  split
  · rename_i he
    exact mul_nonneg (Finset.sum_nonneg fun T _ => Finset.prod_nonneg fun x hx =>
      hW _ _ (T.valid_edge x (Finset.mem_erase.mp hx).1)) (hW _ _ he)
  · exact le_rfl

/-- A binary cut with at least one strongly connected induced side has a single
strictly dominant family bounding the adjoint response for every choice of rates. -/
theorem oneSidedBinaryCut_conjectureC_all_N (G : Fin N → Fin N → Prop) [DecidableRel G]
    (_hLoopless : ∀ a, ¬ G a a) (hConn : ∀ a b, ReflTransGen G a b)
    (S : Finset (Fin N)) (hS : S.Nonempty) (hSc : Sᶜ.Nonempty)
    (hSide : (∀ a ∈ S, Nonempty (InducedInTree G S a)) ∨
      (∀ a ∈ Sᶜ, Nonempty (InducedInTree G Sᶜ a))) (d : Fin N × Fin N → ℝ) :
    ∃ α : TreeFamily G, IsDominant G α ∧ IsUniquelyConstructable G α ∧
      ∀ W : Fin N → Fin N → ℝ, (∀ a b, G a b → 0 ≤ W a b) →
        (∑ r, adjObs G W (cutIndicator S) r * F_vec G W d r) ≤
          ∑ r, adjObs G W (cutIndicator S) r * G_factor d α r := by
  obtain ⟨α, hα, φ, hφ⟩ := cut_potential S hS hSc hConn hSide d
  refine ⟨α, hα, isDominant_implies_unique hα, fun W hW => ?_⟩
  have hsum := circulation_sum_nonneg_of_cycles G (balFlux G W) (cutCost S d α)
    (flux_nonneg W hW) (fun a b hab => ite_eq_right hab) (fun a => (balFlux_stationary G W a).symm) (by
      intro C
      have hz : (∑ x : ↥C.vertices, (φ x - φ (C.next x))) = 0 := by
        rw [Finset.sum_sub_distrib, Equiv.sum_comp C.next (fun x : ↥C.vertices => φ x), sub_self]
      rw [← hz]
      exact Finset.sum_le_sum fun x _ => hφ x (C.next x) (C.edge x))
  rw [← sub_nonneg, ← Finset.sum_sub_distrib]
  simp_rw [← mul_sub]
  rw [adjoint_trilinear_gap_all_N G W hW]
  simpa only [cutCost, mul_assoc] using hsum

theorem singleton_induced (a r : Fin N) (hr : r ∈ ({a} : Finset (Fin N))) :
    Nonempty (InducedInTree G {a} r) := by
  refine ⟨⟨fun _ => r, rfl, ?_, fun _ _ => ⟨1, rfl⟩⟩⟩
  intro x hx hxr
  exact (hxr ((Finset.mem_singleton.mp hx).trans (Finset.mem_singleton.mp hr).symm)).elim

private theorem singleton_compl_nonempty (hN : 2 ≤ N) (a : Fin N) :
    ({a}ᶜ : Finset (Fin N)).Nonempty := by
  have hcard : 0 < (({a} : Finset (Fin N))ᶜ).card := by
    rw [Finset.card_compl]
    simp only [Finset.card_singleton, Fintype.card_fin]
    omega
  exact Finset.card_pos.mp hcard

/-- Every singleton cut of a strongly connected loopless digraph satisfies
the uniform adjoint bound. -/
theorem singletonCut_conjectureC_all_N (G : Fin N → Fin N → Prop) [DecidableRel G]
    (hN : 2 ≤ N) (hLoopless : ∀ a, ¬ G a a) (hConn : ∀ a b, ReflTransGen G a b)
    (a : Fin N) (d : Fin N × Fin N → ℝ) :
    ∃ α : TreeFamily G, IsDominant G α ∧ IsUniquelyConstructable G α ∧
      ∀ W : Fin N → Fin N → ℝ, (∀ u v, G u v → 0 ≤ W u v) →
        (∑ r, adjObs G W (cutIndicator {a}) r * F_vec G W d r) ≤
          ∑ r, adjObs G W (cutIndicator {a}) r * G_factor d α r :=
  oneSidedBinaryCut_conjectureC_all_N G hLoopless hConn {a} (Finset.singleton_nonempty a)
    (singleton_compl_nonempty hN a) (Or.inl (singleton_induced a)) d

section Multigraph

variable {C : Type*} [Fintype C] [DecidableEq C] {M : MultiDigraph N C}

private theorem sum_channel_partition (M : MultiDigraph N C) (f : Fin N → Fin N → C → ℝ) :
    (∑ a, ∑ b, ∑ c ∈ M.channels a b, f a b c) = ∑ c, f (M.src c) (M.tgt c) c := by
  classical
  simp only [MultiDigraph.channels, Finset.sum_filter]
  calc
    _ = ∑ a, ∑ c, ∑ b, if M.src c = a ∧ M.tgt c = b then f a b c else 0 :=
      Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = _ := by rw [Finset.sum_comm]; simp [ite_and, eq_comm]

private theorem aggRate_eq_zero (M : MultiDigraph N C) (W : C → ℝ) {a b : Fin N}
    (h : ¬ M.underlying a b) : M.aggRate W a b = 0 :=
  Finset.sum_eq_zero fun c hc => (h ⟨c, MultiDigraph.mem_channels.mp hc⟩).elim

private theorem balFlux_eq_aggRate (M : MultiDigraph N C) (W : C → ℝ) (a b : Fin N) :
    balFlux M.underlying (M.aggRate W) a b = multiTreeSum M W a * M.aggRate W a b := by
  rw [multiTreeSum_eq_agg, balFlux]
  by_cases h : M.underlying a b
  · rw [ite_eq_left h]
  · rw [ite_eq_right h, aggRate_eq_zero M W h, mul_zero]

/-- The adjoint observable formed from the sum of fluxes of parallel channels. -/
def multiAdjObs (M : MultiDigraph N C) (W : C → ℝ) (v : Fin N → ℝ) (a : Fin N) : ℝ :=
  ∑ b, multiTreeSum M W a * M.aggRate W a b * (v a - v b)

/-- Aggregating parallel channels preserves the adjoint observable. -/
theorem multiAdjObs_eq_agg (M : MultiDigraph N C) (W : C → ℝ) (v : Fin N → ℝ) (a : Fin N) :
    multiAdjObs M W v a = adjObs M.underlying (M.aggRate W) v a := by
  simp only [multiAdjObs, adjObs, balFlux_eq_aggRate]

theorem sum_multiAdjObs (M : MultiDigraph N C) (W : C → ℝ) (v f : Fin N → ℝ) :
    (∑ a, multiAdjObs M W v a * f a) =
      ∑ c, multiTreeSum M W (M.src c) * W c * (v (M.src c) - v (M.tgt c)) * f (M.src c) := by
  simp only [multiAdjObs, MultiDigraph.aggRate, Finset.mul_sum, Finset.sum_mul]
  exact sum_channel_partition M _

private theorem multi_adjoint_response (M : MultiDigraph N C) (W d : C → ℝ)
    (hW : ∀ c, 0 < W c) (v : Fin N → ℝ) :
    (∑ a, multiAdjObs M W v a * MultiF_vec M W d a) =
      ∑ c, multiTreeSum M W (M.src c) * W c * (v (M.tgt c) - v (M.src c)) * d c := by
  simp only [MultiF_vec, Finset.mul_sum, multiP_mat_eq_agg M W hW]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro c _
  let s := M.src c
  let t := M.tgt c
  have he : M.underlying s t := ⟨c, rfl, rfl⟩
  have hpos := M.aggRate_pos hW he
  let k := W c / M.aggRate W s t
  calc
    _ = k * (∑ a, adjObs M.underlying (M.aggRate W) v a *
          P_mat M.underlying (M.aggRate W) a (s, t)) * d c := by
      simp only [Finset.mul_sum, Finset.sum_mul, multiAdjObs_eq_agg]
      apply Finset.sum_congr rfl
      intro a _
      change _ * ((k * _) * _) = _
      ring
    _ = _ := by
      rw [adjoint_edge_identity_all_N M.underlying (M.aggRate W)
        (fun _ _ h => (M.aggRate_pos hW h).le), balFlux, ite_eq_left he, multiTreeSum_eq_agg]
      dsimp only [k]
      field_simp [hpos.ne']
      ring

/-- The response gap is a sum over individual channels, including parallel ones. -/
theorem multi_adjoint_trilinear_gap_all_N (M : MultiDigraph N C) (W : C → ℝ)
    (hW : ∀ c, 0 < W c) (v : Fin N → ℝ) (d : C → ℝ) (α : MultiTreeFamily M) :
    (∑ r, multiAdjObs M W v r * (MultiG_factor d α r - MultiF_vec M W d r)) =
      ∑ c, multiTreeSum M W (M.src c) * W c * (v (M.src c) - v (M.tgt c)) *
        (MultiG_factor d α (M.src c) + d c) := by
  simp only [mul_sub, Finset.sum_sub_distrib]
  rw [sum_multiAdjObs, multi_adjoint_response M W d hW, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun c _ => by ring

def selectedArcData (sel : M.ChannelSelection) (d : C → ℝ)
    (e : Fin N × Fin N) : ℝ :=
  if he : M.underlying e.1 e.2 then d (sel ⟨e, he⟩) else 0

theorem liftFactor_eq (sel : M.ChannelSelection) (d : C → ℝ)
    (α : TreeFamily M.underlying) (r : Fin N) :
    MultiG_factor d (liftFamily α sel) r = G_factor (selectedArcData sel d) α r := by
  let T := liftFamily α sel r
  have hsum : (∑ c ∈ Finset.univ.filter (fun c => T.multiUsesChan c), d c) =
      ∑ v, d (T.outChan v) := by
    symm
    refine Finset.sum_bij (fun v _ => T.outChan v) (by simp) ?_ ?_ (by simp)
    · intro v _ u _ h
      exact Subtype.ext (((T.src_outChan v).symm.trans (congrArg M.src h)).trans (T.src_outChan u))
    · intro c hc
      obtain ⟨v, hv⟩ := MultiRootedTree.multiUsesChan_iff.mp (Finset.mem_filter.mp hc).2
      exact ⟨v, Finset.mem_univ _, hv⟩
  calc
    _ = ∑ v, d (T.outChan v) := by
      rw [← hsum, Finset.sum_filter]
      simp [T, MultiG_factor, MultiM_mat, ite_mul]
    _ = _ := by
      rw [G_factor_eq_cutTreeScore, cutTreeScore]
      rw [Finset.sum_subtype (Finset.univ.erase r)
        (show ∀ v : Fin N, v ∈ Finset.univ.erase r ↔ v ≠ r by simp)
        (fun v => selectedArcData sel d (v, (α r).parent v))]
      apply Finset.sum_congr rfl
      intro v _
      simp [T, selectedArcData, liftFamily, liftTree, MultiRootedTree.outChan,
        (α r).valid_edge v v.property]
      rfl

theorem exists_cut_extremal_selection (M : MultiDigraph N C) (S : Finset (Fin N))
    (d : C → ℝ) :
    ∃ sel : M.ChannelSelection, ∀ c,
      (cutIndicator S (M.src c) - cutIndicator S (M.tgt c)) *
        selectedArcData sel d (M.src c, M.tgt c) ≤
      (cutIndicator S (M.src c) - cutIndicator S (M.tgt c)) * d c := by
  classical
  let score (a : M.Arc) (k : M.Channel a.val.1 a.val.2) : ℝ :=
    if a.val.1 ∈ S then -d k else d k
  have hsel (a : M.Arc) : ∃ k : M.Channel a.val.1 a.val.2, ∀ j, score a j ≤ score a k := by
    obtain ⟨c, hs, ht⟩ := a.property
    have hne : (Finset.univ : Finset (M.Channel a.val.1 a.val.2)).Nonempty :=
      ⟨⟨c, MultiDigraph.mem_channels.mpr ⟨hs, ht⟩⟩, Finset.mem_univ _⟩
    obtain ⟨k, _, hk⟩ := Finset.exists_max_image Finset.univ (score a) hne
    exact ⟨k, fun j => hk j (Finset.mem_univ _)⟩
  choose sel hsel using hsel
  refine ⟨sel, fun c => ?_⟩
  let a := M.channelArc c
  have h := hsel a ⟨c, MultiDigraph.mem_channels.mpr ⟨rfl, rfl⟩⟩
  have he : M.underlying (M.src c) (M.tgt c) := a.property
  by_cases hs : M.src c ∈ S <;> by_cases ht : M.tgt c ∈ S
  · simp [cutIndicator, hs, ht]
  · simpa [score, a, MultiDigraph.channelArc, hs, ht, cutIndicator, selectedArcData, he] using h
  · simpa [score, a, MultiDigraph.channelArc, hs, ht, cutIndicator, selectedArcData, he] using
      neg_le_neg h
  · simp [cutIndicator, hs, ht]

/-- The uniform binary-cut bound lifts to positive rates on all parallel channels. -/
theorem multi_oneSidedBinaryCut_conjectureC_all_N (M : MultiDigraph N C)
    (hConn : ∀ x y, ReflTransGen M.underlying x y)
    (S : Finset (Fin N)) (hS : S.Nonempty) (hSc : Sᶜ.Nonempty)
    (hSide : (∀ a ∈ S, Nonempty (InducedInTree M.underlying S a)) ∨
      (∀ a ∈ Sᶜ, Nonempty (InducedInTree M.underlying Sᶜ a))) (d : C → ℝ) :
    ∃ α : MultiTreeFamily M, MultiIsDominant M α ∧ MultiIsUniquelyConstructable M α ∧
      ∀ W : C → ℝ, (∀ c, 0 < W c) →
        (∑ r, multiAdjObs M W (cutIndicator S) r * MultiF_vec M W d r) ≤
          ∑ r, multiAdjObs M W (cutIndicator S) r * MultiG_factor d α r := by
  obtain ⟨sel, hsel⟩ := exists_cut_extremal_selection M S d
  obtain ⟨α, hα, φ, hφ⟩ := cut_potential S hS hSc hConn hSide (selectedArcData sel d)
  let β := liftFamily α sel
  have hβ : MultiIsDominant M β := liftFamily_isDominant hα sel
  refine ⟨β, hβ, multiIsDominant_implies_unique hβ, fun W hW => ?_⟩
  have hgap (c : C) : φ (M.src c) - φ (M.tgt c) ≤
      (cutIndicator S (M.src c) - cutIndicator S (M.tgt c)) *
        (MultiG_factor d β (M.src c) + d c) := by
    refine (hφ _ _ ⟨c, rfl, rfl⟩).trans ?_
    simp only [cutCost, β, liftFactor_eq, mul_add]
    exact add_le_add_right (hsel c) _
  have hz : (∑ c, multiTreeSum M W (M.src c) * W c * (φ (M.src c) - φ (M.tgt c))) = 0 := by
    have h := sum_multiAdjObs M W φ (fun _ => 1)
    simp only [mul_one, multiAdjObs_eq_agg] at h
    rw [← h, sum_adjObs_eq_zero]
  rw [← sub_nonneg, ← Finset.sum_sub_distrib]
  simp_rw [← mul_sub]
  rw [multi_adjoint_trilinear_gap_all_N M W hW, ← hz]
  apply Finset.sum_le_sum
  intro c _
  rw [mul_assoc (multiTreeSum M W _ * W c)]
  exact mul_le_mul_of_nonneg_left (hgap c)
    (mul_nonneg (Finset.sum_nonneg fun T _ => Finset.prod_nonneg fun k _ => (hW _).le) (hW c).le)

/-- Every singleton cut of a strongly connected parallel-channel multigraph has
one dominant family for all positive rates. -/
theorem multi_singletonCut_conjectureC_all_N (M : MultiDigraph N C) (hN : 2 ≤ N)
    (hConn : ∀ x y, ReflTransGen M.underlying x y) (a : Fin N) (d : C → ℝ) :
    ∃ α : MultiTreeFamily M, MultiIsDominant M α ∧ MultiIsUniquelyConstructable M α ∧
      ∀ W : C → ℝ, (∀ c, 0 < W c) →
        (∑ r, multiAdjObs M W (cutIndicator {a}) r * MultiF_vec M W d r) ≤
          ∑ r, multiAdjObs M W (cutIndicator {a}) r * MultiG_factor d α r :=
  multi_oneSidedBinaryCut_conjectureC_all_N M hConn {a} (Finset.singleton_nonempty a)
    (singleton_compl_nonempty hN a) (Or.inl (singleton_induced a)) d

/-- Every nonempty proper cut of a complete loopless parallel-channel multigraph
has one dominant family for all positive rates. -/
theorem multi_binaryCut_conjectureC_completeGraph_all_N (M : MultiDigraph N C)
    (hComplete : ∀ x y, x ≠ y → M.underlying x y)
    (S : Finset (Fin N)) (hS : S.Nonempty) (hSc : Sᶜ.Nonempty) (d : C → ℝ) :
    ∃ α : MultiTreeFamily M, MultiIsDominant M α ∧ MultiIsUniquelyConstructable M α ∧
      ∀ W : C → ℝ, (∀ c, 0 < W c) →
        (∑ r, multiAdjObs M W (cutIndicator S) r * MultiF_vec M W d r) ≤
          ∑ r, multiAdjObs M W (cutIndicator S) r * MultiG_factor d α r := by
  apply multi_oneSidedBinaryCut_conjectureC_all_N M ?_ S hS hSc ?_ d
  · intro x y
    by_cases h : x = y
    · subst y
      exact .refl
    · exact .single (hComplete x y h)
  · exact Or.inl fun r hr =>
      ⟨⟨fun _ => r, rfl, fun x _ hx => ⟨hComplete x r hx, hr⟩, fun _ _ => ⟨1, rfl⟩⟩⟩

end Multigraph

/-- The bidirected complete bipartite graph with sides {0, 1} and {2, 3}. -/
def K22 (a b : Fin 4) : Prop :=
  (a.val < 2 ∧ 2 ≤ b.val) ∨ (b.val < 2 ∧ 2 ≤ a.val)

/-- The cut of the exact global cut separation counterexample. -/
def S_K22 : Finset (Fin 4) := {0, 1}

/-- Sensitivities of the eight arcs of the counterexample. -/
def d_K22 (e : Fin 4 × Fin 4) : ℝ :=
  if e = (0, 3) ∨ e = (1, 3) ∨ e = (2, 1) then -3
  else if e = (3, 1) then 1 else 0

private theorem K22_from_zero {b : Fin 4} (h : K22 0 b) : b = 2 ∨ b = 3 := by
  fin_cases b <;> norm_num [K22] at *

private theorem K22_from_one {b : Fin 4} (h : K22 1 b) : b = 2 ∨ b = 3 := by
  fin_cases b <;> norm_num [K22] at *

private theorem K22_from_two {b : Fin 4} (h : K22 2 b) : b = 0 ∨ b = 1 := by
  fin_cases b <;> norm_num [K22] at *

private theorem K22_from_three {b : Fin 4} (h : K22 3 b) : b = 0 ∨ b = 1 := by
  fin_cases b <;> norm_num [K22] at *

private theorem K22_no_two_cycle {r x y : Fin 4} (T : RootedTree K22 r)
    (hx : x ≠ r) (hxy : T.parent x = y) (hyx : T.parent y = x) : False := by
  have h := T.reaches_root x
  change T.parent (T.parent (T.parent (T.parent x))) = r at h
  rw [hxy, hyx, hxy, hyx] at h
  exact hx h

private theorem K22_root_one_bound (α : TreeFamily K22) : G_factor d_K22 α 1 ≤ -2 := by
  rw [G_factor_eq_cutTreeScore, cutTreeScore,
    show Finset.univ.erase (1 : Fin 4) = {0, 2, 3} by decide]
  norm_num [Finset.sum_insert]
  let T := α 1
  change d_K22 (0, T.parent 0) + (d_K22 (2, T.parent 2) + d_K22 (3, T.parent 3)) ≤ -2
  have h0 := K22_from_zero (T.valid_edge 0 (by decide))
  have h2 := K22_from_two (T.valid_edge 2 (by decide))
  have h3 := K22_from_three (T.valid_edge 3 (by decide))
  rcases h0 with h0 | h0 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3 <;>
    first
    | exact (K22_no_two_cycle T (by decide) h0 h2).elim
    | norm_num [d_K22, h0, h2, h3]

private theorem K22_root_two_bound (α : TreeFamily K22) : -3 ≤ G_factor d_K22 α 2 := by
  rw [G_factor_eq_cutTreeScore, cutTreeScore,
    show Finset.univ.erase (2 : Fin 4) = {0, 1, 3} by decide]
  norm_num [Finset.sum_insert]
  let T := α 2
  change -3 ≤ d_K22 (0, T.parent 0) + (d_K22 (1, T.parent 1) + d_K22 (3, T.parent 3))
  have h0 := K22_from_zero (T.valid_edge 0 (by decide))
  have h1 := K22_from_one (T.valid_edge 1 (by decide))
  have h3 := K22_from_three (T.valid_edge 3 (by decide))
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rcases h3 with h3 | h3 <;>
    first
    | exact (K22_no_two_cycle T (by decide) h0 h3).elim
    | exact (K22_no_two_cycle T (by decide) h1 h3).elim
    | norm_num [d_K22, h0, h1, h3]

/-- Even an unrestricted tree family fails global cut separation on this K₂,₂. -/
theorem not_gcs_K22_all_families (α : TreeFamily K22) :
    ∃ eOut : Fin 4 × Fin 4, eOut.1 ∈ S_K22 ∧ eOut.2 ∉ S_K22 ∧ K22 eOut.1 eOut.2 ∧
      ∃ eIn : Fin 4 × Fin 4, eIn.1 ∉ S_K22 ∧ eIn.2 ∈ S_K22 ∧ K22 eIn.1 eIn.2 ∧
        G_factor d_K22 α eOut.1 + d_K22 eOut <
          G_factor d_K22 α eIn.1 + d_K22 eIn := by
  refine ⟨(1, 3), by decide, by decide, by norm_num [K22],
    (2, 0), by decide, by decide, by norm_num [K22], ?_⟩
  have h₁ := K22_root_one_bound α
  have h₂ := K22_root_two_bound α
  change G_factor d_K22 α 1 + d_K22 (1, 3) < G_factor d_K22 α 2 + d_K22 (2, 0)
  norm_num [d_K22]
  linarith only [h₁, h₂]

end

end FancherHorowitz
