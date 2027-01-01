module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Order.Partition.Finpartition
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

/-!
# The minimum number of heat exchanger units

Pinch targets fix the least utility duty (see `PinchAnalysis`). This module counts equipment. For
`N` streams and utilities, `L` independent heat-load loops and `S` independent subnetworks, the
classical design rule is `U = N + L - S`. It is often used as the target `U = N - S`, with `S` the
largest number of groups in heat balance.

* `card_le_units_add_components` and `units_add_components_eq_iff`: units plus subnetworks is at
  least `N`, with equality exactly when the network has no loops.
* `Network.exists_isAcyclic`: every loop can be broken without changing a duty or adding a match.
* `exists_units_le_iff`: `k` units suffice exactly when the streams divide into at least `N - k`
  groups, each able to meet its duties using permitted matches within the group.
* `exists_units_le_iff_balanced`: when every match is permitted, heat balance of each group is
  enough, so the target `N - S` is exact.
* `forbidden_units`: with a forbidden match, balanced groups can undershoot the true minimum.

## References

* E. C. Hohmann (1971), *Optimum Networks for Heat Exchange*, PhD thesis, University of Southern
  California.
* B. Linnhoff, D. R. Mason and I. Wardle (1979), *Understanding heat exchanger networks*,
  *Computers & Chemical Engineering* 3, 295–302.
* K. C. Furman and N. V. Sahinidis (2001), *Computational complexity of heat exchanger network
  synthesis*, *Computers & Chemical Engineering* 25, 1371–1390. Finding the least number of matches
  is strongly NP-hard even in one temperature interval.
* M. Bagajewicz and G. Valtinson (2014), *On the Minimum Number of Units in Heat Exchanger
  Networks*, *Industrial & Engineering Chemistry Research* 53, 16899–16904,
  doi:10.1021/ie402324j. The minimum approach temperature can also raise the true minimum above
  the rule; that effect lies outside the single-interval model here.

## Physical Scope

- **Premise structure**: `Network` records nonnegative match duties, permitted matches and the
  steady energy balance of each stream. `direct_network` and `forbidden_network` are witnesses.
- **Physical idealizations**: No heat loss. A pair of streams shares at most one unit. Streams may
  be split freely.
- **Validity regime**: One temperature interval, in which each permitted match is thermally
  feasible at any duty. Approach temperatures enter only through the permitted matches.
- **Failure modes**: Across several intervals, match feasibility depends on duty and placement, and
  these counts need not be attained. Forbidden matches can invalidate the balance-only target.
- **Regime-independent results**: Euler's bound and its equality case hold for any duties.
-/

@[expose] public section

namespace FormalChem.ChemicalEngineering.HeatExchangerUnits

open Finset

variable {H C : Type*} [Fintype H] [Fintype C]

private theorem natCard_sum : Nat.card (H ⊕ C) = Fintype.card H + Fintype.card C := by simp

/-- A steady heat exchanger network in one temperature interval. `q i j` is the heat passed from hot
stream `i` to cold stream `j`, using only matches permitted by `ok`. Every stream meets its duty.
Utilities are included among the streams. -/
structure Network (ok : H → C → Prop) (h : H → ℝ) (c : C → ℝ) (q : H → C → ℝ) : Prop where
  nonneg : ∀ i j, 0 ≤ q i j
  allowed : ∀ i j, q i j ≠ 0 → ok i j
  hot : ∀ i, ∑ j, q i j = h i
  cold : ∀ j, ∑ i, q i j = c j

/-- The number of exchanger units: one for each matched pair of streams with nonzero duty. -/
noncomputable def units (q : H → C → ℝ) : ℕ := {p : H × C | q p.1 p.2 ≠ 0}.ncard

/-- The streams as vertices, joined when an exchanger links them. Its connected components are the
subnetworks and its cycles are the heat-load loops. -/
def graph (q : H → C → ℝ) : SimpleGraph (H ⊕ C) where
  Adj x y := match x, y with
    | .inl i, .inr j => q i j ≠ 0
    | .inr j, .inl i => q i j ≠ 0
    | _, _ => False
  symm := ⟨by rintro (i | j) (i' | j') h <;> exact h⟩
  loopless := ⟨by rintro (i | j) h <;> exact h⟩

variable {ok : H → C → Prop} {h : H → ℝ} {c : C → ℝ} {q : H → C → ℝ}

omit [Fintype H] [Fintype C] in
/-- A hot and a cold stream are adjacent when they exchange heat. -/
@[simp] theorem graph_adj {i : H} {j : C} : (graph q).Adj (.inl i) (.inr j) ↔ q i j ≠ 0 := Iff.rfl

omit [Fintype H] [Fintype C] in
/-- Units are the edges of the stream graph. -/
theorem ncard_edgeSet_graph (q : H → C → ℝ) : (graph q).edgeSet.ncard = units q := by
  have : (graph q).edgeSet = (fun p : H × C => s(Sum.inl p.1, Sum.inr p.2)) ''
      {p | q p.1 p.2 ≠ 0} := by
    ext e
    induction e with | _ x y
    constructor
    · intro he
      rcases x with i | j <;> rcases y with i' | j'
      · exact he.elim
      · exact ⟨(i, j'), he, rfl⟩
      · exact ⟨(i', j), he, Sym2.eq_swap⟩
      · exact he.elim
    · rintro ⟨⟨i, j⟩, hp, he⟩
      rw [← he]; exact hp
  rw [this, units, Set.ncard_image_of_injective]
  rintro ⟨i, j⟩ ⟨i', j'⟩ he
  simpa [Sym2.eq_iff] using he

open Classical in
/-- Shift one unit of load along a walk in the stream graph. -/
private theorem exists_shift {F : SimpleGraph (H ⊕ C)} (hF : F ≤ graph q) {x y : H ⊕ C}
    (w : F.Walk x y) : ∃ r : H → C → ℝ, (∀ i j, r i j ≠ 0 → F.Adj (.inl i) (.inr j)) ∧
      (∀ i, ∑ j, r i j = (if x = .inl i then 1 else 0) - (if y = .inl i then 1 else 0)) ∧
      ∀ j, ∑ i, r i j = (if y = .inr j then 1 else 0) - (if x = .inr j then 1 else 0) := by
  induction w with
  | nil => exact ⟨0, by simp, by simp, by simp⟩
  | @cons x z y hxz w ih =>
    obtain ⟨r, h1, h2, h3⟩ := ih
    rcases x with a | b <;> rcases z with a' | b'
    · exact (hF hxz).elim
    · refine ⟨fun i j => r i j + if i = a ∧ j = b' then 1 else 0, fun i j hr => ?_, fun i => ?_,
        fun j => ?_⟩
      · by_cases hij : i = a ∧ j = b'
        · rw [hij.1, hij.2]; exact hxz
        · exact h1 i j (by simpa [hij] using hr)
      · rw [Finset.sum_add_distrib, h2]
        by_cases hi : i = a
        · simp [hi, neg_add_eq_sub]
        · simp [hi, Ne.symm hi]
      · rw [Finset.sum_add_distrib, h3]
        by_cases hj : j = b'
        · simp [hj]
        · simp [hj, Ne.symm hj]
    · refine ⟨fun i j => r i j - if i = a' ∧ j = b then 1 else 0, fun i j hr => ?_, fun i => ?_,
        fun j => ?_⟩
      · by_cases hij : i = a' ∧ j = b
        · rw [hij.1, hij.2]; exact hxz.symm
        · exact h1 i j (by simpa [hij] using hr)
      · rw [Finset.sum_sub_distrib, h2]
        by_cases hi : i = a'
        · simp [hi]
        · simp [hi, Ne.symm hi]
      · rw [Finset.sum_sub_distrib, h3]
        by_cases hj : j = b
        · simp [hj]
        · simp [hj, Ne.symm hj]
    · exact (hF hxz).elim

/-- A heat-load loop carries a circulation that leaves every duty unchanged. -/
private theorem exists_circulation (hq : ¬ (graph q).IsAcyclic) :
    ∃ r : H → C → ℝ, (∀ i j, r i j ≠ 0 → q i j ≠ 0) ∧ (∀ i, ∑ j, r i j = 0) ∧
      (∀ j, ∑ i, r i j = 0) ∧ ∃ i j, r i j < 0 := by
  classical
  obtain ⟨F, hF, ha, hr⟩ := (graph q).exists_isAcyclic_reachable_eq_le
  have hne : ¬ graph q ≤ F := fun hle => hq (le_antisymm hF hle ▸ ha)
  obtain ⟨i₀, j₀, hij, hnF⟩ : ∃ i j, q i j ≠ 0 ∧ ¬ F.Adj (.inl i) (.inr j) := by
    by_contra! hc
    refine hne fun x y hxy => ?_
    rcases x with i | j <;> rcases y with i' | j'
    · exact hxy.elim
    · exact hc i j' hxy
    · exact (hc i' j hxy).symm
    · exact hxy.elim
  have hreach : F.Reachable (.inl i₀) (.inr j₀) := by
    rw [hr]; exact SimpleGraph.Adj.reachable (G := graph q) hij
  obtain ⟨w⟩ := hreach
  obtain ⟨r, h1, h2, h3⟩ := exists_shift hF w
  have h0 : r i₀ j₀ = 0 := by by_contra h; exact hnF (h1 _ _ h)
  let r' : H → C → ℝ := fun i j => (if i = i₀ ∧ j = j₀ then 1 else 0) - r i j
  have hrow (i : H) : ∑ j, r' i j = 0 := by
    simp only [r', Finset.sum_sub_distrib, h2]
    by_cases hi : i = i₀
    · simp [hi]
    · simp [hi, Ne.symm hi]
  refine ⟨r', fun i j hr' => ?_, hrow, fun j => ?_, i₀, ?_⟩
  · by_cases hp : i = i₀ ∧ j = j₀
    · rw [hp.1, hp.2]; exact hij
    · exact hF (h1 i j (by simpa [r', hp] using hr'))
  · simp only [r', Finset.sum_sub_distrib, h3]
    by_cases hj : j = j₀
    · simp [hj]
    · simp [hj, Ne.symm hj]
  · by_contra! hc
    have := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hc j).1 (hrow i₀) j₀ (mem_univ _)
    simp [r', h0] at this

/-- **Loop breaking.** Every feasible network can be changed, without altering any stream duty or
introducing a new match, into one with no heat-load loops. -/
theorem Network.exists_isAcyclic (hq : Network ok h c q) :
    ∃ q', Network ok h c q' ∧ (∀ i j, q' i j ≠ 0 → q i j ≠ 0) ∧ (graph q').IsAcyclic := by
  classical
  induction hn : units q using Nat.strong_induction_on generalizing q with
  | _ n ih =>
  by_cases ha : (graph q).IsAcyclic
  · exact ⟨q, hq, fun _ _ h => h, ha⟩
  obtain ⟨r, hrq, hrow, hcol, i₁, j₁, hneg⟩ := exists_circulation ha
  obtain ⟨⟨i₀, j₀⟩, hp₀, hmin⟩ := Finset.exists_min_image
    (univ.filter fun p : H × C => r p.1 p.2 < 0) (fun p => q p.1 p.2 / -r p.1 p.2)
    ⟨(i₁, j₁), by simpa using hneg⟩
  simp only [mem_filter, mem_univ, true_and, Prod.forall] at hp₀ hmin
  set θ := q i₀ j₀ / -r i₀ j₀ with hθ
  have hθ0 : 0 ≤ θ := div_nonneg (hq.nonneg _ _) (by linarith)
  have hsub (i : H) (j : C) (h : q i j + θ * r i j ≠ 0) : q i j ≠ 0 := by
    intro h0
    have : r i j = 0 := by by_contra hr; exact hrq i j hr h0
    exact h (by rw [h0, this]; simp)
  have hq' : Network ok h c fun i j => q i j + θ * r i j := by
    refine ⟨fun i j => ?_, fun i j h => hq.allowed i j (hsub i j h), fun i => ?_, fun j => ?_⟩
    · by_cases hr : r i j < 0
      · have := (le_div_iff₀ (by linarith : 0 < -r i j)).1 (hmin i j hr)
        linarith
      · have := mul_nonneg hθ0 (not_lt.1 hr)
        linarith [hq.nonneg i j]
    · rw [Finset.sum_add_distrib, ← Finset.mul_sum, hrow, hq.hot]; simp
    · rw [Finset.sum_add_distrib, ← Finset.mul_sum, hcol, hq.cold]; simp
  have hlt : units (fun i j => q i j + θ * r i j) < n := by
    rw [← hn]
    refine Set.ncard_lt_ncard ⟨fun p hp => hsub _ _ hp, fun hle => ?_⟩ (Set.toFinite _)
    refine hle (a := (i₀, j₀)) (hrq _ _ hp₀.ne) ?_
    rw [hθ]
    field_simp [hp₀.ne]
    simp
  obtain ⟨q', h1, h2, h3⟩ := ih _ hlt hq' rfl
  exact ⟨q', h1, fun i j h => hsub i j (h2 i j h), h3⟩

/-- **Euler's bound.** Units plus subnetworks is at least the number of streams. The excess is the
number of independent loops `L` in the design rule `U = N + L - S`. -/
theorem card_le_units_add_components (q : H → C → ℝ) :
    Fintype.card H + Fintype.card C ≤ units q + Nat.card (graph q).ConnectedComponent := by
  obtain ⟨F, hF, ha, hr⟩ := (graph q).exists_isAcyclic_reachable_eq_le
  have h0 := ha.ncard_edgeSet_add_card_connectedComponent
  have h1 : F.edgeSet.ncard ≤ units q := ncard_edgeSet_graph q ▸
    Set.ncard_le_ncard (SimpleGraph.edgeSet_mono hF) (Set.toFinite _)
  have h2 : Nat.card F.ConnectedComponent = Nat.card (graph q).ConnectedComponent := by
    unfold SimpleGraph.ConnectedComponent; rw [hr]
  rw [natCard_sum] at h0
  omega

/-- **Euler's count is exact without loops.** Units plus subnetworks equals streams exactly when the
network has no heat-load loop. -/
theorem units_add_components_eq_iff (q : H → C → ℝ) :
    units q + Nat.card (graph q).ConnectedComponent = Fintype.card H + Fintype.card C ↔
      (graph q).IsAcyclic := by
  constructor
  · intro he
    obtain ⟨F, hF, ha, hr⟩ := (graph q).exists_isAcyclic_reachable_eq_le
    have h0 := ha.ncard_edgeSet_add_card_connectedComponent
    have h2 : Nat.card F.ConnectedComponent = Nat.card (graph q).ConnectedComponent := by
      unfold SimpleGraph.ConnectedComponent; rw [hr]
    rw [natCard_sum] at h0
    have h3 : F.edgeSet = (graph q).edgeSet :=
      Set.eq_of_subset_of_ncard_le (SimpleGraph.edgeSet_mono hF)
        (by rw [ncard_edgeSet_graph]; omega) (Set.toFinite _)
    exact SimpleGraph.edgeSet_injective h3 ▸ ha
  · intro ha
    have h0 := ha.ncard_edgeSet_add_card_connectedComponent
    rwa [ncard_edgeSet_graph, natCard_sum] at h0

/-- **The `N - 1` rule.** Any feasible duties can be met with at most one unit fewer than the number
of streams, whichever matches are forbidden. -/
theorem Network.exists_units_lt [Nonempty H] (hq : Network ok h c q) :
    ∃ q', Network ok h c q' ∧ units q' + 1 ≤ Fintype.card H + Fintype.card C := by
  obtain ⟨q', h1, -, h3⟩ := hq.exists_isAcyclic
  have := h3.ncard_edgeSet_add_one_le_card
  rw [ncard_edgeSet_graph, natCard_sum] at this
  exact ⟨q', h1, this⟩

section Partition
variable [DecidableEq H] [DecidableEq C]

/-- The streams in `s` can be served using only matches among themselves. -/
def SelfSufficient (ok : H → C → Prop) (h : H → ℝ) (c : C → ℝ) (s : Finset (H ⊕ C)) : Prop :=
  ∃ q, Network (fun i j => ok i j ∧ .inl i ∈ s ∧ .inr j ∈ s)
    (fun i => if .inl i ∈ s then h i else 0) (fun j => if .inr j ∈ s then c j else 0) q

/-- The subnetworks of any design divide the streams into self-sufficient groups, which bounds its
units below. -/
theorem Network.exists_partition (hq : Network ok h c q) :
    ∃ P : Finpartition (univ : Finset (H ⊕ C)), (∀ s ∈ P.parts, SelfSufficient ok h c s) ∧
      Fintype.card H + Fintype.card C ≤ units q + #P.parts := by
  classical
  let P := Finpartition.ofSetoid (graph q).reachableSetoid
  have hP (u v : H ⊕ C) : (graph q).Reachable u v ↔ P.part u = P.part v := by
    rw [← P.mem_part_iff_part_eq_part (mem_univ u) (mem_univ v)]
    exact Iff.trans ⟨.symm, .symm⟩
      (Finpartition.mem_part_ofSetoid_iff_rel (s := (graph q).reachableSetoid)).symm
  refine ⟨P, fun s hs => ?_, (card_le_units_add_components q).trans_eq ?_⟩
  · have hmem {u v : H ⊕ C} (huv : (graph q).Adj u v) : u ∈ s ↔ v ∈ s := by
      have he := (hP u v).1 huv.reachable
      constructor <;> intro hm
      · rw [← P.part_eq_of_mem hs hm, he]; exact P.mem_part (mem_univ v)
      · rw [← P.part_eq_of_mem hs hm, ← he]; exact P.mem_part (mem_univ u)
    refine ⟨fun i j => if .inl i ∈ s then q i j else 0, fun i j => ?_, fun i j h => ?_,
      fun i => ?_, fun j => ?_⟩
    · split_ifs; exacts [hq.nonneg i j, le_rfl]
    · by_cases hi : Sum.inl i ∈ s
      · simp only [hi, ite_true] at h
        exact ⟨hq.allowed i j h, hi, (hmem (u := .inl i) (v := .inr j) h).1 hi⟩
      · simp [hi] at h
    · by_cases hi : Sum.inl i ∈ s <;> simp [hi, hq.hot]
    · rw [← hq.cold j]
      by_cases hj : Sum.inr j ∈ s
      · simp only [hj, ite_true]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases h0 : q i j = 0
        · simp [h0]
        · simp [(hmem (u := .inl i) (v := .inr j) h0).2 hj]
      · simp only [hj, ite_false]
        refine Finset.sum_eq_zero fun i _ => ?_
        by_cases h0 : q i j = 0
        · simp [h0]
        · exact ite_eq_right fun hi => hj ((hmem (u := .inl i) (v := .inr j) h0).1 hi)
  · congr 1
    have hp (v : H ⊕ C) : P.part v ∈ P.parts := P.part_mem.2 (mem_univ v)
    let φ : (graph q).ConnectedComponent → P.parts := Quot.lift (fun v => ⟨P.part v, hp v⟩)
      fun u v huv => Subtype.ext ((hP u v).1 huv)
    refine (Nat.card_congr (Equiv.ofBijective φ ⟨?_, ?_⟩)).trans (by simp)
    · rintro ⟨u⟩ ⟨v⟩ huv
      exact Quot.sound ((hP u v).2 (congrArg Subtype.val huv))
    · rintro ⟨s, hs⟩
      obtain ⟨v, hv⟩ := P.nonempty_of_mem_parts hs
      exact ⟨Quot.mk _ v, Subtype.ext (P.part_eq_of_mem hs hv)⟩

/-- Designing each self-sufficient group separately and breaking loops attains the bound. -/
theorem exists_network_of_partition {P : Finpartition (univ : Finset (H ⊕ C))}
    (hP : ∀ s ∈ P.parts, SelfSufficient ok h c s) :
    ∃ q, Network ok h c q ∧ units q + #P.parts ≤ Fintype.card H + Fintype.card C := by
  classical
  choose! Q hQ using hP
  have hp (v : H ⊕ C) : P.part v ∈ P.parts := P.part_mem.2 (mem_univ v)
  have hz {s} (hs : s ∈ P.parts) {i : H} {j : C} (h0 : Q s i j ≠ 0) :
      P.part (.inl i) = s ∧ P.part (.inr j) = s :=
    have := ((hQ s hs).allowed i j h0).2
    ⟨P.part_eq_of_mem hs this.1, P.part_eq_of_mem hs this.2⟩
  have hsum : Network ok h c fun i j => ∑ s ∈ P.parts, Q s i j := by
    refine ⟨fun i j => Finset.sum_nonneg fun s hs => (hQ s hs).nonneg i j, fun i j h0 => ?_,
      fun i => ?_, fun j => ?_⟩
    · obtain ⟨s, hs, h1⟩ := Finset.exists_ne_zero_of_sum_ne_zero h0
      exact ((hQ s hs).allowed i j h1).1
    · rw [Finset.sum_comm, Finset.sum_congr rfl fun s hs => (hQ s hs).hot i,
        Finset.sum_eq_single_of_mem _ (hp (.inl i))
          fun s hs hne => ite_eq_right fun hm => hne (P.part_eq_of_mem hs hm).symm]
      exact ite_eq_left (P.mem_part (mem_univ _))
    · rw [Finset.sum_comm, Finset.sum_congr rfl fun s hs => (hQ s hs).cold j,
        Finset.sum_eq_single_of_mem _ (hp (.inr j))
          fun s hs hne => ite_eq_right fun hm => hne (P.part_eq_of_mem hs hm).symm]
      exact ite_eq_left (P.mem_part (mem_univ _))
  obtain ⟨q, h1, h2, h3⟩ := hsum.exists_isAcyclic
  refine ⟨q, h1, ?_⟩
  rw [← (units_add_components_eq_iff q).2 h3]
  have hadj (u v : H ⊕ C) (huv : (graph q).Adj u v) : P.part u = P.part v := by
    have key (i : H) (j : C) (h0 : q i j ≠ 0) : P.part (.inl i) = P.part (.inr j) := by
      obtain ⟨s, hs, h4⟩ := Finset.exists_ne_zero_of_sum_ne_zero (h2 i j h0)
      exact (hz hs h4).1.trans (hz hs h4).2.symm
    rcases u with i | j <;> rcases v with i' | j'
    · exact huv.elim
    · exact key i j' huv
    · exact (key i' j huv).symm
    · exact huv.elim
  have hreach (u v : H ⊕ C) (huv : (graph q).Reachable u v) : P.part u = P.part v := by
    obtain ⟨w⟩ := huv
    induction w with
    | nil => rfl
    | cons h _ ih => exact (hadj _ _ h).trans ih
  let φ : (graph q).ConnectedComponent → P.parts := Quot.lift (fun v => ⟨P.part v, hp v⟩)
    fun u v huv => Subtype.ext (hreach u v huv)
  have hsurj : Function.Surjective φ := by
    rintro ⟨s, hs⟩
    obtain ⟨v, hv⟩ := P.nonempty_of_mem_parts hs
    exact ⟨Quot.mk _ v, Subtype.ext (P.part_eq_of_mem hs hv)⟩
  have := Nat.card_le_card_of_surjective φ hsurj
  simp only [Nat.card_eq_fintype_card, Fintype.card_coe] at this
  rw [← Nat.card_eq_fintype_card] at this
  omega

/-- **The units target.** At most `k` units suffice exactly when the `N` streams divide into at
least `N - k` self-sufficient groups. This holds for any set of forbidden matches. -/
theorem exists_units_le_iff (k : ℕ) :
    (∃ q, Network ok h c q ∧ units q ≤ k) ↔
      ∃ P : Finpartition (univ : Finset (H ⊕ C)), (∀ s ∈ P.parts, SelfSufficient ok h c s) ∧
        Fintype.card H + Fintype.card C ≤ k + #P.parts := by
  constructor
  · rintro ⟨q, hq, hk⟩
    obtain ⟨P, h1, h2⟩ := hq.exists_partition
    exact ⟨P, h1, by omega⟩
  · rintro ⟨P, h1, h2⟩
    obtain ⟨q, hq, h3⟩ := exists_network_of_partition h1
    exact ⟨q, hq, by omega⟩

/-- When every match is permitted, a group is self-sufficient exactly when its hot and cold duties
balance. -/
theorem selfSufficient_iff_balance (hh : ∀ i, 0 ≤ h i) (hc : ∀ j, 0 ≤ c j)
    (s : Finset (H ⊕ C)) : SelfSufficient (fun _ _ => True) h c s ↔
      ∑ i with .inl i ∈ s, h i = ∑ j with .inr j ∈ s, c j := by
  simp only [Finset.sum_filter]
  constructor
  · rintro ⟨q, hq⟩
    simp only [← hq.hot, ← hq.cold]
    exact Finset.sum_comm
  · intro hb
    set h' : H → ℝ := fun i => if .inl i ∈ s then h i else 0 with hh'
    set c' : C → ℝ := fun j => if .inr j ∈ s then c j else 0 with hc'
    have h0 (i : H) : 0 ≤ h' i := by simp only [hh']; split_ifs; exacts [hh i, le_rfl]
    have c0 (j : C) : 0 ≤ c' j := by simp only [hc']; split_ifs; exacts [hc j, le_rfl]
    have hz (i : H) (hi : h' i ≠ 0) : Sum.inl i ∈ s := by
      by_contra hn; exact hi (by simp [hh', hn])
    have cz (j : C) (hj : c' j ≠ 0) : Sum.inr j ∈ s := by
      by_contra hn; exact hj (by simp [hc', hn])
    refine ⟨fun i j => h' i * c' j / ∑ i, h' i, fun i j => div_nonneg (mul_nonneg (h0 i) (c0 j))
      (Finset.sum_nonneg fun i _ => h0 i), fun i j hne => ?_, fun i => ?_, fun j => ?_⟩
    · have := (div_ne_zero_iff.1 hne).1
      exact ⟨trivial, hz i (left_ne_zero_of_mul this), cz j (right_ne_zero_of_mul this)⟩
    · rw [← Finset.sum_div, ← Finset.mul_sum, ← hb]
      by_cases hT : ∑ i, h' i = 0
      · have hi := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => h0 i).1 hT i (mem_univ i)
        rw [hi, zero_mul, zero_div]; exact hi.symm
      · exact mul_div_cancel_right₀ _ hT
    · rw [← Finset.sum_div, ← Finset.sum_mul]
      by_cases hT : ∑ i, h' i = 0
      · have hj := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => c0 j).1 (hb ▸ hT) j (mem_univ j)
        rw [hj, mul_zero, zero_div]; exact hj.symm
      · exact mul_div_cancel_left₀ _ hT
/-- **The units target with every match permitted.** At most `k` units suffice exactly when the
`N` streams divide into at least `N - k` groups that are each in heat balance. -/
theorem exists_units_le_iff_balanced (hh : ∀ i, 0 ≤ h i) (hc : ∀ j, 0 ≤ c j) (k : ℕ) :
    (∃ q, Network (fun _ _ => True) h c q ∧ units q ≤ k) ↔
      ∃ P : Finpartition (univ : Finset (H ⊕ C)),
        (∀ s ∈ P.parts, ∑ i with .inl i ∈ s, h i = ∑ j with .inr j ∈ s, c j) ∧
        Fintype.card H + Fintype.card C ≤ k + #P.parts := by
  simp only [exists_units_le_iff, selfSufficient_iff_balance hh hc]
end Partition

/-- Duties of two hot streams. -/
def hotDuty : Fin 2 → ℝ := ![1, 2]
/-- Duties of two cold streams. -/
def coldDuty : Fin 2 → ℝ := ![1, 2]
/-- Hot stream 0 may not be matched with cold stream 0. -/
def mayMatch (i j : Fin 2) : Prop := ¬(i = 0 ∧ j = 0)

/-- With every match permitted, pair the streams of equal duty. -/
theorem direct_network : Network (fun _ _ => True) hotDuty coldDuty ![![1, 0], ![0, 2]] := by
  constructor <;> simp [Fin.forall_fin_two, hotDuty, coldDuty]

/-- The direct pairing uses two units, in two subnetworks. -/
theorem direct_units : units (![![1, 0], ![0, 2]] : Fin 2 → Fin 2 → ℝ) = 2 := by
  have : {p : Fin 2 × Fin 2 | (![![1, 0], ![0, 2]] : Fin 2 → Fin 2 → ℝ) p.1 p.2 ≠ 0} =
      ({(0, 0), (1, 1)} : Finset (Fin 2 × Fin 2)) := by
    ext ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp
  rw [units, this, Set.ncard_coe_finset]; rfl

/-- The same duties remain feasible when one match is forbidden. -/
theorem forbidden_network : Network mayMatch hotDuty coldDuty ![![0, 1], ![1, 1]] := by
  constructor <;> simp [Fin.forall_fin_two, hotDuty, coldDuty, mayMatch] <;> norm_num

/-- **Counting balanced groups can undershoot.** The streams still split into two balanced groups,
so `N - S` suggests two units. With one match forbidden, every feasible network needs three. -/
theorem forbidden_units {q : Fin 2 → Fin 2 → ℝ} (hq : Network mayMatch hotDuty coldDuty q) :
    units q = 3 := by
  have h00 : q 0 0 = 0 := by by_contra h; exact hq.allowed 0 0 h ⟨rfl, rfl⟩
  have h0 := hq.hot 0
  have h1 := hq.hot 1
  have c0 := hq.cold 0
  simp only [Fin.sum_univ_two, hotDuty, coldDuty, Matrix.cons_val_zero,
    Matrix.cons_val_one] at h0 h1 c0
  have h01 : q 0 1 = 1 := by linarith
  have h10 : q 1 0 = 1 := by linarith
  have h11 : q 1 1 = 1 := by linarith
  have : {p : Fin 2 × Fin 2 | q p.1 p.2 ≠ 0} =
      ({(0, 1), (1, 0), (1, 1)} : Finset (Fin 2 × Fin 2)) := by
    ext ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [h00, h01, h10, h11]
  rw [units, this, Set.ncard_coe_finset]; rfl

end FormalChem.ChemicalEngineering.HeatExchangerUnits
