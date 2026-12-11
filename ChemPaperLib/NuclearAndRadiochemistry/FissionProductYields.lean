import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Fission product mass yields

An event contributes both binary fragments, including two counts in a shared
mass bin. The masses can refer to primary fragments or to products after prompt
neutron emission, provided the event balance uses the same convention.

## ModelAssumptions

The primary event weights are nonnegative and sum to one. For complementary
primary masses, the distribution of the lighter fragment determines both halves
of the yield curve. Frequencies rise to an off-center mode and then fall. For
an even parent, twice the equal-split frequency lies below the frequency in the
neighboring light bin. These empirical inputs determine the peak-to-valley
difference. Conservation alone permits a central maximum. An odd parent has
two adjacent central bins of equal height.

The decay calculation concerns a finite serial isobaric chain ending in a
stable member. Each branching fraction describes transfer to the next member.
Any other branch leaves the selected chain without feeding back into it.
Independent production at the stable member is included. In the bridge, all
direct yields are nonnegative and sum to the selected mass yield, and each
on-chain branching fraction lies between zero and one.
-/

namespace ChemPaperLib.NuclearAndRadiochemistry.FissionProductYields

open Finset
open scoped BigOperators

noncomputable section

/-- Expected number of fragments in bin a for a weighted finite event sample. -/
def massYield {E : Type*} (events : Finset E) (w : E → ℝ) (left right : E → ℕ)
    (a : ℕ) : ℝ :=
  ∑ e ∈ events, ((if left e = a then w e else 0) + (if right e = a then w e else 0))

theorem massYield_nonneg {E : Type*} (events : Finset E) (w : E → ℝ) (left right : E → ℕ)
    (hw : ∀ e ∈ events, 0 ≤ w e) (a : ℕ) : 0 ≤ massYield events w left right a := by
  apply sum_nonneg
  intro e he
  apply add_nonneg <;> split_ifs <;> first | exact hw e he | exact le_rfl

private theorem sum_observable {E : Type*} (events : Finset E) (w : E → ℝ)
    (left right : E → ℕ) (bins : Finset ℕ)
    (cover : ∀ e ∈ events, left e ∈ bins ∧ right e ∈ bins) (f : ℕ → ℝ) :
    (∑ a ∈ bins, f a * massYield events w left right a) =
      ∑ e ∈ events, (f (left e) + f (right e)) * w e := by
  simp only [massYield, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro e he
  simp [mul_add, mul_ite, sum_add_distrib, (cover e he).1, (cover e he).2, add_mul]

theorem sum_massYield {E : Type*} (events : Finset E) (w : E → ℝ) (left right : E → ℕ)
    (bins : Finset ℕ) (cover : ∀ e ∈ events, left e ∈ bins ∧ right e ∈ bins)
    (hw : ∑ e ∈ events, w e = 1) :
    ∑ a ∈ bins, massYield events w left right a = 2 := by
  simpa [← mul_sum, hw, one_add_one_eq_two] using sum_observable events w left right bins cover (fun _ => 1)

theorem massMoment_eq_parent_sub_emission {E : Type*} (events : Finset E) (w : E → ℝ)
    (left right emitted : E → ℕ) (parent : ℕ) (bins : Finset ℕ)
    (cover : ∀ e ∈ events, left e ∈ bins ∧ right e ∈ bins)
    (hw : ∑ e ∈ events, w e = 1)
    (balance : ∀ e ∈ events, left e + right e + emitted e = parent) :
    (∑ a ∈ bins, (a : ℝ) * massYield events w left right a) =
      parent - ∑ e ∈ events, (emitted e : ℝ) * w e := by
  rw [sum_observable events w left right bins cover]
  have hevent (e : E) (he : e ∈ events) :
      ((left e : ℝ) + right e) * w e = (parent : ℝ) * w e - emitted e * w e := by
    have h : (left e : ℝ) + right e + emitted e = parent := by exact_mod_cast balance e he
    rw [← h]
    ring
  simp_rw [sum_congr rfl hevent, sum_sub_distrib, ← mul_sum, hw, mul_one]

theorem massMoment_eq_parent_iff {E : Type*} (events : Finset E) (w : E → ℝ)
    (left right emitted : E → ℕ) (parent : ℕ) (bins : Finset ℕ)
    (cover : ∀ e ∈ events, left e ∈ bins ∧ right e ∈ bins)
    (hw : ∑ e ∈ events, w e = 1) (hn : ∀ e ∈ events, 0 ≤ w e)
    (balance : ∀ e ∈ events, left e + right e + emitted e = parent) :
    (∑ a ∈ bins, (a : ℝ) * massYield events w left right a) = parent ↔
      ∀ e ∈ events, 0 < w e → emitted e = 0 := by
  rw [massMoment_eq_parent_sub_emission events w left right emitted parent bins cover hw balance,
    sub_eq_self, sum_eq_zero_iff_of_nonneg (fun e he => mul_nonneg
      (Nat.cast_nonneg (emitted e)) (hn e he))]
  constructor
  · intro h e he hp
    exact_mod_cast (mul_eq_zero.mp (h e he)).resolve_right hp.ne'
  · intro h e he
    obtain hz | hp := (hn e he).eq_or_lt
    · simp [← hz]
    · simp [h e he hp]

/-- Complementary binary events indexed by lighter masses up to the cutoff. -/
def binaryYield (parent cutoff : ℕ) (p : ℕ → ℝ) : ℕ → ℝ :=
  massYield (range (cutoff + 1)) p id (fun i => parent - i)

/-- Primary mass histogram for an even parent of mass number twice c. -/
abbrev complementaryYield (c : ℕ) (p : ℕ → ℝ) : ℕ → ℝ := binaryYield (2 * c) c p

private theorem light_bin {parent cutoff a : ℕ} (p : ℕ → ℝ) (ha : a ≤ cutoff)
    (hsep : a + cutoff < parent) : binaryYield parent cutoff p a = p a := by
  have hn (i : ℕ) (hi : i ∈ range (cutoff + 1)) : parent - i ≠ a := by
    have := mem_range.mp hi
    omega
  simp [binaryYield, massYield, sum_add_distrib, sum_eq_zero (fun i hi =>
    ite_eq_right (hn i hi)), show a < cutoff + 1 by omega]

theorem complementaryYield_light {a c : ℕ} (p : ℕ → ℝ) (ha : a < c) :
    complementaryYield c p a = p a :=
  light_bin p ha.le (by omega)

private theorem reflect_bin {parent cutoff a : ℕ} (p : ℕ → ℝ) (hc : cutoff ≤ parent)
    (ha : a ≤ parent) : binaryYield parent cutoff p (parent - a) = binaryYield parent cutoff p a := by
  unfold binaryYield massYield
  apply sum_congr rfl
  intro i hi
  have := mem_range.mp hi
  simp only [id_eq, show (i = parent - a) ↔ (parent - i = a) by omega,
    show (parent - i = parent - a) ↔ (i = a) by omega]
  exact add_comm _ _

theorem complementaryYield_reflect {a c : ℕ} (p : ℕ → ℝ) (ha : a ≤ 2 * c) :
    complementaryYield c p (2 * c - a) = complementaryYield c p a :=
  reflect_bin p (by omega) ha

theorem complementaryYield_center (c : ℕ) (p : ℕ → ℝ) :
    complementaryYield c p c = 2 * p c := by
  have h (i : ℕ) (hi : i ∈ range (c + 1)) : (2 * c - i = c) ↔ i = c := by
    have := mem_range.mp hi
    omega
  unfold complementaryYield binaryYield massYield
  calc
    _ = ∑ i ∈ range (c + 1), ((if i = c then p i else 0) + (if i = c then p i else 0)) := by
      apply sum_congr rfl
      intro i hi
      simp only [id_eq, h i hi]
    _ = _ := by simp [sum_add_distrib, two_mul]

/-- A normalized binary sample with an exact mass balance and a unique central maximum. -/
theorem symmetricSplit_counterexample (c : ℕ) :
    let y := massYield ({()} : Finset Unit) (fun _ => (1 : ℝ)) (fun _ => c) (fun _ => c)
    (∑ a ∈ range (2 * c + 1), y a) = 2 ∧
    (∑ a ∈ range (2 * c + 1), (a : ℝ) * y a) = (2 * c : ℕ) ∧
    y c = 2 ∧ ∀ a ≠ c, y a = 0 := by
  dsimp only
  have hc : c ∈ range (2 * c + 1) := mem_range.mpr (by omega)
  refine ⟨sum_massYield _ _ _ _ _ (fun _ _ => ⟨hc, hc⟩) (by simp), ?_,
    by norm_num [massYield], ?_⟩
  · simpa using massMoment_eq_parent_sub_emission ({()} : Finset Unit) (fun _ => (1 : ℝ))
      (fun _ => c) (fun _ => c) (fun _ => 0) (2 * c) _ (fun _ _ => ⟨hc, hc⟩) (by simp)
      (fun _ _ => by omega)
  · intro a ha
    simp [massYield, Ne.symm ha]

private theorem light_peak {a k last : ℕ} (p : ℕ → ℝ)
    (rise : StrictMonoOn p (Set.Iic k)) (fall : StrictAntiOn p (Set.Icc k last))
    (hk : k ≤ last) (ha : a ≤ last) (hne : a ≠ k) : p a < p k := by
  rcases lt_or_gt_of_ne hne with h | h
  · exact rise h.le (Set.mem_Iic.mpr le_rfl) h
  · exact fall ⟨le_rfl, hk⟩ ⟨h.le, ha⟩ h

/-- Empirical light-fragment frequencies rise and fall about k. Equal splits must
be rare enough to retain a valley after their two contributions are counted. -/
theorem empirical_bimodal {k c : ℕ} (p : ℕ → ℝ) (hk : k < c)
    (rise : StrictMonoOn p (Set.Iic k)) (fall : StrictAntiOn p (Set.Icc k (c - 1)))
    (gap : 2 * p c < p (c - 1)) :
    let y := complementaryYield c p
    y k = y (2 * c - k) ∧ (∀ a ≤ 2 * c, a ≠ k → a ≠ 2 * c - k → y a < y k) ∧
      y c < y (c - 1) ∧ y c < y (c + 1) ∧ y k - y c = p k - 2 * p c := by
  dsimp only
  have below (a : ℕ) (ha : a < c) (hne : a ≠ k) : p a < p k :=
    light_peak p rise fall (by omega) (by omega) hne
  have last_le : p (c - 1) ≤ p k := by
    by_cases h : c - 1 = k
    · simp [h]
    · exact (below _ (by omega) h).le
  have valley : complementaryYield c p c < complementaryYield c p (c - 1) := by
    rw [complementaryYield_center, complementaryYield_light p (by omega)]
    exact gap
  refine ⟨(complementaryYield_reflect p (by omega : k ≤ 2 * c)).symm, ?_, valley, ?_, ?_⟩
  · intro a ha h₁ h₂
    rw [complementaryYield_light p hk]
    rcases lt_trichotomy a c with h | rfl | h
    · rw [complementaryYield_light p h]
      exact below _ h h₁
    · rw [complementaryYield_center]
      exact gap.trans_le last_le
    · rw [← complementaryYield_reflect p ha, complementaryYield_light p (by omega)]
      exact below _ (by omega) (by omega)
  · rwa [← complementaryYield_reflect p (by omega : c + 1 ≤ 2 * c),
      show 2 * c - (c + 1) = c - 1 by omega]
  · rw [complementaryYield_light p hk, complementaryYield_center]

/-- With an odd parent the central pair has equal yield, with one count per bin
per near-symmetric event. There is no equal-split bin to count twice. -/
theorem oddParent_bimodal {k c : ℕ} (p : ℕ → ℝ) (hk : k < c)
    (rise : StrictMonoOn p (Set.Iic k)) (fall : StrictAntiOn p (Set.Icc k c)) :
    let parent := 2 * c + 1
    let y := binaryYield parent c p
    y k = y (parent - k) ∧ (∀ a ≤ parent, a ≠ k → a ≠ parent - k → y a < y k) ∧
      y c = y (c + 1) ∧ y c < y (c - 1) ∧ y (c + 1) < y (c + 2) ∧
      y k - y c = p k - p c := by
  dsimp only
  have light (a : ℕ) (ha : a ≤ c) : binaryYield (2 * c + 1) c p a = p a :=
    light_bin p ha (by omega)
  have reflect (a : ℕ) (ha : a ≤ 2 * c + 1) :
      binaryYield (2 * c + 1) c p (2 * c + 1 - a) = binaryYield (2 * c + 1) c p a :=
    reflect_bin p (by omega) ha
  have center := reflect c (by omega)
  rw [show 2 * c + 1 - c = c + 1 by omega] at center
  have valley : binaryYield (2 * c + 1) c p c < binaryYield (2 * c + 1) c p (c - 1) := by
    rw [light c le_rfl, light (c - 1) (by omega)]
    exact fall ⟨by omega, by omega⟩ ⟨hk.le, le_rfl⟩ (by omega)
  refine ⟨(reflect k (by omega)).symm, ?_, center.symm, valley, ?_, ?_⟩
  · intro a ha h₁ h₂
    rw [light k hk.le]
    by_cases h : a ≤ c
    · rw [light a h]
      exact light_peak p rise fall hk.le h h₁
    · rw [← reflect a ha, light _ (by omega)]
      exact light_peak p rise fall hk.le (by omega) (by omega)
  · rwa [center, ← reflect (c + 2) (by omega), show 2 * c + 1 - (c + 2) = c - 1 by omega]
  · rw [light k hk.le, light c le_rfl]

/-- Total production arriving at member n, from direct production and earlier decays. -/
def cumulativeYield (independent branch : ℕ → ℝ) : ℕ → ℝ
  | 0 => independent 0
  | n + 1 => independent (n + 1) + cumulativeYield independent branch n * branch n

/-- At a stable terminus n, each direct yield is weighted by all intervening branches. -/
theorem stableYield_path_sum (independent branch : ℕ → ℝ) (n : ℕ) :
    cumulativeYield independent branch n =
      ∑ i ∈ range (n + 1), independent i * ∏ j ∈ Ico i n, branch j := by
  induction n with
  | zero => simp [cumulativeYield]
  | succ n ih =>
    rw [cumulativeYield, ih, sum_mul, sum_range_succ (n := n + 1)]
    simp only [Ico_self, prod_empty, mul_one]
    rw [add_comm]
    apply congrArg (· + independent (n + 1))
    apply sum_congr rfl
    intro i hi
    rw [prod_Ico_succ_top (by have := mem_range.mp hi; omega), mul_assoc]

private theorem cumulativeYield_nonneg (independent branch : ℕ → ℝ) (n : ℕ)
    (hi : ∀ i ≤ n, 0 ≤ independent i) (hb : ∀ j < n, 0 ≤ branch j) :
    0 ≤ cumulativeYield independent branch n := by
  rw [stableYield_path_sum]
  exact sum_nonneg fun i h => mul_nonneg (hi _ (by have := mem_range.mp h; omega))
    (prod_nonneg fun j hj => hb _ (mem_Ico.mp hj).2)

theorem stableYield_ge_direct (independent branch : ℕ → ℝ) (n : ℕ)
    (hi : ∀ i ≤ n, 0 ≤ independent i) (hb : ∀ j < n, 0 ≤ branch j) :
    independent n ≤ cumulativeYield independent branch n := by
  cases n with
  | zero => exact le_rfl
  | succ n =>
    apply le_add_of_nonneg_right
    exact mul_nonneg (cumulativeYield_nonneg _ _ n (fun i h => hi i (by omega))
      (fun j h => hb j (by omega))) (hb n (by omega))

theorem stableYield_le_independent_sum (independent branch : ℕ → ℝ) (n : ℕ)
    (hi : ∀ i ≤ n, 0 ≤ independent i) (hb : ∀ j < n, branch j ∈ Set.Icc 0 1) :
    cumulativeYield independent branch n ≤ ∑ i ∈ range (n + 1), independent i := by
  rw [stableYield_path_sum]
  apply sum_le_sum
  intro i h
  apply mul_le_of_le_one_right (hi _ (by have := mem_range.mp h; omega))
  exact prod_le_one₀ (fun j hj => (hb j (mem_Ico.mp hj).2).1)
    (fun j hj => (hb j (mem_Ico.mp hj).2).2)

theorem stableYield_eq_sum_of_unit_branches (independent branch : ℕ → ℝ) (n : ℕ)
    (hb : ∀ j < n, branch j = 1) :
    cumulativeYield independent branch n = ∑ i ∈ range (n + 1), independent i := by
  rw [stableYield_path_sum]
  apply sum_congr rfl
  intro i _
  rw [prod_eq_one (fun j hj => hb j (mem_Ico.mp hj).2), mul_one]

/-- A primary binary ensemble and the independent production in its k-isobar chain. -/
structure ModelAssumptions (c k n : ℕ) (p independent branch : ℕ → ℝ) : Prop where
  lightMode : k < c
  nonnegative : ∀ i ∈ range (c + 1), 0 ≤ p i
  normalized : ∑ i ∈ range (c + 1), p i = 1
  rising : StrictMonoOn p (Set.Iic k)
  falling : StrictAntiOn p (Set.Icc k (c - 1))
  symmetricSuppression : 2 * p c < p (c - 1)
  independentNonnegative : ∀ i ≤ n, 0 ≤ independent i
  independentTotal : ∑ i ∈ range (n + 1), independent i = complementaryYield c p k
  branchFraction : ∀ j < n, branch j ∈ Set.Icc 0 1

/-- A normalized example with positive equal-split probability and partial chain transfer. -/
theorem modelAssumptions_satisfiable :
    ∃ p independent branch, ModelAssumptions 3 1 1 p independent branch ∧
      0 < p 3 ∧ 0 < branch 0 ∧ branch 0 < 1 := by
  let p : ℕ → ℝ := fun i => if i = 1 then 5 / 8 else if i = 2 then 5 / 16
    else if i = 3 then 1 / 16 else 0
  refine ⟨p, fun _ => 5 / 16, fun _ => 1 / 2, ?_, by norm_num [p], by norm_num, by norm_num⟩
  constructor
  · decide
  · intro i _
    dsimp [p]
    split_ifs <;> norm_num
  · norm_num [sum_range_succ, p]
  · intro i hi j hj hij
    change i ≤ 1 at hi
    change j ≤ 1 at hj
    obtain rfl : i = 0 := by omega
    obtain rfl : j = 1 := by omega
    norm_num [p]
  · intro i hi j hj hij
    change 1 ≤ i ∧ i ≤ 3 - 1 at hi
    change 1 ≤ j ∧ j ≤ 3 - 1 at hj
    obtain rfl : i = 1 := by omega
    obtain rfl : j = 2 := by omega
    norm_num [p]
  · norm_num [p]
  · intros
    norm_num
  · rw [complementaryYield_light p (by decide)]
    norm_num [sum_range_succ, p]
  · intros
    constructor <;> norm_num

theorem modelAssumptions_bridge {c k n : ℕ} {p independent branch : ℕ → ℝ}
    (h : ModelAssumptions c k n p independent branch) :
    let y := complementaryYield c p
    (∀ a, 0 ≤ y a) ∧ (∑ a ∈ range (2 * c + 1), y a) = 2 ∧
    (∑ a ∈ range (2 * c + 1), (a : ℝ) * y a) = (2 * c : ℕ) ∧
    y k = y (2 * c - k) ∧ (∀ a ≤ 2 * c, a ≠ k → a ≠ 2 * c - k → y a < y k) ∧
    y c < y (c - 1) ∧ y c < y (c + 1) ∧ y k - y c = p k - 2 * p c ∧
    independent n ≤ cumulativeYield independent branch n ∧ cumulativeYield independent branch n ≤ y k ∧
    cumulativeYield independent branch n =
      ∑ i ∈ range (n + 1), independent i * ∏ j ∈ Ico i n, branch j := by
  dsimp only
  have cover (i : ℕ) (hi : i ∈ range (c + 1)) :
      id i ∈ range (2 * c + 1) ∧ 2 * c - i ∈ range (2 * c + 1) := by
    simp only [mem_range, id_eq] at *
    omega
  obtain ⟨peaks, away, valleyL, valleyR, depth⟩ :=
    empirical_bimodal p h.lightMode h.rising h.falling h.symmetricSuppression
  refine ⟨massYield_nonneg _ _ _ _ h.nonnegative,
    sum_massYield _ _ _ _ _ cover h.normalized, ?_, peaks, away, valleyL, valleyR, depth,
    stableYield_ge_direct _ _ _ h.independentNonnegative (fun j hj => (h.branchFraction j hj).1),
    (stableYield_le_independent_sum _ _ _ h.independentNonnegative h.branchFraction).trans_eq
      h.independentTotal, stableYield_path_sum _ _ _⟩
  simpa [complementaryYield, binaryYield] using massMoment_eq_parent_sub_emission _ p id
    (fun i => 2 * c - i) (fun _ => 0) (2 * c) _ cover h.normalized (fun i hi => by
      have := mem_range.mp hi
      dsimp
      omega)

end
end ChemPaperLib.NuclearAndRadiochemistry.FissionProductYields
