/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic

/-!
# Adair equilibrium binding and the Hill slope

A single ligand of activity x exchanges with a protein having n binding sites.
The unliganded weight is the reference state. There are no linked ligands.
See Wyman and Gill, Binding and Linkage (1990), Chapter 2.

The Hill slope is a local response of the occupancy odds to activity. Its site
count bound uses only the support of the occupancy distribution. For two sites
a slope above one detects increasing intrinsic step constants. With more sites
the converse fails, even at half saturation, as the four-site example shows.

## ModelAssumptions

- **Premise structure**: `ModelAssumptions` (4 local fields — `sites_pos`, `unbound`,
  `nonnegative`, `fully_bound_pos`; no parent).
- **Physical idealizations**: A single ligand binds at up to `n` sites with fixed Adair
  coefficients.
- **Validity regime**: Use positive activity for the log slope and a positive site count for
  normalization.
- **Failure modes**: With only the unbound state populated, occupancy is constant and its variance
  vanishes.
- **Regime-independent results**: The binding polynomial is the zeroth weighted sum even at zero
  activity.
-/

namespace ChemPaperLib.Biochemistry.ProteinLigandBindingAdair

noncomputable section
open Finset Set

/-- Unnormalized sum of an observable of the number of bound ligands. -/
def weightedSum (n : ℕ) (β f : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑ i ∈ range (n + 1), f i * (β i * x ^ i)

/-- Total statistical weight of all occupancy classes. -/
def bindingPolynomial (n : ℕ) (β : ℕ → ℝ) : ℝ → ℝ := weightedSum n β (fun _ => 1)

/-- Binding sum weighted by the number of bound ligands. -/
def firstMomentSum (n : ℕ) (β : ℕ → ℝ) : ℝ → ℝ := weightedSum n β (fun i => i)

/-- Binding sum weighted by the squared number of bound ligands. -/
def secondMomentSum (n : ℕ) (β : ℕ → ℝ) : ℝ → ℝ := weightedSum n β (fun i => (i : ℝ)^2)

/-- Mean number of bound ligands per protein. -/
def meanOccupancy (n : ℕ) (β : ℕ → ℝ) (x : ℝ) : ℝ :=
  firstMomentSum n β x / bindingPolynomial n β x

/-- Mean fraction of occupied sites. -/
def fractionalOccupancy (n : ℕ) (β : ℕ → ℝ) (x : ℝ) : ℝ := meanOccupancy n β x / n

/-- Population average of the squared deviation from the mean number bound. -/
def occupancyVariance (n : ℕ) (β : ℕ → ℝ) (x : ℝ) : ℝ :=
  weightedSum n β (fun i => ((i : ℝ) - meanOccupancy n β x)^2) x / bindingPolynomial n β x

/-- Logarithmic activity derivative of the log odds, written as x times d/dx. -/
def hillCoefficient (n : ℕ) (β : ℕ → ℝ) (x : ℝ) : ℝ :=
  x * deriv (fun t => Real.log (fractionalOccupancy n β t / (1 - fractionalOccupancy n β t))) x

/-- Adair coefficients for identical independent sites of affinity `K`. -/
def independentCoefficients (n : ℕ) (K : ℝ) (i : ℕ) : ℝ := n.choose i * K ^ i

/-- Intrinsic constant for the transition from i to i+1, corrected for multiplicity. -/
def intrinsicConstant (n : ℕ) (β : ℕ → ℝ) (i : ℕ) : ℝ :=
  ((i : ℝ) + 1) * β (i + 1) / (((n : ℝ) - i) * β i)

/-- Positive site count, unit unbound weight and nonnegative coefficients with positive full
  occupancy weight. -/
structure ModelAssumptions (n : ℕ) (β : ℕ → ℝ) : Prop where
  sites_pos : 0 < n
  unbound : β 0 = 1
  nonnegative : ∀ i ≤ n, 0 ≤ β i
  fully_bound_pos : 0 < β n

variable {n : ℕ} {β : ℕ → ℝ} {x : ℝ}

theorem bindingPolynomial_expansion (n : ℕ) (β : ℕ → ℝ) (x : ℝ) :
    bindingPolynomial n β x = ∑ i ∈ range (n + 1), β i * x^i := by
  simp [bindingPolynomial, weightedSum]

private lemma weight_nonneg (h : ModelAssumptions n β) (hx : 0 < x)
    {i : ℕ} (hi : i ∈ range (n + 1)) : 0 ≤ β i * x^i :=
  mul_nonneg (h.nonnegative i (by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hi))
    (pow_nonneg hx.le _)

private lemma poly_pos (h : ModelAssumptions n β) (hx : 0 < x) : 0 < bindingPolynomial n β x := by
  rw [bindingPolynomial_expansion]
  exact sum_pos' (fun _ hi => weight_nonneg h hx hi) ⟨0, by simp, by simp [h.unbound]⟩

private lemma weightedSum_deriv (n : ℕ) (β f : ℕ → ℝ) (hx : 0 < x) :
    HasDerivAt (weightedSum n β f) (weightedSum n β (fun i => f i * i) x / x) x := by
  unfold weightedSum
  rw [sum_div]
  apply HasDerivAt.fun_sum
  intro i _
  convert (((hasDerivAt_pow i x).const_mul (β i)).const_mul (f i)) using 1
  cases i with
  | zero => simp
  | succ j => simp [pow_succ]; field_simp

private lemma poly_deriv (n : ℕ) (β : ℕ → ℝ) (hx : 0 < x) :
    HasDerivAt (bindingPolynomial n β) (firstMomentSum n β x / x) x := by
  simpa [bindingPolynomial, firstMomentSum] using weightedSum_deriv n β (fun _ => 1) hx

private lemma first_deriv (n : ℕ) (β : ℕ → ℝ) (hx : 0 < x) :
    HasDerivAt (firstMomentSum n β) (secondMomentSum n β x / x) x := by
  simpa [firstMomentSum, secondMomentSum, sq] using weightedSum_deriv n β (fun i => (i : ℝ)) hx

theorem fractionalOccupancy_eq_logDerivative (h : ModelAssumptions n β) (hx : 0 < x) :
    fractionalOccupancy n β x = x * deriv (fun t => Real.log (bindingPolynomial n β t)) x / n := by
  rw [((poly_deriv n β hx).log (poly_pos h hx).ne').deriv]
  unfold fractionalOccupancy meanOccupancy
  field_simp

private lemma mean_bounds (h : ModelAssumptions n β) (hx : 0 < x) :
    0 < meanOccupancy n β x ∧ meanOccupancy n β x < n := by
  have hp := poly_pos h hx
  have hm : 0 < firstMomentSum n β x := by
    apply sum_pos' (fun i hi => mul_nonneg (Nat.cast_nonneg i) (weight_nonneg h hx hi))
    exact ⟨n, by simp, mul_pos (Nat.cast_pos.mpr h.sites_pos)
      (mul_pos h.fully_bound_pos (pow_pos hx _))⟩
  refine ⟨div_pos hm hp, (div_lt_iff₀ hp).mpr ?_⟩
  rw [bindingPolynomial_expansion, mul_sum]
  unfold firstMomentSum weightedSum
  apply sum_lt_sum
  · intro i hi
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (mem_range_succ_iff.mp hi))
      (weight_nonneg h hx hi)
  · exact ⟨0, by simp, by simpa [h.unbound] using (Nat.cast_pos.mpr h.sites_pos : 0 < (n : ℝ))⟩

theorem fractionalOccupancy_mem_Ioo (h : ModelAssumptions n β) (hx : 0 < x) :
    fractionalOccupancy n β x ∈ Set.Ioo 0 1 := by
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr h.sites_pos
  obtain ⟨hl, hu⟩ := mean_bounds h hx
  exact ⟨div_pos hl hn, (div_lt_one hn).mpr hu⟩

private lemma variance_eq_moments (h : ModelAssumptions n β) (hx : 0 < x) :
    occupancyVariance n β x = secondMomentSum n β x / bindingPolynomial n β x -
      (meanOccupancy n β x)^2 := by
  let m := meanOccupancy n β x
  have he : weightedSum n β (fun i => ((i : ℝ) - m)^2) x =
      secondMomentSum n β x - 2 * m * firstMomentSum n β x + m^2 * bindingPolynomial n β x := by
    unfold weightedSum secondMomentSum firstMomentSum bindingPolynomial
    simp only [weightedSum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    ring
  change weightedSum n β _ x / _ = _
  rw [he]
  dsimp only [m, meanOccupancy]
  field_simp [(poly_pos h hx).ne']
  ring

private lemma saturation_deriv (h : ModelAssumptions n β) (hx : 0 < x) :
    HasDerivAt (fractionalOccupancy n β) (occupancyVariance n β x / (n * x)) x := by
  have hd := ((first_deriv n β hx).div (poly_deriv n β hx) (poly_pos h hx).ne').div_const (n : ℝ)
  convert hd using 1
  · rfl
  rw [variance_eq_moments h hx, meanOccupancy]
  field_simp

theorem fractionalOccupancy_deriv_eq_variance (h : ModelAssumptions n β) (hx : 0 < x) :
    deriv (fractionalOccupancy n β) x = occupancyVariance n β x / (n * x) :=
  (saturation_deriv h hx).deriv

theorem fractionalOccupancy_deriv_pos (h : ModelAssumptions n β) (hx : 0 < x) :
    0 < deriv (fractionalOccupancy n β) x := by
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr h.sites_pos
  rw [fractionalOccupancy_deriv_eq_variance h hx]
  apply div_pos _ (mul_pos hn hx)
  apply div_pos _ (poly_pos h hx)
  apply sum_pos' (fun i hi => mul_nonneg (sq_nonneg _) (weight_nonneg h hx hi))
  refine ⟨0, by simp, ?_⟩
  simpa [h.unbound] using sq_pos_of_pos (mean_bounds h hx).1

theorem fractionalOccupancy_strictMonoOn (h : ModelAssumptions n β) :
    StrictMonoOn (fractionalOccupancy n β) (Ioi 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioi _)
    (fun _ hx => (saturation_deriv h hx).continuousAt.continuousWithinAt)
  exact fun _ hx => fractionalOccupancy_deriv_pos h (interior_subset hx)

private lemma hill_chain {Y : ℝ → ℝ} {s : ℝ} (hd : HasDerivAt Y s x) (hy : Y x ∈ Set.Ioo 0 1) :
    x * deriv (fun t => Real.log (Y t / (1 - Y t))) x = x * s / (Y x * (1 - Y x)) := by
  have hc : 0 < 1 - Y x := sub_pos.mpr hy.2
  have hd' := ((hd.div (hd.const_sub 1) hc.ne').log (div_pos hy.1 hc).ne').deriv
  simp only [Pi.div_apply] at hd'
  rw [hd']
  field_simp [hc.ne', hy.1.ne']
  ring

theorem hillCoefficient_eq_variance (h : ModelAssumptions n β) (hx : 0 < x) :
    hillCoefficient n β x = occupancyVariance n β x /
      (n * fractionalOccupancy n β x * (1 - fractionalOccupancy n β x)) := by
  rw [hillCoefficient, hill_chain (saturation_deriv h hx) (fractionalOccupancy_mem_Ioo h hx)]
  field_simp

theorem halfSaturation_hillCoefficient (h : ModelAssumptions n β) (hx : 0 < x)
    (hy : fractionalOccupancy n β x = 1 / 2) :
    hillCoefficient n β x = 4 * occupancyVariance n β x / n := by
  rw [hillCoefficient_eq_variance h hx, hy]
  ring

private lemma secondMoment_le (h : ModelAssumptions n β) (hx : 0 < x) :
    secondMomentSum n β x ≤ n * firstMomentSum n β x := by
  unfold secondMomentSum firstMomentSum weightedSum
  rw [mul_sum]
  apply sum_le_sum
  intro i hi
  dsimp only
  rw [← mul_assoc (n : ℝ), sq]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (mem_range_succ_iff.mp hi)) (Nat.cast_nonneg i))
    (weight_nonneg h hx hi)

theorem hillCoefficient_le_sites (h : ModelAssumptions n β) (hx : 0 < x) :
    hillCoefficient n β x ≤ n := by
  obtain ⟨hl, hu⟩ := fractionalOccupancy_mem_Ioo h hx
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr h.sites_pos
  have hp := poly_pos h hx
  rw [hillCoefficient_eq_variance h hx, div_le_iff₀ (mul_pos (mul_pos hn hl) (sub_pos.mpr hu)),
    variance_eq_moments h hx]
  unfold fractionalOccupancy meanOccupancy
  field_simp [hn.ne', hp.ne']
  nlinarith [mul_nonneg (sub_nonneg.mpr (secondMoment_le h hx)) hp.le]

theorem independent_bindingPolynomial (n : ℕ) (K x : ℝ) :
    bindingPolynomial n (independentCoefficients n K) x = (1 + K * x)^n := by
  rw [bindingPolynomial_expansion, add_comm 1, add_pow]
  apply sum_congr rfl
  intro i _
  simp only [independentCoefficients, one_pow, mul_one, mul_pow]
  ring

private lemma independent_model (hn : 0 < n) {K : ℝ} (hK : 0 < K) :
    ModelAssumptions n (independentCoefficients n K) := by
  refine ⟨hn, by simp [independentCoefficients], ?_, ?_⟩
  · intro i _
    unfold independentCoefficients
    positivity
  · simpa [independentCoefficients] using pow_pos hK n

theorem independent_fractionalOccupancy (hn : 0 < n) {K : ℝ} (hK : 0 < K) (hx : 0 < x) :
    fractionalOccupancy n (independentCoefficients n K) x = K * x / (1 + K * x) := by
  rw [fractionalOccupancy_eq_logDerivative (independent_model hn hK) hx]
  simp_rw [independent_bindingPolynomial]
  have ha : HasDerivAt (fun t : ℝ => 1 + K * t) K x := by
    simpa using (((hasDerivAt_id x).const_mul K).const_add 1)
  have hb : 0 < 1 + K * x := by positivity
  have hd := ((ha.pow n).log (pow_pos hb _).ne').deriv
  simp only [Pi.pow_apply] at hd
  rw [hd]
  cases n with
  | zero => omega
  | succ m =>
    simp only [Nat.succ_sub_one, pow_succ _ m]
    field_simp

theorem independent_hillCoefficient (hn : 0 < n) {K : ℝ} (hK : 0 < K) (hx : 0 < x) :
    hillCoefficient n (independentCoefficients n K) x = 1 := by
  have he : (fun t => Real.log (fractionalOccupancy n (independentCoefficients n K) t /
      (1 - fractionalOccupancy n (independentCoefficients n K) t))) =ᶠ[nhds x]
      (fun t => Real.log (K * t)) := by
    filter_upwards [lt_mem_nhds hx] with t ht
    rw [independent_fractionalOccupancy hn hK ht]
    congr 1
    have hp : 0 < 1 + K * t := by positivity
    field_simp [hp.ne']
    ring
  have hd := (((hasDerivAt_id x).const_mul K).log (mul_pos hK hx).ne').deriv
  simp only [id_eq, mul_one] at hd
  rw [hillCoefficient, he.deriv_eq, hd]
  field_simp

private lemma hill_gt_one_iff (h : ModelAssumptions n β) (hx : 0 < x) :
    1 < hillCoefficient n β x ↔
      (secondMomentSum n β x - firstMomentSum n β x) *
          (n * bindingPolynomial n β x - firstMomentSum n β x) >
        firstMomentSum n β x * (n * firstMomentSum n β x - secondMomentSum n β x) := by
  obtain ⟨hl, hu⟩ := fractionalOccupancy_mem_Ioo h hx
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr h.sites_pos
  have hp := poly_pos h hx
  rw [hillCoefficient_eq_variance h hx, lt_div_iff₀ (mul_pos (mul_pos hn hl) (sub_pos.mpr hu)),
    variance_eq_moments h hx]
  unfold fractionalOccupancy meanOccupancy
  field_simp [hn.ne', hp.ne']
  constructor <;> intro hlt <;> linarith

theorem twoSite_positiveCooperativity_iff (h : ModelAssumptions 2 β) (hb : 0 < β 1)
    (hx : 0 < x) :
    1 < hillCoefficient 2 β x ↔ intrinsicConstant 2 β 0 < intrinsicConstant 2 β 1 := by
  rw [hill_gt_one_iff h hx]
  norm_num [firstMomentSum, secondMomentSum, bindingPolynomial, weightedSum,
    intrinsicConstant, sum_range_succ, h.unbound]
  field_simp
  constructor <;> intro hlt
  · nlinarith [mul_pos (sq_pos_of_pos hx) (show 0 < β 2 from h.fully_bound_pos)]
  · nlinarith [mul_pos (sq_pos_of_pos hx) (show 0 < 4 * β 2 - β 1 ^ 2 by nlinarith)]

/-- At half occupancy this four-site model has a Hill slope above one despite
a decrease between its first two intrinsic association constants. -/
theorem fourSite_cooperativity_counterexample :
    ∃ β : ℕ → ℝ, ModelAssumptions 4 β ∧ fractionalOccupancy 4 β 1 = 1 / 2 ∧
      hillCoefficient 4 β 1 = 16 / 11 ∧ intrinsicConstant 4 β 1 < intrinsicConstant 4 β 0 := by
  let β : ℕ → ℝ := fun i => if i = 1 ∨ i = 3 then 4 else 1
  have h : ModelAssumptions 4 β := ⟨by decide, by norm_num [β],
    fun i _ => by dsimp [β]; split <;> norm_num, by norm_num [β]⟩
  have hy : fractionalOccupancy 4 β 1 = 1 / 2 := by
    norm_num [fractionalOccupancy, meanOccupancy, firstMomentSum, bindingPolynomial,
      weightedSum, sum_range_succ, β]
  refine ⟨β, h, hy, ?_, by norm_num [intrinsicConstant, β]⟩
  rw [halfSaturation_hillCoefficient h (by norm_num) hy, variance_eq_moments h (by norm_num)]
  norm_num [meanOccupancy, firstMomentSum, secondMomentSum, bindingPolynomial, weightedSum,
    sum_range_succ, β]

/-- Pairwise comparison of two strictly positive weight sequences: if their
ratio increases, the first sequence gives a larger mean index. -/
private lemma increasing_ratio_tilt {n : ℕ} (hn : 1 < n) (A B r : ℕ → ℝ)
    (hb : ∀ i < n, 0 < B i) (ha : ∀ i < n, A i = r i * B i)
    (hr : StrictMonoOn r (Set.Iio n)) :
    (∑ i ∈ range n, A i) * (∑ i ∈ range n, i * B i) <
      (∑ i ∈ range n, i * A i) * (∑ i ∈ range n, B i) := by
  let d (i j : ℕ) : ℝ := ((i : ℝ) - j) * (A i * B j - A j * B i)
  have factor {i j : ℕ} (hi : i < n) (hj : j < n) :
      d i j = (((i : ℝ) - j) * (r i - r j)) * (B i * B j) := by
    dsimp [d]
    rw [ha i hi, ha j hj]
    ring
  have nonneg {i j : ℕ} (hi : i < n) (hj : j < n) : 0 ≤ d i j := by
    rw [factor hi hj]
    apply mul_nonneg _ (mul_pos (hb i hi) (hb j hj)).le
    rcases le_total j i with hji | hij
    · exact mul_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hji))
        (sub_nonneg.mpr (hr.monotoneOn hj hi hji))
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (Nat.cast_le.mpr hij))
        (sub_nonpos.mpr (hr.monotoneOn hi hj hij))
  have hz : 0 < n := by omega
  have hs : 0 < ∑ i ∈ range n, ∑ j ∈ range n, d i j := by
    apply sum_pos' (fun i hi => sum_nonneg (fun j hj =>
      nonneg (Finset.mem_range.mp hi) (Finset.mem_range.mp hj)))
    refine ⟨1, Finset.mem_range.mpr hn, sum_pos' (fun j hj => nonneg hn (Finset.mem_range.mp hj))
      ⟨0, Finset.mem_range.mpr hz, ?_⟩⟩
    rw [factor hn hz]
    exact mul_pos (mul_pos (by norm_num) (sub_pos.mpr (hr hz hn (by decide))))
      (mul_pos (hb 1 hn) (hb 0 hz))
  let term (i j : ℕ) : ℝ := (i * A i) * B j - A i * (j * B j)
  have decomp (i j : ℕ) : d i j = term i j + term j i := by dsimp [d, term]; ring
  simp only [decomp, sum_add_distrib] at hs
  rw [sum_comm (f := fun i j => term j i)] at hs
  simp only [term, sum_sub_distrib, ← mul_sum, ← sum_mul] at hs
  linarith

/-- The sufficient direction for arbitrary site count follows by comparing
the populations weighted by bound and vacant site counts. -/
theorem increasingIntrinsicConstants_hillCoefficient_gt_one (h : ModelAssumptions n β)
    (hn : 1 < n) (hβ : ∀ i ≤ n, 0 < β i)
    (hr : StrictMonoOn (intrinsicConstant n β) (Set.Iio n)) (hx : 0 < x) :
    1 < hillCoefficient n β x := by
  let w (i : ℕ) : ℝ := β i * x^i
  let A (i : ℕ) : ℝ := ((i : ℝ) + 1) * w (i + 1)
  let B (i : ℕ) : ℝ := ((n : ℝ) - i) * w i
  have hb (i : ℕ) (hi : i < n) : 0 < B i :=
    mul_pos (sub_pos.mpr (Nat.cast_lt.mpr hi)) (mul_pos (hβ i hi.le) (pow_pos hx _))
  have ha (i : ℕ) (hi : i < n) : A i = (x * intrinsicConstant n β i) * B i := by
    have hd : 0 < ((n : ℝ) - i) * β i := mul_pos (sub_pos.mpr (Nat.cast_lt.mpr hi)) (hβ i hi.le)
    dsimp [A, B, w, intrinsicConstant]
    rw [pow_succ]
    linear_combination -(x * x^i) * (div_mul_cancel₀ (((i : ℝ) + 1) * β (i + 1)) hd.ne')
  have tilt := increasing_ratio_tilt hn A B (fun i => x * intrinsicConstant n β i) hb ha
    (fun i hi j hj hij => mul_lt_mul_of_pos_left (hr hi hj hij) hx)
  have a0 : ∑ i ∈ range n, A i = firstMomentSum n β x := by
    unfold firstMomentSum weightedSum
    rw [sum_range_succ']
    simp [A, w]
  have a1 : ∑ i ∈ range n, i * A i = secondMomentSum n β x - firstMomentSum n β x := by
    unfold secondMomentSum firstMomentSum weightedSum
    rw [← sum_sub_distrib, sum_range_succ']
    simp only [Nat.cast_zero, zero_pow (by decide : 2 ≠ 0), zero_mul, sub_zero, add_zero,
      Nat.cast_succ]
    apply sum_congr rfl
    intro i _
    dsimp [A, w]
    ring
  have b0 : ∑ i ∈ range n, B i = n * bindingPolynomial n β x - firstMomentSum n β x := by
    rw [bindingPolynomial_expansion]
    unfold firstMomentSum weightedSum
    rw [mul_sum, ← sum_sub_distrib, sum_range_succ]
    simp [B, w, sub_mul]
  have b1 : ∑ i ∈ range n, i * B i = n * firstMomentSum n β x - secondMomentSum n β x := by
    unfold secondMomentSum firstMomentSum weightedSum
    rw [mul_sum, ← sum_sub_distrib, sum_range_succ]
    simp only [sq, mul_assoc, sub_self, add_zero]
    apply sum_congr rfl
    intro i _
    dsimp [B, w]
    ring
  apply (hill_gt_one_iff h hx).mpr
  simpa only [a0, a1, b0, b1] using tilt

theorem modelAssumptions_bridge (h : ModelAssumptions n β) :
    ∀ x > 0, fractionalOccupancy n β x ∈ Set.Ioo 0 1 ∧
      0 < deriv (fractionalOccupancy n β) x ∧ hillCoefficient n β x ≤ n := by
  intro x hx
  exact ⟨fractionalOccupancy_mem_Ioo h hx, fractionalOccupancy_deriv_pos h hx,
    hillCoefficient_le_sites h hx⟩

end

end ChemPaperLib.Biochemistry.ProteinLigandBindingAdair
