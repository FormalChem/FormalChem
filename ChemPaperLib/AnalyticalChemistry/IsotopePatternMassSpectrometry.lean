import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Isotope envelopes on a mass lattice

A polynomial coefficient is the probability of a nominal mass (or a mass shift) in
units of a common lattice spacing. Multiplication models independent isotope draws.
A list can repeat an elemental polynomial once per atom. The moments below use the
same lattice units; shifts relative to a light isotopologue require adding its mass
to the mean. Nominal bins alone do not encode exact isotope mass defects.

For a binary element let `p` be the fixed heavy fraction, with both isotopes present.
The index counts heavy substitutions. For carbon the first satellite is M+1; for
chlorine it is M+2 in nominal mass units. Other elements in a common M+1 bin
contribute their own first-satellite ratios (see `modelAssumptions_bridge`).

CAT-ANA-015: the absolute all-light probability is exactly `(1-p)^n`. Relative
to the base peak it admits an exponential upper bound, but can remain 1 over
several successive atom counts. For p = 1/4 this happens at n = 1 and 2,
and the ratio is strictly smaller at n = 4. A mode is any integer in
[(n+1)p - 1, (n+1)p]; an integral endpoint gives two adjacent modes.
-/

namespace ChemPaperLib.AnalyticalChemistry.IsotopePatternMassSpectrometry

open Polynomial
noncomputable section

/-- Nonnegative peak probabilities with total abundance one. -/
def IsEnvelope (P : ℝ[X]) : Prop := (∀ k, 0 ≤ P.coeff k) ∧ P.eval 1 = 1

/-- Independent addition of nominal masses. -/
def convolve (P Q : ℝ[X]) : ℝ[X] := P * Q

/-- First moment of the normalized probability generating polynomial. -/
def meanMass (P : ℝ[X]) : ℝ := P.derivative.eval 1

/-- Second raw moment minus the square of the first moment. -/
def massVariance (P : ℝ[X]) : ℝ := (P.derivative * X).derivative.eval 1 - meanMass P ^ 2

/-- Generating polynomial indexed by the number of heavy substitutions. -/
def binaryEnvelope (n : ℕ) (p : ℝ) : ℝ[X] := (C p * X + C (1 - p)) ^ n

/-- A base peak attains the largest intensity over all indices. -/
def IsMode (P : ℝ[X]) (k : ℕ) : Prop := ∀ j, P.coeff j ≤ P.coeff k

theorem convolution_coeff (P Q : ℝ[X]) (k : ℕ) :
    (convolve P Q).coeff k = ∑ a ∈ Finset.antidiagonal k, P.coeff a.1 * Q.coeff a.2 :=
  coeff_mul P Q k

theorem convolution_closed {P Q : ℝ[X]} (hP : IsEnvelope P) (hQ : IsEnvelope Q) :
    IsEnvelope (convolve P Q) := by
  constructor
  · intro k
    rw [convolution_coeff]
    exact Finset.sum_nonneg fun a _ => mul_nonneg (hP.1 a.1) (hQ.1 a.2)
  · simp [convolve, hP.2, hQ.2]

theorem convolution_assoc_comm (P Q R : ℝ[X]) :
    convolve (convolve P Q) R = convolve P (convolve Q R) ∧ convolve P Q = convolve Q P :=
  ⟨mul_assoc .., mul_comm ..⟩

private theorem envelope_one : IsEnvelope 1 :=
  ⟨fun k => by simp [coeff_one]; split <;> norm_num, by simp⟩

private theorem prod_envelope (atoms : List ℝ[X]) (h : ∀ P ∈ atoms, IsEnvelope P) :
    IsEnvelope atoms.prod := by
  induction atoms with
  | nil => exact envelope_one
  | cons P ps ih =>
    exact convolution_closed (h P (by simp)) (ih (fun Q hQ => h Q (by simp [hQ])))

theorem molecular_envelope_normalized (atoms : List ℝ[X]) (h : ∀ P ∈ atoms, IsEnvelope P) :
    IsEnvelope atoms.prod ∧ ∑ k ∈ atoms.prod.support, atoms.prod.coeff k = 1 := by
  have he := prod_envelope atoms h
  exact ⟨he, by simpa [eval_eq_sum, Polynomial.sum] using he.2⟩

private theorem mean_range (P : ℝ[X]) {m : ℕ} (hm : P.natDegree < m) :
    meanMass P = ∑ k ∈ Finset.range m, P.coeff k * k := by
  simp only [meanMass, derivative_eval, one_pow, mul_one]
  exact P.sum_over_range' (by simp) m hm

private theorem weighted_coeff (P : ℝ[X]) (k : ℕ) :
    (P.derivative * X).coeff k = P.coeff k * k := by
  cases k <;> simp [coeff_derivative]

/-- The derivative formulas compute the coefficient-weighted mean and central variance. -/
theorem moments_eq_mass_sums {P : ℝ[X]} (hP : IsEnvelope P) :
    meanMass P = ∑ k ∈ Finset.range (P.natDegree + 1), P.coeff k * k ∧
    massVariance P = ∑ k ∈ Finset.range (P.natDegree + 1),
      P.coeff k * ((k : ℝ) - meanMass P) ^ 2 := by
  have hm := mean_range P (Nat.lt_succ_self _)
  have hd : (P.derivative * X).natDegree ≤ P.natDegree :=
    natDegree_le_iff_coeff_eq_zero.mpr fun k hk => by
      rw [weighted_coeff, coeff_eq_zero_of_natDegree_lt hk, zero_mul]
  have htotal := hP.2
  rw [eval_eq_sum_range] at htotal
  simp only [one_pow, mul_one] at htotal
  refine ⟨hm, ?_⟩
  change meanMass (P.derivative * X) - _ = _
  rw [mean_range _ (Nat.lt_succ_of_le hd)]
  simp_rw [weighted_coeff]
  conv_rhs =>
    enter [2, k]
    rw [show P.coeff k * ((k : ℝ) - meanMass P) ^ 2 =
      P.coeff k * k * k - P.coeff k * k * (2 * meanMass P) + P.coeff k * meanMass P ^ 2 by ring]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
    ← hm, htotal]
  ring

private theorem convolution_moments {P Q : ℝ[X]} (hP : IsEnvelope P) (hQ : IsEnvelope Q) :
    meanMass (P * Q) = meanMass P + meanMass Q ∧
    massVariance (P * Q) = massVariance P + massVariance Q := by
  simp [massVariance, meanMass, derivative_mul, hP.2, hQ.2]
  ring

theorem molecular_moments_add (atoms : List ℝ[X]) (h : ∀ P ∈ atoms, IsEnvelope P) :
    meanMass atoms.prod = (atoms.map meanMass).sum ∧
    massVariance atoms.prod = (atoms.map massVariance).sum := by
  induction atoms with
  | nil => simp [meanMass, massVariance]
  | cons P ps ih =>
    have ht : ∀ Q ∈ ps, IsEnvelope Q := fun Q hQ => h Q (by simp [hQ])
    obtain ⟨hm, hv⟩ := convolution_moments (h P (by simp)) (prod_envelope ps ht)
    simp [hm, hv, (ih ht).1, (ih ht).2]

theorem binary_peak_formula (n k : ℕ) (p : ℝ) :
    (binaryEnvelope n p).coeff k = p ^ k * (1 - p) ^ (n - k) * n.choose k := by
  rw [binaryEnvelope, add_pow, ← lcoeff_apply, map_sum]
  simp only [lcoeff_apply, mul_pow, ← C_pow, ← C_eq_natCast, coeff_mul_C, coeff_C_mul,
    coeff_X_pow]
  rw [Finset.sum_eq_single k]
  · simp
  · intro j _ hj
    simp [Ne.symm hj]
  · intro hk
    have hnk : n < k := by simpa using hk
    simp [Nat.choose_eq_zero_of_lt hnk]

private theorem light_peak (n : ℕ) (p : ℝ) :
    (binaryEnvelope n p).coeff 0 = (1 - p) ^ n := by simp [binary_peak_formula]

private theorem binary_valid (n : ℕ) {p : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1) :
    IsEnvelope (binaryEnvelope n p) := by
  constructor
  · intro k
    rw [binary_peak_formula]
    have := sub_nonneg.mpr hq
    positivity
  · simp [binaryEnvelope]

/-- The first satellite divided by the all-light peak identifies the atom count. -/
theorem binary_peak_ratio (n : ℕ) {p : ℝ} (hp : 0 < p) (hq : p < 1) :
    let P := binaryEnvelope n p
    P.coeff 1 / P.coeff 0 = n * p / (1 - p) ∧
      P.coeff 1 / P.coeff 0 * ((1 - p) / p) = n := by
  dsimp only
  have h0 : 0 < 1 - p := sub_pos.mpr hq
  have hr : (binaryEnvelope n p).coeff 1 / (binaryEnvelope n p).coeff 0 =
      n * p / (1 - p) := by
    cases n with
    | zero => simp [binary_peak_formula]
    | succ n =>
      rw [light_peak, binary_peak_formula]
      simp only [Nat.succ_sub_one, Nat.choose_one_right, pow_succ]
      field_simp
  refine ⟨hr, ?_⟩
  rw [hr]
  field_simp

/-- Expansion by a positive mass gap moves the first satellite to M+gap. -/
theorem binary_mass_spacing (n d : ℕ) (hd : 0 < d) (p : ℝ) :
    let P := expand ℝ d (binaryEnvelope n p)
    P.coeff d = (binaryEnvelope n p).coeff 1 ∧
      P.coeff 0 = (binaryEnvelope n p).coeff 0 ∧
      ∀ k, 0 < k → k < d → P.coeff k = 0 := by
  dsimp only
  simp only [coeff_expand hd, dvd_refl, ite_true, Nat.div_self hd, dvd_zero, Nat.zero_div]
  refine ⟨trivial, trivial, ?_⟩
  exact fun k hk hkd => ite_eq_right (fun h => (Nat.le_of_dvd hk h).not_gt hkd)

private theorem peak_pos {n k : ℕ} (hk : k ≤ n) {p : ℝ} (hp : 0 < p) (hq : p < 1) :
    0 < (binaryEnvelope n p).coeff k := by
  rw [binary_peak_formula]
  have := sub_pos.mpr hq
  have := Nat.choose_pos hk
  positivity

private theorem peak_recurrence {n k : ℕ} (hk : k < n) (p : ℝ) :
    (binaryEnvelope n p).coeff (k + 1) * ((k + 1 : ℝ) * (1 - p)) =
      (binaryEnvelope n p).coeff k * (((n : ℝ) - k) * p) := by
  have hc : (n.choose (k + 1) : ℝ) * (k + 1) = n.choose k * ((n : ℝ) - k) := by
    rw [← Nat.cast_sub hk.le]
    exact_mod_cast Nat.choose_succ_right_eq n k
  rw [binary_peak_formula, binary_peak_formula, pow_succ p,
    show n - k = (n - (k + 1)) + 1 by omega, pow_succ (1 - p)]
  linear_combination (p ^ k * p * (1 - p) ^ (n - (k + 1)) * (1 - p)) * hc

/-- The two weak inequalities determine both strict slopes and ties. -/
theorem binary_adjacent_peaks {n k : ℕ} (hk : k < n) {p : ℝ} (hp : 0 < p) (hq : p < 1) :
    let P := binaryEnvelope n p
    (P.coeff k ≤ P.coeff (k + 1) ↔ (k : ℝ) + 1 ≤ (n + 1 : ℝ) * p) ∧
    (P.coeff (k + 1) ≤ P.coeff k ↔ (n + 1 : ℝ) * p ≤ (k : ℝ) + 1) := by
  dsimp only
  have ha : 0 < ((k : ℝ) + 1) * (1 - p) := mul_pos (by positivity) (sub_pos.mpr hq)
  have hb := peak_pos hk.le hp hq
  have hr := peak_recurrence hk p
  constructor
  · rw [← mul_le_mul_iff_left₀ ha, hr, mul_le_mul_iff_right₀ hb]
    constructor <;> intro h <;> linarith
  · rw [← mul_le_mul_iff_left₀ ha, hr, mul_le_mul_iff_right₀ hb]
    constructor <;> intro h <;> linarith

private theorem chain_le (f : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b)
    (h : ∀ i, a ≤ i → i < b → f i ≤ f (i + 1)) : f a ≤ f b := by
  induction b, hab using Nat.le_induction with
  | base => rfl
  | succ j haj ih => exact (ih fun i hi hij => h i hi (by omega)).trans (h j haj (by omega))

/-- All global modes, including the two adjacent peaks in the integral case. -/
theorem binary_mode_iff (n k : ℕ) {p : ℝ} (hp : 0 < p) (hq : p < 1) :
    IsMode (binaryEnvelope n p) k ↔
      (k : ℝ) ≤ (n + 1 : ℝ) * p ∧ (n + 1 : ℝ) * p ≤ (k : ℝ) + 1 := by
  have htop : (n + 1 : ℝ) * p < n + 1 := by
    simpa using mul_lt_mul_of_pos_left hq (show 0 < (n : ℝ) + 1 by positivity)
  have hbot : 0 ≤ (n + 1 : ℝ) * p := by positivity
  have outside (j : ℕ) (hj : n < j) : (binaryEnvelope n p).coeff j = 0 := by
    simp [binary_peak_formula, Nat.choose_eq_zero_of_lt hj]
  constructor
  · intro h
    have hkn : k ≤ n := by
      by_contra! hk
      have := h 0
      rw [outside k hk] at this
      exact (peak_pos (Nat.zero_le n) hp hq).not_ge this
    constructor
    · cases k with
      | zero => simpa using hbot
      | succ j =>
        simpa using ((binary_adjacent_peaks (by omega : j < n) hp hq).1.mp (h j))
    · by_cases hk : k < n
      · exact (binary_adjacent_peaks hk hp hq).2.mp (h (k + 1))
      · have : k = n := by omega
        simpa [this] using htop.le
  · rintro ⟨hl, hu⟩ j
    have hkn : k ≤ n := by
      have : (k : ℝ) < n + 1 := hl.trans_lt htop
      have hk : k < n + 1 := by exact_mod_cast this
      omega
    by_cases hj : n < j
    · rw [outside j hj]
      exact (peak_pos hkn hp hq).le
    rcases le_total j k with hjk | hkj
    · apply chain_le _ hjk
      intro i _ hik
      apply (binary_adjacent_peaks (by omega : i < n) hp hq).1.mpr
      exact le_trans (by exact_mod_cast hik : (i : ℝ) + 1 ≤ k) hl
    · have hneg := chain_le (fun i => -(binaryEnvelope n p).coeff i) hkj (by
        intro i hki hij
        apply neg_le_neg
        apply (binary_adjacent_peaks (by omega : i < n) hp hq).2.mpr
        have : (k : ℝ) ≤ i := by exact_mod_cast hki
        linarith)
      exact neg_le_neg_iff.mp hneg

theorem monoisotopic_base_peak_iff (n : ℕ) {p : ℝ} (hp : 0 < p) (hq : p < 1) :
    IsMode (binaryEnvelope n p) 0 ↔ (n + 1 : ℝ) * p ≤ 1 := by
  rw [binary_mode_iff n 0 hp hq]
  have : 0 ≤ (n + 1 : ℝ) * p := by positivity
  simp [this]

private theorem half_geom_bound (n : ℕ) :
    ∑ k ∈ Finset.range n, (1 / 2 : ℝ) ^ k ≤ 2 := by
  have h : ∑ k ∈ Finset.range n, (1 / 2 : ℝ) ^ k = 2 - 2 * (1 / 2 : ℝ) ^ n := by
    induction n with
    | zero => norm_num
    | succ n ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
  rw [h]
  have : 0 ≤ (1 / 2 : ℝ) ^ n := by positivity
  linarith

/-- With a nonnegative background containing light isotopologues, the relative
all-light intensity is bounded exponentially in the binary atom count, uniformly in
the background. Evaluate the generating polynomial at 1/2 to bound its largest peak. -/
theorem relative_light_peak_exponential_bound {n m : ℕ} {p : ℝ} {B : ℝ[X]}
    (hp : 0 < p) (hq : p < 1) (hB : IsEnvelope B) (hB0 : 0 < B.coeff 0)
    (hm : IsMode (convolve (binaryEnvelope n p) B) m) :
    let P := convolve (binaryEnvelope n p) B
    let r := (1 - p) / (1 - p + p / 2)
    0 < r ∧ r < 1 ∧ P.coeff 0 / P.coeff m ≤ 2 * r ^ n := by
  dsimp only
  let P := convolve (binaryEnvelope n p) B
  have hqpos := sub_pos.mpr hq
  have hd : 0 < 1 - p + p / 2 := by linarith
  have hzero : P.coeff 0 = (1 - p) ^ n * B.coeff 0 := by
    simp only [P, convolve, mul_coeff_zero, light_peak]
  have hmp : 0 < P.coeff m := (hzero.symm ▸ mul_pos (pow_pos hqpos n) hB0).trans_le (hm 0)
  refine ⟨div_pos hqpos hd, (div_lt_one hd).mpr (by linarith), ?_⟩
  have he : P.eval (1 / 2) = (1 - p + p / 2) ^ n * B.eval (1 / 2) := by
    simp only [P, convolve, eval_mul, binaryEnvelope, eval_pow, eval_add, eval_C, eval_X]
    congr 2
    ring
  have hlight : B.coeff 0 ≤ B.eval (1 / 2) := by
    rw [eval_eq_sum_range]
    simpa using (Finset.single_le_sum
      (f := fun k => B.coeff k * (1 / 2 : ℝ) ^ k)
      (fun i _ => mul_nonneg (hB.1 i) (by positivity))
      (Finset.mem_range.mpr (Nat.zero_lt_succ B.natDegree)))
  have hs : P.eval (1 / 2) ≤ P.coeff m * 2 := by
    rw [eval_eq_sum_range]
    calc
      _ ≤ ∑ k ∈ Finset.range (P.natDegree + 1), P.coeff m * (1 / 2 : ℝ) ^ k :=
        Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (hm k) (by positivity)
      _ ≤ _ := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (half_geom_bound _) hmp.le
  rw [he] at hs
  have hbound := (mul_le_mul_of_nonneg_left hlight (pow_nonneg hd.le n)).trans hs
  change P.coeff 0 / P.coeff m ≤ _
  rw [hzero, div_pow, ← mul_div_assoc, div_le_div_iff₀ hmp (pow_pos hd n)]
  nlinarith [mul_le_mul_of_nonneg_left hbound (pow_nonneg hqpos.le n)]

/-- A strict-decrease or exact geometric-law reading of the catalog claim fails even
with both isotopes present. At n = 1,2 the light peak is maximal; at n = 4 it loses. -/
theorem relative_light_peak_plateau :
    IsMode (binaryEnvelope 1 (1/4)) 0 ∧ IsMode (binaryEnvelope 2 (1/4)) 0 ∧
    IsMode (binaryEnvelope 4 (1/4)) 1 ∧
    (binaryEnvelope 4 (1/4)).coeff 0 / (binaryEnvelope 4 (1/4)).coeff 1 = 3/4 := by
  norm_num [binary_mode_iff _ _ (by norm_num : 0 < (1/4 : ℝ)) (by norm_num),
    binary_peak_formula, Nat.choose]

/-- Independent unit-gap binary atoms plus a known background envelope on the same
mass-shift grid. Positive light background permits a measured first-to-light ratio. -/
structure ModelAssumptions where
  count : ℕ
  heavyFraction : ℝ
  heavy_pos : 0 < heavyFraction
  light_pos : heavyFraction < 1
  background : ℝ[X]
  background_valid : IsEnvelope background
  background_light : 0 < background.coeff 0

theorem modelAssumptions_satisfiable : Nonempty ModelAssumptions :=
  ⟨⟨4, 1/4, by norm_num, by norm_num, binaryEnvelope 1 (1/3),
    binary_valid _ (by norm_num) (by norm_num), by norm_num [light_peak]⟩⟩

/-- Subtract the known background first-satellite ratio to recover the binary atom count. -/
theorem modelAssumptions_bridge (a : ModelAssumptions) :
    let P := convolve (binaryEnvelope a.count a.heavyFraction) a.background
    IsEnvelope P ∧ (P.coeff 1 / P.coeff 0 - a.background.coeff 1 / a.background.coeff 0) *
      ((1 - a.heavyFraction) / a.heavyFraction) = a.count := by
  dsimp only
  refine ⟨convolution_closed (binary_valid _ a.heavy_pos.le a.light_pos.le) a.background_valid, ?_⟩
  let B := binaryEnvelope a.count a.heavyFraction
  have hz : 0 < B.coeff 0 := peak_pos (Nat.zero_le _) a.heavy_pos a.light_pos
  have hb := a.background_light
  have hr := (binary_peak_ratio a.count a.heavy_pos a.light_pos).2
  change ((B * a.background).coeff 1 / (B * a.background).coeff 0 - _) * _ = _
  rw [mul_coeff_one, mul_coeff_zero]
  have hratio : (B.coeff 0 * a.background.coeff 1 + B.coeff 1 * a.background.coeff 0) /
      (B.coeff 0 * a.background.coeff 0) - a.background.coeff 1 / a.background.coeff 0 =
      B.coeff 1 / B.coeff 0 := by field_simp; ring
  rw [hratio]
  exact hr

end
end ChemPaperLib.AnalyticalChemistry.IsotopePatternMassSpectrometry
