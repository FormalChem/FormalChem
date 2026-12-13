import Chemlib.PolymerAndSoftMatter.FreelyJointedChain
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Radius of gyration of an ideal chain

The finite-configuration pair identity applies in any real inner-product space.
The Gaussian contour model integrates its mean-square separation kernel. The
discrete model averages over the uniform path law of the freely jointed chain,
including both the initial bead and the endpoint among its beads.

Reference: M. Rubinstein and R. H. Colby, *Polymer Physics*, Oxford University
Press (2003), Chapter 2. Catalog entry CAT-POLY-002.
-/

namespace FormalChem.PolymerAndSoftMatter.RadiusOfGyration

open Finset Filter
open scoped BigOperators RealInnerProductSpace Topology

noncomputable section

section Configuration

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {N : ℕ}

/-- Center of mass of equally weighted beads. -/
def centerOfMass (r : Fin N → E) : E := (N : ℝ)⁻¹ • ∑ i, r i

/-- Mean squared distance of the beads from their center of mass. -/
def radiusSq (r : Fin N → E) : ℝ := (∑ i, ‖r i - centerOfMass r‖ ^ 2) / N

/-- With ordered pairs each squared separation occurs twice. -/
theorem radiusSq_eq_ordered_pairs (hN : 0 < N) (r : Fin N → E) :
    radiusSq r = (1 / (2 * (N : ℝ) ^ 2)) * ∑ i, ∑ j, ‖r i - r j‖ ^ 2 := by
  let y (i : Fin N) := r i - centerOfMass r
  have hn : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hy : ∑ i, y i = 0 := by
    simp [y, centerOfMass, sum_sub_distrib, ← Nat.cast_smul_eq_nsmul ℝ,
      smul_smul, hn]
  have hij (i j : Fin N) : r i - r j = y i - y j := by simp [y]
  have pairs : ∑ i, ∑ j, ‖r i - r j‖ ^ 2 = 2 * N * ∑ i, ‖y i‖ ^ 2 := by
    simp only [hij, norm_sub_sq_real, sum_add_distrib, sum_sub_distrib,
      ← mul_sum, ← inner_sum, hy, inner_zero_right, mul_zero, sum_const,
      card_univ, Fintype.card_fin, nsmul_eq_mul, sub_zero]
    ring
  rw [pairs]
  change (∑ i, ‖y i‖ ^ 2) / N = _
  field_simp

/-- Summing only pairs with i < j removes the factor of two. -/
theorem radiusSq_eq_unordered_pairs (hN : 0 < N) (r : Fin N → E) :
    radiusSq r = (1 / (N : ℝ) ^ 2) *
      ∑ j, ∑ i, (if i < j then ‖r i - r j‖ ^ 2 else 0) := by
  let upper (i j : Fin N) := if i < j then ‖r i - r j‖ ^ 2 else 0
  have split (i j : Fin N) : ‖r i - r j‖ ^ 2 = upper i j + upper j i := by
    rcases lt_trichotomy i j with h | rfl | h
    · simp [upper, h, not_lt.mpr h.le]
    · simp [upper]
    · simp [upper, h, not_lt.mpr h.le, norm_sub_rev (r i) (r j)]
  rw [radiusSq_eq_ordered_pairs hN, show (∑ i, ∑ j, ‖r i - r j‖ ^ 2) =
      2 * ∑ j, ∑ i, upper i j by
        simp only [split, sum_add_distrib]
        rw [sum_comm (f := upper), two_mul]]
  change _ = _ * ∑ j, ∑ i, upper i j
  ring

end Configuration

/-- Mean-square separation of contour positions in the Gaussian chain. -/
def gaussianSeparationSq (b s t : ℝ) : ℝ := |s - t| * b ^ 2

/-- Continuum pair average over the contour square [0,N] × [0,N]. -/
def gaussianRadiusSq (N b : ℝ) : ℝ :=
  (1 / (2 * N ^ 2)) * ∫ t in 0..N, ∫ s in 0..N, gaussianSeparationSq b s t

private lemma inner_contour_integral {N t : ℝ} (ht : t ∈ Set.Icc 0 N) :
    (∫ s in 0..N, |s - t|) = t ^ 2 - N * t + N ^ 2 / 2 := by
  have hc : Continuous (fun s : ℝ => |s - t|) := by fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable 0 t) (hc.intervalIntegrable t N)]
  have left : (∫ s in 0..t, |s - t|) = ∫ s in 0..t, (t - s) := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [Set.uIcc_of_le ht.1] at hs
    simpa using abs_of_nonpos (sub_nonpos.mpr hs.2)
  have right : (∫ s in t..N, |s - t|) = ∫ s in t..N, (s - t) := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [Set.uIcc_of_le ht.2] at hs
    exact abs_of_nonneg (sub_nonneg.mpr hs.1)
  have hid : Continuous (fun s : ℝ => s) := continuous_id
  rw [left, right, intervalIntegral.integral_sub
    (continuous_const.intervalIntegrable ..) (hid.intervalIntegrable ..),
    intervalIntegral.integral_sub (hid.intervalIntegrable ..)
      (continuous_const.intervalIntegrable ..)]
  simp [integral_id]
  ring

/-- Evaluation of the Gaussian mean-square radius by integration over both contours. -/
theorem gaussianRadiusSq_eq {N : ℝ} (hN : 0 < N) (b : ℝ) :
    gaussianRadiusSq N b = N * b ^ 2 / 6 := by
  have slice : (∫ t in 0..N, ∫ s in 0..N, gaussianSeparationSq b s t) =
      ∫ t in 0..N, (t ^ 2 - N * t + N ^ 2 / 2) * b ^ 2 := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le hN.le] at ht
    simp only [gaussianSeparationSq, intervalIntegral.integral_mul_const,
      inner_contour_integral ht]
  have hc : Continuous (fun t : ℝ => t ^ 2 - N * t) := by fun_prop
  have hsq : Continuous (fun t : ℝ => t ^ 2) := by fun_prop
  have hmul : Continuous (fun t : ℝ => N * t) := by fun_prop
  rw [gaussianRadiusSq, slice, intervalIntegral.integral_mul_const,
    intervalIntegral.integral_add (hc.intervalIntegrable ..) (continuous_const.intervalIntegrable ..),
    intervalIntegral.integral_sub (hsq.intervalIntegrable ..)
      (hmul.intervalIntegrable ..),
    intervalIntegral.integral_const_mul, integral_pow, integral_id, intervalIntegral.integral_const]
  simp only [sub_zero, smul_eq_mul]
  field_simp
  ring

/-- The Gaussian squared radius divided by the end-to-end second moment. -/
theorem gaussian_radius_endpoint_ratio {N b : ℝ} (hN : 0 < N) (hb : 0 < b) :
    gaussianRadiusSq N b / gaussianSeparationSq b N 0 = 1 / 6 := by
  rw [gaussianRadiusSq_eq hN, gaussianSeparationSq, sub_zero, abs_of_pos hN]
  field_simp

/-- Root-mean-square radius obtained from the Gaussian pair average. -/
def gaussianRadius (N b : ℝ) : ℝ := √(gaussianRadiusSq N b)

theorem gaussianRadius_eq {N : ℝ} (hN : 0 < N) (b : ℝ) :
    gaussianRadius N b = √(N * b ^ 2 / 6) := by
  rw [gaussianRadius, gaussianRadiusSq_eq hN]

theorem gaussianRadius_strictMonoOn {b : ℝ} (hb : 0 < b) :
    StrictMonoOn (fun N => gaussianRadius N b) (Set.Ioi 0) := by
  intro x hx y hy hxy
  change gaussianRadius x b < gaussianRadius y b
  change 0 < x at hx
  rw [gaussianRadius_eq hx, gaussianRadius_eq hy]
  exact Real.sqrt_lt_sqrt (by positivity) (by gcongr)

theorem gaussianRadius_scale {N c : ℝ} (hN : 0 < N) (hc : 0 ≤ c) (b : ℝ) :
    gaussianRadius (c * N) b = √c * gaussianRadius N b := by
  rcases hc.eq_or_lt with rfl | hc
  · simp [gaussianRadius, gaussianRadiusSq]
  rw [gaussianRadius_eq (mul_pos hc hN), gaussianRadius_eq hN, ← Real.sqrt_mul hc.le]
  congr 1
  ring

theorem gaussianRadius_div_sqrt {N b : ℝ} (hN : 0 < N) (hb : 0 ≤ b) :
    gaussianRadius N b / √N = b / √6 := by
  rw [gaussianRadius_eq hN, Real.sqrt_div (by positivity), Real.sqrt_mul hN.le, Real.sqrt_sq hb]
  field_simp

section Discrete

open Chemlib.PolymerAndSoftMatter.FreelyJointedChain

private def prefixWeight {N : ℕ} (j : Fin (N + 1)) (k : Fin N) : ℝ :=
  if k.val < j.val then 1 else 0

/-- Bead j is the vector sum of the bonds with indices strictly below j. -/
def bead {N : ℕ} (b : ℝ) (p : Path N) (j : Fin (N + 1)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun a => ∑ k, prefixWeight j k * bond b (p k) a

/-- The last bead is the endpoint in the freely jointed chain model. -/
theorem bead_last {N : ℕ} (b : ℝ) (p : Path N) (a : Fin 3) :
    bead b p (Fin.last N) a = endpoint b p a := by
  simp [bead, prefixWeight, endpoint]

private lemma path_mean_sum {ι : Type*} [Fintype ι] (N : ℕ) (f : Path N → ι → ℝ) :
    mean N (fun p => ∑ i, f p i) = ∑ i, mean N (fun p => f p i) := by
  simp only [mean, ← sum_div]
  rw [sum_comm]

private lemma path_mean_mul (N : ℕ) (c : ℝ) (f : Path N → ℝ) :
    mean N (fun p => c * f p) = c * mean N f := by
  simp only [mean, ← mul_sum, mul_div_assoc]

private lemma path_mean_const (N : ℕ) (c : ℝ) : mean N (fun _ => c) = c := by
  simp [mean, Chemlib.PolymerAndSoftMatter.FreelyJointedChain.Path, Chemlib.PolymerAndSoftMatter.FreelyJointedChain.Direction, Fintype.card_prod]

private lemma bond_pair {N : ℕ} (b : ℝ) (i j : Fin N) :
    (∑ a, mean N (fun p => bond b (p i) a * bond b (p j) a)) =
      if j = i then b ^ 2 else 0 := by
  split_ifs with h
  · subst j
    rw [← path_mean_sum]
    simp only [← sq]
    change mean N (fun p => squaredLength (bond b (p i))) = b ^ 2
    simp only [bond_squaredLength, path_mean_const]
  · simp [cross_moment_zero b i j (Ne.symm h)]

/-- Orthogonality of distinct random bonds gives the second moment of a weighted sum. -/
private lemma weighted_bond_moment {N : ℕ} (b : ℝ) (w : Fin N → ℝ) :
    mean N (fun p => ∑ a, (∑ k, w k * bond b (p k) a) ^ 2) =
      (∑ k, (w k) ^ 2) * b ^ 2 := by
  have expand (p : Path N) (a : Fin 3) (i j : Fin N) :
      w i * bond b (p i) a * (w j * bond b (p j) a) =
        (w i * w j) * (bond b (p i) a * bond b (p j) a) := by ring
  simp only [sq, sum_mul, mul_sum, expand, path_mean_sum, path_mean_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  simp only [← mul_sum, bond_pair, mul_ite, mul_zero, Fintype.sum_ite_eq, sq]

private lemma sum_prefixWeight {N : ℕ} (j : Fin (N + 1)) :
    ∑ k, prefixWeight j k = (j.val : ℝ) := by
  have hj : j.val ≤ N := Nat.le_of_lt_succ j.isLt
  simp [prefixWeight, sum_boole, Fin.card_filter_val_lt, min_eq_right hj]

/-- A bead pair counts precisely the intervening bonds in its second moment. -/
theorem bead_pair_mean_square {N : ℕ} (b : ℝ) (i j : Fin (N + 1)) (hij : i ≤ j) :
    mean N (fun p => ‖bead b p i - bead b p j‖ ^ 2) =
      ((j.val : ℝ) - i.val) * b ^ 2 := by
  let w (k : Fin N) := prefixWeight i k - prefixWeight j k
  have coord (p : Path N) (a : Fin 3) :
      (bead b p i - bead b p j) a = ∑ k, w k * bond b (p k) a := by
    change (∑ k, prefixWeight i k * bond b (p k) a) -
      (∑ k, prefixWeight j k * bond b (p k) a) = _
    simp only [w, sub_mul, sum_sub_distrib]
  have hw (k : Fin N) : w k ^ 2 = prefixWeight j k - prefixWeight i k := by
    have hle : i.val ≤ j.val := hij
    by_cases hi : k.val < i.val
    · simp [w, prefixWeight, hi, hi.trans_le hle]
    · by_cases hj : k.val < j.val <;> norm_num [w, prefixWeight, hi, hj]
  simp only [EuclideanSpace.real_norm_sq_eq, coord, weighted_bond_moment, hw,
    sum_sub_distrib, sum_prefixWeight]

private lemma pair_separation_sum (N : ℕ) :
    (∑ j : Fin (N + 1), ∑ i : Fin (N + 1),
      (if i < j then (j.val : ℝ) - i.val else 0)) =
        N * ((N : ℝ) + 1) * (N + 2) / 6 := by
  have arithSum (n : ℕ) : (∑ i ∈ range n, (i : ℝ)) = n * ((n : ℝ) - 1) / 2 := by
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ, ih, Nat.cast_succ]; ring
  have row (j : Fin (N + 1)) : (∑ i : Fin (N + 1),
      (if i < j then (j.val : ℝ) - i.val else 0)) = j.val * ((j.val : ℝ) + 1) / 2 := by
    change (∑ i : Fin (N + 1), if i.val < j.val then (j.val : ℝ) - i.val else 0) = _
    rw [Fin.sum_univ_eq_sum_range (fun i => if i < j.val then (j.val : ℝ) - i else 0)]
    rw [← sum_filter]
    have hfilter : (range (N + 1)).filter (· < j.val) = range j.val := by
      ext k
      simp only [mem_filter, mem_range, and_iff_right_iff_imp]
      exact fun hk => hk.trans j.isLt
    rw [hfilter, sum_sub_distrib, arithSum]
    simp
    ring
  simp only [row]
  rw [Fin.sum_univ_eq_sum_range (fun j => (j : ℝ) * (j + 1) / 2)]
  clear row
  induction N with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, Nat.cast_succ]
    ring

/-- Exact path expectation for N bonds and N+1 beads, including the empty chain. -/
theorem discrete_radiusSq_mean (N : ℕ) (b : ℝ) :
    mean N (fun p => radiusSq (bead b p)) =
      N * ((N : ℝ) + 2) * b ^ 2 / (6 * (N + 1)) := by
  have entry (i j : Fin (N + 1)) :
      mean N (fun p => if i < j then ‖bead b p i - bead b p j‖ ^ 2 else 0) =
        (if i < j then (j.val : ℝ) - i.val else 0) * b ^ 2 := by
    by_cases h : i < j
    · simp [h, bead_pair_mean_square b i j h.le]
    · simp [h, path_mean_const]
  simp only [radiusSq_eq_unordered_pairs (Nat.zero_lt_succ N), path_mean_mul, path_mean_sum,
    entry, ← sum_mul, pair_separation_sum, Nat.cast_succ]
  field_simp

/-- The ratio of the two path expectations converges to the Gaussian value. -/
theorem discrete_radius_endpoint_ratio_tendsto {b : ℝ} (hb : 0 < b) :
    Tendsto (fun N : ℕ => mean N (fun p => radiusSq (bead b p)) /
      mean N (fun p => squaredLength (endpoint b p))) atTop (𝓝 (1 / 6)) := by
  have h : Tendsto (fun N : ℕ => (1 + 1 / ((N : ℝ) + 1)) / 6) atTop (𝓝 (1 / 6)) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add tendsto_one_div_add_atTop_nhds_zero_nat
      |>.div_const 6)
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with N hN
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  rw [discrete_radiusSq_mean, endpoint_mean_square]
  field_simp
  ring

end Discrete

end
end FormalChem.PolymerAndSoftMatter.RadiusOfGyration
