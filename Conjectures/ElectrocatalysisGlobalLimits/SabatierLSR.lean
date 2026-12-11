import Conjectures.ElectrocatalysisGlobalLimits.Core
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.FinCases

namespace Conjectures.ElectrocatalysisGlobalLimits

open scoped BigOperators Fin.NatCast

noncomputable section

namespace UnicyclicECatParams

variable {m : ℕ} [NeZero m] (p : UnicyclicECatParams m)

def meanEa : ℝ := (∑ i : Fin m, p.Ea i) / (m : ℝ)

def geomMeanNu : ℝ := Real.exp ((∑ i : Fin m, Real.log (p.ν i)) / (m : ℝ))

private theorem cycleLength_pos : 0 < (m : ℝ) :=
  Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne m))

theorem geomMeanNu_pow : p.geomMeanNu ^ m = ∏ i, p.ν i := by
  rw [geomMeanNu, ← Real.exp_nat_mul]
  have h : (m : ℝ) * ((∑ i, Real.log (p.ν i)) / (m : ℝ)) = ∑ i, Real.log (p.ν i) := by
    field_simp [(cycleLength_pos (m := m)).ne']
  rw [h, Real.exp_sum]
  exact Finset.prod_congr rfl fun i _ => Real.exp_log (p.ν_pos i)

def sabatierCeiling (α η : ℝ) : ℝ :=
  (p.geomMeanNu / (m : ℝ)) * Real.exp (-p.β * p.meanEa) *
    Real.exp (α * p.f * η) * (1 - Real.exp (-p.f * η))

private theorem nTotal_eq_length (hn : ∀ i, p.n i = 1) :
    p.nTotal = (m : ℝ) := by simp [nTotal, hn]

private theorem cumElec_eq_dist (hn : ∀ i, p.n i = 1) (i j : Fin m) :
    p.cumElec j i = (cyclicDist j i : ℝ) := by simp [cumElec, hn]

private def diagonalExponent (α η : ℝ) (d i : Fin m) : ℝ :=
  -Real.log (p.ν i) + p.β *
    (p.Ea i + p.G0 i - p.G0 (i - d) + α * p.dG0 i) - α * p.f * η

private def meanExponent (α η : ℝ) : ℝ :=
  -(∑ i, Real.log (p.ν i)) / (m : ℝ) + p.β * p.meanEa - α * p.f * η

private theorem diagonalExponent_mean (α η : ℝ) (d : Fin m) :
    (∑ i, p.diagonalExponent α η d i) / (m : ℝ) = p.meanExponent α η := by
  have hshift : (∑ i : Fin m, p.G0 (i - d)) = ∑ i, p.G0 i :=
    (Equiv.sum_comp (Equiv.subRight d) p.G0)
  simp only [diagonalExponent, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, Finset.sum_neg_distrib, hshift, p.sum_dG0_eq_zero, mul_zero, add_zero,
    add_sub_cancel_right, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  unfold meanExponent meanEa
  field_simp [(cycleLength_pos (m := m)).ne']

private theorem denom_eq_diagonals {α η : ℝ} (hn : ∀ i, p.n i = 1)
    (hα : ∀ i, p.α i = α) :
    p.denom η = ∑ d : Fin m, Real.exp (-p.f * η) ^ d.val *
      ∑ i, Real.exp (p.diagonalExponent α η d i) := by
  rw [p.denom_eq_sum_exp, sum_diagonal]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Real.exp_nat_mul, ← Real.exp_add]
  simp only [slopeX, p.cumElec_eq_dist hn, cyclicDist_sub, logTerm0, hn, hα, mul_one,
    diagonalExponent, dG0]
  congr 1
  ring

private theorem geom_sum_drive {η : ℝ} (hη : 0 < η) :
    (∑ d : Fin m, Real.exp (-p.f * η) ^ d.val) =
      (1 - Real.exp (-(m : ℝ) * p.f * η)) / (1 - Real.exp (-p.f * η)) := by
  have hq : 0 < 1 - Real.exp (-p.f * η) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos p.f_pos) hη))
  rw [← Finset.sum_range, eq_div_iff hq.ne', geom_sum_mul_neg, ← Real.exp_nat_mul]
  congr 2
  ring

private def sabatierDenom (α η : ℝ) : ℝ :=
  (∑ d : Fin m, Real.exp (-p.f * η) ^ d.val) * ((m : ℝ) * Real.exp (p.meanExponent α η))

private theorem sabatierDenom_pos (α η : ℝ) : 0 < p.sabatierDenom α η :=
  mul_pos (Finset.sum_pos (fun _ _ => pow_pos (Real.exp_pos _) _) Finset.univ_nonempty)
    (mul_pos (cycleLength_pos (m := m)) (Real.exp_pos _))

private theorem drive_pos {η : ℝ} (hη : 0 < η) :
    0 < 1 - Real.exp (-(m : ℝ) * p.f * η) := by
  apply sub_pos.mpr (Real.exp_lt_one_iff.mpr _)
  exact mul_neg_of_neg_of_pos
    (mul_neg_of_neg_of_pos (neg_neg_of_pos (cycleLength_pos (m := m))) p.f_pos) hη

private theorem sabatierCeiling_eq_ratio {α η : ℝ} (hη : 0 < η) :
    p.sabatierCeiling α η =
      (1 - Real.exp (-(m : ℝ) * p.f * η)) / p.sabatierDenom α η := by
  have he : Real.exp (p.meanExponent α η) =
      p.geomMeanNu⁻¹ * (Real.exp (-p.β * p.meanEa))⁻¹ * (Real.exp (α * p.f * η))⁻¹ := by
    rw [← Real.exp_neg, ← Real.exp_neg, geomMeanNu, ← Real.exp_neg, ← Real.exp_add,
      ← Real.exp_add, meanExponent]
    congr 1
    ring
  have hdrive : 1 - Real.exp (-p.f * η) ≠ 0 :=
    (sub_pos.mpr (Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos p.f_pos) hη))).ne'
  have hnu : 0 < p.geomMeanNu := Real.exp_pos _
  rw [sabatierCeiling, sabatierDenom, p.geom_sum_drive hη, he]
  have hnum := (p.drive_pos hη).ne'
  have hEa := (Real.exp_pos (-p.β * p.meanEa)).ne'
  simp only [neg_mul] at hnum hdrive hEa ⊢
  field_simp [(cycleLength_pos (m := m)).ne', hnum, hdrive, hnu.ne', hEa,
    (Real.exp_pos (α * p.f * η)).ne']

private theorem sabatierDenom_le {α η : ℝ} (hn : ∀ i, p.n i = 1)
    (hα : ∀ i, p.α i = α) : p.sabatierDenom α η ≤ p.denom η := by
  rw [sabatierDenom, p.denom_eq_diagonals hn hα, Finset.sum_mul]
  refine Finset.sum_le_sum fun d _ => mul_le_mul_of_nonneg_left ?_ (pow_nonneg (Real.exp_pos _).le _)
  simpa only [p.diagonalExponent_mean α η d] using
    exp_equal_weight_jensen (p.diagonalExponent α η d)

theorem sabatier_global_ceiling {α η : ℝ} (hn : ∀ i, p.n i = 1)
    (hα : ∀ i, p.α i = α) (hη : 0 < η) :
    p.flux η ≤ p.sabatierCeiling α η := by
  rw [p.flux_eq_exp_ratio, p.nTotal_eq_length hn, p.sabatierCeiling_eq_ratio hη]
  exact div_le_div_of_nonneg_left (p.drive_pos hη).le (p.sabatierDenom_pos α η)
    (p.sabatierDenom_le hn hα)

private theorem sabatier_eq_iff_exponents {α η : ℝ} (hn : ∀ i, p.n i = 1)
    (hα : ∀ i, p.α i = α) (hη : 0 < η) :
    p.flux η = p.sabatierCeiling α η ↔
      ∀ d i, p.diagonalExponent α η d i = p.meanExponent α η := by
  have hj (d : Fin m) :
      (m : ℝ) * Real.exp (p.meanExponent α η) ≤ ∑ i, Real.exp (p.diagonalExponent α η d i) := by
    simpa only [p.diagonalExponent_mean] using exp_equal_weight_jensen (p.diagonalExponent α η d)
  rw [p.flux_eq_exp_ratio, p.nTotal_eq_length hn, p.sabatierCeiling_eq_ratio hη,
    div_eq_div_iff (p.denom_pos η).ne' (p.sabatierDenom_pos α η).ne',
    mul_right_inj' (p.drive_pos hη).ne', eq_comm (a := p.sabatierDenom α η),
    p.denom_eq_diagonals hn hα,
    sabatierDenom, Finset.sum_mul, ← sub_eq_zero, ← Finset.sum_sub_distrib]
  simp_rw [← mul_sub]
  rw [Finset.sum_eq_zero_iff_of_nonneg
    (fun d _ => mul_nonneg (pow_nonneg (Real.exp_pos _).le _) (sub_nonneg.mpr (hj d)))]
  simp only [Finset.mem_univ, true_implies, mul_eq_zero, pow_ne_zero _ (Real.exp_pos _).ne',
    false_or, sub_eq_zero]
  constructor
  · intro h d i
    have hc := (exp_equal_weight_jensen_eq_iff (p.diagonalExponent α η d)).mp
      (by simpa only [p.diagonalExponent_mean] using (h d).symm)
    rw [← p.diagonalExponent_mean α η d]
    simp_rw [hc _ i]
    simp [(cycleLength_pos (m := m)).ne']
  · intro h d
    simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

private theorem activation_eq_iff (i j : Fin m) :
    -Real.log (p.ν i) + p.β * p.Ea i = -Real.log (p.ν j) + p.β * p.Ea j ↔
     p.ν i * Real.exp (-p.β * p.Ea i) = p.ν j * Real.exp (-p.β * p.Ea j) := by
  rw [← neg_inj, ← Real.exp_injective.eq_iff]
  simp only [neg_add, neg_neg, Real.exp_add, Real.exp_log (p.ν_pos _), neg_mul]

private theorem optimal_exponents {α η : ℝ}
    (hG : ∀ i j : Fin m, p.G0 i = p.G0 j)
    (hk : ∀ i j : Fin m, p.ν i * Real.exp (-p.β * p.Ea i) = p.ν j * Real.exp (-p.β * p.Ea j))
    (d i : Fin m) : p.diagonalExponent α η d i = p.meanExponent α η := by
  rw [← p.diagonalExponent_mean α η d]
  have h (j : Fin m) : p.diagonalExponent α η d j = p.diagonalExponent α η d i := by
    simp only [diagonalExponent, dG0, hG (j + 1) j, hG (i + 1) i, hG (j - d) j, hG (i - d) i,
      sub_self, mul_zero, add_zero, add_sub_cancel_right]
    linarith only [(p.activation_eq_iff j i).mpr (hk j i)]
  simp_rw [h]
  simp [(cycleLength_pos (m := m)).ne']

theorem sabatier_global_ceiling_eq_iff_m1 [Subsingleton (Fin m)] {α η : ℝ}
    (hn : ∀ i, p.n i = 1) (hα : ∀ i, p.α i = α) (hη : 0 < η) :
    p.flux η = p.sabatierCeiling α η :=
  (p.sabatier_eq_iff_exponents hn hα hη).mpr
    (p.optimal_exponents (fun i j => congrArg p.G0 (Subsingleton.elim i j))
      (fun i j => congrArg (fun k => p.ν k * Real.exp (-p.β * p.Ea k)) (Subsingleton.elim i j)))

theorem sabatier_global_ceiling_eq_iff {α η : ℝ} (_hm : 2 ≤ m) (hn : ∀ i, p.n i = 1)
    (hα : ∀ i, p.α i = α) (hη : 0 < η) :
    p.flux η = p.sabatierCeiling α η ↔
      (∀ i j : Fin m, p.G0 i = p.G0 j) ∧
      (∀ i j : Fin m, p.ν i * Real.exp (-p.β * p.Ea i) = p.ν j * Real.exp (-p.β * p.Ea j)) := by
  rw [p.sabatier_eq_iff_exponents hn hα hη]
  refine ⟨fun h => ?_, fun h => p.optimal_exponents h.1 h.2⟩
  have hprev (i : Fin m) : p.G0 i = p.G0 (i - 1) := by
    have he : p.diagonalExponent α η 0 i = p.diagonalExponent α η 1 i := (h 0 i).trans (h 1 i).symm
    simp only [diagonalExponent, sub_zero, add_sub_cancel_right] at he
    have hz : p.β * (p.G0 i - p.G0 (i - 1)) = 0 := by linear_combination -he
    exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left p.β_pos.ne')
  have hsucc (i : Fin m) : p.G0 (i + 1) = p.G0 i := by simpa using hprev (i + 1)
  have hG (i j : Fin m) : p.G0 i = p.G0 j := by
    have hstep (d : ℕ) : p.G0 (j + (d : Fin m)) = p.G0 j := by
      induction d with
      | zero => simp
      | succ d ih => rw [Nat.cast_succ, ← add_assoc, hsucc, ih]
    simpa using hstep (i - j).val
  refine ⟨hG, fun i j => (p.activation_eq_iff i j).mp ?_⟩
  have he := (h 0 i).trans (h 0 j).symm
  simp only [diagonalExponent, sub_zero, add_sub_cancel_right, dG0, hsucc, sub_self,
    mul_zero, add_zero] at he
  linarith only [he]

def maxChristiansenTerm (η : ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun ij : Fin m × Fin m =>
    christiansenTerm (p.kFwd η) (p.kRev η) ij.1 ij.2)

def singleTermFlux (η : ℝ) : ℝ :=
  (1 - Real.exp (-p.nTotal * p.f * η)) / p.maxChristiansenTerm η

private theorem term_le_maxChristiansenTerm (η : ℝ) (i j : Fin m) :
    christiansenTerm (p.kFwd η) (p.kRev η) i j ≤ p.maxChristiansenTerm η :=
  Finset.le_sup' (fun ij : Fin m × Fin m =>
    christiansenTerm (p.kFwd η) (p.kRev η) ij.1 ij.2) (Finset.mem_univ (i, j))

private theorem maxChristiansenTerm_pos (η : ℝ) : 0 < p.maxChristiansenTerm η :=
  (christiansenTerm_pos (p.kFwd_pos η) (p.kRev_pos η) 0 0).trans_le
    (p.term_le_maxChristiansenTerm η 0 0)

theorem singleTermFlux_div_flux {η : ℝ} (hη : 0 < η) :
    p.singleTermFlux η / p.flux η = p.denom η / p.maxChristiansenTerm η := by
  have h : 1 - Real.exp (-p.nTotal * p.f * η) ≠ 0 := by
    apply (ne_of_gt (a := 1 - Real.exp (-p.nTotal * p.f * η)))
    apply sub_pos.mpr (Real.exp_lt_one_iff.mpr _)
    exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos
      (neg_neg_of_pos p.n_total_pos) p.f_pos) hη
  rw [singleTermFlux, p.flux_eq_exp_ratio]
  simp only [neg_mul] at h ⊢
  field_simp [h, (p.denom_pos η).ne', (p.maxChristiansenTerm_pos η).ne']

theorem sabatier_single_term_ratio {α η : ℝ}
    (hG : ∀ i j : Fin m, p.G0 i = p.G0 j)
    (hk : ∀ i j : Fin m, p.ν i * Real.exp (-p.β * p.Ea i) = p.ν j * Real.exp (-p.β * p.Ea j))
    (hn : ∀ i, p.n i = 1) (hα : ∀ i, p.α i = α) (hη : 0 < η) :
    p.singleTermFlux η / p.flux η =
      (m : ℝ) * (1 - Real.exp (-(m : ℝ) * p.f * η)) / (1 - Real.exp (-p.f * η)) := by
  have hexp (i j : Fin m) :
      christiansenTerm (p.kFwd η) (p.kRev η) i j =
        Real.exp (-p.f * η) ^ cyclicDist j i * Real.exp (p.meanExponent α η) := by
    rw [← p.optimal_exponents hG hk (i - j) i, ← Real.exp_nat_mul, ← Real.exp_add,
      p.christiansenTerm_eq_exp]
    simp only [slopeX, p.cumElec_eq_dist hn, hα, hn, mul_one, logTerm0,
      diagonalExponent, dG0, sub_sub_cancel]
    congr 1
    ring
  have hmax : p.maxChristiansenTerm η = Real.exp (p.meanExponent α η) := by
    apply le_antisymm
    · refine Finset.sup'_le _ _ fun ij _ => ?_
      rw [hexp]
      apply mul_le_of_le_one_left (Real.exp_pos _).le
      exact pow_le_one₀ (Real.exp_pos _).le
        (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
          (neg_nonpos.mpr p.f_pos.le) hη.le))
    · simpa only [hexp, cyclicDist_self, pow_zero, one_mul] using
        p.term_le_maxChristiansenTerm η 0 0
  have hd := (p.sabatier_eq_iff_exponents hn hα hη).mpr (p.optimal_exponents hG hk)
  rw [p.flux_eq_exp_ratio, p.nTotal_eq_length hn, p.sabatierCeiling_eq_ratio hη,
    div_eq_div_iff (p.denom_pos η).ne' (p.sabatierDenom_pos α η).ne',
    mul_right_inj' (p.drive_pos hη).ne'] at hd
  rw [p.singleTermFlux_div_flux hη, hmax, ← hd, sabatierDenom, p.geom_sum_drive hη]
  field_simp [(Real.exp_pos (p.meanExponent α η)).ne']

theorem sabatier_single_term_ratio_bounds {α η : ℝ} (hm : 2 ≤ m)
    (hG : ∀ i j : Fin m, p.G0 i = p.G0 j)
    (hk : ∀ i j : Fin m, p.ν i * Real.exp (-p.β * p.Ea i) = p.ν j * Real.exp (-p.β * p.Ea j))
    (hn : ∀ i, p.n i = 1) (hα : ∀ i, p.α i = α) (hη : 0 < η) :
    (m : ℝ) < p.singleTermFlux η / p.flux η ∧
      p.singleTermFlux η / p.flux η < (m : ℝ) ^ 2 := by
  rw [p.sabatier_single_term_ratio hG hk hn hα hη, mul_div_assoc, ← p.geom_sum_drive hη,
    pow_two]
  have hq : Real.exp (-p.f * η) < 1 :=
    Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos p.f_pos) hη)
  let one : Fin m := ⟨1, hm⟩
  constructor
  · conv_lhs => rw [← mul_one (m : ℝ)]
    apply mul_lt_mul_of_pos_left _ (cycleLength_pos (m := m))
    classical
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : Fin m))]
    have hp : 0 < ∑ d ∈ Finset.univ.erase (0 : Fin m), Real.exp (-p.f * η) ^ d.val := by
      apply Finset.sum_pos (fun _ _ => pow_pos (Real.exp_pos _) _)
      exact ⟨one, Finset.mem_erase.mpr ⟨fun h => by simpa [one] using congrArg Fin.val h,
        Finset.mem_univ _⟩⟩
    simpa using add_lt_add_right hp 1
  · apply mul_lt_mul_of_pos_left _ (cycleLength_pos (m := m))
    have hsum : (∑ d : Fin m, Real.exp (-p.f * η) ^ d.val) < ∑ _ : Fin m, (1 : ℝ) := by
      apply Finset.sum_lt_sum (fun i _ => pow_le_one₀ (Real.exp_pos _).le hq.le)
      exact ⟨one, Finset.mem_univ _, by simpa [one] using hq⟩
    simpa using hsum

private def harmonicMean (a : Fin m → ℝ) : ℝ :=
  ((∑ i, (a i)⁻¹) / (m : ℝ))⁻¹

private def harmonicWeight (a : Fin m → ℝ) (i : Fin m) : ℝ :=
  harmonicMean a / ((m : ℝ) * a i)

def harmonicAlpha : ℝ := harmonicMean p.α

def harmonicWeightFwd (i : Fin m) : ℝ := harmonicWeight p.α i

def harmonicCompAlpha : ℝ := harmonicMean (fun i => 1 - p.α i)

def harmonicWeightRev (i : Fin m) : ℝ := harmonicWeight (fun i => 1 - p.α i) i

private def hetPrefactor (w : Fin m → ℝ) : ℝ :=
  Real.exp (∑ i, w i * (-Real.log (w i * p.ν i) + p.β * p.Ea i))

def hetPrefactorFwd : ℝ := p.hetPrefactor p.harmonicWeightFwd

def hetPrefactorRev : ℝ := p.hetPrefactor p.harmonicWeightRev

omit [NeZero m] in
private theorem harmonicWeight_mul (a : Fin m → ℝ) (ha : ∀ i, 0 < a i) (i : Fin m) :
    harmonicWeight a i * a i = harmonicMean a / (m : ℝ) := by
  rw [harmonicWeight, ← div_div, div_mul_cancel₀ _ (ha i).ne']

private theorem harmonic_diagonal_le (a b : Fin m → ℝ) (ha : ∀ i, 0 < a i)
    (hb : ∑ i, b i = 0) (s k η : ℝ) :
    p.hetPrefactor (harmonicWeight a) * Real.exp (-(s + k * harmonicMean a) * p.f * η) ≤
      ∑ i, Real.exp (-Real.log (p.ν i) + p.β * p.Ea i + a i * b i -
        (s + k * a i) * p.f * η) := by
  let w := harmonicWeight a
  have hm : 0 < (m : ℝ) := cycleLength_pos
  have hinv : 0 < ∑ i, (a i)⁻¹ :=
    Finset.sum_pos (fun i _ => inv_pos.mpr (ha i)) Finset.univ_nonempty
  have hw (i : Fin m) : 0 < w i :=
    div_pos (inv_pos.mpr (div_pos hinv hm)) (mul_pos hm (ha i))
  have hmul (i : Fin m) : w i * a i = harmonicMean a / (m : ℝ) :=
    harmonicWeight_mul a ha i
  have hsum : ∑ i, w i = 1 := by
    have hd (i : Fin m) : w i = (∑ j, (a j)⁻¹)⁻¹ * (a i)⁻¹ := by
      dsimp [w, harmonicWeight, harmonicMean]
      field_simp [hm.ne', (ha i).ne', hinv.ne']
    simp_rw [hd]
    rw [← Finset.mul_sum, inv_mul_cancel₀ hinv.ne']
  have henergy : ∑ i, w i * (a i * b i) = 0 := by
    simp_rw [← mul_assoc, hmul, ← Finset.mul_sum, hb, mul_zero]
  have hslope : (∑ i, w i * (s + k * a i)) = s + k * harmonicMean a := by
    have h (i : Fin m) : w i * (s + k * a i) = w i * s + k * (harmonicMean a / (m : ℝ)) := by
      rw [mul_add, mul_left_comm, hmul]
    simp_rw [h]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, hsum, one_mul,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hm.ne']
  let exponent (i : Fin m) := -Real.log (w i * p.ν i) + p.β * p.Ea i + a i * b i -
    (s + k * a i) * p.f * η
  have hj := exp_weighted_jensen w exponent hw hsum
  have hleft : (∑ i, w i * exponent i) =
      (∑ i, w i * (-Real.log (w i * p.ν i) + p.β * p.Ea i)) -
        (s + k * harmonicMean a) * p.f * η := by
    calc
      (∑ i, w i * exponent i) = ∑ i,
          (w i * (-Real.log (w i * p.ν i) + p.β * p.Ea i) + w i * (a i * b i) -
            (w i * (s + k * a i)) * p.f * η) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        dsimp [exponent]
        ring
      _ = _ := by
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, henergy, add_zero,
          ← Finset.sum_mul, ← Finset.sum_mul, hslope]
  rw [hleft, Real.exp_sub, div_eq_mul_inv, ← Real.exp_neg, ← neg_mul, ← neg_mul] at hj
  refine hj.trans_eq ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show exponent i = (-Real.log (p.ν i) + p.β * p.Ea i + a i * b i -
      (s + k * a i) * p.f * η) - Real.log (w i) by
        dsimp [exponent]
        rw [Real.log_mul (hw i).ne' (p.ν_pos i).ne']
        ring,
    Real.exp_sub, Real.exp_log (hw i), mul_div_cancel₀ _ (hw i).ne']

private theorem het_fwd_le_diagonal (η : ℝ) (hn : ∀ i, p.n i = 1) (hα : ∀ i, 0 < p.α i) :
    p.hetPrefactorFwd * Real.exp (-p.harmonicAlpha * p.f * η) ≤
      ∑ i, Real.exp (p.logTerm0 i i - p.slopeX i i * p.f * η) := by
  have hb : ∑ i, p.β * p.dG0 i = 0 := by rw [← Finset.mul_sum, p.sum_dG0_eq_zero, mul_zero]
  have h := p.harmonic_diagonal_le p.α (fun i => p.β * p.dG0 i) hα hb 0 1 η
  change p.hetPrefactor (harmonicWeight p.α) * Real.exp (-harmonicMean p.α * p.f * η) ≤ _
  simp only [zero_add, one_mul] at h
  refine h.trans_eq (Finset.sum_congr rfl fun i _ => ?_)
  simp only [slopeX, cumElec_self, hn, mul_one, zero_add, logTerm0, dG0]
  congr 1
  ring

private theorem het_rev_le_diagonal (η : ℝ) (hn : ∀ i, p.n i = 1)
    (hα : ∀ i, p.α i < 1) :
    p.hetPrefactorRev * Real.exp (-((m : ℝ) - p.harmonicCompAlpha) * p.f * η) ≤
      ∑ i, Real.exp (p.logTerm0 i (i + 1) - p.slopeX i (i + 1) * p.f * η) := by
  have hb : ∑ i, -p.β * p.dG0 i = 0 := by rw [← Finset.mul_sum, p.sum_dG0_eq_zero, mul_zero]
  have h := p.harmonic_diagonal_le (fun i => 1 - p.α i) (fun i => -p.β * p.dG0 i)
    (fun i => sub_pos.mpr (hα i)) hb (m : ℝ) (-1) η
  have hdist (i : Fin m) : cyclicDist (i + 1) i = m - 1 := by
    rw [cyclicDist, sub_add_eq_sub_sub, sub_self, zero_sub]
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne m)
    simp
  change p.hetPrefactor (harmonicWeight (fun i => 1 - p.α i)) *
    Real.exp (-((m : ℝ) - harmonicMean (fun i => 1 - p.α i)) * p.f * η) ≤ _
  simp only [neg_one_mul, ← sub_eq_add_neg] at h
  refine h.trans_eq (Finset.sum_congr rfl fun i _ => ?_)
  simp only [slopeX, p.cumElec_eq_dist hn, hdist,
    Nat.cast_sub (Nat.pos_of_ne_zero (NeZero.ne m)), Nat.cast_one, hn, mul_one, logTerm0, dG0]
  congr 1
  ring

theorem sabatier_het_denom_lower {η : ℝ} (hm : 2 ≤ m) (hn : ∀ i, p.n i = 1)
    (hα : ∀ i, 0 < p.α i ∧ p.α i < 1) :
    p.hetPrefactorFwd * Real.exp (-p.harmonicAlpha * p.f * η) +
      p.hetPrefactorRev * Real.exp (-((m : ℝ) - p.harmonicCompAlpha) * p.f * η) ≤ p.denom η := by
  classical
  have hne : (0 : Fin m) ≠ -1 := by
    intro h
    have h' := congrArg Neg.neg h
    have hv := congrArg Fin.val (by simpa using h' : (0 : Fin m) = 1)
    rw [Fin.val_zero, Fin.val_one', Nat.mod_eq_of_lt (show 1 < m by omega)] at hv
    omega
  let diagonal (d : Fin m) := ∑ i, Real.exp (p.logTerm0 i (i - d) - p.slopeX i (i - d) * p.f * η)
  have hsum : diagonal 0 + diagonal (-1) ≤ ∑ d, diagonal d := by
    have h := Finset.sum_le_sum_of_subset_of_nonneg (f := diagonal)
      (Finset.subset_univ ({0, -1} : Finset (Fin m)))
      (fun d _ _ => Finset.sum_nonneg fun i _ => (Real.exp_pos _).le)
    simpa [Finset.sum_insert, hne] using h
  rw [p.denom_eq_sum_exp, sum_diagonal]
  refine (add_le_add (p.het_fwd_le_diagonal η hn (fun i => (hα i).1))
    (p.het_rev_le_diagonal η hn (fun i => (hα i).2))).trans ?_
  simpa only [diagonal, sub_zero, sub_neg_eq_add] using hsum

theorem sabatier_het_global_ceiling {η : ℝ} (hm : 2 ≤ m) (hn : ∀ i, p.n i = 1)
    (hα : ∀ i, 0 < p.α i ∧ p.α i < 1) (hη : 0 < η) :
    p.flux η ≤ (1 - Real.exp (-(m : ℝ) * p.f * η)) /
      (p.hetPrefactorFwd * Real.exp (-p.harmonicAlpha * p.f * η) +
        p.hetPrefactorRev * Real.exp (-((m : ℝ) - p.harmonicCompAlpha) * p.f * η)) := by
  rw [p.flux_eq_exp_ratio, p.nTotal_eq_length hn]
  exact div_le_div_of_nonneg_left (p.drive_pos hη).le
    (add_pos (mul_pos (Real.exp_pos _) (Real.exp_pos _))
      (mul_pos (Real.exp_pos _) (Real.exp_pos _)))
    (p.sabatier_het_denom_lower hm hn hα)

theorem sabatier_het_fwd_ceiling_strict {η : ℝ} (hm : 2 ≤ m) (hn : ∀ i, p.n i = 1)
    (hα : ∀ i, 0 < p.α i ∧ p.α i < 1) (hη : 0 < η) :
    p.flux η < (1 - Real.exp (-(m : ℝ) * p.f * η)) / p.hetPrefactorFwd *
      Real.exp (p.harmonicAlpha * p.f * η) := by
  refine (p.sabatier_het_global_ceiling hm hn hα hη).trans_lt ?_
  rw [show Real.exp (p.harmonicAlpha * p.f * η) =
    (Real.exp (-(p.harmonicAlpha * p.f * η)))⁻¹ by rw [← Real.exp_neg, neg_neg],
    ← div_eq_mul_inv, div_div]
  have hf : 0 < p.hetPrefactorFwd * Real.exp (-p.harmonicAlpha * p.f * η) :=
    mul_pos (Real.exp_pos _) (Real.exp_pos _)
  have hr : 0 < p.hetPrefactorRev * Real.exp (-((m : ℝ) - p.harmonicCompAlpha) * p.f * η) :=
    mul_pos (Real.exp_pos _) (Real.exp_pos _)
  rw [show -(p.harmonicAlpha * p.f * η) = -p.harmonicAlpha * p.f * η by ring]
  exact div_lt_div_of_pos_left (p.drive_pos hη) hf (lt_add_of_pos_right _ hr)

private abbrev term (η : ℝ) (i j : Fin m) : ℝ :=
  christiansenTerm (p.kFwd η) (p.kRev η) i j

private theorem term_pos (η : ℝ) (i j : Fin m) : 0 < p.term η i j :=
  christiansenTerm_pos (p.kFwd_pos η) (p.kRev_pos η) i j

private theorem denom_eq_sum_pairs (η : ℝ) :
    p.denom η = ∑ ij : Fin m × Fin m, p.term η ij.1 ij.2 := by
  rw [Fintype.sum_prod_type]
  simp only [denom, christiansenDenom, christiansenWeight, term]
  exact Finset.sum_comm

private theorem sum_terms_lt_denom (η : ℝ) {s : Finset (Fin m × Fin m)}
    (hs : s ⊂ Finset.univ) :
    (∑ ij ∈ s, p.term η ij.1 ij.2) < p.denom η := by
  rw [p.denom_eq_sum_pairs]
  classical
  have hdiff : (Finset.univ \ s).Nonempty := Finset.sdiff_nonempty.mpr (not_le_of_gt hs)
  have hpos := Finset.sum_pos (s := Finset.univ \ s)
    (fun ij _ => p.term_pos η ij.1 ij.2) hdiff
  rw [← Finset.sum_sdiff hs.le]
  exact lt_add_of_pos_left _ hpos

section OER

variable (p4 : UnicyclicECatParams 4)
variable {ν₀ Ea₀ α δ η : ℝ}

private def oerRate (ν₀ Ea₀ : ℝ) : ℝ := ν₀ * Real.exp (-p4.β * Ea₀)

private theorem oer_term_eq (hn : ∀ i, p4.n i = 1) (hν : ∀ i, p4.ν i = ν₀)
    (hEa : ∀ i, p4.Ea i = Ea₀) (hα : ∀ i, p4.α i = α) (i j : Fin 4) :
    p4.term η i j = (p4.oerRate ν₀ Ea₀)⁻¹ *
      Real.exp (p4.β * (p4.G0 i - p4.G0 j + α * p4.dG0 i) -
        ((cyclicDist j i : ℝ) + α) * (p4.f * η)) := by
  have hνpos : 0 < ν₀ := hν 0 ▸ p4.ν_pos 0
  rw [term, p4.christiansenTerm_eq_exp, oerRate, ← Real.exp_log hνpos, ← Real.exp_add,
    ← Real.exp_neg, ← Real.exp_add]
  simp only [slopeX, p4.cumElec_eq_dist hn, hn, hα, mul_one, logTerm0, hν, hEa, dG0]
  congr 1
  ring

private theorem oer_three_terms (hn : ∀ i, p4.n i = 1) (hν : ∀ i, p4.ν i = ν₀)
    (hEa : ∀ i, p4.Ea i = Ea₀) (hα : ∀ i, p4.α i = α) (hLSR : p4.G0 3 - p4.G0 1 = δ) :
    let u := p4.f * η
    let x := p4.β * (p4.G0 2 - p4.G0 1)
    let D := p4.β * δ
    let r := (p4.oerRate ν₀ Ea₀)⁻¹
    p4.term η 1 1 = r * Real.exp (α * x - α * u) ∧
      p4.term η 2 2 = r * Real.exp (α * (D - x) - α * u) ∧
      p4.term η 2 1 = r * Real.exp ((1 - α) * x + α * D - (1 + α) * u) := by
  dsimp only
  have h12 : cyclicDist (1 : Fin 4) 2 = 1 := by decide
  have h2 : (2 : Fin 4) + 1 = 3 := by decide
  have h1 : (1 : Fin 4) + 1 = 2 := by decide
  simp only [p4.oer_term_eq hn hν hEa hα, dG0, cyclicDist_self, h12, h1, h2, Nat.cast_zero,
    zero_add, sub_self, Nat.cast_one]
  have hG : p4.G0 3 - p4.G0 2 = δ - (p4.G0 2 - p4.G0 1) := by linarith only [hLSR]
  rw [hG]
  constructor
  · congr 2
    ring
  constructor <;> (congr 2; ring)

private theorem oer_flux_lt_of_denom (hn : ∀ i, p4.n i = 1) (hν₀ : 0 < ν₀) (hη : 0 < η)
    {lower : ℝ} (hlower : 0 < lower) (hdenom : (p4.oerRate ν₀ Ea₀)⁻¹ * lower < p4.denom η) :
    p4.flux η < p4.oerRate ν₀ Ea₀ * (1 - Real.exp (-4 * (p4.f * η))) / lower := by
  have hrate : 0 < p4.oerRate ν₀ Ea₀ := mul_pos hν₀ (Real.exp_pos _)
  have hdrive : 0 < 1 - Real.exp (-4 * (p4.f * η)) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr
      (mul_neg_of_neg_of_pos (by norm_num) (mul_pos p4.f_pos hη)))
  have hflux : p4.flux η = (1 - Real.exp (-4 * (p4.f * η))) / p4.denom η := by
    rw [p4.flux_eq_exp_ratio, p4.nTotal_eq_length hn]
    push_cast
    rw [mul_assoc]
  rw [hflux]
  calc
    _ < (1 - Real.exp (-4 * (p4.f * η))) / ((p4.oerRate ν₀ Ea₀)⁻¹ * lower) :=
      div_lt_div_of_pos_left hdrive (mul_pos (inv_pos.mpr hrate) hlower) hdenom
    _ = _ := by rw [div_mul_eq_div_div, div_inv_eq_mul, mul_comm]

def lsrWeightFactor (α : ℝ) : ℝ := α ^ α * (1 - α) ^ (1 - α)

private theorem lsrWeightFactor_pos {α : ℝ} (hα : 0 < α) (hα₁ : α < 1) :
    0 < lsrWeightFactor α :=
  mul_pos (Real.rpow_pos_of_pos hα _) (Real.rpow_pos_of_pos (sub_pos.mpr hα₁) _)

private theorem weighted_exp_pair {w : ℝ} (hw : 0 < w) (hw₁ : w < 1) (x y : ℝ) :
    Real.exp (w * x + (1 - w) * y) ≤ lsrWeightFactor w * (Real.exp x + Real.exp y) := by
  have hw' : 0 < 1 - w := sub_pos.mpr hw₁
  have hj := convexOn_exp.2 (x := x - Real.log w) (y := y - Real.log (1 - w))
    (Set.mem_univ _) (Set.mem_univ _) hw.le hw'.le (by ring : w + (1 - w) = 1)
  simp only [smul_eq_mul, Real.exp_sub, Real.exp_log hw, Real.exp_log hw',
    mul_div_cancel₀ _ hw.ne', mul_div_cancel₀ _ hw'.ne'] at hj
  calc
    _ = lsrWeightFactor w *
      Real.exp (w * (x - Real.log w) + (1 - w) * (y - Real.log (1 - w))) := by
        unfold lsrWeightFactor
        rw [Real.rpow_def_of_pos hw, Real.rpow_def_of_pos hw', ← Real.exp_add, ← Real.exp_add]
        congr 1
        ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hj (lsrWeightFactor_pos hw hw₁).le

theorem lsrWeightFactor_half : lsrWeightFactor (1 / 2) = 1 / 2 := by
  rw [lsrWeightFactor, show 1 - (1 / 2 : ℝ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow,
    ← sq, Real.sq_sqrt (by norm_num)]

private theorem half_exp_pair (x y : ℝ) :
    2 * Real.exp ((x + y) / 2) ≤ Real.exp x + Real.exp y := by
  have h := weighted_exp_pair (show 0 < (1 / 2 : ℝ) by norm_num) (by norm_num) x y
  rw [lsrWeightFactor_half, show 1 - (1 / 2 : ℝ) = 1 / 2 by norm_num,
    show 1 / 2 * x + 1 / 2 * y = (x + y) / 2 by ring] at h
  linarith only [h]

theorem oer_lsr_high_ceiling (hn : ∀ i, p4.n i = 1) (hν : ∀ i, p4.ν i = ν₀)
    (hEa : ∀ i, p4.Ea i = Ea₀) (hα : ∀ i, p4.α i = α) (hLSR : p4.G0 3 - p4.G0 1 = δ)
    (hη : 0 < η) :
    let u := p4.f * η
    p4.flux η < (ν₀ / 2) * Real.exp (-p4.β * Ea₀) * (1 - Real.exp (-4 * u)) *
      Real.exp (-(α / 2) * p4.β * δ + α * u) := by
  let u := p4.f * η
  let x := p4.β * (p4.G0 2 - p4.G0 1)
  let D := p4.β * δ
  let r := (p4.oerRate ν₀ Ea₀)⁻¹
  have hν₀ : 0 < ν₀ := hν 0 ▸ p4.ν_pos 0
  have hr : 0 < r := inv_pos.mpr (mul_pos hν₀ (Real.exp_pos _))
  obtain ⟨h11, h22, _⟩ := p4.oer_three_terms (η := η) hn hν hEa hα hLSR
  have hsubset : ({(1, 1), (2, 2)} : Finset (Fin 4 × Fin 4)) ⊂ Finset.univ :=
    Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, by decide⟩
  have hsum : p4.term η 1 1 + p4.term η 2 2 < p4.denom η := by
    simpa [Finset.sum_insert] using p4.sum_terms_lt_denom η hsubset
  have hpair := half_exp_pair (α * x - α * u) (α * (D - x) - α * u)
  have hmean : (α * x - α * u + (α * (D - x) - α * u)) / 2 = α * D / 2 - α * u := by ring
  rw [hmean] at hpair
  have hdenom : r * (2 * Real.exp (α * D / 2 - α * u)) < p4.denom η := by
    refine (mul_le_mul_of_nonneg_left hpair hr.le).trans_lt ?_
    rw [mul_add, ← h11, ← h22]
    exact hsum
  have h := p4.oer_flux_lt_of_denom hn hν₀ hη (mul_pos two_pos (Real.exp_pos _)) hdenom
  change p4.flux η < (ν₀ / 2) * Real.exp (-p4.β * Ea₀) * (1 - Real.exp (-4 * u)) *
    Real.exp (-(α / 2) * p4.β * δ + α * u)
  convert h using 1
  rw [show -(α / 2) * p4.β * δ + α * u = -(α * D / 2 - α * u) by dsimp [D]; ring,
    Real.exp_neg, oerRate]
  ring

theorem oer_lsr_low_ceiling (hn : ∀ i, p4.n i = 1) (hν : ∀ i, p4.ν i = ν₀)
    (hEa : ∀ i, p4.Ea i = Ea₀) (hα : ∀ i, p4.α i = α) (hα₀ : 0 < α) (hα₁ : α < 1)
    (hLSR : p4.G0 3 - p4.G0 1 = δ) (hη : 0 < η) :
    let u := p4.f * η
    p4.flux η < ν₀ * (α ^ α * (1 - α) ^ (1 - α)) * Real.exp (-p4.β * Ea₀) *
      (1 - Real.exp (-4 * u)) * Real.exp (-α * p4.β * δ + 2 * α * u) := by
  let u := p4.f * η
  let x := p4.β * (p4.G0 2 - p4.G0 1)
  let D := p4.β * δ
  let r := (p4.oerRate ν₀ Ea₀)⁻¹
  have hν₀ : 0 < ν₀ := hν 0 ▸ p4.ν_pos 0
  have hr : 0 < r := inv_pos.mpr (mul_pos hν₀ (Real.exp_pos _))
  obtain ⟨_, h22, h21⟩ := p4.oer_three_terms (η := η) hn hν hEa hα hLSR
  have hsubset : ({(2, 1), (2, 2)} : Finset (Fin 4 × Fin 4)) ⊂ Finset.univ :=
    Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, by decide⟩
  have hsum : p4.term η 2 1 + p4.term η 2 2 < p4.denom η := by
    simpa [Finset.sum_insert] using p4.sum_terms_lt_denom η hsubset
  have hpair := weighted_exp_pair hα₀ hα₁
    ((1 - α) * x + α * D - (1 + α) * u) (α * (D - x) - α * u)
  have hmean : α * ((1 - α) * x + α * D - (1 + α) * u) +
      (1 - α) * (α * (D - x) - α * u) = α * D - 2 * α * u := by ring
  rw [hmean] at hpair
  have hc := lsrWeightFactor_pos hα₀ hα₁
  have hpair' := div_le_iff₀ hc |>.mpr (mul_comm (lsrWeightFactor α) _ ▸ hpair)
  have hdenom : r * (Real.exp (α * D - 2 * α * u) / lsrWeightFactor α) < p4.denom η := by
    refine (mul_le_mul_of_nonneg_left hpair' hr.le).trans_lt ?_
    rw [mul_add, ← h21, ← h22]
    exact hsum
  have h := p4.oer_flux_lt_of_denom hn hν₀ hη (div_pos (Real.exp_pos _) hc) hdenom
  change p4.flux η < ν₀ * lsrWeightFactor α * Real.exp (-p4.β * Ea₀) *
    (1 - Real.exp (-4 * u)) * Real.exp (-α * p4.β * δ + 2 * α * u)
  convert h using 1
  rw [show -α * p4.β * δ + 2 * α * u = -(α * D - 2 * α * u) by dsimp [D]; ring,
    Real.exp_neg, oerRate, div_div_eq_mul_div]
  dsimp [u]
  ring

def oerLSRCrossover (β δ α : ℝ) : ℝ := β * δ / 2 - Real.log (2 * lsrWeightFactor α) / α

theorem oer_lsr_crossover_eq {β δ α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    let u := oerLSRCrossover β δ α
    (1 / 2) * Real.exp (-(α / 2) * β * δ + α * u) =
      lsrWeightFactor α * Real.exp (-α * β * δ + 2 * α * u) := by
  dsimp only
  have hc : 0 < 2 * lsrWeightFactor α := mul_pos two_pos (lsrWeightFactor_pos hα₀ hα₁)
  rw [show -(α / 2) * β * δ + α * oerLSRCrossover β δ α =
    (-α * β * δ + 2 * α * oerLSRCrossover β δ α) + Real.log (2 * lsrWeightFactor α) by
      unfold oerLSRCrossover
      field_simp [hα₀.ne']
      ring,
    Real.exp_add, Real.exp_log hc]
  ring

theorem oer_lsr_crossover_iff {β δ α u : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    (1 / 2) * Real.exp (-(α / 2) * β * δ + α * u) =
      lsrWeightFactor α * Real.exp (-α * β * δ + 2 * α * u) ↔
      u = oerLSRCrossover β δ α := by
  have hc : 0 < lsrWeightFactor α := lsrWeightFactor_pos hα₀ hα₁
  have h2c : 0 < 2 * lsrWeightFactor α := mul_pos two_pos hc
  constructor
  · intro h
    have hmul : Real.exp (-(α / 2) * β * δ + α * u) =
        (2 * lsrWeightFactor α) * Real.exp (-α * β * δ + 2 * α * u) := by
      linarith
    rw [← Real.exp_log h2c, ← Real.exp_add] at hmul
    have hexp := Real.exp_injective hmul
    unfold oerLSRCrossover
    field_simp [hα₀.ne']
    linarith
  · rintro rfl
    exact oer_lsr_crossover_eq hα₀ hα₁

theorem oer_lsr_crossover_half (β δ : ℝ) : oerLSRCrossover β δ (1 / 2) = β * δ / 2 := by
  norm_num [oerLSRCrossover, lsrWeightFactor_half]

theorem oer_lsr_crossover_half_iff {β δ α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    oerLSRCrossover β δ α = β * δ / 2 ↔ α = 1 / 2 := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα₁
  have hc : 0 < lsrWeightFactor α := lsrWeightFactor_pos hα₀ hα₁
  have h2c : 0 < 2 * lsrWeightFactor α := mul_pos two_pos hc
  constructor
  · intro h
    have hlog0 : Real.log (2 * lsrWeightFactor α) = 0 := by
      unfold oerLSRCrossover at h
      have hdiv : Real.log (2 * lsrWeightFactor α) / α = 0 := by linarith
      exact (div_eq_zero_iff.mp hdiv).resolve_right hα₀.ne'
    have h2eq1 : 2 * lsrWeightFactor α = 1 := by
      have := congrArg Real.exp hlog0
      rwa [Real.exp_log h2c, Real.exp_zero] at this
    let wt : Bool → ℝ := fun b => if b then α else 1 - α
    let val : Bool → ℝ := fun b => if b then -Real.log α else -Real.log (1 - α)
    have hwt_pos : ∀ b : Bool, 0 < wt b := by
      intro b; cases b <;> simpa [wt]
    have hwt_sum : ∑ b : Bool, wt b = 1 := by
      simp [wt]
    have hlhs : Real.exp (∑ b : Bool, wt b * val b) = (lsrWeightFactor α)⁻¹ := by
      simp only [Fintype.sum_bool, wt, val, ↓reduceIte, Bool.false_eq_true, lsrWeightFactor,
        Real.rpow_def_of_pos hα₀, Real.rpow_def_of_pos h1α, ← Real.exp_add, ← Real.exp_neg]
      congr 1
      ring
    have hrhs : ∑ b : Bool, wt b * Real.exp (val b) = 2 := by
      simp only [Fintype.sum_bool, wt, val, ↓reduceIte, Bool.false_eq_true, Real.exp_neg,
        Real.exp_log hα₀, Real.exp_log h1α]
      rw [mul_inv_cancel₀ hα₀.ne', mul_inv_cancel₀ h1α.ne']
      norm_num
    have heq : Real.exp (∑ b : Bool, wt b * val b) = ∑ b : Bool, wt b * Real.exp (val b) := by
      rw [hlhs, hrhs]
      field_simp [hc.ne']
      linarith
    have hall := (exp_weighted_jensen_eq_iff wt val hwt_pos hwt_sum).mp heq true false
    simp only [val, ↓reduceIte, Bool.false_eq_true, neg_inj] at hall
    have hαeq : α = 1 - α := Real.log_injOn_pos hα₀ h1α hall
    linarith
  · rintro rfl
    exact oer_lsr_crossover_half β δ

theorem oer_lsr_half_ceiling_ratio_tendsto (β δ : ℝ) :
    Filter.Tendsto
      (fun u : ℝ => ((1 - Real.exp (-4 * u)) / (1 - Real.exp (-u))) *
        (2 * Real.exp (-β * δ / 4) / Real.sqrt (1 + Real.exp (β * δ / 2 - u))))
      Filter.atTop (nhds (2 * Real.exp (-β * δ / 4))) := by
  have hneg1 : Filter.Tendsto (fun u : ℝ => Real.exp (-u)) Filter.atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp Filter.tendsto_neg_atTop_atBot
  have hneg4 : Filter.Tendsto (fun u : ℝ => Real.exp (-4 * u)) Filter.atTop (nhds 0) := by
    have h4 : Filter.Tendsto (fun u : ℝ => -4 * u) Filter.atTop Filter.atBot :=
      Filter.Tendsto.const_mul_atTop_of_neg (by norm_num : (-4 : ℝ) < 0) Filter.tendsto_id
    exact Real.tendsto_exp_atBot.comp h4
  have hshift : Filter.Tendsto (fun u : ℝ => Real.exp (β * δ / 2 - u)) Filter.atTop (nhds 0) := by
    have hs : Filter.Tendsto (fun u : ℝ => β * δ / 2 - u) Filter.atTop Filter.atBot := by
      simpa [sub_eq_add_neg] using
        Filter.tendsto_atBot_add_const_left Filter.atTop (β * δ / 2) Filter.tendsto_neg_atTop_atBot
    exact Real.tendsto_exp_atBot.comp hs
  have hnum1 : Filter.Tendsto (fun u : ℝ => 1 - Real.exp (-4 * u)) Filter.atTop (nhds 1) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hneg4
  have hden1 : Filter.Tendsto (fun u : ℝ => 1 - Real.exp (-u)) Filter.atTop (nhds 1) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hneg1
  have hratio1 : Filter.Tendsto (fun u : ℝ => (1 - Real.exp (-4 * u)) / (1 - Real.exp (-u)))
      Filter.atTop (nhds 1) := by
    simpa only [Pi.div_def, div_one] using hnum1.div hden1 one_ne_zero
  have hrad : Filter.Tendsto (fun u : ℝ => 1 + Real.exp (β * δ / 2 - u)) Filter.atTop (nhds 1) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add hshift
  have hsqrt : Filter.Tendsto (fun u : ℝ => Real.sqrt (1 + Real.exp (β * δ / 2 - u)))
      Filter.atTop (nhds 1) := by
    simpa only [Function.comp_def, Real.sqrt_one] using
      (Real.continuous_sqrt.tendsto 1).comp hrad
  have hratio2 : Filter.Tendsto
      (fun u : ℝ => 2 * Real.exp (-β * δ / 4) / Real.sqrt (1 + Real.exp (β * δ / 2 - u)))
      Filter.atTop (nhds (2 * Real.exp (-β * δ / 4))) := by
    simpa only [Pi.div_def, div_one] using
      (tendsto_const_nhds (x := 2 * Real.exp (-β * δ / 4))).div hsqrt one_ne_zero
  simpa only [Pi.mul_def, one_mul] using hratio1.mul hratio2


private theorem oer_half_three_terms (hn : ∀ i, p4.n i = 1) (hν : ∀ i, p4.ν i = ν₀)
    (hEa : ∀ i, p4.Ea i = Ea₀) (hα : ∀ i, p4.α i = 1 / 2) (hLSR : p4.G0 3 - p4.G0 1 = δ) :
    let u := p4.f * η
    let x := p4.β * (p4.G0 2 - p4.G0 1)
    let D := p4.β * δ
    let r := (p4.oerRate ν₀ Ea₀)⁻¹
    let ell := Real.log (1 + Real.exp (D / 2 - u))
    p4.term η 1 1 + p4.term η 2 1 = r * Real.exp (x / 2 - u / 2 + ell) ∧
      p4.term η 2 2 = r * Real.exp ((D - x) / 2 - u / 2) := by
  let u := p4.f * η
  let x := p4.β * (p4.G0 2 - p4.G0 1)
  let D := p4.β * δ
  let r := (p4.oerRate ν₀ Ea₀)⁻¹
  let ell := Real.log (1 + Real.exp (D / 2 - u))
  obtain ⟨h11, h22, h21⟩ := p4.oer_three_terms (η := η) hn hν hEa hα hLSR
  change p4.term η 1 1 = r * Real.exp (1 / 2 * x - 1 / 2 * u) at h11
  change p4.term η 2 2 = r * Real.exp (1 / 2 * (D - x) - 1 / 2 * u) at h22
  change p4.term η 2 1 = r * Real.exp ((1 - 1 / 2) * x + 1 / 2 * D - (1 + 1 / 2) * u) at h21
  have hell : Real.exp ell = 1 + Real.exp (D / 2 - u) :=
    Real.exp_log (add_pos one_pos (Real.exp_pos _))
  constructor
  · change p4.term η 1 1 + p4.term η 2 1 = r * Real.exp (x / 2 - u / 2 + ell)
    rw [h11, h21, ← mul_add, Real.exp_add _ ell, hell, mul_add (Real.exp _), mul_one,
      ← Real.exp_add,
      show 1 / 2 * x - 1 / 2 * u = x / 2 - u / 2 by ring,
      show (1 - 1 / 2) * x + 1 / 2 * D - (1 + 1 / 2) * u =
        x / 2 - u / 2 + (D / 2 - u) by ring]
  · rw [h22]
    congr 2
    ring

private theorem oer_three_term_sum_lt_denom (η : ℝ) :
    p4.term η 1 1 + p4.term η 2 2 + p4.term η 2 1 < p4.denom η := by
  have hsubset : ({(1, 1), (2, 2), (2, 1)} : Finset (Fin 4 × Fin 4)) ⊂ Finset.univ :=
    Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, by decide⟩
  simpa [Finset.sum_insert, add_assoc] using p4.sum_terms_lt_denom η hsubset

theorem oer_lsr_half_ceiling (hn : ∀ i, p4.n i = 1) (hν : ∀ i, p4.ν i = ν₀)
    (hEa : ∀ i, p4.Ea i = Ea₀) (hα : ∀ i, p4.α i = 1 / 2)
    (hLSR : p4.G0 3 - p4.G0 1 = δ) (hη : 0 < η) :
    let u := p4.f * η
    p4.flux η < (ν₀ / 2) * Real.exp (-p4.β * Ea₀) * (1 - Real.exp (-4 * u)) *
      Real.exp (u / 2 - p4.β * δ / 4) / Real.sqrt (1 + Real.exp (p4.β * δ / 2 - u)) := by
  let u := p4.f * η
  let x := p4.β * (p4.G0 2 - p4.G0 1)
  let D := p4.β * δ
  let ell := Real.log (1 + Real.exp (D / 2 - u))
  let z := D / 4 - u / 2
  let r := (p4.oerRate ν₀ Ea₀)⁻¹
  have hν₀ : 0 < ν₀ := hν 0 ▸ p4.ν_pos 0
  have hr : 0 < r := inv_pos.mpr (mul_pos hν₀ (Real.exp_pos _))
  obtain ⟨hpair, h22⟩ := p4.oer_half_three_terms (η := η) hn hν hEa hα hLSR
  have ham := half_exp_pair (x / 2 - u / 2 + ell) ((D - x) / 2 - u / 2)
  rw [show (x / 2 - u / 2 + ell + ((D - x) / 2 - u / 2)) / 2 = z + ell / 2 by dsimp [z]; ring]
    at ham
  have hdenom : r * (2 * Real.exp (z + ell / 2)) < p4.denom η := by
    refine (mul_le_mul_of_nonneg_left ham hr.le).trans_lt ?_
    rw [mul_add, ← hpair, ← h22]
    linarith only [p4.oer_three_term_sum_lt_denom η]
  have h := p4.oer_flux_lt_of_denom hn hν₀ hη (mul_pos two_pos (Real.exp_pos _)) hdenom
  have hsqrt : Real.sqrt (1 + Real.exp (D / 2 - u)) = Real.exp (ell / 2) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (add_pos one_pos (Real.exp_pos _))]
    congr 1
    dsimp [ell]
    ring
  change p4.flux η < (ν₀ / 2) * Real.exp (-p4.β * Ea₀) * (1 - Real.exp (-4 * u)) *
    Real.exp (u / 2 - D / 4) / Real.sqrt (1 + Real.exp (D / 2 - u))
  rw [Real.exp_add z] at h
  convert h using 1
  rw [show u / 2 - D / 4 = -z by dsimp [z]; ring, Real.exp_neg, hsqrt, oerRate]
  change (ν₀ / 2) * Real.exp (-p4.β * Ea₀) * (1 - Real.exp (-4 * u)) *
      (Real.exp z)⁻¹ / Real.exp (ell / 2) =
    ν₀ * Real.exp (-p4.β * Ea₀) * (1 - Real.exp (-4 * u)) /
      (2 * (Real.exp z * Real.exp (ell / 2)))
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

theorem oer_lsr_half_ceiling_ratio (hn : ∀ i, p4.n i = 1) (hν : ∀ i, p4.ν i = ν₀)
    (hEa : ∀ i, p4.Ea i = Ea₀) (hα : ∀ i, p4.α i = 1 / 2)
    (hLSR : p4.G0 3 - p4.G0 1 = δ) (hη : 0 < η) :
    let u := p4.f * η
    p4.flux η / p4.sabatierCeiling (1 / 2) η <
      ((1 - Real.exp (-4 * u)) / (1 - Real.exp (-u))) *
        (2 * Real.exp (-p4.β * δ / 4) / Real.sqrt (1 + Real.exp (p4.β * δ / 2 - u))) := by
  let u := p4.f * η
  have hν₀ : 0 < ν₀ := hν 0 ▸ p4.ν_pos 0
  have hu : 0 < 1 - Real.exp (-u) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos (mul_pos p4.f_pos hη)))
  have hmean : p4.meanEa = Ea₀ := by
    simp only [meanEa, hEa, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  have hgeom : p4.geomMeanNu = ν₀ := by
    simp only [geomMeanNu, hν, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num [Real.exp_log hν₀]
  have hceiling : p4.sabatierCeiling (1 / 2) η =
      (ν₀ / 4) * Real.exp (-p4.β * Ea₀) * Real.exp (u / 2) * (1 - Real.exp (-u)) := by
    rw [sabatierCeiling, hmean, hgeom]
    simp only [neg_mul]
    congr 3
    dsimp [u]
    ring
  rw [hceiling]
  have hpos : 0 < (ν₀ / 4) * Real.exp (-p4.β * Ea₀) * Real.exp (u / 2) *
      (1 - Real.exp (-u)) := mul_pos
    (mul_pos (mul_pos (div_pos hν₀ (by norm_num)) (Real.exp_pos _)) (Real.exp_pos _)) hu
  have h := div_lt_div_of_pos_right (p4.oer_lsr_half_ceiling hn hν hEa hα hLSR hη) hpos
  refine h.trans_eq ?_
  change (ν₀ / 2) * Real.exp (-p4.β * Ea₀) * (1 - Real.exp (-4 * u)) *
      Real.exp (u / 2 - p4.β * δ / 4) / Real.sqrt (1 + Real.exp (p4.β * δ / 2 - u)) /
      ((ν₀ / 4) * Real.exp (-p4.β * Ea₀) * Real.exp (u / 2) * (1 - Real.exp (-u))) =
    ((1 - Real.exp (-4 * u)) / (1 - Real.exp (-u))) *
      (2 * Real.exp (-p4.β * δ / 4) / Real.sqrt (1 + Real.exp (p4.β * δ / 2 - u)))
  rw [show u / 2 - p4.β * δ / 4 = u / 2 + (-p4.β * δ / 4) by ring, Real.exp_add]
  set drive := 1 - Real.exp (-u)
  set root := Real.sqrt (1 + Real.exp (p4.β * δ / 2 - u))
  have hroot : 0 < root := Real.sqrt_pos.mpr (add_pos one_pos (Real.exp_pos _))
  set activation := Real.exp (-p4.β * Ea₀)
  have hactivation : 0 < activation := Real.exp_pos _
  field_simp [hν₀.ne', hactivation.ne', (Real.exp_pos (u / 2)).ne', hu.ne', hroot.ne']
  ring


theorem oer_lsr_three_term_doubling (hn : ∀ i, p4.n i = 1) (hν : ∀ i, p4.ν i = ν₀)
    (hEa : ∀ i, p4.Ea i = Ea₀) (hα : ∀ i, p4.α i = 1 / 2)
    (hLSR : p4.G0 3 - p4.G0 1 = δ)
    (hx : p4.G0 2 - p4.G0 1 =
      δ / 2 - Real.log (1 + Real.exp (p4.β * δ / 2 - p4.f * η)) / p4.β) :
    christiansenTerm (p4.kFwd η) (p4.kRev η) 1 1 +
        christiansenTerm (p4.kFwd η) (p4.kRev η) 2 1 =
      christiansenTerm (p4.kFwd η) (p4.kRev η) 2 2 ∧
    christiansenTerm (p4.kFwd η) (p4.kRev η) 1 1 +
        christiansenTerm (p4.kFwd η) (p4.kRev η) 2 2 +
        christiansenTerm (p4.kFwd η) (p4.kRev η) 2 1 =
      2 * christiansenTerm (p4.kFwd η) (p4.kRev η) 2 2 := by
  obtain ⟨hpair, h22⟩ := p4.oer_half_three_terms (η := η) hn hν hEa hα hLSR
  have he : p4.term η 1 1 + p4.term η 2 1 = p4.term η 2 2 := by
    rw [hpair, h22, hx]
    congr 2
    field_simp [p4.β_pos.ne']
    ring
  exact ⟨he, by linarith only [he]⟩

theorem oer_lsr_single_term_gt_two_iff (hη : 0 < η) :
    let B := christiansenTerm (p4.kFwd η) (p4.kRev η) 2 2
    let M := p4.maxChristiansenTerm η
    let S := p4.denom η - 2 * B
    2 < p4.singleTermFlux η / p4.flux η ↔ S > 2 * (M - B) := by
  dsimp only
  rw [p4.singleTermFlux_div_flux hη, lt_div_iff₀ (p4.maxChristiansenTerm_pos η)]
  constructor <;> intro h <;> linarith only [h]

theorem oer_lsr_centered_single_term_gt_two (hn : ∀ i, p4.n i = 1) (hν : ∀ i, p4.ν i = ν₀)
    (hEa : ∀ i, p4.Ea i = Ea₀) (hα : ∀ i, p4.α i = 1 / 2) (hδ : 0 ≤ δ)
    (hG0 : p4.G0 0 = 0) (hG1 : p4.G0 1 = -δ / 2)
    (hG2 : p4.G0 2 = -Real.log (1 + Real.exp (p4.β * δ / 2 - p4.f * η)) / p4.β)
    (hG3 : p4.G0 3 = δ / 2) (hη : 0 < η) :
    2 < p4.singleTermFlux η / p4.flux η := by
  let u := p4.f * η
  let t := p4.β * δ / 4
  let ell := Real.log (1 + Real.exp (p4.β * δ / 2 - u))
  let r := (p4.oerRate ν₀ Ea₀)⁻¹
  let energy (i : Fin 4) : ℝ :=
    match i.val with
    | 0 => 0
    | 1 => -2 * t
    | 2 => -ell
    | _ => 2 * t
  let exponent (i j : Fin 4) : ℝ :=
    (energy i + energy (i + 1)) / 2 - energy j - ((cyclicDist j i : ℝ) + 1 / 2) * u
  let expB := t + ell / 2 - u / 2
  let expM := t + ell - 3 * u / 2
  have hu : 0 < u := mul_pos p4.f_pos hη
  have ht : 0 ≤ t := div_nonneg (mul_nonneg p4.β_pos.le hδ) (by norm_num)
  have hν₀ : 0 < ν₀ := hν 0 ▸ p4.ν_pos 0
  have hr : 0 < r := inv_pos.mpr (mul_pos hν₀ (Real.exp_pos _))
  have hlogarg : 0 < 1 + Real.exp (p4.β * δ / 2 - u) := add_pos one_pos (Real.exp_pos _)
  have hell : 0 < ell := Real.log_pos (lt_add_of_pos_right 1 (Real.exp_pos _))
  have hell_exp : Real.exp ell = 1 + Real.exp (2 * t - u) := by
    rw [show 2 * t - u = p4.β * δ / 2 - u by dsimp [t]; ring]
    exact Real.exp_log hlogarg
  have hell_ge : 2 * t - u ≤ ell :=
    Real.exp_le_exp.mp (hell_exp ▸ le_add_of_nonneg_left zero_le_one)
  have henergy (i : Fin 4) : p4.β * p4.G0 i = energy i := by
    fin_cases i
    · change p4.β * p4.G0 0 = 0
      rw [hG0, mul_zero]
    · change p4.β * p4.G0 1 = -2 * t
      rw [hG1]
      dsimp [t]
      ring
    · change p4.β * p4.G0 2 = -ell
      rw [hG2]
      change p4.β * (-ell / p4.β) = -ell
      exact mul_div_cancel₀ _ p4.β_pos.ne'
    · change p4.β * p4.G0 3 = 2 * t
      rw [hG3]
      dsimp [t]
      ring
  have hterm (i j : Fin 4) : p4.term η i j = r * Real.exp (exponent i j) := by
    rw [p4.oer_term_eq hn hν hEa hα]
    congr 2
    dsimp [exponent, dG0]
    rw [← henergy, ← henergy, ← henergy]
    ring
  have hB : p4.term η 2 2 = r * Real.exp expB := by
    rw [hterm]
    congr 2
    norm_num [exponent, energy, cyclicDist, Fin.sub_def, Fin.add_def, expB]
    ring
  have hM : p4.term η 3 2 = r * Real.exp expM := by
    rw [hterm]
    congr 2
    norm_num [exponent, energy, cyclicDist, Fin.sub_def, Fin.add_def, expM]
    ring
  have h31 : p4.term η 3 1 = r * Real.exp (3 * t - 5 * u / 2) := by
    rw [hterm]
    congr 2
    norm_num [exponent, energy, cyclicDist, Fin.sub_def, Fin.add_def]
    ring
  -- The sixteen exponents are bounded by the larger of the (2,2) and (3,2) exponents.
  have hmax (bound : ℝ) (hb : expB ≤ bound) (hm : expM ≤ bound) :
      p4.maxChristiansenTerm η ≤ r * Real.exp bound := by
    refine Finset.sup'_le _ _ fun ij _ => ?_
    obtain ⟨i, j⟩ := ij
    change p4.term η i j ≤ _
    rw [hterm]
    apply mul_le_mul_of_nonneg_left _ hr.le
    apply Real.exp_le_exp.mpr
    dsimp [expB, expM] at hb hm
    fin_cases i <;> fin_cases j <;>
      norm_num [exponent, energy, cyclicDist, Fin.sub_def, Fin.add_def] <;>
      linarith only [hb, hm, ht, hu, hell, hell_ge]
  have hLSR : p4.G0 3 - p4.G0 1 = δ := by rw [hG3, hG1]; ring
  have hx : p4.G0 2 - p4.G0 1 = δ / 2 - ell / p4.β := by rw [hG2, hG1]; ring
  have hdouble := (p4.oer_lsr_three_term_doubling hn hν hEa hα hLSR hx).2
  change p4.term η 1 1 + p4.term η 2 2 + p4.term η 2 1 = 2 * p4.term η 2 2 at hdouble
  rw [p4.singleTermFlux_div_flux hη, lt_div_iff₀ (p4.maxChristiansenTerm_pos η)]
  by_cases hcase : ell ≤ 2 * u
  · have hbound : expM ≤ expB := by dsimp [expM, expB]; linarith only [hcase]
    have hmax' := hmax expB le_rfl hbound
    rw [← hB] at hmax'
    linarith only [hmax', hdouble, p4.oer_three_term_sum_lt_denom η]
  · have hbound : expB ≤ expM := by dsimp [expB, expM]; linarith only [lt_of_not_ge hcase]
    have hmax' := hmax expM hbound le_rfl
    rw [← hM] at hmax'
    have hdiff : p4.term η 3 2 - p4.term η 3 1 = r * Real.exp (t - 3 * u / 2) := by
      rw [hM, h31, show expM = (t - 3 * u / 2) + ell by dsimp [expM]; ring,
        show 3 * t - 5 * u / 2 = (t - 3 * u / 2) + (2 * t - u) by ring,
        Real.exp_add _ ell, Real.exp_add _ (2 * t - u), hell_exp]
      ring
    have hdiff_lt : p4.term η 3 2 - p4.term η 3 1 < p4.term η 2 2 := by
      rw [hdiff, hB]
      exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by dsimp [expB]; linarith only [hu, hell])) hr
    have hsubset :
        ({(1, 1), (2, 2), (2, 1), (3, 2), (3, 1)} : Finset (Fin 4 × Fin 4)) ⊂ Finset.univ :=
      Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, by decide⟩
    have hsum : p4.term η 1 1 + p4.term η 2 2 + p4.term η 2 1 +
        p4.term η 3 2 + p4.term η 3 1 < p4.denom η := by
      simpa [Finset.sum_insert, add_assoc] using p4.sum_terms_lt_denom η hsubset
    linarith only [hmax', hdouble, hdiff_lt, hsum, p4.term_pos η 2 2]

end OER
end UnicyclicECatParams

end
end Conjectures.ElectrocatalysisGlobalLimits
