import Conjectures.FancherHorowitz.Defs
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace FancherHorowitz

variable {N : ℕ} {G : Fin N → Fin N → Prop} [DecidableRel G]
variable {W : Fin N → Fin N → ℝ}

theorem F_vec_eq_avg_G (d : Fin N × Fin N → ℝ) (r : Fin N) :
    F_vec G W d r =
      (∑ T : RootedTree G r, treeWeight W T *
        (∑ e, (if T.usesEdge e then (1 : ℝ) else 0) * d e)) / treeSum G W r := by
  unfold F_vec P_mat
  simp only [div_mul_eq_mul_div, Finset.sum_mul, ← Finset.sum_div, Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro T _
  apply Finset.sum_congr rfl
  intro e _
  cases T.usesEdge e <;> simp

theorem sum_steadyState_eq_one [NeZero N] (hW : ∀ r, 0 < treeSum G W r) :
    (∑ r, steadyState G W r) = 1 := by
  have hpos : 0 < ∑ r, treeSum G W r :=
    Finset.sum_pos (fun r _ => hW r) ⟨0, Finset.mem_univ 0⟩
  simpa only [steadyState, ← Finset.sum_div] using div_self hpos.ne'

private theorem center_mixture (π : Fin N → ℝ) (θ : TreeFamily G → ℝ)
    (H : TreeFamily G → Fin N → ℝ) (r : Fin N) :
    (∑ σ, θ σ * H σ r) - (∑ k, π k * ∑ σ, θ σ * H σ k) =
      ∑ σ, θ σ * (H σ r - ∑ k, π k * H σ k) := by
  simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro σ _
  apply Finset.sum_congr rfl
  intro k _
  ring

private theorem difference_of_centered_mixture (θ : TreeFamily G → ℝ)
    (d : Fin N × Fin N → ℝ)
    (h : ∀ r, logResponse G W d r =
      ∑ σ, θ σ * (G_factor d σ r - ∑ k, steadyState G W k * G_factor d σ k))
    (r b : Fin N) :
    F_vec G W d r - F_vec G W d b =
      ∑ σ, θ σ * G_factor d σ r - ∑ σ, θ σ * G_factor d σ b := by
  have hr := h r
  have hb := h b
  rw [logResponse, ← center_mixture] at hr hb
  linarith only [hr, hb]

/-- Testing the centered identity on the indicator of an edge recovers its
uncentered column by using the edge's source as the reference root. -/
theorem conjectureA_iff_conjectureB (_hW : ∀ r, 0 < treeSum G W r) :
    ConjectureA G W ↔ ConjectureB G W := by
  constructor
  · rintro ⟨θ, hθ, hP⟩
    refine ⟨θ, hθ, fun d r => ?_⟩
    have hF (k : Fin N) : F_vec G W d k = ∑ σ, θ σ * G_factor d σ k := by
      simp only [F_vec, G_factor, hP, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro σ _
      apply Finset.sum_congr rfl
      intro e _
      ring
    simpa only [logResponse, hF] using
      center_mixture (steadyState G W) θ (G_factor d) r
  · rintro ⟨θ, hθ, hB⟩
    refine ⟨θ, hθ, fun r e => ?_⟩
    let d : Fin N × Fin N → ℝ := fun f => if f = e then 1 else 0
    have h := difference_of_centered_mixture θ d (hB d) r e.1
    have hF (k : Fin N) : F_vec G W d k = P_mat G W k e := by
      simp [F_vec, d, mul_ite]
    have hG (σ : TreeFamily G) (k : Fin N) : G_factor d σ k = M_mat σ k e := by
      simp [G_factor, d, mul_ite]
    have hP : P_mat G W e.1 e = 0 := by
      rcases e with ⟨u, v⟩
      simp [P_mat]
    have hM (σ : TreeFamily G) : M_mat σ e.1 e = 0 := by
      rcases e with ⟨u, v⟩
      simp [M_mat]
    simpa only [hF, hG, hP, hM, mul_zero, Finset.sum_const_zero, sub_zero] using h

/-- For a fixed perturbation, membership in the centered hull can be tested
by differences from a reference root. -/
theorem conjectureC_iff_diff [NeZero N] (hW : ∀ r, 0 < treeSum G W r)
    (d : Fin N × Fin N → ℝ) :
    ConjectureC G W d ↔ ∃ θ : TreeFamily G → ℝ, UniqueWeights G θ ∧
      ∀ r, F_vec G W d r - F_vec G W d 0 =
        ∑ σ, θ σ * (G_factor d σ r - G_factor d σ 0) := by
  constructor
  · rintro ⟨θ, hθ, h⟩
    refine ⟨θ, hθ, fun r => ?_⟩
    simpa only [mul_sub, Finset.sum_sub_distrib] using
      difference_of_centered_mixture θ d h r 0
  · rintro ⟨θ, hθ, h⟩
    refine ⟨θ, hθ, fun r => ?_⟩
    let a := F_vec G W d 0 - ∑ σ, θ σ * G_factor d σ 0
    have hF (k : Fin N) : F_vec G W d k = (∑ σ, θ σ * G_factor d σ k) + a := by
      have hk := h k
      simp only [mul_sub, Finset.sum_sub_distrib] at hk
      dsimp only [a]
      linarith only [hk]
    rw [logResponse, ← center_mixture]
    simp only [hF, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul _ _ a,
      sum_steadyState_eq_one hW, one_mul, add_sub_add_right_eq_sub]

/-- Equation (8), with both extrema attained by uniquely constructable families. -/
theorem conjectureC_implies_observable_bound {d : Fin N × Fin N → ℝ}
    (hC : ConjectureC G W d) (Q : Fin N → ℝ) :
    ∃ lo hi : TreeFamily G,
      IsUniquelyConstructable G lo ∧ IsUniquelyConstructable G hi ∧
      (∀ σ, IsUniquelyConstructable G σ →
        covariance (steadyState G W) Q (G_factor d lo) ≤
          covariance (steadyState G W) Q (G_factor d σ) ∧
        covariance (steadyState G W) Q (G_factor d σ) ≤
          covariance (steadyState G W) Q (G_factor d hi)) ∧
      covariance (steadyState G W) Q (G_factor d lo) ≤
        (∑ r, steadyState G W r * Q r * logResponse G W d r) ∧
      (∑ r, steadyState G W r * Q r * logResponse G W d r) ≤
        covariance (steadyState G W) Q (G_factor d hi) := by
  classical
  obtain ⟨θ, ⟨hθ_nonneg, hθ_support, hθ_sum⟩, hresponse⟩ := hC
  let cov (σ : TreeFamily G) := covariance (steadyState G W) Q (G_factor d σ)
  let s := Finset.univ.filter (IsUniquelyConstructable G)
  have hmem (σ : TreeFamily G) : σ ∈ s ↔ IsUniquelyConstructable G σ := by simp [s]
  have hs : s.Nonempty := by
    by_contra hempty
    have hzero (σ : TreeFamily G) : θ σ = 0 :=
      hθ_support σ (fun hσ => hempty ⟨σ, (hmem σ).mpr hσ⟩)
    simp [hzero] at hθ_sum
  obtain ⟨lo, hlo, hmin⟩ := s.exists_min_image cov hs
  obtain ⟨hi, hhi, hmax⟩ := s.exists_max_image cov hs
  refine ⟨lo, hi, (hmem lo).mp hlo, (hmem hi).mp hhi,
    fun σ hσ => ⟨hmin σ ((hmem σ).mpr hσ), hmax σ ((hmem σ).mpr hσ)⟩, ?_⟩
  have hEq : (∑ r, steadyState G W r * Q r * logResponse G W d r) =
      ∑ σ, θ σ * cov σ := by
    simp only [cov, covariance, hresponse, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro σ _
    apply Finset.sum_congr rfl
    intro r _
    ring
  have hconst (σ : TreeFamily G) : (∑ τ, θ τ * cov σ) = cov σ := by
    rw [← Finset.sum_mul, hθ_sum, one_mul]
  change cov lo ≤ _ ∧ _ ≤ cov hi
  rw [hEq]
  constructor
  · rw [← hconst lo]
    apply Finset.sum_le_sum
    intro σ _
    by_cases hσ : IsUniquelyConstructable G σ
    · exact mul_le_mul_of_nonneg_left (hmin σ ((hmem σ).mpr hσ)) (hθ_nonneg σ)
    · simp [hθ_support σ hσ]
  · rw [← hconst hi]
    apply Finset.sum_le_sum
    intro σ _
    by_cases hσ : IsUniquelyConstructable G σ
    · exact mul_le_mul_of_nonneg_left (hmax σ ((hmem σ).mpr hσ)) (hθ_nonneg σ)
    · simp [hθ_support σ hσ]

end FancherHorowitz
