import Conjectures.FancherHorowitz.Q3Erratum

open scoped BigOperators

namespace FancherHorowitz

noncomputable section

/-- Enhance the directed Gray cycle and leave the other rates at one. -/
def W_base (M : ℝ) (u v : Fin 8) : ℝ := if v = grayNext u then M else 1

private theorem W_base_pos {M : ℝ} (hM : 1 ≤ M) (u v : Fin 8) : 0 < W_base M u v := by
  unfold W_base
  split <;> linarith

private theorem treeWeight_base_gray (M : ℝ) (r : Fin 8) :
    treeWeight (W_base M) (alphaGray r) = M ^ 7 := by
  calc
    _ = ∏ _v ∈ Finset.univ.erase r, M := Finset.prod_congr rfl fun v hv => by
      simp [W_base, alphaGray, (Finset.mem_erase.mp hv).1]
    _ = _ := by simp

private theorem parent_restrict_injective (r : Fin 8) :
    Function.Injective (fun (T : RootedTree Q3 r) (v : {v : Fin 8 // v ≠ r}) => T.parent v) := by
  intro T S h
  apply RootedTree.ext
  funext v
  by_cases hv : v = r
  · subst v
    exact T.root_fixed.trans S.root_fixed.symm
  · exact congrFun h ⟨v, hv⟩

private theorem treeWeight_base_other {M : ℝ} (hM : 1 ≤ M) {r : Fin 8}
    (T : RootedTree Q3 r) (hT : T ≠ alphaGray r) : treeWeight (W_base M) T ≤ M ^ 6 := by
  have hdiff : ∃ v, v ≠ r ∧ T.parent v ≠ grayNext v := by
    by_contra! h
    apply hT
    apply parent_restrict_injective r
    funext v
    simpa [alphaGray, v.property] using h v v.property
  obtain ⟨v, hv, hparent⟩ := hdiff
  let s := (Finset.univ : Finset (Fin 8)).erase r
  have hvs : v ∈ s := Finset.mem_erase.mpr ⟨hv, Finset.mem_univ _⟩
  have hcard : (s.erase v).card = 6 := by
    rw [Finset.card_erase_of_mem hvs]
    simp [s]
  change (∏ u ∈ s, W_base M u (T.parent u)) ≤ M ^ 6
  rw [← Finset.prod_erase_mul s _ hvs, show W_base M v (T.parent v) = 1 by
    simp [W_base, hparent], mul_one, ← hcard, ← Finset.prod_const]
  exact Finset.prod_le_prod₀ (fun u _ => (W_base_pos hM u _).le) fun u _ => by
    unfold W_base
    split
    · exact le_rfl
    · exact hM

private theorem card_rootedTree_Q3_le (r : Fin 8) : Fintype.card (RootedTree Q3 r) ≤ 8 ^ 7 := by
  simpa [Fintype.card_fun, Fintype.card_subtype, Finset.filter_ne'] using
    Fintype.card_le_of_injective _ (parent_restrict_injective r)

private theorem treeWeight_base_pos {M : ℝ} (hM : 1 ≤ M) {r : Fin 8} (T : RootedTree Q3 r) :
    0 < treeWeight (W_base M) T :=
  Finset.prod_pos fun u _ => W_base_pos hM u _

private theorem treeSum_base_sub_gray (M : ℝ) (r : Fin 8) :
    treeSum Q3 (W_base M) r - M ^ 7 =
      ∑ T ∈ Finset.univ.erase (alphaGray r), treeWeight (W_base M) T := by
  rw [treeSum, ← Finset.sum_erase_add _ _ (Finset.mem_univ (alphaGray r)),
    treeWeight_base_gray, add_sub_cancel_right]

private theorem treeSum_base_lower {M : ℝ} (hM : 1 ≤ M) (r : Fin 8) :
    M ^ 7 ≤ treeSum Q3 (W_base M) r := by
  apply sub_nonneg.mp
  rw [treeSum_base_sub_gray]
  exact Finset.sum_nonneg (fun T _ => (treeWeight_base_pos hM T).le)

private theorem treeSum_base_pos {M : ℝ} (hM : 1 ≤ M) (r : Fin 8) :
    0 < treeSum Q3 (W_base M) r :=
  (pow_pos (by linarith : 0 < M) 7).trans_le (treeSum_base_lower hM r)

private theorem sum_other_weights_le {M : ℝ} (hM : 1 ≤ M) (r : Fin 8) :
    (∑ T ∈ Finset.univ.erase (alphaGray r), treeWeight (W_base M) T) ≤ (8 ^ 7 : ℝ) * M ^ 6 := by
  calc
    _ ≤ ∑ _T ∈ Finset.univ.erase (alphaGray r), M ^ 6 :=
      Finset.sum_le_sum fun T hT => treeWeight_base_other hM T (Finset.mem_erase.mp hT).1
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul]
      gcongr
      exact_mod_cast (Finset.card_le_univ _).trans (card_rootedTree_Q3_le r)

private theorem abs_sum_weighted_le {ι : Type*} (s : Finset ι) (w f : ι → ℝ) {B : ℝ}
    (h : ∀ i ∈ s, |f i| ≤ B) : |∑ i ∈ s, w i * f i| ≤ (∑ i ∈ s, |w i|) * B := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun i hi => by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (h i hi) (abs_nonneg _)

private def treeBinding {r : Fin 8} (T : RootedTree Q3 r) : ℝ :=
  ∑ e, (if T.usesEdge e then 1 else 0) * d_bind e

private theorem treeBinding_bounds {r : Fin 8} (T : RootedTree Q3 r) :
    0 ≤ treeBinding T ∧ treeBinding T ≤ 7 := by
  have h : treeBinding T = ∑ v ∈ Finset.univ.erase r, d_bind (v, T.parent v) := by
    rw [treeBinding, Fintype.sum_prod_type, ← Finset.sum_erase_add _ _ (Finset.mem_univ r)]
    simp only [RootedTree.usesEdge_root, Bool.false_eq_true, ↓reduceIte, zero_mul,
      Finset.sum_const_zero, add_zero]
    exact Finset.sum_congr rfl fun v hv => by
      simp [RootedTree.usesEdge, (Finset.mem_erase.mp hv).1, ite_mul]
  rw [h]
  refine ⟨Finset.sum_nonneg (fun v _ => ?_), ?_⟩
  · unfold d_bind
    split <;> norm_num
  · calc
      _ ≤ ∑ _v ∈ Finset.univ.erase r, (1 : ℝ) := Finset.sum_le_sum fun v _ => by
        unfold d_bind
        split <;> norm_num
      _ = _ := by simp

attribute [local irreducible] treeSum

private theorem F_vec_W_base_close {M : ℝ} (hM : 1 ≤ M) (r : Fin 8) :
    |F_vec Q3 (W_base M) d_bind r - G_factor d_bind alphaGray r| ≤ 7 * (8 ^ 7 : ℝ) / M := by
  rw [F_vec_eq_avg_G]
  let S := treeSum Q3 (W_base M) r
  let w := fun T : RootedTree Q3 r => treeWeight (W_base M) T
  let A := treeBinding (alphaGray r)
  change |(∑ T, w T * treeBinding T) / S - A| ≤ _
  have hS : 0 < S := treeSum_base_pos hM r
  rw [div_sub' hS.ne', abs_div, abs_of_pos hS, div_le_iff₀ hS]
  conv_lhs => unfold S treeSum
  change |(∑ T, w T * treeBinding T) - (∑ T, w T) * A| ≤ _
  simp only [Finset.sum_mul, ← Finset.sum_sub_distrib, ← mul_sub]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (alphaGray r))]
  change |(∑ T ∈ Finset.univ.erase (alphaGray r), w T * (treeBinding T - A)) +
    w (alphaGray r) * (A - A)| ≤ _
  rw [sub_self, mul_zero, add_zero]
  calc
    _ ≤ (∑ T ∈ Finset.univ.erase (alphaGray r), |w T|) * 7 :=
      abs_sum_weighted_le _ _ _ fun T _ => by
        have hA := treeBinding_bounds (alphaGray r)
        have hT := treeBinding_bounds T
        exact abs_le.mpr ⟨by linarith only [hA.2, hT.1], by linarith only [hA.1, hT.2]⟩
    _ ≤ ((8 ^ 7 : ℝ) * M ^ 6) * 7 := by
      simp_rw [show ∀ T, |w T| = w T from fun T => abs_of_pos (treeWeight_base_pos hM T)]
      exact mul_le_mul_of_nonneg_right (sum_other_weights_le hM r) (by norm_num)
    _ = (7 * (8 ^ 7 : ℝ) / M) * M ^ 7 := by
      have hM' : M ≠ 0 := by linarith
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (treeSum_base_lower hM r) (by positivity)

/-- Give mass `1/2 - ε` to each extreme vertex and `ε/3` to each other vertex. -/
def π_eps (ε : ℝ) (v : Fin 8) : ℝ := if v = 0 ∨ v = 7 then 1 / 2 - ε else ε / 3

private theorem π_eps_pos {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 2) (v : Fin 8) :
    0 < π_eps ε v := by
  unfold π_eps
  split <;> linarith

private theorem sum_π_eps (ε : ℝ) : (∑ v, π_eps ε v) = 1 := by
  let s : Finset (Fin 8) := {0, 7}
  have hs : s.card = 2 := by decide
  have hcs : sᶜ.card = 6 := by rw [Finset.card_compl, hs]; rfl
  have hv (v : Fin 8) : (v = 0 ∨ v = 7) ↔ v ∈ s := by simp [s]
  simp only [π_eps, hv, Finset.sum_ite, Finset.filter_mem_eq_inter, Finset.univ_inter,
    Finset.filter_notMem_eq_sdiff, ← Finset.compl_eq_univ_sdiff, Finset.sum_const, nsmul_eq_mul, hs, hcs]
  push_cast
  ring

private theorem π_eps_close {ε : ℝ} (hε : 0 ≤ ε) (v : Fin 8) :
    |π_eps ε v - π_two v| ≤ ε := by
  by_cases hv : v = 0 ∨ v = 7
  · simp [π_eps, π_two, hv, abs_of_nonneg hε]
  · exact abs_le.mpr ⟨by simp [π_eps, π_two, hv]; linarith, by simp [π_eps, π_two, hv]; linarith⟩

def τ (M ε : ℝ) (u : Fin 8) : ℝ := π_eps ε u / treeSum Q3 (W_base M) u

def W_rescaled (M ε : ℝ) (u v : Fin 8) : ℝ := (τ M ε u)⁻¹ * W_base M u v

private theorem τ_pos {M ε : ℝ} (hM : 1 ≤ M) (hε : 0 < ε) (hε' : ε < 1 / 2) (u : Fin 8) :
    0 < τ M ε u :=
  div_pos (π_eps_pos hε hε' u) (treeSum_base_pos hM u)

private theorem treeWeight_W_rescaled (M ε : ℝ) {r : Fin 8} (T : RootedTree Q3 r) :
    treeWeight (W_rescaled M ε) T =
      (∏ u ∈ Finset.univ.erase r, (τ M ε u)⁻¹) * treeWeight (W_base M) T := by
  simp [treeWeight, W_rescaled, Finset.prod_mul_distrib]

private theorem treeSum_W_rescaled_factor (M ε : ℝ) (r : Fin 8) :
    treeSum Q3 (W_rescaled M ε) r =
      (∏ u ∈ Finset.univ.erase r, (τ M ε u)⁻¹) * treeSum Q3 (W_base M) r := by
  simp only [treeSum, treeWeight_W_rescaled, Finset.mul_sum]

private theorem treeSum_W_rescaled_eq {M ε : ℝ} (hM : 1 ≤ M) (hε : 0 < ε) (hε' : ε < 1 / 2)
    (r : Fin 8) : treeSum Q3 (W_rescaled M ε) r = (∏ u, (τ M ε u)⁻¹) * π_eps ε r := by
  rw [treeSum_W_rescaled_factor, ← Finset.prod_erase_mul _ _ (Finset.mem_univ r), mul_assoc]
  congr 1
  unfold τ
  field_simp [(π_eps_pos hε hε' r).ne', (treeSum_base_pos hM r).ne']

theorem steadyState_W_rescaled_eq {M ε : ℝ} (hM : 1 ≤ M) (hε : 0 < ε) (hε' : ε < 1 / 2) :
    steadyState Q3 (W_rescaled M ε) = π_eps ε := by
  have hprod : 0 < ∏ u, (τ M ε u)⁻¹ := Finset.prod_pos fun u _ => inv_pos.mpr (τ_pos hM hε hε' u)
  funext r
  simp only [steadyState, treeSum_W_rescaled_eq hM hε hε', ← Finset.mul_sum, sum_π_eps, mul_one]
  exact mul_div_cancel_left₀ _ hprod.ne'

private theorem P_mat_W_rescaled_eq {M ε : ℝ} (hM : 1 ≤ M) (hε : 0 < ε) (hε' : ε < 1 / 2) :
    P_mat Q3 (W_rescaled M ε) = P_mat Q3 (W_base M) := by
  funext r e
  rw [P_mat, treeSum_W_rescaled_factor, P_mat]
  let c := ∏ u ∈ Finset.univ.erase r, (τ M ε u)⁻¹
  have h (T : RootedTree Q3 r) :
      (if T.usesEdge e then treeWeight (W_rescaled M ε) T else 0) =
        c * (if T.usesEdge e then treeWeight (W_base M) T else 0) := by
    split <;> simp [*, c, treeWeight_W_rescaled]
  simp only [h, ← Finset.mul_sum]
  exact mul_div_mul_left _ _ (Finset.prod_pos fun u _ => inv_pos.mpr (τ_pos hM hε hε' u)).ne'

theorem F_vec_W_rescaled_close {M ε : ℝ} (hM : 1 ≤ M) (hε : 0 < ε) (hε' : ε < 1 / 2)
    (r : Fin 8) :
    |F_vec Q3 (W_rescaled M ε) d_bind r - G_factor d_bind alphaGray r| ≤ 7 * (8 ^ 7 : ℝ) / M := by
  simpa only [F_vec, P_mat_W_rescaled_eq hM hε hε'] using F_vec_W_base_close hM r

/-- Sensitivity of the steady-state mean of an observable. -/
def obsResponse {N : ℕ} (G : Fin N → Fin N → Prop) [DecidableRel G]
    (W : Fin N → Fin N → ℝ) (d : Fin N × Fin N → ℝ) (Q : Fin N → ℝ) : ℝ :=
  ∑ r, steadyState G W r * Q r * logResponse G W d r

private theorem abs_Q_bound_le_one (v : Fin 8) : |Q_bound v| ≤ 1 := by
  fin_cases v <;> norm_num [Q_bound, popcount3]

private theorem covariance_eq_moments {N : ℕ} (π Q H : Fin N → ℝ) :
    covariance π Q H = (∑ v, π v * Q v * H v) -
      (∑ v, π v * Q v) * (∑ v, π v * H v) := by
  simp only [covariance, mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]

private theorem abs_mean_le (π f : Fin 8 → ℝ) (hπ : ∀ v, 0 ≤ π v) (hm : ∑ v, π v = 1)
    {B : ℝ} (hf : ∀ v, |f v| ≤ B) : |∑ v, π v * f v| ≤ B := by
  simpa only [abs_of_nonneg (hπ _), hm, one_mul] using
    (abs_sum_weighted_le Finset.univ π f fun v _ => hf v)

private theorem abs_Q_mul_le {h B : ℝ} (v : Fin 8) (hb : |h| ≤ B) : |Q_bound v * h| ≤ B := by
  rw [abs_mul]
  exact (mul_le_mul_of_nonneg_right (abs_Q_bound_le_one v) (abs_nonneg h)).trans (by simpa using hb)

private theorem covariance_factor_close (π F H : Fin 8 → ℝ)
    (hπ : ∀ v, 0 ≤ π v) (hm : ∑ v, π v = 1) {B : ℝ} (hf : ∀ v, |F v - H v| ≤ B) :
    |covariance π Q_bound F - covariance π Q_bound H| ≤ 2 * B := by
  have h :
      covariance π Q_bound F - covariance π Q_bound H =
        (∑ v, π v * (Q_bound v * (F v - H v))) -
          (∑ v, π v * Q_bound v) * (∑ v, π v * (F v - H v)) := by
    simp only [covariance_eq_moments, mul_sub, Finset.sum_sub_distrib, ← mul_assoc]
    ring
  rw [h]
  refine (abs_sub_le _ (0 : ℝ) _).trans ?_
  have h₁ := abs_mean_le π _ hπ hm fun v => abs_Q_mul_le v (hf v)
  have h₂ := abs_mean_le π _ hπ hm hf
  have hQ := abs_mean_le π Q_bound hπ hm abs_Q_bound_le_one
  simp only [sub_zero, zero_sub, abs_neg, abs_mul]
  have hprod := mul_le_mul hQ h₂ (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
  linarith

private theorem abs_mean_π_eps_sub_le {ε : ℝ} (hε : 0 ≤ ε) (f : Fin 8 → ℝ)
    {B : ℝ} (hB : 0 ≤ B) (hf : ∀ v, |f v| ≤ B) :
    |(∑ v, π_eps ε v * f v) - ∑ v, π_two v * f v| ≤ 8 * ε * B := by
  simp only [← Finset.sum_sub_distrib, ← sub_mul]
  refine (abs_sum_weighted_le _ _ _ fun v _ => hf v).trans ?_
  apply mul_le_mul_of_nonneg_right _ hB
  calc
    _ ≤ ∑ _v : Fin 8, ε := Finset.sum_le_sum fun v _ => π_eps_close hε v
    _ = _ := by simp

private theorem covariance_π_eps_close {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 2) :
    |covariance (π_eps ε) Q_bound (G_factor d_bind alphaGray) - 1 / 4| ≤ 168 * ε := by
  let H := G_factor d_bind alphaGray
  have hH (v : Fin 8) : |H v| ≤ 7 := by
    change |treeBinding (alphaGray v)| ≤ 7
    exact (abs_of_nonneg (treeBinding_bounds (alphaGray v)).1).le.trans (treeBinding_bounds _).2
  have hm : (∑ v, π_two v) = 1 := by simpa [π_eps, π_two] using sum_π_eps 0
  let m := ∑ v, π_two v * H v
  have hm7 : |m| ≤ 7 :=
    abs_mean_le π_two H (fun v => by unfold π_two; split <;> norm_num) hm hH
  have hQ := abs_mean_le (π_eps ε) Q_bound (fun v => (π_eps_pos hε hε' v).le)
    (sum_π_eps ε) abs_Q_bound_le_one
  have hF := abs_mean_π_eps_sub_le hε.le H (by norm_num) hH
  have hQF := abs_mean_π_eps_sub_le hε.le (fun v => Q_bound v * (H v - m))
    (B := 14) (by norm_num) fun v => abs_Q_mul_le v (by
      have ht : |H v - m| ≤ |H v| + |m| := by simpa using abs_sub_le (H v) 0 m
      linarith only [ht, hH v, hm7])
  have hquarter : covariance π_two Q_bound H = 1 / 4 := by
    rw [covariance_eq_moments, cov_Q_bound_alphaGray_eq_quarter]
  have h :
      covariance (π_eps ε) Q_bound H - covariance π_two Q_bound H =
        ((∑ v, π_eps ε v * (Q_bound v * (H v - m))) -
          ∑ v, π_two v * (Q_bound v * (H v - m))) -
        (∑ v, π_eps ε v * Q_bound v) * ((∑ v, π_eps ε v * H v) - m) := by
    simp only [covariance_eq_moments, m, mul_sub, Finset.sum_sub_distrib, ← mul_assoc, ← Finset.sum_mul]
    ring
  change |covariance (π_eps ε) Q_bound H - 1 / 4| ≤ _
  rw [← hquarter, h]
  refine (abs_sub_le _ (0 : ℝ) _).trans ?_
  simp only [sub_zero, zero_sub, abs_neg, abs_mul]
  have hp := mul_le_mul hQ hF (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
  linarith only [hQF, hp]

attribute [local irreducible] covariance F_vec G_factor

theorem q3_finite_rate_sensitivity_approx_quarter :
    ∀ δ > 0, ∀ ε₀ > 0, ∃ W : Fin 8 → Fin 8 → ℝ,
      (∀ u v, Q3 u v → 0 < W u v) ∧ (∀ r, 0 < treeSum Q3 W r) ∧
      (∀ r, |steadyState Q3 W r - π_two r| < ε₀) ∧
      |obsResponse Q3 W d_bind Q_bound - 1 / 4| < δ := by
  intro δ hδ ε₀ hε₀
  let ε := min (1 / 4 : ℝ) (min (ε₀ / 2) (δ / 672))
  have hε : 0 < ε := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hε' : ε < 1 / 2 := (min_le_left _ _).trans_lt (by norm_num)
  let K : ℝ := 7 * 8 ^ 7
  let M := max 2 (4 * K / δ)
  have hM : 1 ≤ M := (by norm_num : (1 : ℝ) ≤ 2).trans (le_max_left _ _)
  have hM' : 0 < M := by linarith
  have hbound : 2 * (K / M) ≤ δ / 2 := by
    have h : 4 * K ≤ M * δ := (div_le_iff₀ hδ).mp (le_max_right 2 (4 * K / δ))
    rw [← mul_div_assoc, div_le_iff₀ hM']
    nlinarith only [h]
  refine ⟨W_rescaled M ε, fun u v _ => mul_pos (inv_pos.mpr (τ_pos hM hε hε' u))
    (W_base_pos hM u v), fun r => ?_, fun r => ?_, ?_⟩
  · rw [treeSum_W_rescaled_eq hM hε hε']
    exact mul_pos (Finset.prod_pos fun u _ => inv_pos.mpr (τ_pos hM hε hε' u)) (π_eps_pos hε hε' r)
  · rw [steadyState_W_rescaled_eq hM hε hε']
    exact (π_eps_close hε.le r).trans_lt
      (((min_le_right _ _).trans (min_le_left _ _)).trans_lt (by linarith))
  · simp only [obsResponse, logResponse]
    rw [← covariance]
    rw [steadyState_W_rescaled_eq hM hε hε']
    refine (abs_sub_le _ (covariance (π_eps ε) Q_bound (G_factor d_bind alphaGray)) _).trans_lt ?_
    have hf := covariance_factor_close (π_eps ε) _ _ (fun v => (π_eps_pos hε hε' v).le) (B := K / M)
      (sum_π_eps ε) (F_vec_W_rescaled_close hM hε hε')
    have hp := covariance_π_eps_close hε hε'
    have he : ε ≤ δ / 672 := (min_le_right _ _).trans (min_le_right _ _)
    linarith only [hf, hp, hbound, he, hδ]

attribute [local irreducible] obsResponse

theorem q3_finite_rate_refutes_three_quarters :
    ∀ ε₀ > 0, ∃ W : Fin 8 → Fin 8 → ℝ,
      (∀ u v, Q3 u v → 0 < W u v) ∧ (∀ r, 0 < treeSum Q3 W r) ∧
      (∀ r, |steadyState Q3 W r - π_two r| < ε₀) ∧ obsResponse Q3 W d_bind Q_bound < 3 / 4 := by
  intro ε₀ hε₀
  obtain ⟨W, hW, hsum, hπ, hobs⟩ :=
    q3_finite_rate_sensitivity_approx_quarter (1 / 2) (by norm_num) ε₀ hε₀
  exact ⟨W, hW, hsum, hπ, by linarith only [(abs_lt.mp hobs).2]⟩

end

end FancherHorowitz
