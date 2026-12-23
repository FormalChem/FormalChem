import Chemlib.Dynamics.ScalarFlows
import Chemlib.Kinetics.RelaxationStability
import Mathlib.Analysis.SpecialFunctions.Sigmoid
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic.NormNum.RealSqrt

/-!
# Autocatalysis, bistability and ignition–extinction hysteresis

In a closed batch, conversion of substrate to autocatalyst conserves their sum.
In a well-mixed isothermal flow reactor, time is scaled to give the cubic loss
coefficient one. The feed curve is the feed required to sustain a concentration.
The two quasistatic sweeps follow attracting equilibria up to their folds.
Under the two-fold assumption `3 * loss < gain²`, both jumps occur at strictly
positive feeds exactly when `gain² < 4 * loss`. At equality extinction occurs
at zero feed. When `4 * loss < gain²`, the extinction threshold is negative
and the decreasing sweep never reaches it at nonnegative feed.

Reference: Epstein and Pojman, *An Introduction to Nonlinear Chemical Dynamics*,
chapter 5 (1998).

## ModelAssumptions

- **Dimensions and positivity**: Closed-batch autocatalytic rate constant `rate` (`concentration⁻¹·s⁻¹`, `rate_pos : 0 < rate`), conserved batch total concentration `total` (concentration units, e.g., `mol·L⁻¹`, `total_pos : 0 < total`), and scaled flow-reactor quadratic gain `gain` (`gain_pos : 0 < gain`) and linear loss `loss` (`loss_pos : 0 < loss`) in dimensionless time and concentration coordinates where the cubic loss coefficient is unity, subject to the strict two-fold bistability condition `bistable : 3 * loss < gain ^ 2`.
- **Model choices**: Models an isothermal closed batch with conserved sum `a + b = total` and logistic second-order autocatalysis (`product`, `batch_balance`) alongside a well-mixed isothermal flow reactor reduced to the scalar cubic field `field M μ x = μ - x * (x * (x - gain) + loss)` with quasistatic fold-jumping continuation sweeps (`upward`, `downward`). Non-isothermal feedback, spatial heterogeneity, oscillatory coupling, and finite sweep-rate lag are excluded.
- **Validity window**: Batch conversion spans `0 < product M τ t < total` with a unique inflection point at `product M τ t = total / 2` (`product_bounds`, `product_inflection`, `product_sigmoidal`). Flow-reactor bistability holds on the open feed interval `extinction M < μ < ignition M` of width `4 * radius M ^ 3` (`hysteresis_width`, `three_steady_states`, `three_steady_states_stability`, `basin_convergence`); since `extinction M < ignition M`, both fold thresholds lie at strictly positive feed if and only if `gain ^ 2 < 4 * loss` (`extinction_pos_iff`, `hysteresis_width`, i.e., dimensionless ratio `3 < gain ^ 2 / loss < 4`, giving `positive_feed_hysteresis`).
- **Failure modes**: Violating `bistable` (`gain ^ 2 ≤ 3 * loss`) collapses `radius M` to `0` (via `Real.sqrt` on nonpositive arguments) and eliminates the distinct simple folds (`fold_order`, `hysteresis_width`, `three_steady_states`, `ignition_jump`, `extinction_jump`). Within `bistable`, violating `gain ^ 2 < 4 * loss` yields `extinction M ≤ 0` (`extinction_eq_zero_iff`, `extinction_neg_iff`), so `positive_feed_hysteresis` no longer applies and a decreasing sweep over positive feeds does not reach extinction (boundary witness `exampleModel`, `example_folds`), while strictly outside the closed interval `[extinction M, ignition M]` (`μ < extinction M ∨ ignition M < μ`) the three-root theorems do not apply and a unique equilibrium exists instead (`unique_steady_state`; at the two fold endpoints `μ = extinction M` and `μ = ignition M`, `fold_factorizations` yields a double root at the fold together with a second distinct simple root). Although every general theorem in the module takes `M : ModelAssumptions` as a bundle, the batch logistic theorems (`product_hasDerivAt`, `product_bounds`, `product_initial`, `batch_balance`, `product_limits`, `product_strictMono`, `product_inflection`, `product_sigmoidal`) depend mathematically only on `rate_pos` and `total_pos`, and all general cubic/hysteresis theorems except `positive_feed_hysteresis` (`field_hasDerivAt`, `stationary_slopes`, `fold_factorizations`, `extinction_pos_iff`, `extinction_eq_zero_iff`, `extinction_neg_iff`, `positive_steady_state`, `branch_monotonicity`, `branch_separation`, `three_steady_states`, `unique_steady_state`, `steady_state_linearization`, `stability_signs`, `stability_of_equilibrium`, `sweep_equilibria`, `sweep_separation`, `branches_continuous`, `ignition_jump`, `extinction_jump`) remain valid even when `extinction M ≤ 0`.
- **Prerequisite structure**: `ModelAssumptions` (9 local fields; no parent).
-/

noncomputable section

namespace FormalChem.Kinetics.Autocatalysis

open Set Filter Topology
open scoped Asymptotics

/-- Batch rate and total concentration, and flow-reactor quadratic gain and
first-order loss coefficients. The strict discriminant gives two simple folds. -/
structure ModelAssumptions where
  rate : ℝ
  total : ℝ
  gain : ℝ
  loss : ℝ
  rate_pos : 0 < rate
  total_pos : 0 < total
  gain_pos : 0 < gain
  loss_pos : 0 < loss
  bistable : 3 * loss < gain ^ 2

variable (M : ModelAssumptions)

/-- Product concentration with half-conversion time τ. -/
def product (τ t : ℝ) : ℝ := M.total * Real.sigmoid (M.rate * M.total * (t - τ))

theorem product_hasDerivAt (τ t : ℝ) :
    HasDerivAt (product M τ) (M.rate * product M τ t * (M.total - product M τ t)) t := by
  apply (((Real.hasDerivAt_sigmoid _).comp t
    (((hasDerivAt_id t).sub_const τ).const_mul (M.rate * M.total))).const_mul M.total).congr_deriv
  simp [product]
  ring

theorem product_bounds (τ t : ℝ) : 0 < product M τ t ∧ product M τ t < M.total :=
  ⟨mul_pos M.total_pos (Real.sigmoid_pos _),
    mul_lt_of_lt_one_right M.total_pos (Real.sigmoid_lt_one _)⟩

/-- Half-conversion time for any prescribed positive, sub-saturation initial product. -/
theorem product_initial {b : ℝ} (hb : 0 < b) (hS : b < M.total) :
    product M (Real.log ((M.total - b) / b) / (M.rate * M.total)) 0 = b := by
  have hk := (mul_pos M.rate_pos M.total_pos).ne'
  simp only [product, Real.sigmoid_def, zero_sub, mul_neg, neg_neg, mul_div_cancel₀ _ hk,
    Real.exp_log (div_pos (sub_pos.mpr hS) hb)]
  field_simp [hb.ne', M.total_pos.ne']
  ring

/-- Together with the remaining substrate, the explicit solution solves both
mass-action equations and conserves the initial total. -/
theorem batch_balance (τ t : ℝ) :
    let b := product M τ
    let a := fun s => M.total - b s
    a t + b t = M.total ∧ HasDerivAt a (-(M.rate * a t * b t)) t ∧
      HasDerivAt b (M.rate * a t * b t) t := by
  dsimp only
  have h := product_hasDerivAt M τ t
  exact ⟨sub_add_cancel _ _, ((hasDerivAt_const t M.total).sub h).congr_deriv (by ring),
    h.congr_deriv (by ring)⟩

theorem product_limits (τ : ℝ) :
    Tendsto (product M τ) atBot (𝓝 0) ∧ Tendsto (product M τ) atTop (𝓝 M.total) := by
  unfold product
  have hp := mul_pos M.rate_pos M.total_pos
  constructor
  · simpa [product, sub_eq_add_neg, Function.comp_def] using
      ((Real.tendsto_sigmoid_atBot.comp ((tendsto_atBot_add_const_right atBot (-τ)
        tendsto_id).const_mul_atBot hp)).const_mul M.total)
  · simpa [product, sub_eq_add_neg, Function.comp_def] using
      ((Real.tendsto_sigmoid_atTop.comp ((tendsto_atTop_add_const_right atTop (-τ)
        tendsto_id).const_mul_atTop hp)).const_mul M.total)

private theorem batch_speed_pos (τ t : ℝ) :
    0 < M.rate * product M τ t * (M.total - product M τ t) := by
  obtain ⟨h, h'⟩ := product_bounds M τ t
  exact mul_pos (mul_pos M.rate_pos h) (sub_pos.mpr h')

theorem product_strictMono (τ : ℝ) : StrictMono (product M τ) :=
  strictMono_of_deriv_pos fun t => (product_hasDerivAt M τ t).deriv ▸ batch_speed_pos M τ t

private theorem acceleration (τ t : ℝ) :
    deriv (deriv (product M τ)) t =
      (M.rate * product M τ t * (M.total - product M τ t)) *
        M.rate * (M.total - 2 * product M τ t) := by
  rw [show deriv (product M τ) = _ from funext (fun s => (product_hasDerivAt M τ s).deriv)]
  have h := product_hasDerivAt M τ t
  exact (((h.const_mul M.rate).fun_mul ((hasDerivAt_const t M.total).sub h)).congr_deriv
    (by dsimp; ring)).deriv

theorem product_inflection (τ t : ℝ) :
    (product M τ t = M.total / 2 ↔ t = τ) ∧
    (deriv (deriv (product M τ)) t = 0 ↔ t = τ) := by
  have half : product M τ τ = M.total / 2 := by simp [product, div_eq_mul_inv]
  have h := (product_strictMono M τ).injective.eq_iff (a := t) (b := τ)
  rw [half] at h
  refine ⟨h, ?_⟩
  rw [acceleration, mul_eq_zero, or_iff_right (mul_pos (batch_speed_pos M τ t) M.rate_pos).ne']
  exact (show M.total - 2 * product M τ t = 0 ↔ product M τ t = M.total / 2 by constructor <;> intro <;> linarith).trans h

theorem product_sigmoidal (τ : ℝ) :
    StrictConvexOn ℝ (Iic τ) (product M τ) ∧ StrictConcaveOn ℝ (Ici τ) (product M τ) := by
  have hc := continuous_iff_continuousAt.mpr (fun t => (product_hasDerivAt M τ t).continuousAt)
  have half := ((product_inflection M τ τ).1).mpr rfl
  constructor
  · apply strictConvexOn_of_deriv2_pos (convex_Iic _) hc.continuousOn
    intro t ht
    rw [interior_Iic] at ht
    have h := product_strictMono M τ ht
    change 0 < deriv (deriv (product M τ)) t
    rw [acceleration]
    exact mul_pos (mul_pos (batch_speed_pos M τ t) M.rate_pos) (by linarith)
  · apply strictConcaveOn_of_deriv2_neg (convex_Ici _) hc.continuousOn
    intro t ht
    rw [interior_Ici] at ht
    have h := product_strictMono M τ ht
    change deriv (deriv (product M τ)) t < 0
    rw [acceleration]
    exact mul_neg_of_pos_of_neg (mul_pos (batch_speed_pos M τ t) M.rate_pos) (by linarith)

/-- Feed required to sustain x, in Horner form. -/
def feed (x : ℝ) : ℝ := x * (x * (x - M.gain) + M.loss)

def field (μ x : ℝ) : ℝ := μ - feed M x

def radius : ℝ := Real.sqrt (M.gain ^ 2 - 3 * M.loss) / 3

def lowerFold : ℝ := M.gain / 3 - radius M

def upperFold : ℝ := M.gain / 3 + radius M

def ignition : ℝ := feed M (lowerFold M)

/-- Feed at the upper concentration fold. It is positive for `gain² < 4 * loss`,
zero at equality, and negative for `4 * loss < gain²`. -/
def extinction : ℝ := feed M (upperFold M)

private theorem radius_pos : 0 < radius M :=
  div_pos (Real.sqrt_pos.mpr (sub_pos.mpr M.bistable)) (by norm_num)

private theorem radius_sq : 9 * radius M ^ 2 = M.gain ^ 2 - 3 * M.loss := by
  unfold radius
  linarith [Real.sq_sqrt (sub_nonneg.mpr M.bistable.le)]

theorem fold_order : 0 < lowerFold M ∧ lowerFold M < upperFold M := by
  have hp := radius_pos M
  have hg := M.gain_pos
  have hl := M.loss_pos
  have hs := radius_sq M
  unfold lowerFold upperFold
  constructor
  · by_contra! hn
    nlinarith [mul_nonneg (show 0 ≤ 3 * radius M - M.gain by linarith)
      (show 0 ≤ 3 * radius M + M.gain by linarith)]
  · linarith

private theorem feed_derivative (x : ℝ) : HasDerivAt (feed M)
    (3 * (x - lowerFold M) * (x - upperFold M)) x := by
  have h := hasDerivAt_id x
  apply (h.fun_mul ((h.fun_mul (h.sub_const M.gain)).add_const M.loss)).congr_deriv
  dsimp [lowerFold, upperFold]
  linear_combination (radius_sq M) / 3

theorem field_hasDerivAt (μ x : ℝ) : HasDerivAt (field M μ)
    (-(3 * (x - lowerFold M) * (x - upperFold M))) x := by
  exact ((hasDerivAt_const x μ).sub (feed_derivative M x)).congr_deriv (by ring)

theorem stationary_slopes (μ x : ℝ) :
    deriv (field M μ) x = 0 ↔ x = lowerFold M ∨ x = upperFold M := by
  simp [(field_hasDerivAt M μ x).deriv, mul_eq_zero, sub_eq_zero]

theorem hysteresis_width :
    ignition M - extinction M = 4 * radius M ^ 3 ∧ extinction M < ignition M := by
  have h : ignition M - extinction M = 4 * radius M ^ 3 := by
    unfold ignition extinction feed lowerFold upperFold
    linear_combination -(2 * radius M / 3) * (radius_sq M)
  exact ⟨h, sub_pos.mp (h ▸ mul_pos (by norm_num) (pow_pos (radius_pos M) 3))⟩

/-- At either threshold the disappearing equilibria form a double root.
The other root is simple since the fold radius is positive. -/
theorem fold_factorizations (x : ℝ) :
    field M (ignition M) x = -(x - lowerFold M)^2 * (x - (M.gain / 3 + 2 * radius M)) ∧
    field M (extinction M) x = -(x - upperFold M)^2 * (x - (M.gain / 3 - 2 * radius M)) := by
  unfold field ignition extinction feed upperFold lowerFold
  constructor
  · linear_combination -(x - (M.gain / 3 - radius M)) / 3 * (radius_sq M)
  · linear_combination -(x - (M.gain / 3 + radius M)) / 3 * (radius_sq M)

/-- At zero concentration the fold factorization gives the extinction feed as
the squared upper fold times the concentration reached after the downward jump. -/
private theorem extinction_factor :
    ∃ k : ℝ, 0 < k ∧ extinction M = k * (4 * M.loss - M.gain ^ 2) := by
  have hu := (fold_order M).1.trans (fold_order M).2
  have hd : 0 < M.gain + 6 * radius M := by linarith [M.gain_pos, radius_pos M]
  refine ⟨upperFold M ^ 2 / (M.gain + 6 * radius M), div_pos (sq_pos_of_pos hu) hd, ?_⟩
  have h := (fold_factorizations M 0).2
  simp only [field, feed, zero_mul, sub_zero, zero_sub, neg_sq, mul_neg, neg_mul, neg_neg] at h
  have hr : (M.gain / 3 - 2 * radius M) * (M.gain + 6 * radius M) =
      4 * M.loss - M.gain ^ 2 := by linear_combination -(4 / 3 : ℝ) * radius_sq M
  rw [h, ← hr, mul_comm (M.gain / 3 - 2 * radius M), ← mul_assoc, div_mul_cancel₀ _ hd.ne']

theorem extinction_pos_iff : 0 < extinction M ↔ M.gain ^ 2 < 4 * M.loss := by
  obtain ⟨k, hk, h⟩ := extinction_factor M
  rw [h, mul_pos_iff_of_pos_left hk, sub_pos]

theorem extinction_eq_zero_iff : extinction M = 0 ↔ M.gain ^ 2 = 4 * M.loss := by
  obtain ⟨k, hk, h⟩ := extinction_factor M
  rw [h, mul_eq_zero, or_iff_right hk.ne', sub_eq_zero, eq_comm]

theorem extinction_neg_iff : extinction M < 0 ↔ 4 * M.loss < M.gain ^ 2 := by
  obtain ⟨k, hk, h⟩ := extinction_factor M
  rw [h, mul_neg_iff, or_iff_left (by simp [hk.not_gt]), and_iff_right hk, sub_neg]

/-- A strictly positive feed admits only positive equilibrium concentrations. -/
theorem positive_steady_state {μ x : ℝ} (hμ : 0 < μ) (hx : field M μ x = 0) : 0 < x := by
  by_contra! hn
  have h := mul_nonpos_of_nonpos_of_nonneg hn (add_pos_of_nonneg_of_pos
    (mul_nonneg_of_nonpos_of_nonpos hn (sub_nonpos.mpr (hn.trans M.gain_pos.le))) M.loss_pos).le
  exact hμ.not_ge ((sub_eq_zero.mp hx).trans_le h)

private theorem feed_continuous : Continuous (feed M) :=
  continuous_iff_continuousAt.mpr fun x => (feed_derivative M x).continuousAt

private theorem feed_low : StrictMonoOn (feed M) (Iic (lowerFold M)) := by
  apply strictMonoOn_of_deriv_pos (convex_Iic _) (feed_continuous M).continuousOn
  intro x hx
  rw [interior_Iic] at hx
  rw [(feed_derivative M x).deriv, mul_assoc]
  exact mul_pos (by norm_num) (mul_pos_of_neg_of_neg (sub_neg.mpr hx)
    (sub_neg.mpr (lt_trans hx (fold_order M).2)))

private theorem feed_middle : StrictAntiOn (feed M) (Icc (lowerFold M) (upperFold M)) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc ..) (feed_continuous M).continuousOn
  intro x hx
  rw [interior_Icc] at hx
  rw [(feed_derivative M x).deriv]
  exact mul_neg_of_pos_of_neg (mul_pos (by norm_num) (sub_pos.mpr hx.1)) (sub_neg.mpr hx.2)

private theorem feed_high : StrictMonoOn (feed M) (Ici (upperFold M)) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici _) (feed_continuous M).continuousOn
  intro x hx
  rw [interior_Ici] at hx
  rw [(feed_derivative M x).deriv]
  exact mul_pos (mul_pos (by norm_num) (sub_pos.mpr (lt_trans (fold_order M).2 hx))) (sub_pos.mpr hx)

private theorem feed_limits : Tendsto (feed M) atBot atBot ∧ Tendsto (feed M) atTop atTop := by
  unfold feed
  constructor
  · simpa [feed, sub_eq_add_neg] using tendsto_id.atBot_mul_atTop₀
      (tendsto_atTop_add_const_right atBot M.loss (tendsto_id.atBot_mul_atBot₀
        (tendsto_atBot_add_const_right atBot (-M.gain) tendsto_id)))
  · simpa [feed, sub_eq_add_neg] using tendsto_id.atTop_mul_atTop₀
      (tendsto_atTop_add_const_right atTop M.loss (tendsto_id.atTop_mul_atTop₀
        (tendsto_atTop_add_const_right atTop (-M.gain) tendsto_id)))

private def lowIso : Iic (lowerFold M) ≃o Iic (ignition M) := by
  let f (x : Iic (lowerFold M)) : Iic (ignition M) :=
    ⟨feed M x, (feed_low M).monotoneOn x.2 self_mem_Iic x.2⟩
  have mono : StrictMono f := fun _ _ h => feed_low M (Subtype.property _) (Subtype.property _) h
  apply mono.orderIsoOfSurjective f
  intro μ
  obtain ⟨x, hx, he⟩ := intermediate_value_Iic (feed_continuous M).continuousOn
    (feed_limits M).1 μ.2
  exact ⟨⟨x, hx⟩, Subtype.ext he⟩

private def highIso : Ici (upperFold M) ≃o Ici (extinction M) := by
  let f (x : Ici (upperFold M)) : Ici (extinction M) :=
    ⟨feed M x, (feed_high M).monotoneOn self_mem_Ici x.2 x.2⟩
  have mono : StrictMono f := fun _ _ h => feed_high M (Subtype.property _) (Subtype.property _) h
  apply mono.orderIsoOfSurjective f
  intro μ
  obtain ⟨x, hx, he⟩ := intermediate_value_Ici (feed_continuous M).continuousOn
    (feed_limits M).2 μ.2
  exact ⟨⟨x, hx⟩, Subtype.ext he⟩

/-- Low-concentration inverse branch, extended by its endpoint above ignition. -/
def low (μ : ℝ) : ℝ := (lowIso M).symm ⟨min μ (ignition M), min_le_right μ (ignition M)⟩

/-- High-concentration inverse branch, extended by its endpoint below extinction. -/
def high (μ : ℝ) : ℝ := (highIso M).symm ⟨max μ (extinction M), le_max_right μ (extinction M)⟩

private theorem low_spec {μ} (h : μ ≤ ignition M) :
    low M μ ≤ lowerFold M ∧ feed M (low M μ) = μ := by
  refine ⟨Subtype.property ((lowIso M).symm _), ?_⟩
  have he := congrArg Subtype.val ((lowIso M).apply_symm_apply
    ⟨min μ (ignition M), min_le_right μ (ignition M)⟩)
  exact he.trans (min_eq_left h)

private theorem high_spec {μ} (h : extinction M ≤ μ) :
    upperFold M ≤ high M μ ∧ feed M (high M μ) = μ := by
  refine ⟨Subtype.property ((highIso M).symm _), ?_⟩
  have he := congrArg Subtype.val ((highIso M).apply_symm_apply
    ⟨max μ (extinction M), le_max_right μ (extinction M)⟩)
  exact he.trans (max_eq_left h)

theorem branch_monotonicity :
    StrictMonoOn (low M) (Iic (ignition M)) ∧ StrictMonoOn (high M) (Ici (extinction M)) := by
  constructor
  · intro a ha b hb hab
    apply ((feed_low M).lt_iff_lt (low_spec M ha).1 (low_spec M hb).1).mp
    simpa only [(low_spec M ha).2, (low_spec M hb).2] using hab
  · intro a ha b hb hab
    apply ((feed_high M).lt_iff_lt (high_spec M ha).1 (high_spec M hb).1).mp
    simpa only [(high_spec M ha).2, (high_spec M hb).2] using hab

private theorem fold_endpoints :
    low M (ignition M) = lowerFold M ∧ high M (extinction M) = upperFold M :=
  ⟨(feed_low M).injOn (low_spec M le_rfl).1 self_mem_Iic (low_spec M le_rfl).2,
    (feed_high M).injOn (high_spec M le_rfl).1 self_mem_Ici (high_spec M le_rfl).2⟩

theorem branch_separation {μ : ℝ} (he : extinction M < μ) (hi : μ < ignition M) :
    low M μ < lowerFold M ∧ lowerFold M < upperFold M ∧ upperFold M < high M μ := by
  rw [← (fold_endpoints M).1, ← (fold_endpoints M).2]
  exact ⟨(branch_monotonicity M).1 hi.le self_mem_Iic hi,
    by simpa only [(fold_endpoints M).1, (fold_endpoints M).2] using (fold_order M).2,
    (branch_monotonicity M).2 self_mem_Ici he.le he⟩

private theorem steady_iff (μ x : ℝ) : field M μ x = 0 ↔ feed M x = μ :=
  sub_eq_zero.trans eq_comm

/-- The complete equilibrium set in the open bistable interval, including the
locations of the three simple roots relative to both folds. -/
theorem three_steady_states {μ : ℝ} (he : extinction M < μ) (hi : μ < ignition M) :
    ∃ m, low M μ < lowerFold M ∧ lowerFold M < m ∧ m < upperFold M ∧
      upperFold M < high M μ ∧ ∀ x, field M μ x = 0 ↔ x = low M μ ∨ x = m ∨ x = high M μ := by
  have ho := (fold_order M).2.le
  obtain ⟨m, hm, hμ⟩ := intermediate_value_Icc' ho (feed_continuous M).continuousOn
    (show μ ∈ Icc (feed M (upperFold M)) (feed M (lowerFold M)) from ⟨he.le, hi.le⟩)
  have hl := low_spec M hi.le
  have hh := high_spec M he.le
  have sep := branch_separation M he hi
  refine ⟨m, sep.1, lt_of_le_of_ne hm.1 ?_, lt_of_le_of_ne hm.2 ?_, sep.2.2, ?_⟩
  · rintro rfl
    exact hi.ne (Eq.symm hμ)
  · rintro rfl
    exact he.ne hμ
  · intro x
    rw [steady_iff]
    constructor
    · intro hx
      by_cases h₁ : x ≤ lowerFold M
      · exact Or.inl ((feed_low M).injOn h₁ hl.1 (hx.trans hl.2.symm))
      by_cases h₂ : upperFold M ≤ x
      · exact Or.inr (Or.inr ((feed_high M).injOn h₂ hh.1 (hx.trans hh.2.symm)))
      exact Or.inr (Or.inl ((feed_middle M).injOn ⟨le_of_not_ge h₁, le_of_not_ge h₂⟩ hm
        (hx.trans hμ.symm)))
    · rintro (rfl | rfl | rfl)
      exacts [hl.2, hμ, hh.2]

theorem unique_steady_state {μ : ℝ} (outside : μ < extinction M ∨ ignition M < μ) :
    ∃! x, field M μ x = 0 := by
  have ho := (fold_order M).2.le
  have width := (hysteresis_width M).2
  simp only [steady_iff]
  rcases outside with he | hi
  · have hl := low_spec M (he.trans width).le
    refine ⟨low M μ, hl.2, fun x hx => ?_⟩
    apply (feed_low M).injOn _ hl.1 (hx.trans hl.2.symm)
    change x ≤ lowerFold M
    by_contra! h
    by_cases hu : upperFold M ≤ x
    · exact he.not_ge (hx ▸ (feed_high M).monotoneOn self_mem_Ici hu hu)
    · exact he.not_ge (hx ▸ (feed_middle M).antitoneOn ⟨le_of_lt h, le_of_not_ge hu⟩
        ⟨ho, le_rfl⟩ (le_of_not_ge hu))
  · have hh := high_spec M (width.trans hi).le
    refine ⟨high M μ, hh.2, fun x hx => ?_⟩
    apply (feed_high M).injOn _ hh.1 (hx.trans hh.2.symm)
    change upperFold M ≤ x
    by_contra! h
    by_cases hl : x ≤ lowerFold M
    · exact hi.not_ge (hx ▸ (feed_low M).monotoneOn hl self_mem_Iic hl)
    · exact hi.not_ge (hx ▸ (feed_middle M).antitoneOn ⟨le_rfl, ho⟩
        ⟨le_of_not_ge hl, le_of_lt h⟩ (le_of_not_ge hl))

/-- The nonlinear remainder at every equilibrium is small relative to the
perturbation, with the scalar Jacobian used in the stability signs below. -/
theorem steady_state_linearization {μ x : ℝ} (hx : field M μ x = 0) :
    (fun h => field M μ (x + h) - deriv (field M μ) x * h) =o[𝓝 0] fun h => h := by
  have hd := field_hasDerivAt M μ x
  simpa [hd.deriv, mul_comm] using
    Chemlib.Kinetics.RelaxationStability.steadyState_linearization hx hd.hasFDerivAt

theorem stability_signs (μ x : ℝ) :
    ((deriv (field M μ) x < 0) ↔ x < lowerFold M ∨ upperFold M < x) ∧
    ((0 < deriv (field M μ) x) ↔ lowerFold M < x ∧ x < upperFold M) := by
  have ho := (fold_order M).2
  rw [(field_hasDerivAt M μ x).deriv]
  simp only [neg_lt_zero, neg_pos, mul_assoc, mul_pos_iff_of_pos_left (by norm_num : (0:ℝ) < 3),
    mul_pos_iff, mul_neg_iff,
    sub_pos, sub_neg]
  grind

open Chemlib.Dynamics ScalarFlows

/-- Nonlinear classification of each hyperbolic equilibrium in the scalar
forward-solution interface. -/
theorem stability_of_equilibrium {μ x : ℝ} (hx : field M μ x = 0) :
    ((x < lowerFold M ∨ upperFold M < x) →
      LocallyAsymptoticallyStableWithin univ (scalarField (field M μ)) (fun _ => x)) ∧
    ((lowerFold M < x ∧ x < upperFold M) → ¬ LyapunovStable (field M μ) x) := by
  have hd := (field_hasDerivAt M μ x).differentiableAt.hasDerivAt
  have hc : Continuous (field M μ) := continuous_iff_continuousAt.mpr
    fun t => (field_hasDerivAt M μ t).continuousAt
  exact ⟨fun h => asymptoticallyStable_of_deriv_neg univ_mem hc.continuousOn hx hd
      ((stability_signs M μ x).1.mpr h),
    fun h => unstable_of_deriv_pos univ_mem hc.continuousOn hx hd ((stability_signs M μ x).2.mpr h)⟩

/-- In the open bistable interval the two outer equilibria attract locally,
and the unique equilibrium between them is Lyapunov unstable. -/
theorem three_steady_states_stability {μ : ℝ} (he : extinction M < μ) (hi : μ < ignition M) :
    ∃ m, low M μ < m ∧ m < high M μ ∧
      (∀ x, field M μ x = 0 ↔ x = low M μ ∨ x = m ∨ x = high M μ) ∧
      LocallyAsymptoticallyStableWithin univ (scalarField (field M μ)) (fun _ => low M μ) ∧
      ¬ LyapunovStable (field M μ) m ∧
      LocallyAsymptoticallyStableWithin univ (scalarField (field M μ)) (fun _ => high M μ) := by
  obtain ⟨m, hl, h₁, h₂, hh, roots⟩ := three_steady_states M he hi
  exact ⟨m, hl.trans h₁, h₂.trans hh, roots,
    (stability_of_equilibrium M ((roots _).2 (Or.inl rfl))).1 (Or.inl hl),
    (stability_of_equilibrium M ((roots _).2 (Or.inr (Or.inl rfl)))).2 ⟨h₁, h₂⟩,
    (stability_of_equilibrium M ((roots _).2 (Or.inr (Or.inr rfl)))).1 (Or.inr hh)⟩

private theorem field_factorization {μ a b c : ℝ} (hab : a < b) (hbc : b < c)
    (ha : field M μ a = 0) (hb : field M μ b = 0) (hc : field M μ c = 0) (x : ℝ) :
    field M μ x = -(x - a) * (x - b) * (x - c) := by
  unfold field feed at *
  let q := fun z : ℝ => -z ^ 2 + (M.gain - a) * z + a * (M.gain - a) - M.loss
  have split (z : ℝ) : μ - z * (z * (z - M.gain) + M.loss) = (z - a) * q z := by
    dsimp [q]; linear_combination ha
  rw [split] at hb hc ⊢
  have qb := (mul_eq_zero.mp hb).resolve_left (sub_ne_zero.mpr hab.ne')
  have qc := (mul_eq_zero.mp hc).resolve_left (sub_ne_zero.mpr (hab.trans hbc).ne')
  have h : (b - c) * (M.gain - a - b - c) = 0 := by dsimp [q] at qb qc; linear_combination qb - qc
  have h' := (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hbc.ne)
  dsimp [q] at qb ⊢
  linear_combination (x - a) * qb + (x - a) * (x - b) * h'

/-- Integrating the coefficient of the displacement gives convergence on the
whole left basin of a monic cubic with three ordered zeros. -/
private theorem left_basin {a b c : ℝ} {y : ℝ → ℝ} (hab : a < b) (hbc : b < c)
    (hy : SolvesOn (fun x => -(x - a) * (x - b) * (x - c)) y (Ici 0)) (hi : y 0 < b) :
    Tendsto y atTop (𝓝 a) := by
  have hf : ContDiffOn ℝ 1 (fun x : ℝ => -(x - a) * (x - b) * (x - c)) univ := by fun_prop
  have stay : ∀ t ≥ 0, y t < b := trajectories_preserve_order convex_univ hf (convex_Ici 0) hy
    (mapsTo_univ ..) (y := fun _ => b) (fun t _ => by simpa using hasDerivWithinAt_const t (Ici 0) b)
    (mapsTo_univ ..) (self_mem_Ici : (0 : ℝ) ∈ Ici 0) hi
  let z := fun t : ℝ => y (max t 0)
  have cz : Continuous z := (HasDerivWithinAt.continuousOn hy).comp_continuous
    (continuous_id.max continuous_const) (fun t => le_max_right t 0)
  let q := fun t : ℝ => (b - z t) * (c - z t)
  have cq : Continuous q := (continuous_const.sub cz).mul (continuous_const.sub cz)
  let Q := fun t : ℝ => ∫ u in (0 : ℝ)..t, q u
  have dQ (t : ℝ) : HasDerivAt Q (q t) t := intervalIntegral.integral_hasDerivAt_right
    (cq.intervalIntegrable ..) cq.aestronglyMeasurable.stronglyMeasurableAtFilter cq.continuousAt
  have pos (t : ℝ) : 0 < q t := mul_pos (sub_pos.mpr (stay _ (le_max_right t 0)))
    (sub_pos.mpr ((stay _ (le_max_right t 0)).trans hbc))
  have Qpos (t : ℝ) (ht : 0 ≤ t) : 0 ≤ Q t :=
    intervalIntegral.integral_nonneg ht (fun u _ => (pos u).le)
  let w := fun t => (y t - a) * Real.exp (Q t)
  have dw (t : ℝ) (ht : 0 ≤ t) : HasDerivWithinAt w 0 (Ici 0) t := by
    apply (((hy t ht).sub_const a).fun_mul (dQ t).exp.hasDerivWithinAt).congr_deriv
    dsimp [q, z]; rw [max_eq_left ht]; ring
  have formula (t : ℝ) (ht : 0 ≤ t) : y t = a + (y 0 - a) * Real.exp (-Q t) := by
    have hw := constant_of_has_deriv_right_zero (a := 0) (b := t)
      ((HasDerivWithinAt.continuousOn dw).mono Icc_subset_Ici_self) (fun u hu => (dw u hu.1).mono (Ici_subset_Ici.mpr hu.1))
      t (right_mem_Icc.mpr ht)
    change (y t - a) * Real.exp (Q t) = (y 0 - a) * Real.exp (Q 0) at hw
    rw [show Q 0 = 0 by simp [Q], Real.exp_zero, mul_one] at hw
    rw [Real.exp_neg, ← div_eq_mul_inv, ← hw, mul_div_cancel_right₀ _ (Real.exp_pos _).ne']
    ring
  let B := max (y 0) a
  have bound (t : ℝ) : z t ≤ B := by
    let s := max t 0
    have hs : 0 ≤ s := le_max_right ..
    change y s ≤ B
    rw [formula s hs]
    rcases le_total (y 0) a with h | h
    · exact (add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h)
        (Real.exp_pos _).le)).trans (le_max_right ..)
    · have he := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Qpos s hs))
      have := mul_le_of_le_one_right (sub_nonneg.mpr h) he
      exact le_trans (by linarith : _ ≤ y 0) (le_max_left ..)
  have hB : B < b := max_lt hi hab
  let k := (b - B) * (c - B)
  have hk : 0 < k := mul_pos (sub_pos.mpr hB) (sub_pos.mpr (hB.trans hbc))
  have grow : Tendsto Q atTop atTop := by
    apply tendsto_atTop_mono' atTop _ (tendsto_id.atTop_mul_const hk)
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    have h := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) ht
      (intervalIntegrable_const (c := k)) (cq.intervalIntegrable 0 t) (fun u _ =>
        show k ≤ q u from mul_le_mul (by linarith [bound u]) (by linarith [bound u])
          (sub_pos.mpr (hB.trans hbc)).le (sub_pos.mpr ((bound u).trans_lt hB)).le)
    simpa [Q] using h
  have lim := ((Real.tendsto_exp_neg_atTop_nhds_zero.comp grow).const_mul (y 0 - a)).const_add a
  apply (show Tendsto (fun t => a + (y 0 - a) * Real.exp (-Q t)) atTop (𝓝 a) by simpa using lim).congr'
  exact (eventually_ge_atTop (0 : ℝ)).mono fun t ht => (formula t ht).symm

/-- Every forward solution is monotone on forward time (in one of the two
directions). The middle equilibrium divides the basins of the two outer roots. -/
theorem basin_convergence {μ m : ℝ} (he : extinction M < μ) (hi : μ < ignition M)
    (hm₁ : lowerFold M < m) (hm₂ : m < upperFold M) (hm : field M μ m = 0)
    {y : ℝ → ℝ} (hy : SolvesOn (field M μ) y (Ici 0)) :
    (MonotoneOn y (Ici 0) ∨ AntitoneOn y (Ici 0)) ∧
    (y 0 < m → Tendsto y atTop (𝓝 (low M μ))) ∧ (m < y 0 → Tendsto y atTop (𝓝 (high M μ))) := by
  have hf : ContDiffOn ℝ 1 (field M μ) univ := by unfold field feed; fun_prop
  have sep := branch_separation M he hi
  have ha := sep.1.trans hm₁
  have hc := hm₂.trans sep.2.2
  have fac := field_factorization M ha hc ((steady_iff M ..).mpr (low_spec M hi.le).2) hm
    ((steady_iff M ..).mpr (high_spec M he.le).2)
  refine ⟨orbit_monotone_or_antitone convex_univ hf (convex_Ici 0) hy (mapsTo_univ ..), ?_, ?_⟩
  · exact left_basin ha hc (fun t ht => (hy t ht).congr_deriv (fac (y t)))
  · intro h
    have dy : SolvesOn (fun x => -(x - -high M μ) * (x - -m) * (x - -low M μ))
        (fun t => -y t) (Ici 0) := by
      intro t ht
      apply (hy t ht).neg.congr_deriv
      rw [fac]; ring
    have hlim := left_basin (neg_lt_neg hc) (neg_lt_neg ha) dy (neg_lt_neg h)
    simpa using hlim.neg

/-- Quasistatic continuation as feed increases, taking the surviving state at ignition. -/
def upward (μ : ℝ) : ℝ := if μ < ignition M then low M μ else high M μ

/-- Quasistatic continuation as feed decreases, taking the surviving state at extinction. -/
def downward (μ : ℝ) : ℝ := if extinction M < μ then high M μ else low M μ

theorem sweep_equilibria (μ : ℝ) :
    field M μ (upward M μ) = 0 ∧ field M μ (downward M μ) = 0 := by
  have w := (hysteresis_width M).2.le
  simp only [steady_iff, upward, downward]
  constructor
  · split_ifs with h
    · exact (low_spec M h.le).2
    · exact (high_spec M (w.trans (le_of_not_gt h))).2
  · split_ifs with h
    · exact (high_spec M h.le).2
    · exact (low_spec M ((le_of_not_gt h).trans w)).2

theorem sweep_separation {μ : ℝ} (he : extinction M < μ) (hi : μ < ignition M) :
    upward M μ < lowerFold M ∧ lowerFold M < upperFold M ∧ upperFold M < downward M μ := by
  simpa [upward, downward, he, hi] using branch_separation M he hi

/-- Both inverse branches are continuous up to and including their fold endpoints. -/
theorem branches_continuous : Continuous (low M) ∧ Continuous (high M) := by
  constructor
  · exact continuous_subtype_val.comp ((lowIso M).symm.continuous.comp
      ((continuous_id.min continuous_const).subtype_mk _))
  · exact continuous_subtype_val.comp ((highIso M).symm.continuous.comp
      ((continuous_id.max continuous_const).subtype_mk _))

private theorem jump_endpoints :
    high M (ignition M) = M.gain / 3 + 2 * radius M ∧
    low M (extinction M) = M.gain / 3 - 2 * radius M := by
  have w := (hysteresis_width M).2.le
  have hr := radius_pos M
  constructor
  · apply (feed_high M).injOn (high_spec M w).1 (show upperFold M ≤ _ by unfold upperFold; linarith)
    rw [(high_spec M w).2]
    unfold ignition feed lowerFold
    linear_combination -(radius M) * (radius_sq M)
  · apply (feed_low M).injOn (low_spec M w).1 (show _ ≤ lowerFold M by unfold lowerFold; linarith)
    rw [(low_spec M w).2]
    unfold extinction feed upperFold
    linear_combination radius M * (radius_sq M)

/-- The one-sided concentrations at ignition differ by three fold radii. -/
theorem ignition_jump :
    Tendsto (upward M) (𝓝[<] ignition M) (𝓝 (lowerFold M)) ∧
    Tendsto (upward M) (𝓝[>] ignition M) (𝓝 (M.gain / 3 + 2 * radius M)) ∧
    upward M (ignition M) = M.gain / 3 + 2 * radius M ∧
    ¬ ContinuousAt (upward M) (ignition M) := by
  have left : Tendsto (upward M) (𝓝[<] ignition M) (𝓝 (lowerFold M)) := by
    rw [← (fold_endpoints M).1]
    apply ((branches_continuous M).1.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
    filter_upwards [self_mem_nhdsWithin] with μ h using (ite_eq_left (show μ < ignition M from h)).symm
  have right : Tendsto (upward M) (𝓝[>] ignition M) (𝓝 (M.gain / 3 + 2 * radius M)) := by
    rw [← (jump_endpoints M).1]
    apply ((branches_continuous M).2.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
    filter_upwards [self_mem_nhdsWithin] with μ h using (ite_eq_right (not_lt.mpr (le_of_lt h))).symm
  have atFold : upward M (ignition M) = M.gain / 3 + 2 * radius M := by simpa [upward] using (jump_endpoints M).1
  refine ⟨left, right, atFold, fun hc => ?_⟩
  have h := tendsto_nhds_unique left (hc.tendsto.mono_left nhdsWithin_le_nhds)
  rw [atFold] at h
  unfold lowerFold at h
  linarith [radius_pos M]

/-- In the decreasing direction the upper concentration drops at the lower feed threshold. -/
theorem extinction_jump :
    Tendsto (downward M) (𝓝[>] extinction M) (𝓝 (upperFold M)) ∧
    Tendsto (downward M) (𝓝[<] extinction M) (𝓝 (M.gain / 3 - 2 * radius M)) ∧
    downward M (extinction M) = M.gain / 3 - 2 * radius M ∧
    ¬ ContinuousAt (downward M) (extinction M) := by
  have right : Tendsto (downward M) (𝓝[>] extinction M) (𝓝 (upperFold M)) := by
    rw [← (fold_endpoints M).2]
    apply ((branches_continuous M).2.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
    filter_upwards [self_mem_nhdsWithin] with μ h using (ite_eq_left (show extinction M < μ from h)).symm
  have left : Tendsto (downward M) (𝓝[<] extinction M) (𝓝 (M.gain / 3 - 2 * radius M)) := by
    rw [← (jump_endpoints M).2]
    apply ((branches_continuous M).1.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
    filter_upwards [self_mem_nhdsWithin] with μ h using (ite_eq_right (not_lt.mpr (le_of_lt h))).symm
  have atFold : downward M (extinction M) = M.gain / 3 - 2 * radius M := by simpa [downward] using (jump_endpoints M).2
  refine ⟨right, left, atFold, fun hc => ?_⟩
  have h := tendsto_nhds_unique right (hc.tendsto.mono_left nhdsWithin_le_nhds)
  rw [atFold] at h
  unfold upperFold at h
  linarith [radius_pos M]

/-- If extinction occurs at positive feed, both sweep discontinuities and their
landing concentrations are strictly positive. Every positive feed along either
sweep selects a positive equilibrium. -/
theorem positive_feed_hysteresis (he : 0 < extinction M) :
    0 < extinction M ∧ extinction M < ignition M ∧
    (∀ μ : ℝ, 0 < μ → 0 < upward M μ ∧ 0 < downward M μ) ∧
    (¬ ContinuousAt (upward M) (ignition M)) ∧ 0 < upward M (ignition M) ∧
    (¬ ContinuousAt (downward M) (extinction M)) ∧ 0 < downward M (extinction M) := by
  have width := (hysteresis_width M).2
  have pos (μ : ℝ) (hμ : 0 < μ) : 0 < upward M μ ∧ 0 < downward M μ :=
    ⟨positive_steady_state M hμ (sweep_equilibria M μ).1,
      positive_steady_state M hμ (sweep_equilibria M μ).2⟩
  exact ⟨he, width, pos, (ignition_jump M).2.2.2, (pos _ (he.trans width)).1,
    (extinction_jump M).2.2.2, (pos _ he).2⟩

/-- Boundary example with quadratic gain six and linear loss nine. Decreasing
nonnegative feed reaches extinction at zero. Strictly positive feeds approach
this endpoint from the right. -/
def exampleModel : ModelAssumptions :=
  ⟨1, 1, 6, 9, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

theorem example_folds :
    lowerFold exampleModel = 1 ∧ upperFold exampleModel = 3 ∧
    extinction exampleModel = 0 ∧ ignition exampleModel = 4 := by
  norm_num [lowerFold, upperFold, extinction, ignition, radius, feed, exampleModel]

theorem example_steady_states (x : ℝ) :
    0 < 2 - Real.sqrt 3 ∧ 2 - Real.sqrt 3 < 2 ∧ 2 < 2 + Real.sqrt 3 ∧
    (field exampleModel 2 x = 0 ↔ x = 2 - Real.sqrt 3 ∨ x = 2 ∨ x = 2 + Real.sqrt 3) := by
  have hs := Real.sq_sqrt (by norm_num : 0 ≤ (3 : ℝ))
  have hp := Real.sqrt_pos.mpr (by norm_num : 0 < (3 : ℝ))
  refine ⟨by nlinarith, by linarith, by linarith, ?_⟩
  have fact : field exampleModel 2 x =
      -(x - (2 - Real.sqrt 3)) * (x - 2) * (x - (2 + Real.sqrt 3)) := by
    unfold field feed exampleModel
    dsimp
    linear_combination (2 - x) * hs
  simp only [fact, mul_eq_zero, neg_eq_zero, sub_eq_zero, or_assoc]

/-- Integer parameters for which ignition and extinction both occur at positive feed. -/
def positiveFeedModel : ModelAssumptions :=
  ⟨1, 1, 9, 24, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

theorem positiveFeed_folds :
    lowerFold positiveFeedModel = 2 ∧ upperFold positiveFeedModel = 4 ∧
    extinction positiveFeedModel = 16 ∧ ignition positiveFeedModel = 20 ∧
    ignition positiveFeedModel - extinction positiveFeedModel = 4 := by
  norm_num [lowerFold, upperFold, extinction, ignition, radius, feed, positiveFeedModel]

/-- Translating the boundary example by one concentration unit and sixteen feed
units gives all three positive equilibria at feed eighteen. -/
theorem positiveFeed_steady_states (x : ℝ) :
    extinction positiveFeedModel < 18 ∧ 18 < ignition positiveFeedModel ∧
    0 < 3 - Real.sqrt 3 ∧ 3 - Real.sqrt 3 < 3 ∧ 3 < 3 + Real.sqrt 3 ∧
    (field positiveFeedModel 18 x = 0 ↔ x = 3 - Real.sqrt 3 ∨ x = 3 ∨ x = 3 + Real.sqrt 3) := by
  obtain ⟨hp, hl, hh, roots⟩ := example_steady_states (x - 1)
  obtain ⟨_, _, he, hi, _⟩ := positiveFeed_folds
  refine ⟨by rw [he]; norm_num, by rw [hi]; norm_num, by linarith, by linarith, by linarith, ?_⟩
  have shift : field positiveFeedModel 18 x = field exampleModel 2 (x - 1) := by
    unfold field feed positiveFeedModel exampleModel
    dsimp
    ring
  rw [shift, roots]
  grind

theorem positiveFeed_stability :
    LocallyAsymptoticallyStableWithin univ (scalarField (field positiveFeedModel 18))
      (fun _ => 3 - Real.sqrt 3) ∧
    ¬ LyapunovStable (field positiveFeedModel 18) 3 ∧
    LocallyAsymptoticallyStableWithin univ (scalarField (field positiveFeedModel 18))
      (fun _ => 3 + Real.sqrt 3) := by
  have roots (x : ℝ) := (positiveFeed_steady_states x).2.2.2.2.2
  obtain ⟨hl, hu, _⟩ := positiveFeed_folds
  have hs : 1 < Real.sqrt 3 := by
    nlinarith [Real.sq_sqrt (by norm_num : 0 ≤ (3 : ℝ)), Real.sqrt_nonneg 3]
  exact ⟨(stability_of_equilibrium _ ((roots _).2 (Or.inl rfl))).1 (Or.inl (by linarith)),
    (stability_of_equilibrium _ ((roots _).2 (Or.inr (Or.inl rfl)))).2 ⟨by linarith, by linarith⟩,
    (stability_of_equilibrium _ ((roots _).2 (Or.inr (Or.inr rfl)))).1 (Or.inr (by linarith))⟩

/-- The increasing sweep jumps from two to five at feed twenty. The decreasing
sweep jumps from four to one at feed sixteen. -/
theorem positiveFeed_jumps :
    Tendsto (upward positiveFeedModel) (𝓝[<] 20) (𝓝 2) ∧ upward positiveFeedModel 20 = 5 ∧
    Tendsto (downward positiveFeedModel) (𝓝[>] 16) (𝓝 4) ∧ downward positiveFeedModel 16 = 1 := by
  obtain ⟨hl, hu, he, hi, _⟩ := positiveFeed_folds
  obtain ⟨up, _, upAt, _⟩ := ignition_jump positiveFeedModel
  obtain ⟨down, _, downAt, _⟩ := extinction_jump positiveFeedModel
  rw [hi, hl] at up
  rw [he, hu] at down
  rw [hi] at upAt
  rw [he] at downAt
  exact ⟨up, upAt.trans (by norm_num [radius, positiveFeedModel]), down,
    downAt.trans (by norm_num [radius, positiveFeedModel])⟩

end FormalChem.Kinetics.Autocatalysis
