module

public import Mathlib.Probability.Moments.Variance
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

/-!
# Standard addition and internal standardization

Amounts are expressed on a common final-volume basis. Within the linear
working range an equilibrated spike has the same sensitivity as native
analyte. The fitted line is extrapolated in the added amount. For internal
standardization the two blank-corrected channels share the same run factor
but may have different intrinsic responses.

Reference: Harris, Quantitative Chemical Analysis (8th ed., 2010), Ch. 5.

## Physical Scope
- Quantities use the units and types declared by this module.
- Positivity and regularity hypotheses mark its admissible regime.
- Equations follow the stated coordinates and constitutive conventions.
- Results cover the finite or asymptotic regime in their hypotheses.
- Behavior outside those hypotheses is not inferred by these results.
-/

@[expose] public section

namespace FormalChem.AnalyticalChemistry.StandardAdditionAndInternalStandard

noncomputable section

/-- Signal with matrix factor alpha, intrinsic sensitivity k and blank b. -/
def additionSignal (α k b native added : ℝ) : ℝ :=
  α * k * (native + added) + b

/-- The slope reconstructed from one unspiked and one spiked reading. -/
def spikeSlope (spike unspiked spiked : ℝ) : ℝ :=
  (spiked - unspiked) / spike

/-- Abscissa intercept reconstructed from the two readings. -/
def xIntercept (spike unspiked spiked : ℝ) : ℝ :=
  -unspiked / spikeSlope spike unspiked spiked

/-- A blank-corrected channel in a run with common multiplicative gain. -/
def channelSignal (gain response amount : ℝ) : ℝ := gain * (response * amount)

variable (α k b native spike : ℝ)

/-- Signal change produced by a spike. -/
theorem signal_increment :
    additionSignal α k b native spike - additionSignal α k b native 0 = α * k * spike := by
  unfold additionSignal
  ring

/-- The spike slope recovers the effective sensitivity. -/
theorem spikeSlope_eq (hs : spike ≠ 0) :
    spikeSlope spike (additionSignal α k b native 0) (additionSignal α k b native spike) =
      α * k := by
  simp [spikeSlope, signal_increment, hs]

/-- Expression for the extrapolated horizontal intercept. -/
theorem xIntercept_eq (hs : spike ≠ 0) (hm : α * k ≠ 0) :
    xIntercept spike (additionSignal α k b native 0) (additionSignal α k b native spike) =
      -(native + b / (α * k)) := by
  rw [xIntercept, spikeSlope_eq α k b native spike hs]
  simp only [additionSignal, add_zero]
  generalize α * k = m at hm ⊢
  field_simp

/-- Zero signal characterizes the intercept. -/
theorem signal_zero_iff (hm : α * k ≠ 0) (x : ℝ) :
    additionSignal α k b native x = 0 ↔ x = -(native + b / (α * k)) := by
  unfold additionSignal
  generalize α * k = m at hm ⊢
  rw [mul_comm m, add_eq_zero_iff_eq_neg, ← eq_div_iff hm, neg_div, neg_add]
  constructor <;> intro h <;> linear_combination h

/-- Horizontal intercept in the absence of a blank. -/
theorem blank_free_xIntercept (hs : spike ≠ 0) (hm : α * k ≠ 0) :
    xIntercept spike (additionSignal α k 0 native 0) (additionSignal α k 0 native spike) =
      -native := by
  simp [xIntercept_eq, hs, hm]

/-- Cancellation of the matrix factor. -/
theorem matrix_factor_invariance (β : ℝ) (hs : spike ≠ 0)
    (ha : α * k ≠ 0) (hb : β * k ≠ 0) :
    xIntercept spike (additionSignal α k 0 native 0) (additionSignal α k 0 native spike) =
      xIntercept spike (additionSignal β k 0 native 0) (additionSignal β k 0 native spike) := by
  simp [blank_free_xIntercept, hs, ha, hb]

/-- Bias in the inferred native amount. -/
theorem amount_bias (hs : spike ≠ 0) (hm : α * k ≠ 0) :
    -xIntercept spike (additionSignal α k b native 0) (additionSignal α k b native spike) -
      native = b / (α * k) := by
  rw [xIntercept_eq α k b native spike hs hm]
  ring

/-- A nonzero blank biases the estimate. -/
theorem nonzero_blank_bias (hs : spike ≠ 0) (hm : α * k ≠ 0) (hb : b ≠ 0) :
    -xIntercept spike (additionSignal α k b native 0) (additionSignal α k b native spike) ≠
      native := by
  apply sub_ne_zero.mp
  rw [amount_bias α k b native spike hs hm]
  exact div_ne_zero hb hm

/-- Blank subtraction recovers the native amount. -/
theorem blank_subtraction_recovers_amount (hs : spike ≠ 0) (hm : α * k ≠ 0) :
    -xIntercept spike (additionSignal α k b native 0 - b)
      (additionSignal α k b native spike - b) = native := by
  simpa [additionSignal] using congrArg Neg.neg (blank_free_xIntercept α k native spike hs hm)

variable (g rA rIS a s : ℝ)

/-- Both channels scale with the common gain. -/
theorem channel_gain_scaling (t : ℝ) :
    channelSignal (t * g) rA a = t * channelSignal g rA a := by
  simp [channelSignal, mul_assoc]

/-- Cancellation of common factors in the channel ratio. -/
theorem signal_ratio_cancel (hg : g ≠ 0) :
    channelSignal g rA a / channelSignal g rIS s = (rA * a) / (rIS * s) := by
  exact mul_div_mul_left _ _ hg

/-- Common gain changes leave the ratio invariant. -/
theorem signal_ratio_gain_invariant (g' : ℝ) (hg : g ≠ 0) (hg' : g' ≠ 0) :
    channelSignal g rA a / channelSignal g rIS s =
      channelSignal g' rA a / channelSignal g' rIS s := by
  simp [signal_ratio_cancel, hg, hg']

/-- Ratio expressed using the response factor. -/
theorem signal_ratio_response_factor (hg : g ≠ 0) :
    channelSignal g rA a / channelSignal g rIS s = (rA / rIS) * (a / s) := by
  rw [signal_ratio_cancel g rA rIS a s hg, div_mul_div_comm]

/-- Linear dependence of the ratio on amount. -/
theorem signal_ratio_linear (hg : g ≠ 0) (t : ℝ) :
    channelSignal g rA (t * a) / channelSignal g rIS s =
      t * (channelSignal g rA a / channelSignal g rIS s) := by
  simp only [signal_ratio_response_factor g rA rIS _ s hg, div_eq_mul_inv]
  ring

/-- The measured ratio determines the sample amount. -/
theorem ratio_recovers_amount (hg : g ≠ 0) (ha : rA ≠ 0) (hi : rIS ≠ 0) (hs : s ≠ 0) :
    (channelSignal g rA a / channelSignal g rIS s) * s / (rA / rIS) = a := by
  rw [signal_ratio_response_factor g rA rIS a s hg]
  field_simp

section Regression

variable {ι : Type*} [Fintype ι]

/-- Arithmetic mean of a finite sample. -/
def sampleMean (x : ι → ℝ) : ℝ :=
  (∑ i, x i) / Fintype.card ι

/-- Sum of products of the two centered samples. -/
def centeredSum (x y : ι → ℝ) : ℝ :=
  ∑ i, (x i - sampleMean x) * (y i - sampleMean y)

/-- Slope of the ordinary least-squares line. -/
def olsSlope (x y : ι → ℝ) : ℝ :=
  centeredSum x y / centeredSum x x

/-- Added amount where the fitted line crosses the blank level. -/
def olsXIntercept (x y : ι → ℝ) (blank : ℝ) : ℝ :=
  -(sampleMean y - blank - olsSlope x y * sampleMean x) / olsSlope x y

variable [Nonempty ι] (x : ι → ℝ)

private theorem mean_additionSignal :
    sampleMean (fun i => additionSignal α k b native (x i)) =
      additionSignal α k b native (sampleMean x) := by
  have hn : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [sampleMean, additionSignal, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

/-- Regression recovers the effective sensitivity. -/
theorem ols_slope_recovers_sensitivity (hx : 0 < centeredSum x x) :
    olsSlope x (fun i => additionSignal α k b native (x i)) = α * k := by
  rw [olsSlope, div_eq_iff hx.ne']
  unfold centeredSum
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [mean_additionSignal]
  unfold additionSignal
  ring

/-- Amount inferred from the fitted intercept. -/
theorem ols_intercept_recovers_amount (hx : 0 < centeredSum x x) (hm : α * k ≠ 0) :
    -olsXIntercept x (fun i => additionSignal α k b native (x i)) b = native := by
  rw [olsXIntercept, ols_slope_recovers_sensitivity α k b native x hx,
    mean_additionSignal, ← neg_div, neg_neg, div_eq_iff hm]
  unfold additionSignal
  ring

end Regression

open MeasureTheory ProbabilityTheory

variable {Ω : Type*}

/-- Standard-addition estimate from noisy observations. -/
def standardAdditionEstimator (ε : Ω → ℝ) (ω : Ω) : ℝ :=
  (additionSignal α k b native 0 + ε ω - b) / (α * k)

private theorem estimator_decomposition (ε : Ω → ℝ) (hm : α * k ≠ 0) :
    standardAdditionEstimator α k b native ε =
      fun ω => native + (α * k)⁻¹ * ε ω := by
  funext ω
  simp only [standardAdditionEstimator, additionSignal, add_zero, add_right_comm _ b (ε ω),
    add_sub_cancel_right, add_div, mul_div_cancel_left₀ _ hm]
  rw [div_eq_inv_mul]

section Noise

variable [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {ε : Ω → ℝ}

/-- The standard-addition estimate is unbiased. -/
theorem standardAddition_estimator_unbiased (hm : α * k ≠ 0) (hε : MemLp ε 2 P)
    (hmean : ∫ ω, ε ω ∂P = 0) :
    ∫ ω, standardAdditionEstimator α k b native ε ω ∂P = native := by
  rw [estimator_decomposition α k b native ε hm,
    integral_add (integrable_const _) ((hε.integrable (by norm_num)).const_mul _),
    integral_const_mul, hmean]
  simp

/-- Variance of the standard-addition estimate. -/
theorem standardAddition_estimator_variance (hm : α * k ≠ 0) (hε : MemLp ε 2 P)
    {σ : ℝ} (hv : variance ε P = σ ^ 2) :
    variance (standardAdditionEstimator α k b native ε) P = σ ^ 2 / (α * k) ^ 2 := by
  rw [estimator_decomposition α k b native ε hm,
    variance_const_add (hε.aestronglyMeasurable.const_mul _), variance_const_mul, hv,
    inv_pow, div_eq_inv_mul]

end Noise

variable (G : Ω → ℝ)

/-- Random common gain cancels in the ratio. -/
theorem internalStandard_randomGain_invariance (hG : ∀ ω, 0 < G ω) (ω : Ω) :
    channelSignal (G ω) rA a / channelSignal (G ω) rIS s = (rA * a) / (rIS * s) :=
  signal_ratio_cancel (G ω) rA rIS a s (hG ω).ne'

/-- Amount estimated against an internal standard. -/
def internalStandardEstimator (ω : Ω) : ℝ :=
  (channelSignal (G ω) rA a / channelSignal (G ω) rIS s) * s / (rA / rIS)

/-- Exact recovery with a common random gain. -/
theorem internalStandard_estimator_exact (hG : ∀ ω, 0 < G ω)
    (ha : rA ≠ 0) (hi : rIS ≠ 0) (hs : s ≠ 0) :
    internalStandardEstimator rA rIS a s G = fun _ => a :=
  funext fun ω => ratio_recovers_amount (G ω) rA rIS a s (hG ω).ne' ha hi hs

/-- The internal-standard estimate has zero variance. -/
theorem internalStandard_estimator_variance_zero [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (hG : ∀ ω, 0 < G ω) (ha : rA ≠ 0) (hi : rIS ≠ 0) (hs : s ≠ 0) :
    variance (internalStandardEstimator rA rIS a s G) P = 0 := by
  rw [internalStandard_estimator_exact rA rIS a s G hG ha hi hs,
    variance_eq_integral aemeasurable_const]
  simp

end

end FormalChem.AnalyticalChemistry.StandardAdditionAndInternalStandard
