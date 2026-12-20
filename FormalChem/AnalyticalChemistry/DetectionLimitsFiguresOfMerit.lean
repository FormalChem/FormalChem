import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic

/-!
# Detection limits and figures of merit for a linear calibration

The response is the expected gross signal. Subtracting its value at zero
concentration removes the blank. The three- and ten-standard-deviation
criteria are specified one-sided cutoffs. Their blank false-positive
probabilities are standard normal upper tails when the blank is Gaussian.
Under additive Gaussian noise, the module derives detection power at the
critical limit and Currie's symmetric-error detection limit, while confidence
intervals for an unknown concentration lie outside the model.

The absolute noise is constant over the linear working range. Its upper end
is specified by a net signal ceiling. Matrix effects and multiplicative
noise are outside the model.

Reference: Ingle and Crouch, Spectrochemical Analysis (1988), Chapter 5.
-/

namespace FormalChem.AnalyticalChemistry.DetectionLimitsFiguresOfMerit

open MeasureTheory ProbabilityTheory Set

noncomputable section

def signalToNoise (response : ℝ → ℝ) (s c : ℝ) : ℝ :=
  (response c - response 0) / s

/-- Lower endpoint of the concentrations meeting a signal-to-noise criterion. -/
def limitAt (response : ℝ → ℝ) (s k : ℝ) : ℝ :=
  sInf {c | k ≤ signalToNoise response s c}

/-- Slope of the noise-normalized calibration at the blank. -/
def analyticalSensitivity (response : ℝ → ℝ) (s : ℝ) : ℝ :=
  deriv (signalToNoise response s) 0

def relativeSignalSD (response : ℝ → ℝ) (s c : ℝ) : ℝ :=
  s / |response c - response 0|

/-- Quantifiable concentrations up to the last linear net signal. -/
def linearRange (response : ℝ → ℝ) (s ceiling : ℝ) : Set ℝ :=
  {c | 10 ≤ signalToNoise response s c ∧ response c - response 0 ≤ ceiling}

/-- Parameters of an affine calibration with positive gain and blank noise. -/
structure ModelAssumptions where
  response : ℝ → ℝ
  blank : ℝ
  slope : ℝ
  sd : ℝ
  affine : ∀ c, response c = blank + slope * c
  slope_pos : 0 < slope
  sd_pos : 0 < sd

theorem modelAssumptions_nonempty : Nonempty ModelAssumptions :=
  ⟨⟨fun c => 1 + c, 1, 1, 1, fun _ => by simp, zero_lt_one, zero_lt_one⟩⟩

variable {f : ℝ → ℝ} {b m s : ℝ}

private theorem netSignal_eq (hf : ∀ c, f c = b + m * c) (c : ℝ) :
    f c - f 0 = m * c := by simp [hf]

/-- The upper-tail probability at a raw blank cutoff equals the standard normal tail at k. -/
theorem gaussianBlank_upperTail (b s k : ℝ) (hs : 0 < s) :
    gaussianReal b (NNReal.mk (s ^ 2) (sq_nonneg s)) (Ioi (b + s * k)) =
      gaussianReal 0 1 (Ioi k) := by
  have hscale : (gaussianReal 0 1).map (s * ·) = gaussianReal 0 (NNReal.mk (s ^ 2) (sq_nonneg s)) := by
    simpa using (gaussianReal_map_const_mul (μ := 0) (v := 1) s)
  have hshift := gaussianReal_map_const_add (μ := 0) (v := (NNReal.mk (s ^ 2) (sq_nonneg s))) b
  rw [zero_add] at hshift
  rw [← hshift, Measure.map_apply (by fun_prop) measurableSet_Ioi, ← hscale,
    Measure.map_apply (by fun_prop) (measurableSet_Ioi.preimage (by fun_prop))]
  congr 1
  ext z
  change (b + s * k < b + s * z) ↔ k < z
  simp [hs]

theorem signalToNoise_linear (hf : ∀ c, f c = b + m * c) (c : ℝ) :
    signalToNoise f s c = (m / s) * c := by
  rw [signalToNoise, netSignal_eq hf]
  ring

theorem analyticalSensitivity_eq (hf : ∀ c, f c = b + m * c) :
    analyticalSensitivity f s = m / s := by
  rw [analyticalSensitivity, funext (signalToNoise_linear (s := s) hf)]
  simp

theorem criterion_iff (hf : ∀ c, f c = b + m * c) (hm : 0 < m) (hs : 0 < s) (k c : ℝ) :
    k ≤ signalToNoise f s c ↔ k * s / m ≤ c := by
  rw [signalToNoise, netSignal_eq hf, le_div_iff₀ hs, div_le_iff₀ hm, mul_comm c m]

private theorem limitAt_eq (hf : ∀ c, f c = b + m * c) (hm : 0 < m) (hs : 0 < s) (k : ℝ) :
    limitAt f s k = k * s / m := by
  simp only [limitAt, criterion_iff hf hm hs]
  exact csInf_Ici

theorem detectionLimit_eq (hf : ∀ c, f c = b + m * c) (hm : 0 < m) (hs : 0 < s) :
    limitAt f s 3 = 3 * s / m := limitAt_eq hf hm hs 3

theorem quantificationLimit_eq (hf : ∀ c, f c = b + m * c) (hm : 0 < m) (hs : 0 < s) :
    limitAt f s 10 = 10 * s / m := limitAt_eq hf hm hs 10

theorem quantificationLimit_proportional (hf : ∀ c, f c = b + m * c) (hm : 0 < m) (hs : 0 < s) :
    limitAt f s 10 = (10 / 3) * limitAt f s 3 := by
  rw [quantificationLimit_eq hf hm hs, detectionLimit_eq hf hm hs]
  ring

theorem limit_times_sensitivity (hf : ∀ c, f c = b + m * c) (hm : 0 < m) (hs : 0 < s) (k : ℝ) :
    limitAt f s k * analyticalSensitivity f s = k := by
  rw [limitAt_eq hf hm hs, analyticalSensitivity_eq hf]
  field_simp

private theorem relativeSD_at_limit (hf : ∀ c, f c = b + m * c) (hm : 0 < m)
    (hs : 0 < s) {k : ℝ} (hk : 0 < k) : relativeSignalSD f s (limitAt f s k) = 1 / k := by
  rw [relativeSignalSD, netSignal_eq hf, limitAt_eq hf hm hs,
    mul_div_cancel₀ _ hm.ne', abs_of_pos (mul_pos hk hs)]
  field_simp

theorem relativeSD_at_detectionLimit (hf : ∀ c, f c = b + m * c) (hm : 0 < m) (hs : 0 < s) :
    relativeSignalSD f s (limitAt f s 3) = 1 / 3 :=
  relativeSD_at_limit hf hm hs (by norm_num)

theorem relativeSD_at_quantificationLimit (hf : ∀ c, f c = b + m * c) (hm : 0 < m) (hs : 0 < s) :
    relativeSignalSD f s (limitAt f s 10) = 1 / 10 :=
  relativeSD_at_limit hf hm hs (by norm_num)

section Replicates

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {n : ℕ} {X : Fin n → Ω → ℝ}

def replicateMean (X : Fin n → Ω → ℝ) : Ω → ℝ :=
  fun ω => (n : ℝ)⁻¹ * (∑ i, X i) ω

theorem replicateMean_variance (hn : 0 < n) (hL : ∀ i, MemLp (X i) 2 P)
    (hi : Pairwise fun i j => IndepFun (X i) (X j) P) (hv : ∀ i, variance (X i) P = s ^ 2) :
    variance (replicateMean X) P = s ^ 2 / n := by
  unfold replicateMean
  rw [variance_const_mul,
    IndepFun.variance_sum (fun i _ => hL i) (fun _ _ _ _ hij => hi hij)]
  simp only [hv, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp

theorem replicateMean_sd (hn : 0 < n) (hs : 0 ≤ s) (hL : ∀ i, MemLp (X i) 2 P)
    (hi : Pairwise fun i j => IndepFun (X i) (X j) P) (hv : ∀ i, variance (X i) P = s ^ 2) :
    Real.sqrt (variance (replicateMean X) P) = s / Real.sqrt n := by
  rw [replicateMean_variance hn hL hi hv, Real.sqrt_div (sq_nonneg s), Real.sqrt_sq hs]

theorem detectionLimit_replicateMean (hf : ∀ c, f c = b + m * c) (hm : 0 < m) (hs : 0 < s)
    (hn : 0 < n) (hL : ∀ i, MemLp (X i) 2 P)
    (hi : Pairwise fun i j => IndepFun (X i) (X j) P) (hv : ∀ i, variance (X i) P = s ^ 2) :
    limitAt f (Real.sqrt (variance (replicateMean X) P)) 3 = limitAt f s 3 / Real.sqrt n := by
  rw [replicateMean_sd hn hs.le hL hi hv, detectionLimit_eq hf hm (by positivity),
    detectionLimit_eq hf hm hs]
  ring

end Replicates

theorem linearRange_eq_interval (hf : ∀ c, f c = b + m * c) (hm : 0 < m) (hs : 0 < s)
    (ceiling : ℝ) : linearRange f s ceiling = Icc (limitAt f s 10) (ceiling / m) := by
  ext c
  simp only [linearRange, mem_ofPred_eq, mem_Icc, criterion_iff hf hm hs, netSignal_eq hf,
    quantificationLimit_eq hf hm hs, le_div_iff₀ hm, mul_comm c m]

/-- Fold span of the nonempty quantifiable range, from the LOQ to its upper endpoint. -/
theorem linearRange_foldSpan (hf : ∀ c, f c = b + m * c) (hm : 0 < m) (hs : 0 < s)
    {ceiling : ℝ} (hc : 10 * s ≤ ceiling) :
    (linearRange f s ceiling).Nonempty ∧ (ceiling / m) / limitAt f s 10 = ceiling / (10 * s) := by
  rw [linearRange_eq_interval hf hm hs, nonempty_Icc, quantificationLimit_eq hf hm hs]
  exact ⟨(div_le_div_iff_of_pos_right hm).mpr hc, by field_simp⟩

theorem modelAssumptions_bridge (M : ModelAssumptions) :
    (∀ c, 3 ≤ signalToNoise M.response M.sd c ↔ limitAt M.response M.sd 3 ≤ c) ∧
      analyticalSensitivity M.response M.sd = M.slope / M.sd ∧
      relativeSignalSD M.response M.sd (limitAt M.response M.sd 10) = 1 / 10 := by
  rw [detectionLimit_eq M.affine M.slope_pos M.sd_pos]
  exact ⟨criterion_iff M.affine M.slope_pos M.sd_pos 3, analyticalSensitivity_eq M.affine,
    relativeSD_at_quantificationLimit M.affine M.slope_pos M.sd_pos⟩

/-- Detection requires a strict exceedance of the critical gross response. -/
def gaussianDetectionPower (f : ℝ → ℝ) (s k c : ℝ) : ℝ :=
  (gaussianReal 0 (NNReal.mk (s ^ 2) (sq_nonneg s))).real
    {ε | f 0 + k * s < f c + ε}

theorem gaussianBlank_falsePositive_eq (f : ℝ → ℝ) (hs : 0 < s) (k : ℝ) :
    gaussianDetectionPower f s k 0 = (gaussianReal 0 1).real (Ioi k) := by
  simpa [gaussianDetectionPower, measureReal_def, Ioi, mul_comm k s] using
    congrArg ENNReal.toReal (gaussianBlank_upperTail 0 s k hs)

theorem gaussianBlank_falsePositive_strictAnti (f : ℝ → ℝ) (hs : 0 < s) :
    StrictAnti (fun k => gaussianDetectionPower f s k 0) := by
  intro x y h
  simp only [gaussianBlank_falsePositive_eq f hs]
  have hn : gaussianReal 0 1 (Ioc x y) ≠ 0 := by
    intro hz
    have hv := gaussianReal_absolutelyContinuous' 0 one_ne_zero hz
    rw [Real.volume_Ioc, ENNReal.ofReal_eq_zero] at hv
    exact (sub_pos.mpr h).not_ge hv
  rw [← Ioc_union_Ioi_eq_Ioi h.le, measureReal_union Ioc_disjoint_Ioi_same measurableSet_Ioi]
  exact lt_add_of_pos_left _ (ENNReal.toReal_pos hn (measure_ne_top _ _))

private theorem noise_reflection (hs : 0 < s) (t : ℝ) :
    let μ := gaussianReal 0 (NNReal.mk (s ^ 2) (sq_nonneg s))
    μ.real (Iic (-t)) = μ.real (Ioi t) := by
  let v := NNReal.mk (s ^ 2) (sq_nonneg s)
  have hv : v ≠ 0 := by
    apply ne_of_gt
    exact show (0 : ℝ) < s ^ 2 from sq_pos_of_pos hs
  have he : Iio (-t) =ᵐ[gaussianReal 0 v] Iic (-t) :=
    Iio_ae_eq_Iic.filter_mono (gaussianReal_absolutelyContinuous 0 hv).ae_le
  have hm : (gaussianReal 0 v).map (fun x => -x) = gaussianReal 0 v := by
    simpa using (gaussianReal_map_neg (μ := 0) (v := v))
  change (gaussianReal 0 v).real _ = (gaussianReal 0 v).real _
  rw [measureReal_def, measureReal_def, ← measure_congr he]
  conv_rhs => rw [← hm, Measure.map_apply (by fun_prop) measurableSet_Ioi]
  have hp : (fun x : ℝ => -x) ⁻¹' Ioi t = Iio (-t) := by
    ext x
    change t < -x ↔ x < -t
    constructor <;> intro h <;> linarith
  rw [hp]

theorem gaussian_detectionPower_at_criticalLimit (hf : ∀ c, f c = b + m * c)
    (hm : 0 < m) (hs : 0 < s) (k : ℝ) :
    gaussianDetectionPower f s k (limitAt f s k) = 1 / 2 := by
  have he : {ε | f 0 + k * s < f (limitAt f s k) + ε} = Ioi 0 := by
    ext ε
    simp [limitAt_eq hf hm hs, hf, mul_div_cancel₀ _ hm.ne']
  rw [gaussianDetectionPower, he]
  have hr := noise_reflection hs 0
  simp only [neg_zero, ← compl_Ioi, probReal_compl_eq_one_sub measurableSet_Ioi] at hr
  linarith

theorem currie_detectionLimit_symmetric_errors (hf : ∀ c, f c = b + m * c)
    (hm : 0 < m) (hs : 0 < s) (k : ℝ) :
    1 - gaussianDetectionPower f s k (2 * limitAt f s k) =
      gaussianDetectionPower f s k 0 := by
  have he : {ε | f 0 + k * s < f (2 * limitAt f s k) + ε} = Ioi (-(k * s)) := by
    ext ε
    simp only [mem_ofPred_eq, mem_Ioi, limitAt_eq hf hm hs, hf, mul_zero, add_zero,
      mul_left_comm m 2, mul_div_cancel₀ _ hm.ne']
    constructor <;> intro h <;> linarith
  have hb : {ε | f 0 + k * s < f 0 + ε} = Ioi (k * s) := by ext; simp
  rw [gaussianDetectionPower, gaussianDetectionPower, he, hb,
    ← probReal_compl_eq_one_sub measurableSet_Ioi, compl_Ioi]
  exact noise_reflection hs _

theorem chebyshev_blank_exceedance_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : MemLp X 2 P) (hmean : ∫ ω, X ω ∂P = 0)
    (hv : variance X P = s ^ 2) (hs : 0 < s) {k : ℝ} (hk : 0 < k) :
    P {ω | k * s < X ω} ≤ ENNReal.ofReal (1 / k ^ 2) := by
  have h := meas_ge_le_variance_div_sq hX (mul_pos hk hs)
  rw [hv, show s ^ 2 / (k * s) ^ 2 = 1 / k ^ 2 by field_simp] at h
  refine (measure_mono ?_).trans h
  intro ω hω
  simp only [mem_ofPred_eq, hmean, sub_zero]
  exact le_trans (le_of_lt hω) (le_abs_self _)

section ReplicateLimits

open Filter Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : (n : ℕ) → Fin n → Ω → ℝ}
    (hf : ∀ c, f c = b + m * c) (hm : 0 < m) (hs : 0 < s)
    (hL : ∀ n i, MemLp (X n i) 2 P)
    (hi : ∀ n, Pairwise fun i j => IndepFun (X n i) (X n j) P)
    (hv : ∀ n i, variance (X n i) P = s ^ 2)

include hf hm hs hL hi hv

theorem detectionLimit_replicateMean_strictAnti :
    StrictAntiOn (fun n => limitAt f (Real.sqrt (variance (replicateMean (X n)) P)) 3)
      (Ioi 0) := by
  intro i hi' j hj' hij
  change 0 < i at hi'
  change 0 < j at hj'
  dsimp only
  rw [detectionLimit_replicateMean hf hm hs hj' (hL j) (hi j) (hv j),
    detectionLimit_replicateMean hf hm hs hi' (hL i) (hi i) (hv i), detectionLimit_eq hf hm hs]
  exact div_lt_div_of_pos_left (by positivity) (by positivity)
    (Real.sqrt_lt_sqrt (by positivity) (by exact_mod_cast hij))

theorem detectionLimit_replicateMean_tendsto_zero :
    Tendsto (fun n => limitAt f (Real.sqrt (variance (replicateMean (X n)) P)) 3)
      atTop (𝓝 0) := by
  refine ((Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_div_atTop
    (limitAt f s 3)).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact (detectionLimit_replicateMean hf hm hs hn (hL n) (hi n) (hv n)).symm

end ReplicateLimits

end

end FormalChem.AnalyticalChemistry.DetectionLimitsFiguresOfMerit
