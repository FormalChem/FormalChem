import Papers.NH3SynthesisDeepTheory.Common

/-!
# Subsurface exchange and apparent barriers of a dynamic ensemble

## ModelAssumptions

The surface and subsurface exchange fluxes require a vacancy at the destination.
During the isotope transient the subsurface reservoir remains unlabeled.
The ensemble is finite and nonempty, with positive weights and fixed real barriers.
Only the final result allows the weights to vary with inverse temperature.
-/

namespace Papers.NH3SynthesisDeepTheory.SubsurfaceAndDynamicEnsemble

open Filter Set
open scoped Topology

noncomputable section

/-! ### Subsurface exchange -/

/-- At an interior steady state the ratio of the two coverage odds is the rate ratio. -/
theorem subsurface_steady_state_equilibrium_ratio (kIn kOut θs θb : ℝ)
    (hk : 0 < kIn ∧ 0 < kOut) (hs : θs ∈ Ioo (0 : ℝ) 1) (hb : θb ∈ Ioo (0 : ℝ) 1) :
    kIn * θs * (1 - θb) = kOut * θb * (1 - θs) ↔
      θb / (1 - θb) = kIn / kOut * (θs / (1 - θs)) := by
  rw [div_mul_div_comm, div_eq_div_iff (sub_pos.mpr hb.2).ne'
    (mul_pos hk.2 (sub_pos.mpr hs.2)).ne']
  rw [← mul_assoc θb, mul_comm θb kOut, eq_comm]

/-- The flux equation before any branch or coverage constraints are imposed. -/
def steadyStates (kIn kOut : ℝ) : Set (ℝ × ℝ) :=
  {θ | kIn * θ.1 * (1 - θ.2) = kOut * θ.2 * (1 - θ.1)}

/-- Common scaling preserves the whole solution set and the values of every
coverage observable on any fixed branch. No uniqueness assumption is needed. -/
theorem subsurface_steady_state_scale_invariance (kIn kOut s : ℝ) (hs : 0 < s) :
    steadyStates (s * kIn) (s * kOut) = steadyStates kIn kOut ∧
    ∀ (α : Type*) (branch : Set (ℝ × ℝ)) (obs : ℝ × ℝ → α),
      obs '' (branch ∩ steadyStates (s * kIn) (s * kOut)) =
        obs '' (branch ∩ steadyStates kIn kOut) := by
  have he : steadyStates (s * kIn) (s * kOut) = steadyStates kIn kOut := by
    ext θ
    simp only [steadyStates, mem_ofPred_eq, mul_assoc, mul_right_inj' hs.ne']
  exact ⟨he, fun _ _ _ => by rw [he]⟩

def surfaceLabel (Cs r J t : ℝ) : ℝ :=
  r / (r + J) * (1 - Real.exp (-((r + J) / Cs * t)))

def baselineLabel (Cs r t : ℝ) : ℝ := 1 - Real.exp (-(r / Cs * t))

private theorem label_deriv (a : ℝ) :
    HasDerivAt (fun t => 1 - Real.exp (-(a * t))) a 0 := by
  simpa using (((hasDerivAt_id' (0 : ℝ)).const_mul a).fun_neg.exp.const_sub 1)

/-- The isotope curves have the same initial slope. Strict convexity of the
exponential separates them at every positive time. -/
theorem subsurface_transient_initial_slope_and_dilution (Cs r J : ℝ)
    (hCs : 0 < Cs) (hr : 0 < r) (hJ : 0 < J) :
    HasDerivAt (surfaceLabel Cs r J) (r / Cs) 0 ∧
    HasDerivAt (baselineLabel Cs r) (r / Cs) 0 ∧
    (∀ t : ℝ, 0 < t → surfaceLabel Cs r J t < baselineLabel Cs r t) ∧
    Tendsto (surfaceLabel Cs r J) atTop (𝓝 (r / (r + J))) ∧
    r / (r + J) < 1 := by
  have hsum := add_pos hr hJ
  have ha := div_pos hr hsum
  have hb := (div_lt_one hsum).mpr (lt_add_of_pos_right r hJ)
  have hd := div_pos hsum hCs
  have hscale : r / (r + J) * ((r + J) / Cs) = r / Cs := by field_simp
  refine ⟨((label_deriv _).const_mul _).congr_deriv hscale, label_deriv _, ?_, ?_, hb⟩
  · intro t ht
    have h := strictConvexOn_exp.2 (mem_univ _) (mem_univ 0)
      (neg_ne_zero.mpr (mul_pos hd ht).ne') ha (sub_pos.mpr hb) (add_sub_cancel _ _)
    rw [smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_zero, add_zero,
      mul_neg, ← mul_assoc, hscale, Real.exp_zero] at h
    unfold surfaceLabel baselineLabel
    linarith only [h]
  · have h := Real.tendsto_exp_atBot.comp
      (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hd))
    unfold surfaceLabel
    simpa [Function.comp_def] using
      ((tendsto_const_nhds (x := (1 : ℝ))).sub h).const_mul (r / (r + J))

/-! ### Temperature-independent site weights -/

variable {ι : Type*}

def ensembleRate (I : Finset ι) (w E : ι → ℝ) (β : ℝ) : ℝ :=
  ∑ i ∈ I, w i * Real.exp (-β * E i)

def siteProbability (I : Finset ι) (w E : ι → ℝ) (β : ℝ) (i : ι) : ℝ :=
  w i * Real.exp (-β * E i) / ensembleRate I w E β

def meanBarrier (I : Finset ι) (w E : ι → ℝ) (β : ℝ) : ℝ :=
  ∑ i ∈ I, siteProbability I w E β i * E i

def barrierVariance (I : Finset ι) (w E : ι → ℝ) (β : ℝ) : ℝ :=
  ∑ i ∈ I, siteProbability I w E β i * (E i - meanBarrier I w E β) ^ 2

/-- Apparent activation energy extracted from the logarithm of the measured rate. -/
def apparentEa (R : ℝ → ℝ) (β : ℝ) : ℝ := -deriv (fun b => Real.log (R b)) β

private theorem boltzmann_deriv (e β : ℝ) :
    HasDerivAt (fun b => Real.exp (-b * e)) (Real.exp (-β * e) * (-e)) β := by
  simpa using (((hasDerivAt_id' β).fun_neg.mul_const e).exp)

private theorem rate_pos {I : Finset ι} {w : ι → ℝ} (E : ι → ℝ) (β : ℝ)
    (hI : I.Nonempty) (hw : ∀ i ∈ I, 0 < w i) : 0 < ensembleRate I w E β :=
  Finset.sum_pos (fun i hi => mul_pos (hw i hi) (Real.exp_pos _)) hI

private theorem probability_sum (I : Finset ι) (w E : ι → ℝ) (β : ℝ)
    (hr : 0 < ensembleRate I w E β) :
    ∑ i ∈ I, siteProbability I w E β i = 1 := by
  unfold siteProbability
  rw [← Finset.sum_div]
  exact div_self hr.ne'

private theorem rate_deriv (I : Finset ι) (w E : ι → ℝ) (β : ℝ)
    (hr : 0 < ensembleRate I w E β) :
    HasDerivAt (ensembleRate I w E) (-meanBarrier I w E β * ensembleRate I w E β) β := by
  have h := HasDerivAt.fun_sum (u := I)
    (fun i _ => (boltzmann_deriv (E i) β).const_mul (w i))
  apply h.congr_deriv
  rw [neg_mul, meanBarrier, Finset.sum_mul, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold siteProbability
  field_simp

private theorem log_rate_deriv (I : Finset ι) (w E : ι → ℝ) (β : ℝ)
    (hr : 0 < ensembleRate I w E β) :
    HasDerivAt (fun b => Real.log (ensembleRate I w E b)) (-meanBarrier I w E β) β :=
  ((rate_deriv I w E β hr).log hr.ne').congr_deriv (mul_div_cancel_right₀ _ hr.ne')

/-- The negative logarithmic slope is a normalized mean over the active sites. -/
theorem dynamic_ensemble_apparent_ea_mean (ι : Type*) (I : Finset ι) (w E : ι → ℝ)
    (β : ℝ) (hI : I.Nonempty) (hw : ∀ i ∈ I, 0 < w i) :
    0 < ensembleRate I w E β ∧
    (∑ i ∈ I, siteProbability I w E β i) = 1 ∧
    apparentEa (ensembleRate I w E) β = meanBarrier I w E β := by
  have hr := rate_pos E β hI hw
  refine ⟨hr, probability_sum I w E β hr, ?_⟩
  rw [apparentEa, (log_rate_deriv I w E β hr).deriv, neg_neg]

private theorem probability_deriv (I : Finset ι) (w E : ι → ℝ) (β : ℝ) (i : ι)
    (hr : 0 < ensembleRate I w E β) :
    HasDerivAt (fun b => siteProbability I w E b i)
      (siteProbability I w E β i * (meanBarrier I w E β - E i)) β := by
  apply (((boltzmann_deriv (E i) β).const_mul (w i)).fun_div
    (rate_deriv I w E β hr) hr.ne').congr_deriv
  unfold siteProbability
  field_simp
  ring

/-- Center at the mean at the chosen point and keep that center fixed while
differentiating. Each derivative then contributes one negative squared deviation. -/
private theorem apparentEa_deriv (I : Finset ι) (w E : ι → ℝ) (β : ℝ)
    (hI : I.Nonempty) (hw : ∀ i ∈ I, 0 < w i) :
    HasDerivAt (apparentEa (ensembleRate I w E)) (-barrierVariance I w E β) β := by
  let m := meanBarrier I w E β
  have hcenter : apparentEa (ensembleRate I w E) =
      fun b => (∑ i ∈ I, siteProbability I w E b i * (E i - m)) + m := by
    funext b
    obtain ⟨_, hp, he⟩ := dynamic_ensemble_apparent_ea_mean ι I w E b hI hw
    rw [he]
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hp, one_mul, sub_add_cancel]
    rfl
  rw [hcenter, barrierVariance, ← Finset.sum_neg_distrib]
  apply HasDerivAt.add_const
  apply HasDerivAt.fun_sum
  intro i _
  apply ((probability_deriv I w E β i (rate_pos E β hI hw)).mul_const (E i - m)).congr_deriv
  unfold m
  ring

private theorem uniform_barriers (I : Finset ι) (w E : ι → ℝ)
    (hI : I.Nonempty) (hw : ∀ i ∈ I, 0 < w i)
    (hu : ¬ ∃ i ∈ I, ∃ j ∈ I, E i ≠ E j) :
    ∃ c, (∀ i ∈ I, E i = c) ∧ ∀ b, meanBarrier I w E b = c := by
  obtain ⟨j, hj⟩ := hI
  have he (i : ι) (hi : i ∈ I) : E i = E j :=
    by_contra fun h => hu ⟨i, hi, j, hj, h⟩
  refine ⟨E j, he, fun b => ?_⟩
  calc
    _ = ∑ i ∈ I, siteProbability I w E b i * E j :=
      Finset.sum_congr rfl fun i hi => by rw [he i hi]
    _ = E j := by
      rw [← Finset.sum_mul, probability_sum I w E b (rate_pos E b ⟨j, hj⟩ hw), one_mul]

private theorem variance_sign (I : Finset ι) (w E : ι → ℝ) (β : ℝ)
    (hI : I.Nonempty) (hw : ∀ i ∈ I, 0 < w i) :
    0 ≤ barrierVariance I w E β ∧
    (0 < barrierVariance I w E β ↔ ∃ i ∈ I, ∃ j ∈ I, E i ≠ E j) := by
  have hp (i : ι) (hi : i ∈ I) : 0 < siteProbability I w E β i :=
    div_pos (mul_pos (hw i hi) (Real.exp_pos _)) (rate_pos E β hI hw)
  have hn (i : ι) (hi : i ∈ I) :=
    mul_nonneg (hp i hi).le (sq_nonneg (E i - meanBarrier I w E β))
  refine ⟨Finset.sum_nonneg hn, ?_, ?_⟩
  · intro hv
    by_contra hu
    obtain ⟨c, he, hm⟩ := uniform_barriers I w E hI hw hu
    apply hv.ne'
    exact Finset.sum_eq_zero fun i hi => by simp [he i hi, hm]
  · rintro ⟨i, hi, j, hj, hij⟩
    apply Finset.sum_pos' hn
    by_cases he : E i = meanBarrier I w E β
    · have hj' : E j ≠ meanBarrier I w E β := fun h => hij (he.trans h.symm)
      exact ⟨j, hj, mul_pos (hp j hj) (sq_pos_of_ne_zero (sub_ne_zero.mpr hj'))⟩
    · exact ⟨i, hi, mul_pos (hp i hi) (sq_pos_of_ne_zero (sub_ne_zero.mpr he))⟩

/-- Both strict signs, strict convexity and strict increase with temperature
for β = c/T have the same necessary and sufficient condition. -/
theorem dynamic_ensemble_non_arrhenius_convexity (ι : Type*) (I : Finset ι) (w E : ι → ℝ)
    (β : ℝ) (hI : I.Nonempty) (hw : ∀ i ∈ I, 0 < w i) :
    deriv (apparentEa (ensembleRate I w E)) β = -barrierVariance I w E β ∧
    deriv (apparentEa (ensembleRate I w E)) β ≤ 0 ∧
    deriv (deriv (fun b => Real.log (ensembleRate I w E b))) β = barrierVariance I w E β ∧
    0 ≤ deriv (deriv (fun b => Real.log (ensembleRate I w E b))) β ∧
    (deriv (apparentEa (ensembleRate I w E)) β < 0 ↔ ∃ i ∈ I, ∃ j ∈ I, E i ≠ E j) ∧
    (0 < deriv (deriv (fun b => Real.log (ensembleRate I w E b))) β ↔
      ∃ i ∈ I, ∃ j ∈ I, E i ≠ E j) ∧
    ConvexOn ℝ univ (fun b => Real.log (ensembleRate I w E b)) ∧
    (StrictConvexOn ℝ univ (fun b => Real.log (ensembleRate I w E b)) ↔
      ∃ i ∈ I, ∃ j ∈ I, E i ≠ E j) ∧
    ∀ c : ℝ, 0 < c → (StrictMonoOn (fun T => apparentEa (ensembleRate I w E) (c / T)) (Ioi 0) ↔
      ∃ i ∈ I, ∃ j ∈ I, E i ≠ E j) := by
  let L := fun b => Real.log (ensembleRate I w E b)
  have hd : Differentiable ℝ L := fun b =>
    (log_rate_deriv I w E b (rate_pos E b hI hw)).differentiableAt
  have h₂ (b : ℝ) : HasDerivAt (deriv L) (barrierVariance I w E b) b := by
    simpa only [apparentEa, neg_neg, L] using (apparentEa_deriv I w E b hI hw).fun_neg
  have hs := variance_sign I w E β hI hw
  have he := (apparentEa_deriv I w E β hI hw).deriv
  have hc : ConvexOn ℝ univ L := convexOn_univ_of_deriv2_nonneg hd
    (fun b => (h₂ b).differentiableAt)
    (fun b => (variance_sign I w E b hI hw).1.trans_eq (h₂ b).deriv.symm)
  have hstrict (h : ∃ i ∈ I, ∃ j ∈ I, E i ≠ E j) : StrictConvexOn ℝ univ L :=
    strictConvexOn_univ_of_deriv2_pos hd.continuous fun b =>
      ((variance_sign I w E b hI hw).2.mpr h).trans_eq (h₂ b).deriv.symm
  have htemp (c : ℝ) (hc' : 0 < c) (h : StrictConvexOn ℝ univ L) :
      StrictMonoOn (fun T => apparentEa (ensembleRate I w E) (c / T)) (Ioi 0) := by
    intro T hT U _ hTU
    exact neg_lt_neg (h.strictMonoOn_deriv (fun b _ => hd b) (mem_univ _) (mem_univ _)
      (div_lt_div_of_pos_left hc' hT hTU))
  have distinct (c : ℝ)
      (h : StrictMonoOn (fun T => apparentEa (ensembleRate I w E) (c / T)) (Ioi 0)) :
      ∃ i ∈ I, ∃ j ∈ I, E i ≠ E j := by
    by_contra hu
    obtain ⟨d, _, hm⟩ := uniform_barriers I w E hI hw hu
    have hconst (b : ℝ) : apparentEa (ensembleRate I w E) b = d :=
      (dynamic_ensemble_apparent_ea_mean ι I w E b hI hw).2.2.trans (hm b)
    have hlt := h (mem_Ioi.mpr one_pos) (mem_Ioi.mpr two_pos) one_lt_two
    exact hlt.ne ((hconst (c / 1)).trans (hconst (c / 2)).symm)
  refine ⟨he, ?_, (h₂ β).deriv, ?_, ?_, ?_, hc,
    ⟨fun h => distinct 1 (htemp 1 one_pos h), hstrict⟩,
    fun c h => ⟨distinct c, fun he' => htemp c h (hstrict he')⟩⟩
  · exact he.symm ▸ neg_nonpos.mpr hs.1
  · exact (h₂ β).deriv.symm ▸ hs.1
  · rw [he, neg_lt_zero]
    exact hs.2
  · exact (h₂ β).deriv.symm ▸ hs.2

/-! ### Site weights depending on inverse temperature -/

def variableRate (I : Finset ι) (w : ι → ℝ → ℝ) (E : ι → ℝ) (β : ℝ) : ℝ :=
  ensembleRate I (fun i => w i β) E β

/-- Only positivity and differentiability at the observation point are needed
for the correction from the logarithmic derivatives of the site weights. -/
theorem dynamic_ensemble_temp_dependent_weight_shift (ι : Type*) (I : Finset ι)
    (w : ι → ℝ → ℝ) (E : ι → ℝ) (β : ℝ) (hI : I.Nonempty)
    (hw : ∀ i ∈ I, 0 < w i β) (hd : ∀ i ∈ I, DifferentiableAt ℝ (w i) β) :
    0 < variableRate I w E β ∧
    apparentEa (variableRate I w E) β = meanBarrier I (fun i => w i β) E β -
      ∑ i ∈ I, siteProbability I (fun j => w j β) E β i * (deriv (w i) β / w i β) := by
  have hr : 0 < variableRate I w E β := rate_pos E β hI hw
  have h : HasDerivAt (variableRate I w E)
      (∑ i ∈ I, (deriv (w i) β * Real.exp (-β * E i) +
        w i β * (Real.exp (-β * E i) * (-E i)))) β :=
    HasDerivAt.fun_sum (u := I) fun i hi =>
      (hd i hi).hasDerivAt.fun_mul (boltzmann_deriv (E i) β)
  refine ⟨hr, ?_⟩
  rw [apparentEa, (h.log hr.ne').deriv, meanBarrier, ← Finset.sum_sub_distrib,
    Finset.sum_div, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  unfold siteProbability
  unfold variableRate at hr ⊢
  field_simp [(hw i hi).ne']
  ring

end
end Papers.NH3SynthesisDeepTheory.SubsurfaceAndDynamicEnsemble
