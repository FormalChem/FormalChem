module

public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
public import FormalChem.Kinetics.MeanFieldLimit.Fluctuations

/-!
# Mean-field scaling of chemical jump processes

The volume converts molecular counts into concentrations. A reaction with jump
vector ν therefore contributes ν/V to the concentration at each firing.

## Physical Scope
- Quantities use the units and types declared by this module.
- Positivity and regularity hypotheses mark its admissible regime.
- Equations follow the stated coordinates and constitutive conventions.
- Results cover the finite or asymptotic regime in their hypotheses.
- Behavior outside those hypotheses is not inferred by these results.
-/

@[expose] public section

noncomputable section

namespace FormalChem.Kinetics.MeanFieldLimit

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped BigOperators Matrix ENNReal NNReal

variable {R : Type*}
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
private theorem square_tail_ae {U : Ω → ℝ} (hu : ∀ᵐ ω ∂μ, 0 ≤ U ω)
    (hi : Integrable (fun ω => U ω ^ 2) μ) {ε : ℝ} (hε : 0 < ε) :
    μ.real {ω | ε ≤ U ω} ≤ (∫ ω, U ω ^ 2 ∂μ) / ε ^ 2 := by
  have h := mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall (fun ω => sq_nonneg (U ω))) hi (ε ^ 2)
  have he : {ω | ε ^ 2 ≤ U ω ^ 2} =ᵐ[μ] {ω | ε ≤ U ω} := by
    filter_upwards [hu] with ω hω
    exact sq_le_sq₀ hε.le hω
  rw [measureReal_congr he] at h
  exact (le_div_iff₀ (sq_pos_of_pos hε)).2 (by linarith)

omit [IsProbabilityMeasure μ] in
/-- A scalar form of Markov's inequality for the square of a nonnegative error. -/
theorem square_tail {U : Ω → ℝ} (hu : ∀ ω, 0 ≤ U ω)
    (hi : Integrable (fun ω => U ω ^ 2) μ) {ε : ℝ} (hε : 0 < ε) :
    μ.real {ω | ε ≤ U ω} ≤ (∫ ω, U ω ^ 2 ∂μ) / ε ^ 2 :=
  square_tail_ae (Eventually.of_forall hu) hi hε

section Paths

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Supremum of the path norm on the finite time horizon. The path estimates
require this set of values to be bounded above almost surely. -/
def pathSup (T : ℝ) (f : ℝ → E) := sSup ((fun s => ‖f s‖) '' Icc 0 T)

omit [NormedSpace ℝ E] in
private theorem sup_nonneg {T : ℝ} (hT : 0 ≤ T) {f : ℝ → E}
    (hb : BddAbove ((fun s => ‖f s‖) '' Icc 0 T)) :
    0 ≤ pathSup T f :=
  (norm_nonneg _).trans (le_csSup hb ⟨0, ⟨le_rfl, hT⟩, rfl⟩)

/-- Integral Grönwall for right-continuous paths, including jump discontinuities. -/
private theorem integral_gronwall {g : ℝ → ℝ} {a L T : ℝ} (ha : 0 ≤ a)
    (hL : 0 ≤ L) (hT : 0 ≤ T) (hg : ∀ s, 0 ≤ g s)
    (hi : ∀ t ∈ Icc 0 T, IntervalIntegrable g volume 0 t)
    (hm : AEStronglyMeasurable g volume)
    (hc : ∀ s ∈ Ico 0 T, ContinuousWithinAt g (Ici s) s)
    (hh : ∀ t ∈ Icc 0 T, g t ≤ a + L * ∫ s in 0..t, g s) :
    ∀ t ∈ Icc 0 T, g t ≤ Real.exp (L*T) * a := by
  let u := fun t => a + L * ∫ s in 0..t, g s
  have hn (t : ℝ) (ht : t ∈ Icc 0 T) : 0 ≤ u t :=
    add_nonneg ha (mul_nonneg hL (intervalIntegral.integral_nonneg ht.1 (fun s _ => hg s)))
  have c : ContinuousOn u (Icc 0 T) := by
    have := intervalIntegral.continuousOn_primitive_interval' (hi T ⟨hT, le_rfl⟩) left_mem_uIcc
    rw [uIcc_of_le hT] at this
    exact continuousOn_const.add (continuousOn_const.mul this)
  have d (t : ℝ) (ht : t ∈ Ico 0 T) : HasDerivWithinAt u (L*g t) (Ici t) t := by
    have hd := intervalIntegral.integral_hasDerivWithinAt_right
      (s := Ici t) (hi t ⟨ht.1, ht.2.le⟩) hm.stronglyMeasurableAtFilter
          ((hc t ht).mono Ioi_subset_Ici_self)
    exact (hd.const_mul L).const_add a
  have b (t : ℝ) (ht : t ∈ Ico 0 T) : ‖L*g t‖ ≤ L * ‖u t‖ + 0 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hL (hg _)), Real.norm_eq_abs,
      abs_of_nonneg (hn _ ⟨ht.1, ht.2.le⟩), add_zero]
    exact mul_le_mul_of_nonneg_left (hh _ ⟨ht.1, ht.2.le⟩) hL
  intro t ht
  have hp := norm_le_gronwallBound_of_norm_deriv_right_le c d
    (δ := a) (by simp [u, abs_of_nonneg ha]) b t ht
  rw [Real.norm_eq_abs, abs_of_nonneg (hn _ ht), gronwallBound_ε0, sub_zero] at hp
  calc
    g t ≤ u t := hh t ht
    _ ≤ a * Real.exp (L*t) := hp
    _ ≤ a * Real.exp (L*T) := by gcongr; exact ht.2
    _ = _ := mul_comm ..

/-- Stability for two integral equations driven by the same drift, where the
first equation also contains the compensated reaction noise. -/
theorem jump_path_bound {X c M : ℝ → E} {F : E → E} {L T : ℝ}
    (hL : 0 ≤ L) (hT : 0 ≤ T) (lip : ∀ x y, ‖F x - F y‖ ≤ L * ‖x - y‖)
    (hX : ∀ t ∈ Icc 0 T, X t = X 0 + (∫ s in 0..t, F (X s)) + M t)
    (hc : ∀ t ∈ Icc 0 T, c t = c 0 + ∫ s in 0..t, F (c s))
    (hI : ∀ t ∈ Icc 0 T, IntervalIntegrable (fun s => F (X s)) volume 0 t ∧
      IntervalIntegrable (fun s => F (c s)) volume 0 t ∧
      IntervalIntegrable (fun s => ‖X s - c s‖) volume 0 t)
    (hm : AEStronglyMeasurable (fun s => ‖X s - c s‖) volume)
    (hr : ∀ s ∈ Ico 0 T, ContinuousWithinAt (fun t => ‖X t - c t‖) (Ici s) s)
    (hb : BddAbove ((fun s => ‖M s‖) '' Icc 0 T)) :
    pathSup T (fun s => X s-c s) ≤ Real.exp (L*T) * (‖X 0-c 0‖ + pathSup T M) := by
  apply csSup_le ((nonempty_Icc.mpr hT).image _)
  rintro _ ⟨t, ht, rfl⟩
  apply integral_gronwall (add_nonneg (norm_nonneg _) (sup_nonneg hT hb)) hL hT
    (fun s => norm_nonneg (X s-c s)) (fun t ht => (hI t ht).2.2) hm hr _ t ht
  intro s hs
  obtain ⟨h₁,h₂,h₃⟩ := hI s hs
  have he : X s-c s = (X 0-c 0) + M s + ∫ u in 0..s, F (X u)-F (c u) := by
    rw [intervalIntegral.integral_sub h₁ h₂, hX s hs, hc s hs]
    abel
  have hd := intervalIntegral.norm_integral_le_of_norm_le hs.1
    (Eventually.of_forall (fun u _ => lip (X u) (c u))) (h₃.const_mul L)
  rw [intervalIntegral.integral_const_mul] at hd
  calc
    ‖X s-c s‖ ≤ ‖X 0-c 0‖ + ‖M s‖ + ‖∫ u in 0..s, F (X u)-F (c u)‖ := by
      rw [he]; exact (norm_add_le ..).trans (add_le_add_left (norm_add_le ..) _)
    _ ≤ _ := add_le_add (add_le_add_right (le_csSup hb ⟨s, hs, rfl⟩) _) hd

omit [IsProbabilityMeasure μ] [NormedSpace ℝ E] in
/-- The common-initial-value mean-square estimate after taking expectations
of the pathwise Grönwall estimate. -/
theorem uniform_mean_square {X : Ω → ℝ → E} {c : ℝ → E} {M : Ω → ℝ → E}
    {L T C V : ℝ} (hT : 0 ≤ T)
    (hb : ∀ᵐ ω ∂μ, BddAbove ((fun s => ‖X ω s - c s‖) '' Icc 0 T))
    (_hM : ∀ᵐ ω ∂μ, BddAbove ((fun s => ‖M ω s‖) '' Icc 0 T))
    (herror : Integrable (fun ω => pathSup T (fun s => X ω s - c s) ^ 2) μ)
    (hpath : ∀ᵐ ω ∂μ, pathSup T (fun s => X ω s - c s) ≤ Real.exp (L * T) * pathSup T (M ω))
    (hi : Integrable (fun ω => pathSup T (M ω) ^ 2) μ)
    (hC : (∫ ω, pathSup T (M ω) ^ 2 ∂μ) ≤ C / V) :
    (∫ ω, pathSup T (fun s => X ω s-c s)^2 ∂μ) ≤ Real.exp (2*L*T)*C/V := by
  have he : Real.exp (2*L*T) = Real.exp (L*T)^2 := by
    rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
  rw [he, mul_div_assoc]
  apply le_trans _ (mul_le_mul_of_nonneg_left hC (sq_nonneg _))
  rw [← integral_const_mul]
  apply integral_mono_ae herror (hi.const_mul _)
  filter_upwards [hpath, hb] with ω hω hbounded
  rw [← mul_pow]
  exact pow_le_pow_left₀ (sup_nonneg hT hbounded) hω 2

omit [NormedSpace ℝ E] in
/-- Uniform mean square bound including the initial error. -/
theorem uniform_mean_square_initial {X : Ω → ℝ → E} {c : ℝ → E} {M : Ω → ℝ → E}
    {a L T C V : ℝ} (hT : 0 ≤ T)
    (hb : ∀ᵐ ω ∂μ, BddAbove ((fun s => ‖X ω s - c s‖) '' Icc 0 T))
    (_hM : ∀ᵐ ω ∂μ, BddAbove ((fun s => ‖M ω s‖) '' Icc 0 T))
    (herror : Integrable (fun ω => pathSup T (fun s => X ω s - c s) ^ 2) μ)
    (hpath : ∀ᵐ ω ∂μ, pathSup T (fun s => X ω s - c s) ≤ Real.exp (L * T) * (a + pathSup T (M ω)))
    (hi : Integrable (fun ω => pathSup T (M ω) ^ 2) μ)
    (hC : (∫ ω, pathSup T (M ω) ^ 2 ∂μ) ≤ C / V) :
    (∫ ω, pathSup T (fun s => X ω s-c s)^2 ∂μ) ≤ 2*Real.exp (2*L*T)*(a^2+C/V) := by
  have he : Real.exp (2*L*T) = Real.exp (L*T)^2 := by
    rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
  have hp : 0 ≤ 2 * Real.exp (L*T)^2 := by positivity
  rw [he]
  apply le_trans _ (mul_le_mul_of_nonneg_left (add_le_add_right hC (a^2)) hp)
  have e : (∫ _ : Ω, a^2 ∂μ) = a^2 := by simp
  rw [← e, ← integral_add (integrable_const _) hi, ← integral_const_mul]
  apply integral_mono_ae herror
    (((integrable_const _).add hi).const_mul _)
  filter_upwards [hpath, hb] with ω hω hbounded
  have hh := pow_le_pow_left₀ (sup_nonneg hT hbounded) hω 2
  rw [mul_pow] at hh
  apply hh.trans
  change _ ≤ (2 * _ ^ 2) * (a ^ 2 + pathSup T (M ω)^2)
  nlinarith [mul_nonneg (sq_nonneg (Real.exp (L*T))) (sq_nonneg (a-pathSup T (M ω)))]

omit [NormedSpace ℝ E] [IsProbabilityMeasure μ] in
/-- Probability bound for the maximal trajectory deviation. -/
theorem kurtz_probability_bound {X : Ω → ℝ → E} {c : ℝ → E} {T C V ε : ℝ}
    (hT : 0 ≤ T) (hε : 0 < ε)
    (hb : ∀ᵐ ω ∂μ, BddAbove ((fun s => ‖X ω s - c s‖) '' Icc 0 T))
    (hi : Integrable (fun ω => pathSup T (fun s => X ω s - c s) ^ 2) μ)
    (h : (∫ ω, pathSup T (fun s => X ω s - c s) ^ 2 ∂μ) ≤ C / V) :
    μ.real {ω | ε ≤ pathSup T (fun s => X ω s-c s)} ≤ C / (ε^2 * V) := by
  apply (square_tail_ae (hb.mono fun _ hω => sup_nonneg hT hω) hi hε).trans
  exact (div_le_div_of_nonneg_right h (sq_nonneg _)).trans_eq (by ring)

omit [NormedSpace ℝ E] [IsProbabilityMeasure μ] in
/-- The uniform root mean square error is of inverse square root order in volume. -/
theorem uniform_rms_rate {X : ℕ → Ω → ℝ → E} {c : ℝ → E} {T C : ℝ}
    (_hT : 0 ≤ T) (hC : 0 ≤ C)
    (_hb : ∀ V : ℕ, 0 < V → ∀ᵐ ω ∂μ, BddAbove ((fun s => ‖X V ω s - c s‖) '' Icc 0 T))
    (_hi : ∀ V : ℕ, 0 < V → Integrable (fun ω => pathSup T (fun s => X V ω s - c s) ^ 2) μ)
    (h : ∀ V : ℕ, 0 < V → (∫ ω, pathSup T (fun t => X V ω t - c t) ^ 2 ∂μ) ≤ C / V) :
    (fun V : ℕ => Real.sqrt (∫ ω, pathSup T (fun t => X V ω t-c t)^2 ∂μ)) =O[atTop]
      (fun V : ℕ => (Real.sqrt V)⁻¹) := by
  apply Asymptotics.isBigO_iff.mpr
  refine ⟨Real.sqrt C, ?_⟩
  filter_upwards [eventually_gt_atTop 0] with V hV
  have bound := Real.sqrt_le_sqrt (h V hV)
  rw [Real.sqrt_div hC] at bound
  simpa [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), div_eq_mul_inv] using bound

omit [NormedSpace ℝ E] [IsProbabilityMeasure μ] in
/-- The density process converges uniformly in probability. -/
theorem kurtz_uniform_lln {X : ℕ → Ω → ℝ → E} {c : ℝ → E} {T C ε : ℝ}
    (hT : 0 ≤ T) (hε : 0 < ε)
    (hb : ∀ V : ℕ, 0 < V → ∀ᵐ ω ∂μ, BddAbove ((fun s => ‖X V ω s - c s‖) '' Icc 0 T))
    (hi : ∀ V, Integrable (fun ω => pathSup T (fun s => X V ω s - c s) ^ 2) μ)
    (h : ∀ V : ℕ, 0 < V → (∫ ω, pathSup T (fun s => X V ω s - c s) ^ 2 ∂μ) ≤ C / V) :
    Tendsto (fun V : ℕ => μ.real {ω | ε ≤ pathSup T (fun s => X V ω s-c s)})
      atTop (𝓝 0) := by
  have hh := (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop :
    Tendsto (fun V : ℕ => (V : ℝ)⁻¹) atTop (𝓝 0)).const_mul (C / ε^2)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using hh : Tendsto (fun V : ℕ => C / ε^2 * (V : ℝ)⁻¹) atTop (𝓝 0))
    (Eventually.of_forall fun _ => ENNReal.toReal_nonneg)
  filter_upwards [eventually_gt_atTop 0] with V hv
  exact (kurtz_probability_bound hT hε (hb V hv) (hi V) (h V hv)).trans_eq
    (by simp only [div_eq_mul_inv, mul_inv_rev]; ring)

end Paths

section Maximal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable {ℱ : Filtration ℝ ‹MeasurableSpace Ω›} {M : ℝ → Ω → E}

private def gridMax (Y : ℝ → Ω → ℝ) (s : Finset ℝ) : Ω → ℝ :=
  s.fold (· ⊔ ·) 0 Y

omit [IsProbabilityMeasure μ] [CompleteSpace E] in
private theorem gridMax_data (hM : Martingale M ℱ μ) (h₂ : ∀ t, MemLp (M t) 2 μ)
    (s : Finset ℝ) (t : ℝ) (hs : ∀ a ∈ s, a ≤ t) :
    let H := gridMax (fun a ω => ‖M a ω‖) s
    MemLp H 2 μ ∧ StronglyMeasurable[ℱ t] H ∧ ∀ ω, 0 ≤ H ω := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨MemLp.zero, stronglyMeasurable_zero, fun _ => le_rfl⟩
  | @insert a s ha ih =>
    obtain ⟨h₁,h₂',h₃⟩ := ih (fun i hi => hs i (Finset.mem_insert_of_mem hi))
    simp only [gridMax, Finset.fold_insert ha] at *
    refine ⟨(h₂ a).norm.sup h₁, ?_, fun ω => (h₃ ω).trans (le_max_right ..)⟩
    let := ℱ t
    exact ((hM.stronglyMeasurable a).mono (ℱ.mono (hs a (Finset.mem_insert_self ..)))).norm.sup h₂'

/-- Doob's square maximal estimate on an arbitrary finite observation grid.
At each new record, the increase in the running maximum is measurable at the
record time, so the terminal conditional expectation bounds its contribution. -/
private theorem finite_doob (hM : Martingale M ℱ μ) (h₂ : ∀ t, MemLp (M t) 2 μ)
    (s : Finset ℝ) (T : ℝ) (hs : ∀ a ∈ s, a ≤ T) :
    (∫ ω, gridMax (fun a w => ‖M a w‖) s ω ^ 2 ∂μ) ≤ 4 * ∫ ω, ‖M T ω‖ ^ 2 ∂μ := by
  classical
  let Y := fun t ω => ‖M t ω‖
  have weak (u : Finset ℝ) (hu : ∀ a ∈ u, a ≤ T) :
      (∫ ω, gridMax Y u ω ^ 2 ∂μ) ≤ 2 * ∫ ω, gridMax Y u ω * Y T ω ∂μ := by
    induction u using Finset.induction_on_max with
    | empty => simp [gridMax]
    | insert a u hlt ih =>
      let H := gridMax Y u
      let K := Y a ⊔ H
      have ha : a ≤ T := hu a (Finset.mem_insert_self ..)
      have hprev := ih (fun b hb => hu b (Finset.mem_insert_of_mem hb))
      obtain ⟨hH,mH,_nH⟩ := gridMax_data hM h₂ u a (fun b hb => (hlt b hb).le)
      have hK : MemLp K 2 μ := (h₂ a).norm.sup hH
      let d := K - H
      have hd : MemLp d 2 μ := hK.sub hH
      have md : StronglyMeasurable[ℱ a] d := by
        let := ℱ a
        exact ((hM.stronglyMeasurable a).norm.sup mH).sub mH
      have dn (ω : Ω) : 0 ≤ d ω := sub_nonneg.mpr (le_max_right ..)
      have key : (∫ ω, d ω * Y a ω ∂μ) ≤ ∫ ω, d ω * Y T ω ∂μ := by
        have pull := condExp_mul_of_stronglyMeasurable_left md
          (hd.integrable_mul (h₂ T).norm) ((hM.integrable T).norm)
        change _ ≤ ∫ ω, (d * Y T) ω ∂μ
        rw [← integral_condExp (f := d * Y T) (ℱ.le a)]
        apply integral_mono_ae (hd.integrable_mul (h₂ a).norm) integrable_condExp
        filter_upwards [pull, hM.condExp_ae_eq ha, norm_condExp_le (m := ℱ a) (μ := μ) (M T)]
          with ω h₁ h₂' h₃
        rw [h₁]
        rw [h₂'] at h₃
        exact mul_le_mul_of_nonneg_left h₃ (dn ω)
      have step : (∫ ω, K ω ^ 2 ∂μ) ≤
          (∫ ω, H ω ^ 2 ∂μ) + 2 * ∫ ω, d ω * Y a ω ∂μ := by
        change _ ≤ (∫ ω, H ω^2 ∂μ) + 2 * ∫ ω, (d * Y a) ω ∂μ
        rw [← integral_const_mul, ← integral_add hH.integrable_sq
          ((hd.integrable_mul (h₂ a).norm).const_mul 2)]
        apply integral_mono hK.integrable_sq (hH.integrable_sq.add
          ((hd.integrable_mul (h₂ a).norm).const_mul 2))
        intro ω
        change max (Y a ω) (H ω) ^ 2 ≤ H ω ^ 2 + 2 * ((max (Y a ω) (H ω) - H ω) * Y a ω)
        rcases le_total (Y a ω) (H ω) with h|h
        · simp [max_eq_right h]
        · rw [max_eq_left h]; nlinarith [sq_nonneg (Y a ω - H ω)]
      have split : (∫ ω, d ω * Y T ω ∂μ) =
          (∫ ω, K ω * Y T ω ∂μ) - ∫ ω, H ω * Y T ω ∂μ := by
        simp only [d, Pi.sub_apply, sub_mul]
        exact integral_sub (hK.integrable_mul (h₂ T).norm) (hH.integrable_mul (h₂ T).norm)
      rw [show gridMax Y (insert a u) = K by simp [K, H, gridMax, Finset.fold_insert_idem]]
      change (∫ ω, H ω ^ 2 ∂μ) ≤ _ at hprev
      linarith
  obtain ⟨hH,_,_⟩ := gridMax_data hM h₂ s T hs
  have bound : 2 * (∫ ω, gridMax Y s ω * Y T ω ∂μ) ≤
      (∫ ω, gridMax Y s ω ^ 2 ∂μ)/2 + 2 * ∫ ω, Y T ω ^ 2 ∂μ := by
    rw [← integral_const_mul, ← integral_div, ← integral_const_mul, ← integral_add
      (hH.integrable_sq.div_const 2) ((h₂ T).norm.integrable_sq.const_mul 2)]
    apply integral_mono ((hH.integrable_mul (h₂ T).norm).const_mul 2)
      ((hH.integrable_sq.div_const 2).add ((h₂ T).norm.integrable_sq.const_mul 2))
    intro ω
    change 2 * (gridMax Y s ω * Y T ω) ≤ gridMax Y s ω ^ 2 / 2 + 2 * Y T ω ^ 2
    nlinarith [sq_nonneg (gridMax Y s ω - 2 * Y T ω)]
  linarith [weak s hs]

private noncomputable def timeGrid (T : ℝ) (n : ℕ) : Finset ℝ :=
  (Finset.range (⌈T*n⌉₊+1)).image (fun k : ℕ => min T ((k : ℝ) / n))

omit [MeasurableSpace Ω] in
private theorem grid_bounds (Y : ℝ → Ω → ℝ) (s : Finset ℝ) (ω : Ω) (b : ℝ)
    (hb : 0 ≤ b) (h : ∀ i ∈ s, Y i ω ≤ b) :
    (∀ i ∈ s, Y i ω ≤ gridMax Y s ω) ∧ gridMax Y s ω ≤ b := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa [gridMax] using hb
  | @insert a s ha ih =>
    obtain ⟨h₁,h₂⟩ := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    have e : gridMax Y (insert a s) ω = max (Y a ω) (gridMax Y s ω) := by
      simp [gridMax, Finset.fold_insert ha]
    rw [e]
    constructor
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact le_max_left ..
      · exact (h₁ i hi).trans (le_max_right ..)
    · exact max_le (h a (Finset.mem_insert_self ..)) h₂

private theorem timeGrid_mem {T : ℝ} (hT : 0 ≤ T) (n : ℕ) (i : ℝ)
    (hi : i ∈ timeGrid T n) : i ∈ Icc 0 T := by
  obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hi
  exact ⟨le_min hT (by positivity), min_le_left ..⟩

omit [IsProbabilityMeasure μ] [CompleteSpace E] [NormedSpace ℝ E] in
private theorem grid_converges (M : ℝ → Ω → E) (hc : ∀ᵐ ω ∂μ, IsCadlag (fun t => M t ω))
    {T : ℝ} (hT : 0 ≤ T) : ∀ᵐ ω ∂μ,
      Tendsto (fun n => gridMax (fun t w => ‖M t w‖) (timeGrid T n) ω) atTop
        (𝓝 (pathSup T (fun t => M t ω))) := by
  classical
  let Y := fun t ω => ‖M t ω‖
  let S := fun ω => pathSup T (fun t => M t ω)
  filter_upwards [hc] with ω hω
  have hb := (isBounded_image_of_isCadlag_of_isCompact
    (hω.continuous_comp continuous_norm) (s := Icc 0 T) isCompact_Icc).bddAbove
  have bounds (n : ℕ) := grid_bounds Y (timeGrid T n) ω (S ω) (sup_nonneg hT hb)
    (fun i hi => le_csSup hb ⟨i, timeGrid_mem hT n i hi, rfl⟩)
  apply tendsto_order.mpr
  constructor
  · intro b h
    obtain ⟨_,⟨u,hu,rfl⟩,lt⟩ := exists_lt_of_lt_csSup
      ((nonempty_Icc.mpr hT).image (fun t => ‖M t ω‖)) h
    let g := fun n : ℕ => min T ((⌈u*n⌉₊ : ℝ) / n)
    have hg : Tendsto g atTop (𝓝 u) := by
      have hu' := (tendsto_nat_ceil_mul_div_atTop hu.1).comp tendsto_natCast_atTop_atTop
      simpa [g, min_eq_right hu.2, Function.comp_def] using (tendsto_const_nhds (x := T)).min hu'
    have hg' : Tendsto g atTop (𝓝[≥] u) := tendsto_nhdsWithin_iff.mpr ⟨hg, by
      filter_upwards [eventually_gt_atTop 0] with n hn
      exact le_min hu.2 ((le_div_iff₀ (by exact_mod_cast hn : (0 : ℝ) < n)).mpr (Nat.le_ceil _))⟩
    have ht := (continuousWithinAt_Ioi_iff_Ici.mp (hω.isRightContinuous u)).norm.tendsto.comp hg'
    filter_upwards [ht.eventually (lt_mem_nhds lt)] with n hn
    apply lt_of_lt_of_le hn ((bounds n).1 (g n) ?_)
    exact Finset.mem_image.mpr ⟨⌈u*n⌉₊, Finset.mem_range.mpr (Nat.lt_succ_of_le
      (Nat.ceil_mono (mul_le_mul_of_nonneg_right hu.2 (Nat.cast_nonneg _)))), rfl⟩
  · intro b h
    exact Eventually.of_forall fun n => (bounds n).2.trans_lt h

omit [IsProbabilityMeasure μ] [CompleteSpace E] [NormedSpace ℝ E] in
private theorem pathSup_measurable (X : ℝ → Ω → E) (hm : ∀ t, AEStronglyMeasurable (X t) μ)
    (hc : ∀ᵐ ω ∂μ, IsCadlag (fun t => X t ω)) {T : ℝ} (hT : 0 ≤ T) :
    AEStronglyMeasurable (fun ω => pathSup T (fun t => X t ω)) μ := by
  classical
  have hg (s : Finset ℝ) : AEStronglyMeasurable (gridMax (fun t ω => ‖X t ω‖) s) μ := by
    induction s using Finset.induction_on with
    | empty => exact aestronglyMeasurable_const
    | insert a s ha ih =>
      simpa only [gridMax, Finset.fold_insert ha] using (hm a).norm.sup ih
  exact aestronglyMeasurable_of_tendsto_ae _ (fun n => hg (timeGrid T n)) (grid_converges X hc hT)

/-- Continuous-time Doob L² inequality. Right continuity recovers the path
supremum from finite grids, including the right endpoint. Fatou's lemma also
gives integrability of the squared supremum. -/
theorem doob_path_square (hM : Martingale M ℱ μ) (h₂ : ∀ t, MemLp (M t) 2 μ)
    (hc : ∀ᵐ ω ∂μ, IsCadlag (fun t => M t ω)) {T : ℝ} (hT : 0 ≤ T) :
    Integrable (fun ω => pathSup T (fun t => M t ω)^2) μ ∧
    (∫ ω, pathSup T (fun t => M t ω)^2 ∂μ) ≤ 4 * ∫ ω, ‖M T ω‖^2 ∂μ := by
  classical
  let Y := fun t ω => ‖M t ω‖
  let H := fun n => gridMax Y (timeGrid T n)
  let S := fun ω => pathSup T (fun t => M t ω)
  have hi (n : ℕ) : Integrable (fun ω => H n ω ^ 2) μ :=
    (gridMax_data hM h₂ _ T (fun i h => (timeGrid_mem hT n i h).2)).1.integrable_sq
  have lim := grid_converges M hc hT
  have ls := lim.mono fun _ h => h.pow 2
  have ms := aestronglyMeasurable_of_tendsto_ae _ (fun n => (hi n).1) ls
  let C := 4 * ∫ ω, ‖M T ω‖^2 ∂μ
  have hC : 0 ≤ C := mul_nonneg (by norm_num) (integral_nonneg (fun _ => sq_nonneg _))
  have bound : (∫⁻ ω, ENNReal.ofReal (S ω ^ 2) ∂μ) ≤ ENNReal.ofReal C := by
    have hs : ∀ᵐ ω ∂μ, Tendsto (fun n => ENNReal.ofReal (H n ω ^ 2)) atTop
        (𝓝 (ENNReal.ofReal (S ω ^ 2))) := ls.mono fun _ h =>
            ENNReal.continuous_ofReal.continuousAt.tendsto.comp h
    calc
      _ = ∫⁻ ω, atTop.liminf (fun n => ENNReal.ofReal (H n ω ^ 2)) ∂μ :=
        lintegral_congr_ae (hs.mono fun _ h => h.liminf_eq.symm)
      _ ≤ _ := lintegral_liminf_le' (fun n => (hi n).aemeasurable.ennreal_ofReal)
      _ ≤ _ := liminf_le_of_frequently_le' (Frequently.of_forall (fun n => by
        rw [← ofReal_integral_eq_lintegral_ofReal (hi n) (Eventually.of_forall (fun _ =>
            sq_nonneg _))]
        exact ENNReal.ofReal_le_ofReal (finite_doob hM h₂ _ T (fun i h =>
            (timeGrid_mem hT n i h).2))))
  have int := integrable_toReal_of_lintegral_ne_top ms.aemeasurable.ennreal_ofReal
    (bound.trans_lt ENNReal.ofReal_lt_top).ne
  refine ⟨by simpa [ENNReal.toReal_ofReal (sq_nonneg _)] using int, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall (fun _ => sq_nonneg _)) ms]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top bound).trans_eq (ENNReal.toReal_ofReal hC)

end Maximal

section JumpVariance

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype R]

/-- Maximal mean square bound for the jump noise. -/
theorem jump_noise_bound [CompleteSpace E] {V T C : ℝ} (hV : 0 < V) (hT : 0 ≤ T)
    {ν : R → E} {rate : ℝ → Ω → R → ℝ} {M : ℝ → Ω → E} {ℱ : Filtration ℝ ‹MeasurableSpace Ω›}
    (law : CompensatedJumpLaw V ν rate M ℱ μ) (hm : Martingale M ℱ μ)
    (h₀ : ∀ᵐ ω ∂μ, M 0 ω = 0) (h₂ : ∀ t, MemLp (M t) 2 μ)
    (hc : ∀ᵐ ω ∂μ, IsCadlag (fun t => M t ω))
    (hi : Integrable (fun ω => ∫ s in 0..T, ∑ r, rate s ω r * ‖ν r‖ ^ 2) μ)
    (hb : (∫ ω, (∫ s in 0..T, ∑ r, rate s ω r * ‖ν r‖ ^ 2) ∂μ) ≤ C) :
    Integrable (fun ω => pathSup T (fun t => M t ω)^2) μ ∧
      (∫ ω, pathSup T (fun t => M t ω)^2 ∂μ) ≤ 4*C/V := by
  obtain ⟨int, h⟩ := doob_path_square hm h₂ hc hT
  rw [compensated_jump_variance hV hT law h₀ (h₂ T) hi] at h
  refine ⟨int, h.trans ?_⟩
  rw [mul_div_assoc]
  gcongr

private theorem cadlag_integrable {B : Type*} [NormedAddCommGroup B] [SecondCountableTopology B]
    {f : ℝ → B} (hf : IsCadlag f) (t : ℝ) :
    IntervalIntegrable f volume 0 t := by
  let := borel B
  have : BorelSpace B := ⟨rfl⟩
  obtain ⟨b,hb⟩ := (isBounded_image_of_isCadlag_of_isCompact
    (hf.continuous_comp continuous_norm) (s := uIcc 0 t) isCompact_uIcc).bddAbove
  rw [intervalIntegrable_iff']
  apply IntegrableOn.of_bound (isCompact_uIcc.measure_lt_top)
      hf.isRightContinuous.measurable.aestronglyMeasurable b
  filter_upwards [ae_restrict_mem measurableSet_uIcc] with s hs
  exact hb ⟨s, hs, rfl⟩

/-- The density-dependent martingale problem, integral balance and a bound on
expected channel activity imply the uniform error and tail estimates together. -/
theorem kurtz_jump_estimates [CompleteSpace E] [SecondCountableTopology E]
    {V T C ε : ℝ} (hV : 0 < V) (hT : 0 ≤ T) (hε : 0 < ε)
    (ν : R → E) (rate : E → R → ℝ≥0) (X M : ℝ → Ω → E) (c : ℝ → E)
    {ℱ : Filtration ℝ ‹MeasurableSpace Ω›} {L : ℝ≥0}
    (hF : LipschitzWith L (fun x => ∑ r, (rate x r : ℝ) • ν r))
    (law : CompensatedJumpLaw V ν (fun t ω r => rate (X t ω) r) M ℱ μ)
    (hm : Martingale M ℱ μ) (h₂ : ∀ t, MemLp (M t) 2 μ)
    (hM : ∀ᵐ ω ∂μ, IsCadlag (fun t => M t ω)) (h₀ : ∀ᵐ ω ∂μ, M 0 ω = 0)
    (hX : ∀ᵐ ω ∂μ, IsCadlag (fun t => X t ω)) (hx : ∀ t, AEStronglyMeasurable (X t) μ)
    (heq : ∀ᵐ ω ∂μ, ∀ t ∈ Icc 0 T,
      X t ω = c 0 + (∫ s in 0..t, ∑ r, (rate (X s ω) r : ℝ) • ν r) + M t ω)
    (cc : Continuous c) (ode : ∀ t ∈ Icc 0 T,
      c t = c 0 + ∫ s in 0..t, ∑ r, (rate (c s) r : ℝ) • ν r)
    (hi : Integrable (fun ω => ∫ s in 0..T, ∑ r, (rate (X s ω) r : ℝ) * ‖ν r‖ ^ 2) μ)
    (hb : (∫ ω, (∫ s in 0..T, ∑ r, (rate (X s ω) r : ℝ) * ‖ν r‖ ^ 2) ∂μ) ≤ C) :
    let U := fun ω => pathSup T (fun t => X t ω - c t)
    (∫ ω, U ω ^ 2 ∂μ) ≤ (Real.exp (2*(L:ℝ)*T)*(4*C))/V ∧
      μ.real {ω | ε ≤ U ω} ≤ (Real.exp (2*(L:ℝ)*T)*(4*C))/(ε^2*V) := by
  dsimp only
  let F := fun x => ∑ r, (rate x r : ℝ) • ν r
  obtain ⟨mi,mb⟩ := jump_noise_bound hV hT law hm h₀ h₂ hM hi hb
  have noiseBound : ∀ᵐ ω ∂μ, BddAbove ((fun t => ‖M t ω‖) '' Icc 0 T) :=
    hM.mono fun _ mw =>
      (isBounded_image_of_isCadlag_of_isCompact (mw.continuous_comp continuous_norm)
        (s := Icc 0 T) isCompact_Icc).bddAbove
  have path : ∀ᵐ ω ∂μ, pathSup T (fun t => X t ω - c t) ≤
      Real.exp ((L:ℝ)*T) * pathSup T (fun t => M t ω) := by
    filter_upwards [hX,noiseBound,h₀,heq] with ω xw bounded z eq
    have ez := eq 0 ⟨le_rfl,hT⟩
    simp only [intervalIntegral.integral_same, add_zero, z] at ez
    have cd := (xw.sub cc.isCadlag).continuous_comp continuous_norm
    have hh := jump_path_bound (X := fun t => X t ω) (c := c) (M := fun t => M t ω)
      (F := F) L.coe_nonneg hT (fun x y => by simpa [dist_eq_norm] using hF.dist_le_mul x y)
      (fun t ht => by simpa only [ez] using eq t ht) ode
      (fun t _ => ⟨cadlag_integrable (xw.continuous_comp hF.continuous) t,
        (hF.continuous.comp cc).intervalIntegrable .., cadlag_integrable cd t⟩)
      cd.isRightContinuous.measurable.aestronglyMeasurable
      (fun s _ => continuousWithinAt_Ioi_iff_Ici.mp (cd.isRightContinuous s))
      bounded
    simpa [ez] using hh
  have errorBound : ∀ᵐ ω ∂μ, BddAbove ((fun t => ‖X t ω - c t‖) '' Icc 0 T) :=
    hX.mono fun _ xw =>
      (isBounded_image_of_isCadlag_of_isCompact ((xw.sub cc.isCadlag).continuous_comp
          continuous_norm)
        (s := Icc 0 T) isCompact_Icc).bddAbove
  have ms := pathSup_measurable (fun t ω => X t ω-c t)
    (fun t => (hx t).sub aestronglyMeasurable_const) (hX.mono fun _ h => h.sub cc.isCadlag) hT
  have int : Integrable (fun ω => pathSup T (fun t => X t ω-c t)^2) μ := by
    apply (mi.const_mul (Real.exp ((L:ℝ)*T)^2)).mono' (ms.pow 2)
    filter_upwards [path, errorBound] with ω h hbounded
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    simpa only [Pi.pow_apply, mul_pow] using pow_le_pow_left₀ (sup_nonneg hT hbounded) h 2
  have e := uniform_mean_square hT errorBound noiseBound int path mi mb
  exact ⟨e, kurtz_probability_bound hT hε errorBound int e⟩

end JumpVariance

end FormalChem.Kinetics.MeanFieldLimit
