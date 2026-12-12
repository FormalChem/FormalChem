import Papers.NH3SynthesisMechanisms.Common
import ChemPaperLib.SurfaceAndCatalysis.Simplex
import ChemPaperLib.SurfaceAndCatalysis.TemkinIsotherm
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Hydrogen orders for interacting and heterogeneous surfaces

## ModelAssumptions

The single-site rates use the interior equilibrium branch and pressure-independent
parameters of the shared model. The threshold for strict monotonicity includes the
critical interaction. The regular branch has positive slope at every interior coverage.

The heterogeneous rate averages local dissociative Langmuir rates over site rank.
Affinity is continuous and positive on the rank interval. The continuous nonnegative
weight is positive at some rank, possibly an endpoint.
-/

namespace Papers.NH3SynthesisMechanisms.FrumkinTemkin

noncomputable section

open Set Filter MeasureTheory
open scoped Topology
open ChemPaperLib.SurfaceAndCatalysis
open ChemPaperLib.SurfaceAndCatalysis.FowlerGuggenheim
  (logActivity logActivity_hasDerivAt zero_interaction_iff_langmuir)

private theorem slope_mul_variance (a : ℝ) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    FowlerGuggenheim.slope a x * (x * (1 - x)) = 1 + a * x * (1 - x) := by
  have h := mul_pos hx.1 (sub_pos.mpr hx.2)
  rw [FowlerGuggenheim.slope, add_mul, div_mul_cancel₀ _ h.ne', ← mul_assoc]

private theorem strict_slope {a x : ℝ} (ha : -4 < a) (hx : x ∈ Ioo (0 : ℝ) 1) :
    0 < 1 + a * x * (1 - x) ∧ 0 < deriv (logActivity a) x := by
  have hv := mul_pos hx.1 (sub_pos.mpr hx.2)
  have hd : 0 < 1 + a * x * (1 - x) := by
    linarith only [mul_lt_mul_of_pos_right ha hv, sq_nonneg (2 * x - 1)]
  refine ⟨hd, ?_⟩
  rw [(logActivity_hasDerivAt a hx).deriv]
  exact pos_of_mul_pos_left ((slope_mul_variance a hx).symm ▸ hd) hv.le

private theorem sqrt_load_deriv {K p : ℝ} (hK : 0 < K) (hp : 0 < p) :
    HasDerivAt (fun q => √(K * q)) (√(K * p) / (2 * p)) p := by
  have hk := mul_pos hK hp
  have hs := Real.sqrt_pos.mpr hk
  apply (((hasDerivAt_id' p).const_mul K).sqrt hk.ne').congr_deriv
  rw [mul_one, div_eq_div_iff (by positivity) (by positivity)]
  linarith only [Real.sq_sqrt hk.le]

/-- Interior equilibria exist for every log activity. The residual extends
continuously to the closed coverage interval with opposite signs at its ends. -/
private theorem activity_surjective (a y : ℝ) :
    ∃ x ∈ Ioo (0 : ℝ) 1, logActivity a x = y := by
  let f := fun x : ℝ => x - Real.exp y * Real.exp (-(a * x)) * (1 - x)
  have hc : Continuous f := by unfold f; fun_prop
  have h₀ : f 0 < 0 := by simpa [f] using Real.exp_pos y
  have h₁ : 0 < f 1 := by simp [f]
  obtain ⟨x, hx, he⟩ := intermediate_value_Ioo zero_le_one hc.continuousOn ⟨h₀, h₁⟩
  refine ⟨x, hx, ?_⟩
  have h := (FowlerGuggenheim.frumkin_iff (a := a) (Real.exp_pos y) hx).mpr
    ((div_eq_iff (sub_pos.mpr hx.2).ne').mpr (sub_eq_zero.mp he))
  rw [Real.log_exp] at h
  exact h.symm

/-- The regular branch exists for all positive adsorption constants and all
interactions above the critical value. Its coverage is unique at each pressure. -/
theorem frumkin_equilibrium_exists_unique {K a : ℝ} (hK : 0 < K) (ha : -4 < a) :
    ∃ M : ModelAssumptions, M.K = K ∧ M.a = a ∧
      ∀ p, 0 < p → ∀ x ∈ Ioo (0 : ℝ) 1,
        Real.log (√(K * p)) = logActivity a x ↔ M.θ p = x := by
  choose g hg hinv using activity_surjective a
  have hmono := (FowlerGuggenheim.strictMonoOn_iff a).mpr ha.le
  have hgmono : StrictMono g := by
    intro x y hxy
    rwa [← hmono.lt_iff_lt (hg x) (hg y), hinv, hinv]
  have hdiff (y : ℝ) : DifferentiableAt ℝ g y := by
    have hcont : ContinuousAt g y := by
      apply (hgmono.strictMonoOn univ).continuousAt_of_image_mem_nhds univ_mem
      refine mem_of_superset (isOpen_Ioo.mem_nhds (hg y)) ?_
      intro x hx
      exact ⟨logActivity a x, mem_univ _, hmono.injOn (hg _) hx (hinv _)⟩
    have hd := logActivity_hasDerivAt a (hg y)
    have hpos := (strict_slope ha (hg y)).2
    rw [hd.deriv] at hpos
    exact (HasDerivAt.of_local_left_inverse hcont hd hpos.ne'
      (Eventually.of_forall hinv)).differentiableAt
  let u := fun p => Real.log (√(K * p))
  have du (p : ℝ) (hp : 0 < p) : DifferentiableAt ℝ u p :=
    ((sqrt_load_deriv hK hp).log (Real.sqrt_pos.mpr (mul_pos hK hp)).ne').differentiableAt
  refine ⟨⟨K, a, g ∘ u, hK, ha, fun p _ => hg (u p), fun p hp =>
      (hdiff (u p)).comp p (du p hp), fun p _ => (hinv (u p)).symm⟩, rfl, rfl, ?_⟩
  intro p _ x hx
  change u p = logActivity a x ↔ g (u p) = x
  exact ⟨fun h => hmono.injOn (hg _) hx ((hinv _).trans h),
    fun h => (hinv _).symm.trans (congrArg (logActivity a) h)⟩

/-- A pressure cut certifies the coverage cap used by the low-pressure order bound. -/
theorem frumkin_coverage_cap_iff (M : ModelAssumptions) {p t : ℝ}
    (hp : 0 < p) (ht : t ∈ Ioo (0 : ℝ) 1) :
    M.θ p ≤ t ↔ M.K * p ≤ (t / (1 - t) * Real.exp (M.a * t)) ^ 2 := by
  have hm := (FowlerGuggenheim.strictMonoOn_iff M.a).mpr M.interaction.le
  have hv := sub_pos.mpr ht.2
  have hs := Real.sqrt_pos.mpr (mul_pos M.K_pos hp)
  rw [← hm.le_iff_le (M.interior p hp) ht, ← M.equilibrium p hp,
    logActivity, ← Real.log_div ht.1.ne' hv.ne', ← Real.exp_le_exp,
    Real.exp_log hs, Real.exp_add, Real.exp_log (div_pos ht.1 hv), Real.sqrt_le_iff,
    and_iff_right (mul_pos (div_pos ht.1 hv) (Real.exp_pos _)).le]

private theorem coverage_response (M : ModelAssumptions) {p : ℝ} (hp : 0 < p) :
    p * deriv M.θ p = M.θ p * (1 - M.θ p) / (2 * (1 + M.a * M.θ p * (1 - M.θ p))) := by
  have hx := M.interior p hp
  have hd := (strict_slope M.interaction hx).1
  have hload : HasDerivAt (fun q => Real.log (√(M.K * q))) (1 / (2 * p)) p := by
    have hs := Real.sqrt_pos.mpr (mul_pos M.K_pos hp)
    apply ((sqrt_load_deriv M.K_pos hp).log hs.ne').congr_deriv
    rw [div_right_comm, div_self hs.ne']
  have htherm := (logActivity_hasDerivAt M.a hx).comp p (M.diff p hp).hasDerivAt
  have heq : (logActivity M.a ∘ M.θ) =ᶠ[𝓝 p] (fun q => Real.log (√(M.K * q))) :=
    (eventually_gt_nhds hp).mono fun q hq => (M.equilibrium q hq).symm
  have h := htherm.unique (hload.congr_of_eventuallyEq heq)
  rw [eq_div_iff (mul_pos two_pos hp).ne'] at h
  rw [eq_div_iff (mul_pos two_pos hd).ne', ← slope_mul_variance M.a hx]
  linear_combination M.θ p * (1 - M.θ p) * h

/-- The critical branch stays strictly increasing with a horizontal tangent at half
coverage. On the regular branch the log-pressure response is strictly positive. -/
theorem frumkin_strict_slope_and_log_deriv (M : ModelAssumptions) (p : ℝ) (hp : 0 < p) :
    (∀ a : ℝ, StrictMonoOn (logActivity a) (Ioo 0 1) ↔ -4 ≤ a) ∧
    deriv (logActivity (-4)) (1 / 2) = 0 ∧
    (∀ a : ℝ, (∀ x ∈ Ioo (0 : ℝ) 1, 0 < 1 + a * x * (1 - x) ∧
      0 < deriv (logActivity a) x) ↔ -4 < a) ∧
    p * deriv M.θ p = M.θ p * (1 - M.θ p) / (2 * (1 + M.a * M.θ p * (1 - M.θ p))) ∧
    0 < p * deriv M.θ p := by
  have half : (1 / 2 : ℝ) ∈ Ioo 0 1 := by constructor <;> norm_num
  have hx := M.interior p hp
  have he := coverage_response M hp
  refine ⟨FowlerGuggenheim.strictMonoOn_iff, ?_, ?_, he, ?_⟩
  · rw [(logActivity_hasDerivAt (-4) half).deriv, FowlerGuggenheim.slope]
    norm_num
  · intro a
    exact ⟨fun h => by linarith only [(h _ half).1], fun ha _ hx => strict_slope ha hx⟩
  · rw [he]
    exact div_pos (mul_pos hx.1 (sub_pos.mpr hx.2))
      (mul_pos two_pos (strict_slope M.interaction hx).1)

/-- The pressure response of two vacant sites includes the dependence of the
transition-state Boltzmann factor on coverage. -/
theorem frumkin_pure_dissoc_order_exact (M : ModelAssumptions) (A b p : ℝ)
    (hA : 0 < A) (hp : 0 < p) :
    reactionOrder (dissRate M A b) p = diss (M.θ p) M.a b ∧
    (M.a = 0 → b = 0 →
      M.θ p = LangmuirIsotherm.coverage 1 (√(M.K * p)) ∧
      reactionOrder (dissRate M A b) p = -M.θ p) := by
  have hx := M.interior p hp
  have hv := sub_pos.mpr hx.2
  have hd := (strict_slope M.interaction hx).1
  have ht := (M.diff p hp).hasDerivAt
  have hr : 0 < dissRate M A b p :=
    mul_pos (mul_pos hA (pow_pos hv 2)) (Real.exp_pos _)
  have he : reactionOrder (dissRate M A b) p = diss (M.θ p) M.a b := by
    rw [reactionOrder_of_hasDerivAt hr
      ((((ht.const_sub 1).fun_pow 2).const_mul A).fun_mul (ht.const_mul (-b)).exp)]
    calc
      _ = p * deriv M.θ p * (-(2 + b * (1 - M.θ p))) / (1 - M.θ p) := by
        unfold dissRate
        norm_num
        field_simp
        ring
      _ = _ := by
        rw [coverage_response M hp, diss]
        field_simp
  refine ⟨he, fun ha hb => ⟨?_, ?_⟩⟩
  · have hzero := zero_interaction_iff_langmuir
      (Real.sqrt_pos.mpr (mul_pos M.K_pos hp)) one_pos hx
    simpa [ha] using hzero.mp (by simpa [ha] using M.equilibrium p hp)
  · rw [he, diss, ha, hb]
    ring

/-- A transition-state interaction down to −2 still gives a negative order,
including the lower endpoint because the coverage is strictly positive. -/
private theorem diss_neg {x a b : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1)
    (ha : -4 < a) (hb : -2 ≤ b) : diss x a b < 0 := by
  have h : 0 < 2 + b * (1 - x) := by
    linarith only [hx.1, mul_le_mul_of_nonneg_right hb (sub_pos.mpr hx.2).le]
  exact div_neg_of_neg_of_pos (neg_neg_of_pos (mul_pos hx.1 h))
    (mul_pos two_pos (strict_slope ha hx).1)

private theorem diss_repulsive_lower {x a b B : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1)
    (ha : 0 ≤ a) (hb : b ∈ Icc 0 B) : -(1 + B / 8) < diss x a b := by
  have hv := mul_pos hx.1 (sub_pos.mpr hx.2)
  have hB := hb.1.trans hb.2
  have hv' : x * (1 - x) ≤ 1 / 4 := by linarith only [sq_nonneg (2 * x - 1)]
  have hden : 2 ≤ 2 * (1 + a * x * (1 - x)) := by
    linarith only [mul_nonneg ha hv.le]
  rw [diss, lt_div_iff₀ (two_pos.trans_le hden)]
  linarith only [hx.2, mul_le_mul hb.2 hv' hv.le hB,
    mul_le_mul_of_nonneg_left hden (show 0 ≤ 1 + B / 8 by positivity)]

/-- The square completion maximizes the numerator independently of the lower
bound on the denominator, so equality is allowed. -/
private theorem diss_attractive_upper {x a b W B : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1)
    (ha : a ∈ Icc (-W) W) (hb : b ∈ Icc (-B) B) (hW : W < 4) (hB : 2 < B) :
    diss x a b ≤ (B - 2) ^ 2 / (8 * B * (1 - W / 4)) := by
  have hv := mul_pos hx.1 (sub_pos.mpr hx.2)
  have hw : 0 ≤ W := by linarith only [ha.1, ha.2]
  have hbp := two_pos.trans hB
  have hmin : 0 < 1 - W / 4 := by linarith only [hW]
  have hv' : x * (1 - x) ≤ 1 / 4 := by linarith only [sq_nonneg (2 * x - 1)]
  have hden : 2 * (1 - W / 4) ≤ 2 * (1 + a * x * (1 - x)) := by
    linarith only [mul_le_mul_of_nonneg_right ha.1 hv.le, mul_le_mul_of_nonneg_left hv' hw]
  have hnum : -(x * (2 + b * (1 - x))) ≤ (B - 2) ^ 2 / (4 * B) := by
    rw [le_div_iff₀ (by positivity)]
    linarith only [sq_nonneg (2 * B * x - (B - 2)),
      mul_le_mul_of_nonneg_right hb.1 (mul_pos hbp hv).le]
  calc
    diss x a b ≤ ((B - 2) ^ 2 / (4 * B)) / (2 * (1 - W / 4)) :=
      div_le_div₀ (by positivity) hnum (by positivity) hden
    _ = _ := by
      rw [div_div]
      ring

/-- Repulsive, moderately attractive and general bounded interactions, respectively. -/
theorem frumkin_pure_dissoc_order_interval_bounds (M : ModelAssumptions) (A b p W B : ℝ)
    (hA : 0 < A) (hp : 0 < p) :
    (M.a ∈ Icc 0 W → b ∈ Icc 0 B →
      -(1 + B / 8) < reactionOrder (dissRate M A b) p ∧ reactionOrder (dissRate M A b) p < 0) ∧
    (-2 ≤ b → reactionOrder (dissRate M A b) p < 0) ∧
    (M.a ∈ Icc (-W) W → b ∈ Icc (-B) B → W < 4 → 2 < B →
      reactionOrder (dissRate M A b) p ≤ (B - 2) ^ 2 / (8 * B * (1 - W / 4))) := by
  rw [(frumkin_pure_dissoc_order_exact M A b p hA hp).1]
  have hx := M.interior p hp
  refine ⟨fun ha hb => ⟨diss_repulsive_lower hx ha.1 hb, ?_⟩,
    diss_neg hx M.interaction, diss_attractive_upper hx⟩
  exact diss_neg hx M.interaction ((by norm_num : (-2 : ℝ) ≤ 0).trans hb.1)

/-- One occupied and one vacant site produce a half-order ceiling when the
repulsion compensates for any transition-state attraction. -/
theorem frumkin_h_assisted_order_exact_and_ceiling (M : ModelAssumptions) (A b p : ℝ)
    (hA : 0 < A) (hp : 0 < p) :
    reactionOrder (assistedRate M A b) p = assisted (M.θ p) M.a b ∧
    assisted (M.θ p) M.a b = 1 / 2 -
      M.θ p * (2 + (M.a + b) * (1 - M.θ p)) / (2 * (1 + M.a * M.θ p * (1 - M.θ p))) ∧
    (0 ≤ M.a → 0 ≤ M.a + b → reactionOrder (assistedRate M A b) p < 1 / 2) := by
  have hx := M.interior p hp
  have hx₀ := hx.1
  have hv := sub_pos.mpr hx.2
  have hd := (strict_slope M.interaction hx).1
  have ht := (M.diff p hp).hasDerivAt
  have hr : 0 < assistedRate M A b p :=
    mul_pos (mul_pos (mul_pos hA hx₀) hv) (Real.exp_pos _)
  have he : reactionOrder (assistedRate M A b) p = assisted (M.θ p) M.a b := by
    rw [reactionOrder_of_hasDerivAt hr
      (((ht.const_mul A).fun_mul (ht.const_sub 1)).fun_mul (ht.const_mul (-b)).exp)]
    calc
      _ = p * deriv M.θ p * (1 - 2 * M.θ p - b * M.θ p * (1 - M.θ p)) /
          (M.θ p * (1 - M.θ p)) := by
        unfold assistedRate
        field_simp
        ring
      _ = _ := by
        rw [coverage_response M hp, assisted]
        field_simp
  have he' : assisted (M.θ p) M.a b = 1 / 2 -
      M.θ p * (2 + (M.a + b) * (1 - M.θ p)) / (2 * (1 + M.a * M.θ p * (1 - M.θ p))) := by
    rw [assisted, eq_sub_iff_add_eq, ← add_div, div_eq_iff (mul_ne_zero two_ne_zero hd.ne')]
    ring
  refine ⟨he, he', fun _ hab => ?_⟩
  rw [he, he']
  exact sub_lt_self _ (div_pos (mul_pos hx₀ (add_pos_of_pos_of_nonneg two_pos
    (mul_nonneg hab hv.le))) (mul_pos two_pos hd))

/-- An adsorption constant varying with the rank of the site. -/
structure SiteAffinity where
  K : ℝ → ℝ
  continuous : ContinuousOn K (Icc 0 1)
  positive : ∀ s ∈ Icc (0 : ℝ) 1, 0 < K s

/-- The usual Temkin heat profile has local affinity K₀ exp(−a s). -/
def temkinAffinity (K₀ a : ℝ) (hK : 0 < K₀) : SiteAffinity where
  K s := TemkinIsotherm.minAffinity K₀ (a * s)
  continuous := by
    unfold TemkinIsotherm.minAffinity
    fun_prop
  positive _ _ := mul_pos hK (Real.exp_pos _)

/-- Local hydrogen coverage for dissociative adsorption at pressure p. -/
def siteCoverage (K : SiteAffinity) (p s : ℝ) : ℝ :=
  LangmuirIsotherm.coverage 1 (√(K.K s * p))

def temkinRate (K : SiteAffinity) (A : ℝ → ℝ) (p : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..1, A s * (1 - siteCoverage K p s) ^ 2

private theorem siteCoverage_continuous (K : SiteAffinity) (p : ℝ) :
    ContinuousOn (siteCoverage K p) (Icc 0 1) := by
  have h := ((K.continuous.mul_const p).sqrt).const_mul 1
  exact h.div (h.const_add 1) fun s _ =>
    show 1 + 1 * √(K.K s * p) ≠ 0 by positivity

private theorem siteCoverage_interior (K : SiteAffinity) {p s : ℝ} (hp : 0 < p)
    (hs : s ∈ Icc (0 : ℝ) 1) : siteCoverage K p s ∈ Ioo (0 : ℝ) 1 := by
  have h := Real.sqrt_pos.mpr (mul_pos (K.positive s hs) hp)
  exact ⟨LangmuirIsotherm.coverage_pos one_pos h, LangmuirIsotherm.coverage_lt_one one_pos h⟩

private theorem siteCoverage_deriv (K : SiteAffinity) {p s : ℝ}
    (hp : 0 < p) (hs : s ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (fun q => siteCoverage K q s)
      (siteCoverage K p s * (1 - siteCoverage K p s) / (2 * p)) p := by
  have hd := (sqrt_load_deriv (K.positive s hs) hp).const_mul 1
  apply (hd.div (hd.const_add 1) (show 1 + 1 * √(K.K s * p) ≠ 0 by positivity)).congr_deriv
  unfold siteCoverage LangmuirIsotherm.coverage
  field_simp

private theorem siteRate_deriv (K : SiteAffinity) (A : ℝ → ℝ) {p s : ℝ}
    (hp : 0 < p) (hs : s ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (fun q => A s * (1 - siteCoverage K q s) ^ 2)
      (-(A s * (1 - siteCoverage K p s) ^ 2 * siteCoverage K p s / p)) p := by
  apply ((((siteCoverage_deriv K hp hs).const_sub 1).fun_pow 2).const_mul (A s)).congr_deriv
  norm_num
  ring

/-- On q > p / 2 the pressure derivative is bounded by 2 A(s) / p independently
of the affinity. The weight can vanish on an entire subinterval. -/
private theorem siteRate_bound (K : SiteAffinity) (A : ℝ → ℝ) {p q s : ℝ}
    (hp : 0 < p) (hq : p / 2 < q) (hs : s ∈ Icc (0 : ℝ) 1) (hA : 0 ≤ A s) :
    ‖-(A s * (1 - siteCoverage K q s) ^ 2 * siteCoverage K q s / q)‖ ≤ A s * (2 / p) := by
  have hq' := (half_pos hp).trans hq
  have hx := siteCoverage_interior K hq' hs
  have hv : (1 - siteCoverage K q s) ^ 2 ≤ 1 :=
    pow_le_one₀ (sub_nonneg.mpr hx.2.le) (sub_le_self _ hx.1.le)
  have hnum := mul_le_of_le_one_right
    (mul_nonneg hA (sq_nonneg (1 - siteCoverage K q s))) hx.2.le
  rw [norm_neg, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg (mul_nonneg (mul_nonneg hA (sq_nonneg _)) hx.1.le) hq'.le)]
  calc
    _ ≤ A s / (p / 2) :=
      div_le_div₀ hA (hnum.trans (mul_le_of_le_one_right hA hv)) (half_pos hp) hq.le
    _ = _ := by rw [div_div_eq_mul_div, mul_div_assoc]

private theorem siteRate_continuous (K : SiteAffinity) {A : ℝ → ℝ}
    (hA : ContinuousOn A (Icc 0 1)) (p : ℝ) :
    ContinuousOn (fun s => A s * (1 - siteCoverage K p s) ^ 2) (Icc 0 1) :=
  hA.mul ((continuousOn_const.sub (siteCoverage_continuous K p)).pow 2)

private theorem temkinRate_deriv (K : SiteAffinity) {A : ℝ → ℝ} {p : ℝ}
    (hA : ContinuousOn A (Icc 0 1)) (hn : ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ A s) (hp : 0 < p) :
    HasDerivAt (temkinRate K A)
      (-(∫ s in (0 : ℝ)..1, A s * (1 - siteCoverage K p s) ^ 2 * siteCoverage K p s / p)) p := by
  let F := fun q s => A s * (1 - siteCoverage K q s) ^ 2
  let G := fun q s => -(F q s * siteCoverage K q s / q)
  have hF (q : ℝ) : ContinuousOn (F q) (Icc 0 1) := siteRate_continuous K hA q
  have hG : ContinuousOn (G p) (Icc 0 1) :=
    (((hF p).mul (siteCoverage_continuous K p)).div_const p).neg
  have hmem : ∀ᵐ s ∂volume.restrict (Icc (0 : ℝ) 1), s ∈ Icc (0 : ℝ) 1 :=
    ae_restrict_mem measurableSet_Icc
  have hderiv := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Icc (0 : ℝ) 1)) (F := F) (F' := G) (bound := fun s => A s * (2 / p))
    (Ioi_mem_nhds (half_lt_self hp))
    (Eventually.of_forall fun q => (hF q).aestronglyMeasurable measurableSet_Icc)
    (hF p).integrableOn_Icc (hG.aestronglyMeasurable measurableSet_Icc)
    (hmem.mono fun s hs q hq => siteRate_bound K A hp hq hs (hn s hs))
    (hA.mul_const (2 / p)).integrableOn_Icc
    (hmem.mono fun s hs q hq => siteRate_deriv K A ((half_pos hp).trans hq) hs)).2
  unfold temkinRate
  rw [← intervalIntegral.integral_neg]
  simp_rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
  exact hderiv

/-- The occupied and vacant fractions form an interior site distribution. A continuous
nonnegative weight positive at one site gives a positive rate and a negative pressure derivative. -/
theorem temkin_heterogeneous_pure_dissoc_order_neg (K : SiteAffinity) (A : ℝ → ℝ) (p : ℝ)
    (hA : ContinuousOn A (Icc 0 1)) (hn : ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ A s)
    (hpos : ∃ s ∈ Icc (0 : ℝ) 1, 0 < A s) (hp : 0 < p) :
    (∀ s ∈ Icc (0 : ℝ) 1, OpenSimplex (Option Unit)
      (withVacancy (fun _ : Unit => siteCoverage K p s))) ∧
    0 < temkinRate K A p ∧
    HasDerivAt (temkinRate K A)
      (-(∫ s in (0 : ℝ)..1, A s * (1 - siteCoverage K p s) ^ 2 * siteCoverage K p s / p)) p ∧
    deriv (temkinRate K A) p < 0 ∧ reactionOrder (temkinRate K A) p < 0 := by
  obtain ⟨t, ht, htA⟩ := hpos
  have hx := siteCoverage_interior K hp ht
  have hsite := mul_pos htA (pow_pos (sub_pos.mpr hx.2) 2)
  have hF := siteRate_continuous K hA p
  have hposF : 0 < temkinRate K A p :=
    intervalIntegral.integral_pos zero_lt_one hF
      (fun s hs => mul_nonneg (hn s (Ioc_subset_Icc_self hs)) (sq_nonneg _)) ⟨t, ht, hsite⟩
  have hposG : 0 < ∫ s in (0 : ℝ)..1,
      A s * (1 - siteCoverage K p s) ^ 2 * siteCoverage K p s / p := by
    refine intervalIntegral.integral_pos zero_lt_one
      ((hF.mul (siteCoverage_continuous K p)).div_const p) ?_
      ⟨t, ht, div_pos (mul_pos hsite hx.1) hp⟩
    intro s hs
    have hs' := Ioc_subset_Icc_self hs
    exact div_nonneg (mul_nonneg (mul_nonneg (hn s hs') (sq_nonneg _))
      (siteCoverage_interior K hp hs').1.le) hp.le
  have hd := temkinRate_deriv K hA hn hp
  refine ⟨?_, hposF, hd, hd.deriv.symm ▸ neg_neg_of_pos hposG, ?_⟩
  · intro s hs
    have h := siteCoverage_interior K hp hs
    exact (withVacancy_open_iff _).mpr ⟨fun _ => h.1, by simpa [vacancy] using sub_pos.mpr h.2⟩
  · rw [reactionOrder_of_hasDerivAt hposF hd]
    exact mul_neg_of_pos_of_neg hp (div_neg_of_neg_of_pos (neg_neg_of_pos hposG) hposF)

end
end Papers.NH3SynthesisMechanisms.FrumkinTemkin
