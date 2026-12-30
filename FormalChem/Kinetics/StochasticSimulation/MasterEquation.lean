module

public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Probability.CentralLimitTheorem
public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# The chemical master equation, finite histories and empirical endpoint laws

## Physical Scope
- Quantities use the units and types declared by this module.
- Positivity and regularity hypotheses mark its admissible regime.
- Equations follow the stated coordinates and constitutive conventions.
- Results cover the finite or asymptotic regime in their hypotheses.
- Behavior outside those hypotheses is not inferred by these results.
-/

@[expose] public section

noncomputable section

namespace FormalChem.Kinetics.StochasticSimulation

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped BigOperators ENNReal Matrix

/-- State updates and nonnegative propensities for a reaction system. -/
structure ReactionSystem (S R : Type*) where
  /-- State after firing a channel. -/
  jump : S → R → S
  /-- Reaction propensity at a given state. -/
  rate : S → R → ℝ
  nonneg : ∀ x r, 0 ≤ rate x r

variable {S R : Type*} [Fintype R]

/-- Total propensity at a state. -/
def total (D : ReactionSystem S R) (x : S) := ∑ r, D.rate x r

/-- Share of the total propensity assigned to a channel. -/
def weight (D : ReactionSystem S R) (x : S) (r : R) := D.rate x r / total D x

/-- The channel weights sum to one at an active state. -/
theorem weights_sum (D : ReactionSystem S R) (x : S) (h : 0 < total D x) :
    ∑ r, weight D x r = 1 := by
  simp only [weight, ← Finset.sum_div]
  exact div_self h.ne'

/-- An inactive channel has zero weight. -/
theorem inactive_weight (D : ReactionSystem S R) (x : S) (r : R) (h : D.rate x r = 0) :
    weight D x r = 0 := by simp [weight, h]

/-- Joint firing density factors into waiting density and channel weight. -/
theorem joint_density_factorization (D : ReactionSystem S R) (x : S) (r : R)
    (h : 0 < total D x) (t : ℝ) :
    D.rate x r * Real.exp (-(total D x * t)) =
      (total D x * Real.exp (-(total D x * t))) * weight D x r := by
  unfold weight; field_simp

section Dynamics

variable [Fintype S] [DecidableEq S]

/-- Incoming channel sum minus total firing rate on the diagonal. The two
contributions of a self jump cancel. Rows index the pre-jump state. -/
def generator (D : ReactionSystem S R) : Matrix S S ℝ := fun x y =>
  (∑ r, if D.jump x r = y then D.rate x r else 0) - if x = y then total D x else 0

omit [Fintype S] in
/-- Off-diagonal generator entries sum all rates to the target state. -/
theorem generator_off_diagonal (D : ReactionSystem S R) {x y : S} (h : x ≠ y) :
    generator D x y = ∑ r, if D.jump x r = y then D.rate x r else 0 := by simp [generator, h]

/-- Each row of the generator sums to zero. -/
theorem generator_row_sum (D : ReactionSystem S R) (x : S) : ∑ y, generator D x y = 0 := by
  simp only [generator, Finset.sum_sub_distrib]
  rw [Finset.sum_comm]; simp [total]

/-- The diagonal generator entry is the negative total exit rate. -/
theorem generator_diagonal (D : ReactionSystem S R) (x : S) :
    generator D x x = -∑ y ∈ Finset.univ.erase x, generator D x y := by
  have := Finset.sum_erase_add Finset.univ (generator D x) (Finset.mem_univ x)
  linarith [generator_row_sum D x]

/-- Transition gain after a single reaction. -/
def gain (D : ReactionSystem S R) (P : Matrix S S ℝ) (x y : S) :=
  ∑ r, D.rate x r * P (D.jump x r) y

private theorem generator_action (D : ReactionSystem S R) (P : Matrix S S ℝ) (x y : S) :
    (generator D * P) x y = gain D P x y - total D x * P x y := by
  simp only [Matrix.mul_apply, generator, sub_mul, Finset.sum_sub_distrib,
    Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simp [gain]

/-- Transition probabilities with rows indexed by their starting state. -/
def transition (D : ReactionSystem S R) (t : ℝ) : Matrix S S ℝ :=
  NormedSpace.exp (t • generator D)

/-- First-jump decomposition, using the unnormalized joint time/channel density.
At a trap all terms under the integral vanish. -/
def FirstJump (D : ReactionSystem S R) (P : ℝ → Matrix S S ℝ) : Prop :=
  ∀ t, 0 ≤ t → ∀ x y, P t x y = Real.exp (-(total D x * t)) * (1 : Matrix S S ℝ) x y +
    ∫ s in 0..t, Real.exp (-(total D x * s)) * gain D (P (t - s)) x y

omit [Fintype S] in
/-- The normalized jump-chain form of the renewal equation, including traps. -/
theorem firstJump_normalized (D : ReactionSystem S R) (P : ℝ → Matrix S S ℝ)
    (hp : FirstJump D P) {t : ℝ} (ht : 0 ≤ t) (x y : S) :
    P t x y = Real.exp (-(total D x * t)) * (1 : Matrix S S ℝ) x y +
      ∫ s in 0..t, (total D x * Real.exp (-(total D x * s))) *
        ∑ r, weight D x r * P (t - s) (D.jump x r) y := by
  rw [hp t ht x y]
  congr 1
  apply intervalIntegral.integral_congr
  intro s _
  simp only [gain, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  have hle : D.rate x r ≤ total D x :=
    Finset.single_le_sum (fun j _ => D.nonneg x j) (Finset.mem_univ r)
  by_cases hb : 0 < total D x
  · linear_combination P (t - s) (D.jump x r) y * joint_density_factorization D x r hb s
  · have hz := le_antisymm (hle.trans (le_of_not_gt hb)) (D.nonneg x r)
    simp [weight, hz]

private theorem integral_delay (b t : ℝ) (g : ℝ → ℝ) :
    (∫ s in 0..t, Real.exp (-(b * s)) * g (t - s)) =
      Real.exp (-(b * t)) * ∫ v in 0..t, Real.exp (b * v) * g v := by
  rw [← intervalIntegral.integral_const_mul]
  let f := fun v => Real.exp (-(b * t)) * (Real.exp (b * v) * g v)
  calc
    _ = ∫ s in 0..t, f (t - s) := by
      apply intervalIntegral.integral_congr
      intro s _
      simp only [f, ← mul_assoc, ← Real.exp_add]; ring_nf
    _ = _ := by
      simpa only [sub_self, sub_zero] using
        intervalIntegral.integral_comp_sub_left (a := 0) (b := t) f t

private theorem exp_slope (b t : ℝ) :
    HasDerivAt (fun s => Real.exp (b * s)) (b * Real.exp (b * t)) t := by
  simpa [mul_comm] using ((hasDerivAt_id t).const_mul b).exp

/-- Scalar variation of constants on physical time, including the right derivative at zero. -/
private theorem delay_iff {b c : ℝ} {f g : ℝ → ℝ} (hf : ContinuousOn f (Ici 0))
    (hg : ContinuousOn g (Ici 0)) :
    (∀ t, 0 ≤ t → f t = Real.exp (-(b * t)) * c + ∫ s in 0..t, Real.exp (-(b * s)) * g (t - s)) ↔
    f 0 = c ∧ ∀ t, 0 ≤ t → HasDerivWithinAt f (g t - b * f t) (Ici 0) t := by
  let G := fun s : ℝ => Real.exp (b * s) * g (max s 0)
  have hG : Continuous G := (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
    (hg.comp_continuous (continuous_id.max continuous_const) (fun x =>
        (le_max_right x 0 : 0 ≤ max x 0)))
  have eqI (t : ℝ) (ht : 0 ≤ t) : (∫ s in 0..t, Real.exp (b * s) * g s) = ∫ s in 0..t, G s := by
    apply intervalIntegral.integral_congr
    intro s hs
    simp [G, max_eq_left ((uIcc_of_le ht ▸ hs : s ∈ Icc 0 t).1)]
  have di (t : ℝ) := intervalIntegral.integral_hasDerivAt_right (a := 0)
    (hG.intervalIntegrable 0 t) hG.aestronglyMeasurable.stronglyMeasurableAtFilter hG.continuousAt
  have form (t : ℝ) (ht : 0 ≤ t) :
    Real.exp (-(b * t)) * c + (∫ s in 0..t, Real.exp (-(b * s)) * g (t - s))
        = Real.exp (-(b * t)) * (c + ∫ s in 0..t, G s) := by rw [integral_delay, eqI t ht, mul_add]
  conv_lhs => intro t ht; rw [form t ht]
  constructor
  · intro h
    refine ⟨by simpa using h 0 le_rfl, ?_⟩
    intro t ht
    have d := ((exp_slope (-b) t).fun_mul ((di t).const_add c)).hasDerivWithinAt (s := Ici 0)
    apply (d.congr (fun u hu => by simpa [neg_mul] using h u hu)
      (by simpa [neg_mul] using h t ht)).congr_deriv
    rw [h t ht]
    simp only [G, max_eq_left ht, neg_mul, mul_add]
    have e : Real.exp (-(b * t)) * Real.exp (b * t) = 1 := by rw [← Real.exp_add]; simp
    linear_combination g t * e
  · rintro ⟨h₀, hd⟩ t ht
    have de (u : ℝ) (hu : 0 ≤ u) :
        HasDerivWithinAt (fun s => Real.exp (b * s) * f s) (G u) (Ici 0) u := by
      apply ((exp_slope b u).hasDerivWithinAt.fun_mul (hd u hu)).congr_deriv
      simp only [G, max_eq_left hu]; ring
    have hi := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht
      (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul hf).mono
        (fun _ hu => hu.1))
      (fun u hu => (de u hu.1.le).mono (fun v hv => hu.1.le.trans hv.le))
      (hG.intervalIntegrable 0 t)
    change (∫ s in 0..t, G s) = Real.exp (b * t) * f t - Real.exp (b * 0) * f 0 at hi
    simp only [mul_zero, Real.exp_zero, one_mul, h₀] at hi
    rw [hi, add_sub_cancel, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]

private theorem backward_iff (D : ReactionSystem S R) (P : ℝ → Matrix S S ℝ)
    (hc : ContinuousOn P (Ici 0)) :
    FirstJump D P ↔ P 0 = 1 ∧ ∀ t, 0 ≤ t →
      HasDerivWithinAt P (generator D * P t) (Ici 0) t := by
  have hcoord x y : ContinuousOn (fun t => P t x y) (Ici 0) :=
    (continuous_apply y).comp_continuousOn ((continuous_apply x).comp_continuousOn hc)
  have hgain x y : ContinuousOn (fun t => gain D (P t) x y) (Ici 0) :=
    continuousOn_finsetSum _ fun r _ => continuousOn_const.mul (hcoord (D.jump x r) y)
  have eqv x y := @delay_iff (total D x) ((1 : Matrix S S ℝ) x y) _ _
    (hcoord x y) (hgain x y)
  constructor
  · intro h
    have e x y := (eqv x y).mp (fun t ht => h t ht x y)
    refine ⟨Matrix.ext fun x y => (e x y).1, fun t ht => ?_⟩
    apply hasDerivWithinAt_pi.mpr
    intro x
    apply hasDerivWithinAt_pi.mpr
    intro y
    simpa only [generator_action] using (e x y).2 t ht
  · rintro ⟨hi, hd⟩ t ht x y
    apply (eqv x y).mpr _ t ht
    refine ⟨by rw [hi], fun s hs => ?_⟩
    simpa only [← generator_action] using
      (hasDerivWithinAt_pi.mp (hasDerivWithinAt_pi.mp (hd s hs) x) y)

open scoped Matrix.Norms.Operator

private theorem linear_unique {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] E) {f g : ℝ → E} (hf : ∀ t, 0 ≤ t → HasDerivWithinAt f (L (f t)) (Ici 0) t)
    (hg : ∀ t, 0 ≤ t → HasDerivWithinAt g (L (g t)) (Ici 0) t) (hi : f 0 = g 0) :
    EqOn f g (Ici 0) := by
  intro t ht
  apply ODE_solution_unique (v := fun _ => L) (fun _ => L.lipschitzWith)
    (fun u hu => (hf u hu.1).continuousWithinAt.mono Icc_subset_Ici_self)
    (fun u hu => (hf u hu.1).mono (Ici_subset_Ici.mpr hu.1))
    (fun u hu => (hg u hu.1).continuousWithinAt.mono Icc_subset_Ici_self)
    (fun u hu => (hg u hu.1).mono (Ici_subset_Ici.mpr hu.1)) hi
  exact ⟨ht, le_rfl⟩

/-- The first-jump equation characterizes the transition matrix. -/
theorem firstJump_iff_transition (D : ReactionSystem S R) (P : ℝ → Matrix S S ℝ)
    (hc : ContinuousOn P (Ici 0)) :
    FirstJump D P ↔ EqOn P (transition D) (Ici 0) := by
  rw [backward_iff D P hc]
  have hd (t : ℝ) : HasDerivAt (transition D) (generator D * transition D t) t :=
    hasDerivAt_exp_smul_const' _ _
  have hi : transition D 0 = 1 := by simp [transition]
  constructor
  · rintro ⟨h₀, hp⟩
    exact linear_unique (LinearMap.mulLeft ℝ (generator D)).toContinuousLinearMap hp
      (fun t _ => (hd t).hasDerivWithinAt) (h₀.trans hi.symm)
  · intro h
    refine ⟨(h (show 0 ∈ Ici (0:ℝ) from le_refl (0:ℝ))).trans hi, fun t ht => ?_⟩
    rw [h ht]
    exact (hd t).hasDerivWithinAt.congr (fun _ hu => h hu) (h ht)

/-- The first-jump equation is equivalent to the forward equation. -/
theorem firstJump_iff_forward (D : ReactionSystem S R) (P : ℝ → Matrix S S ℝ)
    (hc : ContinuousOn P (Ici 0)) :
    FirstJump D P ↔ P 0 = 1 ∧ ∀ t, 0 ≤ t →
      HasDerivWithinAt P (P t * generator D) (Ici 0) t := by
  rw [firstJump_iff_transition D P hc]
  have hd (t : ℝ) : HasDerivAt (transition D) (transition D t * generator D) t :=
    hasDerivAt_exp_smul_const _ _
  have hi : transition D 0 = 1 := by simp [transition]
  constructor
  · intro h
    refine ⟨(h (show 0 ∈ Ici (0:ℝ) from le_refl (0:ℝ))).trans hi, fun t ht => ?_⟩
    rw [h ht]
    exact (hd t).hasDerivWithinAt.congr (fun _ hu => h hu) (h ht)
  · rintro ⟨h₀, hp⟩
    exact linear_unique (LinearMap.mulRight ℝ (generator D)).toContinuousLinearMap hp
      (fun t _ => (hd t).hasDerivWithinAt) (h₀.trans hi.symm)

/-- Forward solution for an arbitrary initial population law in column convention. -/
def cme (D : ReactionSystem S R) (p₀ : S → ℝ) (t : ℝ) :=
  NormedSpace.exp (t • (generator D)ᵀ) *ᵥ p₀

/-- The distribution evolves by the transposed generator. -/
theorem cme_derivative (D : ReactionSystem S R) (p₀ : S → ℝ) (t : ℝ) :
    HasDerivAt (cme D p₀) ((generator D)ᵀ *ᵥ cme D p₀ t) t := by
  let L := ((Matrix.mulVecBilin ℝ ℝ (m := S) (n := S) (A := ℝ)).flip p₀).toContinuousLinearMap
  rw [cme, Matrix.mulVec_mulVec]
  exact L.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_exp_smul_const' (generator D)ᵀ t)

/-- Uniqueness of the chemical master equation for fixed initial data. -/
theorem cme_unique (D : ReactionSystem S R) {p : ℝ → S → ℝ}
    (hd : ∀ t, 0 ≤ t → HasDerivWithinAt p ((generator D)ᵀ *ᵥ p t) (Ici 0) t) :
    EqOn p (cme D (p 0)) (Ici 0) :=
  linear_unique (generator D)ᵀ.mulVecLin.toContinuousLinearMap hd
    (fun t _ => (cme_derivative D _ t).hasDerivWithinAt) (by simp [cme])

/-- A point initial state gives the corresponding transition row. -/
theorem cme_from_state (D : ReactionSystem S R) (x y : S) (t : ℝ) :
    cme D (Pi.single x 1) t y = transition D t x y := by
  simp [cme, transition, ← Matrix.transpose_smul, Matrix.exp_transpose]

/-- One more allowed reaction before the observation time. Conditioning on its
label and time integrates the joint density established by `race_joint_law`. -/
def renewStep (D : ReactionSystem S R) (P : ℝ → Matrix S S ℝ) (t : ℝ) : Matrix S S ℝ :=
  fun x y => Real.exp (-(total D x * t)) * (1 : Matrix S S ℝ) x y +
    ∫ s in 0..t, Real.exp (-(total D x * s)) * gain D (P (t - s)) x y

/-- Cumulative mass of finite reaction histories ending at y with strictly
fewer than k firings. Zero permitted histories gives the zero kernel. -/
def finiteHistories (D : ReactionSystem S R) : ℕ → ℝ → Matrix S S ℝ
  | 0 => fun _ => 0
  | k + 1 => renewStep D (finiteHistories D k)

omit [Fintype S] [DecidableEq S] in
private theorem continuous_gain (D : ReactionSystem S R) {P : ℝ → Matrix S S ℝ}
    (hc : Continuous P) (x y : S) : Continuous (fun t => gain D (P t) x y) :=
  continuous_finsetSum _ fun r _ => continuous_const.mul
    ((continuous_apply y).comp ((continuous_apply (D.jump x r)).comp hc))

omit [Fintype S] in
private theorem continuous_histories (D : ReactionSystem S R) (k : ℕ) :
    Continuous (finiteHistories D k) := by
  induction k with
  | zero => exact continuous_const
  | succ k ih =>
    apply continuous_pi
    intro x
    apply continuous_pi
    intro y
    change Continuous (fun t => Real.exp (-(total D x * t)) * (1 : Matrix S S ℝ) x y +
      ∫ s in 0..t, Real.exp (-(total D x * s)) * gain D (finiteHistories D k (t - s)) x y)
    have replace (t : ℝ) := integral_delay (total D x) t (fun v =>
        gain D (finiteHistories D k v) x y)
    conv => arg 1; intro t; rw [replace t]
    have hg := continuous_gain D ih x y
    have hc : Continuous (fun t => Real.exp (total D x * t) * gain D (finiteHistories D k t) x y) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul hg
    have hi := (intervalIntegral.differentiable_integral_of_continuous (a := 0) hc).continuous
    exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).mul
        continuous_const).add
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).mul hi)

private theorem continuous_transition (D : ReactionSystem S R) : Continuous (transition D) :=
  continuous_iff_continuousAt.mpr fun t => (hasDerivAt_exp_smul_const (generator D) t).continuousAt

/-- The transition matrix satisfies the first-jump equation. -/
theorem transition_firstJump (D : ReactionSystem S R) : FirstJump D (transition D) :=
  (firstJump_iff_transition D _ (continuous_transition D).continuousOn).mpr fun _ _ => rfl

private theorem jump_mass (b t : ℝ) :
    (∫ s in 0..t, b * Real.exp (-(b * s))) = 1 - Real.exp (-(b * t)) := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t)
    (fun s _ => @hasDerivAt_neg_exp_mul_exp b s)
    (show IntervalIntegrable (fun s => b * Real.exp (-(b * s))) volume 0 t from
      (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul
          continuous_id).neg)).intervalIntegrable ..)
  simpa using h.trans (by simp; ring)

/-- On a bounded time interval, each first-jump integral has total mass
at most q < 1, including when the starting state is absorbing. -/
private theorem renew_bound (D : ReactionSystem S R) {P H : ℝ → Matrix S S ℝ}
    (hP : Continuous P) (hH : Continuous H) {T C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ t ∈ Icc 0 T, ∀ x y, |P t x y - H t x y| ≤ C)
    {t : ℝ} (ht : t ∈ Icc 0 T) (x y : S) :
    |renewStep D P t x y - renewStep D H t x y| ≤
      (1 - Real.exp (-((∑ z, total D z) * T))) * C := by
  let b := total D x
  let d := fun s => Real.exp (-(b * s))
  let f := fun s => d s * gain D (P (t - s)) x y
  let g := fun s => d s * gain D (H (t - s)) x y
  have hd : Continuous d := Real.continuous_exp.comp (continuous_const.mul continuous_id).neg
  have hf : Continuous f := hd.mul ((continuous_gain D hP x y).comp
      (continuous_const.sub continuous_id))
  have hg : Continuous g := hd.mul ((continuous_gain D hH x y).comp
      (continuous_const.sub continuous_id))
  have diff : renewStep D P t x y - renewStep D H t x y = ∫ s in 0..t, (f s - g s) := by
    rw [intervalIntegral.integral_sub (hf.intervalIntegrable ..) (hg.intervalIntegrable ..)]
    simp [renewStep, f, g, d, b]
  have hb z : 0 ≤ total D z := Finset.sum_nonneg fun r _ => D.nonneg z r
  have maxb : b ≤ ∑ z, total D z := Finset.single_le_sum (fun z _ => hb z) (Finset.mem_univ x)
  rw [diff]
  calc
    _ ≤ ∫ s in 0..t, |f s - g s| := intervalIntegral.abs_integral_le_integral_abs ht.1
    _ ≤ ∫ s in 0..t, (b * d s) * C := by
      apply intervalIntegral.integral_mono_on ht.1 ((hf.sub hg).abs.intervalIntegrable ..)
        (((continuous_const.mul hd).mul continuous_const).intervalIntegrable ..)
      intro s hs
      have hts : t - s ∈ Icc 0 T := ⟨sub_nonneg.mpr hs.2, (sub_le_self _ hs.1).trans ht.2⟩
      change |f s - g s| ≤ (b * d s) * C
      have hdpos : 0 < d s := Real.exp_pos _
      simp only [f, g, ← mul_sub, abs_mul, abs_of_pos hdpos]
      rw [mul_right_comm b, mul_comm _ (d s)]
      apply mul_le_mul_of_nonneg_left _ hdpos.le
      simp only [gain, ← Finset.sum_sub_distrib, ← mul_sub, b, total, Finset.sum_mul]
      apply (Finset.abs_sum_le_sum_abs ..).trans
      apply Finset.sum_le_sum
      intro r _
      rw [abs_mul, abs_of_nonneg (D.nonneg x r)]
      exact mul_le_mul_of_nonneg_left (hbound _ hts _ _) (D.nonneg x r)
    _ = (1 - Real.exp (-(b * t))) * C := by rw [intervalIntegral.integral_mul_const, ← jump_mass]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ hC
      exact sub_le_sub_left (Real.exp_le_exp.mpr (neg_le_neg
        (mul_le_mul maxb ht.2 ht.1 ((hb x).trans maxb)))) 1

/-- The distribution obtained by summing finite direct-method histories is
the matrix-exponential transition law, without a renewal hypothesis on the sampler. -/
theorem finiteHistories_converge (D : ReactionSystem S R) {T : ℝ} (hT : 0 ≤ T) (x y : S) :
    Tendsto (fun k => finiteHistories D k T x y) atTop (𝓝 (transition D T x y)) := by
  let q := 1 - Real.exp (-((∑ z, total D z) * T))
  have hrate : 0 ≤ ∑ z, total D z := Finset.sum_nonneg fun z _ =>
    Finset.sum_nonneg fun r _ => D.nonneg z r
  have hq : 0 ≤ q := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hrate hT)))
  have hq' : q < 1 := sub_lt_self _ (Real.exp_pos _)
  let size := fun t => ∑ i : S, ∑ j : S, |transition D t i j|
  have hc := continuous_transition D
  have hsize : Continuous size := continuous_finsetSum _ fun i _ =>
      continuous_finsetSum _ fun j _ =>
    ((continuous_apply j).comp ((continuous_apply i).comp hc)).abs
  obtain ⟨C, hC⟩ := isCompact_Icc.bddAbove_image (K := Icc 0 T) hsize.continuousOn
  have coord (t) (ht : t ∈ Icc 0 T) (i j : S) : |transition D t i j| ≤ C := calc
    _ ≤ ∑ l : S, |transition D t i l| := Finset.single_le_sum (fun l _ =>
        abs_nonneg _) (Finset.mem_univ j)
    _ ≤ size t := Finset.single_le_sum (f := fun l => ∑ j : S, |transition D t l j|)
      (fun l _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    _ ≤ C := hC (mem_image_of_mem size ht)
  have hC₀ := (abs_nonneg _).trans (coord T ⟨hT, le_rfl⟩ x y)
  have bound (k : ℕ) : ∀ t ∈ Icc 0 T, ∀ i j,
      |finiteHistories D k t i j - transition D t i j| ≤ C * q ^ k := by
    induction k with
    | zero => intro t ht i j; simpa [finiteHistories] using coord t ht i j
    | succ k ih =>
      intro t ht i j
      have e : transition D t i j = renewStep D (transition D) t i j :=
        transition_firstJump D t ht.1 i j
      rw [e, finiteHistories]
      calc
        _ ≤ q * (C * q ^ k) := renew_bound D (continuous_histories D k) hc
          (mul_nonneg hC₀ (pow_nonneg hq k)) ih ht i j
        _ = _ := by ring
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  exact squeeze_zero (fun _ => norm_nonneg _) (fun k => bound k T ⟨hT, le_rfl⟩ x y)
    (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq hq').const_mul C)

/-- Transition probabilities are nonnegative at nonnegative times. -/
theorem transition_nonneg (D : ReactionSystem S R) {t : ℝ} (ht : 0 ≤ t) (x y : S) :
    0 ≤ transition D t x y := by
  have pos (k : ℕ) : ∀ s, 0 ≤ s → ∀ i j, 0 ≤ finiteHistories D k s i j := by
    induction k with
    | zero => intros; exact le_rfl
    | succ k ih =>
      intro s hs i j
      apply add_nonneg
      · exact mul_nonneg (Real.exp_pos _).le (by simp [Matrix.one_apply]; split <;> norm_num)
      · exact intervalIntegral.integral_nonneg hs fun u hu => mul_nonneg (Real.exp_pos _).le
          (Finset.sum_nonneg fun r _ => mul_nonneg (D.nonneg i r) (ih _ (sub_nonneg.mpr hu.2) _ j))
  exact le_of_tendsto_of_tendsto' tendsto_const_nhds (finiteHistories_converge D ht x y)
    (fun k => pos k t ht x y)

/-- Each transition row has unit mass. -/
theorem transition_row_sum (D : ReactionSystem S R) (t : ℝ) (x : S) :
    ∑ y, transition D t x y = 1 := by
  have deriv (s : ℝ) : HasDerivAt (fun u => ∑ y, transition D u x y) 0 s := by
    have hd : HasDerivAt (transition D) (transition D s * generator D) s :=
      hasDerivAt_exp_smul_const _ _
    apply (HasDerivAt.fun_sum (u := Finset.univ) (fun j _ =>
      hasDerivAt_pi.mp (hasDerivAt_pi.mp hd x) j)).congr_deriv
    simp only [Matrix.mul_apply]; rw [Finset.sum_comm]
    simp [← Finset.mul_sum, generator_row_sum]
  simpa [transition, Matrix.one_apply] using is_const_of_deriv_eq_zero
    (fun s => (deriv s).differentiableAt) (fun s => (deriv s).deriv) t 0

/-- The normalized endpoint law obtained as the limit of the finite history sums. -/
def endpointLaw (D : ReactionSystem S R) (x : S) {t : ℝ} (ht : 0 ≤ t) : PMF S :=
  PMF.ofFintype (fun y => ENNReal.ofReal (transition D t x y)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun y _ => transition_nonneg D ht x y),
      transition_row_sum, ENNReal.ofReal_one])

end Dynamics

section Empirical

variable {Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSingletonClass S]
  {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- The occupation indicator of a single trajectory observed at the specified time. -/
def hit (X : Ω → S) (y : S) : Ω → ℝ := (X ⁻¹' {y}).indicator 1

/-- Empirical frequency of a state in a finite sample. -/
def frequency (X : ℕ → Ω → S) (y : S) (M : ℕ) (ω : Ω) : ℝ :=
  (M : ℝ)⁻¹ * (∑ i ∈ Finset.range M, hit (X i) y) ω

/-- The elementary Bernoulli calculation and pairwise independence give the
exact variance before Chebyshev's inequality is applied. -/
theorem empirical_moments (X : ℕ → Ω → S) (y : S) (p : ℝ)
    (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X μ)
    (hp : ∀ i, μ.real (X i ⁻¹' {y}) = p) {M : ℕ} (hM : 0 < M) :
    (∫ ω, frequency X y M ω ∂μ) = p ∧
    variance (frequency X y M) μ = p * (1 - p) / M ∧
    variance (frequency X y M) μ ≤ 1 / (4 * M) := by
  have hs i := (measurableSet_singleton y).preimage (hm i)
  have hL i : MemLp (hit (X i) y) 2 μ := (memLp_const (1:ℝ)).indicator (hs i).nullMeasurableSet
  have e i : (∫ ω, hit (X i) y ω ∂μ) = p := (integral_indicator_one (hs i)).trans (hp i)
  have v i : variance (hit (X i) y) μ = p * (1 - p) := by
    have sq : hit (X i) y ^ 2 = hit (X i) y := by
      funext ω; by_cases hw : X i ω = y <;> simp [hit, hw]
    rw [variance_eq_sub (hL i), sq, e]; ring
  have pair {i j : ℕ} (hne : i ≠ j) : IndepFun (hit (X i) y) (hit (X j) y) μ := by
    have m : Measurable (({y} : Set S).indicator (1 : S → ℝ)) :=
      measurable_one.indicator (measurableSet_singleton y)
    have eqv i : hit (X i) y = ({y} : Set S).indicator (1 : S → ℝ) ∘ X i := by
      funext ω; by_cases hω : X i ω = y <;> simp [hit, Function.comp_apply, hω]
    rw [eqv, eqv]; exact (hi.indepFun hne).comp m m
  have hpos : (0 : ℝ) < M := by exact_mod_cast hM
  have hvar : variance (frequency X y M) μ = p * (1 - p) / M := by
    unfold frequency
    rw [variance_const_mul, IndepFun.variance_sum (fun i _ => hL i)
      (fun _ _ _ _ h => pair h)]
    simp [v]; field_simp
  refine ⟨?_, hvar, ?_⟩
  · simp only [frequency, Finset.sum_apply, integral_const_mul, integral_finsetSum _ (fun i _ =>
      (hL i).integrable (by norm_num)), e, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp
  · rw [hvar, div_le_div_iff₀ hpos (by positivity)]
    nlinarith [mul_nonneg hpos.le (sq_nonneg (2 * p - 1))]

/-- Chebyshev bound for the deviation of the empirical frequency. -/
theorem empirical_chebyshev (X : ℕ → Ω → S) (y : S) (p : ℝ)
    (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X μ)
    (hp : ∀ i, μ.real (X i ⁻¹' {y}) = p) {M : ℕ} (hM : 0 < M) {ε : ℝ} (hε : 0 < ε) :
    μ.real {ω | ε ≤ |frequency X y M ω - p|} ≤ 1 / (4 * M * ε ^ 2) := by
  have hL i : MemLp (hit (X i) y) 2 μ := (memLp_const (1:ℝ)).indicator
    (((measurableSet_singleton y).preimage (hm i)).nullMeasurableSet)
  have hF : MemLp (frequency X y M) 2 μ := by
    unfold frequency
    simpa only [Finset.sum_apply] using
      (memLp_finsetSum (Finset.range M) (fun i _ => hL i)).const_mul (M : ℝ)⁻¹
  have h := meas_ge_le_variance_div_sq hF hε
  obtain ⟨e, _, v⟩ := empirical_moments X y p hm hi hp hM
  rw [e] at h
  have hv := div_le_div_of_nonneg_right v (sq_nonneg ε)
  rw [div_div] at hv
  have bound := ENNReal.toReal_mono ENNReal.ofReal_ne_top (h.trans (ENNReal.ofReal_le_ofReal hv))
  rwa [ENNReal.toReal_ofReal (by positivity)] at bound

/-- Weak law for independent observations of the fixed-time Gillespie state. -/
theorem empirical_convergence (X : ℕ → Ω → S) (y : S) (p : ℝ)
    (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X μ)
    (hp : ∀ i, μ.real (X i ⁻¹' {y}) = p) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun M => μ.real {ω | ε ≤ |frequency X y M ω - p|}) atTop (𝓝 0) := by
  have hlim : Tendsto (fun M : ℕ => 1 / (4 * (M:ℝ) * ε ^ 2)) atTop (𝓝 0) := by
    have h := (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop :
      Tendsto (fun M : ℕ => (M : ℝ)⁻¹) atTop (𝓝 0)).mul_const ((4 * ε ^ 2)⁻¹)
    simpa [one_div, mul_inv_rev, mul_assoc, mul_comm, mul_left_comm] using h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => ENNReal.toReal_nonneg)
  exact (eventually_gt_atTop 0).mono fun _ hM => empirical_chebyshev X y p hm hi hp hM hε

private theorem endpoint_coordinate [Fintype S] [DecidableEq S] (D : ReactionSystem S R)
    (x y : S) {t : ℝ} (ht : 0 ≤ t) (i : ℕ) :
    (Measure.infinitePi (fun _ : ℕ => (endpointLaw D x ht).toMeasure)).real
      ((fun v : ℕ → S => v i) ⁻¹' {y}) = cme D (Pi.single x 1) t y := by
  rw [cme_from_state]
  rw [measureReal_def, (measurePreserving_eval_infinitePi
    (fun _ : ℕ => (endpointLaw D x ht).toMeasure) i).measure_preimage
      (measurableSet_singleton y).nullMeasurableSet,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  exact ENNReal.toReal_ofReal (transition_nonneg D ht x y)

/-- Exact moments and the finite-sample deviation bound for the product of
the endpoint laws constructed from the direct-method history sums. -/
theorem gillespie_empirical_moments [Fintype S] [DecidableEq S] (D : ReactionSystem S R)
    (x y : S) {t ε : ℝ} (ht : 0 ≤ t) (hε : 0 < ε) {M : ℕ} (hM : 0 < M) :
    let ν := Measure.infinitePi (fun _ : ℕ => (endpointLaw D x ht).toMeasure)
    let F := frequency (fun i (v : ℕ → S) => v i) y M
    let p := cme D (Pi.single x 1) t y
    (∫ ω, F ω ∂ν) = p ∧ variance F ν = p * (1 - p) / M ∧ variance F ν ≤ 1 / (4 * M) ∧
      ν.real {ω | ε ≤ |F ω - p|} ≤ 1 / (4 * M * ε ^ 2) := by
  have hi := iIndepFun_infinitePi (P := fun _ : ℕ => (endpointLaw D x ht).toMeasure)
    (X := fun (_ : ℕ) (z : S) => z) (fun _ => measurable_id)
  have hp := endpoint_coordinate D x y ht
  obtain ⟨e, v, b⟩ := empirical_moments _ _ _ (fun i => measurable_pi_apply i) hi hp hM
  exact ⟨e, v, b, empirical_chebyshev _ _ _ (fun i => measurable_pi_apply i) hi hp hM hε⟩

/-- Independent trajectories observed at a common time have the product of
the endpoint laws. This specialization constructs that product and identifies
its empirical limit with the forward CME solution for a point initial state. -/
theorem gillespie_empirical_limit [Fintype S] [DecidableEq S] (D : ReactionSystem S R)
    (x y : S) {t ε : ℝ} (ht : 0 ≤ t) (hε : 0 < ε) :
    let ν := Measure.infinitePi (fun _ : ℕ => (endpointLaw D x ht).toMeasure)
    Tendsto (fun M => ν.real {ω | ε ≤ |frequency (fun i (v : ℕ → S) => v i) y M ω -
      cme D (Pi.single x 1) t y|}) atTop (𝓝 0) := by
  dsimp only
  exact empirical_convergence _ _ _ (fun i => measurable_pi_apply i)
    (iIndepFun_infinitePi (X := fun (_ : ℕ) (z : S) => z) (fun _ => measurable_id))
    (endpoint_coordinate D x y ht) hε

end Empirical

end FormalChem.Kinetics.StochasticSimulation
