module

public import Chemlib.Kinetics.FirstOrderRateLaws
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Second-order rate laws and inverse-concentration linearity

For an isothermal, constant-volume batch, integrate the differential balance on
nonnegative times. The single-reactant law is affine in inverse concentration.
For two reactants consumed in equal amounts, the logarithm of the concentration
ratio is affine, and its divided difference gives the single-reactant law when
the initial concentrations coincide.

Reference: K. J. Laidler, *Chemical Kinetics*, 3rd ed. (1987), Ch. 1–2.

## Physical Scope
- Quantities use the units and types declared by this module.
- Positivity and regularity hypotheses mark its admissible regime.
- Equations follow the stated coordinates and constitutive conventions.
- Results cover the finite or asymptotic regime in their hypotheses.
- Behavior outside those hypotheses is not inferred by these results.
-/

@[expose] public section

namespace FormalChem.Kinetics.SecondOrderRateLaws

open Filter Set Topology

/-- As in the first-order model, concentrations have real time arguments. The
balance is imposed only at nonnegative times since the rational solution can
have a pole at a negative time. -/
def IsSolution (k : ℝ) (c : ℝ → ℝ) : Prop :=
  ∀ t, 0 ≤ t → HasDerivAt c (-k * c t ^ 2) t

private theorem constant_on_forward {f : ℝ → ℝ}
    (h : ∀ s, 0 ≤ s → HasDerivAt f 0 s) {t : ℝ} (ht : 0 ≤ t) : f t = f 0 := by
  have hbound := (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_deriv_le
    (fun s hs => (h s hs).differentiableAt)
    (fun s hs => show ‖deriv f s‖ ≤ 0 by simp [(h s hs).deriv])
    (show t ∈ Ici 0 from ht) (show (0 : ℝ) ∈ Ici 0 from (le_refl (0 : ℝ)))
  have he : f 0 - f t = 0 := by simpa using hbound
  linarith

private theorem affine_on_forward {f : ℝ → ℝ} {v t : ℝ}
    (h : ∀ s, 0 ≤ s → HasDerivAt f v s) (ht : 0 ≤ t) : f t - f 0 = v * t := by
  have hconst := constant_on_forward (f := fun s => f s - v * s) (fun s hs => by
    simpa using (h s hs).fun_sub ((hasDerivAt_id s).const_mul v)) ht
  simp only [mul_zero, sub_zero] at hconst
  linarith

/-- An integrating factor for a continuous, time-dependent loss coefficient
preserves the sign of each reactant without dividing by its concentration. -/
private theorem positive_of_balance {f g : ℝ → ℝ} (h₀ : 0 < f 0)
    (hg : ContinuousOn g (Ici 0))
    (hf : ∀ t, 0 ≤ t → HasDerivAt f (-g t * f t) t) {t : ℝ} (ht : 0 ≤ t) : 0 < f t := by
  let G := fun s : ℝ => g (max s 0)
  have hG : Continuous G := hg.comp_continuous (continuous_id.max continuous_const)
    (fun x : ℝ => show 0 ≤ max x 0 from le_max_right x 0)
  let I := fun s : ℝ => ∫ x in (0 : ℝ)..s, G x
  have hI (s : ℝ) (hs : 0 ≤ s) : HasDerivAt I (g s) s := by
    simpa [I, G, max_eq_left hs] using (hG.integral_hasStrictDerivAt 0 s).hasDerivAt
  have heq := constant_on_forward (f := fun s => f s * Real.exp (I s)) (fun s hs => by
    apply ((hf s hs).fun_mul (hI s hs).exp).congr_deriv
    ring) ht
  have hprod : 0 < f t * Real.exp (I t) := heq.symm ▸ mul_pos h₀ (Real.exp_pos _)
  exact pos_of_mul_pos_left hprod (Real.exp_pos _).le

variable {k t : ℝ} {c : ℝ → ℝ}

/-- The concentration remains positive. -/
theorem concentration_pos (hc : IsSolution k c) (h₀ : 0 < c 0) (ht : 0 ≤ t) : 0 < c t := by
  apply positive_of_balance (g := fun s => k * c s) h₀
    (continuousOn_const.mul (fun s hs => (hc s hs).continuousAt.continuousWithinAt)) _ ht
  intro s hs
  exact (hc s hs).congr_deriv (by ring)

/-- Derivative of reciprocal concentration. -/
theorem inverse_concentration_hasDerivAt (hc : IsSolution k c) (h₀ : 0 < c 0) (ht : 0 ≤ t) :
    HasDerivAt (fun s => 1 / c s) k t := by
  have hn := (concentration_pos hc h₀ ht).ne'
  simpa only [one_div] using ((hc t ht).fun_inv hn).congr_deriv (show -(-k *
      c t ^ 2) / c t ^ 2 = k by
    field_simp)

/-- Reciprocal concentration is affine in time. -/
theorem inverse_concentration_affine (hc : IsSolution k c) (h₀ : 0 < c 0) (ht : 0 ≤ t) :
    1 / c t - 1 / c 0 = k * t :=
  affine_on_forward (fun _ => inverse_concentration_hasDerivAt hc h₀) ht

/-- Integrated second-order rate law. -/
theorem integrated_rate_law (hc : IsSolution k c) (hk : 0 < k) (h₀ : 0 < c 0) (ht : 0 ≤ t) :
    c t = c 0 / (1 + k * c 0 * t) := by
  have h := inverse_concentration_affine hc h₀ ht
  have hd : 0 < 1 + k * c 0 * t := by positivity
  field_simp [h₀.ne', (concentration_pos hc h₀ ht).ne'] at h
  apply (eq_div_iff hd.ne').2
  linarith only [h]

/-- The explicit concentration solves the rate equation. -/
theorem explicit_isSolution {a : ℝ} (hk : 0 < k) (ha : 0 < a) :
    IsSolution k (fun s => a / (1 + k * a * s)) ∧ a / (1 + k * a * 0) = a := by
  refine ⟨?_, by simp⟩
  intro s hs
  have hd : 0 < 1 + k * a * s := by positivity
  apply ((hasDerivAt_const s a).fun_div
    (((hasDerivAt_id s).const_mul (k * a)).const_add 1) hd.ne').congr_deriv
  dsimp
  field_simp
  ring

/-- Uniqueness of the second-order concentration trajectory. -/
theorem solution_unique (hc : IsSolution k c) {b : ℝ → ℝ} (hb : IsSolution k b)
    (hk : 0 < k) (h₀ : 0 < c 0) (hi : c 0 = b 0) : EqOn c b (Ici 0) := by
  intro t ht
  rw [integrated_rate_law hc hk h₀ ht, integrated_rate_law hb hk (hi ▸ h₀) ht, hi]

/-- Concentration decreases strictly with elapsed time. -/
theorem concentration_strictAntiOn (hc : IsSolution k c) (hk : 0 < k) (h₀ : 0 < c 0) :
    StrictAntiOn c (Ici 0) := by
  apply strictAntiOn_of_deriv_neg (convex_Ici _) (fun s hs =>
      (hc s hs).continuousAt.continuousWithinAt)
  intro s hs
  have hs₀ := interior_subset hs
  rw [(hc s hs₀).deriv]
  exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr hk) (pow_pos (concentration_pos hc h₀ hs₀) _)

/-- Concentration tends to zero at large times. -/
theorem concentration_tendsto_zero (hc : IsSolution k c) (hk : 0 < k) (h₀ : 0 < c 0) :
    Tendsto c atTop (𝓝 0) := by
  have hd := tendsto_atTop_add_const_left atTop 1 (tendsto_id.const_mul_atTop (mul_pos hk h₀))
  apply ((tendsto_const_nhds (x := c 0)).div_atTop hd).congr'
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs
  exact (integrated_rate_law hc hk h₀ hs).symm

/-- Characterization of the second-order half-life. -/
theorem half_life_iff (hc : IsSolution k c) (hk : 0 < k) (h₀ : 0 < c 0) (ht : 0 ≤ t) :
    c t = c 0 / 2 ↔ t = 1 / (k * c 0) := by
  rw [integrated_rate_law hc hk h₀ ht]
  have hd : 0 < 1 + k * c 0 * t := by positivity
  rw [div_eq_div_iff hd.ne' (by norm_num), mul_right_inj' h₀.ne',
    eq_div_iff (mul_pos hk h₀).ne']
  constructor <;> intro h <;> linarith

/-- Concentration after successive halvings. -/
theorem concentration_after_halvings (hc : IsSolution k c) (hk : 0 < k) (h₀ : 0 < c 0) (m : ℕ) :
    c ((2 ^ m - 1) * (1 / (k * c 0))) = c 0 / 2 ^ m := by
  have hp : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ (by norm_num)
  rw [integrated_rate_law hc hk h₀ (mul_nonneg (sub_nonneg.mpr hp) (by positivity))]
  congr 1
  field_simp [hk.ne', h₀.ne']
  ring

/-- Concentration after three initial half-lives. -/
theorem concentration_at_three_half_lives (hc : IsSolution k c) (hk : 0 < k) (h₀ : 0 < c 0) :
    c (3 * (1 / (k * c 0))) = c 0 / 4 := by
  simpa only [show (2 : ℝ) ^ 2 = 4 by norm_num, show (4 : ℝ) - 1 = 3 by norm_num]
    using concentration_after_halvings hc hk h₀ 2

private theorem first_order_trajectory {q : ℝ} {c : ℝ → ℝ}
    (hc : Chemlib.Kinetics.FirstOrderRateLaws.IsSolution q c) (t : ℝ) :
    c t = c 0 * Real.exp (-q * t) := by
  have h (s : ℝ) : HasDerivAt (fun x => c x * Real.exp (q * x)) 0 s := by
    apply ((hc s).fun_mul (((hasDerivAt_id s).const_mul q).exp)).congr_deriv
    ring
  have he := is_const_of_deriv_eq_zero (fun x => (h x).differentiableAt) (fun x => (h x).deriv) t 0
  rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, eq_div_iff (Real.exp_pos _).ne']
  simpa using he

/-- Successive second-order half-lives double, while each first-order halving
takes the same interval at the same rate constant. -/
theorem halving_intervals (hc : IsSolution k c) (hk : 0 < k) (h₀ : 0 < c 0)
    {b : ℝ → ℝ} (hb : Chemlib.Kinetics.FirstOrderRateLaws.IsSolution k b) (m : ℕ) :
    ((2 ^ (m + 1) - 1) - (2 ^ m - 1)) * (1 / (k * c 0)) = 2 ^ m / (k * c 0) ∧
    c ((2 ^ m - 1) * (1 / (k * c 0))) = c 0 / 2 ^ m ∧
    b (m * (Real.log 2 / k)) = b 0 / 2 ^ m := by
  refine ⟨by rw [pow_succ]; ring, concentration_after_halvings hc hk h₀ m, ?_⟩
  have _ht : 0 ≤ m * (Real.log 2 / k) := mul_nonneg (Nat.cast_nonneg _)
      (div_nonneg (by positivity) hk.le)
  rw [first_order_trajectory hb (m * (Real.log 2 / k))]
  congr 1
  rw [show -k * (m * (Real.log 2 / k)) = -(m : ℝ) * Real.log 2 by field_simp [hk.ne'] ]
  rw [neg_mul, Real.exp_neg, Real.exp_natCast_mul]
  rw [Real.exp_log (by norm_num : (0 : ℝ) < 2)]

/-- The two reactants in a unit-stoichiometry reaction share the loss rate. -/
def IsPairSolution (k : ℝ) (A B : ℝ → ℝ) : Prop :=
  ∀ t, 0 ≤ t → HasDerivAt A (-k * A t * B t) t ∧ HasDerivAt B (-k * A t * B t) t

variable {A B : ℝ → ℝ}

/-- The stoichiometric concentration difference is conserved. -/
theorem stoichiometric_difference (h : IsPairSolution k A B) (ht : 0 ≤ t) :
    B t - A t = B 0 - A 0 := by
  apply constant_on_forward (f := fun s => B s - A s) _ ht
  intro s hs
  simpa using ((h s hs).2.fun_sub (h s hs).1)

/-- Both reactant concentrations remain positive. -/
theorem pair_concentrations_pos (h : IsPairSolution k A B) (ha : 0 < A 0) (hb : 0 < B 0)
    (ht : 0 ≤ t) : 0 < A t ∧ 0 < B t := by
  constructor
  · apply positive_of_balance (g := fun s => k * B s) ha
      (continuousOn_const.mul (fun s hs => (h s hs).2.continuousAt.continuousWithinAt)) _ ht
    exact fun s hs => (h s hs).1.congr_deriv (by ring)
  · apply positive_of_balance (g := fun s => k * A s) hb
      (continuousOn_const.mul (fun s hs => (h s hs).1.continuousAt.continuousWithinAt)) _ ht
    exact fun s hs => (h s hs).2.congr_deriv (by ring)

/-- Time derivative of the logarithmic concentration ratio. -/
theorem log_ratio_hasDerivAt (h : IsPairSolution k A B) (ha : 0 < A 0) (hb : 0 < B 0)
    (ht : 0 ≤ t) :
    HasDerivAt (fun s => Real.log (B s / A s)) ((B 0 - A 0) * k) t := by
  obtain ⟨hat, hbt⟩ := pair_concentrations_pos h ha hb ht
  obtain ⟨hA, hB⟩ := h t ht
  apply ((hB.fun_div hA hat.ne').log (div_pos hbt hat).ne').congr_deriv
  rw [← stoichiometric_difference h ht]
  field_simp [hat.ne', hbt.ne']
  ring

/-- The logarithmic concentration ratio is affine in time. -/
theorem log_ratio_affine (h : IsPairSolution k A B) (ha : 0 < A 0) (hb : 0 < B 0)
    (ht : 0 ≤ t) :
    Real.log (B t / A t) - Real.log (B 0 / A 0) = (B 0 - A 0) * k * t :=
  affine_on_forward (fun _ => log_ratio_hasDerivAt h ha hb) ht

/-- Integrated law for unequal initial concentrations. -/
theorem unequal_integrated_rate_law (h : IsPairSolution k A B) (ha : 0 < A 0)
    (hb : 0 < B 0) (hne : B 0 ≠ A 0) (ht : 0 ≤ t) :
    (1 / (B 0 - A 0)) * Real.log ((A 0 * B t) / (B 0 * A t)) = k * t := by
  obtain ⟨hat, hbt⟩ := pair_concentrations_pos h ha hb ht
  have heq : A 0 * B t / (B 0 * A t) = (B t / A t) / (B 0 / A 0) := by
    field_simp
  rw [heq, Real.log_div (div_pos hbt hat).ne' (div_pos hb ha).ne', log_ratio_affine h ha hb ht]
  field_simp [sub_ne_zero.mpr hne]

/-- With initial concentrations a and b, the second concentration is the first
plus the conserved excess b − a. -/
noncomputable def pairFirst (k a b t : ℝ) : ℝ :=
  a * (b - a) / (b * Real.exp ((b - a) * k * t) - a)

private theorem pair_denominator_ne {a b : ℝ} (hk : 0 < k) (hb : 0 < b)
    (hne : b ≠ a) (ht : 0 ≤ t) : b * Real.exp ((b - a) * k * t) - a ≠ 0 := by
  rcases lt_or_gt_of_ne hne with h | h
  · have he := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h.le) hk.le) ht)
    have hm := mul_le_mul_of_nonneg_left he hb.le
    linarith
  · have he := Real.one_le_exp_iff.mpr (mul_nonneg (mul_nonneg (sub_nonneg.mpr h.le) hk.le) ht)
    have hm := mul_le_mul_of_nonneg_left he hb.le
    linarith

/-- Closed form of the two reactant concentrations. -/
theorem pair_explicit_solution (h : IsPairSolution k A B) (hk : 0 < k) (ha : 0 < A 0)
    (hb : 0 < B 0) (hne : B 0 ≠ A 0) (ht : 0 ≤ t) :
    A t = pairFirst k (A 0) (B 0) t ∧ B t = pairFirst k (A 0) (B 0) t + (B 0 - A 0) := by
  obtain ⟨hat, hbt⟩ := pair_concentrations_pos h ha hb ht
  have hd := stoichiometric_difference h ht
  have he := congrArg Real.exp (log_ratio_affine h ha hb ht)
  rw [Real.exp_sub, Real.exp_log (div_pos hbt hat), Real.exp_log (div_pos hb ha)] at he
  field_simp [hat.ne', ha.ne', hb.ne'] at he
  have heA : A t = pairFirst k (A 0) (B 0) t := by
    apply (eq_div_iff (pair_denominator_ne hk hb hne ht)).2
    linear_combination A 0 * hd - he
  exact ⟨heA, by linarith⟩

/-- The explicit pair satisfies the coupled rate equations. -/
theorem pair_explicit_isSolution {a b : ℝ} (hk : 0 < k) (hb : 0 < b) (hne : b ≠ a) :
    IsPairSolution k (pairFirst k a b) (fun s => pairFirst k a b s + (b - a)) ∧
    pairFirst k a b 0 = a ∧ pairFirst k a b 0 + (b - a) = b := by
  have hi : pairFirst k a b 0 = a := by
    simp [pairFirst, sub_ne_zero.mpr hne]
  refine ⟨?_, hi, by rw [hi]; ring⟩
  intro s hs
  let E := fun x : ℝ => Real.exp ((b - a) * k * x)
  have hE := ((hasDerivAt_id s).const_mul ((b - a) * k)).exp
  have hD := (hE.const_mul b).sub_const a
  have hd := pair_denominator_ne hk hb hne hs
  have hA : HasDerivAt (pairFirst k a b)
      (-k * pairFirst k a b s * (pairFirst k a b s + (b - a))) s := by
    apply ((hasDerivAt_const s (a * (b - a))).fun_div hD hd).congr_deriv
    simp only [pairFirst, id_eq, mul_one]
    change (0 * (b * E s - a) - a * (b - a) * (b * (E s * ((b - a) * k)))) /
      (b * E s - a) ^ 2 = -k * (a * (b - a) / (b * E s - a)) *
        (a * (b - a) / (b * E s - a) + (b - a))
    field_simp [show b * E s - a ≠ 0 from hd]
    ring
  exact ⟨hA, hA.add_const _⟩

/-- The coupled initial value problem has a unique solution. -/
theorem pair_solution_unique (h : IsPairSolution k A B) {C D : ℝ → ℝ}
    (h' : IsPairSolution k C D) (hk : 0 < k) (ha : 0 < A 0) (hb : 0 < B 0)
    (hne : B 0 ≠ A 0) (hiA : A 0 = C 0) (hiB : B 0 = D 0) :
    EqOn A C (Ici 0) ∧ EqOn B D (Ici 0) := by
  have both (s : ℝ) (hs : 0 ≤ s) : A s = C s ∧ B s = D s := by
    have h₁ := pair_explicit_solution h hk ha hb hne hs
    have h₂ := pair_explicit_solution h' hk (hiA ▸ ha) (hiB ▸ hb) (hiA ▸ hiB ▸ hne) hs
    rw [← hiA, ← hiB] at h₂
    exact ⟨h₁.1.trans h₂.1.symm, h₁.2.trans h₂.2.symm⟩
  exact ⟨fun s hs => (both s hs).1, fun s hs => (both s hs).2⟩

/-- Long-time depletion of the limiting reactant. -/
theorem limiting_reactant_depletion (h : IsPairSolution k A B) (hk : 0 < k)
    (ha : 0 < A 0) (hab : A 0 < B 0) :
    Tendsto A atTop (𝓝 0) ∧ Tendsto B atTop (𝓝 (B 0 - A 0)) := by
  have hb := ha.trans hab
  have hE := Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (mul_pos (sub_pos.mpr hab) hk))
  have hD := tendsto_atTop_add_const_right atTop (-(A 0)) (hE.const_mul_atTop hb)
  have hA : Tendsto A atTop (𝓝 0) := by
    apply ((tendsto_const_nhds (x := A 0 * (B 0 - A 0))).div_atTop hD).congr'
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs
    exact (pair_explicit_solution h hk ha hb hab.ne' hs).1.symm
  refine ⟨hA, ?_⟩
  have hB := hA.add_const (B 0 - A 0)
  rw [zero_add] at hB
  apply hB.congr'
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs
  have := stoichiometric_difference h hs
  change A s + (B 0 - A 0) = B s
  linarith

/-- At fixed current concentration x, the unequal-initial integrated expression
is a divided difference in b. Its removable singularity has the reciprocal
concentration difference as its two-sided limit. -/
theorem equal_initial_limit {a x : ℝ} (ha : 0 < a) (hx : 0 < x) :
    Tendsto (fun b => (1 / (b - a)) * Real.log ((a * (x + b - a)) / (b * x)))
      (𝓝[≠] a) (𝓝 (1 / x - 1 / a)) := by
  let f := fun b : ℝ => Real.log ((a * (x + b - a)) / (b * x))
  have h₁ := (((hasDerivAt_id a).const_add x).sub_const a).const_mul a
  have h₂ := (hasDerivAt_id a).mul_const x
  have hn : a * (x + a - a) / (a * x) ≠ 0 := by simp [ha.ne', hx.ne']
  have hf : HasDerivAt f (1 / x - 1 / a) a := by
    apply ((h₁.fun_div h₂ (mul_pos ha hx).ne').log hn).congr_deriv
    dsimp
    field_simp [ha.ne', hx.ne']
    ring
  have hzero : f a = 0 := by simp [f, ha.ne', hx.ne']
  apply hf.tendsto_slope.congr'
  filter_upwards with b
  rw [slope_def_field, hzero, sub_zero]
  simp [f, div_eq_mul_inv, mul_comm]

/-- Specializing the continuous limit to a single-reactant trajectory gives
the elapsed rate-time product. -/
theorem equal_initial_limit_along_solution (hc : IsSolution k c) (h₀ : 0 < c 0) (ht : 0 ≤ t) :
    Tendsto (fun b => (1 / (b - c 0)) * Real.log ((c 0 * (c t + b - c 0)) / (b * c t)))
      (𝓝[≠] c 0) (𝓝 (k * t)) := by
  rw [← inverse_concentration_affine hc h₀ ht]
  exact equal_initial_limit h₀ (concentration_pos hc h₀ ht)

end FormalChem.Kinetics.SecondOrderRateLaws
