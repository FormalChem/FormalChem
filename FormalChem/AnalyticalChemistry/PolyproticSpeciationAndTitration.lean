module

public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Polyprotic speciation and constant-volume titration

Index `i` counts bound protons, from the bare anion to the neutral acid.
`K i` is the dissociation constant from state `i+1` to state `i`
(the conventional `Ka_(n-i)`). Activities are ideal, water has positive
ion product, and analytical acid concentration is held fixed. The base
coordinate is net strong-cation equivalents per volume, including salt ions.

Adjacent fractions cross at the dissociation constant for their step
(`adjacent_crossover`). Only intermediate species peak in the interior, where
`intermediate_fraction_unimodal` proves the unique peak occurs at `mean = i`.
As an interpretive algebraic corollary of `mean = 1` in a diprotic system
(equal terminal weights `h² = Ka₁ Ka₂`), the middle state peaks at the midpoint
pH `(pKa₁ + pKa₂)/2`, whose distance to either `pKa` can be arbitrarily large.
No spacing assumption is needed for the strict monotonicity, peak or uniqueness
results proved here.

## PolyproticSpeciationModel

1. `PolyproticSpeciationModel` requires at least one dissociation step, positive constants for
  all steps,
   positive analytical acid concentration and a positive water product.
2. Successive mass-action ratios describe a single acid family in equilibrium with water.
3. For positive hydrogen concentration h, each dimensionless ratio Kᵢ/h crosses unity at equal
   adjacent populations. No minimum separation between crossings is required.
4. Competing complexation can remove species from this family and change the mass balance.
5. `sum_alpha` normalizes the fractions given positive step constants and h alone.

## Physical Scope
- Quantities use the units and types declared by this module.
- Positivity and regularity hypotheses mark its admissible regime.
- Equations follow the stated coordinates and constitutive conventions.
- Results cover the finite or asymptotic regime in their hypotheses.
- Behavior outside those hypotheses is not inferred by these results.
-/

@[expose] public section

namespace FormalChem.AnalyticalChemistry.PolyproticSpeciationAndTitration

open Finset Set
noncomputable section

/-- Positivity assumptions for successive acid dissociation equilibria. -/
structure PolyproticSpeciationModel (n : ℕ) (K : ℕ → ℝ) (Ca Kw : ℝ) : Prop where
  protic : 0 < n
  constants_pos : ∀ i < n, 0 < K i
  acid_pos : 0 < Ca
  water_pos : 0 < Kw

/-- Coefficients relative to the fully deprotonated state. -/
def coeff (K : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | i + 1 => coeff K i / K i

/-- Unnormalized weight of a protonation state. -/
def weight (K : ℕ → ℝ) (h : ℝ) (i : ℕ) := coeff K i * h ^ i
/-- Sum of the protonation weights. -/
def partition (n : ℕ) (K : ℕ → ℝ) (h : ℝ) := ∑ i ∈ range (n+1), weight K h i
/-- Normalized species fraction. -/
def alpha (n : ℕ) (K : ℕ → ℝ) (i : ℕ) (h : ℝ) := weight K h i / partition n K h
/-- Mean number of bound protons in the chosen indexing. -/
def mean (n : ℕ) (K : ℕ → ℝ) (h : ℝ) := ∑ i ∈ range (n+1), (i : ℝ) * alpha n K i h
/-- Variance of the protonation index. -/
def variance (n : ℕ) (K : ℕ → ℝ) (h : ℝ) :=
  ∑ i ∈ range (n+1), ((i : ℝ) - mean n K h)^2 * alpha n K i h

/-- Mass balance and stepwise mass action in concentration form. -/
def Equilibrium (n : ℕ) (K : ℕ → ℝ) (Ca h : ℝ) (x : ℕ → ℝ) : Prop :=
  (∑ i ∈ range (n+1), x i) = Ca ∧ ∀ i < n, K i * x (i+1) = h * x i

variable {n : ℕ} {K : ℕ → ℝ} {Ca Kw h : ℝ}

private theorem coeff_pos (hk : ∀ i < n, 0 < K i) {i : ℕ} (hi : i ≤ n) :
    0 < coeff K i := by
  induction i with
  | zero => simp [coeff]
  | succ i ih => exact div_pos (ih (by omega)) (hk i (by omega))

private theorem wpos (hk : ∀ i < n, 0 < K i) (hh : 0 < h) {i : ℕ} (hi : i ≤ n) :
    0 < weight K h i := mul_pos (coeff_pos hk hi) (pow_pos hh _)

private theorem zpos (hk : ∀ i < n, 0 < K i) (hh : 0 < h) : 0 < partition n K h :=
  sum_pos' (fun i hi => (wpos hk hh (Nat.le_of_lt_succ (mem_range.mp hi))).le)
    ⟨0, mem_range.mpr (by omega), wpos hk hh (Nat.zero_le _)⟩

/-- Every admissible species has positive fraction. -/
theorem alpha_pos (hk : ∀ i < n, 0 < K i) (hh : 0 < h) {i : ℕ} (hi : i ≤ n) :
    0 < alpha n K i h := div_pos (wpos hk hh hi) (zpos hk hh)

/-- The species fractions sum to one. -/
theorem sum_alpha (hk : ∀ i < n, 0 < K i) (hh : 0 < h) :
    ∑ i ∈ range (n+1), alpha n K i h = 1 := by
  simp only [alpha, ← sum_div]
  exact div_self (zpos hk hh).ne'

private theorem weight_step (hk : ∀ i < n, 0 < K i) {i : ℕ} (hi : i < n) :
    K i * weight K h (i+1) = h * weight K h i := by
  simp only [weight, coeff, pow_succ]
  field_simp [(hk i hi).ne']

/-- The unique concentration vector on the physical index range follows from
the stepwise equilibria and total mass, with no preparatory fractions assumed. -/
theorem equilibrium_iff (hk : ∀ i < n, 0 < K i) (hh : 0 < h) (x : ℕ → ℝ) :
    Equilibrium n K Ca h x ↔ ∀ i ≤ n, x i = Ca * alpha n K i h := by
  constructor
  · rintro ⟨mass, step⟩
    have scale (i : ℕ) (hi : i ≤ n) : x i = x 0 * weight K h i := by
      induction i with
      | zero => simp [weight, coeff]
      | succ i ih =>
        apply mul_left_cancel₀ (hk i (by omega)).ne'
        rw [step i (by omega), ih (by omega)]
        linear_combination -(x 0) * (weight_step (h := h) hk (i := i) (by omega))
    have total : x 0 * partition n K h = Ca := by
      rw [partition, mul_sum, ← mass]
      exact sum_congr rfl fun i hi => (scale i (Nat.le_of_lt_succ (mem_range.mp hi))).symm
    intro i hi
    rw [scale i hi, ← total, alpha]
    field_simp [(zpos hk hh).ne']
  · intro hx
    constructor
    · calc
        _ = ∑ i ∈ range (n+1), Ca * alpha n K i h :=
          sum_congr rfl fun i hi => hx i (Nat.le_of_lt_succ (mem_range.mp hi))
        _ = Ca := by rw [← mul_sum, sum_alpha hk hh, mul_one]
    · intro i hi
      rw [hx _ (by omega), hx _ (by omega)]
      unfold alpha
      linear_combination Ca / partition n K h * weight_step (h := h) hk hi

/-- Crossover condition for adjacent protonation states. -/
theorem adjacent_crossover (hk : ∀ i < n, 0 < K i) (hh : 0 < h) {i : ℕ} (hi : i < n) :
    alpha n K (i+1) h = alpha n K i h ↔ h = K i := by
  have hs := weight_step (h := h) hk hi
  have hw := (wpos hk hh hi.le).ne'
  rw [alpha, alpha, div_left_inj₀ (zpos hk hh).ne']
  constructor
  · intro he
    rw [he] at hs
    exact (mul_right_cancel₀ hw hs).symm
  · intro he
    rw [he] at hs ⊢
    exact mul_left_cancel₀ (hk i hi).ne' hs

private theorem weight_deriv (hh : 0 < h) (i : ℕ) :
    HasDerivAt (fun t => weight K t i) ((i : ℝ) * weight K h i / h) h := by
  apply ((hasDerivAt_pow i h).const_mul (coeff K i)).congr_deriv
  cases i with
  | zero => simp
  | succ i =>
    simp only [Nat.add_one_sub_one, weight, pow_succ]
    field_simp [hh.ne']

private theorem partition_deriv (hk : ∀ i < n, 0 < K i) (hh : 0 < h) :
    HasDerivAt (partition n K) (mean n K h * partition n K h / h) h := by
  apply (HasDerivAt.fun_sum (u := range (n+1)) (fun i _ => weight_deriv (K := K) hh i)).congr_deriv
  rw [mean, sum_mul, sum_div]
  apply sum_congr rfl
  intro i _
  unfold alpha
  field_simp [(zpos hk hh).ne']

private theorem alpha_deriv (hk : ∀ i < n, 0 < K i) (hh : 0 < h) (i : ℕ) :
    HasDerivAt (alpha n K i) (((i : ℝ) - mean n K h) * alpha n K i h / h) h := by
  apply ((weight_deriv hh i).div (partition_deriv hk hh) (zpos hk hh).ne').congr_deriv
  unfold alpha
  field_simp [hh.ne', (zpos hk hh).ne']

private theorem centered_sum (hk : ∀ i < n, 0 < K i) (hh : 0 < h) :
    ∑ i ∈ range (n+1), ((i : ℝ) - mean n K h) * alpha n K i h = 0 := by
  simp only [sub_mul, sum_sub_distrib, ← mul_sum, sum_alpha hk hh, mul_one]
  exact sub_self _

/-- The log-hydrogen derivative is the variance. In the concentration coordinate
the chain rule introduces the factor `1/h`. -/
theorem mean_hasDerivAt (hk : ∀ i < n, 0 < K i) (hh : 0 < h) :
    HasDerivAt (mean n K) (variance n K h / h) h := by
  apply (HasDerivAt.fun_sum (u := range (n+1)) (fun i _ =>
    (alpha_deriv hk hh i).const_mul (i : ℝ))).congr_deriv
  have hz := congrArg (fun v => mean n K h / h * v) (centered_sum hk hh)
  simp only [mul_zero, mul_sum] at hz
  rw [variance, sum_div, ← add_zero (∑ i ∈ _, _ / h), ← hz, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  ring

private theorem mean_pos (m : PolyproticSpeciationModel n K Ca Kw) (hh : 0 < h) : 0 < mean n K
  h := by
  apply sum_pos'
  · intro i hi
    exact mul_nonneg (Nat.cast_nonneg _) (alpha_pos m.constants_pos hh (by simpa using hi)).le
  · refine ⟨1, mem_range.mpr (by have := m.protic; omega), ?_⟩
    simpa using alpha_pos m.constants_pos hh m.protic

/-- The protonation index has positive variance. -/
theorem variance_pos (m : PolyproticSpeciationModel n K Ca Kw) (hh : 0 < h) : 0 < variance n K
  h := by
  apply sum_pos'
  · intro i hi
    exact mul_nonneg (sq_nonneg _) (alpha_pos m.constants_pos hh (by simpa using hi)).le
  · refine ⟨0, by simp, mul_pos ?_ (alpha_pos m.constants_pos hh (Nat.zero_le _))⟩
    simpa using sq_pos_of_pos (mean_pos m hh)

/-- The mean index increases strictly with hydrogen concentration. -/
theorem mean_strictMonoOn (m : PolyproticSpeciationModel n K Ca Kw) : StrictMonoOn (mean n K)
  (Ioi 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioi _)
    (fun _ hx => (mean_hasDerivAt m.constants_pos hx).continuousAt.continuousWithinAt)
  intro x hx
  have hh : 0 < x := interior_subset hx
  rw [(mean_hasDerivAt m.constants_pos hh).deriv]
  exact div_pos (variance_pos m hh) hh

private theorem mean_lt (m : PolyproticSpeciationModel n K Ca Kw) (hh : 0 < h) : mean n K h < n
  := by
  have hp : 0 < ∑ i ∈ range (n+1), ((n : ℝ) - i) * alpha n K i h := by
    apply sum_pos'
    · intro i hi
      have hi' : i ≤ n := by simpa using hi
      exact mul_nonneg (sub_nonneg.mpr (by exact_mod_cast hi')) (alpha_pos m.constants_pos
        hh hi').le
    · refine ⟨0, by simp, mul_pos ?_ (alpha_pos m.constants_pos hh (Nat.zero_le _))⟩
      simpa using (Nat.cast_pos (α := ℝ)).mpr m.protic
  simpa only [sub_mul, sum_sub_distrib, ← mul_sum, sum_alpha m.constants_pos hh, mul_one,
    sub_pos, mean] using hp

/-- Both terminal species are strictly monotone and have no interior peak. -/
theorem terminal_fractions_monotone (m : PolyproticSpeciationModel n K Ca Kw) :
    StrictAntiOn (alpha n K 0) (Ioi 0) ∧ StrictMonoOn (alpha n K n) (Ioi 0) := by
  constructor
  · apply strictAntiOn_of_deriv_neg (convex_Ioi _)
      (fun _ hx => (alpha_deriv m.constants_pos hx 0).continuousAt.continuousWithinAt)
    intro x hx
    have hh : 0 < x := interior_subset hx
    rw [(alpha_deriv m.constants_pos hh 0).deriv]
    exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by simpa using mean_pos m hh)
      (alpha_pos m.constants_pos hh (Nat.zero_le _))) hh
  · apply strictMonoOn_of_deriv_pos (convex_Ioi _)
      (fun _ hx => (alpha_deriv m.constants_pos hx n).continuousAt.continuousWithinAt)
    intro x hx
    have hh : 0 < x := interior_subset hx
    rw [(alpha_deriv m.constants_pos hh n).deriv]
    exact div_pos (mul_pos (sub_pos.mpr (mean_lt m hh)) (alpha_pos m.constants_pos hh le_rfl)) hh

/-- Compactify positive hydrogen concentration by `h = t/(1-t)`. Clearing
denominators gives a polynomial with opposite endpoint signs for each
intermediate proton count. -/
private theorem mean_hits (m : PolyproticSpeciationModel n K Ca Kw) {k : ℕ} (hk : 0 < k) (hkn :
  k < n) :
    ∃ h > 0, mean n K h = k := by
  let P (t : ℝ) := ∑ i ∈ range (n+1), ((i : ℝ) - k) * coeff K i * t^i * (1-t)^(n-i)
  have p0 : P 0 = -(k : ℝ) := by
    unfold P
    rw [sum_eq_single 0]
    · simp [coeff]
    · intro i _ hi
      simp [zero_pow hi]
    · simp
  have p1 : P 1 = ((n : ℝ) - k) * coeff K n := by
    unfold P
    rw [sum_eq_single n]
    · simp
    · intro i hi hin
      have hj : n-i ≠ 0 := by have := mem_range.mp hi; omega
      simp [zero_pow hj]
    · simp
  have hc : Continuous P := by unfold P; fun_prop
  obtain ⟨t, ht, he⟩ := intermediate_value_Ioo (zero_le_one : (0:ℝ) ≤ 1) hc.continuousOn
    (show (0:ℝ) ∈ Ioo (P 0) (P 1) from ⟨by rw [p0]; exact neg_neg_of_pos (by exact_mod_cast hk),
      by rw [p1]; exact mul_pos (sub_pos.mpr (by exact_mod_cast hkn)) (coeff_pos m.constants_pos
        le_rfl)⟩)
  have hb := sub_pos.mpr ht.2
  let h := t / (1-t)
  have hh : 0 < h := div_pos ht.1 hb
  have hz : (∑ i ∈ range (n+1), ((i : ℝ) - k) * weight K h i) * (1-t)^n = 0 := by
    rw [← he, sum_mul]
    apply sum_congr rfl
    intro i hi
    have hi' : i ≤ n := by simpa using hi
    unfold weight h
    rw [div_pow, show (1-t)^n = (1-t)^(n-i) * (1-t)^i from
      by rw [← pow_add, Nat.sub_add_cancel hi']]
    field_simp [hb.ne']
  have hs := (mul_eq_zero.mp hz).resolve_right (pow_ne_zero n hb.ne')
  refine ⟨h, hh, sub_eq_zero.mp ?_⟩
  calc
    mean n K h - k = ∑ i ∈ range (n+1), ((i : ℝ) - k) * alpha n K i h := by
      simp only [sub_mul, sum_sub_distrib, ← mul_sum, sum_alpha m.constants_pos hh, mul_one, mean]
    _ = 0 := by simp only [alpha, ← mul_div_assoc, ← sum_div, hs, zero_div]

/-- Every intermediate fraction increases to a unique peak and decreases
after it. The exact peak condition is the mean bound-proton count, even
when dissociation constants overlap. -/
theorem intermediate_fraction_unimodal (m : PolyproticSpeciationModel n K Ca Kw) {i : ℕ}
    (hi : 0 < i) (hin : i < n) :
    ∃! a, 0 < a ∧ mean n K a = i ∧
      StrictMonoOn (alpha n K i) (Ioc 0 a) ∧ StrictAntiOn (alpha n K i) (Ici a) := by
  obtain ⟨a, ha, he⟩ := mean_hits m hi hin
  refine ⟨a, ⟨ha, he, ?_, ?_⟩, ?_⟩
  · apply strictMonoOn_of_deriv_pos (convex_Ioc _ _)
      (fun _ hx => (alpha_deriv m.constants_pos hx.1 i).continuousAt.continuousWithinAt)
    intro x hx
    rw [interior_Ioc] at hx
    rw [(alpha_deriv m.constants_pos hx.1 i).deriv]
    exact div_pos (mul_pos (sub_pos.mpr (he ▸ mean_strictMonoOn m hx.1 ha hx.2))
      (alpha_pos m.constants_pos hx.1 hin.le)) hx.1
  · apply strictAntiOn_of_deriv_neg (convex_Ici _)
      (fun _ hx => (alpha_deriv m.constants_pos (ha.trans_le hx) i).continuousAt.continuousWithinAt)
    intro x hx
    rw [interior_Ici] at hx
    have hh := ha.trans hx
    rw [(alpha_deriv m.constants_pos hh i).deriv]
    exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (sub_neg.mpr (he ▸ mean_strictMonoOn
      m ha hh hx))
      (alpha_pos m.constants_pos hh hin.le)) hh
  · intro b hb
    exact (mean_strictMonoOn m).injOn hb.1 ha (hb.2.1.trans he.symm)

/-- Derivative of the mean index with respect to log concentration. -/
theorem mean_log_h_hasDerivAt (m : PolyproticSpeciationModel n K Ca Kw) (u : ℝ) :
    HasDerivAt (fun v => mean n K (Real.exp v)) (variance n K (Real.exp u)) u := by
  apply ((mean_hasDerivAt m.constants_pos (Real.exp_pos u)).comp u (Real.hasDerivAt_exp
    u)).congr_deriv
  exact div_mul_cancel₀ _ (Real.exp_pos u).ne'

/-- Strong-base equivalents required by electroneutrality. -/
def baseOfH (n : ℕ) (K : ℕ → ℝ) (Ca Kw h : ℝ) :=
  Kw / h - h + Ca * (n - mean n K h)

private theorem base_deriv (m : PolyproticSpeciationModel n K Ca Kw) (hh : 0 < h) :
    HasDerivAt (baseOfH n K Ca Kw) (-(Kw/h^2) - 1 - Ca * (variance n K h / h)) h := by
  have hw := (hasDerivAt_const h Kw).div (hasDerivAt_id h) hh.ne'
  have ha := ((mean_hasDerivAt m.constants_pos hh).const_sub (n : ℝ)).const_mul Ca
  apply ((hw.sub (hasDerivAt_id h)).add ha).congr_deriv
  dsimp
  ring

private theorem base_anti (m : PolyproticSpeciationModel n K Ca Kw) :
    StrictAntiOn (baseOfH n K Ca Kw) (Ioi 0) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioi _)
    (fun _ hx => (base_deriv m hx).continuousAt.continuousWithinAt)
  intro x hx
  have hh : 0 < x := interior_subset hx
  rw [(base_deriv m hh).deriv]
  have hw := div_pos m.water_pos (sq_pos_of_pos hh)
  have ha := mul_pos m.acid_pos (div_pos (variance_pos m hh) hh)
  linarith

/-- Exact aqueous balance, including both free ion charges and every bound state. -/
def ChargeBalance (n : ℕ) (K : ℕ → ℝ) (Ca Kw Cb h : ℝ) : Prop :=
  h + Cb = Kw / h + Ca * (n - mean n K h)

private theorem balance_iff (Cb : ℝ) :
    ChargeBalance n K Ca Kw Cb h ↔ baseOfH n K Ca Kw h = Cb := by
  unfold ChargeBalance baseOfH
  constructor <;> intro he <;> linarith

/-- Charge balance has a unique positive solution. -/
theorem chargeBalance_existsUnique (m : PolyproticSpeciationModel n K Ca Kw) (Cb : ℝ) :
    ∃! h, 0 < h ∧ ChargeBalance n K Ca Kw Cb h := by
  let b := max 1 (Kw + Ca*n - Cb + 1)
  let d := max (Kw+1) (Cb+1)
  let a := Kw/d
  have hb1 : 1 ≤ b := le_max_left ..
  have hb : 0 < b := lt_of_lt_of_le zero_lt_one hb1
  have hbd : Kw + Ca*n - Cb + 1 ≤ b := le_max_right ..
  have hd1 : Kw+1 ≤ d := le_max_left ..
  have hd2 : Cb+1 ≤ d := le_max_right ..
  have hd : 0 < d := by linarith [m.water_pos]
  have ha : 0 < a := div_pos m.water_pos hd
  have ha1 : a ≤ 1 := (div_le_iff₀ hd).mpr (by linarith)
  have hw : Kw/b ≤ Kw := (div_le_iff₀ hb).mpr (le_mul_of_one_le_right m.water_pos.le hb1)
  have hwa : Kw/a = d := by unfold a; field_simp [m.water_pos.ne', hd.ne']
  have hc : ContinuousOn (baseOfH n K Ca Kw) (Ioi 0) :=
    fun _ hx => (base_deriv m hx).continuousAt.continuousWithinAt
  obtain ⟨x, hx, he⟩ := isPreconnected_Ioi.intermediate_value (s := Ioi (0:ℝ))
    (show b ∈ Set.Ioi (0:ℝ) from hb) (show a ∈ Set.Ioi (0:ℝ) from ha) hc
    (show Cb ∈ Set.Icc (baseOfH n K Ca Kw b) (baseOfH n K Ca Kw a) from
      ⟨by unfold baseOfH; nlinarith [mul_pos m.acid_pos (mean_pos m hb)],
      by unfold baseOfH; rw [hwa]; linarith [mul_pos m.acid_pos (sub_pos.mpr (mean_lt m ha))]⟩)
  refine ⟨x, ⟨hx, (balance_iff Cb).mpr he⟩, ?_⟩
  intro y hy
  exact (base_anti m).injOn hy.1 hx (((balance_iff Cb).mp hy.2).trans he.symm)

/-- Positive solution selected from the existence theorem. -/
def hydrogen (m : PolyproticSpeciationModel n K Ca Kw) (Cb : ℝ) :=
  (chargeBalance_existsUnique m Cb).exists.choose

private theorem hydrogen_spec (m : PolyproticSpeciationModel n K Ca Kw) (Cb : ℝ) :
    0 < hydrogen m Cb ∧ ChargeBalance n K Ca Kw Cb (hydrogen m Cb) :=
  (chargeBalance_existsUnique m Cb).exists.choose_spec

/-- pH obtained from the charge-balance solution. -/
def titrationPH (m : PolyproticSpeciationModel n K Ca Kw) (Cb : ℝ) :=
  -Real.log (hydrogen m Cb) / Real.log 10

/-- Adding base strictly increases the titration pH. -/
theorem titrationPH_strictMono (m : PolyproticSpeciationModel n K Ca Kw) : StrictMono
  (titrationPH m) := by
  intro a b hab
  obtain ⟨ha, hea⟩ := hydrogen_spec m a
  obtain ⟨hb, heb⟩ := hydrogen_spec m b
  have hlt : hydrogen m b < hydrogen m a := by
    by_contra! h
    have hle : baseOfH n K Ca Kw (hydrogen m b) ≤ baseOfH n K Ca Kw (hydrogen m a) :=
      (base_anti m).antitoneOn ha hb h
    rw [(balance_iff a).mp hea, (balance_iff b).mp heb] at hle
    exact hab.not_ge hle
  exact div_lt_div_of_pos_right (neg_lt_neg (Real.log_lt_log hb hlt)) (Real.log_pos (by norm_num))

/-- Differential strong-base capacity, evaluated at hydrogen concentration `h`. -/
def capacity (n : ℕ) (K : ℕ → ℝ) (Ca Kw h : ℝ) :=
  Real.log 10 * (h + Kw / h + Ca * variance n K h)

/-- Full capacity is the positive slope of required base concentration against pH. -/
theorem bufferCapacity_hasDerivAt_pos (m : PolyproticSpeciationModel n K Ca Kw) (p : ℝ) :
    HasDerivAt (fun q : ℝ => baseOfH n K Ca Kw ((10:ℝ)^(-q)))
      (capacity n K Ca Kw ((10:ℝ)^(-p))) p ∧ 0 < capacity n K Ca Kw ((10:ℝ)^(-p)) := by
  have hh := Real.rpow_pos_of_pos (by norm_num : (0:ℝ) < 10) (-p)
  constructor
  · apply ((base_deriv m hh).comp p ((hasDerivAt_id p).neg.const_rpow
      (by norm_num : (0:ℝ) < 10))).congr_deriv
    unfold capacity
    dsimp
    field_simp [hh.ne']
    ring
  · exact mul_pos (Real.log_pos (by norm_num))
      (add_pos (add_pos hh (div_pos m.water_pos hh)) (mul_pos m.acid_pos (variance_pos m hh)))

/-- An explicit realization of the dissociation assumptions. -/
theorem PolyproticSpeciationModel_satisfiable {n : ℕ} (hn : 0 < n) :
    ∃ K Ca Kw, PolyproticSpeciationModel n K Ca Kw :=
  ⟨fun _ => 1, 1, 1, hn, fun _ _ => zero_lt_one, zero_lt_one, zero_lt_one⟩

/-- Summing individual ionic charges recovers the acid term in electroneutrality.
Each physical contribution to capacity is strictly positive. The acid
contribution requires a genuine protonation step and positive population,
the water contribution requires a positive ion product. -/
theorem PolyproticSpeciationModel_bridge (m : PolyproticSpeciationModel n K Ca Kw) (hh : 0 < h) :
    (∑ i ∈ range (n+1), ((n : ℝ) - i) * (Ca * alpha n K i h)) = Ca * (n - mean n K h) ∧
    0 < Kw/h ∧ 0 < Ca * variance n K h ∧
      Real.log 10 * (h + Kw/h) < capacity n K Ca Kw h := by
  have hw := div_pos m.water_pos hh
  have ha := mul_pos m.acid_pos (variance_pos m hh)
  refine ⟨?_, hw, ha, mul_lt_mul_of_pos_left (lt_add_of_pos_right _ ha) (Real.log_pos
    (by norm_num))⟩
  calc
    _ = Ca * ∑ i ∈ range (n+1), ((n : ℝ) - i) * alpha n K i h := by
      rw [mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    _ = _ := by simp only [sub_mul, sum_sub_distrib, ← mul_sum, sum_alpha m.constants_pos hh,
      mul_one, mean]

private def thirdMoment (n : ℕ) (K : ℕ → ℝ) (h : ℝ) :=
  ∑ i ∈ range (n+1), ((i : ℝ) - mean n K h)^3 * alpha n K i h

private theorem variance_deriv (m : PolyproticSpeciationModel n K Ca Kw) (hh : 0 < h) :
    HasDerivAt (variance n K) (thirdMoment n K h / h) h := by
  apply (HasDerivAt.fun_sum (u := range (n+1)) (fun i _ =>
    (((mean_hasDerivAt m.constants_pos hh).const_sub (i : ℝ)).pow 2).mul
      (alpha_deriv m.constants_pos hh i))).congr_deriv
  have hz := congrArg (fun v => (-2 * variance n K h / h) * v) (centered_sum m.constants_pos hh)
  simp only [mul_zero, mul_sum] at hz
  rw [thirdMoment, sum_div, ← add_zero (∑ i ∈ _, _ / h), ← hz, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  dsimp
  ring

private theorem capacity_deriv (m : PolyproticSpeciationModel n K Ca Kw) (hh : 0 < h) :
    HasDerivAt (capacity n K Ca Kw)
      (Real.log 10 * (1 - Kw/h^2 + Ca * thirdMoment n K h / h)) h := by
  apply ((((hasDerivAt_id h).add ((hasDerivAt_const h Kw).div (hasDerivAt_id h) hh.ne')).add
    ((variance_deriv m hh).const_mul Ca)).const_mul (Real.log 10)).congr_deriv
  dsimp
  ring

/-- Explicit separated-diprotic counterexample with `Ka₁ = 10⁻³`, `Ka₂ = 10⁻⁷`,
`Ca = Ka₂`, and `Kw = (3334/6667) Ka₂²`. At `h = Ka₂` (where populations are
proportional to `(10000, 10000, 1)` in increasing bound-proton order), the
theorem directly proves `PolyproticSpeciationModel`, exact charge balance at the first
stoichiometric equivalence (`Cb = Ca`), and strictly positive buffer-capacity
derivative `0 < deriv (capacity 2 K a Kw) a` (with its exact rational multiple
of `Real.log 10`).

As interpretive corollaries of this proved `dβ/dh > 0` inequality, the buffer
capacity has no local maximum at `h = Ka₂`, and the inverse pH-versus-base
titration curve has nonzero curvature there (`B'(p) = β > 0`,
`B''(p) = -ln(10) h dβ/dh`, `(B⁻¹)'' = -B''/(B')³`). More generally,
stationarity requires `h - Kw/h + Ca E[(i - mean)³] = 0`, so a separation of
four pKa units alone does not place a capacity maximum or titration inflection
exactly at `pKa₂`. -/
theorem separated_diprotic_counterexample :
    let a : ℝ := 1/10000000
    let K : ℕ → ℝ := fun i => if i = 0 then a else 1/1000
    let Kw := (3334/6667 : ℝ) * a^2
    PolyproticSpeciationModel 2 K a Kw ∧ ChargeBalance 2 K a Kw a a ∧
      deriv (capacity 2 K a Kw) a = Real.log 10 * (148181477037/296340742963) ∧
      0 < deriv (capacity 2 K a Kw) a := by
  dsimp only
  let a : ℝ := 1/10000000
  let K : ℕ → ℝ := fun i => if i = 0 then a else 1/1000
  let Kw := (3334/6667 : ℝ) * a^2
  have ha : 0 < a := by norm_num [a]
  have m : PolyproticSpeciationModel 2 K a Kw := by
    refine ⟨by decide, fun i _ => ?_, ha, by positivity [Kw]⟩
    unfold K
    split <;> positivity
  have hm : mean 2 K a = 3334/6667 := by
    norm_num [mean, alpha, partition, weight, coeff, K, a, sum_range_succ]
  have ht : thirdMoment 2 K a = 33330000/296340742963 := by
    norm_num [thirdMoment, hm, alpha, partition, weight, coeff, K, a, sum_range_succ]
  have hd := (capacity_deriv m ha).deriv
  rw [ht] at hd
  have hd' : deriv (capacity 2 K a Kw) a = Real.log 10 * (148181477037/296340742963) := by
    rw [hd]
    norm_num [Kw, a]
  refine ⟨m, ?_, hd', hd' ▸ mul_pos (Real.log_pos (by norm_num)) (by norm_num)⟩
  change ChargeBalance 2 K a Kw a a
  norm_num [ChargeBalance, hm, Kw, a]

end
end FormalChem.AnalyticalChemistry.PolyproticSpeciationAndTitration
