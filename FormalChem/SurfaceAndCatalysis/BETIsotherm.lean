module

public import Chemlib.Foundations.Premises
public import Chemlib.SurfaceAndCatalysis.IsothermInterface
public import Chemlib.SurfaceAndCatalysis.IsothermClass
public import Chemlib.Foundations.QuantityBridge
public import Chemlib.SurfaceAndCatalysis.LangmuirIsotherm
public import Mathlib.Analysis.SpecificLimits.Normed

/-!
# BET adsorption on an unrestricted stack of layers

The fraction of sites carrying exactly n+1 molecules is indexed by n.
Detailed balance sets the first occupancy ratio to C*x and every later
ratio to x. Normalization and the first moment of the geometric series
give the coverage in monolayer units. Keeping the first ratio fixed while
turning off further adsorption recovers the Langmuir isotherm.

To infer capacity, fit the BET ordinate of the measured amount. Dividing
that amount by capacity cancels the capacity from the normalized ordinate.
For C > 0 the curve is convex
on the whole open unit interval exactly when C <= 2. For C > 2 there
is one interior inflection, with negative curvature on its left.
Unit coverage occurs at x = 1/(1+sqrt(C)), where the normalized BET
ordinate is 1/sqrt(C). The ordinate equals one inside the interval
exactly when C = 1, in which case it equals one throughout the interval.

The pressure window and the layer balance impose distinct restrictions.
At x = 1 the coverage formula is singular. At x = 3/2 and C = 4 its
rational continuation gives negative coverage even though the normalized
ordinate still lies on the BET line. Within the window, capping adsorption
at one layer while retaining the first ratio 4*x gives noncollinear BET
ordinates at x = 1/4, 1/2 and 3/4.

## BETIsothermModel

1. `BETIsothermModel` fixes positive BET constant `c` and monolayer capacity, relative pressure
   `x`, a vacant fraction and fractions `occupied n` for exactly `n + 1` molecules. These
   occupied fractions sum to one minus the vacant fraction.
2. Each site supports an unlimited column. The first molecule has occupancy ratio `c * x`
   relative to vacancy. Each further molecule has the same ratio `x` to the preceding height.
3. The series requires dimensionless `0 < x = p / p₀ < 1` for adsorption below saturation.
   For a low-pressure fit, use the range where the layer ratios describe the sample.
   The model specifies no universal fitting interval. Uptake and capacity share units.
4. At saturation the geometric tail no longer decays. A one-layer cap can spoil linearity
   even below saturation, as the monolayer counterexample shows.
5. The affine BET ordinate follows algebraically from the coverage formula in the stated
   domain. The line alone cannot establish multilayer equilibrium, as the continuation
   to negative coverage above saturation illustrates.

## Physical Scope
- Quantities use the units and types declared by this module.
- Positivity and regularity hypotheses mark its admissible regime.
- Equations follow the stated coordinates and constitutive conventions.
- Results cover the finite or asymptotic regime in their hypotheses.
- Behavior outside those hypotheses is not inferred by these results.
-/

@[expose] public section

namespace FormalChem.SurfaceAndCatalysis.BETIsotherm

noncomputable section
open Filter Topology Set

/-- Equilibrium of a vacant site and a column with n+1 adsorbed molecules. -/
structure BETIsothermModel where
  /-- BET adsorption constant. -/
  c : ℝ
  /-- Relative pressure. -/
  x : ℝ
  /-- Monolayer capacity. -/
  capacity : ℝ
  /-- Fraction of vacant sites. -/
  vacant : ℝ
  /-- Fractions covered by successive layers. -/
  occupied : ℕ → ℝ
  /-- Positive adsorption constant. -/
  c_pos : 0 < c
  /-- Physical pressure interval. -/
  pressure : x ∈ Ioo 0 1
  /-- Positive monolayer capacity. -/
  capacity_pos : 0 < capacity
  /-- Balance for the first layer. -/
  first : occupied 0 = c * x * vacant
  /-- Balance between successive layers. -/
  nextLayer : ∀ n, occupied (n + 1) = x * occupied n
  /-- Normalization of site fractions. -/
  normalized : HasSum occupied (1 - vacant)

/-- Uptake with independent first-layer and subsequent occupancy ratios. -/
def meanLayers (a r : ℝ) : ℝ := a / ((1 - r) * (1 - r + a))

/-- BET uptake in monolayer units. -/
def coverage (c x : ℝ) : ℝ := c * x / ((1 - x) * (1 + (c - 1) * x))

/-- Mean coverage when adsorption is truncated after the second layer. -/
def twoLayerCoverage (c x : ℝ) : ℝ :=
  c * x * (1 + 2 * x) / (1 + c * x + c * x ^ 2)

/-- Ordinate of the linearized BET plot. -/
def betOrdinate (x amount : ℝ) : ℝ := x / ((1 - x) * amount)

private lemma factor_pos {c x : ℝ} (hc : 0 < c) (hx : x ∈ Ioo 0 1) :
    0 < 1 + (c - 1) * x := by
  nlinarith [mul_pos hc hx.1, hx.2]

/-- Existence of normalized layer populations. -/
theorem betIsothermModel_nonempty : Nonempty BETIsothermModel := by
  refine ⟨⟨1, 1 / 2, 1, 1 / 2, fun n => 1 / 4 * (1 / 2) ^ n, by norm_num, by constructor <;>
    norm_num,
    by norm_num, by norm_num, fun n => by ring, ?_⟩⟩
  convert (hasSum_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).mul_left
    (1 / 4 : ℝ) using 1; norm_num

/-- Layer populations from the balance equations. -/
theorem layerFractions_of_balance {a r v : ℝ} {u : ℕ → ℝ} (hfirst : u 0 = a * v)
    (hnext : ∀ n, u (n + 1) = r * u n) (n : ℕ) : u n = a * v * r ^ n := by
  induction n with
  | zero => simpa using hfirst
  | succ n ih => rw [hnext, ih, pow_succ]; ring

private lemma moment_of_balance {a r v : ℝ} {u : ℕ → ℝ} (ha : 0 < a)
    (hr : r ∈ Ico 0 1) (hfirst : u 0 = a * v) (hnext : ∀ n, u (n + 1) = r * u n)
    (hnorm : HasSum u (1 - v)) :
    HasSum (fun n : ℕ => (n + 1 : ℝ) * u n) (meanLayers a r) := by
  have hgeom := hasSum_geometric_of_lt_one hr.1 hr.2
  have hu : u = fun n => a * v * r ^ n := funext (layerFractions_of_balance hfirst hnext)
  rw [hu] at hnorm ⊢
  have hv := hnorm.unique (hgeom.mul_left (a * v))
  have hsub := sub_pos.mpr hr.2
  have hden : 0 < 1 - r + a := by linarith
  have hv' : v * (1 - r + a) = 1 - r := by
    field_simp [hsub.ne'] at hv
    nlinarith only [hv]
  have hw := (hasSum_choose_mul_geometric_of_norm_lt_one 1
    (show ‖r‖ < 1 by simpa [Real.norm_eq_abs, abs_of_nonneg hr.1] using hr.2)).mul_left (a * v)
  convert hw using 1
  · ext n
    simp
    ring
  · unfold meanLayers
    rw [(eq_div_iff hden.ne').2 hv']
    field_simp [hden.ne', hsub.ne']

/-- BET coverage from layer balance. -/
theorem coverage_of_layer_balance (M : BETIsothermModel) :
    HasSum (fun n : ℕ => (n + 1 : ℝ) * M.occupied n) (coverage M.c M.x) := by
  have h := moment_of_balance (mul_pos M.c_pos M.pressure.1)
    ⟨M.pressure.1.le, M.pressure.2⟩ M.first M.nextLayer M.normalized
  convert h using 1
  unfold coverage meanLayers
  ring_nf

/-- The BET plot is affine in relative pressure. -/
theorem betOrdinate_affine {m c x : ℝ} (hm : 0 < m) (hc : 0 < c) (hx : x ∈ Ioo 0 1) :
    betOrdinate x (m * coverage c x) = 1 / (m * c) + ((c - 1) / (m * c)) * x := by
  unfold coverage betOrdinate
  field_simp [hm.ne', hc.ne', hx.1.ne', (sub_pos.mpr hx.2).ne', (factor_pos hc hx).ne']

/-- Any fitted line agreeing with the amount transform determines both parameters. -/
theorem parameters_of_affine {m c b s : ℝ} (hm : 0 < m) (hc : 0 < c)
    (h : ∀ x ∈ Ioo (0 : ℝ) 1, betOrdinate x (m * coverage c x) = b + s * x) :
    m = 1 / (b + s) ∧ c = 1 + s / b := by
  have hline (x : ℝ) (hx : x ∈ Ioo 0 1) := (betOrdinate_affine hm hc hx).symm.trans (h x hx)
  have h₁ := hline (1 / 2) (by constructor <;> norm_num)
  have h₂ := hline (1 / 4) (by constructor <;> norm_num)
  have hb : b = 1 / (m * c) := by linarith
  have hs : s = (c - 1) / (m * c) := by linarith
  rw [hb, hs]
  have hsum : 1 / (m * c) + (c - 1) / (m * c) = 1 / m := by field_simp; ring
  rw [hsum]
  constructor <;> field_simp
  ring

/-- Low-pressure limit of the coverage. -/
theorem coverage_tendsto_zero (c : ℝ) : Tendsto (coverage c) (𝓝[>] 0) (𝓝 0) := by
  have h : ContinuousAt (coverage c) 0 := by unfold coverage; fun_prop (disch := norm_num)
  simpa [coverage] using h.continuousWithinAt (s := Ioi 0) |>.tendsto

/-- Divergence of coverage at saturation. -/
theorem coverage_tendsto_atTop {c : ℝ} (hc : 0 < c) :
    Tendsto (coverage c) (𝓝[<] 1) atTop := by
  have hid : Tendsto (fun x : ℝ => x) (𝓝[<] 1) (𝓝 1) := nhdsWithin_le_nhds
  have hsub : Tendsto (fun x : ℝ => 1 - x) (𝓝[<] 1) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨by simpa using hid.const_sub 1, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with x (hx : x < 1) using sub_pos.mpr hx
  have hfac : ContinuousAt (fun x : ℝ => c * x / (1 + (c - 1) * x)) 1 := by
    fun_prop (disch := simpa using hc.ne')
  have hlim : Tendsto (fun x : ℝ => c * x / (1 + (c - 1) * x)) (𝓝[<] 1) (𝓝 1) := by
    simpa [hc.ne'] using hfac.continuousWithinAt (s := Iio 1) |>.tendsto
  apply (hsub.inv_tendsto_nhdsGT_zero.atTop_mul_pos zero_lt_one hlim).congr
  intro x
  simp [coverage, div_eq_mul_inv, mul_comm, mul_assoc]

/-- Coverage increases with relative pressure. -/
theorem coverage_strictMonoOn {c : ℝ} (hc : 0 < c) : StrictMonoOn (coverage c) (Ioo 0 1) := by
  intro x hx y hy hxy
  have haux : 0 < 1 + (c - 1) * x * y := by
    nlinarith [mul_lt_mul_of_pos_left hy.2 hx.1, hx.2,
      mul_pos (mul_pos hc hx.1) hy.1]
  unfold coverage
  apply (div_lt_div_iff₀ (mul_pos (sub_pos.mpr hx.2) (factor_pos hc hx))
    (mul_pos (sub_pos.mpr hy.2) (factor_pos hc hy))).2
  nlinarith only [mul_pos (mul_pos hc (sub_pos.mpr hxy)) haux]

/-- Suppressing later layers at fixed first-layer activity gives the monolayer limit. -/
theorem monolayer_langmuir_limit {K p : ℝ} (hK : 0 < K) (hp : 0 < p) :
    meanLayers (K * p) 0 = Chemlib.SurfaceAndCatalysis.LangmuirIsotherm.coverage K p ∧
    Tendsto (meanLayers (K * p)) (𝓝[>] 0) (𝓝 (Chemlib.SurfaceAndCatalysis.LangmuirIsotherm.coverage
      K p)) ∧
    meanLayers (K * p) 0 ∈ Ioo (0 : ℝ) 1 := by
  have he : meanLayers (K * p) 0 = Chemlib.SurfaceAndCatalysis.LangmuirIsotherm.coverage K p := by
    simp [meanLayers, Chemlib.SurfaceAndCatalysis.LangmuirIsotherm.coverage]
  rw [he]
  refine ⟨rfl, ?_, Chemlib.SurfaceAndCatalysis.LangmuirIsotherm.coverage_pos hK hp,
    Chemlib.SurfaceAndCatalysis.LangmuirIsotherm.coverage_lt_one hK hp⟩
  rw [← he]
  have h : ContinuousAt (meanLayers (K * p)) 0 := by
    unfold meanLayers
    fun_prop (disch := norm_num; positivity)
  exact h.continuousWithinAt.tendsto

/-- Criterion for monolayer coverage. -/
theorem coverage_eq_one_iff {c x : ℝ} (hc : 0 < c) (hx : x ∈ Ioo 0 1) :
    coverage c x = 1 ↔ x = 1 / (1 + Real.sqrt c) := by
  have hs := Real.sq_sqrt hc.le
  have hr := Real.sqrt_pos.2 hc
  have hden := mul_pos (sub_pos.mpr hx.2) (factor_pos hc hx)
  unfold coverage
  rw [div_eq_iff hden.ne', eq_div_iff (show (1 + Real.sqrt c) ≠ 0 by positivity)]
  have hplus : 0 < (1 - x) + Real.sqrt c * x := add_pos (sub_pos.mpr hx.2) (mul_pos hr hx.1)
  constructor
  · intro h
    have hf : ((1 - x) + Real.sqrt c * x) * ((1 - x) - Real.sqrt c * x) = 0 := by
      linear_combination - h - x ^ 2 * hs
    linarith [(mul_eq_zero.mp hf).resolve_left hplus.ne']
  · intro h
    linear_combination (1 - x + Real.sqrt c * x) * h - x ^ 2 * hs

/-- Constraints on the normalized BET plot. -/
theorem normalized_ordinate_conditions {c x : ℝ} (hc : 0 < c) (hx : x ∈ Ioo 0 1) :
    (betOrdinate x (coverage c x) = 1 ↔ c = 1) ∧
    (coverage c x = 1 → betOrdinate x (coverage c x) = 1 / Real.sqrt c) ∧
    (∀ m : ℝ, 0 < m → betOrdinate x ((m * coverage c x) / m) = betOrdinate x (coverage c x)) := by
  have hline := betOrdinate_affine (m := 1) zero_lt_one hc hx
  simp only [one_mul] at hline
  constructor
  · rw [hline]
    constructor
    · intro h
      field_simp at h
      have : (c - 1) * (1 - x) = 0 := by nlinarith
      linarith [(mul_eq_zero.mp this).resolve_right (sub_pos.mpr hx.2).ne']
    · rintro rfl
      norm_num
  constructor
  · intro h
    rw [h, betOrdinate, (coverage_eq_one_iff hc hx).mp h]
    have hr := Real.sqrt_pos.2 hc
    field_simp [hr.ne']
    simp
  · intro m hm
    simp [hm.ne']

/-- Cubic with the sign of the second pressure derivative. -/
def curvaturePolynomial (c x : ℝ) : ℝ := 2 - c + 3 * (c - 1) * x + (c - 1) ^ 2 * x ^ 3

private def slope (c x : ℝ) : ℝ :=
  c * (1 + (c - 1) * x ^ 2) / ((1 - x) * (1 + (c - 1) * x)) ^ 2

private lemma coverage_derivative {c x : ℝ} (hc : 0 < c) (hx : x ∈ Ioo 0 1) :
    HasDerivAt (coverage c) (slope c x) x := by
  have hi := hasDerivAt_id' x
  have hd := ((hi.const_sub 1).mul ((hi.const_mul (c - 1)).const_add 1))
  have h := (hi.const_mul c).div hd (mul_pos (sub_pos.mpr hx.2) (factor_pos hc hx)).ne'
  convert h using 1
  · rfl
  unfold slope
  dsimp
  ring

/-- Curvature of the BET isotherm. -/
theorem coverage_second_derivative {c x : ℝ} (hc : 0 < c) (hx : x ∈ Ioo 0 1) :
    deriv (deriv (coverage c)) x =
      2 * c * curvaturePolynomial c x / ((1 - x) * (1 + (c - 1) * x)) ^ 3 := by
  have hi := hasDerivAt_id' x
  have hd := ((hi.const_sub 1).mul ((hi.const_mul (c - 1)).const_add 1))
  have hden := mul_pos (sub_pos.mpr hx.2) (factor_pos hc hx)
  have hnum := ((((hi.pow 2).const_mul (c - 1)).const_add 1).const_mul c)
  have h := hnum.div (hd.pow 2) (pow_ne_zero 2 hden.ne')
  have hs : HasDerivAt (slope c)
      (2 * c * curvaturePolynomial c x / ((1 - x) * (1 + (c - 1) * x)) ^ 3) x := by
    convert h using 1
    · rfl
    unfold curvaturePolynomial
    dsimp
    field_simp [(sub_pos.mpr hx.2).ne', (factor_pos hc hx).ne']
    ring
  apply (hs.congr_of_eventuallyEq ?_).deriv
  filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy using (coverage_derivative hc hy).deriv

private lemma polynomial_pos {c x : ℝ} (hc : 0 < c) (hc₂ : c ≤ 2) (hx : x ∈ Ioo 0 1) :
    0 < curvaturePolynomial c x := by
  have hbase := sub_pos.mpr hx.2
  have hlin : 1 - x < 1 + (c - 1) * x := by nlinarith [mul_pos hc hx.1]
  have hcube := pow_lt_pow_left₀ hlin hbase.le (by decide : 3 ≠ 0)
  have hsquare : (c - 1) ^ 2 ≤ 1 := by nlinarith [mul_nonneg hc.le (sub_nonneg.mpr hc₂)]
  have hbound := mul_le_mul_of_nonneg_right hsquare (pow_nonneg hbase.le 3)
  apply pos_of_mul_pos_right (a := c) _ hc.le
  unfold curvaturePolynomial
  nlinarith only [hcube, hbound]

private lemma curvature_factor_pos {c x : ℝ} (hc : 0 < c) (hx : x ∈ Ioo 0 1) :
    0 < 2 * c / ((1 - x) * (1 + (c - 1) * x)) ^ 3 :=
  div_pos (by positivity) (pow_pos (mul_pos (sub_pos.mpr hx.2) (factor_pos hc hx)) 3)

private lemma curvature_factored {c x : ℝ} (hc : 0 < c) (hx : x ∈ Ioo 0 1) :
    deriv (deriv (coverage c)) x =
    (2 * c / ((1 - x) * (1 + (c - 1) * x)) ^ 3) * curvaturePolynomial c x := by
  rw [coverage_second_derivative hc hx]
  ring

/-- The unique inflection for C > 2 is the physical root of the curvature cubic. -/
theorem coverage_inflection_iff {c : ℝ} (hc : 0 < c) :
    2 < c ↔ ∃! z, z ∈ Ioo (0 : ℝ) 1 ∧ deriv (deriv (coverage c)) z = 0 ∧
      (∀ x ∈ Ioo (0 : ℝ) z, deriv (deriv (coverage c)) x < 0) ∧
      (∀ x ∈ Ioo z 1, 0 < deriv (deriv (coverage c)) x) := by
  constructor
  · intro hc₂
    have hmono : StrictMonoOn (curvaturePolynomial c) (Icc 0 1) := by
      intro x hx y _ hxy
      unfold curvaturePolynomial
      have hl := mul_lt_mul_of_pos_left hxy (show 0 < 3 * (c - 1) by linarith)
      have hp := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.1 hxy.le 3) (sq_nonneg (c - 1))
      linarith
    have hcont : Continuous (curvaturePolynomial c) := by unfold curvaturePolynomial; fun_prop
    have hzero : 0 ∈ Ioo (curvaturePolynomial c 0) (curvaturePolynomial c 1) := by
      constructor <;> unfold curvaturePolynomial <;> nlinarith [sq_pos_of_pos hc]
    obtain ⟨z, hz, hzroot⟩ := intermediate_value_Ioo (by norm_num : (0 : ℝ) ≤ 1)
      hcont.continuousOn hzero
    refine ⟨z, ⟨hz, ?_, ?_, ?_⟩, ?_⟩
    · rw [curvature_factored hc hz, hzroot, mul_zero]
    · intro x hx
      have hx' : x ∈ Ioo (0 : ℝ) 1 := ⟨hx.1, hx.2.trans hz.2⟩
      rw [curvature_factored hc hx']
      exact mul_neg_of_pos_of_neg (curvature_factor_pos hc hx')
        ((hmono (Ioo_subset_Icc_self hx') (Ioo_subset_Icc_self hz) hx.2).trans_eq hzroot)
    · intro x hx
      have hx' : x ∈ Ioo (0 : ℝ) 1 := ⟨hz.1.trans hx.1, hx.2⟩
      rw [curvature_factored hc hx']
      exact mul_pos (curvature_factor_pos hc hx')
        (hzroot ▸ hmono (Ioo_subset_Icc_self hz) (Ioo_subset_Icc_self hx') hx.1)
    · rintro y ⟨hy, he, _⟩
      rw [curvature_factored hc hy] at he
      apply hmono.injOn (Ioo_subset_Icc_self hy) (Ioo_subset_Icc_self hz)
      exact ((mul_eq_zero.mp he).resolve_left (curvature_factor_pos hc hy).ne').trans hzroot.symm
  · rintro ⟨z, ⟨hz, he, _⟩, _⟩
    by_contra! h
    rw [curvature_factored hc hz] at he
    exact (mul_pos (curvature_factor_pos hc hz) (polynomial_pos hc h hz)).ne' he

/-- Criterion for convexity of the isotherm. -/
theorem coverage_convexOn_iff {c : ℝ} (hc : 0 < c) :
    ConvexOn ℝ (Ioo 0 1) (coverage c) ↔ c ≤ 2 := by
  constructor
  · intro hconv
    by_contra! h
    obtain ⟨z, ⟨hz, _, hleft, _⟩, _⟩ := (coverage_inflection_iff hc).mp h
    have hx : z / 2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hz.1], by linarith [hz.2]⟩
    have hneg := hleft (z / 2) ⟨hx.1, by linarith [hz.1]⟩
    have hmon := hconv.monotoneOn_deriv fun y hy => (coverage_derivative hc hy).differentiableAt
    have hn := hmon.derivWithin_nonneg (x := z / 2)
    rw [derivWithin_of_isOpen isOpen_Ioo hx] at hn
    exact hneg.not_ge hn
  · intro hc₂
    apply StrictConvexOn.convexOn
    apply strictConvexOn_of_deriv2_pos' (convex_Ioo 0 1)
      (fun x hx => (coverage_derivative hc hx).continuousAt.continuousWithinAt)
    intro x hx
    change 0 < deriv (deriv (coverage c)) x
    rw [curvature_factored hc hx]
    exact mul_pos (curvature_factor_pos hc hx) (polynomial_pos hc hc₂ hx)

/-- At C = 4 the convexity claim fails and unit coverage has ordinate 1/2. -/
theorem catalog_counterexample :
    ¬ ConvexOn ℝ (Ioo 0 1) (coverage 4) ∧ coverage 4 (1 / 3) = 1 ∧
      betOrdinate (1 / 3) (coverage 4 (1 / 3)) = 1 / 2 := by
  rw [coverage_convexOn_iff (by norm_num : (0 : ℝ) < 4)]
  norm_num [coverage, betOrdinate]

/-- Truncating adsorption after two layers breaks the affine BET plot even strictly inside the
physical pressure window. At `c = 4`, `m = 1`, and `x = 1/2`, every denominator is positive,
but the finite-layer ordinate is `1` while the infinite-multilayer affine expression is `5/8`. -/
theorem betOrdinate_affine_twoLayer_counterexample :
    (0 : ℝ) < 4 ∧
      (0 : ℝ) < 1 ∧
      (1 / 2 : ℝ) ∈ Ioo 0 1 ∧
      (0 : ℝ) < 1 + 4 * (1 / 2) + 4 * (1 / 2) ^ 2 ∧
      (0 : ℝ) < (1 - 1 / 2) * twoLayerCoverage 4 (1 / 2) ∧
      (0 : ℝ) < 1 * 4 ∧
      betOrdinate (1 / 2) (1 * twoLayerCoverage 4 (1 / 2)) ≠
        1 / (1 * 4) + ((4 - 1) / (1 * 4)) * (1 / 2) := by
  norm_num [twoLayerCoverage, betOrdinate]

/-- Above saturation, agreement with the BET line can coexist with negative coverage. -/
theorem coverage_supersaturation_counterexample :
    coverage 4 (3 / 2) = -(24 / 11) ∧
      betOrdinate (3 / 2) (coverage 4 (3 / 2)) = 1 / 4 + (3 / 4) * (3 / 2) := by
  norm_num [coverage, betOrdinate]

/-- With subsequent occupancy ratios set to zero, no affine function fits even
these three interior pressures at unit capacity and C = 4. -/
theorem betOrdinate_monolayer_counterexample :
    ¬ ∃ b s : ℝ,
      betOrdinate (1 / 4) (meanLayers (4 * (1 / 4)) 0) = b + s * (1 / 4) ∧
      betOrdinate (1 / 2) (meanLayers (4 * (1 / 2)) 0) = b + s * (1 / 2) ∧
      betOrdinate (3 / 4) (meanLayers (4 * (3 / 4)) 0) = b + s * (3 / 4) := by
  rintro ⟨b, s, h₁, h₂, h₃⟩
  norm_num [betOrdinate, meanLayers] at h₁ h₂ h₃
  linarith

/-- Relation to the shared isotherm assumptions. -/
theorem betIsothermModel_bridge (M : BETIsothermModel) :
    HasSum (fun n : ℕ => (n + 1 : ℝ) * M.occupied n) (coverage M.c M.x) ∧
      betOrdinate M.x (M.capacity * coverage M.c M.x) =
        1 / (M.capacity * M.c) + ((M.c - 1) / (M.capacity * M.c)) * M.x :=
  ⟨coverage_of_layer_balance M, betOrdinate_affine M.capacity_pos M.c_pos M.pressure⟩

open Chemlib.Foundations.Premises Chemlib.Foundations.Units
open Chemlib.SurfaceAndCatalysis.IsothermClass

/-- As the upper-layer weight vanishes, the mean number of layers approaches
the occupied fraction of a single Langmuir layer at the same pressure. -/
theorem monolayer_limit (site : LangmuirSite) (p : PositivePressure) :
    Tendsto (meanLayers (site.K * p.P)) (𝓝[>] 0)
      (𝓝 (AdsorptionIsotherm.coverage site p.P)) :=
  (monolayer_langmuir_limit site.K_pos p.P_pos).2.1

/-- Below saturation the fraction of columns with at least one adsorbate is
Langmuir coverage at activity x/(1-x), where x is the relative pressure. -/
theorem occupied_columns (site : LangmuirSite) (p sat : Quantity Pressure)
    (hp : 0 < p.value) (hs : p.value < sat.value) :
    let x := (Chemlib.Foundations.QuantityBridge.sameDimRatio p sat).value
    (1 - x) * coverage site.K x = AdsorptionIsotherm.coverage site (x / (1 - x)) := by
  let x := p.value / sat.value
  have hx := div_pos hp (hp.trans hs)
  have hd : 0 < 1 - x := sub_pos.mpr ((div_lt_one (hp.trans hs)).mpr hs)
  change (1 - x) * coverage site.K x =
    Chemlib.SurfaceAndCatalysis.LangmuirIsotherm.coverage site.K (x / (1 - x))
  unfold coverage Chemlib.SurfaceAndCatalysis.LangmuirIsotherm.coverage
  rw [show 1 + (site.K - 1) * x = 1 - x + site.K * x by ring]
  have hK := site.K_pos
  have hx' : 0 < x := hx
  field_simp

end
end FormalChem.SurfaceAndCatalysis.BETIsotherm
