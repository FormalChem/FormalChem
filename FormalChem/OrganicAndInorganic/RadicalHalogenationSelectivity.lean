import Chemlib.Kinetics.ArrheniusLaw
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Radical halogenation at competing C-H sites

Competing sites share an Arrhenius prefactor within each halogen series. The activation
barrier interpolates between a common early barrier and a late barrier shifted by the
bond dissociation energy. The intercept absorbs the reference energy. Both energies use molar R*T units.

Each abstraction yields one product at fixed site abundance and common integrated radical exposure.

## Physical scope

Within each halogen series, competing C–H sites share an Arrhenius prefactor and
an early-barrier intercept. The selectivity comparison assumes positive temperature,
ordered bond energies and `0 < alphaCl < alphaBr < 1`. Bulk product odds require
fixed site abundances, common positive integrated exposure and an active reference channel.
-/

namespace FormalChem.OrganicAndInorganic.RadicalHalogenationSelectivity

noncomputable section

open Chemlib.Kinetics.ArrheniusLaw (arrhenius arrhenius_pos)
open Filter Topology

/-- Site-independent kinetic parameters for one halogen. -/
structure Halogen where
  prefactor : ℝ
  intercept : ℝ

/-- Linear interpolation of the early and late barrier estimates. -/
def barrier (h : Halogen) (alpha bond : ℝ) : ℝ :=
  (1 - alpha) * h.intercept + alpha * (h.intercept + bond)

/-- Per-site propagation constant for abstraction at the specified bond. -/
def siteRate (h : Halogen) (alpha R T bond : ℝ) : ℝ :=
  arrhenius h.prefactor (barrier h alpha bond) R T

/-- Amount formed by mass action over a common integrated radical exposure. -/
def amount (exposure sites k : ℝ) : ℝ := exposure * (sites * k)

/-- First yield divided by total yield. Product fractions require nonnegative yields and positive total. -/
def fraction (first second : ℝ) : ℝ := first / (first + second)

/-- Per-site selectivity for the first bond relative to the reference bond. -/
def selectivity (h : Halogen) (alpha R T bond reference : ℝ) : ℝ :=
  siteRate h alpha R T bond / siteRate h alpha R T reference

private theorem rate_pos {h : Halogen} (hp : 0 < h.prefactor) (alpha R T bond : ℝ) :
    0 < siteRate h alpha R T bond := arrhenius_pos hp

/-- Nonnegative channels with positive total yield give two fractions in [0,1] summing to one. -/
theorem product_fractions {e : ℝ} (he : 0 < e) {s t k l : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hk : 0 ≤ k) (hl : 0 ≤ l) (htotal : 0 < s * k + t * l) :
    fraction (amount e s k) (amount e t l) = s * k / (s * k + t * l) ∧
    fraction (amount e t l) (amount e s k) = t * l / (s * k + t * l) ∧
    fraction (amount e s k) (amount e t l) + fraction (amount e t l) (amount e s k) = 1 ∧
    fraction (amount e s k) (amount e t l) ∈ Set.Icc 0 1 ∧
    fraction (amount e t l) (amount e s k) ∈ Set.Icc 0 1 := by
  simp only [fraction, amount, ← mul_add, mul_div_mul_left _ _ he.ne', add_comm (t * l)]
  exact ⟨trivial, trivial, by rw [← add_div, div_self htotal.ne'],
    ⟨div_nonneg (mul_nonneg hs hk) htotal.le, (div_le_one htotal).mpr (by nlinarith [mul_nonneg ht hl])⟩,
    ⟨div_nonneg (mul_nonneg ht hl) htotal.le, (div_le_one htotal).mpr (by nlinarith [mul_nonneg hs hk])⟩⟩

/-- With a positive reference yield, product odds include the site-abundance ratio. -/
theorem product_ratio_with_sites {e : ℝ} (he : 0 < e) {s t k l : ℝ}
    (_hfirst : 0 ≤ amount e s k) (_hreference : 0 < amount e t l) :
    amount e s k / amount e t l = (s / t) * (k / l) := by
  rw [amount, amount, mul_div_mul_left _ _ he.ne', div_mul_div_comm]

/-- For active channels, per-site rate odds give bulk odds exactly at equal abundance. -/
theorem product_ratio_eq_rate_ratio_iff {e s t k l : ℝ} (he : 0 < e)
    (hs : 0 ≤ s) (ht : 0 < t) (hk : 0 < k) (hl : 0 < l) :
    amount e s k / amount e t l = k / l ↔ s = t := by
  rw [product_ratio_with_sites he (by unfold amount; positivity) (by unfold amount; positivity),
    mul_eq_right₀ (div_pos hk hl).ne', div_eq_one_iff_eq ht.ne']

/-- Cancellation of the common Arrhenius prefactor and the early barrier. -/
theorem selectivity_eq_exp {h : Halogen} (hp : 0 < h.prefactor) (alpha R T b d : ℝ) :
    selectivity h alpha R T b d = Real.exp (alpha * (d - b) / (R * T)) := by
  unfold selectivity siteRate arrhenius
  rw [mul_div_mul_left _ _ hp.ne', ← Real.exp_sub]
  congr 1
  unfold barrier
  ring

/-- The bulk distribution combines site multiplicity with barrier discrimination. -/
theorem product_ratio_eq_weighted_exp {h : Halogen} (hp : 0 < h.prefactor)
    {e : ℝ} (he : 0 < e) (s t alpha R T b d : ℝ) (hs : 0 ≤ s) (ht : 0 < t) :
    amount e s (siteRate h alpha R T b) / amount e t (siteRate h alpha R T d) =
      (s / t) * Real.exp (alpha * (d - b) / (R * T)) := by
  rw [product_ratio_with_sites he (mul_nonneg he.le (mul_nonneg hs (rate_pos hp _ _ _ _).le))
    (mul_pos he (mul_pos ht (rate_pos hp _ _ _ _)))]
  exact congrArg ((s / t) * ·) (selectivity_eq_exp hp alpha R T b d)

/-- Integrating one channel gives its yield at the common radical exposure. -/
theorem yield_eq_amount_of_parallel_ode {P rad : ℝ → ℝ} {s k T : ℝ} (hT : 0 ≤ T)
    (hP0 : P 0 = 0) (hrad : ContinuousOn rad (Set.Icc 0 T))
    (hode : ∀ t ∈ Set.Icc 0 T, HasDerivAt P (s * k * rad t) t) :
    P T = amount (∫ t in 0..T, rad t) s k := by
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := P)
    (a := 0) (b := T) (by rwa [Set.uIcc_of_le hT])
    ((hrad.intervalIntegrable_of_Icc hT).const_mul (s * k))
  rw [intervalIntegral.integral_const_mul, hP0, sub_zero, mul_comm] at hi
  exact hi.symm

/-- The common exposure cancels between two parallel channels. -/
theorem selectivity_of_parallel_ode {P₁ P₂ rad : ℝ → ℝ} {s₁ s₂ k₁ k₂ T : ℝ}
    (hT : 0 < T) (hP₁0 : P₁ 0 = 0) (hP₂0 : P₂ 0 = 0)
    (hrad : ContinuousOn rad (Set.Icc 0 T)) (hnonneg : ∀ t ∈ Set.Ioc 0 T, 0 ≤ rad t)
    (hpos : ∃ t ∈ Set.Icc 0 T, 0 < rad t) (hs₂ : 0 < s₂) (hk₂ : 0 < k₂)
    (hode₁ : ∀ t ∈ Set.Icc 0 T, HasDerivAt P₁ (s₁ * k₁ * rad t) t)
    (hode₂ : ∀ t ∈ Set.Icc 0 T, HasDerivAt P₂ (s₂ * k₂ * rad t) t) :
    P₁ T / P₂ T = (s₁ / s₂) * (k₁ / k₂) := by
  have he := intervalIntegral.integral_pos hT hrad hnonneg hpos
  rw [yield_eq_amount_of_parallel_ode hT.le hP₁0 hrad hode₁,
    yield_eq_amount_of_parallel_ode hT.le hP₂0 hrad hode₂, amount, amount,
    div_mul_div_comm, div_eq_div_iff (mul_pos he (mul_pos hs₂ hk₂)).ne' (mul_pos hs₂ hk₂).ne']
  ring

/-- Arrhenius rates separate multiplicity and barrier effects in the measured yields. -/
theorem bulk_ratio_of_parallel_ode_arrhenius {h : Halogen} (hp : 0 < h.prefactor)
    {P₁ P₂ rad : ℝ → ℝ} {s₁ s₂ alpha R temp b₁ b₂ T : ℝ}
    (hT : 0 < T) (hP₁0 : P₁ 0 = 0) (hP₂0 : P₂ 0 = 0)
    (hrad : ContinuousOn rad (Set.Icc 0 T)) (hnonneg : ∀ t ∈ Set.Ioc 0 T, 0 ≤ rad t)
    (hpos : ∃ t ∈ Set.Icc 0 T, 0 < rad t) (hs₂ : 0 < s₂)
    (hode₁ : ∀ t ∈ Set.Icc 0 T, HasDerivAt P₁ (s₁ * siteRate h alpha R temp b₁ * rad t) t)
    (hode₂ : ∀ t ∈ Set.Icc 0 T, HasDerivAt P₂ (s₂ * siteRate h alpha R temp b₂ * rad t) t) :
    P₁ T / P₂ T = (s₁ / s₂) * Real.exp (alpha * (b₂ - b₁) / (R * temp)) := by
  rw [selectivity_of_parallel_ode hT hP₁0 hP₂0 hrad hnonneg hpos hs₂
    (rate_pos hp _ _ _ _) hode₁ hode₂, ← selectivity_eq_exp hp]
  rfl

/-- Heating reduces the enrichment of the weaker bond. -/
theorem selectivity_strictAntiOn_temp {h : Halogen} (hp : 0 < h.prefactor)
    {alpha R b d : ℝ} (ha : 0 < alpha) (hR : 0 < R) (hbd : b < d) :
    StrictAntiOn (fun temp => selectivity h alpha R temp b d) (Set.Ioi 0) := by
  intro x hx y _ hxy
  simp only [selectivity_eq_exp hp, Real.exp_lt_exp]
  exact div_lt_div_of_pos_left (mul_pos ha (sub_pos.mpr hbd)) (mul_pos hR hx)
    (mul_lt_mul_of_pos_left hxy hR)

/-- At high temperature the per-site rates approach equal odds. -/
theorem selectivity_tendsto_one_atTop_temp {h : Halogen} (hp : 0 < h.prefactor)
    {R : ℝ} (hR : 0 < R) (alpha b d : ℝ) :
    Tendsto (fun temp => selectivity h alpha R temp b d) atTop (𝓝 1) := by
  simpa only [selectivity_eq_exp hp, Real.exp_zero, id_eq] using
    ((tendsto_const_nhds (x := alpha * (d - b))).div_atTop
      (tendsto_id.const_mul_atTop hR)).rexp

/-- The physical interpolation coefficient is the slope in natural-log units. -/
theorem hammond_log {h : Halogen} (hp : 0 < h.prefactor) (alpha R T b d : ℝ) :
    Real.log (selectivity h alpha R T b d) = alpha * (d - b) / (R * T) := by
  rw [selectivity_eq_exp hp, Real.log_exp]

/-- Decimal-log slope for the same energy interpolation coefficient. -/
theorem hammond_log10 {h : Halogen} (hp : 0 < h.prefactor) (alpha R T b d : ℝ) :
    Real.logb 10 (selectivity h alpha R T b d) =
      alpha * (d - b) / (R * T * Real.log 10) := by
  rw [Real.logb, hammond_log hp, div_div]

/-- With physical positive parameters, omitting the base conversion is exact
only for equal bond energies. Every unequal pair is a counterexample. -/
theorem uncorrected_log10_iff {h : Halogen} (hp : 0 < h.prefactor)
    {alpha R T : ℝ} (ha : 0 < alpha) (hR : 0 < R) (hT : 0 < T) (b d : ℝ) :
    Real.logb 10 (selectivity h alpha R T b d) = alpha * (d - b) / (R * T) ↔ b = d := by
  have hlog : 1 < Real.log 10 := (Real.lt_log_iff_exp_lt (by norm_num)).2
    (Real.exp_one_lt_three.trans (by norm_num))
  rw [Real.logb, hammond_log hp, div_eq_iff (by linarith : Real.log 10 ≠ 0)]
  constructor
  · intro eq
    have prod : alpha * (d - b) / (R * T) * (Real.log 10 - 1) = 0 := by linarith
    have hz := (mul_eq_zero.mp prod).resolve_right (sub_ne_zero.mpr hlog.ne')
    have hn := (div_eq_zero_iff.mp hz).resolve_right (mul_pos hR hT).ne'
    exact (sub_eq_zero.mp ((mul_eq_zero.mp hn).resolve_left ha.ne')).symm
  · rintro rfl
    simp

/-- For an interior transition state the barrier shift is strictly partial. -/
theorem partial_barrier_shift (h : Halogen) {alpha b d : ℝ} (ha : 0 < alpha)
    (ha1 : alpha < 1) (hbd : b < d) :
    0 < barrier h alpha d - barrier h alpha b ∧
      barrier h alpha d - barrier h alpha b < d - b := by
  have eq : barrier h alpha d - barrier h alpha b = alpha * (d - b) := by
    unfold barrier
    ring
  rw [eq]
  exact ⟨mul_pos ha (sub_pos.mpr hbd), mul_lt_of_lt_one_left (sub_pos.mpr hbd) ha1⟩

private theorem one_lt_selectivity {h : Halogen} (hp : 0 < h.prefactor)
    {alpha R T b d : ℝ} (ha : 0 < alpha) (hRT : 0 < R * T) (hbd : b < d) :
    1 < selectivity h alpha R T b d := by
  rw [selectivity_eq_exp hp, Real.one_lt_exp_iff]
  exact div_pos (mul_pos ha (sub_pos.mpr hbd)) hRT

/-- Ordered primary, secondary and tertiary BDEs reverse the per-site rate order. -/
theorem tertiary_secondary_primary_rates {h : Halogen} (hp : 0 < h.prefactor)
    {alpha R T p s t : ℝ} (ha : 0 < alpha) (hRT : 0 < R * T) (hts : t < s) (hsp : s < p) :
    siteRate h alpha R T p < siteRate h alpha R T s ∧
    siteRate h alpha R T s < siteRate h alpha R T t := by
  exact ⟨(one_lt_div (rate_pos hp _ _ _ _)).mp (one_lt_selectivity hp ha hRT hsp),
    (one_lt_div (rate_pos hp _ _ _ _)).mp (one_lt_selectivity hp ha hRT hts)⟩

/-- Every favored-to-reference rate ratio grows with sensitivity. -/
theorem selectivity_strictMono {h : Halogen} (hp : 0 < h.prefactor)
    {R T b d : ℝ} (hRT : 0 < R * T) (hbd : b < d) :
    StrictMono (fun alpha => selectivity h alpha R T b d) := by
  intro x y hxy
  simp only [selectivity_eq_exp hp, Real.exp_lt_exp]
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hxy (sub_pos.mpr hbd)) hRT

private theorem continuous_selectivity {h : Halogen} (hp : 0 < h.prefactor) (R T b d : ℝ) :
    Continuous (fun alpha => selectivity h alpha R T b d) := by
  simp only [selectivity_eq_exp hp]
  fun_prop

/-- The limit at zero sensitivity gives equal per-site rates. -/
theorem selectivity_limit_zero {h : Halogen} (hp : 0 < h.prefactor) (R T b d : ℝ) :
    Tendsto (fun alpha => selectivity h alpha R T b d) (𝓝 0) (𝓝 1) := by
  simpa only [selectivity_eq_exp hp, zero_mul, zero_div, Real.exp_zero] using
    (continuous_selectivity hp R T b d).tendsto (0 : ℝ)

/-- The limit at unit sensitivity gives the full BDE discrimination. -/
theorem selectivity_limit_one {h : Halogen} (hp : 0 < h.prefactor) (R T b d : ℝ) :
    Tendsto (fun alpha => selectivity h alpha R T b d) (𝓝 1)
      (𝓝 (Real.exp ((d - b) / (R * T)))) := by
  simpa only [selectivity_eq_exp hp, one_mul] using
    (continuous_selectivity hp R T b d).tendsto (1 : ℝ)

/-- The favored-site enrichment is strictly between the two limiting factors. -/
theorem selectivity_bounds {h : Halogen} (hp : 0 < h.prefactor)
    {alpha R T b d : ℝ} (ha : 0 < alpha) (ha1 : alpha < 1)
    (hRT : 0 < R * T) (hbd : b < d) :
    1 < selectivity h alpha R T b d ∧
      selectivity h alpha R T b d < Real.exp ((d - b) / (R * T)) := by
  refine ⟨one_lt_selectivity hp ha hRT hbd, ?_⟩
  simpa only [selectivity_eq_exp hp, one_mul] using (selectivity_strictMono hp hRT hbd ha1)

private theorem compare_halogens {cl br : Halogen} (hc : 0 < cl.prefactor) (hb : 0 < br.prefactor)
    {aCl aBr R T b d : ℝ} (hab : aCl < aBr) (hRT : 0 < R * T) (hbd : b < d) :
    selectivity cl aCl R T b d < selectivity br aBr R T b d := by
  simpa only [selectivity_eq_exp hc, selectivity_eq_exp hb] using
    (selectivity_strictMono hc hRT hbd hab)

/-- Bromination discriminates more strongly than chlorination on all three pairs. -/
theorem bromination_more_selective {cl br : Halogen} (hc : 0 < cl.prefactor)
    (hb : 0 < br.prefactor) {aCl aBr R T p s t : ℝ} (hab : aCl < aBr)
    (hRT : 0 < R * T) (hts : t < s) (hsp : s < p) :
    selectivity cl aCl R T s p < selectivity br aBr R T s p ∧
    selectivity cl aCl R T t s < selectivity br aBr R T t s ∧
    selectivity cl aCl R T t p < selectivity br aBr R T t p :=
  ⟨compare_halogens hc hb hab hRT hsp, compare_halogens hc hb hab hRT hts,
   compare_halogens hc hb hab hRT (hts.trans hsp)⟩

end

end FormalChem.OrganicAndInorganic.RadicalHalogenationSelectivity
