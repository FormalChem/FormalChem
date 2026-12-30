module

public import Chemlib.Foundations.Premises
public import Chemlib.SurfaceAndCatalysis.IsothermInterface
public import Chemlib.SurfaceAndCatalysis.IsothermClass
public import Chemlib.SurfaceAndCatalysis.LangmuirIsotherm
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.NormNum.RealSqrt

/-!
# Dissociative Langmuir adsorption

For independent equivalent sites the forward and reverse rates for a diatomic molecule are
`ka * p * (1 - θ)^2` and `kd * θ^2`. On the physical interval their equality determines
the coverage uniquely. An event requiring `n` sites gives the same balance with exponent `n`.
The diatomic coverage is asymptotic to `√(K*p)` at low pressure (Sieverts' law).
Its apparent order is the logarithmic pressure derivative of equilibrium coverage.

Comparing against molecular Langmuir adsorption at equal activity `x = K*p`, dissociative coverage
exceeds molecular coverage for `0 < x < 1`, is smaller for `1 < x`, and agrees at `x = 0, 1`.
At `x = 1/4` the two coverages are `1/3` and `1/5`, respectively.

## Physical Scope
- Quantities use the units and types declared by this module.
- Positivity and regularity hypotheses mark its admissible regime.
- Equations follow the stated coordinates and constitutive conventions.
- Results cover the finite or asymptotic regime in their hypotheses.
- Behavior outside those hypotheses is not inferred by these results.
-/

@[expose] public section

namespace FormalChem.SurfaceAndCatalysis.DissociativeAdsorption

noncomputable section
open Filter Topology
open Chemlib.SurfaceAndCatalysis.LangmuirIsotherm (langmuirK)

/-- The molecular Langmuir response evaluated at the square root of the activity. -/
def coverage (K p : ℝ) : ℝ := Chemlib.SurfaceAndCatalysis.LangmuirIsotherm.coverage 1 (Real.sqrt
    (K * p))

/-- An adsorption event requiring a positive number of sites has activity exponent `1/n`. -/
def nSiteCoverage (n : ℕ) (K p : ℝ) : ℝ :=
  Chemlib.SurfaceAndCatalysis.LangmuirIsotherm.coverage 1 ((K * p) ^ (n : ℝ)⁻¹)

/-- Logarithmic pressure derivative of coverage, expressed as an elasticity. -/
def apparentOrder (K p : ℝ) : ℝ := p * deriv (coverage K) p / coverage K p

private theorem coverage_formula (K p : ℝ) :
    coverage K p = Real.sqrt (K * p) / (1 + Real.sqrt (K * p)) := by
  simp [coverage, Chemlib.SurfaceAndCatalysis.LangmuirIsotherm.coverage]

private theorem response_strictMono :
    StrictMonoOn (Chemlib.SurfaceAndCatalysis.LangmuirIsotherm.coverage 1) (Set.Ici 0) := by
  intro x (hx : 0 ≤ x) y (hy : 0 ≤ y) hxy
  simp only [Chemlib.SurfaceAndCatalysis.LangmuirIsotherm.coverage, one_mul]
  apply (div_lt_div_iff₀ (by positivity) (by positivity)).2
  linarith only [hxy]

private theorem molecular_response (K p : ℝ) :
    Chemlib.SurfaceAndCatalysis.LangmuirIsotherm.coverage 1 (K * p) =
      Chemlib.SurfaceAndCatalysis.LangmuirIsotherm.coverage K p := by
  simp [Chemlib.SurfaceAndCatalysis.LangmuirIsotherm.coverage]

/-- Taking the nonnegative root of the rate balance selects the physical equilibrium. -/
theorem nSite_balance_iff {n : ℕ} (hn : 0 < n) {ka kd p θ : ℝ}
    (hka : 0 ≤ ka) (hkd : 0 < kd) (hp : 0 ≤ p) (hθ : θ ∈ Set.Icc 0 1) :
    ka * p * (1 - θ) ^ n = kd * θ ^ n ↔ θ = nSiteCoverage n (langmuirK ka kd) p := by
  let x := langmuirK ka kd * p
  let r := x ^ (n : ℝ)⁻¹
  have hx : 0 ≤ x := mul_nonneg (div_nonneg hka hkd.le) hp
  have hr : 0 ≤ r := Real.rpow_nonneg hx _
  have hroot : r ^ n = x := Real.rpow_inv_natCast_pow hx hn.ne'
  have hscale : kd * x = ka * p := by
    dsimp [x, langmuirK]
    field_simp
  have hv : 0 ≤ 1 - θ := sub_nonneg.mpr hθ.2
  have hd : 1 + r ≠ 0 := by positivity
  change _ ↔ θ = Chemlib.SurfaceAndCatalysis.LangmuirIsotherm.coverage 1 r
  simp only [Chemlib.SurfaceAndCatalysis.LangmuirIsotherm.coverage, one_mul, eq_div_iff hd]
  rw [← hscale, mul_assoc, mul_right_inj' hkd.ne', ← hroot, ← mul_pow,
    pow_left_inj₀ (mul_nonneg hr hv) hθ.1 hn.ne']
  constructor <;> intro h <;> linarith only [h]

/-- The quadratic balance is equivalent to the square-root isotherm, including at zero pressure. -/
theorem diatomic_balance_iff {ka kd p θ : ℝ} (hka : 0 ≤ ka) (hkd : 0 < kd)
    (hp : 0 ≤ p) (hθ : θ ∈ Set.Icc 0 1) :
    ka * p * (1 - θ) ^ 2 = kd * θ ^ 2 ↔ θ = coverage (langmuirK ka kd) p := by
  simpa [coverage, nSiteCoverage, Real.sqrt_eq_rpow, one_div] using
    (nSite_balance_iff (n := 2) (by decide) hka hkd hp hθ)

/-- Coverage increases with activity. -/
theorem coverage_strictMonoOn {K : ℝ} (hK : 0 < K) :
    StrictMonoOn (coverage K) (Set.Ici 0) := by
  intro p (hp : 0 ≤ p) q _ hpq
  exact response_strictMono (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    (Real.sqrt_lt_sqrt (mul_nonneg hK.le hp) (mul_lt_mul_of_pos_left hpq hK))

private theorem sqrt_activity_zero (K : ℝ) :
    Tendsto (fun p : ℝ => Real.sqrt (K * p)) (𝓝[>] 0) (𝓝 0) := by
  have hc : Continuous (fun p : ℝ => Real.sqrt (K * p)) := by fun_prop
  simpa using hc.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (a := (0 : ℝ)) (s := Set.Ioi 0))

/-- Zero-activity limit of coverage. -/
theorem coverage_tendsto_zero (K : ℝ) : Tendsto (coverage K) (𝓝[>] 0) (𝓝 0) := by
  have h := sqrt_activity_zero K
  rw [show coverage K = _ from funext (coverage_formula K)]
  simpa [Pi.div_def] using h.div (tendsto_const_nhds.add h) (by norm_num : (1 : ℝ) + 0 ≠ 0)

/-- Saturation at high activity. -/
theorem coverage_tendsto_one {K : ℝ} (hK : 0 < K) : Tendsto (coverage K) atTop (𝓝 1) :=
  (Chemlib.SurfaceAndCatalysis.LangmuirIsotherm.coverage_tendsto_one (K := 1) one_pos).comp
    (Real.tendsto_sqrt_atTop.comp ((tendsto_const_mul_atTop_of_pos hK).2 tendsto_id))

/-- All multisite events with n > 1 exhibit the same crossover with the molecular isotherm. -/
theorem nSite_molecular_comparison {n : ℕ} (hn : 1 < n) (K p : ℝ) :
    (0 < K * p → K * p < 1 → Chemlib.SurfaceAndCatalysis.LangmuirIsotherm.coverage K p <
      nSiteCoverage n K p) ∧
    (1 < K * p → nSiteCoverage n K p < Chemlib.SurfaceAndCatalysis.LangmuirIsotherm.coverage K p) ∧
    (K * p = 0 ∨ K * p = 1 → nSiteCoverage n K p =
      Chemlib.SurfaceAndCatalysis.LangmuirIsotherm.coverage K p) := by
  have hn' : (1 : ℝ) < n := by exact_mod_cast hn
  have he : (n : ℝ)⁻¹ < 1 := inv_lt_one_iff₀.mpr (Or.inr hn')
  rw [← molecular_response K p]
  unfold nSiteCoverage
  refine ⟨fun hx hlt => response_strictMono hx.le (Real.rpow_nonneg hx.le _)
    (Real.self_lt_rpow_of_lt_one hx hlt he), fun hx => ?_, ?_⟩
  · have hpos : 0 ≤ K * p := by linarith
    exact response_strictMono (Real.rpow_nonneg hpos _) hpos (Real.rpow_lt_self_of_one_lt hx he)
  · rintro (hx | hx) <;> simp [hx, Real.zero_rpow (by positivity : (n : ℝ)⁻¹ ≠ 0)]

private theorem twoSite_eq (K p : ℝ) : nSiteCoverage 2 K p = coverage K p := by
  simp [nSiteCoverage, coverage, Real.sqrt_eq_rpow, one_div]

/-- Dissociative coverage is larger for activities strictly between zero and one. -/
theorem molecular_lt_coverage {K p : ℝ} (hx : 0 < K * p) (hlt : K * p < 1) :
    Chemlib.SurfaceAndCatalysis.LangmuirIsotherm.coverage K p < coverage K p := by
  rw [← twoSite_eq]
  exact (nSite_molecular_comparison (n := 2) (by decide) K p).1 hx hlt

/-- Molecular coverage is larger above unit activity. -/
theorem coverage_lt_molecular {K p : ℝ} (hx : 1 < K * p) :
    coverage K p < Chemlib.SurfaceAndCatalysis.LangmuirIsotherm.coverage K p := by
  rw [← twoSite_eq]
  exact (nSite_molecular_comparison (n := 2) (by decide) K p).2.1 hx

/-- The two isotherms coincide only at zero and unit activity. -/
theorem coverage_eq_molecular_iff {K p : ℝ} (hx : 0 ≤ K * p) :
    coverage K p = Chemlib.SurfaceAndCatalysis.LangmuirIsotherm.coverage K p ↔
      K * p = 0 ∨ K * p = 1 := by
  constructor
  · intro h
    rcases eq_or_lt_of_le hx with h0 | hpos
    · exact Or.inl h0.symm
    rcases lt_trichotomy (K * p) 1 with hlt | heq | hgt
    · exact False.elim ((molecular_lt_coverage hpos hlt).ne h.symm)
    · exact Or.inr heq
    · exact False.elim ((coverage_lt_molecular hgt).ne h)
  · rw [← twoSite_eq]
    exact (nSite_molecular_comparison (n := 2) (by decide) K p).2.2

/-- Comparison at one quarter of unit activity. -/
theorem quarter_activity_counterexample :
    coverage 1 (1 / 4) = 1 / 3 ∧ Chemlib.SurfaceAndCatalysis.LangmuirIsotherm.coverage 1 (1 / 4) =
      1 / 5 ∧
    Chemlib.SurfaceAndCatalysis.LangmuirIsotherm.coverage 1 (1 / 4) < coverage 1 (1 / 4) := by
  norm_num [coverage_formula, Chemlib.SurfaceAndCatalysis.LangmuirIsotherm.coverage, Real.sqrt_div]

/-- Sieverts' law as a ratio limit with leading coefficient one in activity units. -/
theorem sieverts_low_pressure {K : ℝ} (hK : 0 < K) :
    Tendsto (fun p => coverage K p / Real.sqrt (K * p)) (𝓝[>] 0) (𝓝 1) := by
  have h := sqrt_activity_zero K
  have hi := (tendsto_const_nhds.add h).inv₀ (by norm_num : (1 : ℝ) + 0 ≠ 0)
  apply (show Tendsto (fun p : ℝ => (1 + Real.sqrt (K * p))⁻¹) (𝓝[>] 0) (𝓝 1) by
    simpa using hi).congr'
  filter_upwards [self_mem_nhdsWithin] with p (hp : 0 < p)
  rw [coverage_formula]
  field_simp [(Real.sqrt_pos.2 (mul_pos hK hp)).ne']

/-- The elasticity equals half of the vacant-site fraction at each positive pressure. -/
theorem apparentOrder_eq {K p : ℝ} (hK : 0 < K) (hp : 0 < p) :
    apparentOrder K p = (1 - coverage K p) / 2 := by
  have hx := mul_pos hK hp
  have hr := Real.sqrt_pos.2 hx
  have hd : 1 + Real.sqrt (K * p) ≠ 0 := by positivity
  have hs := ((hasDerivAt_id p).const_mul K).sqrt hx.ne'
  have h := hs.div (hs.const_add 1) hd
  simp only [Pi.div_def, id_eq, mul_one] at h
  unfold apparentOrder
  rw [show coverage K = fun q => Real.sqrt (K * q) / (1 + Real.sqrt (K * q)) from
    funext (coverage_formula K), h.deriv]
  field_simp [hr.ne', hd]
  simp [Real.sq_sqrt, mul_nonneg hp.le hK.le]

/-- The apparent order tends to one half at low activity. -/
theorem apparentOrder_tendsto_half {K : ℝ} (hK : 0 < K) :
    Tendsto (apparentOrder K) (𝓝[>] 0) (𝓝 (1 / 2)) := by
  have h := ((coverage_tendsto_zero K).const_sub 1).div_const 2
  apply (show Tendsto (fun p => (1 - coverage K p) / 2) (𝓝[>] 0) (𝓝 (1 / 2)) by
    simpa using h).congr'
  filter_upwards [self_mem_nhdsWithin] with p hp using (apparentOrder_eq hK hp).symm

/-- The apparent order tends to zero at saturation. -/
theorem apparentOrder_tendsto_zero {K : ℝ} (hK : 0 < K) :
    Tendsto (apparentOrder K) atTop (𝓝 0) := by
  have h := ((coverage_tendsto_one hK).const_sub 1).div_const 2
  apply (show Tendsto (fun p => (1 - coverage K p) / 2) atTop (𝓝 0) by
    simpa using h).congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with p hp using (apparentOrder_eq hK hp).symm

open Chemlib.Foundations.Premises Chemlib.Foundations.Units
open Chemlib.SurfaceAndCatalysis.IsothermClass

/-- The two-site apparent order measures half the fraction of vacant sites. -/
@[chemlib_simp] theorem apparentOrder_vacancy (site : DissociativeLangmuir)
    (p : PositivePressure) : apparentOrder site.K p.P = vacancy site p.P / 2 :=
  apparentOrder_eq site.K_pos p.P_pos

/-- At positive pressure the squared occupancy odds recover the molecular loading. -/
theorem loading_eq_odds_sq (site : DissociativeLangmuir) (p : Quantity Pressure)
    (hp : 0 < p.value) :
    (Quantity.cast (by dim_eq) ((⟨site.K⟩ : Quantity InversePressure) * p) :
      Quantity Dimensionless).value =
      (AdsorptionIsotherm.coverage site p.value / vacancy site p.value) ^ 2 :=
  (site.equilibrium hp).symm

end
end FormalChem.SurfaceAndCatalysis.DissociativeAdsorption
