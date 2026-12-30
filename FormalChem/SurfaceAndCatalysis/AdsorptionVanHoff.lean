module

public import Chemlib.Foundations.Premises
public import Chemlib.SurfaceAndCatalysis.IsothermInterface
public import Chemlib.SurfaceAndCatalysis.IsothermClass
public import FormalChem.SurfaceAndCatalysis.DissociativeAdsorption
public import Chemlib.Thermodynamics.LegendreStability
public import Chemlib.SurfaceAndCatalysis.LangmuirIsotherm
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Temperature dependence of molecular adsorption

The standard enthalpy and entropy changes are constant over the temperature range
considered. Pressure is relative to its standard value. The Langmuir site balance
describes molecular adsorption on equivalent sites, without phase transitions.

Reference: I. Chorkendorff and J. W. Niemantsverdriet, Concepts of Modern Catalysis
and Kinetics (2003), chapter 2.

## Physical scope

- **Parameters**: The gas constant `R` (J·mol⁻¹·K⁻¹) and relative gas pressure `p` (dimensionless,
  referenced to `p°`) are positive. Standard molar adsorption enthalpy `H` (J·mol⁻¹) is negative
  for exothermic adsorption. Standard molar adsorption entropy `S` has units J·mol⁻¹·K⁻¹.
- **Physical idealizations**: Models non-dissociative molecular adsorption on equivalent,
  non-interacting Langmuir surface sites (`isobarCoverage`,
  `coverage_eq_iff_pressure_eq_isostere`) in equilibrium with an ideal gas
  (`equilibriumConstant_of_freeEnergy_balance`), assuming temperature-independent standard
  adsorption enthalpy `H` and entropy `S` (`ΔCp = 0` in `standardFreeEnergy`,
  `equilibriumConstant`) and excluding lateral interactions, surface heterogeneity, multilayer
  uptake, and surface phase transitions.
- **Validity regime**: Applies on positive temperatures `T > 0` (`K`) and interior coverages
  `theta ∈ (0, 1)` (dimensionless) over a temperature range where constant `H` and `S` hold;
  adsorption strength is governed by the dimensionless ratio `-standardFreeEnergy H S T / (R * T)
  = -H / (R * T) + S / R` and dimensionless loading `equilibriumConstant H S R T * p`, with `H <
  0` guaranteeing strictly decreasing `equilibriumConstant` and `isobarCoverage` in `T`
  (`equilibriumConstant_strictAntiOn`, `isobarCoverage_strictAntiOn`).
- **Failure modes**: Taking `H ≥ 0` makes `equilibriumConstant` and `isobarCoverage` constant (`H
  = 0`) or strictly increasing (`H > 0`) in `T`, breaking `equilibriumConstant_strictAntiOn` and
  `isobarCoverage_strictAntiOn`; dropping `R > 0` or `T > 0` removes the hypotheses of
  `equilibriumConstant_eq_exp`, `logEquilibriumConstant_hasDerivAt`, `vanTHoff_intervalIntegral`,
  `vanTHoff_log_ratio`, `logIsosterePressure_hasDerivAt`, and `isostericHeat_eq_neg_enthalpy` (at
  `R = 0` or `T = 0`, totalized division yields `isostericHeat = 0 ≠ -H` whenever `H ≠ 0`);
  dropping `p > 0` (`p ≤ 0`) breaks `isobarCoverage_strictAntiOn` and falls outside the `0 < p`
  hypothesis of `coverage_eq_iff_pressure_eq_isostere` (for `0 < theta < 1`, at `p = 0` both sides
  of the equivalence are false, so the equivalence itself holds vacuously); and taking `theta ∉
  Set.Ioo 0 1` lies outside the physical coverage interval and the hypotheses of
  `isosterePressure_pos`, `coverage_eq_iff_pressure_eq_isostere`, `isostericHeat_eq_neg_enthalpy`,
  and `isostericHeat_independent_of_coverage` (the theorems make no assertion outside the physical
  interval, although Lean's totalized `Real.log (-x) = Real.log x` allows some algebraic
  identities to persist formally for negative odds).
- **Regime-independent results**: `fixedState_gibbs_difference` holds unconditionally for all real
  `Ha`, `Hb`, `Sa`, `Sb`, and `T`; `equilibriumConstant_of_freeEnergy_balance`,
  `equilibriumConstant_eq_exp`, `logEquilibriumConstant_hasDerivAt`, `vanTHoff_intervalIntegral`,
  `vanTHoff_log_ratio`, `equilibriumConstant_hasDerivAt`, `isobarCoverage_hasDerivAt` (with `0 <
  p`), `logIsosterePressure_hasDerivAt`, `isostericHeat_eq_neg_enthalpy`, and
  `isostericHeat_independent_of_coverage` all hold for arbitrary real `H` and `S` (including
  endothermic `H ≥ 0`) under their positivity and interior-coverage hypotheses; and
  `isosterePressure_pos` and `coverage_eq_iff_pressure_eq_isostere` hold for all real `H`, `S`,
  `R`, `T` whenever `0 < theta < 1` (and `0 < p`).

## Physical Scope
- Quantities use the units and types declared by this module.
- Positivity and regularity hypotheses mark its admissible regime.
- Equations follow the stated coordinates and constitutive conventions.
- Results cover the finite or asymptotic regime in their hypotheses.
- Behavior outside those hypotheses is not inferred by these results.
-/

@[expose] public section

namespace FormalChem.SurfaceAndCatalysis.AdsorptionVanHoff

noncomputable section

open Chemlib.SurfaceAndCatalysis.LangmuirIsotherm
open Chemlib.Thermodynamics.LegendreStability (legendreStar)

/-- Standard free energy of adsorption. -/
def standardFreeEnergy (H S T : ℝ) : ℝ := H - T * S

/-- Equilibrium constant from the adsorption free energy. -/
def equilibriumConstant (H S R T : ℝ) : ℝ :=
  Real.exp (-standardFreeEnergy H S T / (R * T))

/-- Site coverage at fixed pressure. -/
def isobarCoverage (H S R p T : ℝ) : ℝ := coverage (equilibriumConstant H S R T) p

/-- The pressure obtained by dividing the occupied-to-vacant site ratio by K. -/
def isosterePressure (H S R theta T : ℝ) : ℝ :=
  (theta / (1 - theta)) / equilibriumConstant H S R T

/-- Heat inferred from the temperature dependence of an isostere. -/
def isostericHeat (H S R theta T : ℝ) : ℝ :=
  R * T ^ 2 * deriv (fun t => Real.log (isosterePressure H S R theta t)) T

/-- At fixed pressure, conjugating each fixed-entropy enthalpy state gives its
Gibbs potential. Their difference is the standard adsorption free energy. -/
theorem fixedState_gibbs_difference (Ha Hb Sa Sb T : ℝ) :
    -legendreStar (fun _ => Hb) {Sb} T - (-legendreStar (fun _ => Ha) {Sa} T) =
      standardFreeEnergy (Hb - Ha) (Sb - Sa) T := by
  simp [legendreStar, standardFreeEnergy]
  ring

/-- The zero reaction free energy determines the positive equilibrium constant. -/
theorem equilibriumConstant_of_freeEnergy_balance {H S R T K : ℝ}
    (hR : 0 < R) (hT : 0 < T) (hK : 0 < K)
    (hbal : standardFreeEnergy H S T + R * T * Real.log K = 0) :
    K = equilibriumConstant H S R T := by
  have hlog : Real.log K = -standardFreeEnergy H S T / (R * T) := by
    apply (eq_div_iff (mul_pos hR hT).ne').2
    linarith only [hbal, mul_comm (R * T) (Real.log K)]
  rw [← Real.exp_log hK, hlog]
  rfl

/-- Exponential form separating enthalpy and entropy. -/
theorem equilibriumConstant_eq_exp {H S R T : ℝ} (hR : 0 < R) (hT : 0 < T) :
    equilibriumConstant H S R T = Real.exp (-H / (R * T) + S / R) := by
  unfold equilibriumConstant standardFreeEnergy
  congr 1
  field_simp
  ring

private theorem equilibriumConstant_pos (H S R T : ℝ) : 0 < equilibriumConstant H S R T :=
  Real.exp_pos _

/-- Temperature derivative of the log equilibrium constant. -/
theorem logEquilibriumConstant_hasDerivAt {H S R T : ℝ} (hR : 0 < R) (hT : 0 < T) :
    HasDerivAt (fun t => Real.log (equilibriumConstant H S R t)) (H / (R * T ^ 2)) T := by
  have hG := (hasDerivAt_const T H).sub ((hasDerivAt_id T).mul_const S)
  have h := hG.neg.div ((hasDerivAt_id T).const_mul R) (mul_pos hR hT).ne'
  simp only [equilibriumConstant, Real.log_exp, standardFreeEnergy]
  convert h using 1
  · rfl
  · simp [id_eq]
    field_simp
    ring

/-- The oriented integral applies to heating and cooling between positive temperatures. -/
theorem vanTHoff_intervalIntegral {H S R a b : ℝ} (hR : 0 < R) (ha : 0 < a) (hb : 0 < b) :
    (∫ t in a..b, H / (R * t ^ 2)) =
      Real.log (equilibriumConstant H S R b) - Real.log (equilibriumConstant H S R a) := by
  have pos (t : ℝ) (ht : t ∈ Set.uIcc a b) : 0 < t := (lt_min ha hb).trans_le ht.1
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => logEquilibriumConstant_hasDerivAt hR (pos t ht))
  apply ContinuousOn.intervalIntegrable
  exact continuousOn_const.div (continuousOn_const.mul (continuousOn_id.pow 2))
    (fun t ht => (mul_pos hR (sq_pos_of_pos (pos t ht))).ne')

/-- Integrated van ’t Hoff relation for two temperatures. -/
theorem vanTHoff_log_ratio {H S R a b : ℝ} (hR : 0 < R) (ha : 0 < a) (hb : 0 < b) :
    Real.log (equilibriumConstant H S R b / equilibriumConstant H S R a) =
      (H / R) * (1 / a - 1 / b) := by
  rw [Real.log_div (equilibriumConstant_pos ..).ne' (equilibriumConstant_pos ..).ne',
    equilibriumConstant_eq_exp hR hb, equilibriumConstant_eq_exp hR ha]
  simp only [Real.log_exp]
  ring

/-- Temperature derivative of the adsorption constant. -/
theorem equilibriumConstant_hasDerivAt {H S R T : ℝ} (hR : 0 < R) (hT : 0 < T) :
    HasDerivAt (equilibriumConstant H S R)
      (equilibriumConstant H S R T * (H / (R * T ^ 2))) T := by
  simpa only [Real.exp_log (equilibriumConstant_pos ..)] using
    (logEquilibriumConstant_hasDerivAt (H := H) (S := S) hR hT).exp

/-- Exothermic adsorption weakens with increasing temperature. -/
theorem equilibriumConstant_strictAntiOn {H S R : ℝ} (hR : 0 < R) (hH : H < 0) :
    StrictAntiOn (equilibriumConstant H S R) (Set.Ioi 0) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioi 0)
    (fun _ ht => (equilibriumConstant_hasDerivAt hR ht).continuousAt.continuousWithinAt)
  intro t ht
  have hT : 0 < t := interior_subset ht
  rw [(equilibriumConstant_hasDerivAt hR hT).deriv]
  exact mul_neg_of_pos_of_neg (equilibriumConstant_pos ..)
    (div_neg_of_neg_of_pos hH (mul_pos hR (sq_pos_of_pos hT)))

/-- Temperature derivative of coverage at fixed pressure. -/
theorem isobarCoverage_hasDerivAt {H S R p T : ℝ} (hR : 0 < R) (hp : 0 < p) (hT : 0 < T) :
    HasDerivAt (isobarCoverage H S R p)
      (p * equilibriumConstant H S R T * (H / (R * T ^ 2)) /
        (1 + equilibriumConstant H S R T * p) ^ 2) T := by
  have h := (equilibriumConstant_hasDerivAt (H := H) (S := S) hR hT).mul_const p
  have hd : 0 < 1 + equilibriumConstant H S R T * p :=
    by have := equilibriumConstant_pos H S R T; positivity
  convert h.div (h.const_add 1) hd.ne' using 1
  · rfl
  · ring

/-- Exothermic isobar coverage decreases with temperature. -/
theorem isobarCoverage_strictAntiOn {H S R p : ℝ} (hR : 0 < R) (hH : H < 0) (hp : 0 < p) :
    StrictAntiOn (isobarCoverage H S R p) (Set.Ioi 0) := by
  intro a ha b hb hab
  have h := coverage_strictMonoOn hp (equilibriumConstant_pos H S R b)
    (equilibriumConstant_pos H S R a) (equilibriumConstant_strictAntiOn hR hH ha hb hab)
  change coverage p (equilibriumConstant H S R b) < coverage p (equilibriumConstant H S R a) at h
  simpa only [isobarCoverage, coverage, mul_comm p] using h

/-- The isostere pressure is positive. -/
theorem isosterePressure_pos {H S R theta T : ℝ} (h0 : 0 < theta) (h1 : theta < 1) :
    0 < isosterePressure H S R theta T :=
  div_pos (div_pos h0 (sub_pos.mpr h1)) (equilibriumConstant_pos ..)

/-- Inverting the Langmuir site balance characterizes the whole constant-coverage curve. -/
theorem coverage_eq_iff_pressure_eq_isostere {H S R p theta T : ℝ}
    (hp : 0 < p) (h0 : 0 < theta) (h1 : theta < 1) :
    isobarCoverage H S R p T = theta ↔ p = isosterePressure H S R theta T := by
  have hK := equilibriumConstant_pos H S R T
  constructor
  · intro heq
    change coverage _ _ = theta at heq
    have h := coverage_over_vacancy hK hp
    rw [heq] at h
    exact (eq_div_iff hK.ne').2 (by rw [h, mul_comm])
  · rintro rfl
    unfold isobarCoverage coverage isosterePressure
    have hk : equilibriumConstant H S R T * ((theta / (1 - theta)) /
        equilibriumConstant H S R T) = theta / (1 - theta) := by field_simp
    rw [hk]
    apply (div_eq_iff (by positivity : 1 + theta / (1 - theta) ≠ 0)).2
    field_simp [ne_of_gt (sub_pos.mpr h1)]
    ring

/-- Temperature derivative of the log isostere pressure. -/
theorem logIsosterePressure_hasDerivAt {H S R theta T : ℝ}
    (hR : 0 < R) (h0 : 0 < theta) (h1 : theta < 1) (hT : 0 < T) :
    HasDerivAt (fun t => Real.log (isosterePressure H S R theta t)) (-H / (R * T ^ 2)) T := by
  have hodds := (div_pos h0 (sub_pos.mpr h1)).ne'
  simpa only [isosterePressure, Real.log_div hodds (equilibriumConstant_pos ..).ne', neg_div]
    using (logEquilibriumConstant_hasDerivAt (H := H) (S := S) hR hT).const_sub
      (Real.log (theta / (1 - theta)))

/-- Isosteric heat equals minus the adsorption enthalpy. -/
theorem isostericHeat_eq_neg_enthalpy {H S R theta T : ℝ}
    (hR : 0 < R) (h0 : 0 < theta) (h1 : theta < 1) (hT : 0 < T) :
    isostericHeat H S R theta T = -H := by
  unfold isostericHeat
  rw [(logIsosterePressure_hasDerivAt hR h0 h1 hT).deriv]
  field_simp

/-- Isosteric heat is independent of coverage in this model. -/
theorem isostericHeat_independent_of_coverage {H S R theta phi T : ℝ}
    (hR : 0 < R) (htheta : theta ∈ Set.Ioo 0 1) (hphi : phi ∈ Set.Ioo 0 1) (hT : 0 < T) :
    isostericHeat H S R theta T = isostericHeat H S R phi T := by
  rw [isostericHeat_eq_neg_enthalpy hR htheta.1 htheta.2 hT,
    isostericHeat_eq_neg_enthalpy hR hphi.1 hphi.2 hT]

open Chemlib.Foundations.Premises Chemlib.Foundations.Units
open Chemlib.SurfaceAndCatalysis.IsothermClass

/-- Convert the standard-state equilibrium constant to inverse pressure. -/
def dissociativeSite (H : Quantity MolarEnergy) (S : Quantity MolarEntropy)
    (state : ThermalState) (ref : PositivePressure) : DissociativeLangmuir :=
  ⟨equilibriumConstant H.value S.value state.R state.T / ref.P,
    div_pos (Real.exp_pos _) ref.P_pos⟩

/-- The van 't Hoff factor times relative pressure is the squared occupancy odds. -/
theorem dissociative_odds (H : Quantity MolarEnergy) (S : Quantity MolarEntropy)
    (state : ThermalState) (ref p : PositivePressure) :
    let site := dissociativeSite H S state ref
    let ratio : Quantity Dimensionless :=
      Quantity.cast (by dim_eq) ((⟨p.P⟩ : Quantity Pressure) / (⟨ref.P⟩ : Quantity Pressure))
    (AdsorptionIsotherm.coverage site p.P / vacancy site p.P) ^ 2 =
      Real.exp (-H.value / (state.R * state.T) + S.value / state.R) * ratio.value := by
  dsimp only
  rw [← DissociativeAdsorption.loading_eq_odds_sq _ ⟨p.P⟩ p.P_pos]
  change equilibriumConstant H.value S.value state.R state.T / ref.P * p.P =
    _ * (p.P / ref.P)
  rw [equilibriumConstant_eq_exp state.R_pos state.T_pos]
  ring

end
end FormalChem.SurfaceAndCatalysis.AdsorptionVanHoff
