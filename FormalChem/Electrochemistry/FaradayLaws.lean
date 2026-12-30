module

public import Chemlib.Foundations.Stoichiometry
public import Chemlib.Foundations.Units
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Chemlib.Meta.Attributes
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Faraday's laws of electrolysis

Normalize the electrode reaction to one mole of deposit. Its stoichiometric
column records product formation and electron depletion. The current, positive
in the deposition direction, counts these electrons at their elementary charge.
Integrated rates and masses are signed net changes. The single-pathway model
neglects side reactions and capacitive charging and uses the total cell current.
Faradaic efficiency is the ratio of reaction charge to positive total charge.

Reference: M. Faraday, Experimental Researches in Electricity, Seventh Series
(1834), Taylor, London.

## FaradayLawsModel

- **Dimensions and positivity**: `FaradayLawsModel z M I a b` is indexed by stoichiometric
  electron number `z : ℕ` (dimensionless, `electronNumber_pos : 0 < z`), molar mass `M`
  (`kg·mol⁻¹` or `g·mol⁻¹`, `molarMass_pos : 0 < M`), measured current `I : ℝ → ℝ` (`A`), and
  time endpoints `a b : ℝ` (`s`), with local fields for molar product and electron rates
  `productRate electronRate : ℝ → ℝ` (`mol·s⁻¹`), integrability `rate_integrable :
  IntervalIntegrable productRate volume a b`, stoichiometry membership `stoich_balance` in
  `stoichSubspace (castReal (electrodeColumn z))`, and microscopic charge balance
  `current_balance` linking `I t` to `elementaryCharge.value * (avogadroConstant.value *
  electronRate t)` (`C·s⁻¹ = A`, using exact 2019 SI values from `Foundations.Units`).
- **Model choices**: Single-pathway Faradaic electrolysis normalized to 1 mol of deposit per `z`
  mol of electrons (`electrodeColumn z`), where the entire measured cell current drives that sole
  reaction on `uIcc a b` (`current_eq_faraday_mul_rate`, `efficiency_singlePathway`). Parallel
  side reactions, double-layer capacitive charging, chemical corrosion/dissolution, and
  non-stoichiometric deposits are excluded within each run.
  In the parallel model each run describes its own branch. The measured total current is the sum
  of all branch currents and a separate capacitive current.
- **Validity window**: Exact on any oriented time interval `a..b` with integrable `productRate`
  at 100% Faradaic efficiency (`faradaicEfficiency = 1` when `0 < passedCharge I a b`). Signed
  net charge and deposited mass are permitted in `faradayFirstLaw`,
  `depositedMass_scales_with_charge`, `depositedMass_lt_of_charge_lt`,
  `equalCharge_mass_cross_mul`, `series_electron_amount_eq`, and `FaradayLawsModel_bridge`,
  whereas `faradaySecondLaw` and `efficiency_singlePathway` require strictly positive
  `passedCharge`.
  The derivative laws use continuous current or continuous product rate. Integrated charge
  conservation requires integrable capacitive current. With positive total charge, the sum of
  branch efficiencies is at most one for nonnegative net capacitive charge and equals one
  exactly when that charge vanishes.
- **Failure modes**: Violating `electronNumber_pos` (`z = 0`) breaks `faradayFirstLaw`,
  `faradaySecondLaw`, `depositedMass_lt_of_charge_lt`, and `FaradayLawsModel_bridge` (forcing `I
  = 0` on `uIcc a b` while Lean's `x / 0 = 0` collapses `M * Q / (0 * F)` to `0`); violating
  `molarMass_pos` (`M ≤ 0`) breaks strict monotonicity in `depositedMass_lt_of_charge_lt` and `0
  < M / (z * faradayConstant.value)` in `FaradayLawsModel_bridge`; non-integrable `productRate`
  breaks `charge_eq_faraday_mul_extent` and `faradayFirstLaw`; parallel side or capacitive
  currents violate `current_balance` for the sole reaction if included in its measured current;
  and zero net charge removes `hpos` from `faradaySecondLaw` (where `equalCharge_mass_cross_mul`
  still applies). Outside `FaradayLawsModel`, `electronRate_eq_stoich` holds for any `z : ℕ`
  purely from stoichiometric conservation, `passedCharge_constant` holds unconditionally,
  `series_charge_eq` requires equal currents on the integration interval (`EqOn I J (uIcc a b)`),
  `passedCharge_add_adjacent` requires only `IntervalIntegrable`, `efficiency_eq_one_iff` holds
  for any real `reaction` and `0 < total`, and `efficiency_mem_unitInterval` holds for `0 <
  total` and `0 ≤ reaction ≤ total` (including multi-pathway cells with `faradaicEfficiency <
  1`).
- **Prerequisite structure**: `FaradayLawsModel` (7 local fields, indexed by `z : ℕ`, `M : ℝ`, `I
  : ℝ → ℝ`, `a b : ℝ`; no parent).
  Membership in `stoichSubspace` fixes electron consumption. The microscopic factor e · N_A
  in `current_balance` converts it to current. Integrating the current sum gives conservation
  across a finite family of such runs.

## Physical Scope
- Quantities use the units and types declared by this module.
- Positivity and regularity hypotheses mark its admissible regime.
- Equations follow the stated coordinates and constitutive conventions.
- Results cover the finite or asymptotic regime in their hypotheses.
- Behavior outside those hypotheses is not inferred by these results.
-/

@[expose] public section

namespace FormalChem.Electrochemistry.FaradayLaws

open Chemlib.Foundations.Stoichiometry Chemlib.Foundations.Units
open MeasureTheory Set Matrix

noncomputable section

/-- Rows represent deposit and electrons, in that order. -/
def electrodeColumn (z : ℕ) : StoichMatrix (Fin 2) (Fin 1) := !![1; -(z : ℤ)]

/-- Charge recorded by integrating the current over an oriented time interval. -/
def passedCharge (I : ℝ → ℝ) (a b : ℝ) : ℝ := ∫ t in a..b, I t

/-- The normalized reaction extent is the time integral of the molar product rate. -/
def extent (rate : ℝ → ℝ) (a b : ℝ) : ℝ := ∫ t in a..b, rate t

/-- Molar mass converts the net amount of product to deposited mass. -/
def depositedMass (M : ℝ) (rate : ℝ → ℝ) (a b : ℝ) : ℝ := M * extent rate a b

/-- Both charges use the deposition sign convention. -/
def faradaicEfficiency (reaction total : ℝ) (_ : 0 < total) : ℝ := reaction / total

/-- The measured current counts the electrons consumed by the sole reaction. -/
structure FaradayLawsModel (z : ℕ) (M : ℝ) (I : ℝ → ℝ) (a b : ℝ) where
  electronNumber_pos : 0 < z
  molarMass_pos : 0 < M
  /-- Signed molar deposition rate. -/
  productRate : ℝ → ℝ
  /-- Signed electron production rate. -/
  electronRate : ℝ → ℝ
  rate_integrable : IntervalIntegrable productRate volume a b
  stoich_balance : ∀ t ∈ uIcc a b, ![productRate t, -electronRate t] ∈
    stoichSubspace (castReal (electrodeColumn z))
  current_balance : ∀ t ∈ uIcc a b, I t =
    elementaryCharge.value * (avogadroConstant.value * electronRate t)

variable {z w : ℕ} {M N a b c d : ℝ} {I J : ℝ → ℝ}

/-- The conserved row (z, 1) annihilates the single reaction column. -/
theorem electronRate_eq_stoich {product electrons : ℝ}
    (h : ![product, -electrons] ∈ stoichSubspace (castReal (electrodeColumn z))) :
    electrons = z * product := by
  have hrow : ![(z : ℝ), 1] ∈ conservationSubspace (castReal (electrodeColumn z)) := by
    apply mem_conservationSubspace_iff.mpr
    intro j
    fin_cases j
    simp [dotProduct, Fin.sum_univ_two, Matrix.col, castReal, electrodeColumn]
  have heq := dotProduct_eq_zero_of_mem_conservationSubspace hrow h
  simp [dotProduct, Fin.sum_univ_two] at heq
  linarith

/-- Charge is additive over adjacent intervals. -/
theorem passedCharge_add_adjacent (hab : IntervalIntegrable I volume a b)
    (hbc : IntervalIntegrable I volume b c) :
    passedCharge I a b + passedCharge I b c = passedCharge I a c :=
  intervalIntegral.integral_add_adjacent_intervals hab hbc

/-- Constant current gives charge proportional to elapsed time. -/
theorem passedCharge_constant (current a b : ℝ) :
    passedCharge (fun _ => current) a b = (b - a) * current := by
  simp [passedCharge, intervalIntegral.integral_const, smul_eq_mul]

/-- The deposition rate determines the Faradaic current. -/
theorem current_eq_faraday_mul_rate (run : FaradayLawsModel z M I a b) :
    EqOn I (fun t => (z * faradayConstant.value) * run.productRate t) (uIcc a b) := by
  intro t ht
  rw [run.current_balance t ht, electronRate_eq_stoich (run.stoich_balance t ht)]
  change _ = (z * faradayConstant.value) * run.productRate t
  rw [faradayConstant_value_eq]
  ring

/-- Integrated charge equals the reaction extent times charge per mole. -/
theorem charge_eq_faraday_mul_extent (run : FaradayLawsModel z M I a b) :
    passedCharge I a b = (z * faradayConstant.value) * extent run.productRate a b := by
  unfold passedCharge extent
  rw [intervalIntegral.integral_congr (current_eq_faraday_mul_rate run),
    intervalIntegral.integral_const_mul]

private theorem chargePerMole_pos (run : FaradayLawsModel z M I a b) :
    0 < (z : ℝ) * faradayConstant.value :=
  mul_pos (by exact_mod_cast run.electronNumber_pos) faradayConstant_pos

/-- Faraday's first law, with mass and charge obtained from independent observations
of product formation and current. -/
theorem faradayFirstLaw (run : FaradayLawsModel z M I a b) :
    depositedMass M run.productRate a b =
      M * passedCharge I a b / (z * faradayConstant.value) := by
  rw [charge_eq_faraday_mul_extent run]
  exact (eq_div_iff (chargePerMole_pos run).ne').mpr (by unfold depositedMass; ring)

private theorem mass_eq_slope_mul (run : FaradayLawsModel z M I a b) :
    depositedMass M run.productRate a b =
      (M / (z * faradayConstant.value)) * passedCharge I a b := by
  rw [faradayFirstLaw run]
  ring

/-- Deposited mass scales linearly with transferred charge. -/
theorem depositedMass_scales_with_charge (first : FaradayLawsModel z M I a b)
    (second : FaradayLawsModel z M J c d) {k : ℝ}
    (h : passedCharge J c d = k * passedCharge I a b) :
    depositedMass M second.productRate c d = k * depositedMass M first.productRate a b := by
  rw [mass_eq_slope_mul first, mass_eq_slope_mul second, h, mul_left_comm]

/-- Greater charge gives greater deposited mass. -/
theorem depositedMass_lt_of_charge_lt (first : FaradayLawsModel z M I a b)
    (second : FaradayLawsModel z M J c d) (h : passedCharge I a b < passedCharge J c d) :
    depositedMass M first.productRate a b < depositedMass M second.productRate c d := by
  rw [mass_eq_slope_mul first, mass_eq_slope_mul second]
  exact mul_lt_mul_of_pos_left h (div_pos first.molarMass_pos (chargePerMole_pos first))

private theorem mass_eq_equivalent_mul (run : FaradayLawsModel z M I a b) :
    depositedMass M run.productRate a b =
      (M / z) * (passedCharge I a b / faradayConstant.value) := by
  rw [faradayFirstLaw run]
  ring

/-- Cross multiplication also covers a pair of runs with zero net charge. -/
theorem equalCharge_mass_cross_mul (first : FaradayLawsModel z M I a b)
    (second : FaradayLawsModel w N J c d) (h : passedCharge I a b = passedCharge J c d) :
    depositedMass M first.productRate a b * (N / w) =
      depositedMass N second.productRate c d * (M / z) := by
  rw [mass_eq_equivalent_mul first, mass_eq_equivalent_mul second, h]
  ring

/-- Faraday's second law: equal positive charges give the ratio of equivalent masses. -/
theorem faradaySecondLaw (first : FaradayLawsModel z M I a b)
    (second : FaradayLawsModel w N J c d) (h : passedCharge I a b = passedCharge J c d)
    (hpos : 0 < passedCharge J c d) :
    depositedMass M first.productRate a b / depositedMass N second.productRate c d =
      (M / z) / (N / w) := by
  have hw : 0 < (w : ℝ) := by exact_mod_cast second.electronNumber_pos
  have hmass : 0 < depositedMass N second.productRate c d := by
    rw [mass_eq_equivalent_mul second]
    exact mul_pos (div_pos second.molarMass_pos hw) (div_pos hpos faradayConstant_pos)
  exact (div_eq_div_iff hmass.ne' (div_pos second.molarMass_pos hw).ne').mpr
    (by simpa only [mul_comm (M / (z : ℝ))] using equalCharge_mass_cross_mul first second h)

/-- Current continuity at a series connection gives equal integrated charges. -/
theorem series_charge_eq (hseries : EqOn I J (uIcc a b)) :
    passedCharge I a b = passedCharge J a b :=
  intervalIntegral.integral_congr hseries

/-- Series cells transfer equal amounts of electrons. -/
theorem series_electron_amount_eq (first : FaradayLawsModel z M I a b)
    (second : FaradayLawsModel w N J a b) (hseries : EqOn I J (uIcc a b)) :
    z * extent first.productRate a b = w * extent second.productRate a b := by
  have h := series_charge_eq hseries
  rw [charge_eq_faraday_mul_extent first, charge_eq_faraday_mul_extent second] at h
  apply mul_right_cancel₀ faradayConstant_pos.ne'
  linear_combination h

/-- Faradaic efficiency lies in the unit interval. -/
theorem efficiency_mem_unitInterval {reaction total : ℝ} (ht : 0 < total)
    (hr : 0 ≤ reaction) (hle : reaction ≤ total) :
    faradaicEfficiency reaction total ht ∈ Icc (0 : ℝ) 1 :=
  ⟨div_nonneg hr ht.le, (div_le_one ht).mpr hle⟩

/-- Characterization of unit Faradaic efficiency. -/
theorem efficiency_eq_one_iff {reaction total : ℝ} (ht : 0 < total) :
    faradaicEfficiency reaction total ht = 1 ↔ reaction = total :=
  div_eq_one_iff_eq ht.ne'

/-- A single Faradaic pathway accounts for all transferred charge. -/
theorem efficiency_singlePathway (run : FaradayLawsModel z M I a b)
    (ht : 0 < passedCharge I a b) :
    faradaicEfficiency ((z * faradayConstant.value) * extent run.productRate a b)
      (passedCharge I a b) ht = 1 :=
  (efficiency_eq_one_iff ht).mpr (charge_eq_faraday_mul_extent run).symm

/-- The measured current is integrable and the deposited mass has a positive
proportionality coefficient on the same interval. -/
theorem FaradayLawsModel_bridge (run : FaradayLawsModel z M I a b) :
    IntervalIntegrable I volume a b ∧
    0 < M / (z * faradayConstant.value) ∧
    depositedMass M run.productRate a b =
      (M / (z * faradayConstant.value)) * passedCharge I a b := by
  refine ⟨?_, div_pos run.molarMass_pos (chargePerMole_pos run), mass_eq_slope_mul run⟩
  exact (run.rate_integrable.const_mul _).congr
    ((current_eq_faraday_mul_rate run).symm.mono uIoc_subset_uIcc)

/-- The electrolysis assumptions admit a realization. -/
theorem FaradayLawsModel_nonempty :
    Nonempty (FaradayLawsModel 1 1 (fun _ => faradayConstant.value) 0 1) := by
  refine ⟨{
    electronNumber_pos := by decide
    molarMass_pos := one_pos
    productRate := fun _ => 1
    electronRate := fun _ => 1
    rate_integrable := intervalIntegrable_const
    stoich_balance := ?_
    current_balance := fun _ _ => by simp [faradayConstant_value_eq, mul_comm] }⟩
  intro _ _
  rw [stoichSubspace_eq_span_cols]
  apply Submodule.subset_span
  refine ⟨0, ?_⟩
  ext i
  fin_cases i <;> norm_num [Matrix.col, electrodeColumn]

/-- The derivative of accumulated charge is the current. -/
theorem passedCharge_hasDerivAt {I : ℝ → ℝ} {a t : ℝ} (hI : Continuous I) :
    HasDerivAt (fun x => passedCharge I a x) (I t) t := by
  exact intervalIntegral.integral_hasDerivAt_right (hI.intervalIntegrable _ _)
    hI.aestronglyMeasurable.stronglyMeasurableAtFilter hI.continuousAt

/-- The derivative of deposited mass is the instantaneous mass deposition rate. -/
theorem depositedMass_hasDerivAt
    (run : FaradayLawsModel z M I a b) (hrate : Continuous run.productRate) {t : ℝ}
    (ht : t ∈ Set.uIcc a b) :
    HasDerivAt (fun x => depositedMass M run.productRate a x)
      (M * I t / (z * faradayConstant.value)) t := by
  rw [current_eq_faraday_mul_rate run ht]
  have hp := (chargePerMole_pos run).ne'
  rw [show M * (↑z * faradayConstant.value * run.productRate t) /
      (↑z * faradayConstant.value) = M * run.productRate t by
        exact (div_eq_iff hp).mpr (by ring)]
  simpa only [passedCharge, intervalIntegral.integral_const_mul, depositedMass, extent] using
    passedCharge_hasDerivAt (a := a) (t := t) (hrate.const_mul M)

/-- Total charge splits into the branch charges and capacitive charge. -/
theorem multiPathway_charge_conservation
    {ι : Type*} [Fintype ι] {a b : ℝ} {Itot Icap : ℝ → ℝ}
    {z : ι → ℕ} {M : ι → ℝ} {I : ι → ℝ → ℝ}
    (runs : ∀ j, FaradayLawsModel (z j) (M j) (I j) a b)
    (hcap : IntervalIntegrable Icap volume a b)
    (hsum : Set.EqOn Itot (fun t => Icap t + ∑ j, I j t) (Set.uIcc a b)) :
    passedCharge Itot a b = passedCharge Icap a b +
      ∑ j, ((z j : ℝ) * faradayConstant.value) * extent (runs j).productRate a b := by
  have hi : ∀ j ∈ Finset.univ, IntervalIntegrable (I j) volume a b :=
    fun j _ => (FaradayLawsModel_bridge (runs j)).1
  have hs : IntervalIntegrable (fun t => ∑ j, I j t) volume a b := by
    simpa only [← Finset.sum_apply] using IntervalIntegrable.sum Finset.univ hi
  unfold passedCharge
  rw [intervalIntegral.integral_congr hsum, intervalIntegral.integral_add hcap hs,
    intervalIntegral.integral_finsetSum hi]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun j _ => charge_eq_faraday_mul_extent (runs j))

/-- Branch efficiencies sum to at most one. -/
theorem multiPathway_efficiency_sum_le_one
    {ι : Type*} [Fintype ι] {a b : ℝ} {Itot Icap : ℝ → ℝ}
    {z : ι → ℕ} {M : ι → ℝ} {I : ι → ℝ → ℝ}
    (runs : ∀ j, FaradayLawsModel (z j) (M j) (I j) a b)
    (hcap : IntervalIntegrable Icap volume a b)
    (hsum : Set.EqOn Itot (fun t => Icap t + ∑ j, I j t) (Set.uIcc a b))
    (hcap_nonneg : 0 ≤ passedCharge Icap a b)
    (htot : 0 < passedCharge Itot a b) :
    ∑ j, faradaicEfficiency (((z j : ℝ) * faradayConstant.value) * extent (runs j).productRate a b)
      (passedCharge Itot a b) htot ≤ 1 := by
  unfold faradaicEfficiency
  rw [← Finset.sum_div, div_le_one htot, multiPathway_charge_conservation runs hcap hsum]
  exact le_add_of_nonneg_left hcap_nonneg

/-- Branch efficiencies sum to one exactly when capacitive charge vanishes. -/
theorem multiPathway_efficiency_sum_eq_one_iff
    {ι : Type*} [Fintype ι] {a b : ℝ} {Itot Icap : ℝ → ℝ}
    {z : ι → ℕ} {M : ι → ℝ} {I : ι → ℝ → ℝ}
    (runs : ∀ j, FaradayLawsModel (z j) (M j) (I j) a b)
    (hcap : IntervalIntegrable Icap volume a b)
    (hsum : Set.EqOn Itot (fun t => Icap t + ∑ j, I j t) (Set.uIcc a b))
    (htot : 0 < passedCharge Itot a b) :
    (∑ j, faradaicEfficiency (((z j : ℝ) * faradayConstant.value) * extent (runs j).productRate a b)
      (passedCharge Itot a b) htot = 1) ↔ passedCharge Icap a b = 0 := by
  unfold faradaicEfficiency
  rw [← Finset.sum_div, div_eq_one_iff_eq htot.ne', multiPathway_charge_conservation runs hcap hsum]
  exact ⟨fun h => add_right_cancel (h.symm.trans (zero_add _).symm),
    fun h => by rw [h, zero_add]⟩

/-- Faraday's mass formula has the dimension of mass. -/
theorem faradayMass_dim : (MolarMass + Charge) - (Dimensionless + MolarCharge) = base .mass := by
  dim_eq

/-- Deposited mass expressed as a dimensional quantity. -/
def depositedMassQuantity (M : Quantity MolarMass) (Q : Quantity Charge)
    (z : Quantity Dimensionless) : Quantity (base .mass) :=
  Quantity.cast (by dim_eq) ((M * Q) / (z * faradayConstant))

/-- The dimensional mass agrees with Faraday's first law. -/
theorem depositedMassQuantity_eq_faradayFirstLaw
    (run : FaradayLawsModel z M I a b) :
    (depositedMassQuantity ⟨M⟩ ⟨passedCharge I a b⟩ ⟨(z : ℝ)⟩).value =
      depositedMass M run.productRate a b := by
  exact (faradayFirstLaw run).symm

end
end FormalChem.Electrochemistry.FaradayLaws
