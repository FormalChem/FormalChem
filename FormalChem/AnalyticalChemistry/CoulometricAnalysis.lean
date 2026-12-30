module

public import Chemlib.Kinetics.FirstOrderRateLaws
public import FormalChem.Electrochemistry.FaradayLaws
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Coulometric analysis and Faraday's law

The analyte reaction defines the positive direction for current and charge.
For exhaustive electrolysis, Faraday's law relates the analyte charge to the
initial amount. An additional positive net charge raises the apparent amount.

Reference: Bard and Faulkner, Electrochemical Methods: Fundamentals and
Applications, 2nd ed. (2001), Ch. 1.

## Physical scope

- **Dimensions and positivity**: Integrating current (A) over time (s) gives charge (C).
  The conversion from charge to amount (mol) requires a positive electron count
  `z` and a positive Faraday constant `F` (C·mol⁻¹). Apparent amounts are signed.
  Inferring an electron number requires a positive independently known amount.
- **Efficiency**: The ratio of analyte charge to positive total charge is a
  fraction in the unit interval when the analyte charge lies between zero and
  the total. Opposing currents can produce ratios outside this interval.
- **Model choices**: The kinetic model couples `FirstOrderRateLaws.IsSolution`
  (`n′ = -k n`) to the analyte current `I = -z F n′`. The separate reaction
  extent formula uses `FaradayLaws.FaradayLawsModel`. The bias identity assumes
  integrable currents, analyte charge `z F n` and arbitrary signed background charge.
- **Validity window**: The current formula and finite-time balance are identities
  for any real rate coefficient `k` (s⁻¹) and oriented interval. Physical elapsed
  times are nonnegative. The exhaustive limits assume positive `z`, `F`, `n 0` and `k`.
- **Failure modes**: Residual analyte reduces the ideal charge by `z F n(T)`.
  A zero rate leaves the initial amount unchanged. A positive net background
  charge increases the apparent amount by that charge divided by `z F`.

## Physical Scope
- Quantities use the units and types declared by this module.
- Positivity and regularity hypotheses mark its admissible regime.
- Equations follow the stated coordinates and constitutive conventions.
- Results cover the finite or asymptotic regime in their hypotheses.
- Behavior outside those hypotheses is not inferred by these results.
-/

@[expose] public section

namespace FormalChem.AnalyticalChemistry.CoulometricAnalysis

noncomputable section

open Filter MeasureTheory
open scoped Topology

/-- Signed charge obtained by integrating current over the oriented interval from zero to `T`. -/
def charge (current : ℝ → ℝ) (T : ℝ) : ℝ := ∫ t in 0..T, current t

/-- Net charge in coulombs for a signed reaction extent of `n` moles. -/
def faradayCharge (z : ℕ) (F n : ℝ) : ℝ := (z : ℝ) * F * n

/-- Signed amount inferred from the measured charge for positive `z` and `F`. -/
def apparentAmount (z : ℕ) (F Q : ℝ) : ℝ := Q / ((z : ℝ) * F)

/-- Electron number inferred for a positive Faraday constant and known positive amount. -/
def apparentElectronNumber (F n Q : ℝ) : ℝ := Q / (F * n)

/-- Ratio of signed analyte charge to positive total charge. -/
def currentEfficiency (analyteCharge totalCharge : ℝ) : ℝ := analyteCharge / totalCharge

/-- Exponential current profile with signed initial current and rate coefficient `rate`. -/
def potentiostaticCurrent (initial rate t : ℝ) : ℝ := initial * Real.exp (-rate * t)

variable {z : ℕ} {F n Q I T initial rate : ℝ}

private theorem first_order_trajectory {k : ℝ} {c : ℝ → ℝ}
    (hc : Chemlib.Kinetics.FirstOrderRateLaws.IsSolution k c) (t : ℝ) :
    c t = c 0 * Real.exp (-k * t) := by
  have h (s : ℝ) : HasDerivAt (fun x => c x * Real.exp (k * x)) 0 s := by
    apply ((hc s).fun_mul (((hasDerivAt_id s).const_mul k).exp)).congr_deriv
    ring
  have he := is_const_of_deriv_eq_zero (fun x => (h x).differentiableAt) (fun x => (h x).deriv) t 0
  rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, eq_div_iff (Real.exp_pos _).ne']
  simpa using he

/-- Faraday’s law expressed in terms of amount. -/
theorem faraday_amount_iff (hz : 0 < z) (hF : 0 < F) :
    apparentAmount z F Q = n ↔ Q = faradayCharge z F n := by
  unfold apparentAmount faradayCharge
  rw [div_eq_iff (by positivity : (z : ℝ) * F ≠ 0), mul_comm n]

/-- Charge delivered by a constant current. -/
theorem charge_constant (I T : ℝ) : charge (fun _ => I) T = I * T := by
  simp [charge, mul_comm]

/-- At positive constant current the charge required for a positive amount is reached
exactly at the theoretical completion time. -/
theorem constantCurrent_completion_iff (_hz : 0 < z) (_hF : 0 < F) (_hn : 0 < n) (hI : 0 < I) :
    charge (fun _ => I) T = faradayCharge z F n ↔ T = faradayCharge z F n / I := by
  rw [charge_constant, eq_div_iff hI.ne', mul_comm I]

/-- Higher current shortens the completion time. -/
theorem completionTime_strictAnti (hz : 0 < z) (hF : 0 < F) (hn : 0 < n) :
    StrictAntiOn (fun i : ℝ => faradayCharge z F n / i) (Set.Ioi 0) := by
  intro i hi j _ hij
  exact div_lt_div_of_pos_left (by unfold faradayCharge; positivity) hi hij

/-- Integrated charge during potentiostatic electrolysis. -/
theorem potentiostatic_charge (initial T : ℝ) (hp : 0 < rate) :
    charge (potentiostaticCurrent initial rate) T =
      (initial / rate) * (1 - Real.exp (-rate * T)) := by
  unfold charge potentiostaticCurrent
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left Real.exp (neg_ne_zero.mpr hp.ne'), integral_exp]
  simp only [mul_zero, Real.exp_zero, smul_eq_mul, inv_neg]
  ring

/-- Limiting charge under potentiostatic control. -/
theorem potentiostatic_charge_limit (initial : ℝ) (hp : 0 < rate) :
    Tendsto (charge (potentiostaticCurrent initial rate)) atTop (𝓝 (initial / rate)) := by
  have decay : Tendsto (fun t : ℝ => Real.exp (-rate * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hp))
  have formula : charge (potentiostaticCurrent initial rate) =
      fun t => (initial / rate) * (1 - Real.exp (-rate * t)) :=
    funext (fun t => potentiostatic_charge initial t hp)
  rw [formula]
  simpa using (tendsto_const_nhds (x := initial / rate)).mul
    ((tendsto_const_nhds (x := (1 : ℝ))).sub decay)

/-- For positive `z`, `F` and decay rate, the apparent amount tends to the limiting
charge `initial / rate` divided by `z F`. -/
theorem potentiostatic_amount_limit (z : ℕ) (F initial : ℝ)
    (hz : 0 < z) (hF : 0 < F) (hp : 0 < rate) :
    Tendsto (fun t => apparentAmount z F (charge (potentiostaticCurrent initial rate) t))
      atTop (𝓝 ((initial / rate) / ((z : ℝ) * F))) :=
  (potentiostatic_charge_limit initial hp).div
    (tendsto_const_nhds (x := (z : ℝ) * F)) (by positivity)

/-- The first-order balance gives an exponential current profile for every real time. -/
theorem potentiostaticCurrent_of_depletion_ode {n : ℝ → ℝ} {z : ℕ} {F k : ℝ}
    (hode : Chemlib.Kinetics.FirstOrderRateLaws.IsSolution k n)
    (I : ℝ → ℝ) (hcur : ∀ t, I t = (z : ℝ) * F * (-deriv n t)) (t : ℝ) :
    I t = potentiostaticCurrent ((z : ℝ) * F * k * n 0) k t := by
  rw [hcur, (hode t).deriv, first_order_trajectory hode t,
    potentiostaticCurrent]
  ring

/-- The signed charge equals `z F` times the net decrease in amount from zero to `T`. -/
theorem finiteTime_charge_of_depletion_ode {n : ℝ → ℝ} {z : ℕ} {F k T : ℝ}
    (hode : Chemlib.Kinetics.FirstOrderRateLaws.IsSolution k n)
    (I : ℝ → ℝ) (hcur : ∀ t, I t = (z : ℝ) * F * (-deriv n t)) :
    charge I T = faradayCharge z F (n 0 - n T) := by
  have hn : Continuous n := continuous_iff_continuousAt.mpr fun t => (hode t).continuousAt
  have hd : Continuous (deriv n) := by
    rw [show deriv n = fun t => -k * n t from funext fun t => (hode t).deriv]
    exact continuous_const.mul hn
  rw [charge, funext hcur, intervalIntegral.integral_const_mul, intervalIntegral.integral_neg,
    intervalIntegral.integral_deriv_eq_sub (fun t _ => (hode t).differentiableAt)
      (hd.intervalIntegrable 0 T), neg_sub, faradayCharge]

/-- At positive rate the accumulated charge tends to the charge for the initial amount. -/
theorem exhaustive_charge_of_depletion_ode {n : ℝ → ℝ} {z : ℕ} {F k : ℝ}
    (_hz : 0 < z) (_hF : 0 < F) (_hn : 0 < n 0)
    (hk : 0 < k) (hode : Chemlib.Kinetics.FirstOrderRateLaws.IsSolution k n)
    (I : ℝ → ℝ) (hcur : ∀ t, I t = (z : ℝ) * F * (-deriv n t)) :
    Tendsto (charge I) atTop (𝓝 (faradayCharge z F (n 0))) := by
  have decay := Chemlib.Kinetics.FirstOrderRateLaws.concentration_tendsto_zero hode hk _hn
  rw [show charge I = fun T => faradayCharge z F (n 0 - n T) from
    funext fun _ => finiteTime_charge_of_depletion_ode hode I hcur]
  simpa only [faradayCharge, sub_zero] using
    ((tendsto_const_nhds (x := n 0)).sub decay).const_mul ((z : ℝ) * F)

/-- The apparent amount tends to the positive initial amount under first-order depletion. -/
theorem exhaustive_amount_of_depletion_ode {n : ℝ → ℝ} {z : ℕ} {F k : ℝ}
    (hz : 0 < z) (hF : 0 < F) (hn : 0 < n 0) (hk : 0 < k)
    (hode : Chemlib.Kinetics.FirstOrderRateLaws.IsSolution k n)
    (I : ℝ → ℝ) (hcur : ∀ t, I t = (z : ℝ) * F * (-deriv n t)) :
    Tendsto (fun T => apparentAmount z F (charge I T)) atTop (𝓝 (n 0)) := by
  have h := (exhaustive_charge_of_depletion_ode hz hF hn hk hode I hcur).div_const ((z : ℝ) * F)
  rwa [show faradayCharge z F (n 0) / ((z : ℝ) * F) = n 0 from
    (faraday_amount_iff hz hF).2 rfl] at h

/-- Faradaic charge derived from the electrolysis laws. -/
theorem faradayCharge_of_faradayLaws {z : ℕ} {M T : ℝ} {I : ℝ → ℝ}
    (run : FormalChem.Electrochemistry.FaradayLaws.FaradayLawsModel z M I 0 T) :
    charge I T = faradayCharge z Chemlib.Foundations.Units.faradayConstant.value
      (FormalChem.Electrochemistry.FaradayLaws.extent run.productRate 0 T) :=
  FormalChem.Electrochemistry.FaradayLaws.charge_eq_faraday_mul_extent run

variable {analyte background : ℝ → ℝ}

/-- Integration adds the component charges. -/
theorem charge_add (ha : IntervalIntegrable analyte volume 0 T)
    (hb : IntervalIntegrable background volume 0 T) :
    charge (fun t => analyte t + background t) T = charge analyte T + charge background T :=
  intervalIntegral.integral_add ha hb

/-- Unit efficiency means all charge goes to the target. -/
theorem currentEfficiency_eq_one_iff {target : ℝ} (hQ : 0 < Q) :
    currentEfficiency target Q = 1 ↔ target = Q := by
  simp [currentEfficiency, div_eq_iff hQ.ne']

/-- Exact absolute quantification characterizes unit efficiency. -/
theorem absolute_amount_iff_unitEfficiency (hz : 0 < z) (hF : 0 < F) (hQ : 0 < Q) :
    apparentAmount z F Q = n ↔ currentEfficiency (faradayCharge z F n) Q = 1 := by
  rw [faraday_amount_iff hz hF, currentEfficiency_eq_one_iff hQ, eq_comm]

/-- With positive total and analyte charges, the apparent electron number is
the stoichiometric electron count divided by the current efficiency. -/
theorem apparentElectronNumber_eq_div_efficiency (hz : 0 < z) (hF : 0 < F) (hn : 0 < n)
    (hQ : 0 < Q) :
    apparentElectronNumber F n Q = (z : ℝ) / currentEfficiency (faradayCharge z F n) Q := by
  unfold apparentElectronNumber currentEfficiency faradayCharge
  have he : 0 < (z : ℝ) * F * n / Q := div_pos (by positivity) hQ
  rw [eq_div_iff he.ne']
  field_simp

/-- Efficiency below unity leads to an overestimate of the positive electron count. -/
theorem apparentElectronNumber_gt_of_efficiency_lt_one (hz : 0 < z) (hF : 0 < F) (hn : 0 < n)
    (hQ : 0 < Q) (he : currentEfficiency (faradayCharge z F n) Q < 1) :
    (z : ℝ) < apparentElectronNumber F n Q := by
  rw [apparentElectronNumber_eq_div_efficiency hz hF hn hQ]
  have hpos : 0 < currentEfficiency (faradayCharge z F n) Q :=
    div_pos (by unfold faradayCharge; positivity) hQ
  simpa using div_lt_div_of_pos_left (Nat.cast_pos.mpr hz : 0 < (z : ℝ)) hpos he

/-- Efficiency below unity leads to an overestimate of the positive analyte amount. -/
theorem apparentAmount_gt_of_efficiency_lt_one (hz : 0 < z) (hF : 0 < F) (hn : 0 < n)
    (hQ : 0 < Q) (he : currentEfficiency (faradayCharge z F n) Q < 1) :
    n < apparentAmount z F Q := by
  apply (lt_div_iff₀ (show 0 < (z : ℝ) * F by positivity)).2
  have h := apparentElectronNumber_gt_of_efficiency_lt_one hz hF hn hQ he
  simpa [mul_assoc, mul_comm n] using (lt_div_iff₀ (mul_pos hF hn)).mp h

/-- Amount bias attributable to background charge. -/
theorem amount_bias_eq_background (hz : 0 < z) (hF : 0 < F)
    (ha : IntervalIntegrable analyte volume 0 T) (hb : IntervalIntegrable background volume 0 T)
    (hfar : charge analyte T = faradayCharge z F n) :
    apparentAmount z F (charge (fun t => analyte t + background t) T) - n =
      charge background T / ((z : ℝ) * F) := by
  rw [charge_add ha hb, apparentAmount, add_div, ← apparentAmount,
    (faraday_amount_iff hz hF).2 hfar]
  ring

/-- Positive background inflates the apparent amount. -/
theorem apparentAmount_gt_of_pos_background (hz : 0 < z) (hF : 0 < F)
    (ha : IntervalIntegrable analyte volume 0 T) (hb : IntervalIntegrable background volume 0 T)
    (hfar : charge analyte T = faradayCharge z F n) (hpos : 0 < charge background T) :
    n < apparentAmount z F (charge (fun t => analyte t + background t) T) := by
  apply sub_pos.mp
  rw [amount_bias_eq_background hz hF ha hb hfar]
  exact div_pos hpos (by positivity)

/-- Sign of the bias from a positive background. -/
theorem positive_background_bias (hz : 0 < z) (hF : 0 < F) (hT : 0 < T)
    (ha : IntervalIntegrable analyte volume 0 T) (hb : ContinuousOn background (Set.Icc 0 T))
    (hnonneg : ∀ t ∈ Set.Ioc 0 T, 0 ≤ background t)
    (hpos : ∃ t ∈ Set.Icc 0 T, 0 < background t)
    (hfar : charge analyte T = faradayCharge z F n) :
    n < apparentAmount z F (charge (fun t => analyte t + background t) T) := by
  have hbi : IntervalIntegrable background volume 0 T := hb.intervalIntegrable_of_Icc hT.le
  apply sub_pos.mp
  rw [amount_bias_eq_background hz hF ha hbi hfar]
  exact div_pos (intervalIntegral.integral_pos hT hb hnonneg hpos) (by positivity)

end

end FormalChem.AnalyticalChemistry.CoulometricAnalysis
