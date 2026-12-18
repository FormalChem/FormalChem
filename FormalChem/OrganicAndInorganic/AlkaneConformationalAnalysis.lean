import Chemlib.Foundations.Premises
import Chemlib.StatisticalMechanics.BoltzmannGibbs
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-!
# Alkane torsional potentials and rotamer populations

Ethane uses the staggered origin. Butane uses the methyl dihedral, with anti
at pi and the two gauche states at pi/3 and -pi/3. A single threefold term alone
cannot split these wells. For butane we integrate the restoring torque
sin(3*x)*(b + s*cos(2*x)), choosing zero energy at anti. The positive
modulation (0 < s < b) preserves all six stationary points per revolution.

The rigid-rotor profiles are fitted models. The canonical ensemble samples
their staggered minima as discrete states with equal intrawell factors.
Vibration-rotation coupling, solvent effects and dispersion corrections to
the fitted profiles are outside the model. No absolute barrier is assigned.

Reference: Carey and Sundberg, Advanced Organic Chemistry, Part A, 5th ed.,
chapter 3 (2007).

## ModelAssumptions

- **Dimensions and positivity**: Angles are in radians. The ethane barrier v and butane
  scales b, s are molar energies (J·mol⁻¹), with v > 0 and 0 < s < b. The gas constant
  R (J·mol⁻¹·K⁻¹) and absolute temperature T (K) are positive.
- **Model choices**: The applied torque balances the restoring torque. Its integral
  gives the potential relative to the staggered ethane or anti butane configuration.
  One anti state and two gauche states at energy 9s/10 form the canonical ensemble.
  Chemlib reports the heat capacity in units of R.
- **Validity window**: The three-state approximation assumes equilibrated wells with
  equal intrawell factors. The temperature limits describe this discrete ensemble.
- **Failure modes**: At s = 0 the wells are degenerate and the rotamer heat capacity
  vanishes. For s ≥ b the torque factor can vanish. Unequal intrawell factors change
  the population weights.
- **Prerequisite structure**: `ModelAssumptions` (10 local fields) supplies a
  `ThermalState` through `ModelAssumptions.toThermalState`. The work identities
  hold for arbitrary real coefficients.
-/

namespace FormalChem.OrganicAndInorganic.AlkaneConformationalAnalysis

open Real
open Chemlib.StatisticalMechanics.BoltzmannGibbs

noncomputable section

structure ModelAssumptions where
  ethaneBarrier : ℝ
  barrier_pos : 0 < ethaneBarrier
  torqueScale : ℝ
  splitting : ℝ
  splitting_pos : 0 < splitting
  splitting_lt : splitting < torqueScale
  gasConstant : ℝ
  gasConstant_pos : 0 < gasConstant
  temperature : ℝ
  temperature_pos : 0 < temperature

def ModelAssumptions.toThermalState (M : ModelAssumptions) :
    Chemlib.Foundations.Premises.ThermalState where
  R := M.gasConstant
  R_pos := M.gasConstant_pos
  T := M.temperature
  T_pos := M.temperature_pos

theorem ModelAssumptions.toThermalState_R (M : ModelAssumptions) :
    M.toThermalState.R = M.gasConstant := rfl

theorem ModelAssumptions.toThermalState_T (M : ModelAssumptions) :
    M.toThermalState.T = M.temperature := rfl

theorem ModelAssumptions.thermalEnergy_pos (M : ModelAssumptions) :
    0 < M.toThermalState.R * M.toThermalState.T :=
  mul_pos M.toThermalState.R_pos M.toThermalState.T_pos

def ethane (v x : ℝ) : ℝ := v / 2 * (1 - cos (3 * x))

theorem ethane_periodic (v : ℝ) : Function.Periodic (ethane v) (2 * π / 3) := by
  intro x
  simp [ethane, show 3 * (x + 2 * π / 3) = 3 * x + 2 * π by ring]

private theorem phase_deriv (n x : ℝ) : HasDerivAt (fun y : ℝ => n * y) n x := by
  simpa using (hasDerivAt_id x).const_mul n

private theorem ethane_slope (v x : ℝ) :
    HasDerivAt (ethane v) (3 * v / 2 * sin (3 * x)) x := by
  apply (((phase_deriv 3 x).cos.const_sub 1).const_mul (v / 2)).congr_deriv
  ring

theorem ethane_derivatives (v x : ℝ) :
    deriv (ethane v) x = 3 * v / 2 * sin (3 * x) ∧
    deriv (deriv (ethane v)) x = 9 * v / 2 * cos (3 * x) := by
  refine ⟨(ethane_slope v x).deriv, ?_⟩
  rw [show deriv (ethane v) = _ from funext fun y => (ethane_slope v y).deriv]
  apply HasDerivAt.deriv
  apply ((phase_deriv 3 x).sin.const_mul (3 * v / 2)).congr_deriv
  ring

/-- All stationary angles, with curvature distinguished by phase. -/
theorem ethane_stationary_curvature {v : ℝ} (hv : 0 < v) (x : ℝ) :
    (deriv (ethane v) x = 0 ↔ ∃ k : ℤ, k * π = 3 * x) ∧
    (cos (3 * x) = 1 → 0 < deriv (deriv (ethane v)) x) ∧
    (cos (3 * x) = -1 → deriv (deriv (ethane v)) x < 0) := by
  obtain ⟨h, hh⟩ := ethane_derivatives v x
  rw [h, hh, mul_eq_zero, or_iff_right (by positivity : 3 * v / 2 ≠ 0), sin_eq_zero_iff]
  exact ⟨Iff.rfl, fun hc => by rw [hc]; linarith, fun hc => by rw [hc]; linarith⟩

theorem ethane_global_minima {v : ℝ} (hv : 0 < v) (x : ℝ) :
    0 ≤ ethane v x ∧ (ethane v x = 0 ↔ ∃ k : ℤ, k * (2 * π) = 3 * x) := by
  unfold ethane
  refine ⟨mul_nonneg (by positivity) (sub_nonneg.mpr (cos_le_one _)), ?_⟩
  rw [mul_eq_zero, or_iff_right (by positivity : v / 2 ≠ 0), sub_eq_zero, eq_comm,
    cos_eq_one_iff]

theorem ethane_global_maxima {v : ℝ} (hv : 0 < v) (x : ℝ) :
    ethane v x ≤ v ∧ (ethane v x = v ↔ ∃ k : ℤ, π + k * (2 * π) = 3 * x) := by
  unfold ethane
  have h := mul_nonneg hv.le (show 0 ≤ 1 + cos (3 * x) by linarith [neg_one_le_cos (3 * x)])
  refine ⟨by nlinarith, ?_⟩
  rw [← Real.cos_eq_neg_one_iff]
  constructor
  · intro he
    have hz : v * (1 + cos (3 * x)) = 0 := by linarith [he]
    linarith [(mul_eq_zero.mp hz).resolve_left hv.ne']
  · intro hc
    rw [hc]
    ring

def butane (b s x : ℝ) : ℝ :=
  b / 3 * (1 + cos (3 * x)) + s * ((1 + cos (5 * x)) / 10 + (1 + cos x) / 2)

private theorem harmonic_period (n : ℕ) (x : ℝ) :
    cos (n * (x + 2 * π)) = cos (n * x) := by
  rw [mul_add, cos_add_nat_mul_two_pi]

theorem butane_periodic (b s : ℝ) : Function.Periodic (butane b s) (2 * π) := by
  intro x
  have h1 := harmonic_period 1 x
  have h3 := harmonic_period 3 x
  have h5 := harmonic_period 5 x
  norm_num only [Nat.cast_ofNat, Nat.cast_one, one_mul] at h1 h3 h5
  unfold butane
  rw [h1, h3, h5]

private theorem butane_slope (b s x : ℝ) :
    HasDerivAt (butane b s) (-(b + s * cos (2 * x)) * sin (3 * x)) x := by
  have base := ((phase_deriv 3 x).cos.const_add 1).const_mul (b / 3)
  have fifth := ((phase_deriv 5 x).cos.const_add 1).div_const 10
  have first := ((Real.hasDerivAt_cos x).const_add 1).div_const 2
  apply (base.add ((fifth.add first).const_mul s)).congr_deriv
  have hs := sin_add_sin (5 * x) x
  rw [show (5 * x + x) / 2 = 3 * x by ring, show (5 * x - x) / 2 = 2 * x by ring] at hs
  linear_combination -(s / 2) * hs

/-- Applied torque for quasistatic rotation against the restoring torque. -/
def butaneTorque (b s x : ℝ) : ℝ := -(b + s * cos (2 * x)) * sin (3 * x)

private theorem anti_energy (b s : ℝ) : butane b s π = 0 := by
  have h5 : cos (5 * π) = -1 := by
    rw [show 5 * π = 3 * π + 2 * π by ring, cos_add_two_pi, cos_three_mul, cos_pi]
    norm_num
  rw [butane, h5, cos_three_mul, cos_pi]
  ring

/-- Work measured from the anti conformation. -/
theorem butane_eq_work_integral (b s θ : ℝ) :
    ∫ x in π..θ, butaneTorque b s x = butane b s θ := by
  have hc : Continuous (butaneTorque b s) := by unfold butaneTorque; fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f' := butaneTorque b s)
    (fun x _ => butane_slope b s x) (hc.intervalIntegrable π θ), anti_energy, sub_zero]

/-- Work measured from the staggered ethane conformation. -/
theorem ethane_eq_work_integral (v θ : ℝ) :
    ∫ x in (0 : ℝ)..θ, (3 * v / 2 * sin (3 * x)) = ethane v θ := by
  have hc : Continuous (fun x : ℝ => 3 * v / 2 * sin (3 * x)) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => ethane_slope v x) (hc.intervalIntegrable 0 θ)]
  simp [ethane]

theorem butane_derivatives (b s x : ℝ) :
    deriv (butane b s) x = -(b + s * cos (2 * x)) * sin (3 * x) ∧
    deriv (deriv (butane b s)) x =
      2 * s * sin (2 * x) * sin (3 * x) - 3 * (b + s * cos (2 * x)) * cos (3 * x) := by
  refine ⟨(butane_slope b s x).deriv, ?_⟩
  rw [show deriv (butane b s) = _ from funext fun y => (butane_slope b s y).deriv]
  apply HasDerivAt.deriv
  apply (((((phase_deriv 2 x).cos.const_mul s).const_add b).neg).mul
    (phase_deriv 3 x).sin).congr_deriv
  simp only [Pi.neg_apply]
  ring

private theorem torque_factor_pos {b s : ℝ} (hs : 0 < s) (hb : s < b) (x : ℝ) :
    0 < b + s * cos (2 * x) := by
  linarith [mul_le_mul_of_nonneg_left (neg_one_le_cos (2 * x)) hs.le]

theorem butane_stationary_iff {b s : ℝ} (hs : 0 < s) (hb : s < b) (x : ℝ) :
    deriv (butane b s) x = 0 ↔ ∃ k : ℤ, k * π = 3 * x := by
  rw [(butane_derivatives b s x).1, mul_eq_zero, or_iff_right
    (neg_ne_zero.mpr (torque_factor_pos hs hb x).ne'), sin_eq_zero_iff]

private theorem fifth_at_stationary (x : ℝ) (h : sin (3 * x) = 0) :
    cos (5 * x) = cos (3 * x) * (2 * cos x ^ 2 - 1) := by
  rw [show 5 * x = 3 * x + 2 * x by ring, cos_add, cos_two_mul, h]
  ring

/-- The zero of energy is attained exactly at anti modulo a full turn. -/
theorem butane_anti_unique_minimum {b s : ℝ} (hs : 0 < s) (hb : s < b) (x : ℝ) :
    0 ≤ butane b s x ∧ (butane b s x = 0 ↔ ∃ k : ℤ, π + k * (2 * π) = x) := by
  unfold butane
  have h3 : 0 ≤ 1 + cos (3 * x) := by linarith [neg_one_le_cos (3 * x)]
  have h5 : 0 ≤ 1 + cos (5 * x) := by linarith [neg_one_le_cos (5 * x)]
  have h1 : 0 ≤ 1 + cos x := by linarith [neg_one_le_cos x]
  have hbase : 0 ≤ b / 3 * (1 + cos (3 * x)) := by have := hs.trans hb; positivity
  refine ⟨by positivity, ?_⟩
  rw [← Real.cos_eq_neg_one_iff]
  constructor
  · intro he
    have hz : s * ((1 + cos (5 * x)) / 10 + (1 + cos x) / 2) = 0 :=
      le_antisymm (by linarith) (by positivity)
    linarith [(mul_eq_zero.mp hz).resolve_left hs.ne']
  · intro hx
    have hcos : cos (3 * x) = -1 := by rw [cos_three_mul, hx]; norm_num
    rw [fifth_at_stationary _ (sin_eq_zero_iff_cos_eq.mpr (Or.inr hcos)), hcos, hx]
    ring

private theorem gauche_energy (b s x : ℝ) (hx : cos x = 1 / 2) :
    butane b s x = 9 * s / 10 := by
  have hc : cos (3 * x) = -1 := by rw [cos_three_mul, hx]; norm_num
  rw [butane, fifth_at_stationary _ (sin_eq_zero_iff_cos_eq.mpr (Or.inr hc)), hc, hx]
  ring

private theorem gauche_min {b s : ℝ} (hs : 0 < s) (hb : s < b) (x : ℝ)
    (hx : cos x = 1 / 2) : IsLocalMin (butane b s) x := by
  have hc : cos (3 * x) = -1 := by rw [cos_three_mul, hx]; norm_num
  have hz := sin_eq_zero_iff_cos_eq.mpr (Or.inr hc)
  obtain ⟨h, hh⟩ := butane_derivatives b s x
  apply isLocalMin_of_deriv_deriv_pos _ _ (butane_slope b s x).continuousAt
  · rw [hh, hc, hz]
    linarith [torque_factor_pos hs hb x]
  · rw [h, hz, mul_zero]

/-- The two gauche angles are local minima at the same positive energy. -/
theorem butane_gauche_minima {b s : ℝ} (hs : 0 < s) (hb : s < b) :
    IsLocalMin (butane b s) (π / 3) ∧ IsLocalMin (butane b s) (-(π / 3)) ∧
    butane b s (π / 3) = 9 * s / 10 ∧ butane b s (-(π / 3)) = 9 * s / 10 := by
  have hn : cos (-(π / 3)) = 1 / 2 := by rw [cos_neg, cos_pi_div_three]
  exact ⟨gauche_min hs hb _ cos_pi_div_three, gauche_min hs hb _ hn,
    gauche_energy _ _ _ cos_pi_div_three, gauche_energy _ _ _ hn⟩

/-- Each eclipsed angle is a local maximum. Both partially eclipsed energies
at ±120 degrees lie strictly below the syn-eclipsed energy. -/
theorem butane_eclipsed_maxima {b s : ℝ} (hs : 0 < s) (hb : s < b)
    (x : ℝ) (hx : cos (3 * x) = 1) : IsLocalMax (butane b s) x ∧
      butane b s (2 * π / 3) < butane b s 0 ∧ butane b s (-(2 * π / 3)) < butane b s 0 := by
  have hz := sin_eq_zero_iff_cos_eq.mpr (Or.inl hx)
  obtain ⟨h, hh⟩ := butane_derivatives b s x
  have partial_lt (y : ℝ) (hy : cos y = -(1/2)) : butane b s y < butane b s 0 := by
    have hc : cos (3 * y) = 1 := by rw [cos_three_mul, hy]; norm_num
    rw [butane, fifth_at_stationary _ (sin_eq_zero_iff_cos_eq.mpr (Or.inl hc)), hc, hy]
    simp [butane]
    linarith
  have hp : cos (2 * π / 3) = -(1/2) := by
    rw [show 2 * π / 3 = 2 * (π / 3) by ring, cos_two_mul, cos_pi_div_three]
    norm_num
  refine ⟨?_, partial_lt _ hp, partial_lt _ (by rwa [cos_neg])⟩
  apply isLocalMax_of_deriv_deriv_neg _ _ (butane_slope b s x).continuousAt
  · rw [hh, hx, hz]
    linarith [torque_factor_pos hs hb x]
  · rw [h, hz, mul_zero]

/-- In order: anti, gauche plus, gauche minus. Energies are per mole. -/
def rotamerEnergy (b s : ℝ) : Fin 3 → ℝ :=
  ![butane b s π, butane b s (π / 3), butane b s (-(π / 3))]

def population (b s R T : ℝ) : Fin 3 → ℝ :=
  boltz (1 / (R * T)) (rotamerEnergy b s)

theorem populations_sum_one (b s : ℝ) {R T : ℝ} (hR : 0 < R) (hT : 0 < T) :
    population b s R T 0 + population b s R T 1 + population b s R T 2 = 1 := by
  simpa [population, Fin.sum_univ_three, add_assoc] using
    boltz_sum_one (1 / (R * T)) (rotamerEnergy b s) (by positivity)

theorem anti_to_gauche_ratio (b s : ℝ) {R T : ℝ} (hR : 0 < R) (hT : 0 < T) :
    population b s R T 0 / population b s R T 1 =
      exp (-(butane b s π - butane b s (π / 3)) / (R * T)) := by
  rw [population, boltz_ratio _ _ (by positivity)]
  congr 1
  change -(1 / (R * T) * (butane b s π - butane b s (π / 3))) = _
  ring

theorem gauche_populations_equal (b s R T : ℝ) :
    population b s R T 1 = population b s R T 2 := by
  have hn : cos (-(π / 3)) = 1 / 2 := by rw [cos_neg, cos_pi_div_three]
  unfold population boltz
  change exp (-(1 / (R * T) * butane b s (π / 3))) / _ =
    exp (-(1 / (R * T) * butane b s (-(π / 3)))) / _
  rw [gauche_energy _ _ _ cos_pi_div_three, gauche_energy _ _ _ hn]

theorem total_gauche_to_anti_ratio {b s R T : ℝ} (hs : 0 < s) (hb : s < b)
    (hR : 0 < R) (hT : 0 < T) :
    (population b s R T 1 + population b s R T 2) / population b s R T 0 =
      2 * exp (-(9 * s / 10) / (R * T)) := by
  have ha := (butane_anti_unique_minimum hs hb π).2.mpr ⟨0, by simp⟩
  rw [← gauche_populations_equal, add_div, ← two_mul, population,
    boltz_ratio _ _ (by positivity)]
  change 2 * exp (-(1 / (R * T) * (butane b s (π / 3) - butane b s π))) = _
  rw [ha, gauche_energy _ _ _ cos_pi_div_three]
  congr 2
  ring

private theorem rotamer_levels (b s : ℝ) :
    rotamerEnergy b s = ![0, 9 * s / 10, 9 * s / 10] := by
  rw [rotamerEnergy, anti_energy, gauche_energy _ _ _ cos_pi_div_three,
    gauche_energy _ _ _ (by rw [cos_neg, cos_pi_div_three])]

private theorem gauche_exponent (s : ℝ) {R T : ℝ} (hR : 0 < R) (hT : 0 < T) :
    -(1 / (R * T) * (9 * s / 10)) = -(9 * s / 10) / (R * T) := by
  rw [eq_div_iff (mul_pos hR hT).ne']
  field_simp

/-- The two gauche wells contribute the same Boltzmann weight. -/
theorem rotamer_partitionFunction_eq {b s R T : ℝ} (hR : 0 < R) (hT : 0 < T) :
    Z (1 / (R * T)) (rotamerEnergy b s) = 1 + 2 * exp (-(9 * s / 10) / (R * T)) := by
  rw [Z, Fin.sum_univ_three, rotamer_levels]
  change exp (-(1 / (R * T) * 0)) + exp (-(1 / (R * T) * (9 * s / 10))) +
    exp (-(1 / (R * T) * (9 * s / 10))) = _
  rw [mul_zero, neg_zero, exp_zero, gauche_exponent s hR hT, two_mul, add_assoc]

/-- The mean energy is the gauche energy times the total gauche population. -/
theorem rotamer_meanEnergy_eq {b s R T : ℝ} (hR : 0 < R) (hT : 0 < T) :
    meanE (1 / (R * T)) (rotamerEnergy b s) =
      (9 * s / 10) * (2 * exp (-(9 * s / 10) / (R * T))) /
        (1 + 2 * exp (-(9 * s / 10) / (R * T))) := by
  simp only [meanE, Fin.sum_univ_three, boltz, rotamer_partitionFunction_eq hR hT]
  rw [rotamer_levels]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
    show (![0, 9 * s / 10, 9 * s / 10] : Fin 3 → ℝ) 2 = 9 * s / 10 from rfl,
    gauche_exponent s hR hT, mul_zero, zero_add]
  ring

/-- A positive splitting makes the energy variance strictly positive. -/
theorem rotamer_heatCapacity_pos {b s R T : ℝ} (hs : 0 < s) (hR : 0 < R) (hT : 0 < T) :
    0 < heatCapacity (1 / (R * T)) (rotamerEnergy b s) := by
  have hβ : 0 < 1 / (R * T) := by positivity
  refine lt_of_le_of_ne (heatCapacity_nonneg _ _ hβ) ?_
  intro he
  have h := (heatCapacity_eq_zero_iff _ _ hβ).mp he.symm 0 1
  rw [rotamer_levels] at h
  exact (show 0 < 9 * s / 10 by positivity).ne h

private theorem anti_fraction (b s : ℝ) {R T : ℝ} (hR : 0 < R) (hT : 0 < T) :
    population b s R T 0 = 1 / (1 + 2 * exp (-(9 * s / 10) / (R * T))) := by
  rw [population, boltz, rotamer_partitionFunction_eq hR hT, rotamer_levels]
  simp

open Filter Topology

/-- At high temperature all three states become equally populated. -/
theorem rotamer_anti_tendsto_highT {b s R : ℝ} (hR : 0 < R) :
    Filter.Tendsto (fun T => population b s R T 0) Filter.atTop (nhds (1 / 3)) := by
  have hw : Tendsto (fun T => exp (-(9 * s / 10) / (R * T))) atTop (𝓝 1) :=
    tendsto_exp_nhds_zero_nhds_one.comp
      (tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop hR))
  have hz := tendsto_const_nhds.div (tendsto_const_nhds.add (hw.const_mul 2))
    (by norm_num : (1 : ℝ) + 2 * 1 ≠ 0) (a := (1 : ℝ))
  norm_num at hz
  exact hz.congr' ((eventually_gt_atTop 0).mono fun T hT => (anti_fraction b s hR hT).symm)

/-- With positive splitting the anti population tends to one on cooling. -/
theorem rotamer_anti_tendsto_lowT {b s R : ℝ} (hs : 0 < s) (hR : 0 < R) :
    Filter.Tendsto (fun T => population b s R T 0) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  have hw : Tendsto (fun T => exp (-(9 * s / 10) / (R * T))) (𝓝[>] 0) (𝓝 0) := by
    have ht : Tendsto (fun T : ℝ => (9 * s / 10 / R) * T⁻¹) (𝓝[>] 0) atTop :=
      tendsto_inv_nhdsGT_zero.const_mul_atTop (by positivity)
    simpa only [Function.comp_def, ← div_eq_mul_inv, div_div, neg_div, mul_assoc] using
      tendsto_exp_neg_atTop_nhds_zero.comp ht
  have hz := (tendsto_const_nhds (x := (1 : ℝ))).div
    (tendsto_const_nhds.add (hw.const_mul 2)) (by norm_num : (1 : ℝ) + 2 * 0 ≠ 0)
  norm_num at hz
  exact hz.congr' (eventually_mem_nhdsWithin.mono fun T hT => (anti_fraction b s hR hT).symm)

/-- Positive barrier, resolved rotamer wells, and their thermal population ratio. -/
theorem modelAssumptions_bridge (m : ModelAssumptions) :
    0 < deriv (deriv (ethane m.ethaneBarrier)) 0 ∧
    IsLocalMin (butane m.torqueScale m.splitting) (π / 3) ∧
    let p := population m.torqueScale m.splitting m.gasConstant m.temperature
    (p 1 + p 2) / p 0 = 2 * exp (-(9 * m.splitting / 10) / (m.gasConstant * m.temperature)) := by
  exact ⟨(ethane_stationary_curvature m.barrier_pos 0).2.1 (by simp),
    (butane_gauche_minima m.splitting_pos m.splitting_lt).1,
    total_gauche_to_anti_ratio m.splitting_pos m.splitting_lt m.gasConstant_pos
      m.temperature_pos⟩

end

theorem modelAssumptions_nonempty : Nonempty ModelAssumptions :=
  ⟨{
    ethaneBarrier := 1
    barrier_pos := zero_lt_one
    torqueScale := 2
    splitting := 1
    splitting_pos := zero_lt_one
    splitting_lt := by norm_num
    gasConstant := 1
    gasConstant_pos := zero_lt_one
    temperature := 1
    temperature_pos := zero_lt_one }⟩

end FormalChem.OrganicAndInorganic.AlkaneConformationalAnalysis
