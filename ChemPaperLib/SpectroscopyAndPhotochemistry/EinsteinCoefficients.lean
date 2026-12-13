/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
import ChemPaperLib.Foundations.Premises
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic

/-!
# Einstein coefficients, stimulated emission and the Planck law

A two-level atom exchanges radiation with an isotropic equilibrium field. Its
spectral energy density per unit frequency is uniform over the transition line.
The frequency and Einstein coefficients are fixed as temperature varies.
Line broadening and coherence are outside the model.

Reference: A. Einstein, Zur Quantentheorie der Strahlung, Physikalische
Zeitschrift 18 (1917), 121-128.

## ModelAssumptions

- **Dimensions and positivity**: Inherited `h` (`J·s`, `h_pos : 0 < h`) and `kB` (`J·K⁻¹`,
  `kB_pos : 0 < kB`); transition frequency `nu` (`s⁻¹`, `nu_pos : 0 < nu`), speed of light `c`
  (`m·s⁻¹`, `c_pos : 0 < c`), and level statistical weights `g1`, `g2` (dimensionless,
  `g1_pos : 0 < g1`, `g2_pos : 0 < g2`). The auxiliary `Equilibrium` predicate adds temperature `T`
  (`K`), populations `N1`, `N2` (`m⁻³` or dimensionless, `lower_pos : 0 < N1`), rates `A21`
  (`s⁻¹`), `B12`, `B21` (`m³·J⁻¹·s⁻²`), and spectral energy density `u` (`J·m⁻³·s`).
- **Model choices**: A sharp two-level transition with temperature-independent `nu`, `A21`, `B12`,
  and `B21` exchanges energy with an isotropic equilibrium radiation field under a Boltzmann
  population ratio and detailed rate balance (`Equilibrium`). Line broadening, optical coherence,
  and multi-level cascades are excluded, and `planckDensity` fixes the reference blackbody
  spectrum.
- **Validity window**: For `T > 0`, the thermal exponent and Planck density are positive. With
  `B12 > 0`, Planck equilibrium at two distinct positive temperatures determines both Einstein
  relations (`coefficients_of_two_planck_matches`). A single match does not determine both. The
  calibrated Wien density is strictly below the Planck density at every positive temperature
  (`calibrated_wien_lt_planck`).
- **Failure modes**: With `B21 = 0` and positive absorption `B12 > 0`, equilibrium forces the Wien
  form (`noStim_density`). A fixed positive Wien amplitude `C` cannot match Planck at two distinct
  positive temperatures or at all positive temperatures. The single-temperature criterion
  `noStim_match_iff` allows any real `C`. If all three coefficients vanish, rate balance is
  automatic and places no restriction on the density.
- **Prerequisite structure**: `ModelAssumptions` (8 local fields;
  `extends PlanckConstant, BoltzmannConstant`).
-/

namespace ChemPaperLib.SpectroscopyAndPhotochemistry.EinsteinCoefficients

open ChemPaperLib.Foundations.Premises

noncomputable section

/-- Physical constants, transition frequency, and statistical weights of the two levels. -/
structure ModelAssumptions extends PlanckConstant, BoltzmannConstant where
  /-- Transition frequency. -/
  nu : ℝ
  /-- Speed of light. -/
  c : ℝ
  /-- Statistical weight of the lower level. -/
  g1 : ℝ
  /-- Statistical weight of the upper level. -/
  g2 : ℝ
  nu_pos : 0 < nu
  c_pos : 0 < c
  g1_pos : 0 < g1
  g2_pos : 0 < g2

theorem modelAssumptions_nonempty : Nonempty ModelAssumptions :=
  ⟨{ h := 1, nu := 1, kB := 1, c := 1, g1 := 1, g2 := 1
     h_pos := one_pos, nu_pos := one_pos, kB_pos := one_pos
     c_pos := one_pos, g1_pos := one_pos, g2_pos := one_pos }⟩

variable (m : ModelAssumptions)

/-- Dimensionless photon energy at temperature T. -/
def thermalExponent (T : ℝ) : ℝ := m.h * m.nu / (m.kB * T)

/-- Frequency-dependent numerator of the reference Planck spectrum. -/
def planckPrefactor : ℝ := 8 * Real.pi * m.h * m.nu ^ 3 / m.c ^ 3

/-- The independently specified spectrum against which detailed balance is compared. -/
def planckDensity (T : ℝ) : ℝ :=
  planckPrefactor m / (Real.exp (thermalExponent m T) - 1)

/-- Population and rate equations at one temperature, for a candidate density u. -/
structure Equilibrium (T N1 N2 A21 B12 B21 u : ℝ) : Prop where
  lower_pos : 0 < N1
  boltzmann : N2 / N1 = (m.g2 / m.g1) * Real.exp (-(thermalExponent m T))
  balance : N1 * B12 * u = N2 * (A21 + B21 * u)

theorem planckPrefactor_pos : 0 < planckPrefactor m := by
  exact div_pos (mul_pos (mul_pos (mul_pos (by norm_num) Real.pi_pos) m.h_pos)
    (pow_pos m.nu_pos _)) (pow_pos m.c_pos _)

theorem thermalExponential_gt_one {T : ℝ} (hT : 0 < T) :
    1 < Real.exp (thermalExponent m T) :=
  Real.one_lt_exp_iff.mpr (div_pos (mul_pos m.h_pos m.nu_pos) (mul_pos m.kB_pos hT))

theorem thermalExponential_injective :
    Function.Injective (fun T => Real.exp (thermalExponent m T)) := by
  intro T S he
  have hx := Real.exp_injective he
  unfold thermalExponent at hx
  rw [div_eq_mul_inv, div_eq_mul_inv] at hx
  exact mul_left_cancel₀ m.kB_pos.ne'
    (inv_injective (mul_left_cancel₀ (mul_pos m.h_pos m.nu_pos).ne' hx))

theorem planckDensity_pos {T : ℝ} (hT : 0 < T) : 0 < planckDensity m T :=
  div_pos (planckPrefactor_pos m) (sub_pos.mpr (thermalExponential_gt_one m hT))

variable {T N1 N2 A21 B12 B21 u : ℝ}

/-- Eliminate the populations from detailed balance using their Boltzmann ratio. -/
theorem reduced_balance (eqm : Equilibrium m T N1 N2 A21 B12 B21 u) :
    (m.g1 * B12 * Real.exp (thermalExponent m T) - m.g2 * B21) * u = m.g2 * A21 := by
  have hp := eqm.boltzmann
  rw [Real.exp_neg] at hp
  have hE := (Real.exp_pos (thermalExponent m T)).ne'
  field_simp [eqm.lower_pos.ne', m.g1_pos.ne', hE] at hp
  apply mul_left_cancel₀ eqm.lower_pos.ne'
  linear_combination (m.g1 * Real.exp (thermalExponent m T)) * eqm.balance +
    (A21 + B21 * u) * hp

/-- The equilibrium density for a nonsingular balance equation. -/
theorem equilibrium_density (eqm : Equilibrium m T N1 N2 A21 B12 B21 u)
    (hd : m.g1 * B12 * Real.exp (thermalExponent m T) - m.g2 * B21 ≠ 0) :
    u = m.g2 * A21 / (m.g1 * B12 * Real.exp (thermalExponent m T) - m.g2 * B21) := by
  apply (eq_div_iff hd).mpr
  simpa only [mul_comm u] using reduced_balance m eqm

/-- Substituting the measured Planck spectrum gives an affine constraint in exp(h nu / kT). -/
theorem planck_match_constraint (hT : 0 < T)
    (eqm : Equilibrium m T N1 N2 A21 B12 B21 (planckDensity m T)) :
    (m.g1 * B12 * planckPrefactor m - m.g2 * A21) * Real.exp (thermalExponent m T) =
      m.g2 * B21 * planckPrefactor m - m.g2 * A21 := by
  have hb := reduced_balance m eqm
  unfold planckDensity at hb
  field_simp [(sub_pos.mpr (thermalExponential_gt_one m hT)).ne'] at hb
  linear_combination hb

/-- Two distinct temperatures determine both Einstein relations. -/
theorem coefficients_of_two_planck_matches {T1 T2 L1 U1 L2 U2 : ℝ}
    (h1 : 0 < T1) (h2 : 0 < T2) (hd : T1 ≠ T2) (hB : 0 < B12)
    (eq1 : Equilibrium m T1 L1 U1 A21 B12 B21 (planckDensity m T1))
    (eq2 : Equilibrium m T2 L2 U2 A21 B12 B21 (planckDensity m T2)) :
    m.g1 * B12 = m.g2 * B21 ∧ A21 / B21 = planckPrefactor m := by
  have e1 := planck_match_constraint m h1 eq1
  have e2 := planck_match_constraint m h2 eq2
  have hz : (m.g1 * B12 * planckPrefactor m - m.g2 * A21) *
      (Real.exp (thermalExponent m T1) - Real.exp (thermalExponent m T2)) = 0 := by
    linear_combination e1 - e2
  have hs := (mul_eq_zero.mp hz).resolve_right
    (sub_ne_zero.mpr (fun he => hd (thermalExponential_injective m he)))
  rw [hs, zero_mul] at e1
  have hg : m.g1 * B12 = m.g2 * B21 := by
    apply mul_right_cancel₀ (planckPrefactor_pos m).ne'
    linear_combination hs + e1
  have hB21 : B21 ≠ 0 := by
    intro h
    rw [h, mul_zero] at hg
    exact (mul_pos m.g1_pos hB).ne' hg
  refine ⟨hg, (div_eq_iff hB21).mpr ?_⟩
  apply mul_left_cancel₀ m.g2_pos.ne'
  linear_combination e1

/-- Conversely the Einstein relations determine the density at every positive temperature. -/
theorem density_eq_planck_of_coefficients (hT : 0 < T) (hB : 0 < B12)
    (eqm : Equilibrium m T N1 N2 A21 B12 B21 u)
    (hg : m.g1 * B12 = m.g2 * B21) (ha : A21 / B21 = planckPrefactor m) :
    u = planckDensity m T := by
  have hw : 0 < m.g2 * B21 := hg ▸ mul_pos m.g1_pos hB
  have hB21 : B21 ≠ 0 := fun h => hw.ne' (by rw [h, mul_zero])
  have hb := reduced_balance m eqm
  rw [hg, (div_eq_iff hB21).mp ha] at hb
  apply (eq_div_iff (sub_pos.mpr (thermalExponential_gt_one m hT)).ne').mpr
  apply mul_left_cancel₀ hw.ne'
  linear_combination hb

/-- Removing stimulated emission leaves a Wien spectrum with a constant amplitude. -/
theorem noStim_density (hB : 0 < B12) (eqm : Equilibrium m T N1 N2 A21 B12 0 u) :
    u = (A21 / B12) * (m.g2 / m.g1) * Real.exp (-(thermalExponent m T)) := by
  have hb := reduced_balance m eqm
  rw [Real.exp_neg]
  field_simp [hB.ne', m.g1_pos.ne', (Real.exp_pos (thermalExponent m T)).ne']
  linear_combination hb

/-- Exact single-temperature calibration for a Wien amplitude. -/
theorem noStim_match_iff (hT : 0 < T) (C : ℝ) :
    C * Real.exp (-(thermalExponent m T)) = planckDensity m T ↔
      (C - planckPrefactor m) * Real.exp (thermalExponent m T) = C := by
  rw [Real.exp_neg, ← div_eq_mul_inv, planckDensity]
  rw [div_eq_div_iff (Real.exp_pos _).ne'
    (sub_pos.mpr (thermalExponential_gt_one m hT)).ne']
  constructor <;> intro he <;> linear_combination he

/-- With the Planck numerator as its amplitude, Wien's law is strictly below Planck's law. -/
theorem calibrated_wien_lt_planck (hT : 0 < T) :
    planckPrefactor m * Real.exp (-(thermalExponent m T)) < planckDensity m T := by
  rw [Real.exp_neg, ← div_eq_mul_inv, planckDensity]
  exact div_lt_div_of_pos_left (planckPrefactor_pos m)
    (sub_pos.mpr (thermalExponential_gt_one m hT)) (sub_lt_self _ one_pos)

/-- No fixed positive Wien amplitude can fit two distinct positive temperatures. -/
theorem noStim_cannot_match_two_temperatures {T1 T2 C : ℝ}
    (h1 : 0 < T1) (h2 : 0 < T2) (hd : T1 ≠ T2) (hC : 0 < C) :
    ¬ (C * Real.exp (-(thermalExponent m T1)) = planckDensity m T1 ∧
       C * Real.exp (-(thermalExponent m T2)) = planckDensity m T2) := by
  rintro ⟨hfit1, hfit2⟩
  have he1 := (noStim_match_iff m h1 C).mp hfit1
  have he2 := (noStim_match_iff m h2 C).mp hfit2
  have hs : C - planckPrefactor m ≠ 0 := by
    intro hz
    rw [hz, zero_mul] at he1
    exact hC.ne he1
  exact hd (thermalExponential_injective m (mul_left_cancel₀ hs (he1.trans he2.symm)))

theorem noStim_cannot_match_all_temperatures {C : ℝ} (hC : 0 < C) :
    ¬ ∀ T : ℝ, 0 < T → C * Real.exp (-(thermalExponent m T)) = planckDensity m T := by
  intro hall
  exact noStim_cannot_match_two_temperatures m (T1 := 1) (T2 := 2)
    (by norm_num) (by norm_num) (by norm_num) hC ⟨hall 1 (by norm_num), hall 2 (by norm_num)⟩

/-- For populations in thermal equilibrium, agreement with Planck at every positive
temperature is equivalent to the weighted Einstein relations. -/
theorem modelAssumptions_bridge (lower upper density : ℝ → ℝ) (hB : 0 < B12)
    (eqm : ∀ T : ℝ, 0 < T → Equilibrium m T (lower T) (upper T) A21 B12 B21 (density T)) :
    (∀ T : ℝ, 0 < T → density T = planckDensity m T) ↔
      m.g1 * B12 = m.g2 * B21 ∧ A21 / B21 = planckPrefactor m := by
  constructor
  · intro hall
    have atPlanck (T : ℝ) (hT : 0 < T) :
        Equilibrium m T (lower T) (upper T) A21 B12 B21 (planckDensity m T) :=
      hall T hT ▸ eqm T hT
    exact coefficients_of_two_planck_matches m (T1 := 1) (T2 := 2)
      one_pos (by norm_num) (by norm_num) hB (atPlanck 1 one_pos) (atPlanck 2 (by norm_num))
  · rintro ⟨hg, ha⟩ T hT
    exact density_eq_planck_of_coefficients m hT hB (eqm T hT) hg ha

end

end ChemPaperLib.SpectroscopyAndPhotochemistry.EinsteinCoefficients
