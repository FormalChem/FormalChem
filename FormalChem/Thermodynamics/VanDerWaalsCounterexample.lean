import Chemlib.Thermodynamics.VanDerWaals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Finite-volume comparisons with ideal-gas pressure

## Physical scope

At positive temperature and molar volume above the excluded volume, attraction
lowers the pressure and excluded volume raises it. Setting one coefficient to
zero isolates the other correction at fixed finite volume. These boundary
cases use the pressure law outside the strictly positive parameter assumptions
of the critical-point model. With both coefficients positive, cancellation at
one state gives unit compressibility without identifying an ideal gas.
-/

namespace FormalChem.Thermodynamics.VanDerWaalsCounterexample

open Chemlib.Thermodynamics.VanDerWaals

/-- Removing both corrections recovers the ideal pressure. -/
theorem pressure_zero_zero (R T V : ℝ) : pressure 0 0 R T V = R * T / V := by
  simp [pressure]

/-- Attraction alone halves the pressure at the indicated state. -/
theorem attraction_below_ideal :
    pressure 1 0 1 1 2 = 1 / 4 ∧ pressure 1 0 1 1 2 < 1 / 2 := by
  norm_num [pressure]

/-- Excluding half of the volume doubles the pressure in the absence of attraction. -/
theorem excluded_volume_above_ideal :
    pressure 0 1 1 1 2 = 1 ∧ 1 / 2 < pressure 0 1 1 1 2 := by
  norm_num [pressure]

/-- The Boyle compensation locus at finite volume is exactly the set where
the attraction term equals the excess pressure due to excluded volume. -/
theorem compressibility_eq_one_iff {a b R T V : ℝ}
    (hb : 0 ≤ b) (hV : b < V) (hR : 0 < R) (hT : 0 < T) :
    pressure a b R T V * V / (R * T) = 1 ↔
      a / V ^ 2 = R * T * b / (V * (V - b)) := by
  have hv := (hb.trans_lt hV).ne'
  have hd := (sub_pos.mpr hV).ne'
  have diff : R * T / (V - b) - R * T / V = R * T * b / (V * (V - b)) := by
    field_simp
    ring
  rw [div_eq_iff (mul_pos hR hT).ne', one_mul, ← eq_div_iff hv, pressure, ← diff]
  constructor <;> intro h <;> linear_combination -h

/-- At volume two, the positive coefficients two and one cancel exactly.
Thus unit compressibility does not force both coefficients to vanish. -/
theorem exists_compensating_parameters :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ b < 2 ∧
      pressure a b 1 1 2 * 2 / (1 * 1) = 1 ∧ ¬ (a = 0 ∧ b = 0) := by
  refine ⟨2, 1, by norm_num, by norm_num, by norm_num, ?_, by norm_num⟩
  rw [compressibility_eq_one_iff (by norm_num) (by norm_num) one_pos one_pos]
  norm_num

end FormalChem.Thermodynamics.VanDerWaalsCounterexample
