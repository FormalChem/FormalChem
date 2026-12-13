/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
import ChemPaperLib.ChemicalEngineering.HenryLaw

/-!
# Bubble and dew points of ideal mixtures
At a given temperature each pure liquid fixes its saturation pressure. The
liquid uses the pure-component (Raoult) activity convention. Partial pressures
obey Dalton's law. Temperature comparisons concern existing roots at the same
total pressure, with the same overall composition for the bubble/dew comparison.
Reference: Seader, Henley and Roper, Separation Process Principles, Ch. 4.

## ModelAssumptions

- **Premise structure**: `ModelAssumptions` (13 local fields — `P`, `x`, `y`, `sat`, `partialP`,
  `pressure_pos`, `sat_pos`, `liquid_nonneg`, `vapor_nonneg`, `liquid_sum`, `vapor_sum`, `raoult`,
  `dalton`; no parent).
- **Physical idealizations**: Ideal mixing gives Raoult partial pressures and Dalton vapor
  fractions.
- **Validity regime**: Positive pressures give positive saturation-to-total pressure ratios. Both
  phases use normalized nonnegative fractions.
- **Failure modes**: At zero total pressure Dalton’s equation alone cannot determine the vapor
  fractions.
- **Regime-independent results**: Summing component pressures is linear in the liquid fractions.
-/
namespace ChemPaperLib.ChemicalEngineering.BubbleDewPoint

open scoped BigOperators
noncomputable section

/-- Calibrate the ideal-liquid standard state against the pure saturated vapor. -/
theorem raoult_of_equilibrium {R T ref gas liq p s x : ℝ}
    (hR : 0 < R) (hT : 0 < T) (hr : 0 < ref) (hp : 0 < p) (hs : 0 < s) (hx : 0 < x)
    (pure_eq : HenryLaw.Equilibrium R T ref gas liq s 1)
    (mix_eq : HenryLaw.Equilibrium R T ref gas liq p x) : p = x * s := by
  have h := HenryLaw.pressure_eq_henry_mul_activity hR hT hr hs one_pos pure_eq
  rw [mul_one] at h
  rw [HenryLaw.pressure_eq_henry_mul_activity hR hT hr hp hx mix_eq, ← h, mul_comm]

/-- Normalized liquid and vapor compositions satisfying Raoult’s and Dalton’s laws. -/
structure ModelAssumptions (ι : Type*) [Fintype ι] where
  /-- Total pressure. -/
  P : ℝ
  /-- Liquid mole fractions. -/
  x : ι → ℝ
  /-- Vapor mole fractions. -/
  y : ι → ℝ
  /-- Pure-component saturation pressures. -/
  sat : ι → ℝ
  /-- Component partial pressures. -/
  partialP : ι → ℝ
  pressure_pos : 0 < P
  sat_pos : ∀ i, 0 < sat i
  liquid_nonneg : ∀ i, 0 ≤ x i
  vapor_nonneg : ∀ i, 0 ≤ y i
  liquid_sum : ∑ i, x i = 1
  vapor_sum : ∑ i, y i = 1
  raoult : ∀ i, partialP i = x i * sat i
  dalton : ∀ i, partialP i = y i * P

theorem modelAssumptions_nonempty : Nonempty (ModelAssumptions Bool) := by
  refine ⟨⟨3, fun _ => 1/2, fun i => if i then 2/3 else 1/3,
    fun i => if i then 4 else 2, fun i => if i then 2 else 1,
    by norm_num, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;>
    first | (intro i; cases i <;> norm_num) | norm_num [Fintype.sum_bool]

variable {ι : Type*} [Fintype ι] (m : ModelAssumptions ι)

theorem component_balance (i : ι) : m.x i * m.sat i = m.y i * m.P :=
  (m.raoult i).symm.trans (m.dalton i)

theorem bubble_equation : ∑ i, m.x i * m.sat i = m.P := by
  simp only [component_balance m, ← Finset.sum_mul, m.vapor_sum, one_mul]

theorem liquid_fraction (i : ι) : m.y i * m.P / m.sat i = m.x i := by
  rw [← component_balance m, mul_div_cancel_right₀ _ (m.sat_pos i).ne']

theorem dew_equation : ∑ i, m.y i * m.P / m.sat i = 1 := by
  simpa only [liquid_fraction m] using m.liquid_sum

theorem distribution_ratio (i : ι) (hx : 0 < m.x i) : m.y i / m.x i = m.sat i / m.P := by
  apply (div_eq_div_iff hx.ne' m.pressure_pos.ne').2
  simpa only [mul_comm (m.sat i)] using (component_balance m i).symm

theorem relative_volatility (i j : ι) (hi : 0 < m.x i) (hj : 0 < m.x j) :
    (m.y i / m.x i) / (m.y j / m.x j) = m.sat i / m.sat j := by
  rw [distribution_ratio m i hi, distribution_ratio m j hj]
  field_simp [m.pressure_pos.ne', (m.sat_pos j).ne']

/-- Binary bubble pressure at light-component liquid fraction x. -/
def bubblePressure (a b x : ℝ) : ℝ := x*a + (1-x)*b

theorem binary_bubble_pressure (n : ModelAssumptions Bool) :
    n.P = bubblePressure (n.sat true) (n.sat false) (n.x true) := by
  have h := n.liquid_sum
  rw [Fintype.sum_bool] at h
  rw [← bubble_equation n, Fintype.sum_bool, bubblePressure]
  rw [show 1 - n.x true = n.x false by linarith]

theorem bubble_pressure_strictMono {a b : ℝ} (h : b < a) :
    StrictMono (bubblePressure a b) := by
  intro x z hx
  unfold bubblePressure
  nlinarith [mul_pos (sub_pos.mpr hx) (sub_pos.mpr h)]

theorem light_enrichment (n : ModelAssumptions Bool) (h : n.sat false < n.sat true)
    (hx : 0 < n.x true) (hz : n.x true < 1) : n.x true < n.y true := by
  have hp := bubble_pressure_strictMono h hz
  simp only [bubblePressure, one_mul, sub_self, zero_mul, add_zero] at hp
  change bubblePressure _ _ (n.x true) < n.sat true at hp
  rw [← binary_bubble_pressure n] at hp
  apply (mul_lt_mul_iff_left₀ n.pressure_pos).mp
  rw [← component_balance n]
  exact mul_lt_mul_of_pos_left hp hx

variable {A B t : ℝ → ℝ} {P x : ℝ}

theorem bubble_pressure_temperature_strictMono (ha : StrictMono A) (hb : StrictMono B)
    (hx : x ∈ Set.Icc 0 1) : StrictMono (fun u => bubblePressure (A u) (B u) x) := by
  intro u v huv
  change x * A u + (1-x)*B u < x*A v + (1-x)*B v
  rcases eq_or_lt_of_le hx.1 with h | h
  · simp [← h, hb huv]
  · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left (ha huv) h)
      (mul_le_mul_of_nonneg_left (hb huv).le (sub_nonneg.mpr hx.2))

theorem bubble_temperature_unique (ha : StrictMono A) (hb : StrictMono B)
    (hx : x ∈ Set.Icc 0 1) {u v : ℝ} (hu : bubblePressure (A u) (B u) x = P)
    (hv : bubblePressure (A v) (B v) x = P) : u = v :=
  (bubble_pressure_temperature_strictMono ha hb hx).injective (hu.trans hv.symm)

theorem bubble_temperature_strictAntiOn (ha : StrictMono A) (hb : StrictMono B)
    (hab : ∀ u, B u < A u)
    (root : ∀ z ∈ Set.Icc (0 : ℝ) 1, bubblePressure (A (t z)) (B (t z)) z = P) :
    StrictAntiOn t (Set.Icc 0 1) := by
  intro z hz w hw hzw
  by_contra! h
  have hc := bubble_pressure_strictMono (hab (t z)) hzw
  have ht := (bubble_pressure_temperature_strictMono ha hb hw).monotone h
  change bubblePressure _ _ w ≤ bubblePressure _ _ w at ht
  rw [root z hz] at hc
  rw [root w hw] at ht
  exact (not_lt_of_ge ht) hc

theorem bubble_temperature_heavy_strictMonoOn (ha : StrictMono A) (hb : StrictMono B)
    (hab : ∀ u, B u < A u)
    (root : ∀ z ∈ Set.Icc (0 : ℝ) 1, bubblePressure (A (t z)) (B (t z)) z = P) :
    StrictMonoOn (fun w => t (1-w)) (Set.Icc 0 1) := by
  intro z hz w hw h
  apply bubble_temperature_strictAntiOn ha hb hab root
  · exact ⟨sub_nonneg.mpr hw.2, sub_le_self _ hw.1⟩
  · exact ⟨sub_nonneg.mpr hz.2, sub_le_self _ hz.1⟩
  · linarith

/-- At the dew root the arithmetic bubble pressure is at least the harmonic
dew pressure. The difference after clearing denominators is a weighted square. -/
theorem dew_pressure_le_bubble_pressure {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hx : x ∈ Set.Icc 0 1) (dew : x * P / a + (1 - x) * P / b = 1) :
    P ≤ bubblePressure a b x := by
  field_simp [ha.ne', hb.ne'] at dew
  have hd : 0 < x*b + (1-x)*a := by
    rcases eq_or_lt_of_le hx.1 with h | h
    · simpa [← h] using ha
    · exact add_pos_of_pos_of_nonneg (mul_pos h hb) (mul_nonneg (sub_nonneg.mpr hx.2) ha.le)
  apply (mul_le_mul_iff_left₀ hd).mp
  unfold bubblePressure
  nlinarith only [dew, mul_nonneg (mul_nonneg hx.1 (sub_nonneg.mpr hx.2)) (sq_nonneg (a-b))]

theorem bubble_temperature_le_dew_temperature {u v : ℝ} (ha : StrictMono A) (hb : StrictMono B)
    (hAv : 0 < A v) (hBv : 0 < B v) (hx : x ∈ Set.Icc 0 1)
    (bubble : bubblePressure (A u) (B u) x = P)
    (dew : x * P / A v + (1 - x) * P / B v = 1) : u ≤ v := by
  apply (bubble_pressure_temperature_strictMono ha hb hx).le_iff_le.mp
  change bubblePressure _ _ x ≤ bubblePressure _ _ x
  rw [bubble]
  exact dew_pressure_le_bubble_pressure hAv hBv hx dew

end
end ChemPaperLib.ChemicalEngineering.BubbleDewPoint
