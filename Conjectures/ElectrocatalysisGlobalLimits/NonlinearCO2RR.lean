/-
Copyright (c) 2026 Keqin Hu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Nonlinear bimolecular CO2RR(C1/C2)/HER microkinetics.

Frozen 5-species mass-action network with 7 elementary/effective steps on a
single site type, closed-form unique positive steady state, tight chi-controlled
C2/C1 selectivity bounds with strictly positive-rate epsilon tightness, and the
nonlinear dimerization elasticity identity with a convex-hull potential
sensitivity envelope built on `ChemPaperLib.Electrochemistry.ButlerVolmer`.
-/
import ChemPaperLib.Electrochemistry.ButlerVolmer
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

namespace Conjectures.ElectrocatalysisGlobalLimits

open ChemPaperLib.Electrochemistry

noncomputable section

/-! ## §1. The 5-species mass-action network and its 5-dimensional vector field -/

/-- Positive rate structure of the shared-site CO2RR(C1/C2)/HER network.

Species: vacancy `*`, `*H`, `*CO`, `*CHO`, monodentate `*OCCOH`.
Steps: Volmer, Heyrovsky (both reversible), two-electron CO2 activation
(reversible), C1 hydrogenation, C1 desorption, proton-coupled bimolecular
C-C dimerization, C2 desorption (the last four irreversible). -/
structure CO2RRHERRates where
  /-- Volmer forward rate constant. -/
  kVp : ℝ
  /-- Volmer reverse rate constant. -/
  kVm : ℝ
  /-- Heyrovsky forward rate constant. -/
  kHp : ℝ
  /-- Heyrovsky reverse rate constant. -/
  kHm : ℝ
  /-- CO2 activation forward rate constant (absorbs bulk CO2 activity). -/
  kAp : ℝ
  /-- CO2 activation reverse rate constant. -/
  kAm : ℝ
  /-- C1 hydrogenation `*CO -> *CHO`. -/
  k1 : ℝ
  /-- C1 desorption. -/
  k1d : ℝ
  /-- Bimolecular C-C dimerization `2 *CO -> *OCCOH + *`. -/
  k2 : ℝ
  /-- C2 desorption. -/
  k2d : ℝ
  kVp_pos : 0 < kVp
  kVm_pos : 0 < kVm
  kHp_pos : 0 < kHp
  kHm_pos : 0 < kHm
  kAp_pos : 0 < kAp
  kAm_pos : 0 < kAm
  k1_pos : 0 < k1
  k1d_pos : 0 < k1d
  k2_pos : 0 < k2
  k2d_pos : 0 < k2d

/-- The explicitly frozen 5-dimensional mass-action vector field.
Order of components: vacancy, `*H`, `*CO`, `*CHO`, `*OCCOH`. -/
def co2rrVF (r : CO2RRHERRates) (s h c y z : ℝ) : ℝ × ℝ × ℝ × ℝ × ℝ :=
  (-(r.kVp + r.kHm + r.kAp) * s + (r.kVm + r.kHp) * h + r.kAm * c + r.k1d * y
      + r.k2 * c ^ 2 + r.k2d * z,
    (r.kVp + r.kHm) * s - (r.kVm + r.kHp) * h,
    r.kAp * s - (r.kAm + r.k1) * c - 2 * r.k2 * c ^ 2,
    r.k1 * c - r.k1d * y,
    r.k2 * c ^ 2 - r.k2d * z)

/-- Site conservation: the five components of the vector field sum to zero identically. -/
theorem co2rrVF_sum_eq_zero (r : CO2RRHERRates) (s h c y z : ℝ) :
    (co2rrVF r s h c y z).1 + (co2rrVF r s h c y z).2.1
        + (co2rrVF r s h c y z).2.2.1 + (co2rrVF r s h c y z).2.2.2.1
        + (co2rrVF r s h c y z).2.2.2.2 = 0 := by
  simp only [co2rrVF]
  ring

namespace CO2RRHERRates

variable (r : CO2RRHERRates)

/-- Effective HER coverage ratio `(kVp + kHm)/(kVm + kHp)`. -/
def rH : ℝ := (r.kVp + r.kHm) / (r.kVm + r.kHp)

/-- The HER coverage enhancement factor `1 + r_H`. -/
def onePlusRH : ℝ := 1 + r.rH

/-- Linear coefficient of the reduced quadratic for `θ_CO`. -/
def Q1 : ℝ := (1 + r.rH) * ((r.kAm + r.k1) / r.kAp) + 1 + r.k1 / r.k1d

/-- Quadratic coefficient of the reduced quadratic for `θ_CO`. -/
def Q2 : ℝ := (1 + r.rH) * ((2 * r.k2) / r.kAp) + r.k2 / r.k2d

/-- Closed-form positive `*CO` coverage. -/
def steadyCO : ℝ := 2 / (r.Q1 + Real.sqrt (r.Q1 ^ 2 + 4 * r.Q2))

/-- Closed-form positive vacancy coverage. -/
def steadyVac : ℝ := ((r.kAm + r.k1) * r.steadyCO + 2 * r.k2 * r.steadyCO ^ 2) / r.kAp

/-- Closed-form positive `*H` coverage. -/
def steadyH : ℝ := r.rH * r.steadyVac

/-- Closed-form positive `*CHO` coverage. -/
def steadyCHO : ℝ := (r.k1 / r.k1d) * r.steadyCO

/-- Closed-form positive monodentate `*OCCOH` coverage. -/
def steadyOCCOH : ℝ := (r.k2 / r.k2d) * r.steadyCO ^ 2

/-- C1 carbon flux `k1 * θ_CO`. -/
def fluxC1 : ℝ := r.k1 * r.steadyCO

/-- C2 carbon flux `k2 * θ_CO^2`. -/
def fluxC2 : ℝ := r.k2 * r.steadyCO ^ 2

/-- Branching ratio `J_C2 / J_C1`. -/
def branchRatio : ℝ := r.fluxC2 / r.fluxC1

/-- Carbon selectivity fraction entering the C2 channel. -/
def carbonSelectivityC2 : ℝ := (2 * r.fluxC2) / (r.fluxC1 + 2 * r.fluxC2)

/-- Dimensionless bimolecular dimerization competition number `chi`. -/
def chi : ℝ := (r.k2 / r.k1 ^ 2) * (r.kAp / (1 + r.rH))

end CO2RRHERRates

namespace CO2RRHERRates

variable (r : CO2RRHERRates)

theorem rH_pos : 0 < r.rH := by
  simp only [CO2RRHERRates.rH]
  exact div_pos (by linarith [r.kVp_pos, r.kHm_pos]) (by linarith [r.kVm_pos, r.kHp_pos])

theorem onePlusRH_pos : 0 < r.onePlusRH := by
  simp only [CO2RRHERRates.onePlusRH]
  linarith [r.rH_pos]

theorem Q1_gt_one : 1 < r.Q1 := by
  have hA : 0 < r.kAm + r.k1 := by linarith [r.kAm_pos, r.k1_pos]
  have h1 : 0 < (1 + r.rH) * ((r.kAm + r.k1) / r.kAp) :=
    mul_pos r.onePlusRH_pos (div_pos hA r.kAp_pos)
  have h2 : 0 < r.k1 / r.k1d := div_pos r.k1_pos r.k1d_pos
  simp only [CO2RRHERRates.Q1]
  linarith

theorem Q1_pos : 0 < r.Q1 := by linarith [r.Q1_gt_one]

theorem Q2_pos : 0 < r.Q2 := by
  have h1 : 0 < (1 + r.rH) * ((2 * r.k2) / r.kAp) :=
    mul_pos r.onePlusRH_pos (div_pos (by linarith [r.k2_pos]) r.kAp_pos)
  have h2 : 0 < r.k2 / r.k2d := div_pos r.k2_pos r.k2d_pos
  simp only [CO2RRHERRates.Q2]
  linarith

theorem sqrt_arg_nonneg : 0 ≤ r.Q1 ^ 2 + 4 * r.Q2 := by
  have := r.Q2_pos
  nlinarith [sq_nonneg r.Q1]

theorem steadyCO_denom_pos : 0 < r.Q1 + Real.sqrt (r.Q1 ^ 2 + 4 * r.Q2) := by
  have h1 := r.Q1_pos
  have h2 := Real.sqrt_nonneg (r.Q1 ^ 2 + 4 * r.Q2)
  linarith

theorem steadyCO_pos : 0 < r.steadyCO := by
  simp only [CO2RRHERRates.steadyCO]
  exact div_pos two_pos r.steadyCO_denom_pos

/-- The reduced quadratic `Q2 θ_CO^2 + Q1 θ_CO = 1` holds exactly at `steadyCO`. -/
theorem steadyCO_quadratic : r.Q2 * r.steadyCO ^ 2 + r.Q1 * r.steadyCO = 1 := by
  set d := Real.sqrt (r.Q1 ^ 2 + 4 * r.Q2) with hdd
  have hd : d ^ 2 = r.Q1 ^ 2 + 4 * r.Q2 := Real.sq_sqrt r.sqrt_arg_nonneg
  have hden : 0 < r.Q1 + d := r.steadyCO_denom_pos
  have hne : r.Q1 + d ≠ 0 := ne_of_gt hden
  have hne2 : (r.Q1 + d) ^ 2 ≠ 0 := pow_ne_zero 2 hne
  have hkey : (r.Q1 + d) ^ 2 = 4 * r.Q2 + 2 * r.Q1 ^ 2 + 2 * r.Q1 * d := by
    rw [add_sq, hd]; ring
  have hsc : r.steadyCO = 2 / (r.Q1 + d) := by
    simp only [CO2RRHERRates.steadyCO, hdd]
  rw [hsc, div_pow]
  field_simp
  linarith [hkey]

theorem steadyVac_pos : 0 < r.steadyVac := by
  have hA : 0 < r.kAm + r.k1 := by linarith [r.kAm_pos, r.k1_pos]
  have h1 : 0 < (r.kAm + r.k1) * r.steadyCO := mul_pos hA r.steadyCO_pos
  have hcs : 0 < r.steadyCO ^ 2 := pow_pos r.steadyCO_pos 2
  have h2 : 0 < 2 * r.k2 * r.steadyCO ^ 2 := by nlinarith [r.k2_pos]
  simp only [CO2RRHERRates.steadyVac]
  exact div_pos (by linarith) r.kAp_pos

theorem steadyH_pos : 0 < r.steadyH := by
  simp only [CO2RRHERRates.steadyH]
  exact mul_pos r.rH_pos r.steadyVac_pos

theorem steadyCHO_pos : 0 < r.steadyCHO := by
  simp only [CO2RRHERRates.steadyCHO]
  exact mul_pos (div_pos r.k1_pos r.k1d_pos) r.steadyCO_pos

theorem steadyOCCOH_pos : 0 < r.steadyOCCOH := by
  have h : 0 < r.steadyCO ^ 2 := pow_pos r.steadyCO_pos 2
  simp only [CO2RRHERRates.steadyOCCOH]
  exact mul_pos (div_pos r.k2_pos r.k2d_pos) h

/-! ### Componentwise steady-state equations -/

theorem steady_Fh :
    (r.kVp + r.kHm) * r.steadyVac - (r.kVm + r.kHp) * r.steadyH = 0 := by
  have hne : r.kVm + r.kHp ≠ 0 := by linarith [r.kVm_pos, r.kHp_pos]
  simp only [CO2RRHERRates.steadyH, CO2RRHERRates.rH]
  field_simp
  ring

theorem steady_Fy : r.k1 * r.steadyCO - r.k1d * r.steadyCHO = 0 := by
  have hne : r.k1d ≠ 0 := ne_of_gt r.k1d_pos
  simp only [CO2RRHERRates.steadyCHO]
  field_simp
  ring

theorem steady_Fz : r.k2 * r.steadyCO ^ 2 - r.k2d * r.steadyOCCOH = 0 := by
  have hne : r.k2d ≠ 0 := ne_of_gt r.k2d_pos
  simp only [CO2RRHERRates.steadyOCCOH]
  field_simp
  ring

theorem steady_Fc :
    r.kAp * r.steadyVac - (r.kAm + r.k1) * r.steadyCO - 2 * r.k2 * r.steadyCO ^ 2 = 0 := by
  have hne : r.kAp ≠ 0 := ne_of_gt r.kAp_pos
  simp only [CO2RRHERRates.steadyVac]
  field_simp
  ring

theorem steady_Fs :
    -(r.kVp + r.kHm + r.kAp) * r.steadyVac + (r.kVm + r.kHp) * r.steadyH
        + r.kAm * r.steadyCO + r.k1d * r.steadyCHO + r.k2 * r.steadyCO ^ 2
        + r.k2d * r.steadyOCCOH = 0 := by
  have hFh := r.steady_Fh
  have hFc := r.steady_Fc
  have hFy := r.steady_Fy
  have hFz := r.steady_Fz
  linarith

/-- The closed-form steady state is a genuine steady state of the 5-dimensional field. -/
theorem steady_state_eq :
    co2rrVF r r.steadyVac r.steadyH r.steadyCO r.steadyCHO r.steadyOCCOH = (0, 0, 0, 0, 0) := by
  have hFs := r.steady_Fs
  have hFh := r.steady_Fh
  have hFc := r.steady_Fc
  have hFy := r.steady_Fy
  have hFz := r.steady_Fz
  simp only [co2rrVF]
  exact Prod.ext hFs (Prod.ext hFh (Prod.ext hFc (Prod.ext hFy hFz)))

/-- The closed-form steady state lies in the interior `Δ_+^4` (all components positive). -/
theorem steady_state_pos :
    0 < r.steadyVac ∧ 0 < r.steadyH ∧ 0 < r.steadyCO ∧ 0 < r.steadyCHO
      ∧ 0 < r.steadyOCCOH :=
  ⟨r.steadyVac_pos, r.steadyH_pos, r.steadyCO_pos, r.steadyCHO_pos, r.steadyOCCOH_pos⟩

/-- The closed-form steady state has unit total coverage. -/
theorem steady_sum_one :
    r.steadyVac + r.steadyH + r.steadyCO + r.steadyCHO + r.steadyOCCOH = 1 := by
  have hq := r.steadyCO_quadratic
  have hne : r.kAp ≠ 0 := ne_of_gt r.kAp_pos
  have hne1 : r.k1d ≠ 0 := ne_of_gt r.k1d_pos
  have hne2 : r.k2d ≠ 0 := ne_of_gt r.k2d_pos
  have hne3 : r.kVm + r.kHp ≠ 0 := by linarith [r.kVm_pos, r.kHp_pos]
  simp only [CO2RRHERRates.steadyVac, CO2RRHERRates.steadyH, CO2RRHERRates.rH,
    CO2RRHERRates.steadyCHO, CO2RRHERRates.steadyOCCOH, CO2RRHERRates.Q1,
    CO2RRHERRates.Q2] at hq ⊢
  field_simp at hq ⊢
  nlinarith [hq]

/-! ### Uniqueness of the nonnegative steady state -/

/-- A strictly positive-coefficient quadratic has at most one nonnegative root. -/
theorem eq_of_quadratic_eq_one {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (h1 : a * c ^ 2 + b * c = 1) (h2 : a * d ^ 2 + b * d = 1) : c = d := by
  have hprod : (c - d) * (a * (c + d) + b) = 0 := by nlinarith [h1, h2]
  have hpos : 0 < a * (c + d) + b := by nlinarith [ha, hb, hc, hd]
  rcases mul_eq_zero.mp hprod with h | h
  · linarith
  · linarith

/-- Any nonnegative steady state with unit total coverage equals the closed-form one. -/
theorem eq_steady_of_steady {s h c y z : ℝ} (_hs : 0 ≤ s) (_hh : 0 ≤ h) (hc : 0 ≤ c)
    (_hy : 0 ≤ y) (_hz : 0 ≤ z) (hsum : s + h + c + y + z = 1)
    (hVF : co2rrVF r s h c y z = (0, 0, 0, 0, 0)) :
    (s, h, c, y, z) = (r.steadyVac, r.steadyH, r.steadyCO, r.steadyCHO, r.steadyOCCOH) := by
  simp only [co2rrVF, Prod.mk.injEq] at hVF
  obtain ⟨hFs, hFh, hFc, hFy, hFz⟩ := hVF
  have hD : r.kVm + r.kHp ≠ 0 := by linarith [r.kVm_pos, r.kHp_pos]
  have hA : r.kAp ≠ 0 := ne_of_gt r.kAp_pos
  have h1d : r.k1d ≠ 0 := ne_of_gt r.k1d_pos
  have h2d : r.k2d ≠ 0 := ne_of_gt r.k2d_pos
  -- `*H` in terms of the vacancy coverage
  have hh' : h = r.rH * s := by
    have hEq : (r.kVm + r.kHp) * h = (r.kVp + r.kHm) * s := by linarith
    simp only [CO2RRHERRates.rH]
    rw [div_mul_eq_mul_div, eq_div_iff hD]
    linarith
  -- `*CHO` in terms of the `*CO` coverage
  have hy' : y = (r.k1 / r.k1d) * c := by
    have hEq : r.k1d * y = r.k1 * c := by linarith
    rw [div_mul_eq_mul_div, eq_div_iff h1d]
    linarith
  -- `*OCCOH` in terms of the `*CO` coverage
  have hz' : z = (r.k2 / r.k2d) * c ^ 2 := by
    have hEq : r.k2d * z = r.k2 * c ^ 2 := by linarith
    rw [div_mul_eq_mul_div, eq_div_iff h2d]
    linarith
  -- vacancy coverage in terms of the `*CO` coverage
  have hs' : s = ((r.kAm + r.k1) * c + 2 * r.k2 * c ^ 2) / r.kAp := by
    have hEq : r.kAp * s = (r.kAm + r.k1) * c + 2 * r.k2 * c ^ 2 := by linarith
    rw [eq_div_iff hA]
    linarith
  -- the `*CO` coverage satisfies the reduced quadratic
  have hquad : r.Q2 * c ^ 2 + r.Q1 * c = 1 := by
    rw [hh', hy', hz', hs'] at hsum
    simp only [CO2RRHERRates.Q1, CO2RRHERRates.Q2, CO2RRHERRates.rH] at hsum ⊢
    field_simp at hsum ⊢
    nlinarith [hsum]
  have hcstar : c = r.steadyCO :=
    eq_of_quadratic_eq_one r.Q2_pos r.Q1_pos hc (le_of_lt r.steadyCO_pos) hquad
      r.steadyCO_quadratic
  subst hcstar
  have hsval : s = r.steadyVac := by
    rw [hs']
    simp only [CO2RRHERRates.steadyVac]
  have hhval : h = r.steadyH := by
    rw [hh', hsval]
    simp only [CO2RRHERRates.steadyH]
  have hyval : y = r.steadyCHO := by
    rw [hy']
    simp only [CO2RRHERRates.steadyCHO]
  have hzval : z = r.steadyOCCOH := by
    rw [hz']
    simp only [CO2RRHERRates.steadyOCCOH]
  rw [hsval, hhval, hyval, hzval]

end CO2RRHERRates

/-- **Theorem 3A.** The 5-species mass-action system has a unique positive steady state
in the interior of the simplex `Δ^4`; the closed form is strictly positive, sums to one,
satisfies the exact reduced quadratic `Q2 θ_CO^2 + Q1 θ_CO = 1`, satisfies all five
steady-state equations, and is the unique nonnegative steady state with unit coverage. -/
theorem co2rr_unique_positive_steady_state (r : CO2RRHERRates) :
    (0 < r.steadyVac ∧ 0 < r.steadyH ∧ 0 < r.steadyCO ∧ 0 < r.steadyCHO
        ∧ 0 < r.steadyOCCOH) ∧
      (r.steadyVac + r.steadyH + r.steadyCO + r.steadyCHO + r.steadyOCCOH = 1) ∧
      (r.Q2 * r.steadyCO ^ 2 + r.Q1 * r.steadyCO = 1) ∧
      co2rrVF r r.steadyVac r.steadyH r.steadyCO r.steadyCHO r.steadyOCCOH = (0, 0, 0, 0, 0) ∧
      (∀ s h c y z : ℝ, 0 ≤ s → 0 ≤ h → 0 ≤ c → 0 ≤ y → 0 ≤ z →
        s + h + c + y + z = 1 → co2rrVF r s h c y z = (0, 0, 0, 0, 0) →
        (s, h, c, y, z) =
          (r.steadyVac, r.steadyH, r.steadyCO, r.steadyCHO, r.steadyOCCOH)) :=
  ⟨r.steady_state_pos, r.steady_sum_one, r.steadyCO_quadratic, r.steady_state_eq,
    fun _ _ _ _ _ hs hh hc hy hz hsum hVF =>
      r.eq_steady_of_steady hs hh hc hy hz hsum hVF⟩

end

end Conjectures.ElectrocatalysisGlobalLimits

namespace Conjectures.ElectrocatalysisGlobalLimits

open ChemPaperLib.Electrochemistry

noncomputable section

/-! ## §2. Theorem 3B: chi-controlled tight C2/C1 selectivity bounds -/

namespace CO2RRHERRates

variable (r : CO2RRHERRates)

/-- The `*CO` coverage is strictly below one. -/
theorem steadyCO_lt_one : r.steadyCO < 1 := by
  have hsum := r.steady_sum_one
  have h1 := r.steadyVac_pos
  have h2 := r.steadyH_pos
  have h3 := r.steadyCHO_pos
  have h4 := r.steadyOCCOH_pos
  linarith

/-- The branching ratio in reduced form `k2 θ_CO / k1`. -/
theorem branchRatio_eq : r.branchRatio = r.k2 * r.steadyCO / r.k1 := by
  have hc : r.steadyCO ≠ 0 := ne_of_gt r.steadyCO_pos
  have hk : r.k1 ≠ 0 := ne_of_gt r.k1_pos
  simp only [CO2RRHERRates.branchRatio, CO2RRHERRates.fluxC1, CO2RRHERRates.fluxC2]
  field_simp

theorem branchRatio_pos : 0 < r.branchRatio := by
  rw [r.branchRatio_eq]
  exact div_pos (mul_pos r.k2_pos r.steadyCO_pos) r.k1_pos

theorem chi_pos : 0 < r.chi := by
  have h1 : 0 < r.k2 / r.k1 ^ 2 := div_pos r.k2_pos (pow_pos r.k1_pos 2)
  have h2 : 0 < r.kAp / (1 + r.rH) := div_pos r.kAp_pos r.onePlusRH_pos
  simp only [CO2RRHERRates.chi]
  exact mul_pos h1 h2

/-- The strictly positive slack left over by the reduced quadratic. -/
def slack : ℝ :=
  (1 + r.rH) * r.kAm * r.steadyCO / r.kAp + r.steadyCO + (r.k1 / r.k1d) * r.steadyCO
    + (r.k2 / r.k2d) * r.steadyCO ^ 2

theorem slack_pos : 0 < r.slack := by
  have h1 : 0 < (1 + r.rH) * r.kAm * r.steadyCO / r.kAp :=
    div_pos (mul_pos (mul_pos r.onePlusRH_pos r.kAm_pos) r.steadyCO_pos) r.kAp_pos
  have h2 : 0 < (r.k1 / r.k1d) * r.steadyCO :=
    mul_pos (div_pos r.k1_pos r.k1d_pos) r.steadyCO_pos
  have h3 : 0 < (r.k2 / r.k2d) * r.steadyCO ^ 2 :=
    mul_pos (div_pos r.k2_pos r.k2d_pos) (pow_pos r.steadyCO_pos 2)
  have h0 := r.steadyCO_pos
  simp only [CO2RRHERRates.slack]
  linarith

/-- Carbon flux captured by the C1/C2 channels, normalised by `chi`. -/
def Ccap : ℝ := (1 + r.rH) * r.steadyCO * (r.k1 + 2 * r.k2 * r.steadyCO) / r.kAp

/-- The branching ratio equals `chi` times the captured carbon fraction. -/
theorem chi_mul_Ccap : r.chi * r.Ccap = r.branchRatio + 2 * r.branchRatio ^ 2 := by
  have hc : r.steadyCO ≠ 0 := ne_of_gt r.steadyCO_pos
  have hk1 : r.k1 ≠ 0 := ne_of_gt r.k1_pos
  have hkA : r.kAp ≠ 0 := ne_of_gt r.kAp_pos
  have h1r : 1 + r.rH ≠ 0 := ne_of_gt r.onePlusRH_pos
  rw [r.branchRatio_eq]
  simp only [CO2RRHERRates.chi, CO2RRHERRates.Ccap]
  field_simp

/-- The reduced quadratic rewritten with the captured carbon fraction. -/
theorem Ccap_add_slack : r.Ccap + r.slack = 1 := by
  have hq := r.steadyCO_quadratic
  have hA : r.kAp ≠ 0 := ne_of_gt r.kAp_pos
  have h1d : r.k1d ≠ 0 := ne_of_gt r.k1d_pos
  have h2d : r.k2d ≠ 0 := ne_of_gt r.k2d_pos
  simp only [CO2RRHERRates.Ccap, CO2RRHERRates.slack, CO2RRHERRates.Q1,
    CO2RRHERRates.Q2] at hq ⊢
  field_simp at hq ⊢
  nlinarith [hq]

/-- The competition-number deficit is exactly `chi` times the positive quadratic slack. -/
theorem chi_sub_branchRatio :
    r.chi - r.branchRatio - 2 * r.branchRatio ^ 2 = r.chi * r.slack := by
  have hU := r.Ccap_add_slack
  have ha := r.chi_mul_Ccap
  have hC : r.Ccap = 1 - r.slack := by linarith
  calc r.chi - r.branchRatio - 2 * r.branchRatio ^ 2
      = r.chi - (r.branchRatio + 2 * r.branchRatio ^ 2) := by ring
    _ = r.chi - r.chi * r.Ccap := by rw [ha]
    _ = r.chi * (1 - r.Ccap) := by ring
    _ = r.chi * r.slack := by rw [hC]; ring

/-- `R + 2 R^2 < chi` is equivalent to the positive-root bound `R < (sqrt(1+8 chi) - 1)/4`. -/
theorem branchRatio_lt_sqrt_root :
    r.branchRatio < (Real.sqrt (1 + 8 * r.chi) - 1) / 4 := by
  set d := Real.sqrt (1 + 8 * r.chi) with hdd
  have hd2 : d ^ 2 = 1 + 8 * r.chi := Real.sq_sqrt (by linarith [r.chi_pos])
  have hdnn : 0 ≤ d := Real.sqrt_nonneg _
  have ha : 2 * ((d - 1) / 4) ^ 2 + (d - 1) / 4 = r.chi := by
    rw [show (2 * ((d - 1) / 4) ^ 2 + (d - 1) / 4) = (d - 1) * (d + 1) / 8 by ring]
    rw [show (d - 1) * (d + 1) = d ^ 2 - 1 by ring, hd2]
    ring
  have hd1 : 1 ≤ d := by nlinarith [hd2, hdnn, r.chi_pos]
  have hann : 0 ≤ (d - 1) / 4 := by linarith
  have hkey : r.branchRatio + 2 * r.branchRatio ^ 2 < r.chi := by
    have hsub := r.chi_sub_branchRatio
    have hsp := r.slack_pos
    have hcp := r.chi_pos
    have hprod : 0 < r.chi * r.slack := mul_pos hcp hsp
    linarith
  have hfac :
      2 * r.branchRatio ^ 2 + r.branchRatio - (2 * ((d - 1) / 4) ^ 2 + (d - 1) / 4) =
        (r.branchRatio - (d - 1) / 4) * (2 * (r.branchRatio + (d - 1) / 4) + 1) := by
    ring
  have hpos : 0 < 2 * (r.branchRatio + (d - 1) / 4) + 1 := by
    have := le_of_lt r.branchRatio_pos
    linarith
  have hneg : (r.branchRatio - (d - 1) / 4) * (2 * (r.branchRatio + (d - 1) / 4) + 1) < 0 := by
    rw [← hfac]
    linarith [hkey, ha]
  rcases mul_neg_iff.mp hneg with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · linarith
  · linarith

/-- The two closed forms of the tight selectivity bound coincide. -/
theorem chi_bound_eq :
    (2 * r.chi) / (1 + Real.sqrt (1 + 8 * r.chi)) =
      (Real.sqrt (1 + 8 * r.chi) - 1) / 4 := by
  set d := Real.sqrt (1 + 8 * r.chi) with hdd
  have hd2 : d ^ 2 = 1 + 8 * r.chi := Real.sq_sqrt (by linarith [r.chi_pos])
  have hdne : 1 + d ≠ 0 := by
    have := Real.sqrt_nonneg (1 + 8 * r.chi)
    linarith
  field_simp
  nlinarith [hd2]

theorem branchRatio_lt_k2_div_k1 : r.branchRatio < r.k2 / r.k1 := by
  rw [r.branchRatio_eq, div_lt_div_iff_of_pos_right r.k1_pos]
  simpa using mul_lt_mul_of_pos_left r.steadyCO_lt_one r.k2_pos

/-- Carbon selectivity as a function of the branching ratio. -/
theorem carbonSelectivityC2_eq :
    r.carbonSelectivityC2 = 2 * r.branchRatio / (1 + 2 * r.branchRatio) := by
  have hc : r.steadyCO ≠ 0 := ne_of_gt r.steadyCO_pos
  have hk1 : r.k1 ≠ 0 := ne_of_gt r.k1_pos
  have hk2 : r.k2 ≠ 0 := ne_of_gt r.k2_pos
  simp only [CO2RRHERRates.carbonSelectivityC2, CO2RRHERRates.branchRatio,
    CO2RRHERRates.fluxC1, CO2RRHERRates.fluxC2]
  field_simp

theorem carbonSelectivityC2_pos : 0 < r.carbonSelectivityC2 := by
  rw [r.carbonSelectivityC2_eq]
  have hR := r.branchRatio_pos
  exact div_pos (by linarith) (by linarith)

theorem carbonSelectivityC2_lt_one : r.carbonSelectivityC2 < 1 := by
  rw [r.carbonSelectivityC2_eq, div_lt_one (by linarith [r.branchRatio_pos])]
  linarith [r.branchRatio_pos]

end CO2RRHERRates

/-- The elementary square-root bound `sqrt (1 + x) ≤ 1 + x / 2` for `x ≥ 0`. -/
theorem sqrt_one_add_le (x : ℝ) (hx : 0 ≤ x) : Real.sqrt (1 + x) ≤ 1 + x / 2 := by
  rw [Real.sqrt_le_iff]
  exact ⟨by linarith, by nlinarith [sq_nonneg x]⟩

/-- The strictly positive-rate parameter family used to prove `epsilon`-tightness:
`kVp = kHp = 2`, `kVm = kHm = 1` (so `r_H = 1`), `kAp = 2`, `kAm = 1`,
`k1 = k1d = M`, `k2 = k2d = χ₀ M^2`. -/
def co2rrEpsRates (χ₀ M : ℝ) (hχ₀ : 0 < χ₀) (hM : 0 < M) : CO2RRHERRates where
  kVp := 2
  kVm := 1
  kHp := 2
  kHm := 1
  kAp := 2
  kAm := 1
  k1 := M
  k1d := M
  k2 := χ₀ * M ^ 2
  k2d := χ₀ * M ^ 2
  kVp_pos := two_pos
  kVm_pos := one_pos
  kHp_pos := two_pos
  kHm_pos := one_pos
  kAp_pos := two_pos
  kAm_pos := one_pos
  k1_pos := hM
  k1d_pos := hM
  k2_pos := mul_pos hχ₀ (pow_pos hM 2)
  k2d_pos := mul_pos hχ₀ (pow_pos hM 2)

theorem co2rrEpsRates_chi (χ₀ M : ℝ) (hχ₀ : 0 < χ₀) (hM : 0 < M) :
    (co2rrEpsRates χ₀ M hχ₀ hM).chi = χ₀ := by
  have hM0 : M ≠ 0 := ne_of_gt hM
  simp only [co2rrEpsRates, CO2RRHERRates.chi, CO2RRHERRates.rH]
  field_simp
  ring

theorem co2rrEpsRates_Q1 (χ₀ M : ℝ) (hχ₀ : 0 < χ₀) (hM : 0 < M) :
    (co2rrEpsRates χ₀ M hχ₀ hM).Q1 = M + 3 := by
  have hM0 : M ≠ 0 := ne_of_gt hM
  simp only [co2rrEpsRates, CO2RRHERRates.Q1, CO2RRHERRates.rH]
  field_simp
  ring

theorem co2rrEpsRates_Q2 (χ₀ M : ℝ) (hχ₀ : 0 < χ₀) (hM : 0 < M) :
    (co2rrEpsRates χ₀ M hχ₀ hM).Q2 = 2 * χ₀ * M ^ 2 + 1 := by
  have hM0 : M ≠ 0 := ne_of_gt hM
  have hχ0 : χ₀ ≠ 0 := ne_of_gt hχ₀
  simp only [co2rrEpsRates, CO2RRHERRates.Q2, CO2RRHERRates.rH]
  field_simp
  ring

theorem co2rrEpsRates_branchRatio (χ₀ M : ℝ) (hχ₀ : 0 < χ₀) (hM : 0 < M) :
    (co2rrEpsRates χ₀ M hχ₀ hM).branchRatio =
      2 * χ₀ * M / (M + 3 + Real.sqrt ((M + 3) ^ 2 + 8 * χ₀ * M ^ 2 + 4)) := by
  have hM0 : M ≠ 0 := ne_of_gt hM
  have hc : (co2rrEpsRates χ₀ M hχ₀ hM).steadyCO ≠ 0 :=
    ne_of_gt (co2rrEpsRates χ₀ M hχ₀ hM).steadyCO_pos
  have h1 := co2rrEpsRates_Q1 χ₀ M hχ₀ hM
  have h2 := co2rrEpsRates_Q2 χ₀ M hχ₀ hM
  have hsc : (co2rrEpsRates χ₀ M hχ₀ hM).steadyCO
      = 2 / (M + 3 + Real.sqrt ((M + 3) ^ 2 + 8 * χ₀ * M ^ 2 + 4)) := by
    simp only [CO2RRHERRates.steadyCO]
    rw [h1, h2]
    rw [show (M + 3) ^ 2 + 4 * (2 * χ₀ * M ^ 2 + 1)
        = (M + 3) ^ 2 + 8 * χ₀ * M ^ 2 + 4 by ring]
  rw [(co2rrEpsRates χ₀ M hχ₀ hM).branchRatio_eq, hsc]
  simp only [co2rrEpsRates]
  field_simp

/-- **Theorem 3B (bounds).** The branching ratio `R = J_C2/J_C1` obeys the tight
`chi`-controlled bounds `R + 2 R^2 < chi`, `R < 2 chi/(1 + sqrt(1 + 8 chi))`,
`R < (sqrt(1+8 chi) - 1)/4` and `R < k2/k1`. -/
theorem co2rr_selectivity_upper_bound (r : CO2RRHERRates) :
    r.branchRatio + 2 * r.branchRatio ^ 2 < r.chi ∧
      r.branchRatio < (2 * r.chi) / (1 + Real.sqrt (1 + 8 * r.chi)) ∧
      r.branchRatio < (Real.sqrt (1 + 8 * r.chi) - 1) / 4 ∧
      r.branchRatio < r.k2 / r.k1 := by
  have hsub := r.chi_sub_branchRatio
  have hsp := r.slack_pos
  have hcp := r.chi_pos
  have hprod : 0 < r.chi * r.slack := mul_pos hcp hsp
  have h1 : r.branchRatio + 2 * r.branchRatio ^ 2 < r.chi := by linarith
  have h3 := r.branchRatio_lt_sqrt_root
  have h2 : r.branchRatio < (2 * r.chi) / (1 + Real.sqrt (1 + 8 * r.chi)) := by
    rw [r.chi_bound_eq]
    exact h3
  exact ⟨h1, h2, h3, r.branchRatio_lt_k2_div_k1⟩

/-- **Theorem 3B (carbon selectivity).** The C2 carbon fraction is bounded by
`1 - 2/(1 + sqrt(1 + 8 chi))`. -/
theorem co2rr_carbon_selectivity_bound (r : CO2RRHERRates) :
    r.carbonSelectivityC2 < 1 - 2 / (1 + Real.sqrt (1 + 8 * r.chi)) := by
  set d := Real.sqrt (1 + 8 * r.chi) with hdd
  have hd2 : d ^ 2 = 1 + 8 * r.chi := Real.sq_sqrt (by linarith [r.chi_pos])
  have hdnn : 0 ≤ d := Real.sqrt_nonneg _
  have hR := r.branchRatio_lt_sqrt_root
  have hRnn : 0 ≤ r.branchRatio := le_of_lt r.branchRatio_pos
  have hR4 : 4 * r.branchRatio < d - 1 := by linarith
  have hdpos : 0 < 1 + d := by linarith
  rw [r.carbonSelectivityC2_eq]
  rw [show 1 - 2 / (1 + d) = (d - 1) / (1 + d) by
    field_simp
    ring]
  rw [div_lt_div_iff₀ (by linarith) hdpos]
  linarith

/-- **Theorem 3B (strictly positive-rate epsilon tightness).** For every `χ₀ > 0` and
`ε ∈ (0,1)` there are strictly positive rates with `chi = χ₀` whose branching ratio
exceeds `(1 - ε)` times the tight bound `2 χ₀/(1 + sqrt(1 + 8 χ₀))`. -/
theorem co2rr_selectivity_eps_tight (χ₀ : ℝ) (hχ₀ : 0 < χ₀) (ε : ℝ)
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ r : CO2RRHERRates, r.chi = χ₀ ∧
      r.branchRatio > (1 - ε) * ((2 * χ₀) / (1 + Real.sqrt (1 + 8 * χ₀))) := by
  set d := Real.sqrt (1 + 8 * χ₀) with hdd
  have hd2 : d ^ 2 = 1 + 8 * χ₀ := Real.sq_sqrt (by linarith)
  have hdnn : 0 ≤ d := Real.sqrt_nonneg _
  have hdpos : 0 < d := by nlinarith [hd2]
  set K := 3 + 19 / (2 * d) with hKK
  have hKpos : 0 < K := by rw [hKK]; positivity
  have hdenpos : 0 < ε * (1 + d) := by nlinarith [hε.1, hdpos]
  set M := max 1 ((1 - ε) * K / (ε * (1 + d)) + 1) with hMM
  have hM1 : 1 ≤ M := le_max_left (1 : ℝ) _
  have hMpos : 0 < M := by linarith
  have hMbig : (1 - ε) * K / (ε * (1 + d)) < M := by
    have hle : (1 - ε) * K / (ε * (1 + d)) + 1 ≤ M := le_max_right (1 : ℝ) _
    linarith
  have hprod : (1 - ε) * K < M * (ε * (1 + d)) := by
    rw [div_lt_iff₀ hdenpos] at hMbig
    linarith
  refine ⟨co2rrEpsRates χ₀ M hχ₀ hMpos, co2rrEpsRates_chi χ₀ M hχ₀ hMpos, ?_⟩
  rw [co2rrEpsRates_branchRatio χ₀ M hχ₀ hMpos]
  have hB : (M + 3) ^ 2 + 8 * χ₀ * M ^ 2 + 4 = d ^ 2 * M ^ 2 + (6 * M + 13) := by
    rw [hd2]; ring
  have hC : 6 * M + 13 ≤ 19 * M := by nlinarith [hM1]
  have hdM : 0 < d * M := mul_pos hdpos hMpos
  have hsq : Real.sqrt (d ^ 2 * M ^ 2 + (6 * M + 13)) ≤ d * M + 19 / (2 * d) := by
    have hx : 0 ≤ (6 * M + 13) / (d ^ 2 * M ^ 2) := by positivity
    have hfac : d ^ 2 * M ^ 2 + (6 * M + 13)
        = d ^ 2 * M ^ 2 * (1 + (6 * M + 13) / (d ^ 2 * M ^ 2)) := by
      have hdM2 : d ^ 2 * M ^ 2 ≠ 0 := by positivity
      field_simp
    have hsq_dM : Real.sqrt (d ^ 2 * M ^ 2) = d * M := by
      rw [show d ^ 2 * M ^ 2 = (d * M) ^ 2 by ring]
      exact Real.sqrt_sq (le_of_lt hdM)
    have hstep :
        Real.sqrt (d ^ 2 * M ^ 2 + (6 * M + 13)) ≤ d * M + (6 * M + 13) / (2 * (d * M)) := by
      rw [hfac, Real.sqrt_mul (by positivity), hsq_dM]
      calc d * M * Real.sqrt (1 + (6 * M + 13) / (d ^ 2 * M ^ 2))
          ≤ d * M * (1 + (6 * M + 13) / (d ^ 2 * M ^ 2) / 2) := by
            have hle := sqrt_one_add_le ((6 * M + 13) / (d ^ 2 * M ^ 2)) hx
            nlinarith [hdM]
        _ = d * M + (6 * M + 13) / (2 * (d * M)) := by
            have hdM2 : d * M ≠ 0 := ne_of_gt hdM
            field_simp
    refine le_trans hstep ?_
    have hpos : 0 < 2 * (d * M) := by positivity
    have hdiv : (6 * M + 13) / (2 * (d * M)) ≤ 19 * M / (2 * (d * M)) := by
      rw [div_le_div_iff_of_pos_right hpos]
      exact hC
    calc d * M + (6 * M + 13) / (2 * (d * M)) ≤ d * M + 19 * M / (2 * (d * M)) := by
          linarith
      _ = d * M + 19 / (2 * d) := by
          have hdM2 : d * M ≠ 0 := ne_of_gt hdM
          field_simp
  have hsqrt_bound : Real.sqrt ((M + 3) ^ 2 + 8 * χ₀ * M ^ 2 + 4) ≤ d * M + 19 / (2 * d) := by
    rw [hB]
    exact hsq
  have hden_le : M + 3 + Real.sqrt ((M + 3) ^ 2 + 8 * χ₀ * M ^ 2 + 4) ≤ (1 + d) * M + K := by
    rw [hKK]
    linarith [hsqrt_bound]
  have hden1 : 0 < M + 3 + Real.sqrt ((M + 3) ^ 2 + 8 * χ₀ * M ^ 2 + 4) := by
    have hnn := Real.sqrt_nonneg ((M + 3) ^ 2 + 8 * χ₀ * M ^ 2 + 4)
    linarith
  have hden2 : 0 < (1 + d) * M + K := by
    rw [hKK]
    have : 0 < (1 + d) * M := by nlinarith [hdpos, hMpos]
    have h2 : 0 < 19 / (2 * d) := by positivity
    linarith
  have hmono : 2 * χ₀ * M / ((1 + d) * M + K)
      ≤ 2 * χ₀ * M / (M + 3 + Real.sqrt ((M + 3) ^ 2 + 8 * χ₀ * M ^ 2 + 4)) :=
    div_le_div_of_nonneg_left (by positivity) hden1 hden_le
  have hstrict : (1 - ε) * ((2 * χ₀) / (1 + d)) < 2 * χ₀ * M / ((1 + d) * M + K) := by
    have hlin : 0 < 1 + d := by linarith
    rw [show (1 - ε) * ((2 * χ₀) / (1 + d)) = 2 * χ₀ * (1 - ε) / (1 + d) by
      field_simp]
    rw [div_lt_div_iff₀ hlin hden2]
    nlinarith [hprod, hχ₀, hdpos, hε.1, hε.2]
  linarith

end

/-! ## §3. Theorem 3C: nonlinear dimerization elasticity and potential sensitivity -/

noncomputable section

/-- Butler–Volmer parameter structure of the 5-species CO2RR/HER network, built exactly on
`ChemPaperLib.Electrochemistry.bvForward` and `bvReverse`. The two-electron CO2 activation step
uses effective forward exponent `αA ∈ [0,1]` (`= 2 · (αA/2)`), i.e. single-step symmetry factor
`αA/2` with total charge `2f`. -/
structure CO2RRBVParams where
  kV0p : ℝ
  kV0m : ℝ
  kH0p : ℝ
  kH0m : ℝ
  kA0p : ℝ
  kA0m : ℝ
  k10 : ℝ
  k1d0 : ℝ
  k20 : ℝ
  k2d0 : ℝ
  kV0p_pos : 0 < kV0p
  kV0m_pos : 0 < kV0m
  kH0p_pos : 0 < kH0p
  kH0m_pos : 0 < kH0m
  kA0p_pos : 0 < kA0p
  kA0m_pos : 0 < kA0m
  k10_pos : 0 < k10
  k1d0_pos : 0 < k1d0
  k20_pos : 0 < k20
  k2d0_pos : 0 < k2d0
  /-- Volmer transfer coefficient. -/
  αV : ℝ
  /-- Heyrovsky transfer coefficient. -/
  αH : ℝ
  /-- Effective two-electron CO2 activation forward exponent. -/
  αA : ℝ
  /-- C1 hydrogenation transfer coefficient. -/
  α1 : ℝ
  /-- C1 desorption transfer coefficient. -/
  α1d : ℝ
  /-- C2 dimerization transfer coefficient. -/
  α2 : ℝ
  /-- C2 desorption transfer coefficient. -/
  α2d : ℝ
  αV_mem : αV ∈ Set.Icc (0 : ℝ) 1
  αH_mem : αH ∈ Set.Icc (0 : ℝ) 1
  αA_mem : αA ∈ Set.Icc (0 : ℝ) 1
  α1_mem : α1 ∈ Set.Icc (0 : ℝ) 1
  α1d_mem : α1d ∈ Set.Icc (0 : ℝ) 1
  α2_mem : α2 ∈ Set.Icc (0 : ℝ) 1
  α2d_mem : α2d ∈ Set.Icc (0 : ℝ) 1
  /-- Positive potential scale `F/(RT) > 0`. -/
  f : ℝ
  f_pos : 0 < f

namespace CO2RRBVParams

variable (p : CO2RRBVParams)

/-- Volmer forward rate at overpotential `η`. -/
def kVp (η : ℝ) : ℝ := bvForward p.kV0p p.αV p.f η
/-- Volmer reverse rate at overpotential `η`. -/
def kVm (η : ℝ) : ℝ := bvReverse p.kV0m p.αV p.f η
/-- Heyrovsky forward rate at overpotential `η`. -/
def kHp (η : ℝ) : ℝ := bvForward p.kH0p p.αH p.f η
/-- Heyrovsky reverse rate at overpotential `η`. -/
def kHm (η : ℝ) : ℝ := bvReverse p.kH0m p.αH p.f η
/-- Two-electron CO2 activation forward rate at overpotential `η`. -/
def kAp (η : ℝ) : ℝ := bvForward p.kA0p (p.αA / 2) (2 * p.f) η
/-- Two-electron CO2 activation reverse rate at overpotential `η`. -/
def kAm (η : ℝ) : ℝ := bvReverse p.kA0m (p.αA / 2) (2 * p.f) η
/-- C1 hydrogenation rate at overpotential `η`. -/
def k1 (η : ℝ) : ℝ := bvForward p.k10 p.α1 p.f η
/-- C1 desorption rate at overpotential `η`. -/
def k1d (η : ℝ) : ℝ := bvForward p.k1d0 p.α1d p.f η
/-- C2 dimerization rate at overpotential `η`. -/
def k2 (η : ℝ) : ℝ := bvForward p.k20 p.α2 p.f η
/-- C2 desorption rate at overpotential `η`. -/
def k2d (η : ℝ) : ℝ := bvForward p.k2d0 p.α2d p.f η

/-- The mass-action rate structure at overpotential `η`. -/
def ratesAt (η : ℝ) : CO2RRHERRates where
  kVp := p.kVp η
  kVm := p.kVm η
  kHp := p.kHp η
  kHm := p.kHm η
  kAp := p.kAp η
  kAm := p.kAm η
  k1 := p.k1 η
  k1d := p.k1d η
  k2 := p.k2 η
  k2d := p.k2d η
  kVp_pos := bvForward_pos p.kV0p_pos p.αV p.f η
  kVm_pos := bvReverse_pos p.kV0m_pos p.αV p.f η
  kHp_pos := bvForward_pos p.kH0p_pos p.αH p.f η
  kHm_pos := bvReverse_pos p.kH0m_pos p.αH p.f η
  kAp_pos := bvForward_pos p.kA0p_pos (p.αA / 2) (2 * p.f) η
  kAm_pos := bvReverse_pos p.kA0m_pos (p.αA / 2) (2 * p.f) η
  k1_pos := bvForward_pos p.k10_pos p.α1 p.f η
  k1d_pos := bvForward_pos p.k1d0_pos p.α1d p.f η
  k2_pos := bvForward_pos p.k20_pos p.α2 p.f η
  k2d_pos := bvForward_pos p.k2d0_pos p.α2d p.f η

/-- The nonlinear dimerization elasticity weight `γ_nl = Q2 θ_CO^2`. -/
def gammaNL (η : ℝ) : ℝ := (p.ratesAt η).Q2 * (p.ratesAt η).steadyCO ^ 2

/-- `γ_nl` lies strictly between zero and one. -/
theorem gammaNL_mem (η : ℝ) : p.gammaNL η ∈ Set.Ioo (0 : ℝ) 1 := by
  have hq := (p.ratesAt η).steadyCO_quadratic
  have hQ1 := (p.ratesAt η).Q1_pos
  have hQ2 := (p.ratesAt η).Q2_pos
  have hc := (p.ratesAt η).steadyCO_pos
  have hA : 0 < (p.ratesAt η).Q1 * (p.ratesAt η).steadyCO := mul_pos hQ1 hc
  have hB : 0 < (p.ratesAt η).Q2 * (p.ratesAt η).steadyCO ^ 2 :=
    mul_pos hQ2 (pow_pos hc 2)
  constructor
  · simpa only [CO2RRBVParams.gammaNL] using hB
  · simpa only [CO2RRBVParams.gammaNL] using (by linarith : (p.ratesAt η).Q2 *
      (p.ratesAt η).steadyCO ^ 2 < 1)

end CO2RRBVParams

/-! ### Derivatives of the individual rate constants -/

/-- `d/dη bvForward k0 α f η = bvForward k0 α f η · (α f)`. -/
theorem hasDerivAt_bvForward_gen (k0 a f : ℝ) (η : ℝ) :
    HasDerivAt (fun t : ℝ => bvForward k0 a f t) (bvForward k0 a f η * (a * f)) η := by
  have hlin : HasDerivAt (fun t : ℝ => a * f * t) (a * f) η := by
    simpa only [mul_assoc, mul_one] using (hasDerivAt_id' (𝕜 := ℝ) η).const_mul (a * f)
  have hexp : HasDerivAt (fun t : ℝ => Real.exp (a * f * t))
      (Real.exp (a * f * η) * (a * f)) η := hlin.exp
  have h := hexp.const_mul k0
  simpa only [bvForward, mul_assoc] using h

/-- `d/dη bvReverse k0 α f η = bvReverse k0 α f η · (-(1 - α) f)`. -/
theorem hasDerivAt_bvReverse_gen (k0 a f : ℝ) (η : ℝ) :
    HasDerivAt (fun t : ℝ => bvReverse k0 a f t) (bvReverse k0 a f η * (-(1 - a) * f)) η := by
  have hlin : HasDerivAt (fun t : ℝ => (-(1 - a) * f) * t) (-(1 - a) * f) η := by
    simpa only [mul_assoc, mul_one] using (hasDerivAt_id' (𝕜 := ℝ) η).const_mul (-(1 - a) * f)
  have hexp : HasDerivAt (fun t : ℝ => Real.exp ((-(1 - a) * f) * t))
      (Real.exp ((-(1 - a) * f) * η) * (-(1 - a) * f)) η := hlin.exp
  have h := hexp.const_mul k0
  simpa only [bvReverse, mul_assoc] using h

namespace CO2RRBVParams

variable (p : CO2RRBVParams)

theorem hasDerivAt_kVp (η : ℝ) :
    HasDerivAt (fun t => p.kVp t) (p.kVp η * (p.αV * p.f)) η :=
  hasDerivAt_bvForward_gen p.kV0p p.αV p.f η

theorem hasDerivAt_kVm (η : ℝ) :
    HasDerivAt (fun t => p.kVm t) (p.kVm η * ((p.αV - 1) * p.f)) η := by
  have h := hasDerivAt_bvReverse_gen p.kV0m p.αV p.f η
  rw [show -(1 - p.αV) * p.f = (p.αV - 1) * p.f by ring] at h
  simpa only [CO2RRBVParams.kVm] using h

theorem hasDerivAt_kHp (η : ℝ) :
    HasDerivAt (fun t => p.kHp t) (p.kHp η * (p.αH * p.f)) η :=
  hasDerivAt_bvForward_gen p.kH0p p.αH p.f η

theorem hasDerivAt_kHm (η : ℝ) :
    HasDerivAt (fun t => p.kHm t) (p.kHm η * ((p.αH - 1) * p.f)) η := by
  have h := hasDerivAt_bvReverse_gen p.kH0m p.αH p.f η
  rw [show -(1 - p.αH) * p.f = (p.αH - 1) * p.f by ring] at h
  simpa only [CO2RRBVParams.kHm] using h

theorem hasDerivAt_kAp (η : ℝ) :
    HasDerivAt (fun t => p.kAp t) (p.kAp η * (p.αA * p.f)) η := by
  have h := hasDerivAt_bvForward_gen p.kA0p (p.αA / 2) (2 * p.f) η
  rw [show p.αA / 2 * (2 * p.f) = p.αA * p.f by ring] at h
  simpa only [CO2RRBVParams.kAp] using h

theorem hasDerivAt_kAm (η : ℝ) :
    HasDerivAt (fun t => p.kAm t) (p.kAm η * ((p.αA - 2) * p.f)) η := by
  have h := hasDerivAt_bvReverse_gen p.kA0m (p.αA / 2) (2 * p.f) η
  rw [show -(1 - p.αA / 2) * (2 * p.f) = (p.αA - 2) * p.f by ring] at h
  simpa only [CO2RRBVParams.kAm] using h

theorem hasDerivAt_k1 (η : ℝ) :
    HasDerivAt (fun t => p.k1 t) (p.k1 η * (p.α1 * p.f)) η :=
  hasDerivAt_bvForward_gen p.k10 p.α1 p.f η

theorem hasDerivAt_k1d (η : ℝ) :
    HasDerivAt (fun t => p.k1d t) (p.k1d η * (p.α1d * p.f)) η :=
  hasDerivAt_bvForward_gen p.k1d0 p.α1d p.f η

theorem hasDerivAt_k2 (η : ℝ) :
    HasDerivAt (fun t => p.k2 t) (p.k2 η * (p.α2 * p.f)) η :=
  hasDerivAt_bvForward_gen p.k20 p.α2 p.f η

theorem hasDerivAt_k2d (η : ℝ) :
    HasDerivAt (fun t => p.k2d t) (p.k2d η * (p.α2d * p.f)) η :=
  hasDerivAt_bvForward_gen p.k2d0 p.α2d p.f η

/-! ### The HER coverage ratio and its sensitivity -/

variable (p : CO2RRBVParams)

/-- Numerator `k_V^+ + k_H^-` of the effective HER coverage ratio. -/
def Nn (η : ℝ) : ℝ := p.kVp η + p.kHm η

/-- Denominator `k_V^- + k_H^+` of the effective HER coverage ratio. -/
def Dd (η : ℝ) : ℝ := p.kVm η + p.kHp η

/-- Sum `Nn + Dd`. -/
def Ss (η : ℝ) : ℝ := p.Nn η + p.Dd η

theorem Nn_pos (η : ℝ) : 0 < p.Nn η := by
  have h1 := bvForward_pos p.kV0p_pos p.αV p.f η
  have h2 := bvReverse_pos p.kH0m_pos p.αH p.f η
  simp only [CO2RRBVParams.Nn, CO2RRBVParams.kVp, CO2RRBVParams.kHm]
  linarith

theorem Dd_pos (η : ℝ) : 0 < p.Dd η := by
  have h1 := bvReverse_pos p.kV0m_pos p.αV p.f η
  have h2 := bvForward_pos p.kH0p_pos p.αH p.f η
  simp only [CO2RRBVParams.Dd, CO2RRBVParams.kVm, CO2RRBVParams.kHp]
  linarith

theorem Ss_pos (η : ℝ) : 0 < p.Ss η := by
  have h1 := p.Nn_pos η
  have h2 := p.Dd_pos η
  simp only [CO2RRBVParams.Ss]
  linarith

/-- Dimensionless log-derivative `(1/f) d ln(Nn)/dη`. -/
def slopeN (η : ℝ) : ℝ := (p.kVp η * p.αV + p.kHm η * (p.αH - 1)) / p.Nn η

/-- Dimensionless log-derivative `(1/f) d ln(Dd)/dη`. -/
def slopeD (η : ℝ) : ℝ := (p.kVm η * (p.αV - 1) + p.kHp η * p.αH) / p.Dd η

/-- Dimensionless log-derivative `(1/f) d ln(Ss)/dη`. -/
def slopeS (η : ℝ) : ℝ := (p.slopeN η * p.Nn η + p.slopeD η * p.Dd η) / p.Ss η

theorem slopeN_mem (η : ℝ) : p.slopeN η ∈ Set.Icc (p.αH - 1) p.αV := by
  have h1 := bvForward_pos p.kV0p_pos p.αV p.f η
  have h2 := bvReverse_pos p.kH0m_pos p.αH p.f η
  have hV := p.αV_mem
  have hH := p.αH_mem
  have hN : 0 < p.kVp η + p.kHm η := by
    simp only [CO2RRBVParams.kVp, CO2RRBVParams.kHm]
    linarith
  constructor
  · have key : 0 ≤ p.kVp η * (p.αV - (p.αH - 1)) :=
      mul_nonneg h1.le (by linarith [hV.1, hH.2])
    simp only [CO2RRBVParams.slopeN, CO2RRBVParams.Nn]
    rw [le_div_iff₀ hN]
    nlinarith
  · have key : 0 ≤ p.kHm η * (p.αV - (p.αH - 1)) :=
      mul_nonneg h2.le (by linarith [hV.1, hH.2])
    simp only [CO2RRBVParams.slopeN, CO2RRBVParams.Nn]
    rw [div_le_iff₀ hN]
    nlinarith

theorem slopeD_mem (η : ℝ) : p.slopeD η ∈ Set.Icc (p.αV - 1) p.αH := by
  have h1 := bvReverse_pos p.kV0m_pos p.αV p.f η
  have h2 := bvForward_pos p.kH0p_pos p.αH p.f η
  have hV := p.αV_mem
  have hH := p.αH_mem
  have hD : 0 < p.kVm η + p.kHp η := by
    simp only [CO2RRBVParams.kVm, CO2RRBVParams.kHp]
    linarith
  constructor
  · have key : 0 ≤ p.kHp η * (p.αH - (p.αV - 1)) :=
      mul_nonneg h2.le (by linarith [hH.1, hV.2])
    simp only [CO2RRBVParams.slopeD, CO2RRBVParams.Dd]
    rw [le_div_iff₀ hD]
    nlinarith
  · have key : 0 ≤ p.kVm η * (p.αH - (p.αV - 1)) :=
      mul_nonneg h1.le (by linarith [hH.1, hV.2])
    simp only [CO2RRBVParams.slopeD, CO2RRBVParams.Dd]
    rw [div_le_iff₀ hD]
    nlinarith

theorem hasDerivAt_Nn (η : ℝ) :
    HasDerivAt (fun t => p.Nn t) (p.f * (p.slopeN η * p.Nn η)) η := by
  have hv := p.hasDerivAt_kVp η
  have hh := p.hasDerivAt_kHm η
  have hsum : HasDerivAt (fun t => p.kVp t + p.kHm t)
      (p.kVp η * (p.αV * p.f) + p.kHm η * ((p.αH - 1) * p.f)) η := hv.add hh
  have hl : HasDerivAt (fun t => p.Nn t)
      (p.kVp η * (p.αV * p.f) + p.kHm η * ((p.αH - 1) * p.f)) η := by
    simpa only [CO2RRBVParams.Nn] using hsum
  have hN0 : p.kVp η + p.kHm η ≠ 0 := by
    have hh' := p.Nn_pos η
    simp only [CO2RRBVParams.Nn] at hh'
    exact ne_of_gt hh'
  have hval : p.kVp η * (p.αV * p.f) + p.kHm η * ((p.αH - 1) * p.f)
      = p.f * (p.slopeN η * p.Nn η) := by
    simp only [CO2RRBVParams.slopeN, CO2RRBVParams.Nn]
    field_simp
  rw [hval] at hl
  exact hl

theorem hasDerivAt_Dd (η : ℝ) :
    HasDerivAt (fun t => p.Dd t) (p.f * (p.slopeD η * p.Dd η)) η := by
  have hv := p.hasDerivAt_kVm η
  have hh := p.hasDerivAt_kHp η
  have hsum : HasDerivAt (fun t => p.kVm t + p.kHp t)
      (p.kVm η * ((p.αV - 1) * p.f) + p.kHp η * (p.αH * p.f)) η := hv.add hh
  have hl : HasDerivAt (fun t => p.Dd t)
      (p.kVm η * ((p.αV - 1) * p.f) + p.kHp η * (p.αH * p.f)) η := by
    simpa only [CO2RRBVParams.Dd] using hsum
  have hD0 : p.kVm η + p.kHp η ≠ 0 := by
    have hh' := p.Dd_pos η
    simp only [CO2RRBVParams.Dd] at hh'
    exact ne_of_gt hh'
  have hval : p.kVm η * ((p.αV - 1) * p.f) + p.kHp η * (p.αH * p.f)
      = p.f * (p.slopeD η * p.Dd η) := by
    simp only [CO2RRBVParams.slopeD, CO2RRBVParams.Dd]
    field_simp
  rw [hval] at hl
  exact hl

theorem hasDerivAt_log_Nn (η : ℝ) :
    HasDerivAt (fun t => Real.log (p.Nn t)) (p.f * p.slopeN η) η := by
  have hN := p.hasDerivAt_Nn η
  have hpos : p.Nn η ≠ 0 := ne_of_gt (p.Nn_pos η)
  have hlog := hN.log hpos
  have hval : p.f * (p.slopeN η * p.Nn η) / p.Nn η = p.f * p.slopeN η := by
    field_simp
  rw [hval] at hlog
  exact hlog

theorem hasDerivAt_log_Dd (η : ℝ) :
    HasDerivAt (fun t => Real.log (p.Dd t)) (p.f * p.slopeD η) η := by
  have hD := p.hasDerivAt_Dd η
  have hpos : p.Dd η ≠ 0 := ne_of_gt (p.Dd_pos η)
  have hlog := hD.log hpos
  have hval : p.f * (p.slopeD η * p.Dd η) / p.Dd η = p.f * p.slopeD η := by
    field_simp
  rw [hval] at hlog
  exact hlog

theorem hasDerivAt_log_Ss (η : ℝ) :
    HasDerivAt (fun t => Real.log (p.Ss t)) (p.f * p.slopeS η) η := by
  have hN := p.hasDerivAt_Nn η
  have hD := p.hasDerivAt_Dd η
  have hsum := hN.add hD
  have hpos : p.Ss η ≠ 0 := ne_of_gt (p.Ss_pos η)
  have hlog : HasDerivAt (fun t => Real.log (p.Ss t))
      ((p.f * (p.slopeN η * p.Nn η) + p.f * (p.slopeD η * p.Dd η)) / p.Ss η) η := by
    simpa only [CO2RRBVParams.Ss, Pi.add_apply] using hsum.log hpos
  have hval : (p.f * (p.slopeN η * p.Nn η) + p.f * (p.slopeD η * p.Dd η)) / p.Ss η
      = p.f * p.slopeS η := by
    simp only [CO2RRBVParams.slopeS]
    field_simp
  rw [hval] at hlog
  exact hlog

theorem hasDerivAt_log_rH (η : ℝ) :
    HasDerivAt (fun t => Real.log ((p.ratesAt t).rH))
      (p.f * (p.slopeN η - p.slopeD η)) η := by
  have key : (fun t => Real.log ((p.ratesAt t).rH))
      = fun t => Real.log (p.Nn t) - Real.log (p.Dd t) := by
    funext t
    simp only [CO2RRBVParams.ratesAt, CO2RRHERRates.rH, CO2RRBVParams.Nn, CO2RRBVParams.Dd]
    exact Real.log_div (ne_of_gt (p.Nn_pos t)) (ne_of_gt (p.Dd_pos t))
  rw [key]
  have h := (p.hasDerivAt_log_Nn η).sub (p.hasDerivAt_log_Dd η)
  have hval : p.f * p.slopeN η - p.f * p.slopeD η = p.f * (p.slopeN η - p.slopeD η) := by
    ring
  rw [hval] at h
  exact h

theorem hasDerivAt_log_onePlusRH (η : ℝ) :
    HasDerivAt (fun t => Real.log (1 + (p.ratesAt t).rH))
      (p.f * ((p.slopeN η - p.slopeD η) * p.Nn η / p.Ss η)) η := by
  have key : (fun t => Real.log (1 + (p.ratesAt t).rH))
      = fun t => Real.log (p.Ss t) - Real.log (p.Dd t) := by
    funext t
    have h1 : 1 + (p.ratesAt t).rH = p.Ss t / p.Dd t := by
      have hD0 : p.kVm t + p.kHp t ≠ 0 := by
        have hh := p.Dd_pos t
        simp only [CO2RRBVParams.Dd] at hh
        exact ne_of_gt hh
      simp only [CO2RRBVParams.ratesAt, CO2RRHERRates.rH, CO2RRBVParams.Ss, CO2RRBVParams.Nn,
        CO2RRBVParams.Dd]
      field_simp
      ring
    rw [h1, Real.log_div (ne_of_gt (p.Ss_pos t)) (ne_of_gt (p.Dd_pos t))]
  rw [key]
  have h := (p.hasDerivAt_log_Ss η).sub (p.hasDerivAt_log_Dd η)
  have hS0 : p.Ss η ≠ 0 := ne_of_gt (p.Ss_pos η)
  have hval : p.f * p.slopeS η - p.f * p.slopeD η
      = p.f * ((p.slopeN η - p.slopeD η) * p.Nn η / p.Ss η) := by
    simp only [CO2RRBVParams.slopeS]
    field_simp
    simp only [CO2RRBVParams.Ss]
    ring
  rw [hval] at h
  exact h

end CO2RRBVParams

/-- **Theorem 3C (auxiliary HER sensitivity bounds).** The potential log-derivatives of the
effective HER coverage ratio and of `1 + r_H` are bounded by `±1` per unit `f η`, reflecting the
shared Volmer/Heyrovsky transfer coefficients. -/
theorem co2rr_her_log_deriv_bounds (p : CO2RRBVParams) (η : ℝ) :
    -1 ≤ (1 / p.f) * deriv (fun t => Real.log ((p.ratesAt t).rH)) η ∧
      (1 / p.f) * deriv (fun t => Real.log ((p.ratesAt t).rH)) η ≤ 1 ∧
      -1 ≤ (1 / p.f) * deriv (fun t => Real.log (1 + (p.ratesAt t).rH)) η ∧
      (1 / p.f) * deriv (fun t => Real.log (1 + (p.ratesAt t).rH)) η ≤ 1 := by
  have h1 := p.hasDerivAt_log_rH η
  have h2 := p.hasDerivAt_log_onePlusRH η
  have d1 : deriv (fun t => Real.log ((p.ratesAt t).rH)) η
      = p.f * (p.slopeN η - p.slopeD η) := h1.deriv
  have d2 : deriv (fun t => Real.log (1 + (p.ratesAt t).rH)) η
      = p.f * ((p.slopeN η - p.slopeD η) * p.Nn η / p.Ss η) := h2.deriv
  have hN := p.slopeN_mem η
  have hD := p.slopeD_mem η
  have hSpos : 0 < p.Ss η := p.Ss_pos η
  have hNpos : 0 ≤ p.Nn η := (p.Nn_pos η).le
  have hratio0 : 0 ≤ p.Nn η / p.Ss η := div_nonneg hNpos hSpos.le
  have hratio1 : p.Nn η / p.Ss η ≤ 1 := by
    rw [div_le_one hSpos]
    simp only [CO2RRBVParams.Ss]
    linarith [(p.Dd_pos η)]
  rw [d1, d2]
  have e1 : (1 / p.f) * (p.f * (p.slopeN η - p.slopeD η)) = p.slopeN η - p.slopeD η := by
    have hf : p.f ≠ 0 := ne_of_gt p.f_pos
    field_simp
  have e2 : (1 / p.f) * (p.f * ((p.slopeN η - p.slopeD η) * p.Nn η / p.Ss η))
      = (p.slopeN η - p.slopeD η) * (p.Nn η / p.Ss η) := by
    have hf : p.f ≠ 0 := ne_of_gt p.f_pos
    field_simp
  rw [e1, e2]
  have hd : -1 ≤ p.slopeN η - p.slopeD η ∧ p.slopeN η - p.slopeD η ≤ 1 := by
    constructor <;> linarith [hN.1, hN.2, hD.1, hD.2]
  have hq : (p.slopeN η - p.slopeD η) * (p.Nn η / p.Ss η) ≤ 1 := by
    nlinarith [hd.2, hd.1, hratio0, hratio1]
  have hq2 : -1 ≤ (p.slopeN η - p.slopeD η) * (p.Nn η / p.Ss η) := by
    nlinarith [hd.1, hratio0, hratio1]
  exact ⟨hd.1, hd.2, hq2, hq⟩

/-! ### Rate-constant positivity at the parameter level -/

namespace CO2RRBVParams

variable (p : CO2RRBVParams)

theorem kVp_pos (η : ℝ) : 0 < p.kVp η := bvForward_pos p.kV0p_pos p.αV p.f η
theorem kVm_pos (η : ℝ) : 0 < p.kVm η := bvReverse_pos p.kV0m_pos p.αV p.f η
theorem kHp_pos (η : ℝ) : 0 < p.kHp η := bvForward_pos p.kH0p_pos p.αH p.f η
theorem kHm_pos (η : ℝ) : 0 < p.kHm η := bvReverse_pos p.kH0m_pos p.αH p.f η
theorem kAp_pos (η : ℝ) : 0 < p.kAp η := bvForward_pos p.kA0p_pos (p.αA / 2) (2 * p.f) η
theorem kAm_pos (η : ℝ) : 0 < p.kAm η := bvReverse_pos p.kA0m_pos (p.αA / 2) (2 * p.f) η
theorem k1_pos (η : ℝ) : 0 < p.k1 η := bvForward_pos p.k10_pos p.α1 p.f η
theorem k1d_pos (η : ℝ) : 0 < p.k1d η := bvForward_pos p.k1d0_pos p.α1d p.f η
theorem k2_pos (η : ℝ) : 0 < p.k2 η := bvForward_pos p.k20_pos p.α2 p.f η
theorem k2d_pos (η : ℝ) : 0 < p.k2d η := bvForward_pos p.k2d0_pos p.α2d p.f η

/-- `(1/f) d ln(1 + r_H)/dη`. -/
def slope1r (η : ℝ) : ℝ := (p.slopeN η - p.slopeD η) * p.Nn η / p.Ss η

/-- `k_Am + k_1`. -/
def Am1 (η : ℝ) : ℝ := p.kAm η + p.k1 η

/-- `(1/f) d ln(k_Am + k_1)/dη`. -/
def slopeAm1 (η : ℝ) : ℝ := (p.kAm η * (p.αA - 2) + p.k1 η * p.α1) / p.Am1 η

theorem slope1r_mem (η : ℝ) : p.slope1r η ∈ Set.Icc (-1) 1 := by
  have hN := p.slopeN_mem η
  have hD := p.slopeD_mem η
  have hSpos : 0 < p.Ss η := p.Ss_pos η
  have hNpos : 0 ≤ p.Nn η := (p.Nn_pos η).le
  have hr0 : 0 ≤ p.Nn η / p.Ss η := div_nonneg hNpos hSpos.le
  have hr1 : p.Nn η / p.Ss η ≤ 1 := by
    rw [div_le_one hSpos]
    simp only [CO2RRBVParams.Ss]
    linarith [(p.Dd_pos η)]
  have hd : -1 ≤ p.slopeN η - p.slopeD η ∧ p.slopeN η - p.slopeD η ≤ 1 := by
    constructor <;> linarith [hN.1, hN.2, hD.1, hD.2]
  simp only [CO2RRBVParams.slope1r]
  constructor
  · rw [mul_div_assoc]
    have hlow : (-1) * (p.Nn η / p.Ss η) ≤ (p.slopeN η - p.slopeD η) * (p.Nn η / p.Ss η) :=
      mul_le_mul_of_nonneg_right hd.1 hr0
    have hone : -1 ≤ (-1) * (p.Nn η / p.Ss η) := by nlinarith [hr1]
    linarith
  · rw [mul_div_assoc]
    have hup : (p.slopeN η - p.slopeD η) * (p.Nn η / p.Ss η) ≤ 1 * (p.Nn η / p.Ss η) :=
      mul_le_mul_of_nonneg_right hd.2 hr0
    linarith [hr1]

theorem Am1_pos (η : ℝ) : 0 < p.Am1 η := by
  have h1 := p.kAm_pos η
  have h2 := p.k1_pos η
  simp only [CO2RRBVParams.Am1]
  linarith

theorem slopeAm1_mem (η : ℝ) : p.slopeAm1 η ∈ Set.Icc (p.αA - 2) p.α1 := by
  have h1 := p.kAm_pos η
  have h2 := p.k1_pos η
  have hA := p.αA_mem
  have h1m := p.α1_mem
  have hApos : 0 < p.kAm η + p.k1 η := by linarith
  constructor
  · have key : 0 ≤ p.kAm η * (p.α1 - (p.αA - 2)) :=
      mul_nonneg h1.le (by linarith [h1m.1, hA.2])
    simp only [CO2RRBVParams.slopeAm1, CO2RRBVParams.Am1]
    rw [le_div_iff₀ hApos]
    nlinarith
  · have key : 0 ≤ p.k1 η * (p.α1 - (p.αA - 2)) :=
      mul_nonneg h2.le (by linarith [h1m.1, hA.2])
    simp only [CO2RRBVParams.slopeAm1, CO2RRBVParams.Am1]
    rw [div_le_iff₀ hApos]
    nlinarith

theorem hasDerivAt_Am1 (η : ℝ) :
    HasDerivAt (fun t => p.Am1 t) (p.f * (p.slopeAm1 η * p.Am1 η)) η := by
  have hv := p.hasDerivAt_kAm η
  have hh := p.hasDerivAt_k1 η
  have hsum : HasDerivAt (fun t => p.kAm t + p.k1 t)
      (p.kAm η * ((p.αA - 2) * p.f) + p.k1 η * (p.α1 * p.f)) η := hv.add hh
  have hl : HasDerivAt (fun t => p.Am1 t)
      (p.kAm η * ((p.αA - 2) * p.f) + p.k1 η * (p.α1 * p.f)) η := by
    simpa only [CO2RRBVParams.Am1] using hsum
  have hA0 : p.kAm η + p.k1 η ≠ 0 := by
    have hh' := p.Am1_pos η
    simp only [CO2RRBVParams.Am1] at hh'
    exact ne_of_gt hh'
  have hval : p.kAm η * ((p.αA - 2) * p.f) + p.k1 η * (p.α1 * p.f)
      = p.f * (p.slopeAm1 η * p.Am1 η) := by
    simp only [CO2RRBVParams.slopeAm1, CO2RRBVParams.Am1]
    field_simp
  rw [hval] at hl
  exact hl

theorem hasDerivAt_rH (η : ℝ) :
    HasDerivAt (fun t => (p.ratesAt t).rH)
      ((p.ratesAt η).rH * (p.f * (p.slopeN η - p.slopeD η))) η := by
  have hN := p.hasDerivAt_Nn η
  have hD := p.hasDerivAt_Dd η
  have hDne : p.Dd η ≠ 0 := ne_of_gt (p.Dd_pos η)
  have hq := hN.div hD hDne
  have hfun : (fun t => (p.ratesAt t).rH) = fun t => p.Nn t / p.Dd t := by
    funext t
    simp only [CO2RRBVParams.ratesAt, CO2RRHERRates.rH, CO2RRBVParams.Nn, CO2RRBVParams.Dd]
  rw [hfun]
  convert hq using 1
  have hN0 : p.kVp η + p.kHm η ≠ 0 := by
    have h := p.Nn_pos η
    simp only [CO2RRBVParams.Nn] at h
    exact ne_of_gt h
  have hD0 : p.kVm η + p.kHp η ≠ 0 := by
    have h := p.Dd_pos η
    simp only [CO2RRBVParams.Dd] at h
    exact ne_of_gt h
  simp only [CO2RRBVParams.slopeN, CO2RRBVParams.slopeD, CO2RRBVParams.Nn, CO2RRBVParams.Dd,
    CO2RRBVParams.ratesAt, CO2RRHERRates.rH]
  field_simp

end CO2RRBVParams

/-! ### Reduction-coefficient slopes -/

/-- If `g` is positive everywhere and `log g` has derivative `g'`, then `g` has derivative
`g η * g'` (chain rule for `exp ∘ log = id`). -/
theorem hasDerivAt_of_forall_pos_log {g : ℝ → ℝ} {g' η : ℝ} (hpos : ∀ t, 0 < g t)
    (h : HasDerivAt (fun t => Real.log (g t)) g' η) : HasDerivAt g (g η * g') η := by
  have h2 : HasDerivAt (fun t => Real.exp (Real.log (g t))) (Real.exp (Real.log (g η)) * g') η :=
    h.exp
  have hfun : (fun t => Real.exp (Real.log (g t))) = g := by
    funext t
    exact Real.exp_log (hpos t)
  rw [hfun, Real.exp_log (hpos η)] at h2
  exact h2

namespace CO2RRBVParams

variable (p : CO2RRBVParams)

/-- The first (HER-coupled) summand of `Q1`: `(1 + r_H)(k_Am + k_1)/k_A^+`. -/
def T1 (η : ℝ) : ℝ := (1 + (p.ratesAt η).rH) * p.Am1 η / p.kAp η

/-- `(1/f) d ln T1/dη`. -/
def slopeT1 (η : ℝ) : ℝ := p.slope1r η + p.slopeAm1 η - p.αA

/-- The third (desorption) summand of `Q1`: `k_1/k_1d`. -/
def T3 (η : ℝ) : ℝ := p.k1 η / p.k1d η

/-- `(1/f) d ln T3/dη`. -/
def slopeT3 (_η : ℝ) : ℝ := p.α1 - p.α1d

/-- The first (HER-coupled) summand of `Q2`: `(1 + r_H)(2 k_2)/k_A^+`. -/
def U1 (η : ℝ) : ℝ := (1 + (p.ratesAt η).rH) * (2 * p.k2 η) / p.kAp η

/-- `(1/f) d ln U1/dη`. -/
def slopeU1 (η : ℝ) : ℝ := p.slope1r η + p.α2 - p.αA

/-- The second (desorption) summand of `Q2`: `k_2/k_2d`. -/
def U2 (η : ℝ) : ℝ := p.k2 η / p.k2d η

/-- `(1/f) d ln U2/dη`. -/
def slopeU2 (_η : ℝ) : ℝ := p.α2 - p.α2d

/-- `(1/f) d ln Q1/dη`. -/
def slopeQ1 (η : ℝ) : ℝ := (p.T1 η * p.slopeT1 η + p.T3 η * p.slopeT3 η) / (p.ratesAt η).Q1

/-- `(1/f) d ln Q2/dη`. -/
def slopeQ2 (η : ℝ) : ℝ := (p.U1 η * p.slopeU1 η + p.U2 η * p.slopeU2 η) / (p.ratesAt η).Q2

theorem T1_pos (η : ℝ) : 0 < p.T1 η := by
  have hA := p.Am1_pos η
  have hu : 0 < 1 + (p.ratesAt η).rH := by
    have := (p.ratesAt η).rH_pos
    linarith
  have hk := p.kAp_pos η
  simp only [CO2RRBVParams.T1]
  positivity

theorem T3_pos (η : ℝ) : 0 < p.T3 η := by
  have h1 := p.k1_pos η
  have h2 := p.k1d_pos η
  simp only [CO2RRBVParams.T3]
  positivity

theorem U1_pos (η : ℝ) : 0 < p.U1 η := by
  have hk := p.k2_pos η
  have hu : 0 < 1 + (p.ratesAt η).rH := by
    have := (p.ratesAt η).rH_pos
    linarith
  have hkA := p.kAp_pos η
  simp only [CO2RRBVParams.U1]
  positivity

theorem U2_pos (η : ℝ) : 0 < p.U2 η := by
  have h1 := p.k2_pos η
  have h2 := p.k2d_pos η
  simp only [CO2RRBVParams.U2]
  positivity

theorem Q1_eq (η : ℝ) : (p.ratesAt η).Q1 = p.T1 η + 1 + p.T3 η := by
  have hkAp0 : p.kAp η ≠ 0 := ne_of_gt (p.kAp_pos η)
  have hk1d0 : p.k1d η ≠ 0 := ne_of_gt (p.k1d_pos η)
  simp only [CO2RRHERRates.Q1, CO2RRBVParams.T1, CO2RRBVParams.Am1, CO2RRBVParams.T3,
    CO2RRBVParams.ratesAt]
  field_simp

theorem Q2_eq (η : ℝ) : (p.ratesAt η).Q2 = p.U1 η + p.U2 η := by
  have hkAp0 : p.kAp η ≠ 0 := ne_of_gt (p.kAp_pos η)
  have hk2d0 : p.k2d η ≠ 0 := ne_of_gt (p.k2d_pos η)
  simp only [CO2RRHERRates.Q2, CO2RRBVParams.U1, CO2RRBVParams.U2, CO2RRBVParams.ratesAt]
  field_simp

/-! #### Log-derivatives of the individual rate constants -/

theorem hasDerivAt_log_kAp (η : ℝ) :
    HasDerivAt (fun t => Real.log (p.kAp t)) (p.αA * p.f) η := by
  have h := (p.hasDerivAt_kAp η).log (ne_of_gt (p.kAp_pos η))
  have hkApne : p.kAp η ≠ 0 := ne_of_gt (p.kAp_pos η)
  have hval : p.kAp η * (p.αA * p.f) / p.kAp η = p.αA * p.f := by field_simp
  rwa [hval] at h

theorem hasDerivAt_log_k1 (η : ℝ) :
    HasDerivAt (fun t => Real.log (p.k1 t)) (p.α1 * p.f) η := by
  have h := (p.hasDerivAt_k1 η).log (ne_of_gt (p.k1_pos η))
  have hk1ne : p.k1 η ≠ 0 := ne_of_gt (p.k1_pos η)
  have hval : p.k1 η * (p.α1 * p.f) / p.k1 η = p.α1 * p.f := by field_simp
  rwa [hval] at h

theorem hasDerivAt_log_k1d (η : ℝ) :
    HasDerivAt (fun t => Real.log (p.k1d t)) (p.α1d * p.f) η := by
  have h := (p.hasDerivAt_k1d η).log (ne_of_gt (p.k1d_pos η))
  have hk1dne : p.k1d η ≠ 0 := ne_of_gt (p.k1d_pos η)
  have hval : p.k1d η * (p.α1d * p.f) / p.k1d η = p.α1d * p.f := by field_simp
  rwa [hval] at h

theorem hasDerivAt_log_k2 (η : ℝ) :
    HasDerivAt (fun t => Real.log (p.k2 t)) (p.α2 * p.f) η := by
  have h := (p.hasDerivAt_k2 η).log (ne_of_gt (p.k2_pos η))
  have hk2ne : p.k2 η ≠ 0 := ne_of_gt (p.k2_pos η)
  have hval : p.k2 η * (p.α2 * p.f) / p.k2 η = p.α2 * p.f := by field_simp
  rwa [hval] at h

theorem hasDerivAt_log_k2d (η : ℝ) :
    HasDerivAt (fun t => Real.log (p.k2d t)) (p.α2d * p.f) η := by
  have h := (p.hasDerivAt_k2d η).log (ne_of_gt (p.k2d_pos η))
  have hk2dne : p.k2d η ≠ 0 := ne_of_gt (p.k2d_pos η)
  have hval : p.k2d η * (p.α2d * p.f) / p.k2d η = p.α2d * p.f := by field_simp
  rwa [hval] at h

theorem hasDerivAt_log_Am1 (η : ℝ) :
    HasDerivAt (fun t => Real.log (p.Am1 t)) (p.f * p.slopeAm1 η) η := by
  have h := (p.hasDerivAt_Am1 η).log (ne_of_gt (p.Am1_pos η))
  have hAmne : p.Am1 η ≠ 0 := ne_of_gt (p.Am1_pos η)
  have hval : p.f * (p.slopeAm1 η * p.Am1 η) / p.Am1 η = p.f * p.slopeAm1 η := by field_simp
  rwa [hval] at h

/-! #### Log-derivatives of the reduction summands -/

theorem hasDerivAt_log_T1 (η : ℝ) :
    HasDerivAt (fun t => Real.log (p.T1 t)) (p.f * p.slopeT1 η) η := by
  have key : (fun t => Real.log (p.T1 t))
      = fun t => Real.log (1 + (p.ratesAt t).rH) + Real.log (p.Am1 t) - Real.log (p.kAp t) := by
    funext t
    have hu : 0 < 1 + (p.ratesAt t).rH := by
      have := (p.ratesAt t).rH_pos
      linarith
    have hv : 0 < p.Am1 t := p.Am1_pos t
    have hw : 0 < p.kAp t := p.kAp_pos t
    simp only [CO2RRBVParams.T1]
    rw [Real.log_div (mul_ne_zero hu.ne' hv.ne') hw.ne', Real.log_mul hu.ne' hv.ne']
  rw [key]
  have h := ((p.hasDerivAt_log_onePlusRH η).add (p.hasDerivAt_log_Am1 η)).sub
    (p.hasDerivAt_log_kAp η)
  have hval : p.f * ((p.slopeN η - p.slopeD η) * p.Nn η / p.Ss η) + p.f * p.slopeAm1 η
        - p.αA * p.f = p.f * p.slopeT1 η := by
    simp only [CO2RRBVParams.slopeT1, CO2RRBVParams.slope1r]
    ring
  rwa [hval] at h

theorem hasDerivAt_log_T3 (η : ℝ) :
    HasDerivAt (fun t => Real.log (p.T3 t)) (p.f * p.slopeT3 η) η := by
  have key : (fun t => Real.log (p.T3 t)) = fun t => Real.log (p.k1 t) - Real.log (p.k1d t) := by
    funext t
    have h1 : 0 < p.k1 t := p.k1_pos t
    have h2 : 0 < p.k1d t := p.k1d_pos t
    simp only [CO2RRBVParams.T3]
    rw [Real.log_div h1.ne' h2.ne']
  rw [key]
  have h := (p.hasDerivAt_log_k1 η).sub (p.hasDerivAt_log_k1d η)
  have hval : p.α1 * p.f - p.α1d * p.f = p.f * p.slopeT3 η := by
    simp only [CO2RRBVParams.slopeT3]
    ring
  rwa [hval] at h

theorem hasDerivAt_log_U1 (η : ℝ) :
    HasDerivAt (fun t => Real.log (p.U1 t)) (p.f * p.slopeU1 η) η := by
  have key : (fun t => Real.log (p.U1 t))
      = fun t => Real.log (1 + (p.ratesAt t).rH) + Real.log 2 + Real.log (p.k2 t)
          - Real.log (p.kAp t) := by
    funext t
    have hu : 0 < 1 + (p.ratesAt t).rH := by
      have := (p.ratesAt t).rH_pos
      linarith
    have hk : 0 < p.k2 t := p.k2_pos t
    have hw : 0 < p.kAp t := p.kAp_pos t
    simp only [CO2RRBVParams.U1]
    rw [Real.log_div (mul_ne_zero hu.ne' (mul_ne_zero two_ne_zero hk.ne')) hw.ne',
      Real.log_mul hu.ne' (mul_ne_zero two_ne_zero hk.ne'), Real.log_mul two_ne_zero hk.ne']
    ring
  rw [key]
  have h := (((p.hasDerivAt_log_onePlusRH η).add
    (hasDerivAt_const η (Real.log 2))).add (p.hasDerivAt_log_k2 η)).sub
      (p.hasDerivAt_log_kAp η)
  have hval : p.f * ((p.slopeN η - p.slopeD η) * p.Nn η / p.Ss η) + 0 + p.α2 * p.f - p.αA * p.f
      = p.f * p.slopeU1 η := by
    simp only [CO2RRBVParams.slopeU1, CO2RRBVParams.slope1r]
    ring
  rwa [hval] at h

theorem hasDerivAt_log_U2 (η : ℝ) :
    HasDerivAt (fun t => Real.log (p.U2 t)) (p.f * p.slopeU2 η) η := by
  have key : (fun t => Real.log (p.U2 t)) = fun t => Real.log (p.k2 t) - Real.log (p.k2d t) := by
    funext t
    have h1 : 0 < p.k2 t := p.k2_pos t
    have h2 : 0 < p.k2d t := p.k2d_pos t
    simp only [CO2RRBVParams.U2]
    rw [Real.log_div h1.ne' h2.ne']
  rw [key]
  have h := (p.hasDerivAt_log_k2 η).sub (p.hasDerivAt_log_k2d η)
  have hval : p.α2 * p.f - p.α2d * p.f = p.f * p.slopeU2 η := by
    simp only [CO2RRBVParams.slopeU2]
    ring
  rwa [hval] at h

/-! #### Derivatives of the reduction summands -/

theorem hasDerivAt_T1 (η : ℝ) :
    HasDerivAt (fun t => p.T1 t) (p.f * (p.slopeT1 η * p.T1 η)) η := by
  have h := hasDerivAt_of_forall_pos_log (fun t => p.T1_pos t) (p.hasDerivAt_log_T1 η)
  have hv : p.T1 η * (p.f * p.slopeT1 η) = p.f * (p.slopeT1 η * p.T1 η) := by ring
  rwa [hv] at h

theorem hasDerivAt_T3 (η : ℝ) :
    HasDerivAt (fun t => p.T3 t) (p.f * (p.slopeT3 η * p.T3 η)) η := by
  have h := hasDerivAt_of_forall_pos_log (fun t => p.T3_pos t) (p.hasDerivAt_log_T3 η)
  have hv : p.T3 η * (p.f * p.slopeT3 η) = p.f * (p.slopeT3 η * p.T3 η) := by ring
  rwa [hv] at h

theorem hasDerivAt_U1 (η : ℝ) :
    HasDerivAt (fun t => p.U1 t) (p.f * (p.slopeU1 η * p.U1 η)) η := by
  have h := hasDerivAt_of_forall_pos_log (fun t => p.U1_pos t) (p.hasDerivAt_log_U1 η)
  have hv : p.U1 η * (p.f * p.slopeU1 η) = p.f * (p.slopeU1 η * p.U1 η) := by ring
  rwa [hv] at h

theorem hasDerivAt_U2 (η : ℝ) :
    HasDerivAt (fun t => p.U2 t) (p.f * (p.slopeU2 η * p.U2 η)) η := by
  have h := hasDerivAt_of_forall_pos_log (fun t => p.U2_pos t) (p.hasDerivAt_log_U2 η)
  have hv : p.U2 η * (p.f * p.slopeU2 η) = p.f * (p.slopeU2 η * p.U2 η) := by ring
  rwa [hv] at h

/-! #### Derivatives of `Q1`, `Q2` and of their logarithms -/

theorem hasDerivAt_Q1 (η : ℝ) :
    HasDerivAt (fun t => (p.ratesAt t).Q1) (p.f * (p.slopeQ1 η * (p.ratesAt η).Q1)) η := by
  have h1 := p.hasDerivAt_T1 η
  have h3 := p.hasDerivAt_T3 η
  have hsum := (h1.add (hasDerivAt_const η (1 : ℝ))).add h3
  have hfun : (fun t => (p.ratesAt t).Q1) = fun t => p.T1 t + 1 + p.T3 t := by
    funext t
    exact p.Q1_eq t
  rw [hfun]
  convert hsum using 1
  have hT1 := p.T1_pos η
  have hT3 := p.T3_pos η
  have hQ1 : p.T1 η + 1 + p.T3 η ≠ 0 := by linarith
  simp only [CO2RRBVParams.slopeQ1]
  rw [p.Q1_eq η]
  field_simp
  ring

theorem hasDerivAt_Q2 (η : ℝ) :
    HasDerivAt (fun t => (p.ratesAt t).Q2) (p.f * (p.slopeQ2 η * (p.ratesAt η).Q2)) η := by
  have h1 := p.hasDerivAt_U1 η
  have h2 := p.hasDerivAt_U2 η
  have hsum := h1.add h2
  have hfun : (fun t => (p.ratesAt t).Q2) = fun t => p.U1 t + p.U2 t := by
    funext t
    exact p.Q2_eq t
  rw [hfun]
  convert hsum using 1
  have hU1 := p.U1_pos η
  have hU2 := p.U2_pos η
  have hQ2 : p.U1 η + p.U2 η ≠ 0 := by linarith
  simp only [CO2RRBVParams.slopeQ2]
  rw [p.Q2_eq η]
  field_simp

theorem hasDerivAt_log_Q1 (η : ℝ) :
    HasDerivAt (fun t => Real.log ((p.ratesAt t).Q1)) (p.f * p.slopeQ1 η) η := by
  have hQ1ne : (p.ratesAt η).Q1 ≠ 0 := ne_of_gt (p.ratesAt η).Q1_pos
  have h := (p.hasDerivAt_Q1 η).log hQ1ne
  have hval : p.f * (p.slopeQ1 η * (p.ratesAt η).Q1) / (p.ratesAt η).Q1 = p.f * p.slopeQ1 η := by
    field_simp
  rwa [hval] at h

theorem hasDerivAt_log_Q2 (η : ℝ) :
    HasDerivAt (fun t => Real.log ((p.ratesAt t).Q2)) (p.f * p.slopeQ2 η) η := by
  have hQ2ne : (p.ratesAt η).Q2 ≠ 0 := ne_of_gt (p.ratesAt η).Q2_pos
  have h := (p.hasDerivAt_Q2 η).log hQ2ne
  have hval : p.f * (p.slopeQ2 η * (p.ratesAt η).Q2) / (p.ratesAt η).Q2 = p.f * p.slopeQ2 η := by
    field_simp
  rwa [hval] at h
end CO2RRBVParams

/-- A two-weight convex combination is at most the larger of the two values. -/
theorem weighted2_le_max {w1 w2 a b : ℝ} (h1 : 0 ≤ w1) (h2 : 0 ≤ w2) (hs : w1 + w2 = 1) :
    w1 * a + w2 * b ≤ max a b := by
  have e1 : w1 * a ≤ w1 * max a b := mul_le_mul_of_nonneg_left (le_max_left a b) h1
  have e2 : w2 * b ≤ w2 * max a b := mul_le_mul_of_nonneg_left (le_max_right a b) h2
  have hs2 : w1 * max a b + w2 * max a b = max a b := by rw [← add_mul, hs, one_mul]
  linarith

/-- A two-weight convex combination is at least the smaller of the two values. -/
theorem weighted2_ge_min {w1 w2 a b : ℝ} (h1 : 0 ≤ w1) (h2 : 0 ≤ w2) (hs : w1 + w2 = 1) :
    min a b ≤ w1 * a + w2 * b := by
  have e1 : w1 * min a b ≤ w1 * a := mul_le_mul_of_nonneg_left (min_le_left a b) h1
  have e2 : w2 * min a b ≤ w2 * b := mul_le_mul_of_nonneg_left (min_le_right a b) h2
  have hs2 : w1 * min a b + w2 * min a b = min a b := by rw [← add_mul, hs, one_mul]
  linarith

/-- A three-weight convex combination is at most the largest of the three values. -/
theorem weighted3_le_max {w1 w2 w3 a b c : ℝ} (h1 : 0 ≤ w1) (h2 : 0 ≤ w2) (h3 : 0 ≤ w3)
    (hs : w1 + w2 + w3 = 1) : w1 * a + w2 * b + w3 * c ≤ max (max a b) c := by
  have ha : a ≤ max (max a b) c := (le_max_left a b).trans (le_max_left _ _)
  have hb : b ≤ max (max a b) c := (le_max_right a b).trans (le_max_left _ _)
  have hc : c ≤ max (max a b) c := le_max_right _ _
  have e1 : w1 * a ≤ w1 * max (max a b) c := mul_le_mul_of_nonneg_left ha h1
  have e2 : w2 * b ≤ w2 * max (max a b) c := mul_le_mul_of_nonneg_left hb h2
  have e3 : w3 * c ≤ w3 * max (max a b) c := mul_le_mul_of_nonneg_left hc h3
  have hs2 : w1 * max (max a b) c + w2 * max (max a b) c + w3 * max (max a b) c
      = max (max a b) c := by rw [← add_mul, ← add_mul, hs, one_mul]
  linarith

/-- A three-weight convex combination is at least the smallest of the three values. -/
theorem weighted3_ge_min {w1 w2 w3 a b c : ℝ} (h1 : 0 ≤ w1) (h2 : 0 ≤ w2) (h3 : 0 ≤ w3)
    (hs : w1 + w2 + w3 = 1) : min (min a b) c ≤ w1 * a + w2 * b + w3 * c := by
  have ha : min (min a b) c ≤ a := (min_le_left _ _).trans (min_le_left _ _)
  have hb : min (min a b) c ≤ b := (min_le_left _ _).trans (min_le_right _ _)
  have hc : min (min a b) c ≤ c := min_le_right _ _
  have e1 : w1 * min (min a b) c ≤ w1 * a := mul_le_mul_of_nonneg_left ha h1
  have e2 : w2 * min (min a b) c ≤ w2 * b := mul_le_mul_of_nonneg_left hb h2
  have e3 : w3 * min (min a b) c ≤ w3 * c := mul_le_mul_of_nonneg_left hc h3
  have hs2 : w1 * min (min a b) c + w2 * min (min a b) c + w3 * min (min a b) c
      = min (min a b) c := by rw [← add_mul, ← add_mul, hs, one_mul]
  linarith

namespace CO2RRBVParams

variable (p : CO2RRBVParams)

/-- Lower envelope value for `q_1'`: `min(-3, alpha_1 - alpha_1d, 0)`. -/
def q1Min : ℝ := min (min (-3) 0) (p.α1 - p.α1d)

/-- Upper envelope value for `q_1'`: `max(1 + alpha_1 - alpha_A, alpha_1 - alpha_1d, 0)`. -/
def q1Max : ℝ := max (max (1 + p.α1 - p.αA) 0) (p.α1 - p.α1d)

/-- Lower envelope value for `q_2'`: `min(-1 + alpha_2 - alpha_A, alpha_2 - alpha_2d)`. -/
def q2Min : ℝ := min (-1 + p.α2 - p.αA) (p.α2 - p.α2d)

/-- Upper envelope value for `q_2'`: `max(1 + alpha_2 - alpha_A, alpha_2 - alpha_2d)`. -/
def q2Max : ℝ := max (1 + p.α2 - p.αA) (p.α2 - p.α2d)

theorem slopeT1_mem (η : ℝ) : p.slopeT1 η ∈ Set.Icc (-3) (1 + p.α1 - p.αA) := by
  have h1 := p.slope1r_mem η
  have h2 := p.slopeAm1_mem η
  simp only [CO2RRBVParams.slopeT1]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

theorem slopeT3_mem (η : ℝ) : p.slopeT3 η ∈ Set.Icc (p.α1 - p.α1d) (p.α1 - p.α1d) :=
  ⟨le_rfl, le_rfl⟩

theorem slopeU1_mem (η : ℝ) : p.slopeU1 η ∈ Set.Icc (-1 + p.α2 - p.αA) (1 + p.α2 - p.αA) := by
  have h1 := p.slope1r_mem η
  simp only [CO2RRBVParams.slopeU1]
  constructor <;> linarith [h1.1, h1.2]

theorem slopeU2_mem (η : ℝ) : p.slopeU2 η ∈ Set.Icc (p.α2 - p.α2d) (p.α2 - p.α2d) :=
  ⟨le_rfl, le_rfl⟩

theorem slopeQ1_mem (η : ℝ) : p.slopeQ1 η ∈ Set.Icc p.q1Min p.q1Max := by
  have hQ1 := (p.ratesAt η).Q1_pos
  have hT1 := p.T1_pos η
  have hT3 := p.T3_pos η
  have hsum : p.T1 η + 1 + p.T3 η = (p.ratesAt η).Q1 := (p.Q1_eq η).symm
  have h1 : 0 ≤ p.T1 η / (p.ratesAt η).Q1 := div_nonneg hT1.le hQ1.le
  have h2 : 0 ≤ 1 / (p.ratesAt η).Q1 := by positivity
  have h3 : 0 ≤ p.T3 η / (p.ratesAt η).Q1 := div_nonneg hT3.le hQ1.le
  have hs : p.T1 η / (p.ratesAt η).Q1 + 1 / (p.ratesAt η).Q1 + p.T3 η / (p.ratesAt η).Q1 = 1 := by
    rw [← add_div, ← add_div, hsum]
    field_simp
  have hT1m := p.slopeT1_mem η
  have hT3m := p.slopeT3_mem η
  have hval : p.slopeQ1 η = p.T1 η / (p.ratesAt η).Q1 * p.slopeT1 η
      + 1 / (p.ratesAt η).Q1 * 0 + p.T3 η / (p.ratesAt η).Q1 * p.slopeT3 η := by
    simp only [CO2RRBVParams.slopeQ1]
    field_simp
    ring
  have hlo : p.q1Min ≤ min (min (p.slopeT1 η) 0) (p.slopeT3 η) := by
    refine le_min (le_min ?_ ?_) ?_
    · exact ((min_le_left _ _ : p.q1Min ≤ min (-3) 0).trans (min_le_left _ _)).trans hT1m.1
    · exact (min_le_left _ _ : p.q1Min ≤ min (-3) 0).trans (min_le_right _ _)
    · exact (min_le_right _ _ : p.q1Min ≤ p.α1 - p.α1d)
  have hhi : max (max (p.slopeT1 η) 0) (p.slopeT3 η) ≤ p.q1Max := by
    refine max_le (max_le ?_ ?_) ?_
    · exact hT1m.2.trans ((le_max_left _ _).trans (le_max_left _ _))
    · exact (le_max_right _ _).trans (le_max_left _ _)
    · exact (le_max_right _ _ : p.slopeT3 η ≤ p.q1Max)
  rw [hval]
  exact ⟨hlo.trans (weighted3_ge_min h1 h2 h3 hs), (weighted3_le_max h1 h2 h3 hs).trans hhi⟩

theorem slopeQ2_mem (η : ℝ) : p.slopeQ2 η ∈ Set.Icc p.q2Min p.q2Max := by
  have hQ2 := (p.ratesAt η).Q2_pos
  have hU1 := p.U1_pos η
  have hU2 := p.U2_pos η
  have hsum : p.U1 η + p.U2 η = (p.ratesAt η).Q2 := (p.Q2_eq η).symm
  have h1 : 0 ≤ p.U1 η / (p.ratesAt η).Q2 := div_nonneg hU1.le hQ2.le
  have h2 : 0 ≤ p.U2 η / (p.ratesAt η).Q2 := div_nonneg hU2.le hQ2.le
  have hs : p.U1 η / (p.ratesAt η).Q2 + p.U2 η / (p.ratesAt η).Q2 = 1 := by
    rw [← add_div, hsum]
    field_simp
  have hU1m := p.slopeU1_mem η
  have hU2m := p.slopeU2_mem η
  have hval : p.slopeQ2 η = p.U1 η / (p.ratesAt η).Q2 * p.slopeU1 η
      + p.U2 η / (p.ratesAt η).Q2 * p.slopeU2 η := by
    simp only [CO2RRBVParams.slopeQ2]
    field_simp
  have hlo : p.q2Min ≤ min (p.slopeU1 η) (p.slopeU2 η) :=
    le_min ((min_le_left _ _ : p.q2Min ≤ -1 + p.α2 - p.αA).trans hU1m.1)
      ((min_le_right _ _ : p.q2Min ≤ p.α2 - p.α2d).trans hU2m.1)
  have hhi : max (p.slopeU1 η) (p.slopeU2 η) ≤ p.q2Max :=
    max_le (hU1m.2.trans (le_max_left _ _)) (hU2m.2.trans (le_max_right _ _))
  rw [hval]
  exact ⟨hlo.trans (weighted2_ge_min h1 h2 hs), (weighted2_le_max h1 h2 hs).trans hhi⟩
/-- `Q1^2 + 4 Q2`, the discriminant inside the closed-form `θ_CO`. -/
def sqrtArg (η : ℝ) : ℝ := (p.ratesAt η).Q1 ^ 2 + 4 * (p.ratesAt η).Q2

/-- The denominator `Q1 + sqrt (Q1^2 + 4 Q2)` of the closed-form `θ_CO`. -/
def steadyCOden (η : ℝ) : ℝ := (p.ratesAt η).Q1 + Real.sqrt (p.sqrtArg η)

/-- Exact derivative of `Q1` at `η`. -/
def dQ1 (η : ℝ) : ℝ := p.f * (p.slopeQ1 η * (p.ratesAt η).Q1)

/-- Exact derivative of `Q2` at `η`. -/
def dQ2 (η : ℝ) : ℝ := p.f * (p.slopeQ2 η * (p.ratesAt η).Q2)

/-- Exact derivative of the closed-form `θ_CO` at `η`. -/
def dCO (η : ℝ) : ℝ :=
  -(2 * (p.dQ1 η + (2 * (p.ratesAt η).Q1 * p.dQ1 η + 4 * p.dQ2 η)
      / (2 * Real.sqrt (p.sqrtArg η)))) / (p.steadyCOden η) ^ 2

theorem sqrtArg_pos (η : ℝ) : 0 < p.sqrtArg η := by
  have h := (p.ratesAt η).Q2_pos
  simp only [CO2RRBVParams.sqrtArg]
  nlinarith [sq_nonneg (p.ratesAt η).Q1]

theorem steadyCOden_pos (η : ℝ) : 0 < p.steadyCOden η := by
  have h1 := (p.ratesAt η).Q1_pos
  have h2 := Real.sqrt_nonneg (p.sqrtArg η)
  simp only [CO2RRBVParams.steadyCOden]
  linarith

/-- Exact derivative of the closed-form `θ_CO` (chain rule through the square root). -/
theorem hasDerivAt_steadyCO (η : ℝ) :
    HasDerivAt (fun t => (p.ratesAt t).steadyCO) (p.dCO η) η := by
  have hQ1 := p.hasDerivAt_Q1 η
  have hQ2 := p.hasDerivAt_Q2 η
  have hB : HasDerivAt (fun t => p.sqrtArg t) (2 * (p.ratesAt η).Q1 * p.dQ1 η + 4 * p.dQ2 η) η := by
    have h := (hQ1.pow 2).add (hQ2.const_mul 4)
    have hfun : (fun t => p.sqrtArg t)
        = fun t => (p.ratesAt t).Q1 ^ 2 + 4 * (p.ratesAt t).Q2 := rfl
    rw [hfun]
    convert h using 1
    simp only [CO2RRBVParams.dQ1, CO2RRBVParams.dQ2]
    ring
  have hBpos : p.sqrtArg η ≠ 0 := ne_of_gt (p.sqrtArg_pos η)
  have hsqrt := hB.sqrt hBpos
  have hden : HasDerivAt (fun t => p.steadyCOden t)
      (p.dQ1 η + (2 * (p.ratesAt η).Q1 * p.dQ1 η + 4 * p.dQ2 η)
        / (2 * Real.sqrt (p.sqrtArg η))) η := by
    have h := hQ1.add hsqrt
    have hfun : (fun t => p.steadyCOden t)
        = fun t => (p.ratesAt t).Q1 + Real.sqrt (p.sqrtArg t) := rfl
    rw [hfun]
    exact h
  have hdene : p.steadyCOden η ≠ 0 := ne_of_gt (p.steadyCOden_pos η)
  have hfin := (hden.inv hdene).const_mul 2
  have hfun : (fun t => (p.ratesAt t).steadyCO) = fun t => 2 * (p.steadyCOden t)⁻¹ := by
    funext t
    simp only [CO2RRHERRates.steadyCO, CO2RRBVParams.steadyCOden, CO2RRBVParams.sqrtArg,
      CO2RRBVParams.ratesAt, div_eq_mul_inv]
  rw [hfun]
  have hval : 2 * (-(p.dQ1 η + (2 * (p.ratesAt η).Q1 * p.dQ1 η + 4 * p.dQ2 η)
        / (2 * Real.sqrt (p.sqrtArg η))) / (p.steadyCOden η) ^ 2) = p.dCO η := by
    simp only [CO2RRBVParams.dCO]
    ring
  rwa [hval] at hfin

/-- `(1/f) · d ln Q1/dη`, in derivative form. -/
def q1' (η : ℝ) : ℝ := (1 / p.f) * deriv (fun t => Real.log ((p.ratesAt t).Q1)) η

/-- `(1/f) · d ln Q2/dη`, in derivative form. -/
def q2' (η : ℝ) : ℝ := (1 / p.f) * deriv (fun t => Real.log ((p.ratesAt t).Q2)) η

theorem q1'_eq (η : ℝ) : p.q1' η = p.slopeQ1 η := by
  have hf : p.f ≠ 0 := ne_of_gt p.f_pos
  rw [CO2RRBVParams.q1', (p.hasDerivAt_log_Q1 η).deriv]
  field_simp

theorem q2'_eq (η : ℝ) : p.q2' η = p.slopeQ2 η := by
  have hf : p.f ≠ 0 := ne_of_gt p.f_pos
  rw [CO2RRBVParams.q2', (p.hasDerivAt_log_Q2 η).deriv]
  field_simp

/-- Differentiating the exact reduced quadratic along the steady branch gives the linear
relation `(Q1 + 2 Q2 θ_CO) θ_CO' = -(Q1' θ_CO + Q2' θ_CO^2)`. -/
theorem steadyCO_quadratic_deriv (η : ℝ) :
    (p.ratesAt η).Q1 * p.dCO η + 2 * (p.ratesAt η).Q2 * (p.ratesAt η).steadyCO * p.dCO η
      = -(p.dQ1 η * (p.ratesAt η).steadyCO + p.dQ2 η * (p.ratesAt η).steadyCO ^ 2) := by
  have hQ1 := p.hasDerivAt_Q1 η
  have hQ2 := p.hasDerivAt_Q2 η
  have hc := p.hasDerivAt_steadyCO η
  have hcomp : HasDerivAt (fun t => (p.ratesAt t).Q2 * (p.ratesAt t).steadyCO ^ 2
      + (p.ratesAt t).Q1 * (p.ratesAt t).steadyCO)
      (p.dQ2 η * (p.ratesAt η).steadyCO ^ 2
        + (p.ratesAt η).Q2 * (2 * (p.ratesAt η).steadyCO ^ (2 - 1) * p.dCO η)
        + (p.dQ1 η * (p.ratesAt η).steadyCO + (p.ratesAt η).Q1 * p.dCO η)) η :=
    (hQ2.mul (hc.pow 2)).add (hQ1.mul hc)
  have hzero : HasDerivAt (fun t => (p.ratesAt t).Q2 * (p.ratesAt t).steadyCO ^ 2
      + (p.ratesAt t).Q1 * (p.ratesAt t).steadyCO) 0 η := by
    have hconst : (fun t => (p.ratesAt t).Q2 * (p.ratesAt t).steadyCO ^ 2
        + (p.ratesAt t).Q1 * (p.ratesAt t).steadyCO) = fun _ => (1 : ℝ) := by
      funext t
      exact (p.ratesAt t).steadyCO_quadratic
    rw [hconst]
    exact hasDerivAt_const η 1
  have hrel := hcomp.unique hzero
  simp only [show (2 : ℕ) - 1 = 1 from rfl, pow_one] at hrel
  linarith [hrel]

theorem dCO_eq (η : ℝ) :
    p.dCO η = -(p.dQ1 η * (p.ratesAt η).steadyCO + p.dQ2 η * (p.ratesAt η).steadyCO ^ 2)
      / ((p.ratesAt η).Q1 + 2 * (p.ratesAt η).Q2 * (p.ratesAt η).steadyCO) := by
  have hrel := p.steadyCO_quadratic_deriv η
  have hQ1 := (p.ratesAt η).Q1_pos
  have hQ2 := (p.ratesAt η).Q2_pos
  have hc := (p.ratesAt η).steadyCO_pos
  have hcoef : (p.ratesAt η).Q1 + 2 * (p.ratesAt η).Q2 * (p.ratesAt η).steadyCO ≠ 0 := by
    have : 0 < (p.ratesAt η).Q1 + 2 * (p.ratesAt η).Q2 * (p.ratesAt η).steadyCO := by
      nlinarith
    exact ne_of_gt this
  rw [eq_div_iff hcoef]
  linarith [hrel]

/-- The logarithmic sensitivity of `θ_CO` in elasticity form. -/
theorem dCO_div_eq (η : ℝ) :
    p.dCO η / (p.ratesAt η).steadyCO
      = p.f * (-(((1 - p.gammaNL η) * p.q1' η + p.gammaNL η * p.q2' η)
        / (1 + p.gammaNL η))) := by
  have hq := (p.ratesAt η).steadyCO_quadratic
  have hf : p.f ≠ 0 := ne_of_gt p.f_pos
  have hQ2 := (p.ratesAt η).Q2_pos
  have hc := (p.ratesAt η).steadyCO_pos
  have hcne : (p.ratesAt η).steadyCO ≠ 0 := ne_of_gt hc
  have hγ : 1 + p.gammaNL η ≠ 0 := by
    have h := (p.gammaNL_mem η).1
    linarith
  have hcoef : (p.ratesAt η).Q1 + (p.ratesAt η).steadyCO * (p.ratesAt η).Q2 * 2 ≠ 0 := by
    have hpos : 0 < (p.ratesAt η).Q1 + (p.ratesAt η).steadyCO * (p.ratesAt η).Q2 * 2 := by
      have h1 := (p.ratesAt η).Q1_pos
      nlinarith [hQ2, hc]
    exact ne_of_gt hpos
  have hA : 1 - p.gammaNL η = (p.ratesAt η).Q1 * (p.ratesAt η).steadyCO := by
    simp only [CO2RRBVParams.gammaNL]
    linarith [hq]
  have hB : 1 + p.gammaNL η
      = (p.ratesAt η).steadyCO * ((p.ratesAt η).Q1 + (p.ratesAt η).steadyCO * (p.ratesAt η).Q2 * 2) := by
    simp only [CO2RRBVParams.gammaNL]
    nlinarith [hq]
  have hq1 := p.q1'_eq η
  have hq2 := p.q2'_eq η
  rw [p.dCO_eq η, hq1, hq2, hA, hB]
  simp only [CO2RRBVParams.dQ1, CO2RRBVParams.dQ2]
  field_simp
  simp only [CO2RRBVParams.gammaNL]
  ring

end CO2RRBVParams

/-- **Theorem 3C (elasticity identity).** Exact `HasDerivAt` formulas for `ln θ_CO` and
`ln R` along the steady branch, with the nonlinear dimerization weight
`γ_nl = Q2 θ_CO^2`. -/
theorem co2rr_elasticity_identity (p : CO2RRBVParams) (η : ℝ) :
    HasDerivAt (fun t => Real.log ((p.ratesAt t).steadyCO))
        (p.f * (-(((1 - p.gammaNL η) * p.q1' η + p.gammaNL η * p.q2' η)
          / (1 + p.gammaNL η)))) η ∧
      HasDerivAt (fun t => Real.log ((p.ratesAt t).branchRatio))
        (p.f * ((p.α2 - p.α1) - (((1 - p.gammaNL η) * p.q1' η + p.gammaNL η * p.q2' η)
          / (1 + p.gammaNL η)))) η := by
  have hcne : (p.ratesAt η).steadyCO ≠ 0 := ne_of_gt (p.ratesAt η).steadyCO_pos
  have hk1 : p.k1 η ≠ 0 := ne_of_gt (p.k1_pos η)
  have hk2 : p.k2 η ≠ 0 := ne_of_gt (p.k2_pos η)
  constructor
  · have h := (p.hasDerivAt_steadyCO η).log hcne
    rwa [p.dCO_div_eq η] at h
  · have hlog : HasDerivAt (fun t => Real.log ((p.ratesAt t).branchRatio))
        (p.α2 * p.f + p.dCO η / (p.ratesAt η).steadyCO - p.α1 * p.f) η := by
      have key : (fun t => Real.log ((p.ratesAt t).branchRatio))
          = fun t => Real.log (p.k2 t) + Real.log ((p.ratesAt t).steadyCO)
              - Real.log (p.k1 t) := by
        funext t
        have h2 : 0 < p.k2 t := p.k2_pos t
        have h3 : 0 < (p.ratesAt t).steadyCO := (p.ratesAt t).steadyCO_pos
        have h4 : 0 < p.k1 t := p.k1_pos t
        have hb : (p.ratesAt t).branchRatio = p.k2 t * (p.ratesAt t).steadyCO / p.k1 t :=
          (p.ratesAt t).branchRatio_eq
        rw [hb, Real.log_div (mul_ne_zero h2.ne' h3.ne') h4.ne', Real.log_mul h2.ne' h3.ne']
      rw [key]
      have h := ((p.hasDerivAt_log_k2 η).add
        ((p.hasDerivAt_steadyCO η).log hcne)).sub (p.hasDerivAt_log_k1 η)
      exact h
    have hval : p.α2 * p.f + p.dCO η / (p.ratesAt η).steadyCO - p.α1 * p.f
        = p.f * ((p.α2 - p.α1) - (((1 - p.gammaNL η) * p.q1' η + p.gammaNL η * p.q2' η)
          / (1 + p.gammaNL η))) := by
      rw [p.dCO_div_eq η]
      ring
    rwa [hval] at hlog

/-- **Theorem 3C (global potential sensitivity envelope).** The C2/C1 branching ratio's
logarithmic potential sensitivity is confined to the exact convex-hull envelope, with the
elasticity weights satisfying `w1 + 2 w2 = 1`. -/
theorem co2rr_selectivity_sensitivity_envelope (p : CO2RRBVParams) (η : ℝ) :
    (p.α2 - p.α1) - max p.q1Max (p.q2Max / 2)
        ≤ (1 / p.f) * deriv (fun t => Real.log ((p.ratesAt t).branchRatio)) η ∧
      (1 / p.f) * deriv (fun t => Real.log ((p.ratesAt t).branchRatio)) η
        ≤ (p.α2 - p.α1) - min p.q1Min (p.q2Min / 2) := by
  have hid := (co2rr_elasticity_identity p η).2
  have hd : deriv (fun t => Real.log ((p.ratesAt t).branchRatio)) η
      = p.f * ((p.α2 - p.α1) - (((1 - p.gammaNL η) * p.q1' η + p.gammaNL η * p.q2' η)
        / (1 + p.gammaNL η))) := hid.deriv
  have hf : p.f ≠ 0 := ne_of_gt p.f_pos
  rw [hd]
  have hkey : (1 / p.f) * (p.f * ((p.α2 - p.α1) - (((1 - p.gammaNL η) * p.q1' η
      + p.gammaNL η * p.q2' η) / (1 + p.gammaNL η))))
      = (p.α2 - p.α1) - ((1 - p.gammaNL η) * p.q1' η + p.gammaNL η * p.q2' η) / (1 + p.gammaNL η) := by
    field_simp
  rw [hkey]
  have hγ := p.gammaNL_mem η
  have hγpos : 0 < 1 + p.gammaNL η := by linarith [hγ.1]
  have hw1 : 0 ≤ (1 - p.gammaNL η) / (1 + p.gammaNL η) :=
    div_nonneg (by linarith [hγ.2]) hγpos.le
  have hw2 : 0 ≤ 2 * (p.gammaNL η / (1 + p.gammaNL η)) :=
    mul_nonneg two_pos.le (div_nonneg hγ.1.le hγpos.le)
  have hs : (1 - p.gammaNL η) / (1 + p.gammaNL η) + 2 * (p.gammaNL η / (1 + p.gammaNL η)) = 1 := by
    field_simp
    ring
  have hq1 := p.slopeQ1_mem η
  have hq2 := p.slopeQ2_mem η
  rw [p.q1'_eq η, p.q2'_eq η]
  have hrepr : p.α2 - p.α1 - ((1 - p.gammaNL η) * p.slopeQ1 η + p.gammaNL η * p.slopeQ2 η)
        / (1 + p.gammaNL η)
      = (p.α2 - p.α1) - ((1 - p.gammaNL η) / (1 + p.gammaNL η) * p.slopeQ1 η
        + 2 * (p.gammaNL η / (1 + p.gammaNL η)) * (p.slopeQ2 η / 2)) := by
    field_simp
  rw [hrepr]
  have hq1hi : p.slopeQ1 η ≤ p.q1Max := hq1.2
  have hq1lo : p.q1Min ≤ p.slopeQ1 η := hq1.1
  have hq2hi : p.slopeQ2 η / 2 ≤ p.q2Max / 2 := by linarith [hq2.2]
  have hq2lo : p.q2Min / 2 ≤ p.slopeQ2 η / 2 := by linarith [hq2.1]
  constructor
  · have hmax : (max (p.slopeQ1 η) (p.slopeQ2 η / 2)) ≤ max p.q1Max (p.q2Max / 2) :=
      max_le (le_trans hq1hi (le_max_left _ _)) (le_trans hq2hi (le_max_right _ _))
    have hcomb := weighted2_le_max hw1 hw2 hs (a := p.slopeQ1 η) (b := p.slopeQ2 η / 2)
    linarith
  · have hmin : min p.q1Min (p.q2Min / 2) ≤ min (p.slopeQ1 η) (p.slopeQ2 η / 2) :=
      le_min ((min_le_left _ _).trans hq1lo) ((min_le_right _ _).trans hq2lo)
    have hcomb := weighted2_ge_min hw1 hw2 hs (a := p.slopeQ1 η) (b := p.slopeQ2 η / 2)
    linarith

end

end Conjectures.ElectrocatalysisGlobalLimits
