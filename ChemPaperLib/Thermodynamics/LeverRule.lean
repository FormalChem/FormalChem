/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Two-phase mass balance and the lever rule

A mixture whose overall composition lies between the compositions of two coexisting phases splits
into phase fractions fixed by the overall composition alone. Each component obeys its own mole
balance, and combining the component balances with the normalisation of the phase fractions gives
the phase fractions as the ratios of the opposite tie-line segments. The fractions are nonnegative
and sum to one whenever the two phase compositions differ and the overall composition lies between
them, and the reconstruction of the overall composition from the phase fractions is an identity of
the component balances rather than an extra hypothesis. Phase compositions are taken from the
phase boundary; interfacial effects, finite phase volumes and non-equilibrium splitting are not
modelled.

## ModelAssumptions

- **Premise structure**: `ModelAssumptions` (no parent; 6 local fields: dimensionless liquid-phase,
  vapor-phase, and overall compositions `xL`, `xV`, `x` on a common mole- or mass-fraction basis,
  together with strict phase separation `hsep : xL < xV` and tie-line enclosure `hxL : xL ≤ x`,
  `hxV : x ≤ xV`).
- **Physical idealizations**: Models equilibrium two-phase mass balance at fixed temperature and
  pressure as a closed linear mixture of two homogeneous bulk phases of known phase-boundary
  compositions `xL` and `xV` (`leverFractionL`, `leverFractionV`, `overallComposition`,
  `overallVector`), excluding interfacial excess amounts, finite phase-volume effects, chemical
  reactions, and non-equilibrium phase splitting.
- **Validity regime**: Applies across the closed two-phase tie-line interval `x ∈ [xL, xV]` with
  `xL < xV`, where the dimensionless lever fractions lie in `[0, 1]` and sum to `1`
  (`modelAssumptions_bridge`); strictly interior compositions `xL < x < xV` yield fractions in
  `(0, 1)` with opposite-segment ratio `(xV - x) / (x - xL)` (`leverFractionL_pos`,
  `leverFractionL_lt_one`, `leverFractionV_pos`, `leverFractionV_lt_one`, `leverFraction_ratio`),
  and because `[0, 1]` bounds on `xL` and `xV` are not hardcoded, the same algebra applies to mole
  fractions, mass fractions, or specific extensive tie-line coordinates.
- **Failure modes**: Violating `hsep` with `xL = xV` (as at a critical point or azeotrope) makes
  `xV - xL = 0`, so division-by-zero totalization evaluates both `leverFractionL` and
  `leverFractionV` to `0`, breaking `leverFractions_sum`, `leverFractionL_endpoint_liquid`,
  `leverFractionL_eq_overall` (whenever `x ≠ xV`), `phaseFractions_unique`, and
  `modelAssumptions_bridge`; violating `hxL` (`x < xL`) or `hxV` (`x > xV`) while `xL < xV` drives
  one lever fraction below `0` and the other above `1`, breaking the `[0, 1]` bounds in
  `modelAssumptions_bridge` and the strict interior bounds (`leverFractionL_pos`,
  `leverFractionL_lt_one`, `leverFractionV_pos`, `leverFractionV_lt_one`).
- **Regime-independent results**: `leverFractions_sum`, `leverFractionV_eq_one_sub`,
  `leverFractionL_eq_overall`, `leverFractionV_eq_overall`, `leverFractionL_endpoint_vapour`, and
  `leverFractionL_endpoint_liquid` require only `xV ≠ xL` (holding for all real `x`, including
  outside `[xL, xV]` or with `xV < xL`), and `phaseFractions_unique` additionally requires
  normalization `fL + fV = 1` and mass balance `fL * xL + fV * xV = x`;
  `overallComposition_mem_interval` holds for any `fL ∈ [0, 1]` and `xL ≤ xV` (including
  `xL = xV`); and `overallVector_from_component_balance` holds for arbitrary `n`-component
  composition vectors whenever `nL + nV ≠ 0`.
-/

namespace ChemPaperLib.Thermodynamics.LeverRule

noncomputable section

/-- Liquid-phase fraction of a two-phase mixture of overall composition `x` whose phase
compositions are `xL` and `xV`. -/
def leverFractionL (x xL xV : ℝ) : ℝ := (xV - x) / (xV - xL)

/-- Vapour-phase fraction, the complement of `leverFractionL`. -/
def leverFractionV (x xL xV : ℝ) : ℝ := (x - xL) / (xV - xL)

/-- Fraction of the total mole number carried by a phase with `nL` moles when the other phase has
`nV` moles. -/
def phaseFractionFromAmounts (nL nV : ℝ) : ℝ := nL / (nL + nV)

/-- Composition reconstructed from a phase fraction and the two phase compositions. -/
def overallComposition (fL xL xV : ℝ) : ℝ := fL * xL + (1 - fL) * xV

/-- Componentwise composition vector reconstructed from a phase fraction. -/
def overallVector {n : ℕ} (fL : ℝ) (xL xV : Fin n → ℝ) : Fin n → ℝ :=
  fun i => fL * xL i + (1 - fL) * xV i

/-- Data for a two-phase equilibrium at fixed temperature and pressure. -/
structure ModelAssumptions where
  /-- Liquid-phase composition. -/
  xL : ℝ
  /-- Vapor-phase composition. -/
  xV : ℝ
  /-- Overall composition. -/
  x : ℝ
  hsep : xL < xV
  hxL : xL ≤ x
  hxV : x ≤ xV

theorem modelAssumptions_nonempty : Nonempty ModelAssumptions :=
  ⟨⟨0, 1, 1 / 2, one_pos, by norm_num, by norm_num⟩⟩

theorem leverFractions_sum {x xL xV : ℝ} (h : xV ≠ xL) :
    leverFractionL x xL xV + leverFractionV x xL xV = 1 := by
  unfold leverFractionL leverFractionV
  rw [← add_div, div_eq_iff (sub_ne_zero.mpr h)]
  ring

theorem leverFractionV_eq_one_sub {x xL xV : ℝ} (h : xV ≠ xL) :
    leverFractionV x xL xV = 1 - leverFractionL x xL xV := by
  linarith only [leverFractions_sum (x := x) h]

theorem leverFractionL_eq_overall {x xL xV : ℝ} (h : xV ≠ xL) :
    overallComposition (leverFractionL x xL xV) xL xV = x := by
  unfold overallComposition leverFractionL
  field_simp [sub_ne_zero.mpr h]
  ring

theorem leverFractionV_eq_overall {x xL xV : ℝ} (h : xV ≠ xL) :
    overallComposition (leverFractionV x xL xV) xV xL = x := by
  rw [leverFractionV_eq_one_sub h]
  simpa only [overallComposition, sub_sub_cancel,
      add_comm] using leverFractionL_eq_overall (x := x) h

theorem leverFractionL_pos {x xL xV : ℝ} (hxL : xL < x) (hxV : x < xV) :
    0 < leverFractionL x xL xV := by
  exact div_pos (sub_pos.mpr hxV) (sub_pos.mpr (hxL.trans hxV))

theorem leverFractionL_lt_one {x xL xV : ℝ} (hxL : xL < x) (hxV : x < xV) :
    leverFractionL x xL xV < 1 := by
  exact (div_lt_one (sub_pos.mpr (hxL.trans hxV))).mpr (sub_lt_sub_left hxL _)

theorem leverFractionV_pos {x xL xV : ℝ} (hxL : xL < x) (hxV : x < xV) :
    0 < leverFractionV x xL xV := by
  exact div_pos (sub_pos.mpr hxL) (sub_pos.mpr (hxL.trans hxV))

theorem leverFractionV_lt_one {x xL xV : ℝ} (hxL : xL < x) (hxV : x < xV) :
    leverFractionV x xL xV < 1 := by
  exact (div_lt_one (sub_pos.mpr (hxL.trans hxV))).mpr (sub_lt_sub_right hxV _)

theorem leverFraction_ratio {x xL xV : ℝ} (hxL : xL < x) (hxV : x < xV) :
    leverFractionL x xL xV / leverFractionV x xL xV = (xV - x) / (x - xL) := by
  exact div_div_div_cancel_right₀ (sub_ne_zero.mpr (hxL.trans hxV).ne') _ _

theorem leverFractionL_endpoint_vapour {xL xV : ℝ} (h : xV ≠ xL) :
    leverFractionL xV xL xV = 0 := by
  apply (div_eq_iff (sub_ne_zero.mpr h)).mpr
  simp

theorem leverFractionL_endpoint_liquid {xL xV : ℝ} (h : xV ≠ xL) :
    leverFractionL xL xL xV = 1 := by
  exact div_self (sub_ne_zero.mpr h)

theorem phaseFractions_unique {x xL xV fL fV : ℝ} (h : xV ≠ xL) (hsum : fL + fV = 1)
    (hmass : fL * xL + fV * xV = x) :
    fL = leverFractionL x xL xV ∧ fV = leverFractionV x xL xV := by
  have hL : fL = leverFractionL x xL xV := by
    apply (eq_div_iff (sub_ne_zero.mpr h)).mpr
    linear_combination xV * hsum - hmass
  refine ⟨hL, ?_⟩
  rw [leverFractionV_eq_one_sub h, ← hL]
  linarith only [hsum]

theorem overallComposition_mem_interval {fL xL xV : ℝ} (h0 : 0 ≤ fL) (h1 : fL ≤ 1)
    (hsep : xL ≤ xV) :
    overallComposition fL xL xV ∈ Set.Icc xL xV := by
  constructor
  · unfold overallComposition
    nlinarith only [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr hsep)]
  · unfold overallComposition
    nlinarith only [mul_nonneg h0 (sub_nonneg.mpr hsep)]

/-- Componentwise material balance: the overall mole fraction of every component computed from the
mole numbers of the two phases equals the lever reconstruction from the phase fraction. -/
theorem overallVector_from_component_balance {n : ℕ} {nL nV : ℝ} (htot : nL + nV ≠ 0)
    (xL xV : Fin n → ℝ) :
    ∀ i, (nL * xL i + nV * xV i) / (nL + nV) =
      overallVector (phaseFractionFromAmounts nL nV) xL xV i := by
  intro i
  unfold overallVector phaseFractionFromAmounts
  field_simp [htot]
  ring

/-- The lever fraction of the liquid phase is the fraction of the total mole number obtained from
the tie-line segment lengths. -/
theorem leverFractionL_eq_amountFraction {x xL xV : ℝ} (h : xL < xV) :
    leverFractionL x xL xV = phaseFractionFromAmounts (xV - x) (x - xL) := by
  unfold leverFractionL phaseFractionFromAmounts
  apply (div_eq_iff (sub_ne_zero.mpr h.ne')).mpr
  rw [sub_add_sub_cancel, div_mul_cancel₀ _ (sub_ne_zero.mpr h.ne')]

theorem modelAssumptions_bridge (M : ModelAssumptions) :
    leverFractionL M.x M.xL M.xV + leverFractionV M.x M.xL M.xV = 1 ∧
      0 ≤ leverFractionL M.x M.xL M.xV ∧ leverFractionL M.x M.xL M.xV ≤ 1 ∧
      0 ≤ leverFractionV M.x M.xL M.xV ∧ leverFractionV M.x M.xL M.xV ≤ 1 ∧
      overallComposition (leverFractionL M.x M.xL M.xV) M.xL M.xV = M.x ∧
      leverFractionL M.x M.xL M.xV =
        phaseFractionFromAmounts (M.xV - M.x) (M.x - M.xL) := by
  have hsum := leverFractions_sum (x := M.x) M.hsep.ne'
  have hden := (sub_pos.mpr M.hsep).le
  have hL : 0 ≤ leverFractionL M.x M.xL M.xV := div_nonneg (sub_nonneg.mpr M.hxV) hden
  have hV : 0 ≤ leverFractionV M.x M.xL M.xV := div_nonneg (sub_nonneg.mpr M.hxL) hden
  exact ⟨hsum, hL, by linarith only [hsum, hV], hV, by linarith only [hsum, hL],
    leverFractionL_eq_overall M.hsep.ne', leverFractionL_eq_amountFraction M.hsep⟩

end
end ChemPaperLib.Thermodynamics.LeverRule
