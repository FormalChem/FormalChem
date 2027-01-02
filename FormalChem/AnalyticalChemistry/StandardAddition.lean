module

public import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith

/-!
# Partial identification by one standard addition

## Physical Scope

* Concentration `x` and the known spike increment `s` are in the same units.
* Blank-corrected responses before and after spiking lie in `[l,u]` and `[v,w]`.
* Both aliquots have the same positive linear sensitivity, with dilution already
  corrected. Signal units are arbitrary but common.
* The error model permits every pair in the rectangle. No distribution is assumed.
* Matrix effects that change sensitivity, uncertain spike size and shared
  blank uncertainty imposing correlated errors require a different model.

The exact compatibility test uses no division by the observed signal change.
Overlapping response bands can destroy every finite upper bound.
-/

public section

namespace FormalChem.AnalyticalChemistry.StandardAddition

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Eliminate the unknown common sensitivity. The reverse direction constructs
a compatible sensitivity even when response intervals overlap. -/
theorem compatible_iff {l u v w s x : K} (hl : 0 < l) (hu : l ≤ u)
    (hw : v ≤ w) (hs : 0 < s) (hx : 0 < x) :
    (∃ k : K, 0 < k ∧ l ≤ k * x ∧ k * x ≤ u ∧
      v ≤ k * (x + s) ∧ k * (x + s) ≤ w) ↔
      l * s ≤ (w - l) * x ∧ (v - u) * x ≤ u * s := by
  have ht := add_pos hx hs
  constructor
  · rintro ⟨k, _, h₁, h₂, h₃, h₄⟩
    constructor
    · linarith only [mul_le_mul_of_nonneg_right h₁ ht.le, mul_le_mul_of_nonneg_right h₄ hx.le]
    · linarith only [mul_le_mul_of_nonneg_right h₃ hx.le, mul_le_mul_of_nonneg_right h₂ ht.le]
  · rintro ⟨ha, hb⟩
    refine ⟨max (l / x) (v / (x + s)), (div_pos hl hx).trans_le (le_max_left _ _),
      (div_le_iff₀ hx).mp (le_max_left _ _), (le_div_iff₀ hx).mp ?_,
      (div_le_iff₀ ht).mp (le_max_right _ _), (le_div_iff₀ ht).mp ?_⟩
    · exact max_le (div_le_div_of_nonneg_right hu hx.le)
        ((div_le_div_iff₀ ht hx).mpr (by linarith only [hb]))
    · exact max_le ((div_le_div_iff₀ hx ht).mpr (by linarith only [ha]))
        (div_le_div_of_nonneg_right hw ht.le)

/-- Assuming at least one strictly increasing pair of signals is possible,
a finite upper concentration bound exists exactly for strictly separated bands. -/
theorem bounded_iff {l u v w s : K} (hl : 0 < l) (hu : l ≤ u)
    (hw : v ≤ w) (hgap : l < w) (hs : 0 < s) :
    (∃ B : K, ∀ x : K, 0 < x → (∃ k : K, 0 < k ∧ l ≤ k * x ∧ k * x ≤ u ∧
      v ≤ k * (x + s) ∧ k * (x + s) ≤ w) → x ≤ B) ↔ u < v := by
  constructor
  · rintro ⟨B, hB⟩
    apply lt_of_not_ge
    intro h
    let x := max (B + s) (l * s / (w - l))
    have hx : 0 < x := (div_pos (mul_pos hl hs) (sub_pos.mpr hgap)).trans_le
      (le_max_right _ _)
    have ha : l * s ≤ (w - l) * x := by
      rw [mul_comm (w - l)]
      exact (div_le_iff₀ (sub_pos.mpr hgap)).mp (le_max_right _ _)
    have hb : (v - u) * x ≤ u * s :=
      (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hx.le).trans
        (mul_pos (hl.trans_le hu) hs).le
    exact (lt_of_lt_of_le (lt_add_of_pos_right B hs) (le_max_left _ _)).not_ge
      (hB x hx ((compatible_iff hl hu hw hs hx).mpr ⟨ha, hb⟩))
  · intro h
    refine ⟨u * s / (v - u), fun x hx hk => (le_div_iff₀ (sub_pos.mpr h)).mpr ?_⟩
    rw [mul_comm]
    exact ((compatible_iff hl hu hw hs hx).mp hk).2

end FormalChem.AnalyticalChemistry.StandardAddition
