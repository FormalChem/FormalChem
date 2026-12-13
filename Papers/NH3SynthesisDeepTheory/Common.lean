import Mathlib

/-! Shared arithmetic for rational enclosures and recursive parameter boxes. -/

namespace Papers.NH3SynthesisDeepTheory

/-- Positive divisor for dyadic argument reduction. -/
def dyadicScale (k : ℕ) : ℚ := 2 ^ k

theorem dyadicScale_pos (k : ℕ) : 0 < dyadicScale k := by
  unfold dyadicScale
  positivity

structure RatInterval where
  lo : ℚ
  hi : ℚ
  valid : lo ≤ hi

def InInterval (I : RatInterval) (x : ℝ) : Prop :=
  (I.lo : ℝ) ≤ x ∧ x ≤ (I.hi : ℝ)

/-- Unsimplified signed numerators and natural denominators, for generated certificates. -/
def crossLT (a : ℤ) (b : ℕ) (c : ℤ) (d : ℕ) : Bool :=
  decide (a * (d : ℤ) < c * (b : ℤ))

theorem crossLT_sound {a c : ℤ} {b d : ℕ} (hb : 0 < b) (hd : 0 < d)
    (h : crossLT a b c d = true) : (a : ℝ) / b < (c : ℝ) / d := by
  apply (div_lt_div_iff₀ (by exact_mod_cast hb : (0 : ℝ) < b)
    (by exact_mod_cast hd : (0 : ℝ) < d)).2
  exact_mod_cast (of_decide_eq_true h : a * (d : ℤ) < c * (b : ℤ))

/-- Rational denominators are positive by construction. Closed calls reduce by
`decide +kernel` using integer multiplication and comparison. -/
def ratLT (a b : ℚ) : Bool := crossLT a.num a.den b.num b.den

theorem ratLT_iff (a b : ℚ) : ratLT a b = true ↔ a < b := by
  rw [Rat.lt_iff]
  exact decide_eq_true_iff

abbrev RatBox (n : ℕ) := Fin n → RatInterval

def InBox {n : ℕ} (B : RatBox n) (x : Fin n → ℝ) : Prop :=
  ∀ i, InInterval (B i) (x i)

/-- An untrusted tree stores only cuts and exclusion witnesses. The root and cuts
determine every child box, so a certificate cannot omit part of a parameter axis. -/
inductive CertTree (n k : ℕ) where
  | leaf (observable : Fin k) (bounds : RatInterval)
  | split (axis : Fin n) (cut : ℚ) (left right : CertTree n k)

namespace CertTree

variable {n k : ℕ}

def lower (B : RatBox n) (i : Fin n) (c : ℚ) (h : (B i).lo ≤ c) : RatBox n :=
  Function.update B i ⟨(B i).lo, c, h⟩

def upper (B : RatBox n) (i : Fin n) (c : ℚ) (h : c ≤ (B i).hi) : RatBox n :=
  Function.update B i ⟨c, (B i).hi, h⟩

def Valid (check : RatBox n → Fin k → RatInterval → Prop) :
    CertTree n k → RatBox n → Prop
  | .leaf j I, B => check B j I
  | .split i c l r, B =>
    ∃ (hl : (B i).lo ≤ c) (hr : c ≤ (B i).hi),
      Valid check l (lower B i c hl) ∧ Valid check r (upper B i c hr)

end CertTree
end Papers.NH3SynthesisDeepTheory
