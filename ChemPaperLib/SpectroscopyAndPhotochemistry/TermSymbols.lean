/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
import ChemPaperLib.SpectroscopyAndPhotochemistry.KoopmansIonization
import Mathlib.Data.Nat.Dist

/-!
# Atomic term symbols, Russell–Saunders coupling and Hund's rules

In the LS limit a term has orbital quantum number `L` and spin `twoS / 2`.
The allowed doubled total angular momenta form a finite arithmetic progression.
Its zeroth and Casimir-weighted moments give the state count and fine-structure
center of gravity. Angular momenta use units of ℏ.

Hund's rules give an empirical priority on terms of a fixed configuration.
The examples take the subshell term lists as input and check the selected level
and the total dimension against the number of Slater determinants. At half
filling the maximum-spin p³ term has only one allowed level.

Reference: P. Atkins and R. Friedman, *Molecular Quantum Mechanics*, 5th ed.
(2011), Ch. 7.

## ModelAssumptions

- **Premise structure**: `Term` (2 local fields — `L`, `twoS`; no parent).
- **Physical idealizations**: Orbital and spin angular momenta couple in the LS limit.
- **Validity regime**: Natural `L` and doubled spin encode dimensionless integer and half-integer
  labels.
- **Failure modes**: Strong mixing of distinct terms can invalidate a pure LS assignment without
  changing the formal count.
- **Regime-independent results**: Summing the allowed magnetic degeneracies gives the product of
  orbital and spin dimensions.
-/

namespace ChemPaperLib.SpectroscopyAndPhotochemistry.TermSymbols

open Finset

/-- The orbital and doubled spin labels in the term symbol `⁽²ˢ⁺¹⁾L`. -/
structure Term where
  /-- Orbital angular momentum quantum number. -/
  L : ℕ
  /-- Twice the spin quantum number. -/
  twoS : ℕ
  deriving DecidableEq

/-- Spin multiplicity of the term. -/
def multiplicity (t : Term) : ℕ := t.twoS + 1

/-- Number of orbital and spin substates before fine splitting. -/
def dimension (t : Term) : ℕ := (2 * t.L + 1) * multiplicity t

/-- The lowest doubled total angular momentum, |2L − 2S|. -/
def lowestTwoJ (t : Term) : ℕ := Nat.dist (2 * t.L) t.twoS

private def ladderStep (d : ℕ) : ℕ ↪ ℕ where
  toFun i := d + 2 * i
  inj' := by intro i j h; dsimp at h; omega

/-- The step of two in this enumeration represents a unit step in J. -/
def allowedTwoJ (t : Term) : Finset ℕ :=
  (range (min (2 * t.L) t.twoS + 1)).map (ladderStep (lowestTwoJ t))

theorem mem_allowedTwoJ (t : Term) (twoJ : ℕ) :
    twoJ ∈ allowedTwoJ t ↔ lowestTwoJ t ≤ twoJ ∧ twoJ ≤ 2 * t.L + t.twoS ∧
      twoJ ≡ 2 * t.L + t.twoS [MOD 2] := by
  simp only [allowedTwoJ, mem_map, mem_range, ladderStep, Function.Embedding.coeFn_mk,
    lowestTwoJ, Nat.dist, Nat.ModEq]
  constructor
  · rintro ⟨i, hi, rfl⟩
    omega
  · rintro ⟨hl, hu, hp⟩
    refine ⟨(twoJ - ((2 * t.L - t.twoS) + (t.twoS - 2 * t.L))) / 2, ?_, ?_⟩ <;> omega

theorem card_allowedTwoJ (t : Term) :
    (allowedTwoJ t).card = min (2 * t.L + 1) (multiplicity t) := by
  simp only [allowedTwoJ, card_map, card_range, multiplicity]
  omega

private theorem sum_ladder_weights (d n : ℕ) :
    ∑ i ∈ range n, (d + 2 * i + 1) = n * (d + n) := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih]; ring

/-- Magnetic sublevels are conserved on passing from product to coupled labels. -/
theorem sum_magneticSublevels (t : Term) :
    ∑ twoJ ∈ allowedTwoJ t, (twoJ + 1) = dimension t := by
  rw [allowedTwoJ, sum_map]
  simp only [ladderStep, Function.Embedding.coeFn_mk, sum_ladder_weights,
    dimension, multiplicity, lowestTwoJ, Nat.dist]
  rcases le_total (2 * t.L) t.twoS with h | h
  · rw [min_eq_left h, show 2 * t.L - t.twoS + (t.twoS - 2 * t.L) +
        (2 * t.L + 1) = t.twoS + 1 by omega]
  · rw [min_eq_right h, show 2 * t.L - t.twoS + (t.twoS - 2 * t.L) +
        (t.twoS + 1) = 2 * t.L + 1 by omega, Nat.mul_comm]

/-- Earlier in this linear order means preferred by Hund's first two rules. -/
instance : LinearOrder Term :=
  LinearOrder.lift' (fun t => OrderDual.toDual (toLex (t.twoS, t.L) : ℕ ×ₗ ℕ))
    (by rintro ⟨l, s⟩ ⟨l', s'⟩ h; change (s, l) = (s', l') at h; cases h; rfl)

theorem hund_lt_iff (t u : Term) :
    t < u ↔ multiplicity u < multiplicity t ∨
      multiplicity u = multiplicity t ∧ u.L < t.L := by
  change toLex (u.twoS, u.L) < toLex (t.twoS, t.L) ↔ _
  simp [Prod.Lex.toLex_lt_toLex, multiplicity]

theorem hund_strictTotalOrder : IsStrictTotalOrder Term (· < ·) := inferInstance

/-- Hund's third rule within a term. A half-filled shell gets no tie breaker. -/
def levelPreferred (l k twoJ other : ℕ) : Prop :=
  (k < 2 * l + 1 ∧ twoJ < other) ∨ (2 * l + 1 < k ∧ other < twoJ)

theorem hund_lessThanHalf {l k : ℕ} (hk : k < 2 * l + 1) (j j' : ℕ) :
    levelPreferred l k j j' ↔ j < j' := by unfold levelPreferred; omega

theorem hund_moreThanHalf {l k : ℕ} (hk : 2 * l + 1 < k) (j j' : ℕ) :
    levelPreferred l k j j' ↔ j' < j := by unfold levelPreferred; omega

/-- Below half filling the lower endpoint is allowed and precedes every other level. -/
theorem hund_lowestTwoJ {l k : ℕ} (hk : k < 2 * l + 1) (t : Term) :
    lowestTwoJ t ∈ allowedTwoJ t ∧ ∀ j ∈ allowedTwoJ t, j ≠ lowestTwoJ t →
      levelPreferred l k (lowestTwoJ t) j := by
  constructor
  · rw [mem_allowedTwoJ]
    unfold lowestTwoJ Nat.dist Nat.ModEq
    omega
  · intro j hj hne
    exact (hund_lessThanHalf hk _ _).2
      (lt_of_le_of_ne ((mem_allowedTwoJ t j).1 hj).1 (Ne.symm hne))

/-- Above half filling the upper endpoint is allowed and precedes every other level. -/
theorem hund_highestTwoJ {l k : ℕ} (hk : 2 * l + 1 < k) (t : Term) :
    2 * t.L + t.twoS ∈ allowedTwoJ t ∧ ∀ j ∈ allowedTwoJ t, j ≠ 2 * t.L + t.twoS →
      levelPreferred l k (2 * t.L + t.twoS) j := by
  constructor
  · rw [mem_allowedTwoJ]
    unfold lowestTwoJ Nat.dist Nat.ModEq
    omega
  · intro j hj hne
    exact (hund_moreThanHalf hk _ _).2 (lt_of_le_of_ne ((mem_allowedTwoJ t j).1 hj).2.1 hne)

/-- No candidate term precedes the ground term and no allowed level of that
term precedes the selected level. -/
def IsHundGround (l k : ℕ) (terms : Finset Term) (t : Term) (twoJ : ℕ) : Prop :=
  t ∈ terms ∧ twoJ ∈ allowedTwoJ t ∧ (∀ u ∈ terms, ¬ u < t) ∧
    ∀ j ∈ allowedTwoJ t, ¬ levelPreferred l k j twoJ

/-- Candidate LS terms for two p electrons. -/
def pTwoTerms : Finset Term := {⟨0, 0⟩, ⟨1, 2⟩, ⟨2, 0⟩}
/-- Candidate LS terms for three p electrons. -/
def pThreeTerms : Finset Term := {⟨0, 3⟩, ⟨2, 1⟩, ⟨1, 1⟩}
/-- Candidate LS terms for two d electrons. -/
def dTwoTerms : Finset Term := {⟨0, 0⟩, ⟨2, 0⟩, ⟨4, 0⟩, ⟨1, 2⟩, ⟨3, 2⟩}

/-- p² selects ³P₀. -/
theorem pTwo_ground : IsHundGround 1 2 pTwoTerms ⟨1, 2⟩ 0 := by
  unfold IsHundGround levelPreferred
  decide

/-- p³ selects ⁴S₃/₂, whose J ladder is a singleton. -/
theorem pThree_ground : IsHundGround 1 3 pThreeTerms ⟨0, 3⟩ 3 ∧
    allowedTwoJ ⟨0, 3⟩ = {3} := by
  unfold IsHundGround levelPreferred
  decide

/-- d² selects ³F₂. -/
theorem dTwo_ground : IsHundGround 2 2 dTwoTerms ⟨3, 2⟩ 4 := by
  unfold IsHundGround levelPreferred
  decide

/-- Number of antisymmetric k-electron basis states in a subshell of orbital label l. -/
def subshellMicrostates (l k : ℕ) : ℕ := (2 * (2 * l + 1)).choose k

theorem pTwo_microstates : ∑ t ∈ pTwoTerms, dimension t = subshellMicrostates 1 2 := by decide
theorem pThree_microstates : ∑ t ∈ pThreeTerms, dimension t = subshellMicrostates 1 3 := by decide
theorem dTwo_microstates : ∑ t ∈ dTwoTerms, dimension t = subshellMicrostates 2 2 := by decide

noncomputable section

/-- Casimir eigenvalue for the doubled quantum number x. -/
def casimirValue (x : ℝ) : ℝ := (x / 2) * (x / 2 + 1)

/-- The Cartesian operator contraction. -/
def operatorDot {R : Type*} [Ring R] (X Y : Fin 3 → R) : R := ∑ i, X i * Y i

/-- Expand (L+S)² using commutation of orbital and spin operators on each axis. -/
theorem totalCasimir_expansion {R : Type*} [Ring R] (X Y : Fin 3 → R)
    (h : ∀ i, Commute (X i) (Y i)) :
    operatorDot (X + Y) (X + Y) =
      operatorDot X X + operatorDot Y Y + (operatorDot X Y + operatorDot X Y) := by
  unfold operatorDot
  simp only [← sum_add_distrib, Pi.add_apply]
  apply sum_congr rfl
  intro i _
  rw [add_mul, mul_add, mul_add, ← (h i).eq]
  abel

/-- First-order LS spin-orbit shift with coupling constant A. -/
def spinOrbitEnergy (A : ℝ) (t : Term) (twoJ : ℕ) : ℝ :=
  A / 2 * (casimirValue twoJ - casimirValue (2 * t.L) - casimirValue t.twoS)

/-- On a joint Casimir eigenstate the operator A L·S acts by the spin-orbit shift.
The eigen-equations and commutation suffice to derive the scalar action. -/
theorem spinOrbitEnergy_eigenstate {V : Type*} [AddCommGroup V] [Module ℝ V]
    (X Y : Fin 3 → Module.End ℝ V) (h : ∀ i, Commute (X i) (Y i))
    (A : ℝ) (t : Term) (twoJ : ℕ) (v : V)
    (hL : operatorDot X X v = casimirValue (2 * t.L) • v)
    (hS : operatorDot Y Y v = casimirValue t.twoS • v)
    (hJ : operatorDot (X + Y) (X + Y) v = casimirValue twoJ • v) :
    (A • operatorDot X Y) v = spinOrbitEnergy A t twoJ • v := by
  rw [totalCasimir_expansion X Y h] at hJ
  simp only [LinearMap.add_apply, hL, hS] at hJ
  rw [LinearMap.smul_apply, spinOrbitEnergy]
  linear_combination (norm := module) (A / 2) • hJ

/-- Adjacent allowed levels differ in J by one. Their energy interval is A
times the larger J, including for half-integral spins. -/
theorem lande_interval (A : ℝ) (t : Term) {lower upper : ℕ}
    (hadj : upper = lower + 2) :
    spinOrbitEnergy A t upper - spinOrbitEnergy A t lower = A * (upper / 2 : ℝ) := by
  subst upper
  unfold spinOrbitEnergy casimirValue
  push_cast
  ring

/-- Partial weighted sum of shifted Casimirs along a ladder starting at d/2.
Adding its last level gives the recurrence for the first moment. -/
private theorem sum_ladder_casimirs (d c : ℝ) (n : ℕ) :
    ∑ i ∈ range (n + 1), (d + 2 * i + 1) * (casimirValue (d + 2 * i) - c) =
      (n + 1 : ℝ) * (d + n + 1) * (casimirValue (d + n) + casimirValue n - c) := by
  induction n with
  | zero => simp [casimirValue]
  | succ n ih =>
    rw [sum_range_succ, ih]
    unfold casimirValue
    push_cast
    ring

/-- Degeneracy-weighted displacements of a complete term sum to zero. -/
theorem spinOrbit_barycenter (A : ℝ) (t : Term) :
    ∑ j ∈ allowedTwoJ t, (j + 1 : ℝ) * spinOrbitEnergy A t j = 0 := by
  let d := lowestTwoJ t
  let n := min (2 * t.L) t.twoS
  have endpoints : (d + n = 2 * t.L ∧ n = t.twoS) ∨ (d + n = t.twoS ∧ n = 2 * t.L) := by
    dsimp [d, n, lowestTwoJ, Nat.dist]
    omega
  have cancel : casimirValue ((d : ℝ) + n) + casimirValue n =
      casimirValue (2 * t.L) + casimirValue t.twoS := by
    rw [← Nat.cast_add]
    rcases endpoints with ⟨hd, hn⟩ | ⟨hd, hn⟩ <;> rw [hd, hn] <;> push_cast <;> ring
  rw [allowedTwoJ, sum_map]
  change ∑ i ∈ range (n + 1), (↑(d + 2 * i) + 1 : ℝ) *
    spinOrbitEnergy A t (d + 2 * i) = 0
  unfold spinOrbitEnergy
  push_cast
  calc
    _ = A / 2 * ∑ i ∈ range (n + 1), ((d : ℝ) + 2 * i + 1) *
        (casimirValue (d + 2 * (i : ℝ)) - (casimirValue (2 * t.L) + casimirValue t.twoS)) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro i _
      ring
    _ = 0 := by rw [sum_ladder_casimirs, cancel, sub_self, mul_zero, mul_zero]

/-- For a cation multiplet centered at a frozen-orbital ionization energy,
the statistical mean of the resolved thresholds recovers the Koopmans value. -/
theorem ionizationThreshold_centroid {m : ℕ} (M : KoopmansIonization.ModelAssumptions m)
    (A : ℝ) (t : Term) :
    (∑ j ∈ allowedTwoJ t, (j + 1 : ℝ) *
      (KoopmansIonization.ionizationEnergy M.h M.J M.K M.S M.homo + spinOrbitEnergy A t j)) /
      dimension t = -KoopmansIonization.orbitalEnergy M.h M.J M.K M.S M.homo := by
  have weights : ∑ j ∈ allowedTwoJ t, (j + 1 : ℝ) = dimension t := by
    exact_mod_cast sum_magneticSublevels t
  have positive : (0 : ℝ) < dimension t := by
    unfold dimension multiplicity
    positivity
  simp_rw [mul_add]
  rw [sum_add_distrib, spinOrbit_barycenter, add_zero, ← sum_mul, weights,
    (KoopmansIonization.modelAssumptions_bridge M).1]
  field_simp

end

end ChemPaperLib.SpectroscopyAndPhotochemistry.TermSymbols
