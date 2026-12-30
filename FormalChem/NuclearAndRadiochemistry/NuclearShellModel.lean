module

public import Chemlib.QuantumChemistry.AngularMomentum
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.List.Sort
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Spherical nuclear shells for one nucleon species

In units of ℏ = 1 the spherical oscillator has N = 2r + ℓ. Each magnetic
substate holds one nucleon of the chosen isospin. We resolve the coupled
multiplets using the Casimir identity for L·S on a simultaneous eigenstate.

To make the energy ordering independently checkable, we use a finite modified
oscillator (N = 0,…,6). In dimensionless units its Hamiltonian is
80 N − 2 [L² − N(N+3)/2] − 10 L·S, up to an additive constant. The L² term
is a spherical central-field correction. These coefficients give an illustrative
Mayer–Jensen ordering. Their magnitudes matter for major gaps. A uniform positive
energy scale and a choice of zero are free. Within the first 126 occupations the
small spacings are at most 24 units and the major gaps are at least 28 units.

Binding energies are differences of independent-particle ground-state sums.
Excitations are particle–hole promotions in this fixed field. Deformation,
pairing, collective excitations and rearrangement of the potential are excluded.

## NuclearShellModel

1. `NuclearShellModel` fixes a positive energy scale, arbitrary origin and a resolution bracketed
   by two multiples of the scale.
2. Independent nucleons fill a fixed spherical field with prescribed orbital and spin-orbit
   shifts.
3. For oscillator shells zero through six, 24 < resolution/scale ≤ 28 separates the two spacing
   classes through occupation 126.
4. Changing the spin-orbit coupling can reorder subshells. Deformation can split multiplets.
5. `oscillator_degeneracy` counts states without energy calibration or a gap threshold.

## Physical Scope
- Quantities use the units and types declared by this module.
- Positivity and regularity hypotheses mark its admissible regime.
- Equations follow the stated coordinates and constitutive conventions.
- Results cover the finite or asymptotic regime in their hypotheses.
- Behavior outside those hypotheses is not inferred by these results.
-/

set_option linter.dupNamespace false

@[expose] public section

namespace FormalChem.NuclearAndRadiochemistry.NuclearShellModel

open Finset

/-- Fix k = n_y + n_z. There are k+1 possible n_y, with n_x = N-k,
n_z = k-n_y, and two spin projections for each Cartesian oscillator state. -/
def oscillatorCapacity (N : ℕ) : ℕ := ∑ k ∈ range (N + 1), 2 * (k + 1)

/-- Spin-inclusive capacity of one oscillator shell. -/
theorem oscillator_degeneracy (N : ℕ) : oscillatorCapacity N = (N + 1) * (N + 2) := by
  induction N with
  | zero => decide
  | succ n ih =>
    unfold oscillatorCapacity at ih ⊢
    rw [sum_range_succ, ih]
    ring

/-- Cumulative oscillator capacity through shell N. -/
def oscillatorClosure (N : ℕ) : ℕ := ∑ k ∈ range (N + 1), oscillatorCapacity k

/-- The first seven oscillator shell closures. -/
theorem oscillator_closures :
    (List.range 7).map oscillatorClosure = [2, 8, 20, 40, 70, 112, 168] := by decide

/-- Doubled magnetic projections −2j, −2j+2, …, 2j. -/
def magneticWeights (twoJ : ℕ) : Finset ℤ :=
  (range (twoJ + 1)).image (fun k : ℕ => 2 * (k : ℤ) - twoJ)

/-- Magnetic degeneracy of a subshell. -/
theorem subshell_capacity (twoJ : ℕ) : (magneticWeights twoJ).card = twoJ + 1 := by
  unfold magneticWeights
  rw [card_image_of_injective, card_range]
  intro a b h
  dsimp at h
  omega

/-- Eigenvalue of (J²−L²−S²)/2 for s = 1/2. -/
noncomputable def spinOrbit (l j : ℝ) : ℝ :=
  (j * (j + 1) - l * (l + 1) - (1 / 2) * (1 / 2 + 1)) / 2

/-- Spin-orbit eigenvalue for aligned spin. -/
theorem aligned_eigenvalue (l : ℕ) : spinOrbit l (l + 1 / 2) = l / 2 := by
  unfold spinOrbit
  ring

/-- Parameter k labels ℓ = k+1, so the lower-j partner exists. -/
theorem opposed_eigenvalue (k : ℕ) :
    spinOrbit (k + 1) ((k + 1) - 1 / 2) = -((k : ℝ) + 2) / 2 := by
  unfold spinOrbit
  ring

/-- Splitting of the two spin-orbit partners. -/
theorem spinOrbit_splitting (l : ℕ) (hl : 0 < l) :
    spinOrbit l (l + 1 / 2) - spinOrbit l (l - 1 / 2) = (2 * l + 1) / 2 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl.ne'
  push_cast
  rw [opposed_eigenvalue]
  unfold spinOrbit
  ring

/-- Negative coupling favors the aligned partner. -/
theorem aligned_energy_lt (l : ℕ) (hl : 0 < l) {κ : ℝ} (hκ : κ < 0) (center : ℝ) :
    center + κ * spinOrbit l (l + 1 / 2) < center + κ * spinOrbit l (l - 1 / 2) := by
  have hs := spinOrbit_splitting l hl
  have h : spinOrbit l (l - 1 / 2) < spinOrbit l (l + 1 / 2) := by
    linarith [Nat.cast_nonneg (α := ℝ) l]
  exact add_lt_add_right (mul_lt_mul_of_neg_left h hκ) _

/-- The shift of the highest-j member relative to its central-field energy. -/
theorem intruder_shift_strictAnti {κ : ℝ} (hκ : κ < 0) :
    StrictAnti (fun N : ℕ => κ * spinOrbit N (N + 1 / 2)) := by
  intro a b hab
  simpa only [aligned_eigenvalue] using
    mul_lt_mul_of_neg_left (div_lt_div_of_pos_right (Nat.cast_lt.mpr hab) (by norm_num :
      (0:ℝ)<2)) hκ

/-- Aligned ℓ=k or opposed ℓ=k+1. Both carry 2j=2k+1. -/
inductive Multiplet where
  | aligned (k : ℕ)
  | opposed (k : ℕ)
  deriving DecidableEq

/-- Orbital angular momentum of a multiplet. -/
def Multiplet.ell : Multiplet → ℕ
  | .aligned k => k
  | .opposed k => k + 1

/-- Twice the total angular momentum. -/
def Multiplet.twoJ : Multiplet → ℕ
  | .aligned k | .opposed k => 2 * k + 1

/-- Twice the spin-orbit eigenvalue. -/
def Multiplet.twiceLS : Multiplet → ℤ
  | .aligned k => k
  | .opposed k => -((k : ℤ) + 2)

/-- The 3ℏω/2 zero point is absorbed into the energy origin. -/
def orbitalEnergy (N : ℕ) (q : Multiplet) : ℤ :=
  80 * (N : ℤ) + N * ((N : ℤ) + 3) - 2 * q.ell * ((q.ell : ℤ) + 1) - 5 * q.twiceLS

/-- Orbital energy in terms of shell and angular momenta. -/
theorem orbital_energy_formula (N : ℕ) (q : Multiplet) :
    (orbitalEnergy N q : ℝ) =
      80 * N - 2 * (q.ell * ((q.ell : ℝ) + 1) - N * ((N : ℝ) + 3) / 2) -
        10 * spinOrbit q.ell (q.twoJ / 2) := by
  cases q <;> simp [orbitalEnergy, Multiplet.ell, Multiplet.twoJ,
    Multiplet.twiceLS, spinOrbit] <;> ring

/-- Each allowed radial node count gives ℓ=N−2r. An s orbital has just one branch. -/
def shellMultiplets (N : ℕ) : List Multiplet :=
  (List.range (N / 2 + 1)).flatMap fun r =>
    match N - 2 * r with
    | 0 => [.aligned 0]
    | k + 1 => [.aligned (k + 1), .opposed k]

/-- Each pair contains the energy and Pauli capacity of a single multiplet. -/
def orderedLevels : List (ℤ × ℕ) :=
  ((List.range 7).flatMap fun N =>
    (shellMultiplets N).map fun q => (orbitalEnergy N q, q.twoJ + 1)).insertionSort
    (fun a b => a.1 ≤ b.1)

/-- Ordered levels repeated by their degeneracies. -/
def spectrum : List ℤ := orderedLevels.flatMap fun p => List.replicate p.2 p.1

/-- Zero-based slot. All spectral statements restrict the index to the basis. -/
def slot (i : ℕ) : ℤ := spectrum[i]?.getD 0

-- Use the public recursion equations of insertionSort to evaluate the finite spectrum.
private def insertLevel (a : ℤ × ℕ) : List (ℤ × ℕ) → List (ℤ × ℕ)
  | [] => [a]
  | b :: bs => if a.1 ≤ b.1 then a :: b :: bs else b :: insertLevel a bs

private theorem sortLevels (xs : List (ℤ × ℕ)) :
    xs.insertionSort (fun a b => a.1 ≤ b.1) = xs.foldr insertLevel [] := by
  have eq (a : ℤ × ℕ) (ys : List (ℤ × ℕ)) :
      ys.orderedInsert (fun x y => x.1 ≤ y.1) a = insertLevel a ys := by
    induction ys with
    | nil => rw [List.orderedInsert_nil, insertLevel]
    | cons b bs ih => rw [List.orderedInsert_cons, insertLevel, ih]
  induction xs with
  | nil => rw [List.insertionSort_nil, List.foldr_nil]
  | cons a ys ih => rw [List.insertionSort_cons, List.foldr_cons, ih, eq]

private theorem spectrum_size : spectrum.length = 168 := by
  rw [spectrum, orderedLevels, sortLevels]
  decide +kernel

/-- Slot energies are nondecreasing within the spectrum. -/
theorem ordered_spectrum : MonotoneOn slot (Set.Iio spectrum.length) := by
  have h : spectrum.IsChain (· ≤ ·) := by
    rw [spectrum, orderedLevels, sortLevels]
    decide +kernel
  intro i hi j hj hij
  change i < spectrum.length at hi
  change j < spectrum.length at hj
  simpa [slot, hi, hj] using
    (List.isChain_iff_pairwise.mp h).rel_get_of_le (a := ⟨i, hi⟩) (b := ⟨j, hj⟩) hij

/-- Shell closures of the spin-orbit model. -/
def magicNumbers : List ℕ := [2, 8, 20, 28, 50, 82, 126]

/-- Occupations with a gap at least d after the last filled slot, up to 126. -/
def closuresAt (d : ℤ) : List ℕ :=
  ((List.range 126).filter fun i => decide (d ≤ slot (i + 1) - slot i)).map (· + 1)

/-- Both extremal integer resolutions select exactly the same occupations. -/
theorem magic_numbers_exact : closuresAt 25 = magicNumbers ∧ closuresAt 28 = magicNumbers := by
  unfold closuresAt slot spectrum orderedLevels
  rw [sortLevels]
  decide +kernel

private theorem mem_closures {i : ℕ} (hi : i < 126) (d : ℤ) :
    i + 1 ∈ closuresAt d ↔ d ≤ slot (i + 1) - slot i := by
  simp [closuresAt, hi]

/-- Independent-particle ground-state energy with the first n slots occupied. -/
noncomputable def groundEnergy (e : ℕ → ℝ) (n : ℕ) : ℝ := ∑ i ∈ range n, e i

/-- Energy required to remove the last particle from a system of n+1 particles. -/
noncomputable def separation (e : ℕ → ℝ) (n : ℕ) : ℝ := groundEnergy e n - groundEnergy e (n + 1)

/-- The separation energy jump equals the adjacent level gap. -/
theorem separation_energy_jump (e : ℕ → ℝ) (i : ℕ) :
    separation e i - separation e (i + 1) = e (i + 1) - e i := by
  simp only [separation, groundEnergy, sum_range_succ]
  ring

/-- All one-particle, one-hole excitation energies at occupation i+1. -/
def promotions (e : ℕ → ℝ) (size i : ℕ) : Set ℝ :=
  {δ | ∃ h p : ℕ, h ≤ i ∧ i < p ∧ p < size ∧ δ = e p - e h}

/-- The cheapest promotion spans the adjacent gap. -/
theorem first_excitation_gap {e : ℕ → ℝ} {size i : ℕ}
    (he : MonotoneOn e (Set.Iio size)) (hi : i + 1 < size) :
    IsLeast (promotions e size i) (e (i + 1) - e i) := by
  refine ⟨⟨i, i+1, le_rfl, Nat.lt_succ_self _, hi, rfl⟩, ?_⟩
  rintro δ ⟨h, p, hh, hp, hsize, rfl⟩
  have hi' : i < size := by omega
  exact sub_le_sub (he hi hsize (by omega)) (he (lt_of_le_of_lt hh hi') hi' hh)

/-- Slot energy after shifting and rescaling the spectrum. -/
noncomputable def physicalSlot (scale origin : ℝ) (i : ℕ) : ℝ := origin + scale * slot i

/-- Parameters of the physical shell spectrum. -/
structure NuclearShellModel where
  /-- Energy scale of one slot unit. -/
  scale : ℝ
  /-- Reference energy offset. -/
  origin : ℝ
  /-- Energy resolution for identifying closures. -/
  resolution : ℝ
  /-- The slot scale is positive. -/
  scale_pos : 0 < scale
  /-- Small gaps lie below the resolution. -/
  small_lt : 24 * scale < resolution
  /-- Large gaps meet the resolution. -/
  large_ge : resolution ≤ 28 * scale

/-- Separation-energy drop and the least particle–hole excitation use the same gap. -/
theorem closed_shell_signatures {scale : ℝ} (hs : 0 < scale) (origin : ℝ)
    {i : ℕ} (hi : i < 126) :
    let e := physicalSlot scale origin
    let jump := separation e i - separation e (i + 1)
    jump = scale * ((slot (i + 1) - slot i : ℤ) : ℝ) ∧
      IsLeast (promotions e spectrum.length i) jump := by
  dsimp only
  rw [separation_energy_jump]
  constructor
  · simp [physicalSlot]
    ring
  · apply first_excitation_gap
    · intro a ha b hb hab
      exact add_le_add_right (mul_le_mul_of_nonneg_left
        (Int.cast_le.mpr (ordered_spectrum ha hb hab)) hs.le) _
    · rw [spectrum_size]
      omega

/-- Bound-state witness. Removing particle 126 costs 154 units and removing
particle 127 costs 126 units, so the drop across the last closure is 28. -/
theorem model_exists : ∃ m : NuclearShellModel,
    m.scale = 1 ∧ m.origin = -600 ∧ m.resolution = 26 ∧
    separation (physicalSlot m.scale m.origin) 125 = 154 ∧
    separation (physicalSlot m.scale m.origin) 126 = 126 := by
  refine ⟨⟨1, -600, 26, by norm_num, by norm_num, by norm_num⟩, rfl, rfl, rfl, ?_⟩
  have removal (n : ℕ) : separation (physicalSlot 1 (-600)) n = -(physicalSlot 1 (-600) n) := by
    rw [separation, groundEnergy, groundEnergy, sum_range_succ]
    ring
  have h₁ : slot 125 = 446 := by
    rw [slot, spectrum, orderedLevels, sortLevels]
    decide +kernel
  have h₂ : slot 126 = 474 := by
    rw [slot, spectrum, orderedLevels, sortLevels]
    decide +kernel
  change separation (physicalSlot 1 (-600)) 125 = 154 ∧ separation (physicalSlot 1 (-600)) 126 = 126
  norm_num [removal, physicalSlot, h₁, h₂]

/-- A gap resolvable on the given energy scale characterizes the seven closures.
At each such closure the separation-energy drop itself attains the excitation minimum. -/
theorem nuclearShellModel_bridge (m : NuclearShellModel) {i : ℕ} (hi : i < 126) :
    let e := physicalSlot m.scale m.origin
    let jump := separation e i - separation e (i + 1)
    (i + 1 ∈ magicNumbers ↔ m.resolution ≤ jump) ∧
      IsLeast (promotions e spectrum.length i) jump := by
  dsimp only
  obtain ⟨heq, hmin⟩ := closed_shell_signatures m.scale_pos m.origin hi
  refine ⟨?_, hmin⟩
  rw [heq]
  constructor
  · intro h
    rw [← magic_numbers_exact.2, mem_closures hi] at h
    have hd : (28 : ℝ) ≤ ((slot (i + 1) - slot i : ℤ) : ℝ) := by exact_mod_cast h
    simpa [mul_comm] using m.large_ge.trans (mul_le_mul_of_nonneg_right hd m.scale_pos.le)
  · contrapose!
    intro h
    rw [← magic_numbers_exact.1, mem_closures hi] at h
    have hd : slot (i + 1) - slot i ≤ 24 := by omega
    have hd' : ((slot (i + 1) - slot i : ℤ) : ℝ) ≤ 24 := by exact_mod_cast hd
    simpa [mul_comm] using (mul_le_mul_of_nonneg_right hd' m.scale_pos.le).trans_lt m.small_lt

/-- Spatial oscillator states before assigning a spin projection. -/
def oscillatorTriples (N : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  let r := range (N + 1)
  (r ×ˢ r ×ˢ r).filter fun p => p.1 + p.2.1 + p.2.2 = N

/-- Group triples by k = ny + nz, then choose ny between zero and k. -/
theorem oscillatorCapacity_eq_two_mul_triples (N : ℕ) :
    oscillatorCapacity N = 2 * (oscillatorTriples N).card := by
  let choices : Finset (Σ _ : ℕ, ℕ) := (range (N + 1)).sigma fun k => range (k + 1)
  have hc : choices.card = (oscillatorTriples N).card := by
    refine card_bij (fun p _ => (N - p.1, p.2, p.1 - p.2)) ?_ ?_ ?_
    · rintro ⟨k, y⟩ h
      simp [choices, oscillatorTriples] at h ⊢
      omega
    · rintro ⟨k, y⟩ h ⟨m, z⟩ h' he
      simp only [mem_sigma, mem_range, Order.lt_add_one_iff, Prod.mk.injEq, choices] at h h' he
      have : k = m := by omega
      subst m
      rw [he.2.1]
    · rintro ⟨x, y, z⟩ h
      simp [oscillatorTriples] at h
      refine ⟨⟨y + z, y⟩, ?_, ?_⟩ <;> simp [choices] <;> omega
  rw [← hc]
  simp [choices, card_sigma, mul_sum, oscillatorCapacity]

/-- Count of spatial oscillator triples at fixed excitation. -/
theorem oscillatorTriples_card (N : ℕ) :
    (oscillatorTriples N).card = (N + 1) * (N + 2) / 2 := by
  rw [← oscillator_degeneracy, oscillatorCapacity_eq_two_mul_triples]
  omega

/-! The algebra determines the angular factors conditional on the Casimir
eigenstates. The radial potential, Woods–Saxon parameters and the coefficients
used in the modified oscillator ordering are independent phenomenological inputs. -/

noncomputable section
open Chemlib.QuantumChemistry.AngularMomentum Module
attribute [local instance 100] LieRing.ofAssociativeRing

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
variable (L S : Fin 3 → End ℂ V)

/-- Cartesian components in x, y, z order. -/
def totalAngularMomentum (i : Fin 3) : End ℂ V := L i + S i

/-- Cartesian scalar product of orbital and spin operators. -/
def spinOrbitOp : End ℂ V := L 0 * S 0 + L 1 * S 1 + L 2 * S 2

variable (comm : ∀ i j, L i * S j = S j * L i)
include comm

/-- Total angular momentum satisfies the Cartesian relations. -/
theorem totalAngularMomentum_cartesian (hl : Cartesian (L 0) (L 1) (L 2))
    (hs : Cartesian (S 0) (S 1) (S 2)) :
    Cartesian (totalAngularMomentum L S 0) (totalAngularMomentum L S 1)
      (totalAngularMomentum L S 2) := by
  have cross (i j : Fin 3) : ⁅L i, S j⁆ = 0 := by rw [Ring.lie_def, comm, sub_self]
  have rev (i j : Fin 3) : ⁅S i, L j⁆ = 0 := by rw [Ring.lie_def, comm, sub_self]
  constructor <;> simp only [totalAngularMomentum, add_lie, lie_add, cross, rev,
    add_zero, zero_add, hl.xy, hl.yz, hl.zx, hs.xy, hs.yz, hs.zx, smul_add]

/-- Spin-orbit coupling as a difference of Casimirs. -/
theorem two_mul_spinOrbitOp_eq_casimir_diff :
    2 * spinOrbitOp L S =
      casimir (totalAngularMomentum L S 0) (totalAngularMomentum L S 1)
        (totalAngularMomentum L S 2) - casimir (L 0) (L 1) (L 2) -
        casimir (S 0) (S 1) (S 2) := by
  simp only [spinOrbitOp, totalAngularMomentum, casimir, sq, two_mul, add_mul, mul_add, comm]
  abel

variable (v : V) (l : ℕ)
    (hl : casimir (L 0) (L 1) (L 2) v = ((l : ℂ) * (l + 1)) • v)
    (hs : casimir (S 0) (S 1) (S 2) v = (3 / 4 : ℂ) • v)
include hl hs

/-- Spin-orbit eigenvalue on a joint angular momentum state. -/
theorem spinOrbitOp_eigenvalue (j : ℝ)
    (hj : casimir (totalAngularMomentum L S 0) (totalAngularMomentum L S 1)
      (totalAngularMomentum L S 2) v = ((j : ℂ) * (j + 1)) • v) :
    spinOrbitOp L S v = (spinOrbit l j : ℂ) • v := by
  have h := congrArg (fun A : End ℂ V => A v)
    (two_mul_spinOrbitOp_eq_casimir_diff L S comm)
  simp only [two_mul, LinearMap.add_apply, LinearMap.sub_apply, hj, hl, hs,
    ← sub_smul] at h
  rw [← two_smul ℂ] at h
  apply (smul_right_injective V (by norm_num : (2 : ℂ) ≠ 0))
  dsimp only
  rw [h, smul_smul]
  congr 1
  unfold spinOrbit
  push_cast
  ring

/-- Operator eigenvalue on the aligned branch. -/
theorem spinOrbitOp_eigenvalue_aligned
    (hj : casimir (totalAngularMomentum L S 0) (totalAngularMomentum L S 1)
      (totalAngularMomentum L S 2) v =
      (((l : ℂ) + 1 / 2) * (l + 1 / 2 + 1)) • v) :
    spinOrbitOp L S v = ((l : ℂ) / 2) • v := by
  have h := spinOrbitOp_eigenvalue L S comm v l hl hs (l + 1 / 2) (by push_cast; exact hj)
  rw [aligned_eigenvalue] at h
  push_cast at h
  exact h

/-- Operator eigenvalue on the opposed branch. -/
theorem spinOrbitOp_eigenvalue_opposed (hpos : 0 < l)
    (hj : casimir (totalAngularMomentum L S 0) (totalAngularMomentum L S 1)
      (totalAngularMomentum L S 2) v =
      (((l : ℂ) - 1 / 2) * (l - 1 / 2 + 1)) • v) :
    spinOrbitOp L S v = (-((l : ℂ) + 1) / 2) • v := by
  have h := spinOrbitOp_eigenvalue L S comm v l hl hs (l - 1 / 2) (by push_cast; exact hj)
  have he : spinOrbit l (l - 1 / 2) = -((l : ℝ) + 1) / 2 := by
    linarith [spinOrbit_splitting l hpos, aligned_eigenvalue l]
  rw [he] at h
  push_cast at h
  exact h

end

end FormalChem.NuclearAndRadiochemistry.NuclearShellModel
