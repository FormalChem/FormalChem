/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
import ChemPaperLib.Composition.PetriNet
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# State equation and T-invariants of a Petri net

A word with multiplicities `x` can fire in any order from `N.input.mulVec x`.
The state equation makes this execution cyclic exactly when the signed incidence
matrix annihilates the counts. Clearing denominators gives the rational form
of the consistency criterion.

Reference: T. Murata, *Petri nets: properties, analysis and applications*,
Proceedings of the IEEE 77 (1989), 541–580.
-/

namespace ChemPaperLib.Composition.TInvariants

open ChemPaperLib.Composition.PetriNet

variable {P T : Type*} [Fintype P] [Fintype T]

/-- The lattice of integer T-invariants. -/
def integerKernel (N : Net P T) : Submodule ℤ (T → ℤ) :=
  LinearMap.ker (incidence N).mulVecLin

theorem mem_integerKernel_iff (N : Net P T) (x : T → ℤ) :
    x ∈ integerKernel N ↔ IsTInvariant N x := Iff.rfl

/-- A T-semiflow has nonnegative integer coordinates and at least one nonzero entry. -/
def IsTSemiflow (N : Net P T) (x : T → ℤ) : Prop :=
  0 ≤ x ∧ x ≠ 0 ∧ IsTInvariant N x

variable [DecidableEq T]

/-- The multiplicity of each transition in the word. -/
def parikh (σ : List T) : T → ℕ := fun t => σ.count t

/-- Transition occurrence counts cast to integers. -/
abbrev parikhInt (σ : List T) : T → ℤ := fun t => parikh σ t

/-- Transition occurrence counts cast to rationals. -/
def parikhRat (σ : List T) : T → ℚ := fun t => parikh σ t

omit [Fintype T] in
private theorem parikh_cons (t : T) (σ : List T) :
    parikh (t :: σ) = Pi.single t 1 + parikh σ := by
  funext u
  by_cases h : t = u
  · subst u
    simp [parikh, add_comm]
  · simp [parikh, h, Ne.symm h]

variable {N : Net P T} {m n : Marking P} {σ : List T}

/-- The signed change along an executable word is its incidence-weighted count. -/
theorem stateEquation (h : Fires N m σ n) :
    signedMarking n = signedMarking m + (incidence N).mulVec (parikhInt σ) := by
  induction σ generalizing m with
  | nil =>
    cases h
    have hz : parikhInt ([] : List T) = 0 := by funext t; simp [parikhInt, parikh]
    simp [hz]
  | cons t σ ih =>
    cases h with
    | cons step tail =>
      have hcount : parikhInt (t :: σ) = Pi.single t 1 + parikhInt σ := by
        funext u
        simp [parikhInt, parikh_cons, Pi.single_apply, apply_ite]
      rw [hcount, Matrix.mulVec_add, Matrix.mulVec_single_one, ih tail, fire_state step, add_assoc]

theorem reachable_stateEquation (h : Reachable N m n) :
    ∃ σ, Fires N m σ n ∧
      signedMarking n = signedMarking m + (incidence N).mulVec (parikhInt σ) := by
  obtain ⟨σ, hσ⟩ := h
  exact ⟨σ, hσ, stateEquation hσ⟩

theorem cycle_isTInvariant (h : Fires N m σ m) : IsTInvariant N (parikhInt σ) :=
  (fires_cycle_iff_tInvariant h).mp rfl

/-- A word containing exactly the requested number of copies of each transition. -/
noncomputable def firingWord (x : T → ℕ) : List T :=
  (Finset.univ : Finset T).toList.flatMap fun t => List.replicate (x t) t

theorem parikh_firingWord (x : T → ℕ) : parikh (firingWord x) = x := by
  funext t
  simp [parikh, firingWord, List.count_flatMap, Finset.sum_map_toList,
    Function.comp_def, List.count_replicate]

/-- Reserving the full input of the word allows every step, in its given order. -/
theorem fires_from_input (N : Net P T) (σ : List T) :
    ∃ n, Fires N (N.input.mulVec (parikh σ)) σ n := by
  induction σ with
  | nil => exact ⟨_, .nil _⟩
  | cons t σ ih =>
    obtain ⟨n, hn⟩ := ih
    rw [parikh_cons, Matrix.mulVec_add, Matrix.mulVec_single_one]
    refine ⟨N.output.col t + n, .cons ⟨N.input.mulVec (parikh σ), rfl, rfl⟩ ?_⟩
    simpa only [add_comm] using fires_add hn (N.output.col t)

omit [DecidableEq T] in
/-- Explicit cycle for a nonnegative kernel vector, including the zero vector. -/
theorem fires_firingWord_of_invariant (x : T → ℕ)
    (hx : IsTInvariant N (fun t => (x t : ℤ))) :
    Fires N (N.input.mulVec x) (firingWord x) (N.input.mulVec x) := by
  classical
  obtain ⟨n, hn⟩ := fires_from_input N (firingWord x)
  rw [parikh_firingWord] at hn
  have hcount : firingCount (firingWord x) = fun t => (x t : ℤ) :=
    congrArg (fun v : T → ℕ => fun t => (v t : ℤ)) (parikh_firingWord x)
  have heq := (fires_cycle_iff_tInvariant hn).mpr (hcount ▸ hx)
  exact heq ▸ hn

/-- The counts are realized by a word returning to its starting marking. -/
def CyclicallyRealizable (N : Net P T) (x : T → ℕ) : Prop :=
  ∃ (m : Marking P) (σ : List T), parikh σ = x ∧ Fires N m σ m

theorem cyclicallyRealizable_iff (x : T → ℕ) :
    CyclicallyRealizable N x ↔ IsTInvariant N (fun t => (x t : ℤ)) := by
  constructor
  · rintro ⟨m, σ, rfl, h⟩
    exact cycle_isTInvariant h
  · intro hx
    exact ⟨_, firingWord x, parikh_firingWord x, fires_firingWord_of_invariant x hx⟩

/-- The integer T-semiflows are precisely the counts of nonempty cycles. -/
theorem isTSemiflow_iff_nonempty_cycle (x : T → ℤ) :
    IsTSemiflow N x ↔ ∃ (m : Marking P) (σ : List T),
      Fires N m σ m ∧ σ ≠ [] ∧ parikhInt σ = x := by
  constructor
  · rintro ⟨hnonneg, hne, hx⟩
    let y (t : T) := (x t).toNat
    have hy : (fun t => (y t : ℤ)) = x := funext fun t => Int.toNat_of_nonneg (hnonneg t)
    obtain ⟨m, σ, hσ, hfire⟩ := (cyclicallyRealizable_iff y).mpr (hy ▸ hx)
    have heq : parikhInt σ = x := (congrArg (fun v : T → ℕ => fun t => (v t : ℤ)) hσ).trans hy
    refine ⟨m, σ, hfire, ?_, heq⟩
    rintro rfl
    exact hne (by rw [← heq]; funext t; simp [parikhInt, parikh])
  · rintro ⟨m, σ, hfire, hne, rfl⟩
    refine ⟨fun t => Int.natCast_nonneg _, ?_, cycle_isTInvariant hfire⟩
    obtain ⟨t, ht⟩ := List.exists_mem_of_ne_nil σ hne
    have hp : 0 < (parikhInt σ t) := Int.natCast_pos.mpr (List.count_pos_iff.mpr ht)
    intro hz
    exact (ne_of_gt hp) (congrFun hz t)

/-- A consistent net admits a single cycle containing every transition. -/
def Consistent (N : Net P T) : Prop :=
  ∃ (m : Marking P) (σ : List T), Fires N m σ m ∧ ∀ t, t ∈ σ

omit [DecidableEq T] in
theorem consistent_iff_positive_integer_kernel :
    Consistent N ↔ ∃ x : T → ℤ, (∀ t, 0 < x t) ∧ IsTInvariant N x := by
  classical
  constructor
  · rintro ⟨m, σ, h, hall⟩
    refine ⟨parikhInt σ, ?_, cycle_isTInvariant h⟩
    intro t
    change 0 < (σ.count t : ℤ)
    exact_mod_cast (List.count_pos_iff.mpr (hall t))
  · rintro ⟨x, hpos, hx⟩
    let y (t : T) := (x t).toNat
    have hy (t : T) : (y t : ℤ) = x t := Int.toNat_of_nonneg (hpos t).le
    have hi : (fun t => (y t : ℤ)) = x := funext hy
    refine ⟨_, firingWord y, fires_firingWord_of_invariant y (hi ▸ hx), fun t => ?_⟩
    apply List.count_pos_iff.mp
    change 0 < parikh (firingWord y) t
    rw [parikh_firingWord]
    have hp := hpos t
    dsimp [y]
    omega

omit [DecidableEq T] in
/-- Clearing the finitely many positive denominators preserves both the kernel
equation and strict coordinatewise positivity. -/
theorem consistent_iff_positive_rational_kernel :
    Consistent N ↔ ∃ q : T → ℚ, (∀ t, 0 < q t) ∧
      ((incidence N).map (fun z : ℤ => (z : ℚ))).mulVec q = 0 := by
  classical
  rw [consistent_iff_positive_integer_kernel]
  constructor
  · rintro ⟨x, hpos, hx⟩
    refine ⟨fun t => (x t : ℚ), fun t => Int.cast_pos.mpr (hpos t), ?_⟩
    funext p
    have h : ∑ t, incidence N p t * x t = 0 := congrFun hx p
    change ∑ t, (incidence N p t : ℚ) * (x t : ℚ) = 0
    exact_mod_cast h
  · rintro ⟨q, hpos, hq⟩
    let d := ∏ t, (q t).den
    let a (t : T) := ∏ u ∈ Finset.univ.erase t, (q u).den
    let x (t : T) : ℤ := (a t : ℤ) * (q t).num
    have hd : 0 < d := Finset.prod_pos fun t _ => (q t).den_pos
    have hscale (t : T) : (x t : ℚ) = d * q t := by
      have hf : a t * (q t).den = d :=
        Finset.prod_erase_mul _ _ (Finset.mem_univ t)
      simp [x, ← hf, mul_assoc]
    refine ⟨x, fun t => ?_, ?_⟩
    · have hp : 0 < (x t : ℚ) := hscale t ▸ mul_pos (by exact_mod_cast hd) (hpos t)
      exact_mod_cast hp
    · funext p
      change ∑ t, incidence N p t * x t = 0
      have hrow : ∑ t, (incidence N p t : ℚ) * q t = 0 := congrFun hq p
      have h : ∑ t, (incidence N p t : ℚ) * (x t : ℚ) = 0 := by
        simp_rw [hscale, mul_left_comm (incidence N p _ : ℚ) (d : ℚ)]
        rw [← Finset.mul_sum, hrow, mul_zero]
      exact_mod_cast h

end ChemPaperLib.Composition.TInvariants
