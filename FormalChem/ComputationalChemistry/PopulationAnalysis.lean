module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Basic.Real.Basic

/-!
# Population analysis and charge partitioning

In a finite real atomic basis, a diagonal selector assigns each basis function
to its atom. Mulliken populations resolve the density-overlap trace using these
selectors. For a single determinant, orbital normalization fixes the trace.
The assigned charges depend on the choice of basis across atoms and carry no
claim of physical uniqueness.

Reference: Szabo and Ostlund, Modern Quantum Chemistry (1989), Ch. 3.

## Physical Scope
- Quantities use the units and types declared by this module.
- Positivity and regularity hypotheses mark its admissible regime.
- Equations follow the stated coordinates and constitutive conventions.
- Results cover the finite or asymptotic regime in their hypotheses.
- Behavior outside those hypotheses is not inferred by these results.
-/

@[expose] public section

namespace FormalChem.ComputationalChemistry.PopulationAnalysis

noncomputable section

open Finset
open scoped Matrix

variable {n m k : ℕ}

/-- Coordinate projector onto the basis functions assigned to atom a. -/
def atomProjector (atomOf : Fin n → Fin m) (a : Fin m) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal fun i => if atomOf i = a then 1 else 0

/-- Trace contribution selected by one atom. -/
def population (atomOf : Fin n → Fin m) (P S : Matrix (Fin n) (Fin n) ℝ) (a : Fin m) : ℝ :=
  (atomProjector atomOf a * (P * S)).trace

/-- Nuclear charge less the electron population assigned to that atom. -/
def charge (atomOf : Fin n → Fin m) (Z : Fin m → ℝ) (P S : Matrix (Fin n) (Fin n) ℝ)
    (a : Fin m) : ℝ := Z a - population atomOf P S a

variable (atomOf : Fin n → Fin m) (P S : Matrix (Fin n) (Fin n) ℝ)

/-- Atomic population as a diagonal sum. -/
theorem population_eq_sum_diagonal (a : Fin m) :
    population atomOf P S a = ∑ i with atomOf i = a, (P * S) i i := by
  simp [population, atomProjector, Matrix.trace, Matrix.diag, Matrix.diagonal_mul,
    Finset.sum_filter, ite_mul]

/-- Total population equals the density-overlap trace. -/
theorem sum_population_eq_trace :
    ∑ a, population atomOf P S a = (P * S).trace := by
  simp_rw [population_eq_sum_diagonal]
  exact Finset.sum_fiberwise univ atomOf (fun i => (P * S) i i)

/-- The atomic populations sum to the electron count. -/
theorem sum_population_eq_electron_count (electrons : ℝ) (h : (P * S).trace = electrons) :
    ∑ a, population atomOf P S a = electrons :=
  (sum_population_eq_trace atomOf P S).trans h

/-- Atomic charges sum to the molecular charge. -/
theorem sum_charge_eq_molecular_charge (Z : Fin m → ℝ) (electrons : ℝ)
    (h : (P * S).trace = electrons) :
    ∑ a, charge atomOf Z P S a = (∑ a, Z a) - electrons := by
  simp only [charge, Finset.sum_sub_distrib, sum_population_eq_electron_count atomOf P
    S electrons h]

/-- Separation of net and overlap populations. -/
theorem population_eq_net_add_overlap (a : Fin m) :
    population atomOf P S a = (∑ i with atomOf i = a, P i i * S i i) +
      ∑ i with atomOf i = a, ∑ j ∈ univ.erase i, P i j * S j i := by
  rw [population_eq_sum_diagonal, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_apply, add_comm]
  exact (univ.sum_erase_add (fun j => P i j * S j i) (mem_univ i)).symm

/-- Each endpoint receives half the sum of the two directed overlap terms. -/
theorem population_eq_net_add_half_pair_overlap (hP : P.IsSymm) (hS : S.IsSymm) (a : Fin m) :
    population atomOf P S a = (∑ i with atomOf i = a, P i i * S i i) +
      ∑ i with atomOf i = a, ∑ j ∈ univ.erase i, (P i j * S j i + P j i * S i j) / 2 := by
  rw [population_eq_net_add_overlap]
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hP.apply i j, hS.apply i j]
  ring

/-- Atomic population in an orthonormal basis. -/
theorem population_orthonormal_basis (a : Fin m) :
    population atomOf P 1 a = ∑ i with atomOf i = a, P i i := by
  simp [population_eq_sum_diagonal]

/-- Trace of the orbital density. -/
theorem orbital_density_trace (C : Matrix (Fin n) (Fin k) ℝ) (h : Cᵀ * S * C = 1) :
    (C * Cᵀ * S).trace = (k : ℝ) := by
  rw [Matrix.mul_assoc, Matrix.trace_mul_comm, h]
  simp

/-- Trace of the closed-shell density. -/
theorem closed_shell_density_trace (C : Matrix (Fin n) (Fin k) ℝ) (h : Cᵀ * S * C = 1) :
    (((2 : ℝ) • (C * Cᵀ)) * S).trace = 2 * (k : ℝ) := by
  rw [Matrix.smul_mul, Matrix.trace_smul, orbital_density_trace S C h, smul_eq_mul]

variable (U : Matrix (Fin n) (Fin n) ℝ)

/-- Transformation law for the density-overlap product. -/
theorem transformed_density_overlap (hU : IsUnit U.det) :
    (U⁻¹ * P * (U⁻¹)ᵀ) * (Uᵀ * S * U) = U⁻¹ * (P * S) * U := by
  have hcancel : (U⁻¹)ᵀ * Uᵀ = 1 := by
    rw [← Matrix.transpose_mul, U.mul_nonsing_inv hU, Matrix.transpose_one]
  calc
    _ = (U⁻¹ * P) * ((U⁻¹)ᵀ * Uᵀ) * (S * U) := by simp only [Matrix.mul_assoc]
    _ = _ := by simp [hcancel, Matrix.mul_assoc]

/-- Block-diagonal maps commute with atomic projectors. -/
theorem atomProjector_commutes_of_block_diagonal
    (hblock : ∀ i j, atomOf i ≠ atomOf j → U i j = 0) (a : Fin m) :
    U * atomProjector atomOf a = atomProjector atomOf a * U := by
  ext i j
  by_cases h : atomOf i = atomOf j
  · simp [atomProjector, Matrix.mul_diagonal, Matrix.diagonal_mul, h, mul_comm]
  · simp [atomProjector, Matrix.mul_diagonal, Matrix.diagonal_mul, hblock i j h]

/-- Within-atom basis changes preserve atomic populations. -/
theorem population_invariant_within_atom (hU : IsUnit U.det)
    (hblock : ∀ i j, atomOf i ≠ atomOf j → U i j = 0) (a : Fin m) :
    population atomOf (U⁻¹ * P * (U⁻¹)ᵀ) (Uᵀ * S * U) a = population atomOf P S a := by
  unfold population
  rw [transformed_density_overlap P S U hU, ← Matrix.mul_assoc,
    Matrix.trace_mul_comm _ U]
  simp only [← Matrix.mul_assoc, atomProjector_commutes_of_block_diagonal atomOf U hblock,
    U.mul_nonsing_inv_cancel_right _ hU]

/-- Within-atom basis changes preserve atomic charges. -/
theorem charge_invariant_within_atom (Z : Fin m → ℝ) (hU : IsUnit U.det)
    (hblock : ∀ i j, atomOf i ≠ atomOf j → U i j = 0) (a : Fin m) :
    charge atomOf Z (U⁻¹ * P * (U⁻¹)ᵀ) (Uᵀ * S * U) a = charge atomOf Z P S a := by
  simp only [charge, population_invariant_within_atom atomOf P S U hU hblock]

/-- A proper rotation of the two basis functions, one on each atom. -/
def mixingRotation : Matrix (Fin 2) (Fin 2) ℝ := !![3/5, -(4/5); 4/5, 3/5]

/-- The example mixing rotation is orthogonal. -/
theorem mixingRotation_orthogonal :
    mixingRotationᵀ * mixingRotation = 1 ∧ mixingRotation.det = 1 ∧ mixingRotation 1 0 ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [mixingRotation, Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.one_apply, Fin.sum_univ_two]
  · norm_num [mixingRotation, Matrix.det_fin_two]
  · norm_num [mixingRotation]

/-- One occupied orbital localized on atom zero before the basis change. -/
def localizedOrbital : Matrix (Fin 2) (Fin 1) ℝ :=
  Matrix.of fun i _ => if i = 0 then 1 else 0

/-- Mixing orbitals across atoms changes the charge. -/
theorem mixingRotation_strictly_changes_charge :
    let P := localizedOrbital * localizedOrbitalᵀ
    let U := mixingRotation
    charge id (fun _ => 1) P 1 0 <
      charge id (fun _ => 1) (U⁻¹ * P * (U⁻¹)ᵀ) (Uᵀ * 1 * U) 0 := by
  dsimp only
  have horth := mixingRotation_orthogonal.1
  rw [Matrix.inv_eq_left_inv horth, Matrix.transpose_transpose, Matrix.mul_one, horth]
  norm_num [charge, population_orthonormal_basis, Finset.sum_filter, Fin.sum_univ_two,
    Matrix.mul_apply, Matrix.transpose_apply, localizedOrbital, mixingRotation]

end

end FormalChem.ComputationalChemistry.PopulationAnalysis
