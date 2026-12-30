module

public import Chemlib.Foundations.CourantFischer
public import Mathlib.Analysis.Matrix.Spectrum

/-!
# Indexing finite Hermitian spectra

Weyl inequalities use decreasing indices. The ascending order in Hoffman–Wielandt
reverses the same list, so both matrices in a matching use the same permutation.

## Physical Scope

The matrices are Hermitian over a real or complex scalar field. No order on the
coordinate type or choice within a repeated eigenspace is required. Only the
endpoint statements require a nonempty spectrum.
- Quantities use the units and types declared by this module.
- Positivity and regularity hypotheses mark its admissible regime.
- Equations follow the stated coordinates and constitutive conventions.
- Results cover the finite or asymptotic regime in their hypotheses.
- Behavior outside those hypotheses is not inferred by these results.
-/

@[expose] public section

noncomputable section

namespace FormalChem.Foundations.SpectralIndexBridges

open Matrix Chemlib.Foundations.CourantFischer

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [RCLike K]
variable {A B : Matrix ι ι K} (hA : A.IsHermitian) (hB : B.IsHermitian)

local notation "I" => Fin (Fintype.card ι)

/-- Coordinate label assigned to each decreasing rank by Mathlib. -/
def spectralIndex (ι : Type*) [Fintype ι] : Fin (Fintype.card ι) ≃ ι :=
  Fintype.equivOfCardEq (Fintype.card_fin _)

/-- Rank of a coordinate label in the decreasing enumeration. -/
theorem eigenvalues_eq_ordered (i : ι) :
    hA.eigenvalues i = hA.eigenvalues₀ ((spectralIndex ι).symm i) := rfl

/-- Read the decreasing list using the original coordinate type. -/
theorem ordered_eq_eigenvalues (i : I) :
    hA.eigenvalues₀ i = hA.eigenvalues (spectralIndex ι i) := by
  rw [eigenvalues_eq_ordered, Equiv.symm_apply_apply]

/-- Reversing the rank yields the ascending list, including repeated values. -/
theorem ascending_eq_eigenvalues (i : I) :
    ascendingEigenvalue hA i = hA.eigenvalues (spectralIndex ι i.rev) :=
  ordered_eq_eigenvalues hA i.rev

/-- The reversed list is monotone. -/
theorem ascending_monotone : Monotone (ascendingEigenvalue hA) :=
  hA.eigenvalues₀_antitone.comp Fin.rev_anti

/-- Any enumeration of the coordinate labels differs from spectral order by a permutation. -/
theorem exists_ordering_perm (e : I ≃ ι) :
    ∃ σ : Equiv.Perm I, (∀ i, hA.eigenvalues (e (σ i)) = hA.eigenvalues₀ i) ∧
      ∀ i, hA.eigenvalues (e (σ i.rev)) = ascendingEigenvalue hA i := by
  refine ⟨(spectralIndex ι).trans e.symm, ?_, ?_⟩
  · intro i
    rw [Equiv.trans_apply, Equiv.apply_symm_apply, ← ordered_eq_eigenvalues]
  · intro i
    rw [Equiv.trans_apply, Equiv.apply_symm_apply, ← ascending_eq_eigenvalues]

/-- Bounds for every coordinate label by the last and first decreasing ranks. -/
theorem eigenvalues_bounds [Nonempty ι] (i : ι) :
    ascendingEigenvalue hA ⟨0, Fintype.card_pos⟩ ≤ hA.eigenvalues i ∧
      hA.eigenvalues i ≤ hA.eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by
  rw [eigenvalues_eq_ordered]
  constructor <;> apply hA.eigenvalues₀_antitone <;>
    simp only [Fin.le_iff_val_le_val, Fin.val_rev] <;> omega

/-- The first ascending entry attains the minimum over the original labels. -/
theorem minimum_eigenvalue [Nonempty ι] :
    IsLeast (Set.range hA.eigenvalues) (ascendingEigenvalue hA ⟨0, Fintype.card_pos⟩) :=
  ⟨⟨_, (ascending_eq_eigenvalues hA _).symm⟩, by
    rintro _ ⟨i, rfl⟩
    exact (eigenvalues_bounds hA i).1⟩

/-- The first decreasing entry attains the maximum over the original labels. -/
theorem maximum_eigenvalue [Nonempty ι] :
    IsGreatest (Set.range hA.eigenvalues) (hA.eigenvalues₀ ⟨0, Fintype.card_pos⟩) :=
  ⟨⟨_, (ordered_eq_eigenvalues hA _).symm⟩, by
    rintro _ ⟨i, rfl⟩
    exact (eigenvalues_bounds hA i).2⟩

/-- Sums of functions of the spectrum are unchanged under every permutation of ranks. -/
theorem sum_comp_perm {M : Type*} [AddCommMonoid M] (f : ℝ → M) (σ : Equiv.Perm I) :
    ∑ i, f (hA.eigenvalues₀ (σ i)) = ∑ i, f (hA.eigenvalues i) :=
  (Equiv.sum_comp σ (f ∘ hA.eigenvalues₀)).trans
    ((spectralIndex ι).symm.sum_comp (f ∘ hA.eigenvalues₀)).symm

/-- The decreasing spectrum sums to the real trace. -/
theorem sum_ordered_eq_trace : ∑ i, hA.eigenvalues₀ i = RCLike.re A.trace := by
  rw [hA.trace_eq_sum_eigenvalues, map_sum]
  simp only [RCLike.ofReal_re]
  exact sum_comp_perm hA id (Equiv.refl I)

/-- The ascending spectrum has the same trace. -/
theorem sum_ascending_eq_trace : ∑ i, ascendingEigenvalue hA i = RCLike.re A.trace :=
  (Equiv.sum_comp Fin.revPerm hA.eigenvalues₀).trans (sum_ordered_eq_trace hA)

/-- The sum of squares in the original indexing equals the trace of the square. -/
theorem sum_sq_eq_trace_sq : ∑ i, hA.eigenvalues i ^ 2 = RCLike.re (A ^ 2).trace := by
  conv_rhs => rw [hA.spectral_theorem, ← map_pow, Unitary.conjStarAlgAut_apply,
    trace_mul_cycle, Unitary.coe_star_mul_self, one_mul, sq, diagonal_mul_diagonal,
    trace_diagonal]
  simp only [Function.comp_apply, ← RCLike.ofReal_mul, map_sum, RCLike.ofReal_re, sq]

/-- The second moment is independent of increasing or decreasing spectral order. -/
theorem sum_sq_orderings :
    (∑ i, hA.eigenvalues₀ i ^ 2) = ∑ i, hA.eigenvalues i ^ 2 ∧
    (∑ i, ascendingEigenvalue hA i ^ 2) = ∑ i, hA.eigenvalues i ^ 2 :=
  ⟨sum_comp_perm hA (· ^ 2) (Equiv.refl I), sum_comp_perm hA (· ^ 2) Fin.revPerm⟩

/-- Transport a squared spectral distance with a common permutation of the two spectra. -/
theorem sum_sq_sub_perm (σ : Equiv.Perm I) :
    (∑ i, (hA.eigenvalues₀ (σ i) - hB.eigenvalues₀ (σ i)) ^ 2) =
      ∑ i, (hA.eigenvalues i - hB.eigenvalues i) ^ 2 := by
  let f := fun i => (hA.eigenvalues₀ i - hB.eigenvalues₀ i) ^ 2
  exact (Equiv.sum_comp σ f).trans ((spectralIndex ι).symm.sum_comp f).symm

/-- Hoffman–Wielandt's ascending cost in the original coordinate indexing. -/
theorem ascending_cost :
    (∑ i, (ascendingEigenvalue hA i - ascendingEigenvalue hB i) ^ 2) =
      ∑ i, (hA.eigenvalues i - hB.eigenvalues i) ^ 2 :=
  sum_sq_sub_perm hA hB Fin.revPerm

end FormalChem.Foundations.SpectralIndexBridges
