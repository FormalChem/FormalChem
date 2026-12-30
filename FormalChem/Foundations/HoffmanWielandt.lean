module

public import FormalChem.Foundations.WeylInequalities
public import Mathlib.Analysis.Convex.Birkhoff
public import Mathlib.Algebra.Order.Rearrangement
public import Mathlib.Analysis.Matrix.Normed

/-! # The Hermitian Hoffman–Wielandt inequality

The squared moduli of the unitary transition matrix between two orthonormal
eigenbases of Hermitian matrices give a doubly stochastic coupling of their real
spectra. Its quadratic transport cost is exactly the squared Frobenius distance.
The Birkhoff–von Neumann decomposition and the rearrangement inequality identify
the ascending real spectral sorting as the optimal coupling, including ties.

Reference: R. Bhatia, *Matrix Analysis* (1997), Chapter 7.

## Physical Scope
- Quantities use the units and types declared by this module.
- Positivity and regularity hypotheses mark its admissible regime.
- Equations follow the stated coordinates and constitutive conventions.
- Results cover the finite or asymptotic regime in their hypotheses.
- Behavior outside those hypotheses is not inferred by these results.
-/

@[expose] public section

noncomputable section

namespace FormalChem.Foundations.HoffmanWielandt

open Matrix Chemlib.Foundations.CourantFischer
open scoped Matrix.Norms.Frobenius ComplexConjugate

variable {n K : Type*} [Fintype n] [DecidableEq n] [RCLike K]
local notation "I" => Fin (Fintype.card n)
local notation "Mat" => Matrix n n K

/-- Squared overlaps of the columns of two unitary eigenbasis matrices. -/
def overlap (U V : unitary (Matrix n n K)) : Matrix n n ℝ :=
  fun i j => ‖((star U * V : unitary _) : Mat) i j‖ ^ 2

/-- Each row and each column of the squared overlap matrix sums to one. -/
theorem overlap_doublyStochastic (U V : unitary (Matrix n n K)) :
    overlap U V ∈ doublyStochastic ℝ n := by
  let W := star U * V
  apply mem_doublyStochastic_iff_sum.mpr
  refine ⟨fun _ _ => sq_nonneg _, fun i => ?_, fun j => ?_⟩
  · have h := congrArg (fun X : Mat => RCLike.re (X i i)) (Unitary.coe_mul_star_self W)
    simpa only [overlap, W, Unitary.coe_star, star_eq_conjTranspose, Matrix.mul_apply,
        conjTranspose_apply,
      RCLike.star_def, RCLike.mul_conj, ← RCLike.ofReal_pow, map_sum, RCLike.ofReal_re,
      Matrix.one_apply_eq, RCLike.one_re] using h
  · have h := congrArg (fun X : Mat => RCLike.re (X j j)) (Unitary.coe_star_mul_self W)
    simpa only [overlap, W, Unitary.coe_star, star_eq_conjTranspose, Matrix.mul_apply,
        conjTranspose_apply,
      RCLike.star_def, RCLike.conj_mul, ← RCLike.ofReal_pow, map_sum, RCLike.ofReal_re,
      Matrix.one_apply_eq, RCLike.one_re] using h

private theorem frobenius_sq (X : Mat) : ‖X‖ ^ 2 = ∑ i, ∑ j, ‖X i j‖ ^ 2 := by
  rw [frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]
  simp only [Real.rpow_two]

private theorem trace_pair (X Y : Mat) (U V : unitary Mat) :
    (X * Yᴴ).trace =
      ∑ i, ∑ j, ((star U : Mat) * X * V) i j * star (((star U : Mat) * Y * V) i j) := by
  let P := (star U : Mat) * X * V
  let Q := (star U : Mat) * Y * V
  change _ = ∑ i, ∑ j, P i j * star (Q i j)
  change _ = (P * Qᴴ).trace
  have hV : (V : Mat) * (V : Mat)ᴴ = 1 := Unitary.coe_mul_star_self V
  have hU : (U : Mat) * (star U : Mat) = 1 := Unitary.coe_mul_star_self U
  have hs : (star U : Mat)ᴴ = (U : Mat) := star_star (U : Mat)
  simp only [P, Q, conjTranspose_mul, hs]
  calc
    _ = (((U : Mat) * (star U : Mat)) * (X * Yᴴ)).trace := by rw [hU, one_mul]
    _ = (((star U : Mat) * (X * Yᴴ)) * U).trace := by
        rw [trace_mul_cycle (star U : Mat) _ (U : Mat)]
    _ = _ := by simp only [Matrix.mul_assoc, ← Matrix.mul_assoc (V : Mat) (V : Mat)ᴴ,
      hV, one_mul]

variable {A B : Matrix n n K} (hA : A.IsHermitian) (hB : B.IsHermitian)

private theorem mixed_left (V : unitary Mat) :
    (star hA.eigenvectorUnitary : Mat) * A * V =
      diagonal ((RCLike.ofReal : ℝ → K) ∘ hA.eigenvalues) *
          ((star hA.eigenvectorUnitary : Mat) * V) := by
  rw [← hA.conjStarAlgAut_star_eigenvectorUnitary, Unitary.conjStarAlgAut_star_apply]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (hA.eigenvectorUnitary : Mat) (star hA.eigenvectorUnitary : Mat),
    show (hA.eigenvectorUnitary : Mat) * star (hA.eigenvectorUnitary : Mat) = 1 from
      Unitary.coe_mul_star_self hA.eigenvectorUnitary, one_mul]

private theorem mixed_right (U : unitary Mat) :
    (star U : Mat) * B * hB.eigenvectorUnitary =
      ((star U : Mat) * hB.eigenvectorUnitary) * diagonal ((RCLike.ofReal : ℝ →
          K) ∘ hB.eigenvalues) := by
  rw [← hB.conjStarAlgAut_star_eigenvectorUnitary, Unitary.conjStarAlgAut_star_apply]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (hB.eigenvectorUnitary : Mat) (star hB.eigenvectorUnitary : Mat),
    show (hB.eigenvectorUnitary : Mat) * star (hB.eigenvectorUnitary : Mat) = 1 from
      Unitary.coe_mul_star_self hB.eigenvectorUnitary, one_mul]

private theorem scalar_pair (a b : ℝ) (z : K) :
    (a : K) * z * ((b : K) * conj z) = ((‖z‖ ^ 2 : ℝ) : K) * (a * (b : K)) := by
  rw [RCLike.ofReal_pow, ← RCLike.mul_conj]
  ring

/-- The trace pairing as an overlap-weighted sum of products of real eigenvalues. -/
theorem trace_mul_eq_overlap_sum :
    (A * B).trace = ((∑ i, ∑ j, overlap hA.eigenvectorUnitary hB.eigenvectorUnitary i j *
      (hA.eigenvalues i * hB.eigenvalues j) : ℝ) : K) := by
  conv_lhs => rw [← hB.eq, trace_pair _ _ hA.eigenvectorUnitary hB.eigenvectorUnitary,
    mixed_left hA, mixed_right hB]
  push_cast
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp only [diagonal_mul, mul_diagonal, Function.comp_apply, star_mul, RCLike.star_def,
    RCLike.conj_ofReal, overlap, Submonoid.coe_mul, Unitary.coe_star]
  exact scalar_pair _ _ _

/-- Expressing the difference in the two eigenbases gives its exact quadratic cost. -/
theorem frobenius_sq_eq_overlap_sum :
    ‖A - B‖ ^ 2 = ∑ i, ∑ j, overlap hA.eigenvectorUnitary hB.eigenvectorUnitary i j *
      (hA.eigenvalues i - hB.eigenvalues j) ^ 2 := by
  let X := A - B
  let T := (star hA.eigenvectorUnitary : Mat) * X * hB.eigenvectorUnitary
  have hs (M : Mat) : RCLike.re (M * Mᴴ).trace = ∑ i, ∑ j, ‖M i j‖ ^ 2 := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, conjTranspose_apply, RCLike.star_def,
      RCLike.mul_conj, ← RCLike.ofReal_pow, map_sum, RCLike.ofReal_re]
  have he := trace_pair X X hA.eigenvectorUnitary hB.eigenvectorUnitary
  change (X * Xᴴ).trace = (T * Tᴴ).trace at he
  rw [frobenius_sq, ← hs X, he, hs]
  have ht : T = diagonal ((RCLike.ofReal : ℝ → K) ∘ hA.eigenvalues) *
      ((star hA.eigenvectorUnitary : Mat) * hB.eigenvectorUnitary) -
      ((star hA.eigenvectorUnitary : Mat) * hB.eigenvectorUnitary) *
      diagonal ((RCLike.ofReal : ℝ → K) ∘ hB.eigenvalues) := by
    simp only [T, X, mul_sub, sub_mul, mixed_left hA, mixed_right hB]
  rw [ht]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp only [Matrix.sub_apply, diagonal_mul, mul_diagonal, Function.comp_apply, overlap,
    Submonoid.coe_mul, Unitary.coe_star]
  rw [mul_comm _ (RCLike.ofReal (hB.eigenvalues j)), ← sub_mul, ← RCLike.ofReal_sub,
    norm_mul, RCLike.norm_ofReal, mul_pow, sq_abs, mul_comm]

/-- Evaluating any cost on a Birkhoff decomposition gives its average over matchings. -/
private theorem permutation_average (c : n → n → ℝ) (w : Equiv.Perm n → ℝ) :
    (∑ i, ∑ j, (∑ σ : Equiv.Perm n, w σ • σ.permMatrix ℝ) i j * c i j) =
      ∑ σ, w σ * ∑ i, c i (σ i) := by
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul]
  calc
    _ = ∑ i, ∑ σ : Equiv.Perm n, ∑ j, w σ * σ.permMatrix ℝ i j * c i j := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
    _ = _ := by
      rw [Finset.sum_comm]
      simp [Equiv.toPEquiv_apply, mul_ite, ite_mul, Finset.mul_sum]

/-- The identity coupling attains the maximum product pairing among doubly
stochastic matrices whenever the two lists vary in the same order. -/
theorem doublyStochastic_rearrangement {f g : n → ℝ} (hfg : Monovary f g)
    {D : Matrix n n ℝ} (hD : D ∈ doublyStochastic ℝ n) :
    (∑ i, ∑ j, D i j * (f i * g j)) ≤ ∑ i, f i * g i := by
  obtain ⟨w, hw, hsum, rfl⟩ := exists_eq_sum_perm_of_mem_doublyStochastic hD
  rw [permutation_average (fun i j => f i * g j)]
  calc
    _ ≤ ∑ σ, w σ * ∑ i, f i * g i := Finset.sum_le_sum fun σ _ =>
      mul_le_mul_of_nonneg_left (hfg.sum_mul_comp_perm_le_sum_mul (σ := σ)) (hw σ)
    _ = _ := by rw [← Finset.sum_mul, hsum, one_mul]

/-- The maximum is attained, even when the common index type is empty. -/
theorem doublyStochastic_maximum {f g : n → ℝ} (hfg : Monovary f g) :
    IsGreatest {r | ∃ D ∈ doublyStochastic ℝ n, (∑ i, ∑ j, D i j * (f i * g j)) = r}
      (∑ i, f i * g i) := by
  constructor
  · refine ⟨1, (doublyStochastic ℝ n).one_mem, ?_⟩
    simp [Matrix.one_apply, ite_mul]
  · rintro _ ⟨D, hD, rfl⟩
    exact doublyStochastic_rearrangement hfg hD

section
omit [DecidableEq n]

private theorem cost_expansion (f g : n → ℝ) (σ : Equiv.Perm n) :
    (∑ i, (f i - g (σ i)) ^ 2) =
      (∑ i, f i ^ 2) + (∑ i, g i ^ 2) - 2 * ∑ i, f i * g (σ i) := by
  rw [← Equiv.sum_comp σ (fun i => g i ^ 2), Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

private theorem optimal_cost {f g : n → ℝ} (hfg : Monovary f g) (σ : Equiv.Perm n) :
    (∑ i, (f i - g i) ^ 2) ≤ ∑ i, (f i - g (σ i)) ^ 2 := by
  have hid := cost_expansion f g (Equiv.refl n)
  rw [cost_expansion]
  simp only [Equiv.refl_apply] at hid
  linarith only [hid, hfg.sum_mul_comp_perm_le_sum_mul (σ := σ)]

private theorem optimal_cost_eq_iff {f g : n → ℝ} (hfg : Monovary f g) (σ : Equiv.Perm n) :
    (∑ i, (f i - g (σ i)) ^ 2) = (∑ i, (f i - g i) ^ 2) ↔ Monovary f (g ∘ σ) := by
  have hid := cost_expansion f g (Equiv.refl n)
  simp only [Equiv.refl_apply] at hid
  rw [cost_expansion, hid, ← hfg.sum_mul_comp_perm_eq_sum_mul_iff (σ := σ)]
  constructor <;> intro h <;> linarith only [h]

end

/-- Matching spectra in ascending order minimizes the sum of squared displacements. -/
theorem optimal_matching (σ : Equiv.Perm I) :
    (∑ i, (ascendingEigenvalue hA i - ascendingEigenvalue hB i) ^ 2) ≤
      ∑ i, (ascendingEigenvalue hA i - ascendingEigenvalue hB (σ i)) ^ 2 :=
  optimal_cost ((hA.eigenvalues₀_antitone.comp Fin.rev_anti).monovary
    (hB.eigenvalues₀_antitone.comp Fin.rev_anti)) σ

private theorem eigenvalues_monovary : Monovary hA.eigenvalues hB.eigenvalues :=
  (hA.eigenvalues₀_antitone.monovary hB.eigenvalues₀_antitone).comp_right
    (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))).symm

private theorem ascending_cost :
    (∑ i, (ascendingEigenvalue hA i - ascendingEigenvalue hB i) ^ 2) =
      ∑ i, (hA.eigenvalues i - hB.eigenvalues i) ^ 2 := by
  let f := fun i : I => (hA.eigenvalues₀ i - hB.eigenvalues₀ i) ^ 2
  exact (Equiv.sum_comp Fin.revPerm f).trans
    ((Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))).symm.sum_comp f).symm

/-- The squared Hoffman–Wielandt bound for all finite Hermitian matrices. -/
theorem hoffman_wielandt_sq :
    (∑ i, (ascendingEigenvalue hA i - ascendingEigenvalue hB i) ^ 2) ≤ ‖A - B‖ ^ 2 := by
  obtain ⟨w, hw, hsum, hdecomp⟩ := exists_eq_sum_perm_of_mem_doublyStochastic
    (overlap_doublyStochastic hA.eigenvectorUnitary hB.eigenvectorUnitary)
  rw [ascending_cost, frobenius_sq_eq_overlap_sum hA hB, ← hdecomp,
    permutation_average (fun i j => (hA.eigenvalues i - hB.eigenvalues j) ^ 2)]
  calc
    _ = ∑ σ, w σ * ∑ i, (hA.eigenvalues i - hB.eigenvalues i) ^ 2 := by
      rw [← Finset.sum_mul, hsum, one_mul]
    _ ≤ _ := Finset.sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left
      (optimal_cost (eigenvalues_monovary hA hB) σ) (hw σ)

/-- Equality holds exactly when the overlap matrix is a convex combination of
permutations that pair the two spectra in the same order. Ties are permitted. -/
theorem hoffman_wielandt_eq_iff :
    (∑ i, (ascendingEigenvalue hA i - ascendingEigenvalue hB i) ^ 2) = ‖A - B‖ ^ 2 ↔
      ∃ w : Equiv.Perm n → ℝ, (∀ σ, 0 ≤ w σ) ∧ ∑ σ, w σ = 1 ∧
        (∑ σ, w σ • σ.permMatrix ℝ) = overlap hA.eigenvectorUnitary hB.eigenvectorUnitary ∧
        ∀ σ, 0 < w σ → Monovary hA.eigenvalues (hB.eigenvalues ∘ σ) := by
  let cost := fun σ : Equiv.Perm n => ∑ i, (hA.eigenvalues i - hB.eigenvalues (σ i)) ^ 2
  let m := ∑ i, (hA.eigenvalues i - hB.eigenvalues i) ^ 2
  have gap (σ : Equiv.Perm n) : 0 ≤ cost σ - m :=
    sub_nonneg.mpr (optimal_cost (eigenvalues_monovary hA hB) σ)
  have avg (w : Equiv.Perm n → ℝ) (hsum : ∑ σ, w σ = 1)
      (hD : (∑ σ, w σ • σ.permMatrix ℝ) = overlap hA.eigenvectorUnitary hB.eigenvectorUnitary) :
      ∑ σ, w σ * (cost σ - m) = ‖A - B‖ ^ 2 - m := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum, one_mul]
    rw [frobenius_sq_eq_overlap_sum hA hB, ← hD, permutation_average
      (fun i j => (hA.eigenvalues i - hB.eigenvalues j) ^ 2)]
  rw [ascending_cost]
  change m = _ ↔ _
  constructor
  · intro he
    obtain ⟨w, hw, hsum, hD⟩ := exists_eq_sum_perm_of_mem_doublyStochastic
      (overlap_doublyStochastic hA.eigenvectorUnitary hB.eigenvectorUnitary)
    refine ⟨w, hw, hsum, hD, fun σ hσ => ?_⟩
    have hz := (avg w hsum hD).trans (sub_eq_zero.mpr he.symm)
    have hzσ := (Finset.sum_eq_zero_iff_of_nonneg (fun τ _ => mul_nonneg (hw τ) (gap τ))).mp
      hz σ (Finset.mem_univ _)
    exact (optimal_cost_eq_iff (eigenvalues_monovary hA hB) σ).mp
      (sub_eq_zero.mp ((mul_eq_zero.mp hzσ).resolve_left hσ.ne'))
  · rintro ⟨w, hw, hsum, hD, horder⟩
    apply Eq.symm
    apply sub_eq_zero.mp
    rw [← avg w hsum hD]
    apply Finset.sum_eq_zero
    intro σ _
    rcases (hw σ).eq_or_lt with he | he
    · rw [← he, zero_mul]
    · have heq : cost σ = m :=
        (optimal_cost_eq_iff (eigenvalues_monovary hA hB) σ).mpr (horder σ he)
      rw [heq, sub_self, mul_zero]

/-- Eigenvalues in ascending order, with the Euclidean metric on the spectrum. -/
def sortedSpectrum (A : {M : Matrix n n K // M.IsHermitian}) : EuclideanSpace ℝ I :=
  WithLp.toLp 2 (ascendingEigenvalue A.property)

/-- Euclidean spectral displacement is bounded by Frobenius displacement. -/
theorem hoffman_wielandt :
    ‖sortedSpectrum ⟨A, hA⟩ - sortedSpectrum ⟨B, hB⟩‖ ≤ ‖A - B‖ := by
  rw [PiLp.norm_eq_of_L2, Real.sqrt_le_iff]
  refine ⟨norm_nonneg _, ?_⟩
  simpa [sortedSpectrum, Real.norm_eq_abs, sq_abs] using hoffman_wielandt_sq hA hB

/-- The sorted eigenvalue map is 1-Lipschitz for the Frobenius metric. -/
theorem sortedSpectrum_lipschitz :
    LipschitzWith 1 (sortedSpectrum (n := n) (K := K)) := by
  apply LipschitzWith.of_dist_le_mul
  intro A B
  simpa only [NNReal.coe_one, one_mul, Subtype.dist_eq, dist_eq_norm] using
    hoffman_wielandt A.property B.property

/-- The same ordered spectrum satisfies Weyl's coordinatewise operator-norm bound. -/
theorem weyl_coordinate_bound (i : I) :
    |ascendingEigenvalue hA i - ascendingEigenvalue hB i| ≤
      ‖(A - B).toEuclideanLin.toContinuousLinearMap‖ := by
  have he := WeylInequalities.weyl_perturbation_norm hB (hA.sub hB) i.rev
  simpa only [add_sub_cancel, ascendingEigenvalue] using he

end FormalChem.Foundations.HoffmanWielandt
