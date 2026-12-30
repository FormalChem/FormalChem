module

public import FormalChem.Foundations.Gershgorin
public import Mathlib.Analysis.Matrix.PosDef

/-!
# Weighted and interval Gershgorin certificates

A diagonal similarity rescales each off-diagonal entry by the ratio of two
weights. Entrywise errors then enlarge the radius, including a separate term
for the possible displacement of the center.

## Physical Scope

The weights are strictly positive real numbers, including positive integers
and rationals by coercion. The error bound is deterministic and implies that
each error allowance is nonnegative. Excluding zero gives invertibility.
Positive definiteness requires a Hermitian realization and discs strictly
inside the open right half-plane. The center matrix need not be Hermitian.
- Quantities use the units and types declared by this module.
- Positivity and regularity hypotheses mark its admissible regime.
- Equations follow the stated coordinates and constitutive conventions.
- Results cover the finite or asymptotic regime in their hypotheses.
- Behavior outside those hypotheses is not inferred by these results.
-/

@[expose] public section

noncomputable section

namespace FormalChem.Foundations.GershgorinCertificates

open Matrix Gershgorin
open scoped ComplexOrder

variable {n : Type*} [Fintype n] [DecidableEq n]
variable {A C : Matrix n n ℂ} {E : Matrix n n ℝ} {w : n → ℝ} {μ : ℂ}

/-- Positive diagonal change of basis with real weights. -/
def scaled (A : Matrix n n ℂ) (w : n → ℝ) : Matrix n n ℂ :=
  let D := diagonal fun i => (w i : ℂ)
  D⁻¹ * A * D

/-- Off-diagonal row sum after a change of basis. -/
def scaledRadius (A : Matrix n n ℂ) (w : n → ℝ) (i : n) : ℝ :=
  ∑ j ∈ Finset.univ.erase i, (w j / w i) * ‖A i j‖

/-- Radius about the nominal diagonal entry after both scaling and error inflation. -/
def intervalRadius (C : Matrix n n ℂ) (E : Matrix n n ℝ) (w : n → ℝ) (i : n) : ℝ :=
  E i i + ∑ j ∈ Finset.univ.erase i, (w j / w i) * (‖C i j‖ + E i j)

private theorem weights_isUnit (hw : ∀ i, 0 < w i) :
    IsUnit (diagonal fun i => (w i : ℂ)) :=
  isUnit_diagonal.mpr (Pi.isUnit_iff.mpr fun i =>
    isUnit_iff_ne_zero.mpr (Complex.ofReal_ne_zero.mpr (hw i).ne'))

/-- Diagonal similarity preserves the characteristic polynomial with all multiplicities. -/
theorem scaled_charpoly (A : Matrix n n ℂ) (hw : ∀ i, 0 < w i) :
    (scaled A w).charpoly = A.charpoly := by
  let := (weights_isUnit hw).invertible
  unfold scaled
  dsimp only
  rw [charpoly_mul_comm, ← Matrix.mul_assoc]
  simp

/-- Entry formula, including the unchanged diagonal. -/
theorem scaled_apply (A : Matrix n n ℂ) (hw : ∀ i, 0 < w i) (i j : n) :
    scaled A w i j = ((w j / w i : ℝ) : ℂ) * A i j := by
  let D := diagonal fun k => (w k : ℂ)
  let := (weights_isUnit hw).invertible
  have h : D * scaled A w = A * D := by simp [D, scaled, ← Matrix.mul_assoc]
  have hij := congrArg (fun M => M i j) h
  simp only [D, diagonal_mul, mul_diagonal] at hij
  rw [Complex.ofReal_div, div_mul_eq_mul_div, eq_div_iff (Complex.ofReal_ne_zero.mpr (hw i).ne'),
    mul_comm, hij, mul_comm]

/-- The weighted radius is the ordinary radius of the similar matrix. -/
theorem scaled_rowRadius (A : Matrix n n ℂ) (hw : ∀ i, 0 < w i) (i : n) :
    rowRadius (scaled A w) i = scaledRadius A w i := by
  apply Finset.sum_congr rfl
  intro j _
  rw [scaled_apply A hw, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (div_pos (hw j) (hw i))]

/-- Every characteristic root belongs to a weighted row disc of the original matrix. -/
theorem root_mem_scaled_disc (hw : ∀ i, 0 < w i) (hμ : A.charpoly.IsRoot μ) :
    ∃ i, ‖μ - A i i‖ ≤ scaledRadius A w i := by
  rw [← scaled_charpoly A hw] at hμ
  obtain ⟨i, hi⟩ := root_mem_row_disc hμ
  refine ⟨i, ?_⟩
  simpa only [Metric.mem_closedBall, dist_eq_norm, scaled_rowRadius A hw, scaled_apply A hw,
    div_self (hw i).ne', Complex.ofReal_one, one_mul] using hi

/-- Eigenvalue form of the weighted row bound. -/
theorem eigenvalue_mem_scaled_disc (hw : ∀ i, 0 < w i)
    (hμ : Module.End.HasEigenvalue A.toLin' μ) :
    ∃ i, ‖μ - A i i‖ ≤ scaledRadius A w i := by
  apply root_mem_scaled_disc hw
  rwa [← Matrix.charpoly_mulVecLin, ← Module.End.hasEigenvalue_iff_isRoot_charpoly]

/-- A uniform certificate for every matrix in the entrywise error bounds. -/
theorem root_mem_scaled_interval_disc (hw : ∀ i, 0 < w i)
    (herr : ∀ i j, ‖A i j - C i j‖ ≤ E i j) (hμ : A.charpoly.IsRoot μ) :
    ∃ i, ‖μ - C i i‖ ≤ intervalRadius C E w i := by
  obtain ⟨i, hi⟩ := root_mem_scaled_disc hw hμ
  have ht := dist_triangle μ (A i i) (C i i)
  simp only [dist_eq_norm] at ht
  refine ⟨i, ht.trans ?_⟩
  rw [add_comm]
  refine add_le_add (herr i i) (hi.trans (Finset.sum_le_sum fun j _ => ?_))
  apply mul_le_mul_of_nonneg_left _ (div_pos (hw j) (hw i)).le
  exact sub_le_iff_le_add'.mp ((norm_sub_norm_le _ _).trans (herr i j))

/-- Interval enclosure without a change of basis. -/
theorem root_mem_interval_disc (herr : ∀ i j, ‖A i j - C i j‖ ≤ E i j)
    (hμ : A.charpoly.IsRoot μ) :
    ∃ i, ‖μ - C i i‖ ≤ E i i + ∑ j ∈ Finset.univ.erase i, (‖C i j‖ + E i j) := by
  simpa [intervalRadius] using
    root_mem_scaled_interval_disc (w := fun _ => 1) (fun _ => one_pos) herr hμ

/-- Weighted interval enclosure for an eigenvalue given in linear-map form. -/
theorem eigenvalue_mem_scaled_interval_disc (hw : ∀ i, 0 < w i)
    (herr : ∀ i j, ‖A i j - C i j‖ ≤ E i j)
    (hμ : Module.End.HasEigenvalue A.toLin' μ) :
    ∃ i, ‖μ - C i i‖ ≤ intervalRadius C E w i := by
  apply root_mem_scaled_interval_disc hw herr
  rwa [← Matrix.charpoly_mulVecLin, ← Module.End.hasEigenvalue_iff_isRoot_charpoly]

/-- The unweighted interval discs enclose every eigenvalue of the realization. -/
theorem eigenvalue_mem_interval_disc (herr : ∀ i j, ‖A i j - C i j‖ ≤ E i j)
    (hμ : Module.End.HasEigenvalue A.toLin' μ) :
    ∃ i, ‖μ - C i i‖ ≤ E i i + ∑ j ∈ Finset.univ.erase i, (‖C i j‖ + E i j) := by
  apply root_mem_interval_disc herr
  rwa [← Matrix.charpoly_mulVecLin, ← Module.End.hasEigenvalue_iff_isRoot_charpoly]

/-- Strict dominance in modulus excludes a zero eigenvalue for every realization. -/
theorem isUnit_of_interval_dominance (hw : ∀ i, 0 < w i)
    (herr : ∀ i j, ‖A i j - C i j‖ ≤ E i j)
    (hdom : ∀ i, intervalRadius C E w i < ‖C i i‖) : IsUnit A := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro hdet
  obtain ⟨v, hv, hz⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hμ : Module.End.HasEigenvalue A.toLin' 0 :=
    Module.End.hasEigenvalue_of_hasEigenvector (x := v)
      ⟨Module.End.mem_eigenspace_iff.mpr (by simpa using hz), hv⟩
  obtain ⟨i, hi⟩ := eigenvalue_mem_scaled_interval_disc hw herr hμ
  exact (hdom i).not_ge (by simpa using hi)

/-- Strict dominance by the real part certifies positivity of every Hermitian realization. -/
theorem posDef_of_interval_dominance (hA : A.IsHermitian) (hw : ∀ i, 0 < w i)
    (herr : ∀ i j, ‖A i j - C i j‖ ≤ E i j)
    (hdom : ∀ i, intervalRadius C E w i < (C i i).re) : A.PosDef := by
  apply hA.posDef_iff_eigenvalues_pos.mpr
  intro k
  have hμ : A.charpoly.IsRoot (hA.eigenvalues k : ℂ) := by
    apply Polynomial.isRoot_of_mem_roots
    rw [hA.roots_charpoly_eq_eigenvalues]
    exact Multiset.mem_map.mpr ⟨k, Finset.mem_univ _, rfl⟩
  obtain ⟨i, hi⟩ := root_mem_scaled_interval_disc hw herr hμ
  have h := (neg_le_abs _).trans (Complex.abs_re_le_norm ((hA.eigenvalues k : ℂ) - C i i))
  rw [Complex.sub_re, Complex.ofReal_re] at h
  linarith only [h, hi, hdom i]

/-- Exact weighted diagonal dominance in modulus implies nonsingularity. -/
theorem isUnit_of_scaled_dominance (hw : ∀ i, 0 < w i)
    (hdom : ∀ i, scaledRadius A w i < ‖A i i‖) : IsUnit A :=
  isUnit_of_interval_dominance hw (C := A) (E := 0) (by simp)
    (by simpa [intervalRadius, scaledRadius] using hdom)

/-- Exact weighted diagonal dominance with positive diagonal implies positive definiteness. -/
theorem posDef_of_scaled_dominance (hA : A.IsHermitian) (hw : ∀ i, 0 < w i)
    (hdom : ∀ i, scaledRadius A w i < (A i i).re) : A.PosDef :=
  posDef_of_interval_dominance hA hw (C := A) (E := 0) (by simp)
    (by simpa [intervalRadius, scaledRadius] using hdom)

/-- Diagonal scaling with natural number weights. -/
def scaledNat (A : Matrix n n ℂ) (w : n → ℕ) : Matrix n n ℂ :=
  scaled A fun i => (w i : ℝ)

/-- Interval radius with natural number weights and real division. -/
def intervalRadiusNat (C : Matrix n n ℂ) (E : Matrix n n ℝ) (w : n → ℕ) : n → ℝ :=
  intervalRadius C E fun i => (w i : ℝ)

/-- Eigenvalue enclosure for positive natural number weights. -/
theorem eigenvalue_mem_interval_disc_nat {w : n → ℕ} (hw : ∀ i, 0 < w i)
    (herr : ∀ i j, ‖A i j - C i j‖ ≤ E i j)
    (hμ : Module.End.HasEigenvalue A.toLin' μ) :
    ∃ i, ‖μ - C i i‖ ≤ intervalRadiusNat C E w i :=
  eigenvalue_mem_scaled_interval_disc (w := fun i => (w i : ℝ))
    (fun i => Nat.cast_pos.mpr (hw i)) herr hμ

/-- Strict interval dominance with positive natural number weights certifies positivity. -/
theorem posDef_of_interval_dominance_nat {w : n → ℕ} (hA : A.IsHermitian)
    (hw : ∀ i, 0 < w i) (herr : ∀ i j, ‖A i j - C i j‖ ≤ E i j)
    (hdom : ∀ i, intervalRadiusNat C E w i < (C i i).re) : A.PosDef :=
  posDef_of_interval_dominance (w := fun i => (w i : ℝ)) hA
    (fun i => Nat.cast_pos.mpr (hw i)) herr hdom

/-- Diagonal scaling with integer weights. -/
def scaledInt (A : Matrix n n ℂ) (w : n → ℤ) : Matrix n n ℂ :=
  scaled A fun i => (w i : ℝ)

/-- Interval radius with integer weights and real division. -/
def intervalRadiusInt (C : Matrix n n ℂ) (E : Matrix n n ℝ) (w : n → ℤ) : n → ℝ :=
  intervalRadius C E fun i => (w i : ℝ)

/-- Eigenvalue enclosure for positive integer weights. -/
theorem eigenvalue_mem_interval_disc_int {w : n → ℤ} (hw : ∀ i, 0 < w i)
    (herr : ∀ i j, ‖A i j - C i j‖ ≤ E i j)
    (hμ : Module.End.HasEigenvalue A.toLin' μ) :
    ∃ i, ‖μ - C i i‖ ≤ intervalRadiusInt C E w i :=
  eigenvalue_mem_scaled_interval_disc (w := fun i => (w i : ℝ))
    (fun i => Int.cast_pos.mpr (hw i)) herr hμ

/-- Strict interval dominance with positive integer weights certifies positivity. -/
theorem posDef_of_interval_dominance_int {w : n → ℤ} (hA : A.IsHermitian)
    (hw : ∀ i, 0 < w i) (herr : ∀ i j, ‖A i j - C i j‖ ≤ E i j)
    (hdom : ∀ i, intervalRadiusInt C E w i < (C i i).re) : A.PosDef :=
  posDef_of_interval_dominance (w := fun i => (w i : ℝ)) hA
    (fun i => Int.cast_pos.mpr (hw i)) herr hdom

/-- Diagonal scaling with rational weights. -/
def scaledRat (A : Matrix n n ℂ) (w : n → ℚ) : Matrix n n ℂ :=
  scaled A fun i => (w i : ℝ)

/-- Interval radius with rational weights and real division. -/
def intervalRadiusRat (C : Matrix n n ℂ) (E : Matrix n n ℝ) (w : n → ℚ) : n → ℝ :=
  intervalRadius C E fun i => (w i : ℝ)

/-- Eigenvalue enclosure for positive rational weights. -/
theorem eigenvalue_mem_interval_disc_rat {w : n → ℚ} (hw : ∀ i, 0 < w i)
    (herr : ∀ i j, ‖A i j - C i j‖ ≤ E i j)
    (hμ : Module.End.HasEigenvalue A.toLin' μ) :
    ∃ i, ‖μ - C i i‖ ≤ intervalRadiusRat C E w i :=
  eigenvalue_mem_scaled_interval_disc (w := fun i => (w i : ℝ))
    (fun i => Rat.cast_pos.mpr (hw i)) herr hμ

/-- Strict interval dominance with positive rational weights certifies positivity. -/
theorem posDef_of_interval_dominance_rat {w : n → ℚ} (hA : A.IsHermitian)
    (hw : ∀ i, 0 < w i) (herr : ∀ i j, ‖A i j - C i j‖ ≤ E i j)
    (hdom : ∀ i, intervalRadiusRat C E w i < (C i i).re) : A.PosDef :=
  posDef_of_interval_dominance (w := fun i => (w i : ℝ)) hA
    (fun i => Rat.cast_pos.mpr (hw i)) herr hdom

end FormalChem.Foundations.GershgorinCertificates
