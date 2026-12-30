module

public import FormalChem.MaterialsAndSolidState.CrystallographyD

/-!
# Static structure factor of a finite planar configuration

## Physical Scope

There are N > 0 point scatterers of equal unit weight in the Euclidean plane.
The wave vector is in angular units. We square the norm of the coherent amplitude
and divide by N, retaining the self terms and the forward peak. No ensemble average,
continuum approximation or thermodynamic limit is taken.

For the A₂ peak calculation the positions have integer coordinates in the primitive
basis. Any finite choice of sites is allowed. The argument also permits repeated sites.
- Quantities use the units and types declared by this module.
- Positivity and regularity hypotheses mark its admissible regime.
- Equations follow the stated coordinates and constitutive conventions.
- Results cover the finite or asymptotic regime in their hypotheses.
- Behavior outside those hypotheses is not inferred by these results.
-/

@[expose] public section

noncomputable section

namespace FormalChem.StatisticalMechanics.StructureFactor2D

open FormalChem.MaterialsAndSolidState.CrystallographyD
open scoped ComplexConjugate

/-- Cartesian plane for positions and angular wave vectors. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

variable {N : ℕ}

/-- Squared modulus of the finite scattering amplitude per particle. -/
def structureFactor2D (r : Fin N → Plane) (k : Plane) : ℝ :=
  ‖∑ j, Complex.exp (-Complex.I * (inner ℝ k (r j) : ℂ))‖ ^ 2 / (N : ℝ)

/-- Nonnegativity follows directly from the squared amplitude. -/
theorem structureFactor2D_nonneg (r : Fin N → Plane) (k : Plane) :
    0 ≤ structureFactor2D r k := by
  unfold structureFactor2D
  positivity

private theorem phase_norm (x : ℝ) : ‖Complex.exp (-Complex.I * (x : ℂ))‖ = 1 := by
  rw [neg_mul, ← mul_neg, ← Complex.ofReal_neg, Complex.norm_exp_I_mul_ofReal]

/-- The triangle inequality bounds the intensity by its coherent value. -/
theorem structureFactor2D_le (hN : 0 < N) (r : Fin N → Plane) (k : Plane) :
    structureFactor2D r k ≤ N := by
  apply (div_le_iff₀ (by exact_mod_cast hN : (0 : ℝ) < N)).mpr
  rw [← sq]
  apply pow_le_pow_left₀ (norm_nonneg _)
  refine (norm_sum_le _ _).trans ?_
  simp only [phase_norm]
  simp

private theorem coherent_peak (r : Fin N → Plane) (k : Plane)
    (h : ∀ j, Complex.exp (-Complex.I * (inner ℝ k (r j) : ℂ)) = 1) :
    structureFactor2D r k = N := by
  simp only [structureFactor2D, h]
  simp [sq, mul_self_div_self]

/-- Forward scattering attains the coherent upper bound. -/
theorem structureFactor2D_zero (r : Fin N → Plane) : structureFactor2D r 0 = N := by
  apply coherent_peak
  simp

/-- Reversing the wave vector conjugates the amplitude and preserves the intensity. -/
theorem structureFactor2D_neg (r : Fin N → Plane) (k : Plane) :
    structureFactor2D r (-k) = structureFactor2D r k := by
  unfold structureFactor2D
  conv_rhs => rw [← Complex.norm_conj]
  simp only [map_sum, ← Complex.exp_conj, map_mul, map_neg, Complex.conj_I,
    Complex.conj_ofReal, inner_neg_left, Complex.ofReal_neg, neg_mul_neg, neg_neg]

/-- A common translation multiplies the amplitude by a unit complex number. -/
theorem structureFactor2D_translate (r : Fin N → Plane) (k a : Plane) :
    structureFactor2D (fun j => r j + a) k = structureFactor2D r k := by
  simp only [structureFactor2D, inner_add_right, Complex.ofReal_add, mul_add,
    Complex.exp_add, ← Finset.sum_mul, norm_mul, phase_norm, mul_one]

/-- Every reciprocal vector gives a full Bragg peak for any finite set of A₂ sites. -/
theorem structureFactor2D_a2_bragg (r : Fin N → Plane) (n : Fin N → Fin 2 → ℤ)
    (hr : ∀ j, r j = ∑ i, (n j i : ℝ) • a2Basis i) (m : Fin 2 → ℤ) :
    structureFactor2D r (recipVecD a2Lattice m) = N := by
  apply coherent_peak
  intro j
  obtain ⟨M, hM⟩ := a2_laue_phase (n j) m
  rw [show r j = a2Vec (n j) from hr j, hM]
  push_cast
  convert Complex.exp_int_mul_two_pi_mul_I (-M) using 2
  push_cast
  ring

end FormalChem.StatisticalMechanics.StructureFactor2D
