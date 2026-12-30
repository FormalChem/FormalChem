module

public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Packing fractions of cubic crystal structures

Equal hard spheres in simple cubic (SC), body-centred cubic (BCC), and face-centred
cubic (FCC) cells touch along an edge, a body diagonal, and a face diagonal,
respectively. A conventional cell contains the equivalent of one, two, or four
whole spheres, respectively. At positive radius each packing fraction is π times
an algebraic factor. The exact fractions are π/6, π√3/8, and π/(3√2).

The ordering compares these three ideal contact configurations. Global optimality
among sphere packings (the Kepler conjecture) and a construction of the hexagonal
close-packed lattice lie outside the scope of this model.

## Physical Scope
- Quantities use the units and types declared by this module.
- Positivity and regularity hypotheses mark its admissible regime.
- Equations follow the stated coordinates and constitutive conventions.
- Results cover the finite or asymptotic regime in their hypotheses.
- Behavior outside those hypotheses is not inferred by these results.
-/

@[expose] public section

namespace FormalChem.MaterialsAndSolidState.CrystalPacking

noncomputable section

/-- Volume of the spheres in a cell divided by its volume at edge length `a`. -/
def packingFraction (n : ℕ) (r a : ℝ) : ℝ :=
  (n : ℝ) * (4 / 3 * Real.pi * r ^ 3) / a ^ 3

/-- Edge length when spheres touch along an edge. -/
def simpleCubicParameter (r : ℝ) : ℝ := 2 * r

/-- Edge length when spheres touch along a body diagonal. -/
def bodyCentredParameter (r : ℝ) : ℝ := 4 * r / Real.sqrt 3

/-- Edge length when spheres touch along a face diagonal. -/
def faceCentredParameter (r : ℝ) : ℝ := 2 * Real.sqrt 2 * r

/-- Packing fraction with one sphere per simple cubic cell. -/
def simpleCubicPacking (r : ℝ) : ℝ :=
  packingFraction 1 r (simpleCubicParameter r)

/-- Packing fraction with two spheres per body-centred cubic cell. -/
def bodyCentredPacking (r : ℝ) : ℝ :=
  packingFraction 2 r (bodyCentredParameter r)

/-- Packing fraction with four spheres per face-centred cubic cell. -/
def faceCentredPacking (r : ℝ) : ℝ :=
  packingFraction 4 r (faceCentredParameter r)

/-- Positive cell data give a positive packing fraction. -/
theorem packingFraction_pos {n : ℕ} {r a : ℝ} (hn : 0 < n) (hr : 0 < r) (ha : 0 < a) :
    0 < packingFraction n r a := by
  unfold packingFraction
  positivity

/-- Simple cubic neighbors touch along an edge. -/
theorem simpleCubic_contact (r : ℝ) : simpleCubicParameter r = 2 * r := rfl

/-- Body-centered spheres touch on the body diagonal. -/
theorem bodyCentred_contact (r : ℝ) : Real.sqrt 3 * bodyCentredParameter r = 4 * r := by
  unfold bodyCentredParameter
  field_simp

/-- Face-centered spheres touch on a face diagonal. -/
theorem faceCentred_contact (r : ℝ) : Real.sqrt 2 * faceCentredParameter r = 4 * r := by
  unfold faceCentredParameter
  linear_combination 2 * r * Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)

/-- Simple cubic packing fraction. -/
theorem simpleCubic_packing (r : ℝ) (hr : 0 < r) :
    simpleCubicPacking r = Real.pi / 6 := by
  unfold simpleCubicPacking packingFraction simpleCubicParameter
  push_cast
  field_simp [hr.ne']
  ring

/-- Body-centered cubic packing fraction. -/
theorem bodyCentred_packing (r : ℝ) (hr : 0 < r) :
    bodyCentredPacking r = Real.pi * Real.sqrt 3 / 8 := by
  unfold bodyCentredPacking packingFraction bodyCentredParameter
  push_cast
  field_simp [hr.ne']
  ring_nf
  norm_num [Real.sq_sqrt]

/-- Face-centered cubic packing fraction. -/
theorem faceCentred_packing (r : ℝ) (hr : 0 < r) :
    faceCentredPacking r = Real.pi / (3 * Real.sqrt 2) := by
  unfold faceCentredPacking packingFraction faceCentredParameter
  push_cast
  field_simp [hr.ne']
  ring_nf
  norm_num [Real.sq_sqrt]

/-- Body centering increases packing over simple cubic. -/
theorem simpleCubic_lt_bodyCentred (r : ℝ) (hr : 0 < r) :
    simpleCubicPacking r < bodyCentredPacking r := by
  rw [simpleCubic_packing r hr, bodyCentred_packing r hr]
  have h : (4 / 3 : ℝ) < Real.sqrt 3 := Real.lt_sqrt_of_sq_lt (by norm_num)
  linarith [mul_lt_mul_of_pos_left h Real.pi_pos]

/-- Face centering gives denser packing than body centering. -/
theorem bodyCentred_lt_faceCentred (r : ℝ) (hr : 0 < r) :
    bodyCentredPacking r < faceCentredPacking r := by
  rw [bodyCentred_packing r hr, faceCentred_packing r hr, div_lt_div_iff₀ (by norm_num)
    (by positivity)]
  have h : Real.sqrt 6 < 8 / 3 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  rw [show (6 : ℝ) = 3 * 2 by norm_num, Real.sqrt_mul (by norm_num)] at h
  linarith [mul_lt_mul_of_pos_left h Real.pi_pos]

/-- Face centering increases packing over simple cubic. -/
theorem simpleCubic_lt_faceCentred (r : ℝ) (hr : 0 < r) :
    simpleCubicPacking r < faceCentredPacking r :=
  lt_trans (simpleCubic_lt_bodyCentred r hr) (bodyCentred_lt_faceCentred r hr)

/-- Face-centered packing is densest among the three lattices. -/
theorem faceCentred_greatest (r : ℝ) (hr : 0 < r) :
    simpleCubicPacking r < faceCentredPacking r ∧
      bodyCentredPacking r < faceCentredPacking r :=
  ⟨simpleCubic_lt_faceCentred r hr, bodyCentred_lt_faceCentred r hr⟩

/-- Simple cubic packing is least dense among the three lattices. -/
theorem simpleCubic_least (r : ℝ) (hr : 0 < r) :
    simpleCubicPacking r < bodyCentredPacking r ∧
      simpleCubicPacking r < faceCentredPacking r :=
  ⟨simpleCubic_lt_bodyCentred r hr, simpleCubic_lt_faceCentred r hr⟩

/-- Face-centered packing leaves void space. -/
theorem faceCentred_lt_one (r : ℝ) (hr : 0 < r) : faceCentredPacking r < 1 := by
  rw [faceCentred_packing r hr, div_lt_one (by positivity)]
  have h : (4 / 3 : ℝ) < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  linarith [Real.pi_lt_four]

/-- Relative packing gain from body centering. -/
theorem packing_ratio_bodyCentred_simpleCubic (r : ℝ) (hr : 0 < r) :
    bodyCentredPacking r / simpleCubicPacking r = 3 * Real.sqrt 3 / 4 := by
  rw [bodyCentred_packing r hr, simpleCubic_packing r hr]
  field_simp
  norm_num

/-- Relative packing gain from face centering. -/
theorem packing_ratio_faceCentred_simpleCubic (r : ℝ) (hr : 0 < r) :
    faceCentredPacking r / simpleCubicPacking r = 2 / Real.sqrt 2 := by
  rw [faceCentred_packing r hr, simpleCubic_packing r hr]
  field_simp
  norm_num

end

end FormalChem.MaterialsAndSolidState.CrystalPacking
