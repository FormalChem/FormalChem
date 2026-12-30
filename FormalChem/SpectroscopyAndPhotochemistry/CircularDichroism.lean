module

public import Chemlib.SpectroscopyAndPhotochemistry.EinsteinCoefficients
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Symmetric

/-!
# Circular dichroism, rotational strength and the Kuhn dissymmetry factor

For an isotropic transition, the interference of electric and magnetic dipoles
changes sign under inversion. In the Rosenfeld absorption law below the magnetic
moment is expressed in electric-dipole units, and the mean absorption retains
only the electric dipole strength (the magnetic intensity is second order).
The measured dissymmetry bound uses just nonnegative polarized absorptions.

Reference: A. Rodger and B. Nordén, *Circular Dichroism and Linear Dichroism*
(1997), Ch. 2.

## Physical Scope
- Quantities use the units and types declared by this module.
- Positivity and regularity hypotheses mark its admissible regime.
- Equations follow the stated coordinates and constitutive conventions.
- Results cover the finite or asymptotic regime in their hypotheses.
- Behavior outside those hypotheses is not inferred by these results.
-/

@[expose] public section

namespace FormalChem.SpectroscopyAndPhotochemistry.CircularDichroism

noncomputable section

open ComplexConjugate
open scoped BigOperators

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Cartesian components of a dipole observable. -/
structure Dipole (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] where
  /-- Cartesian dipole operators. -/
  component : Fin 3 → Module.End ℂ H
  /-- Symmetry of each component. -/
  hermitian : ∀ a, (component a).IsSymmetric

/-- The vector with components ⟨x|Aₐ|y⟩ and its Euclidean norm. -/
def moment (A : Dipole H) (x y : H) : EuclideanSpace ℂ (Fin 3) :=
  WithLp.toLp 2 fun a => inner ℂ x (A.component a y)

/-- Rosenfeld's bilinear contraction uses opposite transitions for the two dipoles. -/
def rotationalStrength (μ m : Dipole H) (x y : H) : ℝ :=
  (∑ a, moment μ x y a * moment m y x a).im

private theorem conj_moment (A : Dipole H) (x y : H) (a : Fin 3) :
    conj (moment A x y a) = moment A y x a := by
  change conj (inner ℂ x (A.component a y)) = inner ℂ y (A.component a x)
  rw [inner_conj_symm, A.hermitian a]

/-- Reversing a transition negates its rotational strength. -/
theorem rotationalStrength_swap (μ m : Dipole H) (x y : H) :
    rotationalStrength μ m y x = -rotationalStrength μ m x y := by
  unfold rotationalStrength
  rw [← Complex.conj_im, map_sum]
  simp only [map_mul, conj_moment]

/-- Diagonal transitions have zero rotational strength. -/
theorem rotationalStrength_self (μ m : Dipole H) (x : H) :
    rotationalStrength μ m x x = 0 := by
  linarith [rotationalStrength_swap μ m x x]

/-- Under unitary inversion P with P² = I, the electric dipole is polar
and the magnetic dipole axial. The conjugation laws are stated on vectors. -/
structure Inversion (μ m : Dipole H) where
  /-- Unitary inversion. -/
  P : H ≃ₗᵢ[ℂ] H
  /-- Applying inversion twice restores the state. -/
  involutive : Function.Involutive P
  /-- Electric components change sign. -/
  polar : ∀ a x, P (μ.component a (P x)) = -(μ.component a x)
  /-- Magnetic components preserve their sign. -/
  axial : ∀ a x, P (m.component a (P x)) = m.component a x

/-- Inversion reverses the sign of rotational strength. -/
theorem rotationalStrength_inversion (μ m : Dipole H) (s : Inversion μ m) (x y : H) :
    rotationalStrength μ m (s.P x) (s.P y) = -rotationalStrength μ m x y := by
  have transport (A : Dipole H) (v w : H) (a : Fin 3) :
      moment A (s.P v) (s.P w) a = inner ℂ v (s.P (A.component a (s.P w))) := by
    change inner ℂ (s.P v) _ = _
    rw [← s.P.inner_map_map (s.P v) (A.component a (s.P w)), s.involutive]
  unfold rotationalStrength
  simp only [transport, s.polar, s.axial, inner_neg_right, neg_mul, Finset.sum_neg_distrib,
    Complex.neg_im]
  rfl

/-- Each parity eigenstate is even or odd; both parities may occur in the transition. -/
theorem rotationalStrength_zero_of_definite_parity (μ m : Dipole H) (s : Inversion μ m)
    {x y : H} (hx : s.P x = x ∨ s.P x = -x) (hy : s.P y = y ∨ s.P y = -y) :
    rotationalStrength μ m x y = 0 := by
  have h := rotationalStrength_inversion μ m s x y
  rcases hx with hx | hx <;> rcases hy with hy | hy <;>
    rw [hx, hy] at h <;>
    simp only [rotationalStrength, moment, map_neg, inner_neg_left, inner_neg_right,
      neg_neg, neg_mul, mul_neg] at h ⊢ <;> linarith

/-- Difference of the polarized absorptions divided by their arithmetic mean. -/
def kuhnFactor (left right : ℝ) : ℝ := (left - right) / ((left + right) / 2)

/-- Difference of the polarized absorptions divided by their sum. -/
def asymmetryRatio (left right : ℝ) : ℝ := (left - right) / (left + right)

/-- Kuhn factor in terms of the two absorptions. -/
theorem kuhnFactor_eq (left right : ℝ) :
    kuhnFactor left right = 2 * (left - right) / (left + right) := by
  unfold kuhnFactor
  rw [div_div_eq_mul_div, mul_comm]

/-- The asymmetry ratio is half the Kuhn factor. -/
theorem asymmetryRatio_eq_half (left right : ℝ) :
    asymmetryRatio left right = kuhnFactor left right / 2 := by
  rw [kuhnFactor_eq, asymmetryRatio]
  ring

/-- Interchanging helicities negates the Kuhn factor. -/
theorem kuhnFactor_swap (left right : ℝ) :
    kuhnFactor right left = -kuhnFactor left right := by
  unfold kuhnFactor
  rw [add_comm right, ← neg_div, neg_sub]

/-- Criterion for a vanishing Kuhn factor. -/
theorem kuhnFactor_zero_iff {left right : ℝ} (h : 0 < left + right) :
    kuhnFactor left right = 0 ↔ left = right := by
  rw [kuhnFactor_eq, div_eq_zero_iff]
  simp [h.ne', sub_eq_zero]

/-- The absolute Kuhn factor is at most two. -/
theorem kuhnFactor_abs_le_two {left right : ℝ} (hl : 0 ≤ left) (hr : 0 ≤ right) :
    |kuhnFactor left right| ≤ 2 := by
  by_cases h : left + right = 0
  · simp [kuhnFactor, h]
  · have hp : 0 < left + right := lt_of_le_of_ne (add_nonneg hl hr) (Ne.symm h)
    rw [kuhnFactor_eq, abs_le, le_div_iff₀ hp, div_le_iff₀ hp]
    constructor <;> linarith

/-- The asymmetry ratio lies between minus one and one. -/
theorem asymmetryRatio_mem_Icc {left right : ℝ} (hl : 0 ≤ left) (hr : 0 ≤ right) :
    asymmetryRatio left right ∈ Set.Icc (-1 : ℝ) 1 := by
  rw [asymmetryRatio_eq_half]
  obtain ⟨lo, hi⟩ := abs_le.mp (kuhnFactor_abs_le_two hl hr)
  constructor <;> linarith

/-- Electric transition dipole strength D in the absorption coefficient B₁₂. -/
def dipoleStrength (μ : Dipole H) (x y : H) : ℝ := ‖moment μ x y‖ ^ 2

/-- Isotropic helicity intensity, through first order in the magnetic amplitude.
For helicity ±1, square the combined amplitude μ ± i m and discard the pure
magnetic intensity. The common line factor includes the orientational average. -/
def firstOrderAbsorption (μ m : Dipole H) (x y : H) (scale helicity : ℝ) : ℝ :=
  scale * ∑ a, (‖moment μ x y a + (helicity : ℂ) * Complex.I * moment m x y a‖ ^ 2 -
    helicity ^ 2 * ‖moment m x y a‖ ^ 2)

/-- First-order absorption in terms of dipole and rotational strengths. -/
theorem firstOrderAbsorption_eq (μ m : Dipole H) (x y : H) (scale helicity : ℝ) :
    firstOrderAbsorption μ m x y scale helicity =
      scale * (dipoleStrength μ x y + 2 * helicity * rotationalStrength μ m x y) := by
  have interference (u v : ℂ) :
      ‖u + (helicity : ℂ) * Complex.I * v‖ ^ 2 - helicity ^ 2 * ‖v‖ ^ 2 =
        ‖u‖ ^ 2 + 2 * helicity * (u * conj v).im := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.conj_re, Complex.conj_im]
    ring
  unfold firstOrderAbsorption dipoleStrength rotationalStrength
  congr 1
  rw [EuclideanSpace.norm_sq_eq, Complex.im_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  simp only [interference, conj_moment]

/-- A common positive line factor multiplies D ± 2R for the two helicities,
to first order in the magnetic dipole. -/
structure RosenfeldAbsorption (μ m : Dipole H) (x y : H) (left right : ℝ) where
  /-- Common line factor. -/
  scale : ℝ
  /-- The line factor is positive. -/
  scale_pos : 0 < scale
  /-- Absorption for positive helicity. -/
  left_eq : left = firstOrderAbsorption μ m x y scale 1
  /-- Absorption for negative helicity. -/
  right_eq : right = firstOrderAbsorption μ m x y scale (-1)

/-- Helicity averaging cancels the interference; subtraction doubles it. -/
theorem rosenfeld_mean_and_difference {μ m : Dipole H} {x y : H} {left right : ℝ}
    (line : RosenfeldAbsorption μ m x y left right) :
    (left + right) / 2 = line.scale * dipoleStrength μ x y ∧
      left - right = line.scale * (4 * rotationalStrength μ m x y) := by
  obtain ⟨c, _, rfl, rfl⟩ := line
  simp only [firstOrderAbsorption_eq]
  constructor <;> ring

/-- The Kuhn factor is four times the ratio of rotational to dipole strength. -/
theorem kuhnFactor_eq_four_rotationalStrength_div_dipoleStrength
    {μ m : Dipole H} {x y : H} {left right : ℝ}
    (line : RosenfeldAbsorption μ m x y left right) (hμ : moment μ x y ≠ 0) :
    kuhnFactor left right = 4 * rotationalStrength μ m x y / dipoleStrength μ x y := by
  have hd : 0 < dipoleStrength μ x y := sq_pos_of_pos (norm_pos_iff.mpr hμ)
  obtain ⟨mean, diff⟩ := rosenfeld_mean_and_difference line
  rw [kuhnFactor, mean, diff, div_eq_div_iff (mul_pos line.scale_pos hd).ne' hd.ne']
  ring

/-- The product of the transition moment norms bounds rotational strength. -/
theorem rotationalStrength_abs_le (μ m : Dipole H) (x y : H) :
    |rotationalStrength μ m x y| ≤ ‖moment μ x y‖ * ‖moment m y x‖ := by
  let u := moment μ x y
  let v := moment m y x
  change |(∑ a, u a * v a).im| ≤ ‖u‖ * ‖v‖
  calc
    _ ≤ ‖∑ a, u a * v a‖ := Complex.abs_im_le_norm _
    _ ≤ ∑ a, ‖u a * v a‖ := norm_sum_le _ _
    _ = ∑ a, ‖u a‖ * ‖v a‖ := by simp only [norm_mul]
    _ ≤ ‖u‖ * ‖v‖ := by
      rw [EuclideanSpace.norm_eq u, EuclideanSpace.norm_eq v]
      exact Real.sum_mul_le_sqrt_mul_sqrt _ _ _

/-- A dipole norm bound for the absolute Kuhn factor. -/
theorem kuhnFactor_abs_le_dipole_norm_ratio {μ m : Dipole H} {x y : H} {left right : ℝ}
    (line : RosenfeldAbsorption μ m x y left right) (hμ : moment μ x y ≠ 0) :
    |kuhnFactor left right| ≤ 4 * ‖moment m y x‖ / ‖moment μ x y‖ := by
  have hp := norm_pos_iff.mpr hμ
  rw [kuhnFactor_eq_four_rotationalStrength_div_dipoleStrength line hμ, dipoleStrength,
    abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4),
    abs_of_nonneg (sq_nonneg ‖moment μ x y‖)]
  calc
    _ ≤ 4 * (‖moment μ x y‖ * ‖moment m y x‖) / ‖moment μ x y‖ ^ 2 := by
      gcongr
      exact rotationalStrength_abs_le μ m x y
    _ = _ := by field_simp [hp.ne']

/-- The unpolarized Einstein coefficient is calibrated to the mean polarized
absorption. In detailed balance the total emission rate is then proportional
to the electric dipole strength, since the magnetic interference cancels. -/
theorem einstein_absorption_balance
    (model : Chemlib.SpectroscopyAndPhotochemistry.EinsteinCoefficients.EinsteinCoefficientSystem)
    {μ m : Dipole H} {x y : H} {left right T lower upper A B₁₂ B₂₁ density calibration : ℝ}
    (line : RosenfeldAbsorption μ m x y left right)
    (eqm : Chemlib.SpectroscopyAndPhotochemistry.EinsteinCoefficients.Equilibrium
      model T lower upper A B₁₂ B₂₁ density)
    (hB : B₁₂ = calibration * ((left + right) / 2)) :
    lower * calibration * line.scale * ‖moment μ x y‖ ^ 2 * density =
      upper * (A + B₂₁ * density) := by
  rw [← eqm.balance, hB, (rosenfeld_mean_and_difference line).1, dipoleStrength]
  ring

/-- The resolution of the identity sums out the intermediate state in each
Cartesian component. The basis can in particular be an energy eigenbasis. -/
theorem sum_rotationalStrength_eq {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℂ H)
    (μ m : Dipole H) (x : H) :
    ∑ k, rotationalStrength μ m x (b k) =
      (∑ a, inner ℂ x ((μ.component a * m.component a) x)).im := by
  unfold rotationalStrength
  rw [← Complex.im_sum, Finset.sum_comm]
  apply congrArg Complex.im
  apply Finset.sum_congr rfl
  intro a _
  change (∑ k, inner ℂ x (μ.component a (b k)) * inner ℂ (b k) (m.component a x)) =
    inner ℂ x (μ.component a (m.component a x))
  simp_rw [← μ.hermitian a x _]
  exact b.sum_inner_mul_inner _ _

/-- The Kuhn–Rosenfeld cancellation of rotational strengths. -/
theorem kuhn_rosenfeld_sum_rule {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℂ H)
    (μ m : Dipole H) (comm : ∀ a, Commute (μ.component a) (m.component a)) (x : H) :
    ∑ k, rotationalStrength μ m x (b k) = 0 := by
  rw [sum_rotationalStrength_eq, Complex.im_sum]
  apply Finset.sum_eq_zero
  intro a _
  exact ((μ.hermitian a).mul_of_commute (m.hermitian a) (comm a)).im_inner_self_apply x

end

end FormalChem.SpectroscopyAndPhotochemistry.CircularDichroism
