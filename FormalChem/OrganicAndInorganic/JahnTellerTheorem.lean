module

public import Mathlib.Analysis.Calculus.Deriv.Abs
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Linear Jahn–Teller coupling in an orbital doublet

Reference: H. A. Jahn and E. Teller, Proc. R. Soc. A 161 (1937), 220–235.

## Physical scope

In a real orbital basis the symmetric electronic bilinears split into the trace
and a traceless pair. An active vibrational doublet couples to the pair with
strength F, and has isotropic harmonic stiffness K. Energies are relative to the
degenerate electronic level at the reference geometry. The results concern this
linear E ⊗ e Hamiltonian, with no higher-order warping or spin interactions.
The symmetry tests for a linear molecule and an isolated Kramers pair below
use their respective half-turn and time-reversal actions explicitly.

## Physical Scope
- Quantities use the units and types declared by this module.
- Positivity and regularity hypotheses mark its admissible regime.
- Equations follow the stated coordinates and constitutive conventions.
- Results cover the finite or asymptotic regime in their hypotheses.
- Behavior outside those hypotheses is not inferred by these results.
-/

@[expose] public section

noncomputable section

namespace FormalChem.OrganicAndInorganic.JahnTellerTheorem

/-- Electronic quadratic form with entries a,b;b,d in the real doublet basis. -/
def form (a b d u v : ℝ) := a * u ^ 2 + 2 * b * u * v + d * v ^ 2

/-- Trace and traceless channels of the symmetric tensor square. -/
theorem symmetric_square_decomposition (a b d u v : ℝ) :
    form a b d u v = (a + d) / 2 * (u ^ 2 + v ^ 2) +
      (a - d) / 2 * (u ^ 2 - v ^ 2) + b * (2 * u * v) := by
  unfold form
  ring

/-- Rotation in the electronic plane fixes the trace and rotates the traceless
pair through twice the angle (c and s are cosine and sine). -/
theorem symmetric_channels_rotation (c s u v : ℝ) (h : c ^ 2 + s ^ 2 = 1) :
    let U := c * u - s * v
    let V := s * u + c * v
    U ^ 2 + V ^ 2 = u ^ 2 + v ^ 2 ∧
    U ^ 2 - V ^ 2 = (c ^ 2 - s ^ 2) * (u ^ 2 - v ^ 2) - (2 * c * s) * (2 * u * v) ∧
    2 * U * V = (2 * c * s) * (u ^ 2 - v ^ 2) + (c ^ 2 - s ^ 2) * (2 * u * v) := by
  dsimp
  refine ⟨?_, by ring, by ring⟩
  linear_combination (u ^ 2 + v ^ 2) * h

/-- Radial distortion amplitude. -/
def radius (q : ℝ × ℝ) := Real.sqrt (q.1 ^ 2 + q.2 ^ 2)

/-- Determinant of λI minus the traceless linear electronic Hamiltonian.
The two channels have matrix entries (F q₁, F q₂; F q₂, −F q₁), so the
second coordinate alone gives the purely off-diagonal coupling. -/
def secular (F : ℝ) (q : ℝ × ℝ) (l : ℝ) :=
  (l - F * q.1) * (l + F * q.1) - (F * q.2) ^ 2

private theorem radius_sq (q : ℝ × ℝ) : (radius q) ^ 2 = q.1 ^ 2 + q.2 ^ 2 :=
  Real.sq_sqrt (by positivity)

/-- Factorization of the two-level secular equation. -/
theorem secular_factorization (F : ℝ) (q : ℝ × ℝ) (l : ℝ) :
    secular F q l = (l + |F| * radius q) * (l - |F| * radius q) := by
  unfold secular
  have h := radius_sq q
  have ha := sq_abs F
  linear_combination F ^ 2 * h + (radius q) ^ 2 * ha

/-- Electronic energy levels at fixed distortion. -/
theorem electronic_levels (F : ℝ) (q : ℝ × ℝ) (l : ℝ) :
    secular F q l = 0 ↔ l = -(|F| * radius q) ∨ l = |F| * radius q := by
  rw [secular_factorization, mul_eq_zero, add_eq_zero_iff_eq_neg, sub_eq_zero]

/-- Lower adiabatic energy as a function of radius. -/
def radialEnergy (K F r : ℝ) := K * r ^ 2 / 2 - |F| * r

/-- Lower adiabatic sheet in the distortion plane. -/
def lowerSheet (K F : ℝ) (q : ℝ × ℝ) := radialEnergy K F (radius q)

/-- Upper adiabatic sheet in the distortion plane. -/
def upperSheet (K F : ℝ) (q : ℝ × ℝ) := K * (radius q) ^ 2 / 2 + |F| * radius q

/-- The energy gap grows linearly with radius. -/
theorem conical_gap (K F : ℝ) (q : ℝ × ℝ) :
    upperSheet K F q - lowerSheet K F q = 2 * |F| * radius q := by
  unfold upperSheet lowerSheet radialEnergy
  ring

/-- The sheets intersect only at the origin. -/
theorem sheets_meet_iff (K F : ℝ) (hF : F ≠ 0) (q : ℝ × ℝ) :
    upperSheet K F q = lowerSheet K F q ↔ q = (0, 0) := by
  constructor
  · intro h
    have hg := conical_gap K F q
    rw [h, sub_self] at hg
    have hr : radius q = 0 := (mul_eq_zero.mp hg.symm).resolve_left (by positivity)
    have hs := radius_sq q
    rw [hr] at hs
    apply Prod.ext <;> dsimp <;> nlinarith [sq_nonneg q.1, sq_nonneg q.2]
  · rintro rfl
    simp [upperSheet, lowerSheet, radialEnergy, radius]

/-- Completed square for the lower radial energy. -/
theorem completed_square (K F r : ℝ) (hK : 0 < K) :
    radialEnergy K F r = K / 2 * (r - |F| / K) ^ 2 - F ^ 2 / (2 * K) := by
  unfold radialEnergy
  field_simp
  nlinarith [sq_abs F, congrArg (fun t : ℝ => K * t) (sq_abs F)]

private theorem axis_radius (x : ℝ) : radius (0, x) = |x| := by
  simp [radius, Real.sqrt_sq_eq_abs]

/-- The minima form a circle. -/
theorem minimum_circle (K F : ℝ) (hK : 0 < K) (q : ℝ × ℝ) :
    (∀ p, lowerSheet K F q ≤ lowerSheet K F p) ↔ radius q = |F| / K := by
  have hr : 0 ≤ |F| / K := by positivity
  simp only [lowerSheet, completed_square K F _ hK, sub_le_sub_iff_right]
  constructor
  · intro h
    specialize h (0, |F| / K)
    rw [axis_radius, abs_of_nonneg hr, sub_self] at h
    by_contra hn
    have hp : 0 < K / 2 * (radius q - |F| / K) ^ 2 :=
      mul_pos (by positivity) (sq_pos_of_ne_zero (sub_ne_zero.mpr hn))
    linarith
  · intro h p
    rw [h, sub_self]
    simp only [zero_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, mul_zero]
    positivity

/-- Minimizing distortions on the coordinate axes. -/
theorem axis_minimizers (K F x : ℝ) (hK : 0 < K) :
    (∀ p, lowerSheet K F (0, x) ≤ lowerSheet K F p) ↔
      x = |F| / K ∨ x = -(|F| / K) := by
  rw [minimum_circle K F hK, axis_radius, abs_eq (by positivity : 0 ≤ |F| / K)]

/-- Energy gained by relaxing from the origin. -/
theorem stabilization_energy (K F : ℝ) (hK : 0 < K) :
    lowerSheet K F (0, 0) - lowerSheet K F (0, |F| / K) = F ^ 2 / (2 * K) := by
  simp [lowerSheet, axis_radius, abs_of_nonneg (show 0 ≤ |F| / K by positivity),
    radialEnergy]
  field_simp
  nlinarith [sq_abs F]

/-- Every neighborhood contains a positive displacement along an active axis
which strictly lowers the energy. -/
theorem arbitrarily_small_descent (K F ε : ℝ) (hK : 0 < K) (hF : F ≠ 0) (hε : 0 < ε) :
    ∃ x, 0 < x ∧ x < ε ∧ lowerSheet K F (0, x) < lowerSheet K F (0, 0) := by
  let x := min (ε / 2) (|F| / K)
  have hx : 0 < x := lt_min (by positivity) (by positivity)
  have hk : x * K ≤ |F| := (le_div_iff₀ hK).mp (min_le_right _ _)
  refine ⟨x, hx, lt_of_le_of_lt (min_le_left _ _) (by linarith), ?_⟩
  simp only [lowerSheet, radialEnergy, axis_radius, abs_of_pos hx, abs_zero]
  nlinarith [mul_le_mul_of_nonneg_right hk hx.le, mul_pos (abs_pos.mpr hF) hx]

/-- The lower sheet has a cusp at the origin. -/
theorem conical_cusp (K F : ℝ) (hF : F ≠ 0) :
    ¬ DifferentiableAt ℝ (lowerSheet K F) (0, 0) := by
  intro h
  have axis : DifferentiableAt ℝ (fun x : ℝ => ((0 : ℝ), x)) 0 :=
    (differentiableAt_const 0).prodMk differentiableAt_id
  have hd := h.comp (f := fun x : ℝ => ((0 : ℝ), x)) 0 axis
  have hs : DifferentiableAt ℝ (fun x : ℝ => K * x ^ 2 / 2 - |F| * |x|) 0 := by
    simpa [Function.comp_def, lowerSheet, axis_radius, radialEnergy, sq_abs] using hd
  have hp : DifferentiableAt ℝ (fun x : ℝ => K * x ^ 2 / 2) 0 := by fun_prop
  have ha := (differentiableAt_const (|F|⁻¹)).mul (hp.sub hs)
  apply not_differentiableAt_abs_zero
  simpa [Pi.sub_def, Pi.mul_def, ← mul_assoc, abs_ne_zero.mpr hF] using ha

/-- For a linear molecule the axial half-turn negates a transverse bend but
acts by a scalar on an integer-|Λ| orbital pair. Conjugation therefore fixes
every matrix entry. An equivariant linear bend term must vanish entrywise. -/
theorem linear_bend_selection (a b : ℝ)
    (halfTurn : ∀ x y : ℝ, a * (-x) + b * (-y) = a * x + b * y) : a = 0 ∧ b = 0 := by
  constructor <;> linarith [halfTurn 1 0, halfTurn 0 1]

/-- On an isolated Kramers pair T(z,w)=(-conj w,conj z). A Hermitian
time-even perturbation commutes with T and hence is scalar. -/
theorem kramers_scalar (a d : ℝ) (b : ℂ)
    (timeEven : ∀ z w : ℂ,
      (a * (-star w) + b * star z, star b * (-star w) + d * star z) =
      (-star (star b * z + d * w), star (a * z + b * w))) : a = d ∧ b = 0 := by
  have h := timeEven 1 0
  have hb := congrArg Prod.fst h
  have hd := congrArg Prod.snd h
  simp only [star_zero, neg_zero, mul_zero, star_one, mul_one, zero_add, RCLike.star_def,
    add_zero, RingHomCompTriple.comp_apply, RingHom.id_apply, Complex.conj_ofReal,
    Complex.ofReal_inj] at hb hd
  exact ⟨by simpa using hd.symm, by linear_combination (norm := ring_nf) hb / 2⟩

end FormalChem.OrganicAndInorganic.JahnTellerTheorem
