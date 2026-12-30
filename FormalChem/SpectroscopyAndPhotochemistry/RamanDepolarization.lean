module

public import FormalChem.SpectroscopyAndPhotochemistry.RamanScattering
public import Chemlib.SpectroscopyAndPhotochemistry.FluorescenceAnisotropy

/-!
# Raman depolarization ratios and vibrational symmetry classification

## Physical Scope

Each entry of the real 3 × 3 derived tensor is the slope of the upstream scalar Placzek
polarizability in one normal coordinate. For an isotropic ensemble we evaluate
the parallel intensity by the fourth directional moment and the total scattered
intensity by the second moment. The two transverse channels share the remainder
equally. All intensities use the same arbitrary positive scale.

Scope note: for a symmetric derivative the linear
ratio is 3γ²/(45a² + 4γ²), with a = tr(α′)/3. A non-totally-symmetric active mode
has zero mean derivative and linear ratio 3 / 4. A totally symmetric mode with a
nonzero mean has ratio in [0, 3 / 4), attaining zero precisely for an isotropic
derivative. Symmetry permits an accidental zero trace even for an active totally
symmetric mode. Counting all totally symmetric modes therefore requires nonzero
mean derivatives for them and individually resolved bands (one per mode index).
The character law below describes scalar symmetry types; the orbit-sum result
also applies to components in higher-dimensional nontrivial irreducibles.
The real nonsymmetric tensor extension models the antisymmetric resonance channel
separately, with ratio (3γₛ² + 5γₐ²)/(45a² + 4γₛ²). Inverse polarization
requires 4γₐ² > 27a². With zero mean
and nonzero skew response the ratio exceeds 3 / 4, or is infinite if the parallel
intensity vanishes. Finite experimental ratios require positive parallel power.

Reference: D. A. Long, *Raman Spectroscopy* (1977), Ch. 3.
- Quantities use the units and types declared by this module.
- Positivity and regularity hypotheses mark its admissible regime.
- Equations follow the stated coordinates and constitutive conventions.
- Results cover the finite or asymptotic regime in their hypotheses.
- Behavior outside those hypotheses is not inferred by these results.
-/

@[expose] public section

namespace FormalChem.SpectroscopyAndPhotochemistry.RamanDepolarization

noncomputable section
open Matrix Real
open scoped Matrix

/-- Real Cartesian Raman tensor. -/
abbrev Tensor := Matrix (Fin 3) (Fin 3) ℝ

/-- Polarizability derivative along a normal coordinate. -/
def derivedTensor (α : ℝ → Tensor) : Tensor := fun i j => deriv (fun q => α q i j) 0

/-- Placzek expression for the Raman tensor. -/
theorem placzek_tensor (α : ℝ → Tensor) (q : ℝ) :
    (fun i j => RamanScattering.placzek (fun t => α t i j) q) =
      α 0 + q • derivedTensor α := by
  ext i j
  exact congrArg (α 0 i j + ·) (mul_comm (deriv (fun t => α t i j) 0) q)

/-- Activity criterion for a tensor component. -/
theorem component_active_iff (α : ℝ → Tensor) (i j : Fin 3) {q : ℝ} (hq : 0 < q) (v : ℕ) :
    RamanScattering.polarizabilityElement (fun t => α t i j) q (v + 1) v ≠ 0 ↔
      derivedTensor α i j ≠ 0 :=
  (RamanScattering.raman_active_iff _ hq v).1

/-- Mean diagonal polarizability. -/
def mean (A : Tensor) : ℝ := A.trace / 3

/-- Squared anisotropy invariant. -/
def anisotropy (A : Tensor) : ℝ :=
  ((A 0 0 - A 1 1)^2 + (A 1 1 - A 2 2)^2 + (A 2 2 - A 0 0)^2 +
    6 * ((A 0 1)^2 + (A 1 2)^2 + (A 2 0)^2)) / 2

/-- Change of Cartesian frame. -/
def rotate (R A : Tensor) : Tensor := R * A * Rᵀ

/-- Orthogonal changes of frame preserve the mean. -/
theorem mean_rotate (R A : Tensor) (hR : Rᵀ * R = 1) : mean (rotate R A) = mean A := by
  simp [mean, rotate, trace_mul_cycle R A Rᵀ, hR]

/-- The anisotropy invariant is nonnegative. -/
theorem anisotropy_nonneg (A : Tensor) : 0 ≤ anisotropy A := by
  unfold anisotropy
  positivity

private theorem trace_expression (A : Tensor) (h : Aᵀ = A) :
    anisotropy A = (3 * (A * A).trace - A.trace ^ 2) / 2 := by
  have eqn (i j : Fin 3) : A j i = A i j := congrFun (congrFun h i) j
  simp [anisotropy, trace, diag, Matrix.mul_apply, Fin.sum_univ_three,
    eqn 0 1, eqn 1 2, eqn 2 0]
  ring

/-- Trace formula for the anisotropy of a symmetric tensor. -/
theorem anisotropy_centered_trace (A : Tensor) (h : Aᵀ = A) :
    anisotropy A = (3 / 2) * ((A - mean A • 1)^2).trace := by
  rw [trace_expression A h]
  simp [pow_two, sub_mul, mul_sub, Matrix.trace_smul,
    mean, trace_sub]
  ring

/-- Orthogonal changes of frame preserve symmetric anisotropy. -/
theorem anisotropy_rotate (R A : Tensor) (hR : Rᵀ * R = 1) (h : Aᵀ = A) :
    anisotropy (rotate R A) = anisotropy A := by
  have hs : (rotate R A)ᵀ = rotate R A := by
    simp [rotate, Matrix.transpose_mul, h, Matrix.mul_assoc]
  have hm : rotate R A * rotate R A = rotate R (A * A) := by
    unfold rotate
    calc
      _ = R * A * (Rᵀ * R) * A * Rᵀ := by simp [Matrix.mul_assoc]
      _ = _ := by simp [hR, Matrix.mul_assoc]
  rw [trace_expression _ hs, trace_expression _ h, hm]
  simp [rotate, trace_mul_cycle R _ Rᵀ, hR]

/-- Zero anisotropy characterizes isotropic symmetric tensors. -/
theorem anisotropy_zero_iff_isotropic (A : Tensor) (h : Aᵀ = A) :
    anisotropy A = 0 ↔ A = mean A • 1 := by
  constructor
  · intro hz
    unfold anisotropy at hz
    have hz' : (A 0 0 - A 1 1)^2 + (A 1 1 - A 2 2)^2 + (A 2 2 - A 0 0)^2 +
        6 * ((A 0 1)^2 + (A 1 2)^2 + (A 2 0)^2) = 0 := by linarith
    simp (disch := positivity) only [Fin.isValue, add_eq_zero_iff_of_nonneg, pow_eq_zero_iff,
      sub_eq_zero, mul_eq_zero, OfNat.ofNat_ne_zero, false_or] at hz'
    have eqn (i j : Fin 3) : A j i = A i j := congrFun (congrFun h i) j
    obtain ⟨⟨⟨h01, h12⟩, _⟩, ⟨x, y⟩, z⟩ := hz'
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [mean, trace, diag, Fin.sum_univ_three, eqn 0 1, eqn 1 2,
        eqn 2 0, x, y, z, h01, h12] <;> ring
  · intro he
    conv_lhs => rw [he]
    simp [anisotropy]

/-- The symmetric and skew responses of a general real derivative. -/
def symPart (A : Tensor) : Tensor := fun i j => (A i j + A j i) / 2

/-- Antisymmetric component of the tensor. -/
def skewPart (A : Tensor) : Tensor := fun i j => (A i j - A j i) / 2

/-- Contribution of the skew component to anisotropy. -/
def skewAnisotropy (A : Tensor) : ℝ :=
  3 * ((skewPart A 0 1)^2 + (skewPart A 1 2)^2 + (skewPart A 2 0)^2)

/-- The skew contribution is nonnegative. -/
theorem skewAnisotropy_nonneg (A : Tensor) : 0 ≤ skewAnisotropy A := by
  unfold skewAnisotropy
  positivity

private theorem symPart_eq (A : Tensor) (h : Aᵀ = A) : symPart A = A := by
  ext i j
  have e : A j i = A i j := congrFun (congrFun h i) j
  simp [symPart, e]

private theorem skew_eq_zero (A : Tensor) (h : Aᵀ = A) : skewAnisotropy A = 0 := by
  have e (i j : Fin 3) : A j i = A i j := congrFun (congrFun h i) j
  simp [skewAnisotropy, skewPart, e 0 1, e 1 2, e 2 0]

/-- Contraction with the even Cartesian fourth moments. The mixed coefficient
contains the product of the two diagonal amplitudes as well as both off-diagonal entries. -/
def evenQuartic (A : Tensor) (d : Fin 3 → ℝ) (m : Fin 3 → Fin 3 → ℝ) : ℝ :=
  let pair i j := (2 * A i i * A j j + (A i j + A j i)^2) * m i j
  (A 0 0)^2 * d 0 + (A 1 1)^2 * d 1 + (A 2 2)^2 * d 2 + pair 0 1 + pair 1 2 + pair 2 0

/-- Squared amplitude of the induced dipole in the parallel channel. -/
def squaredAmplitude (A : Tensor) (u : Fin 3 → ℝ) : ℝ := (u ⬝ᵥ (A *ᵥ u))^2

/-- Average over Cartesian sign changes. Global reversal leaves the quadratic
amplitude unchanged, giving four distinct terms. This removes every odd monomial. -/
theorem reflection_average (A : Tensor) (x y z : ℝ) :
    (squaredAmplitude A ![x,y,z] + squaredAmplitude A ![x,-y,z] +
      squaredAmplitude A ![x,y,-z] + squaredAmplitude A ![x,-y,-z]) / 4 =
    evenQuartic A (fun i => (![x,y,z] i)^4)
      (fun i j => (![x,y,z] i)^2 * (![x,y,z] j)^2) := by
  simp [squaredAmplitude, evenQuartic, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  ring

/-- The isotropic polar density is sin(θ)/2. For distinct axes, azimuthal
averaging contributes the additional factor 1/2 in the mixed moment. -/
def axisFourth : ℝ := (∫ θ in 0..π, cos θ ^ 4 * sin θ) / 2

/-- Mixed fourth moment of direction cosines. -/
def mixedFourth : ℝ := (∫ θ in 0..π, (1/2) * (cos θ ^ 2 * sin θ ^ 3)) / 2

/-- Fourth moments for an isotropic distribution. -/
theorem isotropic_fourth_moments : axisFourth = 1/5 ∧ mixedFourth = 1/15 := by
  unfold axisFourth mixedFourth
  rw [Chemlib.SpectroscopyAndPhotochemistry.FluorescenceAnisotropy.parallel_polar_integral,
    Chemlib.SpectroscopyAndPhotochemistry.FluorescenceAnisotropy.perpendicular_polar_integral]
  norm_num

/-- Orientational average of the parallel power, by linearity of integration
applied to the reflection average. Isotropy permutes the three Cartesian axes. -/
def parallelPower (A : Tensor) : ℝ :=
  evenQuartic A (fun _ => axisFourth) (fun _ _ => mixedFourth)

/-- Orientational average of the squared length of the induced dipole:
the second moment of the incident unit vector is I/3. -/
def totalPower (A : Tensor) : ℝ := (Aᵀ * A).trace / 3

/-- Scattered power in the perpendicular channel. -/
def perpendicularPower (A : Tensor) : ℝ := (totalPower A - parallelPower A) / 2

/-- Depolarization ratio for linear illumination. -/
def linearRatio (A : Tensor) : ℝ := perpendicularPower A / parallelPower A

/-- Natural incident light combines the two orthogonal incident polarizations
in right-angle scattering. -/
def naturalRatio (A : Tensor) : ℝ :=
  2 * perpendicularPower A / (parallelPower A + perpendicularPower A)

/-- Invariant formula for parallel power. -/
theorem parallel_invariants (A : Tensor) :
    45 * parallelPower A = 45 * (mean A)^2 + 4 * anisotropy (symPart A) := by
  simp [parallelPower, evenQuartic, isotropic_fourth_moments.1, isotropic_fourth_moments.2,
    mean, trace, diag, Fin.sum_univ_three, anisotropy, symPart]
  ring

/-- Invariant formula for perpendicular power. -/
theorem perpendicular_invariants (A : Tensor) :
    45 * perpendicularPower A = 3 * anisotropy (symPart A) + 5 * skewAnisotropy A := by
  simp [perpendicularPower, totalPower, parallelPower, evenQuartic, isotropic_fourth_moments.1,
    isotropic_fourth_moments.2, trace, diag, Matrix.mul_apply, Fin.sum_univ_three,
    anisotropy, symPart, skewAnisotropy, skewPart]
  ring

/-- Depolarization ratio including the skew contribution. -/
theorem asymmetric_ratio (A : Tensor) :
    linearRatio A = (3 * anisotropy (symPart A) + 5 * skewAnisotropy A) /
      (45 * (mean A)^2 + 4 * anisotropy (symPart A)) := by
  rw [← perpendicular_invariants, ← parallel_invariants,
    mul_div_mul_left _ _ (by norm_num : (45 : ℝ) ≠ 0)]
  rfl

/-- Linear depolarization ratio for a symmetric tensor. -/
theorem linear_ratio_formula (A : Tensor) (h : Aᵀ = A) :
    linearRatio A = 3 * anisotropy A / (45 * (mean A)^2 + 4 * anisotropy A) := by
  simp [asymmetric_ratio, symPart_eq A h, skew_eq_zero A h]

/-- Natural-light depolarization ratio for a symmetric tensor. -/
theorem natural_ratio_formula (A : Tensor) (h : Aᵀ = A) :
    naturalRatio A = 6 * anisotropy A / (45 * (mean A)^2 + 7 * anisotropy A) := by
  have hp := parallel_invariants A
  have hc := perpendicular_invariants A
  rw [symPart_eq A h] at hp hc
  rw [skew_eq_zero A h] at hc
  unfold naturalRatio
  rw [← mul_div_mul_left _ _ (by norm_num : (45 : ℝ) ≠ 0)]
  congr 1 <;> linarith

/-- A symmetric tensor with positive parallel intensity. -/
def Active (A : Tensor) : Prop := 0 < 45 * (mean A)^2 + 4 * anisotropy A

/-- Positivity of the parallel intensity detects exactly the nonzero symmetric derivatives. -/
theorem active_iff_nonzero (A : Tensor) (h : Aᵀ = A) : Active A ↔ A ≠ 0 := by
  constructor
  · rintro ha rfl
    simp [Active, mean, anisotropy] at ha
  · intro hn
    by_contra hzero
    unfold Active at hzero
    have hg := anisotropy_nonneg A
    have hm : mean A = 0 := by
      by_contra hm
      nlinarith [sq_pos_of_ne_zero hm]
    have hz : anisotropy A = 0 := by rw [hm] at hzero; linarith
    exact hn (by simpa [hm] using (anisotropy_zero_iff_isotropic A h).mp hz)

/-- Orientational activity and the upstream adjacent-level selection rule agree:
some polarization component has a nonvanishing transition matrix element. -/
theorem active_iff_component_transition (α : ℝ → Tensor) (h : (derivedTensor α)ᵀ = derivedTensor α)
    {q : ℝ} (hq : 0 < q) (v : ℕ) :
    Active (derivedTensor α) ↔ ∃ i j, RamanScattering.polarizabilityElement
      (fun t => α t i j) q (v + 1) v ≠ 0 := by
  simp_rw [component_active_iff α _ _ hq v]
  rw [active_iff_nonzero _ h]
  constructor
  · intro hn
    by_contra! hz
    exact hn (Matrix.ext hz)
  · rintro ⟨i, j, hn⟩ he
    exact hn (congrFun (congrFun he i) j)

/-- The linear depolarization ratio lies between zero and three quarters. -/
theorem linear_bounds (A : Tensor) (h : Aᵀ = A) (ha : Active A) :
    0 ≤ linearRatio A ∧ linearRatio A ≤ 3 / 4 := by
  rw [linear_ratio_formula A h]
  refine ⟨div_nonneg (mul_nonneg (by norm_num) (anisotropy_nonneg A)) ha.le,
    (div_le_iff₀ ha).2 ?_⟩
  nlinarith [sq_nonneg (mean A)]

/-- The linear ratio vanishes exactly when the anisotropy vanishes. -/
theorem linear_zero_iff (A : Tensor) (h : Aᵀ = A) (ha : Active A) :
    linearRatio A = 0 ↔ anisotropy A = 0 := by
  simp [linear_ratio_formula A h, div_eq_zero_iff, ha.ne']

/-- A zero mean characterizes the limiting ratio of three quarters. -/
theorem linear_depolarized_iff (A : Tensor) (h : Aᵀ = A) (ha : Active A) :
    linearRatio A = 3 / 4 ↔ mean A = 0 := by
  rw [linear_ratio_formula A h, div_eq_iff ha.ne']
  constructor
  · intro he
    nlinarith [sq_nonneg (mean A)]
  · intro he
    rw [he]
    ring

/-- The linear ratio is below three quarters exactly when the mean is nonzero. -/
theorem linear_polarized_iff (A : Tensor) (h : Aᵀ = A) (ha : Active A) :
    linearRatio A < 3 / 4 ↔ mean A ≠ 0 := by
  exact (lt_iff_le_and_ne.trans (and_iff_right (linear_bounds A h ha).2)).trans
    (linear_depolarized_iff A h ha).not

/-- Bounds for the natural-light ratio. -/
theorem natural_bounds (A : Tensor) (h : Aᵀ = A) (ha : Active A) :
    0 ≤ naturalRatio A ∧ naturalRatio A ≤ 6/7 := by
  have hn := anisotropy_nonneg A
  unfold Active at ha
  have hd : 0 < 45 * (mean A)^2 + 7 * anisotropy A := by linarith
  rw [natural_ratio_formula A h]
  refine ⟨div_nonneg (by positivity) hd.le, (div_le_iff₀ hd).2 ?_⟩
  nlinarith [sq_nonneg (mean A)]

/-- Conversion between natural and linear ratios. -/
theorem natural_linear_conversion (A : Tensor) (h : Aᵀ = A) (ha : Active A) :
    naturalRatio A = 2 * linearRatio A / (1 + linearRatio A) := by
  have hp := parallel_invariants A
  rw [symPart_eq A h] at hp
  unfold Active at ha
  have hpos : 0 < parallelPower A := by linarith
  unfold naturalRatio linearRatio
  rw [one_add_div hpos.ne', ← mul_div_assoc, div_div_div_cancel_right₀ hpos.ne']

/-- For finite ratios the skew invariant competes with the squared mean;
the symmetric anisotropy cancels from all three comparisons. -/
theorem asymmetric_classification (A : Tensor) (hp : 0 < parallelPower A) :
    (linearRatio A < 3 / 4 ↔ 4 * skewAnisotropy A < 27 * (mean A)^2) ∧
    (linearRatio A = 3 / 4 ↔ 4 * skewAnisotropy A = 27 * (mean A)^2) ∧
    (3 / 4 < linearRatio A ↔ 27 * (mean A)^2 < 4 * skewAnisotropy A) := by
  have hd : 0 < 45 * (mean A)^2 + 4 * anisotropy (symPart A) := by
    rw [← parallel_invariants]; positivity
  rw [asymmetric_ratio, div_lt_iff₀ hd, div_eq_iff hd.ne', lt_div_iff₀ hd]
  exact ⟨by constructor <;> intro e <;> linarith,
    by constructor <;> intro e <;> linarith, by constructor <;> intro e <;> linarith⟩

/-- Inverse polarization requires a skew contribution. -/
theorem inverse_requires_skew (A : Tensor) (hp : 0 < parallelPower A)
    (hi : 3 / 4 < linearRatio A) : 0 < skewAnisotropy A ∧ Aᵀ ≠ A := by
  have ht := (asymmetric_classification A hp).2.2.mp hi
  have hs : 0 < skewAnisotropy A := by nlinarith [sq_nonneg (mean A)]
  exact ⟨hs, fun h => hs.ne' (skew_eq_zero A h)⟩

/-- Extended intensity ratio, including a dark parallel channel. -/
def extendedRatio (A : Tensor) : ENNReal :=
  ENNReal.ofReal (perpendicularPower A) / ENNReal.ofReal (parallelPower A)

/-- Inverse polarization for a traceless tensor with skew part. -/
theorem traceless_skew_inverse (A : Tensor) (hm : mean A = 0) (hk : 0 < skewAnisotropy A) :
    (0 < parallelPower A ∧ 3 / 4 < linearRatio A) ∨
    (parallelPower A = 0 ∧ extendedRatio A = ⊤) := by
  have hd := parallel_invariants A
  have hc := perpendicular_invariants A
  have hn := anisotropy_nonneg (symPart A)
  rw [hm] at hd
  by_cases hp : 0 < parallelPower A
  · left
    exact ⟨hp, (asymmetric_classification A hp).2.2.mpr (by rw [hm]; linarith)⟩
  · right
    have hz : parallelPower A = 0 := by linarith
    have hpos : 0 < perpendicularPower A := by linarith
    exact ⟨hz, ENNReal.div_eq_top_iff.mpr (Or.inl
      ⟨(ENNReal.ofReal_pos.mpr hpos).ne', by simp [hz]⟩)⟩

section PointGroup
variable {G : Type*} [Group G] (R : G →* Tensor)
  (orth : ∀ g, (R g)ᵀ * R g = 1)

/-- The tensor belongs to the fixed subspace of the point group. -/
def TotallySymmetric (A : Tensor) : Prop := ∀ g, rotate (R g) A = A

include orth

/-- A vanishing orbit sum forces zero mean. -/
theorem zero_orbit_sum_mean [Fintype G] (A : Tensor) (hs : ∑ g, rotate (R g) A = 0) :
    mean A = 0 := by
  have hi (g : G) := mean_rotate (R g) A (orth g)
  have he := congrArg mean hs
  change (∑ g, rotate (R g) A).trace / 3 = (0 : Tensor).trace / 3 at he
  rw [trace_sum, Finset.sum_div] at he
  change ∑ g, mean (rotate (R g) A) = _ at he
  simpa [hi, Fintype.card_ne_zero] using he

/-- A tensor line transforming by a scalar character of zero group sum
has zero group average, hence any active band on it is depolarized. -/
theorem character_depolarized [Fintype G] (A : Tensor) (h : Aᵀ = A) (ha : Active A)
    (χ : G →* ℝ) (hχ : ∑ g, χ g = 0) (hc : ∀ g, rotate (R g) A = χ g • A) :
    mean A = 0 ∧ linearRatio A = 3 / 4 := by
  have hs : ∑ g, rotate (R g) A = 0 := by simp_rw [hc]; rw [← Finset.sum_smul, hχ, zero_smul]
  have hm := zero_orbit_sum_mean R orth A hs
  exact ⟨hm, (linear_depolarized_iff A h ha).mpr hm⟩

/-- Polarization forces the trivial character. -/
theorem polarized_character_trivial (A : Tensor) (h : Aᵀ = A) (ha : Active A)
    (χ : G →* ℝ) (hc : ∀ g, rotate (R g) A = χ g • A) (hp : linearRatio A < 3 / 4) :
    mean A ≠ 0 ∧ (∀ g, χ g = 1) ∧ TotallySymmetric R A := by
  have hm := (linear_polarized_iff A h ha).mp hp
  have htriv (g : G) : χ g = 1 := by
    have he := mean_rotate (R g) A (orth g)
    rw [hc, mean, Matrix.trace_smul] at he
    change χ g * A.trace / 3 = mean A at he
    have he' : (χ g - 1) * mean A = 0 := by unfold mean at *; linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp he').resolve_right hm)
  exact ⟨hm, htriv, fun g => by rw [hc, htriv, one_smul]⟩

/-- Invariance of a tensor subspace under the Cartesian point-group action. -/
def Stable (V : Submodule ℝ Tensor) : Prop := ∀ g B, B ∈ V → rotate (R g) B ∈ V

/-- A mode of pure symmetry type lies in an irreducible tensor subspace. -/
def PureMode (A : Tensor) : Prop :=
  ∃ V : Submodule ℝ Tensor, A ∈ V ∧ Stable R V ∧
    ∀ W : Submodule ℝ Tensor, W ≤ V → Stable R W → W = ⊥ ∨ W = V

/-- On an irreducible mode space the kernel of the trace is invariant.
A nonzero mean makes that kernel proper, hence zero. Each group operation
preserves the trace and therefore fixes the tensor itself. -/
theorem polarized_totallySymmetric (A : Tensor) (h : Aᵀ = A) (ha : Active A)
    (hs : PureMode R A) (hp : linearRatio A < 3 / 4) :
    TotallySymmetric R A ∧ mean A ≠ 0 := by
  have hm := (linear_polarized_iff A h ha).mp hp
  obtain ⟨V, hA, hV, hirr⟩ := hs
  let W := V ⊓ (Matrix.traceLinearMap (Fin 3) ℝ ℝ).ker
  have tr_rot (g : G) (B : Tensor) : (rotate (R g) B).trace = B.trace := by
    simp [rotate, trace_mul_cycle (R g) B (R g)ᵀ, orth]
  have hW : Stable R W := by
    intro g B hB
    exact ⟨hV g B hB.1, (tr_rot g B).trans hB.2⟩
  have hbot : W = ⊥ := (hirr W inf_le_left hW).resolve_right (by
    intro he
    have hw : A ∈ W := he ▸ hA
    exact hm (by simp [mean, show A.trace = 0 from hw.2]))
  refine ⟨fun g => sub_eq_zero.mp ?_, hm⟩
  have hw : rotate (R g) A - A ∈ W :=
    ⟨V.sub_mem (hV g A hA) hA, by change (rotate (R g) A - A).trace = 0; rw [trace_sub, tr_rot,
      sub_self]⟩
  simpa [hbot] using hw

variable {M : Type*} (A : M → Tensor) (symm : ∀ m, (A m)ᵀ = A m)
  (active : ∀ m, Active (A m)) (adapted : ∀ m, PureMode R (A m))
  (visible : ∀ m, TotallySymmetric R (A m) → mean (A m) ≠ 0)

/-- Assignment without a visibility assumption, restricted to totally symmetric
modes with nonzero trace derivative. -/
def polarizedVisibleBandEquiv :
    {m // linearRatio (A m) < 3 / 4} ≃ {m // TotallySymmetric R (A m) ∧ mean (A m) ≠ 0} :=
  Equiv.subtypeEquivRight fun m =>
    ⟨polarized_totallySymmetric R orth _ (symm m) (active m) (adapted m),
      fun hs => (linear_polarized_iff _ (symm m) (active m)).mpr hs.2⟩

/-- With one resolved band per active mode and a nonzero mean derivative on
every totally symmetric mode, assignment preserves the original mode index. -/
def polarizedBandEquiv :
    {m // linearRatio (A m) < 3 / 4} ≃ {m // TotallySymmetric R (A m)} :=
  Equiv.subtypeEquivRight fun m =>
    ⟨fun hp => (polarized_totallySymmetric R orth _ (symm m) (active m) (adapted m) hp).1,
      fun hs => (linear_polarized_iff _ (symm m) (active m)).mpr (visible m hs)⟩

include symm active adapted visible in
/-- Number of polarized Raman bands. -/
theorem polarized_band_count [Fintype M] [DecidablePred (fun m => linearRatio (A m) < 3 / 4)]
    [DecidablePred (fun m => TotallySymmetric R (A m))] :
    Fintype.card {m // linearRatio (A m) < 3 / 4} =
      Fintype.card {m // TotallySymmetric R (A m)} :=
  Fintype.card_congr (polarizedBandEquiv R orth A symm active adapted visible)
end PointGroup

/-- Tetrahedral breathing derivative with common diagonal entry c. -/
theorem ccl4_breathing (c : ℝ) (hc : c ≠ 0) :
    Active (c • (1 : Tensor)) ∧ linearRatio (c • (1 : Tensor)) = 0 := by
  have hm : mean (c • (1 : Tensor)) = c := by simp [mean]
  have hg : anisotropy (c • (1 : Tensor)) = 0 := by simp [anisotropy]
  have ha : Active (c • (1 : Tensor)) := by
    unfold Active; rw [hm, hg]; nlinarith [sq_pos_of_ne_zero hc]
  exact ⟨ha, (linear_zero_iff _ (by simp) ha).mpr hg⟩

/-- Representative diagonal E and off-diagonal T₂ components of CCl₄. -/
theorem ccl4_traceless_components :
    let E : Tensor := diagonal ![1, -1, 0]
    let T : Tensor := !![0, 1, 0; 1, 0, 0; 0, 0, 0]
    Active E ∧ linearRatio E = 3 / 4 ∧ Active T ∧ linearRatio T = 3 / 4 := by
  norm_num [Active, mean, trace, diag, Fin.sum_univ_three, anisotropy, linearRatio,
    perpendicularPower, totalPower, parallelPower, evenQuartic, isotropic_fourth_moments.1,
    isotropic_fourth_moments.2, Matrix.mul_apply]

/-- Orthorhombic-axis sign changes, in particular the operations of C₂ᵥ,
fix a diagonal derivative. -/
theorem diagonal_fixed (d signs : Fin 3 → ℝ)
    (ho : (diagonal signs)ᵀ * diagonal signs = 1) :
    rotate (diagonal signs) (diagonal d) = diagonal d := by
  have hc : diagonal signs * diagonal d = diagonal d * diagonal signs := by
    simp_rw [Matrix.diagonal_mul_diagonal]; simp [mul_comm]
  simp only [Matrix.diagonal_transpose] at ho
  rw [rotate, hc, Matrix.mul_assoc, Matrix.diagonal_transpose, ho, Matrix.mul_one]

/-- Water A₁ example and an allowed traceless A₁ derivative in the same axes.
Both are fixed by all C₂ᵥ diagonal sign matrices. The latter supplies the
counterexample to an unconditional symmetry count. -/
theorem water_a1_witnesses :
    let A : Tensor := diagonal ![1, 2, 3]
    let B : Tensor := diagonal ![1, -1, 0]
    Active A ∧ linearRatio A = 3/64 ∧ 0 < linearRatio A ∧ linearRatio A < 3 / 4 ∧
    Active B ∧ mean B = 0 ∧ linearRatio B = 3 / 4 := by
  norm_num [Active, mean, trace, diag, Fin.sum_univ_three, anisotropy, linearRatio,
    perpendicularPower, totalPower, parallelPower, evenQuartic, isotropic_fourth_moments.1,
    isotropic_fourth_moments.2, Matrix.mul_apply]

end
end FormalChem.SpectroscopyAndPhotochemistry.RamanDepolarization
