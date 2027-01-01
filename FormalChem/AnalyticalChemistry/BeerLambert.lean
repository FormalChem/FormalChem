module

public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic.TFAE
import Mathlib.Tactic.Linarith

/-! # Multicomponent Beer–Lambert inversion

The optical depth along a ray is the integral of the local attenuation coefficient.
For a homogeneous dilute solution, each monochromatic channel measures the sum of
the component absorbances. The model excludes interactions between components,
fluorescence, scattering and nonlinear saturation.

For a positive path length and a full column rank absorptivity matrix, we study
both ordinary least squares over real vectors and least squares over nonnegative
concentrations. The latter projects the measured optical depths onto the convex
cone of attainable absorbances.

## Physical Scope
- Quantities use the units and types declared by this module.
- Positivity and regularity hypotheses mark its admissible regime.
- Equations follow the stated coordinates and constitutive conventions.
- Results cover the finite or asymptotic regime in their hypotheses.
- Behavior outside those hypotheses is not inferred by these results.
-/

@[expose] public section

namespace FormalChem.AnalyticalChemistry.BeerLambert

open Matrix
open scoped Matrix
noncomputable section

/-- Local attenuation along a slab. The intensity need only be continuous at the faces. -/
structure InhomogeneousRadiativeAttenuation (κ I : ℝ → ℝ) (l : ℝ) : Prop where
  coeff_continuous : ContinuousOn κ (Set.Icc 0 l)
  continuous : ContinuousOn I (Set.Icc 0 l)
  ode : ∀ x ∈ Set.Ioo 0 l, HasDerivAt I (-κ x * I x) x

/-- The integrating factor is the exponential of the accumulated optical depth.
The identity holds for continuous coefficients of either sign. -/
theorem InhomogeneousRadiativeAttenuation.integral {κ I : ℝ → ℝ} {l : ℝ}
    (h : InhomogeneousRadiativeAttenuation κ I l) (hl : 0 ≤ l) :
    ∀ x ∈ Set.Icc 0 l, I x = I 0 * Real.exp (-(∫ t in (0 : ℝ)..x, κ t)) := by
  let τ := fun x => ∫ t in (0 : ℝ)..x, κ t
  have hτ : ContinuousOn τ (Set.Icc 0 l) := by
    simpa only [Set.uIcc_of_le hl] using intervalIntegral.continuousOn_primitive_interval'
      (h.coeff_continuous.intervalIntegrable_of_Icc hl (μ := MeasureTheory.volume))
      Set.left_mem_uIcc
  let f := fun x => Real.exp (τ x) * I x
  have hc : ContinuousOn f (Set.Icc 0 l) := hτ.rexp.mul h.continuous
  have hd (y : ℝ) (hy : y ∈ Set.Ioo 0 l) : HasDerivAt f 0 y := by
    have hk := h.coeff_continuous.mono Set.Ioo_subset_Icc_self
    have hτ' : HasDerivAt τ (κ y) y :=
      intervalIntegral.integral_hasDerivAt_right
        ((h.coeff_continuous.mono (Set.Icc_subset_Icc_right hy.2.le)).intervalIntegrable_of_Icc
          hy.1.le)
        (hk.stronglyMeasurableAtFilter isOpen_Ioo y hy) (hk.continuousAt (isOpen_Ioo.mem_nhds hy))
    apply (hτ'.exp.mul (h.ode y hy)).congr_deriv
    ring
  intro x hx
  rcases hx.1.eq_or_lt with he | hpos
  · simp [← he]
  obtain ⟨_, _, hs⟩ := exists_hasDerivAt_eq_slope f (fun _ => 0) hpos
    (hc.mono (Set.ordConnected_Icc.out (Set.left_mem_Icc.mpr hl) hx))
    (fun y hy => hd y ⟨hy.1, hy.2.trans_le hx.2⟩)
  have he := (eq_div_iff (sub_ne_zero.mpr hpos.ne')).mp hs
  have hf : Real.exp (τ x) * I x = I 0 := by
    simpa [f, τ] using sub_eq_zero.mp (show f x - f 0 = 0 by rw [← he, zero_mul])
  rw [Real.exp_neg, ← div_eq_mul_inv, eq_div_iff (Real.exp_pos _).ne', mul_comm]
  exact hf

/-- A strictly positive local coefficient attenuates a positive incident intensity
at every positive depth, including the exit face. -/
theorem InhomogeneousRadiativeAttenuation.intensity_bounds {κ I : ℝ → ℝ} {l x : ℝ}
    (h : InhomogeneousRadiativeAttenuation κ I l) (hκ : ∀ t ∈ Set.Icc 0 l, 0 < κ t)
    (h₀ : 0 < I 0) (hx : x ∈ Set.Ioc 0 l) : 0 < I x ∧ I x < I 0 := by
  have hs : Set.Icc 0 x ⊆ Set.Icc 0 l := Set.Icc_subset_Icc_right hx.2
  have ht : 0 < ∫ t in (0 : ℝ)..x, κ t :=
    intervalIntegral.integral_pos hx.1 (h.coeff_continuous.mono hs)
      (fun t ht => (hκ t (hs (Set.Ioc_subset_Icc_self ht))).le)
      ⟨x, ⟨hx.1.le, le_rfl⟩, hκ x (Set.Ioc_subset_Icc_self hx)⟩
  rw [h.integral (hx.1.le.trans hx.2) x (Set.Ioc_subset_Icc_self hx)]
  exact ⟨mul_pos h₀ (Real.exp_pos _),
    mul_lt_of_lt_one_right h₀ (Real.exp_lt_one_iff.mpr (neg_neg_of_pos ht))⟩

/-- Constant attenuation in a homogeneous medium. Only continuity is required at the faces. -/
structure RadiativeAttenuation (κ : ℝ) (I : ℝ → ℝ) (l : ℝ) : Prop where
  continuous : ContinuousOn I (Set.Icc 0 l)
  ode : ∀ x ∈ Set.Ioo 0 l, HasDerivAt I (-κ * I x) x

/-- A constant coefficient gives the homogeneous exponential law. -/
theorem radiativeAttenuation_unique {κ l : ℝ} {I : ℝ → ℝ} (hl : 0 ≤ l)
    (h : RadiativeAttenuation κ I l) :
    ∀ x ∈ Set.Icc 0 l, I x = I 0 * Real.exp (-κ * x) := by
  have h' : InhomogeneousRadiativeAttenuation (fun _ => κ) I l :=
    ⟨continuousOn_const, h.continuous, h.ode⟩
  simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm κ,
    neg_mul] using h'.integral hl

variable {W S : Type*} [Fintype W] [Fintype S]

/-- Absorbance spectrum of a mixture at a fixed path length. -/
def absorbance (l : ℝ) (E : Matrix W S ℝ) (c : S → ℝ) : W → ℝ :=
  (l • E) *ᵥ c

omit [Fintype W] in
/-- Each channel has positive exit intensity and natural-log optical depth `l * (E *ᵥ c) w`. -/
theorem radiativeAttenuation_absorbance {l : ℝ} (hl : 0 ≤ l) (E : Matrix W S ℝ)
    (c : S → ℝ) (I₀ : W → ℝ) (I : W → ℝ → ℝ) (h₀ : ∀ w, 0 < I₀ w)
    (h : ∀ w, RadiativeAttenuation ((E *ᵥ c) w) (I w) l ∧ I w 0 = I₀ w) :
    (∀ w, 0 < I w l) ∧ (fun w => Real.log (I₀ w / I w l)) = absorbance l E c := by
  have exit (w : W) : I w l = I₀ w * Real.exp (-(E *ᵥ c) w * l) := by
    rw [radiativeAttenuation_unique hl (h w).1 l ⟨hl, le_rfl⟩, (h w).2]
  constructor
  · intro w
    rw [exit]
    exact mul_pos (h₀ w) (Real.exp_pos _)
  · funext w
    rw [exit, Real.log_div (h₀ w).ne' (mul_pos (h₀ w) (Real.exp_pos _)).ne',
      Real.log_mul (h₀ w).ne' (Real.exp_pos _).ne', Real.log_exp, absorbance,
      smul_mulVec, Pi.smul_apply, smul_eq_mul]
    ring

/-- Gram matrix of the species spectra. -/
def gramMatrix (E : Matrix W S ℝ) : Matrix S S ℝ := Eᵀ * E

/-- Concentrations inferred by a linear inverse calibration. -/
def recoverConc (l : ℝ) (L : Matrix S W ℝ) (A : W → ℝ) : S → ℝ :=
  l⁻¹ • (L *ᵥ A)

variable [DecidableEq S]

/-- Ordinary least-squares inverse of the spectral matrix. -/
def leftInvOLS (E : Matrix W S ℝ) : Matrix S W ℝ := (gramMatrix E)⁻¹ * Eᵀ

/-- Spectral matrix acting between Euclidean spaces. -/
def toEuclideanCLM (E : Matrix W S ℝ) : EuclideanSpace ℝ S →L[ℝ] EuclideanSpace ℝ W :=
  E.toEuclideanLin.toContinuousLinearMap

omit [DecidableEq S] in
private theorem gram_posDef (E : Matrix W S ℝ) (hE : Function.Injective E.mulVec) :
    (gramMatrix E).PosDef := by
  simpa only [gramMatrix, conjTranspose_eq_transpose_of_trivial] using
    PosDef.conjTranspose_mul_self E hE

omit [Fintype W] [DecidableEq S] in
private theorem absorbance_injective {l : ℝ} (hl : 0 < l) (E : Matrix W S ℝ)
    (hE : Function.Injective E.mulVec) : Function.Injective (absorbance l E) := by
  intro x y h
  apply hE
  apply smul_right_injective (W → ℝ) hl.ne'
  simpa only [absorbance, smul_mulVec] using h

omit [DecidableEq S] in
/-- Equivalent criteria for identifying the concentrations. -/
theorem identifiable_tfae {l : ℝ} (hl : 0 < l) (E : Matrix W S ℝ) :
    List.TFAE [Function.Injective (absorbance l E), Function.Injective E.mulVec,
      LinearMap.ker E.mulVecLin = ⊥, E.rank = Fintype.card S, (gramMatrix E).PosDef] := by
  tfae_have 1 → 2 := fun h x y hxy => h (by simp only [absorbance, smul_mulVec, hxy])
  tfae_have 2 → 1 := absorbance_injective hl E
  tfae_have 2 ↔ 3 := by rw [← coe_mulVecLin, LinearMap.ker_eq_bot]
  tfae_have 3 ↔ 4 := by
    have h := E.mulVecLin.finrank_range_add_finrank_ker
    rw [Module.finrank_pi] at h
    rw [← Submodule.finrank_eq_zero, ← Matrix.finrank_range_mulVecLin]
    omega
  tfae_have 2 → 5 := gram_posDef E
  tfae_have 5 → 2 := fun h x y hxy => h.mulVec_injective (by
    simp only [gramMatrix, ← mulVec_mulVec, hxy])
  tfae_finish

/-- The least-squares inverse is a left inverse at full column rank. -/
theorem leftInvOLS_mul_self (E : Matrix W S ℝ) (hE : Function.Injective E.mulVec) :
    leftInvOLS E * E = 1 := by
  rw [leftInvOLS, Matrix.mul_assoc]
  exact (gramMatrix E).nonsing_inv_mul ((isUnit_iff_isUnit_det _).mp (gram_posDef E hE).isUnit)

private theorem recover_absorbance {l : ℝ} (hl : 0 < l) {E : Matrix W S ℝ}
    {L : Matrix S W ℝ} (hL : L * E = 1) (c : S → ℝ) :
    recoverConc l L (absorbance l E c) = c := by
  simp [absorbance, recoverConc, smul_mulVec, mulVec_smul, mulVec_mulVec, hL, smul_smul, hl.ne']

/-- Exact spectra give exact least-squares concentrations. -/
theorem recoverConc_leftInvOLS {l : ℝ} (hl : 0 < l) (E : Matrix W S ℝ)
    (hE : Function.Injective E.mulVec) (c : S → ℝ) :
    recoverConc l (leftInvOLS E) (absorbance l E c) = c :=
  recover_absorbance hl (leftInvOLS_mul_self E hE) c

/-- Invert the optical depths measured at the two faces of the medium. -/
theorem radiativeAttenuation_recoverConc {l : ℝ} (hl : 0 < l) (E : Matrix W S ℝ)
    (hE : Function.Injective E.mulVec) (c : S → ℝ) (I₀ : W → ℝ) (I : W → ℝ → ℝ)
    (h₀ : ∀ w, 0 < I₀ w)
    (h : ∀ w, RadiativeAttenuation ((E *ᵥ c) w) (I w) l ∧ I w 0 = I₀ w) :
    recoverConc l (leftInvOLS E) (fun w => Real.log (I₀ w / I w l)) = c := by
  rw [(radiativeAttenuation_absorbance hl.le E c I₀ I h₀ h).2, recoverConc_leftInvOLS hl E hE]

/-- Exact propagation of additive spectral error. -/
theorem error_propagation_exact {l : ℝ} (hl : 0 < l) {E : Matrix W S ℝ}
    {L : Matrix S W ℝ} (hL : L * E = 1) (c : S → ℝ) (δA : W → ℝ) :
    recoverConc l L (absorbance l E c + δA) - c = l⁻¹ • (L *ᵥ δA) := by
  simpa only [recoverConc, mulVec_add, smul_add, add_sub_cancel_left] using
    congrArg (fun z => (z + l⁻¹ • (L *ᵥ δA)) - c) (recover_absorbance hl hL c)

/-- Operator-norm bound on the concentration error. -/
theorem error_propagation_bound [DecidableEq W] {l : ℝ} (hl : 0 < l) {E : Matrix W S ℝ}
    {L : Matrix S W ℝ} (hL : L * E = 1) (c : S → ℝ) (δA : W → ℝ) :
    ‖WithLp.toLp 2 (recoverConc l L (absorbance l E c + δA) - c)‖ ≤
      l⁻¹ * ‖toEuclideanCLM L‖ * ‖WithLp.toLp 2 δA‖ := by
  rw [error_propagation_exact hl hL, WithLp.toLp_smul, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hl), mul_assoc]
  exact mul_le_mul_of_nonneg_left ((toEuclideanCLM L).le_opNorm _) (inv_nonneg.mpr hl.le)

private theorem injective_of_leftInv {E : Matrix W S ℝ} {L : Matrix S W ℝ}
    (hL : L * E = 1) : Function.Injective E.mulVec := by
  intro x y hxy
  simpa only [mulVec_mulVec, hL, one_mulVec] using congrArg L.mulVec hxy

/-- Orthogonal decomposition of the Gram matrix of a left inverse. -/
theorem leftInv_gram_pythagoras {E : Matrix W S ℝ} {L : Matrix S W ℝ} (hL : L * E = 1) :
    L * Lᵀ = leftInvOLS E * (leftInvOLS E)ᵀ +
      (L - leftInvOLS E) * (L - leftInvOLS E)ᵀ := by
  let D := L - leftInvOLS E
  have hDE : D * E = 0 := by
    simp [D, Matrix.sub_mul, hL, leftInvOLS_mul_self E (injective_of_leftInv hL)]
  have hcross : D * (leftInvOLS E)ᵀ = 0 := by
    rw [leftInvOLS, transpose_mul, transpose_transpose, ← Matrix.mul_assoc, hDE, Matrix.zero_mul]
  have hcross' : leftInvOLS E * Dᵀ = 0 := by
    simpa only [transpose_mul, transpose_transpose, transpose_zero] using congrArg transpose hcross
  have hsum : leftInvOLS E + D = L := add_sub_cancel _ _
  calc
    L * Lᵀ = (leftInvOLS E + D) * (leftInvOLS E + D)ᵀ := by rw [hsum]
    _ = leftInvOLS E * (leftInvOLS E)ᵀ + D * Dᵀ := by
      simp only [transpose_add, Matrix.add_mul, Matrix.mul_add, hcross, hcross', add_zero, zero_add]

omit [DecidableEq S] in
private theorem gram_quadratic_norm (M : Matrix S W ℝ) (v : S → ℝ) :
    v ⬝ᵥ ((M * Mᵀ) *ᵥ v) = ‖WithLp.toLp 2 (Mᵀ *ᵥ v)‖ ^ 2 := by
  rw [← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, EuclideanSpace.real_norm_sq_eq]
  simp only [dotProduct, sq]

/-- Gauss–Markov optimality of the least-squares inverse. -/
theorem leftInvOLS_gauss_markov_optimal {E : Matrix W S ℝ} {L : Matrix S W ℝ}
    (hL : L * E = 1) (v : S → ℝ) :
    v ⬝ᵥ ((leftInvOLS E * (leftInvOLS E)ᵀ) *ᵥ v) ≤ v ⬝ᵥ ((L * Lᵀ) *ᵥ v) := by
  rw [leftInv_gram_pythagoras hL, add_mulVec, dotProduct_add, le_add_iff_nonneg_right,
    gram_quadratic_norm]
  exact sq_nonneg _

/-- Excess squared Frobenius norm of a left inverse. -/
theorem leftInvOLS_frobenius_sq_eq {E : Matrix W S ℝ} {L : Matrix S W ℝ} (hL : L * E = 1) :
    (L * Lᵀ).trace = (leftInvOLS E * (leftInvOLS E)ᵀ).trace +
      ((L - leftInvOLS E) * (L - leftInvOLS E)ᵀ).trace := by
  rw [leftInv_gram_pythagoras hL, trace_add]

omit [DecidableEq S] in
private theorem trace_mul_transpose_eq (M : Matrix S W ℝ) :
    (M * Mᵀ).trace = ∑ i, ∑ j, (M i j) ^ 2 := by
  simp [trace, diag, Matrix.mul_apply, sq]

/-- Least squares minimizes the Frobenius norm among left inverses. -/
theorem leftInvOLS_frobenius_le {E : Matrix W S ℝ} {L : Matrix S W ℝ} (hL : L * E = 1) :
    ∑ i, ∑ j, (leftInvOLS E i j) ^ 2 ≤ ∑ i, ∑ j, (L i j) ^ 2 := by
  rw [← trace_mul_transpose_eq, ← trace_mul_transpose_eq, leftInvOLS_frobenius_sq_eq hL,
    le_add_iff_nonneg_right, trace_mul_transpose_eq]
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _

private theorem norm_transpose [DecidableEq W] (M : Matrix S W ℝ) :
    ‖toEuclideanCLM Mᵀ‖ = ‖toEuclideanCLM M‖ := by
  rw [toEuclideanCLM, ← conjTranspose_eq_transpose_of_trivial M,
    toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_toContinuousLinearMap]
  exact ContinuousLinearMap.adjoint.norm_map _

/-- Least squares minimizes the operator norm among left inverses. -/
theorem leftInvOLS_opNorm_le [DecidableEq W] {E : Matrix W S ℝ} {L : Matrix S W ℝ}
    (hL : L * E = 1) :
    ‖toEuclideanCLM (leftInvOLS E)‖ ≤ ‖toEuclideanCLM L‖ := by
  rw [← norm_transpose (leftInvOLS E), ← norm_transpose L]
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro v
  apply le_trans _ ((toEuclideanCLM Lᵀ).le_opNorm v)
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  change ‖WithLp.toLp 2 ((leftInvOLS E)ᵀ *ᵥ v.ofLp)‖ ^ 2 ≤ ‖WithLp.toLp 2 (Lᵀ *ᵥ v.ofLp)‖ ^ 2
  simpa only [gram_quadratic_norm] using leftInvOLS_gauss_markov_optimal hL (WithLp.ofLp v)

private theorem normal_equations {l : ℝ} (hl : 0 < l) (E : Matrix W S ℝ)
    (hE : Function.Injective E.mulVec) (A : W → ℝ) :
    Eᵀ *ᵥ (absorbance l E (recoverConc l (leftInvOLS E) A) - A) = 0 := by
  have hunit := (isUnit_iff_isUnit_det _).mp (gram_posDef E hE).isUnit
  have hnormal : Eᵀ * (E * leftInvOLS E) = Eᵀ := by
    rw [← Matrix.mul_assoc, leftInvOLS]
    exact (gramMatrix E).mul_nonsing_inv_cancel_left _ hunit
  rw [mulVec_sub, absorbance, smul_mulVec, recoverConc, mulVec_smul E, smul_smul,
    mul_inv_cancel₀ hl.ne', one_smul, mulVec_mulVec A E, mulVec_mulVec, hnormal, sub_self]

/-- The least-squares estimate minimizes the spectral residual. -/
theorem recoverConc_leftInvOLS_min_residual {l : ℝ} (hl : 0 < l) (E : Matrix W S ℝ)
    (hE : Function.Injective E.mulVec) (A : W → ℝ) (c : S → ℝ) :
    let cStar := recoverConc l (leftInvOLS E) A
    ‖WithLp.toLp 2 (absorbance l E c - A)‖ ^ 2 =
      ‖WithLp.toLp 2 (absorbance l E cStar - A)‖ ^ 2 +
      ‖WithLp.toLp 2 (absorbance l E (c - cStar))‖ ^ 2 := by
  let cStar := recoverConc l (leftInvOLS E) A
  let r := absorbance l E cStar - A
  let d := absorbance l E (c - cStar)
  have hsplit : absorbance l E c - A = r + d := by
    dsimp only [r, d, absorbance]
    rw [mulVec_sub]
    abel
  have horth : d ⬝ᵥ r = 0 := by
    rw [dotProduct_comm]
    simp only [d, absorbance, smul_mulVec, dotProduct_smul, dotProduct_mulVec, ← mulVec_transpose]
    rw [show Eᵀ *ᵥ r = 0 from normal_equations hl E hE A, zero_dotProduct, smul_zero]
  change ‖WithLp.toLp 2 (absorbance l E c - A)‖ ^ 2 =
    ‖WithLp.toLp 2 r‖ ^ 2 + ‖WithLp.toLp 2 d‖ ^ 2
  rw [hsplit, WithLp.toLp_add]
  simp only [sq]
  apply norm_add_sq_eq_norm_sq_add_norm_sq_real
  simpa only [EuclideanSpace.inner_toLp_toLp, star_trivial] using horth

/-- Equality in the residual bound characterizes the estimate. -/
theorem recoverConc_leftInvOLS_min_residual_eq_iff {l : ℝ} (hl : 0 < l) (E : Matrix W S ℝ)
    (hE : Function.Injective E.mulVec) (A : W → ℝ) (c : S → ℝ) :
    let cStar := recoverConc l (leftInvOLS E) A
    ‖WithLp.toLp 2 (absorbance l E c - A)‖ =
      ‖WithLp.toLp 2 (absorbance l E cStar - A)‖ ↔ c = cStar := by
  let cStar := recoverConc l (leftInvOLS E) A
  constructor
  · intro heq
    have h := recoverConc_leftInvOLS_min_residual hl E hE A c
    rw [heq] at h
    have hz : ‖WithLp.toLp 2 (absorbance l E (c - cStar))‖ = 0 := by
      simpa only [sq_eq_zero_iff] using add_eq_left.mp h.symm
    have hd := (WithLp.toLp_eq_zero 2).mp (norm_eq_zero.mp hz)
    apply sub_eq_zero.mp
    apply absorbance_injective hl E hE
    simpa only [absorbance, mulVec_zero] using hd
  · rintro rfl
    rfl

/-! ### Nonnegative least squares -/

omit [DecidableEq S] in
private theorem exists_nonneg_projection {l : ℝ} (hl : 0 < l) (E : Matrix W S ℝ)
    (hE : Function.Injective E.mulVec) (A : W → ℝ) :
    ∃ cStar : S → ℝ, 0 ≤ cStar ∧ ∀ c : S → ℝ, 0 ≤ c →
      ‖WithLp.toLp 2 (absorbance l E cStar - A)‖ ^ 2 +
        ‖WithLp.toLp 2 (absorbance l E c - absorbance l E cStar)‖ ^ 2 ≤
        ‖WithLp.toLp 2 (absorbance l E c - A)‖ ^ 2 := by
  let B : (S → ℝ) →ₗ[ℝ] EuclideanSpace ℝ W :=
    (WithLp.linearEquiv 2 ℝ (W → ℝ)).symm.toLinearMap.comp (l • E).mulVecLin
  let K := B '' Set.Ici 0
  have hinj : Function.Injective B :=
    (WithLp.toLp_injective 2).comp (absorbance_injective hl E hE)
  have hclosed : IsClosed K :=
    (LinearMap.isClosedEmbedding_of_injective (LinearMap.ker_eq_bot.mpr hinj)).isClosedMap
      _ isClosed_Ici
  have hconv : Convex ℝ K := (convex_Ici (𝕜 := ℝ) 0).linear_image B
  have hne : K.Nonempty := ⟨B 0, 0, Set.self_mem_Ici, rfl⟩
  let u := WithLp.toLp 2 A
  obtain ⟨v, hv, hmin⟩ := exists_norm_eq_iInf_of_complete_convex hne hclosed.isComplete hconv u
  have hproj := (norm_eq_iInf_iff_real_inner_le_zero hconv hv).mp hmin
  obtain ⟨cStar, hcStar, rfl⟩ := hv
  refine ⟨cStar, hcStar, fun c hc => ?_⟩
  have hip := hproj (B c) ⟨c, hc, rfl⟩
  rw [WithLp.toLp_sub, WithLp.toLp_sub, WithLp.toLp_sub]
  change ‖B cStar - u‖ ^ 2 + ‖B c - B cStar‖ ^ 2 ≤ ‖B c - u‖ ^ 2
  rw [norm_sub_rev (B cStar), norm_sub_rev (B c) u,
    ← sub_sub_sub_cancel_right u (B c) (B cStar), norm_sub_sq_real (u - B cStar) (B c - B cStar)]
  exact add_le_add_left (le_sub_iff_add_le.mpr (add_le_of_nonpos_right
    (mul_nonpos_of_nonneg_of_nonpos (by norm_num : (0 : ℝ) ≤ 2) hip))) _

/-- The nonnegative least-squares estimate for measured optical depths `A`.
The inequality on concentrations is pointwise, so absent components are allowed. -/
@[no_expose] def recoverConcNNLS {l : ℝ} (hl : 0 < l) (E : Matrix W S ℝ)
    (hE : Function.Injective E.mulVec) (A : W → ℝ) : S → ℝ :=
  (exists_nonneg_projection hl E hE A).choose

omit [DecidableEq S] in
/-- The constrained estimate is nonnegative in every component. -/
theorem recoverConcNNLS_nonneg {l : ℝ} (hl : 0 < l) (E : Matrix W S ℝ)
    (hE : Function.Injective E.mulVec) (A : W → ℝ) :
    0 ≤ recoverConcNNLS hl E hE A :=
  (exists_nonneg_projection hl E hE A).choose_spec.1

omit [DecidableEq S] in
/-- The excess squared residual bounds the squared distance between fitted spectra.
At the boundary of the orthant the inequality can be strict. -/
theorem recoverConcNNLS_min_residual {l : ℝ} (hl : 0 < l) (E : Matrix W S ℝ)
    (hE : Function.Injective E.mulVec) (A : W → ℝ) (c : S → ℝ) (hc : 0 ≤ c) :
    let cStar := recoverConcNNLS hl E hE A
    ‖WithLp.toLp 2 (absorbance l E cStar - A)‖ ^ 2 +
      ‖WithLp.toLp 2 (absorbance l E c - absorbance l E cStar)‖ ^ 2 ≤
      ‖WithLp.toLp 2 (absorbance l E c - A)‖ ^ 2 :=
  (exists_nonneg_projection hl E hE A).choose_spec.2 c hc

omit [DecidableEq S] in
/-- A feasible concentration attains the minimum residual only at the NNLS estimate. -/
theorem recoverConcNNLS_min_residual_eq_iff {l : ℝ} (hl : 0 < l) (E : Matrix W S ℝ)
    (hE : Function.Injective E.mulVec) (A : W → ℝ) (c : S → ℝ) (hc : 0 ≤ c) :
    let cStar := recoverConcNNLS hl E hE A
    ‖WithLp.toLp 2 (absorbance l E c - A)‖ =
      ‖WithLp.toLp 2 (absorbance l E cStar - A)‖ ↔ c = cStar := by
  constructor
  · intro heq
    have h := recoverConcNNLS_min_residual hl E hE A c hc
    rw [heq, add_le_iff_nonpos_right] at h
    have hz := sq_eq_zero_iff.mp (le_antisymm h (sq_nonneg _))
    exact absorbance_injective hl E hE (sub_eq_zero.mp ((WithLp.toLp_eq_zero 2).mp
      (norm_eq_zero.mp hz)))
  · rintro rfl
    rfl

/-- The constrained and ordinary estimates coincide exactly when the ordinary
least-squares estimate is componentwise nonnegative. -/
theorem recoverConcNNLS_eq_leftInvOLS_iff {l : ℝ} (hl : 0 < l) (E : Matrix W S ℝ)
    (hE : Function.Injective E.mulVec) (A : W → ℝ) :
    recoverConcNNLS hl E hE A = recoverConc l (leftInvOLS E) A ↔
      0 ≤ recoverConc l (leftInvOLS E) A := by
  constructor
  · intro heq
    rw [← heq]
    exact recoverConcNNLS_nonneg hl E hE A
  intro hc
  apply (recoverConc_leftInvOLS_min_residual_eq_iff hl E hE A _).mp
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  apply le_antisymm
  · exact (le_add_of_nonneg_right (sq_nonneg _)).trans
      (recoverConcNNLS_min_residual hl E hE A _ hc)
  · rw [recoverConc_leftInvOLS_min_residual hl E hE A (recoverConcNNLS hl E hE A)]
    exact le_add_of_nonneg_right (sq_nonneg _)

-- Retain the DecidableEq parameter of the public theorem.
set_option linter.unusedDecidableInType false in
/-- Exact data recover every nonnegative concentration, including boundary points. -/
theorem recoverConcNNLS_absorbance {l : ℝ} (hl : 0 < l) (E : Matrix W S ℝ)
    (hE : Function.Injective E.mulVec) (c : S → ℝ) (hc : 0 ≤ c) :
    recoverConcNNLS hl E hE (absorbance l E c) = c := by
  have heq := recoverConc_leftInvOLS hl E hE c
  exact ((recoverConcNNLS_eq_leftInvOLS_iff hl E hE _).mpr (heq.symm ▸ hc)).trans heq

/-- Projection bounds the spectral error by the measurement error, so the linear
inverse bound applies even when the noisy ordinary estimate has negative entries. -/
theorem recoverConcNNLS_error_propagation_bound [DecidableEq W] {l : ℝ} (hl : 0 < l)
    (E : Matrix W S ℝ) (hE : Function.Injective E.mulVec) (c : S → ℝ) (hc : 0 ≤ c)
    (δA : W → ℝ) :
    let cStar := recoverConcNNLS hl E hE (absorbance l E c + δA)
    ‖WithLp.toLp 2 (cStar - c)‖ ≤
      l⁻¹ * ‖toEuclideanCLM (leftInvOLS E)‖ * ‖WithLp.toLp 2 δA‖ := by
  let cStar := recoverConcNNLS hl E hE (absorbance l E c + δA)
  have hfit : ‖WithLp.toLp 2 (absorbance l E cStar - absorbance l E c)‖ ≤
      ‖WithLp.toLp 2 δA‖ := by
    have h := recoverConcNNLS_min_residual hl E hE (absorbance l E c + δA) c hc
    rw [sub_add_cancel_left, WithLp.toLp_neg, norm_neg] at h
    rw [WithLp.toLp_sub, norm_sub_rev, ← WithLp.toLp_sub]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      ((le_add_of_nonneg_left (sq_nonneg _)).trans h)
  have herr := error_propagation_bound hl (leftInvOLS_mul_self E hE) c
    (absorbance l E cStar - absorbance l E c)
  rw [add_sub_cancel, recoverConc_leftInvOLS hl E hE] at herr
  exact herr.trans (mul_le_mul_of_nonneg_left hfit (mul_nonneg (inv_nonneg.mpr hl.le)
    (norm_nonneg _)))

end

/-!
# Partial identification by one standard addition

## Assay assumptions

* Concentration `x` and the known spike increment `s` are in the same units.
* Blank-corrected responses before and after spiking lie in `[l,u]` and `[v,w]`.
* Both aliquots have the same positive linear sensitivity, with dilution already
  corrected. Signal units are arbitrary but common.
* The error model permits every pair in the rectangle. No distribution is assumed.
* Matrix effects that change sensitivity, uncertain spike size and shared
  blank uncertainty imposing correlated errors require a different model.

The exact compatibility test uses no division by the observed signal change.
Overlapping response bands can destroy every finite upper bound.
-/

namespace StandardAddition

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Eliminate the unknown common sensitivity. The reverse direction constructs
a compatible sensitivity even when response intervals overlap. -/
theorem compatible_iff {l u v w s x : K} (hl : 0 < l) (hu : l ≤ u)
    (hw : v ≤ w) (hs : 0 < s) (hx : 0 < x) :
    (∃ k : K, 0 < k ∧ l ≤ k * x ∧ k * x ≤ u ∧
      v ≤ k * (x + s) ∧ k * (x + s) ≤ w) ↔
      l * s ≤ (w - l) * x ∧ (v - u) * x ≤ u * s := by
  have ht := add_pos hx hs
  constructor
  · rintro ⟨k, _, h₁, h₂, h₃, h₄⟩
    constructor
    · linarith only [mul_le_mul_of_nonneg_right h₁ ht.le, mul_le_mul_of_nonneg_right h₄ hx.le]
    · linarith only [mul_le_mul_of_nonneg_right h₃ hx.le, mul_le_mul_of_nonneg_right h₂ ht.le]
  · rintro ⟨ha, hb⟩
    refine ⟨max (l / x) (v / (x + s)), (div_pos hl hx).trans_le (le_max_left _ _),
      (div_le_iff₀ hx).mp (le_max_left _ _), (le_div_iff₀ hx).mp ?_,
      (div_le_iff₀ ht).mp (le_max_right _ _), (le_div_iff₀ ht).mp ?_⟩
    · exact max_le (div_le_div_of_nonneg_right hu hx.le)
        ((div_le_div_iff₀ ht hx).mpr (by linarith only [hb]))
    · exact max_le ((div_le_div_iff₀ hx ht).mpr (by linarith only [ha]))
        (div_le_div_of_nonneg_right hw ht.le)

/-- Assuming at least one strictly increasing pair of signals is possible,
a finite upper concentration bound exists exactly for strictly separated bands. -/
theorem bounded_iff {l u v w s : K} (hl : 0 < l) (hu : l ≤ u)
    (hw : v ≤ w) (hgap : l < w) (hs : 0 < s) :
    (∃ B : K, ∀ x : K, 0 < x → (∃ k : K, 0 < k ∧ l ≤ k * x ∧ k * x ≤ u ∧
      v ≤ k * (x + s) ∧ k * (x + s) ≤ w) → x ≤ B) ↔ u < v := by
  constructor
  · rintro ⟨B, hB⟩
    apply lt_of_not_ge
    intro h
    let x := max (B + s) (l * s / (w - l))
    have hx : 0 < x := (div_pos (mul_pos hl hs) (sub_pos.mpr hgap)).trans_le
      (le_max_right _ _)
    have ha : l * s ≤ (w - l) * x := by
      rw [mul_comm (w - l)]
      exact (div_le_iff₀ (sub_pos.mpr hgap)).mp (le_max_right _ _)
    have hb : (v - u) * x ≤ u * s :=
      (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hx.le).trans
        (mul_pos (hl.trans_le hu) hs).le
    exact (lt_of_lt_of_le (lt_add_of_pos_right B hs) (le_max_left _ _)).not_ge
      (hB x hx ((compatible_iff hl hu hw hs hx).mpr ⟨ha, hb⟩))
  · intro h
    refine ⟨u * s / (v - u), fun x hx hk => (le_div_iff₀ (sub_pos.mpr h)).mpr ?_⟩
    rw [mul_comm]
    exact ((compatible_iff hl hu hw hs hx).mp hk).2

end StandardAddition

end FormalChem.AnalyticalChemistry.BeerLambert
