/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
import ChemPaperLib.Dynamics.DetailedBalance
import ChemPaperLib.Dynamics.LinearSystems
import Mathlib.LinearAlgebra.Eigenspace.Matrix
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import ChemPaperLib.Kinetics.ReversibleFirstOrder

/-!
# Linear relaxation about a kinetic steady state

The derivative of the production field acts on concentration perturbations. Spectra are
taken after complexification. On a generalized eigenspace the propagator is an exponential
times a finite polynomial, so the decay criterion includes defective Jacobians.

Scope note: The trace of a stable two-variable Jacobian
is strictly negative. Its determinant is strictly positive. Conservation laws require
restricting the perturbation to its stoichiometric compatibility class.
-/

noncomputable section

namespace ChemPaperLib.Kinetics.RelaxationStability

open Filter Topology Matrix
open scoped Asymptotics

/-- The nonlinear production field at a displaced steady state has a first-order
Jacobian term with a remainder small relative to the displacement. -/
theorem steadyState_linearization {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → E} {x : E} {J : E →L[ℝ] E} (hx : F x = 0) (hd : HasFDerivAt F J x) :
    (fun h => F (x + h) - J h) =o[𝓝 0] fun h => h := by
  simpa [hx] using hasFDerivAt_iff_isLittleO_nhds_zero.mp hd

section Propagator

open ChemPaperLib.Dynamics LinearSystems NormedSpace
open scoped Matrix.Norms.Operator

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The local criterion is applied to perturbations after translating the steady state
to zero. The generalized-eigenspace theorem covers defective real Jacobians. -/
theorem linearized_stability_iff (J : Matrix n n ℝ) :
    LocallyAsymptoticallyStableWithin Set.univ J.mulVec 0 ↔
      ∀ z ∈ spectrum ℂ (complexify J), z.re < 0 := by
  simp only [asymptoticallyStable_iff_spectrum, Module.End.hasEigenvalue_iff_mem_spectrum,
    Matrix.spectrum_toLin']

private theorem hurwitz_attraction (J : Matrix n n ℝ)
    (hs : ∀ z ∈ spectrum ℂ (complexify J), z.re < 0) (v : n → ℝ) :
    Tendsto (fun t : ℝ => exp (t • J) *ᵥ v) atTop (𝓝 0) := by
  obtain ⟨δ, hδ, h⟩ := ((linearized_stability_iff J).mpr hs).2.2.2
  let r := δ / (‖v‖ + 1)
  have hr : 0 < r := div_pos hδ (by positivity)
  have small : ‖r • v‖ < δ := by
    rw [norm_smul, Real.norm_of_nonneg hr.le]
    change δ / (‖v‖ + 1) * ‖v‖ < δ
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    linarith
  have lim := (h (r • v) trivial (by simpa using small)).2 _ (trajectory_globalForward J _)
  simpa only [Matrix.mulVec_smul, smul_smul, inv_mul_cancel₀ hr.ne', one_smul, smul_zero]
    using lim.const_smul r⁻¹

/-- A single positive rate works for every real perturbation: even after removing the
decaying exponential factor, its norm tends to zero. -/
theorem hurwitz_exponential_decay (J : Matrix n n ℝ)
    (hs : ∀ z ∈ spectrum ℂ (complexify J), z.re < 0) :
    ∃ r : ℝ, 0 < r ∧ ∀ v : n → ℝ,
      Tendsto (fun t : ℝ => Real.exp (r * t) * ‖exp (t • J) *ᵥ v‖) atTop (𝓝 0) := by
  have gap : ∃ r : ℝ, 0 < r ∧ ∀ z ∈ spectrum ℂ (complexify J), z.re < -r := by
    by_cases hn : (spectrum ℂ (complexify J)).Nonempty
    · obtain ⟨z, hz, hmax⟩ := Set.exists_max_image _ Complex.re (Matrix.finite_spectrum _) hn
      exact ⟨-z.re / 2, by linarith [hs z hz], fun y hy => by linarith [hs z hz, hmax y hy]⟩
    · exact ⟨1, zero_lt_one, fun z hz => (hn ⟨z, hz⟩).elim⟩
  obtain ⟨r, hr, hgap⟩ := gap
  let B := J + r • (1 : Matrix n n ℝ)
  have hb : ∀ z ∈ spectrum ℂ (complexify B), z.re < 0 := by
    intro z hz
    have he : Module.End.HasEigenvalue (complexify B).toLin' z :=
      Module.End.HasEigenvalue.of_mem_spectrum (by simpa using hz)
    have eq : complexify B = complexify J + (r : ℂ) • 1 := by
      ext i j
      by_cases h : i = j <;> simp [B, complexify, h]
    rw [eq, map_add, map_smul, Matrix.toLin'_one] at he
    have h := (Module.End.hasEigenvalue_add_iff.mp he).mem_spectrum
    rw [Matrix.spectrum_toLin'] at h
    have h' := hgap _ h
    simp only [Complex.sub_re, Complex.ofReal_re] at h'
    linarith
  refine ⟨r, hr, fun v => (tendsto_zero_iff_norm_tendsto_zero.mp
    (hurwitz_attraction B hb v)).congr fun t => ?_⟩
  have hsplit : t • B = (r * t) • 1 + t • J := by simp [B, smul_add, smul_smul, mul_comm, add_comm]
  erw [hsplit, Matrix.exp_add_of_commute _ _ ((Commute.one_left _).smul_left _),
    ← Algebra.algebraMap_eq_smul_one,
      ← algebraMap_exp_comm (𝔸 := Matrix n n ℝ) (r * t), ← Real.exp_eq_exp_ℝ,
    Algebra.algebraMap_eq_smul_one, ← Matrix.mulVec_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]

/-- A left eigenvector detects a growing *real* initial perturbation even when the
unstable eigenvalue belongs to a nonreal conjugate pair. -/
theorem positiveEigenvalue_growth (J : Matrix n n ℝ) {z : ℂ}
    (hz : z ∈ spectrum ℂ (complexify J)) (hr : 0 < z.re) :
    ∃ (v : n → ℝ) (c : ℝ), 0 < c ∧
      (∀ t : ℝ, c * Real.exp (t * z.re) ≤ ‖exp (t • J) *ᵥ v‖) ∧
      Tendsto (fun t : ℝ => ‖exp (t • J) *ᵥ v‖) atTop atTop := by
  have he : Module.End.HasEigenvalue (complexify J)ᵀ.toLin' z :=
    Module.End.HasEigenvalue.of_mem_spectrum (by simpa using hz)
  obtain ⟨w, hw⟩ := he.exists_hasEigenvector
  obtain ⟨i, hi⟩ : ∃ i, w i ≠ 0 := by
    by_contra! h
    exact hw.2 (funext h)
  let L := (dotProductBilin ℂ ℂ w).toContinuousLinearMap
  let c := ‖w i‖ / (‖L‖ + 1)
  have hc : 0 < c := div_pos (norm_pos_iff.mpr hi) (by positivity)
  let v : n → ℝ := Pi.single i 1
  have lower (t : ℝ) : c * Real.exp (t * z.re) ≤ ‖exp (t • J) *ᵥ v‖ := by
    let F := exp (t • J)
    have hmode := eigenvector_trajectory (complexify J)ᵀ z w
      (Module.End.mem_eigenspace_iff.mp hw.1) t
    rw [← Matrix.transpose_smul, Matrix.exp_transpose, Matrix.mulVec_transpose,
      ← complexify_exponential] at hmode
    let x : n → ℂ := fun j => F j i
    have measured : L x = Complex.exp (t * z) * w i := congrFun hmode i
    have hn : ‖x‖ = ‖F *ᵥ v‖ := by simp [v, x, Pi.norm_def, Matrix.col_apply]
    have hbound := L.le_opNorm x
    rw [measured, norm_mul, Complex.norm_exp, Complex.re_ofReal_mul, hn] at hbound
    change ‖w i‖ / (‖L‖ + 1) * Real.exp (t * z.re) ≤ ‖F *ᵥ v‖
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith only [hbound, norm_nonneg (F *ᵥ v)]
  refine ⟨v, c, hc, lower, tendsto_atTop_mono lower ?_⟩
  exact (Real.tendsto_exp_atTop.comp (tendsto_id.atTop_mul_const hr)).const_mul_atTop hc

end Propagator

/-- Real two-by-two matrix. -/
abbrev PlaneMatrix := Matrix (Fin 2) (Fin 2) ℝ
/-- Real state vector with two components. -/
abbrev Plane := Fin 2 → ℝ

/-- The complex spectrum tests both roots, including the conjugate pair. -/
theorem spectrum_iff_quadratic (J : PlaneMatrix) (z : ℂ) :
    z ∈ spectrum ℂ (J.map Complex.ofReal) ↔
      z ^ 2 - (J.trace : ℂ) * z + J.det = 0 := by
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot, Matrix.charpoly_fin_two]
  simp [Matrix.trace_fin_two, Matrix.det_fin_two]

private theorem root_parts {s d : ℝ} {z : ℂ} (h : z ^ 2 - (s : ℂ) * z + d = 0) :
    z.re * (s - z.re) + z.im ^ 2 = d ∧ z.im * (2 * z.re - s) = 0 := by
  have hr := congrArg Complex.re h
  have hi := congrArg Complex.im h
  simp [pow_two, Complex.mul_re, Complex.mul_im] at hr hi
  constructor <;> linarith

/-- Two-dimensional Routh–Hurwitz criterion for the actual matrix spectrum. -/
theorem routhHurwitz_iff (J : PlaneMatrix) :
    J.trace < 0 ∧ 0 < J.det ↔ ∀ z ∈ spectrum ℂ (J.map Complex.ofReal), z.re < 0 := by
  simp_rw [spectrum_iff_quadratic]
  constructor
  · rintro ⟨hs, hd⟩ z hz
    obtain ⟨hr, hi⟩ := root_parts hz
    rcases mul_eq_zero.mp hi with h | h
    · rw [h] at hr
      by_contra! hn
      nlinarith [mul_nonpos_of_nonneg_of_nonpos hn (by linarith : J.trace - z.re ≤ 0)]
    · linarith
  · intro h
    obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq
      ((J.trace : ℂ) ^ 2 - 4 * J.det) (by decide : 0 < 2)
    let z := ((J.trace : ℂ) + w) / 2
    have hz : z ^ 2 - (J.trace : ℂ) * z + J.det = 0 := by
      dsimp [z]; linear_combination hw / 4
    have hz' : ((J.trace : ℂ) - z) ^ 2 - J.trace * ((J.trace : ℂ) - z) + J.det = 0 := by
      linear_combination hz
    have ha := h z hz
    have hb := h _ hz'
    simp only [Complex.sub_re, Complex.ofReal_re] at hb
    exact ⟨by linarith, by nlinarith [(root_parts hz).1,
        mul_pos_of_neg_of_neg ha hb, sq_nonneg z.im]⟩

/-- Trace and determinant decide attraction of the real concentration perturbations. -/
theorem planar_attraction_iff (J : PlaneMatrix) :
    ChemPaperLib.Dynamics.LocallyAsymptoticallyStableWithin Set.univ J.mulVec 0 ↔
      J.trace < 0 ∧ 0 < J.det := (linearized_stability_iff J).trans (routhHurwitz_iff J).symm

/-- Imaginary part of the upper-half-plane eigenvalue in the oscillatory regime. -/
def frequency (J : PlaneMatrix) : ℝ := Real.sqrt (4 * J.det - J.trace ^ 2) / 2

theorem frequency_pos {J : PlaneMatrix} (hd : J.trace ^ 2 - 4 * J.det < 0) :
    0 < frequency J := by
  exact div_pos (Real.sqrt_pos.mpr (by linarith)) (by norm_num)

private theorem frequency_sq {J : PlaneMatrix} (hd : J.trace ^ 2 - 4 * J.det < 0) :
    frequency J ^ 2 = J.det - (J.trace / 2) ^ 2 := by
  unfold frequency
  nlinarith [Real.sq_sqrt (by linarith : 0 ≤ 4 * J.det - J.trace ^ 2)]

theorem oscillatory_eigenvalues {J : PlaneMatrix} (hd : J.trace ^ 2 - 4 * J.det < 0) (z : ℂ) :
    z ∈ spectrum ℂ (J.map Complex.ofReal) ↔
      z = (J.trace / 2 : ℝ) + (frequency J : ℂ) * Complex.I ∨
      z = (J.trace / 2 : ℝ) - (frequency J : ℂ) * Complex.I := by
  rw [spectrum_iff_quadratic, ← sub_eq_zero (a := z), ← sub_eq_zero (a := z), ← mul_eq_zero]
  apply iff_of_eq
  congr 1
  have h : (frequency J : ℂ) ^ 2 = J.det - ((J.trace : ℂ) / 2) ^ 2 := by
    exact_mod_cast frequency_sq hd
  push_cast
  linear_combination -h + (frequency J : ℂ) ^ 2 * Complex.I_sq

/-- The sine coefficient is fixed by the initial velocity Jv. -/
def quadrature (J : PlaneMatrix) (v : Plane) : Plane :=
  fun i => ((J *ᵥ v) i - J.trace / 2 * v i) / frequency J

/-- Oscillatory part after extracting the exponential envelope. -/
def oscillation (J : PlaneMatrix) (v : Plane) (t : ℝ) : Plane :=
  Real.cos (frequency J * t) • v + Real.sin (frequency J * t) • quadrature J v

/-- Oscillatory solution scaled by the exponential of half the trace times time. -/
def dampedSolution (J : PlaneMatrix) (v : Plane) (t : ℝ) : Plane :=
  Real.exp (J.trace / 2 * t) • oscillation J v t

private theorem jacobian_quadrature {J : PlaneMatrix} (hd : J.trace ^ 2 - 4 * J.det < 0)
    (v : Plane) (i : Fin 2) :
    (J *ᵥ quadrature J v) i = J.trace / 2 * quadrature J v i - frequency J * v i := by
  have hω := (frequency_pos hd).ne'
  have hs := frequency_sq hd
  simp only [Matrix.trace_fin_two, Matrix.det_fin_two] at hs
  fin_cases i <;> simp [quadrature, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    Matrix.trace_fin_two] <;> field_simp [hω] <;> rw [hs] <;> ring

theorem dampedSolution_initial (J : PlaneMatrix) (v : Plane) : dampedSolution J v 0 = v := by
  simp [dampedSolution, oscillation]

/-- The closed form solves the original two-component linear system for arbitrary data. -/
theorem dampedSolution_hasDerivAt {J : PlaneMatrix} (hd : J.trace ^ 2 - 4 * J.det < 0)
    (v : Plane) (t : ℝ) :
    HasDerivAt (dampedSolution J v) (J *ᵥ dampedSolution J v t) t := by
  let a := J.trace / 2
  let w := frequency J
  let q := quadrature J v
  have hw := (frequency_pos hd).ne'
  have hc := ((hasDerivAt_id t).const_mul w).cos
  have hs := ((hasDerivAt_id t).const_mul w).sin
  have he := ((hasDerivAt_id t).const_mul a).exp
  apply hasDerivAt_pi.mpr
  intro i
  have hv : (J *ᵥ v) i = a * v i + w * q i := by
    dsimp [a, w, q, quadrature]; field_simp [hw]; ring
  apply (he.fun_mul ((hc.mul_const (v i)).add (hs.mul_const (q i)))).congr_deriv
  simp only [dampedSolution, oscillation, Matrix.mulVec_smul, Matrix.mulVec_add,
    Pi.smul_apply, Pi.add_apply, smul_eq_mul, hv, jacobian_quadrature hd, id_eq, mul_one]
  change _ = Real.exp (a * t) * (Real.cos (w * t) * (a * v i + w * q i) +
    Real.sin (w * t) * (a * q i - w * v i))
  ring

/-- The oscillatory solution is the action of the real matrix exponential for every
initial vector. This also gives uniqueness for the stated initial-value problem. -/
theorem dampedSolution_eq_exponential {J : PlaneMatrix} (hd : J.trace ^ 2 - 4 * J.det < 0)
    (v : Plane) (t : ℝ) : dampedSolution J v t = NormedSpace.exp (t • J) *ᵥ v := by
  simpa only [dampedSolution_initial] using congrFun
    (ChemPaperLib.Dynamics.LinearSystems.solution_eq_exponential J _
      (dampedSolution_hasDerivAt hd v)) t

theorem dampedSolution_envelope {J : PlaneMatrix} (ht : J.trace < 0) (v : Plane) :
    0 < -(J.trace / 2) ∧
    (∀ t, ‖dampedSolution J v t‖ ≤ Real.exp (J.trace / 2 * t) * (‖v‖ + ‖quadrature J v‖)) ∧
    Tendsto (fun t => Real.exp (J.trace / 2 * t)) atTop (𝓝 0) := by
  refine ⟨by linarith, ?_, Real.tendsto_exp_atBot.comp
    (tendsto_id.const_mul_atTop_of_neg (by linarith : J.trace / 2 < 0))⟩
  intro t
  rw [dampedSolution, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [norm_smul, Real.norm_eq_abs]
  · exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one _)
  · exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_sin_le_one _)

/-- The envelope-free motion repeats after one full rotation. -/
theorem oscillation_period {J : PlaneMatrix} (hd : J.trace ^ 2 - 4 * J.det < 0) (v : Plane) :
    Function.Periodic (oscillation J v) (2 * Real.pi / frequency J) := by
  intro t
  simp [oscillation, mul_add, mul_div_cancel₀ _ (frequency_pos hd).ne',
    Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- At each successive half-period every initially nonzero component reverses sign;
the sampling times nπ/ω are unbounded. -/
theorem dampedSolution_halfPeriods {J : PlaneMatrix} (hd : J.trace ^ 2 - 4 * J.det < 0)
    (v : Plane) :
    Tendsto (fun n : ℕ => n * Real.pi / frequency J) atTop atTop ∧
    ∀ n : ℕ, dampedSolution J v (n * Real.pi / frequency J) =
      (Real.exp (J.trace / 2 * (n * Real.pi / frequency J)) * (-1) ^ n) • v := by
  refine ⟨(tendsto_natCast_atTop_atTop.atTop_mul_const Real.pi_pos).atTop_div_const
    (frequency_pos hd), ?_⟩
  intro n
  have h : frequency J * (n * Real.pi / frequency J) = n * Real.pi := by
    field_simp [(frequency_pos hd).ne']
  simp [dampedSolution, oscillation, h, Real.cos_nat_mul_pi, Real.sin_nat_mul_pi, smul_smul]

/-- Every measured concentration component crosses or reaches its equilibrium value
at arbitrarily late times. This includes components that vanish identically. -/
theorem dampedSolution_lateZeros {J : PlaneMatrix} (hd : J.trace ^ 2 - 4 * J.det < 0)
    (v : Plane) (i : Fin 2) (T : ℝ) : ∃ t > T, dampedSolution J v t i = 0 := by
  let a := T + 1
  let b := a + Real.pi / frequency J
  let f := fun t => oscillation J v t i
  have hf : Continuous f := by
    dsimp [f, oscillation]
    fun_prop
  have hab : a ≤ b := le_add_of_nonneg_right (div_pos Real.pi_pos (frequency_pos hd)).le
  have hθ : frequency J * b = frequency J * a + Real.pi := by
    dsimp [b]; field_simp [(frequency_pos hd).ne']
  have hflip : f b = -f a := by
    simp [f, oscillation, hθ, Real.cos_add_pi, Real.sin_add_pi]
    ring
  have hz : (0 : ℝ) ∈ f '' Set.Icc a b := by
    rcases le_total (f a) 0 with h | h
    · exact intermediate_value_Icc hab hf.continuousOn ⟨h, by linarith⟩
    · exact intermediate_value_Icc' hab hf.continuousOn ⟨by linarith, h⟩
  obtain ⟨t, ht, hzero⟩ := hz
  exact ⟨t, lt_of_lt_of_le (by dsimp [a]; linarith) ht.1, by
    change Real.exp _ * f t = 0; rw [hzero, mul_zero]⟩

section ReversiblePair

open ReversibleFirstOrder (ModelAssumptions)

/-- Complexes A and B, with one unimolecular mass-action channel in each direction. -/
def reversiblePair : ReactionNetwork (Fin 2) (Fin 2) (Fin 2) where
  complexVec := !![1, 0; 0, 1]
  source := id
  target := ![1, 0]

/-- Forward and reverse rates for the two-species pair. -/
def pairRates (M : ModelAssumptions) : Rates (Fin 2) := ![M.kf, M.kr]

/-- Jacobian of the reversible first-order pair. -/
def pairJacobian (M : ModelAssumptions) : PlaneMatrix := !![-M.kf, M.kr; M.kf, -M.kr]

/-- For unimolecular interconversion the production field is exactly its linear part. -/
theorem pair_production (M : ModelAssumptions) (x : Plane) :
    reversiblePair.massActionVF (pairRates M) x = pairJacobian M *ᵥ x := by
  funext i
  fin_cases i <;> simp [ReactionNetwork.massActionVF_apply, reversiblePair, pairRates,
    ReactionNetwork.rxnVec, monomial, Fin.prod_univ_two, Fin.sum_univ_two,
    pairJacobian, Matrix.mulVec, dotProduct]

theorem pair_production_hasFDerivAt (M : ModelAssumptions) (x : Plane) :
    HasFDerivAt (reversiblePair.massActionVF (pairRates M))
      (pairJacobian M).toLin'.toContinuousLinearMap x := by
  rw [funext (pair_production M)]
  exact (pairJacobian M).toLin'.toContinuousLinearMap.hasFDerivAt

/-- On a positive compatibility class the equilibrium balances the two one-way fluxes. -/
theorem pair_detailedBalance (M : ModelAssumptions) {C : ℝ} (hC : 0 < C) :
    let e := ReversibleFirstOrder.equilibrium M C
    reversiblePair.IsDetailedBalanced (pairRates M) ![e.1, e.2] := by
  let e := ReversibleFirstOrder.equilibrium M C
  have he : ReversibleFirstOrder.IsEquilibrium M e.1 e.2 ∧ e.1 + e.2 = C :=
    ReversibleFirstOrder.equilibrium_iff.mpr rfl
  have balance : M.kf * e.1 = M.kr * e.2 := sub_eq_zero.mp he.1.2
  change reversiblePair.IsDetailedBalanced (pairRates M) ![e.1, e.2]
  constructor
  · intro i
    have hsum := add_pos M.forward_pos M.reverse_pos
    fin_cases i
    · exact div_pos (mul_pos M.reverse_pos hC) hsum
    · exact div_pos (mul_pos M.forward_pos hC) hsum
  · intro i j
    fin_cases i <;> fin_cases j <;>
      simp [ReactionNetwork.pairFlux, reversiblePair, monomial, pairRates, Fin.prod_univ_two,
        Fin.sum_univ_two, balance]

/-- The conserved total gives a zero eigenvalue. On the tangent line δA + δB = 0
the Jacobian acts by the single strictly negative real rate. -/
theorem pair_stoichiometric_relaxation (M : ModelAssumptions) :
    (pairJacobian M).trace = -(M.kf + M.kr) ∧ (pairJacobian M).det = 0 ∧
    0 < M.kf + M.kr ∧ ∀ v : Plane, v 0 + v 1 = 0 →
      pairJacobian M *ᵥ v = (-(M.kf + M.kr)) • v := by
  refine ⟨?_, ?_, add_pos M.forward_pos M.reverse_pos, ?_⟩
  · simp [pairJacobian, Matrix.trace_fin_two]; ring
  · simp [pairJacobian, Matrix.det_fin_two]; ring
  · intro v hv
    funext i
    have hv' : v 1 = -v 0 := by linarith
    fin_cases i <;> simp [pairJacobian, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hv'] <;> ring

/-- A displacement at fixed total concentration relaxes as a single real exponential,
with time constant 1/(kf + kr). -/
theorem pair_fixedTotal_trajectory (M : ModelAssumptions) {v : Plane}
    (hv : v 0 + v 1 = 0) (t : ℝ) :
    NormedSpace.exp (t • pairJacobian M) *ᵥ v = Real.exp (-(M.kf + M.kr) * t) • v := by
  let a := -(M.kf + M.kr)
  have heig := (pair_stoichiometric_relaxation M).2.2.2 v hv
  let u := fun s : ℝ => Real.exp (a * s) • v
  have ode (s : ℝ) : HasDerivAt u (pairJacobian M *ᵥ u s) s := by
    apply hasDerivAt_pi.mpr
    intro i
    apply ((((hasDerivAt_id s).const_mul a).exp).mul_const (v i)).congr_deriv
    simp [u, Matrix.mulVec_smul, heig, a, mul_assoc]
  simpa [u, a] using (congrFun
    (ChemPaperLib.Dynamics.LinearSystems.solution_eq_exponential _ u ode) t).symm

private theorem pair_flux_equality (M : ModelAssumptions) {x : Plane}
    (hb : reversiblePair.IsDetailedBalanced (pairRates M) x) : M.kf * x 0 = M.kr * x 1 := by
  simpa [ReactionNetwork.pairFlux, reversiblePair, monomial, pairRates, Fin.prod_univ_two,
    Fin.sum_univ_two] using hb.2 0 1

/-- The positive equilibrium weights symmetrize the linearization. Its weighted
quadratic form is minus the equilibrium flux times a squared concentration difference. -/
theorem detailedBalance_dissipation (M : ModelAssumptions) {x : Plane}
    (hb : reversiblePair.IsDetailedBalanced (pairRates M) x) (v : Plane) :
    v 0 / x 0 * (pairJacobian M *ᵥ v) 0 + v 1 / x 1 * (pairJacobian M *ᵥ v) 1 =
      -(M.kf * x 0) * (v 0 / x 0 - v 1 / x 1) ^ 2 ∧
    -(M.kf * x 0) * (v 0 / x 0 - v 1 / x 1) ^ 2 ≤ 0 := by
  have h := pair_flux_equality M hb
  refine ⟨?_, mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (mul_pos M.forward_pos (hb.1 0)).le)
    (sq_nonneg _)⟩
  simp [pairJacobian, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  field_simp [(hb.1 0).ne', (hb.1 1).ne']
  linear_combination (v 1 ^ 2 * x 0 - v 0 * v 1 * x 1) * h

/-- Pairwise chemical flux balance induces reversibility of the row generator Jᵀ.
Its weighted self-adjoint spectral theorem excludes complex oscillatory modes. -/
theorem pair_spectrum_real_nonpositive (M : ModelAssumptions) {x : Plane}
    (hb : reversiblePair.IsDetailedBalanced (pairRates M) x) {z : ℂ}
    (hz : z ∈ spectrum ℂ ((pairJacobian M).map Complex.ofReal)) : z.im = 0 ∧ z.re ≤ 0 := by
  let Q := (pairJacobian M)ᵀ
  have gen : ChemPaperLib.Dynamics.DetailedBalance.IsGenerator Q := by
    constructor
    · intro i
      fin_cases i <;> simp [Q, pairJacobian, Fin.sum_univ_two]
    · intro i j h
      fin_cases i <;> fin_cases j <;> simp_all [Q, pairJacobian, M.forward_pos.le, M.reverse_pos.le]
  have fl := pair_flux_equality M hb
  have bal : ChemPaperLib.Dynamics.DetailedBalance.IsDetailedBalanced Q x := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [Q, pairJacobian, mul_comm, fl]
  apply ChemPaperLib.Dynamics.DetailedBalance.spectrum_real_nonpositive gen hb.1 bal
  change z ∈ spectrum ℂ ((pairJacobian M).map Complex.ofReal)ᵀ
  simpa using hz

end ReversiblePair

end ChemPaperLib.Kinetics.RelaxationStability
