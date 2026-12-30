module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.InnerProductSpace.Rayleigh
public import Mathlib.Analysis.Matrix.Hermitian
public import Mathlib.Analysis.ODE.Gronwall
public import FormalChem.Foundations.Gershgorin

/-!
# Logarithmic norms and linear evolution

The right derivative of the norm at the identity gives the matrix measure. Convexity
gives its existence even at operators where the norm has no two-sided derivative.

Reference: G. Söderlind, *The logarithmic norm. History and modern theory*,
BIT Numerical Mathematics 46 (2006), 631–652.

## Physical Scope
- Quantities use the units and types declared by this module.
- Positivity and regularity hypotheses mark its admissible regime.
- Equations follow the stated coordinates and constitutive conventions.
- Results cover the finite or asymptotic regime in their hypotheses.
- Behavior outside those hypotheses is not inferred by these results.
-/

@[expose] public section

namespace FormalChem.Foundations.LogarithmicNorm

noncomputable section

open Filter Set
open scoped Topology

section Basic

variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [NormOneClass R]

/-- The right derivative at zero of the norm of the forward Euler step. -/
def measure (A : R) : ℝ := derivWithin (fun h : ℝ => ‖1 + h • A‖) (Ioi 0) 0

omit [NormOneClass R] in
private theorem convex_stepNorm (A : R) :
    ConvexOn ℝ univ (fun h : ℝ => ‖1 + h • A‖) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  have h : (1 : R) + (a * x + b * y) • A =
      a • (1 + x • A) + b • (1 + y • A) := by
    rw [smul_add, smul_add, smul_smul, smul_smul, add_smul,
      add_add_add_comm, ← add_smul a b, hab, one_smul]
  change ‖1 + (a*x+b*y) • A‖ ≤ a * _ + b * _
  rw [h]
  simpa only [norm_smul, Real.norm_eq_abs, abs_of_nonneg ha,
    abs_of_nonneg hb] using (norm_add_le (a • (1 + x • A)) (b • (1 + y • A)))

/-- Existence and value of the Dahlquist–Lozinskii right-hand limit. -/
theorem tendsto_measure (A : R) :
    Tendsto (fun h : ℝ => (‖1 + h • A‖ - 1) / h) (𝓝[>] 0) (𝓝 (measure A)) := by
  have hd := (convex_stepNorm A).hasDerivWithinAt_rightDeriv_of_mem_interior
    (x := 0) (by simp)
  simpa [funext (slope_def_field (fun h : ℝ => ‖1 + h • A‖) 0), measure] using
    (hasDerivWithinAt_iff_tendsto_slope' (by simp)).mp hd

/-- The absolute logarithmic norm is bounded by the norm. -/
theorem abs_measure_le (A : R) : |measure A| ≤ ‖A‖ := by
  apply le_of_tendsto (tendsto_measure A).abs
  filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
  rw [abs_div, abs_of_pos hh, div_le_iff₀ hh]
  have hb := abs_norm_sub_norm_le (1 + h • A) (1 : R)
  simpa [norm_smul, abs_of_pos hh, mul_comm] using hb

/-- The logarithmic norm is positively homogeneous. -/
theorem measure_smul (A : R) {a : ℝ} (ha : 0 ≤ a) : measure (a • A) = a * measure A := by
  rcases ha.eq_or_lt with rfl | ha
  · simp [measure]
  have ht : Tendsto (fun h : ℝ => h * a) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨by
        simpa using ((tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0)).mono_left
          (nhdsWithin_le_nhds (s := Ioi 0))).mul_const a, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    exact mul_pos hh ha
  apply tendsto_nhds_unique (tendsto_measure _)
  apply (((tendsto_measure A).comp ht).const_mul a).congr'
  filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
  simp only [Function.comp_apply, smul_smul]
  field_simp

/-- The logarithmic norm is subadditive. -/
theorem measure_add_le (A B : R) : measure (A + B) ≤ measure A + measure B := by
  have hhalf : measure ((1/2 : ℝ) • (A+B)) ≤ (measure A + measure B) / 2 := by
    apply le_of_tendsto_of_tendsto (tendsto_measure _) (((tendsto_measure A).add
      (tendsto_measure B)).div_const 2)
    filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    have he : (1 : R) + h • ((1/2 : ℝ) • (A+B)) =
          (1/2 : ℝ) • ((1 + h • A) + (1 + h • B)) := by module
    rw [he, norm_smul]
    norm_num only [Real.norm_eq_abs, abs_of_pos (by norm_num : 0 < (1/2 : ℝ))]
    have hb := norm_add_le (1 + h • A) (1 + h • B)
    field_simp
    linarith
  rw [measure_smul _ (by norm_num)] at hhalf
  linarith

/-- The logarithmic norm of a scalar identity equals that scalar. -/
theorem measure_scalar_one (c : ℝ) : measure (c • (1 : R)) = c := by
  apply tendsto_nhds_unique (tendsto_measure _)
  apply tendsto_const_nhds.congr'
  have ht : Tendsto (fun h : ℝ => 1 + h * c) (𝓝[>] 0) (𝓝 (1 : ℝ)) := by
    simpa using (((tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0)).mono_left (nhdsWithin_le_nhds
        (s := Ioi 0))).mul_const c).const_add 1
  filter_upwards [self_mem_nhdsWithin, ht.eventually (lt_mem_nhds zero_lt_one)]
    with h (hh : 0 < h) (hc : 0 < 1 + h*c)
  rw [smul_smul]
  rw [show (1 : R) + (h*c) • 1 = (1+h*c) • 1 by rw [add_smul, one_smul],
    norm_smul, Real.norm_eq_abs, abs_of_pos hc, norm_one, mul_one]
  field_simp
  ring

/-- A scalar identity shifts the logarithmic norm by the scalar. -/
theorem measure_add_scalar_one (A : R) (c : ℝ) :
    measure (A + c • 1) = measure A + c := by
  have hu := measure_add_le A (c • 1)
  have hl := measure_add_le (A + c • 1) ((-c) • 1)
  rw [measure_scalar_one] at hu hl
  simp only [neg_smul, add_neg_cancel_right] at hl
  linarith

end Basic

section Evolution

variable {R E : Type*} [NormedRing R] [NormedAlgebra ℝ R] [NormOneClass R]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The Euler step controls the right slope of the norm. The derivative remainder,
divided by the time increment, tends to zero. -/
private theorem growth (A : R) {x v : ℝ → E} {t : ℝ} (ht : 0 ≤ t)
    (hd : ∀ s ∈ Icc 0 t, HasDerivWithinAt x (v s) (Icc 0 t) s)
    (step : ∀ s ∈ Ico 0 t, ∀ h : ℝ, ‖x s + h • v s‖ ≤ ‖1 + h • A‖ * ‖x s‖) :
    ‖x t‖ ≤ Real.exp (t * measure A) * ‖x 0‖ := by
  have h := le_gronwallBound_of_liminf_deriv_right_le
    (f := fun s => ‖x s‖) (f' := fun s => measure A * ‖x s‖)
    (δ := ‖x 0‖) (K := measure A) (ε := 0)
    ((show ContinuousOn x (Icc 0 t) from fun s hs => (hd s hs).continuousWithinAt).norm)
  have hlim (s : ℝ) (hs : s ∈ Ico 0 t) (r : ℝ) (hr : measure A * ‖x s‖ < r) :
      ∃ᶠ z in 𝓝[>] s, (z-s)⁻¹ * (‖x z‖ - ‖x s‖) < r := by
    have hs' : Icc 0 t ∈ 𝓝[>] s := by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
          (gt_mem_nhds hs.2)] with z (hz : s < z) hz'
      exact ⟨hs.1.trans hz.le, hz'.le⟩
    have he := hasDerivWithinAt_iff_tendsto.mp ((hd s ⟨hs.1,hs.2.le⟩).mono_of_mem_nhdsWithin hs')
    have hu : Tendsto (fun z => z - s) (𝓝[>] s) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · simpa using ((tendsto_id : Tendsto id (𝓝 s) (𝓝 s)).sub_const s).mono_left
          (nhdsWithin_le_nhds (s := Ioi s))
      · filter_upwards [self_mem_nhdsWithin] with z (hz : s < z)
        exact sub_pos.mpr hz
    have hb := (((tendsto_measure A).comp hu).mul_const ‖x s‖).add he
    rw [add_zero] at hb
    apply Filter.Eventually.frequently
    filter_upwards [hb.eventually (gt_mem_nhds hr), self_mem_nhdsWithin] with z hz (hzs : s < z)
    have hp := sub_pos.mpr hzs
    have herr := norm_sub_norm_le (x z) (x s + (z-s) • v s)
    rw [← sub_sub] at herr
    have hstep := step s hs (z-s)
    change (‖1 + (z-s) • A‖ - 1) / (z-s) * ‖x s‖ +
      ‖z-s‖⁻¹ * ‖x z - x s - (z-s) • v s‖ < r at hz
    rw [Real.norm_eq_abs, abs_of_pos hp] at hz
    apply lt_of_le_of_lt _ hz
    rw [div_eq_inv_mul]
    calc _ ≤ (z-s)⁻¹ * ((‖1 + (z-s) • A‖ - 1) * ‖x s‖ +
        ‖x z - x s - (z-s) • v s‖) := by gcongr; linarith
      _ = _ := by ring
  simpa [gronwallBound_ε0, mul_comm] using
    h hlim le_rfl (fun _ _ => le_of_eq (add_zero _).symm) t (right_mem_Icc.mpr ht)

/-- Dahlquist's estimate in any nontrivial real normed space, with one-sided derivatives
at the endpoints of the solution interval. -/
theorem solution_upper [Nontrivial E] (A : E →L[ℝ] E) {x : ℝ → E} {t : ℝ} (ht : 0 ≤ t)
    (hd : ∀ s ∈ Icc 0 t, HasDerivWithinAt x (A (x s)) (Icc 0 t) s) :
    ‖x t‖ ≤ Real.exp (t * measure A) * ‖x 0‖ :=
  growth A ht hd fun s _ h => (1 + h • A : E →L[ℝ] E).le_opNorm (x s)

/-- Time reversal gives the matching lower estimate in the same norm. -/
theorem solution_lower [Nontrivial E] (A : E →L[ℝ] E) {x : ℝ → E} {t : ℝ} (ht : 0 ≤ t)
    (hd : ∀ s ∈ Icc 0 t, HasDerivWithinAt x (A (x s)) (Icc 0 t) s) :
    Real.exp (-t * measure (-A)) * ‖x 0‖ ≤ ‖x t‖ := by
  have hm : MapsTo (fun s => t-s) (Icc 0 t) (Icc 0 t) := fun s hs =>
    ⟨sub_nonneg.mpr hs.2, sub_le_self _ hs.1⟩
  have hb := solution_upper (-A) (x := fun s => x (t-s)) ht (fun s hs => by
    simpa [Function.comp_def] using (hd (t-s) (hm hs)).scomp s
      (((hasDerivAt_id s).const_sub t).hasDerivWithinAt) hm)
  simp only [sub_self, sub_zero] at hb
  rw [neg_mul, Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]
  exact hb

/-- The exponential estimate also holds in any complete normed real algebra
with unit of norm one and a submultiplicative norm. -/
theorem norm_exp_le [CompleteSpace R] (A : R) {t : ℝ} (ht : 0 ≤ t) :
    ‖NormedSpace.exp (t • A)‖ ≤ Real.exp (t * measure A) := by
  let x := fun s : ℝ => NormedSpace.exp (s • A)
  have hb := growth A (x := x) (v := fun s => A * x s) ht
    (fun s _ => (hasDerivAt_exp_smul_const' A s).hasDerivWithinAt) (fun s _ h => by
      simpa only [add_mul, one_mul, smul_mul_assoc] using norm_mul_le (1 + h • A) (x s))
  simpa [x] using hb

/-- Negative logarithmic norm gives a strict exponential contraction. -/
theorem strict_contraction [CompleteSpace R] (A : R) (hA : measure A < 0)
    {t : ℝ} (ht : 0 < t) :
    ‖NormedSpace.exp (t • A)‖ ≤ Real.exp (t * measure A) ∧ Real.exp (t * measure A) < 1 :=
  ⟨norm_exp_le A ht.le, Real.exp_lt_one_iff.mpr (mul_neg_of_pos_of_neg ht hA)⟩

/-- Solutions with negative logarithmic norm converge to zero. -/
theorem solution_tendsto_zero [Nontrivial E] (A : E →L[ℝ] E) (hA : measure A < 0)
    {x : ℝ → E} (hd : ∀ s ∈ Ici 0, HasDerivWithinAt x (A (x s)) (Ici 0) s) :
    Tendsto x atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact solution_upper A ht fun s hs => (hd s hs.1).mono Icc_subset_Ici_self
  · simpa [mul_comm] using
      (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg hA)).mul_const ‖x 0‖

end Evolution

section Spectrum

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [Nontrivial E]

/-- Each complex eigenvalue lies to the left of the matrix measure. -/
theorem eigenvalue_re_le (A : E →L[ℂ] E) {z : ℂ}
    (hz : Module.End.HasEigenvalue A.toLinearMap z) : z.re ≤ measure A := by
  obtain ⟨x, hx, hx0⟩ := hz.exists_hasEigenvector
  have hAx : A x = z • x := Module.End.mem_eigenspace_iff.mp hx
  apply ge_of_tendsto (tendsto_measure A)
  filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
  have he : (1 + h • A : E →L[ℂ] E) x = (1 + (h : ℂ)*z) • x := by
    simp only [add_apply, one_apply_eq_self,
      smul_apply, hAx, add_smul, one_smul, ← smul_assoc]
    rfl
  have hb := (1 + h • A : E →L[ℂ] E).le_opNorm x
  rw [he, norm_smul] at hb
  have hb' := le_of_mul_le_mul_right hb (norm_pos_iff.mpr hx0)
  have hr := (Complex.re_le_norm (1 + (h : ℂ)*z)).trans hb'
  rw [le_div_iff₀ hh]
  simp at hr
  linarith

end Spectrum

section Euclidean

open scoped InnerProductSpace
open Metric
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Nontrivial E]

omit [Nontrivial E] in
/-- Exact second-order expansion of the squared Euclidean norm of the Euler step. -/
theorem euler_norm_sq (A : E →L[ℝ] E) (x : E) (h : ℝ) :
    ‖(1 + h • A : E →L[ℝ] E) x‖ ^ 2 =
      ‖x‖ ^ 2 + 2*h*⟪x,A x⟫_ℝ + h^2*‖A x‖^2 := by
  change ‖x + h • A x‖ ^ 2 = _
  rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

private theorem unit_inner_le (A : E →L[ℝ] E) (x : E) (hx : ‖x‖ = 1) :
    ⟪x,A x⟫_ℝ ≤ measure A := by
  apply ge_of_tendsto (tendsto_measure A)
  filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
  have hb := (real_inner_le_norm x ((1 + h • A : E →L[ℝ] E) x)).trans
    (mul_le_mul_of_nonneg_left ((1 + h • A : E →L[ℝ] E).le_opNorm x) (norm_nonneg _))
  change ⟪x, x + h • A x⟫_ℝ ≤ _ at hb
  rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hx] at hb
  rw [le_div_iff₀ hh]
  linarith

/-- The Euclidean measure is the supremum of the quadratic form on the unit sphere. -/
theorem measure_eq_rayleigh (A : E →L[ℝ] E) :
    measure A = ⨆ x : sphere (0 : E) 1, ⟪(x : E), A x⟫_ℝ := by
  let q := fun x : sphere (0 : E) 1 => ⟪(x : E), A x⟫_ℝ
  have hq (x : sphere (0 : E) 1) : q x ≤ measure A :=
    unit_inner_le A x (by simp)
  have hb : BddAbove (range q) := ⟨measure A, forall_mem_range.mpr hq⟩
  obtain ⟨x₀,hx₀⟩ := (NormedSpace.sphere_nonempty (x := (0 : E))).mpr zero_le_one
  let _ : Nonempty (sphere (0 : E) 1) := ⟨⟨x₀,hx₀⟩⟩
  refine le_antisymm ?_ (ciSup_le hq)
  have hs (h : ℝ) (hh : 0 < h) (x : E) (hx : ‖x‖ = 1) :
      ‖(1 + h • A : E →L[ℝ] E) x‖ ≤ 1 + h * iSup q + h^2*‖A‖^2/2 := by
    have hv := euler_norm_sq A x h
    rw [hx] at hv
    have hi : ⟪x, A x⟫_ℝ ≤ iSup q := le_ciSup hb ⟨x, by simpa using hx⟩
    have hn : ‖A x‖ ≤ ‖A‖ := by simpa [hx] using A.le_opNorm x
    have h2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hn 2) (sq_nonneg h)
    nlinarith [mul_le_mul_of_nonneg_left hi hh.le, sq_nonneg (‖(1+h • A : E →L[ℝ] E) x‖-1)]
  have ht : Tendsto (fun h : ℝ => iSup q + h * ‖A‖^2 / 2) (𝓝[>] 0) (𝓝 (iSup q)) := by
    have h0 : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0) := nhdsWithin_le_nhds
    simpa using ((h0.mul_const (‖A‖^2)).div_const 2).const_add (iSup q)
  apply le_of_tendsto_of_tendsto (tendsto_measure A) ht
  filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
  have hn := ContinuousLinearMap.opNorm_le_of_unit_norm
    ((norm_nonneg _).trans (hs h hh x₀ (by simpa using hx₀))) (hs h hh)
  rw [div_le_iff₀ hh]
  linarith only [hn, show h^2*‖A‖^2/2 = h*(h*‖A‖^2/2) by ring]

/-- For a real matrix, the unit-sphere supremum is attained as the largest
eigenvalue of its symmetric part. -/
theorem measure_isGreatest_symmetricPart {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    (A : Matrix n n ℝ) :
    IsGreatest {r : ℝ | Module.End.HasEigenvalue
      (((1/2 : ℝ) • (A + A.transpose)).toEuclideanLin) r}
      (measure (Matrix.toEuclideanCLM (𝕜 := ℝ) A)) := by
  let T := Matrix.toEuclideanCLM (𝕜 := ℝ) A
  let S := (1/2 : ℝ) • (A + A.transpose)
  let U := Matrix.toEuclideanCLM (𝕜 := ℝ) S
  have hsym : S.IsHermitian := by
    apply Matrix.IsHermitian.ext
    intro i j
    simp [S, add_comm]
  have he (x : EuclideanSpace ℝ n) : ⟪U x,x⟫_ℝ = ⟪x,T x⟫_ℝ := by
    have ht : A.transpose = star A := by ext; simp
    simp only [U, S, ht, map_smul, map_add, map_star, smul_apply,
      add_apply, real_inner_smul_left, inner_add_left]
    change (1/2 : ℝ) * (⟪T x,x⟫_ℝ + ⟪(ContinuousLinearMap.adjoint T) x,x⟫_ℝ) = _
    rw [ContinuousLinearMap.adjoint_inner_left, real_inner_comm (T x)]
    ring
  have heq : (⨆ x : {x : EuclideanSpace ℝ n // x ≠ 0}, U.rayleighQuotient x) = measure T := by
    rw [U.iSup_rayleigh_eq_iSup_rayleigh_sphere zero_lt_one, measure_eq_rayleigh]
    congr 1
    funext x
    have hx : ‖(x : EuclideanSpace ℝ n)‖ = 1 := by simp
    simp [ContinuousLinearMap.rayleighQuotient, ContinuousLinearMap.reApplyInnerSelf_apply, hx, he]
  constructor
  · rw [← heq]
    exact (Matrix.isSymmetric_toEuclideanLin_iff.mpr hsym).hasEigenvalue_iSup_of_finiteDimensional
  · intro r hr
    obtain ⟨v,hv,hne⟩ := hr.exists_hasEigenvector
    have hv' : U v = r • v := Module.End.mem_eigenspace_iff.mp hv
    let x := ‖v‖⁻¹ • v
    have hx : ‖x‖ = 1 := by simp [x, norm_smul, hne]
    have huv : U x = r • x := by simp [x, hv', smul_comm r]
    have h := unit_inner_le T x hx
    rwa [← he, huv, real_inner_smul_left, real_inner_self_eq_norm_sq, hx, one_pow, mul_one] at h

end Euclidean

section Linfty

open Finset
open scoped NNReal Matrix.Norms.Operator

variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]

/-- Dahlquist's explicit formula for the logarithmic norm in the `ℓ^∞` operator norm
(sup norm of absolute row sums): it is the largest diagonal-plus-off-diagonal row sum. -/
theorem measure_linfty (A : Matrix n n ℝ) :
    measure A = ⨆ i, (A i i + ∑ j ∈ Finset.univ.erase i, |A i j|) := by
  set rowSum : n → ℝ := fun i => A i i + ∑ j ∈ Finset.univ.erase i, |A i j| with hrow
  set M : ℝ := ⨆ i, rowSum i with _hM
  have hsup : Finset.univ.sup' Finset.univ_nonempty rowSum = M := by
    have h1 : IsGreatest (Set.range rowSum)
        (Finset.univ.sup' Finset.univ_nonempty rowSum) := by
      refine ⟨?_, ?_⟩
      · obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty rowSum
        exact ⟨i, hi.symm⟩
      · rintro r ⟨i, rfl⟩
        exact Finset.le_sup' rowSum (Finset.mem_univ i)
    exact h1.unique (Finite.isGreatest_ciSup rowSum)
  have hnorm : ∀ h : ℝ, 0 < h → h * ‖A‖ < 1 →
      ‖(1 : Matrix n n ℝ) + h • A‖ = 1 + h * M := by
    intro h hpos hsmall
    have hrowval : ∀ i : n,
        ((∑ j, ‖((1 : Matrix n n ℝ) + h • A) i j‖₊ : ℝ≥0) : ℝ) = 1 + h * rowSum i := by
      intro i
      have hle : |A i i| ≤ ‖A‖ := by
        simpa [Real.norm_eq_abs] using Matrix.norm_apply_le_linfty_opNorm A i i
      have hdiag : (0 : ℝ) < 1 + h * A i i := by
        nlinarith [mul_le_mul_of_nonneg_left hle hpos.le,
          mul_le_mul_of_nonneg_left (neg_abs_le (A i i)) hpos.le]
      have e1 : ((∑ j, ‖((1 : Matrix n n ℝ) + h • A) i j‖₊ : ℝ≥0) : ℝ)
          = ∑ j, |((1 : Matrix n n ℝ) + h • A) i j| := by
        rw [NNReal.coe_sum]
        exact Finset.sum_congr rfl fun j _ => by rw [coe_nnNorm, Real.norm_eq_abs]
      rw [e1, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      have hdd : ((1 : Matrix n n ℝ) + h • A) i i = 1 + h * A i i := by
        rw [Matrix.add_apply, Matrix.one_apply_eq, Matrix.smul_apply, smul_eq_mul]
      have hoff : ∀ j ∈ Finset.univ.erase i,
          |((1 : Matrix n n ℝ) + h • A) i j| = h * |A i j| := by
        intro j hj
        have hne : i ≠ j := (Finset.ne_of_mem_erase hj).symm
        rw [Matrix.add_apply, Matrix.one_apply_ne hne, Matrix.smul_apply, smul_eq_mul,
          zero_add, abs_mul, abs_of_pos hpos]
      rw [hdd, abs_of_pos hdiag, Finset.sum_congr rfl hoff, ← Finset.mul_sum]
      simp only [hrow]; ring
    rw [Matrix.linfty_opNorm_def, ← Finset.sup'_eq_sup Finset.univ_nonempty,
      apply_sup'_eq_sup'_comp Finset.univ_nonempty ((↑·) : ℝ≥0 → ℝ)
        (fun x y => NNReal.coe_max x y)]
    have hfun : (((↑·) : ℝ≥0 → ℝ) ∘
        fun i => ∑ j, ‖((1 : Matrix n n ℝ) + h • A) i j‖₊)
        = fun i => 1 + h * rowSum i := by
      funext i; simpa using hrowval i
    have hmul : Finset.univ.sup' Finset.univ_nonempty (fun i => h * rowSum i)
        = h * Finset.univ.sup' Finset.univ_nonempty rowSum :=
      (map_finset_sup' (OrderIso.mulLeft₀ h hpos) Finset.univ_nonempty rowSum).symm
    have hadd : Finset.univ.sup' Finset.univ_nonempty (fun i => 1 + h * rowSum i)
        = 1 + Finset.univ.sup' Finset.univ_nonempty (fun i => h * rowSum i) :=
      (map_finset_sup' (OrderIso.addLeft (1 : ℝ)) Finset.univ_nonempty
        (fun i => h * rowSum i)).symm
    rw [hfun, hadd, hmul, hsup]
  apply tendsto_nhds_unique (tendsto_measure A)
  apply tendsto_const_nhds.congr'
  have hAtend : Tendsto (fun h : ℝ => h * ‖A‖) (𝓝[>] 0) (𝓝 0) := by
    have hc : Tendsto (fun h : ℝ => h * ‖A‖) (𝓝 0) (𝓝 (0 * ‖A‖)) :=
      (continuous_id.mul continuous_const).tendsto 0
    simpa using hc.mono_left nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, hAtend.eventually (gt_mem_nhds one_pos)]
    with h (hpos : 0 < h) (hsmall : h * ‖A‖ < 1)
  rw [hnorm h hpos hsmall]
  field_simp
  ring

/-- The `ℓ^1` logarithmic norm is the largest absolute column sum with the diagonal kept
signed. Since the `ℓ^1` operator norm of a matrix equals the `ℓ^∞` operator norm of its
transpose, this is `measure` of the transpose under the `ℓ^∞` instance. -/
theorem measure_l1 (A : Matrix n n ℝ) :
    measure A.transpose = ⨆ j, (A j j + ∑ i ∈ Finset.univ.erase j, |A i j|) := by
  rw [measure_linfty]
  simp only [Matrix.transpose_apply]

end Linfty
end
end FormalChem.Foundations.LogarithmicNorm
