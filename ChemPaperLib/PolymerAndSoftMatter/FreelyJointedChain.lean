/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Tactic

/-!
# Freely jointed chain statistics

The independent bonds choose one of the six signed coordinate directions uniformly.
This cubic model has an isotropic second moment; its full rotational symmetry emerges
in the Gaussian limit. The radial mode refers to that limiting Gaussian approximation.
Reference: M. Rubinstein and R. H. Colby, Polymer Physics (2003), Ch. 2.

## ModelAssumptions

- **Dimensions and positivity**: Segment count `segments : ℕ` (dimensionless,
  `segments_pos : 0 < segments`) and bond length `length : ℝ` (`m`, `length_pos : 0 < length`);
  derived `rms` and `radialMode` have units `m`, Fourier wave vector `k` has units `m⁻¹`,
  `radialRate` has units `m⁻²`, and `radialDensity` has units `m⁻¹`.
- **Model choices**: Models an ideal polymer as `N` independent bonds chosen uniformly from the six
  signed Cartesian directions (`±b e_a`) on a cubic lattice (`bond`, `mean`), neglecting excluded
  volume, bond-angle correlations, and torsion potentials; `radialDensity` and `radialMode`
  represent the continuum 3D isotropic Gaussian limit rather than the exact finite-`N` lattice
  distribution.
- **Validity window**: Governed by the dimensionless chain length `N` in the large-`N` Gaussian
  limit (`joint_gaussian_limit`, `component_gaussian_limit`) and small relative extension
  `r / (N * b) ≪ 1` (since exact discrete chains satisfy `|r| ≤ N * b` whereas `radialDensity` is
  positive for all `r > 0`); no finite-`N` tolerance threshold is formalized.
- **Failure modes**: The Gaussian mode theorems assume `N > 0` and `b > 0`. At `N = 0` or `b = 0`,
  Lean's division by zero gives zero radial rate, prefactor and density. The mode is still
  stationary, but every radius maximizes the density and the mode equals the zero RMS distance.
  Negative lengths lie outside the physical model. For the independent lattice bonds,
  `endpoint_mean_zero`, `component_second_moment`, `endpoint_mean_square` and
  `endpoint_characteristic` hold for any `N` and `b`. Correlated bonds need a separate argument for
  factorization and vanishing cross moments.
- **Prerequisite structure**: `ModelAssumptions` (4 local fields; no parent).
-/

namespace ChemPaperLib.PolymerAndSoftMatter.FreelyJointedChain

open Filter Finset
open scoped Topology BigOperators

noncomputable section

/-- Coordinate axis and sign of one lattice step. -/
abbrev Direction := Fin 3 × Fin 2
/-- Sequence of `N` signed lattice directions. -/
abbrev Path (N : ℕ) := Fin N → Direction

/-- Cartesian component of a bond in direction `d`. -/
def bond (b : ℝ) (d : Direction) (a : Fin 3) : ℝ :=
  if a = d.1 then (if d.2 = 0 then b else -b) else 0

/-- End-to-end displacement obtained by summing bond vectors. -/
def endpoint {N : ℕ} (b : ℝ) (p : Path N) (a : Fin 3) : ℝ :=
  ∑ i, bond b (p i) a

/-- Algebraic average `(∑ p, f p) / 6 ^ N` over all ordered paths (including the unique empty
path) in a field `K`. Over `ℝ` or `ℂ` (characteristic zero), this is the uniform probability
expectation on the `6 ^ N` ordered paths. -/
def mean {K : Type*} [Field K] (N : ℕ) (f : Path N → K) : K :=
  (∑ p, f p) / 6 ^ N

/-- Sum of the observable over the six bond directions divided by six. -/
def bondMean {K : Type*} [Field K] (f : Direction → K) : K :=
  (∑ d, f d) / 6

/-- Sum of the squares of three Cartesian components. -/
def squaredLength (v : Fin 3 → ℝ) : ℝ := ∑ a, v a ^ 2

theorem bond_squaredLength (b : ℝ) (d : Direction) : squaredLength (bond b d) = b ^ 2 := by
  classical
  simp [squaredLength, bond, apply_ite (fun x : ℝ => x ^ 2)]

/-- Factorization of the finite product law for arbitrary single-bond observables. -/
theorem independent_product {K : Type*} [Field K] (N : ℕ) (f : Fin N → Direction → K) :
    mean N (fun p => ∏ i, f i (p i)) = ∏ i, bondMean (f i) := by
  classical
  simp [mean, bondMean, ← Fintype.prod_sum, prod_div_distrib]

private lemma bondMean_one : bondMean (fun _ => (1 : ℝ)) = 1 := by
  norm_num [bondMean, Fintype.card_prod]

private lemma marginal {N : ℕ} (i : Fin N) (f : Direction → ℝ) :
    mean N (fun p => f (p i)) = bondMean f := by
  classical
  have h := independent_product N (fun j d => if j = i then f d else 1)
  have factor (j : Fin N) : bondMean (fun d => if j = i then f d else 1) =
      if j = i then bondMean f else 1 := by
    split_ifs <;> simp_all [bondMean_one]
  simpa only [Fintype.prod_ite_eq', factor] using h

private lemma bondMoments (b : ℝ) (a : Fin 3) :
    bondMean (fun d => bond b d a) = 0 ∧
    bondMean (fun d => bond b d a ^ 2) = b ^ 2 / 3 := by
  fin_cases a <;> norm_num [bondMean, bond, Fintype.sum_prod_type, Fin.sum_univ_succ] <;> ring

private lemma mean_sum {ι : Type*} [Fintype ι] (N : ℕ) (f : Path N → ι → ℝ) :
    mean N (fun p => ∑ i, f p i) = ∑ i, mean N (fun p => f p i) := by
  simp only [mean, ← sum_div]
  rw [sum_comm]

/-- Off-diagonal terms vanish on the path space before summing over axes. -/
theorem cross_moment_zero {N : ℕ} (b : ℝ) (i j : Fin N) (hij : i ≠ j) (a c : Fin 3) :
    mean N (fun p => bond b (p i) a * bond b (p j) c) = 0 := by
  classical
  let f (l : Fin N) (d : Direction) : ℝ :=
    (if l = i then bond b d a else 1) * (if l = j then bond b d c else 1)
  calc
    _ = mean N (fun p => ∏ l, f l (p l)) := by simp only [f, prod_mul_distrib, Fintype.prod_ite_eq']
    _ = _ := independent_product N f
    _ = 0 := by
      apply prod_eq_zero (mem_univ i)
      simpa [f, hij] using (bondMoments b a).1

theorem endpoint_mean_zero (N : ℕ) (b : ℝ) :
    (fun a => mean N (fun p => endpoint b p a)) = 0 := by
  funext a
  simp [endpoint, mean_sum, marginal _ (fun d => bond b d a), (bondMoments b a).1]

theorem component_second_moment (N : ℕ) (b : ℝ) (a : Fin 3) :
    mean N (fun p => endpoint b p a ^ 2) = N * b ^ 2 / 3 := by
  classical
  have pair (i j : Fin N) :
      mean N (fun p => bond b (p i) a * bond b (p j) a) =
        if j = i then b ^ 2 / 3 else 0 := by
    split_ifs with h
    · subst j
      rw [← (bondMoments b a).2, ← marginal i]
      simp only [sq]
    · exact cross_moment_zero b i j (Ne.symm h) a a
  simp only [endpoint, sq, sum_mul, mul_sum, mean_sum, pair]
  simp
  ring

theorem endpoint_mean_square (N : ℕ) (b : ℝ) :
    mean N (fun p => squaredLength (endpoint b p)) = N * b ^ 2 := by
  simp [squaredLength, mean_sum, component_second_moment]
  ring

/-- Root mean square end-to-end distance. -/
def rms (N : ℕ) (b : ℝ) : ℝ := √(mean N (fun p => squaredLength (endpoint b p)))

theorem rms_eq (N : ℕ) {b : ℝ} (hb : 0 ≤ b) : rms N b = √N * b := by
  rw [rms, endpoint_mean_square, Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hb]

/-- Scalar product with the Fourier variable, in Cartesian coordinates. -/
def projection (k v : Fin 3 → ℝ) : ℝ := ∑ a, k a * v a

/-- Single-step characteristic factor for the three-dimensional displacement. -/
def jointFactor (b : ℝ) (k : Fin 3 → ℝ) : ℝ :=
  (∑ a, Real.cos (k a * b)) / 3

/-- Single-step characteristic factor for one Cartesian component. -/
def componentFactor (b t : ℝ) : ℝ := (2 + Real.cos (t * b)) / 3

private def phase (t : ℝ) : ℂ := Complex.exp (t * Complex.I)

private lemma single_fourier (b : ℝ) (k : Fin 3 → ℝ) :
    bondMean (fun d => phase (projection k (bond b d))) = (jointFactor b k : ℂ) := by
  have signed (a : Fin 3) :
      (∑ s : Fin 2, phase (projection k (bond b (a, s)))) =
        2 * (Real.cos (k a * b) : ℂ) := by
    simp [Fin.sum_univ_two, projection, bond, phase, Complex.exp_mul_I, ← Complex.ofReal_cos]
    ring
  simp [bondMean, Fintype.sum_prod_type, signed, jointFactor, ← mul_sum]
  ring

private lemma phase_sum {N : ℕ} (b : ℝ) (k : Fin 3 → ℝ) (p : Path N) :
    phase (projection k (endpoint b p)) = ∏ i, phase (projection k (bond b (p i))) := by
  have h : projection k (endpoint b p) = ∑ i, projection k (bond b (p i)) := by
    simp only [projection, endpoint, mul_sum]
    rw [sum_comm]
  simp [h, phase, sum_mul, Complex.exp_sum]

/-- Exact characteristic function of the random endpoint, at any wave vector. -/
theorem endpoint_characteristic (N : ℕ) (b : ℝ) (k : Fin 3 → ℝ) :
    mean N (fun p => Complex.exp ((projection k (endpoint b p) : ℂ) * Complex.I)) =
      (jointFactor b k : ℂ) ^ N := by
  change mean N (fun p => phase _) = _
  simp only [phase_sum]
  rw [independent_product N (fun _ d => phase (projection k (bond b d)))]
  simp [single_fourier]

private lemma cosine_drift (x : ℝ) :
    Tendsto (fun n : ℕ => (n : ℝ) * (Real.cos (x / √n) - 1)) atTop (𝓝 (-(x ^ 2) / 2)) := by
  let u (n : ℕ) := x / √n / 2
  have hu : Tendsto u atTop (𝓝 0) := by
    simpa [u] using ((tendsto_const_nhds (x := x)).div_atTop
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)).div_const 2
  have hs : Tendsto (fun n => Real.sinc (u n)) atTop (𝓝 1) := by
    simpa [Function.comp_def] using (Real.continuous_sinc.tendsto 0).comp hu
  have identity (z : ℝ) : Real.sin z = z * Real.sinc z := by
    by_cases hz : z = 0
    · simp [hz]
    · rw [Real.sinc_of_ne_zero hz]
      field_simp
  refine ((tendsto_const_nhds (x := -(x ^ 2) / 2)).mul (hs.pow 2)).congr' ?_ |>.trans ?_
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hsq := Real.sq_sqrt hn'.le
    have hnz := (Real.sqrt_pos.2 hn').ne'
    rw [show x / √n = 2 * u n by dsimp [u]; ring, Real.cos_two_mul_eq_one_sub, identity]
    dsimp [u]
    field_simp
    rw [hsq]
    ring
  · simp

/-- Joint Gaussian limit in Fourier variables, with covariance (b^2/3) times the identity. -/
theorem joint_gaussian_limit (b : ℝ) (k : Fin 3 → ℝ) :
    Tendsto (fun n : ℕ => (jointFactor b (fun a => k a / √n)) ^ n) atTop
      (𝓝 (Real.exp (-(b ^ 2 / 6) * squaredLength k))) := by
  have hd := tendsto_finsetSum (s := (univ : Finset (Fin 3)))
    (fun a _ => cosine_drift (k a * b))
  have hg : Tendsto (fun n : ℕ => (n : ℝ) * (jointFactor b (fun a => k a / √n) - 1))
      atTop (𝓝 (-(b ^ 2 / 6) * squaredLength k)) := by
    convert hd.div_const 3 using 1
    · funext n
      simp [jointFactor, Fin.sum_univ_succ, div_mul_eq_mul_div]
      ring
    · simp [squaredLength, Fin.sum_univ_succ]
      ring
  simpa using Real.tendsto_one_add_pow_exp_of_tendsto hg

/-- Characteristic-function limit for one normalized Cartesian component. -/
theorem component_gaussian_limit (b k : ℝ) :
    Tendsto (fun n : ℕ => (componentFactor b (k / √n)) ^ n) atTop
      (𝓝 (Real.exp (-(b ^ 2 / 6) * k ^ 2))) := by
  have h := joint_gaussian_limit b (fun a => if a = 0 then k else 0)
  simpa [jointFactor, componentFactor, squaredLength, Fin.sum_univ_succ, add_comm, add_assoc,
    add_left_comm] using h

theorem component_characteristic (N : ℕ) (b t : ℝ) (a : Fin 3) :
    mean N (fun p => Complex.exp (((t * endpoint b p a : ℝ) : ℂ) * Complex.I)) =
      (componentFactor b t : ℂ) ^ N := by
  have h := endpoint_characteristic N b (fun j => if j = a then t else 0)
  fin_cases a <;> simpa [projection, jointFactor, componentFactor, Fin.sum_univ_succ,
    add_comm, add_left_comm, one_add_one_eq_two] using h

/-- The coefficient of the squared radius in the Gaussian exponent. -/
def radialRate (N : ℕ) (b : ℝ) : ℝ := 3 / (2 * N * b ^ 2)

/-- Normalization prefactor of the Gaussian radial density. -/
def radialPrefactor (N : ℕ) (b : ℝ) : ℝ :=
  4 * Real.pi * (radialRate N b / Real.pi) ^ (3 / 2 : ℝ)

/-- The density with respect to dr, including the spherical area factor. -/
def radialDensity (N : ℕ) (b r : ℝ) : ℝ :=
  radialPrefactor N b * r ^ 2 * Real.exp (-(radialRate N b) * r ^ 2)

/-- Most probable radius in the Gaussian chain model. -/
def radialMode (N : ℕ) (b : ℝ) : ℝ := √(2 * N / 3 : ℝ) * b

theorem radialDensity_hasDerivAt (N : ℕ) (b r : ℝ) :
    HasDerivAt (radialDensity N b)
      (2 * radialPrefactor N b * r * Real.exp (-(radialRate N b) * r ^ 2) *
        (1 - radialRate N b * r ^ 2)) r := by
  have h := (hasDerivAt_id r).pow 2
  convert (h.const_mul (radialPrefactor N b)).mul ((h.const_mul (-(radialRate N b))).exp)
    using 1
  · rfl
  · simp [id]
    ring

private lemma mode_scale {N : ℕ} {b : ℝ} (hN : 0 < N) (hb : 0 < b) :
    0 < radialMode N b ∧ radialRate N b * (radialMode N b) ^ 2 = 1 := by
  have _h : (0 : ℝ) < N := by exact_mod_cast hN
  unfold radialMode radialRate
  constructor
  · positivity
  · rw [mul_pow, Real.sq_sqrt (by positivity)]
    field_simp

theorem radialMode_stationary {N : ℕ} {b : ℝ} (hN : 0 < N) (hb : 0 < b) :
    HasDerivAt (radialDensity N b) 0 (radialMode N b) := by
  simpa [(mode_scale hN hb).2] using radialDensity_hasDerivAt N b (radialMode N b)

/-- Every other nonnegative radius has strictly smaller Gaussian radial density. -/
theorem radialMode_unique_max {N : ℕ} {b r : ℝ} (hN : 0 < N) (hb : 0 < b)
    (hr : 0 ≤ r) (hne : r ≠ radialMode N b) :
    radialDensity N b r < radialDensity N b (radialMode N b) := by
  obtain ⟨hm, hscale⟩ := mode_scale hN hb
  have hrate : 0 < radialRate N b := by unfold radialRate; positivity
  have hp : 0 < radialPrefactor N b := by unfold radialPrefactor; positivity
  have hc : Continuous (radialDensity N b) :=
    continuous_iff_continuousAt.mpr fun x => (radialDensity_hasDerivAt N b x).continuousAt
  rcases lt_or_gt_of_ne hne with h | h
  · have inc : StrictMonoOn (radialDensity N b) (Set.Icc 0 (radialMode N b)) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc ..) hc.continuousOn
      intro x hx
      rw [interior_Icc] at hx
      have hx0 := hx.1
      have hsq := mul_lt_mul_of_pos_left (sq_lt_sq' (by linarith : -radialMode N b < x) hx.2) hrate
      rw [(radialDensity_hasDerivAt N b x).deriv]
      exact mul_pos (by positivity) (by linarith)
    exact inc ⟨hr, h.le⟩ ⟨hm.le, le_rfl⟩ h
  · have dec : StrictAntiOn (radialDensity N b) (Set.Ici (radialMode N b)) := by
      apply strictAntiOn_of_deriv_neg (convex_Ici _) hc.continuousOn
      intro x hx
      rw [interior_Ici] at hx
      have hx' : radialMode N b < x := hx
      have hx0 := hm.trans hx'
      have hsq := mul_lt_mul_of_pos_left (sq_lt_sq' (by linarith : -x < radialMode N b) hx') hrate
      rw [(radialDensity_hasDerivAt N b x).deriv]
      exact mul_neg_of_pos_of_neg (by positivity) (by linarith)
    exact dec (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr h.le) h

theorem radialMode_lt_rms {N : ℕ} {b : ℝ} (hN : 0 < N) (hb : 0 < b) :
    radialMode N b < rms N b := by
  have h : (0 : ℝ) < N := by exact_mod_cast hN
  rw [rms_eq N hb.le, radialMode]
  exact mul_lt_mul_of_pos_right (Real.sqrt_lt_sqrt (by positivity) (by linarith)) hb

/-- Positive number of segments and positive bond length. -/
structure ModelAssumptions where
  /-- Number of chain segments. -/
  segments : ℕ
  segments_pos : 0 < segments
  /-- Length of each segment. -/
  length : ℝ
  length_pos : 0 < length

/-- Single segment of unit length. -/
def unitChain : ModelAssumptions := ⟨1, by decide, 1, zero_lt_one⟩

theorem modelAssumptions_bridge (M : ModelAssumptions) :
    mean M.segments (fun p => squaredLength (endpoint M.length p)) = M.segments * M.length ^ 2 ∧
    rms M.segments M.length = √M.segments * M.length ∧
    radialMode M.segments M.length < rms M.segments M.length ∧
    ∀ r ≥ 0, r ≠ radialMode M.segments M.length →
      radialDensity M.segments M.length r <
        radialDensity M.segments M.length (radialMode M.segments M.length) :=
  ⟨endpoint_mean_square .., rms_eq _ M.length_pos.le, radialMode_lt_rms M.segments_pos M.length_pos,
    fun _ => radialMode_unique_max M.segments_pos M.length_pos⟩

end
end ChemPaperLib.PolymerAndSoftMatter.FreelyJointedChain
