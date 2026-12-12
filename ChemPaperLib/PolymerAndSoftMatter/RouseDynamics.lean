import ChemPaperLib.PolymerAndSoftMatter.GaussianChainSpring
import ChemPaperLib.Dynamics.Flow
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Probability.Moments.Variance
import Mathlib.NumberTheory.ZetaValues
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Free-draining Rouse dynamics

The chain has N beads, free ends and independent local friction. A Gaussian spring
joins each pair of neighboring beads. Time constants for coordinates and quadratic
stress differ by a factor of two. The modulus per stress mode at fixed bead
density carries a factor 1/N.

`stage2_catalog_fix` (CAT-POLY-013, KT3): the finite chain has terminal storage
and loss exponents 2 and 1. Replacing the mode sum by the continuum integral on
(0, infinity) gives exponent 1/2 for both, with equal amplitudes. This integral
represents the intermediate window between the longest and microscopic rates.

References: P. E. Rouse, J. Chem. Phys. 21 (1953), 1272-1280;
M. Rubinstein and R. H. Colby, Polymer Physics, chapter 8.
-/

namespace ChemPaperLib.PolymerAndSoftMatter.RouseDynamics

open Real Filter Set MeasureTheory Matrix
open scoped Topology BigOperators
noncomputable section

def left {N : ℕ} (i : Fin N) : Fin N := ⟨i.val - 1, by omega⟩
def right {N : ℕ} (i : Fin N) : Fin N :=
  ⟨min (i.val + 1) (N - 1), by have := i.isLt; omega⟩

/-- Clamped ghost neighbors implement the free-end tridiagonal Laplacian. -/
def connectivity (N : ℕ) : Matrix (Fin N) (Fin N) ℝ := fun i j =>
  (if i = j then 2 else 0) - (if left i = j then 1 else 0) -
    (if right i = j then 1 else 0)

theorem connectivity_apply {N : ℕ} (x : Fin N → ℝ) (i : Fin N) :
    (connectivity N *ᵥ x) i = 2 * x i - x (left i) - x (right i) := by
  simp [mulVec, dotProduct, connectivity, sub_mul, Finset.sum_sub_distrib, ite_mul]

private lemma connectivity_symm (N : ℕ) : (connectivity N)ᵀ = connectivity N := by
  ext i j
  simp only [transpose_apply, connectivity, ← Fin.val_inj, left, right]
  have := i.isLt
  have := j.isLt
  split_ifs <;> norm_num <;> omega

def waveNumber (N p : ℕ) : ℝ := p * π / N

def mode {N : ℕ} (p : ℕ) (i : Fin N) : ℝ :=
  cos (waveNumber N p * (i.val + 1 / 2))

def eigenvalue (N p : ℕ) : ℝ := 4 * sin (waveNumber N p / 2) ^ 2

private lemma mode_left {N : ℕ} (p : ℕ) (i : Fin N) :
    mode p (left i) = cos (waveNumber N p * (i.val + 1 / 2) - waveNumber N p) := by
  by_cases h : i.val = 0
  · simp only [mode, left, h, Nat.zero_sub, Nat.cast_zero, zero_add]
    rw [show ∀ a : ℝ, a * (1 / 2) - a = -(a * (1 / 2)) by intro; ring, cos_neg]
  · simp only [mode, left, Nat.cast_sub (show 1 ≤ i.val by omega), Nat.cast_one]
    congr 1
    ring

private lemma mode_right {N : ℕ} (p : ℕ) (i : Fin N) :
    mode p (right i) = cos (waveNumber N p * (i.val + 1 / 2) + waveNumber N p) := by
  have hi := i.isLt
  by_cases h : i.val + 1 < N
  · simp only [mode, right, min_eq_left (show i.val + 1 ≤ N - 1 by omega),
      Nat.cast_add, Nat.cast_one]
    congr 1
    ring
  · have hiN : i.val + 1 = N := by omega
    have hv : (i.val : ℝ) + 1 = N := by exact_mod_cast hiN
    have hn : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
    have hw : waveNumber N p * N = p * π := by unfold waveNumber; field_simp
    have hmid : waveNumber N p * (i.val + 1 / 2) = p * π - waveNumber N p / 2 := by
      rw [← hw, ← hv]; ring
    simp only [mode, right, show min (i.val + 1) (N - 1) = i.val by omega, hmid]
    rw [show ∀ a b : ℝ, a - b / 2 + b = a + b / 2 by intro a b; ring, cos_add, cos_sub,
      sin_nat_mul_pi]
    ring

theorem cosine_eigenvector {N : ℕ} (p : Fin N) :
    connectivity N *ᵥ mode p.val = eigenvalue N p.val • mode p.val := by
  ext i
  rw [connectivity_apply, mode_left, mode_right]
  simp only [Pi.smul_apply, smul_eq_mul, mode, eigenvalue, cos_add, cos_sub]
  have h := cos_two_mul (waveNumber N p / 2)
  rw [show 2 * (waveNumber N p / 2) = waveNumber N p by ring] at h
  rw [h]
  nlinarith [congrArg (fun x : ℝ => x * cos (waveNumber N p * (i.val + 1/2)))
      (sin_sq_add_cos_sq (waveNumber N p / 2))]

@[simp] theorem eigenvalue_zero (N : ℕ) : eigenvalue N 0 = 0 := by
  simp [eigenvalue, waveNumber]

@[simp] theorem mode_zero {N : ℕ} (i : Fin N) : mode 0 i = 1 := by
  simp [mode, waveNumber]

private lemma angle_bounds {N : ℕ} (p : Fin N) :
    0 ≤ waveNumber N p / 2 ∧ waveNumber N p / 2 < π / 2 := by
  have hn : (0 : ℝ) < N := by exact_mod_cast (Nat.zero_lt_of_lt p.isLt)
  have hp : (p.val : ℝ) < N := by exact_mod_cast p.isLt
  unfold waveNumber
  refine ⟨by positivity, div_lt_div_of_pos_right ?_ zero_lt_two⟩
  rw [div_lt_iff₀ hn, mul_comm π]
  exact mul_lt_mul_of_pos_right hp pi_pos

theorem eigenvalue_strictMono (N : ℕ) : StrictMono (fun p : Fin N => eigenvalue N p) := by
  intro p q hpq
  have hp := angle_bounds p
  have hq := angle_bounds q
  have h : waveNumber N p / 2 < waveNumber N q / 2 := by
    unfold waveNumber
    have hn : (0 : ℝ) < N := by exact_mod_cast Nat.zero_lt_of_lt p.isLt
    gcongr
    exact_mod_cast hpq
  have hs := strictMonoOn_sin (show waveNumber N p / 2 ∈ Icc (-(π/2)) (π/2) from
    ⟨by linarith [pi_pos], hp.2.le⟩) ⟨by linarith [pi_pos, hq.1], hq.2.le⟩ h
  have hpos := sin_nonneg_of_nonneg_of_le_pi hp.1 (by linarith [pi_pos, hp.2])
  unfold eigenvalue
  nlinarith [sq_pos_of_pos (sub_pos.mpr hs), mul_nonneg hpos (sub_nonneg.mpr hs.le)]

theorem eigenvalue_lt_four {N : ℕ} (p : Fin N) : eigenvalue N p < 4 := by
  obtain ⟨ha,hb⟩ := angle_bounds p
  have hs := strictMonoOn_sin (show waveNumber N p / 2 ∈ Icc (-(π/2)) (π/2) from
    ⟨by linarith [pi_pos], hb.le⟩) ⟨by linarith [pi_pos], le_rfl⟩ hb
  rw [sin_pi_div_two] at hs
  have hpos := sin_nonneg_of_nonneg_of_le_pi ha (by linarith [pi_pos])
  unfold eigenvalue
  nlinarith [mul_pos (sub_pos.mpr hs) (show 0 < 1 + sin (waveNumber N p / 2) by linarith)]

theorem cosine_orthogonal {N : ℕ} {p q : Fin N} (hpq : p ≠ q) :
    mode (N := N) p ⬝ᵥ mode q = 0 := by
  have h := dotProduct_mulVec (mode (N := N) p) (connectivity N) (mode q)
  rw [← mulVec_transpose, connectivity_symm, cosine_eigenvector, cosine_eigenvector,
    dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul] at h
  exact (mul_eq_mul_right_iff.mp h).resolve_left
    (Ne.symm ((eigenvalue_strictMono N).injective.ne hpq))

theorem mode_ne_zero {N : ℕ} (p : Fin N) : mode (N := N) p ≠ 0 := by
  let i : Fin N := ⟨0, Nat.zero_lt_of_lt p.isLt⟩
  have ha := angle_bounds p
  have h := cos_pos_of_mem_Ioo (show waveNumber N p / 2 ∈ Ioo (-(π/2)) (π/2) from
    ⟨by linarith [pi_pos, ha.1], ha.2⟩)
  intro hz
  have := congrFun hz i
  simp [mode, i] at this
  exact h.ne' this

theorem cosine_modes_span (N : ℕ) :
    Submodule.span ℝ (Set.range (fun p : Fin N => mode (N := N) p.val)) = ⊤ := by
  have hi := Module.End.eigenvectors_linearIndependent' (connectivity N).mulVecLin
    (fun p : Fin N => eigenvalue N p) (eigenvalue_strictMono N).injective
    (fun p => mode (N := N) p.val) (fun p =>
      ⟨Module.End.mem_eigenspace_iff.mpr (cosine_eigenvector p), mode_ne_zero p⟩)
  exact hi.span_eq_top_of_card_eq_finrank' (Module.finrank_fintype_fun_eq_card ℝ).symm

/-- Positive spectrum excludes rigid translation. -/
theorem eigenvalue_pos {N p : ℕ} (hp : 0 < p) (hpN : p < N) : 0 < eigenvalue N p := by
  have h := eigenvalue_strictMono N
    (show (⟨0, by omega⟩ : Fin N) < ⟨p, hpN⟩ from hp)
  simpa using h

/-- Local spring constant recovered from the stiffness of Gaussian springs in series. -/
def spring (M : GaussianChainSpring.ModelAssumptions) (T : ℝ) : ℝ :=
  M.segments * GaussianChainSpring.stiffness M T

theorem spring_eq (M : GaussianChainSpring.ModelAssumptions) (T : ℝ) :
    spring M T = 3 * M.kB * T / M.length ^ 2 := by
  have hs : (M.segments : ℝ) ≠ 0 := by exact_mod_cast M.segments_pos.ne'
  rw [spring, GaussianChainSpring.stiffness_eq]
  field_simp

/-- Coordinate relaxation time for nonzero modes. The zero mode is handled by
the zero exponential rate in `mode_trajectory`. -/
def relaxationTime (k friction : ℝ) (N p : ℕ) := friction / (k * eigenvalue N p)

/-- Projection of the bead drift onto any cosine coordinate diagonalizes the
overdamped equation. For p = 0 the sum of the internal forces vanishes. -/
theorem modal_drift {N : ℕ} (p : Fin N) (k friction : ℝ) (x : Fin N → ℝ) :
    mode p.val ⬝ᵥ ((-k / friction) • (connectivity N *ᵥ x)) =
      (-k / friction * eigenvalue N p) * (mode p.val ⬝ᵥ x) := by
  rw [dotProduct_smul, dotProduct_mulVec, ← mulVec_transpose, connectivity_symm,
    cosine_eigenvector, smul_dotProduct]
  simp [smul_eq_mul, mul_assoc]

theorem longest_relaxation {k friction : ℝ} (hk : 0 < k) (hf : 0 < friction)
    {N p : ℕ} (hp : 0 < p) (hpN : p < N) :
    relaxationTime k friction N p ≤ relaxationTime k friction N 1 := by
  have hm := (eigenvalue_strictMono N).monotone
    (show (⟨1, by omega⟩ : Fin N) ≤ ⟨p, hpN⟩ from hp)
  exact div_le_div_of_nonneg_left hf.le
    (mul_pos hk (eigenvalue_pos Nat.zero_lt_one (by omega))) (mul_le_mul_of_nonneg_left hm hk.le)

/-- The single-mode solution of the overdamped bead equation, including p = 0. -/
theorem mode_trajectory {N : ℕ} (p : Fin N) (k friction amplitude : ℝ) :
    ChemPaperLib.Dynamics.IsGlobalForwardSolution
      (fun x => (-k / friction) • (connectivity N *ᵥ x)) (amplitude • mode p.val)
      (fun t => (amplitude * exp ((-k / friction * eigenvalue N p) * t)) • mode p.val) := by
  rw [ChemPaperLib.Dynamics.isGlobalForwardSolution_iff_ici]
  constructor
  · simp
  intro t _
  apply HasDerivAt.hasDerivWithinAt
  apply hasDerivAt_pi.mpr
  intro i
  dsimp only
  rw [mulVec_smul, cosine_eigenvector]
  let r := -k / friction * eigenvalue N p
  convert (((((hasDerivAt_id t).const_mul r).exp).const_mul amplitude).mul_const
    (mode (N := N) p.val i)) using 1 <;> simp [r, smul_eq_mul]; ring

theorem relaxation_rate {N p : ℕ} {k friction : ℝ} (hk : 0 < k) (hf : 0 < friction)
    (hp : 0 < p) (hpN : p < N) :
    -k / friction * eigenvalue N p = -1 / relaxationTime k friction N p := by
  have := eigenvalue_pos hp hpN
  unfold relaxationTime
  field_simp

private lemma scaled_eigenvalue_limit (p : ℕ) :
    Tendsto (fun N : ℕ => eigenvalue N p * (N : ℝ)^2) atTop (𝓝 ((p * π)^2)) := by
  by_cases hp : p = 0
  · simp [hp]
  let a := (p : ℝ) * π / 2
  have ha : 0 < a := by dsimp [a]; positivity
  have hs : Tendsto (fun N : ℕ => sinc (a / N)) atTop (𝓝 1) := by
    simpa [Function.comp_def] using
      continuous_sinc.continuousAt.tendsto.comp (tendsto_const_div_atTop_nhds_zero_nat a)
  have hl := (hs.const_mul ((p : ℝ) * π)).pow 2
  simp only [mul_one] at hl
  apply hl.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  rw [sinc_of_ne_zero (div_pos ha hn).ne']
  unfold eigenvalue waveNumber
  rw [show (p : ℝ) * π / N / 2 = a / N by dsimp [a]; ring]
  dsimp [a]
  field_simp
  ring

/-- Fixed-p continuum limit of the discrete times. The limiting first-mode
coefficient is divided by p squared for every positive p. -/
theorem relaxation_spectrum_limit {p : ℕ} (hp : 0 < p) {k : ℝ} (hk : 0 < k) (friction : ℝ) :
    Tendsto (fun N : ℕ => relaxationTime k friction N p / (N : ℝ)^2)
      atTop (𝓝 ((friction / (k * π^2)) / (p : ℝ)^2)) := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have h := (tendsto_const_nhds (x := friction)).div ((scaled_eigenvalue_limit p).const_mul k)
    (show k * ((p : ℝ) * π)^2 ≠ 0 by positivity)
  convert h using 1
  · funext N
    simp [relaxationTime, div_div, mul_assoc]
  · simp only [div_div, mul_pow]
    ac_rfl

theorem longest_relaxation_limit (M : GaussianChainSpring.ModelAssumptions)
    {T : ℝ} (hT : 0 < T) (friction : ℝ) :
    Tendsto (fun N : ℕ => relaxationTime (spring M T) friction N 1 / (N : ℝ)^2)
      atTop (𝓝 (friction * M.length^2 / (3 * π^2 * M.kB * T))) := by
  have hk := M.kB_pos
  have hb := M.length_pos
  have hs : 0 < spring M T := by rw [spring_eq]; positivity
  have h := relaxation_spectrum_limit Nat.zero_lt_one hs friction
  simp only [Nat.cast_one, one_pow, div_one] at h
  convert h using 1
  rw [spring_eq]
  field_simp

/-- Each independent Cartesian bead increment has variance 2 kB T dt / friction.
Summing its diagonal covariance matrix gives the variance of the bead average. -/
theorem center_of_mass_diffusion {N : ℕ} (hN : 0 < N) (kBT friction dt : ℝ) :
    (∑ i : Fin N, ∑ j : Fin N, if i = j then 2 * kBT * dt / friction else 0) /
      (N : ℝ)^2 = 2 * (kBT / (N * friction)) * dt := by
  have hn : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  simp
  ring_nf
  field_simp

/-- Fluctuation-dissipation in one Cartesian coordinate: the variance of the
center-of-mass displacement is twice the diffusion coefficient times elapsed time. -/
theorem center_of_mass_variance {N : ℕ} (hN : 0 < N) {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Fin N → Ω → ℝ)
    (hX : ∀ i, MemLp (X i) 2 μ) (kBT friction dt : ℝ)
    (hnoise : ∀ i j, ProbabilityTheory.covariance (X i) (X j) μ =
      if i = j then 2 * kBT * dt / friction else 0) :
    ProbabilityTheory.variance (fun z => (N : ℝ)⁻¹ * ∑ i, X i z) μ =
      2 * (kBT / (N * friction)) * dt := by
  rw [ProbabilityTheory.variance_const_mul, ProbabilityTheory.variance_fun_sum hX]
  simp_rw [hnoise]
  rw [← center_of_mass_diffusion hN kBT friction dt]
  ring

/-- Gaussian shear stress contains a product of two independent Cartesian mode
correlations. Each normalized coordinate correlation decays at rate 1/tau. -/
def stressModulus (N : ℕ) (weight : ℝ) (tau : ℕ → ℝ) (t : ℝ) :=
  weight * ∑ p ∈ Finset.Ico 1 N, exp (-t / tau p) ^ 2

/-- The mode propagator carries the initial covariance forward. The thermal
increment accumulated after time zero is uncorrelated with initial coordinates. -/
theorem mode_time_correlation {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X0 noise : ℕ → Ω → ℝ) (tau : ℕ → ℝ) (p q : ℕ) (t : ℝ)
    (h0 : Integrable (fun z => X0 p z * X0 q z) μ)
    (hn : Integrable (fun z => noise p z * X0 q z) μ)
    (heq : (∫ z, X0 p z * X0 q z ∂μ) = if p = q then 1 else 0)
    (hf : (∫ z, noise p z * X0 q z ∂μ) = 0) :
    (∫ z, (exp (-t / tau p) * X0 p z + noise p z) * X0 q z ∂μ) =
      if p = q then exp (-t / tau p) else 0 := by
  simp_rw [add_mul, mul_assoc]
  rw [integral_add (h0.const_mul _) hn, integral_const_mul, heq, hf]
  split_ifs <;> simp

/-- Equilibrium shear autocorrelation. The independent Cartesian coordinates
are two copies of the same mode ensemble, with diagonal two-time correlations. -/
theorem shear_autocorrelation {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (N : ℕ) (w t : ℝ) (tau : ℕ → ℝ)
    (X X0 : ℕ → Ω → ℝ)
    (hL : ∀ p q, Integrable (fun z => X p z * X0 q z) μ)
    (hc : ∀ p ∈ Finset.Ico 1 N, ∀ q ∈ Finset.Ico 1 N,
      (∫ z, X p z * X0 q z ∂μ) = if p = q then exp (-t / tau p) else 0) :
    w * (∫ z : Ω × Ω,
      (∑ p ∈ Finset.Ico 1 N, X p z.1 * X p z.2) *
      (∑ q ∈ Finset.Ico 1 N, X0 q z.1 * X0 q z.2) ∂μ.prod μ) =
      stressModulus N w tau t := by
  let S := Finset.Ico 1 N
  let F (p q : ℕ) (z : Ω × Ω) := (X p z.1 * X0 q z.1) * (X p z.2 * X0 q z.2)
  have hi (p q : ℕ) : Integrable (F p q) (μ.prod μ) := (hL p q).mul_prod (hL p q)
  have hprod (z : Ω × Ω) :
      (∑ p ∈ S, X p z.1 * X p z.2) * (∑ q ∈ S, X0 q z.1 * X0 q z.2) =
        ∑ p ∈ S, ∑ q ∈ S, F p q z := by
    rw [Finset.sum_mul]
    simp only [Finset.mul_sum, F]
    apply Finset.sum_congr rfl
    intro p _
    apply Finset.sum_congr rfl
    intro q _
    ring
  unfold stressModulus
  congr 1
  trans ∫ z, ∑ p ∈ S, ∑ q ∈ S, F p q z ∂μ.prod μ
  · exact integral_congr_ae (ae_of_all _ hprod)
  rw [integral_finsetSum _ (fun p _ => integrable_finsetSum _ fun q _ => hi p q)]
  apply Finset.sum_congr rfl
  intro p hp
  rw [integral_finsetSum _ (fun q _ => hi p q)]
  calc
    _ = ∑ q ∈ S, (if p = q then exp (-t / tau p) else 0)^2 := by
      apply Finset.sum_congr rfl
      intro q hq
      unfold F
      rw [integral_prod_mul (fun z => X p z * X0 q z) (fun z => X p z * X0 q z), hc p hp q hq, sq]
    _ = _ := by simp [ite_pow, hp, S]

theorem stress_relaxation_sum (N : ℕ) (w : ℝ) (tau : ℕ → ℝ) (t : ℝ) :
    stressModulus N w tau t = w * ∑ p ∈ Finset.Ico 1 N, exp ((-2 / tau p) * t) := by
  unfold stressModulus
  congr 1
  apply Finset.sum_congr rfl
  intro p _
  rw [sq, ← exp_add]
  congr 1
  ring

theorem viscosity_integral (N : ℕ) (w : ℝ) (tau : ℕ → ℝ)
    (htau : ∀ p ∈ Finset.Ico 1 N, 0 < tau p) :
    ∫ t in Ioi (0 : ℝ), stressModulus N w tau t =
      w * ∑ p ∈ Finset.Ico 1 N, tau p / 2 := by
  simp_rw [stress_relaxation_sum]
  rw [integral_const_mul, integral_finsetSum _ (fun p hp =>
    integrableOn_exp_mul_Ioi (div_neg_of_neg_of_pos (by norm_num) (htau p hp)) 0)]
  congr 1
  apply Finset.sum_congr rfl
  intro p hp
  rw [integral_exp_mul_Ioi (div_neg_of_neg_of_pos (by norm_num) (htau p hp))]
  simp [div_eq_mul_inv]

/-- Scaled compliance of mode p, extended by zero outside the finite spectrum. -/
private def compliance (N p : ℕ) : ℝ :=
  if p ∈ Finset.Ico 1 N then (eigenvalue N p * (N : ℝ)^2)⁻¹ else 0

private lemma compliance_bound (N p : ℕ) : ‖compliance N p‖ ≤ 1 / (p : ℝ)^2 := by
  unfold compliance
  split_ifs with h
  · obtain ⟨hp, hpN⟩ := Finset.mem_Ico.mp h
    have hn : (0 : ℝ) < N := by exact_mod_cast Nat.zero_lt_of_lt hpN
    have hp' : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
    obtain ⟨ha, hb⟩ := angle_bounds (⟨p, hpN⟩ : Fin N)
    have hs := mul_le_sin ha hb.le
    change 2 / π * (waveNumber N p / 2) ≤ sin (waveNumber N p / 2) at hs
    have hid : 2 / π * (waveNumber N p / 2) = (p : ℝ) / N := by
      unfold waveNumber
      field_simp
    rw [hid, div_le_iff₀ hn] at hs
    rw [Real.norm_eq_abs, abs_of_nonneg (by unfold eigenvalue; positivity), ← one_div]
    apply one_div_le_one_div_of_le (sq_pos_of_pos hp')
    unfold eigenvalue
    nlinarith [sq_le_sq' (by linarith : -(sin (waveNumber N p / 2) * N) ≤ (p:ℝ)) hs,
      sq_nonneg (sin (waveNumber N p / 2) * N)]
  · simp only [norm_zero]
    positivity

private lemma compliance_limit (p : ℕ) : Tendsto (fun N => compliance N p) atTop
    (𝓝 ((1 / π^2) * (1 / (p : ℝ)^2))) := by
  by_cases hp : p = 0
  · simp [hp, compliance]
  have hp' : 0 < (p : ℝ) := by positivity
  have h := (scaled_eigenvalue_limit p).inv₀ (by positivity)
  rw [show (1 / π^2) * (1 / (p : ℝ)^2) = ((p * π)^2)⁻¹ by ring]
  apply h.congr'
  filter_upwards [eventually_gt_atTop p] with N hN
  simp [compliance, Nat.one_le_iff_ne_zero.mpr hp, hN]

/-- Discrete-chain spectral sum: the limit 1/6 follows from the Basel sum,
with a uniform bound from the sine chord on [0, pi/2]. -/
theorem inverse_spectrum_limit :
    Tendsto (fun N : ℕ => ∑ p ∈ Finset.Ico 1 N, (eigenvalue N p * (N : ℝ)^2)⁻¹)
      atTop (𝓝 (1/6 : ℝ)) := by
  have hl := tendsto_tsum_of_dominated_convergence hasSum_zeta_two.summable
    compliance_limit (Eventually.of_forall compliance_bound)
  have hb := (hasSum_zeta_two.mul_left (1 / π^2)).tsum_eq
  rw [hb, show (1 / π^2) * (π^2 / 6) = 1 / 6 by field_simp] at hl
  apply hl.congr
  intro N
  rw [tsum_eq_sum (s := Finset.Ico 1 N) (fun p hp => by simp [compliance, hp])]
  exact Finset.sum_congr rfl fun p hp => by simp [compliance, hp]

/-- At fixed bead density, the mode weight is the intensive thermal stress scale
divided by N. The actual discrete finite-chain viscosity is asymptotically linear. -/
theorem viscosity_per_bead_limit (thermalStress : ℝ) {k friction : ℝ}
    (hk : 0 < k) (hf : 0 < friction) :
    Tendsto (fun N : ℕ =>
      (∫ t in Ioi (0:ℝ), stressModulus N (thermalStress / N) (relaxationTime k friction N) t) / N)
      atTop (𝓝 (thermalStress * friction / (12 * k))) := by
  have h := inverse_spectrum_limit.const_mul (thermalStress * friction / (2*k))
  rw [show thermalStress * friction / (2*k) * (1/6) = thermalStress * friction / (12*k) by ring] at h
  apply h.congr
  intro N
  have ht (p : ℕ) (hp : p ∈ Finset.Ico 1 N) : 0 < relaxationTime k friction N p :=
    div_pos hf (mul_pos hk (eigenvalue_pos (Finset.mem_Ico.mp hp).1 (Finset.mem_Ico.mp hp).2))
  rw [viscosity_integral _ _ _ ht, Finset.mul_sum, Finset.mul_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro p _
  unfold relaxationTime
  ring

/-- Maxwell weights use the *stress* relaxation time (half the coordinate time). -/
def storageKernel (x : ℝ) := x^2 / (1 + x^2)
def lossKernel (x : ℝ) := x / (1 + x^2)

/-- Complex modulus from the one-sided Fourier transform of a relaxing shear
mode. Its real and imaginary parts determine the storage and loss kernels. -/
theorem maxwell_transform (omega : ℝ) {s : ℝ} (hs : 0 < s) :
    (Complex.I * omega) *
      (∫ t : ℝ in Ioi 0, Complex.exp (((-s⁻¹ : ℝ) - Complex.I * omega) * t)) =
    (storageKernel (omega * s) : ℂ) + Complex.I * (lossKernel (omega * s) : ℂ) := by
  let a : ℂ := (-s⁻¹ : ℝ) - Complex.I * omega
  have ha : a.re < 0 := by simp [a, hs]
  rw [integral_exp_mul_complex_Ioi ha]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  have hne : a ≠ 0 := fun h => by simp [h] at ha
  change Complex.I * omega * (-1 / a) = _
  rw [mul_div_assoc', div_eq_iff hne]
  apply Complex.ext <;>
    simp [a, Complex.mul_re, Complex.mul_im] <;>
    unfold storageKernel lossKernel <;> field_simp <;> ring

def dynamicModulus (kernel : ℝ → ℝ) (N : ℕ) (w : ℝ) (s : ℕ → ℝ) (omega : ℝ) :=
  w * ∑ p ∈ Finset.Ico 1 N, kernel (omega * s p)

private lemma terminal_limit (d : ℕ) (N : ℕ) (w : ℝ) (s : ℕ → ℝ) :
    Tendsto (fun x => dynamicModulus (fun z => z^d / (1 + z^2)) N w s x / x^d)
      (𝓝[≠] 0) (𝓝 (w * ∑ p ∈ Finset.Ico 1 N, (s p)^d)) := by
  have h (p : ℕ) : Tendsto (fun x : ℝ => (s p)^d / (1 + (x * s p)^2))
      (𝓝[≠] 0) (𝓝 ((s p)^d)) := by
    have hc : ContinuousAt (fun x : ℝ => (s p)^d / (1 + (x * s p)^2)) 0 := by
      fun_prop (disch := norm_num)
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  apply ((tendsto_finsetSum _ (fun p _ => h p)).const_mul w).congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx' : x ≠ 0 := hx
  unfold dynamicModulus
  rw [mul_div_assoc, Finset.sum_div]
  congr 1
  apply Finset.sum_congr rfl
  intro p _
  field_simp
  simp [mul_pow, mul_comm]

theorem storage_terminal (N : ℕ) (w : ℝ) (s : ℕ → ℝ) :
    Tendsto (fun x => dynamicModulus storageKernel N w s x / x^2)
      (𝓝[≠] 0) (𝓝 (w * ∑ p ∈ Finset.Ico 1 N, (s p)^2)) := terminal_limit 2 N w s

theorem loss_terminal (N : ℕ) (w : ℝ) (s : ℕ → ℝ) :
    Tendsto (fun x => dynamicModulus lossKernel N w s x / x)
      (𝓝[≠] 0) (𝓝 (w * ∑ p ∈ Finset.Ico 1 N, s p)) := by
  unfold lossKernel
  simpa using terminal_limit 1 N w s

/-- For the discrete Rouse spectrum the terminal loss slope equals the viscosity
computed from stress relaxation. Both leading coefficients are positive. -/
theorem discrete_terminal_moduli {N : ℕ} (hN : 1 < N) {w k friction : ℝ}
    (hw : 0 < w) (hk : 0 < k) (hf : 0 < friction) :
    let tau := relaxationTime k friction N
    let s := fun p => tau p / 2
    let eta := ∫ t in Ioi (0 : ℝ), stressModulus N w tau t
    let c := w * ∑ p ∈ Finset.Ico 1 N, (s p)^2
    0 < c ∧ 0 < eta ∧
      Tendsto (fun x => dynamicModulus storageKernel N w s x / x^2) (𝓝[≠] 0) (𝓝 c) ∧
      Tendsto (fun x => dynamicModulus lossKernel N w s x / x) (𝓝[≠] 0) (𝓝 eta) := by
  dsimp only
  have ht (p : ℕ) (hp : p ∈ Finset.Ico 1 N) : 0 < relaxationTime k friction N p :=
    div_pos hf (mul_pos hk (eigenvalue_pos (Finset.mem_Ico.mp hp).1 (Finset.mem_Ico.mp hp).2))
  rw [viscosity_integral _ _ _ ht]
  have hne : (Finset.Ico 1 N).Nonempty := ⟨1, Finset.mem_Ico.mpr ⟨le_rfl, hN⟩⟩
  refine ⟨mul_pos hw (Finset.sum_pos (fun p hp => ?_) hne),
    mul_pos hw (Finset.sum_pos (fun p hp => ?_) hne), storage_terminal .., loss_terminal ..⟩
  · exact sq_pos_of_pos (div_pos (ht p hp) zero_lt_two)
  · exact div_pos (ht p hp) zero_lt_two

private def quarticStorage (x : ℝ) := 1 / (1 + x^4)
private def quarticLoss (x : ℝ) := x^2 / (1 + x^4)

private lemma quartic_swap :
    ∫ x in Ioi 0, quarticLoss x = ∫ x in Ioi 0, quarticStorage x := by
  rw [← integral_comp_rpow_Ioi quarticStorage (p := -1) (by norm_num)]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  have hx' : 0 < x := hx
  norm_num [quarticLoss, quarticStorage, rpow_neg_one, show (-1:ℝ) - 1 = -(2:ℝ) by norm_num,
    rpow_neg hx'.le, rpow_two, smul_eq_mul]
  field_simp
  ring

private def quarticPrimitive (x : ℝ) :=
  (arctan (√2 * x + 1) + arctan (√2 * x - 1)) / √2

private lemma quartic_deriv (x : ℝ) :
    HasDerivAt quarticPrimitive (quarticStorage x + quarticLoss x) x := by
  have h := (hasDerivAt_id x).const_mul (√2)
  have hd := (((h.add_const 1).arctan).add ((h.sub_const 1).arctan)).div_const (√2)
  apply hd.congr_deriv
  simp only [id_eq, mul_one, quarticStorage, quarticLoss]
  have hs := Real.sq_sqrt (show 0 ≤ (2:ℝ) by norm_num)
  have hs4 : (√2 : ℝ)^4 = 4 := by rw [show (4:ℕ) = 2*2 by decide, pow_mul, hs]; norm_num
  field_simp
  ring_nf
  norm_num [hs4, hs]
  ring

private lemma quartic_sum :
    ∫ x in Ioi 0, (quarticStorage x + quarticLoss x) = π / √2 := by
  have hs : (0:ℝ) < √2 := by positivity
  have hlin : Tendsto (fun x : ℝ => √2 * x) atTop atTop :=
    tendsto_id.const_mul_atTop hs
  have ha := tendsto_nhds_of_tendsto_nhdsWithin tendsto_arctan_atTop
  have hl : Tendsto quarticPrimitive atTop (𝓝 ((π/2 + π/2) / √2)) := by
    unfold quarticPrimitive
    simpa [Function.comp_def, sub_eq_add_neg] using
      ((ha.comp (tendsto_atTop_add_const_right _ 1 hlin)).add
        (ha.comp (tendsto_atTop_add_const_right _ (-1) hlin))).div_const (√2)
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' (fun x _ => quartic_deriv x)
    (fun x _ => by unfold quarticStorage quarticLoss; positivity) hl]
  simp [quarticPrimitive]

theorem quartic_integrals :
    (∫ x : ℝ in Ioi 0, 1 / (1+x^4)) = π / (2 * √2) ∧
    (∫ x : ℝ in Ioi 0, x^2 / (1+x^4)) = π / (2 * √2) := by
  have hi := Integrable.of_integral_ne_zero (show (∫ x in Ioi 0,
    (quarticStorage x + quarticLoss x)) ≠ 0 by rw [quartic_sum]; positivity)
  have hS : IntegrableOn quarticStorage (Ioi 0) := hi.mono'
    (by
      apply Continuous.aestronglyMeasurable
      unfold quarticStorage
      fun_prop (disch := intro x; positivity))
    (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ quarticStorage x by unfold quarticStorage; positivity)]
      have : 0 ≤ quarticLoss x := by unfold quarticLoss; positivity
      linarith)
  have hL : IntegrableOn quarticLoss (Ioi 0) := hi.mono'
    (by
      apply Continuous.aestronglyMeasurable
      unfold quarticLoss
      fun_prop (disch := intro x; positivity))
    (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ quarticLoss x by unfold quarticLoss; positivity)]
      have : 0 ≤ quarticStorage x := by unfold quarticStorage; positivity
      linarith)
  have h := quartic_sum
  rw [integral_add hS hL, quartic_swap] at h
  change (∫ x in Ioi 0, quarticStorage x) = _ ∧ (∫ x in Ioi 0, quarticLoss x) = _
  rw [quartic_swap, and_self]
  linarith [show π / (2 * √2) = (π / √2) / 2 by ring]

/-- Exact continuum integral for the two Maxwell kernels at positive frequency.
Here sR is the longest continuum *stress* time. The mode coordinate p is real. -/
theorem continuum_dynamic_moduli {omega sR : ℝ} (hw : 0 < omega) (hs : 0 < sR) :
    (∫ p in Ioi (0:ℝ), storageKernel (omega * (sR / p^2))) =
        √omega * √sR * (π / (2 * √2)) ∧
    (∫ p in Ioi (0:ℝ), lossKernel (omega * (sR / p^2))) =
        √omega * √sR * (π / (2 * √2)) := by
  let b := √(omega * sR)
  have hb : 0 < b := sqrt_pos.mpr (mul_pos hw hs)
  have hb2 : b^2 = omega * sR := sq_sqrt (mul_pos hw hs).le
  have scale (K F : ℝ → ℝ) (he : ∀ x > 0, K (omega * (sR / x^2)) = F (b⁻¹ * x))
      (hi : ∫ x in Ioi 0, F x = π / (2 * √2)) :
      ∫ x in Ioi 0, K (omega * (sR / x^2)) = √omega * √sR * (π / (2 * √2)) := by
    have eqn : (∫ x in Ioi 0, K (omega * (sR / x^2))) = ∫ x in Ioi 0, F (b⁻¹ * x) :=
      setIntegral_congr_fun measurableSet_Ioi he
    rw [eqn, integral_comp_mul_left_Ioi F 0 (inv_pos.mpr hb)]
    simp [hi, b, sqrt_mul hw.le]
  constructor
  · apply scale _ quarticStorage _ quartic_integrals.1
    intro x hx
    unfold storageKernel quarticStorage
    rw [← mul_div_assoc, ← hb2]
    field_simp
    ring
  · apply scale _ quarticLoss _ quartic_integrals.2
    intro x hx
    unfold lossKernel quarticLoss
    rw [← mul_div_assoc, ← hb2]
    field_simp
    ring

end
end ChemPaperLib.PolymerAndSoftMatter.RouseDynamics
