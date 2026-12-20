import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Probability.Distributions.Gaussian.Real
import Chemlib.StatisticalMechanics.BrownianLangevin

/-! # One-dimensional Fokker–Planck diffusion

The second jump moment includes the factor of two: the diffusion coefficient in the
backward generator is one half of the infinitesimal variance. The forward/backward
pairing is on the real line, with explicit boundary terms. The first-passage problem
has a reflecting left endpoint and an absorbing right endpoint.

Reference: H. Risken, *The Fokker–Planck Equation*, 2nd ed., Ch. 4.
-/

namespace FormalChem.StatisticalMechanics.FokkerPlanck

open Chemlib.StatisticalMechanics
open Real Filter Set MeasureTheory ProbabilityTheory
open scoped Topology NNReal
noncomputable section

def current (A B p : ℝ → ℝ) (x : ℝ) := A x * p x - deriv (B * p) x

def forward (A B p : ℝ → ℝ) (x : ℝ) :=
  -deriv (A * p) x + deriv (deriv (B * p)) x

def backward (A B f : ℝ → ℝ) (x : ℝ) :=
  A x * deriv f x + B x * deriv (deriv f) x

theorem current_derivative {A B p : ℝ → ℝ} {x : ℝ}
    (hA : DifferentiableAt ℝ (A * p) x) (hB : DifferentiableAt ℝ (deriv (B * p)) x) :
    HasDerivAt (current A B p) (-forward A B p x) x := by
  convert hA.hasDerivAt.sub hB.hasDerivAt using 1
  · rfl
  · unfold forward
    ring

theorem forward_eq_neg_deriv_current {A B p : ℝ → ℝ} {x : ℝ}
    (hA : DifferentiableAt ℝ (A * p) x) (hB : DifferentiableAt ℝ (deriv (B * p)) x) :
    forward A B p x = -deriv (current A B p) x := by rw [(current_derivative hA hB).deriv, neg_neg]

/-- Green's identity. The boundary concomitant is the sum of the test function
times the probability current and its derivative times the diffusion-weighted density. -/
theorem forward_backward_adjoint {A B p f : ℝ → ℝ}
    (hA : Differentiable ℝ (A * p)) (hB : Differentiable ℝ (B * p))
    (hB' : Differentiable ℝ (deriv (B * p))) (hf : Differentiable ℝ f)
    (hf' : Differentiable ℝ (deriv f))
    (hl : Integrable (fun x => f x * forward A B p x))
    (hr : Integrable (fun x => p x * backward A B f x))
    (lo : Tendsto (fun x => f x * current A B p x + deriv f x * (B * p) x) atBot (𝓝 0))
    (hi : Tendsto (fun x => f x * current A B p x + deriv f x * (B * p) x) atTop (𝓝 0)) :
    (∫ x, f x * forward A B p x) = ∫ x, p x * backward A B f x := by
  have hd (x : ℝ) := (((hf x).hasDerivAt.mul (current_derivative (hA x) (hB' x))).add
    ((hf' x).hasDerivAt.mul (hB x).hasDerivAt))
  have he (x : ℝ) : HasDerivAt (fun y => f y * current A B p y + deriv f y * (B * p) y)
      (p x * backward A B f x - f x * forward A B p x) x := by
    convert hd x using 1
    simp only [current, backward, Pi.mul_apply]
    ring
  have h := integral_of_hasDerivAt_of_tendsto he (hr.sub hl) lo hi
  rw [integral_sub hr hl] at h
  linarith

/-- Differentiating mass under the integral and evaluating the flux at both infinities. -/
theorem probability_conservation {p : ℝ → ℝ → ℝ} {A B g : ℝ → ℝ} {t : ℝ} {s : Set ℝ}
    (hs : s ∈ 𝓝 t) (hm : ∀ᶠ u in 𝓝 t, AEStronglyMeasurable (p u) volume)
    (hp : Integrable (p t)) (hm' : AEStronglyMeasurable (forward A B (p t)) volume)
    (hg : Integrable g) (hbound : ∀ᵐ x, ∀ u ∈ s, ‖forward A B (p u) x‖ ≤ g x)
    (hpde : ∀ᵐ x, ∀ u ∈ s, HasDerivAt (fun v => p v x) (forward A B (p u) x) u)
    (hA : Differentiable ℝ (A * p t)) (hB : Differentiable ℝ (deriv (B * p t)))
    (lo : Tendsto (current A B (p t)) atBot (𝓝 0))
    (hi : Tendsto (current A B (p t)) atTop (𝓝 0)) :
    HasDerivAt (fun u => ∫ x, p u x) 0 t := by
  obtain ⟨hint, hdt⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := p) (F' := fun u => forward A B (p u)) (bound := g) hs hm hp hm'
    hbound hg hpde
  have hz := integral_of_hasDerivAt_of_tendsto (fun x => current_derivative (hA x) (hB x))
    hint.neg lo hi
  rw [integral_neg] at hz
  rwa [show (∫ x, forward A B (p t) x) = 0 by linarith] at hdt

/-! ## Short-time transition law and the weak forward equation -/

private def quadraticTaylor (f : ℝ → ℝ) (x y : ℝ) :=
  f x + deriv f x * (y-x) + (deriv (deriv f) x / 2) * (y-x)^2

/-- Lagrange's remainder uniformly controls the unexpanded part of the transition integral. -/
private theorem taylor_error_bound {f : ℝ → ℝ} (hf : ContDiff ℝ 3 f) {C : ℝ}
    (hC : ∀ u, |iteratedDeriv 3 f u| ≤ C) (x y : ℝ) :
    |f y - quadraticTaylor f x y| ≤ C / 6 * |y-x|^3 := by
  by_cases hxy : x = y
  · subst y
    simp [quadraticTaylor]
  obtain ⟨u, _, he⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 2) hxy hf.contDiffOn
  have hw (n : ℕ) (hn : n ≤ 3) :
      iteratedDerivWithin n f (uIcc x y) x = iteratedDeriv n f x :=
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hxy)
      ((hf.of_le (by exact_mod_cast hn)).contDiffAt) left_mem_uIcc
  have ht : taylorWithinEval f 2 (uIcc x y) x y = quadraticTaylor f x y := by
    rw [show 2 = 1+1 by rfl, taylorWithinEval_succ, show 1 = 0+1 by rfl, taylorWithinEval_succ]
    norm_num [hw, quadraticTaylor, iteratedDeriv_succ, iteratedDeriv_zero, smul_eq_mul,
      Nat.factorial]
    ring
  rw [← ht, he, abs_div, abs_mul, abs_pow]
  norm_num [Nat.factorial]
  nlinarith only [mul_le_mul_of_nonneg_right (hC u) (pow_nonneg (abs_nonneg (y-x)) 3)]

/-- Short-time Chapman–Kolmogorov expectation at a fixed starting point. The transition
law at lag h is K h (in density notation, W(y | x,h) dy). A vanishing scaled third
absolute jump moment controls the entire remainder, without summing a formal series. -/
theorem kramers_moyal_truncation {K : ℝ → Measure ℝ} {A B f : ℝ → ℝ} {x C : ℝ}
    (hprob : ∀ h > 0, IsProbabilityMeasure (K h))
    (hf : ContDiff ℝ 3 f) (hC : ∀ u, |iteratedDeriv 3 f u| ≤ C)
    (hi1 : ∀ h > 0, Integrable (fun y => y-x) (K h))
    (hi2 : ∀ h > 0, Integrable (fun y => (y-x)^2) (K h))
    (hi3 : ∀ h > 0, Integrable (fun y => |y-x|^3) (K h))
    (h1 : Tendsto (fun h => (∫ y, y-x ∂K h) / h) (𝓝[>] 0) (𝓝 (A x)))
    (h2 : Tendsto (fun h => (∫ y, (y-x)^2 ∂K h) / (2*h)) (𝓝[>] 0) (𝓝 (B x)))
    (h3 : Tendsto (fun h => (∫ y, |y-x|^3 ∂K h) / h) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun h => ((∫ y, f y ∂K h) - f x) / h) (𝓝[>] 0) (𝓝 (backward A B f x)) := by
  let R := fun y => f y - quadraticTaylor f x y
  have hbound (y : ℝ) : ‖R y‖ ≤ C/6 * |y-x|^3 := taylor_error_bound hf hC x y
  have hr : Tendsto (fun h => (∫ y, R y ∂K h) / h) (𝓝[>] 0) (𝓝 0) := by
    apply squeeze_zero_norm' (a := fun h => (C/6) * ((∫ y, |y-x|^3 ∂K h) / h))
    · filter_upwards [self_mem_nhdsWithin] with h hh
      have hp : 0 < h := hh
      rw [Real.norm_eq_abs, abs_div, abs_of_pos hp, ← mul_div_assoc]
      apply div_le_div_of_nonneg_right _ hp.le
      rw [← integral_const_mul]
      exact norm_integral_le_of_norm_le ((hi3 h hp).const_mul _) (ae_of_all _ hbound)
    · simpa only [mul_zero] using h3.const_mul (C/6)
  have hlim := ((h1.mul_const (deriv f x)).add (h2.mul_const (deriv (deriv f) x))).add hr
  rw [add_zero] at hlim
  apply hlim.congr'
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hp : 0 < h := hh
  have := hprob h hp
  have hiR : Integrable R (K h) := ((hi3 h hp).const_mul (C/6)).mono'
    ((hf.continuous.sub (by unfold quadraticTaylor; fun_prop)).aestronglyMeasurable)
    (ae_of_all _ hbound)
  have hiL := (hi1 h hp).const_mul (deriv f x)
  have hiQ := (hi2 h hp).const_mul (deriv (deriv f) x / 2)
  have he : f = fun y => (f x + deriv f x * (y-x) + (deriv (deriv f) x / 2)*(y-x)^2) + R y := by
    funext y
    simp [R, quadraticTaylor]
  have hi := congrArg (fun g : ℝ → ℝ => ∫ y, g y ∂K h) he
  have hi0 := integrable_const (μ := K h) (f x)
  have hi01 : Integrable (fun y => f x + deriv f x * (y-x)) (K h) := hi0.add hiL
  have hi012 : Integrable (quadraticTaylor f x) (K h) := hi01.add hiQ
  change (∫ y, f y ∂K h) = ∫ y, quadraticTaylor f x y + R y ∂K h at hi
  rw [integral_add hi012 hiR] at hi
  unfold quadraticTaylor at hi
  rw [integral_add hi01 hiQ, integral_add hi0 hiL,
    integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul] at hi
  rw [hi]
  ring

/-- With a finite second infinitesimal moment it suffices that the fourth jump moment
is little-o of the time step. Cauchy–Schwarz then controls the third absolute moment.
In particular this applies when all higher infinitesimal moments vanish. -/
theorem kramers_moyal_of_fourth_moment {K : ℝ → Measure ℝ} {A B f : ℝ → ℝ} {x C : ℝ}
    (hprob : ∀ h > 0, IsProbabilityMeasure (K h))
    (hf : ContDiff ℝ 3 f) (hC : ∀ u, |iteratedDeriv 3 f u| ≤ C)
    (hi2 : ∀ h > 0, Integrable (fun y => (y-x)^2) (K h))
    (hi4 : ∀ h > 0, Integrable (fun y => (y-x)^4) (K h))
    (h1 : Tendsto (fun h => (∫ y, y-x ∂K h) / h) (𝓝[>] 0) (𝓝 (A x)))
    (h2 : Tendsto (fun h => (∫ y, (y-x)^2 ∂K h) / (2*h)) (𝓝[>] 0) (𝓝 (B x)))
    (h4 : Tendsto (fun h => (∫ y, (y-x)^4 ∂K h) / h) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun h => ((∫ y, f y ∂K h) - f x) / h) (𝓝[>] 0) (𝓝 (backward A B f x)) := by
  have hl (h : ℝ) (hh : 0 < h) : MemLp (fun y => y-x) 2 (K h) :=
    (memLp_two_iff_integrable_sq (by fun_prop)).mpr (hi2 h hh)
  have hq (h : ℝ) (hh : 0 < h) : MemLp (fun y => (y-x)^2) 2 (K h) := by
    apply (memLp_two_iff_integrable_sq (by fun_prop)).mpr
    simpa only [← pow_mul] using hi4 h hh
  have hcube (y : ℝ) : |y-x|^3 = |y-x| * (y-x)^2 := by
    rw [pow_succ, sq_abs, mul_comm]
  refine kramers_moyal_truncation hprob hf hC ?_ hi2 ?_ h1 h2 ?_
  · intro h hh
    have := hprob h hh
    exact (hl h hh).integrable (by norm_num)
  · intro h hh
    simpa only [hcube, Pi.mul_def, Real.norm_eq_abs] using (hl h hh).norm.integrable_mul (hq h hh)
  · have h2' : Tendsto (fun h => (∫ y, (y-x)^2 ∂K h) / h) (𝓝[>] 0) (𝓝 (B x * 2)) := by
      apply (h2.mul_const 2).congr
      intro h
      ring
    apply squeeze_zero_norm' (a := fun h => sqrt ((∫ y, (y-x)^2 ∂K h) / h) *
      sqrt ((∫ y, (y-x)^4 ∂K h) / h))
    · filter_upwards [self_mem_nhdsWithin] with h hh
      have hp : 0 < h := hh
      have hCS := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
        (by simpa using hl h hp) (by simpa using hq h hp)
      simp only [Real.norm_eq_abs, abs_pow, Real.rpow_two, sq_abs,
        ← sqrt_eq_rpow, ← pow_mul] at hCS
      rw [Real.norm_of_nonneg (div_nonneg (integral_nonneg (fun y => pow_nonneg (abs_nonneg _) _))
        hp.le), sqrt_div' _ hp.le, sqrt_div' _ hp.le, div_mul_div_comm, ← sq, sq_sqrt hp.le]
      apply div_le_div_of_nonneg_right _ hp.le
      simpa only [hcube] using hCS
    · simpa only [sqrt_zero, mul_zero] using h2'.sqrt.mul h4.sqrt

/-- Weak forward equation from the Chapman–Kolmogorov update. Here P h x is the
one-step conditional expectation of the fixed observable f starting at x. Its local
limit is given by `kramers_moyal_of_fourth_moment`. The dominating function justifies
averaging that limit against the initial density before applying Green's identity. -/
theorem chapman_kolmogorov_forward {A B f p bound : ℝ → ℝ} {P next : ℝ → ℝ → ℝ}
    (hCK : ∀ᶠ h in 𝓝[>] 0, (∫ x, next h x * f x) = ∫ x, p x * P h x)
    (hgen : ∀ᵐ x, Tendsto (fun h => (P h x - f x) / h) (𝓝[>] 0) (𝓝 (backward A B f x)))
    (hi : Integrable (fun x => p x * f x))
    (hstep : ∀ᶠ h in 𝓝[>] 0, Integrable (fun x => p x * P h x))
    (hbound : ∀ᶠ h in 𝓝[>] 0, ∀ᵐ x, ‖(p x * P h x - p x * f x) / h‖ ≤ bound x)
    (hb : Integrable bound) (hA : Differentiable ℝ (A * p)) (hB : Differentiable ℝ (B * p))
    (hB' : Differentiable ℝ (deriv (B * p))) (hf : Differentiable ℝ f)
    (hf' : Differentiable ℝ (deriv f)) (hl : Integrable (fun x => f x * forward A B p x))
    (hr : Integrable (fun x => p x * backward A B f x))
    (lo : Tendsto (fun x => f x * current A B p x + deriv f x * (B * p) x) atBot (𝓝 0))
    (ht : Tendsto (fun x => f x * current A B p x + deriv f x * (B * p) x) atTop (𝓝 0)) :
    Tendsto (fun h => ((∫ x, next h x * f x) - ∫ x, p x * f x) / h) (𝓝[>] 0)
      (𝓝 (∫ x, f x * forward A B p x)) := by
  rw [forward_backward_adjoint hA hB hB' hf hf' hl hr lo ht]
  have h := tendsto_integral_filter_of_dominated_convergence
    (F := fun h x => (p x * P h x - p x * f x) / h) (f := fun x => p x * backward A B f x)
    bound (hstep.mono fun h hh => ((hh.sub hi).div_const h).aestronglyMeasurable) hbound hb
    (hgen.mono fun x hx => by
      simpa only [← mul_div_assoc, mul_sub_left_distrib] using (hx.const_mul (p x)))
  apply h.congr'
  filter_upwards [hCK, hstep] with h hupdate hint
  rw [hupdate, integral_div, integral_sub hint hi]

/-! ## Zero-current equilibrium and Ornstein–Uhlenbeck transition kernel -/

/-- Unnormalized positive Gibbs weight for drift equal to the negative potential gradient. -/
def gibbs (U : ℝ → ℝ) (D x : ℝ) := exp (-U x / D)

private theorem gibbs_derivative {U : ℝ → ℝ} {D x : ℝ} (hU : DifferentiableAt ℝ U x) :
    HasDerivAt (gibbs U D) ((-deriv U x / D) * gibbs U D x) x := by
  unfold gibbs
  simpa only [Pi.neg_apply, mul_comm] using (hU.hasDerivAt.neg.div_const D).exp

private theorem current_const {A p : ℝ → ℝ} {D x : ℝ} (hp : DifferentiableAt ℝ p x) :
    current A (fun _ => D) p x = A x * p x - D * deriv p x := by
  exact congrArg (fun z => A x * p x - z) (hp.hasDerivAt.const_mul D).deriv

theorem gibbs_zero_current {U : ℝ → ℝ} {D : ℝ} (hD : 0 < D)
    (hU : Differentiable ℝ U) (c x : ℝ) :
    current (fun y => -deriv U y) (fun _ => D) (fun y => c * gibbs U D y) x = 0 := by
  have h := (gibbs_derivative (D := D) (hU x)).const_mul c
  rw [current_const h.differentiableAt, h.deriv]
  field_simp
  ring

/-- A zero current solves the classical forward equation where the drift-weighted
density has a derivative and the diffusion-weighted density has two derivatives. -/
theorem zero_current_stationary {A B p : ℝ → ℝ} (h : ∀ x, current A B p x = 0) (x : ℝ)
    (hA : DifferentiableAt ℝ (A * p) x) (_hB : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (B * p) y)
    (hB' : DifferentiableAt ℝ (deriv (B * p)) x) :
    forward A B p x = 0 := by
  rw [forward_eq_neg_deriv_current hA hB', show current A B p = fun _ => 0 from funext h]
  simp

/-- Dividing by the strictly positive Gibbs weight gives a function with zero derivative. -/
theorem zero_current_iff_gibbs {U p : ℝ → ℝ} {D : ℝ} (hD : 0 < D)
    (hU : Differentiable ℝ U) (hp : Differentiable ℝ p) :
    (∀ x, current (fun y => -deriv U y) (fun _ => D) p x = 0) ↔
      ∃ c : ℝ, ∀ x, p x = c * gibbs U D x := by
  constructor
  · intro h
    have hd (x : ℝ) : HasDerivAt (fun y => p y / gibbs U D y) 0 x := by
      have hx := h x
      rw [current_const (hp x)] at hx
      convert (hp x).hasDerivAt.div (gibbs_derivative (hU x)) (exp_pos _).ne' using 1
      apply Eq.symm
      apply div_eq_zero_iff.mpr
      left
      field_simp
      grind
    refine ⟨p 0 / gibbs U D 0, fun x => (div_eq_iff (exp_pos _).ne').mp ?_⟩
    exact is_const_of_deriv_eq_zero (fun y => (hd y).differentiableAt) (fun y => (hd y).deriv) x 0
  · rintro ⟨c, hc⟩
    rw [funext hc]
    exact gibbs_zero_current hD hU c

/-- Unit mass fixes the proportionality constant, including the partition function. -/
theorem normalized_gibbs_unique {U p : ℝ → ℝ} {D : ℝ} (hD : 0 < D)
    (hU : Differentiable ℝ U) (hp : Differentiable ℝ p)
    (hj : ∀ x, current (fun y => -deriv U y) (fun _ => D) p x = 0)
    (hm : (∫ x, p x) = 1) (x : ℝ) : p x = (∫ y, gibbs U D y)⁻¹ * gibbs U D x := by
  obtain ⟨c, hc⟩ := (zero_current_iff_gibbs hD hU hp).mp hj
  rw [funext hc, integral_const_mul] at hm
  rw [hc x, eq_inv_of_mul_eq_one_left hm]

/-- A twice continuously differentiable potential with positive partition function
yields a normalized classical stationary density. -/
theorem normalized_gibbs_stationary {U : ℝ → ℝ} {D : ℝ} (hD : 0 < D)
    (hU : ContDiff ℝ 2 U) (hZ : 0 < ∫ y, gibbs U D y) :
    let p := fun x => (∫ y, gibbs U D y)⁻¹ * gibbs U D x
    (∫ x, p x) = 1 ∧ ∀ x, forward (fun y => -deriv U y) (fun _ => D) p x = 0 := by
  dsimp only
  refine ⟨by rw [integral_const_mul, inv_mul_cancel₀ hZ.ne'], fun x => ?_⟩
  have hp : ContDiff ℝ 2 (fun y => (∫ z, gibbs U D z)⁻¹ * gibbs U D y) := by
    unfold gibbs
    fun_prop
  have hU' := hU.differentiable (by decide)
  have hBp := hp.const_smul D
  apply zero_current_stationary (gibbs_zero_current hD hU' _) x
  · exact (hU.differentiable_deriv_two x).neg.mul (hp.differentiable (by decide) x)
  · exact Eventually.of_forall (hBp.differentiable (by decide))
  · exact hBp.differentiable_deriv_two x

/-- Gaussian density in real-valued mean and variance coordinates, used at positive variance. -/
def gaussian (m v x : ℝ) := (sqrt (2 * π * v))⁻¹ * exp (-(x-m)^2 / (2*v))

private theorem gaussian_derivative {m v z : ℝ → ℝ} {dm dv dz t : ℝ}
    (hm : HasDerivAt m dm t) (hv : HasDerivAt v dv t) (hz : HasDerivAt z dz t)
    (hp : 0 < v t) :
    HasDerivAt (fun u => gaussian (m u) (v u) (z u))
      (gaussian (m t) (v t) (z t) * (-(dv / (2*v t)) -
        (z t-m t)*(dz-dm)/v t + (z t-m t)^2*dv/(2*(v t)^2))) t := by
  have hpos : 0 < 2 * π * v t := by positivity
  have hs := ((hv.const_mul (2*π)).sqrt hpos.ne').inv (sqrt_pos.mpr hpos).ne'
  have hn : HasDerivAt (fun u => (sqrt (2*π*v u))⁻¹)
      ((sqrt (2*π*v t))⁻¹ * (-(dv / (2*v t)))) t := by
    convert hs using 1
    field_simp [(sqrt_pos.mpr hpos).ne', hp.ne']
    rw [sq_sqrt hpos.le]
  have he := ((((hz.sub hm).pow 2).neg.div (hv.const_mul 2) (by dsimp; positivity)).exp)
  convert hn.mul he using 1
  · rfl
  dsimp only [gaussian, Pi.neg_apply, Pi.div_apply, Pi.sub_apply, Pi.pow_apply]
  field_simp [hp.ne', (sqrt_pos.mpr hpos).ne']
  ring

private theorem gaussian_space (m v x : ℝ) (hv : 0 < v) :
    HasDerivAt (gaussian m v) (gaussian m v x * (-(x-m)/v)) x := by
  convert gaussian_derivative (hasDerivAt_const x m) (hasDerivAt_const x v) (hasDerivAt_id x) hv
    using 1
  · rfl
  · simp only [id_eq]
    ring

private theorem ou_forward_gaussian (m v mu rate D x : ℝ) (hv : 0 < v) :
    forward (fun y => -rate * (y-mu)) (fun _ => D) (gaussian m v) x =
      gaussian m v x * (rate - rate*(x-mu)*(x-m)/v +
        D * ((x-m)^2/v^2 - 1/v)) := by
  have hA := (((hasDerivAt_id x).sub_const mu).const_mul (-rate)).mul (gaussian_space m v x hv)
  have hB (y : ℝ) : deriv ((fun _ => D) * gaussian m v) y =
      D * (gaussian m v y * (-(y-m)/v)) := ((gaussian_space m v y hv).const_mul D).deriv
  have hB' := (((gaussian_space m v x hv).mul
    (((hasDerivAt_id x).sub_const m).neg.div_const v)).const_mul D).deriv
  unfold forward
  rw [funext hB]
  change -deriv ((fun y => -rate * (y-mu)) * gaussian m v) x + _ = _
  rw [show deriv ((fun y => -rate * (y-mu)) * gaussian m v) x = _ from hA.deriv]
  simp only [Pi.mul_apply, Pi.neg_apply, id_eq] at hB' ⊢
  rw [hB']
  field_simp [hv.ne']
  ring

theorem ou_stationary {rate D : ℝ} (hr : 0 < rate) (hD : 0 < D) (mu x : ℝ) :
    current (fun y => -rate*(y-mu)) (fun _ => D) (gaussian mu (D/rate)) x = 0 ∧
    forward (fun y => -rate*(y-mu)) (fun _ => D) (gaussian mu (D/rate)) x = 0 := by
  have hv := div_pos hD hr
  have h := gaussian_space mu (D/rate) x hv
  rw [current_const h.differentiableAt, h.deriv, ou_forward_gaussian _ _ _ _ _ _ hv]
  constructor <;> field_simp [hr.ne', hD.ne'] <;> ring

private theorem gaussian_moments (mu : ℝ) (v : ℝ≥0) (hv : v ≠ 0) :
    (∫ x, gaussianPDFReal mu v x) = 1 ∧
    (∫ x, gaussianPDFReal mu v x * x) = mu ∧
    (∫ x, gaussianPDFReal mu v x * (x-mu)^2) = (v : ℝ) := by
  refine ⟨integral_gaussianPDFReal_eq_one mu hv, ?_, ?_⟩
  · exact (integral_gaussianReal_eq_integral_smul (μ := mu) (f := fun x : ℝ => x) hv).symm.trans
      integral_id_gaussianReal
  · have h := variance_fun_id_gaussianReal (μ := mu) (v := v)
    rw [variance_eq_integral (measurable_id' : Measurable (fun x : ℝ => x)).aemeasurable,
      integral_id_gaussianReal] at h
    exact (integral_gaussianReal_eq_integral_smul (μ := mu) (f := fun x : ℝ => (x-mu)^2)
      hv).symm.trans h

theorem ou_gaussian_moments {rate D : ℝ} (hr : 0 < rate) (hD : 0 < D) (mu : ℝ) :
    (∫ x, gaussian mu (D/rate) x) = 1 ∧
    (∫ x, gaussian mu (D/rate) x * x) = mu ∧
    (∫ x, gaussian mu (D/rate) x * (x-mu)^2) = D/rate :=
  gaussian_moments mu ⟨D/rate, (div_pos hD hr).le⟩ (NNReal.coe_ne_zero.mp (div_pos hD hr).ne')

theorem ou_stationary_unique {p : ℝ → ℝ} {rate D mu : ℝ} (hr : 0 < rate) (hD : 0 < D)
    (hp : Differentiable ℝ p) (hm : (∫ x, p x) = 1)
    (hj : ∀ x, current (fun y => -rate*(y-mu)) (fun _ => D) p x = 0) :
    p = gaussian mu (D/rate) := by
  let U := fun y : ℝ => rate / 2 * (y-mu)^2
  have hU (y : ℝ) : HasDerivAt U (rate*(y-mu)) y := by
    convert (((hasDerivAt_id y).sub_const mu).pow 2).const_mul (rate/2) using 1
    · rfl
    simp only [id_eq]
    ring
  have hU' : Differentiable ℝ U := fun y => (hU y).differentiableAt
  have hA : (fun y => -deriv U y) = (fun y => -rate*(y-mu)) := by
    funext y
    rw [(hU y).deriv, neg_mul]
  have hG : Differentiable ℝ (gaussian mu (D/rate)) :=
    fun y => (gaussian_space _ _ _ (div_pos hD hr)).differentiableAt
  funext x
  exact (normalized_gibbs_unique hD hU' hp (hA ▸ hj) hm x).trans
    (normalized_gibbs_unique hD hU' hG (hA ▸ fun y => (ou_stationary hr hD mu y).1)
      (ou_gaussian_moments hr hD mu).1 x).symm

theorem langevin_stationary_variance (p : BrownianLangevin.ModelAssumptions) :
    p.Γ / p.γ = BrownianLangevin.variance p := by
  rw [BrownianLangevin.fluctuation_dissipation, BrownianLangevin.variance]
  field_simp [p.γ_pos.ne']

def ouMean (mu rate x0 t : ℝ) := mu + (x0-mu) * exp (-rate*t)

def ouVariance (rate D t : ℝ) := D/rate * (1 - exp (-(2*rate)*t))

def ouTransition (mu rate D x0 t x : ℝ) :=
  gaussian (ouMean mu rate x0 t) (ouVariance rate D t) x

theorem ou_variance_pos {rate D t : ℝ} (hr : 0 < rate) (hD : 0 < D) (ht : 0 < t) :
    0 < ouVariance rate D t :=
  mul_pos (div_pos hD hr) (sub_pos.mpr (exp_lt_one_iff.mpr (by nlinarith [mul_pos hr ht])))

private theorem ou_mean_derivative (mu rate x0 t : ℝ) :
    HasDerivAt (ouMean mu rate x0) (-rate*(ouMean mu rate x0 t-mu)) t := by
  convert ((((hasDerivAt_id t).const_mul (-rate)).exp.const_mul (x0-mu)).const_add mu) using 1
  · rfl
  simp only [ouMean, id_eq]
  ring

private theorem ou_variance_derivative {rate : ℝ} (hr : 0 < rate) (D t : ℝ) :
    HasDerivAt (ouVariance rate D) (2*(D-rate*ouVariance rate D t)) t := by
  convert ((hasDerivAt_const t (1 : ℝ)).sub
    (((hasDerivAt_id t).const_mul (-(2*rate))).exp)).const_mul (D/rate) using 1
  · rfl
  simp only [ouVariance, id_eq]
  field_simp [hr.ne']
  ring

theorem ou_transition_equation {rate D t : ℝ} (hr : 0 < rate) (hD : 0 < D) (ht : 0 < t)
    (mu x0 x : ℝ) :
    HasDerivAt (fun u => ouTransition mu rate D x0 u x)
      (forward (fun y => -rate*(y-mu)) (fun _ => D) (ouTransition mu rate D x0 t) x) t := by
  have hv := ou_variance_pos hr hD ht
  unfold ouTransition
  rw [ou_forward_gaussian _ _ _ _ _ _ hv]
  convert gaussian_derivative (ou_mean_derivative mu rate x0 t) (ou_variance_derivative hr D t)
    (hasDerivAt_const t x) hv using 1
  field_simp [hv.ne']
  ring

theorem ou_transition_mass {rate D t : ℝ} (hr : 0 < rate) (hD : 0 < D) (ht : 0 < t)
    (mu x0 : ℝ) : (∫ x, ouTransition mu rate D x0 t x) = 1 := by
  let v : ℝ≥0 := ⟨_, (ou_variance_pos hr hD ht).le⟩
  exact integral_gaussianPDFReal_eq_one (ouMean mu rate x0 t)
    (v := v) (NNReal.coe_ne_zero.mp (ou_variance_pos hr hD ht).ne')

/-- The positive-time kernel attains its point-source initial condition weakly. -/
theorem ou_transition_initial {rate D : ℝ} (hr : 0 < rate) (hD : 0 < D) (mu x0 : ℝ)
    {f : ℝ → ℝ} (hf : Continuous f) {C : ℝ} (hC : ∀ x, ‖f x‖ ≤ C) :
    Tendsto (fun t => ∫ x, ouTransition mu rate D x0 t x * f x) (𝓝[>] 0) (𝓝 (f x0)) := by
  let move := fun t z => sqrt (ouVariance rate D t) * z + ouMean mu rate x0 t
  have hc (z : ℝ) : Continuous (fun t => f (move t z)) := by
    unfold move ouVariance ouMean
    fun_prop
  have hlim := tendsto_integral_filter_of_dominated_convergence (μ := gaussianReal 0 1)
    (F := fun t z => f (move t z)) (f := fun _ => f x0) (l := 𝓝[>] 0) (fun _ => C)
    (.of_forall fun t => (hf.comp (continuous_const.mul continuous_id |>.add continuous_const)
      ).aestronglyMeasurable)
    (.of_forall fun t => ae_of_all _ fun z => hC (move t z)) (integrable_const C)
    (ae_of_all _ fun z => by
      simpa [move, ouMean, ouVariance] using
        ((hc z).continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds)
  simp only [integral_const, probReal_univ, one_smul] at hlim
  apply hlim.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hv := ou_variance_pos hr hD (show 0 < t from ht)
  let v : ℝ≥0 := ⟨ouVariance rate D t, hv.le⟩
  have hn : v ≠ 0 := NNReal.coe_ne_zero.mp hv.ne'
  let m := ouMean mu rate x0 t
  let c := sqrt (ouVariance rate D t)
  have hscale : (gaussianReal 0 1).map (c * ·) = gaussianReal 0 v := by
    rw [gaussianReal_map_const_mul, mul_zero, mul_one]
    congr 1
    exact NNReal.eq (sq_sqrt hv.le)
  have hshift : (gaussianReal 0 v).map (· + m) = gaussianReal m v := by
    rw [gaussianReal_map_add_const, zero_add]
  calc
    (∫ z, f (move t z) ∂gaussianReal 0 1) =
        ∫ z, f (z+m) ∂((gaussianReal 0 1).map (c * ·)) :=
      (integral_map (by fun_prop) (hf.comp (continuous_id.add continuous_const)).aestronglyMeasurable).symm
    _ = ∫ z, f z ∂gaussianReal m v := by
      rw [hscale, ← hshift, integral_map (by fun_prop) hf.aestronglyMeasurable]
    _ = _ := integral_gaussianReal_eq_integral_smul (f := f) hn

/-! ## Reflecting/absorbing first-passage problem -/

/-- The stationary integrating factor with reference value one at the reflecting wall. -/
def stationaryWeight (A : ℝ → ℝ) (D a x : ℝ) := exp (∫ z in a..x, A z / D)

private theorem primitive_derivative {f : ℝ → ℝ} (hf : Continuous f) (a x : ℝ) :
    HasDerivAt (fun u => ∫ z in a..u, f z) (f x) x :=
  intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable ..)
    hf.aestronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt

theorem stationaryWeight_derivative {A : ℝ → ℝ} (hA : Continuous A) (D a x : ℝ) :
    HasDerivAt (stationaryWeight A D a) (stationaryWeight A D a x * (A x / D)) x :=
  (primitive_derivative (hA.div_const D) a x).exp

theorem stationaryWeight_zero_current {A : ℝ → ℝ} (hA : Continuous A) {D : ℝ}
    (hD : 0 < D) (a x : ℝ) : current A (fun _ => D) (stationaryWeight A D a) x = 0 := by
  have h := stationaryWeight_derivative hA D a x
  rw [current_const h.differentiableAt, h.deriv]
  field_simp
  ring

/-- Risken's reflecting/absorbing double integral. Scaling the weight cancels between
the inner integral and its denominator. -/
def mfpt (w : ℝ → ℝ) (D a b x : ℝ) :=
  (∫ y in x..b, (∫ z in a..y, w z) / w y) / D

private theorem mfpt_integrand_continuous {w : ℝ → ℝ} (hw : Continuous w)
    (hpos : ∀ y, 0 < w y) (a : ℝ) :
    Continuous (fun y => (∫ z in a..y, w z) / w y) :=
  (intervalIntegral.differentiable_integral_of_continuous hw).continuous.div hw
    (fun y => (hpos y).ne')

theorem mfpt_derivative {w : ℝ → ℝ} (hw : Continuous w) (hpos : ∀ y, 0 < w y)
    (D a b x : ℝ) : HasDerivAt (mfpt w D a b) (-((∫ z in a..x, w z) / w x) / D) x := by
  have hc := mfpt_integrand_continuous hw hpos a
  exact (intervalIntegral.integral_hasDerivAt_left (hc.intervalIntegrable x b)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).div_const D

theorem mfpt_absorbing (w : ℝ → ℝ) (D a b : ℝ) : mfpt w D a b b = 0 := by simp [mfpt]

theorem mfpt_reflecting {w : ℝ → ℝ} (hw : Continuous w) (hpos : ∀ y, 0 < w y)
    (D a b : ℝ) : deriv (mfpt w D a b) a = 0 := by simp [(mfpt_derivative hw hpos D a b a).deriv]

theorem mfpt_pos {w : ℝ → ℝ} (hw : Continuous w) (hpos : ∀ y, 0 < w y)
    {D a b x : ℝ} (hD : 0 < D) (hx : x ∈ Ico a b) : 0 < mfpt w D a b x := by
  apply div_pos _ hD
  apply intervalIntegral.intervalIntegral_pos_of_pos_on
    ((mfpt_integrand_continuous hw hpos a).intervalIntegrable ..) _ hx.2
  intro y hy
  exact div_pos (intervalIntegral.intervalIntegral_pos_of_pos (hw.intervalIntegrable ..) hpos
    (hx.1.trans_lt hy.1)) (hpos y)

theorem mfpt_backward_equation {A w : ℝ → ℝ} {D : ℝ} (hD : 0 < D)
    (hpos : ∀ y, 0 < w y) (hw : ∀ y, HasDerivAt w (w y * (A y / D)) y) (a b x : ℝ) :
    backward A (fun _ => D) (mfpt w D a b) x = -1 := by
  have hc : Continuous w := continuous_iff_continuousAt.mpr fun y => (hw y).continuousAt
  have h1 := fun y => (mfpt_derivative hc hpos D a b y).deriv
  have h2 := (((primitive_derivative hc a x).div (hw x) (hpos x).ne').neg.div_const D).deriv
  rw [backward, funext h1]
  dsimp only
  simp only [Pi.neg_apply, Pi.div_apply] at h2
  rw [h2]
  field_simp [hD.ne', (hpos x).ne']
  ring

/-- Integrating the flux form of the backward ODE first fixes the derivative by
reflection. Integrating from the starting point to the absorber fixes the value. -/
theorem mfpt_unique {A w T : ℝ → ℝ} {D a b : ℝ} (hD : 0 < D)
    (hpos : ∀ y, 0 < w y) (hw : ∀ y, HasDerivAt w (w y * (A y / D)) y)
    (hT : ∀ y ∈ Icc a b, DifferentiableAt ℝ T y)
    (hT' : ∀ y ∈ Icc a b, DifferentiableAt ℝ (deriv T) y)
    (heq : ∀ y ∈ Icc a b, backward A (fun _ => D) T y = -1)
    (ha : deriv T a = 0) (hb : T b = 0) {x : ℝ} (hx : x ∈ Icc a b) :
    T x = mfpt w D a b x := by
  have hc : Continuous w := continuous_iff_continuousAt.mpr fun y => (hw y).continuousAt
  have hd (y : ℝ) (hy : y ∈ Icc a b) :
      deriv T y = -((∫ z in a..y, w z) / w y) / D := by
    have hflux (z : ℝ) (hz : z ∈ uIcc a y) :
        HasDerivAt (fun u => w u * deriv T u) (-w z / D) z := by
      rw [uIcc_of_le hy.1] at hz
      have hz' : z ∈ Icc a b := ⟨hz.1, hz.2.trans hy.2⟩
      have he := heq z hz'
      unfold backward at he
      convert (hw z).mul (hT' z hz').hasDerivAt using 1
      field_simp
      linear_combination -(w z) * he
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hflux
      (((hc.neg).div_const D).intervalIntegrable ..)
    rw [intervalIntegral.integral_div, intervalIntegral.integral_neg, ha, mul_zero, sub_zero] at h
    field_simp [hD.ne', (hpos y).ne'] at h ⊢
    linarith
  have hd' (y : ℝ) (hy : y ∈ uIcc x b) :
      HasDerivAt T (-((∫ z in a..y, w z) / w y) / D) y := by
    rw [uIcc_of_le hx.2] at hy
    have hy' : y ∈ Icc a b := ⟨hx.1.trans hy.1, hy.2⟩
    rw [← hd y hy']
    exact (hT y hy').hasDerivAt
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd'
    (((mfpt_integrand_continuous hc hpos a).neg.div_const D).intervalIntegrable ..)
  rw [intervalIntegral.integral_div, intervalIntegral.integral_neg, hb] at h
  unfold mfpt
  simpa only [zero_sub, neg_div, neg_inj] using h.symm

theorem mfpt_integral_formula {A T : ℝ → ℝ} {D a b : ℝ} (hD : 0 < D) (hA : Continuous A)
    (hT : ∀ y ∈ Icc a b, DifferentiableAt ℝ T y)
    (hT' : ∀ y ∈ Icc a b, DifferentiableAt ℝ (deriv T) y)
    (heq : ∀ y ∈ Icc a b, backward A (fun _ => D) T y = -1)
    (ha : deriv T a = 0) (hb : T b = 0) {x : ℝ} (hx : x ∈ Icc a b) :
    T x = (∫ y in x..b, (∫ z in a..y, stationaryWeight A D a z) / stationaryWeight A D a y) / D :=
  mfpt_unique hD (fun _ => exp_pos _) (stationaryWeight_derivative hA D a) hT hT' heq ha hb hx

end
end FormalChem.StatisticalMechanics.FokkerPlanck
