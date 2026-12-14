import Chemlib.Foundations.Premises
import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Chemlib.StatisticalMechanics.RandomWalkDiffusion

/-! # Stationary one-dimensional Langevin motion

The equilibrium second-moment equation and equipartition determine the noise
intensity `Γ = γ k T / m`, while the stationary Ornstein–Uhlenbeck exponential
two-time velocity covariance `variance * exp (-γ * |t|)` is supplied as an
explicit model input. Integrating this covariance over the full observation
square gives the displacement variance, including the inertial transient.

## ModelAssumptions

- **Dimensions and positivity**: Inherited `T` (`K`, `T_pos : 0 < T`); Boltzmann constant `k` (`J·K⁻¹`, `k_pos : 0 < k`), particle mass `m` (`kg`, `m_pos : 0 < m`), velocity damping rate `γ` (`s⁻¹`, `γ_pos : 0 < γ`), velocity-space noise intensity `Γ` (`m²·s⁻³`), and velocity second moment `moment : ℝ → ℝ` (`m²·s⁻²`) satisfying `moment_ode` and `equilibrium`.
- **Model choices**: One-dimensional stationary Ornstein–Uhlenbeck velocity dynamics with memoryless linear damping `γ`, white-noise moment evolution (`moment_ode`), constant equipartition variance (`equilibrium`), and exponential velocity autocorrelation `covariance p t = variance p * exp (-γ * |t|)`. Hydrodynamic memory kernels, external potentials, and non-equilibrium transients are excluded; `stokes_einstein` additionally assumes Stokes drag `m * γ = 6 * π * η * a`.
- **Validity window**: Controlled by the dimensionless elapsed time `γ * t`: `γ * t ≪ 1` recovers the ballistic limit `msd p t / t^2 → variance p` (`ballistic_limit`), while `γ * t ≫ 1` recovers the diffusive limit `msd p t / t → 2 * diffusivity p` (`diffusive_limit`, `asymptotic_slope`), both derived from `msd_exact`.
- **Failure modes**: Dropping `equilibrium` or `moment_ode` breaks `fluctuation_dissipation`, and violating Stokes drag `m * γ = 6 * π * η * a` breaks `stokes_einstein`. Independently of `stokes_einstein`, `green_kubo`, `einstein_relation`, `diffusivity_pos`, `msd_exact`, `ballistic_limit`, `diffusive_limit`, and `random_walk_diffusivity` still hold, and `covariance_even` / `covariance_zero` require neither positivity nor `moment_ode`.
- **Prerequisite structure**: `ModelAssumptions` (10 local fields; `extends PositiveTemperature`).
 -/

namespace FormalChem.StatisticalMechanics.BrownianLangevin

open Chemlib.Foundations.Premises
open Real Filter MeasureTheory Set
open scoped Topology
noncomputable section

structure ModelAssumptions extends PositiveTemperature where
  k : ℝ
  m : ℝ
  γ : ℝ
  Γ : ℝ
  k_pos : 0 < k
  m_pos : 0 < m
  γ_pos : 0 < γ
  moment : ℝ → ℝ
  moment_ode : ∀ t, HasDerivAt moment (-2 * γ * moment t + 2 * Γ) t
  equilibrium : ∀ t, moment t = k * T / m

theorem model_nonempty : Nonempty ModelAssumptions :=
  ⟨{ k := 1, T := 1, m := 1, γ := 1, Γ := 1
     k_pos := one_pos, T_pos := one_pos, m_pos := one_pos, γ_pos := one_pos
     moment := fun _ => 1
     moment_ode := fun t => by simpa using hasDerivAt_const t (1 : ℝ)
     equilibrium := by simp }⟩

variable (p : ModelAssumptions)

def variance := p.k * p.T / p.m
def covariance (t : ℝ) := variance p * exp (-p.γ * |t|)
def diffusivity := ∫ t in Ioi (0 : ℝ), covariance p t
def msd (t : ℝ) := ∫ s in 0..t, ∫ u in 0..t, covariance p (s - u)

theorem fluctuation_dissipation : p.Γ = p.γ * (p.k * p.T / p.m) := by
  have h := p.moment_ode 0
  rw [show p.moment = fun _ => p.k * p.T / p.m from funext p.equilibrium] at h
  linarith [h.unique (hasDerivAt_const 0 _)]

theorem covariance_even (t : ℝ) : covariance p (-t) = covariance p t := by
  simp [covariance]

theorem covariance_zero : covariance p 0 = variance p := by simp [covariance]

theorem covariance_of_nonneg {t : ℝ} (ht : 0 ≤ t) :
    covariance p t = variance p * exp (-p.γ * t) := by simp [covariance, abs_of_nonneg ht]

theorem green_kubo : diffusivity p = variance p / p.γ := by
  unfold diffusivity
  rw [setIntegral_congr_fun measurableSet_Ioi (fun x hx => covariance_of_nonneg p (le_of_lt hx)),
    integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr p.γ_pos)]
  simp [div_eq_mul_inv]

theorem einstein_relation : diffusivity p = p.k * p.T / (p.m * p.γ) := by
  rw [green_kubo, variance, div_div]

theorem stokes_einstein {η a : ℝ} (h : p.m * p.γ = 6 * π * η * a) :
    diffusivity p = p.k * p.T / (6 * π * η * a) := by rw [einstein_relation, h]

theorem diffusivity_pos : 0 < diffusivity p := by
  rw [einstein_relation]
  exact div_pos (mul_pos p.k_pos p.T_pos) (mul_pos p.m_pos p.γ_pos)

private def primitive (t : ℝ) := diffusivity p * (1 - exp (-p.γ * t))
private def secondPrimitive (t : ℝ) := diffusivity p * (t - (1 - exp (-p.γ * t)) / p.γ)

private theorem primitive_deriv (t : ℝ) :
    HasDerivAt (primitive p) (variance p * exp (-p.γ * t)) t := by
  unfold primitive
  convert ((hasDerivAt_const t (1 : ℝ)).sub
    (((hasDerivAt_id t).const_mul (-p.γ)).exp)).const_mul (diffusivity p) using 1
  · rfl
  rw [green_kubo, id_eq]
  field_simp [p.γ_pos.ne']
  ring

private theorem second_deriv (t : ℝ) : HasDerivAt (secondPrimitive p) (primitive p t) t := by
  unfold secondPrimitive
  convert ((hasDerivAt_id t).sub (((hasDerivAt_const t (1 : ℝ)).sub
    (((hasDerivAt_id t).const_mul (-p.γ)).exp)).div_const p.γ)).const_mul (diffusivity p) using 1
  · rfl
  simp only [primitive, id_eq]
  field_simp [p.γ_pos.ne']
  ring

theorem integrated_covariance {t : ℝ} (ht : 0 ≤ t) :
    ∫ s in 0..t, covariance p s = diffusivity p * (1 - exp (-p.γ * t)) := by
  rw [intervalIntegral.integral_congr (fun x hx =>
    covariance_of_nonneg p ((uIcc_of_le ht ▸ hx : x ∈ Icc 0 t).1)),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => primitive_deriv p x)
      ((by fun_prop : Continuous (fun x : ℝ => variance p * exp (-p.γ * x))).intervalIntegrable ..)]
  simp [primitive]

theorem covariance_slice {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    ∫ u in 0..t, covariance p (s-u) =
      diffusivity p * (1 - exp (-p.γ * s)) + diffusivity p * (1 - exp (-p.γ * (t-s))) := by
  have hc : Continuous (fun u => covariance p (s-u)) := by unfold covariance; fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 s)
    (hc.intervalIntegrable s t), intervalIntegral.integral_comp_sub_left]
  simp only [sub_self, sub_zero]
  have he (u : ℝ) : covariance p (s-u) = covariance p (u-s) := by
    rw [← neg_sub, covariance_even]
  simp_rw [he]
  rw [intervalIntegral.integral_comp_sub_right, sub_self, integrated_covariance p hs,
    integrated_covariance p (sub_nonneg.mpr hst)]

theorem msd_exact {t : ℝ} (ht : 0 ≤ t) :
    msd p t = 2 * diffusivity p * (t - (1 - exp (-p.γ * t)) / p.γ) := by
  have hc : Continuous (primitive p) := by unfold primitive; fun_prop
  unfold msd
  rw [intervalIntegral.integral_congr (g := fun s => primitive p s + primitive p (t-s))
    (fun s hs => by rw [uIcc_of_le ht] at hs; exact covariance_slice p hs.1 hs.2),
    intervalIntegral.integral_add (hc.intervalIntegrable ..)
      ((show Continuous (fun x => primitive p (t-x)) from hc.comp (continuous_const.sub continuous_id)).intervalIntegrable ..),
    intervalIntegral.integral_comp_sub_left, sub_self, sub_zero,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => second_deriv p x)
      (hc.intervalIntegrable ..)]
  simp [secondPrimitive]
  ring

theorem ballistic_limit : Tendsto (fun t => msd p t / t^2) (𝓝[>] 0) (𝓝 (variance p)) := by
  have h := HasDerivAt.lhopital_zero_right_on_Ico (f := secondPrimitive p)
    (l := 𝓝 (variance p)) (g := fun t : ℝ => t^2 / 2) (g' := id) (b := 1) zero_lt_one
    (fun x _ => second_deriv p x)
    (fun x _ => by convert ((hasDerivAt_id x).pow 2).div_const 2 using 1 <;> simp)
    (by unfold secondPrimitive; fun_prop) (by fun_prop) (fun _ hx => hx.1.ne')
    (by simp [secondPrimitive]) (by norm_num)
  have hlim := HasDerivAt.lhopital_zero_right_on_Ico (f := primitive p) (g := id)
    (b := 1) zero_lt_one (fun x _ => primitive_deriv p x) (fun x _ => hasDerivAt_id x)
    (by unfold primitive; fun_prop) continuous_id.continuousOn (by simp)
    (by simp [primitive]) (by simp)
    (l := 𝓝 (variance p)) (by
      simp only [div_one]
      have hc : Continuous (fun t : ℝ => variance p * exp (-p.γ * t)) := by fun_prop
      simpa using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds)
  apply (h hlim).congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [msd_exact p (le_of_lt ht)]
  unfold secondPrimitive
  ring

private theorem exp_decay : Tendsto (fun t : ℝ => exp (-p.γ * t)) atTop (𝓝 0) :=
  tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr p.γ_pos))

theorem diffusive_limit : Tendsto (fun t => msd p t / t) atTop (𝓝 (2 * diffusivity p)) := by
  have h := (((tendsto_const_nhds (x := (1 : ℝ))).sub (exp_decay p)).div_const p.γ).mul
    (tendsto_inv_atTop_zero : Tendsto (fun t : ℝ => t⁻¹) atTop (𝓝 0))
  have hh := (tendsto_const_nhds (x := 2 * diffusivity p)).mul
    ((tendsto_const_nhds (x := (1 : ℝ))).sub h)
  simp only [mul_zero, sub_zero, mul_one] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [msd_exact p ht.le]
  field_simp [ht.ne', p.γ_pos.ne']

theorem msd_derivative {t : ℝ} (ht : 0 < t) :
    HasDerivAt (msd p) (2 * ∫ s in 0..t, covariance p s) t := by
  rw [integrated_covariance p ht.le]
  apply ((second_deriv p t).const_mul 2).congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds ht] with x hx
  rw [msd_exact p hx.le]
  unfold secondPrimitive
  ring

theorem asymptotic_slope : Tendsto (fun t => 2 * ∫ s in 0..t, covariance p s) atTop
    (𝓝 (2 * diffusivity p)) := by
  have h := (tendsto_const_nhds (x := 2)).mul ((tendsto_const_nhds (x := diffusivity p)).mul
    ((tendsto_const_nhds (x := (1 : ℝ))).sub (exp_decay p)))
  simp only [sub_zero, mul_one] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  rw [integrated_covariance p ht]

theorem random_walk_diffusivity {τ : ℝ} (hτ : 0 < τ) :
    Chemlib.StatisticalMechanics.RandomWalkDiffusion.diffusivity (sqrt (2 * diffusivity p * τ)) τ = diffusivity p := by
  rw [Chemlib.StatisticalMechanics.RandomWalkDiffusion.diffusivity_eq, sq_sqrt (by have := diffusivity_pos p; positivity)]
  field_simp
end
end FormalChem.StatisticalMechanics.BrownianLangevin
