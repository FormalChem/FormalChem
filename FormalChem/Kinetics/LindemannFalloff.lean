import Chemlib.Kinetics.TransitionStateTheory
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Lindemann–Hinshelwood falloff of unimolecular reactions

## ModelAssumptions

All three elementary rate constants are strictly positive and the fixed bath
concentration is nonnegative. In the strong-collision model a bath collision
activates A or deactivates A*.
The bath concentration is fixed, and A* can also decay irreversibly to P.
Setting the instantaneous A* balance to zero gives the product flux per free A.
The exact transient generally has two relaxation rates.

Lindemann, “Discussion on the Radiation Theory of Chemical Action”,
Transactions of the Faraday Society 17 (1922), 598–606. DOI 10.1039/TF9221700598.
-/

namespace FormalChem.Kinetics.LindemannFalloff

noncomputable section
open Filter Topology Set

structure RateConstants where
  k₁ : ℝ
  kr : ℝ
  k₂ : ℝ
  activation_pos : 0 < k₁
  deactivation_pos : 0 < kr
  reaction_pos : 0 < k₂

variable (k : RateConstants)

/-- Activation frequency per A at bath concentration m. -/
def activation (m : ℝ) := k.k₁ * m

/-- Total loss frequency per A*. -/
def loss (m : ℝ) := k.kr * m + k.k₂

def activationFlux (m a : ℝ) := activation k m * a
def deactivationFlux (m excited : ℝ) := k.kr * m * excited
def productFlux (excited : ℝ) := k.k₂ * excited

def reactantBalance (m a excited : ℝ) := deactivationFlux k m excited - activationFlux k m a
def excitedBalance (m a excited : ℝ) :=
  activationFlux k m a - deactivationFlux k m excited - productFlux k excited

/-- Differential balances of A, A* and P in a constant bath. -/
structure IsSolution (m : ℝ) (a excited p : ℝ → ℝ) : Prop where
  bath_nonneg : 0 ≤ m
  reactant : ∀ t, HasDerivAt a (reactantBalance k m (a t) (excited t)) t
  intermediate : ∀ t, HasDerivAt excited (excitedBalance k m (a t) (excited t)) t
  product : ∀ t, HasDerivAt p (productFlux k (excited t)) t

theorem mass_conservation {m : ℝ} {a excited p : ℝ → ℝ} (h : IsSolution k m a excited p)
    (t : ℝ) : a t + excited t + p t = a 0 + excited 0 + p 0 := by
  have hd (s : ℝ) : HasDerivAt (fun z => a z + excited z + p z) 0 s := by
    apply (((h.reactant s).fun_add (h.intermediate s)).fun_add (h.product s)).congr_deriv
    unfold reactantBalance excitedBalance
    ring
  exact is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) t 0

private theorem loss_pos {m : ℝ} (hm : 0 ≤ m) : 0 < loss k m :=
  add_pos_of_nonneg_of_pos (mul_nonneg k.deactivation_pos.le hm) k.reaction_pos

/-- Solving the stationary intermediate balance gives the entire QSSA nullcline. -/
theorem qssa_iff {m a excited : ℝ} (hm : 0 ≤ m) :
    excitedBalance k m a excited = 0 ↔ excited = activationFlux k m a / loss k m := by
  rw [eq_div_iff (loss_pos k hm).ne']
  unfold excitedBalance loss deactivationFlux productFlux
  constructor <;> intro h <;> linear_combination -h

theorem qssa_existsUnique {m : ℝ} (hm : 0 ≤ m) (a : ℝ) :
    ∃! excited, excitedBalance k m a excited = 0 := by
  simp_rw [qssa_iff k hm]
  exact existsUnique_eq

/-- Product flux evaluated on the QSSA nullcline at unit free reactant concentration. -/
def effectiveRate (m : ℝ) := productFlux k (activationFlux k m 1 / loss k m)

theorem effectiveRate_eq (m : ℝ) :
    effectiveRate k m = k.k₁ * k.k₂ * m / (k.kr * m + k.k₂) := by
  unfold effectiveRate productFlux activationFlux activation loss
  ring

/-- Substitution of the unique stationary population into the elementary product flux. -/
theorem qssa_product_flux {m a excited : ℝ} (hm : 0 ≤ m) (hs : excitedBalance k m a excited = 0) :
    productFlux k excited = effectiveRate k m * a := by
  rw [(qssa_iff k hm).1 hs]
  unfold effectiveRate productFlux activationFlux
  ring

/-- The instantaneous stationary-intermediate condition implies the reduced product law. -/
theorem qssa_product_rate {m : ℝ} {a excited p : ℝ → ℝ} (h : IsSolution k m a excited p)
    {t : ℝ} (hstationary : deriv excited t = 0) :
    HasDerivAt p (effectiveRate k m * a t) t := by
  exact (h.product t).congr_deriv
    (qssa_product_flux k h.bath_nonneg ((h.intermediate t).deriv.symm.trans hstationary))

/-- Generator on the ordered pair (A, A*) with constant bath concentration. -/
def generator (m : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![-activation k m, k.kr * m; activation k m, -loss k m]

theorem generator_mulVec (m a excited : ℝ) :
    (generator k m).mulVec ![a, excited] =
      ![reactantBalance k m a excited, excitedBalance k m a excited] := by
  ext i
  fin_cases i <;> simp [generator, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    reactantBalance, excitedBalance, activationFlux, deactivationFlux, productFlux, loss] <;> ring

private def gap (m : ℝ) :=
  Real.sqrt ((activation k m - loss k m) ^ 2 + 4 * activation k m * (k.kr * m))

def slowEigenvalue (m : ℝ) := (-(activation k m + loss k m) + gap k m) / 2
def fastEigenvalue (m : ℝ) := (-(activation k m + loss k m) - gap k m) / 2

private theorem gap_squared {m : ℝ} (hm : 0 < m) :
    gap k m ^ 2 = (activation k m + loss k m) ^ 2 - 4 * activation k m * k.k₂ := by
  have hu : 0 < activation k m := mul_pos k.activation_pos hm
  unfold gap
  rw [Real.sq_sqrt (add_nonneg (sq_nonneg _) (by have := k.deactivation_pos; positivity))]
  unfold loss
  ring

private theorem gap_bounds {m : ℝ} (hm : 0 < m) :
    |activation k m - loss k m| < gap k m ∧ gap k m < activation k m + loss k m := by
  have hu : 0 < activation k m := mul_pos k.activation_pos hm
  have hv := loss_pos k hm.le
  have hg := gap_squared k hm
  constructor
  · apply lt_of_pow_lt_pow_left₀ 2 (show 0 ≤ gap k m from Real.sqrt_nonneg _)
    rw [sq_abs, hg]
    have hb := mul_pos k.deactivation_pos hm
    unfold loss
    nlinarith [mul_pos hu hb]
  · apply lt_of_pow_lt_pow_left₀ 2 (add_pos hu hv).le
    rw [hg]
    nlinarith [mul_pos hu k.reaction_pos]

/-- These two distinct numbers exhaust the spectrum of the coupled mass-action balances. -/
theorem generator_spectrum {m : ℝ} (hm : 0 < m) (z : ℝ) :
    z ∈ spectrum ℝ (generator k m) ↔ z = slowEigenvalue k m ∨ z = fastEigenvalue k m := by
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot.def, Matrix.charpoly_fin_two]
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_mul, Polynomial.eval_C]
  have tr : (generator k m).trace = -(activation k m + loss k m) := by
    simp [generator, Matrix.trace, Fin.sum_univ_two]; ring
  have det : (generator k m).det = activation k m * k.k₂ := by
    rw [generator, Matrix.det_fin_two_of, loss]; ring
  rw [tr, det, ← sub_eq_zero (a := z) (b := slowEigenvalue k m),
    ← sub_eq_zero (a := z) (b := fastEigenvalue k m), ← mul_eq_zero]
  have factorization : (z - slowEigenvalue k m) * (z - fastEigenvalue k m) =
      z ^ 2 - -(activation k m + loss k m) * z + activation k m * k.k₂ := by
    unfold slowEigenvalue fastEigenvalue
    linear_combination -(gap_squared k hm) / 4
  rw [factorization]

theorem eigenvalue_order {m : ℝ} (hm : 0 < m) :
    fastEigenvalue k m < slowEigenvalue k m ∧ slowEigenvalue k m < 0 := by
  have hg := gap_bounds k hm
  have hg₀ := (abs_nonneg _).trans_lt hg.1
  unfold fastEigenvalue slowEigenvalue
  constructor <;> linarith [hg.2]

private theorem relaxation_product {m : ℝ} (hm : 0 < m) :
    (-slowEigenvalue k m) * (-fastEigenvalue k m) = activation k m * k.k₂ := by
  unfold slowEigenvalue fastEigenvalue
  linear_combination -(gap_squared k hm) / 4

/-- The exact/QSSA rate ratio lies strictly between 1/(1 + activation/loss) and 1. -/
theorem slow_relative_bounds {m : ℝ} (hm : 0 < m) :
    1 / (1 + activation k m / loss k m) < -slowEigenvalue k m / effectiveRate k m ∧
      -slowEigenvalue k m / effectiveRate k m < 1 := by
  have hu : 0 < activation k m := mul_pos k.activation_pos hm
  have hv := loss_pos k hm.le
  have hf := (eigenvalue_order k hm).1.trans (eigenvalue_order k hm).2
  have hg := gap_bounds k hm
  have hsmall : loss k m < -fastEigenvalue k m := by
    unfold fastEigenvalue
    linarith [(neg_le_abs (activation k m - loss k m)).trans_lt hg.1]
  have hlarge : -fastEigenvalue k m < activation k m + loss k m := by
    unfold fastEigenvalue
    linarith [hg.2]
  have hr : -slowEigenvalue k m / effectiveRate k m = loss k m / (-fastEigenvalue k m) := by
    have he : effectiveRate k m = activation k m * k.k₂ / loss k m := by
      unfold effectiveRate productFlux activationFlux; ring
    rw [he]
    field_simp [hu.ne', k.reaction_pos.ne', hv.ne', hf.ne]
    linear_combination -(relaxation_product k hm)
  rw [hr, div_lt_one (neg_pos.mpr hf)]
  refine ⟨?_, hsmall⟩
  rw [one_add_div hv.ne', div_div_eq_mul_div, one_mul]
  exact div_lt_div_of_pos_left hv (neg_pos.mpr hf) (by linarith)

theorem slow_rate_bounds {m : ℝ} (hm : 0 < m) :
    0 < -slowEigenvalue k m ∧ -slowEigenvalue k m < effectiveRate k m := by
  have he : 0 < effectiveRate k m := by
    rw [effectiveRate_eq]
    exact div_pos (mul_pos (mul_pos k.activation_pos k.reaction_pos) hm) (loss_pos k hm.le)
  exact ⟨neg_pos.mpr (eigenvalue_order k hm).2, (div_lt_one he).1 (slow_relative_bounds k hm).2⟩

/-- Along any family with positive bath and activation/loss tending to zero,
the exact slow relaxation rate is asymptotically equivalent to the QSSA rate. -/
theorem slow_rate_asymptotic {ι : Type*} {l : Filter ι} (rates : ι → RateConstants) (m : ι → ℝ)
    (hm : ∀ᶠ i in l, 0 < m i)
    (hsmall : Tendsto (fun i => activation (rates i) (m i) / loss (rates i) (m i)) l (𝓝 0)) :
    Tendsto (fun i => -slowEigenvalue (rates i) (m i) / effectiveRate (rates i) (m i)) l (𝓝 1) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' _ tendsto_const_nhds
    (hm.mono fun i hi => (slow_relative_bounds (rates i) hi).1.le)
    (hm.mono fun i hi => (slow_relative_bounds (rates i) hi).2.le)
  simpa [Pi.div_def] using (tendsto_const_nhds (x := (1 : ℝ))).div (hsmall.const_add 1) (by norm_num)

/-- The high-pressure coefficient is the activation equilibrium ratio times the
unimolecular reaction frequency. -/
def highPressureRate := k.k₁ * k.k₂ / k.kr

theorem high_pressure_limit : Tendsto (effectiveRate k) atTop (𝓝 (highPressureRate k)) := by
  have hd : Tendsto (fun m : ℝ => k.kr + k.k₂ * m⁻¹) atTop (𝓝 k.kr) := by
    simpa using (tendsto_inv_atTop_zero.const_mul k.k₂).const_add k.kr
  apply ((tendsto_const_nhds (x := k.k₁ * k.k₂)).div hd k.deactivation_pos.ne').congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with m hm
  change k.k₁ * k.k₂ / (k.kr + k.k₂ * m⁻¹) = effectiveRate k m
  rw [effectiveRate_eq, ← div_eq_mul_inv, add_div' _ _ _ hm.ne', div_div_eq_mul_div]

/-- With unit activation equilibrium constant the limiting rate is the A* decay frequency. -/
theorem high_pressure_limit_normalized (hnorm : k.k₁ = k.kr) :
    Tendsto (effectiveRate k) atTop (𝓝 k.k₂) := by
  simpa [highPressureRate, hnorm, k.deactivation_pos.ne'] using high_pressure_limit k

/-- If collisional activation and deactivation share a TST dividing surface and
prefactor, their ratio is the equilibrium Boltzmann factor for exciting A. -/
theorem high_pressure_tst {trans kB planck R T saddle gA gExcited : ℝ}
    (hpref : 0 < trans * kB / planck) (hT : 0 < T)
    (h₁ : k.k₁ = Chemlib.Kinetics.TransitionStateTheory.eyringRate trans kB planck R T (saddle - gA))
    (hr : k.kr = Chemlib.Kinetics.TransitionStateTheory.eyringRate trans kB planck R T (saddle - gExcited)) :
    highPressureRate k = Real.exp (-((gExcited - gA) / (R * T))) * k.k₂ := by
  rw [highPressureRate, mul_div_right_comm, h₁, hr,
    Chemlib.Kinetics.TransitionStateTheory.microscopicReversibility hpref hT]

theorem low_pressure_limit :
    Tendsto (fun m => effectiveRate k m / m) (𝓝[>] 0) (𝓝 k.k₁) := by
  have hd : ContinuousAt (loss k) 0 := by unfold loss; fun_prop
  have hl := (tendsto_const_nhds (x := k.k₁ * k.k₂)).div
    (hd.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))) (loss_pos k le_rfl).ne'
  have h₀ : (k.k₁ * k.k₂) / loss k 0 = k.k₁ := by simp [loss, k.reaction_pos.ne']
  rw [← h₀]
  apply hl.congr'
  filter_upwards [self_mem_nhdsWithin] with m hm
  have hm' : 0 < m := hm
  change k.k₁ * k.k₂ / loss k m = effectiveRate k m / m
  rw [effectiveRate_eq]
  change _ = (k.k₁ * k.k₂ * m / loss k m) / m
  field_simp [hm'.ne', (loss_pos k hm'.le).ne']

/-- At fixed free A, dividing the stationary product flux by the bath concentration
leaves the bimolecular coefficient times [A] in the low-pressure limit. -/
theorem low_pressure_product_flux (a : ℝ) (excited : ℝ → ℝ)
    (hs : ∀ m > 0, excitedBalance k m a (excited m) = 0) :
    Tendsto (fun m => productFlux k (excited m) / m) (𝓝[>] 0) (𝓝 (k.k₁ * a)) := by
  apply ((low_pressure_limit k).mul_const a).congr'
  filter_upwards [self_mem_nhdsWithin] with m hm
  have hm' : 0 < m := hm
  rw [qssa_product_flux k hm'.le (hs m hm'), mul_div_right_comm]

theorem inverse_plot {m : ℝ} (hm : 0 < m) :
    1 / effectiveRate k m = 1 / highPressureRate k + 1 / (k.k₁ * m) := by
  rw [effectiveRate_eq, highPressureRate]
  field_simp [k.activation_pos.ne', k.deactivation_pos.ne', k.reaction_pos.ne', hm.ne']

/-- An exact secant formula gives both monotonicity and strict concavity. -/
theorem secant_slope {x y : ℝ} (hx : 0 < x) (hxy : x < y) :
    (effectiveRate k y - effectiveRate k x) / (y - x) =
      k.k₁ * k.k₂ ^ 2 / (loss k x * loss k y) := by
  simp only [effectiveRate_eq]
  have dx := (loss_pos k hx.le).ne'
  have dy := (loss_pos k (hx.trans hxy).le).ne'
  unfold loss at *
  rw [div_sub_div _ _ dy dx, div_div, div_eq_div_iff
    (mul_ne_zero (mul_ne_zero dy dx) (sub_pos.mpr hxy).ne') (mul_ne_zero dx dy)]
  ring

theorem effectiveRate_strictMono : StrictMonoOn (effectiveRate k) (Ioi 0) := by
  intro x hx y hy hxy
  have hs := secant_slope k hx hxy
  have hp : 0 < k.k₁ * k.k₂ ^ 2 / (loss k x * loss k y) :=
    div_pos (mul_pos k.activation_pos (pow_pos k.reaction_pos _))
      (mul_pos (loss_pos k (le_of_lt hx)) (loss_pos k (le_of_lt hy)))
  exact sub_pos.mp ((div_pos_iff_of_pos_right (sub_pos.mpr hxy)).1 (hs.symm ▸ hp))

theorem effectiveRate_strictConcave : StrictConcaveOn ℝ (Ioi 0) (effectiveRate k) := by
  apply strictConcaveOn_of_slope_strict_anti_adjacent (convex_Ioi _)
  intro x y z hx hz hxy hyz
  have hy := lt_trans (show 0 < x from hx) hxy
  rw [secant_slope k hy hyz, secant_slope k hx hxy]
  apply div_lt_div_of_pos_left (mul_pos k.activation_pos (pow_pos k.reaction_pos _))
    (mul_pos (loss_pos k (le_of_lt hx)) (loss_pos k hy.le))
  rw [mul_comm (loss k x)]
  exact mul_lt_mul_of_pos_left (add_lt_add_left
    (mul_lt_mul_of_pos_left (hxy.trans hyz) k.deactivation_pos) _) (loss_pos k hy.le)

/-- The positive half-pressure is unique. -/
theorem half_pressure_iff {m : ℝ} (hm : 0 < m) :
    effectiveRate k m = highPressureRate k / 2 ↔ m = k.k₂ / k.kr := by
  have hh := div_pos k.reaction_pos k.deactivation_pos
  have hv : effectiveRate k (k.k₂ / k.kr) = highPressureRate k / 2 := by
    rw [effectiveRate_eq, highPressureRate, mul_div_cancel₀ _ k.deactivation_pos.ne']
    field_simp [k.deactivation_pos.ne', k.reaction_pos.ne']
    ring
  rw [← hv]
  exact (effectiveRate_strictMono k).injOn.eq_iff hm hh

private theorem loss_hasDerivAt (m : ℝ) : HasDerivAt (loss k) k.kr m := by
  change HasDerivAt (fun x => k.kr * x + k.k₂) k.kr m
  simpa only [id_eq, mul_one] using ((hasDerivAt_id m).const_mul k.kr).add_const k.k₂

theorem effectiveRate_hasDerivAt {m : ℝ} (hm : 0 < m) :
    HasDerivAt (effectiveRate k) (k.k₁ * k.k₂ ^ 2 / loss k m ^ 2) m := by
  have h := ((hasDerivAt_id m).const_mul (k.k₁ * k.k₂)).fun_div
    (loss_hasDerivAt k m) (loss_pos k hm.le).ne'
  rw [show effectiveRate k = fun x => k.k₁ * k.k₂ * x / loss k x from funext (effectiveRate_eq k)]
  apply h.congr_deriv
  dsimp
  unfold loss
  ring

theorem effectiveRate_second_hasDerivAt {m : ℝ} (hm : 0 < m) :
    HasDerivAt (deriv (effectiveRate k)) (-(2 * k.k₁ * k.k₂ ^ 2 * k.kr) / loss k m ^ 3) m := by
  have hv := (loss_pos k hm.le).ne'
  have h := (hasDerivAt_const m (k.k₁ * k.k₂ ^ 2)).fun_div
    ((loss_hasDerivAt k m).pow 2) (pow_ne_zero _ hv)
  apply (h.congr_deriv ?_).congr_of_eventuallyEq
  · filter_upwards [lt_mem_nhds hm] with y hy
    exact (effectiveRate_hasDerivAt k hy).deriv
  · dsimp
    field_simp [hv]
    ring

theorem effectiveRate_derivative_signs {m : ℝ} (hm : 0 < m) :
    0 < deriv (effectiveRate k) m ∧ deriv (deriv (effectiveRate k)) m < 0 := by
  rw [(effectiveRate_hasDerivAt k hm).deriv, (effectiveRate_second_hasDerivAt k hm).deriv]
  have hv := loss_pos k hm.le
  have h₁ := k.activation_pos
  have hr := k.deactivation_pos
  have h₂ := k.reaction_pos
  exact ⟨div_pos (mul_pos h₁ (pow_pos h₂ _)) (pow_pos hv _),
    div_neg_of_neg_of_pos (neg_lt_zero.mpr (by positivity)) (pow_pos hv _)⟩

end
end FormalChem.Kinetics.LindemannFalloff
