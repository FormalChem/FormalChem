import Chemlib.SurfaceAndCatalysis.ArrheniusLaw
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Probability.Distributions.Poisson.Basic

/-!
# Adsorbate diffusion on a hypercubic lattice

At each hop the tracer independently chooses one of the two signs and one of
the coordinate axes, uniformly. The clock is independent of the directions.
Its Poisson parameter is the **total** hop rate times the elapsed time.
Displacements are measured from the initial site, taken as the origin.
An activated hop has a temperature-independent attempt frequency and barrier.

Reference: Chorkendorff and Niemantsverdriet, *Concepts of Modern Catalysis
and Kinetics* (2003), Ch. 3.
-/

namespace FormalChem.SurfaceAndCatalysis.SurfaceDiffusion

noncomputable section

open Filter Topology
open scoped NNReal
open Chemlib.Kinetics.ArrheniusLaw (arrhenius)

abbrev Position (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- Move one signed step along axis `i`. -/
def hop {d : ℕ} (x : Position d) (i : Fin d) (a : ℝ) : Position d :=
  WithLp.toLp 2 (fun k => x k + if i = k then a else 0)

/-- Expectation of an observable after `n` independent hops from `x`.
Each recursion averages over the same `2 * d` signed directions. -/
def walkExpectation {d : ℕ} (a : ℝ) (f : Position d → ℝ) : ℕ → Position d → ℝ
  | 0, x => f x
  | n + 1, x => (∑ i : Fin d, (walkExpectation a f n (hop x i a) +
      walkExpectation a f n (hop x i (-a)))) / (2 * d)

private theorem coordinate_mean_from {d : ℕ} (hd : 0 < d) (a : ℝ) (k : Fin d)
    (n : ℕ) (x : Position d) : walkExpectation a (fun y => y k) n x = x k := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    simp only [walkExpectation, ih]
    have pair (i : Fin d) : hop x i a k + hop x i (-a) k = 2 * x k := by
      change (x k + if i = k then a else 0) + (x k + if i = k then -a else 0) = _
      split <;> ring
    simp only [pair, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp

/-- The vector of coordinate means is zero after every number of hops. -/
theorem walk_mean_zero {d : ℕ} (hd : 0 < d) (a : ℝ) (n : ℕ) :
    (fun k : Fin d => walkExpectation a (fun x => x k) n 0) = 0 := by
  funext k
  exact coordinate_mean_from hd a k n 0

private theorem coordinate_square_from {d : ℕ} (hd : 0 < d) (a : ℝ) (k : Fin d)
    (n : ℕ) (x : Position d) :
    walkExpectation a (fun y => (y k) ^ 2) n x = (x k) ^ 2 + n * a ^ 2 / d := by
  induction n generalizing x with
  | zero => simp [walkExpectation]
  | succ n ih =>
    simp only [walkExpectation, ih]
    have pair (i : Fin d) :
        ((hop x i a k) ^ 2 + n * a ^ 2 / d) + ((hop x i (-a) k) ^ 2 + n * a ^ 2 / d) =
          2 * ((x k) ^ 2 + n * a ^ 2 / d) + (if i = k then 2 * a ^ 2 else 0) := by
      change ((x k + if i = k then a else 0) ^ 2 + _) +
        ((x k + if i = k then -a else 0) ^ 2 + _) = _
      split <;> ring
    simp [pair, Finset.sum_add_distrib]
    field_simp
    ring

theorem walk_coordinate_msd {d : ℕ} (hd : 0 < d) (a : ℝ) (k : Fin d) (n : ℕ) :
    walkExpectation a (fun x => (x k) ^ 2) n 0 = n * a ^ 2 / d := by
  simpa using coordinate_square_from hd a k n 0

private theorem expectation_sum {d : ℕ} (a : ℝ) (f : Fin d → Position d → ℝ)
    (n : ℕ) (x : Position d) :
    walkExpectation a (fun y => ∑ k, f k y) n x = ∑ k, walkExpectation a (f k) n x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    simp only [walkExpectation, ih, ← Finset.sum_add_distrib, ← Finset.sum_div]
    rw [Finset.sum_comm]

/-- Mean square Euclidean displacement, including every coordinate. -/
theorem walk_msd {d : ℕ} (hd : 0 < d) (a : ℝ) (n : ℕ) :
    walkExpectation a (fun x : Position d => ‖x‖ ^ 2) n 0 = n * a ^ 2 := by
  simp_rw [EuclideanSpace.real_norm_sq_eq]
  rw [expectation_sum]
  simp [walk_coordinate_msd hd]
  field_simp

/-- The first moment of the unnormalized Poisson series, by shifting the exponential series. -/
theorem poisson_firstMoment_hasSum (u : ℝ) :
    HasSum (fun n : ℕ => n * u ^ n / n.factorial) (u * Real.exp u) := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_mul, zero_div, sub_zero]
  have h := (NormedSpace.expSeries_div_hasSum_exp u).mul_left u
  rw [← Real.exp_eq_exp_ℝ] at h
  apply h.congr_fun
  intro n
  simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
  field_simp

/-- For a nonnegative total rate and elapsed time, this series averages over the
Poisson law of the hop count, independently of the discrete walk. -/
def poissonExpectation {d : ℕ} (a rate t : ℝ) (f : Position d → ℝ) : ℝ :=
  ∑' n : ℕ, (Real.exp (-(rate * t)) * (rate * t) ^ n / n.factorial) *
    walkExpectation a f n 0

/-- In the physical domain the series uses the singleton masses of Mathlib's
Poisson probability measure, including the degenerate clock at time zero. -/
theorem poissonExpectation_eq_measure_sum {d : ℕ} (a : ℝ) (rate t : ℝ≥0)
    (f : Position d → ℝ) :
    poissonExpectation a rate t f = ∑' n : ℕ,
      (ProbabilityTheory.poissonMeasure (rate * t)).real {n} * walkExpectation a f n 0 := by
  simp only [poissonExpectation, ProbabilityTheory.poissonMeasure_real_singleton, NNReal.coe_mul]

theorem poisson_msd {d : ℕ} (hd : 0 < d) (a rate t : ℝ) :
    poissonExpectation a rate t (fun x : Position d => ‖x‖ ^ 2) = rate * a ^ 2 * t := by
  unfold poissonExpectation
  simp_rw [walk_msd hd]
  have h := ((poisson_firstMoment_hasSum (rate * t)).mul_left
    (Real.exp (-(rate * t)))).mul_right (a ^ 2)
  calc
    _ = Real.exp (-(rate * t)) * (rate * t * Real.exp (rate * t)) * a ^ 2 := by
      apply HasSum.tsum_eq
      apply h.congr_fun
      intro n
      ring
    _ = _ := by rw [Real.exp_neg]; field_simp

/-- Centered second moment of the one-dimensional position under the Poisson clock. -/
theorem poisson_variance_one (a rate t : ℝ) :
    poissonExpectation a rate t (fun x : Position 1 => (x 0) ^ 2) -
      (poissonExpectation a rate t (fun x : Position 1 => x 0)) ^ 2 = rate * a ^ 2 * t := by
  have hmean : poissonExpectation a rate t (fun x : Position 1 => x 0) = 0 := by
    simp [poissonExpectation, coordinate_mean_from (by decide : 0 < 1)]
  simpa [hmean, EuclideanSpace.real_norm_sq_eq] using poisson_msd (by decide : 0 < 1) a rate t

/-- Einstein coefficient for a total jump rate `rate` in `d` dimensions. -/
def diffusivity (d : ℕ) (a rate : ℝ) : ℝ := a ^ 2 * rate / (2 * d)

theorem einstein_limit {d : ℕ} (hd : 0 < d) (a rate : ℝ) :
    Tendsto (fun t => poissonExpectation a rate t (fun x : Position d => ‖x‖ ^ 2) /
      (2 * d * t)) atTop (𝓝 (diffusivity d a rate)) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [poisson_msd hd, diffusivity]
  field_simp

theorem diffusivity_one (a rate : ℝ) : diffusivity 1 a rate = a ^ 2 * rate / 2 := by
  norm_num [diffusivity]

theorem diffusivity_two (a rate : ℝ) : diffusivity 2 a rate = a ^ 2 * rate / 4 := by
  norm_num [diffusivity]

theorem diffusivity_three (a rate : ℝ) : diffusivity 3 a rate = a ^ 2 * rate / 6 := by
  norm_num [diffusivity]

/-- Insert the activated hopping rate into the Einstein coefficient. -/
def activatedDiffusivity (d : ℕ) (a ν E R T : ℝ) : ℝ :=
  diffusivity d a (arrhenius ν E R T)

theorem activated_eq_arrhenius (d : ℕ) (a ν E R : ℝ) :
    activatedDiffusivity d a ν E R = arrhenius (diffusivity d a ν) E R := by
  funext T
  unfold activatedDiffusivity diffusivity arrhenius
  ring

private theorem prefactor_pos {d : ℕ} (hd : 0 < d) {a ν : ℝ} (ha : 0 < a) (hν : 0 < ν) :
    0 < diffusivity d a ν := by
  unfold diffusivity
  positivity

section Temperature

variable {d : ℕ} {a ν E R T : ℝ}

theorem activated_pos (hd : 0 < d) (ha : 0 < a) (hν : 0 < ν) :
    0 < activatedDiffusivity d a ν E R T := by
  rw [activated_eq_arrhenius]
  exact Chemlib.Kinetics.ArrheniusLaw.arrhenius_pos (prefactor_pos hd ha hν)

theorem activated_hasDerivAt (hd : 0 < d) (ha : 0 < a) (hν : 0 < ν) (hR : 0 < R) (hT : 0 < T) :
    HasDerivAt (activatedDiffusivity d a ν E R)
      (activatedDiffusivity d a ν E R T * (E / (R * T ^ 2))) T := by
  rw [activated_eq_arrhenius]
  exact Chemlib.Kinetics.ArrheniusLaw.arrhenius_hasDerivAt (prefactor_pos hd ha hν) hR hT

theorem activated_deriv_pos (hd : 0 < d) (ha : 0 < a) (hν : 0 < ν) (hE : 0 < E)
    (hR : 0 < R) (hT : 0 < T) : 0 < deriv (activatedDiffusivity d a ν E R) T := by
  rw [activated_eq_arrhenius]
  exact Chemlib.Kinetics.ArrheniusLaw.arrhenius_deriv_pos (prefactor_pos hd ha hν) hE hR hT

theorem activated_strictMonoOn (hd : 0 < d) (ha : 0 < a) (hν : 0 < ν) (hE : 0 < E)
    (hR : 0 < R) : StrictMonoOn (activatedDiffusivity d a ν E R) (Set.Ioi 0) := by
  rw [activated_eq_arrhenius]
  exact Chemlib.Kinetics.ArrheniusLaw.arrhenius_strictMonoOn_of_pos (prefactor_pos hd ha hν) hE hR

theorem activated_tendsto_zero (hd : 0 < d) (ha : 0 < a) (hν : 0 < ν) (hE : 0 < E)
    (hR : 0 < R) : Tendsto (activatedDiffusivity d a ν E R) (𝓝[>] 0) (𝓝 0) := by
  rw [activated_eq_arrhenius]
  exact Chemlib.Kinetics.ArrheniusLaw.arrhenius_tendsto_zero (prefactor_pos hd ha hν) hE hR

theorem activated_tendsto_atTop (hd : 0 < d) (ha : 0 < a) (hν : 0 < ν) (hE : 0 < E)
    (hR : 0 < R) : Tendsto (activatedDiffusivity d a ν E R) atTop (𝓝 (diffusivity d a ν)) := by
  rw [activated_eq_arrhenius]
  exact Chemlib.Kinetics.ArrheniusLaw.arrhenius_tendsto_atTop (prefactor_pos hd ha hν) hE hR

theorem arrheniusPlot_slope (hd : 0 < d) (ha : 0 < a) (hν : 0 < ν) (x : ℝ) :
    HasDerivAt (fun u => Real.log (activatedDiffusivity d a ν E R (1 / u))) (-(E / R)) x := by
  simp_rw [activated_eq_arrhenius, Chemlib.SurfaceAndCatalysis.ArrheniusLaw.logRate_affine_inverseTemperature
    (prefactor_pos hd ha hν)]
  simpa using (((hasDerivAt_id x).const_mul (E / R)).const_sub (Real.log (diffusivity d a ν)))

end Temperature
end
end FormalChem.SurfaceAndCatalysis.SurfaceDiffusion
