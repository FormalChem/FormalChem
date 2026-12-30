module
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Chemlib.PolymerAndSoftMatter.RouseDynamics
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Tactic.NormNum.RealSqrt
/-!
# Reptation in a fixed tube
## Physical Scope
A monodisperse Gaussian chain moves along a fixed primitive path. Friction is
additive. An absorbing end removes the original tube segment. The initially
uniform interior density is imposed in mean square; the boundary values for
positive time are zero. The plateau modulus, tube diameter, Kuhn length,
friction and temperature are held fixed when varying chain length.
The first Dirichlet mode has spectral renewal time τ_d = L²/(π² D_t).
The catalog scaling time L²/D_t = π² τ_d = ζ N³ b⁴/(a² k_B T) differs
by the exact factor π². Both times scale as N³.

Each tube renewal is modeled as one three-dimensional random-walk step of
the center of mass, with mean-squared displacement R² = N b² over the
chosen renewal time τ. Its diffusivity is R²/(6τ).

The continuum first Rouse coordinate time is obtained from the long-chain
limit of the discrete spectrum. Two renewal conventions give different
diffusion prefactors: the first Dirichlet time gives a ratio π²/(6Z) to Rouse
diffusion, while the curvilinear mean-square crossing time gives 1/(3Z).
The former falls below one for Z > π²/6. The finite-Z slope concerns only
the specified Doi contour-length correction with constant positive amplitude
and Z > c². Constraint release, tube dilation and polydispersity are excluded.
- Quantities use the units and types declared by this module.
- Positivity and regularity hypotheses mark its admissible regime.
- Equations follow the stated coordinates and constitutive conventions.
- Results cover the finite or asymptotic regime in their hypotheses.
- Behavior outside those hypotheses is not inferred by these results.
-/

@[expose] public section

namespace FormalChem.PolymerAndSoftMatter.ReptationDynamics

open Chemlib.PolymerAndSoftMatter

open Real Set MeasureTheory Filter
open scoped Topology
noncomputable section

/-- The tube diameter is the RMS end-to-end distance of one entanglement strand. -/
theorem strand_mesh (Ne : ℕ) {b : ℝ} (hb : 0 ≤ b) :
    Chemlib.PolymerAndSoftMatter.FreelyJointedChain.rms Ne b ^ 2 = (Ne:ℝ) * b ^ 2 := by
  rw [Chemlib.PolymerAndSoftMatter.FreelyJointedChain.rms_eq Ne hb, mul_pow,
    sq_sqrt (Nat.cast_nonneg Ne)]

/-- Number of entanglement strands. -/
def strands (N Ne : ℝ) := N / Ne

/-- Length of the primitive path. -/
def pathLength (N Ne a : ℝ) := strands N Ne * a

/-- Primitive path relation in terms of strand geometry. -/
theorem primitive_path {N Ne a b : ℝ} (ha : 0 < a) (he : 0 < Ne)
    (hmesh : a ^ 2 = Ne * b ^ 2) : pathLength N Ne a = N * b ^ 2 / a := by
  unfold pathLength strands
  field_simp
  linear_combination N * hmesh

/-- Curvilinear diffusion coefficient along the tube. -/
def tubeDiffusion (N thermal friction : ℝ) := thermal / (N * friction)

/-- Variance of the bead average determines the one-dimensional tube diffusivity. -/
theorem tube_diffusion_from_rouse {N : ℕ} (hN : 0 < N) (thermal friction dt : ℝ) :
    (∑ i : Fin N, ∑ j : Fin N, if i = j then 2 * thermal * dt / friction else 0) /
      (N : ℝ)^2 = 2 * tubeDiffusion N thermal friction * dt :=
  RouseDynamics.center_of_mass_diffusion hN thermal friction dt

/-- Time scale of the slowest tube mode. -/
def terminalTime (L D : ℝ) := L ^ 2 / (π ^ 2 * D)

/-- Terminal time expressed in chain parameters. -/
def renewalTime (N Ne a thermal friction : ℝ) :=
  terminalTime (pathLength N Ne a) (tubeDiffusion N thermal friction)

/-- Cubic chain-length dependence of the renewal time. -/
theorem renewal_cubic {N Ne a b thermal friction : ℝ}
    (ha : 0 < a) (he : 0 < Ne) (hmesh : a ^ 2 = Ne * b ^ 2) :
    renewalTime N Ne a thermal friction =
      friction * N ^ 3 * b ^ 4 / (π ^ 2 * a ^ 2 * thermal) := by
  rw [renewalTime, primitive_path ha he hmesh]
  unfold terminalTime tubeDiffusion
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv, mul_pow]
  ring

/-- The catalog scaling time is π² times the first-mode time and is cubic in chain length. -/
theorem scaling_renewal_cubic {N Ne a b thermal friction : ℝ}
    (ha : 0 < a) (he : 0 < Ne) (hmesh : a ^ 2 = Ne * b ^ 2) :
    pathLength N Ne a ^ 2 / tubeDiffusion N thermal friction =
        π ^ 2 * renewalTime N Ne a thermal friction ∧
      π ^ 2 * renewalTime N Ne a thermal friction =
        friction * N ^ 3 * b ^ 4 / (a ^ 2 * thermal) := by
  constructor
  · rw [renewalTime, terminalTime, ← mul_div_assoc,
      mul_div_mul_left _ _ (pow_ne_zero 2 pi_ne_zero)]
  · rw [renewal_cubic ha he hmesh, ← mul_div_assoc, mul_assoc (π ^ 2) (a ^ 2),
      mul_div_mul_left _ _ (pow_ne_zero 2 pi_ne_zero)]

/-- Continuum longest Rouse relaxation time. -/
def continuumRouseTime (N b thermal friction : ℝ) :=
  N ^ 2 * (friction * b ^ 2 / (3 * π ^ 2 * thermal))

/-- Discrete relaxation approaches its continuum scaling. -/
theorem discrete_rouse_limit (M : GaussianChainSpring.GaussianChainModel) {T : ℝ}
    (hT : 0 < T) (friction : ℝ) :
    Tendsto (fun N : ℕ => RouseDynamics.relaxationTime (RouseDynamics.spring M T) friction N 1 /
      (N : ℝ)^2) atTop (𝓝 (continuumRouseTime 1 M.length (M.kB * T) friction)) := by
  simpa [continuumRouseTime, mul_assoc] using RouseDynamics.longest_relaxation_limit M hT friction

/-- Renewal time is three times strand count times Rouse time. -/
theorem renewal_eq_three_strands_rouse {N Ne a b thermal friction : ℝ}
    (ha : 0 < a) (he : 0 < Ne) (hmesh : a ^ 2 = Ne * b ^ 2) :
    renewalTime N Ne a thermal friction = 3 * strands N Ne *
      continuumRouseTime N b thermal friction := by
  rw [renewal_cubic ha he hmesh, hmesh]
  unfold strands continuumRouseTime
  by_cases hb : b = 0
  · simp [hb]
  field_simp [hb]

/-- The discrete first-mode time asymptotically gives the same tube renewal
time after multiplication by three times the number of entanglement strands. -/
theorem discrete_rouse_to_renewal (M : GaussianChainSpring.GaussianChainModel)
    {T Ne a friction : ℝ} (hT : 0 < T) (he : 0 < Ne) (ha : 0 < a) (hf : 0 < friction)
    (hmesh : a ^ 2 = Ne * M.length ^ 2) :
    Tendsto (fun N : ℕ => 3 * strands N Ne *
      RouseDynamics.relaxationTime (RouseDynamics.spring M T) friction N 1 /
        renewalTime N Ne a (M.kB*T) friction) atTop (𝓝 1) := by
  let c := continuumRouseTime 1 M.length (M.kB*T) friction
  have hc : 0 < c := by
    have := M.kB_pos
    have := M.length_pos
    dsimp [c, continuumRouseTime]
    positivity
  have h := (discrete_rouse_limit M hT friction).div_const c
  change Tendsto _ atTop (𝓝 (c/c)) at h
  rw [div_self hc.ne'] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
  have _hn : 0 < (N:ℝ) := by exact_mod_cast hN
  rw [renewal_eq_three_strands_rouse ha he hmesh]
  have hscale : continuumRouseTime N M.length (M.kB*T) friction = (N:ℝ)^2 * c := by
    simp [c, continuumRouseTime]
  rw [hscale]
  unfold strands
  field_simp

/-- Each tube renewal gives one 3D center-of-mass random-walk step with
mean-squared displacement `R2 = N b²` over the chosen renewal time. -/
def stepDiffusion (R2 time : ℝ) := R2 / (6 * time)

/-- The Gaussian endpoint moment supplies the three-dimensional renewal step. -/
theorem gaussian_step_diffusion (M : GaussianChainSpring.GaussianChainModel) (time : ℝ) :
    stepDiffusion (∫ r in Ioi (0 : ℝ), r^2 * (4 * π * r^2 *
      GaussianChainSpring.density M r)) time =
      stepDiffusion (M.segments * M.length^2) time := by
  rw [GaussianChainSpring.gaussian_mean_square]

/-- Step diffusion estimated from the terminal time. -/
theorem terminal_step_diffusion {N Ne a b thermal friction : ℝ}
    (hN : 0 < N) (hb : 0 < b) (ha : 0 < a) (he : 0 < Ne) (hmesh : a ^ 2 = Ne * b ^ 2) :
    stepDiffusion (N * b^2) (renewalTime N Ne a thermal friction) =
      (π^2 * Ne * thermal / (6 * friction)) / N^2 := by
  rw [renewal_cubic ha he hmesh, hmesh]
  unfold stepDiffusion
  by_cases hf : friction = 0
  · simp [hf]
  by_cases ht : thermal = 0
  · simp [ht]
  field_simp

/-- Terminal step diffusion relative to tube diffusion. -/
theorem terminal_step_ratio {N Ne a b thermal friction : ℝ}
    (hN : 0 < N) (hb : 0 < b) (ha : 0 < a) (he : 0 < Ne)
    (ht : 0 < thermal) (hf : 0 < friction) (hmesh : a ^ 2 = Ne * b ^ 2) :
    stepDiffusion (N * b^2) (renewalTime N Ne a thermal friction) /
      tubeDiffusion N thermal friction = (π^2 / 6) / strands N Ne := by
  rw [terminal_step_diffusion hN hb ha he hmesh]
  unfold tubeDiffusion strands
  field_simp

/-- Criterion for terminal step diffusion to be slower. -/
theorem terminal_step_slower_iff {N Ne a b thermal friction : ℝ}
    (hN : 0 < N) (hb : 0 < b) (ha : 0 < a) (he : 0 < Ne)
    (ht : 0 < thermal) (hf : 0 < friction) (hmesh : a ^ 2 = Ne * b ^ 2) :
    stepDiffusion (N * b^2) (renewalTime N Ne a thermal friction) <
      tubeDiffusion N thermal friction ↔ π^2 / 6 < strands N Ne := by
  rw [terminal_step_diffusion hN hb ha he hmesh]
  unfold tubeDiffusion strands
  field_simp

/-- Mean-square crossing of the primitive path, from 2 D t = L². -/
def crossingTime (L D : ℝ) := L ^ 2 / (2 * D)

/-- Step diffusion estimated from the crossing time. -/
theorem crossing_step_diffusion {N Ne a b thermal friction : ℝ}
    (hN : 0 < N) (hb : 0 < b) (ha : 0 < a) (he : 0 < Ne)
    (ht : 0 < thermal) (hf : 0 < friction) (hmesh : a ^ 2 = Ne * b ^ 2) :
    stepDiffusion (N * b^2) (crossingTime (pathLength N Ne a)
      (tubeDiffusion N thermal friction)) = tubeDiffusion N thermal friction /
        (3 * strands N Ne) := by
  rw [primitive_path ha he hmesh]
  unfold stepDiffusion crossingTime tubeDiffusion strands
  field_simp
  linear_combination 6 * hmesh

/-- Crossing estimate scales inversely with squared chain length. -/
theorem crossing_step_inverse_square {N Ne a b thermal friction : ℝ}
    (hN : 0 < N) (hb : 0 < b) (ha : 0 < a) (he : 0 < Ne)
    (ht : 0 < thermal) (hf : 0 < friction) (hmesh : a ^ 2 = Ne * b ^ 2) :
    stepDiffusion (N * b^2) (crossingTime (pathLength N Ne a) (tubeDiffusion N thermal friction)) =
      (a^2 * thermal / (3 * friction * b^2)) / N^2 := by
  rw [crossing_step_diffusion hN hb ha he ht hf hmesh, hmesh]
  unfold tubeDiffusion strands
  field_simp

/-- The crossing estimate lies below the tube diffusivity. -/
theorem crossing_step_slower {N Ne thermal friction : ℝ}
    (he : 0 < Ne) (hN : Ne < N) (ht : 0 < thermal) (hf : 0 < friction) :
    tubeDiffusion N thermal friction / (3 * strands N Ne) < tubeDiffusion N thermal friction := by
  have hn := he.trans hN
  have hz : 1 < strands N Ne := (one_lt_div he).2 hN
  exact div_lt_self (by unfold tubeDiffusion; positivity) (by linarith)

/-- Positive odd mode number indexed from zero. -/
def oddMode (k : ℕ) : ℝ := 2 * (k : ℝ) + 1

private lemma mode_one_le (k : ℕ) : 1 ≤ oddMode k := by
    unfold oddMode; linarith [Nat.cast_nonneg (α := ℝ) k]

private lemma mode_pos (k : ℕ) : 0 < oddMode k := lt_of_lt_of_le zero_lt_one (mode_one_le k)

private lemma odd_zeta (m : ℕ) (v : ℝ) (h : HasSum (fun n : ℕ => 1 / (n : ℝ)^m) v) :
    HasSum (fun k => 1 / oddMode k ^ m) (v - (1 / (2 : ℝ)^m) * v) := by
  let f := fun n : ℕ => 1 / (n : ℝ)^m
  have he : HasSum (fun n => f (2*n)) ((1 / (2 : ℝ)^m) * v) := by
    convert h.mul_left (1 / (2 : ℝ)^m) using 1
    funext n
    simp [f, mul_pow, mul_comm]
  have ho := h.summable.comp_injective (i :=
    fun k : ℕ => 2*k+1) (by intro i j hij; dsimp at hij; omega)
  have hall := he.even_add_odd (f := f) ho.hasSum
  have hv := hall.unique h
  convert ho.hasSum using 1
  · funext k
    simp [oddMode]
  · linarith

/-- Sum of inverse squares over positive odd modes. -/
theorem odd_inverse_square : HasSum (fun k => 1 / oddMode k ^ 2) (π^2 / 8) := by
  convert odd_zeta 2 _ hasSum_zeta_two using 1; ring

/-- Sum of inverse fourth powers over positive odd modes. -/
theorem odd_inverse_fourth : HasSum (fun k => 1 / oddMode k ^ 4) (π^4 / 96) := by
  convert odd_zeta 4 _ hasSum_zeta_four using 1; ring

/-- Normalized weight of an odd relaxation mode. -/
def weight (k : ℕ) := (8 / π^2) * (1 / oddMode k ^ 2)

/-- Exponential damping of a relaxation mode. -/
def damping (k : ℕ) (u : ℝ) := exp (-(oddMode k ^ 2) * u)

/-- Fraction of the original tube surviving at time t. -/
def survival (tau t : ℝ) := ∑' k, weight k * damping k (t / tau)

/-- Odd-mode series for survival. -/
theorem survival_series (tau t : ℝ) : survival tau t = (8 / π^2) *
    ∑' k : ℕ, exp (-((2*(k:ℝ)+1)^2) * t / tau) / (2*(k:ℝ)+1)^2 := by
  rw [← tsum_mul_left]
  apply tsum_congr
  intro k
  simp only [weight, damping, oddMode]
  rw [show -((2*(k:ℝ)+1)^2) * t / tau = -((2*(k:ℝ)+1)^2) * (t/tau) by ring]
  ring

private lemma weight_pos (k : ℕ) : 0 < weight k := by
  have := mode_pos k
  unfold weight
  positivity

private lemma weights_sum : HasSum weight 1 := by
  have h := odd_inverse_square.mul_left (8 / π^2)
  rw [show 8 / π^2 * (π^2/8) = 1 by field_simp] at h
  exact h

private lemma damping_le_one (k : ℕ) {u : ℝ} (hu : 0 ≤ u) : damping k u ≤ 1 := by
  apply exp_le_one_iff.mpr
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) hu

private lemma damped_summable {u : ℝ} (hu : 0 ≤ u) :
    Summable (fun k => weight k * damping k u) :=
  .of_nonneg_of_le (fun k => mul_nonneg (weight_pos k).le (exp_pos _).le)
    (fun k => mul_le_of_le_one_right (weight_pos k).le (damping_le_one k hu)) weights_sum.summable

/-- The entire tube survives initially. -/
theorem survival_initial (tau : ℝ) : survival tau 0 = 1 := by
  simpa [survival, damping] using weights_sum.tsum_eq

/-- Tube survival decreases strictly in time. -/
theorem survival_strictAnti {tau : ℝ} (h : 0 < tau) : StrictAntiOn (survival tau) (Ici 0) := by
  intro t ht s hs hts
  have dec (k : ℕ) : weight k * damping k (s/tau) < weight k * damping k (t/tau) := by
    apply mul_lt_mul_of_pos_left _ (weight_pos k)
    apply exp_lt_exp.mpr
    exact mul_lt_mul_of_neg_left (div_lt_div_of_pos_right hts h) (neg_lt_zero.mpr
      (sq_pos_of_pos (mode_pos k)))
  exact (damped_summable (div_nonneg hs h.le)).tsum_lt_tsum (fun k => (dec k).le) (dec 0)
    (damped_summable (div_nonneg ht h.le))

/-- The slowest mode bounds the survival fraction. -/
theorem survival_exp_bound {tau t : ℝ} (h : 0 < tau) (ht : 0 ≤ t) :
    0 ≤ survival tau t ∧ survival tau t ≤ exp (-(t/tau)) := by
  have hu := div_nonneg ht h.le
  refine ⟨tsum_nonneg (fun k => mul_nonneg (weight_pos k).le (exp_pos _).le), ?_⟩
  have major := weights_sum.mul_right (exp (-(t/tau)))
  rw [← one_mul (exp _), ← major.tsum_eq]
  apply (damped_summable hu).tsum_le_tsum _ major.summable
  intro k
  apply mul_le_mul_of_nonneg_left _ (weight_pos k).le
  apply exp_le_exp.mpr
  nlinarith [mode_one_le k, mul_nonneg (show 0 ≤ oddMode k^2 - 1 by nlinarith [mode_one_le k]) hu]

/-- The initial tube is eventually lost. -/
theorem survival_tendsto_zero {tau : ℝ} (h : 0 < tau) : Tendsto (survival tau) atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_div_const h)))
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht using (survival_exp_bound h ht).1
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht using (survival_exp_bound h ht).2

/-- Reptation viscosity from plateau modulus and time scale. -/
def viscosity (G tau : ℝ) := G * ∫ t in Ioi 0, survival tau t

/-- Integrated relaxation gives the viscosity. -/
theorem viscosity_integral {tau : ℝ} (h : 0 < tau) (G : ℝ) :
    viscosity G tau = π^2 / 12 * G * tau := by
  let rate := fun k => -(oddMode k^2) / tau
  have hr k : rate k < 0 := div_neg_of_neg_of_pos (neg_lt_zero.mpr (sq_pos_of_pos (mode_pos k))) h
  let F := fun k t => weight k * exp (rate k * t)
  have hi k : IntegrableOn (F k) (Ioi 0) := (integrableOn_exp_mul_Ioi (hr k) 0).const_mul _
  have val k : (∫ t in Ioi 0, F k t) = (8 / π^2 * tau) * (1 / oddMode k^4) := by
    simp only [F, integral_const_mul, integral_exp_mul_Ioi (hr k), mul_zero, exp_zero]
    dsimp [weight, rate]
    have := mode_pos k
    field_simp
  have hs := odd_inverse_fourth.mul_left (8 / π^2 * tau)
  have hn k t : ‖F k t‖ = F k t := Real.norm_of_nonneg (mul_pos (weight_pos k) (exp_pos _)).le
  have hint := integral_tsum_of_summable_integral_norm hi (by
    simpa only [hn, val] using hs.summable)
  have eqn t : survival tau t = ∑' k, F k t := by
    unfold survival F damping rate
    congr 1
    funext k
    ring_nf
  simp_rw [val] at hint
  unfold viscosity
  simp_rw [eqn]
  rw [← hint, hs.tsum_eq]
  field_simp
  ring

/-- Reptation viscosity scales cubically with chain length. -/
theorem viscosity_cubic {N Ne a b thermal friction : ℝ}
    (hn : 0 < N) (ha : 0 < a) (he : 0 < Ne) (ht : 0 < thermal) (hf : 0 < friction)
    (hmesh : a ^ 2 = Ne * b ^ 2) (G : ℝ) :
    viscosity G (renewalTime N Ne a thermal friction) =
      (G * friction * b^4 / (12 * a^2 * thermal)) * N^3 := by
  have hp : 0 < renewalTime N Ne a thermal friction := by
    unfold renewalTime terminalTime tubeDiffusion pathLength strands
    positivity
  rw [viscosity_integral hp, renewal_cubic ha he hmesh]
  field_simp

/-- Viscosity corrected for contour length fluctuations. -/
def clfViscosity (A c Z : ℝ) := A * Z^3 * (1 - c / √Z)^2

/-- The plateau and tube geometry fix the cubic amplitude when N = Ne Z. -/
theorem corrected_viscosity {Ne a b thermal friction c Z : ℝ} (he : 0 < Ne)
    (ha : 0 < a) (ht : 0 < thermal) (hf : 0 < friction) (hc : 0 < c) (hz : c ^ 2 < Z)
    (hmesh : a ^ 2 = Ne * b ^ 2) (G : ℝ) :
    viscosity G (renewalTime (Ne*Z) Ne a thermal friction * (1 - c / √Z)^2) =
      clfViscosity (G * friction * b^4 * Ne^3 / (12 * a^2 * thermal)) c Z := by
  have hp : 0 < Z := (sq_nonneg c).trans_lt hz
  have hs : c < √Z := (lt_sqrt hc.le).2 hz
  have hdiff : 0 < 1 - c / √Z := sub_pos.mpr ((div_lt_one (sqrt_pos.mpr hp)).2 hs)
  have htime : 0 < renewalTime (Ne*Z) Ne a thermal friction := by
    unfold renewalTime terminalTime pathLength strands tubeDiffusion
    positivity
  rw [viscosity_integral (mul_pos htime (sq_pos_of_pos hdiff)), renewal_cubic ha he hmesh]
  unfold clfViscosity
  field_simp

/-- Local logarithmic exponent of the corrected viscosity. -/
def effectiveExponent (c Z : ℝ) := 3 + c / (√Z - c)

/-- Logarithmic slope of the corrected viscosity. -/
theorem clf_log_slope {A c Z : ℝ} (hA : 0 < A) (hc : 0 < c) (hz : c ^ 2 < Z) :
    HasDerivAt (fun x => log (clfViscosity A c (exp x))) (effectiveExponent c Z) (log Z) := by
  have hp : 0 < Z := lt_of_le_of_lt (sq_nonneg _) hz
  have hs : c < √Z := (lt_sqrt (by positivity)).2 hz
  have hs0 : 0 < √Z := sqrt_pos.mpr hp
  have hdiff : 0 < 1 - c / √Z := sub_pos.mpr ((div_lt_one hs0).2 hs)
  have hv : 0 < clfViscosity A c Z := by unfold clfViscosity; positivity
  have dx := hasDerivAt_id Z
  have d := (((dx.pow 3).const_mul A).mul (((hasDerivAt_const Z (1:ℝ)).sub
    ((hasDerivAt_const Z c).div (hasDerivAt_sqrt hp.ne') hs0.ne')).pow 2)).log hv.ne'
  have de : HasDerivAt exp Z (log Z) := by simpa only [exp_log hp] using Real.hasDerivAt_exp (log Z)
  apply (d.comp_of_eq (log Z) de (exp_log hp).symm).congr_deriv
  dsimp [effectiveExponent]
  have hs2 := sq_sqrt hp.le
  field_simp [sub_ne_zero.mpr hs.ne', hdiff.ne']
  linear_combination -c * hs2

/-- The corrected exponent exceeds three. -/
theorem clf_exponent_gt_three {c Z : ℝ} (hc : 0 < c) (hz : c ^ 2 < Z) :
    3 < effectiveExponent c Z := by
  have hs : c < √Z := (lt_sqrt (by positivity)).2 hz
  exact lt_add_of_pos_right _ (div_pos hc (sub_pos.mpr hs))

/-- The corrected exponent decreases with strand count. -/
theorem clf_exponent_strictAnti {c : ℝ} (hc : 0 < c) :
    StrictAntiOn (effectiveExponent c) (Ioi (c ^ 2)) := by
  intro x hx y _ hxy
  have hs : c < √x := (lt_sqrt (by positivity)).2 hx
  exact add_lt_add_right (div_lt_div_of_pos_left hc (sub_pos.mpr hs)
    (sub_lt_sub_right (sqrt_lt_sqrt (by exact (sq_nonneg c).trans (le_of_lt hx)) hxy) c)) _

/-- The corrected exponent approaches three. -/
theorem clf_exponent_limit (c : ℝ) : Tendsto (effectiveExponent c) atTop (𝓝 3) := by
  change Tendsto (fun z => 3 + c / (√z - c)) atTop (𝓝 3)
  simpa [sub_eq_add_neg] using
    (tendsto_const_nhds (x := (3 : ℝ))).add
      ((tendsto_atTop_add_const_right _ (-c) tendsto_sqrt_atTop).const_div_atTop c)

/-- Explicit strand count, tube length, diffusivity and renewal time. -/
theorem worked_example : strands 16 4 = 4 ∧ pathLength 16 4 2 = 8 ∧
    tubeDiffusion 16 1 1 = 1/16 ∧ renewalTime 16 4 2 1 1 = 1024 / π^2 ∧
    effectiveExponent 1 4 = 4 := by
  norm_num [strands, pathLength, tubeDiffusion, renewalTime, terminalTime, effectiveExponent,
    Real.sqrt_eq_cases]
  field_simp
  ring

/-- In the coordinates x = πs/L and u = t/τ, the generator is the second derivative. -/
def sineMode (k : ℕ) (x : ℝ) := sin (oddMode k * x)

/-- Sine coefficient of the initial tube profile. -/
def amplitude (k : ℕ) (u : ℝ) := (4 / π / oddMode k) * damping k u

/-- Positive-time sine series on the rescaled tube. -/
def profile (u x : ℝ) := ∑' k, amplitude k u * sineMode k x

private def envelope (v : ℝ) (k : ℕ) := 4 / π * (oddMode k * exp (-v * oddMode k))

private lemma envelope_sum {v : ℝ} (hv : 0 < v) : Summable (envelope v) := by
  have hi : Function.Injective (fun k : ℕ => 2*k+1) := by intro i j hij; dsimp at hij; omega
  have h := (summable_pow_mul_exp_neg_nat_mul 1 hv).comp_injective hi
  change Summable (fun k => (4 / π) * (oddMode k * exp (-v * oddMode k)))
  apply Summable.mul_left
  simpa only [Function.comp_def, pow_one, Nat.cast_add, Nat.cast_one, Nat.cast_mul,
    Nat.cast_ofNat, oddMode] using h

private lemma amplitude_pos (k : ℕ) (u : ℝ) : 0 < amplitude k u :=
  mul_pos (div_pos (by positivity) (mode_pos k)) (exp_pos _)

private lemma amplitude_bounds (k : ℕ) {u v : ℝ} (hv : 0 ≤ v) (hu : v ≤ u) :
    amplitude k u ≤ envelope v k ∧ amplitude k u * oddMode k ≤ envelope v k ∧
    amplitude k u * oddMode k ^ 2 ≤ envelope v k := by
  have hp := mode_pos k
  have h1 := mode_one_le k
  have h2 : oddMode k ≤ oddMode k ^ 2 := by nlinarith [mul_nonneg hp.le (sub_nonneg.mpr h1)]
  have hd : damping k u ≤ exp (-v * oddMode k) := by
    apply exp_le_exp.mpr
    nlinarith [mul_nonneg (sq_nonneg (oddMode k)) (sub_nonneg.mpr hu),
      mul_nonneg hv (sub_nonneg.mpr h2)]
  have hb : amplitude k u * oddMode k ^ 2 ≤ envelope v k := calc
    _ = 4 / π * (oddMode k * damping k u) := by unfold amplitude; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd hp.le) (by positivity)
  have hA := (amplitude_pos k u).le
  exact ⟨le_trans (by
    nlinarith [mul_nonneg hA (sub_nonneg.mpr h1), mul_nonneg hA (sub_nonneg.mpr h2)]) hb,
    le_trans (mul_le_mul_of_nonneg_left h2 hA) hb, hb⟩

private lemma trig_bound {a b C : ℝ} (ha : 0 ≤ a) (hab : a ≤ C) (h : |b| ≤ 1) :
    ‖a*b‖ ≤ C := by
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ha]
  exact (mul_le_of_le_one_right ha h).trans hab

private lemma sine_abs (k : ℕ) (x : ℝ) : |sineMode k x| ≤ 1 := abs_sin_le_one _

private lemma profile_sum {u : ℝ} (hu : 0 < u) (x : ℝ) :
    Summable (fun k => amplitude k u * sineMode k x) :=
  (envelope_sum hu).of_norm_bounded fun k =>
    trig_bound (amplitude_pos k u).le (amplitude_bounds k hu.le le_rfl).1 (sine_abs k x)

private def flux (u x : ℝ) := ∑' k, (amplitude k u * oddMode k) * cos (oddMode k * x)
private def laplacian (u x : ℝ) := ∑' k, -(amplitude k u * oddMode k ^ 2 * sineMode k x)

private lemma flux_term_bound (k : ℕ) {u : ℝ} (hu : 0 < u) (x : ℝ) :
    ‖(amplitude k u * oddMode k) * cos (oddMode k * x)‖ ≤ envelope u k :=
  trig_bound (mul_nonneg (amplitude_pos k u).le (mode_pos k).le)
    (amplitude_bounds k hu.le le_rfl).2.1 (abs_cos_le_one _)

private lemma laplacian_bound (k : ℕ) {v u : ℝ} (hv : 0 ≤ v) (hu : v ≤ u) (x : ℝ) :
    ‖-(amplitude k u * oddMode k ^ 2 * sineMode k x)‖ ≤ envelope v k := by
  rw [norm_neg]
  exact trig_bound (mul_nonneg (amplitude_pos k u).le (sq_nonneg _))
    (amplitude_bounds k hv hu).2.2 (sine_abs k x)

private lemma profile_dx {u : ℝ} (hu : 0 < u) (x : ℝ) : HasDerivAt (profile u) (flux u x) x := by
  apply hasDerivAt_tsum (g := fun k y => amplitude k u * sineMode k y)
    (g' := fun k y => amplitude k u * oddMode k * cos (oddMode k * y))
    (y₀ := x) (envelope_sum hu) (hg0 := profile_sum hu x)
  · intro k y
    apply ((((hasDerivAt_id y).const_mul (oddMode k)).sin).const_mul (amplitude k u)).congr_deriv
    simp only [id_eq, mul_one]
    ring
  · exact fun k y => flux_term_bound k hu y

private lemma flux_dx {u : ℝ} (hu : 0 < u) (x : ℝ) : HasDerivAt (flux u) (laplacian u x) x := by
  apply hasDerivAt_tsum (g := fun k y => amplitude k u * oddMode k * cos (oddMode k * y))
    (g' := fun k y => -(amplitude k u * oddMode k ^ 2 * sineMode k y))
    (y₀ := x) (envelope_sum hu)
    (hg0 := (envelope_sum hu).of_norm_bounded fun k => flux_term_bound k hu x)
  · intro k y
    apply ((((hasDerivAt_id y).const_mul (oddMode k)).cos).const_mul
      (amplitude k u * oddMode k)).congr_deriv
    simp only [id_eq, mul_one, sineMode]
    ring
  · exact fun k y => laplacian_bound k hu.le le_rfl y

private lemma profile_dt {u : ℝ} (hu : 0 < u) (x : ℝ) :
    HasDerivAt (fun v => profile v x) (laplacian u x) u := by
  have hh : 0 < u/2 := by positivity
  have hm : u ∈ Ioi (u/2) := by exact half_lt_self hu
  apply hasDerivAt_tsum_of_isPreconnected (g := fun k v => amplitude k v * sineMode k x)
    (g' := fun k v => -(amplitude k v * oddMode k ^ 2 * sineMode k x))
    (envelope_sum hh) isOpen_Ioi isPreconnected_Ioi
    (hy₀ := hm) (hg0 := profile_sum hu x) (hy := hm)
  · intro k v _
    apply (((((hasDerivAt_id v).const_mul (-(oddMode k^2))).exp).const_mul
      (4 / π / oddMode k)).mul_const (sineMode k x)).congr_deriv
    simp only [id_eq, mul_one, amplitude, damping]
    ring
  · exact fun k _ hv => laplacian_bound k hh.le (le_of_lt hv) x

/-- Time-dependent survival profile along the tube. -/
def tubeProfile (L D t s : ℝ) :=
  if t = 0 then (if s ∈ Ioo 0 L then 1 else 0)
  else profile (t / terminalTime L D) (π / L * s)

/-- The initial profile equals one in the tube interior. -/
theorem initial_interior {L s : ℝ} (hs : s ∈ Ioo 0 L) (D : ℝ) :
    tubeProfile L D 0 s = 1 := by simp [tubeProfile, hs]

/-- The summed field solves the heat equation at each positive time. -/
theorem tube_heat_equation {L D t : ℝ} (hL : 0 < L) (hD : 0 < D) (ht : 0 < t) (s : ℝ) :
    deriv (fun v => tubeProfile L D v s) t =
      D * deriv (deriv (tubeProfile L D t)) s := by
  let tau := terminalTime L D
  have htau : 0 < tau := by dsimp [tau, terminalTime]; positivity
  have hu := div_pos ht htau
  have dx (y : ℝ) := (hasDerivAt_id y).const_mul (π / L)
  have spatial : deriv (tubeProfile L D t) = fun y =>
      flux (t/tau) (π/L*y) * (π/L) := by
    funext y
    have heq : tubeProfile L D t = fun z => profile (t/tau) (π/L*z) := by
      funext z
      simp [tubeProfile, ht.ne', tau]
    rw [heq]
    simpa only [Function.comp_def, id_eq, mul_one] using ((profile_dx hu _).comp y (dx y)).deriv
  rw [spatial]
  have hxx := (((flux_dx hu _).comp s (dx s)).mul_const (π/L)).deriv
  have htime := ((profile_dt hu (π/L*s)).comp t ((hasDerivAt_id t).div_const tau)).deriv
  have eqn : (fun v => tubeProfile L D v s) =ᶠ[𝓝 t] (fun v => profile (v/tau) (π/L*s)) := by
    filter_upwards [lt_mem_nhds ht] with v hv
    simp [tubeProfile, (ne_of_gt hv), tau]
  rw [eqn.deriv_eq]
  simp only [Function.comp_def, id_eq, mul_one] at htime hxx
  rw [htime, hxx]
  dsimp [tau, terminalTime]
  field_simp

private lemma odd_nat (k : ℕ) : oddMode k = ((2*k+1 : ℕ) : ℝ) := by simp [oddMode]

/-- The profile vanishes at both absorbing ends. -/
theorem absorbing_ends {L : ℝ} (hL : 0 < L) (D t : ℝ) :
    tubeProfile L D t 0 = 0 ∧ tubeProfile L D t L = 0 := by
  have hs k : sin (oddMode k * π) = 0 := by rw [odd_nat, sin_nat_mul_pi]
  by_cases ht : t = 0
  · simp [tubeProfile, ht]
  · simp [tubeProfile, ht, profile, sineMode, div_mul_cancel₀ _ hL.ne', hs]

private lemma sine_integral (k : ℕ) :
    (∫ x in (0 : ℝ)..π, sineMode k x) = 2 / oddMode k := by
  unfold sineMode
  rw [intervalIntegral.integral_comp_mul_left sin (mode_pos k).ne', integral_sin]
  rw [mul_zero, cos_zero, odd_nat, cos_nat_mul_pi, pow_add, pow_mul]
  norm_num [smul_eq_mul]
  ring

/-- Projection of the constant initial condition. Even sine modes vanish. -/
theorem uniform_sine_coefficient {p : ℕ} (hp : 0 < p) :
    2/π * (∫ x : ℝ in 0..π, 1 * sin (p*x)) =
      if Odd p then 4/π/(p : ℝ) else 0 := by
  have hp' : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  simp only [one_mul]
  rw [intervalIntegral.integral_comp_mul_left sin hp', integral_sin]
  simp only [mul_zero, cos_zero, cos_nat_mul_pi, smul_eq_mul]
  rcases Nat.even_or_odd p with he | ho
  · simp [he.neg_one_pow, Nat.not_odd_iff_even.mpr he]
  · simp [ho, ho.neg_one_pow]
    ring

/-- Projection of the initial condition gives the mode amplitude. -/
theorem amplitude_from_initial_projection (k : ℕ) (u : ℝ) :
    amplitude k u = ((2/π) * ∫ x in (0:ℝ)..π, sineMode k x) * damping k u := by
  rw [sine_integral]
  unfold amplitude
  ring

private lemma cosine_integral (n : ℤ) :
    (∫ x : ℝ in 0..π, cos ((n:ℝ)*x)) = if n = 0 then π else 0 := by
  split_ifs with h
  · simp [h]
  · have hn : (n:ℝ) ≠ 0 := by exact_mod_cast h
    rw [intervalIntegral.integral_comp_mul_left cos hn, integral_cos]
    simp [sin_int_mul_pi]

private lemma sine_orthogonal (j k : ℕ) :
    (∫ x in (0:ℝ)..π, sineMode j x * sineMode k x) = if j=k then π/2 else 0 := by
  let m := (2*(j:ℤ)+1)
  let n := (2*(k:ℤ)+1)
  have hm : (m:ℝ) = oddMode j := by simp [m, oddMode]
  have hn : (n:ℝ) = oddMode k := by simp [n, oddMode]
  have hsum : m+n ≠ 0 := by dsimp [m,n]; omega
  have hsub : m-n = 0 ↔ j=k := by dsimp [m,n]; omega
  have eqn x : sineMode j x * sineMode k x =
      (cos (((m-n:ℤ):ℝ)*x) - cos (((m+n:ℤ):ℝ)*x))/2 := by
    simp only [Int.cast_sub, Int.cast_add, sub_mul, add_mul, hm, hn, sineMode]
    linarith [two_mul_sin_mul_sin (oddMode j*x) (oddMode k*x)]
  simp_rw [eqn]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_sub
    (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop),
    cosine_integral, cosine_integral]
  simp [hsum, hsub]
  split_ifs <;> simp_all

/-- Integrate the heat series against any continuous spatial observable. -/
private lemma profile_pair {u : ℝ} (hu : 0 < u) {f : ℝ → ℝ} (hf : Continuous f) :
    (∫ x in (0:ℝ)..π, profile u x * f x) =
      ∑' k, amplitude k u * ∫ x in (0:ℝ)..π, sineMode k x * f x := by
  let F := fun k x => amplitude k u * sineMode k x * f x
  have cont k : Continuous (F k) := by unfold F sineMode; fun_prop
  have hi k : IntegrableOn (F k) (Ioc 0 π) := ((cont k).intervalIntegrable 0 π).1
  obtain ⟨C, hC⟩ := (isCompact_Icc (α := ℝ) (a := 0) (b :=
    π)).exists_bound_of_continuousOn hf.continuousOn
  have hbound k : (∫ x in Ioc 0 π, ‖F k x‖) ≤ envelope u k * C * π := by
    rw [← intervalIntegral.integral_of_le pi_pos.le]
    calc
      _ ≤ ∫ _ : ℝ in 0..π, envelope u k * C := by
        apply intervalIntegral.integral_mono_on pi_pos.le ((cont k).norm.intervalIntegrable ..)
          (continuous_const.intervalIntegrable ..)
        intro x hx
        exact (norm_mul_le _ _).trans (mul_le_mul
          (trig_bound (amplitude_pos k u).le (amplitude_bounds k hu.le le_rfl).1 (sine_abs k x))
          (hC x hx) (norm_nonneg _) ((amplitude_pos k u).le.trans
            (amplitude_bounds k hu.le le_rfl).1))
      _ = _ := by simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]; ring
  have hs := integral_tsum_of_summable_integral_norm hi (Summable.of_nonneg_of_le
    (fun _ => integral_nonneg (fun _ => norm_nonneg _)) hbound
      (((envelope_sum hu).mul_right C).mul_right π))
  rw [← intervalIntegral.integral_of_le pi_pos.le] at hs
  simp_rw [← intervalIntegral.integral_of_le pi_pos.le] at hs
  convert hs.symm using 1
  · apply intervalIntegral.integral_congr
    intro x _
    simp [F, profile, tsum_mul_right]
  · apply tsum_congr
    intro k
    simp only [F, mul_assoc, intervalIntegral.integral_const_mul]

private lemma profile_mass {u : ℝ} (hu : 0 < u) :
    (∫ x in (0:ℝ)..π, profile u x) = π * survival 1 u := by
  have hp := profile_pair hu (f := fun _ => 1) continuous_const
  simp only [mul_one, sine_integral] at hp
  rw [hp, survival, div_one, ← tsum_mul_left]
  apply tsum_congr
  intro k
  unfold amplitude weight
  have := mode_pos k
  field_simp
  ring

/-- Survival is the spatial mean of the tube profile. -/
theorem survival_is_spatial_average {L D t : ℝ} (hL : 0 < L) (hD : 0 < D) (ht : 0 < t) :
    (∫ s in (0:ℝ)..L, tubeProfile L D t s) / L = survival (terminalTime L D) t := by
  have htau : 0 < terminalTime L D := by unfold terminalTime; positivity
  simp only [tubeProfile, ite_false, ht.ne']
  rw [intervalIntegral.integral_comp_mul_left _ (div_pos pi_pos hL).ne', mul_zero,
    div_mul_cancel₀ _ hL.ne', profile_mass (div_pos ht htau)]
  simp [survival, smul_eq_mul]
  field_simp

private lemma profile_projection {u : ℝ} (hu : 0 < u) (k : ℕ) :
    (∫ x in (0:ℝ)..π, profile u x * sineMode k x) = amplitude k u * (π/2) := by
  rw [profile_pair hu (by unfold sineMode; fun_prop)]
  simp_rw [sine_orthogonal]
  rw [tsum_eq_single k (fun i hi => by simp [hi])]
  simp

private lemma profile_energy {u : ℝ} (hu : 0 < u) :
    (∫ x in (0:ℝ)..π, profile u x ^ 2) = π * survival 1 (2*u) := by
  have hc : Continuous (profile u) :=
    continuous_iff_continuousAt.mpr fun x => (profile_dx hu x).continuousAt
  simp only [sq, profile_pair hu hc]
  conv_lhs => arg 1; ext k; arg 2; arg 1; ext x; rw [mul_comm]
  simp_rw [profile_projection hu]
  rw [survival, div_one, ← tsum_mul_left]
  apply tsum_congr
  intro k
  have hd : damping k (2*u) = damping k u ^ 2 := by
    unfold damping
    rw [← exp_natCast_mul]
    push_cast
    ring_nf
  rw [hd]
  unfold amplitude weight
  have := mode_pos k
  field_simp
  ring

private lemma mass_limit {a : ℝ} (ha : 0 ≤ a) :
    Tendsto (fun u => survival 1 (a*u)) (𝓝[>] 0) (𝓝 1) := by
  change Tendsto (fun u => ∑' k, weight k * damping k (a*u/1)) _ _
  simp only [div_one]
  conv_rhs => rw [← weights_sum.tsum_eq]
  apply tendsto_tsum_of_dominated_convergence (bound := weight) weights_sum.summable
  · intro k
    have h : Continuous (fun u => weight k * damping k (a*u)) := by unfold damping; fun_prop
    simpa [damping] using ((h.continuousAt (x := 0)).tendsto.mono_left (nhdsWithin_le_nhds (s :=
      Ioi 0)))
  · filter_upwards [self_mem_nhdsWithin] with u hu k
    rw [Real.norm_of_nonneg (show 0 ≤ weight k * damping k (a*u) from mul_nonneg
      (weight_pos k).le (exp_pos _).le)]
    exact mul_le_of_le_one_right (weight_pos k).le (damping_le_one k (mul_nonneg ha (le_of_lt hu)))

private lemma initial_error {u : ℝ} (hu : 0 < u) :
    (∫ x in (0:ℝ)..π, (profile u x - 1)^2) =
      π * survival 1 (2*u) - 2 * (π * survival 1 u) + π := by
  have hc : Continuous (profile u) :=
    continuous_iff_continuousAt.mpr fun x => (profile_dx hu x).continuousAt
  have eqn x : (profile u x - 1)^2 = (profile u x ^ 2 - 2 * profile u x) + 1 := by ring
  simp_rw [eqn]
  rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
    (continuous_const.intervalIntegrable ..), intervalIntegral.integral_sub
    (f := fun x => profile u x ^ 2) (g := fun x => 2 * profile u x)
    (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop),
    intervalIntegral.integral_const_mul, profile_energy hu, profile_mass hu]
  simp

/-- Uniform initial data in the mean-square sense on the physical tube. The two
absorbing endpoints have zero length measure. -/
theorem uniform_initial_trace {L D : ℝ} (hL : 0 < L) (hD : 0 < D) :
    Tendsto (fun t => (∫ s in (0:ℝ)..L, (tubeProfile L D t s - 1)^2) / L) (𝓝[>] 0) (𝓝 0) := by
  let tau := terminalTime L D
  have htau : 0 < tau := by unfold tau terminalTime; positivity
  have hscale : Tendsto (fun t : ℝ => t/tau) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa using ((continuous_id.div_const tau).continuousAt (x :=
        (0:ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    · filter_upwards [self_mem_nhdsWithin] with t ht using div_pos ht htau
  have hsingle : Tendsto (survival 1) (𝓝[>] 0) (𝓝 1) := by
    simpa using mass_limit (a := 1) zero_le_one
  have h := ((((mass_limit (a := 2) (by norm_num)).const_mul π).sub
    ((hsingle.const_mul π).const_mul 2)).add_const π).div_const π
  have hz : (π * 1 - 2 * (π * 1) + π) / π = 0 := by ring
  rw [hz] at h
  apply (h.comp hscale).congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  dsimp only [Function.comp_apply]
  rw [← initial_error (div_pos ht htau)]
  simp only [tubeProfile, ite_false, (ne_of_gt (show 0 < t from ht))]
  rw [intervalIntegral.integral_comp_mul_left (fun x => (profile (t/tau) x-1)^2)
      (div_pos pi_pos hL).ne', mul_zero, div_mul_cancel₀ _ hL.ne']
  simp only [smul_eq_mul]
  field_simp

end
end FormalChem.PolymerAndSoftMatter.ReptationDynamics
