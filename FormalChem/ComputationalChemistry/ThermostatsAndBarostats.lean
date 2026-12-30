module

public import Chemlib.StatisticalMechanics.BoltzmannGibbs
public import Mathlib.Analysis.InnerProductSpace.MeanErgodic
public import Mathlib.Dynamics.Ergodic.Function
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Thermostats, barostats and canonical sampling

## ThermostatBarostatModel

Mass and Boltzmann's constant are one. The Nosé–Hoover and Kramers equations below
describe one momentum coordinate in a differentiable potential. The thermostat inertia
and inverse temperature are positive. The auxiliary coordinate η integrates the friction
ξ. The physical-plus-thermostat energy weights the reduced space (q,p,ξ) with respect
to Lebesgue volume. Adding η/β gives the first integral on the enlarged space.
Normalization requires confinement, and the mean-square sampling theorem assumes an ergodic time
step. The Andersen collision leaves position fixed and refreshes a Maxwell momentum.

The NPT example is one classical ideal particle in two dimensions. Integrating over
position gives the area V, and in polar momentum coordinates the area element is
proportional to dK for K = |p|²/2. Constant factors cancel in normalized averages.
External pressure is positive. The instantaneous kinetic pressure is K/V.

## Physical Scope
- Quantities use the units and types declared by this module.
- Positivity and regularity hypotheses mark its admissible regime.
- Equations follow the stated coordinates and constitutive conventions.
- Results cover the finite or asymptotic regime in their hypotheses.
- Behavior outside those hypotheses is not inferred by these results.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal

namespace FormalChem.ComputationalChemistry.ThermostatsAndBarostats

/-- Positive inverse temperature and thermostat mass. -/
structure ThermostatBarostatModel where
  /-- Inverse temperature. -/
  β : ℝ
  /-- Thermostat mass. -/
  Q : ℝ
  beta_pos : 0 < β
  inertia_pos : 0 < Q

/-- Sum of potential, kinetic and thermostat energies. -/
def bathEnergy (U : ℝ → ℝ) (Q q p ξ : ℝ) := U q + p ^ 2 / 2 + Q * ξ ^ 2 / 2

/-- Equilibrium density in the extended variables. -/
def density (U : ℝ → ℝ) (β Q q p ξ : ℝ) := Real.exp (-β * bathEnergy U Q q p ξ)

/-- Position derivative. -/
def qDot (p : ℝ) := p
/-- Momentum derivative including thermostat friction. -/
def pDot (U : ℝ → ℝ) (q p ξ : ℝ) := -deriv U q - ξ * p
/-- Evolution rate of the thermostat variable. -/
def xiDot (β Q p : ℝ) := (p ^ 2 - β⁻¹) / Q

/-- Equations for a thermostatted trajectory. -/
structure IsTrajectory (M : ThermostatBarostatModel) (U q p ξ η : ℝ → ℝ) : Prop where
  position : ∀ t, HasDerivAt q (qDot (p t)) t
  momentum : ∀ t, HasDerivAt p (pDot U (q t) (p t) (ξ t)) t
  friction : ∀ t, HasDerivAt ξ (xiDot M.β M.Q (p t)) t
  bath : ∀ t, HasDerivAt η (ξ t) t

private theorem bathEnergy_rate {M : ThermostatBarostatModel} {U q p ξ η : ℝ → ℝ}
    (hU : Differentiable ℝ U) (h : IsTrajectory M U q p ξ η) (t : ℝ) :
    HasDerivAt (fun s => bathEnergy U M.Q (q s) (p s) (ξ s)) (-ξ t / M.β) t := by
  apply ((((hU _).hasDerivAt.comp t (h.position t)).add (((h.momentum t).pow 2).div_const 2)).add
    ((((h.friction t).pow 2).const_mul M.Q).div_const 2)).congr_deriv
  dsimp [qDot, pDot, xiDot]
  field_simp [M.inertia_pos.ne', M.beta_pos.ne']
  ring

/-- The extended energy is conserved. -/
theorem extendedEnergy_conserved {M : ThermostatBarostatModel} {U q p ξ η : ℝ → ℝ}
    (hU : Differentiable ℝ U) (h : IsTrajectory M U q p ξ η) (s t : ℝ) :
    bathEnergy U M.Q (q s) (p s) (ξ s) + η s / M.β =
      bathEnergy U M.Q (q t) (p t) (ξ t) + η t / M.β := by
  have rate (u : ℝ) : HasDerivAt
      (fun v => bathEnergy U M.Q (q v) (p v) (ξ v) + η v / M.β) 0 u := by
    convert (bathEnergy_rate hU h u).add ((h.bath u).div_const M.β) using 1
    ring
  exact is_const_of_deriv_eq_zero (fun u => (rate u).differentiableAt) (fun u => (rate u).deriv) s t

/-- Cartesian divergence of a three-component current. -/
def divergence (a b c : ℝ → ℝ → ℝ → ℝ) (q p ξ : ℝ) :=
  deriv (fun x => a x p ξ) q + deriv (fun y => b q y ξ) p + deriv (c q p) ξ

private theorem momentum_partial (U : ℝ → ℝ) (q p ξ : ℝ) :
    HasDerivAt (fun y => pDot U q y ξ) (-ξ) p := by
  simpa [pDot] using (hasDerivAt_const p (-deriv U q)).fun_sub ((hasDerivAt_id p).const_mul ξ)

/-- Divergence of the extended phase flow. -/
theorem phaseDivergence_eq (M : ThermostatBarostatModel) (U : ℝ → ℝ) (q p ξ : ℝ) :
    divergence (fun _ y _ => qDot y) (pDot U) (fun _ y _ => xiDot M.β M.Q y) q p ξ = -ξ := by
  simp [divergence, (momentum_partial U q p ξ).deriv]

private theorem density_partials {U : ℝ → ℝ} {q : ℝ} (hU : DifferentiableAt ℝ U q)
    (β Q p ξ : ℝ) :
    HasDerivAt (fun x => density U β Q x p ξ) (density U β Q q p ξ * (-β * deriv U q)) q ∧
    HasDerivAt (fun y => density U β Q q y ξ) (density U β Q q p ξ * (-β * p)) p ∧
    HasDerivAt (density U β Q q p) (density U β Q q p ξ * (-β * Q * ξ)) ξ := by
  refine ⟨?_, ?_, ?_⟩
  · exact (((hU.hasDerivAt.add_const _).add_const _).const_mul (-β)).exp
  · apply (((((((hasDerivAt_id p).pow 2).div_const 2).const_add (U q)).add_const
        (Q * ξ ^ 2 / 2)).const_mul (-β)).exp).congr_deriv
    dsimp [density, bathEnergy]
    ring
  · apply ((((((((hasDerivAt_id ξ).pow 2).const_mul Q).div_const 2).const_add
        (U q + p ^ 2 / 2)).const_mul (-β)).exp)).congr_deriv
    dsimp [density, bathEnergy]
    ring

/-- Stationary continuity equation, evaluated by differentiating the actual fluxes. -/
theorem weightedLiouville_stationary (M : ThermostatBarostatModel) {U : ℝ → ℝ} {q : ℝ}
    (hU : DifferentiableAt ℝ U q) (p ξ : ℝ) :
    let ρ := density U M.β M.Q
    divergence (fun x y z => ρ x y z * qDot y) (fun x y z => ρ x y z * pDot U x y z)
      (fun x y z => ρ x y z * xiDot M.β M.Q y) q p ξ = 0 := by
  obtain ⟨hq, hp, hz⟩ := density_partials hU M.β M.Q p ξ
  dsimp only
  rw [divergence, (hq.mul_const _).deriv, (hp.fun_mul (momentum_partial U q p ξ)).deriv,
    (hz.mul_const _).deriv]
  unfold qDot pDot xiDot
  field_simp [M.beta_pos.ne', M.inertia_pos.ne']
  ring

/-- Integrating out the Gaussian friction coordinate yields the physical Gibbs weight. -/
theorem physical_marginal (M : ThermostatBarostatModel) (U : ℝ → ℝ) (q p : ℝ) :
    (∫ ξ, density U M.β M.Q q p ξ) =
      Real.exp (-M.β * (U q + p ^ 2 / 2)) * Real.sqrt (Real.pi / (M.β * M.Q / 2)) := by
  have factor (ξ : ℝ) : density U M.β M.Q q p ξ =
      Real.exp (-M.β * (U q + p ^ 2 / 2)) * Real.exp (-(M.β * M.Q / 2) * ξ ^ 2) := by
    rw [← Real.exp_add]
    unfold density bathEnergy
    congr 1
    ring
  simp_rw [factor]
  rw [integral_const_mul, integral_gaussian]

/-- Reduced extended phase law, with partition function Z. -/
def gibbsMeasure (M : ThermostatBarostatModel) (U : ℝ → ℝ) (Z : ℝ) : Measure ((ℝ × ℝ) × ℝ) :=
  volume.withDensity (fun z => ENNReal.ofReal (density U M.β M.Q z.1.1 z.1.2 z.2 / Z))

private theorem ergodic_mean {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {T : X → X} (hT : Ergodic T μ)
    (g : Lp ℝ 2 μ) :
    Tendsto (fun n => birkhoffAverage ℝ (Lp.compMeasurePreserving T hT.toMeasurePreserving) id n g)
      atTop (𝓝 ((memLp_const (∫ x, g x ∂μ)).toLp _ : Lp ℝ 2 μ)) := by
  let A := (Lp.compMeasurePreservingₗᵢ (E := ℝ) (p := 2) ℝ T
    hT.toMeasurePreserving).toContinuousLinearMap
  let S := A.eqLocus (1 : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)
  let u : S := S.orthogonalProjectionOnto g
  have fix : Lp.compMeasurePreserving T hT.toMeasurePreserving (u : Lp ℝ 2 μ) = u := u.prop
  have hu := (Lp.coeFn_compMeasurePreserving (u : Lp ℝ 2 μ) hT.toMeasurePreserving).symm
  rw [fix] at hu
  obtain ⟨c, hc⟩ := hT.ae_eq_const_of_ae_eq_comp_ae (Lp.aestronglyMeasurable (u : Lp ℝ 2 μ)) hu
  let one : Lp ℝ 2 μ := (memLp_const (1 : ℝ)).toLp _
  have hone : one =ᵐ[μ] fun _ => (1 : ℝ) := (memLp_const _).coeFn_toLp
  have oneFix : one ∈ S := by
    change Lp.compMeasurePreserving T hT.toMeasurePreserving one = one
    apply Lp.ext
    exact (Lp.coeFn_compMeasurePreserving one hT.toMeasurePreserving).trans
      ((hT.toMeasurePreserving.quasiMeasurePreserving.ae_eq_comp hone).trans hone.symm)
  have integral_inner_one (v : Lp ℝ 2 μ) : inner ℝ v one = ∫ x, v x ∂μ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hone] with x hx
    simp [hx, RCLike.inner_apply]
  have proj := S.inner_orthogonalProjectionOnto_eq_of_mem_right ⟨one, oneFix⟩ g
  change inner ℝ (u : Lp ℝ 2 μ) one = inner ℝ g one at proj
  rw [integral_inner_one, integral_inner_one, integral_congr_ae hc] at proj
  have hcmean : c = ∫ x, g x ∂μ := by
    change (∫ _ : X, c ∂μ) = _ at proj
    simpa using proj
  have eq : (u : Lp ℝ 2 μ) = (memLp_const (∫ x, g x ∂μ)).toLp _ := by
    apply Lp.ext
    exact (hcmean ▸ hc).trans (memLp_const _).coeFn_toLp.symm
  rw [← eq]
  exact A.tendsto_birkhoffAverage_orthogonalProjection
    (LinearIsometry.norm_toContinuousLinearMap_le _) g

/-- For an ergodic time step on normalized extended Gibbs space, the orbit
averages of every square-integrable physical observable converge in L² to its
canonical expectation. Composition on L² is pullback by the time step. -/
theorem ergodic_physical_sampling (M : ThermostatBarostatModel) (U : ℝ → ℝ) (Z : ℝ)
    [IsProbabilityMeasure (gibbsMeasure M U Z)] {T : (ℝ × ℝ) × ℝ → (ℝ × ℝ) × ℝ}
    (hT : Ergodic T (gibbsMeasure M U Z)) (f : ℝ × ℝ → ℝ)
    (hf : MemLp (f ∘ Prod.fst) 2 (gibbsMeasure M U Z)) :
    Tendsto (fun n => birkhoffAverage ℝ
      (Lp.compMeasurePreserving T hT.toMeasurePreserving) id n (hf.toLp _))
      atTop (𝓝 ((memLp_const (∫ z, f z.1 ∂gibbsMeasure M U Z)).toLp _ :
        Lp ℝ 2 (gibbsMeasure M U Z))) := by
  have h := ergodic_mean hT (hf.toLp _)
  have hmean : (∫ z, (hf.toLp _) z ∂gibbsMeasure M U Z) =
      ∫ z, f z.1 ∂gibbsMeasure M U Z := integral_congr_ae hf.coeFn_toLp
  rw [hmean] at h
  exact h

/-- Expected observable after a Poisson collision step at fixed position. -/
def andersen (r Δ : ℝ≥0) (v : ℝ≥0) (f : ℝ → ℝ) (p : ℝ) :=
  let a := Real.exp (-(r : ℝ) * Δ)
  a * f p + (1 - a) * ∫ y, f y ∂gaussianReal 0 v

/-- Every configuration marginal, in particular the Gibbs marginal for U,
is preserved jointly with the conditional Maxwell momentum law. -/
theorem andersen_maxwell_stationary (r Δ v : ℝ≥0) (μ : Measure ℝ) (f : ℝ → ℝ → ℝ)
    (hf : ∀ q, Integrable (f q) (gaussianReal 0 v)) :
    (∫ q, ∫ p, andersen r Δ v (f q) p ∂gaussianReal 0 v ∂μ) =
      ∫ q, ∫ p, f q p ∂gaussianReal 0 v ∂μ := by
  apply integral_congr_ae (ae_of_all _ fun q => ?_)
  unfold andersen
  rw [integral_add ((hf q).const_mul _) (integrable_const _), integral_const_mul]
  simp
  ring

/-- Kramers forward equation in flux form. The diffusion coefficient is σ²/2.
The drag and diffusion parts of the momentum current cancel under σ²β = 2γ. -/
theorem langevin_gibbs_stationary (β γ σ : ℝ) (hFD : σ ^ 2 * β = 2 * γ)
    {U : ℝ → ℝ} {q : ℝ} (hU : Differentiable ℝ U) (p : ℝ) :
    let w := fun x y => density U β 0 x y 0
    deriv (fun x => w x p * p) q +
      deriv (fun y => (-deriv U q - γ * y) * w q y - σ ^ 2 / 2 * deriv (w q) y) p = 0 := by
  dsimp only
  have dq := (density_partials (hU q) β 0 p 0).1
  have dp (y : ℝ) := (density_partials (hU q) β 0 y 0).2.1
  have flux : (fun y => (-deriv U q - γ * y) * density U β 0 q y 0 -
      σ ^ 2 / 2 * deriv (fun u => density U β 0 q u 0) y) =
      fun y => density U β 0 q y 0 * (-deriv U q) := by
    funext y
    rw [(dp y).deriv]
    linear_combination y * density U β 0 q y 0 / 2 * hFD
  rw [flux, (dq.mul_const _).deriv, ((dp p).mul_const _).deriv]
  ring

private def laplaceMoment (r : ℝ) (n : ℕ) :=
  ∫ x in Ioi (0 : ℝ), x ^ n * Real.exp (-(r * x))

private theorem laplaceMoment_eq {r : ℝ} (hr : 0 < r) (n : ℕ) :
    laplaceMoment r n = n.factorial * (1 / r) ^ (n + 1) := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := (n : ℝ) + 1) (by positivity) hr
  rw [add_sub_cancel_right, Real.Gamma_nat_eq_factorial, ← Nat.cast_succ] at h
  simpa only [laplaceMoment, Real.rpow_natCast, mul_comm] using h

/-- Joint expectation with respect to β(βP)² V exp(-βPV) exp(-βK) dK dV.
The zeroth mixed moment below proves normalization. -/
def nptMean (β P : ℝ) (f : ℝ → ℝ → ℝ) :=
  β * (β * P) ^ 2 * ∫ V in Ioi (0 : ℝ), V * Real.exp (-(β * P * V)) *
    ∫ K in Ioi (0 : ℝ), f V K * Real.exp (-(β * K))

/-- Joint volume and kinetic energy moments in the NPT ensemble. -/
theorem npt_mixedMoments {β P : ℝ} (hβ : 0 < β) (hP : 0 < P) (j k : ℕ) :
    nptMean β P (fun V K => V ^ j * K ^ k) =
      (j + 1).factorial * (1 / (β * P)) ^ j * (k.factorial * (1 / β) ^ k) := by
  unfold nptMean
  simp_rw [mul_assoc (_ ^ j), integral_const_mul]
  change _ * ∫ V in Ioi (0 : ℝ), V * Real.exp (-(β * P * V)) *
    (V ^ j * laplaceMoment β k) = _
  have reord (V : ℝ) : V * Real.exp (-(β * P * V)) * (V ^ j * laplaceMoment β k) =
      (V ^ (j + 1) * Real.exp (-(β * P * V))) * laplaceMoment β k := by ring
  simp_rw [reord, integral_mul_const]
  change _ * (laplaceMoment (β * P) (j + 1) * laplaceMoment β k) = _
  rw [laplaceMoment_eq (mul_pos hβ hP), laplaceMoment_eq hβ, pow_succ _ (j+1), pow_succ _ j,
    pow_succ _ k]
  field_simp [hβ.ne', hP.ne']

/-- Isothermal volume susceptibility: ∂⟨V⟩/∂P = -β Var(V). -/
theorem npt_volume_response {β P : ℝ} (hβ : 0 < β) (hP : 0 < P) :
    HasDerivAt (fun p => nptMean β p (fun V _ => V))
      (-β * (nptMean β P (fun V _ => V ^ 2) - nptMean β P (fun V _ => V) ^ 2)) P := by
  have mean (p : ℝ) (hp : 0 < p) : nptMean β p (fun V _ => V) = (2 / β) / p := by
    have h := npt_mixedMoments hβ hp 1 0
    norm_num [Nat.factorial] at h
    rw [h]
    ring
  have m₂ := npt_mixedMoments hβ hP 2 0
  norm_num [Nat.factorial] at m₂
  rw [mean P hP, m₂]
  apply HasDerivAt.congr_of_eventuallyEq _ (Filter.eventuallyEq_iff_exists_mem.mpr
    ⟨Ioi 0, Ioi_mem_nhds hP, fun x hx => mean x hx⟩)
  apply ((hasDerivAt_const P (2 / β)).fun_div (hasDerivAt_id P) hP.ne').congr_deriv
  dsimp
  field_simp [hβ.ne', hP.ne']
  ring

/-- Volume and kinetic energy have zero covariance. -/
theorem npt_volume_kinetic_covariance {β P : ℝ} (hβ : 0 < β) (hP : 0 < P) :
    nptMean β P (fun V K => V * K) -
      nptMean β P (fun V _ => V) * nptMean β P (fun _ K => K) = 0 := by
  have h₁ := npt_mixedMoments hβ hP 1 0
  have h₂ := npt_mixedMoments hβ hP 0 1
  have h₃ := npt_mixedMoments hβ hP 1 1
  simp only [pow_zero, pow_one, one_mul, mul_one] at h₁ h₂ h₃
  rw [h₁, h₂, h₃]
  ring

/-- Mean kinetic pressure in the NPT ensemble. -/
theorem npt_mean_kinetic_pressure {β P : ℝ} (hβ : 0 < β) (hP : 0 < P) :
    nptMean β P (fun V K => K / V) = P := by
  unfold nptMean
  simp_rw [show ∀ K V : ℝ, K / V * Real.exp (-(β * K)) =
    V⁻¹ * (K ^ 1 * Real.exp (-(β * K))) by intros; ring, integral_const_mul]
  have h : (∫ V in Ioi (0 : ℝ), V * Real.exp (-(β * P * V)) * (V⁻¹ * laplaceMoment β 1)) =
      laplaceMoment (β * P) 0 * laplaceMoment β 1 := by
    change _ = (∫ V in Ioi (0 : ℝ), V ^ 0 * Real.exp (-(β * P * V))) * laplaceMoment β 1
    rw [← integral_mul_const]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro V hV
    simp [mul_mul_mul_comm, (show 0 < V from hV).ne']
  change β * (β * P) ^ 2 * (∫ V in Ioi (0 : ℝ), V * Real.exp (-(β * P * V)) *
    (V⁻¹ * laplaceMoment β 1)) = P
  rw [h, laplaceMoment_eq (mul_pos hβ hP), laplaceMoment_eq hβ]
  norm_num
  field_simp [hβ.ne', hP.ne']

/-- Thermal energy law of two independent quadratic momentum coordinates. -/
def kineticMean (β : ℝ) (f : ℝ → ℝ) := β * ∫ K in Ioi (0 : ℝ), f K * Real.exp (-(β * K))

/-- Variance of an observable under the kinetic energy distribution. -/
def kineticVariance (β : ℝ) (f : ℝ → ℝ) :=
  kineticMean β (fun K => (f K - kineticMean β f) ^ 2)

private theorem thermalPolynomial {β : ℝ} (hβ : 0 < β) (a b c : ℝ) :
    kineticMean β (fun K => a * K ^ 2 + b * K + c) =
      a * (2 / β ^ 2) + b / β + c := by
  let mon := fun (n : ℕ) (x : ℝ) => x ^ n * Real.exp (-(β * x))
  have hi (n : ℕ) : IntegrableOn (mon n) (Ioi 0) := by
    have h := integrableOn_rpow_mul_exp_neg_mul_rpow (s :=
      (n : ℝ)) (by linarith [Nat.cast_nonneg (α := ℝ) n])
      (p := 1) zero_lt_one hβ
    simpa [mon] using h
  have expand (x : ℝ) : (a * x ^ 2 + b * x + c) * Real.exp (-(β * x)) =
      (a * mon 2 x + b * mon 1 x) + c * mon 0 x := by dsimp [mon]; ring
  unfold kineticMean
  simp_rw [expand]
  have hab : IntegrableOn (fun x => a * mon 2 x + b * mon 1 x) (Ioi 0) :=
    ((hi 2).const_mul a).add ((hi 1).const_mul b)
  rw [integral_add hab ((hi 0).const_mul c),
    integral_add ((hi 2).const_mul a) ((hi 1).const_mul b)]
  simp_rw [integral_const_mul]
  change β * (a * laplaceMoment β 2 + b * laplaceMoment β 1 + c * laplaceMoment β 0) = _
  simp_rw [laplaceMoment_eq hβ]
  norm_num [Nat.factorial]
  field_simp [hβ.ne']

private theorem affineKineticMoments {β : ℝ} (hβ : 0 < β) (a b : ℝ) :
    kineticMean β (fun K => a * K + b) = a / β + b ∧
    kineticVariance β (fun K => a * K + b) = a ^ 2 / β ^ 2 := by
  have hm := thermalPolynomial hβ 0 a b
  simp only [zero_mul, zero_add] at hm
  refine ⟨hm, ?_⟩
  rw [kineticVariance, hm]
  have h (K : ℝ) : (a * K + b - (a / β + b)) ^ 2 =
      a ^ 2 * K ^ 2 + (-2 * a ^ 2 / β) * K + (a / β) ^ 2 := by ring
  simp_rw [h]
  rw [thermalPolynomial hβ]
  ring

/-- Canonical kinetic energy variance. -/
theorem canonical_kinetic_variance {β : ℝ} (hβ : 0 < β) :
    kineticMean β id = 1 / β ∧ kineticVariance β id = 1 / β ^ 2 := by
  change kineticMean β (fun K => K) = _ ∧ kineticVariance β (fun K => K) = _
  simpa using affineKineticMoments hβ 1 0

/-- The Berendsen energy step with coupling fraction λ = Δt/τ. -/
def berendsen (β coupling K : ℝ) := (1 - coupling) * K + coupling / β

/-- Kinetic energy moments under Berendsen scaling. -/
theorem berendsen_kinetic_moments {β : ℝ} (hβ : 0 < β) (coupling : ℝ) :
    kineticMean β (berendsen β coupling) = 1 / β ∧
      kineticVariance β (berendsen β coupling) = (1 - coupling) ^ 2 * kineticVariance β id := by
  obtain ⟨hm, hv⟩ := affineKineticMoments hβ (1 - coupling) (coupling / β)
  unfold berendsen
  rw [hm, hv, (canonical_kinetic_variance hβ).2]
  constructor <;> ring

/-- Example of a discrepancy from canonical variance. -/
theorem berendsen_variance_counterexample :
    kineticMean 1 (berendsen 1 (1/2)) = kineticMean 1 id ∧
    kineticVariance 1 (berendsen 1 (1/2)) = 1/4 ∧
    kineticVariance 1 (berendsen 1 (1/2)) < kineticVariance 1 id := by
  obtain ⟨hm, hv⟩ := berendsen_kinetic_moments (β := 1) zero_lt_one (1/2)
  obtain ⟨h₁, h₂⟩ := canonical_kinetic_variance (β := 1) zero_lt_one
  norm_num [hm, hv, h₁, h₂]

/-- A global harmonic-potential trajectory with changing friction and nonzero
phase divergence at time one. -/
theorem model_exists : ∃ (M : ThermostatBarostatModel) (q p ξ η : ℝ → ℝ),
    IsTrajectory M (fun x => x ^ 2 / 2) q p ξ η ∧
    divergence (fun _ y _ => qDot y) (pDot (fun x => x ^ 2 / 2))
      (fun _ y _ => xiDot M.β M.Q y) (q 1) (p 1) (ξ 1) ≠ 0 := by
  let M : ThermostatBarostatModel := ⟨1, 1, zero_lt_one, zero_lt_one⟩
  refine ⟨M, fun _ => 0, fun _ => 0, fun t => -t, fun t => -(t^2 / 2), ?_, ?_⟩
  · constructor
    · exact fun t => hasDerivAt_const t 0
    · intro t
      have h := (((hasDerivAt_id (0 : ℝ)).pow 2).div_const 2).deriv
      simpa [pDot, h] using hasDerivAt_const t (0 : ℝ)
    · intro t
      simpa [M, xiDot] using (hasDerivAt_id t).fun_neg
    · intro t
      apply ((((hasDerivAt_id t).pow 2).div_const 2).fun_neg).congr_deriv
      simp
  · rw [phaseDivergence_eq]
    norm_num

/-- Phase compression and ensemble consequences of the thermostat assumptions. -/
theorem ThermostatBarostatModel_bridge (M : ThermostatBarostatModel) (U : ℝ → ℝ) (hU :
  Differentiable ℝ U)
    (q p ξ : ℝ) (hξ : ξ ≠ 0) :
    divergence (fun _ y _ => qDot y) (pDot U) (fun _ y _ => xiDot M.β M.Q y) q p ξ ≠ 0 ∧
    let ρ := density U M.β M.Q
    divergence (fun x y z => ρ x y z * qDot y) (fun x y z => ρ x y z * pDot U x y z)
      (fun x y z => ρ x y z * xiDot M.β M.Q y) q p ξ = 0 :=
  ⟨by rw [phaseDivergence_eq]; exact neg_ne_zero.mpr hξ, weightedLiouville_stationary M (hU q) p ξ⟩

end FormalChem.ComputationalChemistry.ThermostatsAndBarostats
