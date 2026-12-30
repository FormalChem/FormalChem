module

public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.MeasureTheory.Integral.Gamma
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Probability.Moments.MGFAnalytic

/-!
# Density of states and the canonical ensemble

For one spinless particle in a Dirichlet box, the continuum count replaces the
positive momentum lattice by its cell density. Reflection into all orthants
gives the full momentum-space factor V / (2 pi hbar)^d. The kinetic sublevel
volume gives the cumulative count; its energy derivative gives the density.

Canonical averages use Lebesgue measure weighted by the density on positive
energies. Differentiation takes place inside the domain of exponential
integrability. Reference: Pathria and Beale, Statistical Mechanics, 3rd ed.,
Ch. 6.

## Physical Scope
- Quantities use the units and types declared by this module.
- Positivity and regularity hypotheses mark its admissible regime.
- Equations follow the stated coordinates and constitutive conventions.
- Results cover the finite or asymptotic regime in their hypotheses.
- Behavior outside those hypotheses is not inferred by these results.
-/

@[expose] public section

namespace FormalChem.StatisticalMechanics.DensityOfStates

noncomputable section
open MeasureTheory Set ProbabilityTheory
open scoped Topology

/-- Momentum space in the given dimension. -/
abbrev Momentum (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- Continuum state count below energy E for box volume V and particle mass m. -/
def freeParticleCount (d : ℕ) (V hbar m E : ℝ) : ℝ :=
  V / (2 * Real.pi * hbar) ^ d *
    volume.real {p : Momentum d | ‖p‖ ^ 2 / (2 * m) < E}

/-- Energy-independent coefficient in the cumulative count. -/
def countCoefficient (d : ℕ) (V hbar m : ℝ) : ℝ :=
  V / (2 * Real.pi * hbar) ^ d * volume.real (Metric.ball (0 : Momentum d) 1) *
    Real.sqrt (2 * m) ^ d

/-- Energy density of free-particle states. -/
def freeParticleDensity (d : ℕ) (V hbar m : ℝ) : ℝ → ℝ :=
  deriv (freeParticleCount d V hbar m)

/-- A kinetic energy sublevel set is a ball. -/
theorem kineticSublevel_eq_ball (d : ℕ) {m : ℝ} (hm : 0 < m) (E : ℝ) :
    {p : Momentum d | ‖p‖ ^ 2 / (2 * m) < E} =
      Metric.ball 0 (Real.sqrt (2 * m * E)) := by
  ext p
  simp only [mem_ofPred_eq, Metric.mem_ball, dist_zero_right, Real.lt_sqrt (norm_nonneg _)]
  rw [div_lt_iff₀ (by positivity), mul_comm E]

/-- Phase volume below a free-particle energy. -/
theorem freeParticleCount_eq (d : ℕ) (V hbar : ℝ) {m E : ℝ} (hm : 0 < m) (hE : 0 < E) :
    freeParticleCount d V hbar m E = countCoefficient d V hbar m * E ^ ((d : ℝ) / 2) := by
  rw [freeParticleCount, kineticSublevel_eq_ball d hm, countCoefficient, measureReal_def,
    Measure.addHaar_ball_of_pos volume _ (Real.sqrt_pos.2 (by positivity)),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), finrank_euclideanSpace,
    Fintype.card_fin, Real.sqrt_mul (by positivity), mul_pow (Real.sqrt (2 * m))]
  have hpow : Real.sqrt E ^ d = E ^ ((d : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hE.le]
    ring_nf
  rw [hpow, measureReal_def]
  ring

/-- Power law for the free-particle density of states. -/
theorem freeParticleDensity_eq (d : ℕ) (V hbar : ℝ) {m E : ℝ} (hm : 0 < m) (hE : 0 < E) :
    freeParticleDensity d V hbar m E =
      (countCoefficient d V hbar m * ((d : ℝ) / 2)) * E ^ ((d : ℝ) / 2 - 1) := by
  have heq : freeParticleCount d V hbar m =ᶠ[nhds E]
      fun e => countCoefficient d V hbar m * e ^ ((d : ℝ) / 2) := by
    filter_upwards [lt_mem_nhds hE] with e he using freeParticleCount_eq d V hbar hm he
  rw [freeParticleDensity, heq.deriv_eq,
    ((Real.hasDerivAt_rpow_const (p := (d : ℝ) / 2) (Or.inl hE.ne')).const_mul _).deriv]
  ring

/-- Three-dimensional density of free-particle states. -/
theorem freeParticleDensity_three (V hbar : ℝ) {m E : ℝ} (hm : 0 < m) (hE : 0 < E) :
    freeParticleDensity 3 V hbar m E = (countCoefficient 3 V hbar m * (3 / 2)) * Real.sqrt E := by
  rw [freeParticleDensity_eq 3 V hbar hm hE, Real.sqrt_eq_rpow]
  norm_num

/-- Laplace integral with inverse temperature b. -/
def partition (g : ℝ → ℝ) (b : ℝ) : ℝ := ∫ E in Ioi 0, g E * Real.exp (-(b * E))

/-- The underlying measure counts states with energy in a given set. -/
def stateMeasure (g : ℝ → ℝ) : Measure ℝ :=
  (volume.restrict (Ioi 0)).withDensity (fun E => ENNReal.ofReal (g E))

/-- The open domain where the Laplace integral can be differentiated. -/
def temperatureDomain (g : ℝ → ℝ) : Set ℝ :=
  interior (integrableExpSet (fun E : ℝ => -E) (stateMeasure g))

/-- Canonical partition function as a Laplace transform. -/
theorem canonicalPartition_eq_laplace {g : ℝ → ℝ} (hg : Measurable g)
    (hn : ∀ E ∈ Ioi 0, 0 ≤ g E) :
    mgf (fun E : ℝ => -E) (stateMeasure g) = partition g := by
  funext b
  rw [mgf, stateMeasure, partition, integral_withDensity_eq_integral_toReal_smul
    (f := fun E => ENNReal.ofReal (g E))
    (ENNReal.measurable_ofReal.comp hg) (Filter.Eventually.of_forall fun _ =>
      ENNReal.ofReal_lt_top)]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro E hE
  simp [ENNReal.toReal_ofReal (hn E hE), mul_neg]

/-- Additive independent energies have a one-sided convolution density. -/
def densityConvolution (g h : ℝ → ℝ) (E : ℝ) : ℝ :=
  if 0 < E then ∫ u in 0..E, g u * h (E - u) else 0

/-- Partition function of a convolution. -/
theorem partition_convolution (g h : ℝ → ℝ) (b : ℝ)
    (hg : IntegrableOn (fun E => g E * Real.exp (-(b * E))) (Ioi 0))
    (hh : IntegrableOn (fun E => h E * Real.exp (-(b * E))) (Ioi 0)) :
    partition (densityConvolution g h) b = partition g b * partition h b := by
  unfold partition
  refine Eq.trans ?_ (integral_posConvolution hg hh (ContinuousLinearMap.mul ℝ ℝ))
  apply setIntegral_congr_fun measurableSet_Ioi
  intro E hE
  dsimp only
  rw [densityConvolution, ite_eq_left (show 0 < E from hE), ← intervalIntegral.integral_mul_const]
  apply intervalIntegral.integral_congr
  intro u _
  simp only [ContinuousLinearMap.mul_apply']
  rw [show -(b * E) = -(b * u) + -(b * (E - u)) by ring, Real.exp_add]
  ring

/-- Canonical average of the energy. -/
def meanEnergy (g : ℝ → ℝ) (b : ℝ) : ℝ :=
  (∫ E, E * Real.exp (-(b * E)) ∂stateMeasure g) / partition g b

/-- Canonical energy variance. -/
def energyVariance (g : ℝ → ℝ) (b : ℝ) : ℝ :=
  (∫ E, (E - meanEnergy g b) ^ 2 * Real.exp (-(b * E)) ∂stateMeasure g) / partition g b

section Canonical
variable {g : ℝ → ℝ} (hg : Measurable g) (hn : ∀ E ∈ Ioi 0, 0 ≤ g E)
variable {b : ℝ}
include hg hn

/-- Positivity of the partition function. -/
theorem partition_pos (hm : stateMeasure g ≠ 0) (hb : b ∈ temperatureDomain g) :
    0 < partition g b := by
  rw [← canonicalPartition_eq_laplace hg hn]
  exact mgf_pos' hm (interior_subset (s := integrableExpSet _ _) hb)

/-- Derivative of the partition function in inverse temperature. -/
theorem partition_hasDerivAt (hb : b ∈ temperatureDomain g) :
    HasDerivAt (partition g) (-(∫ E, E * Real.exp (-(b * E)) ∂stateMeasure g)) b := by
  rw [← canonicalPartition_eq_laplace hg hn]
  simpa only [neg_mul, mul_neg, integral_neg] using hasDerivAt_mgf hb

private theorem logPartition_eq_cgf :
    (fun t => Real.log (partition g t)) = cgf (fun E : ℝ => -E) (stateMeasure g) := by
  rw [← canonicalPartition_eq_laplace hg hn]
  rfl

/-- Mean energy is the negative logarithmic derivative. -/
theorem meanEnergy_eq_neg_deriv_logPartition (hb : b ∈ temperatureDomain g) :
    meanEnergy g b = -deriv (fun t => Real.log (partition g t)) b := by
  rw [logPartition_eq_cgf hg hn, deriv_cgf hb, canonicalPartition_eq_laplace hg hn]
  simp only [meanEnergy, mul_neg, neg_mul, integral_neg, neg_div, neg_neg]

/-- Energy variance is the second logarithmic derivative. -/
theorem energyVariance_eq_second_deriv_logPartition (hb : b ∈ temperatureDomain g) :
    energyVariance g b = iteratedDeriv 2 (fun t => Real.log (partition g t)) b := by
  rw [logPartition_eq_cgf hg hn, iteratedDeriv_two_cgf_eq_integral hb,
    ← logPartition_eq_cgf hg hn, ← neg_eq_iff_eq_neg.mpr (meanEnergy_eq_neg_deriv_logPartition hg hn
      hb),
    canonicalPartition_eq_laplace hg hn]
  simp only [energyVariance, mul_neg, neg_sub_neg, sub_sq_comm (meanEnergy g b)]

/-- Nonnegativity of the curvature of the log partition function. -/
theorem logPartition_second_deriv_nonneg (hb : b ∈ temperatureDomain g) :
    0 ≤ iteratedDeriv 2 (fun t => Real.log (partition g t)) b := by
  rw [← energyVariance_eq_second_deriv_logPartition hg hn hb, energyVariance]
  apply div_nonneg (integral_nonneg fun _ => by positivity)
  rw [← canonicalPartition_eq_laplace hg hn]
  exact integral_nonneg fun _ => (Real.exp_pos _).le

/-- Convexity of the log partition function. -/
theorem logPartition_convexOn :
    ConvexOn ℝ (temperatureDomain g) (fun t => Real.log (partition g t)) := by
  rw [logPartition_eq_cgf hg hn]
  apply convexOn_of_deriv2_nonneg' convex_integrableExpSet.interior
  · exact fun t ht => (analyticAt_cgf ht).differentiableAt.differentiableWithinAt
  · exact fun t ht => (analyticAt_cgf ht).deriv.differentiableAt.differentiableWithinAt
  · intro t ht
    rw [← iteratedDeriv_eq_iterate, ← logPartition_eq_cgf hg hn]
    exact logPartition_second_deriv_nonneg hg hn ht

end Canonical

/-- Partition integral for a power-law density. -/
theorem powerLawPartition_eq (c : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    partition (fun E => c * E ^ (a - 1)) b = c * (b ^ (-a) * Real.Gamma a) := by
  unfold partition
  simp_rw [mul_assoc, integral_const_mul]
  congr 1
  simpa only [Real.rpow_one, neg_mul, sub_add_cancel, div_one, one_div_one, mul_one] using
    integral_rpow_mul_exp_neg_mul_rpow (p := 1) (q := a - 1) zero_lt_one (by linarith) hb

/-- Positivity of the power-law partition integral. -/
theorem powerLawPartition_pos {c a b : ℝ} (hc : 0 < c) (ha : 0 < a) (hb : 0 < b) :
    0 < partition (fun E => c * E ^ (a - 1)) b := by
  rw [powerLawPartition_eq c ha hb]
  exact mul_pos hc (mul_pos (Real.rpow_pos_of_pos hb _) (Real.Gamma_pos_of_pos ha))

/-- Free-particle partition function. -/
theorem freeParticlePartition_eq {d : ℕ} (hd : 0 < d) (V hbar : ℝ) {m b : ℝ}
    (hm : 0 < m) (hb : 0 < b) :
    partition (freeParticleDensity d V hbar m) b =
      (countCoefficient d V hbar m * ((d : ℝ) / 2)) *
        (b ^ (-((d : ℝ) / 2)) * Real.Gamma ((d : ℝ) / 2)) := by
  rw [← powerLawPartition_eq _ (by positivity : 0 < (d : ℝ) / 2) hb]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro E hE
  simp only [freeParticleDensity_eq d V hbar hm hE]

end
end FormalChem.StatisticalMechanics.DensityOfStates
