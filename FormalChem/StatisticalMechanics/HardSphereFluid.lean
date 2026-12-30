module

public import FormalChem.StatisticalMechanics.StructureFactor
public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Hard-sphere Percus–Yevick and Carnahan–Starling equations

The Wertheim–Thiele core polynomial for the direct correlation of the
Percus–Yevick fluid is verified against the two core Baxter integral equations.
The hard-core condition and continuity of the cavity function determine the exterior
contact limit. Integration of the spatial Ornstein–Zernike equation connects
the polynomial to the zero-wave structure factor. The module verifies
the fixed `1/3–2/3` Carnahan–Starling weighting
identity combining the Percus–Yevick virial and compressibility pressure routes
(any affine combination preserves the shared exact low-order coefficients 4 and 10).

Packing fraction is number density times the volume of one particle. Virial
coefficients below use this volume as their unit. The exact second and third
coefficients are evaluated separately from excluded-volume and overlap integrals.

## Physical Scope
- Quantities use the units and types declared by this module.
- Positivity and regularity hypotheses mark its admissible regime.
- Equations follow the stated coordinates and constitutive conventions.
- Results cover the finite or asymptotic regime in their hypotheses.
- Behavior outside those hypotheses is not inferred by these results.
-/

@[expose] public section

namespace FormalChem.StatisticalMechanics.HardSphereFluid

noncomputable section

open Real MeasureTheory Set Filter
open scoped Topology Convolution
open FormalChem.StatisticalMechanics.StructureFactor

/-- Volume of a single sphere. -/
def particleVolume (σ : ℝ) := π * σ ^ 3 / 6

/-- First Percus–Yevick coefficient. -/
def lambdaOne (η : ℝ) := (1 + 2 * η) ^ 2 / (1 - η) ^ 4

/-- Second Percus–Yevick coefficient. -/
def lambdaTwo (η : ℝ) := -(1 + η / 2) ^ 2 / (1 - η) ^ 4

/-- Polynomial inside the hard core. -/
def corePolynomial (η σ r : ℝ) :=
  -lambdaOne η - 6 * η * lambdaTwo η * (r / σ) -
    (η / 2) * lambdaOne η * (r / σ) ^ 3

/-- Physical radii are nonnegative. The contact point uses the interior convention. -/
def directCorrelation (η σ r : ℝ) := if r ≤ σ then corePolynomial η σ r else 0

/-- In diameter units the Baxter factor q vanishes at the edge of the core.
Its derivative is affine. The density factor 2πρσ³ is 12η in these units. -/
private def baxterA (η : ℝ) := (1 + 2 * η) / (1 - η) ^ 2
private def baxterB (η : ℝ) := -(3 * η / 2) / (1 - η) ^ 2

/-- Baxter factor of the hard-sphere solution. -/
@[no_expose] def baxterFactor (η s : ℝ) :=
  baxterA η / 2 * (s ^ 2 - 1) + baxterB η * (s - 1)

private theorem baxter_derivative (η s : ℝ) :
    HasDerivAt (baxterFactor η) (baxterA η * s + baxterB η) s := by
  apply ((((hasDerivAt_pow 2 s).sub_const 1).const_mul (baxterA η / 2)).add
    (((hasDerivAt_id s).sub_const 1).const_mul (baxterB η))).congr_deriv
  dsimp
  ring

private theorem affine_quadratic_integral (l u a b c d e : ℝ) :
    (∫ s in l..u, (a * s + b) * (c * s ^ 2 + d * s + e)) =
      a * c * ((u ^ 4 - l ^ 4) / 4) + (a * d + b * c) * ((u ^ 3 - l ^ 3) / 3) +
      (a * e + b * d) * ((u ^ 2 - l ^ 2) / 2) + b * e * (u - l) := by
  calc
    _ = ∫ s in l..u, a * c * s ^ 3 + (a * d + b * c) * s ^ 2 + (a * e + b * d) * s ^ 1 + b * e := by
      apply intervalIntegral.integral_congr
      intro s _
      dsimp
      ring
    _ = _ := by
      repeat rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) ..)
        (Continuous.intervalIntegrable (by fun_prop) ..)]
      simp only [intervalIntegral.integral_const_mul, integral_pow,
        intervalIntegral.integral_const, smul_eq_mul]
      ring

/-- Check the core polynomial against both Baxter equations in units σ = 1.
In the first equation the hard-core condition gives h(|r−s|) = −1 almost
everywhere on the integration interval. The second equation reconstructs rc(r)
from the same factor. -/
theorem wertheim_thiele_core_solution {η : ℝ} (h : η < 1) {r : ℝ} (hr : r ∈ Icc 0 1) :
    deriv (baxterFactor η) r =
      r + 12 * η * ∫ s in 0..1, (s - r) * baxterFactor η s ∧
    r * directCorrelation η 1 r = -deriv (baxterFactor η) r +
      12 * η * ∫ s in r..1, deriv (baxterFactor η) s * baxterFactor η (s - r) := by
  let a := baxterA η
  let b := baxterB η
  have q (s t : ℝ) : baxterFactor η (s - t) =
      a / 2 * s ^ 2 + (b - a * t) * s + (a / 2 * (t ^ 2 - 1) - b * (t + 1)) := by
    unfold baxterFactor
    dsimp [a, b]
    ring
  have i₁ : (∫ s in 0..1, (s - r) * baxterFactor η s) =
      ∫ s in 0..1, (1 * s + (-r)) * (a / 2 * s ^ 2 + b * s + (-a / 2 - b)) := by
    apply intervalIntegral.integral_congr
    intro s _
    dsimp only
    rw [← sub_zero s, q s 0]
    ring
  simp_rw [(baxter_derivative η _).deriv]
  rw [i₁, affine_quadratic_integral]
  simp_rw [q _ r]
  change _ ∧ _ = _ + _ * ∫ s in r..1, (a * s + b) * _
  rw [affine_quadratic_integral]
  simp only [directCorrelation, ite_eq_left hr.2, corePolynomial, lambdaOne, lambdaTwo,
    a, b, baxterA, baxterB]
  constructor <;> field_simp [sub_ne_zero.mpr h.ne'] <;> ring

/-- Percus–Yevick contact value. -/
def pyContact (η : ℝ) := (1 + η / 2) / (1 - η) ^ 2

/-- Value of the core polynomial at contact. -/
theorem core_contact {η σ : ℝ} (hσ : 0 < σ) (hη : η < 1) :
    -corePolynomial η σ σ = pyContact η := by
  unfold corePolynomial lambdaOne lambdaTwo pyContact
  field_simp [hσ.ne', sub_ne_zero.mpr hη.ne']
  ring

/-- Match the two one-sided limits of y = g − c. No value of g at contact is prescribed. -/
theorem py_contact_limit {η σ : ℝ} {g y : ℝ → ℝ} (hσ : 0 < σ) (hη : η < 1)
    (hard : ∀ r ∈ Ioo 0 σ, g r = 0)
    (cavity : ∀ r ≠ σ, y r = g r - directCorrelation η σ r) (hy : ContinuousAt y σ) :
    Tendsto g (𝓝[>] σ) (𝓝 (pyContact η)) := by
  have hl : Tendsto y (𝓝[<] σ) (𝓝 (-corePolynomial η σ σ)) := by
    have hc : Continuous (fun r => -corePolynomial η σ r) := by unfold corePolynomial; fun_prop
    apply hc.continuousAt.continuousWithinAt.tendsto.congr'
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hσ)] with r hr hr0
    rw [cavity r (ne_of_lt hr), hard r ⟨hr0, hr⟩, directCorrelation,
      ite_eq_left (le_of_lt hr), zero_sub]
  have he := tendsto_nhds_unique (hy.tendsto.mono_left nhdsWithin_le_nhds) hl
  rw [← core_contact hσ hη, ← he]
  apply (hy.tendsto.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  rw [cavity r (ne_of_gt hr), directCorrelation, ite_eq_right (not_le.mpr hr), sub_zero]

/-- Shell integration of the constant, linear and cubic core terms. -/
theorem py_radial_integral (η : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    (∫ r in 0..σ, 4 * π * r ^ 2 * directCorrelation η σ r) =
      -π * σ ^ 3 / 3 * (4 * lambdaOne η + 18 * η * lambdaTwo η + η * lambdaOne η) := by
  let a := -4 * π * lambdaOne η
  let b := -24 * π * η * lambdaTwo η / σ
  let d := -2 * π * η * lambdaOne η / σ ^ 3
  calc
    _ = ∫ r in 0..σ, a * r ^ 2 + b * r ^ 3 + d * r ^ 5 := by
      apply intervalIntegral.integral_congr_Ioo_of_le hσ.le
      intro r hr
      simp only [directCorrelation, ite_eq_left hr.2.le, corePolynomial, a, b, d]
      ring
    _ = _ := by
      repeat rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) ..)
        (Continuous.intervalIntegrable (by fun_prop) ..)]
      simp only [intervalIntegral.integral_const_mul, integral_pow]
      dsimp [a, b, d]
      field_simp [hσ.ne']
      ring

private theorem radial_restriction (η σ : ℝ) :
    (fun r => r ^ 2 * directCorrelation η σ r) =
      (Iic σ).indicator (fun r => r ^ 2 * corePolynomial η σ r) := by
  funext r
  simp [directCorrelation, indicator, mul_ite]

private theorem spatial_integrable (η σ : ℝ) :
    Integrable (fun x : Space => directCorrelation η σ ‖x‖) := by
  rw [radial_integrable_iff, radial_restriction,
    integrableOn_indicator_iff measurableSet_Iic.nullMeasurableSet,
    inter_comm, Ioi_inter_Iic]
  exact (show Continuous (fun r => r ^ 2 * corePolynomial η σ r) by
    unfold corePolynomial; fun_prop).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self

/-- Spatial integral of the direct correlation. -/
theorem spatial_direct_integral (η : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    (∫ x : Space, directCorrelation η σ ‖x‖) =
      ∫ r in 0..σ, 4 * π * r ^ 2 * directCorrelation η σ r := by
  have dim : Module.finrank ℝ Space = 3 := by
    rw [(WithLp.linearEquiv 2 ℝ (ℝ × ℂ)).finrank_eq, Module.finrank_prod]
    simp
  have ball : volume.real (Metric.ball (0 : Space) 1) = π * 4 / 3 := by
    norm_num [Measure.real, InnerProductSpace.volume_ball_of_dim_odd (k := 1) dim, dim,
      ENNReal.toReal_ofReal (show 0 ≤ π * 4 / 3 by positivity)]
  rw [integral_fun_norm_addHaar (volume : Measure Space), dim, ball]
  simp only [Nat.reduceSub, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
  simp_rw [mul_assoc (4 * π), intervalIntegral.integral_const_mul]
  rw [intervalIntegral.integral_of_le hσ.le, radial_restriction,
    integral_indicator measurableSet_Iic,
    Measure.restrict_restrict measurableSet_Iic, inter_comm, Ioi_inter_Iic]
  rw [integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
    inter_eq_right.mpr Ioc_subset_Iic_self]
  ring

/-- Compressibility equation for the Percus–Yevick solution. -/
theorem py_compressibility_equation {ρ σ η : ℝ} (hσ : 0 < σ) (hη : η < 1)
    (packing : ρ * particleVolume σ = η) :
    1 - ρ * (∫ x : Space, directCorrelation η σ ‖x‖) = lambdaOne η := by
  rw [spatial_direct_integral η hσ, py_radial_integral η hσ]
  unfold particleVolume at packing
  have h : ρ * (π * σ ^ 3 / 3) = 2 * η := by linarith [packing]
  simp only [neg_mul, neg_div, mul_neg, sub_neg_eq_add, ← mul_assoc]
  rw [h]
  unfold lambdaOne lambdaTwo
  field_simp [sub_ne_zero.mpr hη.ne']
  ring

/-- The real-space OZ equation for the total pair correlation h = g − 1. -/
def OrnsteinZernike (ρ : ℝ) (g c : Space → ℝ) : Prop :=
  totalCorrelation g =ᵐ[volume] fun x =>
    c x + ρ * (c ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] totalCorrelation g) x

private theorem integrated_oz {ρ : ℝ} {g c : Space → ℝ}
    (hc : Integrable c) (hg : Integrable (totalCorrelation g)) (oz : OrnsteinZernike ρ g c) :
    (∫ x, totalCorrelation g x) = (∫ x, c x) + ρ * ((∫ x, c x) * ∫ x, totalCorrelation g x) := by
  let L := ContinuousLinearMap.mul ℝ ℝ
  refine (integral_congr_ae oz).trans ?_
  refine (integral_add hc ((hc.integrable_convolution L hg).const_mul ρ)).trans ?_
  apply congrArg ((∫ x, c x) + ·)
  exact (integral_const_mul ρ _).trans (congrArg (ρ * ·) (integral_convolution L hc hg))

private theorem oz_product {ρ h c : ℝ} (eqn : h = c + ρ * (c * h)) :
    (1 + ρ * h) * (1 - ρ * c) = 1 := by
  linear_combination ρ * eqn

/-- Inverse structure factor in terms of the direct correlation. -/
theorem inverse_structure_factor {ρ σ η : ℝ} {g : Space → ℝ}
    (hσ : 0 < σ) (hη : η < 1) (packing : ρ * particleVolume σ = η)
    (hg : Integrable (totalCorrelation g))
    (oz : OrnsteinZernike ρ g (fun x => directCorrelation η σ ‖x‖)) :
    1 / (structureFactor ρ g 0).re = (1 + 2 * η) ^ 2 / (1 - η) ^ 4 := by
  let c := fun x : Space => directCorrelation η σ ‖x‖
  have hc : Integrable c := spatial_integrable η σ
  have hm := oz_product (integrated_oz hc hg oz)
  rw [structureFactor_zero, Complex.ofReal_re]
  change 1 / _ = lambdaOne η
  rw [← py_compressibility_equation hσ hη packing]
  exact (eq_div_iff (left_ne_zero_of_mul_eq_one hm)).2 (by simpa only [mul_comm] using hm) |>.symm

/-- Thermodynamic compressibility from the zero mode. -/
theorem py_thermodynamic_compressibility (M : StructureFactorModel) {σ η : ℝ}
    (hσ : 0 < σ) (hη : η < 1) (packing : M.ρ * particleVolume σ = η)
    (oz : OrnsteinZernike M.ρ M.g (fun x => directCorrelation η σ ‖x‖)) :
    1 / (M.ρ * M.kB * M.T * M.κ) = lambdaOne η := by
  have hi := inverse_structure_factor hσ hη packing M.correlation_integrable oz
  obtain ⟨hS, hV⟩ := compressibility_sum_rule M
  simpa only [hS, hV, Complex.ofReal_re, lambdaOne] using hi

/-- Virial-route compressibility factor. -/
def pyVirial (η : ℝ) := 1 + 4 * η * pyContact η

/-- Compressibility-route factor. -/
def pyCompressibility (η : ℝ) := (1 + η + η ^ 2) / (1 - η) ^ 3

/-- Carnahan–Starling compressibility factor. -/
def carnahanStarling (η : ℝ) := (1 + η + η ^ 2 - η ^ 3) / (1 - η) ^ 3

/-- Equation of state from the virial route. -/
theorem py_virial_eos {η : ℝ} (h : η < 1) :
    pyVirial η = (1 + 2 * η + 3 * η ^ 2) / (1 - η) ^ 2 := by
  unfold pyVirial pyContact
  field_simp [sub_ne_zero.mpr h.ne']
  ring

/-- Derivative of the reduced pressure. -/
theorem py_pressure_derivative {η : ℝ} (h : η < 1) :
    HasDerivAt (fun x => x * pyCompressibility x) (lambdaOne η) η := by
  have X := hasDerivAt_id η
  apply (X.mul (((X.const_add 1).add (X.pow 2)).div ((X.const_sub 1).pow 3)
    (pow_ne_zero _ (sub_ne_zero.mpr h.ne')))).congr_deriv
  dsimp [lambdaOne]
  field_simp [sub_ne_zero.mpr h.ne']
  ring

private theorem continuous_ratio {f : ℝ → ℝ} (n : ℕ) {x : ℝ} (hx : x < 1)
    (hf : Continuous f) : ContinuousAt (fun y => f y / (1 - y) ^ n) x :=
  hf.continuousAt.div ((continuousAt_const.sub continuousAt_id).pow n)
    (pow_ne_zero n (sub_ne_zero.mpr hx.ne'))

/-- Integrated pressure from the compressibility route. -/
theorem py_pressure_integral {η : ℝ} (h0 : 0 ≤ η) (h1 : η < 1) :
    (∫ x in 0..η, lambdaOne x) = η * pyCompressibility η := by
  have h (x) (hx : x ∈ uIcc 0 η) : x < 1 := ((uIcc_of_le h0 ▸ hx).2).trans_lt h1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx => py_pressure_derivative (h x hx))]
  · simp
  · apply ContinuousOn.intervalIntegrable
    intro x hx
    exact (continuous_ratio (f := fun z => (1 + 2 * z) ^ 2) 4 (h x hx)
      (by fun_prop)).continuousWithinAt

/-- Equation of state from the compressibility route. -/
theorem py_compressibility_eos {η : ℝ} (h0 : 0 < η) (h1 : η < 1) :
    (∫ x in 0..η, lambdaOne x) / η = (1 + η + η ^ 2) / (1 - η) ^ 3 := by
  rw [py_pressure_integral h0.le h1, mul_div_cancel_left₀ _ h0.ne', pyCompressibility]

/-- Carnahan–Starling interpolation between the two routes. -/
theorem cs_interpolation {η : ℝ} (h : η < 1) :
    carnahanStarling η = (1 / 3) * pyVirial η + (2 / 3) * pyCompressibility η := by
  rw [py_virial_eos h]
  unfold carnahanStarling pyCompressibility
  field_simp [sub_ne_zero.mpr h.ne']
  ring

/-- Strict bounds from the two Percus–Yevick routes. -/
theorem cs_strict_bracket {η : ℝ} (hp : 0 < η) (h : η < 1) :
    pyVirial η < carnahanStarling η ∧ carnahanStarling η < pyCompressibility η := by
  have hd : pyCompressibility η - pyVirial η = 3 * η ^ 3 / (1 - η) ^ 3 := by
    rw [py_virial_eos h]
    unfold pyCompressibility
    field_simp [sub_ne_zero.mpr h.ne']
    ring
  have : 0 < pyCompressibility η - pyVirial η := hd ▸
    div_pos (by positivity) (pow_pos (sub_pos.mpr h) _)
  rw [cs_interpolation h]
  constructor <;> linarith

/-- The k = 0 term in the sum vanishes, leaving the separate ideal-gas constant. -/
theorem cs_virial_series {η : ℝ} (h : |η| < 1) :
    HasSum (fun k : ℕ => ((k : ℝ) ^ 2 + 3 * k) * η ^ k) (carnahanStarling η - 1) := by
  have hn : ‖η‖ < 1 := h
  have hd := sub_ne_zero.mpr ((le_abs_self η).trans_lt h).ne'
  convert (hasSum_sq_mul_geometric_of_norm_lt_one hn).add
    ((hasSum_coe_mul_geometric_of_norm_lt_one hn).mul_left 3) using 1
  · funext k
    ring
  · unfold carnahanStarling
    field_simp [hd]
    ring

/-- Carnahan–Starling contact value. -/
def csContact (η : ℝ) := (1 - η / 2) / (1 - η) ^ 3

/-- Contact relation for the Carnahan–Starling pressure. -/
theorem cs_contact_relation {η : ℝ} (h : η < 1) :
    carnahanStarling η = 1 + 4 * η * csContact η := by
  unfold carnahanStarling csContact
  field_simp [sub_ne_zero.mpr h.ne']
  ring

/-- Contact value determined by the pressure. -/
theorem cs_contact_from_pressure {η g : ℝ} (h0 : 0 < η) (h1 : η < 1)
    (virial : carnahanStarling η = 1 + 4 * η * g) :
    g = (1 - η / 2) / (1 - η) ^ 3 := by
  have he := cs_contact_relation h1
  rw [virial, add_right_inj] at he
  exact mul_left_cancel₀ (show 4 * η ≠ 0 by positivity) he

/-- Two equal excluded balls at separation r overlap in two spherical caps.
At axial distance z from the corresponding center, the disk area is π(σ²−z²). -/
def excludedOverlap (σ r : ℝ) := 2 * ∫ z in (r / 2)..σ, π * (σ ^ 2 - z ^ 2)

private theorem overlap_volume (σ r : ℝ) :
    excludedOverlap σ r = π * (4 * σ ^ 3 / 3 - σ ^ 2 * r + r ^ 3 / 12) := by
  unfold excludedOverlap
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
    (Continuous.intervalIntegrable (by fun_prop) ..)
    (Continuous.intervalIntegrable (by fun_prop) ..),
    intervalIntegral.integral_const, integral_pow]
  simp only [smul_eq_mul]
  ring

/-- The two-particle Mayer integral is half the excluded volume. The triangle
integral for B₃ integrates the overlap of two exclusion balls over separation
r < σ with symmetry factor 1 / 3. -/
theorem hard_sphere_virial_integrals {σ : ℝ} (hσ : 0 < σ) :
    ((1 / 2) * (∫ r in 0..σ, 4 * π * r ^ 2)) / particleVolume σ = 4 ∧
    ((1 / 3) * (∫ r in 0..σ, 4 * π * r ^ 2 * excludedOverlap σ r)) /
      particleVolume σ ^ 2 = 10 := by
  have hi : (∫ r in 0..σ, 4 * π * r ^ 2 * excludedOverlap σ r) =
      ∫ r in 0..σ, (16 * π ^ 2 * σ ^ 3 / 3) * r ^ 2 -
        (4 * π ^ 2 * σ ^ 2) * r ^ 3 + (π ^ 2 / 3) * r ^ 5 := by
    apply intervalIntegral.integral_congr
    intro r _
    dsimp only
    rw [overlap_volume]
    ring
  rw [hi, intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) ..)
    (Continuous.intervalIntegrable (by fun_prop) ..), intervalIntegral.integral_sub
    (Continuous.intervalIntegrable (by fun_prop) ..)
    (Continuous.intervalIntegrable (by fun_prop) ..)]
  simp only [intervalIntegral.integral_const_mul, integral_pow, particleVolume]
  constructor <;> field_simp [pi_ne_zero, hσ.ne'] <;> ring

/-- The continuous remainder certifies the coefficients through order η³. -/
def VirialExpansion (Z : ℝ → ℝ) (b₁ b₂ b₃ b₄ : ℝ) : Prop :=
  ∃ R : ℝ → ℝ, ContinuousAt R 0 ∧ ∀ η < 1,
    Z η = b₁ + b₂ * η + b₃ * η ^ 2 + b₄ * η ^ 3 + η ^ 4 * R η

private theorem cs_expansion : VirialExpansion carnahanStarling 1 4 10 18 := by
  refine ⟨fun x => (28 - 44 * x + 18 * x ^ 2) / (1 - x) ^ 3, ?_, ?_⟩
  · exact continuous_ratio 3 zero_lt_one (by fun_prop)
  · intro η h
    simp only [carnahanStarling]
    field_simp [sub_ne_zero.mpr h.ne']
    ring

private theorem virial_expansion : VirialExpansion pyVirial 1 4 10 16 := by
  refine ⟨fun x => (22 - 16 * x) / (1 - x) ^ 2, ?_, ?_⟩
  · exact continuous_ratio 2 zero_lt_one (by fun_prop)
  · intro η h
    simp only [pyVirial, pyContact]
    field_simp [sub_ne_zero.mpr h.ne']
    ring

private theorem compressibility_expansion : VirialExpansion pyCompressibility 1 4 10 19 := by
  refine ⟨fun x => (31 - 47 * x + 19 * x ^ 2) / (1 - x) ^ 3, ?_, ?_⟩
  · exact continuous_ratio 3 zero_lt_one (by fun_prop)
  · intro η h
    simp only [pyCompressibility]
    field_simp [sub_ne_zero.mpr h.ne']
    ring

/-- Initial virial coefficients. -/
theorem virial_coefficients :
    VirialExpansion carnahanStarling 1 4 10 18 ∧
    VirialExpansion pyVirial 1 4 10 16 ∧ VirialExpansion pyCompressibility 1 4 10 19 := by
  exact ⟨cs_expansion, virial_expansion, compressibility_expansion⟩

/-- Excess Helmholtz energy in reduced units. -/
def excessHelmholtz (η : ℝ) := η * (4 - 3 * η) / (1 - η) ^ 2

private theorem excess_derivative {x : ℝ} (h : x < 1) :
    HasDerivAt excessHelmholtz ((4 - 2 * x) / (1 - x) ^ 3) x := by
  have X := hasDerivAt_id x
  apply ((X.mul ((X.const_mul 3).const_sub 4)).div ((X.const_sub 1).pow 2)
    (pow_ne_zero _ (sub_ne_zero.mpr h.ne'))).congr_deriv
  dsimp
  field_simp [sub_ne_zero.mpr h.ne']
  ring

/-- Excess energy from the Carnahan–Starling equation. -/
theorem cs_excess_free_energy {η : ℝ} (h0 : 0 ≤ η) (h1 : η < 1) :
    (∫ x in 0..η, (carnahanStarling x - 1) / x) = excessHelmholtz η := by
  have h (x) (hx : x ∈ uIcc 0 η) : x < 1 := ((uIcc_of_le h0 ▸ hx).2).trans_lt h1
  calc
    _ = ∫ x in 0..η, (4 - 2 * x) / (1 - x) ^ 3 := by
      apply intervalIntegral.integral_congr_Ioo_of_le h0
      intro x hx
      unfold carnahanStarling
      field_simp [hx.1.ne', sub_ne_zero.mpr (hx.2.trans h1).ne']
      ring
    _ = _ := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx => excess_derivative (h x hx))]
      · simp [excessHelmholtz]
      · apply ContinuousOn.intervalIntegrable
        intro x hx
        exact (continuous_ratio (f := fun z => 4 - 2 * z) 3 (h x hx)
          (by fun_prop)).continuousWithinAt

private theorem cs_derivative {x : ℝ} (h : x < 1) :
    HasDerivAt carnahanStarling ((4 + 2 * x * (2 - x)) / (1 - x) ^ 4) x := by
  have X := hasDerivAt_id x
  apply ((((X.const_add 1).add (X.pow 2)).sub (X.pow 3)).div ((X.const_sub 1).pow 3)
    (pow_ne_zero _ (sub_ne_zero.mpr h.ne'))).congr_deriv
  dsimp
  field_simp [sub_ne_zero.mpr h.ne']
  ring

private theorem cs_slope_pos {x : ℝ} (hx : x ∈ Ioo 0 1) : 0 < deriv carnahanStarling x := by
  rw [(cs_derivative hx.2).deriv]
  have h₂ : 0 < 2 - x := by linarith [hx.2]
  have h₁ := sub_pos.mpr hx.2
  have h₀ := hx.1
  positivity

/-- The compressibility factor increases with packing fraction. -/
theorem cs_strict_mono : StrictMonoOn carnahanStarling (Ioo 0 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioo ..)
    (fun x hx => (cs_derivative hx.2).continuousAt.continuousWithinAt)
  intro x hx
  exact cs_slope_pos (interior_subset hx)

/-- Mechanical stability throughout the physical interval. -/
theorem cs_mechanical_stability {η : ℝ} (hη : η ∈ Ioo 0 1) :
    0 < deriv (fun x => x * carnahanStarling x) η := by
  have hs := cs_slope_pos hη
  have he := (cs_derivative hη.2).deriv
  have hp : 0 < carnahanStarling η := by
    have h := cs_contact_relation hη.2
    have h₁ := sub_pos.mpr hη.2
    have h₂ : 0 < 1 - η / 2 := by linarith [hη.2]
    have h₀ := hη.1
    rw [h]
    unfold csContact
    positivity
  change 0 < deriv (id * carnahanStarling) η
  rw [((hasDerivAt_id η).mul (cs_derivative hη.2)).deriv]
  simp only [id_eq, one_mul, ← he]
  exact add_pos hp (mul_pos hη.1 hs)

end

end FormalChem.StatisticalMechanics.HardSphereFluid
