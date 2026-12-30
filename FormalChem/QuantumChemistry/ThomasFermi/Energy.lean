module

public import FormalChem.QuantumChemistry.CoordinateScaling
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral

/-!
# Thomas–Fermi energy, atomic scaling and Gaussian trial densities

## Physical Scope
- Quantities use the units and types declared by this module.
- Positivity and regularity hypotheses mark its admissible regime.
- Equations follow the stated coordinates and constitutive conventions.
- Results cover the finite or asymptotic regime in their hypotheses.
- Behavior outside those hypotheses is not inferred by these results.
-/

@[expose] public section

namespace FormalChem.QuantumChemistry.ThomasFermi

noncomputable section

open MeasureTheory Set Filter CoordinateScaling
open VirialTheorem (Space)
open scoped Topology

/-- Radius of the occupied Fermi sphere for a local number density. -/
def fermiMomentum (r : ℝ) := (3 * Real.pi ^ 2 * r) ^ (1 / 3 : ℝ)

/-- Spin-unpolarized kinetic coefficient in atomic units. -/
def kineticCoefficient : ℝ := 3 / 10 * (3 * Real.pi ^ 2) ^ (2 / 3 : ℝ)

/-- The Thomas–Fermi kinetic coefficient is positive. -/
theorem kineticCoefficient_pos : 0 < kineticCoefficient := by
  unfold kineticCoefficient
  positivity

/-- The occupied density of states fixes the Fermi radius. -/
theorem fermiSphere_density {r : ℝ} (hr : 0 ≤ r) :
    (∫ k in 0..fermiMomentum r, k ^ 2 / Real.pi ^ 2) = r := by
  rw [intervalIntegral.integral_div, integral_pow]
  have hk : fermiMomentum r ^ 3 = 3 * Real.pi ^ 2 * r := by
    unfold fermiMomentum
    rw [← Real.rpow_mul_natCast (mul_nonneg (by positivity) hr)]
    norm_num
  norm_num [hk]
  field_simp [Real.pi_ne_zero]

/-- Integrate the one-particle energy against the radial density of states. -/
theorem fermiSphere_kinetic {r : ℝ} (hr : 0 ≤ r) :
    (∫ k in 0..fermiMomentum r, (k ^ 2 / 2) * (k ^ 2 / Real.pi ^ 2)) =
      kineticCoefficient * r ^ (5 / 3 : ℝ) := by
  have hk (k : ℝ) : k ^ 2 / 2 * (k ^ 2 / Real.pi ^ 2) = k ^ 4 / (2 * Real.pi ^ 2) := by ring
  simp_rw [hk]
  rw [intervalIntegral.integral_div, integral_pow]
  have hp : 0 < 3 * Real.pi ^ 2 := by positivity
  have he : fermiMomentum r ^ 5 =
      ((3 * Real.pi ^ 2) ^ (2 / 3 : ℝ) * (3 * Real.pi ^ 2)) * r ^ (5 / 3 : ℝ) := by
    unfold fermiMomentum
    rw [← Real.rpow_mul_natCast (mul_nonneg hp.le hr)]
    norm_num
    rw [Real.mul_rpow hp.le hr]
    congr 1
    rw [← Real.rpow_add_one hp.ne']
    norm_num
  norm_num [he, kineticCoefficient]
  field_simp [Real.pi_ne_zero]
  ring

/-- Thomas–Fermi kinetic contribution. -/
def kinetic := thomasFermi kineticCoefficient

/-- Nuclear attraction and classical electron repulsion. -/
def potential (Z : ℝ) (rho : Space → ℝ) := hartree rho + nuclear Z rho

/-- Total atomic Thomas–Fermi energy. -/
def energy (Z : ℝ) (rho : Space → ℝ) := kinetic rho + potential Z rho

/-- Kinetic energy is nonnegative. -/
theorem kinetic_nonneg {rho : Space → ℝ} (hr : 0 ≤ rho) : 0 ≤ kinetic rho :=
  mul_nonneg kineticCoefficient_pos.le (integral_nonneg fun x => Real.rpow_nonneg (hr x) _)

/-- Kinetic energy scales quadratically under compression. -/
theorem kinetic_scale {a : ℝ} (ha : 0 < a) {rho : Space → ℝ} (hr : 0 ≤ rho) :
    kinetic (scale a rho) = a ^ 2 * kinetic rho := thomasFermi_scale ha _ _ hr

/-- Coulomb potential energy scales linearly. -/
theorem potential_scale {a : ℝ} (ha : 0 < a) (Z : ℝ) (rho : Space → ℝ) :
    potential Z (scale a rho) = a * potential Z rho := by
  simp only [potential, hartree_scale ha, nuclear_scale ha, mul_add]

/-- Energy along a dilation is quadratic in the scale. -/
theorem energy_scale {a : ℝ} (ha : 0 < a) (Z : ℝ) {rho : Space → ℝ} (hr : 0 ≤ rho) :
    energy Z (scale a rho) = a ^ 2 * kinetic rho + a * potential Z rho := by
  rw [energy, kinetic_scale ha hr, potential_scale ha]

/-- Dilation stationarity gives the virial identities. -/
theorem stationary_virial (Z : ℝ) {rho : Space → ℝ} (hr : 0 ≤ rho)
    (hs : HasDerivAt (fun a => energy Z (scale a rho)) 0 1) :
    2 * kinetic rho + potential Z rho = 0 ∧ energy Z rho = -kinetic rho ∧
      energy Z rho = potential Z rho / 2 ∧ energy Z rho ≤ 0 := by
  have h := atomic_virial (kinetic rho) (hartree rho) Z rho (hs.congr_of_eventuallyEq (by
    filter_upwards [lt_mem_nhds (show (0 : ℝ) < 1 from one_pos)] with a ha
    rw [energy_scale ha Z hr, nuclear_scale ha]
    unfold potential
    ring))
  exact ⟨h.1, h.2.1, h.2.2, h.2.1.trans_le (neg_nonpos.mpr (kinetic_nonneg hr))⟩

/-- A minimizing density in any dilation-invariant finite-energy class has a
stationary scale orbit at fixed mass. -/
theorem minimizer_stationary {A : Set (Space → ℝ)} {Z N : ℝ} {rho : Space → ℝ}
    (hr : 0 ≤ rho) (hA : ∀ a > 0, scale a rho ∈ A) (hmass : ∫ x, rho x = N)
    (hm : IsMinOn (energy Z) {s ∈ A | ∫ x, s x = N} rho) :
    HasDerivAt (fun a => energy Z (scale a rho)) 0 1 := by
  have hl : IsLocalMin (fun a => energy Z (scale a rho)) 1 := by
    filter_upwards [lt_mem_nhds (show (0 : ℝ) < 1 from one_pos)] with a ha
    simpa only [scale_one] using isMinOn_iff.mp hm (scale a rho) ⟨hA a ha,
      (scale_mass ha rho).trans hmass⟩
  have hd := (((hasDerivAt_id (1 : ℝ)).pow 2).mul_const (kinetic rho)).add
    ((hasDerivAt_id (1 : ℝ)).mul_const (potential Z rho))
  have hd' := hd.congr_of_eventuallyEq (f₁ := fun a => energy Z (scale a rho)) (by
    filter_upwards [lt_mem_nhds (show (0 : ℝ) < 1 from one_pos)] with a ha
    exact energy_scale ha Z hr)
  exact (hl.hasDerivAt_eq_zero hd') ▸ hd'

/-- Positive scale minimizing the dilated energy. -/
theorem optimal_scale {Z : ℝ} {rho : Space → ℝ} (hr : 0 ≤ rho) (hT : 0 < kinetic rho)
    (hV : potential Z rho < 0) :
    let a := -potential Z rho / (2 * kinetic rho)
    0 < a ∧ IsMinOn (fun b => energy Z (scale b rho)) (Ioi 0) a ∧
      energy Z (scale a rho) = -(potential Z rho ^ 2) / (4 * kinetic rho) ∧
      2 * kinetic (scale a rho) + potential Z (scale a rho) = 0 := by
  obtain ⟨ha, hm, _, hv, he, _⟩ := VirialTheorem.coulomb_scaling_minimum hT hV
  have eqn (b : ℝ) (hb : 0 < b) : energy Z (scale b rho) =
      VirialTheorem.scaledEnergy (-1) (kinetic rho) (potential Z rho) b := by
    simp [energy_scale hb Z hr, VirialTheorem.scaledEnergy]
  unfold VirialTheorem.optimalScale at ha hm hv he
  refine ⟨ha, isMinOn_iff.mpr (fun b hb => ?_), (eqn _ ha).trans he, ?_⟩
  · rw [eqn _ ha, eqn _ hb]
    exact isMinOn_iff.mp hm b hb
  · rw [kinetic_scale ha hr, potential_scale ha]
    exact hv

/-- Strict convexity of the five-thirds power. -/
theorem power_strictConvex : StrictConvexOn ℝ (Ici 0) (fun r : ℝ => r ^ (5 / 3 : ℝ)) :=
  strictConvexOn_rpow (by norm_num)

/-- Pointwise linear mixture of densities. -/
def mix (r s : Space → ℝ) (a b : ℝ) (x : Space) := a * r x + b * s x

/-- Strict convexity of the kinetic functional. -/
theorem kinetic_strictConvex {r s : Space → ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hir : Integrable (fun x => r x ^ (5 / 3 : ℝ)))
    (his : Integrable (fun x => s x ^ (5 / 3 : ℝ)))
    (hne : ¬ r =ᵐ[volume] s) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1)
    (hm : AEStronglyMeasurable (fun x => mix r s a b x ^ (5 / 3 : ℝ)) volume) :
    kinetic (mix r s a b) < a * kinetic r + b * kinetic s := by
  let f := fun x => mix r s a b x ^ (5 / 3 : ℝ)
  let g := fun x => a * r x ^ (5 / 3 : ℝ) + b * s x ^ (5 / 3 : ℝ)
  have hle (x) : f x ≤ g x := power_strictConvex.convexOn.2 (hr x) (hs x) ha.le hb.le hab
  have hgi : Integrable g := (hir.const_mul a).add (his.const_mul b)
  have hfi : Integrable f := hgi.mono' hm (Eventually.of_forall fun x => by
    dsimp [f, mix]
    rw [abs_of_nonneg (Real.rpow_nonneg (add_nonneg (mul_nonneg ha.le (hr x))
      (mul_nonneg hb.le (hs x))) _)]
    exact hle x)
  have hlt : (∫ x, f x) < ∫ x, g x := by
    apply lt_of_le_of_ne (integral_mono hfi hgi hle)
    intro he
    apply hne
    filter_upwards [(integral_eq_iff_of_ae_le hfi hgi (.of_forall hle)).mp he] with x hx
    by_contra hn
    exact (ne_of_lt (power_strictConvex.2 (hr x) (hs x) hn ha hb hab)) hx
  unfold kinetic thomasFermi
  convert! mul_lt_mul_of_pos_left hlt kineticCoefficient_pos using 1
  dsimp [g]
  rw [integral_add (hir.const_mul a) (his.const_mul b), integral_const_mul, integral_const_mul]
  ring

/-- Signed directions use the same Coulomb kernel as the physical energy. -/
def pairKernel (r s : Space → ℝ) (p : Space × Space) := r p.1 * s p.2 / ‖p.1 - p.2‖

/-- Electrostatic potential generated by a density. -/
def field (r : Space → ℝ) (x : Space) := ∫ y, r y / ‖x - y‖

/-- Combined nuclear and electronic potential. -/
def effective (Z : ℝ) (r : Space → ℝ) (x : Space) := -Z / ‖x‖ + field r x

/-- Affine variation of a reference density. -/
def line (r d : Space → ℝ) (t : ℝ) (x : Space) := r x + t * d x

/-- Gaussian trial with its amplitude in atomic units. -/
def gaussian (b : ℝ) (x : Space) := Real.exp (-b * ‖x‖ ^ 2)

/-- Mass of a radial Gaussian. -/
theorem gaussian_mass {b : ℝ} (hb : 0 < b) :
    (∫ x, gaussian b x) = (Real.pi / b) ^ (3/2 : ℝ) := by
  simpa [gaussian] using GaussianFourier.integral_rexp_neg_mul_sq_norm (V := Space) hb

/-- Increasing nuclear charge from one to Z multiplies density amplitude by Z
in addition to the particle-preserving compression of ratio Z^(1/3). -/
def atomicDensity (Z : ℝ) (r : Space → ℝ) := fun x => Z * scale (Z ^ (1/3 : ℝ)) r x

/-- Mass scaling under atomic rescaling. -/
theorem atomic_mass {Z : ℝ} (hZ : 0 < Z) (r : Space → ℝ) :
    (∫ x, atomicDensity Z r x) = Z * ∫ x, r x := by
  unfold atomicDensity
  rw [integral_const_mul, scale_mass (Real.rpow_pos_of_pos hZ _)]

private theorem kinetic_amplitude {z : ℝ} (hz : 0 ≤ z) {r : Space → ℝ} (hr : 0 ≤ r) :
    kinetic (fun x => z * r x) = z ^ (5/3 : ℝ) * kinetic r := by
  simp only [kinetic, thomasFermi, Real.mul_rpow hz (hr _), integral_const_mul]
  ring

private theorem potential_amplitude (z : ℝ) (r : Space → ℝ) :
    potential z (fun x => z * r x) = z ^ 2 * potential 1 r := by
  have pair (x y : Space) : z * r x * (z * r y) / ‖x-y‖ =
      z ^ 2 * (r x * r y / ‖x-y‖) := by ring
  have ext' (x : Space) : -z / ‖x‖ * (z * r x) = z ^ 2 * (-1 / ‖x‖ * r x) := by ring
  simp only [potential, hartree, coulombPair, nuclear, external, pair, ext', integral_const_mul]
  ring

/-- Atomic energy scales as charge to the seven-thirds power. -/
theorem atomic_energy {Z : ℝ} (hZ : 0 < Z) {r : Space → ℝ} (hr : 0 ≤ r) :
    energy Z (atomicDensity Z r) = Z ^ (7/3 : ℝ) * energy 1 r := by
  have ha := Real.rpow_pos_of_pos hZ (1/3 : ℝ)
  have hn : 0 ≤ scale (Z ^ (1/3 : ℝ)) r := fun x => mul_nonneg (pow_nonneg ha.le _) (hr _)
  unfold atomicDensity
  rw [energy, kinetic_amplitude hZ.le hn, potential_amplitude,
    kinetic_scale ha hr, potential_scale ha, energy, mul_add, ← mul_assoc, ← mul_assoc,
    ← Real.rpow_mul_natCast hZ.le, ← Real.rpow_add hZ,
    ← Real.rpow_natCast Z 2, ← Real.rpow_add hZ]
  norm_num

private theorem atomic_inverse {Z : ℝ} (hZ : 0 < Z) (r : Space → ℝ) :
    atomicDensity Z (atomicDensity Z⁻¹ r) = r := by
  have ha := (Real.rpow_pos_of_pos hZ (1/3 : ℝ)).ne'
  ext x
  simp [atomicDensity, scale, Real.inv_rpow hZ.le, smul_smul, inv_pow]
  field_simp
  simp

/-- Ground energy in the specified finite-energy class at fixed electron count. -/
def groundEnergy (A : Set (Space → ℝ)) (Z N : ℝ) :=
  sInf (energy Z '' {r ∈ A | ∫ x, r x = N})

/-- Ground energy reduction to unit nuclear charge. -/
theorem atomic_groundEnergy (A : Set (Space → ℝ))
    (positive : ∀ r ∈ A, 0 ≤ r) (stable : ∀ z > 0, ∀ r ∈ A, atomicDensity z r ∈ A)
    {Z N : ℝ} (hZ : 0 < Z) (hne : {r ∈ A | ∫ x, r x = N/Z}.Nonempty)
    (hb : BddBelow (energy 1 '' {r ∈ A | ∫ x, r x = N/Z})) :
    groundEnergy A Z N = Z ^ (7/3 : ℝ) * groundEnergy A 1 (N/Z) := by
  let B := energy 1 '' {r ∈ A | ∫ x, r x = N/Z}
  have hi : energy Z '' {r ∈ A | ∫ x, r x = N} = (fun e => Z ^ (7/3 : ℝ) * e) '' B := by
    ext u
    constructor
    · rintro ⟨r, ⟨hr, hn⟩, rfl⟩
      let s := atomicDensity Z⁻¹ r
      have hs := stable Z⁻¹ (inv_pos.mpr hZ) r hr
      refine ⟨energy 1 s, ⟨s, ⟨hs, ?_⟩, rfl⟩, ?_⟩
      · rw [show (∫ x, s x) = _ from atomic_mass (inv_pos.mpr hZ) r, hn]
        ring
      · change Z ^ (7/3 : ℝ) * energy 1 s = _
        rw [← atomic_energy hZ (positive s hs)]
        simp [s, atomic_inverse hZ]
    · rintro ⟨_, ⟨r, ⟨hr, hn⟩, rfl⟩, rfl⟩
      exact ⟨atomicDensity Z r, ⟨stable Z hZ r hr, by rw [atomic_mass hZ, hn]; field_simp⟩,
        atomic_energy hZ (positive r hr)⟩
  unfold groundEnergy
  rw [hi]
  exact ((OrderIso.mulLeft₀ _ (Real.rpow_pos_of_pos hZ (7/3 : ℝ))).map_csInf'
    (hne.image _) hb).symm

/-- Functional derivative, including the Coulomb potential generated by r. -/
def marginal (Z : ℝ) (r : Space → ℝ) (x : Space) :=
  (5/3 : ℝ) * kineticCoefficient * r x ^ (2/3 : ℝ) + effective Z r x

/-- A test adds unit density on a finite set and removes the same mass
proportionally to the occupied density. -/
def transfer (r : Space → ℝ) (N : ℝ) (s : Set Space) :=
  fun x => s.indicator (fun _ => (1 : ℝ)) x - volume.real s / N * r x

/-- Kinetic energy of the unit Gaussian. -/
theorem gaussian_kinetic : kinetic (gaussian 1) =
    kineticCoefficient * (Real.pi / (5/3)) ^ (3/2 : ℝ) := by
  have eqn (x : Space) : gaussian 1 x ^ (5/3 : ℝ) = gaussian (5/3) x := by
    rw [gaussian, ← Real.exp_mul, gaussian]
    congr 1
    ring
  simp only [kinetic, thomasFermi, eqn, gaussian_mass (by norm_num : (0:ℝ)<5/3)]

private theorem gaussian_over_radius {b : ℝ} (hb : 0 < b) :
    (∫ x : Space, gaussian b x / ‖x‖) = 2 * Real.pi / b := by
  let f := fun t : ℝ => Real.exp (-b * t ^ 2) / t
  change (∫ x : Space, f ‖x‖) = _
  rw [integral_fun_norm_addHaar volume f]
  have he : (∫ t in Ioi (0:ℝ), t ^ 2 * f t) = b⁻¹ / 2 := by
    have h := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := 1) (by norm_num) (by norm_num) hb
    norm_num [Real.rpow_neg_one] at h
    convert! h using 1
    · apply setIntegral_congr_fun measurableSet_Ioi
      intro t ht
      dsimp [f]
      field_simp [(mem_Ioi.mp ht).ne']
    · ring
  norm_num [Measure.real, EuclideanSpace.volume_ball_fin_three, smul_eq_mul, nsmul_eq_mul,
    ENNReal.toReal_ofReal (show 0 ≤ Real.pi * 4 / 3 by positivity)] at *
  rw [he]
  ring

/-- Nuclear attraction of the unit Gaussian. -/
theorem gaussian_nuclear (Z : ℝ) : nuclear Z (gaussian 1) = -Z * (2 * Real.pi) := by
  have eqn (x : Space) : -Z / ‖x‖ * gaussian 1 x = -Z * (gaussian 1 x / ‖x‖) := by ring
  simp only [nuclear, external, eqn, integral_const_mul, gaussian_over_radius one_pos, div_one]

/-- Completing the square in the center coordinate evaluates the two-body integral. -/
private theorem gaussian_pair : Integrable (pairKernel (gaussian 1) (gaussian 1)) ∧
    hartree (gaussian 1) = 2 * Real.pi * (Real.pi / 2) ^ (3/2 : ℝ) := by
  let w := fun z : Space => gaussian (1/2) z / ‖z‖
  let K := fun x z : Space => gaussian 2 (x - (1/2 : ℝ) • z) * w z
  have hw (z) : 0 ≤ w z := div_nonneg (Real.exp_pos _).le (norm_nonneg _)
  have whole (z : Space) : (∫ x, K x z) = (Real.pi / 2) ^ (3/2 : ℝ) * w z := by
    dsimp only [K]
    rw [integral_mul_const, integral_sub_right_eq_self (gaussian 2), gaussian_mass (by norm_num)]
  have iw : Integrable w := .of_integral_ne_zero (by
    change (∫ x : Space, gaussian (1/2) x / ‖x‖) ≠ 0
    rw [gaussian_over_radius (by norm_num)]
    positivity)
  have ig : Integrable (gaussian 2) := Integrable.of_integral_ne_zero (by
    rw [gaussian_mass (by norm_num)]
    positivity)
  have sections (z : Space) : Integrable (fun x => K x z) :=
    (ig.comp_sub_right ((1/2 : ℝ) • z)).mul_const (w z)
  have nonneg (x z : Space) : 0 ≤ K x z := mul_nonneg (Real.exp_pos _).le (hw z)
  have iK : Integrable (Function.uncurry K) (volume.prod volume) := by
    apply (integrable_prod_iff' (f := Function.uncurry K) (μ := volume) (ν := volume) (by
      dsimp [Function.uncurry, K, w, gaussian]
      fun_prop)).mpr
    constructor
    · exact .of_forall sections
    · convert! iw.const_mul ((Real.pi / 2) ^ (3/2 : ℝ)) using 1
      funext z
      simpa only [Function.uncurry_apply_pair, Real.norm_eq_abs,
        abs_of_nonneg (nonneg _ _)] using whole z
  have complete (x z : Space) :
      gaussian 1 x * gaussian 1 (x-z) / ‖x-(x-z)‖ = K x z := by
    simp only [sub_sub_cancel, gaussian, K, w, ← mul_div_assoc, ← Real.exp_add]
    congr 2
    rw [norm_sub_sq_real, norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs]
    norm_num
    ring
  have translate (x : Space) :
      (∫ y, gaussian 1 x * gaussian 1 y / ‖x-y‖) = ∫ z, K x z := by
    rw [← integral_sub_left_eq_self (fun y => gaussian 1 x * gaussian 1 y / ‖x-y‖) volume x]
    simp_rw [complete]
  constructor
  · rw [Measure.volume_eq_prod]
    apply (integrable_prod_iff (f := pairKernel (gaussian 1) (gaussian 1)) (by
      change AEStronglyMeasurable (fun p :
        Space × Space => gaussian 1 p.1 * gaussian 1 p.2 / ‖p.1-p.2‖) _
      unfold gaussian
      apply Measurable.aestronglyMeasurable
      fun_prop)).mpr
    constructor
    · filter_upwards [iK.prod_right_ae] with x hx
      refine (hx.comp_sub_left x).congr (Eventually.of_forall fun y => ?_)
      simpa only [sub_sub_cancel, Function.uncurry_apply_pair, pairKernel] using
        (complete x (x-y)).symm
    · convert! iK.integral_prod_left using 1
      funext x
      have pos (y : Space) : 0 ≤ pairKernel (gaussian 1) (gaussian 1) (x,y) :=
        div_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) (norm_nonneg _)
      simpa only [Real.norm_eq_abs, abs_of_nonneg (pos _)] using! translate x
  · simp only [hartree, coulombPair, translate]
    rw [integral_integral_swap iK]
    simp_rw [whole]
    rw [integral_const_mul]
    dsimp only [w]
    rw [gaussian_over_radius (by norm_num)]
    ring

/-- Hartree energy of the unit Gaussian. -/
theorem gaussian_hartree :
    hartree (gaussian 1) = 2 * Real.pi * (Real.pi / 2) ^ (3/2 : ℝ) := gaussian_pair.2

/-- Choose the positive nuclear charge (π/2)^(3/2) + 1. Its net Coulomb
energy is exactly -2π, so the optimal compression is π/T. -/
theorem gaussian_trial :
    let r := gaussian 1
    let Z := (Real.pi / 2) ^ (3/2 : ℝ) + 1
    let T := kineticCoefficient * (Real.pi / (5/3)) ^ (3/2 : ℝ)
    let a := Real.pi / T
    Integrable r ∧ (∫ x, r x) = Real.pi ^ (3/2 : ℝ) ∧ kinetic r = T ∧
      potential Z r = -(2 * Real.pi) ∧ 0 < a ∧
      IsMinOn (fun b => energy Z (scale b r)) (Ioi 0) a ∧
      energy Z (scale a r) = -(Real.pi ^ 2) / T ∧
      2 * kinetic (scale a r) + potential Z (scale a r) = 0 := by
  dsimp only
  have hm := gaussian_mass (b := 1) one_pos
  rw [div_one] at hm
  have hp (Z : ℝ) : potential Z (gaussian 1) =
      2 * Real.pi * (Real.pi / 2) ^ (3/2 : ℝ) + -Z * (2 * Real.pi) := by
    rw [potential, gaussian_hartree, gaussian_nuclear]
  have hv : potential ((Real.pi / 2) ^ (3/2 : ℝ) + 1) (gaussian 1) = -(2 * Real.pi) := by
    rw [hp]
    ring
  have hT : 0 < kinetic (gaussian 1) := by
    rw [gaussian_kinetic]
    exact mul_pos kineticCoefficient_pos (by positivity)
  obtain ⟨ha, hmin, he, hvir⟩ := optimal_scale (rho := gaussian 1)
    (fun x => (Real.exp_pos _).le) hT (hv.trans_lt (by linarith [Real.pi_pos]))
  rw [hv, gaussian_kinetic] at ha hmin he hvir
  have eqn (t : ℝ) : - -(2 * Real.pi) / (2 * t) = Real.pi / t := by ring
  simp only [eqn] at ha hmin he hvir
  refine ⟨.of_integral_ne_zero (hm.trans_ne (ne_of_gt (by positivity))), hm, gaussian_kinetic,
    hv, ha, hmin, he.trans ?_, hvir⟩
  ring

/-- Physical atomic trial densities with finite mass, local kinetic integral,
nuclear integral, and absolutely integrable Coulomb pair kernel. -/
def finiteDensities : Set (Space → ℝ) := {r | 0 ≤ r ∧ Integrable r ∧
  Integrable (fun x => r x ^ (5/3 : ℝ)) ∧ Integrable (fun x => r x / ‖x‖) ∧
  Integrable (pairKernel r r)}

/-- The unit Gaussian has finite energy. -/
theorem gaussian_mem_finiteDensities : gaussian 1 ∈ finiteDensities := by
  refine ⟨fun x => (Real.exp_pos _).le, .of_integral_ne_zero ?_, .of_integral_ne_zero ?_,
    .of_integral_ne_zero ?_, gaussian_pair.1⟩
  · rw [gaussian_mass one_pos]
    positivity
  · intro hz
    have ht := gaussian_kinetic
    unfold kinetic thomasFermi at ht
    rw [hz, mul_zero] at ht
    exact (mul_pos kineticCoefficient_pos (by positivity)).ne' ht.symm
  · rw [gaussian_over_radius one_pos]
    positivity

end
end FormalChem.QuantumChemistry.ThomasFermi
