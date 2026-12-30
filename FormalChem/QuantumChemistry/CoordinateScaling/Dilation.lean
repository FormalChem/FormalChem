module

public import FormalChem.QuantumChemistry.VirialTheorem
public import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Dilation of densities, many-electron states and constrained energies

## Physical Scope
- Quantities use the units and types declared by this module.
- Positivity and regularity hypotheses mark its admissible regime.
- Equations follow the stated coordinates and constitutive conventions.
- Results cover the finite or asymptotic regime in their hypotheses.
- Behavior outside those hypotheses is not inferred by these results.
-/

@[expose] public section

namespace FormalChem.QuantumChemistry.CoordinateScaling

noncomputable section

open MeasureTheory Set Filter
open scoped Topology
open VirialTheorem (Space)

/-- Uniform compression of a three-dimensional density. -/
def scale (a : ℝ) (rho : Space → ℝ) (x : Space) : ℝ := a ^ 3 * rho (a • x)

/-- Unit dilation leaves the density unchanged. -/
theorem scale_one (rho : Space → ℝ) : scale 1 rho = rho := by
  funext x
  simp [scale]

/-- Coordinate scaling preserves total particle number. -/
theorem scale_mass {a : ℝ} (ha : 0 < a) (rho : Space → ℝ) :
    (∫ x, scale a rho x) = ∫ x, rho x := by
  unfold scale
  rw [integral_const_mul, Measure.integral_comp_smul_of_nonneg volume rho a (hR := ha.le)]
  simp [smul_eq_mul, ha.ne']

/-- Weizsäcker gradient energy of a density. -/
def weizsaecker (rho : Space → ℝ) : ℝ :=
  (∫ x, ‖fderiv ℝ rho x‖ ^ 2 / rho x) / 8

/-- The Weizsäcker energy scales quadratically. -/
theorem weizsaecker_scale {a : ℝ} (ha : 0 < a) (rho : Space → ℝ) :
    weizsaecker (scale a rho) = a ^ 2 * weizsaecker rho := by
  have h (x : Space) : ‖fderiv ℝ (scale a rho) x‖ ^ 2 / scale a rho x =
      a ^ 2 * scale a (fun y => ‖fderiv ℝ rho y‖ ^ 2 / rho y) x := by
    change ‖fderiv ℝ ((a ^ 3) • (fun y => rho (a • y))) x‖ ^ 2 / _ = _
    simp only [fderiv_const_smul_field, Pi.smul_apply, fderiv_comp_smul,
      norm_smul, Real.norm_eq_abs,
      abs_of_pos ha, abs_of_pos (pow_pos ha 3), scale]
    simp only [div_eq_mul_inv, mul_inv_rev]
    field_simp [ha.ne']
  unfold weizsaecker
  simp_rw [h]
  rw [integral_const_mul, scale_mass ha]
  ring

/-- Thomas–Fermi kinetic energy functional. -/
def thomasFermi (C : ℝ) (rho : Space → ℝ) : ℝ := C * ∫ x, rho x ^ (5 / 3 : ℝ)

/-- Dirac local exchange functional. -/
def diracExchange (C : ℝ) (rho : Space → ℝ) : ℝ := -C * ∫ x, rho x ^ (4 / 3 : ℝ)

private theorem power_scale {a : ℝ} (ha : 0 < a) (rho : Space → ℝ)
    (hr : ∀ x, 0 ≤ rho x) (p : ℝ) (k : ℕ) (hk : 3 * p = (k : ℝ) + 3) :
    (∫ x, (scale a rho x) ^ p) = a ^ k * ∫ x, rho x ^ p := by
  have h (x : Space) : (scale a rho x) ^ p = a ^ k * scale a (fun y => rho y ^ p) x := by
    unfold scale
    rw [Real.mul_rpow (pow_nonneg ha.le 3) (hr _),
      ← Real.rpow_natCast_mul ha.le, Nat.cast_ofNat, hk, Real.rpow_add ha, Real.rpow_natCast]
    norm_num
    ring
  simp_rw [h]
  rw [integral_const_mul, scale_mass ha]

/-- Thomas–Fermi kinetic energy scales quadratically. -/
theorem thomasFermi_scale {a : ℝ} (ha : 0 < a) (C : ℝ) (rho : Space → ℝ)
    (hr : ∀ x, 0 ≤ rho x) : thomasFermi C (scale a rho) = a ^ 2 * thomasFermi C rho := by
  unfold thomasFermi
  rw [power_scale ha rho hr _ 2 (by norm_num)]
  ring

/-- Dirac exchange scales linearly. -/
theorem diracExchange_scale {a : ℝ} (ha : 0 < a) (C : ℝ) (rho : Space → ℝ)
    (hr : ∀ x, 0 ≤ rho x) : diracExchange C (scale a rho) = a * diracExchange C rho := by
  unfold diracExchange
  rw [power_scale ha rho hr _ 1 (by norm_num)]
  ring

/-- Energy in an external potential. -/
def external (v rho : Space → ℝ) : ℝ := ∫ x, v x * rho x

/-- Transfer a density dilation to the external potential. -/
theorem external_pullback {a : ℝ} (ha : 0 < a) (v rho : Space → ℝ) :
    external v (scale a rho) = ∫ x, v (a⁻¹ • x) * rho x := by
  rw [← scale_mass ha (fun x => v (a⁻¹ • x) * rho x)]
  simp [external, scale, smul_smul, ha.ne', mul_left_comm]

/-- External energy scaling for a homogeneous potential. -/
theorem external_homogeneous {a k : ℝ} (ha : 0 < a) (v rho : Space → ℝ)
    (hv : ∀ b > 0, ∀ x, v (b • x) = b ^ k * v x) :
    external v (scale a rho) = a ^ (-k) * external v rho := by
  rw [external_pullback ha]
  simp_rw [hv _ (inv_pos.mpr ha), mul_assoc, Real.inv_rpow ha.le, ← Real.rpow_neg ha.le]
  exact integral_const_mul _ _

/-- Attraction to a point nucleus. -/
def nuclear (Z : ℝ) := external (fun x => -Z / ‖x‖)

/-- Nuclear attraction scales linearly. -/
theorem nuclear_scale {a : ℝ} (ha : 0 < a) (Z : ℝ) (rho : Space → ℝ) :
    nuclear Z (scale a rho) = a * nuclear Z rho := by
  unfold nuclear
  have h (b : ℝ) (hb : 0 < b) (x : Space) :
      -Z / ‖b • x‖ = b ^ (-1 : ℝ) * (-Z / ‖x‖) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hb, Real.rpow_neg_one]
    ring_nf
  simpa using external_homogeneous ha (fun x => -Z / ‖x‖) rho h

/-- Common two-electron Coulomb integral, in pair-density form. -/
def coulombPair (P : Space → Space → ℝ) : ℝ := ∫ x, ∫ y, P x y / ‖x - y‖

private theorem pair_scale {a : ℝ} (ha : 0 < a) (P Q : Space → Space → ℝ)
    (h : ∀ x y, Q x y = a ^ 6 * P (a • x) (a • y)) : coulombPair Q = a * coulombPair P := by
  have hp (x y : Space) : Q x y / ‖x - y‖ =
      a * (a ^ 3 * scale a (fun z => P (a • x) z / ‖a • x - z‖) y) := by
    rw [h, scale, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos ha]
    simp only [div_eq_mul_inv, mul_inv_rev]
    field_simp [ha.ne']
  unfold coulombPair
  simp_rw [hp, integral_const_mul, scale_mass ha]
  rw [← scale_mass ha (fun x => ∫ y, P x y / ‖x - y‖)]
  simp only [scale, integral_const_mul]

/-- Classical Coulomb self-energy of the density. -/
def hartree (rho : Space → ℝ) : ℝ := coulombPair (fun x y => rho x * rho y) / 2

/-- The Hartree energy scales linearly. -/
theorem hartree_scale {a : ℝ} (ha : 0 < a) (rho : Space → ℝ) :
    hartree (scale a rho) = a * hartree rho := by
  unfold hartree
  rw [pair_scale ha (fun x y => rho x * rho y) _ (by intros; dsimp [scale]; ring)]
  ring

/-- Complex spin orbitals, grouped by spin for the same-spin exchange sum. -/
def exchangeKernel {n : ℕ} (orb : Fin n → Space → ℂ) (x y : Space) : ℂ :=
  ∑ i, orb i x * star (orb i y)

/-- Orbital exchange integral. -/
def fockExchange {n : ℕ} (orb : Fin n → Space → ℂ) : ℝ :=
  -(coulombPair (fun x y => ‖exchangeKernel orb x y‖ ^ 2)) / 2

/-- Norm-preserving dilation of a spatial orbital. -/
def scaleOrbital (a : ℝ) (u : Space → ℂ) (x : Space) : ℂ :=
  (Real.sqrt (a ^ 3) : ℂ) * u (a • x)

/-- Fock exchange scales linearly. -/
theorem fockExchange_scale {n : ℕ} {a : ℝ} (ha : 0 < a) (orb : Fin n → Space → ℂ) :
    fockExchange (fun i => scaleOrbital a (orb i)) = a * fockExchange orb := by
  have hk (x y : Space) : exchangeKernel (fun i => scaleOrbital a (orb i)) x y =
      ((a ^ 3 : ℝ) : ℂ) * exchangeKernel orb (a • x) (a • y) := by
    simp only [exchangeKernel, scaleOrbital, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    have hs : (Real.sqrt (a ^ 3) : ℂ) ^ 2 = ((a ^ 3 : ℝ) : ℂ) := by
      exact_mod_cast Real.sq_sqrt (pow_nonneg ha.le 3)
    simp only [star_mul, Complex.star_def, Complex.conj_ofReal]
    linear_combination (orb i (a • x) * (starRingEnd ℂ) (orb i (a • y))) * hs
  unfold fockExchange
  rw [pair_scale ha (fun x y => ‖exchangeKernel orb x y‖ ^ 2) _ (by
    intro x y
    rw [hk, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (pow_pos ha 3)]
    ring)]
  ring

/-- Cartesian coordinates of all electrons; each complex derivative contributes
its squared modulus to the real Dirichlet form. -/
abbrev Configuration (n : ℕ) := EuclideanSpace ℝ (Fin n × Fin 3)

/-- Dilation of a many-electron wavefunction. -/
def compressState {n : ℕ} (a : ℝ) (u : Configuration n → ℂ) : Configuration n → ℂ :=
  Real.sqrt (a ^ (n * 3)) • (fun x => u (a • x))

/-- Kinetic energy of a many-electron state. -/
def stateKinetic {n : ℕ} (u : Configuration n → ℂ) : ℝ :=
  (∫ x, ∑ j : Fin n × Fin 3, ‖fderiv ℝ u x (EuclideanSpace.single j 1)‖ ^ 2) / 2

private theorem config_mass {n : ℕ} {a : ℝ} (ha : 0 < a) (f : Configuration n → ℝ) :
    (∫ x, a ^ (n * 3) * f (a • x)) = ∫ x, f x := by
  rw [integral_const_mul, Measure.integral_comp_smul_of_nonneg volume f a (hR := ha.le)]
  simp [smul_eq_mul, ha.ne']

/-- Dilation preserves the squared norm of a state. -/
theorem state_mass {n : ℕ} {a : ℝ} (ha : 0 < a) (u : Configuration n → ℂ) :
    (∫ x, ‖compressState a u x‖ ^ 2) = ∫ x, ‖u x‖ ^ 2 := by
  simpa only [compressState, Pi.smul_apply, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (pow_nonneg ha.le _)]
    using config_mass ha (fun x => ‖u x‖ ^ 2)

/-- State kinetic energy scales quadratically. -/
theorem stateKinetic_scale {n : ℕ} {a : ℝ} (ha : 0 < a) (u : Configuration n → ℂ) :
    stateKinetic (compressState a u) = a ^ 2 * stateKinetic u := by
  let q := fun (x : Configuration n) => ∑ j : Fin n × Fin 3,
    ‖fderiv ℝ u x (EuclideanSpace.single j 1)‖ ^ 2
  have h (x : Configuration n) : (∑ j : Fin n × Fin 3,
      ‖fderiv ℝ (compressState a u) x (EuclideanSpace.single j 1)‖ ^ 2) =
      a ^ 2 * (a ^ (n * 3) * q (a • x)) := by
    simp only [compressState, fderiv_const_smul_field, Pi.smul_apply, fderiv_comp_smul,
      smul_apply, norm_smul, Real.norm_eq_abs, abs_of_pos ha,
      abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (pow_nonneg ha.le _),
      q, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  unfold stateKinetic
  simp_rw [h]
  rw [integral_const_mul, config_mass ha q]
  dsimp [q]
  ring

/-- Potential energy expectation in a configuration state. -/
def statePotential {n : ℕ} (W : Configuration n → ℝ) (u : Configuration n → ℂ) : ℝ :=
  ∫ x, W x * ‖u x‖ ^ 2

/-- Potential energy scaling for a Coulomb-type interaction. -/
theorem statePotential_scale {n : ℕ} {a : ℝ} (ha : 0 < a)
    (W : Configuration n → ℝ) (hW : ∀ x, a * W (a • x) = W x)
    (u : Configuration n → ℂ) :
    statePotential W (compressState a u) = a * statePotential W u := by
  have h (x : Configuration n) : W x * ‖compressState a u x‖ ^ 2 =
      a * (a ^ (n * 3) * (W (a • x) * ‖u (a • x)‖ ^ 2)) := by
    simp only [compressState, Pi.smul_apply, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (pow_nonneg ha.le _)]
    linear_combination -(a ^ (n * 3) * ‖u (a • x)‖ ^ 2) * hW x
  unfold statePotential
  simp_rw [h]
  rw [integral_const_mul, config_mass ha (fun x => W x * ‖u x‖ ^ 2)]

/-- Position of electron i in a configuration of n electrons. -/
def position {n : ℕ} (i : Fin n) (x : Configuration n) : Space :=
  WithLp.toLp 2 (fun j => x (i, j))

/-- Projecting to one electron's position commutes with dilation of the configuration. -/
theorem position_smul {n : ℕ} (i : Fin n) (a : ℝ) (x : Configuration n) :
    position i (a • x) = a • position i x := rfl

/-- Count each unordered pair once. -/
def electronRepulsion {n : ℕ} (x : Configuration n) : ℝ :=
  ∑ i : Fin n, ∑ j ∈ Finset.Iio i, ‖position i x - position j x‖⁻¹

/-- Electron repulsion scales linearly under dilation. -/
theorem electronRepulsion_scale {n : ℕ} {a : ℝ} (ha : 0 < a) (x : Configuration n) :
    a * electronRepulsion (a • x) = electronRepulsion x := by
  simp only [electronRepulsion, Finset.mul_sum, position_smul, ← smul_sub,
    norm_smul, Real.norm_eq_abs, abs_of_pos ha, mul_inv_rev]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  field_simp [ha.ne']

/-- Weak one-body marginal: integrate against every bounded continuous test
potential. The sum covers all electrons without a permutation-symmetry assumption. -/
def HasDensity {n : ℕ} (u : Configuration n → ℂ) (rho : Space → ℝ) : Prop :=
  ∀ v : Space → ℝ, Continuous v → (∃ M : ℝ, ∀ x, |v x| ≤ M) →
    (∫ x, (∑ i, v (position i x)) * ‖u x‖ ^ 2) = external v rho

/-- A compressed state realizes the scaled density. -/
theorem HasDensity.compress {n : ℕ} {u : Configuration n → ℂ} {rho : Space → ℝ}
    (hu : HasDensity u rho) {a : ℝ} (ha : 0 < a) :
    HasDensity (compressState a u) (scale a rho) := by
  intro v hv hB
  let w := fun (x : Space) => v (a⁻¹ • x)
  have hw : Continuous w := by dsimp [w]; fun_prop
  obtain ⟨M, hM⟩ := hB
  have hd := hu w hw ⟨M, fun x => hM _⟩
  rw [external_pullback ha]
  change _ = external w rho
  rw [← hd, ← config_mass ha (fun x => (∑ i, w (position i x)) * ‖u x‖ ^ 2)]
  simp only [compressState, Pi.smul_apply, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (pow_nonneg ha.le _),
    w, position_smul, smul_smul, inv_mul_cancel₀ ha.ne', one_smul]
  congr 1
  funext x
  ring

private theorem compress_inverse {n : ℕ} {a : ℝ} (ha : 0 < a) (u : Configuration n → ℂ) :
    compressState a (compressState a⁻¹ u) = u := by
  funext x
  have hs : Real.sqrt (a ^ (n * 3)) ≠ 0 := (Real.sqrt_pos.mpr (pow_pos ha _)).ne'
  simp [compressState, smul_smul, ha.ne', inv_pow, Real.sqrt_inv, hs]

private theorem scale_inverse {a : ℝ} (ha : 0 < a) (rho : Space → ℝ) :
    scale a⁻¹ (scale a rho) = rho := by
  funext x
  simp [scale, smul_smul, ha.ne', inv_pow]

/-- Admissibility can impose normalization, fermionic symmetry and finite
energy. A positive dilation and its inverse preserve these constraints. -/
def fiber {n : ℕ} (A : Set (Configuration n → ℂ)) (rho : Space → ℝ) :=
  {u ∈ A | HasDensity u rho}

/-- Dilation identifies the constrained state spaces. -/
theorem scaled_fiber {n : ℕ} {A : Set (Configuration n → ℂ)}
    (hA : ∀ b > 0, ∀ u ∈ A, compressState b u ∈ A)
    {a : ℝ} (ha : 0 < a) (rho : Space → ℝ) :
    fiber A (scale a rho) = compressState a '' fiber A rho := by
  ext u
  constructor
  · rintro ⟨huA, hur⟩
    have hd := hur.compress (inv_pos.mpr ha)
    rw [scale_inverse ha] at hd
    exact ⟨compressState a⁻¹ u, ⟨hA _ (inv_pos.mpr ha) u huA, hd⟩, compress_inverse ha u⟩
  · rintro ⟨w, ⟨hwA, hwr⟩, rfl⟩
    exact ⟨hA _ ha _ hwA, hwr.compress ha⟩

/-- Noninteracting constrained-search kinetic functional (pure-state version). -/
def constrainedKinetic {n : ℕ} (A : Set (Configuration n → ℂ)) (rho : Space → ℝ) : ℝ :=
  sInf (stateKinetic '' fiber A rho)

/-- Quadratic scaling of the constrained kinetic infimum. -/
theorem constrainedKinetic_scale {n : ℕ} {A : Set (Configuration n → ℂ)}
    (hA : ∀ b > 0, ∀ u ∈ A, compressState b u ∈ A)
    {a : ℝ} (ha : 0 < a) (rho : Space → ℝ) (hne : (fiber A rho).Nonempty) :
    constrainedKinetic A (scale a rho) = a ^ 2 * constrainedKinetic A rho := by
  let B := stateKinetic '' fiber A rho
  have hb : BddBelow B := by
    refine ⟨0, ?_⟩
    rintro _ ⟨u, _, rfl⟩
    unfold stateKinetic
    positivity
  have he : stateKinetic '' fiber A (scale a rho) = (fun t : ℝ => a ^ 2 * t) '' B := by
    rw [scaled_fiber hA ha, image_image, image_image]
    exact image_congr fun u _ => stateKinetic_scale ha u
  unfold constrainedKinetic
  rw [he]
  exact ((OrderIso.mulLeft₀ (a ^ 2) (pow_pos ha 2)).map_csInf' (hne.image _) hb).symm

/-- Interacting constrained search with kinetic and pair Coulomb energies. For physical
applications, `A` must consist of representatives whose classical derivative exists almost
everywhere, whose pointwise `fderiv` agrees there with the Sobolev weak gradient, and whose
kinetic energy density is integrable. -/
def levyLieb {n : ℕ} (A : Set (Configuration n → ℂ)) (rho : Space → ℝ) : ℝ :=
  sInf ((fun u => stateKinetic u + statePotential electronRepulsion u) '' fiber A rho)

/-- Pullback of the exact interacting infimum. The optimized kinetic and
repulsion terms can change minimizers under this change of scale. -/
theorem levyLieb_scale {n : ℕ} {A : Set (Configuration n → ℂ)}
    (hA : ∀ b > 0, ∀ u ∈ A, compressState b u ∈ A)
    {a : ℝ} (ha : 0 < a) (rho : Space → ℝ) :
    levyLieb A (scale a rho) =
      sInf ((fun u => a ^ 2 * stateKinetic u + a * statePotential electronRepulsion u) ''
        fiber A rho) := by
  unfold levyLieb
  rw [scaled_fiber hA ha, image_image]
  congr 1
  apply image_congr
  intro u _
  rw [stateKinetic_scale ha, statePotential_scale ha _ (electronRepulsion_scale ha)]

/-- Directional derivative along x, equivalently x dotted with the gradient. -/
def externalMoment (v rho : Space → ℝ) : ℝ := ∫ x, rho x * fderiv ℝ v x x

/-- Derivative of the potential under coordinate pullback. -/
def pullbackDerivative (v rho : Space → ℝ) (a : ℝ) (x : Space) : ℝ :=
  fderiv ℝ v (a⁻¹ • x) ((-(a ^ 2)⁻¹) • x) * rho x

/-- Local hypotheses for differentiating the pulled-back external integral.
The spatial derivative may fail on a null set, including the Coulomb center. -/
structure ExternalRegular (v rho : Space → ℝ) where
  /-- Admissible dilation factors. -/
  scales : Set ℝ
  /-- Admissible factors contain a neighborhood of one. -/
  neighborhood : scales ∈ 𝓝 1
  /-- Every admissible scale is positive. -/
  positive : scales ⊆ Ioi 0
  /-- Measurability of the scaled integrand near one. -/
  measurable : ∀ᶠ a in 𝓝 (1 : ℝ),
    AEStronglyMeasurable (fun x => v (a⁻¹ • x) * rho x) volume
  /-- Integrability of the original potential energy density. -/
  integrable : Integrable (fun x => v x * rho x)
  /-- Measurability of the derivative at unit scale. -/
  derivativeMeasurable : AEStronglyMeasurable (pullbackDerivative v rho 1) volume
  /-- Spatial differentiability along almost every dilation path. -/
  smooth : ∀ᵐ x ∂volume, ∀ a ∈ scales, DifferentiableAt ℝ v (a⁻¹ • x)
  /-- Common bound on the derivative. -/
  bound : Space → ℝ
  /-- The scale derivatives obey the common bound almost everywhere. -/
  dominated : ∀ᵐ x ∂volume, ∀ a ∈ scales, ‖pullbackDerivative v rho a x‖ ≤ bound x
  /-- The bound is integrable. -/
  boundIntegrable : Integrable bound

/-- Scale derivative of the external energy. -/
theorem external_derivative (v rho : Space → ℝ) (reg : ExternalRegular v rho) :
    HasDerivAt (fun a => external v (scale a rho)) (-externalMoment v rho) 1 := by
  let F := fun (a : ℝ) (x : Space) => v (a⁻¹ • x) * rho x
  have hd : ∀ᵐ x ∂volume, ∀ a ∈ reg.scales,
      HasDerivAt (fun b => F b x) (pullbackDerivative v rho a x) a := by
    filter_upwards [reg.smooth] with x hx
    intro a ha
    have hab : 0 < a := reg.positive ha
    have hs := (hasDerivAt_inv hab.ne').smul_const x
    exact ((hx a ha).hasFDerivAt.comp_hasDerivAt a hs).mul_const (rho x)
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) reg.neighborhood
    reg.measurable (by simpa [F] using reg.integrable) reg.derivativeMeasurable
    reg.dominated reg.boundIntegrable hd).2
  have eqn : (∫ x, pullbackDerivative v rho 1 x) = -externalMoment v rho := by
    simp [pullbackDerivative, externalMoment, mul_comm, integral_neg]
  rw [eqn] at h
  apply h.congr_of_eventuallyEq
  exact (lt_mem_nhds (show (0 : ℝ) < 1 from one_pos)).mono fun a ha =>
    external_pullback ha v rho

end
end FormalChem.QuantumChemistry.CoordinateScaling
