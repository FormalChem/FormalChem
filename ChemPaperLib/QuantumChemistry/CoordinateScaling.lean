import ChemPaperLib.QuantumChemistry.VirialTheorem
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Uniform coordinate scaling of density functionals

## ModelAssumptions

Atomic units, positive compression parameters and Lebesgue volume are used throughout.
Physical densities are nonnegative with fixed finite mass and finite energy. The
integral identities also hold with Mathlib's total integral and division conventions.
The smooth kinetic formulas use classical derivatives almost everywhere. The exchange kernel uses a single
same-spin block; unrestricted exchange sums these blocks. The constrained search uses a common
admissible density fiber transported by dilation. Existence, attainment, and
differentiability, where needed, appear as separate hypotheses. Degenerate kinetic
minimizers need not give strict correlation inequalities.

Parr and Yang, *Density-Functional Theory of Atoms and Molecules* (1989).
-/

namespace ChemPaperLib.QuantumChemistry.CoordinateScaling

noncomputable section

open MeasureTheory Set Filter
open scoped Topology
open VirialTheorem (Space)

/-- Uniform compression of a three-dimensional density. -/
def scale (a : ℝ) (rho : Space → ℝ) (x : Space) : ℝ := a ^ 3 * rho (a • x)

theorem scale_one (rho : Space → ℝ) : scale 1 rho = rho := by
  funext x
  simp [scale]

theorem scale_mass {a : ℝ} (ha : 0 < a) (rho : Space → ℝ) :
    (∫ x, scale a rho x) = ∫ x, rho x := by
  unfold scale
  rw [integral_const_mul, Measure.integral_comp_smul_of_nonneg volume rho a (hR := ha.le)]
  simp [smul_eq_mul, ha.ne']

def weizsaecker (rho : Space → ℝ) : ℝ :=
  (∫ x, ‖fderiv ℝ rho x‖ ^ 2 / rho x) / 8

theorem weizsaecker_scale {a : ℝ} (ha : 0 < a) (rho : Space → ℝ) :
    weizsaecker (scale a rho) = a ^ 2 * weizsaecker rho := by
  have h (x : Space) : ‖fderiv ℝ (scale a rho) x‖ ^ 2 / scale a rho x =
      a ^ 2 * scale a (fun y => ‖fderiv ℝ rho y‖ ^ 2 / rho y) x := by
    change ‖fderiv ℝ ((a ^ 3) • (fun y => rho (a • y))) x‖ ^ 2 / _ = _
    simp only [fderiv_const_smul_field, Pi.smul_apply, fderiv_comp_smul, norm_smul, Real.norm_eq_abs,
      abs_of_pos ha, abs_of_pos (pow_pos ha 3), scale]
    simp only [div_eq_mul_inv, mul_inv_rev]
    field_simp [ha.ne']
  unfold weizsaecker
  simp_rw [h]
  rw [integral_const_mul, scale_mass ha]
  ring

def thomasFermi (C : ℝ) (rho : Space → ℝ) : ℝ := C * ∫ x, rho x ^ (5 / 3 : ℝ)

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

theorem thomasFermi_scale {a : ℝ} (ha : 0 < a) (C : ℝ) (rho : Space → ℝ)
    (hr : ∀ x, 0 ≤ rho x) : thomasFermi C (scale a rho) = a ^ 2 * thomasFermi C rho := by
  unfold thomasFermi
  rw [power_scale ha rho hr _ 2 (by norm_num)]
  ring

theorem diracExchange_scale {a : ℝ} (ha : 0 < a) (C : ℝ) (rho : Space → ℝ)
    (hr : ∀ x, 0 ≤ rho x) : diracExchange C (scale a rho) = a * diracExchange C rho := by
  unfold diracExchange
  rw [power_scale ha rho hr _ 1 (by norm_num)]
  ring

def external (v rho : Space → ℝ) : ℝ := ∫ x, v x * rho x

theorem external_pullback {a : ℝ} (ha : 0 < a) (v rho : Space → ℝ) :
    external v (scale a rho) = ∫ x, v (a⁻¹ • x) * rho x := by
  rw [← scale_mass ha (fun x => v (a⁻¹ • x) * rho x)]
  simp [external, scale, smul_smul, ha.ne', mul_left_comm]

theorem external_homogeneous {a k : ℝ} (ha : 0 < a) (v rho : Space → ℝ)
    (hv : ∀ b > 0, ∀ x, v (b • x) = b ^ k * v x) :
    external v (scale a rho) = a ^ (-k) * external v rho := by
  rw [external_pullback ha]
  simp_rw [hv _ (inv_pos.mpr ha), mul_assoc, Real.inv_rpow ha.le, ← Real.rpow_neg ha.le]
  exact integral_const_mul _ _

def nuclear (Z : ℝ) := external (fun x => -Z / ‖x‖)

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

def hartree (rho : Space → ℝ) : ℝ := coulombPair (fun x y => rho x * rho y) / 2

theorem hartree_scale {a : ℝ} (ha : 0 < a) (rho : Space → ℝ) :
    hartree (scale a rho) = a * hartree rho := by
  unfold hartree
  rw [pair_scale ha (fun x y => rho x * rho y) _ (by intros; dsimp [scale]; ring)]
  ring

/-- Complex spin orbitals, grouped by spin for the same-spin exchange sum. -/
def exchangeKernel {n : ℕ} (orb : Fin n → Space → ℂ) (x y : Space) : ℂ :=
  ∑ i, orb i x * star (orb i y)

def fockExchange {n : ℕ} (orb : Fin n → Space → ℂ) : ℝ :=
  -(coulombPair (fun x y => ‖exchangeKernel orb x y‖ ^ 2)) / 2

def scaleOrbital (a : ℝ) (u : Space → ℂ) (x : Space) : ℂ :=
  (Real.sqrt (a ^ 3) : ℂ) * u (a • x)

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

def compressState {n : ℕ} (a : ℝ) (u : Configuration n → ℂ) : Configuration n → ℂ :=
  Real.sqrt (a ^ (n * 3)) • (fun x => u (a • x))

def stateKinetic {n : ℕ} (u : Configuration n → ℂ) : ℝ :=
  (∫ x, ∑ j : Fin n × Fin 3, ‖fderiv ℝ u x (EuclideanSpace.single j 1)‖ ^ 2) / 2

private theorem config_mass {n : ℕ} {a : ℝ} (ha : 0 < a) (f : Configuration n → ℝ) :
    (∫ x, a ^ (n * 3) * f (a • x)) = ∫ x, f x := by
  rw [integral_const_mul, Measure.integral_comp_smul_of_nonneg volume f a (hR := ha.le)]
  simp [smul_eq_mul, ha.ne']

theorem state_mass {n : ℕ} {a : ℝ} (ha : 0 < a) (u : Configuration n → ℂ) :
    (∫ x, ‖compressState a u x‖ ^ 2) = ∫ x, ‖u x‖ ^ 2 := by
  simpa only [compressState, Pi.smul_apply, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (pow_nonneg ha.le _)]
    using config_mass ha (fun x => ‖u x‖ ^ 2)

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

def statePotential {n : ℕ} (W : Configuration n → ℝ) (u : Configuration n → ℂ) : ℝ :=
  ∫ x, W x * ‖u x‖ ^ 2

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

private theorem position_smul {n : ℕ} (i : Fin n) (a : ℝ) (x : Configuration n) :
    position i (a • x) = a • position i x := rfl

/-- Count each unordered pair once. -/
def electronRepulsion {n : ℕ} (x : Configuration n) : ℝ :=
  ∑ i : Fin n, ∑ j ∈ Finset.Iio i, ‖position i x - position j x‖⁻¹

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

/-- One density fiber at unit scale, with correlation measured relative to a chosen
kinetic minimizer. Degenerate minimizers can have different Coulomb expectations.
Physical DFT additionally requires a reference with Coulomb expectation `J[ρ] + Eₓ[ρ]`,
for example a Kohn–Sham determinant selected to realize this value. -/
structure Search (State : Type*) where
  kinetic : State → ℝ
  repulsion : State → ℝ
  reference : State
  kinetic_min : ∀ u, kinetic reference ≤ kinetic u
  repulsion_nonneg : ∀ u, 0 ≤ repulsion u

namespace Search

variable {State : Type*} (S : Search State)

/-- Trial energy at compression `a` minus the scaled energy of the chosen kinetic
minimizer. In a degenerate fiber its repulsion can depend on the choice. The physical
exchange subtraction requires `repulsion reference = J[ρ] + Eₓ[ρ]`. -/
def trial (a : ℝ) (u : State) : ℝ :=
  a ^ 2 * (S.kinetic u - S.kinetic S.reference) +
    a * (S.repulsion u - S.repulsion S.reference)

def correlation (a : ℝ) : ℝ := sInf (range (S.trial a))

private theorem bounded {a : ℝ} (ha : 0 ≤ a) : BddBelow (range (S.trial a)) := by
  refine ⟨-a * S.repulsion S.reference, ?_⟩
  rintro _ ⟨u, rfl⟩
  unfold trial
  nlinarith [mul_nonneg (sq_nonneg a) (sub_nonneg.mpr (S.kinetic_min u)),
    mul_nonneg ha (S.repulsion_nonneg u)]

private theorem lower {a : ℝ} (ha : 0 ≤ a) (u : State) :
    S.correlation a ≤ S.trial a u := csInf_le (S.bounded ha) (mem_range_self u)

private theorem greatest {a z : ℝ} (h : ∀ u, z ≤ S.trial a u) : z ≤ S.correlation a :=
  le_csInf ⟨_, mem_range_self S.reference⟩ (by rintro _ ⟨u, rfl⟩; exact h u)

/-- Pulling the interacting constrained search back to the unit density fiber
and subtracting the chosen reference energy commutes with the infimum. -/
theorem correlation_eq_search {a : ℝ} (ha : 0 < a) :
    S.correlation a =
      sInf (range (fun u => a ^ 2 * S.kinetic u + a * S.repulsion u)) -
        (a ^ 2 * S.kinetic S.reference + a * S.repulsion S.reference) := by
  let k := a ^ 2 * S.kinetic S.reference + a * S.repulsion S.reference
  let f := fun u => a ^ 2 * S.kinetic u + a * S.repulsion u
  have eqn (u : State) : S.trial a u = f u - k := by dsimp [trial, f, k]; ring
  have hb : BddBelow (range f) := by
    refine ⟨S.correlation a + k, ?_⟩
    rintro _ ⟨u, rfl⟩
    linarith [S.lower ha.le u, eqn u]
  change S.correlation a = sInf (range f) - k
  apply le_antisymm
  · apply le_sub_iff_add_le.mpr
    apply le_csInf ⟨_, mem_range_self S.reference⟩
    rintro _ ⟨u, rfl⟩
    linarith [S.lower ha.le u, eqn u]
  · apply S.greatest
    intro u
    rw [eqn]
    exact sub_le_sub_right (csInf_le hb (mem_range_self u)) _

/-- The quotient increases because every trial quotient has nonnegative slope
T[u] - Ts. The minimizing state may change with the scale. -/
theorem correlation_ratio_monotone :
    MonotoneOn (fun a => S.correlation a / a) (Ioi 0) := by
  intro a ha b hb hab
  change 0 < a at ha
  change 0 < b at hb
  apply (le_div_iff₀ hb).2
  apply S.greatest
  intro u
  have hlo := div_le_div_of_nonneg_right (S.lower ha.le u) ha.le
  have step : S.trial a u / a ≤ S.trial b u / b := by
    unfold trial
    field_simp [ha.ne', hb.ne']
    nlinarith [mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr (S.kinetic_min u))]
  exact (le_div_iff₀ hb).mp (hlo.trans step)

theorem correlation_compression {a : ℝ} (ha : 1 ≤ a) :
    a * S.correlation 1 ≤ S.correlation a := by
  have hp : 0 < a := by linarith
  have h := S.correlation_ratio_monotone (show (1 : ℝ) ∈ Ioi 0 by exact (one_pos : (0 : ℝ) < 1)) hp ha
  simpa [mul_comm] using (le_div_iff₀ hp).mp h

theorem correlation_expansion {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) :
    S.correlation a ≤ a * S.correlation 1 := by
  have h := S.correlation_ratio_monotone ha (show (1 : ℝ) ∈ Ioi 0 by exact (one_pos : (0 : ℝ) < 1)) ha1
  simpa [mul_comm] using (div_le_iff₀ ha).mp h

theorem correlation_ratio_deriv {a : ℝ} (ha : 0 < a) :
    0 ≤ deriv (fun b => S.correlation b / b) a := by
  rw [← derivWithin_of_isOpen isOpen_Ioi (show a ∈ Ioi 0 from ha)]
  exact S.correlation_ratio_monotone.derivWithin_nonneg

/-- Strictness for an attained compressed minimum with positive excess kinetic energy. -/
theorem correlation_compression_strict {a : ℝ} (ha : 1 < a) (u : State)
    (hm : S.trial a u = S.correlation a) (hk : S.kinetic S.reference < S.kinetic u) :
    a * S.correlation 1 < S.correlation a := by
  have hlo := S.lower (a := 1) zero_le_one u
  rw [← hm]
  calc
    a * S.correlation 1 ≤ a * S.trial 1 u := by gcongr
    _ < S.trial a u := by
      unfold trial
      nlinarith [mul_pos (mul_pos (by linarith : 0 < a) (sub_pos.mpr ha)) (sub_pos.mpr hk)]

/-- Strict compression when no unit interacting minimizer is also a kinetic
minimizer, assuming attainment at the compressed scale. -/
theorem strict_of_disjoint_minimizers {a : ℝ}
    (ha : 1 < a) (u : State) (hm : S.trial a u = S.correlation a)
    (disjoint : ∀ w, S.trial 1 w = S.correlation 1 → S.kinetic S.reference < S.kinetic w) :
    a * S.correlation 1 < S.correlation a := by
  by_cases hit : S.trial 1 u = S.correlation 1
  · exact S.correlation_compression_strict ha u hm (disjoint u hit)
  · have hp : 0 < a := by linarith
    have hlo := lt_of_le_of_ne (S.lower (a := 1) zero_le_one u) (Ne.symm hit)
    rw [← hm]
    calc
      a * S.correlation 1 < a * S.trial 1 u := mul_lt_mul_of_pos_left hlo hp
      _ ≤ S.trial a u := by
        unfold Search.trial
        nlinarith [mul_nonneg (mul_nonneg hp.le (sub_nonneg.mpr ha.le))
          (sub_nonneg.mpr (S.kinetic_min u))]

/-- Envelope derivative from a touching minimizing trial and differentiability
of the infimum; differentiation of a minimizer is unnecessary. -/
theorem correlation_virial (u : State) (hm : S.trial 1 u = S.correlation 1)
    (hd : DifferentiableAt ℝ S.correlation 1) :
    deriv S.correlation 1 = S.correlation 1 + (S.kinetic u - S.kinetic S.reference) := by
  have hmin : IsLocalMin (fun a => S.trial a u - S.correlation a) 1 := by
    filter_upwards [lt_mem_nhds (show (0 : ℝ) < 1 from one_pos)] with a ha
    change S.trial 1 u - S.correlation 1 ≤ S.trial a u - S.correlation a
    rw [hm, sub_self]
    exact sub_nonneg.mpr (S.lower ha.le u)
  have htrial := (((hasDerivAt_id (1 : ℝ)).pow 2).mul_const
    (S.kinetic u - S.kinetic S.reference)).add ((hasDerivAt_id (1 : ℝ)).mul_const
      (S.repulsion u - S.repulsion S.reference))
  have h := hmin.hasDerivAt_eq_zero (htrial.sub hd.hasDerivAt)
  simp [trial] at hm
  simp at h
  linarith

theorem correlation_not_linear (u : State) (hm : S.trial 1 u = S.correlation 1)
    (hk : S.kinetic S.reference < S.kinetic u) :
    ¬ ∀ a > 0, S.correlation a = a * S.correlation 1 := by
  intro h
  have heq : S.correlation =ᶠ[𝓝 1] (fun a => a * S.correlation 1) :=
    (lt_mem_nhds (show (0 : ℝ) < 1 from one_pos)).mono h
  have hd := ((hasDerivAt_id (1 : ℝ)).mul_const (S.correlation 1)).congr_of_eventuallyEq heq
  have he := hd.deriv
  simp at he
  linarith [S.correlation_virial u hm hd.differentiableAt]

/-- If exchange is homogeneous of degree one, its contribution to the exact
exchange-correlation derivative is Ex; correlation supplies Ec + Tc. -/
theorem xc_derivative (rho : Space → ℝ) (X C : (Space → ℝ) → ℝ)
    (hX : ∀ a > 0, X (scale a rho) = a * X rho)
    (hC : ∀ a > 0, C (scale a rho) = S.correlation a)
    (u : State) (hm : S.trial 1 u = S.correlation 1)
    (hd : DifferentiableAt ℝ S.correlation 1) :
    HasDerivAt (fun a => X (scale a rho) + C (scale a rho))
      (X rho + C rho + (S.kinetic u - S.kinetic S.reference)) 1 := by
  have hc : C rho = S.correlation 1 := by simpa [scale_one] using hC 1 one_pos
  have he := ((hasDerivAt_id (1 : ℝ)).mul_const (X rho)).add hd.hasDerivAt
  rw [S.correlation_virial u hm hd, ← hc] at he
  simp only [one_mul, ← add_assoc] at he
  apply he.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds (show (0 : ℝ) < 1 from one_pos)] with a ha
  exact congrArg₂ (· + ·) (hX a ha) (hC a ha)

end Search

/-- Constrained search relative to the chosen kinetic minimizer in the density fiber.
Degenerate choices can give different reference repulsions. For physical correlation
one must select a minimizer whose Coulomb expectation equals Hartree plus exact exchange. -/
def densitySearch {n : ℕ} {A : Set (Configuration n → ℂ)} {rho : Space → ℝ}
    (ks : fiber A rho) (hks : ∀ u : fiber A rho, stateKinetic ks.val ≤ stateKinetic u.val) :
    Search (fiber A rho) where
  kinetic u := stateKinetic u.val
  repulsion u := statePotential electronRepulsion u.val
  reference := ks
  kinetic_min := hks
  repulsion_nonneg u := by
    apply integral_nonneg
    intro x
    unfold electronRepulsion
    positivity

/-- The variational correlation curve used above for an actual marginal fiber. -/
theorem densitySearch_correlation {n : ℕ} {A : Set (Configuration n → ℂ)}
    (hA : ∀ b > 0, ∀ u ∈ A, compressState b u ∈ A) {rho : Space → ℝ}
    (ks : fiber A rho) (hks : ∀ u : fiber A rho, stateKinetic ks.val ≤ stateKinetic u.val)
    {a : ℝ} (ha : 0 < a) :
    (densitySearch ks hks).correlation a = levyLieb A (scale a rho) -
      (a ^ 2 * stateKinetic ks.val + a * statePotential electronRepulsion ks.val) := by
  rw [Search.correlation_eq_search _ ha, levyLieb_scale hA ha]
  congr 2
  ext t
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨u.val, u.property, rfl⟩
  · rintro ⟨u, hu, rfl⟩
    exact ⟨⟨u, hu⟩, rfl⟩

/-- Correlation energy along the density dilation, with exact exchange at unit scale. -/
def scaledCorrelation {n : ℕ} (A : Set (Configuration n → ℂ)) (rho : Space → ℝ)
    (exchange a : ℝ) : ℝ :=
  levyLieb A (scale a rho) - (a ^ 2 * constrainedKinetic A rho + a * (hartree rho + exchange))

section

variable {n : ℕ} {A : Set (Configuration n → ℂ)} {rho : Space → ℝ}
    (hA : ∀ b > 0, ∀ u ∈ A, compressState b u ∈ A) (ks : fiber A rho)
    (hkin : ∀ u : fiber A rho, stateKinetic ks.val ≤ stateKinetic u.val)
    {exchange : ℝ} (hks : statePotential electronRepulsion ks.val = hartree rho + exchange)

include hkin in
private theorem reference_kinetic_eq : stateKinetic ks.val = constrainedKinetic A rho := by
  apply Eq.symm
  apply IsLeast.csInf_eq
  exact ⟨⟨ks.val, ks.property, rfl⟩, by rintro _ ⟨u, hu, rfl⟩; exact hkin ⟨u, hu⟩⟩

include hA hkin hks

/-- Selecting a kinetic minimizer with Coulomb expectation `J[ρ] + Eₓ[ρ]` identifies
the reference-relative search with the physical correlation energy at every positive scale. -/
theorem densitySearch_correlation_ks {a : ℝ} (ha : 0 < a) :
    (densitySearch ks hkin).correlation a = scaledCorrelation A rho exchange a := by
  rw [densitySearch_correlation hA ks hkin ha, reference_kinetic_eq ks hkin, hks,
    scaledCorrelation]

/-- Levy–Perdew compression and expansion inequalities for the physical correlation energy. -/
theorem scaledCorrelation_scaling {a : ℝ} (ha : 0 < a) :
    (1 ≤ a → a * scaledCorrelation A rho exchange 1 ≤ scaledCorrelation A rho exchange a) ∧
    (a ≤ 1 → scaledCorrelation A rho exchange a ≤ a * scaledCorrelation A rho exchange 1) := by
  rw [← densitySearch_correlation_ks hA ks hkin hks ha,
    ← densitySearch_correlation_ks hA ks hkin hks one_pos]
  exact ⟨(densitySearch ks hkin).correlation_compression,
    (densitySearch ks hkin).correlation_expansion ha⟩

/-- At an interacting minimizer, the physical correlation derivative at unit scale is
the correlation energy plus the excess kinetic energy, assuming differentiability. -/
theorem scaledCorrelation_virial (u : fiber A rho)
    (hm : stateKinetic u.val + statePotential electronRepulsion u.val = levyLieb A rho)
    (hd : DifferentiableAt ℝ (scaledCorrelation A rho exchange) 1) :
    HasDerivAt (scaledCorrelation A rho exchange)
      (scaledCorrelation A rho exchange 1 + (stateKinetic u.val - constrainedKinetic A rho)) 1 := by
  let S := densitySearch ks hkin
  have he : S.correlation =ᶠ[𝓝 1] scaledCorrelation A rho exchange :=
    (lt_mem_nhds (show (0 : ℝ) < 1 from one_pos)).mono fun _ ha =>
      densitySearch_correlation_ks hA ks hkin hks ha
  have ht : S.trial 1 u = S.correlation 1 := by
    rw [he.eq_of_nhds]
    simp only [S, Search.trial, densitySearch, scaledCorrelation, scale_one, one_pow, one_mul,
      ← reference_kinetic_eq ks hkin, ← hks, ← hm]
    ring
  have hs := hd.congr_of_eventuallyEq he
  have hder := hs.hasDerivAt.congr_of_eventuallyEq he.symm
  rw [S.correlation_virial u ht hs, he.eq_of_nhds] at hder
  simpa only [S, densitySearch, reference_kinetic_eq ks hkin] using hder

end

/-- Directional derivative along x, equivalently x dotted with the gradient. -/
def externalMoment (v rho : Space → ℝ) : ℝ := ∫ x, rho x * fderiv ℝ v x x

def pullbackDerivative (v rho : Space → ℝ) (a : ℝ) (x : Space) : ℝ :=
  fderiv ℝ v (a⁻¹ • x) ((-(a ^ 2)⁻¹) • x) * rho x

/-- Local hypotheses for differentiating the pulled-back external integral.
The spatial derivative may fail on a null set, including the Coulomb center. -/
structure ExternalRegular (v rho : Space → ℝ) where
  scales : Set ℝ
  neighborhood : scales ∈ 𝓝 1
  positive : scales ⊆ Ioi 0
  measurable : ∀ᶠ a in 𝓝 (1 : ℝ),
    AEStronglyMeasurable (fun x => v (a⁻¹ • x) * rho x) volume
  integrable : Integrable (fun x => v x * rho x)
  derivativeMeasurable : AEStronglyMeasurable (pullbackDerivative v rho 1) volume
  smooth : ∀ᵐ x ∂volume, ∀ a ∈ scales, DifferentiableAt ℝ v (a⁻¹ • x)
  bound : Space → ℝ
  dominated : ∀ᵐ x ∂volume, ∀ a ∈ scales, ‖pullbackDerivative v rho a x‖ ≤ bound x
  boundIntegrable : Integrable bound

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

/-- Stationarity on a fixed optimizing wavefunction orbit. The interacting
kinetic and repulsion values here are those of that same wavefunction. -/
theorem density_virial (T U : ℝ) (v rho : Space → ℝ) (reg : ExternalRegular v rho)
    (h : HasDerivAt (fun a => a ^ 2 * T + a * U + external v (scale a rho)) 0 1) :
    2 * T + U - externalMoment v rho = 0 := by
  have hd := ((((hasDerivAt_id (1 : ℝ)).pow 2).mul_const T).add
    ((hasDerivAt_id (1 : ℝ)).mul_const U)).add (external_derivative v rho reg)
  simpa [sub_eq_add_neg] using hd.unique h

/-- Kohn-Sham decomposition retaining the full exchange-correlation derivative. -/
theorem xc_virial (Ts J : ℝ) (xc : (Space → ℝ) → ℝ) (v rho : Space → ℝ)
    (reg : ExternalRegular v rho) (hd : DifferentiableAt ℝ (fun a => xc (scale a rho)) 1)
    (h : HasDerivAt (fun a => a ^ 2 * Ts + a * J + xc (scale a rho) +
      external v (scale a rho)) 0 1) :
    2 * Ts + J + deriv (fun a => xc (scale a rho)) 1 - externalMoment v rho = 0 := by
  have he := (((((hasDerivAt_id (1 : ℝ)).pow 2).mul_const Ts).add
    ((hasDerivAt_id (1 : ℝ)).mul_const J)).add hd.hasDerivAt).add (external_derivative v rho reg)
  simpa [sub_eq_add_neg] using he.unique h

theorem atomic_virial (T U Z : ℝ) (rho : Space → ℝ)
    (h : HasDerivAt (fun a => a ^ 2 * T + a * U + nuclear Z (scale a rho)) 0 1) :
    let V := U + nuclear Z rho
    2 * T + V = 0 ∧ T + V = -T ∧ T + V = V / 2 := by
  apply VirialTheorem.coulomb_identities
  apply h.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds (show (0 : ℝ) < 1 from one_pos)] with a ha
  simp [VirialTheorem.scaledEnergy, nuclear_scale ha, mul_add, add_assoc]

/-- Stationarity of the optimized density energy transfers to a minimizing
wavefunction at unit scale. The scaled trial is an upper bound which touches
the optimized curve there. -/
private theorem minimizing_trial_stationary {n : ℕ} {A : Set (Configuration n → ℂ)}
    (hA : ∀ b > 0, ∀ u ∈ A, compressState b u ∈ A) (rho : Space → ℝ)
    (ext : ℝ → ℝ) (u : fiber A rho)
    (hmin : stateKinetic u.val + statePotential electronRepulsion u.val = levyLieb A rho)
    (hstat : HasDerivAt (fun a => levyLieb A (scale a rho) + ext a) 0 1)
    {d : ℝ} (hd : HasDerivAt (fun a => a ^ 2 * stateKinetic u.val +
      a * statePotential electronRepulsion u.val + ext a) d 1) : d = 0 := by
  let T := stateKinetic u.val
  let U := statePotential electronRepulsion u.val
  let E := fun a => levyLieb A (scale a rho) + ext a
  let trialEnergy := fun a => a ^ 2 * T + a * U + ext a
  have touch : trialEnergy 1 = E 1 := by simpa [trialEnergy, E, T, U, scale_one] using hmin
  have upper (a : ℝ) (ha : 0 < a) : E a ≤ trialEnergy a := by
    dsimp only [E, trialEnergy]
    apply add_le_add_left
    rw [levyLieb_scale hA ha]
    apply csInf_le
    swap
    · exact ⟨u.val, u.property, rfl⟩
    refine ⟨0, ?_⟩
    rintro _ ⟨w, _, rfl⟩
    unfold stateKinetic statePotential electronRepulsion
    positivity
  have hloc : IsLocalMin (fun a => trialEnergy a - E a) 1 := by
    filter_upwards [lt_mem_nhds (show (0 : ℝ) < 1 from one_pos)] with a ha
    change trialEnergy 1 - E 1 ≤ trialEnergy a - E a
    rw [touch, sub_self]
    exact sub_nonneg.mpr (upper a ha)
  simpa using hloc.hasDerivAt_eq_zero (hd.sub hstat)

theorem levyLieb_stationary_virial {n : ℕ} {A : Set (Configuration n → ℂ)}
    (hA : ∀ b > 0, ∀ u ∈ A, compressState b u ∈ A) (rho v : Space → ℝ)
    (reg : ExternalRegular v rho) (u : fiber A rho)
    (hmin : stateKinetic u.val + statePotential electronRepulsion u.val = levyLieb A rho)
    (hstat : HasDerivAt (fun a => levyLieb A (scale a rho) + external v (scale a rho)) 0 1) :
    2 * stateKinetic u.val + statePotential electronRepulsion u.val - externalMoment v rho = 0 := by
  apply minimizing_trial_stationary hA rho _ u hmin hstat
  have hd := ((((hasDerivAt_id (1 : ℝ)).pow 2).mul_const (stateKinetic u.val)).add
    ((hasDerivAt_id (1 : ℝ)).mul_const (statePotential electronRepulsion u.val))).add
      (external_derivative v rho reg)
  convert! hd using 1
  simp [sub_eq_add_neg]

/-- Atomic Coulomb specialization of the optimized density functional. -/
theorem levyLieb_atomic_virial {n : ℕ} {A : Set (Configuration n → ℂ)}
    (hA : ∀ b > 0, ∀ u ∈ A, compressState b u ∈ A) (rho : Space → ℝ)
    (Z : ℝ) (u : fiber A rho)
    (hmin : stateKinetic u.val + statePotential electronRepulsion u.val = levyLieb A rho)
    (hstat : HasDerivAt (fun a => levyLieb A (scale a rho) + nuclear Z (scale a rho)) 0 1) :
    let T := stateKinetic u.val
    let V := statePotential electronRepulsion u.val + nuclear Z rho
    2 * T + V = 0 ∧ levyLieb A rho + nuclear Z rho = -T ∧ levyLieb A rho + nuclear Z rho = V / 2 := by
  let T := stateKinetic u.val
  let U := statePotential electronRepulsion u.val
  have hd : HasDerivAt (fun a => a ^ 2 * T + a * U + nuclear Z (scale a rho))
      (2 * T + (U + nuclear Z rho)) 1 := by
    have hf := VirialTheorem.scaledEnergy_hasDerivAt (-1) T (U + nuclear Z rho)
    simp only [neg_one_mul, sub_neg_eq_add] at hf
    apply hf.congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds (show (0 : ℝ) < 1 from one_pos)] with a ha
    simp [VirialTheorem.scaledEnergy, nuclear_scale ha, mul_add, add_assoc]
  have hz := minimizing_trial_stationary hA rho _ u hmin hstat hd
  rw [hz] at hd
  obtain ⟨hv, hT, hV⟩ := atomic_virial T U Z rho hd
  dsimp only
  rw [← hmin, add_assoc]
  exact ⟨hv, hT, hV⟩

/-- Stationarity for the KS kinetic constrained search, Hartree integral,
and a differentiable exchange-correlation density functional. -/
theorem kohnSham_stationary_virial {n : ℕ} {A : Set (Configuration n → ℂ)}
    (hA : ∀ b > 0, ∀ u ∈ A, compressState b u ∈ A) (rho v : Space → ℝ)
    (hne : (fiber A rho).Nonempty) (reg : ExternalRegular v rho) (xc : (Space → ℝ) → ℝ)
    (hd : DifferentiableAt ℝ (fun a => xc (scale a rho)) 1)
    (h : HasDerivAt (fun a => let r := scale a rho
      constrainedKinetic A r + hartree r + xc r + external v r) 0 1) :
    2 * constrainedKinetic A rho + hartree rho + deriv (fun a => xc (scale a rho)) 1 -
      externalMoment v rho = 0 := by
  apply xc_virial _ _ xc v rho reg hd
  apply h.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds (show (0 : ℝ) < 1 from one_pos)] with a ha
  dsimp only
  rw [constrainedKinetic_scale hA ha rho hne, hartree_scale ha]

def hydrogenDensity (z : ℝ) (x : Space) : ℝ := VirialTheorem.orbital z x ^ 2

theorem hydrogenDensity_formula {z : ℝ} (hz : 0 < z) (x : Space) :
    hydrogenDensity z x = z ^ 3 / Real.pi * Real.exp (-(2 * z * ‖x‖)) := by
  rw [hydrogenDensity, VirialTheorem.orbital, mul_pow, Real.sq_sqrt (by positivity),
    sq, ← Real.exp_add]
  congr 2
  ring

theorem hydrogen_mass {z : ℝ} (hz : 0 < z) : (∫ x, hydrogenDensity z x) = 1 :=
  VirialTheorem.orbital_normalized hz

theorem hydrogen_weizsaecker {z : ℝ} (hz : 0 < z) :
    weizsaecker (hydrogenDensity z) = z ^ 2 / 2 := by
  let u := VirialTheorem.orbital z
  have he : (∫ x, ‖fderiv ℝ (hydrogenDensity z) x‖ ^ 2 / hydrogenDensity z x) =
      ∫ x, 4 * ‖fderiv ℝ u x‖ ^ 2 := by
    apply integral_congr_ae
    filter_upwards [volume.ae_ne (0 : Space)] with x hx
    have hn := (differentiableAt_id (𝕜 := ℝ) (x := x)).norm ℝ hx
    have hd : DifferentiableAt ℝ u x :=
      (((hn.const_mul (-z)).exp).const_mul _)
    have hu : 0 < u x := by dsimp [u, VirialTheorem.orbital]; positivity
    change ‖fderiv ℝ (fun y => u y ^ 2) x‖ ^ 2 / u x ^ 2 = _
    rw [fderiv_fun_pow 2 hd, norm_smul, Real.norm_eq_abs]
    norm_num [abs_of_pos hu, abs_mul]
    field_simp
    ring
  unfold weizsaecker
  rw [he, integral_const_mul, ← VirialTheorem.orbital_kinetic hz]
  unfold VirialTheorem.kinetic
  dsimp [u]
  ring

theorem hydrogen_nuclear {z : ℝ} (hz : 0 < z) (Z : ℝ) :
    nuclear Z (hydrogenDensity z) = -Z * z := VirialTheorem.orbital_potential Z hz

theorem hydrogen_stationary {Z : ℝ} (hZ : 0 < Z) :
    HasDerivAt (fun z => weizsaecker (hydrogenDensity z) + nuclear Z (hydrogenDensity z)) 0 Z ∧
      2 * weizsaecker (hydrogenDensity Z) + nuclear Z (hydrogenDensity Z) = 0 := by
  constructor
  · have hd := (((hasDerivAt_id Z).pow 2).div_const 2).add ((hasDerivAt_id Z).const_mul (-Z))
    have h : HasDerivAt (fun z : ℝ => z ^ 2 / 2 + -Z * z) 0 Z := by
      convert hd using 1
      · rfl
      · simp
    apply h.congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hZ] with z hz
    rw [hydrogen_weizsaecker hz, hydrogen_nuclear hz]
  · rw [hydrogen_weizsaecker hZ, hydrogen_nuclear hZ]
    ring


end
end ChemPaperLib.QuantumChemistry.CoordinateScaling
