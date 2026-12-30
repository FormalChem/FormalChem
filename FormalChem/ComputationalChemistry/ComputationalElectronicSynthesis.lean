module

public import FormalChem.ComputationalChemistry.AlchemicalFreeEnergy
public import FormalChem.ComputationalChemistry.BasisSetSuperpositionError
public import FormalChem.ComputationalChemistry.GaussianIntegrals
public import FormalChem.ComputationalChemistry.GeometryOptimization
public import FormalChem.ComputationalChemistry.HartreeFockSCF
public import FormalChem.ComputationalChemistry.KernelMachineLearningPotentials
public import FormalChem.ComputationalChemistry.KohnShamDensityFunctional
public import FormalChem.ComputationalChemistry.MolecularDynamics
public import FormalChem.ComputationalChemistry.MolecularMechanicsForceField
public import FormalChem.ComputationalChemistry.MollerPlessetPerturbation
public import FormalChem.ComputationalChemistry.NormalModesThermochemistry
public import FormalChem.ComputationalChemistry.PeriodicBoundaryEwald
public import FormalChem.ComputationalChemistry.PopulationAnalysis
public import FormalChem.ComputationalChemistry.TensorNetworkDMRG

/-!
# Electronic structure, sampling and nuclear motion

## Physical scope

The same overlap metric is used for occupied orbitals and population analysis.
The frozen removal comparison assumes aligned energy references, without identifying
Hartree–Fock and Kohn–Sham eigenvalues. Counterpoise and a negative second-order
increment are applied to one reference, with no variational claim for the sum.
Normal coordinates are mass weighted and exclude rigid motions and zero modes.
The integration bound concerns one isolated harmonic coordinate. The sampled tensor
residual is a squared norm, with no assumption relating it to an energy error.

## Physical Scope
- Quantities use the units and types declared by this module.
- Positivity and regularity hypotheses mark its admissible regime.
- Equations follow the stated coordinates and constitutive conventions.
- Results cover the finite or asymptotic regime in their hypotheses.
- Behavior outside those hypotheses is not inferred by these results.
-/

@[expose] public section

namespace FormalChem.ComputationalChemistry.ComputationalElectronicSynthesis

open Matrix Filter
open scoped Topology

open HartreeFockSCF PopulationAnalysis PeriodicBoundaryEwald in
/-- The uniform Ewald term for closed-shell atomic charges is finite exactly at neutrality. -/
theorem closed_shell_zero_mode {n k m : ℕ} (C : Mat n k) (S : Sq n)
    (hc : Cᵀ * S * C = 1) (assign : Fin n → Fin m) (Z : Fin m → ℝ) :
    (∃ L, Tendsto (uniformEnergy (charge assign Z ((2 : ℝ) • density C) S))
      (𝓝[>] (0 : ℝ)) (𝓝 L)) ↔ ∑ i, Z i = 2 * (k : ℝ) := by
  rw [neutrality_iff_finite_zero_mode, density,
    sum_charge_eq_molecular_charge assign _ S Z _ (closed_shell_density_trace S C hc),
    sub_eq_zero]

open HartreeFockSCF KohnShamDensityFunctional in
/-- The frozen removal error equals the difference of the two frontier energies. -/
theorem frozen_removal_error {n k : ℕ} (M : HartreeFockSCF.HartreeFockSCFModel n)
    (C : Mat n k) (i : Fin k) (e : ℝ) (hc : Cᵀ * M.S * C = 1)
    (he : let c := C * (single i 0 1 : Mat k 1)
          fock M (density C) * c = e • (M.S * c))
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (P : SectorPair κ) (ε : ℝ → ℝ) (H : ℝ) (b : FrontierBranch ι κ P ε)
    (hl : Tendsto ε (𝓝[<] 1) (𝓝 H)) :
    spinEnergy M (density C - density (C * (single i 0 1 : Mat k 1))) (density C) -
      HartreeFockSCF.energy M C - (P.level P.lo - P.level P.hi) = H - e := by
  classical
  rw [koopmans_frozen_removal M C i e hc he, homo_ionization P ε H b hl]
  ring

open BasisSetSuperpositionError MollerPlessetPerturbation in
/-- A correlation increment outweighs counterpoise exactly past the two fragment gains. -/
theorem correlation_overcomes_basis_shift {ι J : Type*} [DecidableEq ι] [Fintype J]
    {a b d : ℕ} (M : Dimer ι a b d) {gap : J → ℝ} (hg : ∀ j, 0 < gap j)
    (v : J → ℝ) :
    M.counterpoise + secondOrder gap v < M.raw ↔
      (M.fragA.energy M.basisA - M.fragA.energy M.full) +
        (M.fragB.energy M.basisB - M.fragB.energy M.full) < |secondOrder gap v| := by
  rw [← counterpoise_shift M, abs_of_nonpos (mp2_energy_nonpos hg v)]
  constructor <;> intro h <;> linarith

open GaussianIntegrals KernelMachineLearningPotentials
open Chemlib.ComputationalChemistry.Equivariance

/-- A radial descriptor reproducing the Gaussian product prefactor ignores rigid motions. -/
theorem rigid_pair_factor {N : Type*} (q : Config N) (i j : N) (a b : ℝ)
    (Q : Matrix (Fin 3) (Fin 3) ℝ) (hQ : Q ∈ orthogonalGroup _ ℝ) (t : Fin 3 → ℝ) :
    Real.exp (-reduced a b * pairSq (translate t (applyOrth Q q)) i j) =
      pairFactor a b (q j) (q i) := by
  rw [pairSq_rigid Q hQ]
  simp only [pairFactor, gaussian, separationSq,
    Chemlib.QuantumChemistry.GaussianIntegrals.distanceSq, pairSq, dotProduct, Pi.sub_apply, sq]

open GeometryOptimization NormalModesThermochemistry in
/-- A nondegenerate stationary point is a minimum iff every harmonic partition sum converges. -/
theorem minimum_iff_summable_modes {ι : Type*} [Fintype ι] [Nonempty ι]
    {F : (ι → ℝ) → ℝ} {G : (ι → ℝ) → (ι → ℝ) →L[ℝ] ℝ}
    {A : (ι → ℝ) →L[ℝ] (ι → ℝ) →L[ℝ] ℝ} {lam : ι → ℝ}
    (df : ∀ᶠ x in 𝓝 0, HasFDerivAt F (G x) x) (dg : HasFDerivAt G A 0)
    (stat : G 0 = 0) (spec : InEigenCoordinates A lam) (nz : ∀ i, lam i ≠ 0)
    {β : ℝ} (hb : 0 < β) :
    IsLocalMin F 0 ↔ ∀ i, Summable (weight β (level (Real.sqrt (lam i)))) := by
  classical
  rw [minimum_iff_positive_eigenvalues df dg stat spec nz]
  simp only [oscillator_summable_iff, mul_pos_iff_of_pos_left hb, Real.sqrt_pos]

open MolecularDynamics MolecularMechanicsForceField in
/-- Verlet energy drift for a bond displaced from its rest length stays bounded for all steps. -/
theorem bond_drift (m k h r : ℝ) (hm : 0 < m) (hk : 0 < k)
    (hs : h ^ 2 * k < 4 * m) (z : ℝ × ℝ) (n : ℕ) :
    let zn := (harmonicVerletStep m k h)^[n] z
    |(zn.2 ^ 2 / (2 * m) + harmonic k r (r + zn.1)) -
      (z.2 ^ 2 / (2 * m) + harmonic k r (r + z.1))| ≤
        (k * h ^ 2 / (4 * m - k * h ^ 2)) * harmonicShadowEnergy m k h z.1 z.2 := by
  have bond (x : ℝ) : harmonic k r (r + x) = 1 / 2 * k * x ^ 2 := by
    unfold harmonic
    ring
  simpa only [bond, harmonicEnergy] using harmonicEnergy_error_bound_all_time m k h hm hk hs z n

open AlchemicalFreeEnergy TensorNetworkDMRG in
/-- Reweighting squared truncation residuals yields the target mean discarded weight. -/
theorem reweighted_truncation {E F I : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
    [Fintype I] [Nonempty I] (T : I → E →ₗ[ℂ] F) (k : ℕ) {β : ℝ} (hb : 0 < β)
    (A B : I → ℝ) :
    mean β A (fun i => Real.exp (-(β * (B i - A i))) *
      hsSq (modes (T i)) (T i - truncate (T i) k)) =
      Real.exp (-(β * deltaF β A B)) * mean β B (fun i => discardedWeight (T i) k) := by
  simp only [truncation_error_eq_discardedWeight, exp_neg_deltaF hb]
  exact perturbation_reweighting hb A B _

end FormalChem.ComputationalChemistry.ComputationalElectronicSynthesis
