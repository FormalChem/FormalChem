module

public import Chemlib.QuantumChemistry.Operators.Symmetric
public import Chemlib.QuantumChemistry.Operators.Uncertainty
public import Chemlib.QuantumChemistry.Operators.BoundedEvolution
public import Chemlib.QuantumChemistry.Operators.Rayleigh
public import Chemlib.Structure.PointGroupRepresentation
public import Chemlib.SpectroscopyAndPhotochemistry.RepresentationSelection

/-!
# Variational energies and parity-resolved dipole amplitudes

## ModelAssumptions

- **Premise structure**: Each theorem states its operator and state hypotheses directly.
  The electronic Hilbert space may have arbitrary dimension.
- **Physical idealizations**: Closed-system propagation uses a time-independent
  Hamiltonian with ℏ = 1. Dipole coupling transforms as a polar Cartesian vector.
- **Validity regime**: Exponential evolution uses a bounded self-adjoint generator.
  The unbounded oscillator uses its weighted domain in complex ℓ². Pauli observables
  are dimensionless, with eigenvalues ±1.
- **Failure modes**: A variational infimum need not be attained. Broken inversion
  symmetry or mixing opposite parities can invalidate a forbidden-transition rule.
- **Regime-independent results**: Parity exchange by an intertwiner is algebraic.
  No spectral discreteness, finite point group or nonzero allowed intensity is assumed.
-/

@[expose] public section

noncomputable section

namespace FormalChem.QuantumChemistry.OperatorSymmetryBridge

open Chemlib.QuantumChemistry.Operators
open Chemlib.Structure.PointGroupOperations Chemlib.Structure.PointGroupRepresentation
open Chemlib.SpectroscopyAndPhotochemistry.SelectionRules
open Chemlib.SpectroscopyAndPhotochemistry.RepresentationSelection
open scoped InnerProductSpace TensorProduct

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

section Bounded

variable [CompleteSpace H] (A : selfAdjoint (H →L[ℂ] H))

/-- The variational quotient of a commuting observable is conserved, including for
unnormalized trial vectors. -/
theorem rayleigh_conserved (B : selfAdjoint (H →L[ℂ] H)) (hc : Commute B.val A.val)
    (t : ℝ) (ψ : H) :
    B.val.rayleighQuotient ((evolve A t).val ψ) = B.val.rayleighQuotient ψ := by
  apply Complex.ofReal_injective
  rw [← rayleigh_real B.property, ← rayleigh_real B.property,
    norm_evolve, expectation_evolve A hc]

/-- Propagating a minimizing trial state gives a ground eigenvector at every time,
without any uniqueness hypothesis on the ground level. -/
theorem evolve_minimizer {ψ : H} (hψ : ‖ψ‖ = 1)
    (hmin : IsMinOn A.val.rayleighQuotient (Metric.sphere 0 1) ψ) (t : ℝ) :
    Module.End.HasEigenvector A.val.toLinearMap
      (↑(⨅ x : {x : H // x ≠ 0}, A.val.rayleighQuotient x) : ℂ) ((evolve A t).val ψ) := by
  apply eigenvector_of_rayleigh_min A.property ((norm_evolve A t ψ).trans hψ)
  intro x hx
  exact (rayleigh_conserved A A (Commute.refl _) t ψ).le.trans (hmin hx)

/-- The energy uncertainty of any unit trial state bounds the rate of a commutator
response at all times. An energy eigenstate has zero such response. -/
theorem commutator_bound (B : H →ₗ[ℂ] H) (hB : B.IsSymmetric)
    {ψ : H} (hψ : ‖ψ‖ = 1) (t : ℝ) :
    let φ := (evolve A t).val ψ
    |(⟪φ, A.val (B φ) - B (A.val φ)⟫_ℂ).im| / 2 ≤
      stdDev ψ (A.val ψ) * stdDev φ (B φ) := by
  let U := (evolve A t).val
  have hc : Commute A.val U :=
    (((Commute.refl A.val).smul_right (-t)).smul_right Complex.I).exp_right
  have hσ : stdDev (U ψ) (A.val (U ψ)) = stdDev ψ (A.val ψ) := by
    have hE : ⟪U ψ, A.val (U ψ)⟫_ℂ = ⟪ψ, A.val ψ⟫_ℂ :=
      expectation_evolve A (Commute.refl _) t ψ
    rw [stdDev, centered, hE, show A.val (U ψ) = U (A.val ψ) from DFunLike.congr_fun hc.eq ψ,
      ← map_smul, ← map_sub]
    exact norm_evolve A t _
  have h := heisenberg A.property.isSymmetric hB ((norm_evolve A t ψ).trans hψ)
  change _ ≤ stdDev (U ψ) (A.val (U ψ)) * _ at h
  rwa [hσ] at h

end Bounded

section Oscillator

open Chemlib.QuantumChemistry.Operators.Diagonal

/-- For the unbounded harmonic oscillator, one and the same real trial energy
bounds the zero-point energy throughout domain-preserving time evolution. -/
theorem oscillator_energy (x : (multiplier oscillator).domain) (hx : ‖(x : Space)‖ = 1) :
    ∃ E : ℝ, 1 / 2 ≤ E ∧ ∀ t : ℝ, ∃ y : (multiplier oscillator).domain,
      (y : Space) = Diagonal.evolve oscillator t x.val ∧ ‖(y : Space)‖ = 1 ∧
      ⟪(y : Space), multiplier oscillator y⟫_ℂ = (E : ℂ) := by
  have hw (n : ℕ) : (1 : ℝ) / 2 ≤ oscillator n := by
    rw [oscillator]
    exact le_add_of_nonneg_left (Nat.cast_nonneg _)
  obtain ⟨E, he, hE⟩ := groundEnergyInf_le_expectation (multiplier_symmetric oscillator)
    (lower_bound hw) x hx
  rw [oscillator_groundEnergyInf] at hE
  refine ⟨E, hE, fun t => ?_⟩
  obtain ⟨y, hy, hcomm⟩ := evolve_domain oscillator t x
  refine ⟨y, hy, ?_, ?_⟩
  · rw [hy, Diagonal.norm_evolve, hx]
  · rw [hy, hcomm, LinearIsometryEquiv.inner_map_map, he]

end Oscillator

section Spin

open Chemlib.QuantumChemistry.SpinHalf

/-- The Pauli observables on two-component spinors. -/
abbrev σ (i : Fin 3) := Matrix.toEuclideanLin (pauli i)

/-- The transverse variance product includes a longitudinal polarization term
and a covariance term, even for spinors polarized away from the coordinate axes. -/
theorem transverse_uncertainty {ψ : EuclideanSpace ℂ (Fin 2)} (hψ : ‖ψ‖ = 1) :
    ((⟪ψ, σ 0 ψ⟫_ℂ).re * (⟪ψ, σ 1 ψ⟫_ℂ).re) ^ 2 + (⟪ψ, σ 2 ψ⟫_ℂ).re ^ 2 ≤
      stdDev ψ (σ 0 ψ) ^ 2 * stdDev ψ (σ 1 ψ) ^ 2 := by
  have hp : σ 0 (σ 1 ψ) + σ 1 (σ 0 ψ) = 0 := by
    have h := congrArg (fun M => Matrix.toLpLin 2 2 M ψ)
      (pauli_anticommute (k := 0) (l := 1) (by norm_num))
    simpa only [map_add, map_zero, Matrix.toLpLin_mul_same, LinearMap.add_apply,
      LinearMap.comp_apply, LinearMap.zero_apply] using h
  have hm : σ 0 (σ 1 ψ) - σ 1 (σ 0 ψ) = (2 * Complex.I) • σ 2 ψ := by
    have h := congrArg (fun M => Matrix.toLpLin 2 2 M ψ) (pauli_cyclic_commutator 0)
    rw [show pauliSucc 0 = 1 from rfl, show pauliSucc 1 = 2 from rfl] at h
    simpa only [map_sub, map_smul, Matrix.toLpLin_mul_same, LinearMap.sub_apply,
      LinearMap.comp_apply, LinearMap.smul_apply] using h
  have h := robertson_schrodinger (pauli_symmetric 0) (pauli_symmetric 1) hψ
  rw [hp, hm, inner_zero_right, inner_smul_right] at h
  simpa [Complex.mul_im, Complex.mul_re] using h

end Spin

section Dipole

variable {G : Subgroup O3} (I : CentralInvolution G) (hi : I.inv.val.val = inversion)
  {ρ : Representation ℂ G H} (D : ((cartesianRepComplex G).tprod ρ).IntertwiningMap ρ)
  (p : Fin 3 → ℂ)

include hi in
/-- A complex polarized dipole sends inversion eigenvalue c to −c. -/
theorem dipole_reverses_parity {v : H} {c : ℂ} (hv : ρ I.inv v = c • v) :
    ρ I.inv (D (p ⊗ₜ[ℂ] v)) = (-c) • D (p ⊗ₜ[ℂ] v) := by
  rw [← D.isIntertwining, Representation.tprod_apply, TensorProduct.map_tmul,
    show cartesianRepComplex G I.inv p = -p from cartesianComplex_isOddState I hi p,
    hv, TensorProduct.neg_tmul, TensorProduct.tmul_smul, map_neg, map_smul, neg_smul]

include hi in
/-- The polarized dipole maps the entire gerade subrepresentation into the
ungerade subrepresentation, without an orthogonality assumption. -/
theorem dipole_maps_gerade {v : H} (hv : v ∈ (geradeSubrep I ρ).toSubmodule) :
    D (p ⊗ₜ[ℂ] v) ∈ (ungeradeSubrep I ρ).toSubmodule := by
  simp only [geradeSubrep, geradeSubmodule, LinearMap.mem_ker, LinearMap.sub_apply,
    one_apply_eq_self, sub_eq_zero] at hv
  simp only [ungeradeSubrep, ungeradeSubmodule, LinearMap.mem_ker, LinearMap.add_apply,
    one_apply_eq_self, add_eq_zero_iff_eq_neg]
  simpa using dipole_reverses_parity I hi D p (c := 1) (by simpa using hv : ρ I.inv v = (1 : ℂ) • v)

include hi in
/-- Laporte exclusion for a complex Hilbert inner product and symmetric inversion. -/
theorem forbidden_amplitude (hI : (ρ I.inv).IsSymmetric) {v w : H} {c : ℂ}
    (hc : c ≠ 0) (hv : ρ I.inv v = c • v) (hw : ρ I.inv w = c • w) :
    ⟪w, D (p ⊗ₜ[ℂ] v)⟫_ℂ = 0 := by
  have hne : c ≠ -c := fun h => hc (by linear_combination (norm := ring) h / 2)
  exact symmetric_orthogonal hI hne (Module.End.mem_eigenspace_iff.mpr hw)
    (Module.End.mem_eigenspace_iff.mpr (dipole_reverses_parity I hi D p hv))

include hi in
/-- If the Hamiltonian respects inversion, independent propagation of the two
states cannot activate a same-parity electric dipole transition. -/
theorem forbidden_after_evolution [CompleteSpace H] (A : selfAdjoint (H →L[ℂ] H))
    (P : selfAdjoint (H →L[ℂ] H)) (hP : P.val.toLinearMap = ρ I.inv)
    (hcomm : Commute P.val A.val) {v w : H} {c : ℂ} (hc : c ≠ 0)
    (hv : ρ I.inv v = c • v) (hw : ρ I.inv w = c • w) (t u : ℝ) :
    ⟪(evolve A u).val w, D (p ⊗ₜ[ℂ] (evolve A t).val v)⟫_ℂ = 0 := by
  have preserve (s : ℝ) {x : H} (hx : ρ I.inv x = c • x) :
      ρ I.inv ((evolve A s).val x) = c • (evolve A s).val x := by
    have h : Commute P.val (evolve A s).val :=
      ((hcomm.smul_right (-s)).smul_right Complex.I).exp_right
    rw [← hP] at hx ⊢
    change P.val x = _ at hx
    change P.val ((evolve A s).val x) = _
    rw [show P.val ((evolve A s).val x) = (evolve A s).val (P.val x) from
      DFunLike.congr_fun h.eq x, hx, map_smul]
  exact forbidden_amplitude I hi D p (hP ▸ P.property.isSymmetric) hc
    (preserve t hv) (preserve u hw)

end Dipole

end FormalChem.QuantumChemistry.OperatorSymmetryBridge
