module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Chemlib.QuantumChemistry.LowdinOrthogonalization
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.Order

/-!
# Closed-shell integral models and the Kohn–Sham variational problem

## Physical Scope
- Quantities use the units and types declared by this module.
- Positivity and regularity hypotheses mark its admissible regime.
- Equations follow the stated coordinates and constitutive conventions.
- Results cover the finite or asymptotic regime in their hypotheses.
- Behavior outside those hypotheses is not inferred by these results.
-/

@[expose] public section

namespace FormalChem.QuantumChemistry.RoothaanHall

noncomputable section
open Matrix Chemlib.QuantumChemistry.LowdinOrthogonalization
open scoped Matrix

/-- Real square matrix indexed by basis functions. -/
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

/-- Core Hamiltonian and the Coulomb/exchange response to a spin-summed density. -/
structure Model (n : ℕ) where
  /-- Core Hamiltonian. -/
  core : Mat n
  /-- The core Hamiltonian is symmetric. -/
  core_symm : coreᵀ = core
  /-- Linear response to the density. -/
  response : Mat n →ₗ[ℝ] Mat n
  /-- The response preserves symmetry. -/
  response_symm : ∀ P, Pᵀ = P → (response P)ᵀ = response P
  /-- Trace reciprocity of the response. -/
  reciprocal : ∀ A B, ((response A) * B).trace = (A * response B).trace

variable {n : ℕ}

/-- Fock matrix from the core and density response. -/
def fock (M : Model n) (P : Mat n) := M.core + M.response P

/-- The Fock matrix is symmetric on symmetric densities. -/
theorem fock_symmetric (M : Model n) {P : Mat n} (hP : Pᵀ = P) :
    (fock M P)ᵀ = fock M P := by
  simp only [fock, transpose_add, M.core_symm, M.response_symm _ hP]

/-- Chemists' real spatial-orbital electron-repulsion integrals. -/
structure Integrals (n : ℕ) where
  /-- Electron repulsion integrals. -/
  eri : Fin n → Fin n → Fin n → Fin n → ℝ
  /-- Symmetry within the first index pair. -/
  swap : ∀ i j k l, eri j i k l = eri i j k l
  /-- Symmetry under exchange of index pairs. -/
  pair : ∀ i j k l, eri k l i j = eri i j k l

/-- Spin-summed RHF kernel, with half exchange. -/
def kernel (g : Integrals n) (i j k l : Fin n) :=
  g.eri i j k l - g.eri i k j l / 2

private theorem eri_last (g : Integrals n) (i j k l : Fin n) :
    g.eri i j l k = g.eri i j k l :=
  (g.pair l k i j).trans ((g.swap k l i j).trans (g.pair i j k l))

private theorem kernel_flip (g : Integrals n) (i j k l : Fin n) :
    kernel g j i l k = kernel g i j k l := by
  unfold kernel
  rw [g.swap i j, eri_last, g.pair i k j l]

private theorem kernel_pair (g : Integrals n) (i j k l : Fin n) :
    kernel g k l i j = kernel g i j k l := by
  unfold kernel
  rw [g.pair i j k l, g.swap i k, eri_last g i k j l]

/-- Coulomb and exchange contribution to the response. -/
def coulombExchange (g : Integrals n) : Mat n →ₗ[ℝ] Mat n where
  toFun P i j := ∑ k, ∑ l, kernel g i j k l * P k l
  map_add' A B := by
    ext i j
    change (∑ k, ∑ l, kernel g i j k l * (A k l + B k l)) =
      (∑ k, ∑ l, kernel g i j k l * A k l) + ∑ k, ∑ l, kernel g i j k l * B k l
    simp only [mul_add, Finset.sum_add_distrib]
  map_smul' a A := by
    ext i j
    change (∑ k, ∑ l, kernel g i j k l * (a * A k l)) =
      a * ∑ k, ∑ l, kernel g i j k l * A k l
    simp only [Finset.mul_sum, mul_left_comm]

/-- The ERI permutation identities imply both Fock symmetry and trace reciprocity. -/
def modelOfIntegrals (H : Mat n) (hh : Hᵀ = H) (g : Integrals n) : Model n where
  core := H
  core_symm := hh
  response := coulombExchange g
  response_symm P hp := by
    ext i j
    change (∑ k, ∑ l, kernel g j i k l * P k l) = _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro l _
    rw [kernel_flip g i j k l, show P l k = P k l from congrFun (congrFun hp k) l]
  reciprocal A B := by
    change (∑ i, ∑ j, (∑ k, ∑ l, kernel g i j k l * A k l) * B j i) =
      ∑ k, ∑ l, A k l * ∑ j, ∑ i, kernel g l k j i * B j i
    simp only [Finset.sum_mul, Finset.mul_sum]
    -- Rotate the four finite sums into the order of the entries of A and B.
    conv_lhs =>
      arg 2; ext i; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    conv_lhs =>
      arg 2; ext i; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro l _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro i _
    rw [kernel_pair g j i l k, kernel_flip g i j k l]
    ring

/-- Diagonal projector onto occupied indices. -/
def occupation (s : Finset (Fin n)) : Mat n := diagonal fun i => if i ∈ s then 1 else 0

/-- Unoccupied columns of the full coefficient matrix are set to zero. -/
def occupied (C : Mat n) (s : Finset (Fin n)) := C * occupation s

/-- Closed-shell density matrix from occupied columns. -/
def density (C : Mat n) (s : Finset (Fin n)) : Mat n :=
  (2 : ℝ) • (occupied C s * (occupied C s)ᵀ)

/-- Closed-shell electronic energy in the occupied orbitals. -/
def energy (M : Model n) (C : Mat n) (s : Finset (Fin n)) : ℝ :=
  ((occupied C s)ᵀ * (M.core + fock M (density C s)) * occupied C s).trace

open scoped Matrix.Norms.Frobenius

/-- The linearized overlap constraint on a full orbital velocity. -/
def Tangent (S C v : Mat n) : Prop := (Cᵀ * S * v)ᵀ = -(Cᵀ * S * v)

/-- Vanishing differential on every admissible velocity. -/
def Stationary (M : Model n) (S C : Mat n) (s : Finset (Fin n)) : Prop :=
  ∀ v, Tangent S C v → HasDerivAt (fun t : ℝ => energy M (C + t • v) s) 0 0

/-- The occupied–virtual block in molecular-orbital coordinates. -/
def ZeroBlock (B : Mat n) (s : Finset (Fin n)) : Prop :=
  ∀ i ∈ s, ∀ j ∉ s, B i j = 0

/-- A canonical rotation preserves the occupation sectors and the normalized full basis. -/
def Canonical (S C F : Mat n) (s : Finset (Fin n)) : Prop :=
  ∃ (U : Mat n) (eps : Fin n → ℝ), Uᵀ * U = 1 ∧ U * occupation s = occupation s * U ∧
    (C * U)ᵀ * S * (C * U) = 1 ∧ F * (C * U) = S * (C * U) * diagonal eps

/-- A density-to-Fock-to-projector SCF step. Any chosen occupied set is allowed;
a prescribed Aufbau filling would impose a further eigenvalue ordering. -/
def ScfStep (M : Model n) (S input output : Mat n) : Prop :=
  ∃ (C : Mat n) (s : Finset (Fin n)) (eps : Fin n → ℝ), Cᵀ * S * C = 1 ∧
    fock M input * C = S * C * diagonal eps ∧ output = density C s ∧
    (S * output).trace = (S * input).trace

/-- Two symmetry-adapted orbitals with (ij|kl) = δij δkl. -/
def twoOrbitalIntegrals : Integrals 2 where
  eri i j k l := if i = j ∧ k = l then 1 else 0
  swap _ _ _ _ := by simp [eq_comm]
  pair _ _ _ _ := by simp [and_comm]

/-- An explicit two-orbital realization. -/
def twoOrbitalModel : Model 2 :=
  modelOfIntegrals (diagonal ![-2, 0]) (diagonal_transpose _) twoOrbitalIntegrals

/-! ## A two-site cycle of the undamped Aufbau iteration -/

/-- Only the on-site integrals (ii|ii) are nonzero, with repulsion 2. -/
def twoSiteIntegrals : Integrals 2 where
  eri i j k l := if i = j ∧ i = k ∧ i = l then 2 else 0
  swap _ _ _ _ := by grind
  pair _ _ _ _ := by grind

/-- Two orthogonal sites with core energies 0 and 1 and no hopping. -/
def twoSiteModel : Model 2 :=
  modelOfIntegrals (diagonal ![0, 1]) (diagonal_transpose _) twoSiteIntegrals

/-- Half exchange leaves a level shift equal to the local electron population. -/
theorem two_site_fock (P : Mat 2) :
    fock twoSiteModel P = diagonal ![P 0 0, 1 + P 1 1] := by
  ext i j
  change diagonal (![0, 1] : Fin 2 → ℝ) i j +
    (∑ k, ∑ l, kernel twoSiteIntegrals i j k l * P k l) = _
  fin_cases i <;> fin_cases j <;>
    norm_num [kernel, twoSiteIntegrals, Fin.sum_univ_two, diagonal_apply]

/-- Spin-summed density of the doubly occupied site `i`. -/
def twoSiteDensity (i : Fin 2) : Mat 2 := density 1 {i}

/-- Doubly occupy the lower Fock level, choosing site 0 in case of equality. -/
def twoSiteStep (P : Mat 2) : Mat 2 :=
  let F := fock twoSiteModel P
  twoSiteDensity (if F 0 0 ≤ F 1 1 then 0 else 1)

/-! ## Kohn–Sham ensembles in an orthonormal site basis -/

namespace KohnShamEnsemble

/-- Fractional occupations are allowed, with unit capacity per orbital. -/
def ensemble (N : ℕ) (Γ : Mat n) : Prop :=
  Γᵀ = Γ ∧ Γ.PosSemidef ∧ (1 - Γ).PosSemidef ∧ Γ.trace = (N : ℝ)

/-- Site populations in the fixed orthonormal basis. -/
def density (Γ : Mat n) : Fin n → ℝ := Γ.diag

/-- The site density is the diagonal of the state matrix. -/
theorem density_apply (Γ : Mat n) (i : Fin n) : density Γ i = Γ i i := rfl

/-- The core and the Hartree, exchange and correlation functional in atomic units. -/
structure KSModel (n : ℕ) where
  /-- One-particle core matrix. -/
  core : Mat n
  /-- The core matrix is symmetric. -/
  symmetric : coreᵀ = core
  /-- Hartree and exchange-correlation functional. -/
  hxc : (Fin n → ℝ) → ℝ
  /-- Continuity of the density functional. -/
  continuous : Continuous hxc

/-- Discrete Kohn–Sham energy. -/
def ksEnergy (M : KSModel n) (Γ : Mat n) : ℝ :=
  (M.core * Γ).trace + M.hxc (density Γ)

/-- Variational criterion for a minimizing state. -/
def minimizes (M : KSModel n) (N : ℕ) (Γ : Mat n) : Prop :=
  ensemble N Γ ∧ ∀ D, ensemble N D → ksEnergy M Γ ≤ ksEnergy M D

/-- The site potential represents every directional derivative of the Hxc term. -/
def potential (M : KSModel n) (v : (Fin n → ℝ) → Fin n → ℝ) : Prop :=
  ∀ ρ d : Fin n → ℝ, HasDerivAt (fun t : ℝ => M.hxc (ρ + t • d)) (v ρ ⬝ᵥ d) 0

/-- Filling any `N` sites gives an admissible projector, including at both endpoints. -/
theorem ensemble_nonempty (N : ℕ) (hn : N ≤ n) : {Γ : Mat n | ensemble N Γ}.Nonempty := by
  obtain ⟨s, _, hs⟩ := Finset.exists_subset_card_eq
    (show N ≤ (Finset.univ : Finset (Fin n)).card by simpa using hn)
  refine ⟨occupation s, diagonal_transpose _, ?_, ?_, ?_⟩
  · exact PosSemidef.diagonal fun i => by by_cases hi : i ∈ s <;> simp [hi]
  · rw [occupation, ← diagonal_one, diagonal_sub]
    exact PosSemidef.diagonal fun i => by by_cases hi : i ∈ s <;> simp [hi]
  · simp [occupation, trace_diagonal, hs]

open scoped MatrixOrder in
private theorem norm_le_sqrt_trace {N : ℕ} {Γ : Mat n} (hΓ : ensemble N Γ) :
    ‖Γ‖ ≤ Real.sqrt N := by
  -- The commuting positive factors give Tr(Γ²) ≤ Tr(Γ).
  have hc : Commute Γ (1 - Γ) := (Commute.one_right Γ).sub_right (Commute.refl Γ)
  have h := (hc.mul_nonneg hΓ.2.1.nonneg hΓ.2.2.1.nonneg).posSemidef.trace_nonneg
  rw [mul_sub, mul_one, trace_sub, hΓ.2.2.2, sub_nonneg] at h
  rw [frobenius_norm_def, ← Real.sqrt_eq_rpow]
  apply Real.sqrt_le_sqrt
  simpa only [trace, diag_apply, Matrix.mul_apply, transpose_apply, Real.norm_eq_abs,
    Real.rpow_two, sq_abs, ← sq]
    using (show (Γ * Γᵀ).trace ≤ (N : ℝ) by rwa [hΓ.1])

/-- The semidefinite constraints and the trace constraint are closed, and the
Frobenius norm is bounded by the square root of the particle count. -/
theorem ensemble_compact (N : ℕ) : IsCompact {Γ : Mat n | ensemble N Γ} := by
  have hp : IsClosed {Γ : Mat n | Γ.PosSemidef} := isClosed_setOfPred_posSemidef
  have hc : IsClosed {Γ : Mat n | ensemble N Γ} :=
    (isClosed_eq continuous_id.matrix_transpose continuous_id).inter
      (hp.inter ((hp.preimage (continuous_const.sub continuous_id)).inter
        (isClosed_eq continuous_id.matrix_trace continuous_const)))
  apply (isCompact_closedBall (0 : Mat n) (Real.sqrt N)).of_isClosed_subset hc
  intro Γ hΓ
  simpa only [Metric.mem_closedBall, dist_zero_right] using norm_le_sqrt_trace hΓ

/-- Mixing two ensembles preserves both occupation bounds and the particle count. -/
theorem ensemble_convex (N : ℕ) : Convex ℝ {Γ : Mat n | ensemble N Γ} := by
  rintro Γ ⟨hs, hp, hq, ht⟩ D ⟨ds, dp, dq, dt⟩ a b ha hb hab
  refine ⟨?_, (hp.smul ha).add (dp.smul hb), ?_, ?_⟩
  · rw [transpose_add, transpose_smul, transpose_smul, hs, ds]
  · simpa only [smul_sub, sub_add_sub_comm, Convex.combo_self hab] using
      (hq.smul ha).add (dq.smul hb)
  · rw [trace_add, trace_smul, trace_smul, ht, dt, Convex.combo_self hab]

/-- Every admissible particle count has a global minimizer for continuous Hxc energy. -/
theorem exists_minimizer (M : KSModel n) (N : ℕ) (hn : N ≤ n) :
    ∃ Γ, minimizes M N Γ := by
  have hc : Continuous (ksEnergy M) :=
    (continuous_const.mul continuous_id).matrix_trace.add (M.continuous.comp continuous_matrix_diag)
  obtain ⟨Γ, hΓ, hmin⟩ :=
    (ensemble_compact N).exists_isMinOn (ensemble_nonempty N hn) hc.continuousOn
  exact ⟨Γ, hΓ, isMinOn_iff.mp hmin⟩

/-- Two degenerate sites with vanishing core and Hxc energy. -/
def freeModel : KSModel 2 := ⟨0, transpose_zero, fun _ => 0, continuous_const⟩

/-- Potential of the free model at zero density. -/
theorem free_potential : potential freeModel (fun _ => 0) := by
  intro ρ d
  simpa [freeModel] using (hasDerivAt_const (0 : ℝ) (0 : ℝ))

/-- Equal half occupations minimize the free two-site energy at particle count one. -/
theorem free_minimizer : minimizes freeModel 1 ((1 / 2 : ℝ) • 1) := by
  have hp : ((1 / 2 : ℝ) • (1 : Mat 2)).PosSemidef := PosSemidef.one.smul (by norm_num)
  refine ⟨⟨by simp, hp, ?_, ?_⟩, ?_⟩
  · have he : (1 : Mat 2) - (1 / 2 : ℝ) • 1 = (1 / 2 : ℝ) • 1 := by
      rw [sub_eq_iff_eq_add, ← add_smul]
      norm_num
    rwa [he]
  · norm_num [trace_smul, trace_one]
  · intro D _
    simp [ksEnergy, freeModel]

end KohnShamEnsemble

end
end FormalChem.QuantumChemistry.RoothaanHall
