import FormalChem.QuantumChemistry.LowdinOrthogonalization
import Chemlib.QuantumChemistry.BrillouinTheorem
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Closed-shell Roothaan–Hall equations and finite-basis Kohn–Sham ensembles

## ModelAssumptions

The Roothaan–Hall model uses a finite basis of linearly independent real
atomic orbitals, with two electrons per occupied spatial orbital.
The two-electron response is linear, symmetry preserving and reciprocal under
the trace pairing. These are the integral symmetries used in the variation of
the electronic energy. Orbital occupations in the SCF relation may select any
invariant subspace, including a subspace of a degenerate eigenspace.

The two-site counterexample imposes Aufbau filling in an orthonormal basis.
The on-site repulsion of 2 exceeds the core level spacing of 1. Double occupation
raises the occupied level above the other level at either site. The undamped
iteration therefore alternates between two densities with Fock gaps of 1 and 3.
A positive gap along the orbit alone does not ensure convergence when the
interaction can reverse the ordering of the levels.

The Kohn–Sham ensemble model uses the following conventions.

1. In a real orthonormal site basis, occupations lie in [0, 1] and sum to the
   prescribed particle count. The diagonal of the density matrix gives the site populations.
2. The one-electron core Hamiltonian is real symmetric.
3. Continuity of the Hartree, exchange and correlation energy suffices for
   existence. For self-consistency, a site potential must also represent its
   directional derivatives along straight lines.
4. Energies are expressed in atomic units (ℏ = mₑ = e = 4πε₀ = 1).
5. The finite-dimensional conclusions are linearized variational optimality
   and commutation with the effective Hamiltonian. Neither idempotency nor
   convergence of an iterative scheme is assumed or inferred for these ensembles.

C. C. J. Roothaan, Rev. Mod. Phys. 23 (1951), 69–89.
W. Kohn and L. J. Sham, Phys. Rev. 140 (1965), A1133–A1138.
-/

namespace FormalChem.QuantumChemistry.RoothaanHall

noncomputable section
open Matrix LowdinOrthogonalization
open scoped Matrix

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

/-- Core Hamiltonian and the Coulomb/exchange response to a spin-summed density. -/
structure Model (n : ℕ) where
  core : Mat n
  core_symm : coreᵀ = core
  response : Mat n →ₗ[ℝ] Mat n
  response_symm : ∀ P, Pᵀ = P → (response P)ᵀ = response P
  reciprocal : ∀ A B, ((response A) * B).trace = (A * response B).trace

variable {n : ℕ}

def fock (M : Model n) (P : Mat n) := M.core + M.response P

theorem fock_symmetric (M : Model n) {P : Mat n} (hP : Pᵀ = P) :
    (fock M P)ᵀ = fock M P := by
  simp only [fock, transpose_add, M.core_symm, M.response_symm _ hP]

/-- Chemists' real spatial-orbital electron-repulsion integrals. -/
structure Integrals (n : ℕ) where
  eri : Fin n → Fin n → Fin n → Fin n → ℝ
  swap : ∀ i j k l, eri j i k l = eri i j k l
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

def occupation (s : Finset (Fin n)) : Mat n := diagonal fun i => if i ∈ s then 1 else 0

private theorem occ_symm (s : Finset (Fin n)) : (occupation s)ᵀ = occupation s :=
  diagonal_transpose _

private theorem occ_sq (s : Finset (Fin n)) : occupation s * occupation s = occupation s := by
  unfold occupation
  rw [diagonal_mul_diagonal]
  congr 1
  funext i
  by_cases hi : i ∈ s <;> simp [hi]

/-- Unoccupied columns of the full coefficient matrix are set to zero. -/
def occupied (C : Mat n) (s : Finset (Fin n)) := C * occupation s

def density (C : Mat n) (s : Finset (Fin n)) : Mat n :=
  (2 : ℝ) • (occupied C s * (occupied C s)ᵀ)

private theorem density_eq (C : Mat n) (s : Finset (Fin n)) :
    density C s = (2 : ℝ) • (C * occupation s * Cᵀ) := by
  simp only [density, occupied, transpose_mul, occ_symm, mul_assoc]
  rw [← mul_assoc (occupation s), occ_sq]

/-- Closed-shell electronic energy in the occupied orbitals. -/
def energy (M : Model n) (C : Mat n) (s : Finset (Fin n)) : ℝ :=
  ((occupied C s)ᵀ * (M.core + fock M (density C s)) * occupied C s).trace

private theorem density_symm (C : Mat n) (s : Finset (Fin n)) :
    (density C s)ᵀ = density C s := by
  simp only [density, transpose_smul, transpose_mul, transpose_transpose]

private theorem complete_frame {C S : Mat n} (hc : Cᵀ * S * C = 1) :
    C * (Cᵀ * S) = 1 := mul_eq_one_comm.mp hc

theorem density_idempotent {C S : Mat n} (hc : Cᵀ * S * C = 1) (s : Finset (Fin n)) :
    density C s * S * density C s = (2 : ℝ) • density C s := by
  rw [density_eq]
  simp only [Matrix.smul_mul, Matrix.mul_smul, mul_assoc]
  rw [← mul_assoc Cᵀ S, ← mul_assoc (Cᵀ * S) C, hc, one_mul,
    ← mul_assoc (occupation s), occ_sq]

/-- The overlap-weighted trace counts both electrons in each occupied orbital. -/
theorem density_electron_count {S C : Mat n} (hc : Cᵀ * S * C = 1) (s : Finset (Fin n)) :
    (S * density C s).trace = 2 * (s.card : ℝ) := by
  rw [density_eq, Matrix.mul_smul, trace_smul, smul_eq_mul]
  congr 1
  rw [← mul_assoc, trace_mul_cycle, ← mul_assoc (Cᵀ * S), hc, one_mul]
  simp [occupation, trace_diagonal]

private theorem sqrt_symm {S : Mat n} (h : S.PosDef) : (overlapSqrt h)ᵀ = overlapSqrt h := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using (overlapSqrt_posDef h).1.eq

private theorem invsqrt_symm {S : Mat n} (h : S.PosDef) : (inverseSqrt h)ᵀ = inverseSqrt h := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using (inverseSqrt_posDef h).1.eq

private theorem sx {S : Mat n} (h : S.PosDef) : S * inverseSqrt h = overlapSqrt h := by
  calc S * inverseSqrt h = (overlapSqrt h * overlapSqrt h) * inverseSqrt h := by
         rw [← sq, overlapSqrt_sq]
       _ = _ := by rw [mul_assoc, overlapSqrt_mul_inverseSqrt, mul_one]

def reducedFock {S : Mat n} (h : S.PosDef) (F : Mat n) :=
  (inverseSqrt h)ᵀ * F * inverseSqrt h

theorem reducedFock_symmetric {S F : Mat n} (h : S.PosDef) (hf : Fᵀ = F) :
    (reducedFock h F)ᵀ = reducedFock h F := by
  simp only [reducedFock, transpose_mul, transpose_transpose, hf, mul_assoc]

theorem lowdin_equivalence {S : Mat n} (h : S.PosDef) (F C E : Mat n) :
    (F * C = S * C * E ∧ Cᵀ * S * C = 1) ↔
    (reducedFock h F * (overlapSqrt h * C) = overlapSqrt h * C * E ∧
      (overlapSqrt h * C)ᵀ * (overlapSqrt h * C) = 1) := by
  have hxs : inverseSqrt h * S = overlapSqrt h := by
    simpa only [transpose_mul, invsqrt_symm, sqrt_symm,
      ← conjTranspose_eq_transpose_of_trivial S, h.1.eq] using congrArg transpose (sx h)
  have gram : (overlapSqrt h * C)ᵀ * (overlapSqrt h * C) = Cᵀ * S * C := by
    simp only [transpose_mul, sqrt_symm, mul_assoc]
    rw [← mul_assoc (overlapSqrt h), ← sq, overlapSqrt_sq]
  rw [gram]
  apply and_congr_left
  intro _
  simp only [reducedFock, invsqrt_symm, mul_assoc]
  rw [← mul_assoc (inverseSqrt h) (overlapSqrt h), inverseSqrt_mul_overlapSqrt, one_mul]
  constructor
  · intro he
    rw [he, ← mul_assoc, hxs]
  · intro he
    have hh := congrArg (overlapSqrt h * ·) he
    simpa only [← mul_assoc, overlapSqrt_mul_inverseSqrt, one_mul, ← sq, overlapSqrt_sq]
      using hh

theorem lowdin_commutator {S : Mat n} (h : S.PosDef) (F P : Mat n) :
    F * P * S = S * P * F ↔
    reducedFock h F * (overlapSqrt h * P * overlapSqrt h) =
      (overlapSqrt h * P * overlapSqrt h) * reducedFock h F := by
  let X := inverseSqrt h
  let Y := overlapSqrt h
  have xy : X * Y = 1 := inverseSqrt_mul_overlapSqrt h
  have yx : Y * X = 1 := overlapSqrt_mul_inverseSqrt h
  have yy : Y * Y = S := by simpa only [← sq] using overlapSqrt_sq h
  simp only [reducedFock, invsqrt_symm]
  change _ ↔ (X * F * X) * (Y * P * Y) = (Y * P * Y) * (X * F * X)
  simp only [mul_assoc]
  rw [← mul_assoc X Y, xy, one_mul, ← mul_assoc Y X, yx, one_mul]
  have xy' (A : Mat n) : X * (Y * A) = A := by rw [← mul_assoc, xy, one_mul]
  have yx' (A : Mat n) : Y * (X * A) = A := by rw [← mul_assoc, yx, one_mul]
  constructor
  · intro he
    have hh := congrArg (fun A => X * A * X) he
    simpa only [← yy, mul_assoc, yx, mul_one, xy'] using hh
  · intro he
    have hh := congrArg (fun A => Y * A * Y) he
    simpa only [← yy, mul_assoc, xy, mul_one, yx'] using hh

open scoped Matrix.Norms.Frobenius

private theorem linear_deriv {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : E →ₗ[ℝ] G) {c : ℝ → E} {v : E} (hc : HasDerivAt c v 0) :
    HasDerivAt (fun t => L (c t)) (L v) 0 :=
  L.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 hc

private theorem energy_density (M : Model n) (C : Mat n) (s : Finset (Fin n)) :
    energy M C s = ((M.core + fock M (density C s)) *
      (occupied C s * (occupied C s)ᵀ)).trace := by
  unfold energy
  rw [trace_mul_comm, trace_mul_cycle']

/-- First variation on any differentiable orbital path, before imposing its tangent constraint. -/
theorem energy_derivative (M : Model n) (s : Finset (Fin n)) {c : ℝ → Mat n} {v : Mat n}
    (hc : HasDerivAt c v 0) :
    HasDerivAt (fun t => energy M (c t) s)
      (4 * ((occupied (c 0) s)ᵀ * fock M (density (c 0) s) * occupied v s).trace) 0 := by
  let O := occupied (c 0) s
  let W := occupied v s
  let D := O * Oᵀ
  let V := W * Oᵀ + O * Wᵀ
  let d := fun t => occupied (c t) s * (occupied (c t) s)ᵀ
  have ho : HasDerivAt (fun t => occupied (c t) s) W 0 := hc.mul_const _
  have ht : HasDerivAt (fun t => (occupied (c t) s)ᵀ) Wᵀ 0 :=
    linear_deriv (transposeLinearEquiv (Fin n) (Fin n) ℝ ℝ).toLinearMap ho
  have hd : HasDerivAt d V 0 := ho.mul ht
  have hp : HasDerivAt (fun t => density (c t) s) ((2 : ℝ) • V) 0 := hd.const_smul (2 : ℝ)
  have hg := linear_deriv M.response hp
  have hh := ((hg.const_add M.core).const_add M.core).mul hd
  have he := linear_deriv (traceLinearMap (Fin n) ℝ ℝ) hh
  simp_rw [energy_density]
  apply he.congr_deriv
  let F := fock M (density (c 0) s)
  change (M.response ((2 : ℝ) • V) * D + (M.core + F) * V).trace =
    4 * (Oᵀ * F * W).trace
  have hrec : (M.response ((2 : ℝ) • V) * D).trace =
      (M.response (density (c 0) s) * V).trace := by
    change _ = (M.response ((2 : ℝ) • D) * V).trace
    simp only [map_smul, Matrix.smul_mul, trace_smul]
    rw [M.reciprocal, trace_mul_comm]
  have hF : Fᵀ = F := fock_symmetric _ (density_symm ..)
  have hcross : (F * (O * Wᵀ)).trace = (Oᵀ * F * W).trace := by
    rw [← trace_transpose, transpose_mul, transpose_mul, transpose_transpose, hF,
      trace_mul_cycle, trace_mul_comm, mul_assoc]
  have hcross' : (F * (W * Oᵀ)).trace = (Oᵀ * F * W).trace := by
    rw [trace_mul_cycle', mul_assoc]
  have htr : (F * V).trace = 2 * (Oᵀ * F * W).trace := by
    simp only [V, mul_add, trace_add, hcross, hcross', two_mul]
  rw [trace_add, hrec, add_mul, trace_add]
  have hsum : (M.core * V).trace + (M.response (density (c 0) s) * V).trace =
      (F * V).trace := by simp only [F, fock, add_mul, trace_add]
  linarith

/-- The linearized overlap constraint on a full orbital velocity. -/
def Tangent (S C v : Mat n) : Prop := (Cᵀ * S * v)ᵀ = -(Cᵀ * S * v)

/-- Vanishing differential on every admissible velocity. -/
def Stationary (M : Model n) (S C : Mat n) (s : Finset (Fin n)) : Prop :=
  ∀ v, Tangent S C v → HasDerivAt (fun t : ℝ => energy M (C + t • v) s) 0 0

private theorem skew_trace_iff (T : Mat n) :
    (∀ K : Mat n, Kᵀ = -K → (T * K).trace = 0) ↔ Tᵀ = T := by
  constructor
  · intro h
    ext i j
    have hh := h (single i j 1 - single j i 1) (by simp [transpose_sub, transpose_single])
    simpa [mul_sub, trace_sub, trace_mul_single, sub_eq_zero] using hh
  · intro ht K hk
    have he := trace_transpose (T * K)
    rw [transpose_mul, ht, hk, neg_mul, trace_neg, trace_mul_comm K T] at he
    linarith

private theorem orbital_trace (C F K : Mat n) (s : Finset (Fin n)) :
    ((occupied C s)ᵀ * F * occupied (C * K) s).trace =
    ((occupation s * (Cᵀ * F * C)) * K).trace := by
  simp only [occupied, transpose_mul, occ_symm, ← mul_assoc]
  rw [trace_mul_comm _ (occupation s)]
  simp only [← mul_assoc, occ_sq]

private theorem symm_congruence {F : Mat n} (C : Mat n) (hf : Fᵀ = F) :
    (Cᵀ * F * C)ᵀ = Cᵀ * F * C := by
  simp only [transpose_mul, transpose_transpose, hf, mul_assoc]

private theorem affine_derivative (C v : Mat n) : HasDerivAt (fun t : ℝ => C + t • v) v 0 := by
  apply hasDerivAt_pi.mpr
  intro i
  apply hasDerivAt_pi.mpr
  intro j
  change HasDerivAt (fun t : ℝ => C i j + t * v i j) (v i j) 0
  simpa only [one_mul, id_eq] using
    ((hasDerivAt_id (0 : ℝ)).mul_const (v i j)).const_add (C i j)

private theorem stationary_commutes (M : Model n) {S C : Mat n} (hc : Cᵀ * S * C = 1)
    (s : Finset (Fin n)) :
    Stationary M S C s ↔
    (Cᵀ * fock M (density C s) * C) * occupation s =
      occupation s * (Cᵀ * fock M (density C s) * C) := by
  let F := fock M (density C s)
  let B := Cᵀ * F * C
  have hb : Bᵀ = B := symm_congruence C (fock_symmetric _ (density_symm ..))
  have hv (v : Mat n) : HasDerivAt (fun t : ℝ => energy M (C + t • v) s)
      (4 * ((occupied C s)ᵀ * F * occupied v s).trace) 0 := by
    simpa [F] using energy_derivative M s (affine_derivative C v)
  change _ ↔ B * occupation s = occupation s * B
  rw [← show (occupation s * B)ᵀ = B * occupation s by rw [transpose_mul, hb, occ_symm],
    ← skew_trace_iff]
  constructor
  · intro h K hk
    have ht : Tangent S C (C * K) := by
      simp only [Tangent, ← mul_assoc, hc, one_mul, hk]
    have he := (hv (C * K)).unique (h _ ht)
    rw [orbital_trace] at he
    change 4 * ((occupation s * B) * K).trace = 0 at he
    linarith
  · intro h v ht
    let K := Cᵀ * S * v
    have he : C * K = v := by rw [show C * K = C * (Cᵀ * S) * v by simp [K, mul_assoc],
        complete_frame hc, one_mul]
    have hz := h K ht
    have htr := orbital_trace C F K s
    rw [he] at htr
    rw [← htr] at hz
    simpa only [hz, mul_zero] using hv v

/-- The tangent-space test is equivalent to stationarity on exactly normalized
paths. Each skew velocity is realized by a matrix exponential. -/
theorem stationary_iff_normalized_paths (M : Model n) {S C : Mat n} (hs : S.PosDef)
    (hc : Cᵀ * S * C = 1) (s : Finset (Fin n)) :
    Stationary M S C s ↔ ∀ (c : ℝ → Mat n) (v : Mat n), c 0 = C →
      (∀ t, (c t)ᵀ * S * c t = 1) → HasDerivAt c v 0 →
      HasDerivAt (fun t => energy M (c t) s) 0 0 := by
  have slope (c : ℝ → Mat n) (v : Mat n) (h0 : c 0 = C) (hv : HasDerivAt c v 0) :
      HasDerivAt (fun t => energy M (c t) s)
        (4 * ((occupied C s)ᵀ * fock M (density C s) * occupied v s).trace) 0 := by
    simpa only [h0] using energy_derivative M s hv
  have aff (v : Mat n) := slope _ v (by simp : C + (0 : ℝ) • v = C) (affine_derivative C v)
  constructor
  · intro h c v h0 hg hv
    have ht : HasDerivAt (fun t => (c t)ᵀ) vᵀ 0 :=
      linear_deriv (transposeLinearEquiv (Fin n) (Fin n) ℝ ℝ).toLinearMap hv
    have he := (ht.mul_const S).mul hv
    have hconst : HasDerivAt (fun t => (c t)ᵀ * S * c t) 0 0 := by
      simp_rw [hg]
      exact hasDerivAt_const _ _
    have hz := he.unique hconst
    change vᵀ * S * c 0 + (c 0)ᵀ * S * v = 0 at hz
    have htan : Tangent S C v := by
      rw [h0] at hz
      simpa only [Tangent, transpose_mul, transpose_transpose, hs.1.isSymm.eq, ← mul_assoc]
        using eq_neg_of_add_eq_zero_left hz
    exact (slope c v h0 hv).congr_deriv ((aff v).unique (h v htan))
  · intro h v hv
    let K := Cᵀ * S * v
    have hk : Kᵀ = -K := hv
    have ck : C * K = v := by
      change C * (Cᵀ * S * v) = v
      rw [← mul_assoc, complete_frame hc, one_mul]
    let c := fun t : ℝ => C * NormedSpace.exp (t • K)
    have h0 : c 0 = C := by simp [c]
    have hd : HasDerivAt c v 0 := by
      have he := (hasDerivAt_exp_smul_const K (0 : ℝ)).const_mul C
      simp only [zero_smul, NormedSpace.exp_zero, one_mul, ck] at he
      exact he
    have hg (t : ℝ) : (c t)ᵀ * S * c t = 1 := by
      let U := NormedSpace.exp (t • K)
      have hu : U ∈ unitary (Mat n) := by
        apply NormedSpace.exp_mem_unitary_of_mem_skewAdjoint
        change star (t • K) = -(t • K)
        rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial, transpose_smul, hk, smul_neg]
      change (C * U)ᵀ * S * (C * U) = 1
      rw [transpose_mul, mul_assoc, mul_assoc, ← mul_assoc S C, ← mul_assoc Cᵀ,
        ← mul_assoc Cᵀ S, hc, one_mul]
      simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using hu.1
    exact (aff v).congr_deriv ((slope c v h0 hd).unique (h c v h0 hg hd))

/-- The occupied–virtual block in molecular-orbital coordinates. -/
def ZeroBlock (B : Mat n) (s : Finset (Fin n)) : Prop :=
  ∀ i ∈ s, ∀ j ∉ s, B i j = 0

private theorem commutes_iff_block {B : Mat n} (hb : Bᵀ = B) (s : Finset (Fin n)) :
    B * occupation s = occupation s * B ↔ ZeroBlock B s := by
  constructor
  · intro h i hi j hj
    have e := congrFun (congrFun h i) j
    simpa [occupation, mul_diagonal, diagonal_mul, hi, hj] using e.symm
  · intro h
    ext i j
    have hs : B j i = B i j := congrFun (congrFun hb i) j
    by_cases hi : i ∈ s <;> by_cases hj : j ∈ s
    · simp [occupation, mul_diagonal, diagonal_mul, hi, hj]
    · simp [occupation, mul_diagonal, diagonal_mul, hi, hj, h i hi j hj]
    · simp [occupation, mul_diagonal, diagonal_mul, hi, hj, ← hs, h j hj i hi]
    · simp [occupation, mul_diagonal, diagonal_mul, hi, hj]

theorem stationary_iff_zeroBlock (M : Model n) {S C : Mat n} (hc : Cᵀ * S * C = 1)
    (s : Finset (Fin n)) :
    Stationary M S C s ↔ ZeroBlock (Cᵀ * fock M (density C s) * C) s :=
  (stationary_commutes M hc s).trans
    (commutes_iff_block (symm_congruence _ (fock_symmetric _ (density_symm ..))) _)

private theorem spectral_factors {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : Matrix ι ι ℝ} (hb : Bᵀ = B) :
    ∃ (U : Matrix ι ι ℝ) (e : ι → ℝ),
      Uᵀ * U = 1 ∧ B * U = U * diagonal e := by
  have h : B.IsHermitian := by simpa only [IsHermitian, conjTranspose_eq_transpose_of_trivial]
  let U := h.eigenvectorUnitary
  refine ⟨U.val, h.eigenvalues, ?_, ?_⟩
  · simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using U.property.1
  · have hs : B = U.val * diagonal h.eigenvalues * star U.val := h.spectral_theorem
    calc
      B * U.val = _ := congrArg (· * U.val) hs
      _ = _ := by rw [mul_assoc _ (star U.val), U.property.1, mul_one]

/-- Diagonalize the two real symmetric diagonal blocks separately. -/
private theorem block_rotation {B : Mat n} (hb : Bᵀ = B) (s : Finset (Fin n))
    (hz : ZeroBlock B s) :
    ∃ (U : Mat n) (eps : Fin n → ℝ), Uᵀ * U = 1 ∧
      U * occupation s = occupation s * U ∧ B * U = U * diagonal eps := by
  classical
  let e := Equiv.sumCompl (fun i : Fin n => i ∈ s)
  let A := B.submatrix (fun i : {i // i ∈ s} => i.val) (fun i : {i // i ∈ s} => i.val)
  let D := B.submatrix (fun i : {i // i ∉ s} => i.val) (fun i : {i // i ∉ s} => i.val)
  have hs (i j : Fin n) : B j i = B i j := congrFun (congrFun hb i) j
  obtain ⟨V, a, hv, ha⟩ := spectral_factors (B := A) (by ext i j; exact hs _ _)
  obtain ⟨W, b, hw, hd⟩ := spectral_factors (B := D) (by ext i j; exact hs _ _)
  let R := fromBlocks V 0 0 W
  have hR : Rᵀ * R = 1 := by
    simp [R, fromBlocks_transpose, fromBlocks_multiply, hv, hw, fromBlocks_one]
  have heB : B.submatrix e e = fromBlocks A 0 0 D := by
    ext (i | i) (j | j)
    · rfl
    · exact hz _ i.property _ j.property
    · exact (hs j i).trans (hz _ j.property _ i.property)
    · rfl
  have heQ : (occupation s).submatrix e e = fromBlocks 1 0 0 0 := by
    rw [occupation, submatrix_diagonal_equiv]
    ext (i | i) (j | j) <;> simp [diagonal_apply, Matrix.one_apply, Function.comp_def, e, i.property]
  have heR : B.submatrix e e * R = R * diagonal (Sum.elim a b) := by
    rw [heB, ← fromBlocks_diagonal]
    simp only [R, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, zero_add, add_zero, ha, hd]
  have heC : R * (occupation s).submatrix e e = (occupation s).submatrix e e * R := by
    rw [heQ]
    simp [R, fromBlocks_multiply]
  let U := R.submatrix e.symm e.symm
  have hu : U.submatrix e e = R := by ext i j; simp [U, submatrix]
  let eps := (Sum.elim a b) ∘ e.symm
  have hep : (diagonal eps).submatrix e e = diagonal (Sum.elim a b) := by
    rw [submatrix_diagonal_equiv]
    congr 1
    funext i
    simp [eps]
  have inj {X Y : Mat n} (he : X.submatrix e e = Y.submatrix e e) : X = Y :=
    (reindex e.symm e.symm).injective he
  refine ⟨U, eps, inj ?_, inj ?_, inj ?_⟩
  · rw [← submatrix_mul_equiv _ _ _ e, submatrix_one_equiv, ← transpose_submatrix, hu, hR]
  · rw [← submatrix_mul_equiv _ _ _ e, ← submatrix_mul_equiv (occupation s) _ _ e, hu, heC]
  · rw [← submatrix_mul_equiv _ _ _ e, ← submatrix_mul_equiv U _ _ e, hu, hep, heR]

private theorem canonical_eq_iff {S C F E : Mat n} (hc : Cᵀ * S * C = 1) :
    F * C = S * C * E ↔ Cᵀ * F * C = E := by
  have h := mul_eq_one_comm.mp (show Cᵀ * (S * C) = 1 by rwa [← mul_assoc])
  constructor
  · intro he
    rw [mul_assoc, he, ← mul_assoc, ← mul_assoc, hc, one_mul]
  · rintro rfl
    rw [← mul_assoc (S * C) (Cᵀ * F), ← mul_assoc, h, one_mul]

/-- Orthogonal changes within the two occupation sectors leave the density unchanged. -/
theorem density_rotation {C U : Mat n} {s : Finset (Fin n)} (hu : Uᵀ * U = 1)
    (hq : U * occupation s = occupation s * U) : density (C * U) s = density C s := by
  rw [density_eq, density_eq, transpose_mul]
  simp only [mul_assoc]
  rw [← mul_assoc U (occupation s), hq, mul_assoc (occupation s),
    ← mul_assoc U Uᵀ, mul_eq_one_comm.mp hu, one_mul]

/-- A canonical rotation preserves the occupation sectors and the normalized full basis. -/
def Canonical (S C F : Mat n) (s : Finset (Fin n)) : Prop :=
  ∃ (U : Mat n) (eps : Fin n → ℝ), Uᵀ * U = 1 ∧ U * occupation s = occupation s * U ∧
    (C * U)ᵀ * S * (C * U) = 1 ∧ F * (C * U) = S * (C * U) * diagonal eps

theorem zeroBlock_iff_canonical {S C F : Mat n} (hc : Cᵀ * S * C = 1) (hf : Fᵀ = F)
    (s : Finset (Fin n)) :
    ZeroBlock (Cᵀ * F * C) s ↔ Canonical S C F s := by
  let B := Cᵀ * F * C
  have hb : Bᵀ = B := symm_congruence _ hf
  have gram (U : Mat n) : (C * U)ᵀ * S * (C * U) = Uᵀ * U := by
    simp only [transpose_mul, mul_assoc]
    rw [← mul_assoc Cᵀ, ← mul_assoc (Cᵀ * S), hc, one_mul]
  constructor
  · intro hz
    obtain ⟨U, eps, hu, hq, he⟩ := block_rotation hb s hz
    have hg := (gram U).trans hu
    refine ⟨U, eps, hu, hq, hg, (canonical_eq_iff hg).mpr ?_⟩
    change Cᵀ * F * C * U = U * diagonal eps at he
    simpa only [transpose_mul, mul_assoc, ← mul_assoc Uᵀ U, hu, one_mul] using
      congrArg (Uᵀ * ·) he
  · rintro ⟨U, eps, hu, hq, hg, he⟩
    have hdiag := (canonical_eq_iff hg).mp he
    have hu' := mul_eq_one_comm.mp hu
    have hd : B = U * diagonal eps * Uᵀ := by
      rw [← hdiag]
      simp only [B, transpose_mul, mul_assoc, hu', mul_one]
      rw [← mul_assoc U Uᵀ, hu', one_mul]
    apply (commutes_iff_block hb s).mp
    have ht : Uᵀ * occupation s = occupation s * Uᵀ := by
      simpa only [transpose_mul, occ_symm] using (congrArg transpose hq).symm
    have hdq : diagonal eps * occupation s = occupation s * diagonal eps := by
      simp [occupation, diagonal_mul_diagonal, mul_comm]
    rw [hd]
    simp only [mul_assoc]
    rw [ht, ← mul_assoc (diagonal eps) (occupation s), hdq, mul_assoc,
      ← mul_assoc U (occupation s), hq, mul_assoc]

theorem stationary_iff_canonical (M : Model n) {S C : Mat n} (hc : Cᵀ * S * C = 1)
    (s : Finset (Fin n)) :
    Stationary M S C s ↔ Canonical S C (fock M (density C s)) s :=
  (stationary_iff_zeroBlock M hc s).trans (zeroBlock_iff_canonical hc
    (fock_symmetric _ (density_symm ..)) s)

/-- A determinant satisfying the upstream Slater–Condon single-substitution rule
has the same occupied–virtual stationarity test in its molecular-orbital basis. -/
theorem brillouin_stationarity {p q : ℕ} (N : Chemlib.QuantumChemistry.BrillouinTheorem.ModelAssumptions p q)
    (M : Model n) {C S : Mat n} (hc : Cᵀ * S * C = 1) (s : Finset (Fin n))
    (a : {i // i ∈ s} → Fin p) (r : {i // i ∉ s} → Fin q)
    (basis_match : ∀ i j, (Cᵀ * fock M (density C s) * C) i.val j.val =
      Chemlib.QuantumChemistry.BrillouinTheorem.fock N.h N.g (.inl (a i)) (.inr (r j))) : Stationary M S C s := by
  apply (stationary_iff_zeroBlock M hc s).mpr
  intro i hi j hj
  exact (basis_match ⟨i, hi⟩ ⟨j, hj⟩).trans (Chemlib.QuantumChemistry.BrillouinTheorem.fock_entry_zero N _ _)

private theorem frame_commutator {S C F : Mat n} (hc : Cᵀ * S * C = 1)
    (s : Finset (Fin n)) :
    F * density C s * S = S * density C s * F ↔
    (Cᵀ * F * C) * occupation s = occupation s * (Cᵀ * F * C) := by
  let L := Cᵀ
  let R := C
  have left : L * (S * R) = 1 := by simpa only [L, R, ← mul_assoc] using hc
  have right : (S * R) * L = 1 := mul_eq_one_comm.mp left
  have rl : R * (L * S) = 1 := complete_frame hc
  have cancel (A B : Mat n) : L * A * R = L * B * R ↔ A = B := by
    constructor
    · intro he
      have undo (T : Mat n) : (S * R) * (L * T * R) * (L * S) = T := by
        calc _ = ((S * R) * L) * T * (R * (L * S)) := by simp only [mul_assoc]
             _ = T := by rw [right, rl, one_mul, mul_one]
      exact (undo A).symm.trans ((congrArg (fun T => (S * R) * T * (L * S)) he).trans (undo B))
    · rintro rfl
      rfl
  rw [density_eq]
  simp only [Matrix.mul_smul, Matrix.smul_mul, smul_right_inj (by norm_num : (2 : ℝ) ≠ 0)]
  rw [← cancel]
  change L * (F * (R * occupation s * L) * S) * R =
      L * (S * (R * occupation s * L) * F) * R ↔ _
  have ls (A : Mat n) : L * (S * (R * A)) = A := by rw [← mul_assoc S, ← mul_assoc, left, one_mul]
  simp only [mul_assoc, ls, left, mul_one, L, R] at *

/-- A density-to-Fock-to-projector SCF step. Any chosen occupied set is allowed;
a prescribed Aufbau filling would impose a further eigenvalue ordering. -/
def ScfStep (M : Model n) (S input output : Mat n) : Prop :=
  ∃ (C : Mat n) (s : Finset (Fin n)) (eps : Fin n → ℝ), Cᵀ * S * C = 1 ∧
    fock M input * C = S * C * diagonal eps ∧ output = density C s ∧
    (S * output).trace = (S * input).trace

private theorem diagonal_commutes (eps : Fin n → ℝ) (s : Finset (Fin n)) :
    diagonal eps * occupation s = occupation s * diagonal eps := by
  simp [occupation, diagonal_mul_diagonal, mul_comm]

/-- Every symmetric metric projector admits an overlap-orthonormal occupied frame. -/
theorem density_representation {S P : Mat n} (h : S.PosDef) (hp : Pᵀ = P)
    (hi : P * S * P = (2 : ℝ) • P) :
    ∃ (C : Mat n) (s : Finset (Fin n)), Cᵀ * S * C = 1 ∧ P = density C s := by
  let Y := overlapSqrt h
  let X := inverseSqrt h
  let A := Y * P * Y
  have hy : Yᵀ = Y := sqrt_symm h
  have hx : Xᵀ = X := invsqrt_symm h
  have xy : X * Y = 1 := inverseSqrt_mul_overlapSqrt h
  have yx : Y * X = 1 := overlapSqrt_mul_inverseSqrt h
  have yy : Y * Y = S := by simpa only [← sq] using overlapSqrt_sq h
  have ha : Aᵀ = A := by simp only [A, transpose_mul, hp, hy, mul_assoc]
  obtain ⟨U, eps, hu, he⟩ := spectral_factors ha
  have hu' := mul_eq_one_comm.mp hu
  have hsq : A * A = (2 : ℝ) • A := by
    calc
      A * A = Y * (P * (Y * Y) * P) * Y := by simp only [A, mul_assoc]
      _ = _ := by rw [yy, hi, Matrix.mul_smul, Matrix.smul_mul]
  have diag_sq : diagonal eps * diagonal eps = (2 : ℝ) • diagonal eps := by
    have he' := congrArg (fun T => Uᵀ * (T * U)) hsq
    simpa only [mul_assoc, he, ← mul_assoc A U, ← mul_assoc Uᵀ U, hu, one_mul,
      Matrix.smul_mul, Matrix.mul_smul] using he'
  let s := Finset.univ.filter fun i => eps i = 2
  have hd : diagonal eps = (2 : ℝ) • occupation s := by
    ext i j
    by_cases hij : i = j
    · subst j
      have hh := congrFun (congrFun diag_sq i) i
      have hei : eps i * eps i = 2 * eps i := by simpa [diagonal_mul_diagonal] using hh
      have hez : eps i * (eps i - 2) = 0 := by linarith only [hei]
      have hz := (mul_eq_zero.mp hez).imp_right sub_eq_zero.mp
      rcases hz with hz | hz <;> simp [occupation, s, hz]
    · simp [occupation, hij]
  have hA : A = (2 : ℝ) • (U * occupation s * Uᵀ) := by
    calc A = A * U * Uᵀ := by rw [mul_assoc, hu', mul_one]
         _ = _ := by rw [he, hd, Matrix.mul_smul, Matrix.smul_mul]
  have hg : Xᵀ * S * X = 1 := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using inverseSqrt_orthogonalizes h
  refine ⟨X * U, s, ?_, ?_⟩
  · simp only [transpose_mul, mul_assoc]
    rw [← mul_assoc Xᵀ S, ← mul_assoc (Xᵀ * S), hg, one_mul, hu]
  · calc
      P = X * A * X := by simp only [A, mul_assoc, yx, mul_one, ← mul_assoc X Y, xy, one_mul]
      _ = density (X * U) s := by
        rw [hA, density_eq, transpose_mul, hx, Matrix.mul_smul, Matrix.smul_mul]
        simp only [mul_assoc]

theorem scf_fixed_point_iff {S P : Mat n} (M : Model n) (h : S.PosDef) (hp : Pᵀ = P)
    (hi : P * S * P = (2 : ℝ) • P) :
    ScfStep M S P P ↔ fock M P * P * S = S * P * fock M P := by
  constructor
  · rintro ⟨C, s, eps, hc, he, rfl, _⟩
    apply (frame_commutator hc s).mpr
    rw [(canonical_eq_iff hc).mp he]
    exact diagonal_commutes _ _
  · intro hcomm
    obtain ⟨C, s, hc, rfl⟩ := density_representation h hp hi
    have hz := (stationary_commutes M hc s).mpr ((frame_commutator hc s).mp hcomm)
    obtain ⟨U, eps, hu, hq, hg, he⟩ := (stationary_iff_canonical M hc s).mp hz
    exact ⟨C * U, s, eps, hg, he, (density_rotation hu hq).symm, rfl⟩

/-- Every symmetric Fock matrix has real generalized orbital energies and
an overlap-orthonormal eigenbasis. -/
theorem generalized_eigenbasis {S F : Mat n} (h : S.PosDef) (hf : Fᵀ = F) :
    ∃ (C : Mat n) (eps : Fin n → ℝ), F * C = S * C * diagonal eps ∧ Cᵀ * S * C = 1 := by
  obtain ⟨U, eps, hu, he⟩ := spectral_factors (reducedFock_symmetric h hf)
  refine ⟨inverseSqrt h * U, eps, (lowdin_equivalence h _ _ _).mpr ?_⟩
  rw [← mul_assoc (overlapSqrt h) (inverseSqrt h), overlapSqrt_mul_inverseSqrt, one_mul]
  exact ⟨he, hu⟩

/-- Two symmetry-adapted orbitals with (ij|kl) = δij δkl. -/
def twoOrbitalIntegrals : Integrals 2 where
  eri i j k l := if i = j ∧ k = l then 1 else 0
  swap _ _ _ _ := by simp [eq_comm]
  pair _ _ _ _ := by simp [and_comm]

def twoOrbitalModel : Model 2 :=
  modelOfIntegrals (diagonal ![-2, 0]) (diagonal_transpose _) twoOrbitalIntegrals

/-- The first spatial orbital is doubly occupied. The two-electron contribution
changes the core levels (−2, 0) into (−1, 2), reproducing the input projector. -/
theorem two_orbital_fixed_point :
    let P : Mat 2 := diagonal ![2, 0]
    fock twoOrbitalModel P = diagonal ![-1, 2] ∧ ScfStep twoOrbitalModel 1 P P := by
  dsimp only
  have hf : fock twoOrbitalModel (diagonal ![2, 0]) = diagonal ![-1, 2] := by
    ext i j
    change diagonal (![-2, 0] : Fin 2 → ℝ) i j +
      (∑ k, ∑ l, kernel twoOrbitalIntegrals i j k l * diagonal (![2, 0] : Fin 2 → ℝ) k l) =
      diagonal (![-1, 2] : Fin 2 → ℝ) i j
    fin_cases i <;> fin_cases j <;>
      norm_num [kernel, twoOrbitalIntegrals, Fin.sum_univ_two, diagonal_apply]
  refine ⟨hf, 1, {0}, ![-1, 2], by simp, by simp [hf], ?_, rfl⟩
  rw [density_eq]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [occupation, diagonal_apply]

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

/-- Each density is twice a symmetric projector and has trace two. -/
theorem two_site_density (i : Fin 2) :
    (twoSiteDensity i)ᵀ = twoSiteDensity i ∧
    twoSiteDensity i * twoSiteDensity i = (2 : ℝ) • twoSiteDensity i ∧
    (twoSiteDensity i).trace = 2 := by
  have h : (1 : Mat 2)ᵀ * 1 * 1 = 1 := by simp
  unfold twoSiteDensity
  refine ⟨density_symm _ _, ?_, ?_⟩
  · simpa only [mul_one] using density_idempotent h {i}
  · simpa using density_electron_count h {i}

/-- Doubly occupy the lower Fock level, choosing site 0 in case of equality. -/
def twoSiteStep (P : Mat 2) : Mat 2 :=
  let F := fock twoSiteModel P
  twoSiteDensity (if F 0 0 ≤ F 1 1 then 0 else 1)

/-- The site basis diagonalizes the Fock matrix. The selected orbital minimizes
its eigenvalue, and the update preserves the electron count of any two-electron input. -/
theorem two_site_aufbau (P : Mat 2) (hP : P.trace = 2) :
    ScfStep twoSiteModel 1 P (twoSiteStep P) ∧
    ∃ (i : Fin 2) (eps : Fin 2 → ℝ), fock twoSiteModel P = diagonal eps ∧
      twoSiteStep P = density 1 {i} ∧ ∀ j, eps i ≤ eps j := by
  let eps : Fin 2 → ℝ := ![P 0 0, 1 + P 1 1]
  let i : Fin 2 := if eps 0 ≤ eps 1 then 0 else 1
  have hf : fock twoSiteModel P = diagonal eps := two_site_fock P
  have hs : twoSiteStep P = twoSiteDensity i := by simp [twoSiteStep, hf, i]
  refine ⟨⟨1, {i}, eps, by simp, by simp [hf], hs, ?_⟩, i, eps, hf, hs, ?_⟩
  · rw [one_mul, one_mul, hs, (two_site_density i).2.2, hP]
  · intro j
    by_cases h : eps 0 ≤ eps 1
    · fin_cases j <;> simp [i, h]
    · fin_cases j <;> simp [i, h, le_of_not_ge h]

/-- The site energies exchange order at each step. Both minima are strict,
so the cycle is independent of the tie convention. -/
theorem two_site_cycle :
    twoSiteDensity 0 ≠ twoSiteDensity 1 ∧
    fock twoSiteModel (twoSiteDensity 0) = diagonal ![2, 1] ∧
    fock twoSiteModel (twoSiteDensity 1) = diagonal ![0, 3] ∧
    twoSiteStep (twoSiteDensity 0) = twoSiteDensity 1 ∧
    twoSiteStep (twoSiteDensity 1) = twoSiteDensity 0 ∧
    ScfStep twoSiteModel 1 (twoSiteDensity 0) (twoSiteDensity 1) ∧
    ScfStep twoSiteModel 1 (twoSiteDensity 1) (twoSiteDensity 0) := by
  have h₀ : fock twoSiteModel (twoSiteDensity 0) = diagonal ![2, 1] := by
    norm_num [two_site_fock, twoSiteDensity, density_eq, occupation]
  have h₁ : fock twoSiteModel (twoSiteDensity 1) = diagonal ![0, 3] := by
    norm_num [two_site_fock, twoSiteDensity, density_eq, occupation]
  have h₀₁ : twoSiteStep (twoSiteDensity 0) = twoSiteDensity 1 := by
    norm_num [twoSiteStep, h₀]
  have h₁₀ : twoSiteStep (twoSiteDensity 1) = twoSiteDensity 0 := by
    norm_num [twoSiteStep, h₁]
  refine ⟨?_, h₀, h₁, h₀₁, h₁₀, ?_, ?_⟩
  · intro he
    rw [he, h₁] at h₀
    norm_num at h₀
  · simpa only [h₀₁] using (two_site_aufbau _ (two_site_density 0).2.2).1
  · simpa only [h₁₀] using (two_site_aufbau _ (two_site_density 1).2.2).1

open Filter Topology

/-- The even and odd iterates have distinct constant values, precluding a limit. -/
theorem two_site_scf_not_tendsto (L : Mat 2) :
    ¬ Tendsto (fun k : ℕ => twoSiteStep^[k] (twoSiteDensity 0)) atTop (𝓝 L) := by
  intro h
  obtain ⟨hne, _, _, h₀, h₁, _⟩ := two_site_cycle
  have h₂ : twoSiteStep^[2] (twoSiteDensity 0) = twoSiteDensity 0 :=
    (congrArg twoSiteStep h₀).trans h₁
  have he (k : ℕ) : twoSiteStep^[2 * k] (twoSiteDensity 0) = twoSiteDensity 0 := by
    rw [Function.iterate_mul, Function.iterate_fixed h₂]
  have ho (k : ℕ) : twoSiteStep^[2 * k + 1] (twoSiteDensity 0) = twoSiteDensity 1 := by
    rw [Function.iterate_succ_apply', he, h₀]
  have ht : Tendsto (fun k : ℕ => 2 * k) atTop atTop :=
    StrictMono.tendsto_atTop (fun _ _ hab => Nat.mul_lt_mul_of_pos_left hab (by decide : 0 < 2))
  have hEven := h.comp ht
  have hOdd := h.comp ((tendsto_add_atTop_nat 1).comp ht)
  simp only [Function.comp_def, he, ho] at hEven hOdd
  exact hne ((tendsto_nhds_unique tendsto_const_nhds hEven).trans
    (tendsto_nhds_unique hOdd tendsto_const_nhds))

/-! ## Kohn–Sham ensembles in an orthonormal site basis -/

namespace KohnShamEnsemble

/-- Fractional occupations are allowed, with unit capacity per orbital. -/
def ensemble (N : ℕ) (Γ : Mat n) : Prop :=
  Γᵀ = Γ ∧ Γ.PosSemidef ∧ (1 - Γ).PosSemidef ∧ Γ.trace = (N : ℝ)

/-- Site populations in the fixed orthonormal basis. -/
def density (Γ : Mat n) : Fin n → ℝ := Γ.diag

theorem density_apply (Γ : Mat n) (i : Fin n) : density Γ i = Γ i i := rfl

/-- The core and the Hartree, exchange and correlation functional in atomic units. -/
structure KSModel (n : ℕ) where
  core : Mat n
  symmetric : coreᵀ = core
  hxc : (Fin n → ℝ) → ℝ
  continuous : Continuous hxc

def ksEnergy (M : KSModel n) (Γ : Mat n) : ℝ :=
  (M.core * Γ).trace + M.hxc (density Γ)

def minimizes (M : KSModel n) (N : ℕ) (Γ : Mat n) : Prop :=
  ensemble N Γ ∧ ∀ D, ensemble N D → ksEnergy M Γ ≤ ksEnergy M D

/-- The site potential represents every directional derivative of the Hxc term. -/
def potential (M : KSModel n) (v : (Fin n → ℝ) → Fin n → ℝ) : Prop :=
  ∀ ρ d : Fin n → ℝ, HasDerivAt (fun t : ℝ => M.hxc (ρ + t • d)) (v ρ ⬝ᵥ d) 0

/-- Filling any `N` sites gives an admissible projector, including at both endpoints. -/
theorem ensemble_nonempty (N : ℕ) (hn : N ≤ n) : {Γ : Mat n | ensemble N Γ}.Nonempty := by
  obtain ⟨s, _, hs⟩ := Finset.exists_subset_card_eq
    (show N ≤ (Finset.univ : Finset (Fin n)).card by simpa using hn)
  refine ⟨occupation s, occ_symm s, ?_, ?_, ?_⟩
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

private theorem line_derivative {M : KSModel n} {v : (Fin n → ℝ) → Fin n → ℝ}
    (hv : potential M v) (Γ H : Mat n) :
    HasDerivAt (fun t : ℝ => ksEnergy M (Γ + t • H))
      ((M.core + diagonal (v (density Γ))) * H).trace 0 := by
  have hcore := linear_deriv (traceLinearMap (Fin n) ℝ ℝ)
    ((affine_derivative Γ H).const_mul M.core)
  have hdiag (w : Fin n → ℝ) : (diagonal w * H).trace = w ⬝ᵥ density H := by
    simp only [trace, diag_apply, diagonal_mul, dotProduct, density_apply]
  rw [add_mul, trace_add, hdiag]
  exact hcore.add (hv (density Γ) (density H))

/-- A feasible line segment gives a nonnegative right derivative even when
the minimizer lies on the boundary of the ensemble. -/
private theorem linear_optimality {M : KSModel n} {v : (Fin n → ℝ) → Fin n → ℝ}
    {N : ℕ} {Γ : Mat n} (hv : potential M v) (hΓ : minimizes M N Γ) :
    let F := M.core + diagonal (v (density Γ))
    ∀ D, ensemble N D → (F * Γ).trace ≤ (F * D).trace := by
  intro F D hD
  have hd : 0 ≤ (F * (D - Γ)).trace := by
    apply ge_of_tendsto (line_derivative hv Γ (D - Γ)).tendsto_slope_zero_right
    filter_upwards [Ioc_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with t ht
    simp only [zero_add, zero_smul, add_zero, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr ht.1.le) (sub_nonneg.mpr (hΓ.2 _
      ((ensemble_convex N).add_smul_sub_mem hΓ.1 hD ⟨ht.1.le, ht.2⟩)))
  rwa [mul_sub, trace_sub, sub_nonneg] at hd

private theorem ensemble_conjugate {N : ℕ} {Γ U : Mat n} (hΓ : ensemble N Γ)
    (hu : U * Uᵀ = 1) : ensemble N (U * Γ * Uᵀ) := by
  have hpos {D : Mat n} (hd : D.PosSemidef) : (U * D * Uᵀ).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hd.mul_mul_conjTranspose_same U
  refine ⟨?_, hpos hΓ.2.1, ?_, ?_⟩
  · rw [transpose_mul, transpose_mul, transpose_transpose, hΓ.1, mul_assoc]
  · simpa only [mul_sub, mul_one, sub_mul, hu] using hpos hΓ.2.2.1
  · rw [trace_mul_cycle, mul_eq_one_comm.mp hu, one_mul, hΓ.2.2.2]

/-- Vary the linearized energy along the orthogonal orbit of the minimizer.
Only this linear functional is differentiated along curved paths. -/
private theorem commutes_of_linear_min {N : ℕ} {Γ F : Mat n} (hΓ : ensemble N Γ)
    (hF : Fᵀ = F) (hmin : ∀ D, ensemble N D → (F * Γ).trace ≤ (F * D).trace) :
    F * Γ = Γ * F := by
  have hs : (Γ * F - F * Γ)ᵀ = Γ * F - F * Γ := by
    apply (skew_trace_iff _).mp
    intro A hA
    let Q (t : ℝ) := NormedSpace.exp (t • A) * Γ * NormedSpace.exp (t • (-A))
    have hzero : Q 0 = Γ := by simp [Q]
    have hQ (t : ℝ) : ensemble N (Q t) := by
      have ht : (NormedSpace.exp (t • A))ᵀ = NormedSpace.exp (t • (-A)) := by
        rw [← Matrix.exp_transpose, transpose_smul, hA]
      unfold Q
      rw [← ht]
      apply ensemble_conjugate hΓ
      rw [ht, smul_neg, ← Matrix.exp_add_of_commute _ _ (Commute.refl (t • A)).neg_right]
      simp
    have hm : IsLocalMin (fun t => (F * Q t).trace) 0 := by
      refine Eventually.of_forall fun t => ?_
      change (F * Q 0).trace ≤ (F * Q t).trace
      rw [hzero]
      exact hmin _ (hQ t)
    have de (B : Mat n) : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • B)) B 0 := by
      simpa using! hasDerivAt_exp_smul_const B (0 : ℝ)
    have dQ : HasDerivAt Q (A * Γ - Γ * A) 0 := by
      simpa [Q, sub_eq_add_neg] using! ((de A).mul_const Γ).mul (de (-A))
    have hz := hm.hasDerivAt_eq_zero
      (linear_deriv (traceLinearMap (Fin n) ℝ ℝ) (dQ.const_mul F))
    change (F * (A * Γ - Γ * A)).trace = 0 at hz
    rw [mul_sub, trace_sub, ← mul_assoc, trace_mul_cycle F A Γ, ← mul_assoc] at hz
    rwa [sub_mul, trace_sub]
  rw [transpose_sub, transpose_mul, transpose_mul, hΓ.1, hF, sub_eq_sub_iff_add_eq_add,
    ← two_smul ℝ, ← two_smul ℝ, smul_right_inj (by norm_num : (2 : ℝ) ≠ 0)] at hs
  exact hs

/-- A global minimizer commutes with its effective Kohn–Sham Hamiltonian and
minimizes the corresponding linear energy over the entire ensemble. -/
theorem self_consistency (M : KSModel n) (N : ℕ)
    (v : (Fin n → ℝ) → Fin n → ℝ) (hv : potential M v)
    (Γ : Mat n) (hΓ : minimizes M N Γ) :
    let F := M.core + diagonal (v (density Γ))
    F * Γ = Γ * F ∧ ∀ D, ensemble N D → (F * Γ).trace ≤ (F * D).trace := by
  have hmin := linear_optimality hv hΓ
  refine ⟨commutes_of_linear_min hΓ.1 ?_ hmin, hmin⟩
  rw [transpose_add, M.symmetric, diagonal_transpose]

/-- Two degenerate sites with vanishing core and Hxc energy. -/
def freeModel : KSModel 2 := ⟨0, transpose_zero, fun _ => 0, continuous_const⟩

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
