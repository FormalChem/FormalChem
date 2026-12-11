import ChemPaperLib.QuantumChemistry.VariationalPrinciple
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.LinearAlgebra.Matrix.Vec
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic.NoncommRing
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.Tactic.FinCases

/-!
# Coupled-cluster theory with a single reference

Real matrices act on orthonormal determinants indexed by a finite type. The reference
has excitation grade zero and the grade is bounded by the electron count. Excitations
raise grade, and the doubles energy formula uses the two-body selection rule on the
reference row of the Hamiltonian. Independent fragments use the tensor-product basis.

The BCH bound obtained from nilpotence alone is twice the maximum number of successive
excitations. A separate four-factor Leibniz argument gives the fourth-order bound for
two-body monomials under the elementary commutator condition.
The projected singles example retains the disconnected double in the exponential state.
-/

namespace ChemPaperLib.ComputationalChemistry.CoupledClusterExponential

noncomputable section

open Matrix NormedSpace
open scoped Kronecker

abbrev Op (ι : Type*) := Matrix ι ι ℝ

/-- A nonzero matrix element raises the excitation grade by at least `d`. -/
def Raises {ι : Type*} (grade : ι → ℕ) (d : ℕ) (A : Op ι) : Prop :=
  ∀ i j, grade i < grade j + d → A i j = 0

structure ModelAssumptions (ι : Type*) where
  H : Op ι
  T : Op ι
  ref : ι
  grade : ι → ℕ
  electrons : ℕ
  hermitian : H.IsHermitian
  ref_grade : grade ref = 0
  bounded : ∀ i, grade i ≤ electrons
  excitation : Raises grade 1 T

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Coordinates of the exponential ket in the determinant basis. -/
def state (T : Op ι) (r : ι) : ι → ℝ := (exp T).col r

def similarity (H T : Op ι) : Op ι := exp (-T) * H * exp T

/-- The reference projection in intermediate normalization. -/
def energy (H T : Op ι) (r : ι) : ℝ := similarity H T r r

private theorem raises_pow {g : ι → ℕ} {d : ℕ} {T : Op ι} (h : Raises g d T) (k : ℕ) :
    Raises g (k * d) (T ^ k) := by
  induction k with
  | zero =>
    intro i j hij
    have hn : i ≠ j := by rintro rfl; simp at hij
    simp [hn]
  | succ k ih =>
    intro i j hij
    rw [pow_succ, Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro l _
    by_cases hl : g l < g j + d
    · rw [h l j hl, mul_zero]
    · rw [ih i l (by rw [Nat.succ_mul] at hij; omega), zero_mul]

theorem cluster_nilpotent {g : ι → ℕ} {N : ℕ} {T : Op ι}
    (hg : ∀ i, g i ≤ N) (hT : Raises g 1 T) : T ^ (N + 1) = 0 := by
  ext i j
  apply raises_pow hT
  have := hg i
  omega

theorem exponential_terminates {T : Op ι} {k : ℕ} (hT : T ^ k = 0) :
    exp T = ∑ j ∈ Finset.range k, (j.factorial : ℝ)⁻¹ • T ^ j := by
  rw [exp_eq_tsum ℝ]
  apply tsum_eq_sum
  intro j hj
  rw [pow_eq_zero_of_le (Nat.le_of_not_gt (by simpa using hj)) hT, smul_zero]

private theorem neg_pow_zero {T : Op ι} {k : ℕ} (h : T ^ k = 0) : (-T) ^ k = 0 := by
  rw [neg_pow, h, mul_zero]

private theorem ref_row (M : ModelAssumptions ι) (j : ι) :
    exp (-M.T) M.ref j = (1 : Op ι) M.ref j := by
  have hn : Raises M.grade 1 (-M.T) := fun i l hl => by simp [M.excitation i l hl]
  rw [exponential_terminates (neg_pow_zero (cluster_nilpotent M.bounded M.excitation)),
    Matrix.sum_apply, Finset.sum_eq_single 0]
  · simp
  · intro k _ hk
    have hz := raises_pow hn k M.ref j (by rw [M.ref_grade]; omega)
    simp [hz]
  · simp

/-- Evaluating the similarity transform gives the unnormalized reference projection
of the physical Hamiltonian on the exponential ket. -/
theorem reference_energy (M : ModelAssumptions ι) :
    energy M.H M.T M.ref = (M.H *ᵥ state M.T M.ref) M.ref := by
  rw [energy, similarity, mul_assoc, Matrix.mul_apply]
  simp_rw [ref_row]
  simp [Matrix.one_apply, state, Matrix.mul_apply, mulVec, dotProduct]

/-- With pure doubles and a two-body reference row the energy is affine in every
matrix amplitude, even when the ket contains disconnected quadruples or higher ranks. -/
theorem doubles_energy_polynomial (M : ModelAssumptions ι) (hd : Raises M.grade 2 M.T)
    (hH : ∀ i, 2 < M.grade i → M.H M.ref i = 0) :
    energy M.H M.T M.ref = M.H M.ref M.ref + ∑ i, M.H M.ref i * M.T i M.ref := by
  have hn := cluster_nilpotent M.bounded M.excitation
  have hz : M.T ^ (M.electrons + 2) = 0 := pow_eq_zero_of_le (by omega) hn
  have hrow (i : ι) (hi : M.grade i ≤ 2) :
      state M.T M.ref i = (1 : Op ι) i M.ref + M.T i M.ref := by
    unfold state
    rw [exponential_terminates hz, col_apply, Matrix.sum_apply,
      show M.electrons + 2 = 2 + M.electrons by omega, Finset.sum_range_add]
    have htail : ∀ k : ℕ, ((2+k).factorial : ℝ)⁻¹ *
        (M.T ^ (2+k)) i M.ref = 0 := by
      intro k
      rw [raises_pow hd (2+k) i M.ref (by rw [M.ref_grade]; omega), mul_zero]
    simp [Finset.sum_range_succ, htail, Matrix.smul_apply]
  rw [reference_energy, mulVec, dotProduct]
  calc
    _ = ∑ i, M.H M.ref i * ((1 : Op ι) i M.ref + M.T i M.ref) := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : M.grade i ≤ 2
      · rw [hrow i hi]
      · simp [hH i (by omega)]
    _ = _ := by simp [mul_add, Finset.sum_add_distrib, Matrix.one_apply, mul_ite]

/-- Kronecker sum on the product determinant basis. -/
def fragmentSum (A : Op ι) (B : Op κ) : Op (ι × κ) := A ⊗ₖ 1 + 1 ⊗ₖ B

private theorem lift_commute (A : Op ι) (B : Op κ) :
    Commute (A ⊗ₖ (1 : Op κ)) ((1 : Op ι) ⊗ₖ B) := by
  unfold Commute SemiconjBy
  simp [← mul_kronecker_mul]

private theorem tensor_pow (A : Op ι) (B : Op κ) (k : ℕ) :
    (A ⊗ₖ B) ^ k = (A ^ k) ⊗ₖ (B ^ k) := by
  induction k with
  | zero => simp
  | succ k ih => simp only [pow_succ, ih, mul_kronecker_mul]

/-- Exponentiating the sum of independent excitations gives their tensor product. -/
theorem fragment_exponential {A : Op ι} {B : Op κ} (ha : IsNilpotent A) (hb : IsNilpotent B) :
    exp (fragmentSum A B) = exp A ⊗ₖ exp B := by
  obtain ⟨p, hp⟩ := ha
  obtain ⟨q, hq⟩ := hb
  have hl : (A ⊗ₖ (1 : Op κ)) ^ p = 0 := by simp [tensor_pow, hp]
  have hr : ((1 : Op ι) ⊗ₖ B) ^ q = 0 := by simp [tensor_pow, hq]
  rw [fragmentSum, Matrix.exp_add_of_commute _ _ (lift_commute A B)]
  have el : exp (A ⊗ₖ (1 : Op κ)) = exp A ⊗ₖ (1 : Op κ) := by
    rw [exponential_terminates hl, exponential_terminates hp]
    ext i j
    simp [Matrix.sum_apply, tensor_pow, Finset.sum_mul, smul_eq_mul, mul_assoc]
  have er : exp ((1 : Op ι) ⊗ₖ B) = (1 : Op ι) ⊗ₖ exp B := by
    rw [exponential_terminates hr, exponential_terminates hq]
    ext i j
    simp [Matrix.sum_apply, tensor_pow, Finset.mul_sum, smul_eq_mul, mul_left_comm]
  rw [el, er, ← mul_kronecker_mul, mul_one, one_mul]

theorem fragment_wavefunction {A : Op ι} {B : Op κ} (ha : IsNilpotent A) (hb : IsNilpotent B)
    (r i : ι) (s j : κ) :
    state (fragmentSum A B) (r,s) (i,j) = state A r i * state B s j := by
  simp [state, fragment_exponential ha hb]

private theorem inverse_exp (T : Op ι) : exp (-T) * exp T = 1 := by
  rw [← Matrix.exp_add_of_commute _ _ (Commute.refl T).neg_left, neg_add_cancel, exp_zero]

theorem fragment_similarity (H : Op ι) (K : Op κ) {A : Op ι} {B : Op κ}
    (ha : IsNilpotent A) (hb : IsNilpotent B) :
    similarity (fragmentSum H K) (fragmentSum A B) =
      fragmentSum (similarity H A) (similarity K B) := by
  have hn : -fragmentSum A B = fragmentSum (-A) (-B) := by
    ext i j
    simp [fragmentSum, neg_add_rev, add_comm]
  unfold similarity
  rw [hn, fragment_exponential ha hb, fragment_exponential ha.neg hb.neg]
  simp only [fragmentSum, mul_add, add_mul, ← mul_kronecker_mul, mul_one, inverse_exp]

theorem fragment_energy_additive (H : Op ι) (K : Op κ) {A : Op ι} {B : Op κ}
    (ha : IsNilpotent A) (hb : IsNilpotent B) (r : ι) (s : κ) :
    energy (fragmentSum H K) (fragmentSum A B) (r,s) = energy H A r + energy K B s := by
  unfold energy
  rw [fragment_similarity H K ha hb]
  simp [fragmentSum]

/-- A product excitation has zero residual automatically. A local excitation has
exactly its fragment residual, so independent projected solutions compose. -/
theorem fragment_projected_equations (H : Op ι) (K : Op κ) {A : Op ι} {B : Op κ}
    (ha : IsNilpotent A) (hb : IsNilpotent B) (r i : ι) (s j : κ) :
    similarity (fragmentSum H K) (fragmentSum A B) (i,j) (r,s) =
      (if j = s then similarity H A i r else 0) +
      (if i = r then similarity K B j s else 0) := by
  rw [fragment_similarity H K ha hb]
  by_cases hi : i = r <;> by_cases hj : j = s <;> simp [fragmentSum, hi, hj]

/-- Repeated right commutator, with the sign convention for exp(-T) H exp(T). -/
def nested (T H : Op ι) : ℕ → Op ι
  | 0 => H
  | n + 1 => nested T H n * T - T * nested T H n

private def generator (T : Op ι) : Op (ι × ι) := fragmentSum Tᵀ (-T)

private theorem generator_power (T H : Op ι) (k : ℕ) :
    (generator T ^ k) *ᵥ H.vec = (nested T H k).vec := by
  induction k with
  | zero => simp [nested]
  | succ k ih =>
    rw [pow_succ', ← mulVec_mulVec, ih, generator, fragmentSum, add_mulVec,
      kronecker_mulVec_vec, kronecker_mulVec_vec]
    simp [nested, sub_eq_add_neg, vec_neg]

private theorem generator_nilpotent {T : Op ι} {n : ℕ} (ht : T ^ (n+1) = 0) :
    generator T ^ (2*n+1) = 0 := by
  apply (lift_commute Tᵀ (-T)).add_pow_eq_zero_of_add_le_succ_of_pow_eq_zero
    (m := n+1) (n := n+1)
  · simp [tensor_pow, ← transpose_pow, ht]
  · simp [tensor_pow, neg_pow_zero ht]
  · omega

theorem bch_tail_zero {T : Op ι} (H : Op ι) {n k : ℕ} (ht : T ^ (n+1) = 0) (hk : 2*n < k) :
    nested T H k = 0 := by
  apply vec_eq_zero_iff.mp
  rw [← generator_power, pow_eq_zero_of_le hk (generator_nilpotent ht), zero_mulVec]

/-- Vectorization identifies conjugation with the exponential of a Kronecker sum.
Its nilpotence gives the exact finite BCH series for an arbitrary Hamiltonian. -/
theorem bch_exact {T : Op ι} (H : Op ι) {n : ℕ} (ht : T ^ (n+1) = 0) :
    similarity H T = ∑ k ∈ Finset.range (2*n+1), (k.factorial : ℝ)⁻¹ • nested T H k := by
  have htr : IsNilpotent Tᵀ := ⟨n+1, by rw [← transpose_pow, ht, transpose_zero]⟩
  have hneg : IsNilpotent (-T) := ⟨n+1, neg_pow_zero ht⟩
  have haction : exp (generator T) *ᵥ H.vec = (similarity H T).vec := by
    rw [generator, fragment_exponential htr hneg, kronecker_mulVec_vec, exp_transpose,
      transpose_transpose, similarity]
  apply vec_inj.mp
  rw [← haction, exponential_terminates (generator_nilpotent ht), sum_mulVec, vec_sum]
  simp only [smul_mulVec, generator_power, vec_smul]

/-- For a two-body Hamiltonian each monomial has at most four elementary factors.
Lower-degree terms can be padded with identities and the coefficient absorbed in one
factor. The local excitation-algebra hypothesis says each factor's first commutator
commutes with the cluster. Leibniz then exhausts all four factors by order five. -/
theorem bch_fourth_order {η : Type*} [Fintype η] {T H : Op ι} (ht : IsNilpotent T)
    (f : η → Fin 4 → Op ι)
    (hH : H = ∑ i, f i 0 * f i 1 * f i 2 * f i 3)
    (hf : ∀ i j, nested T (f i j) 2 = 0) :
    similarity H T = ∑ k ∈ Finset.range 5, (k.factorial : ℝ)⁻¹ • nested T H k ∧
      ∀ k ≥ 5, nested T H k = 0 := by
  let D := LinearMap.mulRight ℝ T - LinearMap.mulLeft ℝ T
  have leibniz (X Y : Op ι) : D (X * Y) = D X * Y + X * D Y := by
    change X * Y * T - T * (X * Y) = (X*T - T*X)*Y + X*(Y*T - T*Y)
    noncomm_ring
  have hf' (i : η) (j : Fin 4) : D (D (f i j)) = 0 := hf i j
  have h5 : nested T H 5 = 0 := by
    change D (D (D (D (D H)))) = 0
    rw [hH]
    simp only [map_sum, leibniz, map_add, hf', zero_mul, mul_zero,
      zero_add, add_zero, Finset.sum_const_zero]
  have tail (k : ℕ) (hk : 5 ≤ k) : nested T H k = 0 := by
    induction k, hk using Nat.le_induction with
    | base => exact h5
    | succ k _ ih => simp [nested, ih]
  refine ⟨?_, tail⟩
  obtain ⟨m, hm⟩ := ht
  have hn : T ^ ((m+2)+1) = 0 := pow_eq_zero_of_le (by omega) hm
  rw [bch_exact H hn]
  symm
  apply Finset.sum_subset (Finset.range_mono (by omega))
  intro k _ hk
  rw [tail k (by simpa using hk), smul_zero]

/-- Two independent occupied/virtual pairs, in determinant order 00, 10, 01, 11.
Each single excites either the reference or the determinant with the other pair excited. -/
def singlesCluster : Op (Fin 4) :=
  !![0,0,0,0; 1,0,0,0; 1,0,0,0; 0,1,1,0]

private def coupling : Fin 4 → ℝ := ![1,1,1,-4]

/-- A positive semidefinite rank-one Hamiltonian. -/
def singlesHamiltonian : Op (Fin 4) := vecMulVec coupling (star coupling)

private theorem singles_psd : singlesHamiltonian.PosSemidef :=
  posSemidef_vecMulVec_self_star coupling

private def singlesModel : ModelAssumptions (Fin 4) where
  H := singlesHamiltonian
  T := singlesCluster
  ref := 0
  grade := ![0,1,1,2]
  electrons := 2
  hermitian := singles_psd.isHermitian
  ref_grade := rfl
  bounded := by intro i; fin_cases i <;> decide
  excitation := by
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [singlesCluster, Matrix.of_apply]

private theorem singles_cube : singlesCluster ^ 3 = 0 :=
  cluster_nilpotent singlesModel.bounded singlesModel.excitation

private theorem singles_exp (s : ℝ) :
    exp (s • singlesCluster) =
      !![1,0,0,0; s,1,0,0; s,0,1,0; s^2,s,s,1] := by
  have hc : (s • singlesCluster) ^ 3 = 0 := by rw [smul_pow, singles_cube, smul_zero]
  rw [exponential_terminates hc]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Finset.sum_range_succ, Matrix.mul_apply, sq, Fin.sum_univ_succ,
      singlesCluster, Matrix.one_apply, Matrix.of_apply]; ring

private theorem singles_similarity :
    similarity singlesHamiltonian singlesCluster =
      !![-1,-3,-3,-4; 0,0,0,0; 0,0,0,0; 5,15,15,20] := by
  have hp := singles_exp 1
  have hm := singles_exp (-1)
  simp only [one_smul] at hp
  simp only [neg_one_smul] at hm
  rw [similarity, hp, hm]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_succ, singlesHamiltonian,
      vecMulVec_apply, coupling, Matrix.of_apply, vecHead, vecTail]

/-- Both retained singles equations hold and the omitted double has nonzero residual.
The projected energy is strictly below every eigenvalue of the physical Hamiltonian. -/
theorem projected_singles_below_spectrum :
    similarity singlesHamiltonian singlesCluster 1 0 = 0 ∧
    similarity singlesHamiltonian singlesCluster 2 0 = 0 ∧
    similarity singlesHamiltonian singlesCluster 3 0 ≠ 0 ∧
    ∃ hH : singlesHamiltonian.IsHermitian, ∀ i,
      energy singlesHamiltonian singlesCluster 0 < hH.eigenvalues i := by
  refine ⟨?_, ?_, ?_, singles_psd.isHermitian, ?_⟩
  · rw [singles_similarity]; rfl
  · rw [singles_similarity]; rfl
  · norm_num [singles_similarity, Matrix.of_apply]
  · intro i
    exact lt_of_lt_of_le (by norm_num [energy, singles_similarity, Matrix.of_apply])
      (singles_psd.eigenvalues_nonneg i)

/-- The same Hermitian Hamiltonian has a nonsymmetric similarity transform. -/
theorem similarity_nonhermitian :
    singlesHamiltonian.IsHermitian ∧ ¬(similarity singlesHamiltonian singlesCluster).IsHermitian := by
  refine ⟨singles_psd.isHermitian, fun h => ?_⟩
  have he := h.apply 0 1
  norm_num [singles_similarity, Matrix.of_apply] at he

private theorem fourth_of_cube_zero {T : Op ι} (H : Op ι) (ht : T ^ 3 = 0) :
    nested T H 4 = 6 * (T ^ 2 * H * T ^ 2) := by
  have h4 : T ^ 4 = 0 := pow_eq_zero_of_le (by decide) ht
  calc
    _ = H * T^4 - 4 * (T * H * T^3) + 6 * (T^2 * H * T^2) -
        4 * (T^3 * H * T) + T^4 * H := by simp only [nested]; noncomm_ring
    _ = _ := by simp [ht, h4]

/-- The grade and electron-count assumptions are realized by a cluster with a
nonzero disconnected double, nonzero correlation energy, and a nonzero fourth
commutator. Thus the nilpotence bound 2n = 4 is attained. -/
theorem model_exists : ∃ M : ModelAssumptions (Fin 4),
    M.electrons = 2 ∧ M.T ^ 2 ≠ 0 ∧ state M.T M.ref 3 = 1 ∧
      energy M.H M.T M.ref < M.H M.ref M.ref ∧ nested M.T M.H 4 ≠ 0 := by
  refine ⟨singlesModel, rfl, ?_, ?_, ?_, ?_⟩
  · change singlesCluster ^ 2 ≠ 0
    intro h
    have he := congrArg (fun X : Op (Fin 4) => X 3 0) h
    norm_num [sq, Matrix.mul_apply, Fin.sum_univ_succ, singlesCluster, Matrix.of_apply] at he
  · change (exp singlesCluster) 3 0 = 1
    simpa [Matrix.of_apply] using congrArg (fun X : Op (Fin 4) => X 3 0) (singles_exp 1)
  · change energy singlesHamiltonian singlesCluster 0 < singlesHamiltonian 0 0
    rw [energy, singles_similarity]
    norm_num [singlesHamiltonian, vecMulVec_apply, coupling, Matrix.of_apply]

  · change nested singlesCluster singlesHamiltonian 4 ≠ 0
    rw [fourth_of_cube_zero _ singles_cube]
    intro hz
    have he := congrArg (fun X : Op (Fin 4) => X 3 0) hz
    norm_num [sq, Matrix.mul_apply, Fin.sum_univ_succ, singlesCluster, singlesHamiltonian,
      vecMulVec_apply, coupling, Matrix.of_apply, Matrix.ofNat_apply, vecHead, vecTail] at he

theorem modelAssumptions_bridge (M : ModelAssumptions ι) :
    M.T ^ (M.electrons + 1) = 0 ∧ state M.T M.ref M.ref = 1 ∧
    energy M.H M.T M.ref = (M.H *ᵥ state M.T M.ref) M.ref ∧
    similarity M.H M.T = (∑ k ∈ Finset.range (2*M.electrons+1),
      (k.factorial : ℝ)⁻¹ • nested M.T M.H k) ∧ M.H.transpose = M.H := by
  have hn := cluster_nilpotent M.bounded M.excitation
  refine ⟨hn, ?_, reference_energy M, bch_exact M.H hn, M.hermitian.isSymm⟩
  let N : ModelAssumptions ι := { M with
    T := -M.T
    excitation := fun i j hij => by simp [M.excitation i j hij] }
  simpa [state, N] using ref_row N M.ref

end

end ChemPaperLib.ComputationalChemistry.CoupledClusterExponential
