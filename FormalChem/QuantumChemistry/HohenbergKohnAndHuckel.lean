module

public import FormalChem.QuantumChemistry.HohenbergKohnAndHuckel.HohenbergKohn
public import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Discrete Hohenberg–Kohn theory and Hückel orbitals

## Physical Scope

The one-particle Hilbert space consists of complex-valued functions on a
finite lattice with the usual Hermitian inner product. The kinetic matrix
is Hermitian and the diagonal external potential is real. States have unit
norm, with site density given by the squared modulus. The Hohenberg–Kohn
theorems in `Hermitian` use `RCLike` so that complex and real amplitudes
share the same variational argument.

Equal densities of variational ground states give a common ground state.
Full support allows recovery of the potential up to an additive constant.
A simple ground eigenvalue fixes the state up to a global phase. A reference
site can fix both ambiguities. Separate examples show the roles of support
and nondegeneracy. The Levy–Lieb search ranges over pure states of prescribed
density and assumes representability and unit total mass.

On two sites the hopping amplitudes in opposite directions are complex
conjugates. For nonzero hopping, every ground state has the same density,
which depends on the hopping only through its modulus and varies strictly
monotonically with the site energy difference. The real construction uses
positive hopping.

The Hückel ring (at least three sites) and open chain
use orthonormal site orbitals, a common site energy and nearest-neighbor hopping
for independent π electrons. For the ring, `hueckel_eigen` constructs the real
cosine modes `cos(2πki/N)`, which coincide for `k` and `N - k`. Consequently the
candidate energy sum `hueckel_trace` does not establish degeneracy multiplicity
or full spectral completeness. For the open chain, `openChain_eigen` verifies the
matrix-vector action on each sine mode without constructing a full eigenbasis.
- Quantities use the units and types declared by this module.
- Positivity and regularity hypotheses mark its admissible regime.
- Equations follow the stated coordinates and constitutive conventions.
- Results cover the finite or asymptotic regime in their hypotheses.
- Behavior outside those hypotheses is not inferred by these results.
-/

@[expose] public section

noncomputable section
open scoped BigOperators

namespace FormalChem.QuantumChemistry.HohenbergKohnAndHuckel

private def nextSite {N : ℕ} (i : Fin N) : Fin N :=
  ⟨if i.val + 1 < N then i.val + 1 else 0, by split <;> omega⟩

private def prevSite {N : ℕ} (i : Fin N) : Fin N :=
  ⟨if i.val = 0 then N - 1 else i.val - 1, by split <;> omega⟩

private theorem nextSite_val {N : ℕ} (i : Fin N) :
    (i.val + 1) % N = (nextSite i).val := by
  unfold nextSite
  split
  · exact Nat.mod_eq_of_lt ‹_›
  · change (i.val + 1) % N = 0
    rw [show i.val + 1 = N by omega, Nat.mod_self]

private theorem cycle_neighbors {N : ℕ} (i j : Fin N) :
    cycAdj N i j ↔ nextSite i = j ∨ prevSite i = j := by
  simp only [cycAdj, nextSite_val, Fin.ext_iff, nextSite, prevSite]
  split_ifs <;> omega

private theorem ring_action {N : ℕ} (hN : 3 ≤ N) (α β : ℝ) (i : Fin N) (u : Fin N → ℝ) :
    (hueckelRing N α β).mulVec u i =
      α * u i + β * u (nextSite i) + β * u (prevSite i) := by
  classical
  have dist : i ≠ nextSite i ∧ i ≠ prevSite i ∧ nextSite i ≠ prevSite i := by
    simp only [ne_eq, Fin.ext_iff, nextSite, prevSite]
    split_ifs <;> omega
  have row (j : Fin N) : hueckelRing N α β i j * u j =
      ((if i = j then α * u j else 0) + (if nextSite i = j then β * u j else 0) +
        (if prevSite i = j then β * u j else 0)) := by
    simp only [hueckelRing, Matrix.of_apply, cycle_neighbors]
    split_ifs <;> simp_all
  simp [Matrix.mulVec, dotProduct, row, Finset.sum_add_distrib]

/-- Ring Fourier modes diagonalize the Hückel Hamiltonian. -/
theorem hueckel_eigen (N : ℕ) (hN : 3 ≤ N) (α β : ℝ) (k : ℕ) (hk : k ≤ N) :
    (hueckelRing N α β).mulVec (fun i => hueckelCoeff N k i) =
      fun i => hueckelEnergy N α β k * hueckelCoeff N k i := by
  -- The cyclic recurrence holds for every integer mode.
  have _ := hk
  funext i
  let θ := 2 * Real.pi * k / N
  have _hpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have period : θ * N = k * (2 * Real.pi) := by dsimp [θ]; field_simp
  have coeff (j : Fin N) : hueckelCoeff N k j = Real.cos (θ * j.val) := by
    unfold hueckelCoeff θ
    congr 1
    ring
  have right : hueckelCoeff N k (nextSite i) = Real.cos (θ * i.val + θ) := by
    rw [coeff]
    change Real.cos (θ * ((if i.val + 1 < N then i.val + 1 else 0 : ℕ) : ℝ)) = _
    split_ifs with hi
    · push_cast
      ring_nf
    · have hend : (i.val : ℝ) + 1 = N := by exact_mod_cast (show i.val + 1 = N by omega)
      rw [← mul_add_one, hend, period, Real.cos_nat_mul_two_pi]
      simp
  have left : hueckelCoeff N k (prevSite i) = Real.cos (θ * i.val - θ) := by
    rw [coeff]
    change Real.cos (θ * ((if i.val = 0 then N - 1 else i.val - 1 : ℕ) : ℝ)) = _
    split_ifs with hi
    · rw [Nat.cast_sub (by omega), Nat.cast_one, mul_sub, period, mul_one,
        Real.cos_nat_mul_two_pi_sub, hi]
      simp
    · rw [Nat.cast_sub (by omega), Nat.cast_one, mul_sub, mul_one]
  rw [ring_action hN, right, left, coeff]
  change _ = (α + 2 * β * Real.cos θ) * Real.cos (θ * i.val)
  rw [Real.cos_add, Real.cos_sub]
  ring

/-- Value of the ring coefficient at the origin. -/
theorem hueckelCoeff_zero (N k : ℕ) (hN : 0 < N) : hueckelCoeff N k ⟨0, hN⟩ = 1 := by
  simp [hueckelCoeff]

/-- Opposite ring momenta have equal energies. -/
theorem hueckel_pairing (N : ℕ) (hN : 1 ≤ N) (α β : ℝ) (k : ℕ) (hk : k ≤ N) :
    hueckelEnergy N α β k = hueckelEnergy N α β (N - k) := by
  have _hp : (0 : ℝ) < N := by exact_mod_cast hN
  unfold hueckelEnergy
  rw [Nat.cast_sub hk, show 2 * Real.pi * ((N : ℝ) - k) / N =
    2 * Real.pi - 2 * Real.pi * k / N by field_simp, Real.cos_two_pi_sub]

/-- The cosines of the ring phases sum to zero. -/
theorem hueckel_cos_sum_zero (N : ℕ) (hN : 2 ≤ N) :
    ∑ k : Fin N, Real.cos (2 * Real.pi * k.val / N) = 0 := by
  have h := (Complex.isPrimitiveRoot_exp N (by omega)).geom_sum_eq_zero hN
  have hre := congrArg Complex.re h
  rw [Complex.re_sum] at hre
  rw [Fin.sum_univ_eq_sum_range (fun j => Real.cos (2 * Real.pi * j / N))]
  convert hre using 1
  apply Finset.sum_congr rfl
  intro j _
  rw [← Complex.exp_natCast_mul, ← Complex.exp_ofReal_mul_I_re]
  congr 2
  push_cast
  ring

/-- Sum of ring eigenvalues in terms of the on-site energy. -/
theorem hueckel_trace (N : ℕ) (hN : 3 ≤ N) (α β : ℝ) :
    ∑ k : Fin N, hueckelEnergy N α β k.val = N * α := by
  simp [hueckelEnergy, Finset.sum_add_distrib, ← Finset.mul_sum,
    hueckel_cos_sum_zero N (by omega)]

/-- Nonzero hopping gives a nonconstant ring spectrum. -/
theorem hueckelEnergy_not_const (N : ℕ) (hN : 2 ≤ N) (β : ℝ) (hβ : β ≠ 0) :
    ∃ k l : ℕ, hueckelEnergy N 0 β k ≠ hueckelEnergy N 0 β l := by
  refine ⟨0, 1, ?_⟩
  have hp : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hpos : 0 < 2 * Real.pi / N := by positivity
  have hlt : 2 * Real.pi / N < 2 * Real.pi := by
    apply (div_lt_iff₀ (by positivity : (0 : ℝ) < N)).2
    nlinarith [Real.pi_pos, mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hp)]
  have hcos : Real.cos (2 * Real.pi / N) ≠ 1 := fun h =>
    hpos.ne' ((Real.cos_eq_one_iff_of_lt_of_lt (by linarith [Real.pi_pos]) hlt).mp h)
  intro he
  simp only [hueckelEnergy, Nat.cast_zero, Nat.cast_one, mul_zero, zero_div, Real.cos_zero,
    mul_one, zero_add] at he
  apply hcos
  apply mul_left_cancel₀ (show 2 * β ≠ 0 by positivity)
  linarith

/-- Total π energy for doubly occupied ring modes. -/
theorem hueckel_totalPiEnergy (N : ℕ) (α β : ℝ) (S : Finset (Fin N)) :
    ∑ k ∈ S, 2 * hueckelEnergy N α β k.val =
      2 * (S.card : ℝ) * α + 4 * β * ∑ k ∈ S, Real.cos (2 * Real.pi * k.val / N) := by
  simp only [hueckelEnergy, mul_add, Finset.sum_add_distrib, ← mul_assoc,
    ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
  ring

/-- The tridiagonal Hückel Hamiltonian of an open conjugated chain. -/
def openChainH (N : ℕ) (α β : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j => if i = j then α else if i.val + 1 = j.val ∨ j.val + 1 = i.val then β else 0

/-- Open-chain sine coefficients for sites `0, …, N - 1` and modes `1, …, N`. -/
def openCoeff (N k : ℕ) (i : Fin N) : ℝ :=
  Real.sin (Real.pi * (k : ℝ) * ((i.val : ℝ) + 1) / ((N : ℝ) + 1))

/-- Open-chain orbital energy. -/
def openEnergy (N : ℕ) (α β : ℝ) (k : ℕ) : ℝ :=
  α + 2 * β * Real.cos (Real.pi * k / ((N : ℝ) + 1))

/-- Sine modes diagonalize the open-chain Hamiltonian. -/
theorem openChain_eigen (N : ℕ) (hN : 1 ≤ N) (α β : ℝ) (k : ℕ) (hk : 1 ≤ k) (hkN : k ≤ N) :
    (openChainH N α β).mulVec (fun i => openCoeff N k i) =
      fun i => openEnergy N α β k * openCoeff N k i := by
  classical
  -- The zero boundary values also hold outside the physical mode range.
  have _ := And.intro hN (And.intro hk hkN)
  funext i
  let θ := Real.pi * k / ((N : ℝ) + 1)
  let u (j : ℕ) := Real.sin (θ * (j + 1))
  have coeff (j : Fin N) : openCoeff N k j = u j.val := by
    unfold openCoeff u θ
    congr 1
    ring
  have rightEnd : u N = 0 := by
    unfold u θ
    rw [div_mul_cancel₀ _ (by positivity), mul_comm, Real.sin_nat_mul_pi]
  let left := Real.sin (θ * i.val)
  have row (j : Fin N) : openChainH N α β i j * u j.val =
      (if i.val = j.val then α * u i.val else 0) +
      (if i.val + 1 = j.val then β * u (i.val + 1) else 0) +
      (if i.val ≠ 0 ∧ i.val - 1 = j.val then β * left else 0) := by
    simp only [openChainH, Matrix.of_apply, Fin.ext_iff]
    split_ifs <;> first | omega | simp_all
    have hj : (j.val : ℝ) + 1 = i.val := by exact_mod_cast (show j.val + 1 = i.val by omega)
    simp [u, left, hj]
  have action : (openChainH N α β).mulVec (fun j => openCoeff N k j) i =
      α * u i.val + β * u (i.val + 1) + β * left := by
    simp only [Matrix.mulVec, dotProduct, coeff, row, Finset.sum_add_distrib]
    have pick (m : ℕ) (b : ℝ) : (∑ j : Fin N, if m = j.val then b else 0) =
        if m < N then b else 0 := by
      rw [Fin.sum_univ_eq_sum_range (fun j => if m = j then b else 0)]
      simp
    rw [pick, pick, ite_eq_left i.isLt]
    have rightTerm : (if i.val + 1 < N then β * u (i.val + 1) else 0) =
        β * u (i.val + 1) := by
      split_ifs with h
      · rfl
      · simp [show i.val + 1 = N by omega, rightEnd]
    rw [rightTerm]
    by_cases hi : i.val = 0
    · simp [hi, left]
    · simp [hi, pick, show i.val - 1 < N by omega]
  rw [action, coeff]
  let a := θ * ((i.val : ℝ) + 1)
  have hl : left = Real.sin (a - θ) := by unfold left a; congr 1; ring
  have hr : u (i.val + 1) = Real.sin (a + θ) := by unfold u a; push_cast; congr 1; ring
  rw [hl, hr, Real.sin_add, Real.sin_sub]
  change _ = (α + 2 * β * Real.cos θ) * Real.sin a
  change α * Real.sin a + _ + _ = _
  ring

end FormalChem.QuantumChemistry.HohenbergKohnAndHuckel
