module

public import Chemlib.QuantumChemistry.BrillouinTheorem

/-!
# Koopmans' theorem for frozen spin orbitals

The same one- and two-electron integrals are used at all three occupations.
The orbital energies in the ionization and affinity formulas are evaluated at
the neutral occupation. We use real spin orbitals as in `BrillouinTheorem`.
Any constant nuclear repulsion cancels in the energy differences.

References: T. Koopmans, Physica **1** (1934), 104–113;
A. Szabo and N. S. Ostlund, *Modern Quantum Chemistry*, Ch. 3.

## Physical Scope
- Quantities use the units and types declared by this module.
- Positivity and regularity hypotheses mark its admissible regime.
- Equations follow the stated coordinates and constitutive conventions.
- Results cover the finite or asymptotic regime in their hypotheses.
- Behavior outside those hypotheses is not inferred by these results.
-/

@[expose] public section

namespace FormalChem.QuantumChemistry.Koopmans

noncomputable section

open scoped Matrix
open Chemlib.QuantumChemistry.BrillouinTheorem (Orb HartreeFockSystem)

variable {ι : Type*}
variable (h : Matrix ι ι ℝ) (g : ι → ι → ι → ι → ℝ)

/-- The diagonal pair integral in the antisymmetrized convention. -/
def pairIntegral (i j : ι) : ℝ := g i j i j

/-- The two integral symmetries needed for changing the occupation. -/
structure PairLaws (g : ι → ι → ι → ι → ℝ) : Prop where
  /-- The pair integral is symmetric. -/
  exchange : ∀ i j, pairIntegral g i j = pairIntegral g j i
  /-- Self-interaction vanishes. -/
  self_zero : ∀ i, pairIntegral g i i = 0

/-- Ordered sum: each unordered pair of distinct occupied orbitals occurs twice. -/
def pairSum (O : Finset ι) : ℝ := ∑ i ∈ O, ∑ j ∈ O, pairIntegral g i j

/-- Electronic Hartree–Fock energy of the determinant with occupied set `O`. -/
def hfEnergy (O : Finset ι) : ℝ := (∑ i ∈ O, h i i) + pairSum g O / 2

/-- Fock matrix for a specified occupied set. -/
def fockMatrix (O : Finset ι) : Matrix ι ι ℝ :=
  fun p q => h p q + ∑ j ∈ O, g p j q j

/-- A diagonal Fock entry, hence an orbital eigenvalue in a canonical basis. -/
def orbitalEnergy (O : Finset ι) (i : ι) : ℝ := fockMatrix h g O i i

/-- Orbital energy sums count each occupied pair twice. -/
theorem double_counting (O : Finset ι) :
    hfEnergy h g O = (∑ i ∈ O, orbitalEnergy h g O i) - pairSum g O / 2 ∧
    hfEnergy h g O = (∑ i ∈ O, (h i i + orbitalEnergy h g O i)) / 2 := by
  simp only [hfEnergy, orbitalEnergy, fockMatrix, Finset.sum_add_distrib, pairSum, pairIntegral]
  constructor <;> ring

variable [DecidableEq ι]

/-- Only the new row and column survive after subtracting the spectator pairs. -/
theorem pairSum_insert (laws : PairLaws g) (O : Finset ι) {a : ι} (ha : a ∉ O) :
    pairSum g (insert a O) = pairSum g O + 2 * ∑ j ∈ O, pairIntegral g a j := by
  unfold pairSum
  simp only [Finset.sum_insert ha, laws.self_zero, zero_add, Finset.sum_add_distrib]
  rw [show (∑ i ∈ O, pairIntegral g i a) = ∑ i ∈ O, pairIntegral g a i from
    Finset.sum_congr rfl fun i _ => laws.exchange i a]
  ring

/-- Energy change on inserting a frozen orbital. -/
theorem frozen_energy_insert (laws : PairLaws g) (O : Finset ι) {a : ι} (ha : a ∉ O) :
    hfEnergy h g (insert a O) = hfEnergy h g O + orbitalEnergy h g O a := by
  rw [hfEnergy, Finset.sum_insert ha, pairSum_insert g laws O ha]
  unfold hfEnergy orbitalEnergy fockMatrix pairIntegral
  ring

/-- The removed orbital has no interaction with itself in the neutral Fock sum. -/
theorem orbitalEnergy_erase (laws : PairLaws g) (O : Finset ι) {k : ι} (hk : k ∈ O) :
    orbitalEnergy h g (O.erase k) k = orbitalEnergy h g O k := by
  unfold orbitalEnergy fockMatrix
  congr 1
  simpa [show g k k k k = 0 from laws.self_zero k] using
    (Finset.sum_erase_add O (fun j => g k j k j) hk)

/-- Frozen ionization energy is the negative occupied orbital energy. -/
theorem ionization_potential (laws : PairLaws g) (O : Finset ι) {k : ι} (hk : k ∈ O) :
    hfEnergy h g (O.erase k) - hfEnergy h g O = -orbitalEnergy h g O k := by
  have addBack := frozen_energy_insert h g laws (O.erase k) (Finset.notMem_erase k O)
  rw [Finset.insert_erase hk, orbitalEnergy_erase h g laws O hk] at addBack
  linarith

/-- Frozen electron affinity is the negative virtual orbital energy. -/
theorem electron_affinity (laws : PairLaws g) (O : Finset ι) {a : ι} (ha : a ∉ O) :
    hfEnergy h g O - hfEnergy h g (insert a O) = -orbitalEnergy h g O a := by
  rw [frozen_energy_insert h g laws O ha]
  ring

/-- The HOMO gives the least canonical removal energy and the core the greatest.
Both endpoints are themselves occupied removal channels, including ties. -/
theorem ionization_extrema (laws : PairLaws g) (O : Finset ι)
    {core homo : ι} (hc : core ∈ O) (hh : homo ∈ O)
    (ordered : ∀ i ∈ O, orbitalEnergy h g O core ≤ orbitalEnergy h g O i ∧
      orbitalEnergy h g O i ≤ orbitalEnergy h g O homo) :
    let ips := (fun i => hfEnergy h g (O.erase i) - hfEnergy h g O) '' (O : Set ι)
    IsLeast ips (-orbitalEnergy h g O homo) ∧ IsGreatest ips (-orbitalEnergy h g O core) := by
  dsimp only
  constructor
  · refine ⟨⟨homo, hh, ionization_potential h g laws O hh⟩, ?_⟩
    rintro _ ⟨i, hi, rfl⟩
    dsimp only
    rw [ionization_potential h g laws O hi]
    exact neg_le_neg (ordered i hi).2
  · refine ⟨⟨core, hc, ionization_potential h g laws O hc⟩, ?_⟩
    rintro _ ⟨i, hi, rfl⟩
    dsimp only
    rw [ionization_potential h g laws O hi]
    exact neg_le_neg (ordered i hi).1

/-- Variational cation energy over the admissible determinants, represented by
their electronic energies. Eligibility of the frozen hole supplies a trial state. -/
theorem relaxed_ionization_bound (laws : PairLaws g) (O : Finset ι) {k : ι} (hk : k ∈ O)
    (cationEnergies : Set ℝ) (bounded : BddBelow cationEnergies)
    (trial : hfEnergy h g (O.erase k) ∈ cationEnergies) :
    sInf cationEnergies ≤ hfEnergy h g (O.erase k) ∧
    sInf cationEnergies - hfEnergy h g O ≤ -orbitalEnergy h g O k := by
  have bound := csInf_le bounded trial
  exact ⟨bound, (sub_le_sub_right bound _).trans_eq (ionization_potential h g laws O hk)⟩

section Brillouin

variable {n m : ℕ}

/-- Occupied labels in the upstream occupied/virtual decomposition. -/
def occupiedSet (n m : ℕ) : Finset (Orb n m) :=
  Finset.univ.map Function.Embedding.inl

/-- Fock matrix evaluated on the indexed occupied set. -/
theorem fockMatrix_occupiedSet (M : HartreeFockSystem n m) :
    fockMatrix M.h M.g (occupiedSet n m) =
      Chemlib.QuantumChemistry.BrillouinTheorem.fock M.h M.g := by
  ext p q
  simp only [fockMatrix, occupiedSet, Chemlib.QuantumChemistry.BrillouinTheorem.fock,
    Finset.sum_map]
  rfl

/-- In a canonical occupied basis, the removal energy is the negative of the
diagonal eigenvalue of the upstream Fock block. -/
theorem canonical_ionization_potential (M : HartreeFockSystem n m) (laws : PairLaws M.g)
    {eps : Fin n → ℝ}
    (canonical : (Chemlib.QuantumChemistry.BrillouinTheorem.fock M.h
      M.g).submatrix Sum.inl Sum.inl = Matrix.diagonal eps)
    (k : Fin n) :
    let O := occupiedSet n m
    hfEnergy M.h M.g (O.erase (.inl k)) - hfEnergy M.h M.g O = -eps k := by
  have hk : Sum.inl k ∈ occupiedSet n m := Finset.mem_map.mpr ⟨k, Finset.mem_univ k, rfl⟩
  dsimp only
  rw [ionization_potential M.h M.g laws _ hk, orbitalEnergy, fockMatrix_occupiedSet]
  exact congrArg Neg.neg (by simpa using congrFun (congrFun canonical k) k)

/-- Extend occupied coefficients by zero on virtual orbitals. Stationarity
(Brillouin) implies that the full Fock action stays in the occupied space. -/
theorem fock_occupied_action (M : HartreeFockSystem n m) (u : Fin n → ℝ) :
    fockMatrix M.h M.g (occupiedSet n m) *ᵥ Sum.elim u (fun _ => 0) =
      Sum.elim (((Chemlib.QuantumChemistry.BrillouinTheorem.fock M.h
        M.g).submatrix Sum.inl Sum.inl) *ᵥ u)
        (fun _ => 0) := by
  rw [fockMatrix_occupiedSet]
  funext p
  cases p <;> simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
    Matrix.submatrix_apply, Chemlib.QuantumChemistry.BrillouinTheorem.reverse_fock_entry_zero M]

/-- In a canonical occupied frame, every real normalized hole direction has
Fock expectation between the extreme occupied energies. The vector can be
any column of an occupied orthogonal rotation. -/
theorem occupied_rayleigh_bounds (M : HartreeFockSystem n m) (eps : Fin n → ℝ)
    (canonical : (Chemlib.QuantumChemistry.BrillouinTheorem.fock M.h
      M.g).submatrix Sum.inl Sum.inl = Matrix.diagonal eps)
    (lo hi : ℝ) (bounds : ∀ i, lo ≤ eps i ∧ eps i ≤ hi)
    (u : Fin n → ℝ) (unit : ∑ i, u i ^ 2 = 1) :
    let v : Orb n m → ℝ := Sum.elim u (fun _ => 0)
    let q := v ⬝ᵥ (fockMatrix M.h M.g (occupiedSet n m) *ᵥ v)
    lo ≤ q ∧ q ≤ hi := by
  dsimp only
  rw [fock_occupied_action, canonical]
  simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    Matrix.mulVec_diagonal, zero_mul, Finset.sum_const_zero, add_zero]
  have average (c : ℝ) : (∑ i, c * u i ^ 2) = c := by rw [← Finset.mul_sum, unit, mul_one]
  constructor
  · rw [← average lo]
    apply Finset.sum_le_sum
    intro i _
    simpa only [sq, mul_left_comm, mul_comm, mul_assoc] using
      mul_le_mul_of_nonneg_right (bounds i).1 (sq_nonneg (u i))
  · rw [← average hi]
    apply Finset.sum_le_sum
    intro i _
    simpa only [sq, mul_left_comm, mul_comm, mul_assoc] using
      mul_le_mul_of_nonneg_right (bounds i).2 (sq_nonneg (u i))

/-- The negative Fock expectation of a normalized occupied hole is bracketed
by the actual frozen determinant energy differences for the HOMO and core. -/
theorem single_hole_bracketing (M : HartreeFockSystem n m) (laws : PairLaws M.g)
    {eps : Fin n → ℝ}
    (canonical : (Chemlib.QuantumChemistry.BrillouinTheorem.fock M.h
      M.g).submatrix Sum.inl Sum.inl = Matrix.diagonal eps)
    (core homo : Fin n) (ordered : ∀ i, eps core ≤ eps i ∧ eps i ≤ eps homo)
    (u : Fin n → ℝ) (unit : ∑ i, u i ^ 2 = 1) :
    let O := occupiedSet n m
    let v : Orb n m → ℝ := Sum.elim u (fun _ => 0)
    let ip := -(v ⬝ᵥ (fockMatrix M.h M.g O *ᵥ v))
    hfEnergy M.h M.g (O.erase (.inl homo)) - hfEnergy M.h M.g O ≤ ip ∧
      ip ≤ hfEnergy M.h M.g (O.erase (.inl core)) - hfEnergy M.h M.g O := by
  dsimp only
  rw [canonical_ionization_potential M laws canonical homo,
    canonical_ionization_potential M laws canonical core]
  have b := occupied_rayleigh_bounds M eps canonical _ _ ordered u unit
  exact ⟨neg_le_neg b.2, neg_le_neg b.1⟩

end Brillouin

/-- Two opposite spins in one spatial orbital. In Hartree units the one-body
energy is −2 and the direct repulsion is 5/8. The spin deltas implement direct
minus exchange, including exact cancellation for equal spins. -/
theorem two_electron_witness :
    let h : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal (fun _ => -2)
    let g := fun p j q k : Fin 2 =>
      (if p = q ∧ j = k then (5 / 8 : ℝ) else 0) - (if p = k ∧ j = q then 5 / 8 else 0)
    let O : Finset (Fin 2) := Finset.univ
    PairLaws g ∧ fockMatrix h g O = Matrix.diagonal (fun _ => -11 / 8) ∧
      hfEnergy h g O = -27 / 8 ∧
      (∀ i, orbitalEnergy h g O i = -11 / 8) ∧
      hfEnergy h g (O.erase 0) = -2 ∧ hfEnergy h g (O.erase 0) - hfEnergy h g O = 11 / 8 := by
  dsimp only
  have singleton_occ : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
  rw [singleton_occ]
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [pairIntegral]
  · intro i
    simp [pairIntegral]
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [fockMatrix, Matrix.diagonal, Fin.sum_univ_two]
  · norm_num [hfEnergy, pairSum, pairIntegral, Fin.sum_univ_two]
  · intro i
    fin_cases i <;> norm_num [orbitalEnergy, fockMatrix, Fin.sum_univ_two]
  · norm_num [hfEnergy, pairSum, pairIntegral]
  · norm_num [hfEnergy, pairSum, pairIntegral, Fin.sum_univ_two]

end
end FormalChem.QuantumChemistry.Koopmans
