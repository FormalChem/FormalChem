module

public import Chemlib.QuantumChemistry.BrillouinTheorem
public import Chemlib.QuantumChemistry.PerturbationSeries

/-!
# Møller–Plesset perturbation theory in a finite canonical spin-orbital basis

Determinants retain the occupied slots on substitution, as in the Brillouin
module. A double replaces the lower occupied index by the lower virtual index.
Higher excitations are indexed by two equally large sets, with a fixed bijection
between their elements to choose a phase. All matrices use these determinant
coordinates. Real transition integrals suffice for a real restricted HF reference.

The physical inputs are stationarity, canonical Fock orbitals, and the
Slater–Condon matrix-element rules. We express two-body locality by summing
over the one or two occupied slots on which a Hamiltonian term acts. The
Rayleigh–Schrödinger coefficients refer to an analytic eigenvalue at zero.

References: C. Møller and M. S. Plesset, Phys. Rev. **46**, 618–622 (1934);
A. Szabo and N. S. Ostlund, *Modern Quantum Chemistry*, ch. 6.

## MollerPlessetReferenceModel

1. `MollerPlessetReferenceModel` extends the Brillouin reference data with orbital energies,
   a diagonal Fock representation, one- and two-slot contributions to the reference row
   and the double
   substitution integral rule.
2. A stationary single determinant defines the finite canonical orbital partition.
3. The expansion is local in a dimensionless coupling near zero. Analyticity there gives no
   guarantee of convergence at unit coupling.
4. Near degeneracy can amplify corrections and a vanishing excitation gap can invalidate
   division by the energy difference.
5. `determinant_normalized` uses only the occupation basis and determinant indexing.

## Physical Scope
- Quantities use the units and types declared by this module.
- Positivity and regularity hypotheses mark its admissible regime.
- Equations follow the stated coordinates and constitutive conventions.
- Results cover the finite or asymptotic regime in their hypotheses.
- Behavior outside those hypotheses is not inferred by these results.
-/

@[expose] public section

namespace FormalChem.QuantumChemistry.MollerPlesset

noncomputable section

open Chemlib.QuantumChemistry.BrillouinTheorem (Orb)
open scoped BigOperators Topology

variable {n m : ℕ}

/-- Ordered pair of distinct orbital indices. -/
abbrev Pair (n : ℕ) := {p : Fin n × Fin n // p.1 < p.2}
/-- Two occupied holes paired with two virtual particles. -/
abbrev Double (n m : ℕ) := Pair n × Pair m
/-- Excitation of rank greater than two. -/
abbrev Higher (n m : ℕ) := {p : Finset (Fin n) × Finset (Fin m) //
  p.1.card = p.2.card ∧ 3 ≤ p.1.card}
/-- Labels for nonreference determinants. -/
abbrev Excitation (n m : ℕ) := (Fin n × Fin m) ⊕ Double n m ⊕ Higher n m
/-- Reference and excited determinant indices. -/
abbrev Det (n m : ℕ) := Option (Excitation n m)

/-- Determinant label for a single substitution. -/
def singleIndex (i : Fin n) (a : Fin m) : Det n m := some (.inl (i, a))
/-- Determinant label for a double substitution. -/
def doubleIndex (q : Double n m) : Det n m := some (.inr (.inl q))
/-- Determinant label for a higher excitation. -/
def higherIndex (u : Higher n m) : Det n m := some (.inr (.inr u))

/-- The orbital occupying each electron slot. -/
def slots : Det n m → Fin n → Orb n m
  | none => Sum.inl
  | some (.inl (i, a)) => Function.update Sum.inl i (.inr a)
  | some (.inr (.inl (i, a))) =>
    Function.update (Function.update Sum.inl i.val.1 (.inr a.val.1)) i.val.2 (.inr a.val.2)
  | some (.inr (.inr u)) => fun i => if hi : i ∈ u.val.1 then
      .inr ((Finset.equivOfCardEq u.property.1 ⟨i, hi⟩).val) else .inl i

/-- Basis state corresponding to a determinant label. -/
def ket (x : Det n m) : Chemlib.QuantumChemistry.BrillouinTheorem.State n m :=
  Chemlib.QuantumChemistry.SlaterDeterminant.slater ℝ
    (Chemlib.QuantumChemistry.BrillouinTheorem.orbital ∘ slots x)

private theorem slots_injective (x : Det n m) : Function.Injective (slots x) := by
  intro i j h
  cases x with
  | none => exact Sum.inl.inj h
  | some x =>
    rcases x with p | q | u
    · simp only [slots, Function.update_apply] at h
      split_ifs at h <;> simp_all
    · have hab := q.2.property.ne
      simp only [slots, Function.update_apply] at h
      split_ifs at h <;> simp_all
    · simp only [slots] at h
      split_ifs at h <;> first
        | exact Sum.inl.inj h
        | exact congrArg Subtype.val ((Finset.equivOfCardEq u.property.1).injective
            (Subtype.ext (Sum.inr.inj h)))

/-- Every determinant label gives a normalized exterior state. -/
theorem determinant_normalized (x : Det n m) :
    ‖Chemlib.QuantumChemistry.SlaterDeterminant.occupationVector
      ((EuclideanSpace.basisFun (Orb n m) ℝ).reindex (Fintype.equivFin _)) (ket x)‖ = 1 :=
  Chemlib.QuantumChemistry.SlaterDeterminant.orthonormal_normalized _
    ((EuclideanSpace.basisFun _ ℝ).orthonormal.comp
    (slots x) (slots_injective x))

private theorem ket_single (i : Fin n) (a : Fin m) :
    ket (singleIndex i a) = Chemlib.QuantumChemistry.BrillouinTheorem.single i a := by
  unfold ket Chemlib.QuantumChemistry.BrillouinTheorem.single
  congr 1
  funext j
  by_cases h : j = i <;> simp [singleIndex, slots, Function.update, h,
    Chemlib.QuantumChemistry.BrillouinTheorem.occupied]

/-- In exterior space the mixed overlap determinant has a zero column at
the substituted slot. This identifies the orthogonal reference and single
coordinates used in the diagonal Fock matrix. -/
theorem reference_single_orthogonal (i : Fin n) (a : Fin m) :
    let b := (EuclideanSpace.basisFun (Orb n m) ℝ).reindex (Fintype.equivFin _)
    inner ℝ (Chemlib.QuantumChemistry.SlaterDeterminant.occupationVector b (ket none))
      (Chemlib.QuantumChemistry.SlaterDeterminant.occupationVector b (ket (singleIndex i a))) =
        0 := by
  dsimp only
  rw [ket, ket, Chemlib.QuantumChemistry.SlaterDeterminant.overlap_eq_det]
  apply Matrix.det_eq_zero_of_column_eq_zero i
  intro j
  change inner ℝ (Chemlib.QuantumChemistry.BrillouinTheorem.orbital (.inl j))
    (Chemlib.QuantumChemistry.BrillouinTheorem.orbital (slots (singleIndex i a) i)) = 0
  simp only [singleIndex, slots, Function.update_self]
  exact (EuclideanSpace.basisFun (Orb n m) ℝ).orthonormal.2 (by simp)

/-- Occupied orbitals removed in the excitation. -/
def holes : Excitation n m → Finset (Fin n)
  | .inl (i, _) => {i}
  | .inr (.inl (i, _)) => {i.val.1, i.val.2}
  | .inr (.inr u) => u.val.1

/-- Independent-particle energy of a determinant. -/
def level (ε : Orb n m → ℝ) (x : Det n m) : ℝ := ∑ i, ε (slots x i)

/-- Diagonal zeroth-order Fock operator. -/
def fockOperator (ε : Orb n m → ℝ) : Matrix (Det n m) (Det n m) ℝ :=
  Matrix.diagonal (level ε)

/-- The diagonal many-electron operator is the sum of one Fock operator per slot. -/
theorem fock_additive (ε : Orb n m → ℝ) :
    fockOperator ε = ∑ i : Fin n, Matrix.diagonal (fun x : Det n m => ε (slots x i)) := by
  ext x y
  by_cases h : x = y <;> simp [fockOperator, level, Matrix.sum_apply, h]

/-- Matrix action on a unit determinant coordinate. -/
theorem determinant_eigenvector (ε : Orb n m → ℝ) (x : Det n m) :
    (fockOperator ε).mulVec (Pi.single x 1) = level ε x • Pi.single x 1 := by
  ext y
  by_cases h : y = x <;> simp [fockOperator, Matrix.mulVec_diagonal, h]

/-- The reference level is the sum of occupied orbital energies. -/
theorem reference_eigenvalue (ε : Orb n m → ℝ) :
    level ε none = ∑ i, ε (.inl i) := rfl

private theorem sum_update {α : Type*} (f : Fin n → α) (g : α → ℝ) (i : Fin n) (a : α) :
    (∑ j, g (Function.update f i a j)) = (∑ j, g (f j)) + g a - g (f i) := by
  rw [← Finset.univ.add_sum_erase (fun j => g (Function.update f i a j)) (Finset.mem_univ i),
    ← Finset.univ.add_sum_erase (fun j => g (f j)) (Finset.mem_univ i)]
  simp only [Function.update_self]
  rw [Finset.sum_congr rfl (fun j hj => congrArg g (Function.update_of_ne
    (Finset.ne_of_mem_erase hj) _ _))]
  ring

/-- Orbital energy change for a single substitution. -/
theorem single_eigenvalue (ε : Orb n m → ℝ) (i : Fin n) (a : Fin m) :
    level ε (singleIndex i a) = level ε none + ε (.inr a) - ε (.inl i) :=
  sum_update _ _ _ _

/-- Orbital energy change for a double substitution. -/
theorem double_eigenvalue (ε : Orb n m → ℝ) (q : Double n m) :
    level ε (doubleIndex q) = level ε none + ε (.inr q.2.val.1) + ε (.inr q.2.val.2)
      - ε (.inl q.1.val.1) - ε (.inl q.1.val.2) := by
  simp only [level, doubleIndex, slots, sum_update, Function.update_of_ne q.1.property.ne']
  ring

/-- Strict separation between occupied and virtual orbital energies. -/
def PositiveGap (ε : Orb n m → ℝ) := ∀ (i : Fin n) (a : Fin m), ε (.inl i) < ε (.inr a)

/-- Under the occupied–virtual gap all excited determinants lie above the reference. -/
theorem reference_ground (ε : Orb n m → ℝ) (hg : PositiveGap ε) (x : Excitation n m) :
    level ε none < level ε (some x) := by
  rcases x with ⟨i,a⟩ | q | u
  · change _ < level ε (singleIndex i a)
    rw [single_eigenvalue]
    linarith [hg i a]
  · change _ < level ε (doubleIndex q)
    rw [double_eigenvalue]
    linarith [hg q.1.val.1 q.2.val.1, hg q.1.val.2 q.2.val.2]
  · apply Finset.sum_lt_sum
    · intro i _
      simp only [slots]
      split <;> first | exact (hg _ _).le | exact le_rfl
    · obtain ⟨i, hi⟩ := Finset.card_pos.mp (by have := u.property.2; omega : 0 < u.val.1.card)
      refine ⟨i, Finset.mem_univ _, ?_⟩
      simp only [slots, dite_eq_left hi]
      exact hg _ _

/-- Canonical Fock data and the reference row of a one- plus two-electron
Hamiltonian. In each local term every hole must be an active slot. For two
substitutions the active pair's matrix element is the antisymmetrized integral
with the retained-slot phase convention. -/
structure MollerPlessetReferenceModel (n m : ℕ)
    extends Chemlib.QuantumChemistry.BrillouinTheorem.HartreeFockSystem n m where
  /-- Canonical orbital energies. -/
  ε : Orb n m → ℝ
  /-- The Fock matrix is diagonal in the chosen basis. -/
  canonical : Chemlib.QuantumChemistry.BrillouinTheorem.fock h g = Matrix.diagonal ε
  /-- Single-orbital contribution to a coupling. -/
  one : Fin n → Excitation n m → ℝ
  /-- Orbital-pair contribution to a coupling. -/
  two : Pair n → Excitation n m → ℝ
  /-- Local decomposition of the Hamiltonian reference row. -/
  localRow : ∀ x, H (ket none) (ket (some x)) =
    (∑ i : Fin n, if holes x ⊆ {i} then one i x else 0) +
    ∑ p : Pair n, if holes x ⊆ {p.val.1, p.val.2} then two p x else 0
  /-- Double-excitation matrix element in terms of a pair integral. -/
  pairEntry : ∀ q : Double n m, two q.1 (.inr (.inl q)) =
    g (.inl q.1.val.1) (.inl q.1.val.2) (.inr q.2.val.1) (.inr q.2.val.2)

variable (M : MollerPlessetReferenceModel n m)

/-- Action of the one-particle Fock matrix on a canonical orbital. -/
def fockOrbital (p : Orb n m) : Chemlib.QuantumChemistry.BrillouinTheorem.Space n m :=
  ∑ r, Chemlib.QuantumChemistry.BrillouinTheorem.fock M.h M.g r p •
    Chemlib.QuantumChemistry.BrillouinTheorem.orbital r

/-- Acting on each electron separately gives the same eigenvalue on the actual
exterior product as on its unit determinant coordinate. -/
theorem additive_fock_on_slater (x : Det n m) :
    (∑ i, Chemlib.QuantumChemistry.SlaterDeterminant.slater ℝ (Function.update
      (Chemlib.QuantumChemistry.BrillouinTheorem.orbital ∘ slots x)
      i (fockOrbital M (slots x i)))) = level M.ε x • ket x := by
  have action (p : Orb n m) : fockOrbital M p =
    M.ε p • Chemlib.QuantumChemistry.BrillouinTheorem.orbital p := by
    simp [fockOrbital, M.canonical, Matrix.diagonal_apply, ite_smul]
  simp only [action, Chemlib.QuantumChemistry.SlaterDeterminant.slater,
    AlternatingMap.map_update_smul]
  change (∑ i, M.ε (slots x i) • exteriorPower.ιMulti ℝ n (Function.update
    (Chemlib.QuantumChemistry.BrillouinTheorem.orbital ∘ slots x) i
      ((Chemlib.QuantumChemistry.BrillouinTheorem.orbital ∘ slots x) i))) = _
  simp only [Function.update_eq_self, ← Finset.sum_smul]
  rfl

/-- Electronic Hamiltonian in determinant coordinates. -/
def electronic : Matrix (Det n m) (Det n m) ℝ := fun x y => M.H (ket x) (ket y)
/-- Perturbation left after subtracting the Fock operator. -/
def fluctuation : Matrix (Det n m) (Det n m) ℝ := electronic M - fockOperator M.ε

/-- The Fock and fluctuation parts recover the electronic Hamiltonian. -/
theorem partition : electronic M = fockOperator M.ε + fluctuation M := by
  unfold fluctuation
  abel

/-- Orthogonality to the reference in determinant coordinates kills the Fock entry. -/
theorem fock_reference_excited (ε : Orb n m → ℝ) (x : Excitation n m) :
    fockOperator ε none (some x) = 0 := by simp [fockOperator]

/-- Reference-to-excited elements of the fluctuation operator. -/
theorem fluctuation_reference_excited (x : Excitation n m) :
    fluctuation M none (some x) = electronic M none (some x) := by
  simp [fluctuation, fock_reference_excited]

/-- Single excitations have zero reference coupling. -/
theorem singles_vanish (i : Fin n) (a : Fin m) :
    fluctuation M none (singleIndex i a) = 0 := by
  rw [show fluctuation M none (singleIndex i a) = _ from fluctuation_reference_excited M _]
  change M.H (Chemlib.QuantumChemistry.BrillouinTheorem.reference n m) (ket (singleIndex i a)) = 0
  rw [ket_single]
  exact Chemlib.QuantumChemistry.BrillouinTheorem.brillouin M.toHartreeFockSystem i a

private theorem pair_subset_iff (i p : Pair n) :
    ({i.val.1, i.val.2} : Finset _) ⊆ {p.val.1, p.val.2} ↔ i = p := by
  constructor
  · intro h
    have h₁ := h (Finset.mem_insert_self _ _)
    have h₂ := h (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    simp only [Finset.mem_insert, Finset.mem_singleton] at h₁ h₂
    have := i.property
    have := p.property
    apply Subtype.ext
    rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
    all_goals first | exact Prod.ext h₁ h₂ | omega
  · rintro rfl
    exact Finset.Subset.rfl

/-- Double excitation coupling equals a two-electron integral. -/
theorem doubles_coupling (q : Double n m) :
    fluctuation M none (doubleIndex q) =
      M.g (.inl q.1.val.1) (.inl q.1.val.2) (.inr q.2.val.1) (.inr q.2.val.2) := by
  rw [doubleIndex, fluctuation_reference_excited, electronic, M.localRow]
  have noOne (i : Fin n) : ¬ ({q.1.val.1, q.1.val.2} : Finset _) ⊆ {i} := by
    intro h
    have hc := Finset.card_le_card h
    simp [q.1.property.ne] at hc
  simp [holes, noOne, pair_subset_iff, M.pairEntry]

/-- Higher excitations have zero reference coupling. -/
theorem higher_vanish (u : Higher n m) : fluctuation M none (higherIndex u) = 0 := by
  rw [higherIndex, fluctuation_reference_excited, electronic, M.localRow]
  have _large := u.property.2
  have h₁ (i : Fin n) : ¬ u.val.1 ⊆ {i} := by
    intro h
    have := Finset.card_le_card h
    simp at this
    omega
  have h₂ (p : Pair n) : ¬ u.val.1 ⊆ {p.val.1, p.val.2} := by
    intro h
    have := Finset.card_le_card h
    simp [p.property.ne] at this
    omega
  simp [holes, h₁, h₂]

/-- Complement coordinates used by the finite-dimensional perturbation theorem. -/
abbrev dim (n m : ℕ) := Fintype.card (Excitation n m)
/-- Index used for the perturbation series. -/
def label : Fin (dim n m) ≃ Excitation n m := (Fintype.equivFin _).symm

private theorem fluctuation_symm (x y : Det n m) : fluctuation M x y = fluctuation M y x := by
  simp only [fluctuation, Matrix.sub_apply, electronic, M.symmetric (ket x) (ket y)]
  by_cases h : x = y <;> simp [fockOperator, h, Ne.symm]

/-- Perturbation family for the Fock partition. -/
def series (hs : ∀ x : Excitation n m, level M.ε (some x) ≠ level M.ε none) :
    Chemlib.QuantumChemistry.PerturbationSeries.PerturbationModel (dim n m) where
  base := level M.ε none
  level := fun i => level M.ε (some (label i))
  simple := fun i => hs (label i)
  diagonal := fluctuation M none none
  coupling := fun i => fluctuation M none (some (label i))
  block := fun i j => fluctuation M (some (label i)) (some (label j))
  hermitian := by
    apply Matrix.IsHermitian.ext
    intro i j
    simp [fluctuation_symm M (some (label j)) (some (label i))]

/-- Identification of both matrices used by perturbation theory, including
the excited–excited block. -/
theorem series_matrices (hs : ∀ x : Excitation n m, level M.ε (some x) ≠ level M.ε none)
    (i j : Option (Fin (dim n m))) :
    (series M hs).unperturbedMatrix i j =
        (fockOperator M.ε (i.map label) (j.map label) : ℂ) ∧
    (series M hs).perturbation i j = (fluctuation M (i.map label) (j.map label) : ℂ) := by
  constructor
  · cases i <;> cases j <;> simp
      [Chemlib.QuantumChemistry.PerturbationSeries.PerturbationModel.unperturbedMatrix,
      fockOperator, Matrix.diagonal_apply, series]
    split <;> rfl
  · cases i <;> cases j <;> simp
      [Chemlib.QuantumChemistry.PerturbationSeries.PerturbationModel.perturbation, series,
      fluctuation_symm M none]

variable {M} {hs : ∀ x : Excitation n m, level M.ε (some x) ≠ level M.ε none}
  {e : ℂ → ℂ} {w : ℂ → Fin (dim n m) → ℂ}
  (hw : AnalyticAt ℂ w 0) (h0 : w 0 = 0)
  (he : ∀ᶠ t in 𝓝 0, (series M hs).Eigenpair t (e t) (w t))

include he in
/-- Zeroth-order energy of the reference. -/
theorem zeroth_order : e 0 = (∑ i, M.ε (.inl i) : ℝ) := by
  have h := (mem_of_mem_nhds he).1
  simpa [series, reference_eigenvalue] using h.symm

include hw h0 he in
/-- First-order corrected energy agrees with Hartree–Fock. -/
theorem first_order_hartree_fock : e 0 + deriv e 0 = (M.H (ket none) (ket none) : ℂ) := by
  rw [zeroth_order he, ((series M hs).first_order hw h0 he).deriv]
  simp [series, fluctuation, fockOperator, electronic, reference_eigenvalue]

/-- Energy denominator for a double substitution. -/
def denominator (ε : Orb n m → ℝ) (q : Double n m) : ℝ :=
  ε (.inl q.1.val.1) + ε (.inl q.1.val.2) - ε (.inr q.2.val.1) - ε (.inr q.2.val.2)

/-- Two-electron integral associated with the excited pair. -/
def integral (M : MollerPlessetReferenceModel n m) (q : Double n m) : ℝ :=
  M.g (.inl q.1.val.1) (.inl q.1.val.2) (.inr q.2.val.1) (.inr q.2.val.2)

/-- Second-order correlation energy from double excitations. -/
def correlation (M : MollerPlessetReferenceModel n m) : ℝ :=
  ∑ q : Double n m, (electronic M none (doubleIndex q)) ^ 2 / denominator M.ε q

/-- Correlation energy written as a sum over orbital integrals. -/
theorem correlation_integrals (M : MollerPlessetReferenceModel n m) :
    correlation M = -∑ q : Double n m, integral M q ^ 2 /
      (M.ε (.inr q.2.val.1) + M.ε (.inr q.2.val.2) - M.ε (.inl q.1.val.1) - M.ε
        (.inl q.1.val.2)) := by
  rw [correlation, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro q _
  have hc := doubles_coupling M q
  rw [doubleIndex, fluctuation_reference_excited] at hc
  rw [doubleIndex, hc, ← div_neg]
  unfold denominator integral
  ring

/-- Inactive channels contribute nothing at second order. -/
theorem inactive_second_order (M : MollerPlessetReferenceModel n m) (i : Fin n) (a : Fin m) (d
  : ℝ) :
    fluctuation M none (singleIndex i a) ^ 2 / d = 0 ∧
      ∀ u : Higher n m, fluctuation M none (higherIndex u) ^ 2 / d = 0 := by
  simp [singles_vanish, higher_vanish]

include hw h0 he in
/-- The second Taylor coefficient equals the MP2 correlation energy. -/
theorem second_order_mp2 : iteratedDeriv 2 e 0 / 2 = (correlation M : ℂ) := by
  rw [(series M hs).second_order hw h0 he]
  let term (x : Excitation n m) : ℝ :=
    (fluctuation M none (some x)) ^ 2 / (level M.ε (some x) - level M.ε none)
  have hterm : -(∑ i : Fin (dim n m), term (label i)) = correlation M := by
    rw [Equiv.sum_comp label term, Fintype.sum_sum_type, Fintype.sum_sum_type]
    have s (p : Fin n × Fin m) : term (.inl p) = 0 := by
      change fluctuation M none (singleIndex p.1 p.2) ^ 2 / _ = 0
      simp [singles_vanish]
    have t (u : Higher n m) : term (.inr (.inr u)) = 0 := by
      change fluctuation M none (higherIndex u) ^ 2 / _ = 0
      simp [higher_vanish]
    simp only [s, t, Finset.sum_const_zero, zero_add, add_zero, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro q _
    change -((fluctuation M none (doubleIndex q)) ^ 2 /
      (level M.ε (doubleIndex q) - level M.ε none)) = _
    rw [double_eigenvalue, ← div_neg, doubleIndex, fluctuation_reference_excited]
    unfold denominator
    ring
  rw [← hterm]
  push_cast
  simp [series, term, Complex.normSq_ofReal, pow_two]

/-- Positive gaps give negative double-excitation denominators. -/
theorem denominator_negative (ε : Orb n m → ℝ) (hg : PositiveGap ε) (q : Double n m) :
    denominator ε q < 0 := by
  unfold denominator
  linarith [hg q.1.val.1 q.2.val.1, hg q.1.val.2 q.2.val.2]

/-- Correlation is nonpositive and is negative exactly for nonzero coupling. -/
theorem correlation_sign (M : MollerPlessetReferenceModel n m) (hg : PositiveGap M.ε) :
    correlation M ≤ 0 ∧ (correlation M < 0 ↔ ∃ q : Double n m,
      electronic M none (doubleIndex q) ≠ 0) := by
  have hd := denominator_negative _ hg
  have ht (q : Double n m) := div_nonpos_of_nonneg_of_nonpos
    (sq_nonneg (electronic M none (doubleIndex q))) (hd q).le
  unfold correlation
  refine ⟨Finset.sum_nonpos (fun q _ => ht q), ?_⟩
  rw [Finset.sum_neg_iff_of_nonpos (fun q _ => ht q)]
  simp only [Finset.mem_univ, true_and]
  apply exists_congr
  intro q
  rw [div_lt_iff_of_neg (hd q), zero_mul, sq_pos_iff]

/-- An analytic MP branch and its first three coefficients under a positive gap. -/
theorem mp_expansion (M : MollerPlessetReferenceModel n m) (hg : PositiveGap M.ε) :
    let R := series M (fun x => (reference_ground _ hg x).ne')
    ∃ (e : ℂ → ℂ) (w : ℂ → Fin (dim n m) → ℂ), AnalyticAt ℂ e 0 ∧
      (∀ᶠ t in 𝓝 0, R.Eigenpair t (e t) (w t)) ∧
      e 0 = (level M.ε none : ℂ) ∧ e 0 + deriv e 0 = (electronic M none none : ℂ) ∧
      iteratedDeriv 2 e 0 / 2 = (correlation M : ℂ) := by
  intro R
  obtain ⟨e, w, ha, hw, hbase, h0, he⟩ := R.analytic_eigenpair
  exact ⟨e, w, ha, he, hbase, first_order_hartree_fock hw h0 he, second_order_mp2 hw h0 he⟩

section TwoElectron

private abbrev O := Orb 2 2
private abbrev A := Chemlib.QuantumChemistry.BrillouinTheorem.State 2 2
private def bra (p q : O) : Module.Dual ℝ A :=
  exteriorPower.alternatingMapToDual ℝ _ 2
    ![innerₛₗ ℝ (Chemlib.QuantumChemistry.BrillouinTheorem.orbital p),
      innerₛₗ ℝ (Chemlib.QuantumChemistry.BrillouinTheorem.orbital q)]

private def delta (p q : O) : ℝ := if p = q then 1 else 0
private def minor (p q u v : O) := delta p u * delta q v - delta q u * delta p v

private theorem bra_ket (p q : O) (x : Det 2 2) :
    bra p q (ket x) = minor p q (slots x 0) (slots x 1) := by
  have ov (u v : O) : inner ℝ (Chemlib.QuantumChemistry.BrillouinTheorem.orbital u)
    (Chemlib.QuantumChemistry.BrillouinTheorem.orbital v) =
      delta u v := orthonormal_iff_ite.mp (EuclideanSpace.basisFun O ℝ).orthonormal u v
  simp [bra, ket, Chemlib.QuantumChemistry.SlaterDeterminant.slater, Matrix.det_fin_two, minor, ov]

private def occBra := bra (.inl 0) (.inl 1)
private def virBra := bra (.inr 0) (.inr 1)

/-- Two diagonal one-electron levels 0 and 1, with unit pair hopping. -/
private def pairHamiltonian : Chemlib.QuantumChemistry.BrillouinTheorem.Hamiltonian 2 2 :=
  occBra.smulRight virBra + virBra.smulRight occBra + 2 • virBra.smulRight virBra +
    ∑ i : Fin 2, ∑ a : Fin 2,
      (bra (.inl i) (.inr a)).smulRight (bra (.inl i) (.inr a))

private theorem pair_symmetric (x y : A) : pairHamiltonian x y = pairHamiltonian y x := by
  simp [pairHamiltonian, Fin.sum_univ_two, LinearMap.smulRight_apply]
  ring

private theorem pair_row (y : A) : pairHamiltonian (ket none) y = virBra y := by
  norm_num [pairHamiltonian, Fin.sum_univ_two, occBra, virBra, LinearMap.smulRight_apply,
    bra_ket, minor, delta, slots]

private def pairIntegral (p q u v : O) : ℝ :=
  minor (.inl 0) (.inl 1) p q * minor (.inr 0) (.inr 1) u v +
  minor (.inr 0) (.inr 1) p q * minor (.inl 0) (.inl 1) u v

private def orbitalEnergy : O → ℝ := Sum.elim (fun _ => 0) (fun _ => 1)

private theorem pair_fock : Chemlib.QuantumChemistry.BrillouinTheorem.fock
    (Matrix.diagonal orbitalEnergy) pairIntegral =
    Matrix.diagonal orbitalEnergy := by
  ext p q
  simp [Chemlib.QuantumChemistry.BrillouinTheorem.fock, pairIntegral, minor, delta]

private theorem pair_single (i a : Fin 2) :
    Chemlib.QuantumChemistry.BrillouinTheorem.coupling pairHamiltonian i a = 0 := by
  change pairHamiltonian (ket none) (Chemlib.QuantumChemistry.BrillouinTheorem.single i a) = 0
  rw [← ket_single, pair_row, virBra, bra_ket]
  fin_cases i <;> fin_cases a <;> norm_num [singleIndex, slots, minor, delta, Function.update]

private def onlyPair : Pair 2 := ⟨(0,1), by decide⟩
private theorem unique_pair : ∀ p : Pair 2, p = onlyPair := by decide

private theorem pair_double :
    pairHamiltonian (ket none) (ket (doubleIndex (onlyPair, onlyPair))) = 1 := by
  rw [pair_row, virBra, bra_ket]
  norm_num [doubleIndex, onlyPair, slots, Function.update, minor, delta]

private def minimalModel : MollerPlessetReferenceModel 2 2 where
  H := pairHamiltonian
  symmetric := pair_symmetric
  h := Matrix.diagonal orbitalEnergy
  g := pairIntegral
  rule := fun i a => by rw [pair_single, pair_fock]; simp
  hermitian := by rw [pair_fock]; exact Matrix.isHermitian_diagonal_of_self_adjoint _ (by rfl)
  stationary := fun i a =>
    (Chemlib.QuantumChemistry.BrillouinTheorem.stationary_iff_coupling_zero
      _ pair_symmetric i a).2 (pair_single i a)
  ε := orbitalEnergy
  canonical := pair_fock
  one := fun _ _ => 0
  two := fun _ x => pairHamiltonian (ket none) (ket (some x))
  localRow := by
    intro x
    have cover : holes x ⊆ {onlyPair.val.1, onlyPair.val.2} := by
      intro i _
      fin_cases i <;> decide
    simp only [ite_self, Finset.sum_const_zero, zero_add]
    rw [Finset.sum_eq_single onlyPair, ite_eq_left cover]
    · intro p _ h
      exact (h (unique_pair p)).elim
    · simp
  pairEntry := by
    rintro ⟨p,q⟩
    rw [unique_pair p, unique_pair q]
    change pairHamiltonian (ket none) (ket (doubleIndex (onlyPair, onlyPair))) = _
    rw [pair_double]
    norm_num [pairIntegral, minor, delta, onlyPair]

/-- Two electrons, two spatial levels, four singles and one double. The
occupied/virtual spin energies are 0/1 and the pair matrix element is 1. -/
theorem minimal_basis_witness : ∃ M : MollerPlessetReferenceModel 2 2, PositiveGap M.ε ∧
    (∀ i, M.ε (.inl i) = 0) ∧ (∀ a, M.ε (.inr a) = 1) ∧
    (∀ q : Double 2 2, electronic M none (doubleIndex q) = 1) ∧
    correlation M = -(1/2 : ℝ) ∧ correlation M < 0 := by
  have hc (q : Double 2 2) : electronic minimalModel none (doubleIndex q) = 1 := by
    rcases q with ⟨p,q⟩
    rw [unique_pair p, unique_pair q]
    exact pair_double
  have hval : correlation minimalModel = -(1/2 : ℝ) := by
    rw [correlation, Finset.sum_eq_single (onlyPair, onlyPair), hc]
    · norm_num [denominator, minimalModel, orbitalEnergy]
    · rintro ⟨p,q⟩ _ h
      exact (h (Prod.ext (unique_pair p) (unique_pair q))).elim
    · simp
  exact ⟨minimalModel, fun _ _ => zero_lt_one, fun _ => rfl, fun _ => rfl,
    hc, hval, by rw [hval]; norm_num⟩

end TwoElectron

end
end FormalChem.QuantumChemistry.MollerPlesset
