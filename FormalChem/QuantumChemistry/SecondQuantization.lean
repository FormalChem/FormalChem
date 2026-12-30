module

public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import FormalChem.QuantumChemistry.SlaterCondonRules

/-!
# Fermionic Fock space in occupation coordinates

An occupation is the increasing exterior product of its occupied spin orbitals.
Insertion and deletion use the number of occupied orbitals strictly to the left.
All coordinates are real, as in the Slater–Condon integral kernels.

## Physical Scope
- Quantities use the units and types declared by this module.
- Positivity and regularity hypotheses mark its admissible regime.
- Equations follow the stated coordinates and constitutive conventions.
- Results cover the finite or asymptotic regime in their hypotheses.
- Behavior outside those hypotheses is not inferred by these results.
-/

@[expose] public section

namespace FormalChem.QuantumChemistry.SecondQuantization

noncomputable section

open Finset
open scoped BigOperators

/-- Real fermionic Fock space over a finite orbital set. -/
abbrev Fock (n : ℕ) := EuclideanSpace ℝ (Finset (Fin n))
/-- Linear endomorphism of Fock space. -/
abbrev Operator (n : ℕ) := Module.End ℝ (Fock n)

variable {n : ℕ}

/-- Occupation basis vector for the occupied set S. -/
def ket (S : Finset (Fin n)) : Fock n := EuclideanSpace.single S 1

/-- Basis vector with no occupied orbitals. -/
def vacuum : Fock n := ket ∅

/-- Insertion sign from the parity of preceding occupations. -/
def signAt (p : Fin n) (S : Finset (Fin n)) : ℝ := (-1) ^ (S.filter (· < p)).card

/-- The occupation kets form an orthonormal family. -/
theorem ket_orthonormal : Orthonormal ℝ (ket (n := n)) := by
  apply EuclideanSpace.orthonormal_single

private theorem ket_apply (S T : Finset (Fin n)) :
    ket S T = if S = T then 1 else 0 := by
  simp [ket, PiLp.single_apply, eq_comm]

private theorem ket_inner (S : Finset (Fin n)) (v : Fock n) : inner ℝ (ket S) v = v S := by
  simp [ket, EuclideanSpace.inner_single_left]

private theorem sign_insert (p q : Fin n) (S : Finset (Fin n)) (hq : q ∉ S) :
    signAt p (insert q S) = (if q < p then -1 else 1) * signAt p S := by
  classical
  by_cases h : q < p <;> simp [signAt, filter_insert, h, hq, pow_succ]

private theorem sign_erase (p q : Fin n) (S : Finset (Fin n)) (hq : q ∈ S) :
    signAt p (S.erase q) = (if q < p then -1 else 1) * signAt p S := by
  have h := sign_insert p q (S.erase q) (notMem_erase q S)
  rw [insert_erase hq] at h
  split_ifs at * <;> linarith

private theorem sign_square (p : Fin n) (S : Finset (Fin n)) : signAt p S * signAt p S = 1 := by
  simp [signAt, ← mul_pow]

/-- Fermionic creation operator. -/
def create (p : Fin n) : Operator n where
  toFun v := WithLp.toLp 2 fun S => if p ∈ S then signAt p S * v (S.erase p) else 0
  map_add' v w := by ext S; by_cases h : p ∈ S <;> simp [h, mul_add]
  map_smul' a v := by ext S; by_cases h : p ∈ S <;> simp [h, mul_left_comm]

/-- Fermionic annihilation operator. -/
def annihilate (p : Fin n) : Operator n where
  toFun v := WithLp.toLp 2 fun S => if p ∈ S then 0 else signAt p S * v (insert p S)
  map_add' v w := by ext S; by_cases h : p ∈ S <;> simp [h, mul_add]
  map_smul' a v := by ext S; by_cases h : p ∈ S <;> simp [h, mul_left_comm]

private theorem create_apply (p : Fin n) (v : Fock n) (S : Finset (Fin n)) :
    create p v S = if p ∈ S then signAt p S * v (S.erase p) else 0 := rfl

private theorem annihilate_apply (p : Fin n) (v : Fock n) (S : Finset (Fin n)) :
    annihilate p v S = if p ∈ S then 0 else signAt p S * v (insert p S) := rfl

/-- Creation inserts an unoccupied orbital with the fermionic sign. -/
theorem create_ket (p : Fin n) (S : Finset (Fin n)) :
    create p (ket S) = if p ∈ S then 0 else signAt p S • ket (insert p S) := by
  ext T
  rw [create_apply, ket_apply]
  by_cases hs : p ∈ S <;> by_cases ht : p ∈ T
  · have h : S ≠ T.erase p := fun e => (notMem_erase p T) (e ▸ hs)
    simp [hs, ht, h]
  · simp [hs, ht]
  · have e : S = T.erase p ↔ insert p S = T := by
      constructor
      · rintro rfl; exact insert_erase ht
      · rintro rfl; simp [hs]
    simp only [hs, ht, ite_false, ite_true, PiLp.smul_apply, smul_eq_mul, ket_apply, ← e]
    split_ifs with h
    · subst S; simp [sign_erase _ _ _ ht]
    · simp
  · have h : insert p S ≠ T := fun e => ht (e ▸ mem_insert_self p S)
    simp [hs, ht, h, ket_apply]

/-- Annihilation removes an occupied orbital with the fermionic sign. -/
theorem annihilate_ket (p : Fin n) (S : Finset (Fin n)) :
    annihilate p (ket S) = if p ∈ S then signAt p S • ket (S.erase p) else 0 := by
  ext T
  rw [annihilate_apply, ket_apply]
  by_cases hs : p ∈ S <;> by_cases ht : p ∈ T
  · have h : S.erase p ≠ T := fun e => (notMem_erase p S) (e.symm ▸ ht)
    simp [hs, ht, h, ket_apply]
  · have e : S = insert p T ↔ S.erase p = T := by
      constructor
      · rintro rfl; simp [ht]
      · rintro rfl; exact (insert_erase hs).symm
    simp only [hs, ht, ite_false, ite_true, PiLp.smul_apply, smul_eq_mul, ket_apply, ← e]
    split_ifs with h
    · subst S; simp [sign_insert _ _ _ ht]
    · simp
  · simp [hs, ht]
  · have h : S ≠ insert p T := fun e => hs (e.symm ▸ mem_insert_self p T)
    simp [hs, ht, h]

/-- Creation and annihilation are adjoints. -/
theorem create_adjoint (p : Fin n) (v w : Fock n) :
    inner ℝ (create p v) w = inner ℝ v (annihilate p w) := by
  let b := EuclideanSpace.basisFun (Finset (Fin n)) ℝ
  conv_lhs => rw [← b.toBasis.sum_repr v]
  conv_rhs => rw [← b.toBasis.sum_repr v]
  simp only [map_sum, map_smul, sum_inner, real_inner_smul_left]
  apply sum_congr rfl
  intro S _
  simp only [OrthonormalBasis.coe_toBasis, b, EuclideanSpace.basisFun_apply]
  change _ * inner ℝ (create p (ket S)) w = _ * inner ℝ (ket S) (annihilate p w)
  simp only [create_ket, ket_inner, annihilate_apply]
  split_ifs <;> simp [real_inner_smul_left, ket_inner]

private theorem annihilate_adjoint (p : Fin n) (v w : Fock n) :
    inner ℝ (annihilate p v) w = inner ℝ v (create p w) := by
  rw [real_inner_comm, ← create_adjoint, real_inner_comm]

/-- Anticommutation of two creation operators. -/
theorem car_create (p q : Fin n) :
    create p * create q + create q * create p = 0 := by
  ext v S
  change create p (create q v) S + create q (create p v) S = 0
  simp only [create_apply, mem_erase]
  rcases lt_trichotomy p q with h | rfl | h
  · by_cases hp : p ∈ S <;> by_cases hq : q ∈ S <;>
      simp [hp, hq, h.ne, h.ne', sign_erase, h, h.not_gt, erase_right_comm, mul_left_comm]
  · simp
  · by_cases hp : p ∈ S <;> by_cases hq : q ∈ S <;>
      simp [hp, hq, h.ne, h.ne', sign_erase, h, h.not_gt, erase_right_comm, mul_left_comm]

/-- Anticommutation of two annihilation operators. -/
theorem car_annihilate (p q : Fin n) :
    annihilate p * annihilate q + annihilate q * annihilate p = 0 := by
  ext v S
  change annihilate p (annihilate q v) S + annihilate q (annihilate p v) S = 0
  simp only [annihilate_apply, mem_insert]
  rcases lt_trichotomy p q with h | rfl | h
  · by_cases hp : p ∈ S <;> by_cases hq : q ∈ S <;>
      simp [hp, hq, h.ne, h.ne', sign_insert, h, h.not_gt, insert_comm, mul_left_comm]
  · simp
  · by_cases hp : p ∈ S <;> by_cases hq : q ∈ S <;>
      simp [hp, hq, h.ne, h.ne', sign_insert, h, h.not_gt, insert_comm, mul_left_comm]

/-- Mixed canonical anticommutation relation. -/
theorem car_mixed (p q : Fin n) :
    annihilate p * create q + create q * annihilate p = if p = q then 1 else 0 := by
  ext v S
  change annihilate p (create q v) S + create q (annihilate p v) S = _
  simp only [annihilate_apply, create_apply, mem_insert, mem_erase]
  rcases lt_trichotomy p q with h | rfl | h
  · by_cases hp : p ∈ S <;> by_cases hq : q ∈ S <;>
      simp [hp, hq, h.ne, h.ne', sign_insert, sign_erase, h, h.not_gt, erase_insert_of_ne,
        mul_left_comm]
  · by_cases hp : p ∈ S <;>
      simp [hp, sign_insert, sign_erase, ← mul_assoc, sign_square]
  · by_cases hp : p ∈ S <;> by_cases hq : q ∈ S <;>
      simp [hp, hq, h.ne, h.ne', sign_insert, sign_erase, h, h.not_gt, erase_insert_of_ne,
        mul_left_comm]

/-- Repeated creation in the same orbital vanishes. -/
theorem create_square (p : Fin n) : create p ^ 2 = 0 := by
  ext v S
  change create p (create p v) S = 0
  simp [create_apply]

/-- Repeated annihilation in the same orbital vanishes. -/
theorem annihilate_square (p : Fin n) : annihilate p ^ 2 = 0 := by
  ext v S
  change annihilate p (annihilate p v) S = 0
  simp [annihilate_apply]

/-- Occupation number operator for one orbital. -/
def number (p : Fin n) : Operator n := create p * annihilate p

private theorem number_apply (p : Fin n) (v : Fock n) (S : Finset (Fin n)) :
    number p v S = if p ∈ S then v S else 0 := by
  change create p (annihilate p v) S = _
  by_cases hp : p ∈ S <;>
    simp [create_apply, annihilate_apply, hp, sign_erase, ← mul_assoc, sign_square]

/-- The number operator is idempotent. -/
theorem number_projection (p : Fin n) : number p ^ 2 = number p := by
  ext v S
  change number p (number p v) S = number p v S
  by_cases h : p ∈ S <;> simp [number_apply, h]

/-- Number operator action on an occupation ket. -/
theorem number_ket (p : Fin n) (S : Finset (Fin n)) :
    number p (ket S) = (if p ∈ S then (1 : ℝ) else 0) • ket S := by
  ext T
  by_cases he : S = T <;> by_cases hp : p ∈ S <;> by_cases ht : p ∈ T <;>
    simp_all [number_apply, ket_apply]

/-- The number operator is self-adjoint. -/
theorem number_self_adjoint (p : Fin n) (v w : Fock n) :
    inner ℝ (number p v) w = inner ℝ v (number p w) := by
  change inner ℝ (create p (annihilate p v)) w = inner ℝ v (create p (annihilate p w))
  rw [create_adjoint, annihilate_adjoint]

/-- The single-orbital number eigenvalues are zero and one. -/
theorem number_eigenvalues (p : Fin n) (a : ℝ) :
    (number p).HasEigenvalue a ↔ a = 0 ∨ a = 1 := by
  constructor
  · intro h
    obtain ⟨v, hm, hv⟩ := h.exists_hasEigenvector
    have he := Module.End.mem_eigenspace_iff.mp hm
    obtain ⟨S, hs⟩ : ∃ S, v S ≠ 0 := by
      by_contra! hz
      exact hv (by ext T; exact hz T)
    have hc := congrArg (fun w : Fock n => w S) he
    by_cases hp : p ∈ S
    · right
      apply (mul_left_inj' hs).mp
      simpa [number_apply, hp] using hc.symm
    · left
      simpa [number_apply, hp, hs] using hc.symm
  · rintro (rfl | rfl)
    · apply Module.End.hasEigenvalue_of_hasEigenvector (x := ket ∅)
      exact ⟨Module.End.mem_eigenspace_iff.mpr (by simp [number_ket]), ket_orthonormal.ne_zero ∅⟩
    · apply Module.End.hasEigenvalue_of_hasEigenvector (x := ket {p})
      exact ⟨Module.End.mem_eigenspace_iff.mpr (by simp [number_ket]), ket_orthonormal.ne_zero {p}⟩

/-- Total number counts occupied orbitals. -/
theorem total_number_ket (S : Finset (Fin n)) :
    (∑ p, number p) (ket S) = (S.card : ℝ) • ket S := by
  simp [LinearMap.sum_apply, number_ket, Nat.cast_smul_eq_nsmul]

/-- Every annihilation operator kills the vacuum. -/
theorem annihilate_vacuum (p : Fin n) : annihilate p vacuum = 0 := by
  simp [vacuum, annihilate_ket]

/-- Characterization of the common kernel of annihilation operators. -/
theorem vacuum_unique (v : Fock n) :
    (∀ p, annihilate p v = 0) ↔ ∃ a : ℝ, v = a • vacuum := by
  constructor
  · intro h
    refine ⟨v ∅, ?_⟩
    ext S
    by_cases he : S = ∅
    · subst S; simp [vacuum, ket_apply]
    obtain ⟨p, hp⟩ := ne_empty_iff_nonempty.mp he
    have hz := congrArg (fun w : Fock n => w (S.erase p)) (h p)
    simp [annihilate_apply, hp] at hz
    simpa [vacuum, ket_apply, Ne.symm he] using hz.resolve_left (by simp [signAt])
  · rintro ⟨a, rfl⟩ p
    simp [annihilate_vacuum]

/-- Symbol for creation or annihilation at one orbital. -/
inductive Op (n : ℕ)
  | create (p : Fin n)
  | annihilate (p : Fin n)
  deriving DecidableEq

/-- Operator represented by a symbol. -/
def Op.operator : Op n → Operator n
  | .create p => SecondQuantization.create p
  | .annihilate p => SecondQuantization.annihilate p

/-- Ordered product of a sequence of symbols. -/
def word : {m : ℕ} → (Fin m → Op n) → Operator n
  | 0, _ => 1
  | _ + 1, x => (x 0).operator * word (Fin.tail x)

/-- Vacuum expectation of an operator word. -/
def expectation {m : ℕ} (x : Fin m → Op n) : ℝ :=
  inner ℝ vacuum (word x vacuum)

/-- Kronecker delta for orbital indices. -/
def delta (p q : Fin n) : ℝ := if p = q then 1 else 0

/-- Vacuum contraction of two symbols. -/
def contraction : Op n → Op n → ℝ
  | .annihilate p, .create q => delta p q
  | _, _ => 0

private theorem pull (p : Fin n) (b : Op n) (v : Fock n) :
    annihilate p (b.operator v) =
      contraction (.annihilate p) b • v - b.operator (annihilate p v) := by
  cases b with
  | create q =>
    have h := LinearMap.congr_fun (car_mixed p q) v
    apply eq_sub_of_add_eq
    by_cases e : p = q <;> simpa [Op.operator, contraction, delta, e] using h
  | annihilate q =>
    apply eq_sub_of_add_eq
    simpa [contraction, Op.operator] using LinearMap.congr_fun (car_annihilate p q) v

/-- Stable normal ordering, including the sign of every annihilator–creator crossing. -/
def normalOrder (xs : List (Op n)) : Operator n :=
  let creators := xs.filter (fun | .create _ => true | _ => false)
  let annihilators := xs.filter (fun | .annihilate _ => true | _ => false)
  let crossings := (xs.tails.map fun
    | .annihilate _ :: rest => (rest.filter (fun | .create _ => true | _ => false)).length
    | _ => 0).sum
  ((-1 : ℝ) ^ crossings) • ((creators ++ annihilators).map Op.operator).prod

private theorem word_cons {m : ℕ} (x : Fin (m + 1) → Op n) (v : Fock n) :
    word x v = (x 0).operator (word (Fin.tail x) v) := rfl

private theorem tail_skip {α : Type*} {k : ℕ} (x : Fin (k + 2) → α) (j : Fin (k + 1)) :
    Fin.tail (j.succ.removeNth x) = j.removeNth (Fin.tail x) := by
  funext i
  simp [Fin.tail, Fin.removeNth, Fin.succ_succAbove_succ]

private theorem annihilate_word (p : Fin n) {k : ℕ} (x : Fin (k + 1) → Op n) :
    annihilate p (word x vacuum) = ∑ i : Fin (k+1),
      ((-1 : ℝ)^i.val * contraction (.annihilate p) (x i)) • word (i.removeNth x) vacuum := by
  induction k with
  | zero =>
    rw [word_cons, pull]
    simp [word, annihilate_vacuum]
  | succ k ih =>
    rw [Fin.sum_univ_succ, word_cons, pull, ih]
    simp only [Fin.val_zero, pow_zero, one_mul, Fin.removeNth_zero, map_sum, map_smul,
      Fin.val_succ, pow_succ, mul_neg_one, neg_mul, neg_smul, sum_neg_distrib, sub_eq_add_neg]
    congr 2
    apply sum_congr rfl
    intro i _
    rw [word_cons, tail_skip]
    simp [Fin.tail, Fin.removeNth]

private theorem expect_head {k : ℕ} (x : Fin (k + 2) → Op n) :
    expectation x = ∑ i : Fin (k+1),
      (-1 : ℝ)^i.val * contraction (x 0) (Fin.tail x i) *
        expectation (i.removeNth (Fin.tail x)) := by
  unfold expectation
  rw [word_cons]
  cases e : x 0 with
  | create p => simp [Op.operator, vacuum, ket_inner, create_apply, contraction]
  | annihilate p =>
    simp only [Op.operator, annihilate_word, inner_sum, real_inner_smul_right]

/-- A matching pairs the first remaining position with one of the later positions.
Removing those two positions leaves a matching on the ordered complement. -/
def Pairing : ℕ → Type
  | 0 => Unit
  | 1 => Empty
  | k+2 => Fin (k+1) × Pairing k

instance pairingFintype : (k : ℕ) → Fintype (Pairing k)
  | 0 => inferInstanceAs (Fintype Unit)
  | 1 => inferInstanceAs (Fintype Empty)
  | k+2 => @instFintypeProd _ _ inferInstance (pairingFintype k)

/-- The partner at tail index j crosses j intervening operators. -/
def pairingWeight : {m : ℕ} → Pairing m → (Fin m → Op n) → ℝ
  | 0, _, _ => 1
  | 1, M, _ => nomatch M
  | _+2, (j, M), x => (-1 : ℝ)^j.val * contraction (x 0) (Fin.tail x j) *
      pairingWeight M (j.removeNth (Fin.tail x))

private theorem expect_empty (x : Fin 0 → Op n) : expectation x = 1 := by
  change inner ℝ (ket ∅) (ket ∅ : Fock n) = 1
  rw [ket_inner, ket_apply, ite_eq_left rfl]

/-- Vacuum Wick theorem, with the complete set of positional matchings as summation domain. -/
theorem wick : {m : ℕ} → (x : Fin m → Op n) →
    expectation x = ∑ M : Pairing m, pairingWeight M x
  | 0, x => by
    rw [expect_empty]
    change (1 : ℝ) = ∑ _ : Unit, 1
    simp
  | 1, x => by
    have h : IsEmpty (Pairing 1) := inferInstanceAs (IsEmpty Empty)
    rw [Finset.sum_of_isEmpty]
    unfold expectation
    rw [word_cons]
    cases x 0 with
    | create p => simp [Op.operator, vacuum, ket_inner, create_apply]
    | annihilate p => simp [Op.operator, word, annihilate_vacuum]
  | k+2, x => by
    rw [expect_head]
    change _ = ∑ M : Fin (k+1) × Pairing k, _
    rw [Fintype.sum_prod_type]
    apply sum_congr rfl
    intro j _
    rw [wick (j.removeNth (Fin.tail x)), mul_sum]
    rfl

private theorem noOddPairing (k : ℕ) : IsEmpty (Pairing (2*k+1)) := by
  induction k with
  | zero => exact inferInstanceAs (IsEmpty Empty)
  | succ k ih =>
    rw [show 2*(k+1)+1 = (2*k+1)+2 by omega]
    exact ⟨fun M => ih.false M.2⟩

/-- Odd words have zero vacuum expectation. -/
theorem wick_odd (k : ℕ) (x : Fin (2 * k + 1) → Op n) : expectation x = 0 := by
  let := noOddPairing k
  rw [wick, Finset.sum_of_isEmpty]

/-- Two-symbol Wick contraction. -/
theorem wick_two (a b : Op n) : expectation ![a,b] = contraction a b := by
  rw [expect_head]
  simp [expect_empty, Fin.tail]

/-- Four-symbol Wick expansion with fermionic signs. -/
theorem wick_four (p q r s : Fin n) :
    expectation ![Op.annihilate p, .annihilate q, .create r, .create s] =
      delta p s * delta q r - delta p r * delta q s := by
  rw [expect_head]
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_one]
  change 1 * 0 * _ + ((-1 : ℝ)^1 * delta p r * expectation ![.annihilate q, .create s] +
    (-1 : ℝ)^2 * delta p s * expectation ![.annihilate q, .create r]) = _
  rw [wick_two, wick_two]
  simp [contraction]
  ring

/-- Creation product in the given orbital order (rightmost operator acts first). -/
def determinant {k : ℕ} (A : Fin k → Fin n) : Fock n := word (Op.create ∘ A) vacuum

private theorem determinant_cons {k : ℕ} (A : Fin (k + 1) → Fin n) :
    determinant A = create (A 0) (determinant (Fin.tail A)) := rfl

private theorem determinant_increasing {k : ℕ} (A : Fin k → Fin n) (ha : StrictMono A) :
    determinant A = ket (univ.image A) := by
  induction k with
  | zero => simp [determinant, word, vacuum]
  | succ k ih =>
    let S := univ.image (Fin.tail A)
    have later {q : Fin n} (hq : q ∈ S) : A 0 < q := by
      obtain ⟨i, _, rfl⟩ := mem_image.mp hq
      exact ha (Fin.succ_pos i)
    have h0 : A 0 ∉ S := fun h => (later h).false
    have hs : signAt (A 0) S = 1 := by
      have e : S.filter (· < A 0) = ∅ := filter_eq_empty_iff.mpr fun q h => (later h).not_gt
      simp [signAt, e]
    have hi : univ.image A = insert (A 0) S := by
      ext q
      simp [S, Fin.exists_fin_succ, Fin.tail, eq_comm]
    rw [determinant_cons, ih (Fin.tail A) (ha.comp Fin.strictMono_succ), create_ket, hi]
    change (if A 0 ∈ S then 0 else signAt (A 0) S • ket (insert (A 0) S)) = _
    simp [h0, hs]

/-- Determinant built by ordered creation operators. -/
theorem ordered_determinant (S : Finset (Fin n)) :
    determinant (S.orderEmbOfFin rfl) = ket S := by
  rw [determinant_increasing _ (S.orderEmbOfFin rfl).strictMono, image_orderEmbOfFin_univ]

private theorem annihilate_det (p : Fin n) {k : ℕ} (A : Fin (k + 1) → Fin n) :
    annihilate p (determinant A) = ∑ j : Fin (k+1),
      ((-1 : ℝ)^j.val * delta p (A j)) • determinant (j.removeNth A) :=
  annihilate_word p (Op.create ∘ A)

private theorem det_inner {k : ℕ} (A B : Fin k → Fin n) :
    inner ℝ (determinant A) (determinant B) = (Matrix.of fun i j => delta (A i) (B j)).det := by
  induction k with
  | zero =>
    rw [Matrix.det_isEmpty]
    exact expect_empty (Op.create ∘ A)
  | succ k ih =>
    rw [determinant_cons A, create_adjoint, annihilate_det, inner_sum, Matrix.det_succ_row_zero]
    apply sum_congr rfl
    intro j _
    rw [real_inner_smul_right, ih]
    rfl

/-- Single-particle basis for orbital coordinates. -/
abbrev orbitalBasis (n : ℕ) := EuclideanSpace.basisFun (Fin n) ℝ

/-- Overlap formula for determinants. -/
theorem determinant_overlap {k : ℕ} (A B : Fin k → Fin n) :
    inner ℝ (determinant A) (determinant B) = SlaterCondonRules.overlap A B := by
  rw [det_inner, SlaterCondonRules.overlap_eq_amplitude (orbitalBasis n).orthonormal]
  unfold Chemlib.QuantumChemistry.SlaterDeterminant.amplitude
  simp only [Function.comp_apply, orthonormal_iff_ite.mp (orbitalBasis n).orthonormal, delta]

private theorem outside_sector {k : ℕ} (A : Fin k → Fin n) (S : Finset (Fin n))
    (h : S.card ≠ k) : determinant A S = 0 := by
  induction k generalizing S with
  | zero =>
    have he : ∅ ≠ S := fun e => h (by simp [← e])
    simp [determinant, word, vacuum, ket_apply, he]
  | succ k ih =>
    rw [determinant_cons, create_apply]
    split_ifs with hp
    · rw [ih (Fin.tail A) (S.erase (A 0)) (by
        have := card_erase_add_one hp
        omega), mul_zero]
    · rfl

/-- The degree-k component is the upstream exterior product in its orthonormal
occupation coordinates, extended by zero to the other particle sectors. -/
theorem determinant_exterior_sector {k : ℕ} (A : Fin k → Fin n) (S : Finset (Fin n)) :
    determinant A S = if h : S.card = k then
      Chemlib.QuantumChemistry.SlaterDeterminant.occupationVector (orbitalBasis n)
        (Chemlib.QuantumChemistry.SlaterDeterminant.slater ℝ
          (orbitalBasis n ∘ A)) ⟨S,h⟩ else 0 := by
  split_ifs with h
  · subst k
    rw [← ket_inner S, ← ordered_determinant S, det_inner,
      Chemlib.QuantumChemistry.SlaterDeterminant.occupation_coefficient_eq_det]
    simp only [Chemlib.QuantumChemistry.SlaterDeterminant.amplitude,
      Chemlib.QuantumChemistry.SlaterDeterminant.occupiedBasis, Function.comp_apply,
      orthonormal_iff_ite.mp (orbitalBasis n).orthonormal, delta]
    rfl
  · exact outside_sector A S h

/-- Permuting occupied orbitals contributes the permutation sign. -/
theorem determinant_permutation {k : ℕ} (A : Fin k → Fin n) (s : Equiv.Perm (Fin k)) :
    determinant (A ∘ s) = SlaterCondonRules.phase s • determinant A := by
  let d := determinant (A ∘ s) - SlaterCondonRules.phase s • determinant A
  have h (B : Fin k → Fin n) : inner ℝ d (determinant B) = 0 := by
    simp only [d, inner_sub_left, real_inner_smul_left, determinant_overlap,
      SlaterCondonRules.overlap_electron_permutation (orbitalBasis n).orthonormal, sub_self]
  have hz : inner ℝ d d = 0 := by
    change inner ℝ d (determinant (A ∘ s) - SlaterCondonRules.phase s • determinant A) = 0
    rw [inner_sub_right, real_inner_smul_right, h, h]
    ring
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hz)

private theorem create_swap (p q : Fin n) (v : Fock n) :
    create p (create q v) = -create q (create p v) := by
  exact eq_neg_of_add_eq_zero_left (LinearMap.congr_fun (car_create p q) v)

private theorem replace_cons (u v a : Fin n) (w : Fock n) :
    create u (annihilate v (create a w)) =
      delta v a • create u w + create a (create u (annihilate v w)) := by
  have h := pull v (.create a) w
  change annihilate v (create a w) = delta v a • w - create a (annihilate v w) at h
  rw [h, map_sub, map_smul, create_swap]
  simp

private theorem replace_det (u v : Fin n) {k : ℕ} (A : Fin k → Fin n) :
    create u (annihilate v (determinant A)) =
      ∑ i, delta v (A i) • determinant (Function.update A i u) := by
  induction k with
  | zero => simp [determinant, word, annihilate_vacuum]
  | succ k ih =>
    rw [Fin.sum_univ_succ, determinant_cons, replace_cons, ih, map_sum]
    congr 1
    apply sum_congr rfl
    intro j _
    rw [map_smul, determinant_cons, Fin.tail_update_succ,
      Function.update_of_ne (Fin.succ_ne_zero j).symm]
    rfl

private theorem one_element {k : ℕ} (A B : Fin k → Fin n) (p q : Fin n) :
    inner ℝ (determinant A) (create p (annihilate q (determinant B))) =
      ∑ i, delta p (A i) * SlaterCondonRules.overlap (Function.update A i q) B := by
  rw [← annihilate_adjoint, ← create_adjoint, replace_det, sum_inner]
  simp only [real_inner_smul_left, determinant_overlap]

/-- Removing two particles suppresses the same-slot term that occurs in a product of
two one-body substitutions. -/
private theorem replace_two (p q r s : Fin n) (w : Fock n) :
    create r (create s (annihilate q (annihilate p w))) =
    create s (annihilate q (create r (annihilate p w))) - delta q r • create s
      (annihilate p w) := by
  have h := pull q (.create r) (annihilate p w)
  change annihilate q (create r _) = delta q r • _ - create r _ at h
  rw [h, map_sub, map_smul]
  rw [create_swap r s]
  abel

private theorem two_element {k : ℕ} (A B : Fin k → Fin n) (p q r s : Fin n) :
    inner ℝ (determinant A) (create p (create q (annihilate s (annihilate r (determinant B))))) =
    ∑ i, ∑ j, if i = j then 0 else delta p (A i) * delta q (A j) *
      SlaterCondonRules.overlap (Function.update (Function.update A i r) j s) B := by
  rw [← annihilate_adjoint, ← annihilate_adjoint, ← create_adjoint, ← create_adjoint, replace_two,
    replace_det, map_sum, map_sum, inner_sub_left, real_inner_smul_left, sum_inner]
  simp only [map_smul, replace_det, sum_inner, real_inner_smul_left, determinant_overlap, mul_sum,
    ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  have row (j : Fin k) :
      delta p (A i) * (delta q (Function.update A i r j) *
        SlaterCondonRules.overlap (Function.update (Function.update A i r) j s) B) =
      (if i = j then 0 else delta p (A i) * delta q (A j) *
        SlaterCondonRules.overlap (Function.update (Function.update A i r) j s) B) +
      (if j = i then delta q r * (delta p (A i) *
        SlaterCondonRules.overlap (Function.update A i s) B) else 0) := by
    by_cases h : j = i
    · subst j; simp [mul_left_comm]
    · simp [h, Ne.symm h, Function.update_of_ne, mul_assoc]
  simp_rw [row, sum_add_distrib]
  simp

/-- Second-quantized one-body operator. -/
def oneBodyOp (h : Fin n → Fin n → ℝ) : Operator n :=
  ∑ p, ∑ q, h p q • (create p * annihilate q)

/-- Second-quantized two-body operator. -/
def twoBodyOp (g : Fin n → Fin n → Fin n → Fin n → ℝ) : Operator n :=
  (1 / 2 : ℝ) • ∑ p, ∑ q, ∑ r, ∑ s, g p q r s • (create p * create q * annihilate s * annihilate r)

private theorem spectators_update {k : ℕ} (A Y : Fin k → Fin n) (D : Finset (Fin k))
    (i : Fin k) (hi : i ∉ D) (q : Fin n) :
    SlaterCondonRules.spectators (Function.update A i q) Y D =
      delta q (Y i) * SlaterCondonRules.spectators A Y (insert i D) := by
  unfold SlaterCondonRules.spectators
  have he : (insert i D)ᶜ = Dᶜ.erase i := by ext j; simp
  rw [he, ← mul_prod_erase Dᶜ _ (mem_compl.mpr hi), Function.update_self]
  congr 1
  apply prod_congr rfl
  intro j hj
  rw [Function.update_of_ne (ne_of_mem_erase hj)]

private theorem overlap_update {k : ℕ} (A B : Fin k → Fin n) (i : Fin k) (q : Fin n) :
    SlaterCondonRules.overlap (Function.update A i q) B = ∑ t : Equiv.Perm (Fin k),
      SlaterCondonRules.phase t * (delta q (B (t i)) * SlaterCondonRules.spectators A
        (B ∘ t) {i}) := by
  unfold SlaterCondonRules.overlap SlaterCondonRules.antisymmetrize
  simp [spectators_update]

private theorem overlap_update_two {k : ℕ} (A B : Fin k → Fin n) {i j : Fin k} (hij : i ≠ j)
    (r s : Fin n) :
    SlaterCondonRules.overlap (Function.update (Function.update A i r) j s) B =
    ∑ t : Equiv.Perm (Fin k), SlaterCondonRules.phase t * (delta s (B (t j)) *
      (delta r (B (t i)) * SlaterCondonRules.spectators A (B ∘ t) {i,j})) := by
  rw [overlap_update]
  simp [spectators_update, hij]

private abbrev Channels (n : ℕ) := Fin n × Fin n
private abbrev PairChannels (n : ℕ) := Fin n × Fin n × Fin n × Fin n
private abbrev Slot (k : ℕ) := Fin k × Equiv.Perm (Fin k)
private abbrev PairSlot (k : ℕ) := Fin k × Fin k × Equiv.Perm (Fin k)

private def channel {k : ℕ} (A B : Fin k → Fin n) (x : Slot k) : Channels n :=
  (A x.1, B (x.2 x.1))

private def pairChannel {k : ℕ} (A B : Fin k → Fin n) (x : PairSlot k) : PairChannels n :=
  (A x.1, A x.2.1, B (x.2.2 x.1), B (x.2.2 x.2.1))

private def slotWeight {k : ℕ} (A B : Fin k → Fin n) (x : Slot k) : ℝ :=
  SlaterCondonRules.phase x.2 * SlaterCondonRules.spectators A (B ∘ x.2) {x.1}

private def pairWeight {k : ℕ} (A B : Fin k → Fin n) (x : PairSlot k) : ℝ :=
  if x.1 = x.2.1 then 0 else SlaterCondonRules.phase x.2.2 *
    SlaterCondonRules.spectators A (B ∘ x.2.2) {x.1, x.2.1}

private theorem channel_element {k : ℕ} (A B : Fin k → Fin n) (p q : Fin n) :
    inner ℝ (determinant A) (create p (annihilate q (determinant B))) =
    ∑ x : Slot k, if (p,q) = channel A B x then slotWeight A B x else 0 := by
  rw [one_element, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  rw [overlap_update, mul_sum]
  apply sum_congr rfl
  intro t _
  by_cases hp : p = A i <;> by_cases hq : q = B (t i) <;>
    simp [channel, slotWeight, delta, hp, hq]

private theorem pairChannel_element {k : ℕ} (A B : Fin k → Fin n) (p q r s : Fin n) :
    inner ℝ (determinant A) (create p (create q (annihilate s (annihilate r (determinant B))))) =
    ∑ x : PairSlot k, if (p,q,r,s) = pairChannel A B x then pairWeight A B x else 0 := by
  rw [two_element, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro j _
  by_cases e : i = j
  · simp [e, pairWeight]
  rw [ite_eq_right e, overlap_update_two A B e, mul_sum]
  apply sum_congr rfl
  intro t _
  by_cases hp : p = A i <;> by_cases hq : q = A j <;> by_cases hr : r = B (t i) <;>
    by_cases hs : s = B (t j) <;> simp [pairChannel, pairWeight, delta, e, hp, hq, hr, hs]

private theorem sum_channels {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    (f : α → ℝ) (label : β → α) (w : β → ℝ) :
    (∑ a, f a * ∑ b, if a = label b then w b else 0) = ∑ b, f (label b) * w b := by
  simp_rw [mul_sum]
  rw [sum_comm]
  simp [mul_ite]

/-- One-body matrix elements coincide with the antisymmetrized spectator kernel for
arbitrary orbital lists, including reordered and repeated orbitals. -/
theorem oneBody_matrix_element {k : ℕ} (h : Fin n → Fin n → ℝ) (A B : Fin k → Fin n) :
    inner ℝ (determinant A) (oneBodyOp h (determinant B)) = SlaterCondonRules.oneBody h A B := by
  let f (a : Channels n) := h a.1 a.2
  calc
    _ = ∑ a : Channels n, f a * ∑ x : Slot k,
          if a = channel A B x then slotWeight A B x else 0 := by
      simp only [oneBodyOp, LinearMap.sum_apply, LinearMap.smul_apply, mul_apply_eq_comp,
        inner_sum, real_inner_smul_right, channel_element, Fintype.sum_prod_type, f]
    _ = _ := by
      rw [sum_channels, Fintype.sum_prod_type, sum_comm]
      unfold SlaterCondonRules.oneBody SlaterCondonRules.antisymmetrize SlaterCondonRules.oneKernel
      simp [f, channel, slotWeight, mul_sum, mul_left_comm]

/-- The unrestricted two-electron sum counts each pair twice. Its factor of one half
is the same as in the Slater–Condon relative-permutation expansion. -/
theorem twoBody_matrix_element {k : ℕ} (g : Fin n → Fin n → Fin n → Fin n → ℝ)
    (A B : Fin k → Fin n) :
    inner ℝ (determinant A) (twoBodyOp g (determinant B)) = SlaterCondonRules.twoBody g A B := by
  let f (a : PairChannels n) := g a.1 a.2.1 a.2.2.1 a.2.2.2
  calc
    _ = (1/2 : ℝ) * ∑ a : PairChannels n, f a * ∑ x : PairSlot k,
          if a = pairChannel A B x then pairWeight A B x else 0 := by
      simp only [twoBodyOp, LinearMap.sum_apply, LinearMap.smul_apply, mul_apply_eq_comp,
        inner_sum, real_inner_smul_right, pairChannel_element, Fintype.sum_prod_type, f]
    _ = _ := by
      rw [sum_channels]
      unfold SlaterCondonRules.twoBody SlaterCondonRules.antisymmetrize SlaterCondonRules.twoKernel
      congr 1
      simp only [Fintype.sum_prod_type, f, pairChannel, pairWeight, Function.comp_apply, mul_sum]
      conv_lhs =>
        enter [2, i]
        rw [sum_comm]
      rw [sum_comm]
      apply sum_congr rfl
      intro t _
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j _
      by_cases e : i = j <;> simp [e, mul_left_comm]

end
end FormalChem.QuantumChemistry.SecondQuantization
