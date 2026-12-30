module

public import Chemlib.QuantumChemistry.SlaterDeterminant

/-!
# Slater–Condon rules for matrix elements between determinants

In an orthonormal spin-orbital basis the untouched electron slots contribute Kronecker
deltas. Antisymmetrizing leaves a sum over relative permutations. When occupations are
ordered for maximum coincidence, only permutations supported on the active slots survive.

Reference: A. Szabo and N. S. Ostlund, *Modern Quantum Chemistry* (1996), §2.3.

## Physical Scope
- Quantities use the units and types declared by this module.
- Positivity and regularity hypotheses mark its admissible regime.
- Equations follow the stated coordinates and constitutive conventions.
- Results cover the finite or asymptotic regime in their hypotheses.
- Behavior outside those hypotheses is not inferred by these results.
-/

@[expose] public section

namespace FormalChem.QuantumChemistry.SlaterCondonRules

noncomputable section

open Finset
open scoped BigOperators

variable {ι : Type*} [DecidableEq ι] {N : ℕ}

private abbrev Perm (N : ℕ) := Equiv.Perm (Fin N)

/-- Real sign of a slot permutation. -/
def phase (p : Equiv.Perm (Fin N)) : ℝ := ((p.sign : ℤ) : ℝ)

private theorem phase_mul (p q : Perm N) : phase (p * q) = phase p * phase q := by
  simp [phase]

private theorem phase_sq (p : Perm N) : phase p * phase p = 1 := by
  simp [phase, ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]

/-- Product of the orbital overlaps on all spectator slots. -/
def spectators (A B : Fin N → ι) (s : Finset (Fin N)) : ℝ :=
  ∏ j ∈ sᶜ, if A j = B j then (1 : ℝ) else 0

private theorem spectators_ite (A B : Fin N → ι) (s : Finset (Fin N)) :
    spectators A B s = if ∀ j ∉ s, A j = B j then 1 else 0 := by
  classical
  split_ifs with h
  · exact prod_eq_one fun j hj => ite_eq_left (h j (mem_compl.mp hj))
  · push Not at h
    obtain ⟨j, hj, he⟩ := h
    exact prod_eq_zero (mem_compl.mpr hj) (ite_eq_right he)

/-- Antisymmetrization in the relative permutation of the two orbital lists. -/
def antisymmetrize (K : (Fin N → ι) → (Fin N → ι) → ℝ) (A B : Fin N → ι) : ℝ :=
  ∑ p : Equiv.Perm (Fin N), phase p * K A (B ∘ p)

/-- Normalized determinant overlap in relative-permutation form. -/
def overlap (A B : Fin N → ι) : ℝ := antisymmetrize (fun X Y => spectators X Y ∅) A B

/-- One-electron matrix element between unantisymmetrized product states. -/
def oneKernel (h : ι → ι → ℝ) (A B : Fin N → ι) : ℝ :=
  ∑ k, h (A k) (B k) * spectators A B {k}

/-- Ordered pair sum between product states, before the pair-counting factor. -/
def twoKernel (g : ι → ι → ι → ι → ℝ) (A B : Fin N → ι) : ℝ :=
  ∑ k, ∑ l, if k = l then 0 else g (A k) (A l) (B k) (B l) * spectators A B {k, l}

/-- Matrix element of the sum of one-electron operators. -/
def oneBody (h : ι → ι → ℝ) (A B : Fin N → ι) : ℝ := antisymmetrize (oneKernel h) A B

/-- Matrix element of the pair interaction, counting each unordered pair once. -/
def twoBody (g : ι → ι → ι → ι → ℝ) (A B : Fin N → ι) : ℝ :=
  (1 / 2) * antisymmetrize (twoKernel g) A B

/-- Electronic Hamiltonian with arbitrary one- and two-electron integrals. -/
def hamiltonian (h : ι → ι → ℝ) (g : ι → ι → ι → ι → ℝ) (A B : Fin N → ι) : ℝ :=
  oneBody h A B + twoBody g A B

/-- Direct minus exchange in physicists' notation. -/
def antisymIntegral (g : ι → ι → ι → ι → ℝ) (p q r s : ι) : ℝ :=
  g p q r s - g p q s r

/-- Symmetry of a two-electron integral under exchange of the two particles. -/
def PairSymmetric (g : ι → ι → ι → ι → ℝ) : Prop := ∀ p q r s, g p q r s = g q p s r

/-- Every shared orbital occupies the same slot, and exactly the slots in D are replaced. -/
def Aligned (A B : Fin N → ι) (D : Finset (Fin N)) : Prop :=
  ∀ i j, A i = B j ↔ i = j ∧ i ∉ D

/-- The relative-permutation overlap is the amplitude of the prerequisite Slater state. -/
theorem overlap_eq_amplitude {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {v : ι → E} (hv : Orthonormal ℝ v) (A B : Fin N → ι) :
    overlap A B = Chemlib.QuantumChemistry.SlaterDeterminant.amplitude ℝ (v ∘ A) (v ∘ B) := by
  unfold Chemlib.QuantumChemistry.SlaterDeterminant.amplitude
  rw [← Matrix.det_transpose, Matrix.det_apply]
  simp [overlap, antisymmetrize, spectators, phase, Units.smul_def, zsmul_eq_mul,
    Matrix.transpose_apply, orthonormal_iff_ite.mp hv]

/-- The permutation sum computes the Hilbert inner product of the two exterior Slater states. -/
theorem overlap_eq_slater_inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ E) {v : ι → E} (hv : Orthonormal ℝ v)
    (A B : Fin N → ι) :
    overlap A B = inner ℝ (Chemlib.QuantumChemistry.SlaterDeterminant.occupationVector b
      (Chemlib.QuantumChemistry.SlaterDeterminant.slater ℝ (v ∘ A)))
      (Chemlib.QuantumChemistry.SlaterDeterminant.occupationVector b
        (Chemlib.QuantumChemistry.SlaterDeterminant.slater ℝ (v ∘ B))) := by
  rw [Chemlib.QuantumChemistry.SlaterDeterminant.overlap_eq_det, overlap_eq_amplitude hv]

omit [DecidableEq ι] in
private theorem antisym_right (K : (Fin N → ι) → (Fin N → ι) → ℝ) (A B : Fin N → ι)
    (t : Perm N) : antisymmetrize K A (B ∘ t) = phase t * antisymmetrize K A B := by
  unfold antisymmetrize
  rw [mul_sum, ← Equiv.sum_comp (Equiv.mulLeft t) (fun p :
    Perm N => phase t * (phase p * K A (B ∘ p)))]
  apply sum_congr rfl
  intro p _
  change phase p * _ = phase t * (phase (t * p) * _)
  rw [phase_mul]
  change phase p * K A (B ∘ ⇑(t * p : Perm N)) =
    phase t * (phase t * phase p * K A (B ∘ ⇑(t * p : Perm N)))
  linear_combination -(phase p * K A (B ∘ ⇑(t * p : Perm N))) * (phase_sq t)

omit [DecidableEq ι] in
private theorem antisym_covariant (K : (Fin N → ι) → (Fin N → ι) → ℝ)
    (hinv : ∀ (A B : Fin N → ι) (s : Perm N), K (A ∘ s) (B ∘ s) = K A B)
    (A B : Fin N → ι) (s t : Perm N) :
    antisymmetrize K (A ∘ s) (B ∘ t) = phase s * phase t * antisymmetrize K A B := by
  rw [antisym_right]
  have hs : antisymmetrize K (A ∘ s) B = antisymmetrize K A (B ∘ s.symm) := by
    unfold antisymmetrize
    rw [← Equiv.sum_comp (Equiv.mulLeft s) (fun p : Perm N => phase p * K A ((B ∘ s.symm) ∘ p))]
    -- Simultaneous relabelling conjugates the relative permutation.
    rw [← Equiv.sum_comp (Equiv.mulRight s) (fun p : Perm N => phase p * K (A ∘ s) (B ∘ p))]
    apply sum_congr rfl
    intro p _
    change phase (p * s) * K (A ∘ s) ((B ∘ p) ∘ s) =
      phase (s * p) * K A (fun i => B (s.symm (s (p i))))
    rw [hinv, phase_mul, phase_mul, mul_comm (phase p)]
    simp [Function.comp_def]
  rw [hs, antisym_right]
  simp [phase, mul_left_comm, mul_assoc]

private theorem spectators_map (A B : Fin N → ι) (p : Perm N) (s : Finset (Fin N)) :
    spectators (A ∘ p) (B ∘ p) s = spectators A B (s.map p.toEmbedding) := by
  classical
  rw [spectators_ite, spectators_ite]
  congr 1
  apply propext
  constructor
  · intro h j hj
    simpa using h (p.symm j) (fun hm => hj (mem_map.mpr ⟨_, hm, p.apply_symm_apply j⟩))
  · intro h i hi
    exact h (p i) (by simpa using hi)

private theorem oneKernel_invariant (h : ι → ι → ℝ) (A B : Fin N → ι) (p : Perm N) :
    oneKernel h (A ∘ p) (B ∘ p) = oneKernel h A B := by
  unfold oneKernel
  simp only [spectators_map, map_singleton, Equiv.coe_toEmbedding, Function.comp_apply]
  exact Equiv.sum_comp p (fun k => h (A k) (B k) * spectators A B {k})

private theorem twoKernel_invariant (g : ι → ι → ι → ι → ℝ) (A B : Fin N → ι) (p : Perm N) :
    twoKernel g (A ∘ p) (B ∘ p) = twoKernel g A B := by
  unfold twoKernel
  rw [← Equiv.sum_comp p (fun k => ∑ l, if k = l then 0 else
    g (A k) (A l) (B k) (B l) * spectators A B {k, l})]
  apply sum_congr rfl
  intro k _
  rw [← Equiv.sum_comp p (fun l => if p k = l then 0 else
    g (A (p k)) (A l) (B (p k)) (B l) * spectators A B {p k, l})]
  simp [spectators_map]

/-- Independent reorderings of bra and ket multiply the matrix element by their signs. -/
theorem hamiltonian_permutation (h : ι → ι → ℝ) (g : ι → ι → ι → ι → ℝ)
    (A B : Fin N → ι) (s t : Equiv.Perm (Fin N)) :
    hamiltonian h g (A ∘ s) (B ∘ t) = phase s * phase t * hamiltonian h g A B := by
  unfold hamiltonian oneBody twoBody
  rw [antisym_covariant _ (oneKernel_invariant h), antisym_covariant _ (twoKernel_invariant g)]
  ring

/-- Electron exchange on the determinant overlap in the sign convention of the Slater amplitude. -/
theorem overlap_electron_permutation {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {v : ι → E} (hv : Orthonormal ℝ v) (A B : Fin N → ι) (s : Equiv.Perm (Fin N)) :
    overlap (A ∘ s) B = phase s * overlap A B := by
  rw [overlap_eq_amplitude hv, overlap_eq_amplitude hv]
  simpa only [phase, Units.smul_def, zsmul_eq_mul, Function.comp_def] using
    Chemlib.QuantumChemistry.SlaterDeterminant.electron_permutation (𝕜 := ℝ) (v ∘ A) (v ∘ B) s

/-- Antisymmetrizing both normalized product states gives the single relative-permutation sum. -/
theorem overlap_double_expansion (A B : Fin N → ι) :
    (∑ s : Equiv.Perm (Fin N), ∑ t : Equiv.Perm (Fin N), phase s * phase t *
      spectators (A ∘ s) (B ∘ t) ∅) / N.factorial = overlap A B := by
  have hinv (X Y : Fin N → ι) (s : Perm N) :
      spectators (X ∘ s) (Y ∘ s) ∅ = spectators X Y ∅ := by simp [spectators_map]
  have row (s : Perm N) : (∑ t : Perm N, phase s * phase t * spectators (A ∘ s) (B ∘ t) ∅) =
      overlap A B := by
    simp_rw [mul_assoc]
    rw [← mul_sum]
    change phase s * overlap (A ∘ s) B = _
    have hc := antisym_covariant (fun X Y => spectators X Y ∅) hinv A B s 1
    change overlap (A ∘ s) (B ∘ ⇑(1 : Perm N)) = phase s * phase 1 * overlap A B at hc
    simp only [Equiv.Perm.coe_one, Function.comp_id] at hc
    rw [hc, show phase (1 : Perm N) = 1 by simp [phase], mul_one, ← mul_assoc, phase_sq, one_mul]
  simp_rw [row]
  simp [Fintype.card_perm, nsmul_eq_mul, Nat.factorial_ne_zero]

private theorem fixed_one (p : Perm N) (k : Fin N) (hf : ∀ j, j ≠ k → p j = j) : p = 1 := by
  apply Equiv.Perm.ext
  intro j
  change p j = j
  by_cases hj : j = k
  · subst j
    by_contra hn
    exact hn (p.injective (hf (p k) hn))
  · exact hf j hj

private theorem fixed_two (p : Perm N) (k l : Fin N) (hkl : k ≠ l)
    (hf : ∀ j, j ≠ k → j ≠ l → p j = j) : p = 1 ∨ p = Equiv.swap k l := by
  by_cases hk : p k = k
  · left
    apply fixed_one p l
    intro j hj
    by_cases he : j = k
    · simpa [he] using hk
    · exact hf j he hj
  · right
    have hpk : p k = l := by
      by_contra hn
      exact hk (p.injective (hf (p k) hk hn))
    have hpl : p l = k := by
      by_contra hn
      have hnl : p l ≠ l := fun he => hkl (p.injective (hpk.trans he.symm))
      exact hnl (p.injective (hf (p l) hn hnl))
    apply Equiv.Perm.ext
    intro j
    by_cases hj : j = k
    · simpa [hj] using hpk
    by_cases hj' : j = l
    · simpa [hj'] using hpl
    rw [Equiv.swap_apply_of_ne_of_ne hj hj']
    exact hf j hj hj'

private theorem aligned_spectators {A B : Fin N → ι} {D : Finset (Fin N)}
    (hab : Aligned A B D) (p : Perm N) (s : Finset (Fin N)) :
    spectators A (B ∘ p) s = if D ⊆ s ∧ (∀ i ∉ s, p i = i) then 1 else 0 := by
  classical
  rw [spectators_ite]
  congr 1
  apply propext
  constructor
  · intro h
    exact ⟨fun i hi => by_contra fun hs => ((hab i (p i)).mp (h i hs)).2 hi,
      fun i hi => ((hab i (p i)).mp (h i hi)).1.symm⟩
  · rintro ⟨hd, hf⟩ i hi
    exact (hab i (p i)).mpr ⟨(hf i hi).symm, fun hm => hi (hd hm)⟩

private def contraction (A B : Fin N → ι) (s : Finset (Fin N)) (f : Perm N → ℝ) : ℝ :=
  ∑ p, phase p * (f p * spectators A (B ∘ p) s)

private theorem contract_one {A B : Fin N → ι} {D : Finset (Fin N)} (hab : Aligned A B D)
    (k : Fin N) (f : Perm N → ℝ) :
    contraction A B {k} f = if D ⊆ {k} then f 1 else 0 := by
  classical
  unfold contraction
  simp_rw [aligned_spectators hab]
  by_cases hd : D ⊆ {k}
  · rw [sum_eq_single (1 : Perm N)]
    · simp [hd, phase]
    · intro p _ hp
      have hn : ¬∀ i ∉ ({k} : Finset _), p i = i := fun hf =>
        hp (fixed_one p k (by simpa using hf))
      simp only [hn, and_false, ite_false, mul_zero]
    · simp
  · simp [hd]

private theorem contract_two {A B : Fin N → ι} {D : Finset (Fin N)} (hab : Aligned A B D)
    (k l : Fin N) (hkl : k ≠ l) (f : Perm N → ℝ) :
    contraction A B {k, l} f = if D ⊆ {k, l} then f 1 - f (Equiv.swap k l) else 0 := by
  classical
  unfold contraction
  simp_rw [aligned_spectators hab]
  by_cases hd : D ⊆ {k, l}
  · rw [← sum_subset (subset_univ ({1, Equiv.swap k l} : Finset (Perm N)))]
    · have hne : (1 : Perm N) ≠ Equiv.swap k l := fun he =>
        hkl (by simpa using congrArg (fun p : Perm N => p k) he)
      simp only [sum_pair hne, hd, true_and, ite_true]
      simp only [phase, Equiv.Perm.sign_one, Units.val_one, Int.cast_one, mem_insert,
        mem_singleton, not_or, Equiv.Perm.coe_one, id_eq, implies_true, ↓reduceIte, mul_one,
        one_mul, Equiv.Perm.sign_swap hkl, Units.val_neg, Int.reduceNeg, Int.cast_neg, and_imp,
        mul_ite, mul_zero, neg_mul, sub_eq_add_neg, add_right_inj, ite_eq_left_iff, not_forall,
        zero_eq_neg, forall_exists_index]
      intro i hik hil hn
      exact (hn (Equiv.swap_apply_of_ne_of_ne hik hil)).elim
    · intro p _ hp
      have hn : ¬∀ i ∉ ({k, l} : Finset _), p i = i := by
        intro hf
        apply hp
        simpa using fixed_two p k l hkl (fun j hj hl => hf j (by simp [hj, hl]))
      simp only [hn, and_false, ite_false, mul_zero]
  · simp [hd]

private theorem one_slots (h : ι → ι → ℝ) (A B : Fin N → ι) :
    oneBody h A B = ∑ k, contraction A B {k} (fun p => h (A k) (B (p k))) := by
  unfold oneBody antisymmetrize oneKernel contraction
  simp_rw [mul_sum]
  exact sum_comm

private theorem two_slots (g : ι → ι → ι → ι → ℝ) (A B : Fin N → ι) :
    twoBody g A B = (1 / 2) * ∑ k, ∑ l, if k = l then 0 else
      contraction A B {k, l} (fun p => g (A k) (A l) (B (p k)) (B (p l))) := by
  unfold twoBody antisymmetrize twoKernel contraction
  congr 1
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  rw [sum_comm]
  apply sum_congr rfl
  intro l _
  by_cases he : k = l <;> simp [he]

private theorem aligned_one {A B : Fin N → ι} {D : Finset (Fin N)} (hab : Aligned A B D)
    (h : ι → ι → ℝ) : oneBody h A B = ∑ k, if D ⊆ {k} then h (A k) (B k) else 0 := by
  simp [one_slots, contract_one hab]

private theorem aligned_two {A B : Fin N → ι} {D : Finset (Fin N)} (hab : Aligned A B D)
    (g : ι → ι → ι → ι → ℝ) : twoBody g A B = (1 / 2) * ∑ k, ∑ l,
      if k ≠ l ∧ D ⊆ {k, l} then antisymIntegral g (A k) (A l) (B k) (B l) else 0 := by
  rw [two_slots]
  congr 1
  apply sum_congr rfl
  intro k _
  apply sum_congr rfl
  intro l _
  by_cases he : k = l
  · simp [he]
  · simp [he, contract_two hab k l he, antisymIntegral]

/-- Rule 0. The diagonal one-electron matrix element is the sum of occupied diagonal integrals. -/
theorem diagonal_oneBody (h : ι → ι → ℝ) {A : Fin N → ι} (ha : Function.Injective A) :
    oneBody h A A = ∑ k, h (A k) (A k) := by
  have hab : Aligned A A ∅ := fun i j => by simp [ha.eq_iff]
  simp [aligned_one hab]

/-- Rule 0. The diagonal pair energy is half the sum of occupied direct-minus-exchange integrals.
The diagonal terms in the unrestricted sum vanish individually. -/
theorem diagonal_twoBody (g : ι → ι → ι → ι → ℝ) {A : Fin N → ι} (ha : Function.Injective A) :
    twoBody g A A = (1 / 2) * ∑ k, ∑ l, antisymIntegral g (A k) (A l) (A k) (A l) := by
  have hab : Aligned A A ∅ := fun i j => by simp [ha.eq_iff]
  rw [aligned_two hab]
  congr 1
  apply sum_congr rfl
  intro k _
  apply sum_congr rfl
  intro l _
  by_cases he : k = l <;> simp [he, antisymIntegral]

/-- The equivalent diagonal pair formula restricted to distinct electron slots. -/
theorem diagonal_twoBody_distinct (g : ι → ι → ι → ι → ℝ) {A : Fin N → ι}
    (ha : Function.Injective A) :
    twoBody g A A = (1 / 2) * ∑ k, ∑ l ∈ univ.erase k,
      (g (A k) (A l) (A k) (A l) - g (A k) (A l) (A l) (A k)) := by
  rw [diagonal_twoBody g ha]
  congr 1
  apply sum_congr rfl
  intro k _
  simp [antisymIntegral]

/-- The electronic Hartree–Fock energy of the occupied determinant. -/
theorem diagonal_hamiltonian (h : ι → ι → ℝ) (g : ι → ι → ι → ι → ℝ)
    {A : Fin N → ι} (ha : Function.Injective A) :
    hamiltonian h g A A = (∑ k, h (A k) (A k)) +
      (1 / 2) * ∑ k, ∑ l, antisymIntegral g (A k) (A l) (A k) (A l) := by
  rw [hamiltonian, diagonal_oneBody h ha, diagonal_twoBody g ha]

omit [DecidableEq ι] in
/-- Distinct occupations with a single substitution are already in maximum coincidence. -/
theorem aligned_single {A B : Fin N → ι} (ha : Function.Injective A) (hb : Function.Injective B)
    (m : Fin N) (hm : A m ≠ B m) (hs : ∀ i, i ≠ m → A i = B i) : Aligned A B {m} := by
  intro i j
  constructor
  · intro he
    by_cases hi : i = m
    · subst i
      by_cases hj : j = m
      · exact (hm (hj ▸ he)).elim
      · exact (hj (ha (he.trans (hs j hj).symm)).symm).elim
    · exact ⟨hb ((hs i hi).symm.trans he), by simpa using hi⟩
  · rintro ⟨rfl, hi⟩
    exact hs i (by simpa using hi)

/-- Rule 1. A single substitution selects the off-diagonal one-electron integral. -/
theorem single_oneBody (h : ι → ι → ℝ) {A B : Fin N → ι} {m : Fin N}
    (hab : Aligned A B {m}) : oneBody h A B = h (A m) (B m) := by
  simp [aligned_one hab]

omit [DecidableEq ι] in
private theorem integral_symm {g : ι → ι → ι → ι → ℝ} (hg : PairSymmetric g) (p q r s : ι) :
    antisymIntegral g q p s r = antisymIntegral g p q r s := by
  unfold antisymIntegral
  rw [hg q p s r, hg q p r s]

/-- Rule 1. Each common occupied orbital contributes one direct-minus-exchange term. -/
theorem single_twoBody {g : ι → ι → ι → ι → ℝ} (hg : PairSymmetric g)
    {A B : Fin N → ι} {m : Fin N} (hab : Aligned A B {m}) :
    twoBody g A B = ∑ j, antisymIntegral g (A m) (A j) (B m) (A j) := by
  let f (j : Fin N) := antisymIntegral g (A m) (A j) (B m) (A j)
  have fm : f m = 0 := sub_eq_zero.mpr (hg _ _ _ _)
  have shared (i : Fin N) (hi : i ≠ m) : A i = B i := (hab i i).mpr ⟨rfl, by simpa using hi⟩
  have term (k l : Fin N) :
      (if k ≠ l ∧ ({m} : Finset _) ⊆ {k, l} then antisymIntegral g (A k) (A l) (B k) (B l)
        else 0) = (if k = m then f l else 0) + (if l = m then f k else 0) := by
    by_cases hk : k = m <;> by_cases hl : l = m
    · simp [hk, hl, fm]
    · subst k
      simp [hl, Ne.symm hl, f, ← shared l hl]
    · subst l
      simp [hk, f, ← shared k hk, integral_symm hg (A m) (A k) (B m) (A k)]
    · simp [hk, hl, Ne.symm hk, Ne.symm hl]
  rw [aligned_two hab]
  simp_rw [term, sum_add_distrib]
  simp [sum_ite_irrel, f]
  ring

/-- The same single-substitution pair sum runs over just the unchanged occupied slots. -/
theorem single_twoBody_common {g : ι → ι → ι → ι → ℝ} (hg : PairSymmetric g)
    {A B : Fin N → ι} {m : Fin N} (hab : Aligned A B {m}) :
    twoBody g A B = ∑ j ∈ univ.erase m,
      (g (A m) (A j) (B m) (A j) - g (A m) (A j) (A j) (B m)) := by
  rw [single_twoBody hg hab]
  have hm : antisymIntegral g (A m) (A m) (B m) (A m) = 0 := sub_eq_zero.mpr (hg _ _ _ _)
  change _ = ∑ j ∈ univ.erase m, antisymIntegral g (A m) (A j) (B m) (A j)
  simpa only [hm, add_zero] using (sum_erase_add univ
    (fun j => antisymIntegral g (A m) (A j) (B m) (A j)) (mem_univ m)).symm

/-- The Fock matrix associated with the occupied orbitals of the bra. -/
def fock (h : ι → ι → ℝ) (g : ι → ι → ι → ι → ℝ) (A : Fin N → ι) (p r : ι) : ℝ :=
  h p r + ∑ j, antisymIntegral g p (A j) r (A j)

/-- The full Hamiltonian between singly substituted determinants equals the Fock matrix element. -/
theorem single_hamiltonian (h : ι → ι → ℝ) {g : ι → ι → ι → ι → ℝ} (hg : PairSymmetric g)
    {A B : Fin N → ι} {m : Fin N} (hab : Aligned A B {m}) :
    hamiltonian h g A B = fock h g A (A m) (B m) := by
  rw [hamiltonian, single_oneBody h hab, single_twoBody hg hab, fock]

/-- Rule 2. One electron cannot connect a double substitution. -/
theorem double_oneBody (h : ι → ι → ℝ) {A B : Fin N → ι} {m n : Fin N} (hmn : m ≠ n)
    (hab : Aligned A B {m, n}) : oneBody h A B = 0 := by
  rw [aligned_one hab]
  apply sum_eq_zero
  intro k _
  have hn : ¬({m, n} : Finset _) ⊆ {k} := by
    intro hs
    have hm : m = k := mem_singleton.mp (hs (by simp))
    have hn : n = k := mem_singleton.mp (hs (by simp))
    exact hmn (hm.trans hn.symm)
  rw [ite_eq_right hn]

/-- Rule 2. The double substitution leaves just the antisymmetrized two-electron integral. -/
theorem double_twoBody {g : ι → ι → ι → ι → ℝ} (hg : PairSymmetric g)
    {A B : Fin N → ι} {m n : Fin N} (hmn : m ≠ n) (hab : Aligned A B {m, n}) :
    twoBody g A B = antisymIntegral g (A m) (A n) (B m) (B n) := by
  let v := antisymIntegral g (A m) (A n) (B m) (B n)
  have term (k l : Fin N) :
      (if k ≠ l ∧ ({m, n} : Finset _) ⊆ {k, l} then antisymIntegral g (A k) (A l) (B k) (B l)
        else 0) = (if k = m then (if l = n then v else 0) else 0) +
          (if k = n then (if l = m then v else 0) else 0) := by
    have crit : (k ≠ l ∧ ({m, n} : Finset _) ⊆ {k, l}) ↔ (k = m ∧ l = n) ∨ (k = n ∧ l = m) := by
      simp only [insert_subset_iff, singleton_subset_iff, mem_insert, mem_singleton]
      grind
    simp only [crit]
    by_cases hm : k = m <;> by_cases hn : l = n <;> by_cases hn' : k = n <;>
      by_cases hm' : l = m <;>
      simp_all [v, integral_symm hg (A m) (A n) (B m) (B n)]
  rw [aligned_two hab]
  simp_rw [term, sum_add_distrib]
  simp [sum_ite_irrel, v]
  ring

/-- Bra slots occupied by orbitals absent from every ket slot, independent of ket ordering. -/
def missingSlots (A B : Fin N → ι) : Finset (Fin N) := by
  classical exact univ.filter (fun j => A j ∉ Set.range B)

private theorem contract_missing {A B : Fin N → ι} (s : Finset (Fin N))
    (hmiss : s.card < (missingSlots A B).card) (f : Perm N → ℝ) :
    contraction A B s f = 0 := by
  classical
  apply sum_eq_zero
  intro p _
  have hn : ¬∀ j ∉ s, A j = (B ∘ p) j := by
    intro h
    apply (Nat.not_le_of_gt hmiss)
    apply card_le_card
    intro j hj
    by_contra hjs
    have habs := (mem_filter.mp hj).2
    exact habs ⟨p j, (h j hjs).symm⟩
  rw [spectators_ite, ite_eq_right hn, mul_zero, mul_zero]

/-- Rule 3 in arbitrary orbital order. Three missing occupations annihilate each contribution
and hence the full matrix element of every Hamiltonian of body rank at most two. -/
theorem more_than_two_vanish (h : ι → ι → ℝ) (g : ι → ι → ι → ι → ℝ) (A B : Fin N → ι)
    (hmiss : 3 ≤ (missingSlots A B).card) :
    oneBody h A B = 0 ∧ twoBody g A B = 0 ∧ hamiltonian h g A B = 0 := by
  have ho : oneBody h A B = 0 := by
    rw [one_slots]
    apply sum_eq_zero
    intro k _
    apply contract_missing
    rw [card_singleton]
    omega
  have ht : twoBody g A B = 0 := by
    rw [two_slots]
    apply mul_eq_zero_of_right
    apply sum_eq_zero
    intro k _
    apply sum_eq_zero
    intro l _
    have hc : ({k, l} : Finset _).card ≤ 2 := by simpa using card_insert_le k ({l} : Finset _)
    simp [contract_missing {k, l} (lt_of_le_of_lt hc hmiss)]
  exact ⟨ho, ht, by simp [hamiltonian, ho, ht]⟩

end
end FormalChem.QuantumChemistry.SlaterCondonRules
