import ChemPaperLib.QuantumChemistry.SpinHalf
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.TensorProduct

/-!
# Kramers degeneracy

An antiunitary operator with square minus the identity pairs orthogonal states.
On an invariant complex subspace its semilinear matrix satisfies
A * conj(A) = -I, so its determinant forces even complex dimension.

A commuting complex-linear operator takes a Kramers pair to the same energy
when that energy is real. Self-adjointness gives this for every eigenvalue.
For the catalog scope, specify a self-adjoint Hamiltonian, or restrict the
claim to real energies. A commuting diagonal operator with entries i and -i
has a simple nonreal eigenvalue. Perturbations may move the energies.

Electron spin spaces below are actual complex tensor products. Each factor
has spin one half; the vacuum is the complex scalar line.
-/

namespace ChemPaperLib.QuantumChemistry.KramersDegeneracy

noncomputable section

open Module Module.End ComplexConjugate
open scoped TensorProduct Matrix
open ChemPaperLib.QuantumChemistry.SpinHalf (sigma2)

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- The inner-product law for a conjugate-linear time reversal. The square
law in each application also supplies surjectivity. -/
def ReversesInner (T : V →ₗ⋆[ℂ] V) : Prop :=
  ∀ x y, inner ℂ (T x) (T y) = inner ℂ y x

/-- Applying the inner-product law to the partner and the original vector. -/
theorem partner_orthogonal (T : V →ₗ⋆[ℂ] V) (hT : ReversesInner T)
    (hs : ∀ x, T (T x) = -x) (x : V) : inner ℂ x (T x) = 0 := by
  have h := hT (T x) x
  rw [hs, inner_neg_left] at h
  linear_combination -h / 2

/-- Antilinearity conjugates the eigenvalue, including for non-Hermitian maps. -/
private theorem partner_mem_conjugate_eigenspace (H : End ℂ V) (T : V →ₗ⋆[ℂ] V)
    (hc : Function.Commute H T) {z : ℂ} {x : V} (hx : x ∈ H.eigenspace z) :
    T x ∈ H.eigenspace (conj z) := by
  rw [mem_eigenspace_iff, hc x, mem_eigenspace_iff.mp hx, T.map_smulₛₗ]

/-- The energy of a nonzero partner is exactly the conjugate energy. Setting
the two energies equal characterizes when the eigenspace is preserved. -/
theorem partner_energy_iff (H : End ℂ V) (T : V →ₗ⋆[ℂ] V) (hc : Function.Commute H T)
    {z w : ℂ} {x : V} (hx : x ∈ H.eigenspace z) (hne : T x ≠ 0) :
    T x ∈ H.eigenspace w ↔ w = conj z := by
  have hp := partner_mem_conjugate_eigenspace H T hc hx
  constructor
  · intro hw
    apply smul_left_injective ℂ hne
    exact (mem_eigenspace_iff.mp hw).symm.trans (mem_eigenspace_iff.mp hp)
  · rintro rfl
    exact hp

/-- A nonzero eigenstate of a symmetric Hamiltonian has an orthogonal partner
at exactly the same energy. -/
theorem kramers_partner (H : End ℂ V) (T : V →ₗ⋆[ℂ] V) (hH : H.IsSymmetric)
    (hc : Function.Commute H T) (hT : ReversesInner T) (hs : ∀ x, T (T x) = -x)
    {z : ℂ} {x : V} (hx : H.HasEigenvector z x) :
    H.HasEigenvector z (T x) ∧ inner ℂ x (T x) = 0 := by
  have hz := hH.conj_eigenvalue_eq_self (hasEigenvalue_of_hasEigenvector hx)
  refine ⟨⟨hz ▸ partner_mem_conjugate_eigenspace H T hc hx.1, ?_⟩,
    partner_orthogonal T hT hs x⟩
  intro h
  exact hx.2 (by simpa [h] using (hs x).symm)

private theorem even_of_negative_square {W : Type*} [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ W] (T : W →ₗ⋆[ℂ] W) (hs : ∀ x, T (T x) = -x) :
    Even (finrank ℂ W) := by
  classical
  let b := Module.finBasis ℂ W
  let A : Matrix (Fin (finrank ℂ W)) (Fin (finrank ℂ W)) ℂ :=
    fun i j => b.repr (T (b j)) i
  have hmat : A * A.map (starRingEnd ℂ) = -1 := by
    ext i j : 1
    rw [Matrix.mul_apply]
    have h := congrArg (fun v => b.repr (T v) i) (b.sum_repr (T (b j)))
    simp only [map_sum, map_smulₛₗ, hs, map_neg, Finsupp.neg_apply,
      Module.Basis.repr_self_apply] at h
    change (∑ k, b.repr (T (b k)) i * (starRingEnd ℂ) (b.repr (T (b j)) k)) = -((1 : Matrix _ _ ℂ) i j)
    simpa [Matrix.one_apply, eq_comm, mul_comm] using h
  by_contra he
  have ho := Nat.not_even_iff_odd.mp he
  have hd := congrArg Matrix.det hmat
  have hm : (A.map (starRingEnd ℂ)).det = (starRingEnd ℂ) A.det :=
    ((starRingEnd ℂ).map_det A).symm
  rw [Matrix.det_mul, hm, Matrix.det_neg, Matrix.det_one,
    Fintype.card_fin, ho.neg_one_pow, mul_one] at hd
  have hr := congrArg Complex.re hd
  change (A.det * conj A.det).re = (-1 : ℂ).re at hr
  rw [Complex.mul_conj] at hr
  change Complex.normSq A.det = -1 at hr
  linarith [Complex.normSq_nonneg A.det]

private theorem even_at_real_energy [FiniteDimensional ℂ V] (H : End ℂ V)
    (T : V →ₗ⋆[ℂ] V) (hc : Function.Commute H T) (hs : ∀ x, T (T x) = -x)
    {z : ℂ} (hz : conj z = z) : Even (finrank ℂ (H.eigenspace z)) := by
  let S : H.eigenspace z →ₗ⋆[ℂ] H.eigenspace z :=
    { toFun := fun x => ⟨T x, by simpa only [hz] using partner_mem_conjugate_eigenspace H T hc x.property⟩
      map_add' := fun x y => Subtype.ext (T.map_add x y)
      map_smul' := fun c x => Subtype.ext (T.map_smulₛₗ c x) }
  exact even_of_negative_square S (fun x => Subtype.ext (hs x))

/-- Every eigenspace has even dimension, including the zero subspace. -/
theorem eigenspace_finrank_even [FiniteDimensional ℂ V] (H : End ℂ V) (T : V →ₗ⋆[ℂ] V)
    (hH : H.IsSymmetric) (hc : Function.Commute H T) (hs : ∀ x, T (T x) = -x) (z : ℂ) :
    Even (finrank ℂ (H.eigenspace z)) := by
  by_cases h : H.HasEigenvalue z
  · exact even_at_real_energy H T hc hs (hH.conj_eigenvalue_eq_self h)
  · change ¬ H.eigenspace z ≠ ⊥ at h
    rw [not_ne_iff.mp h, finrank_bot]
    exact ⟨0, rfl⟩

theorem kramers_degeneracy [FiniteDimensional ℂ V] (H : End ℂ V) (T : V →ₗ⋆[ℂ] V)
    (hH : H.IsSymmetric) (hc : Function.Commute H T) (hs : ∀ x, T (T x) = -x)
    {z : ℂ} (hz : H.HasEigenvalue z) : 2 ≤ finrank ℂ (H.eigenspace z) := by
  obtain ⟨x, hx⟩ := hz.exists_hasEigenvector
  have hp : 0 < finrank ℂ (H.eigenspace z) := Module.finrank_pos_iff_exists_ne_zero.mpr
    ⟨⟨x, hx.1⟩, fun h => hx.2 (congrArg Subtype.val h)⟩
  obtain ⟨k, hk⟩ := eigenspace_finrank_even H T hH hc hs z
  omega

/-- A symmetry-preserving Hermitian perturbation preserves even multiplicities. -/
theorem perturbation_preserves_evenness [FiniteDimensional ℂ V] (H P : End ℂ V)
    (T : V →ₗ⋆[ℂ] V) (hH : H.IsSymmetric) (hP : P.IsSymmetric)
    (cH : Function.Commute H T) (cP : Function.Commute P T)
    (hs : ∀ x, T (T x) = -x) (z : ℂ) : Even (finrank ℂ ((H + P).eigenspace z)) := by
  apply eigenspace_finrank_even (H + P) T (hH.add hP) _ hs
  intro x
  simp [cH x, cP x]

abbrev Spinor := EuclideanSpace ℂ (Fin 2)

/-- Spin one half in the standard up/down basis. -/
def spinReversal : Spinor →ₗ⋆[ℂ] Spinor where
  toFun x := WithLp.toLp 2 ![conj (x 1), -conj (x 0)]
  map_add' x y := by ext i; fin_cases i <;> simp [add_comm]
  map_smul' c x := by ext i; fin_cases i <;> simp

/-- The spin reversal is i times the second Pauli matrix after conjugation. -/
theorem spinReversal_pauli (x : Spinor) :
    (spinReversal x).ofLp = Complex.I • (sigma2 *ᵥ fun j => conj (x j)) := by
  funext i
  fin_cases i <;> simp [spinReversal, sigma2, dotProduct, Fin.sum_univ_two,
    ← mul_assoc]

theorem spinReversal_square (x : Spinor) : spinReversal (spinReversal x) = -x := by
  ext i; fin_cases i <;> simp [spinReversal]

private theorem spinReversal_inner : ReversesInner spinReversal := by
  intro x y
  simp [PiLp.inner_apply, Fin.sum_univ_two, spinReversal, RCLike.inner_apply, mul_comm, add_comm]

/-- Bundling the space keeps the tensor product instances coherent when the
number of factors is a variable. -/
structure SpinSpace where
  carrier : Type
  [normed : NormedAddCommGroup carrier]
  [hilbert : InnerProductSpace ℂ carrier]
  [finite : FiniteDimensional ℂ carrier]
  theta : carrier →ₗ⋆[ℂ] carrier
  reverseInner : ReversesInner theta

attribute [local instance] SpinSpace.normed SpinSpace.hilbert SpinSpace.finite

def vacuum : SpinSpace where
  carrier := ℂ
  theta := { toFun := conj, map_add' := map_add _, map_smul' := map_mul _ }
  reverseInner := by intro x y; simp [RCLike.inner_apply, mul_comm]

def singleElectron : SpinSpace where
  carrier := Spinor
  theta := spinReversal
  reverseInner := spinReversal_inner

/-- The semilinear tensor product acts on general entangled states by additivity. -/
def spinTensor (S R : SpinSpace) : SpinSpace where
  carrier := S.carrier ⊗[ℂ] R.carrier
  theta := TensorProduct.map S.theta R.theta
  reverseInner := by
    intro x y
    induction x using TensorProduct.inductionOn with
    | tmul a b =>
      induction y using TensorProduct.inductionOn with
      | tmul c d =>
        simp only [TensorProduct.map_tmul, TensorProduct.inner_tmul,
          S.reverseInner a c, R.reverseInner b d]
      | add x y hx hy => simp only [map_add, inner_add_left, inner_add_right, hx, hy]
    | add x y hx hy => simp only [map_add, inner_add_left, inner_add_right, hx, hy]

/-- Positive powers start with one spinor; the zeroth power is the scalar line. -/
def electronSpace : ℕ → SpinSpace
  | 0 => vacuum
  | 1 => singleElectron
  | n + 2 => spinTensor singleElectron (electronSpace (n + 1))

private theorem tensor_square (S R : SpinSpace) {a b : ℂ}
    (hS : ∀ x, S.theta (S.theta x) = a • x)
    (hR : ∀ y, R.theta (R.theta y) = b • y) (x : S.carrier ⊗[ℂ] R.carrier) :
    TensorProduct.map S.theta R.theta (TensorProduct.map S.theta R.theta x) = (a * b) • x := by
  induction x using TensorProduct.inductionOn with
  | tmul x y => simp only [TensorProduct.map_tmul, hS, hR, TensorProduct.smul_tmul_smul]
  | add x y hx hy => simp [smul_add, hx, hy]

theorem electron_tensor_square (n : ℕ) (x : (electronSpace n).carrier) :
    (electronSpace n).theta ((electronSpace n).theta x) = (-1 : ℂ) ^ n • x := by
  induction n with
  | zero =>
    change ℂ at x
    change conj (conj x) = (-1 : ℂ) ^ 0 * x
    simp
  | succ n ih =>
    cases n with
    | zero => rw [pow_one, neg_one_smul]; exact spinReversal_square x
    | succ n =>
      rw [pow_succ' (-1 : ℂ) (n + 1)]
      exact tensor_square singleElectron (electronSpace (n + 1))
        (a := -1) (fun v => by rw [neg_one_smul]; exact spinReversal_square v) ih x

theorem odd_electron_square {n : ℕ} (hn : Odd n) (x : (electronSpace n).carrier) :
    (electronSpace n).theta ((electronSpace n).theta x) = -x := by
  rw [electron_tensor_square, hn.neg_one_pow, neg_one_smul]

theorem even_electron_square {n : ℕ} (hn : Even n) (x : (electronSpace n).carrier) :
    (electronSpace n).theta ((electronSpace n).theta x) = x := by
  rw [electron_tensor_square, hn.neg_one_pow, one_smul]

theorem electron_tensor_antiunitary (n : ℕ) :
    Function.Bijective (electronSpace n).theta ∧ ReversesInner (electronSpace n).theta := by
  refine ⟨⟨?_, ?_⟩, (electronSpace n).reverseInner⟩
  · intro x y h
    have hh := congrArg (electronSpace n).theta h
    rw [electron_tensor_square, electron_tensor_square] at hh
    exact smul_right_injective _ (pow_ne_zero n (by norm_num : (-1 : ℂ) ≠ 0)) hh
  · intro x
    rcases Nat.even_or_odd n with h | h
    · exact ⟨(electronSpace n).theta x, even_electron_square h x⟩
    · exact ⟨-(electronSpace n).theta x, by rw [map_neg, odd_electron_square h, neg_neg]⟩

private def up : Spinor := WithLp.toLp 2 ![1, 0]
private def down : Spinor := WithLp.toLp 2 ![0, 1]

private theorem up_ne_zero : up ≠ 0 := by
  intro h
  exact one_ne_zero (congrArg (fun x : Spinor => x 0) h : (1 : ℂ) = 0)

/-- In two spins the unnormalized singlet is fixed by time reversal. Its
rank-one Hamiltonian has a one-dimensional eigenspace at energy two. -/
theorem two_electron_simple_energy :
    ∃ H : End ℂ (Spinor ⊗[ℂ] Spinor), H.IsSymmetric ∧
      Function.Commute H (electronSpace 2).theta ∧ finrank ℂ (H.eigenspace 2) = 1 := by
  let T := TensorProduct.map spinReversal spinReversal
  let w := up ⊗ₜ[ℂ] down - down ⊗ₜ[ℂ] up
  let H : End ℂ (Spinor ⊗[ℂ] Spinor) := (InnerProductSpace.rankOne ℂ w w).toLinearMap
  have hu : spinReversal up = -down := by ext i; fin_cases i <;> simp [up, down, spinReversal]
  have hd : spinReversal down = up := by ext i; fin_cases i <;> simp [up, down, spinReversal]
  have hw : T w = w := by
    simp [T, w, hu, hd, TensorProduct.neg_tmul, TensorProduct.tmul_neg, sub_eq_add_neg, add_comm]
  have hn : inner ℂ w w = 2 := by
    simp only [w, inner_sub_left, inner_sub_right, TensorProduct.inner_tmul,
      PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply]
    norm_num [up, down]
  have hw0 : w ≠ 0 := by intro h; simp [h] at hn
  refine ⟨H, InnerProductSpace.isSymmetric_rankOne_self w, ?_, ?_⟩
  · change Function.Commute H T
    intro x
    change inner ℂ w (T x) • w = T (inner ℂ w x • w)
    rw [T.map_smulₛₗ, hw]
    have hi : inner ℂ (T w) (T x) = inner ℂ x w := (electronSpace 2).reverseInner w x
    rw [hw] at hi
    rw [hi, inner_conj_symm (𝕜 := ℂ) x w]
  · have he : H.eigenspace 2 = ℂ ∙ w := by
      apply le_antisymm
      · intro x hx
        apply ((ℂ ∙ w).smul_mem_iff (by norm_num : (2 : ℂ) ≠ 0)).mp
        rw [← mem_eigenspace_iff.mp hx]
        exact (ℂ ∙ w).smul_mem _ (Submodule.mem_span_singleton_self w)
      · apply (Submodule.span_singleton_le_iff_mem ..).mpr
        exact mem_eigenspace_iff.mpr (show inner ℂ w w • w = (2 : ℂ) • w by rw [hn])
    rw [he, finrank_span_singleton hw0]

private def imaginaryDiagonal : End ℂ Spinor where
  toFun x := WithLp.toLp 2 ![Complex.I * x 0, -Complex.I * x 1]
  map_add' x y := by ext i; fin_cases i <;> simp [mul_add]
  map_smul' c x := by ext i; fin_cases i <;> simp <;> ring

/-- Without the reality of the energy, commutation alone is insufficient:
diag(i,-i) commutes with spin reversal and has a simple eigenvalue i. -/
theorem nonreal_simple_energy :
    ∃ H : End ℂ Spinor, Function.Commute H spinReversal ∧
      conj Complex.I ≠ Complex.I ∧ finrank ℂ (H.eigenspace Complex.I) = 1 := by
  refine ⟨imaginaryDiagonal, ?_, by intro h; have hh := congrArg Complex.im h; norm_num at hh, ?_⟩
  · intro x
    ext i
    fin_cases i <;> simp [imaginaryDiagonal, spinReversal]
  · have he : imaginaryDiagonal.eigenspace Complex.I = ℂ ∙ up := by
      apply le_antisymm
      · intro x hx
        have h := congrArg (fun y : Spinor => y 1) (mem_eigenspace_iff.mp hx)
        change -Complex.I * x 1 = Complex.I * x 1 at h
        have hz : x 1 = 0 := by
          by_contra hn
          have hi := mul_right_cancel₀ hn h
          have hh := congrArg Complex.im hi
          norm_num at hh
        apply Submodule.mem_span_singleton.mpr
        refine ⟨x 0, ?_⟩
        ext i
        fin_cases i <;> simp [up, hz]
      · apply (Submodule.span_singleton_le_iff_mem ..).mpr
        apply mem_eigenspace_iff.mpr
        ext i; fin_cases i <;> simp [imaginaryDiagonal, up]
    rw [he, finrank_span_singleton up_ne_zero]

/-- A Kramers eigenstate, its Hamiltonian and time reversal. -/
structure ModelAssumptions (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℂ V] where
  theta : V →ₗ⋆[ℂ] V
  reverseInner : ReversesInner theta
  square : ∀ x, theta (theta x) = -x
  hamiltonian : End ℂ V
  symmetric : hamiltonian.IsSymmetric
  commutes : Function.Commute hamiltonian theta
  energy : ℂ
  state : V
  eigenstate : hamiltonian.HasEigenvector energy state

theorem modelAssumptions_satisfiable : Nonempty (ModelAssumptions Spinor) := by
  refine ⟨⟨spinReversal, spinReversal_inner, spinReversal_square, LinearMap.id,
    fun _ _ => rfl, fun _ => rfl, 1, up, ⟨mem_eigenspace_iff.mpr ?_, up_ne_zero⟩⟩⟩
  simp

theorem modelAssumptions_bridge [FiniteDimensional ℂ V] (M : ModelAssumptions V) :
    M.hamiltonian.HasEigenvector M.energy (M.theta M.state) ∧
      inner ℂ M.state (M.theta M.state) = 0 ∧
      Even (finrank ℂ (M.hamiltonian.eigenspace M.energy)) ∧
      2 ≤ finrank ℂ (M.hamiltonian.eigenspace M.energy) := by
  obtain ⟨hp, ho⟩ := kramers_partner _ _ M.symmetric M.commutes M.reverseInner M.square M.eigenstate
  exact ⟨hp, ho, eigenspace_finrank_even _ _ M.symmetric M.commutes M.square _,
    kramers_degeneracy _ _ M.symmetric M.commutes M.square (hasEigenvalue_of_hasEigenvector M.eigenstate)⟩

end
end ChemPaperLib.QuantumChemistry.KramersDegeneracy
