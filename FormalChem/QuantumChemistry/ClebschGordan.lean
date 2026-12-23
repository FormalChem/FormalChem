import Chemlib.QuantumChemistry.AngularMomentum
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Analysis.InnerProductSpace.TensorProduct
import Mathlib.LinearAlgebra.TensorProduct.Matrix
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Tactic.NormNum.RealSqrt

/-!
# Clebsch–Gordan series and addition of angular momenta

We double each spin label to keep the index arithmetic integral. Within a multiplet,
index zero labels the highest weight and each successive index lowers the projection by one.
The Hilbert space of the tensor product is written in product-basis coordinates.

Reference: A. R. Edmonds, *Angular Momentum in Quantum Mechanics* (1957), Chapter 3.
-/

namespace FormalChem.QuantumChemistry.ClebschGordan

noncomputable section

open Complex Module Matrix Chemlib.QuantumChemistry.AngularMomentum
open scoped TensorProduct Kronecker ComplexConjugate InnerProductSpace

attribute [local instance 100] LieRing.ofAssociativeRing

abbrev Level (n : ℕ) := Fin (n + 1)
abbrev Channel (a b : ℕ) := Level (min a b)

/-- Twice the coupled spin, listed from largest to smallest. -/
def spin (a b : ℕ) (r : Channel a b) := a + b - 2 * r.val

abbrev ProductIndex (a b : ℕ) := Level a × Level b
abbrev CoupledIndex (a b : ℕ) := (r : Channel a b) × Level (spin a b r)

theorem admissible_spin (a b : ℕ) (k : Channel a b) :
    spin a b k.rev = (a - b + (b - a)) + 2 * k.val := by
  have := k.isLt
  simp only [spin, Fin.val_rev]
  omega

private def pack {a b : ℕ} (p : ProductIndex a b) : CoupledIndex a b :=
  let r := min p.1.val (b - p.2.val)
  have hi := p.1.isLt
  have hj := p.2.isLt
  ⟨⟨r, by dsimp [r]; omega⟩,
    ⟨p.1.val + p.2.val - r, by dsimp [spin, r]; omega⟩⟩

private def unpack {a b : ℕ} (q : CoupledIndex a b) : ProductIndex a b :=
  let j := min q.2.val (b - q.1.val)
  have hr := q.1.isLt
  have hs : q.2.val < a + b - 2 * q.1.val + 1 := q.2.isLt
  (⟨q.1.val + q.2.val - j, by dsimp [j]; omega⟩, ⟨j, by dsimp [j]; omega⟩)

private def labelEquiv (a b : ℕ) : ProductIndex a b ≃ CoupledIndex a b where
  toFun := pack
  invFun := unpack
  left_inv := by
    rintro ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
    apply Prod.ext <;> apply Fin.ext <;> dsimp [unpack, pack] <;> omega
  right_inv := by
    rintro ⟨⟨r, hr⟩, ⟨s, hs⟩⟩
    dsimp [spin] at hs
    apply Sigma.ext
    · apply Fin.ext; dsimp [pack, unpack]; omega
    · apply (Fin.heq_ext_iff _).mpr <;> dsimp [pack, unpack, spin] <;> omega

theorem dimension_identity (a b : ℕ) :
    ∑ k : Channel a b, ((a - b + (b - a)) + 2 * k.val + 1) = (a + 1) * (b + 1) := by
  simp_rw [← admissible_spin]
  rw [show (∑ k : Channel a b, (spin a b k.rev + 1)) = ∑ r, (spin a b r + 1) from
    Equiv.sum_comp Fin.revPerm (fun r => spin a b r + 1)]
  simpa [CoupledIndex, ProductIndex, Level, Channel] using (Fintype.card_congr (labelEquiv a b)).symm

/-- The magnetic projection in units of ℏ. -/
def weight (n : ℕ) (i : Level n) : ℝ := (n : ℝ) / 2 - i.val

def character (n : ℕ) (θ : ℝ) : ℂ :=
  ∑ i : Level n, exp ((weight n i * θ : ℝ) * I)

private theorem pack_weight {a b : ℕ} (p : ProductIndex a b) :
    weight a p.1 + weight b p.2 = weight (spin a b (pack p).1) (pack p).2 := by
  have hi := p.1.isLt
  have hj := p.2.isLt
  simp only [weight, spin, pack]
  push_cast [Nat.cast_sub (show 2 * min p.1.val (b - p.2.val) ≤ a + b by omega),
    Nat.cast_sub (show min p.1.val (b - p.2.val) ≤ p.1.val + p.2.val by omega)]
  ring

theorem character_series (a b : ℕ) (θ : ℝ) :
    character a θ * character b θ = ∑ r : Channel a b, character (spin a b r) θ := by
  let f (q : CoupledIndex a b) := exp ((weight (spin a b q.1) q.2 * θ : ℝ) * I)
  calc
    _ = ∑ i : Level a, ∑ j : Level b, f (labelEquiv a b (i, j)) := by
      simp only [character, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro j _
      rw [← Complex.exp_add]
      congr 1
      change _ = ((weight _ (pack (i,j)).2 * θ : ℝ) : ℂ) * I
      rw [← pack_weight (i,j)]
      push_cast
      ring
    _ = ∑ q, f q := by rw [← Fintype.sum_prod_type']; exact Equiv.sum_comp (labelEquiv a b) f
    _ = _ := Fintype.sum_sigma f

/-- Matrix element between consecutive normalized spin states. -/
def ladderFactor (n k : ℕ) : ℝ := Real.sqrt (((k : ℝ) + 1) * (n - (k : ℝ)))

abbrev amplitude (n : ℕ) (i : Level n) := ladderFactor n i.val

def plus (n : ℕ) : Matrix (Level n) (Level n) ℂ :=
  fun i j => if j = i + 1 then amplitude n i else 0

def minus (n : ℕ) : Matrix (Level n) (Level n) ℂ := (plus n)ᴴ

def zAxis (n : ℕ) : Matrix (Level n) (Level n) ℂ := diagonal fun i => (weight n i : ℂ)

private theorem amp_sq (n : ℕ) (i : Level n) :
    (amplitude n i : ℂ) ^ 2 = (i.val + 1 : ℂ) * (n - i.val) := by
  have hi : (i.val : ℝ) ≤ n := by exact_mod_cast Nat.le_of_lt_succ i.isLt
  have h := Real.sq_sqrt (mul_nonneg (show 0 ≤ (i.val : ℝ) + 1 by positivity) (sub_nonneg.mpr hi))
  simpa only [amplitude, ladderFactor, ofReal_pow, ofReal_mul, ofReal_add, ofReal_natCast, ofReal_sub, ofReal_one] using congrArg ((↑) : ℝ → ℂ) h

private theorem amp_last (n : ℕ) : amplitude n (Fin.last n) = 0 := by simp [amplitude, ladderFactor]

private theorem minus_entry (n : ℕ) (i j : Level n) :
    minus n i j = if j = i - 1 then (amplitude n j : ℂ) else 0 := by
  simp only [minus, plus, conjTranspose_apply, eq_sub_iff_add_eq]
  by_cases h : i = j + 1 <;> simp [h, eq_comm]

private theorem z_plus (n : ℕ) : ⁅zAxis n, plus n⁆ = plus n := by
  ext i j : 1
  simp only [Ring.lie_def, Matrix.sub_apply, zAxis, diagonal_mul, mul_diagonal, plus]
  split_ifs with h
  · subst j
    by_cases hi : i = Fin.last n
    · simp [hi, amp_last]
    · have hv := Fin.val_add_one_of_lt (lt_of_le_of_ne (Fin.le_last i) hi)
      push_cast [weight, hv]
      ring
  · ring

private theorem z_minus (n : ℕ) : ⁅zAxis n, minus n⁆ = -minus n := by
  have h := congrArg Matrix.conjTranspose (z_plus n)
  have hz : (zAxis n)ᴴ = zAxis n := by simp [zAxis, diagonal_conjTranspose]
  simp only [Ring.lie_def, conjTranspose_sub, conjTranspose_mul, hz] at h
  rw [Ring.lie_def, minus]
  linear_combination (norm := abel) -h

private theorem plus_minus (n : ℕ) : ⁅plus n, minus n⁆ = zAxis n + zAxis n := by
  ext i j : 1
  have ep (B : Matrix (Level n) (Level n) ℂ) : (plus n * B) i j =
      amplitude n i * B (i+1) j := by simp [Matrix.mul_apply, plus, ite_mul]
  have fp (B : Matrix (Level n) (Level n) ℂ) : (minus n * B) i j =
      amplitude n (i-1) * B (i-1) j := by simp [Matrix.mul_apply, minus_entry, ite_mul]
  simp only [Ring.lie_def, Matrix.sub_apply, ep, fp, minus_entry, plus, add_sub_cancel_right,
    sub_add_cancel, Matrix.add_apply, zAxis, diagonal_apply]
  by_cases hij : i = j
  · subst j
    simp only [↓reduceIte, ← sq, amp_sq]
    by_cases hi : i = 0
    · subst i
      have he : (0 : Level n) - 1 = Fin.last n := by
        apply sub_eq_iff_eq_add.mpr; simp
      simp [he, weight]
    · have hv := Fin.val_sub_one_of_ne_zero hi
      have hp : 1 ≤ i.val := by have := Fin.val_ne_zero_iff.mpr hi; omega
      push_cast [weight, hv, Nat.cast_sub hp]
      ring
  · simp [hij, Ne.symm hij]

section Operators

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The sum of the two factor actions in the uncoupled basis. -/
def total (A : Matrix ι ι ℂ) (B : Matrix κ κ ℂ) : Matrix (ι × κ) (ι × κ) ℂ :=
  A ⊗ₖ 1 + 1 ⊗ₖ B

private theorem total_lie (A C : Matrix ι ι ℂ) (B D : Matrix κ κ ℂ) :
    ⁅total A B, total C D⁆ = total ⁅A,C⁆ ⁅B,D⁆ := by
  simp only [total, Ring.lie_def, add_mul, mul_add, ← mul_kronecker_mul, one_mul, mul_one,
    sub_eq_add_neg, add_kronecker, kronecker_add]
  have hn (E : Matrix ι ι ℂ) : (-E) ⊗ₖ (1 : Matrix κ κ ℂ) = -(E ⊗ₖ 1) := by ext; simp
  have hm (E : Matrix κ κ ℂ) : (1 : Matrix ι ι ℂ) ⊗ₖ (-E) = -(1 ⊗ₖ E) := by ext; simp
  rw [hn, hm]; abel

omit [Fintype ι] [Fintype κ] in
private theorem total_smul (s : ℂ) (A : Matrix ι ι ℂ) (B : Matrix κ κ ℂ) :
    total (s • A) (s • B) = s • total A B := by
  simp only [total, smul_kronecker, kronecker_smul, smul_add]

omit [Fintype ι] [Fintype κ] in
private theorem total_add (A C : Matrix ι ι ℂ) (B D : Matrix κ κ ℂ) :
    total (A + C) (B + D) = total A B + total C D := by
  simp only [total, add_kronecker, kronecker_add]; abel

end Operators

section Cartesian

variable {A : Type*} [Ring A] [Algebra ℂ A]

private def cartX (e f : A) := (1 / 2 : ℂ) • (e + f)
private def cartY (e f : A) := (-I / 2) • (e - f)

private theorem recover_plus (e f : A) : raising (cartX e f) (cartY e f) = e := by
  simp only [raising, cartX, cartY, smul_smul, smul_sub, smul_add]
  match_scalars <;> norm_num [← mul_div_assoc, I_sq]

private theorem recover_minus (e f : A) : lowering (cartX e f) (cartY e f) = f := by
  simp only [lowering, cartX, cartY, smul_smul, smul_sub, smul_add]
  match_scalars <;> ring_nf <;> norm_num [I_sq]

private theorem cartesian_ladder {e f z : A} (he : ⁅z,e⁆ = e) (hf : ⁅z,f⁆ = -f)
    (hef : ⁅e,f⁆ = z + z) : Cartesian (cartX e f) (cartY e f) z := by
  have hfe : ⁅f,e⁆ = -(z + z) := by rw [← hef, lie_skew]
  have hez : ⁅e,z⁆ = -e := by rw [← lie_skew e z, he]
  have hfz : ⁅f,z⁆ = f := by rw [← neg_inj, lie_skew, hf]
  constructor <;>
    simp only [cartX, cartY, smul_lie, lie_smul, add_lie, lie_sub, sub_lie, lie_add,
      lie_self, he, hf, hef, hfe, hez, hfz, smul_smul, smul_add, smul_sub, smul_neg] <;>
    match_scalars <;> ring_nf <;> norm_num [I_sq]

end Cartesian

def xAxis (n : ℕ) := cartX (plus n) (minus n)
def yAxis (n : ℕ) := cartY (plus n) (minus n)

theorem spin_cartesian (n : ℕ) : Cartesian (xAxis n) (yAxis n) (zAxis n) :=
  cartesian_ladder (z_plus n) (z_minus n) (plus_minus n)

theorem total_cartesian (a b : ℕ) : Cartesian (total (xAxis a) (xAxis b))
    (total (yAxis a) (yAxis b)) (total (zAxis a) (zAxis b)) := by
  have ha := spin_cartesian a
  have hb := spin_cartesian b
  constructor <;> rw [total_lie] <;>
    simp only [ha.xy, hb.xy, ha.yz, hb.yz, ha.zx, hb.zx, total_smul]

abbrev Space (a b : ℕ) := EuclideanSpace ℂ (ProductIndex a b)

abbrev SpinSpace (n : ℕ) := EuclideanSpace ℂ (Level n)

/-- The orthonormal basis of the algebraic tensor product used for product coordinates. -/
def productBasis (a b : ℕ) : OrthonormalBasis (ProductIndex a b) ℂ
    (SpinSpace a ⊗[ℂ] SpinSpace b) :=
  (EuclideanSpace.basisFun _ ℂ).tensorProduct (EuclideanSpace.basisFun _ ℂ)

/-- The Kronecker sum in coordinates is the sum of the two actions on the tensor product. -/
theorem tensor_sum_matrix {a b : ℕ} (A : Matrix (Level a) (Level a) ℂ)
    (B : Matrix (Level b) (Level b) ℂ) :
    Matrix.toLin (productBasis a b).toBasis (productBasis a b).toBasis (total A B) =
      TensorProduct.map A.toEuclideanLin LinearMap.id + TensorProduct.map LinearMap.id B.toEuclideanLin := by
  simp only [total, map_add, productBasis, OrthonormalBasis.toBasis_tensorProduct,
    Matrix.toLin_kronecker, Matrix.toLin_one]
  rfl

def X (a b : ℕ) : End ℂ (Space a b) := (total (xAxis a) (xAxis b)).toEuclideanLin
def Y (a b : ℕ) : End ℂ (Space a b) := (total (yAxis a) (yAxis b)).toEuclideanLin
def Z (a b : ℕ) : End ℂ (Space a b) := (total (zAxis a) (zAxis b)).toEuclideanLin

private theorem relations (a b : ℕ) : Cartesian (X a b) (Y a b) (Z a b) := by
  let g := toLpLinAlgEquiv (n := ProductIndex a b) (R := ℂ) 2
  have transport {A B C : Matrix (ProductIndex a b) (ProductIndex a b) ℂ}
      (h : ⁅A,B⁆ = I • C) : ⁅g A,g B⁆ = I • g C := by
    simpa only [Ring.lie_def, map_sub, map_mul, map_smul] using congrArg g h
  have h := total_cartesian a b
  exact ⟨transport h.xy, transport h.yz, transport h.zx⟩

theorem total_raising (a b : ℕ) :
    raising (X a b) (Y a b) = (total (plus a) (plus b)).toEuclideanLin := by
  rw [← recover_plus (plus a) (minus a), ← recover_plus (plus b) (minus b)]
  simp only [raising, total_add, total_smul, map_add, map_smul, X, Y, xAxis, yAxis]

theorem total_lowering (a b : ℕ) :
    lowering (X a b) (Y a b) = (total (minus a) (minus b)).toEuclideanLin := by
  conv_rhs => rw [← recover_minus (plus a) (minus a), ← recover_minus (plus b) (minus b)]
  have negTotal (A : Matrix (Level a) (Level a) ℂ) (B : Matrix (Level b) (Level b) ℂ) :
      total (-A) (-B) = -total A B := by simpa using total_smul (-1) A B
  simp only [lowering, sub_eq_add_neg, total_add, negTotal, total_smul, map_add, map_neg,
    map_smul, X, Y, xAxis, yAxis]

private theorem total_diagonal (a b : ℕ) : total (zAxis a) (zAxis b) =
    diagonal fun p : ProductIndex a b => ((weight a p.1 + weight b p.2 : ℝ) : ℂ) := by
  unfold total zAxis
  rw [← diagonal_one (n := Level a), ← diagonal_one (n := Level b),
    diagonal_kronecker_diagonal, diagonal_kronecker_diagonal, diagonal_add]
  congr 1
  ext p
  simp

theorem total_projection (a b : ℕ) (v : Space a b) (p : ProductIndex a b) :
    Z a b v p = ((weight a p.1 + weight b p.2 : ℝ) : ℂ) * v p := by
  change (total (zAxis a) (zAxis b) *ᵥ WithLp.ofLp v) p = _
  rw [total_diagonal, mulVec_diagonal]

private theorem z_symmetric (a b : ℕ) : (Z a b).IsSymmetric := by
  apply isSymmetric_toEuclideanLin_iff.mpr
  rw [total_diagonal]
  simp [IsHermitian, diagonal_conjTranspose]

private theorem adjoint_ladder (a b : ℕ) :
    (raising (X a b) (Y a b)).adjoint = lowering (X a b) (Y a b) := by
  rw [total_raising, total_lowering, ← toEuclideanLin_conjTranspose_eq_adjoint]
  simp [total, conjTranspose_kronecker, minus]

private theorem casimir_symmetric (a b : ℕ) : (casimir (X a b) (Y a b) (Z a b)).IsSymmetric := by
  rw [casimir_factorization (relations a b), ← adjoint_ladder, sq]
  have hz := z_symmetric a b
  apply LinearMap.IsSymmetric.add _ hz
  apply LinearMap.IsSymmetric.add _ (hz.pow 2 |> (by simpa [sq] using ·))
  intro v w
  simp [LinearMap.adjoint_inner_left, LinearMap.adjoint_inner_right]

theorem projection_casimir_commute (a b : ℕ) :
    ⁅Z a b, casimir (X a b) (Y a b) (Z a b)⁆ = 0 := by
  have h := relations a b
  have lie_mul (u v w : End ℂ (Space a b)) : ⁅u, v*w⁆ = ⁅u,v⁆*w + v*⁅u,w⁆ := by
    simp only [Ring.lie_def]; noncomm_ring
  rw [casimir_factorization h, lie_add, lie_add, lie_mul, projection_lowering h,
    projection_raising h, neg_mul, neg_add_cancel, sq, lie_mul, lie_self]
  simp

private def slice {a b : ℕ} (r : Channel a b) : (Level r.val → ℂ) →ₗ[ℂ] Space a b where
  toFun u := WithLp.toLp 2 fun p =>
    if h : p.1.val + p.2.val = r.val then u ⟨p.1.val, by omega⟩ else 0
  map_add' u v := by ext p; dsimp; split <;> simp
  map_smul' c u := by ext p; dsimp; split <;> simp

private theorem spin_cast {a b : ℕ} (r : Channel a b) :
    (spin a b r : ℂ) = a + b - 2 * r.val := by
  have hr := r.isLt
  simp [spin, Nat.cast_sub (show 2 * r.val ≤ a + b by omega)]

private theorem slice_weight {a b : ℕ} (r : Channel a b) (u : Level r.val → ℂ) :
    Z a b (slice r u) = ((spin a b r : ℂ) / 2) • slice r u := by
  ext p
  rw [total_projection]
  change _ * slice r u p = _ * slice r u p
  dsimp only [slice, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp]
  split_ifs with h
  · congr 1
    rw [spin_cast, ← h]
    push_cast [weight]
    ring
  · simp

section Coupling

variable {a b : ℕ}

/-- Recurrence along the highest-weight slice. The first product coefficient is positive. -/
def topCoefficient (a b r : ℕ) : ℕ → ℂ
  | 0 => 1
  | k+1 => -(ladderFactor b (r-1-k) : ℂ) / ladderFactor a k * topCoefficient a b r k

def highest (r : Channel a b) : Space a b := slice r fun i => topCoefficient a b r i.val

private theorem raise_entry (v : Space a b) (p : ProductIndex a b) :
    raising (X a b) (Y a b) v p =
      amplitude a p.1 * v (p.1 + 1,p.2) + amplitude b p.2 * v (p.1,p.2 + 1) := by
  rw [total_raising]
  change ((plus a ⊗ₖ 1 + 1 ⊗ₖ plus b) *ᵥ WithLp.ofLp v) p = _
  rcases p with ⟨i,j⟩
  rw [Matrix.add_mulVec]
  simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, plus, Matrix.one_apply,
    ite_mul, mul_ite]

theorem highest_spec (r : Channel a b) : highest r ≠ 0 ∧
    Z a b (highest r) = ((spin a b r : ℂ) / 2) • highest r ∧
    raising (X a b) (Y a b) (highest r) = 0 := by
  have hr := r.isLt
  refine ⟨?_, slice_weight r _, ?_⟩
  · intro hz
    let p : ProductIndex a b := (0, ⟨r.val, by omega⟩)
    have h := congrArg (fun v : Space a b => v p) hz
    simp [highest, slice, p, topCoefficient] at h
  · let E := raising (X a b) (Y a b)
    have hc := LinearMap.congr_fun (projection_raising (relations a b)) (highest r)
    change Z a b (E (highest r)) - E (Z a b (highest r)) = E (highest r) at hc
    rw [show Z a b (highest r) = _ from slice_weight r _, map_smul] at hc
    ext p
    by_cases hp : p.1.val + p.2.val + 1 = r.val
    · have hi : p.1 < Fin.last a := by change p.1.val < a; omega
      have hj : p.2 < Fin.last b := by change p.2.val < b; omega
      rw [raise_entry]
      simp only [highest, slice, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp,
        Fin.val_add_one_of_lt hi, Fin.val_add_one_of_lt hj,
        show p.1.val + 1 + p.2.val = r.val by omega,
        show p.1.val + (p.2.val + 1) = r.val by omega, ↓reduceDIte, topCoefficient,
        show r.val - 1 - p.1.val = p.2.val by omega]
      have ha : ladderFactor a p.1.val ≠ 0 := by
        apply ne_of_gt
        apply Real.sqrt_pos.mpr
        exact mul_pos (by positivity) (sub_pos.mpr (by exact_mod_cast hi))
      change _ + _ = (0 : ℂ)
      unfold amplitude
      field_simp [ha]
      ring
    · have h := congrArg (fun v : Space a b => v p) hc
      change Z a b (E (highest r)) p - _ * E (highest r) p = E (highest r) p at h
      rw [total_projection] at h
      have hcoef : ((weight a p.1 + weight b p.2 : ℝ) : ℂ) - spin a b r / 2 - 1 ≠ 0 := by
        rw [spin_cast]
        push_cast [weight]
        intro he
        apply hp
        exact_mod_cast (show (p.1.val : ℂ) + p.2.val + 1 = r.val by linear_combination -he)
      exact (mul_eq_zero.mp (show _ * E (highest r) p = 0 by linear_combination h)).resolve_left hcoef

/-- Four product coordinates ordered ↑↑, ↑↓, ↓↑, ↓↓. -/
def halfVec (u x y d : ℂ) : Space 1 1 :=
  WithLp.toLp 2 fun p => (!![u,x; y,d] : Matrix (Fin 2) (Fin 2) ℂ) p.1 p.2

private theorem half_sum {K : Type*} [AddCommMonoid K] (f : ProductIndex 1 1 → K) :
    ∑ p, f p = (f (0,0) + f (0,1)) + (f (1,0) + f (1,1)) := by
  change ∑ p : Fin 2 × Fin 2, f p = _
  rw [Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two]

private theorem half_lower (u x y d : ℂ) :
    lowering (X 1 1) (Y 1 1) (halfVec u x y d) = halfVec 0 u u (x+y) := by
  rw [total_lowering]
  apply WithLp.ofLp_injective
  funext ⟨i,j⟩
  change (total (minus 1) (minus 1) *ᵥ _) (i,j) = _
  fin_cases i <;> fin_cases j <;>
    norm_num [total, minus_entry, amplitude, ladderFactor, halfVec, Matrix.mulVec, dotProduct, half_sum,
      kronecker_apply, Matrix.one_apply, Matrix.of_apply, add_comm]

private def halfTop (r : Channel 1 1) :=
  if r.val = 0 then halfVec 1 0 0 0 else halfVec 0 1 (-1) 0

def descendant (r : Channel a b) (k : ℕ) := rung (lowering (X a b) (Y a b)) (highest r) k

private theorem ends (r : Channel a b) :
    (∀ k ≤ spin a b r, descendant r k ≠ 0) ∧ descendant r (spin a b r + 1) = 0 := by
  obtain ⟨hn, hz, he⟩ := highest_spec r
  obtain ⟨n, hj, hne, hlast⟩ := quantized_ladder (relations a b) hn hz he
  have eq : spin a b r = n := by exact_mod_cast (show (spin a b r : ℂ) = n by linear_combination 2*hj)
  subst n
  exact ⟨hne, hlast⟩

private theorem z_desc (r : Channel a b) (k : ℕ) : Z a b (descendant r k) =
    ((spin a b r : ℂ) / 2 - k) • descendant r k :=
  descendant_weight (relations a b) (highest_spec r).2.1 k

def casimirValue (n : ℕ) : ℝ := (n : ℝ) / 2 * ((n : ℝ) / 2 + 1)

private theorem c_desc (r : Channel a b) (k : ℕ) : casimir (X a b) (Y a b) (Z a b)
    (descendant r k) = (casimirValue (spin a b r) : ℂ) • descendant r k := by
  simpa [casimirValue, descendant] using casimir_descendant (relations a b) (highest_spec r).2.1 (highest_spec r).2.2 k

private theorem value_inj : Function.Injective casimirValue := by
  intro n m he
  dsimp [casimirValue] at he
  rcases lt_trichotomy (n : ℝ) m with h|h|h
  · nlinarith [mul_self_lt_mul_self (show 0 ≤ (n : ℝ) by positivity) h]
  · exact_mod_cast h
  · nlinarith [mul_self_lt_mul_self (show 0 ≤ (m : ℝ) by positivity) h]

private theorem spin_inj : Function.Injective (spin a b) := by
  intro r s h
  have := r.isLt
  have := s.isLt
  apply Fin.ext
  unfold spin at h
  omega

private def ket (q : CoupledIndex a b) : Space a b := NormedSpace.normalize (descendant q.1 q.2.val)

private theorem normalize_eigen {T : End ℂ (Space a b)} {u : Space a b} {m : ℂ}
    (h : T u = m • u) : T (NormedSpace.normalize u) = m • NormedSpace.normalize u := by
  simp only [NormedSpace.normalize, ← Complex.coe_smul, map_smul, h]
  exact smul_comm _ _ _

private theorem ket_z (q : CoupledIndex a b) :
    Z a b (ket q) = (weight _ q.2 : ℂ) • ket q := by
  apply normalize_eigen
  simpa [weight] using z_desc q.1 q.2.val

private theorem ket_c (q : CoupledIndex a b) : casimir (X a b) (Y a b) (Z a b) (ket q) =
    (casimirValue (spin a b q.1) : ℂ) • ket q := normalize_eigen (c_desc q.1 _)

private theorem orth_eigen {T : End ℂ (Space a b)} (hs : T.IsSymmetric) {m n : ℝ}
    {v w : Space a b} (hv : T v = (m : ℂ) • v) (hw : T w = (n : ℂ) • w) (hne : m ≠ n) :
    inner ℂ v w = 0 := by
  have h := hs v w
  rw [hv, hw, inner_smul_left, inner_smul_right, conj_ofReal] at h
  exact (mul_eq_zero.mp (show ((m : ℂ)-n) * inner ℂ v w = 0 by linear_combination h)).resolve_left
    (sub_ne_zero.mpr (ofReal_injective.ne hne))

private theorem ket_orthonormal : Orthonormal ℂ (ket (a := a) (b := b)) := by
  constructor
  · intro q
    exact NormedSpace.norm_normalize ((ends q.1).1 _ (Nat.le_of_lt_succ q.2.isLt))
  · rintro ⟨r,i⟩ ⟨s,j⟩ h
    by_cases hrs : r = s
    · subst s
      apply orth_eigen (z_symmetric a b) (ket_z _) (ket_z _)
      intro he
      have hij : i = j := Fin.ext (by simpa [weight] using he)
      exact h (by subst j; rfl)
    · exact orth_eigen (casimir_symmetric a b) (ket_c _) (ket_c _) ((value_inj.comp spin_inj).ne hrs)

private theorem count_states : Fintype.card (CoupledIndex a b) = finrank ℂ (Space a b) := by
  rw [← Fintype.card_congr (labelEquiv a b)]
  exact finrank_euclideanSpace.symm

/-- Normalized descendants, with phase fixed by the positive first highest-weight coefficient. -/
def coupledBasis (a b : ℕ) : OrthonormalBasis (CoupledIndex a b) ℂ (Space a b) :=
  (basisOfOrthonormalOfCardEqFinrank ket_orthonormal count_states).toOrthonormalBasis
    (by simpa using (ket_orthonormal (a := a) (b := b)))

private theorem basis_ket (q : CoupledIndex a b) : coupledBasis a b q = ket q := by
  simp [coupledBasis, Basis.coe_toOrthonormalBasis]

theorem coupled_projection (q : CoupledIndex a b) : Z a b (coupledBasis a b q) =
    (weight _ q.2 : ℂ) • coupledBasis a b q := by simpa only [basis_ket] using ket_z q

theorem coupled_casimir (q : CoupledIndex a b) : casimir (X a b) (Y a b) (Z a b)
    (coupledBasis a b q) = (casimirValue (spin a b q.1) : ℂ) • coupledBasis a b q := by
  simpa only [basis_ket] using ket_c q

/-- Overlaps between uncoupled product states (rows) and coupled states (columns). -/
def cgMatrix (a b : ℕ) : Matrix (ProductIndex a b) (CoupledIndex a b) ℂ :=
  (EuclideanSpace.basisFun _ ℂ).toBasis.toMatrix (coupledBasis a b)

theorem cg_overlap (p : ProductIndex a b) (q : CoupledIndex a b) : cgMatrix a b p q =
    inner ℂ (EuclideanSpace.basisFun _ ℂ p) (coupledBasis a b q) := by
  rw [← OrthonormalBasis.repr_apply_apply]
  rfl

/-- Each coefficient can be evaluated by the highest-weight recurrence, followed by
the indicated number of lowering steps and a single normalization. -/
theorem cg_from_ladder (p : ProductIndex a b) (q : CoupledIndex a b) : cgMatrix a b p q =
    NormedSpace.normalize (rung (lowering (X a b) (Y a b)) (highest q.1) q.2.val) p := by
  rw [cg_overlap, EuclideanSpace.basisFun_inner, basis_ket]
  rfl

theorem cg_unitary (a b : ℕ) :
    (cgMatrix a b)ᴴ * cgMatrix a b = 1 ∧ cgMatrix a b * (cgMatrix a b)ᴴ = 1 :=
  ⟨OrthonormalBasis.toMatrix_orthonormalBasis_conjTranspose_mul_self _ _,
   OrthonormalBasis.toMatrix_orthonormalBasis_self_mul_conjTranspose _ _⟩

theorem magnetic_selection (p : ProductIndex a b) (q : CoupledIndex a b)
    (h : weight a p.1 + weight b p.2 ≠ weight _ q.2) : cgMatrix a b p q = 0 := by
  rw [cg_overlap]
  apply orth_eigen (z_symmetric a b) _ (coupled_projection q) h
  ext t
  rw [total_projection]
  by_cases he : t = p
  · subst t; rfl
  · simp [EuclideanSpace.basisFun_apply, Ne.symm he]

/-- The spin channel generated by one highest vector and its lowering ladder. -/
def multiplet (r : Channel a b) : Submodule ℂ (Space a b) :=
  Submodule.span ℂ (Set.range fun i : Level (spin a b r) => descendant r i.val)

private theorem desc_mem (r : Channel a b) (i : Level (spin a b r)) :
    descendant r i.val ∈ multiplet r := Submodule.subset_span ⟨i, rfl⟩

theorem multiplet_casimir (r : Channel a b) : multiplet r ≤
    (casimir (X a b) (Y a b) (Z a b)).eigenspace (casimirValue (spin a b r) : ℂ) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact Module.End.mem_eigenspace_iff.mpr (c_desc r i.val)

private theorem descendants_independent (r : Channel a b) :
    LinearIndependent ℂ (fun i : Level (spin a b r) => descendant r i.val) := by
  apply Module.End.eigenvectors_linearIndependent' (Z a b) (fun i : Level (spin a b r) =>
    (spin a b r : ℂ) / 2 - i.val)
  · intro i j h; exact Fin.ext (by simpa using h)
  · intro i; exact ⟨Module.End.mem_eigenspace_iff.mpr (z_desc r _), (ends r).1 _ (by omega)⟩

theorem multiplet_dimension (r : Channel a b) : finrank ℂ (multiplet r) = spin a b r + 1 := by
  unfold multiplet
  rw [finrank_span_eq_card (descendants_independent r), Fintype.card_fin]

theorem multiplets_orthogonal (a b : ℕ) : OrthogonalFamily ℂ
    (fun r : Channel a b => multiplet r) (fun r => (multiplet r).subtypeₗᵢ) := by
  intro r s hrs u v
  exact orth_eigen (casimir_symmetric a b)
    (Module.End.mem_eigenspace_iff.mp (multiplet_casimir r u.property))
    (Module.End.mem_eigenspace_iff.mp (multiplet_casimir s v.property)) ((value_inj.comp spin_inj).ne hrs)

theorem multiplet_direct_sum (a b : ℕ) : DirectSum.IsInternal (multiplet (a := a) (b := b)) := by
  apply (multiplets_orthogonal a b).isInternal_iff.mpr
  rw [Submodule.orthogonal_eq_bot_iff, eq_top_iff, ← (coupledBasis a b).toBasis.span_eq]
  apply Submodule.span_le.mpr
  rintro _ ⟨q,rfl⟩
  rw [OrthonormalBasis.coe_toBasis, basis_ket]
  apply (le_iSup (multiplet (a := a) (b := b)) q.1)
  unfold ket NormedSpace.normalize
  rw [← Complex.coe_smul]
  exact (multiplet q.1).smul_mem _ (desc_mem q.1 q.2)

/-- The channel in the tensor product itself, pulled back along product coordinates. -/
def tensorMultiplet (r : Channel a b) : Submodule ℂ (SpinSpace a ⊗[ℂ] SpinSpace b) :=
  (multiplet r).comap (productBasis a b).repr.toLinearEquiv.toLinearMap

theorem tensor_product_decomposition (a b : ℕ) :
    DirectSum.IsInternal (tensorMultiplet (a := a) (b := b)) ∧
    OrthogonalFamily ℂ (fun r : Channel a b => tensorMultiplet r)
      (fun r => (tensorMultiplet r).subtypeₗᵢ) := by
  let e := (productBasis a b).repr
  let order := (Submodule.orderIsoMapComap e.toLinearEquiv).symm
  obtain ⟨hind, hspan⟩ := (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mp
    (multiplet_direct_sum a b)
  constructor
  · apply (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mpr
    refine ⟨hind.map_orderIso order, ?_⟩
    change (⨆ r : Channel a b, order (multiplet r)) = ⊤
    rw [← order.map_iSup, hspan, order.map_top]
  · intro r s hrs v w
    change inner ℂ v.val w.val = 0
    rw [← e.inner_map_map]
    exact multiplets_orthogonal a b hrs ⟨e v.val,v.property⟩ ⟨e w.val,w.property⟩

theorem multiplet_invariant (r : Channel a b) :
    multiplet r ≤ (multiplet r).comap (X a b) ∧ multiplet r ≤ (multiplet r).comap (Y a b) ∧
    multiplet r ≤ (multiplet r).comap (Z a b) := by
  let S := multiplet r
  let E := raising (X a b) (Y a b)
  let F := lowering (X a b) (Y a b)
  have stable (T : End ℂ (Space a b)) (h : ∀ i : Level (spin a b r), T (descendant r i.val) ∈ S) :
      S ≤ S.comap T := Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact h i)
  have he : S ≤ S.comap E := by
    apply stable
    rintro ⟨k,hk⟩
    cases k with
    | zero => change E (highest r) ∈ S; rw [(highest_spec r).2.2]; exact S.zero_mem
    | succ k =>
      change raising (X a b) (Y a b) (rung _ _ (k+1)) ∈ S
      rw [raising_descendant (relations a b) (highest_spec r).2.1 (highest_spec r).2.2]
      exact S.smul_mem _ (desc_mem r ⟨k, by omega⟩)
  have hf : S ≤ S.comap F := by
    apply stable
    rintro ⟨k,hk⟩
    change descendant r (k+1) ∈ S
    by_cases h : k = spin a b r
    · rw [h, (ends r).2]; exact S.zero_mem
    · exact desc_mem r ⟨k+1, by omega⟩
  refine ⟨?_, ?_, stable _ (fun i => (z_desc r i.val) ▸ S.smul_mem _ (desc_mem r i))⟩
  · intro v hv
    have eq : (1 / 2 : ℂ) • (E v + F v) = X a b v := by
      simp only [E, F, raising, lowering, LinearMap.add_apply, LinearMap.sub_apply]; module
    change X a b v ∈ S
    exact eq ▸ S.smul_mem _ (S.add_mem (he hv) (hf hv))
  · intro v hv
    have eq : (-I / 2) • (E v - F v) = Y a b v := by
      simp only [E, F, raising, lowering, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply]
      match_scalars <;> ring_nf; norm_num [I_sq]
    change Y a b v ∈ S
    exact eq ▸ S.smul_mem _ (S.sub_mem (he hv) (hf hv))

/-- The restriction to a channel has every projection from J down to -J exactly once. -/
theorem multiplet_projection_spectrum (r : Channel a b) (m : ℂ) :
    Module.End.HasEigenvalue ((Z a b).restrict (p := multiplet r) (q := multiplet r)
      (fun _ hv => (multiplet_invariant r).2.2 hv)) m ↔
      ∃ i : Level (spin a b r), (weight _ i : ℂ) = m := by
  let B : Basis (Level (spin a b r)) ℂ (multiplet r) := Basis.span (descendants_independent r)
  let T : End ℂ (multiplet r) := (Z a b).restrict (fun _ hv => (multiplet_invariant r).2.2 hv)
  let d (i : Level (spin a b r)) : ℂ := weight _ i
  have eq : T = Matrix.toLin B B (diagonal d) := by
    apply B.ext
    intro i
    rw [(hasEigenvector_toLin_diagonal d i B).apply_eq_smul]
    apply Subtype.ext
    change Z a b (B i).val = d i • (B i).val
    rw [show (B i).val = descendant r i.val from Basis.coe_span_apply (descendants_independent r) i]
    simpa [d, weight] using z_desc r i.val
  change T.HasEigenvalue m ↔ _
  rw [eq, hasEigenvalue_toLin_diagonal_iff]

/-- Every nonzero invariant subspace of a channel contains a complete ladder of the
same length: its highest Casimir eigenvalue determines its spin. -/
theorem multiplet_irreducible (r : Channel a b) (S : Submodule ℂ (Space a b))
    (hle : S ≤ multiplet r) (hne : S ≠ ⊥) (hx : S ≤ S.comap (X a b))
    (hy : S ≤ S.comap (Y a b)) (hz : S ≤ S.comap (Z a b)) : S = multiplet r := by
  let x : End ℂ S := (X a b).restrict (fun _ hv => hx hv)
  let y : End ℂ S := (Y a b).restrict (fun _ hv => hy hv)
  let z : End ℂ S := (Z a b).restrict (fun _ hv => hz hv)
  have h := relations a b
  have hs : Cartesian x y z := by
    constructor
    · apply LinearMap.ext; intro v; apply Subtype.ext; exact LinearMap.congr_fun h.xy v.val
    · apply LinearMap.ext; intro v; apply Subtype.ext; exact LinearMap.congr_fun h.yz v.val
    · apply LinearMap.ext; intro v; apply Subtype.ext; exact LinearMap.congr_fun h.zx v.val
  let : Nontrivial S := Submodule.nontrivial_iff_ne_bot.mpr hne
  obtain ⟨j,v,hv,hzv,hev⟩ := exists_highest_weight hs
  obtain ⟨n,rfl,hn,_⟩ := quantized_ladder hs hv hzv hev
  have hc := casimir_descendant hs hzv hev 0
  have hw := Module.End.mem_eigenspace_iff.mp (multiplet_casimir r (hle v.property))
  have hr : casimir (X a b) (Y a b) (Z a b) v.val = (casimirValue n : ℂ) • v.val := by
    have eq := congrArg Subtype.val hc
    simpa [casimirValue, rung, casimir, x,y,z, sq] using eq
  have hsval : n = spin a b r := by
    apply value_inj
    apply ofReal_injective
    apply (smul_left_injective ℂ (show v.val ≠ 0 from fun h => hv (Subtype.ext h)))
    exact hr.symm.trans hw
  have li : LinearIndependent ℂ (fun i : Level n => rung (lowering x y) v i.val) := by
    apply Module.End.eigenvectors_linearIndependent' z (fun i : Level n => (n : ℂ)/2-i.val)
    · intro i k he; exact Fin.ext (by simpa using he)
    · intro i; exact ⟨Module.End.mem_eigenspace_iff.mpr (descendant_weight hs hzv _), hn _ (by omega)⟩
  apply Submodule.eq_of_le_of_finrank_le hle
  rw [multiplet_dimension, ← hsval]
  simpa [Level] using li.fintype_card_le_finrank

theorem column_orthogonality (q q' : CoupledIndex a b) :
    ∑ p, star (cgMatrix a b p q) * cgMatrix a b p q' = if q = q' then 1 else 0 :=
  congrFun (congrFun (cg_unitary a b).1 q) q'

theorem row_orthogonality (p p' : ProductIndex a b) :
    ∑ q, cgMatrix a b p q * star (cgMatrix a b p' q) = if p = p' then 1 else 0 :=
  congrFun (congrFun (cg_unitary a b).2 p) p'

private theorem norm_halfVec (u x y d : ℂ) : ‖halfVec u x y d‖ =
    Real.sqrt ((‖u‖ ^ 2 + ‖x‖ ^ 2) + (‖y‖ ^ 2 + ‖d‖ ^ 2)) := by
  rw [EuclideanSpace.norm_eq, half_sum]
  rfl

private theorem normalize_halfVec (u x y d : ℂ) :
    NormedSpace.normalize (halfVec u x y d) =
      let s : ℂ := (‖halfVec u x y d‖⁻¹ : ℝ)
      halfVec (s*u) (s*x) (s*y) (s*d) := by
  ext ⟨i,j⟩
  fin_cases i <;> fin_cases j <;> rfl

/-- For ½ ⊗ ½ the triplet (M = 1,0,-1) and singlet columns in the product
basis (↑↑, ↑↓, ↓↑, ↓↓), with the singlet phase positive on ↑↓. -/
theorem two_spin_half_coefficients (p : ProductIndex 1 1) (q : CoupledIndex 1 1) :
    cgMatrix 1 1 p q =
      let s : ℂ := (1 / Real.sqrt 2 : ℝ)
      (if q.1.val = 0 then
        if q.2.val = 0 then halfVec 1 0 0 0
        else if q.2.val = 1 then halfVec 0 s s 0 else halfVec 0 0 0 1
       else halfVec 0 s (-s) 0) p := by
  rw [cg_overlap, EuclideanSpace.basisFun_inner, basis_ket]
  have top (r : Channel 1 1) : highest r = halfTop r := by
    ext ⟨i,j⟩
    fin_cases r <;> fin_cases i <;> fin_cases j <;>
      norm_num [highest, slice, halfTop, halfVec, topCoefficient, ladderFactor, Matrix.of_apply]
  rcases q with ⟨r,k⟩
  fin_cases r <;> fin_cases k <;>
    norm_num [ket, descendant, top, halfTop, rung, half_lower, normalize_halfVec, norm_halfVec]

end Coupling

end
end FormalChem.QuantumChemistry.ClebschGordan
