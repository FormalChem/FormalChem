import FormalChem.QuantumChemistry.ClebschGordan

/-!
# Wigner–Eckart theorem

Spin and rank labels are doubled. The component indexed by `q` has projection
`weight b q`. Reduced elements multiply the normalized Clebsch–Gordan column
directly (there is no extra dimension factor).
-/

namespace FormalChem.QuantumChemistry.WignerEckart

noncomputable section

open Complex Matrix Chemlib.QuantumChemistry.AngularMomentum ClebschGordan
open scoped Kronecker InnerProductSpace ComplexConjugate

attribute [local instance 100] LieRing.ofAssociativeRing

variable {a b c : ℕ}

/-- Racah's three commutator identities for a family of rectangular matrices.
At either end of a ladder the corresponding amplitude vanishes. -/
structure SphericalTensor (a b c : ℕ) where
  component : Level b → Matrix (Level c) (Level a) ℂ
  projection (q) : zAxis c * component q - component q * zAxis a =
    (weight b q : ℂ) • component q
  raising (q) : plus c * component q - component q * plus a =
    (amplitude b (q-1) : ℂ) • component (q-1)
  lowering (q) : minus c * component q - component q * minus a =
    (amplitude b q : ℂ) • component (q+1)

private theorem minus_apply (n : ℕ) (i j : Level n) :
    minus n i j = if j = i - 1 then (amplitude n j : ℂ) else 0 := by
  simp only [minus, plus, conjTranspose_apply, eq_sub_iff_add_eq]
  by_cases h : i = j + 1 <;> simp [h, eq_comm]

private theorem amp_pos {n k : ℕ} (h : k < n) : 0 < ladderFactor n k := by
  apply Real.sqrt_pos.mpr
  exact mul_pos (by positivity) (sub_pos.mpr (by exact_mod_cast h))

/-- Transpose one output row into product coordinates. In the real ladder convention
transposition exchanges raising and lowering without conjugating the tensor entries. -/
private def row (T : SphericalTensor a b c) (o : Level c) : Space a b :=
  WithLp.toLp 2 fun p => T.component p.2 o p.1

theorem magnetic_selection_rule (T : SphericalTensor a b c) (o : Level c)
    (p : ProductIndex a b) (h : weight c o ≠ weight a p.1 + weight b p.2) :
    T.component p.2 o p.1 = 0 := by
  have e := congrFun (congrFun (T.projection p.2) o) p.1
  simp only [zAxis, Matrix.sub_apply, diagonal_mul, mul_diagonal, Matrix.smul_apply,
    smul_eq_mul] at e
  have hn := sub_ne_zero.mpr (ofReal_injective.ne h)
  exact (mul_eq_zero.mp (show ((weight c o : ℂ) - ↑(weight a p.1 + weight b p.2)) *
    T.component p.2 o p.1 = 0 by push_cast; linear_combination e)).resolve_left hn

private theorem row_weight (T : SphericalTensor a b c) (o : Level c) :
    Z a b (row T o) = (weight c o : ℂ) • row T o := by
  ext p
  rw [total_projection]
  change _ * T.component p.2 o p.1 = _ * T.component p.2 o p.1
  by_cases h : weight c o = weight a p.1 + weight b p.2
  · rw [h]
  · rw [magnetic_selection_rule T o p h, mul_zero, mul_zero]

private theorem raise_row (T : SphericalTensor a b c) (o : Level c) :
    raising (X a b) (Y a b) (row T o) = (amplitude c (o-1) : ℂ) • row T (o-1) := by
  ext ⟨i,q⟩
  rw [total_raising]
  change ((plus a ⊗ₖ 1 + 1 ⊗ₖ plus b) *ᵥ WithLp.ofLp (row T o)) (i,q) = _
  rw [Matrix.add_mulVec]
  have e := congrFun (congrFun (T.lowering q) o) i
  have shift (j : Level a) : i = j - 1 ↔ j = i + 1 := by
    rw [eq_sub_iff_add_eq, eq_comm]
  simp [Matrix.mul_apply, minus_apply, ite_mul, mul_ite, shift] at e
  simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, plus, Matrix.one_apply,
    ite_mul, mul_ite, row]
  linear_combination -e

private theorem lower_row (T : SphericalTensor a b c) (o : Level c) :
    lowering (X a b) (Y a b) (row T o) = (amplitude c o : ℂ) • row T (o+1) := by
  ext ⟨i,q⟩
  rw [total_lowering]
  change ((minus a ⊗ₖ 1 + 1 ⊗ₖ minus b) *ᵥ WithLp.ofLp (row T o)) (i,q) = _
  rw [Matrix.add_mulVec]
  have e := congrFun (congrFun (T.raising q) o) i
  have shift (j : Level a) : i = j + 1 ↔ j = i - 1 := by
    rw [eq_sub_iff_add_eq, eq_comm]
  simp [Matrix.mul_apply, plus, ite_mul, mul_ite, shift] at e
  simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, minus_apply, Matrix.one_apply,
    ite_mul, mul_ite, row]
  linear_combination -e

private theorem top_killed (T : SphericalTensor a b c) :
    raising (X a b) (Y a b) (row T 0) = 0 := by
  have h : (0 : Level c) - 1 = Fin.last c := sub_eq_iff_eq_add.mpr (by simp)
  simp [raise_row, h, amplitude, ladderFactor]

private theorem adjoint_raise :
    (raising (X a b) (Y a b)).adjoint = lowering (X a b) (Y a b) := by
  rw [total_raising, total_lowering, ← toEuclideanLin_conjTranspose_eq_adjoint]
  simp [total, conjTranspose_kronecker, minus]

private theorem cg_ket (s : CoupledIndex a b) :
    coupledBasis a b s = NormedSpace.normalize (descendant s.1 s.2.val) := by
  ext p
  simpa only [descendant, cg_overlap, EuclideanSpace.basisFun_inner] using cg_from_ladder p s

/-- The highest output row is orthogonal to every lowered ket by adjointness.
Among highest kets its projection eigenvalue selects a single spin channel. -/
private theorem top_orth (T : SphericalTensor a b c) (s : CoupledIndex a b)
    (h : spin a b s.1 ≠ c ∨ s.2.val ≠ 0) :
    inner ℂ (coupledBasis a b s) (row T 0) = 0 := by
  rcases s with ⟨r,⟨k,hk⟩⟩
  cases k with
  | zero =>
    have hn : spin a b r ≠ c := h.resolve_right (by simp)
    have hs : (Z a b).IsSymmetric := by
      intro v w
      rw [PiLp.inner_apply, PiLp.inner_apply]
      apply Finset.sum_congr rfl
      intro p _
      simp [total_projection, RCLike.inner_apply, mul_assoc, mul_left_comm]
    have eq := hs (coupledBasis a b ⟨r,⟨0,hk⟩⟩) (row T 0)
    rw [coupled_projection, row_weight, inner_smul_left, inner_smul_right, conj_ofReal] at eq
    have ne : (weight (spin a b r) ⟨0,hk⟩ : ℂ) ≠ weight c 0 := by
      simpa [weight] using hn
    exact (mul_eq_zero.mp (show (_ - _) * inner ℂ _ _ = 0 by linear_combination eq)).resolve_left
      (sub_ne_zero.mpr ne)
  | succ k =>
    rw [cg_ket]
    change inner ℂ (NormedSpace.normalize (lowering (X a b) (Y a b) (descendant r k))) _ = 0
    rw [NormedSpace.normalize, ← Complex.coe_smul, inner_smul_left, ← adjoint_raise,
      LinearMap.adjoint_inner_left, top_killed, inner_zero_right, mul_zero]

private theorem spin_injective : Function.Injective (spin a b) := by
  intro r s h
  have := r.isLt
  have := s.isLt
  apply Fin.ext
  unfold spin at h
  omega

private theorem top_factor (r : Channel a b) (T : SphericalTensor a b (spin a b r)) :
    ∃ R : ℂ, row T 0 = R • coupledBasis a b ⟨r,0⟩ := by
  let B := coupledBasis a b
  let s : CoupledIndex a b := ⟨r,0⟩
  refine ⟨B.repr (row T 0) s, ?_⟩
  rw [← B.sum_repr (row T 0)]
  conv_rhs => rw [B.sum_repr]
  apply Finset.sum_eq_single s
  · intro t _ hts
    have h : spin a b t.1 ≠ spin a b r ∨ t.2.val ≠ 0 := by
      by_contra! hc
      obtain ⟨u,i⟩ := t
      obtain rfl := spin_injective hc.1
      exact hts (by congr 1; exact Fin.ext hc.2)
    rw [OrthonormalBasis.repr_apply_apply, top_orth T _ h, zero_smul]
  · simp

private theorem product_cartesian : Cartesian (X a b) (Y a b) (Z a b) := by
  let g := toLpLinAlgEquiv (n := ProductIndex a b) (R := ℂ) 2
  have transport {A B C : Matrix (ProductIndex a b) (ProductIndex a b) ℂ}
      (h : ⁅A,B⁆ = I • C) : ⁅g A,g B⁆ = I • g C := by
    simpa only [Ring.lie_def, map_sub, map_mul, map_smul] using congrArg g h
  have h := total_cartesian a b
  exact ⟨transport h.xy, transport h.yz, transport h.zx⟩

private theorem ket_step (r : Channel a b) (i : Level (spin a b r))
    (hi : i.val < spin a b r) :
    lowering (X a b) (Y a b) (coupledBasis a b ⟨r,i⟩) =
      (amplitude _ i : ℂ) • coupledBasis a b ⟨r,i+1⟩ := by
  let v := descendant r i.val
  let F := lowering (X a b) (Y a b)
  let E := raising (X a b) (Y a b)
  let t := amplitude (spin a b r) i
  have ht : 0 < t := amp_pos hi
  have tsq : t ^ 2 = ((i.val : ℝ) + 1) * (spin a b r - (i.val : ℝ)) :=
    Real.sq_sqrt (mul_nonneg (by positivity) (sub_nonneg.mpr (by exact_mod_cast hi.le)))
  have he : E (F v) = ((t ^ 2 : ℝ) : ℂ) • v := by
    rw [tsq]
    change raising (X a b) (Y a b) (rung _ _ (i.val + 1)) = _
    rw [raising_descendant product_cartesian (highest_spec r).2.1 (highest_spec r).2.2]
    congr 1
    push_cast
    ring
  have eq : inner ℂ (F v) (F v) = inner ℂ v (E (F v)) := by
    change inner ℂ (lowering (X a b) (Y a b) v) (F v) = _
    rw [← adjoint_raise, LinearMap.adjoint_inner_left]
  rw [he, inner_smul_right, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at eq
  have hsq : ‖F v‖ ^ 2 = t ^ 2 * ‖v‖ ^ 2 := by
    apply Complex.ofReal_injective
    push_cast
    change (‖F v‖ : ℂ) ^ 2 = (↑(t ^ 2) : ℂ) * (‖v‖ : ℂ) ^ 2 at eq
    simpa only [ofReal_pow] using eq
  have hn : ‖F v‖ = t * ‖v‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg ht.le (norm_nonneg _))).mp
    rw [mul_pow, hsq]
  rw [cg_ket, cg_ket]
  simp only [Fin.val_add_one_of_lt (show i < Fin.last _ from hi)]
  change F (NormedSpace.normalize v) = (t : ℂ) • NormedSpace.normalize (F v)
  rw [NormedSpace.normalize, NormedSpace.normalize, ← Complex.coe_smul, map_smul,
    Complex.coe_smul, Complex.coe_smul, smul_smul, hn]
  field_simp [ht.ne']

private theorem propagate (T : SphericalTensor a b c) (Q : Level c → Space a b)
    (h0 : row T 0 = Q 0)
    (hs : ∀ i : Level c, i.val < c → lowering (X a b) (Y a b) (Q i) =
      (amplitude c i : ℂ) • Q (i+1)) (i : Level c) : row T i = Q i := by
  induction i using Fin.induction with
  | zero => exact h0
  | succ i ih =>
    have hi : i.castSucc.val < c := i.isLt
    have eq := congrArg (fun v : Space a b => lowering (X a b) (Y a b) v) ih
    rw [lower_row, hs _ hi, Fin.coeSucc_eq_succ] at eq
    exact (smul_right_injective _ (ofReal_ne_zero.mpr (amp_pos hi).ne')) eq

private theorem rows_factor (r : Channel a b) (T : SphericalTensor a b (spin a b r))
    {R : ℂ} (h0 : row T 0 = R • coupledBasis a b ⟨r,0⟩) (i : Level (spin a b r)) :
    row T i = R • coupledBasis a b ⟨r,i⟩ := by
  apply propagate T (fun i => R • coupledBasis a b ⟨r,i⟩) h0 _ i
  intro l hl
  rw [map_smul, ket_step r l hl, smul_comm]

/-- Every admissible channel has one reduced element shared by all magnetic components. -/
theorem wigner_eckart (r : Channel a b) (T : SphericalTensor a b (spin a b r)) :
    ∃! R : ℂ, ∀ (o : Level (spin a b r)) (p : ProductIndex a b),
      T.component p.2 o p.1 = cgMatrix a b p ⟨r,o⟩ * R := by
  obtain ⟨R,h⟩ := top_factor r T
  have fac (o : Level (spin a b r)) (p : ProductIndex a b) :
      T.component p.2 o p.1 = cgMatrix a b p ⟨r,o⟩ * R := by
    rw [cg_overlap, EuclideanSpace.basisFun_inner, mul_comm]
    exact congrArg (fun v : Space a b => v p) (rows_factor r T h o)
  refine ⟨R, fac, ?_⟩
  intro S hS
  let q : CoupledIndex a b := ⟨r,0⟩
  have nonzero : ∃ p, cgMatrix a b p q ≠ 0 := by
    by_contra! hz
    simpa [hz] using column_orthogonality q q
  obtain ⟨p,hp⟩ := nonzero
  exact mul_left_cancel₀ hp ((hS 0 p).symm.trans (fac 0 p))

theorem forbidden_channel (T : SphericalTensor a b c) (h : ∀ r : Channel a b, spin a b r ≠ c)
    (o : Level c) (p : ProductIndex a b) : T.component p.2 o p.1 = 0 := by
  have h0 : row T 0 = 0 := by
    rw [← (coupledBasis a b).sum_repr (row T 0)]
    apply Finset.sum_eq_zero
    intro s _
    rw [OrthonormalBasis.repr_apply_apply, top_orth T s (Or.inl (h s.1)), zero_smul]
  have eq := propagate T (fun _ => 0) h0 (by simp) o
  exact congrArg (fun v : Space a b => v p) eq

theorem triangle_selection_rule (T : SphericalTensor a b c)
    (h : c < a-b + (b-a) ∨ a+b < c) (o : Level c) (p : ProductIndex a b) :
    T.component p.2 o p.1 = 0 := by
  apply forbidden_channel T _ o p
  intro r
  have := r.isLt
  unfold spin
  omega

/-- The cross-multiplied ratio also covers a vanishing reduced element. -/
theorem orientation_independence (r : Channel a b) (T : SphericalTensor a b (spin a b r))
    (o l : Level (spin a b r)) (p t : ProductIndex a b) :
    T.component p.2 o p.1 * cgMatrix a b t ⟨r,l⟩ =
      T.component t.2 l t.1 * cgMatrix a b p ⟨r,o⟩ := by
  obtain ⟨R,h,_⟩ := wigner_eckart r T
  rw [h o p, h l t]
  ring

theorem component_ratio (r : Channel a b) (T : SphericalTensor a b (spin a b r))
    (o l : Level (spin a b r)) (p t : ProductIndex a b)
    (ht : T.component t.2 l t.1 ≠ 0) (hg : cgMatrix a b t ⟨r,l⟩ ≠ 0) :
    T.component p.2 o p.1 / T.component t.2 l t.1 =
      cgMatrix a b p ⟨r,o⟩ / cgMatrix a b t ⟨r,l⟩ :=
  (div_eq_div_iff ht hg).mpr ((orientation_independence r T o l p t).trans (mul_comm _ _))

theorem scalar_spin_selection (T : SphericalTensor a 0 c) (h : a ≠ c) (o : Level c)
    (p : ProductIndex a 0) : T.component p.2 o p.1 = 0 := by
  apply forbidden_channel T _ o p
  intro r
  have := r.isLt
  simpa [spin, show r.val = 0 by omega] using h

/-- A rank-zero operator on one irrep is a scalar matrix, including spin zero. -/
theorem scalar_operator (T : SphericalTensor a 0 a) :
    ∃ R : ℂ, ∀ q, T.component q = R • (1 : Matrix (Level a) (Level a) ℂ) := by
  refine ⟨T.component 0 0 0, ?_⟩
  intro q
  obtain rfl : q = 0 := Fin.ext (by have := q.isLt; omega)
  have diag (i : Level a) : T.component 0 i i = T.component 0 0 0 := by
    induction i using Fin.induction with
    | zero => rfl
    | succ i ih =>
      have e := congrFun (congrFun (T.raising 0) i.castSucc) i.succ
      have shift (j : Level a) : i.succ = j + 1 ↔ j = i.castSucc := by
        rw [← Fin.coeSucc_eq_succ]
        exact (add_left_inj _).trans eq_comm
      have hz : amplitude 0 (0 : Level 0) = 0 := by norm_num [amplitude, ladderFactor]
      simp [Matrix.mul_apply, plus, ite_mul, mul_ite, shift, Fin.coeSucc_eq_succ, hz] at e
      have hne : (amplitude a i.castSucc : ℂ) ≠ 0 := ofReal_ne_zero.mpr (amp_pos i.isLt).ne'
      exact (mul_left_cancel₀ hne (show (amplitude a i.castSucc : ℂ) * T.component 0 i.succ i.succ =
        _ * T.component 0 i.castSucc i.castSucc by linear_combination e)).trans ih
  ext o i
  by_cases h : o = i
  · subst o
    simpa using diag i
  · have hw : weight a o ≠ weight a i + weight 0 0 := by
      simp [weight, Fin.ext_iff] at h ⊢
      exact h
    simpa [Matrix.one_apply, h] using magnetic_selection_rule T o (i,0) hw

theorem dipole_selection_rules (T : SphericalTensor a 2 c) (o : Level c)
    (p : ProductIndex a 2) (h : T.component p.2 o p.1 ≠ 0) :
    (c+2 = a ∨ c = a ∨ c = a+2) ∧
    (weight c o - weight a p.1 = -1 ∨ weight c o - weight a p.1 = 0 ∨
      weight c o - weight a p.1 = 1) ∧ (a ≠ 0 ∨ c ≠ 0) := by
  have chan : ∃ r : Channel a 2, spin a 2 r = c := by
    by_contra! hn
    exact h (forbidden_channel T hn o p)
  obtain ⟨r,hr⟩ := chan
  have := r.isLt
  unfold spin at hr
  have hw : weight c o = weight a p.1 + weight 2 p.2 := by
    by_contra hn
    exact h (magnetic_selection_rule T o p hn)
  refine ⟨by omega, ?_, by omega⟩
  rw [hw, add_sub_cancel_left]
  obtain ⟨i,q⟩ := p
  fin_cases q <;> norm_num [weight]

/-- Spherical components in descending order of projection, with ℏ = 1. -/
def angularComponent (n : ℕ) : Level 2 → Matrix (Level n) (Level n) ℂ :=
  ![(-(1 / Real.sqrt 2 : ℝ) : ℂ) • plus n, zAxis n, ((1 / Real.sqrt 2 : ℝ) : ℂ) • minus n]

private theorem spin_brackets (n : ℕ) :
    ⁅zAxis n, plus n⁆ = plus n ∧ ⁅zAxis n, minus n⁆ = -minus n ∧
    ⁅plus n, minus n⁆ = zAxis n + zAxis n := by
  have hp : raising (xAxis n) (yAxis n) = plus n := by
    change (1/2 : ℂ) • (plus n + minus n) + I • ((-I/2 : ℂ) • (plus n - minus n)) = _
    simp only [smul_smul, smul_add, smul_sub]
    match_scalars <;> ring_nf <;> norm_num [I_sq]
  have hm : lowering (xAxis n) (yAxis n) = minus n := by
    change (1/2 : ℂ) • (plus n + minus n) - I • ((-I/2 : ℂ) • (plus n - minus n)) = _
    simp only [smul_smul, smul_add, smul_sub]
    match_scalars <;> ring_nf <;> norm_num [I_sq]
  have h := spin_cartesian n
  exact ⟨hp ▸ projection_raising h, hm ▸ projection_lowering h,
    by simpa only [hp, hm] using ladder_commutator h⟩

/-- The angular momentum operator itself satisfies all three Racah commutators. -/
def angularMomentumTensor (n : ℕ) : SphericalTensor n 2 n := by
  obtain ⟨hzp,hzm,hpm⟩ := spin_brackets n
  have hpz : ⁅plus n, zAxis n⁆ = -plus n := by rw [← lie_skew (plus n), hzp]
  have hmz : ⁅minus n, zAxis n⁆ = minus n := by rw [← lie_skew (minus n), hzm, neg_neg]
  have hmp : ⁅minus n, plus n⁆ = -(zAxis n + zAxis n) := by rw [← lie_skew (minus n), hpm]
  have hs : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have hn : (Real.sqrt 2 : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by positivity)
  refine ⟨angularComponent n, ?_, ?_, ?_⟩ <;> intro q
  · change ⁅zAxis n, angularComponent n q⁆ = _
    fin_cases q <;> norm_num [angularComponent, weight, lie_smul, hzp, hzm,
      smul_smul, lie_self]
  · change ⁅plus n, angularComponent n q⁆ = _
    fin_cases q <;> norm_num [angularComponent, amplitude, ladderFactor, lie_smul, hpm, hpz,
      smul_add, smul_smul, lie_self]
    match_scalars
    field_simp [hn]
    ring_nf
    change (2 : ℂ) = (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ)
    rw [← pow_two, hs]
  · change ⁅minus n, angularComponent n q⁆ = _
    fin_cases q <;> norm_num [angularComponent, amplitude, ladderFactor, lie_smul, hmp, hmz,
      smul_add, smul_smul, lie_self, smul_neg]
    match_scalars
    field_simp [hn]
    ring_nf
    change (2 : ℂ) = (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ)
    rw [← pow_two, hs]

/-- A nonzero matrix element of the explicit Racah tensor for every positive spin. -/
theorem angular_momentum_witness {n : ℕ} (hn : 0 < n) :
    (angularMomentumTensor n).component = angularComponent n ∧
      (angularMomentumTensor n).component 1 0 0 ≠ 0 := by
  refine ⟨rfl, ?_⟩
  change zAxis n 0 0 ≠ 0
  simp [zAxis, weight, hn.ne']

/-- The middle channel in the product with a vector irrep exists for every positive spin. -/
def vectorChannel (n : ℕ) (hn : 0 < n) : Channel n 2 := ⟨1, by omega⟩

private theorem vector_spin {n : ℕ} (hn : 0 < n) : spin n 2 (vectorChannel n hn) = n := by
  simp [spin, vectorChannel]

/-- The upstream CG coefficient with the output magnetic label transported along
the equality of the input and output spin in the middle vector channel. -/
def vectorCG {n : ℕ} (hn : 0 < n) (o : Level n) (p : ProductIndex n 2) : ℂ :=
  cgMatrix n 2 p ⟨vectorChannel n hn, Fin.cast (by rw [vector_spin]) o⟩

private theorem factor_at_spin (r : Channel a b) (h : spin a b r = c)
    (T : SphericalTensor a b c) :
    ∃! R : ℂ, ∀ (o : Level c) (p : ProductIndex a b),
      T.component p.2 o p.1 = cgMatrix a b p ⟨r, Fin.cast (by rw [h]) o⟩ * R := by
  subst c
  exact wigner_eckart r T

private theorem angular_top_norm (n : ℕ) :
    ‖row (angularMomentumTensor n) 0‖ = Real.sqrt (casimirValue n) := by
  rw [EuclideanSpace.norm_eq]
  congr 1
  rw [Fintype.sum_prod_type]
  change (∑ i : Level n, ∑ q : Fin 3, ‖angularComponent n q 0 i‖ ^ 2) = _
  simp only [Fin.sum_univ_three, angularComponent, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.smul_apply, smul_eq_mul]
  have hz : amplitude n ((0 : Level n)-1) = 0 := by
    have h : (0 : Level n) - 1 = Fin.last n := sub_eq_iff_eq_add.mpr (by simp)
    simp [h, amplitude, ladderFactor]
  have hm (i : Level n) : minus n 0 i = 0 := by
    rw [minus_apply]
    split_ifs with hi
    · rw [hi, hz, ofReal_zero]
    · rfl
  have hp (i : Level n) : ‖(-(1 / Real.sqrt 2 : ℝ) : ℂ) * plus n 0 i‖ ^ 2 =
      if i = 1 then ((1 / Real.sqrt 2) * Real.sqrt n) ^ 2 else 0 := by
    by_cases hi : i = 1
    · simp [hi, plus, amplitude, ladderFactor, abs_of_nonneg (Real.sqrt_nonneg _)]
    · simp [plus, hi]
  have hd (i : Level n) : ‖zAxis n 0 i‖ ^ 2 = if i = 0 then ((n : ℝ)/2)^2 else 0 := by
    by_cases hi : i = 0 <;> simp [hi, zAxis, weight, eq_comm]
  change (∑ i : Level n, (‖(-(1 / Real.sqrt 2 : ℝ) : ℂ) * plus n 0 i‖ ^ 2 +
    ‖zAxis n 0 i‖ ^ 2 + ‖((1 / Real.sqrt 2 : ℝ) : ℂ) * minus n 0 i‖ ^ 2)) = _
  simp only [hm, mul_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, add_zero, hp, hd, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]
  rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (Nat.cast_nonneg n)]
  unfold casimirValue
  ring

private theorem vector_top_entry {n : ℕ} (hn : 0 < n) :
    vectorCG hn 0 (0,1) = ((‖highest (vectorChannel n hn)‖⁻¹ : ℝ) : ℂ) := by
  rw [vectorCG, cg_from_ladder]
  change NormedSpace.normalize (highest (vectorChannel n hn)) (0,1) = _
  have he : highest (vectorChannel n hn) (0,1) = 1 := by
    change (if h : (0 : Level n).val + (1 : Level 2).val = (vectorChannel n hn).val
      then topCoefficient n 2 (vectorChannel n hn).val (0 : Level n).val else 0) = 1
    simp [vectorChannel, topCoefficient]
  simp [NormedSpace.normalize, ← Complex.coe_smul, PiLp.smul_apply, he]

/-- In the direct-CG convention the reduced angular momentum is √(j(j+1)). -/
theorem angular_momentum_reduced {n : ℕ} (hn : 0 < n) (o : Level n) (p : ProductIndex n 2) :
    angularComponent n p.2 o p.1 = vectorCG hn o p * (Real.sqrt (casimirValue n) : ℂ) := by
  let J := angularMomentumTensor n
  let r := vectorChannel n hn
  obtain ⟨R,hR,_⟩ := factor_at_spin r (vector_spin hn) J
  change ∀ o p, angularComponent n p.2 o p.1 = vectorCG hn o p * R at hR
  have htop := hR 0 (0,1)
  rw [vector_top_entry] at htop
  change zAxis n 0 0 = _ at htop
  simp only [zAxis, diagonal_apply_eq, weight, Fin.val_zero, Nat.cast_zero, sub_zero,
    ofReal_div, ofReal_natCast, ofReal_ofNat, ofReal_inv] at htop
  have hnrm : ‖highest r‖ ≠ 0 := norm_ne_zero_iff.mpr (highest_spec r).1
  have hr : R = ((n : ℝ) / 2 * ‖highest r‖ : ℝ) := by
    push_cast
    change (n : ℂ)/2 = (↑‖highest r‖ : ℂ)⁻¹ * R at htop
    field_simp [ofReal_ne_zero.mpr hnrm] at htop
    linear_combination -htop / 2
  let s : CoupledIndex n 2 := ⟨r,Fin.cast (by rw [vector_spin]) (0 : Level n)⟩
  have hrow : row J 0 = R • coupledBasis n 2 s := by
    ext t
    have e := hR 0 t
    change angularComponent n t.2 0 t.1 = R * coupledBasis n 2 s t
    rw [e, vectorCG, cg_overlap, EuclideanSpace.basisFun_inner, mul_comm]
  have eq := congrArg norm hrow
  rw [angular_top_norm, norm_smul, (coupledBasis n 2).orthonormal.1 s, mul_one] at eq
  have hpos : 0 ≤ (n : ℝ)/2 * ‖highest r‖ := by positivity
  rw [hr, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hpos] at eq
  rw [hR, hr, eq]

/-- Landé projection within a fixed spin multiplet, in all three spherical components. -/
theorem lande_projection {n : ℕ} (T : SphericalTensor n 2 n) :
    ∃ s : ℂ, ∀ q o i, T.component q o i = s * angularComponent n q o i := by
  by_cases hn : 0 < n
  · obtain ⟨R,hR,_⟩ := factor_at_spin (vectorChannel n hn) (vector_spin hn) T
    have hpos : 0 < casimirValue n := by
      unfold casimirValue
      positivity
    have hz := ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hpos).ne'
    refine ⟨R / (Real.sqrt (casimirValue n) : ℂ), ?_⟩
    intro q o i
    rw [hR o (i,q), angular_momentum_reduced hn o (i,q)]
    change vectorCG hn o (i,q) * R = _
    field_simp
  · obtain rfl : n = 0 := by omega
    refine ⟨0, fun q o i => ?_⟩
    rw [zero_mul]
    apply triangle_selection_rule T (by decide) o (i,q)

end
end FormalChem.QuantumChemistry.WignerEckart
