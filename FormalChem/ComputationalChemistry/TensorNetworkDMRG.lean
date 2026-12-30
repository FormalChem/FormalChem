module

public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Mathlib.Analysis.InnerProductSpace.Rayleigh
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

/-!
# Matrix product states at a cut and variational DMRG updates

Contract the tensors on either side of an open chain separately. The resulting
coefficient map is the composition of the two block maps through the virtual bond.
Its Schmidt coefficients are the singular values of this composition. Squared
Hilbert–Schmidt distance is the squared state-vector distance before renormalization.

## TensorNetworkDMRGModel

Finite complex Hilbert spaces, an open cut and a normalized pure state. For a local
update the linear map from the active tensor to the full state fixes both environments.
Minimization is exact over its nonzero image, before any subsequent truncation.

## Physical Scope
- Quantities use the units and types declared by this module.
- Positivity and regularity hypotheses mark its admissible regime.
- Equations follow the stated coordinates and constitutive conventions.
- Results cover the finite or asymptotic regime in their hypotheses.
- Behavior outside those hypotheses is not inferred by these results.
-/

@[expose] public section

noncomputable section

namespace FormalChem.ComputationalChemistry.TensorNetworkDMRG

open Module LinearMap Finset
open scoped InnerProductSpace ComplexConjugate

variable {E F V : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

/-- Complex bond space of the specified dimension. -/
abbrev Bond (χ : ℕ) := EuclideanSpace ℂ (Fin χ)

/-- Right Schmidt basis, including the null space. -/
def modes (T : E →ₗ[ℂ] F) := T.isSymmetric_adjoint_comp_self.eigenvectorBasis rfl

/-- Squared Schmidt singular value. -/
abbrev weight (T : E →ₗ[ℂ] F) (i : ℕ) := T.singularValues i ^ 2

/-- A contracted open-boundary MPS, normalized by its total Schmidt weight. -/
structure TensorNetworkDMRGModel (E F : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [FiniteDimensional ℂ F] (χ : ℕ) where
  /-- Left block of the cut. -/
  leftBlock : Bond χ →ₗ[ℂ] F
  /-- Right block of the cut. -/
  rightBlock : E →ₗ[ℂ] Bond χ
  normalized : ∑ i ∈ (leftBlock.comp rightBlock).singularValues.support,
    weight (leftBlock.comp rightBlock) i = 1

/-- Entropy of the Schmidt weights. -/
def entropy (T : E →ₗ[ℂ] F) : ℝ :=
  ∑ i ∈ T.singularValues.support, -(weight T i * Real.log (weight T i))

/-- Bond dimension bounds the Schmidt rank. -/
theorem schmidtRank_le_bond {χ : ℕ} (L : Bond χ →ₗ[ℂ] F) (R : E →ₗ[ℂ] Bond χ) :
    (L.comp R).singularValues.support.card ≤ χ := by
  rw [card_support_singularValues]
  calc
    _ ≤ finrank ℂ L.range := Submodule.finrank_mono (range_comp_le_range R L)
    _ ≤ finrank ℂ (Bond χ) := L.finrank_range_le
    _ = χ := finrank_euclideanSpace_fin

omit [FiniteDimensional ℂ F] in
/-- Exact factorization through a bond space. -/
theorem exact_bond_factorization (T : E →ₗ[ℂ] F) :
    ∃ (L : Bond (finrank ℂ T.range) →ₗᵢ[ℂ] F) (R : E →ₗ[ℂ] Bond (finrank ℂ T.range)),
      L.toLinearMap.comp R = T := by
  let e := (stdOrthonormalBasis ℂ T.range).repr
  exact ⟨T.range.subtypeₗᵢ.comp e.symm.toLinearIsometry,
    e.toLinearEquiv.toLinearMap.comp T.rangeRestrict, by ext x; simp [e]⟩

/-- The two canonical contractions differ by an invertible change of coordinates
between the minimal bond spaces. The left factor is isometric in one gauge
and the right factor is coisometric in the other. -/
theorem canonical_forms_equivalent (T : E →ₗ[ℂ] F) :
    ∃ (L : T.range →ₗ[ℂ] F) (C : E →ₗ[ℂ] T.range)
      (G : T.adjoint.range ≃ₗ[ℂ] T.range) (R : E →ₗ[ℂ] T.adjoint.range),
      L.adjoint.comp L = LinearMap.id ∧ R.comp R.adjoint = LinearMap.id ∧
      G.toLinearMap.comp R = C ∧ L.comp C = T ∧ (L.comp G.toLinearMap).comp R = T := by
  let J := T.adjoint.range.subtypeₗᵢ
  let R := J.toLinearMap.adjoint
  let D := T.adjoint.rangeRestrict.adjoint
  have hRJ : R.comp J.toLinearMap = LinearMap.id := J.adjoint_comp_self'
  have hDR : D.comp R = T := by
    rw [show D.comp R = (J.toLinearMap.comp T.adjoint.rangeRestrict).adjoint from
      (adjoint_comp ..).symm]
    exact adjoint_adjoint T
  have hDJ (u : T.adjoint.range) : D u = T (J u) := by
    calc
      _ = D (R (J u)) := congrArg D (LinearMap.congr_fun hRJ u).symm
      _ = _ := LinearMap.congr_fun hDR _
  let g := T.rangeRestrict.comp J.toLinearMap
  have hinj : Function.Injective D := by
    apply LinearMap.ker_eq_bot.mp
    rw [← T.adjoint.rangeRestrict.orthogonal_range, range_rangeRestrict,
      Submodule.top_orthogonal_eq_bot]
  have hgr (x : E) : g (R x) = T.rangeRestrict x := by
    apply Subtype.ext
    exact (hDJ _).symm.trans (LinearMap.congr_fun hDR x)
  let G := LinearEquiv.ofBijective g ⟨fun u v h => hinj ((hDJ u).trans
    ((congrArg Subtype.val h).trans (hDJ v).symm)), fun ⟨_, x, rfl⟩ => ⟨R x, hgr x⟩⟩
  refine ⟨T.range.subtype, T.rangeRestrict, G, R, T.range.subtypeₗᵢ.adjoint_comp_self',
    ?_, LinearMap.ext hgr, rfl, ?_⟩
  · change J.toLinearMap.adjoint.comp J.toLinearMap.adjoint.adjoint = _
    rw [adjoint_adjoint]
    exact hRJ
  · exact LinearMap.ext fun x => congrArg Subtype.val (hgr x)

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] [FiniteDimensional ℂ V] in
/-- Invariance under a bond gauge transformation. -/
theorem gauge_invariance (L : V →ₗ[ℂ] F) (R : E →ₗ[ℂ] V) (G : V ≃ₗ[ℂ] V) :
    (L.comp G.symm.toLinearMap).comp (G.toLinearMap.comp R) = L.comp R := by
  ext x
  simp

private theorem entropy_bound (s : Finset ℕ) (p : ℕ → ℝ) (hp : ∀ i ∈ s, 0 < p i)
    (hn : ∑ i ∈ s, p i = 1) :
    ∑ i ∈ s, -(p i * Real.log (p i)) ≤ Real.log s.card := by
  have hs : s.Nonempty := by
    by_contra! h
    simp [h] at hn
  have hc : 0 < (s.card : ℝ) := by exact_mod_cast hs.card_pos
  have hterm (i) (hi : i ∈ s) :
      -(p i * Real.log (p i)) ≤ p i * Real.log s.card + ((s.card : ℝ)⁻¹ - p i) := by
    have hx := hp i hi
    have h := mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos (inv_pos.mpr (mul_pos hc hx))) hx.le
    rw [Real.log_inv, Real.log_mul hc.ne' hx.ne'] at h
    have he : p i * (↑s.card * p i)⁻¹ = (↑s.card : ℝ)⁻¹ := by field_simp
    linarith only [h, he]
  calc
    _ ≤ ∑ i ∈ s, (p i * Real.log s.card + ((s.card : ℝ)⁻¹ - p i)) :=
      sum_le_sum hterm
    _ = _ := by rw [sum_add_distrib, sum_sub_distrib, ← sum_mul, hn]; simp [hc.ne']

/-- Entropy is bounded by the logarithm of the bond dimension. -/
theorem entropy_le_log_bond {χ : ℕ} (m : TensorNetworkDMRGModel E F χ) :
    entropy (m.leftBlock.comp m.rightBlock) ≤ Real.log χ := by
  let T := m.leftBlock.comp m.rightBlock
  have h := entropy_bound T.singularValues.support (weight T)
    (fun i hi => sq_pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)) m.normalized
  have hs : T.singularValues.support.Nonempty := by
    by_contra! he
    have hn := m.normalized
    change ∑ i ∈ T.singularValues.support, weight T i = 1 at hn
    rw [he, sum_empty] at hn
    exact zero_ne_one hn
  exact h.trans (Real.log_le_log (by exact_mod_cast hs.card_pos)
    (by exact_mod_cast schmidtRank_le_bond m.leftBlock m.rightBlock))

/-- Squared Hilbert–Schmidt norm in orthonormal coordinates. -/
def hsSq {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℂ E) (A : E →ₗ[ℂ] F) : ℝ :=
  ∑ i, ‖A (b i)‖ ^ 2

private theorem bessel_columns {ι κ : Type*} [Fintype ι] [Fintype κ]
    (u : ι → E) (hu : Orthonormal ℂ u) (b : OrthonormalBasis κ ℂ E) (A : E →ₗ[ℂ] F) :
    ∑ i, ‖A (u i)‖ ^ 2 ≤ hsSq b A := by
  let f := stdOrthonormalBasis ℂ F
  calc
    _ = ∑ j, ∑ i, ‖inner ℂ (u i) (A.adjoint (f j))‖ ^ 2 := by
      rw [sum_comm]
      simp_rw [adjoint_inner_right, f.sum_sq_norm_inner_left]
    _ ≤ ∑ j, ‖A.adjoint (f j)‖ ^ 2 := sum_le_sum fun j _ => hu.sum_inner_products_le _
    _ = hsSq b A := by
      unfold hsSq
      conv_lhs => enter [2, j]; rw [← b.sum_sq_norm_inner_right]
      rw [sum_comm]
      simp_rw [adjoint_inner_right, f.sum_sq_norm_inner_left]

private theorem hsSq_basis_independent {ι κ : Type*} [Fintype ι] [Fintype κ]
    (b : OrthonormalBasis ι ℂ E) (c : OrthonormalBasis κ ℂ E) (A : E →ₗ[ℂ] F) :
    hsSq b A = hsSq c A :=
  le_antisymm (bessel_columns b b.orthonormal c A) (bessel_columns c c.orthonormal b A)

private theorem norm_sq_spectral (T : E →ₗ[ℂ] F) (x : E) :
    ‖T x‖ ^ 2 = ∑ i : Fin (finrank ℂ E), weight T i * ‖inner ℂ (modes T i) x‖ ^ 2 := by
  let b := modes T
  let A := T.adjoint.comp T
  have h : ∀ i, inner ℂ (b i) (A x) = (weight T i : ℂ) * inner ℂ (b i) x := by
    intro i
    have he := T.isSymmetric_adjoint_comp_self.eigenvectorBasis_apply_self_apply rfl x i
    rw [← b.repr_apply_apply, ← b.repr_apply_apply, weight, T.sq_singularValues_fin rfl]
    exact he
  calc
    _ = (inner ℂ x (A x)).re := by
      rw [show inner ℂ x (A x) = inner ℂ (T x) (T x) from T.adjoint_inner_right ..]
      exact InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) _
    _ = _ := by
      rw [← b.sum_inner_mul_inner x (A x), Complex.re_sum]
      apply sum_congr rfl
      intro i _
      rw [h, mul_left_comm, ← inner_conj_symm (b i) x, Complex.mul_conj]
      rw [← Complex.ofReal_mul, Complex.ofReal_re, Complex.norm_conj, Complex.sq_norm]

private theorem norm_mode_sq (T : E →ₗ[ℂ] F) (i : Fin (finrank ℂ E)) :
    ‖T (modes T i)‖ ^ 2 = weight T i := by
  rw [norm_sq_spectral]
  classical
  simp [(modes T).inner_eq_ite, apply_ite]

/-- Keep the first k right Schmidt vectors and annihilate the rest. -/
def truncate (T : E →ₗ[ℂ] F) (k : ℕ) : E →ₗ[ℂ] F :=
  (modes T).toBasis.constr ℂ (fun i => if i.val < k then T (modes T i) else 0)

private theorem truncate_mode (T : E →ₗ[ℂ] F) (k : ℕ) (i : Fin (finrank ℂ E)) :
    truncate T k (modes T i) = if i.val < k then T (modes T i) else 0 := by
  simpa only [truncate, OrthonormalBasis.coe_toBasis] using
    (modes T).toBasis.constr_basis ℂ
      (fun j : Fin (finrank ℂ E) => if j.val < k then T (modes T j) else 0) i

/-- Weight in the discarded Schmidt tail. -/
def discardedWeight (T : E →ₗ[ℂ] F) (k : ℕ) : ℝ :=
  ∑ i : Fin (finrank ℂ E), if i.val < k then 0 else weight T i

/-- Squared truncation error equals the discarded weight. -/
theorem truncation_error_eq_discardedWeight (T : E →ₗ[ℂ] F) (k : ℕ) :
    hsSq (modes T) (T - truncate T k) = discardedWeight T k := by
  unfold hsSq discardedWeight
  apply sum_congr rfl
  intro i _
  by_cases hi : i.val < k <;> simp [LinearMap.sub_apply, truncate_mode, hi, norm_mode_sq]

private theorem kept_card (n k : ℕ) :
    (univ.filter (fun i : Fin n => i.val < k)).card = min k n := by
  by_cases h : k < n
  · have he : univ.filter (fun i : Fin n => i.val < k) = Iio (⟨k,h⟩ : Fin n) := by
      ext i
      simp [Fin.lt_def]
    rw [he, Fin.card_Iio, min_eq_left h.le]
  · have he : univ.filter (fun i : Fin n => i.val < k) = univ :=
      filter_true_of_mem fun i _ => i.isLt.trans_le (Nat.le_of_not_gt h)
    simp [he, min_eq_right (Nat.le_of_not_gt h)]

/-- Rank bound for the truncated operator. -/
theorem truncation_rank_le (T : E →ₗ[ℂ] F) (k : ℕ) :
    finrank ℂ (truncate T k).range ≤ k := by
  classical
  let s := univ.filter (fun i : Fin (finrank ℂ E) => i.val < k)
  let u (i : s) := T (modes T i.val)
  calc
    _ ≤ finrank ℂ (Submodule.span ℂ (Set.range u)) := by
      apply Submodule.finrank_mono
      rw [truncate, Basis.constr_range]
      apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      by_cases hi : i.val < k
      · simp only [hi, ↓reduceIte]
        exact Submodule.subset_span ⟨⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩, rfl⟩
      · simp [hi]
    _ ≤ Fintype.card s := finrank_range_le_card u
    _ ≤ k := by rw [Fintype.card_coe, kept_card]; exact min_le_left ..

/-- Rank-nullity forces the competitor's kernel to see at least the spectral tail. -/
private theorem tail_le_weighted (T : E →ₗ[ℂ] F) (k : ℕ)
    (q : Fin (finrank ℂ E) → ℝ) (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1)
    (hm : ∑ i : Fin (finrank ℂ E), (if i.val < k then (0 : ℝ) else 1) ≤ ∑ i, q i) :
    discardedWeight T k ≤ ∑ i : Fin (finrank ℂ E), weight T i * q i := by
  let t (i : Fin (finrank ℂ E)) : ℝ := if i.val < k then 0 else 1
  let c := weight T k
  have ht (i : Fin (finrank ℂ E)) :
      (if i.val < k then 0 else weight T i) + c * (q i - t i) ≤ weight T i * q i := by
    by_cases hi : i.val < k
    · have ha : c ≤ weight T i := pow_le_pow_left₀ (T.singularValues_nonneg _)
          (T.singularValues_antitone hi.le) _
      simp only [t, hi, ↓reduceIte, zero_add, sub_zero]
      exact mul_le_mul_of_nonneg_right ha (hq i).1
    · have ha : weight T i ≤ c := pow_le_pow_left₀ (T.singularValues_nonneg _)
          (T.singularValues_antitone (Nat.le_of_not_gt hi)) _
      simp only [hi, ite_false, t]
      nlinarith only [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr (hq i).2)]
  have ha := sum_le_sum (s := univ) (fun i _ => ht i)
  rw [sum_add_distrib, ← mul_sum, sum_sub_distrib] at ha
  exact (le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hm))).trans ha

/-- Eckart–Young in squared state-vector norm, for every competing complex linear
map of rank at most k, with arbitrary singular subspaces. -/
theorem eckartYoung {ι : Type*} [Fintype ι] (coords : OrthonormalBasis ι ℂ E)
    (T B : E →ₗ[ℂ] F) (k : ℕ) (hB : finrank ℂ B.range ≤ k) :
    discardedWeight T k ≤ hsSq coords (T - B) := by
  classical
  let b := modes T
  let d := stdOrthonormalBasis ℂ B.ker
  let u (j : Fin (finrank ℂ B.ker)) : E := d j
  have hu : Orthonormal ℂ u := B.ker.subtypeₗᵢ.orthonormal_comp_iff.mpr d.orthonormal
  let q (i : Fin (finrank ℂ E)) := ∑ j, ‖inner ℂ (u j) (b i)‖ ^ 2
  have hq (i) : 0 ≤ q i ∧ q i ≤ 1 := by
    refine ⟨sum_nonneg (fun _ _ => sq_nonneg _), ?_⟩
    simpa [b.orthonormal.1 i] using (hu.sum_inner_products_le (b i) (s := univ))
  have hsum : ∑ i, q i = finrank ℂ B.ker := by
    unfold q
    rw [sum_comm]
    simp_rw [b.sum_sq_norm_inner_left, hu.1]
    simp
  have hm : ∑ i : Fin (finrank ℂ E), (if i.val < k then (0 : ℝ) else 1) ≤ ∑ i, q i := by
    rw [hsum]
    simp_rw [show ∀ i : Fin (finrank ℂ E), (if i.val < k then (0 : ℝ) else 1) =
        (if ¬i.val < k then 1 else 0) from fun i => by split_ifs <;> simp_all]
    rw [sum_boole]
    exact_mod_cast (show (univ.filter (fun i : Fin (finrank ℂ E) => ¬i.val < k)).card ≤
      finrank ℂ B.ker by
        rw [← compl_filter, card_compl, kept_card, Fintype.card_fin]
        have := B.finrank_range_add_finrank_ker
        omega)
  calc
    _ ≤ ∑ i : Fin (finrank ℂ E), weight T i * q i := tail_le_weighted T k q hq hm
    _ = ∑ j, ‖T (u j)‖ ^ 2 := by
      simp_rw [q, mul_sum, norm_sq_spectral T]
      rw [sum_comm]
      apply sum_congr rfl
      intro j _
      apply sum_congr rfl
      intro i _
      rw [norm_inner_symm (𝕜 := ℂ) (u j) (b i)]
    _ = ∑ j, ‖(T - B) (u j)‖ ^ 2 := by
      apply sum_congr rfl
      intro j _
      simp [LinearMap.sub_apply, show B (u j) = 0 from (d j).property]
    _ ≤ hsSq b (T - B) := bessel_columns u hu b _
    _ = _ := hsSq_basis_independent b coords _

/-- Truncation at the Schmidt rank is exact. -/
theorem exact_recovery_at_schmidtRank (T : E →ₗ[ℂ] F) (k : ℕ)
    (hk : finrank ℂ T.range ≤ k) : truncate T k = T := by
  apply (modes T).toBasis.ext
  intro i
  rw [OrthonormalBasis.coe_toBasis, truncate_mode T k i]
  split_ifs with hi
  · rfl
  · have hs := T.singularValues_eq_zero_iff_le_finrank_range.mpr (hk.trans (Nat.le_of_not_gt hi))
    have hn := norm_mode_sq T i
    rw [weight, hs, zero_pow (by decide : 2 ≠ 0)] at hn
    exact (norm_eq_zero.mp (sq_eq_zero_iff.mp hn)).symm

-- Retain the DecidableEq parameter of the public theorem.
set_option linter.unusedDecidableInType false in
set_option linter.unusedFintypeInType false in
/-- For any two physical block configurations, concatenate their ordered lists
of site matrices and contract between the open boundary indices. -/
@[nolint unusedArguments]
theorem chain_cut_rank_le {α β : Type*} [Fintype β] [DecidableEq β] {χ : ℕ}
    (left : α → List (Matrix (Fin χ) (Fin χ) ℂ))
    (right : β → List (Matrix (Fin χ) (Fin χ) ℂ)) (a b : Fin χ) :
    (Matrix.of fun x y => ((left x ++ right y).prod) a b).rank ≤ χ := by
  let L := Matrix.of fun x i => (left x).prod a i
  let R := Matrix.of fun i y => (right y).prod i b
  have he : (Matrix.of fun x y => ((left x ++ right y).prod) a b) = L * R := by
    ext x y
    simp [L, R, Matrix.mul_apply]
  rw [he]
  exact (Matrix.rank_mul_le_left L R).trans (by simpa using L.rank_le_card_width)

/-- A normalized MPS has a quantitative entropy bound on the squared error of
a fixed-rank cut approximation. -/
theorem entropy_controls_discardedWeight {χ : ℕ} (m : TensorNetworkDMRGModel E F χ) (k : ℕ) :
    let T := m.leftBlock.comp m.rightBlock
    Real.log (k + 1 : ℝ) * discardedWeight T k ≤ entropy T := by
  classical
  let T := m.leftBlock.comp m.rightBlock
  let r := finrank ℂ T.range
  have hn : ∑ i ∈ Finset.range r, weight T i = 1 := by
    simpa only [support_singularValues] using m.normalized
  have htail : discardedWeight T k =
      ∑ i ∈ Finset.range r, if i < k then 0 else weight T i := by
    rw [discardedWeight, Fin.sum_univ_eq_sum_range (fun i => if i < k then 0 else weight T i)]
    symm
    apply sum_subset (Finset.range_mono T.finrank_range_le)
    intro i _ hi
    have hz := T.singularValues_eq_zero_iff_le_finrank_range.mpr
      (Nat.le_of_not_gt (Finset.mem_range.not.mp hi))
    simp [weight, hz]
  change Real.log _ * discardedWeight T k ≤ entropy T
  rw [htail, entropy, support_singularValues, mul_sum]
  apply sum_le_sum
  intro i hi
  have hir : i < r := mem_range.mp hi
  have hp : 0 < weight T i := sq_pos_of_pos (T.singularValues_pos_iff_lt_finrank_range.mpr hir)
  have hle : weight T i ≤ 1 := hn ▸ single_le_sum (f := weight T) (fun j _ => sq_nonneg _) hi
  by_cases hk : i < k
  · simp only [hk, ↓reduceIte, mul_zero]
    exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos hp.le (Real.log_nonpos hp.le hle))
  · have hmass : ((k + 1 : ℕ) : ℝ) * weight T i ≤ 1 := calc
      _ = ∑ _j ∈ Finset.range (k + 1), weight T i := by simp
      _ ≤ ∑ j ∈ Finset.range (k + 1), weight T j := sum_le_sum fun j hj =>
        pow_le_pow_left₀ (T.singularValues_nonneg _) (T.singularValues_antitone
          (by have := mem_range.mp hj; omega)) _
      _ ≤ _ := hn ▸ sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
        (fun j _ _ => sq_nonneg _)
    have hlog := Real.log_nonpos (mul_nonneg (by positivity) hp.le) hmass
    rw [Real.log_mul (by positivity) hp.ne'] at hlog
    push_cast at hlog
    simp only [hk, ↓reduceIte]
    nlinarith only [mul_nonpos_of_nonneg_of_nonpos hp.le hlog]

/-- Feasible states in a fixed-environment update are the normalized vectors
in the image of the active tensor's linear embedding. -/
def ExactLocalStep (H : {H : E →L[ℂ] E // H.IsSymmetric}) (S : Submodule ℂ E)
    (old new : E) : Prop :=
  old ∈ S ∧ ‖old‖ = 1 ∧ new ∈ S ∧ ‖new‖ = 1 ∧
    ∀ x ∈ S, ‖x‖ = 1 → H.val.rayleighQuotient new ≤ H.val.rayleighQuotient x

omit [FiniteDimensional ℂ E] in
private theorem local_minimizer_exists (H : {H : E →L[ℂ] E // H.IsSymmetric}) (A : V →ₗ[ℂ] E)
    (old : V) (ho : ‖A old‖ = 1) :
    ∃ new : V, ExactLocalStep H A.range (A old) (A new) ∧
      H.val.rayleighQuotient (A new) ≤ H.val.rayleighQuotient (A old) := by
  let S := A.range
  let x : S := ⟨A old, ⟨old, rfl⟩⟩
  let f (u : S) := H.val.reApplyInnerSelf (u : E)
  have hf : Continuous f := H.val.reApplyInnerSelf_continuous.comp continuous_subtypeVal
  let := FiniteDimensional.proper_rclike ℂ S
  have hx : x ∈ Metric.sphere (0 : S) 1 := by simpa [x] using ho
  obtain ⟨y, hy, hmin⟩ := (isCompact_sphere (0 : S) 1).exists_isMinOn ⟨x, hx⟩ hf.continuousOn
  have hyn : ‖(y : E)‖ = 1 := by simpa using hy
  obtain ⟨new, he⟩ := y.property
  have hstep : ExactLocalStep H S (A old) (A new) := by
    rw [he]
    refine ⟨x.property, ho, y.property, hyn, ?_⟩
    intro z hz hzn
    have hm := isMinOn_iff.mp hmin (⟨z, hz⟩ : S) (by simpa using hzn)
    simpa [ContinuousLinearMap.rayleighQuotient, hzn, hyn, f] using hm
  exact ⟨new, hstep, hstep.2.2.2.2 _ x.property ho⟩

/-- Coefficients indexed by the left block, two active physical sites and the right block. -/
abbrev BlockState (l s t r : ℕ) := EuclideanSpace ℂ (Fin l × (Fin s × Fin t) × Fin r)

/-- Contract the two virtual indices of the active tensor with fixed environments. -/
def twoSiteMap {l a s t b r : ℕ}
    (L : Matrix (Fin l) (Fin a) ℂ) (R : Matrix (Fin b) (Fin r) ℂ) :
    BlockState a s t b →ₗ[ℂ] BlockState l s t r where
  toFun θ := WithLp.toLp 2 fun p =>
    ∑ i, ∑ j, L p.1 i * θ (i, p.2.1, j) * R j p.2.2
  map_add' x y := by
    apply PiLp.ext
    intro p
    simp [mul_add, add_mul, sum_add_distrib]
  map_smul' c x := by
    apply PiLp.ext
    intro p
    simp [Finset.mul_sum, mul_left_comm, mul_assoc]

/-- An exact two-site update exists, attains the minimum over the active tensor
with both environments held fixed, and has energy at most the old energy. -/
theorem twoSite_minimizer_exists {l a s t b r : ℕ}
    (L : Matrix (Fin l) (Fin a) ℂ) (R : Matrix (Fin b) (Fin r) ℂ)
    (H : {H : BlockState l s t r →L[ℂ] BlockState l s t r // H.IsSymmetric})
    (old : BlockState a s t b) (ho : ‖twoSiteMap L R old‖ = 1) :
    ∃ new : BlockState a s t b,
      ExactLocalStep H (twoSiteMap (s := s) (t := t) L R).range
        (twoSiteMap L R old) (twoSiteMap L R new) ∧
      H.val.rayleighQuotient (twoSiteMap L R new) ≤ H.val.rayleighQuotient (twoSiteMap L R old) :=
  local_minimizer_exists H (twoSiteMap L R) old ho

omit [FiniteDimensional ℂ E] in
/-- Local sweeps do not increase the Rayleigh quotient. -/
theorem sweep_rayleigh_antitone (H : {H : E →L[ℂ] E // H.IsSymmetric})
    (S : ℕ → Submodule ℂ E) (ψ : ℕ → E)
    (h : ∀ j, ExactLocalStep H (S j) (ψ j) (ψ (j + 1))) :
    Antitone (fun j => H.val.rayleighQuotient (ψ j)) :=
  antitone_nat_of_succ_le fun j => (h j).2.2.2.2 _ (h j).1 (h j).2.1

/-- Reshape the coefficients of a state in the physical product basis at the cut. -/
def cutMap {m n : ℕ} (ψ : EuclideanSpace ℂ (Fin m × Fin n)) : Bond n →ₗ[ℂ] Bond m :=
  (Matrix.of fun i j => ψ (i, j)).toEuclideanLin

/-- At sufficient bond dimension the cut ansatz contains a ground state of the
full Hamiltonian. The ground energy is the global minimum on the unit sphere. -/
theorem ground_state_representable {m n : ℕ}
    (H : {H : EuclideanSpace ℂ (Fin m × Fin n) →L[ℂ] EuclideanSpace ℂ (Fin m × Fin n) //
      H.IsSymmetric})
    (initial : EuclideanSpace ℂ (Fin m × Fin n)) (hi : ‖initial‖ = 1) :
    ∃ ψ : EuclideanSpace ℂ (Fin m × Fin n), ‖ψ‖ = 1 ∧
      (∀ z, ‖z‖ = 1 → H.val.rayleighQuotient ψ ≤ H.val.rayleighQuotient z) ∧
      ∃ χ ≤ min m n, ∃ (L : Bond χ →ₗᵢ[ℂ] Bond m) (R : Bond n →ₗ[ℂ] Bond χ),
        L.toLinearMap.comp R = cutMap ψ := by
  obtain ⟨ψ, hs, _⟩ := local_minimizer_exists H LinearMap.id initial hi
  refine ⟨ψ, hs.2.2.2.1, fun z hz => hs.2.2.2.2 _ ⟨z, rfl⟩ hz,
    finrank ℂ (cutMap ψ).range, le_min ?_ ?_, exact_bond_factorization _⟩
  · exact (cutMap ψ).range.finrank_le.trans_eq finrank_euclideanSpace_fin
  · exact (cutMap ψ).finrank_range_le.trans_eq finrank_euclideanSpace_fin

/-- A maximally entangled two-level cut: both Schmidt weights are one half. -/
theorem model_exists : ∃ m : TensorNetworkDMRGModel (Bond 2) (Bond 2) 2,
    ∀ i < 2, weight (m.leftBlock.comp m.rightBlock) i = 1 / 2 := by
  let c : ℝ := (Real.sqrt 2)⁻¹
  let T : Bond 2 →ₗ[ℂ] Bond 2 := (c : ℂ) • LinearMap.id
  have hc : 0 < c := inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num))
  have hdim : finrank ℂ (Bond 2) = 2 := finrank_euclideanSpace_fin
  have hw (i : ℕ) (hi : i < 2) : weight T i = 1 / 2 := by
    let j : Fin (finrank ℂ (Bond 2)) := ⟨i, hdim.symm ▸ hi⟩
    have he := (norm_mode_sq T j).symm
    change weight T i = _ at he
    rw [he]
    simp only [T, LinearMap.smul_apply, LinearMap.id_apply, norm_smul,
      (modes T).orthonormal.1, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc]
    rw [show c ^ 2 = (Real.sqrt 2 ^ 2)⁻¹ by rw [← inv_pow], Real.sq_sqrt (by norm_num)]
    norm_num
  have hr : finrank ℂ T.range = 2 := by
    have h1 := hw 1 (by decide)
    have hp : 0 < T.singularValues 1 := lt_of_le_of_ne (T.singularValues_nonneg _) (by
      intro hz
      simp [weight, ← hz] at h1)
    have := T.singularValues_pos_iff_lt_finrank_range.mp hp
    have := T.finrank_range_le
    omega
  refine ⟨⟨LinearMap.id, T, ?_⟩, ?_⟩
  · simp only [id_comp, support_singularValues, hr, sum_range_succ, sum_range_zero, zero_add]
    rw [hw 0 (by decide), hw 1 (by decide)]
    norm_num
  · simpa only [id_comp] using hw

/-- Rank, entropy and truncation bounds for the contracted state. -/
theorem TensorNetworkDMRGModel_bridge {χ : ℕ} (m : TensorNetworkDMRGModel E F χ) :
    let T := m.leftBlock.comp m.rightBlock
    T.singularValues.support.card ≤ χ ∧ entropy T ≤ Real.log χ ∧
    ∀ k (B : E →ₗ[ℂ] F), finrank ℂ B.range ≤ k →
      hsSq (modes T) (T - truncate T k) ≤ hsSq (modes T) (T - B) := by
  refine ⟨schmidtRank_le_bond .., entropy_le_log_bond m, fun k B hB => ?_⟩
  rw [truncation_error_eq_discardedWeight]
  exact eckartYoung _ _ _ _ hB

end FormalChem.ComputationalChemistry.TensorNetworkDMRG
