module

public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-!
# Principal-component calibration

Rows are observations and columns are spectral channels. For column-centered data,
sample covariance is the scatter matrix (transpose times design) divided by the
number of observations minus one. A sample covariance needs at least two rows:
a centered one-row zero matrix has a zero denominator. At zero channels the only
loading has norm zero. A first unit loading exists exactly at positive channel count.
The squared Frobenius error is the sum of discarded scatter eigenvalues. The
spectral error is the first discarded singular value, with zero padding at full rank.

PCR uses a fixed design and mean-zero isotropic response noise. Each retained
positive eigenvalue contributes the noise variance divided by that eigenvalue
to coefficient variance. Dropping it trades this variance for squared bias.

## Physical Scope
- Quantities use the units and types declared by this module.
- Positivity and regularity hypotheses mark its admissible regime.
- Equations follow the stated coordinates and constitutive conventions.
- Results cover the finite or asymptotic regime in their hypotheses.
- Behavior outside those hypotheses is not inferred by these results.
-/

@[expose] public section

namespace FormalChem.AnalyticalChemistry.PrincipalComponentCalibration

noncomputable section

open Module LinearMap
open scoped Matrix InnerProductSpace RealInnerProductSpace

/-- Euclidean space of finite observation vectors. -/
abbrev VectorSpace (n : ℕ) := EuclideanSpace ℝ (Fin n)
/-- Calibration design as a linear map from loadings to scores. -/
abbrev Design (m n : ℕ) := VectorSpace n →ₗ[ℝ] VectorSpace m

variable {m n : ℕ}

private theorem dimension : finrank ℝ (VectorSpace n) = n := by simp [VectorSpace]

/-- Ordered scatter eigenvalues, extended by zero beyond the channel dimension. -/
def eigenvalue (X : Design m n) (i : ℕ) : ℝ := X.singularValues i ^ 2

/-- Principal directions of the scatter matrix. -/
@[no_expose] def loadings (X : Design m n) : OrthonormalBasis (Fin n) ℝ (VectorSpace n) :=
  X.isSymmetric_adjoint_comp_self.eigenvectorBasis dimension

/-- Projection of the data onto a principal direction. -/
def score (X : Design m n) (i : Fin n) := X (loadings X i)

private theorem scatter_action (X : Design m n) (i : Fin n) :
    X.adjoint (score X i) = eigenvalue X i • loadings X i := by
  rw [eigenvalue, X.sq_singularValues_fin dimension]
  have h := X.isSymmetric_adjoint_comp_self.apply_eigenvectorBasis (dimension (n := n)) i
  rw [comp_apply] at h
  rw [score, loadings, h]
  simp

/-- Principal loadings form an orthonormal family. -/
theorem loadings_orthonormal (X : Design m n) : Orthonormal ℝ (loadings X) :=
  (loadings X).orthonormal

/-- Inner products between principal scores. -/
theorem scores_inner (X : Design m n) (i j : Fin n) :
    ⟪score X i, score X j⟫_ℝ = if i = j then eigenvalue X j else 0 := by
  rw [score, ← X.adjoint_inner_right, scatter_action, real_inner_smul_right,
    orthonormal_iff_ite.mp (loadings_orthonormal X)]
  split_ifs <;> simp

private theorem energy (X : Design m n) (x : VectorSpace n) :
    ‖X x‖ ^ 2 = ∑ i : Fin n, eigenvalue X i * ((loadings X).repr x i) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← X.adjoint_inner_right,
    ← (loadings X).repr.inner_map_map]
  rw [PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro i _
  have h := X.isSymmetric_adjoint_comp_self.eigenvectorBasis_apply_self_apply dimension x i
  change (loadings X).repr (X.adjoint (X x)) i = _ at h
  rw [h, eigenvalue, X.sq_singularValues_fin dimension]
  simp only [RCLike.inner_apply, conj_trivial, RCLike.ofReal_real_eq_id, id_eq]
  unfold loadings
  ring

private theorem parseval (X : Design m n) (x : VectorSpace n) :
    ∑ i, ((loadings X).repr x i) ^ 2 = ‖x‖ ^ 2 := by
  rw [← EuclideanSpace.real_norm_sq_eq, LinearIsometryEquiv.norm_map]

/-- The first component maximizes projected variation. -/
theorem first_component_maximises (X : Design m (n + 1)) (x : VectorSpace (n + 1)) (hx : ‖x‖ = 1) :
    ‖X x‖ ^ 2 ≤ ‖score X 0‖ ^ 2 ∧ ‖score X 0‖ ^ 2 = eigenvalue X 0 := by
  have he := scores_inner X 0 0
  simp only [real_inner_self_eq_norm_sq, ite_true, Fin.val_zero] at he
  refine ⟨?_, he⟩
  rw [he, energy]
  calc
    _ ≤ ∑ i, eigenvalue X 0 * ((loadings X).repr x i) ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (X.singularValues_nonneg _) (X.singularValues_antitone i.val.zero_le) 2)
        (sq_nonneg _)
    _ = _ := by rw [← Finset.mul_sum, parseval, hx]; simp

/-- Squared Frobenius norm, intrinsically the trace of the scatter operator. -/
def frobeniusSq (X : Design m n) := trace ℝ _ (X.adjoint ∘ₗ X)

private theorem frobenius_spectrum (X : Design m n) :
    frobeniusSq X = ∑ i : Fin n, eigenvalue X i := by
  simp only [frobeniusSq, eigenvalue, X.sq_singularValues_fin dimension]
  exact X.isSymmetric_adjoint_comp_self.trace_eq_sum_eigenvalues dimension

/-- Total scatter equals the sum of the eigenvalues. -/
theorem scatter_trace_eq_sum (A : Matrix (Fin m) (Fin n) ℝ) :
    (Aᵀ * A).trace = ∑ i : Fin n, eigenvalue A.toEuclideanLin i := by
  rw [← frobenius_spectrum, frobeniusSq, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
    ← Matrix.toLpLin_mul_same, Matrix.toLpLin_eq_toLin, Matrix.trace_toLin_eq]
  rfl

/-- Rank determines the number of positive components. -/
theorem positive_components_iff_rank (X : Design m n) (i : ℕ) :
    0 < eigenvalue X i ↔ i < finrank ℝ (range X) := by
  rw [← X.singularValues_pos_iff_lt_finrank_range]
  exact ⟨fun h => lt_of_le_of_ne (X.singularValues_nonneg _) (fun hz => by
    simp [eigenvalue, ← hz] at h), fun h => pow_pos h _⟩

private def mask (k : ℕ) : Design n n where
  toFun x := WithLp.toLp 2 fun i => if i.val < k then x i else 0
  map_add' x y := by ext i; by_cases h : i.val < k <;> simp [h]
  map_smul' a x := by ext i; by_cases h : i.val < k <;> simp [h]

private def projection (X : Design m n) (k : ℕ) : Design n n :=
  (loadings X).repr.symm.toLinearEquiv.toLinearMap ∘ₗ
    mask k ∘ₗ (loadings X).repr.toLinearEquiv.toLinearMap

/-- Apply the design after projection onto the first k right singular vectors. -/
@[no_expose] def truncated (X : Design m n) (k : ℕ) : Design m n := X ∘ₗ projection X k

private theorem proj_coord (X : Design m n) (k : ℕ) (x : VectorSpace n) (i : Fin n) :
    (loadings X).repr (projection X k x) i =
      if i.val < k then (loadings X).repr x i else 0 := by
  simp [projection, mask]

private theorem proj_basis (X : Design m n) (k : ℕ) (j : Fin n) :
    projection X k (loadings X j) = if j.val < k then loadings X j else 0 := by
  apply (loadings X).repr.injective
  ext i
  rw [proj_coord]
  by_cases e : j = i
  · subst i; by_cases h : j.val < k <;> simp [h]
  · by_cases h : j.val < k <;> simp [h, Ne.symm e]

private def leadingSpace (X : Design m n) (s : Finset (Fin n)) :=
  Submodule.span ℝ (loadings X '' (s : Set (Fin n)))

private theorem leading_dim (X : Design m n) (s : Finset (Fin n)) :
    finrank ℝ (leadingSpace X s) = s.card := by
  rw [leadingSpace, ← OrthonormalBasis.coe_toBasis, finrank_span_set_eq_ncard
    (((loadings X).toBasis.linearIndependent.linearIndepOn _).id_image)]
  rw [Set.ncard_image_of_injective _ (loadings X).toBasis.injective, Set.ncard_coe_finset]

private theorem leading_mem (X : Design m n) (s : Finset (Fin n)) (x : VectorSpace n) :
    x ∈ leadingSpace X s ↔ ∀ i ∉ s, (loadings X).repr x i = 0 := by
  rw [leadingSpace, ← OrthonormalBasis.coe_toBasis, (loadings X).toBasis.mem_span_image]
  simp only [Set.subset_def, Finset.mem_coe, Finsupp.mem_support_iff,
    OrthonormalBasis.coe_toBasis_repr_apply]
  grind

/-- Loading indices retained by the truncation. -/
def retained (n k : ℕ) := Finset.univ.filter (fun i : Fin n => i.val < k)

private theorem retained_card (k : ℕ) : (retained n k).card ≤ k := by
  by_cases h : k < n
  · have eqI : retained n k = Finset.Iio (⟨k,h⟩ : Fin n) := by ext; simp [retained]; rfl
    rw [eqI, Fin.card_Iio]
  · exact (Finset.card_le_univ _).trans (by simpa using Nat.le_of_not_gt h)

/-- Rank bound for the truncated reconstruction. -/
theorem truncated_rank_le (X : Design m n) (k : ℕ) :
    finrank ℝ (range (truncated X k)) ≤ k := by
  have hp : range (projection X k) ≤ leadingSpace X (retained n k) := by
    rintro _ ⟨x, rfl⟩
    rw [leading_mem]
    intro i hi
    simp only [retained, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    simp [proj_coord, hi]
  rw [truncated, range_comp]
  exact (Submodule.finrank_map_le ..).trans ((Submodule.finrank_mono hp).trans
    ((leading_dim X _).le.trans (retained_card k)))

private theorem eig_antitone (X : Design m n) : Antitone (eigenvalue X) :=
  fun _ _ h => pow_le_pow_left₀ (X.singularValues_nonneg _) (X.singularValues_antitone h) 2

private theorem spectral_upper (X : Design m n) (k : ℕ) :
    ‖(X - truncated X k).toContinuousLinearMap‖ ≤ X.singularValues k := by
  apply ContinuousLinearMap.opNorm_le_bound _ (X.singularValues_nonneg k)
  intro x
  apply le_of_sq_le_sq _ (mul_nonneg (X.singularValues_nonneg _) (norm_nonneg _))
  change ‖X x - X (projection X k x)‖ ^ 2 ≤ _
  rw [← map_sub, energy, mul_pow, ← parseval X x, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  simp only [map_sub, PiLp.sub_apply, proj_coord]
  by_cases hi : i.val < k
  · simp [hi, mul_nonneg (sq_nonneg _) (sq_nonneg _)]
  · simpa [hi, eigenvalue] using mul_le_mul_of_nonneg_right
      (eig_antitone X (Nat.le_of_not_gt hi)) (sq_nonneg ((loadings X).repr x i))

private theorem spectral_lower (X Y : Design m n) (k : ℕ) (hy : finrank ℝ (range Y) ≤ k) :
    X.singularValues k ≤ ‖(X - Y).toContinuousLinearMap‖ := by
  by_cases hk : k < n
  · let s := Finset.Iic (⟨k,hk⟩ : Fin n)
    have hn : leadingSpace X s ⊓ ker Y ≠ ⊥ := by
      intro h
      have hd := Submodule.finrank_add_finrank_le_of_disjoint (disjoint_iff.mpr h)
      rw [leading_dim, Fin.card_Iic, dimension] at hd
      have he := Y.finrank_range_add_finrank_ker
      rw [dimension] at he
      change k + 1 + finrank ℝ (ker Y) ≤ n at hd
      omega
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
    obtain ⟨hs, hz⟩ := Submodule.mem_inf.mp hx
    have hlow : (X.singularValues k * ‖x‖) ^ 2 ≤ ‖X x‖ ^ 2 := by
      rw [energy, mul_pow, ← parseval X x, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      by_cases hi : i ∈ s
      · exact mul_le_mul_of_nonneg_right (eig_antitone X (show i.val ≤ k from (Finset.mem_Iic.mp
          hi : i ≤ ⟨k,hk⟩))) (sq_nonneg _)
      · rw [(leading_mem X s x).mp hs i hi]; simp
    have hop := (X - Y).toContinuousLinearMap.le_opNorm x
    change ‖X x - Y x‖ ≤ _ at hop
    rw [mem_ker.mp hz, sub_zero] at hop
    exact le_of_mul_le_mul_right ((le_of_sq_le_sq hlow (norm_nonneg _)).trans hop)
      (norm_pos_iff.mpr hx0)
  · rw [X.singularValues_of_finrank_le (dimension.trans_le (Nat.le_of_not_gt hk))]
    exact norm_nonneg _

/-- Optimal low-rank approximation in spectral norm. -/
theorem spectral_best_approximation (X Y : Design m n) (k : ℕ) (hy : finrank ℝ (range Y) ≤ k) :
    ‖(X - truncated X k).toContinuousLinearMap‖ = X.singularValues k ∧
    ‖(X - truncated X k).toContinuousLinearMap‖ ≤ ‖(X - Y).toContinuousLinearMap‖ :=
  ⟨le_antisymm (spectral_upper X k) (spectral_lower X _ k (truncated_rank_le X k)),
    (spectral_upper X k).trans (spectral_lower X Y k hy)⟩

private theorem shifted_singular_le (X Y : Design m n) (k j : ℕ) (hy : finrank ℝ (range Y) ≤ k) :
    X.singularValues (k+j) ≤ (X-Y).singularValues j := by
  let Z := truncated (X-Y) j
  have hr : finrank ℝ (range (Y + Z)) ≤ k+j :=
    (Submodule.finrank_mono (range_add_le Y Z)).trans
      ((Submodule.finrank_add_le_finrank_add_finrank _ _).trans
        (Nat.add_le_add hy (truncated_rank_le _ _)))
  have h := spectral_lower X (Y + Z) (k+j) hr
  rw [← sub_sub] at h
  exact h.trans (spectral_upper (X-Y) j)

/-- Energy in discarded directions; an empty tail has zero energy. -/
def discarded (X : Design m n) (k : ℕ) := ∑ j ∈ Finset.range (n-k), eigenvalue X (k+j)

private theorem sum_tail (f : ℕ → ℝ) (n k : ℕ) :
    (∑ i : Fin n, if i.val < k then 0 else f i) = ∑ j ∈ Finset.range (n-k), f (k+j) := by
  rw [Fin.sum_univ_eq_sum_range (fun i => if i < k then 0 else f i)]
  by_cases h : k ≤ n
  · conv_lhs => rw [← Nat.add_sub_of_le h]
    rw [Finset.sum_range_add]
    simp [Finset.sum_eq_zero (s := Finset.range k) (f := fun i => if i < k then 0 else f i)
      (by intro i hi; simp [Finset.mem_range.mp hi])]
  · rw [Nat.sub_eq_zero_of_le (by omega : n ≤ k), Finset.range_zero, Finset.sum_empty]
    apply Finset.sum_eq_zero
    intro i hi
    simp [lt_of_lt_of_le (Finset.mem_range.mp hi) (by omega : n ≤ k)]

/-- Squared Frobenius error from the discarded components. -/
theorem truncated_frobenius_error (X : Design m n) (k : ℕ) :
    frobeniusSq (X - truncated X k) = discarded X k := by
  rw [discarded, ← sum_tail, frobeniusSq, trace_eq_sum_inner _ (loadings X)]
  apply Finset.sum_congr rfl
  intro i _
  rw [comp_apply, adjoint_inner_right, real_inner_self_eq_norm_sq]
  change ‖score X i - X (projection X k (loadings X i))‖ ^ 2 = _
  rw [proj_basis]
  by_cases h : i.val < k
  · simp [h, score]
  · simpa [h, real_inner_self_eq_norm_sq] using scores_inner X i i

/-- Optimal low-rank approximation in Frobenius norm. -/
theorem frobenius_best_approximation (X Y : Design m n) (k : ℕ) (hy : finrank ℝ (range Y) ≤ k) :
    frobeniusSq (X - truncated X k) ≤ frobeniusSq (X - Y) := by
  rw [truncated_frobenius_error, discarded, frobenius_spectrum, Fin.sum_univ_eq_sum_range]
  calc
    _ ≤ ∑ j ∈ Finset.range (n-k), eigenvalue (X-Y) j :=
      Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (X.singularValues_nonneg _)
        (shifted_singular_le X Y k j hy) 2
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (Nat.sub_le n k)) (fun i _ _ => sq_nonneg _)

/-- A finite response-noise law. The two projection moments express zero mean and
a scalar covariance matrix without requiring Gaussian errors. -/
structure NoiseLaw (m t : ℕ) where
  /-- Weight assigned to each outcome. -/
  weight : Fin t → ℝ
  nonneg : ∀ a, 0 ≤ weight a
  normalized : ∑ a, weight a = 1
  /-- Error vector for each outcome. -/
  error : Fin t → VectorSpace m
  /-- Noise scale. -/
  sigma : ℝ
  centered : ∀ v, ∑ a, weight a * ⟪v, error a⟫_ℝ = 0
  isotropic : ∀ v, ∑ a, weight a * ⟪v, error a⟫_ℝ ^ 2 = sigma ^ 2 * ‖v‖ ^ 2

variable {t : ℕ}

/-- Least-squares coefficient of a retained score in loading coordinates. -/
def coefficient (X : Design m n) (k : ℕ) (y : VectorSpace m) (i : Fin n) :=
  if i.val < k then ⟪score X i, y⟫_ℝ / eigenvalue X i else 0

private theorem signal_inner (X : Design m n) (b : VectorSpace n) (i : Fin n) :
    ⟪score X i, X b⟫_ℝ = eigenvalue X i * (loadings X).repr b i := by
  rw [← X.adjoint_inner_left, scatter_action, real_inner_smul_left,
    OrthonormalBasis.repr_apply_apply]

private theorem score_sq (X : Design m n) (i : Fin n) : ‖score X i‖ ^ 2 = eigenvalue X i := by
  simpa only [real_inner_self_eq_norm_sq, ite_true] using scores_inner X i i

private theorem coef_retained (X : Design m n) (b : VectorSpace n) (e : VectorSpace m)
    (k : ℕ) (hk : k ≤ finrank ℝ (range X)) (i : Fin n) (hi : i.val < k) :
    coefficient X k (X b + e) i =
      (loadings X).repr b i + ⟪score X i, e⟫_ℝ / eigenvalue X i := by
  have he := ((positive_components_iff_rank X i).mpr (hi.trans_le hk)).ne'
  simp [coefficient, hi, inner_add_right, signal_inner, add_div, he]

/-- Conditional on the design, the coefficient mean and variance in every
loading direction, including omitted and null directions. -/
theorem pcr_coefficient_moments (X : Design m n) (N : NoiseLaw m t) (b : VectorSpace n)
    (k : ℕ) (hk : k ≤ finrank ℝ (range X)) (i : Fin n) :
    let c := fun a => coefficient X k (X b + N.error a) i
    let mu := if i.val < k then (loadings X).repr b i else 0
    (∑ a, N.weight a * c a) = mu ∧
      (∑ a, N.weight a * (c a - mu) ^ 2) =
        if i.val < k then N.sigma ^ 2 / eigenvalue X i else 0 := by
  dsimp only
  by_cases hi : i.val < k
  · have he := ((positive_components_iff_rank X i).mpr (hi.trans_le hk)).ne'
    simp only [hi, ite_true, coef_retained X b _ k hk i hi, add_sub_cancel_left]
    constructor
    · simp_rw [mul_add, ← mul_div_assoc, Finset.sum_add_distrib, ← Finset.sum_mul,
        ← Finset.sum_div, N.centered, N.normalized, one_mul, zero_div, add_zero]
    · simp_rw [div_pow, ← mul_div_assoc, ← Finset.sum_div, N.isotropic, score_sq]
      field_simp
  · simp [coefficient, hi]

/-- Coefficient-space risk, with the retained variance and the omitted squared
bias shown separately. Orthogonality makes the coordinate squares additive. -/
theorem pcr_bias_variance (X : Design m n) (N : NoiseLaw m t) (b : VectorSpace n)
    (k : ℕ) (hk : k ≤ finrank ℝ (range X)) :
    (∑ a, N.weight a * ∑ i,
      (coefficient X k (X b + N.error a) i - (loadings X).repr b i) ^ 2) =
    (∑ i ∈ retained n k, N.sigma ^ 2 / eigenvalue X i) +
      ∑ i ∈ (retained n k)ᶜ, ((loadings X).repr b i) ^ 2 := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm, ← Finset.sum_add_sum_compl (retained n k)]
  congr 1
  · apply Finset.sum_congr rfl
    intro i hi
    have h : i.val < k := (Finset.mem_filter.mp hi).2
    simpa only [h, ite_true] using (pcr_coefficient_moments X N b k hk i).2
  · apply Finset.sum_congr rfl
    intro i hi
    have h : ¬ i.val < k := by simpa [retained] using hi
    simp [coefficient, h, ← Finset.sum_mul, N.normalized]

/-- Restoring one identifiable component adds inverse-eigenvalue variance.
Dropping it improves coefficient MSE exactly when its squared bias is smaller. -/
theorem pcr_one_component_tradeoff (X : Design m n) (N : NoiseLaw m t) (b : VectorSpace n)
    (i : Fin n) (hi : i.val < finrank ℝ (range X)) :
    let risk := fun k => ∑ a, N.weight a *
      (coefficient X k (X b + N.error a) i - (loadings X).repr b i) ^ 2
    (risk i < risk (i.val+1) ↔ ((loadings X).repr b i) ^ 2 < N.sigma ^ 2 / eigenvalue X i) ∧
    (0 < N.sigma ^ 2 / eigenvalue X i ↔ N.sigma ≠ 0) ∧
    (∑ j ∈ retained n (i.val+1), N.sigma ^ 2 / eigenvalue X j) =
      (∑ j ∈ retained n i.val, N.sigma ^ 2 / eigenvalue X j) + N.sigma ^ 2 / eigenvalue X i := by
  have hs : retained n (i.val+1) = insert i (retained n i.val) := by
    ext j
    simp only [retained, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      ← Fin.val_inj]
    omega
  rw [hs, Finset.sum_insert (by simp [retained]), add_comm (N.sigma ^ 2 / eigenvalue X i)]
  dsimp only
  have hr := (pcr_coefficient_moments X N b (i.val+1) hi i).2
  simp only [Nat.lt_succ_self, ite_true] at hr
  rw [hr]
  simp [coefficient, ← Finset.sum_mul, N.normalized, div_pos_iff_of_pos_right
    ((positive_components_iff_rank X i).mpr hi), sq_pos_iff]

/-- The exact dimension conditions for a positive sample denominator and a unit
loading. There is no unit loading at zero channels. -/
theorem calibration_dimensions (m n : ℕ) :
    (0 < (m : ℝ) - 1 ↔ 1 < m) ∧ ((∃ v : VectorSpace n, ‖v‖ = 1) ↔ 0 < n) ∧
    ((∀ j, ∑ a, (0 : Matrix (Fin 1) (Fin 1) ℝ) a j = 0) ∧ (1 : ℝ) - 1 = 0) ∧
    ¬ (∃ v : VectorSpace 0, ‖v‖ = 1) := by
  have unit_iff (d : ℕ) : (∃ v : VectorSpace d, ‖v‖ = 1) ↔ 0 < d := by
    cases d with
    | zero => simp [VectorSpace, Subsingleton.elim _ (0 : VectorSpace 0)]
    | succ n =>
      exact ⟨fun _ => Nat.zero_lt_succ _, fun _ =>
        ⟨EuclideanSpace.basisFun (Fin (n+1)) ℝ 0, OrthonormalBasis.norm_eq_one _ _⟩⟩
  exact ⟨by rw [sub_pos]; norm_cast, unit_iff n, by simp,
    fun h => (Nat.lt_irrefl 0) ((unit_iff 0).mp h)⟩

/-- Sample covariance of a column-centered data matrix with at least two observations. -/
def sampleCovariance (A : Matrix (Fin m) (Fin n) ℝ) :=
  ((m : ℝ) - 1)⁻¹ • (Aᵀ * A)

private theorem score_centered (A : Matrix (Fin m) (Fin n) ℝ)
    (hc : ∀ j, ∑ a, A a j = 0) (i : Fin n) : ∑ a, score A.toEuclideanLin i a = 0 := by
  change ∑ a, (A *ᵥ ⇑(loadings A.toEuclideanLin i)) a = 0
  simp only [Matrix.mulVec, dotProduct]
  rw [Finset.sum_comm]
  simp [← Finset.sum_mul, hc]

private theorem covariance_quadratic (A : Matrix (Fin m) (Fin n) ℝ) (x : VectorSpace n) :
    ⟪x, (sampleCovariance A).toEuclideanLin x⟫_ℝ =
      ‖A.toEuclideanLin x‖ ^ 2 / ((m : ℝ) - 1) := by
  have hgram : (Aᵀ * A).toEuclideanLin = A.toEuclideanLin.adjoint ∘ₗ A.toEuclideanLin := by
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, ← Matrix.toLpLin_mul_same]; rfl
  rw [sampleCovariance, map_smul, LinearMap.smul_apply, hgram, comp_apply, real_inner_smul_right,
    adjoint_inner_right, real_inner_self_eq_norm_sq, mul_comm, div_eq_mul_inv]

/-- For column-centered data, the first loading maximises sample variance over unit loadings. -/
theorem sample_variance_maximised (A : Matrix (Fin m) (Fin (n + 1)) ℝ) (hm : 1 < m)
    (centered : ∀ j, ∑ a, A a j = 0) (x : VectorSpace (n + 1)) (hx : ‖x‖ = 1) :
    let v := loadings A.toEuclideanLin 0
    let C := (sampleCovariance A).toEuclideanLin
    (∑ a, score A.toEuclideanLin 0 a = 0) ∧ ⟪x, C x⟫_ℝ ≤ ⟪v, C v⟫_ℝ ∧
      ⟪v, C v⟫_ℝ = eigenvalue A.toEuclideanLin 0 / ((m : ℝ) - 1) := by
  obtain ⟨hub, he⟩ := first_component_maximises A.toEuclideanLin x hx
  dsimp only
  simp only [covariance_quadratic]
  exact ⟨score_centered A centered 0,
    div_le_div_of_nonneg_right hub ((calibration_dimensions m n).1.mpr hm).le,
    congrArg (fun z => z / ((m : ℝ) - 1)) he⟩

end

end FormalChem.AnalyticalChemistry.PrincipalComponentCalibration
