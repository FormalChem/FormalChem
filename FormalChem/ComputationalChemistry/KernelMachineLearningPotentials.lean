module

public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Chemlib.ComputationalChemistry.Equivariance
public import Mathlib.Analysis.InnerProductSpace.Reproducing
public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
public import Mathlib.Probability.ConditionalExpectation
public import Mathlib.Probability.UniformOn
public import Mathlib.Probability.CondVar

/-! # Real kernel regression and atom-centred potentials

The ridge loss uses a sum of squared errors. For prediction, observations and
target are centred by their known means. Second moments determine the linear
prediction error; joint Gaussianity identifies it with the conditional variance.

## KernelPotentialModel

1. `KernelPotentialModel` specifies centered square-integrable observations and target, a positive
   semidefinite kernel matrix, positive noise variance, training covariance K + rI and target
   cross-covariance k.
2. The diagonal noise term assigns equal extra variance to each training observation.
3. With kernel and noise in the same variance units, eigenvalue-to-noise ratios range from zero
   upwards. The linear predictor needs no large signal limit.
4. Correlated measurement errors can change the covariance. Second moments alone cannot
   establish Gaussian conditional laws.
5. `expansion_evaluation` evaluates a finite kernel expansion by the reproducing property alone.

## Physical Scope
- Quantities use the units and types declared by this module.
- Positivity and regularity hypotheses mark its admissible regime.
- Equations follow the stated coordinates and constitutive conventions.
- Results cover the finite or asymptotic regime in their hypotheses.
- Behavior outside those hypotheses is not inferred by these results.
-/

@[expose] public section

noncomputable section

namespace FormalChem.ComputationalChemistry.KernelMachineLearningPotentials

open Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators RealInnerProductSpace ProbabilityTheory

variable {I : Type*} [Fintype I]

private theorem solve_system [DecidableEq I] {A : Matrix I I ℝ} (h : A.PosDef) (b : I → ℝ) :
    A *ᵥ (A⁻¹ *ᵥ b) = b := by
  rw [mulVec_mulVec, A.mul_nonsing_inv ((isUnit_iff_isUnit_det A).mp h.isUnit), one_mulVec]

section Regression

variable {H X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [RKHS ℝ H X ℝ]

/-- Training sections for scalar evaluation. -/
def sectionAt (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H X ℝ] (x : X) : H := RKHS.kerFun H x (1 : ℝ)

/-- Finite expansion in the training sections. -/
def expansion (x : I → X) (a : I → ℝ) : H := ∑ i, a i • sectionAt H (x i)

/-- Matrix of training kernel values plus the ridge penalty on the diagonal. -/
def ridgeMatrix (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H X ℝ] [DecidableEq I] (x : I → X) (r : ℝ) : Matrix I I ℝ :=
  gram ℝ (fun i => sectionAt H (x i)) + r • 1

/-- Regularized least-squares loss. -/
def ridgeLoss (x : I → X) (y : I → ℝ) (r : ℝ) (f : H) : ℝ :=
  (∑ i, (f (x i) - y i) ^ 2) + r * ‖f‖ ^ 2

/-- Evaluation of a kernel expansion. -/
theorem expansion_evaluation (x : I → X) (a : I → ℝ) (z : X) :
    (expansion x a : H) z = ∑ i, a i * (RKHS.kernel H z (x i)) 1 := by
  rw [← RKHS.eval_apply, expansion, map_sum]
  simp [sectionAt]

variable [DecidableEq I]

omit [Fintype I] in
/-- Positive definiteness of the regularized Gram matrix. -/
theorem ridgeMatrix_posDef (x : I → X) {r : ℝ} (hr : 0 < r) : (ridgeMatrix H x r).PosDef :=
  Matrix.PosDef.posSemidef_add (posSemidef_gram ..) (Matrix.PosDef.one.smul hr)

/-- Uniqueness of the ridge coefficients. -/
theorem ridge_coefficients_unique (x : I → X) (y : I → ℝ) {r : ℝ} (hr : 0 < r) :
    ∃! a, ridgeMatrix H x r *ᵥ a = y := by
  have h := ridgeMatrix_posDef (H := H) x hr
  exact ⟨_, solve_system h y, fun _ ha => h.mulVec_injective (ha.trans (solve_system h y).symm)⟩

private theorem section_inner (z : X) (v : H) : ⟪sectionAt H z, v⟫ = v z := by
  simp [sectionAt]

omit [DecidableEq I] in
private theorem gram_row (x : I → X) (a : I → ℝ) (i : I) :
    (gram ℝ (fun j => sectionAt H (x j)) *ᵥ a) i = (expansion x a : H) (x i) := by
  rw [← section_inner, expansion, inner_sum]
  simp [mulVec, dotProduct, real_inner_smul_right, mul_comm]

/-- The normal equations cancel the first variation in every Hilbert-space direction. -/
theorem ridge_excess (x : I → X) (y a : I → ℝ) (r : ℝ)
    (ha : ridgeMatrix H x r *ᵥ a = y) (v : H) :
    ridgeLoss x y r (expansion x a + v) - ridgeLoss x y r (expansion x a : H) =
      (∑ i, (v (x i)) ^ 2) + r * ‖v‖ ^ 2 := by
  let f : H := expansion x a
  have resid (i : I) : f (x i) - y i = -(r * a i) := by
    have hi := congrFun ha i
    rw [ridgeMatrix, add_mulVec, smul_mulVec, one_mulVec] at hi
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, gram_row] at hi
    change (expansion x a : H) (x i) - y i = _
    linarith
  have hv : ⟪f, v⟫ = ∑ i, a i * v (x i) := by
    simp [f, expansion, sum_inner, real_inner_smul_left, section_inner]
  have each (i : I) : ((f + v) (x i) - y i) ^ 2 - (f (x i) - y i) ^ 2 =
      v (x i) ^ 2 - (2 * r) * (a i * v (x i)) := by
    simp only [RKHS.coe_add, Pi.add_apply]
    linear_combination 2 * v (x i) * resid i
  change ridgeLoss x y r (f + v) - ridgeLoss x y r f = _
  unfold ridgeLoss
  have hs := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => each i)
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum] at hs
  rw [norm_add_sq_real, hv]
  linarith

/-- A function minimizes ridge loss on the entire RKHS exactly when it is
the section expansion given by the finite linear solve. -/
theorem ridge_representer (x : I → X) (y : I → ℝ) {r : ℝ} (hr : 0 < r) (g : H) :
    (∀ f : H, ridgeLoss x y r g ≤ ridgeLoss x y r f) ↔
      g = expansion x ((ridgeMatrix H x r)⁻¹ *ᵥ y) := by
  let a := (ridgeMatrix H x r)⁻¹ *ᵥ y
  let f : H := expansion x a
  have gap (v : H) := ridge_excess x y a r (solve_system (ridgeMatrix_posDef (H :=
    H) x hr) y) (v - f)
  change (∀ z : H, ridgeLoss x y r g ≤ ridgeLoss x y r z) ↔ g = f
  have bound (z : H) : r * ‖z - f‖ ^ 2 ≤ ridgeLoss x y r z - ridgeLoss x y r f := by
    have hz := gap z
    change ridgeLoss x y r (f + (z - f)) - ridgeLoss x y r f = _ at hz
    rw [add_sub_cancel] at hz
    rw [hz]
    exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  constructor
  · intro hm
    by_contra h
    have hn := norm_pos_iff.mpr (sub_ne_zero.mpr h)
    linarith [bound g, hm f, mul_pos hr (sq_pos_of_pos hn)]
  · rintro rfl z
    linarith [bound z, mul_nonneg hr.le (sq_nonneg ‖z - f‖)]

/-- The ridge expansion at a query equals the linear predictor on the labels
with weights obtained by solving against the query covariance vector. -/
theorem ridge_prediction_weights (x : I → X) (y : I → ℝ) {r : ℝ} (hr : 0 < r) (z : X) :
    let A := ridgeMatrix H x r
    let k := fun i => (RKHS.kernel H z (x i)) 1
    (expansion x (A⁻¹ *ᵥ y) : H) z = (A⁻¹ *ᵥ k) ⬝ᵥ y := by
  dsimp only
  rw [expansion_evaluation]
  let A := ridgeMatrix H x r
  let k := fun i => (RKHS.kernel H z (x i)) 1
  have hp : A.PosDef := ridgeMatrix_posDef x hr
  have h := hp.isHermitian.isSymm.dotProduct_mulVec_comm (x := A⁻¹ *ᵥ y) (y := A⁻¹ *ᵥ k)
  rwa [solve_system hp k, solve_system hp y] at h

end Regression

section LocalEnergy

open Chemlib.ComputationalChemistry.Equivariance

variable {N S D : Type*} [Fintype N]

/-- Squared distance between two sites. -/
def pairSq (q : Config N) (i j : N) : ℝ := (q i - q j) ⬝ᵥ (q i - q j)

/-- Each channel can incorporate species dependence and a radial cutoff. -/
def descriptor (s : N → S) (channel : D → S → S → ℝ → ℝ) (q : Config N) (i : N) (d : D) : ℝ :=
  ∑ j, channel d (s i) (s j) (pairSq q i j)

/-- Sum of one shared readout per species over arbitrary local descriptors. -/
def atomicEnergy (s : N → S) (desc : Config N → N → D) (readout : S → D → ℝ)
    (q : Config N) : ℝ := ∑ i, readout (s i) (desc q i)

/-- A configuration change preserving the species and descriptors up to
reindexing preserves the total energy for every shared readout. -/
theorem atomicEnergy_invariant (s : N → S) (desc : Config N → N → D) (readout : S → D → ℝ)
    (p : Equiv.Perm N) (hs : ∀ i, s (p i) = s i) {q q' : Config N}
    (hd : ∀ i, desc q' i = desc q (p i)) :
    atomicEnergy s desc readout q' = atomicEnergy s desc readout q := by
  unfold atomicEnergy
  rw [← Equiv.sum_comp p (fun i => readout (s i) (desc q i))]
  simp only [hd, hs]

/-- Energy assembled from local atomic contributions. -/
def localEnergy (s : N → S) (channel : D → S → S → ℝ → ℝ) (readout : S → (D → ℝ) → ℝ)
    (q : Config N) : ℝ := atomicEnergy s (descriptor s channel) readout q

omit [Fintype N] in
/-- Rigid motions preserve squared distances. -/
theorem pairSq_rigid (Q : Matrix (Fin 3) (Fin 3) ℝ) (hQ : Q ∈ orthogonalGroup _ ℝ)
    (t : Fin 3 → ℝ) (q : Config N) (i j : N) :
    pairSq (translate t (applyOrth Q q)) i j = pairSq q i j := by
  have h : Qᵀ * Q = 1 := (mem_orthogonalGroup_iff' _ _).mp hQ
  simp only [pairSq, translate, applyOrth, add_sub_add_right_eq_sub, ← mulVec_sub]
  rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, h, one_mulVec]

private theorem descriptor_relabel (s : N → S) (channel : D → S → S → ℝ → ℝ) (p : Equiv.Perm N)
    (hs : ∀ i, s (p i) = s i) (q : Config N) (i : N) :
    descriptor s channel (q ∘ p) i = descriptor s channel q (p i) := by
  funext d
  unfold descriptor
  rw [← Equiv.sum_comp p (fun j => channel d (s (p i)) (s j) (pairSq q (p i) j))]
  simp [hs, pairSq]

/-- Relabeling the atoms preserves local energy. -/
theorem localEnergy_relabel (s : N → S) (channel : D → S → S → ℝ → ℝ)
    (readout : S → (D → ℝ) → ℝ) (p : Equiv.Perm N) (hs : ∀ i, s (p i) = s i) (q : Config N) :
    localEnergy s channel readout (q ∘ p) = localEnergy s channel readout q := by
  exact atomicEnergy_invariant s _ readout p hs (descriptor_relabel s channel p hs q)

/-- Rigid motions preserve local energy. -/
theorem localEnergy_rigid (s : N → S) (channel : D → S → S → ℝ → ℝ)
    (readout : S → (D → ℝ) → ℝ) (Q : Matrix (Fin 3) (Fin 3) ℝ) (hQ : Q ∈ orthogonalGroup _ ℝ)
    (t : Fin 3 → ℝ) (q : Config N) :
    localEnergy s channel readout (translate t (applyOrth Q q)) =
      localEnergy s channel readout q := by
  have hd (i : N) : descriptor s channel (translate t (applyOrth Q q)) i =
    descriptor s channel q i := by
    funext d
    simp [descriptor, pairSq_rigid Q hQ]
  exact atomicEnergy_invariant s _ readout (Equiv.refl N) (fun _ => rfl) hd

end LocalEnergy

section Prediction

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Y : Ω → I → ℝ} {T : Ω → ℝ}

/-- Covariances of the observed training labels (including observation noise). -/
def observationCov (P : Measure Ω) (Y : Ω → I → ℝ) : Matrix I I ℝ :=
  .of fun i j => cov[fun ω => Y ω i, fun ω => Y ω j; P]

/-- Covariance of observations with the query. -/
def queryCov (P : Measure Ω) (Y : Ω → I → ℝ) (T : Ω → ℝ) (i : I) : ℝ :=
  cov[fun ω => Y ω i, T; P]

/-- Linear prediction from the observed values. -/
def predict (b : I → ℝ) (Y : Ω → I → ℝ) (ω : Ω) : ℝ := b ⬝ᵥ Y ω

omit [IsProbabilityMeasure P] in
private theorem predict_lp (hY : ∀ i, MemLp (fun ω => Y ω i) 2 P) (b : I → ℝ) :
    MemLp (predict b Y) 2 P :=
  memLp_finsetSum _ (fun i _ => (hY i).const_mul (b i))

private theorem centered_prediction_unbiased (hY : ∀ i, MemLp (fun ω => Y ω i) 2 P)
    (mY : ∀ i, ∫ ω, Y ω i ∂P = 0) (mT : ∫ ω, T ω ∂P = 0) (b : I → ℝ) :
    ∫ ω, predict b Y ω ∂P = ∫ ω, T ω ∂P := by
  unfold predict dotProduct
  rw [integral_finsetSum _ (fun i _ => ((hY i).integrable one_le_two).const_mul (b i))]
  simp [integral_const_mul, mY, mT]

private theorem cov_predict (hY : ∀ i, MemLp (fun ω => Y ω i) 2 P) (hT : MemLp T 2 P) (b : I → ℝ) :
    cov[predict b Y, T; P] = b ⬝ᵥ queryCov P Y T := by
  unfold predict dotProduct queryCov
  rw [covariance_fun_sum_left (fun i => (hY i).const_mul (b i)) hT]
  simp [covariance_const_mul_left]

private theorem cov_row (hY : ∀ i, MemLp (fun ω => Y ω i) 2 P) (b : I → ℝ) (i : I) :
    cov[fun ω => Y ω i, predict b Y; P] = (observationCov P Y *ᵥ b) i := by
  rw [covariance_comm, cov_predict hY (hY i)]
  unfold dotProduct mulVec queryCov observationCov
  exact Finset.sum_congr rfl fun j _ => by simp [covariance_comm (X := fun ω => Y ω j), mul_comm]

/-- The residual at the covariance solve is orthogonal to each observation. -/
theorem residual_uncorrelated (hY : ∀ i, MemLp (fun ω => Y ω i) 2 P) (hT : MemLp T 2 P)
    {b : I → ℝ} (hb : observationCov P Y *ᵥ b = queryCov P Y T) (i : I) :
    cov[T - predict b Y, fun ω => Y ω i; P] = 0 := by
  rw [covariance_comm, covariance_sub_right (hY i) hT (predict_lp hY b), cov_row hY, hb]
  exact sub_self _

private theorem variance_error (hY : ∀ i, MemLp (fun ω => Y ω i) 2 P) (hT : MemLp T 2 P)
    (b : I → ℝ) :
    Var[T - predict b Y; P] =
      Var[T; P] - 2 * (b ⬝ᵥ queryCov P Y T) + b ⬝ᵥ (observationCov P Y *ᵥ b) := by
  have hv : queryCov P Y (predict b Y) = observationCov P Y *ᵥ b := funext (cov_row hY b)
  have h := predict_lp hY b
  rw [variance_sub hT h, covariance_comm, cov_predict hY hT, ← covariance_self h.aemeasurable,
    cov_predict hY h, hv]

variable [DecidableEq I]

/-- Variance of the optimal linear prediction error. -/
theorem linear_prediction_variance (hY : ∀ i, MemLp (fun ω => Y ω i) 2 P) (hT : MemLp T 2 P)
    (hC : (observationCov P Y).PosDef) :
    let k := queryCov P Y T
    let A := observationCov P Y
    Var[T - predict (A⁻¹ *ᵥ k) Y; P] = Var[T; P] - k ⬝ᵥ (A⁻¹ *ᵥ k) := by
  dsimp only
  rw [variance_error hY hT, solve_system hC, dotProduct_comm (queryCov P Y T)]
  ring

/-- For centred variables the covariance solve is unbiased and strictly beats
every other linear predictor in error variance. -/
theorem kernel_best_linear_unbiased (hY : ∀ i, MemLp (fun ω => Y ω i) 2 P) (hT : MemLp T 2 P)
    (mY : ∀ i, ∫ ω, Y ω i ∂P = 0) (mT : ∫ ω, T ω ∂P = 0) (hC : (observationCov P Y).PosDef) :
    let b := (observationCov P Y)⁻¹ *ᵥ queryCov P Y T
    (∫ ω, predict b Y ω ∂P = ∫ ω, T ω ∂P) ∧
      ∀ c ≠ b, Var[T - predict b Y; P] < Var[T - predict c Y; P] := by
  let A := observationCov P Y
  let k := queryCov P Y T
  let b := A⁻¹ *ᵥ k
  have hb : A *ᵥ b = k := solve_system hC k
  refine ⟨centered_prediction_unbiased hY mY mT b, fun c hc => ?_⟩
  have hp := hC.dotProduct_mulVec_pos (sub_ne_zero.mpr hc)
  change 0 < star (c - b) ⬝ᵥ (A *ᵥ (c - b)) at hp
  have hs := hC.isHermitian.isSymm.dotProduct_mulVec_comm (x := b) (y := c)
  change b ⬝ᵥ (A *ᵥ c) = c ⬝ᵥ (A *ᵥ b) at hs
  rw [hb] at hs
  simp only [star_trivial, mulVec_sub, sub_dotProduct, dotProduct_sub, hb, hs] at hp
  rw [variance_error hY hT, variance_error hY hT]
  change Var[T; P] - 2 * (b ⬝ᵥ k) + b ⬝ᵥ (A *ᵥ b) <
    Var[T; P] - 2 * (c ⬝ᵥ k) + c ⬝ᵥ (A *ᵥ c)
  rw [hb]
  linarith

private def weightMap (b : I → ℝ) : (I → ℝ) →L[ℝ] ℝ :=
  ∑ i, b i • ContinuousLinearMap.proj (R := ℝ) i

omit [DecidableEq I] in
private theorem weightMap_apply (b y : I → ℝ) : weightMap b y = b ⬝ᵥ y := by
  simp [weightMap, dotProduct]

omit [DecidableEq I] in
private theorem gaussian_residual_independent (hG : HasGaussianLaw (fun ω => (T ω, Y ω)) P)
    (hY : ∀ i, MemLp (fun ω => Y ω i) 2 P) (hT : MemLp T 2 P) {b : I → ℝ}
    (hb : observationCov P Y *ᵥ b = queryCov P Y T) : IndepFun (T - predict b Y) Y P := by
  let R := T - predict b Y
  let fst := ContinuousLinearMap.fst ℝ ℝ (I → ℝ)
  let snd := ContinuousLinearMap.snd ℝ ℝ (I → ℝ)
  let L : (ℝ × (I → ℝ)) →L[ℝ] ((Unit → ℝ) × (I → ℝ)) :=
    (ContinuousLinearMap.pi fun _ : Unit => fst - (weightMap b).comp snd).prod snd
  have hpair : HasGaussianLaw (fun ω => (fun _ : Unit => R ω, Y ω)) P := by
    convert hG.map L using 1
    ext ω i <;> simp [L, fst, snd, R, predict, weightMap_apply]
  have hi := hpair.indepFun_of_covariance_eval (X := fun _ : Unit => R)
      (Y := fun i ω => Y ω i) (fun _ i => residual_uncorrelated hY hT hb i)
  exact hi.comp (measurable_pi_apply ()) measurable_id

/-- Information carried by the full training vector. -/
abbrev observedSigma (Y : Ω → I → ℝ) : MeasurableSpace Ω := MeasurableSpace.comap Y inferInstance

/-- Under a jointly Gaussian prior, conditioning on the entire observed
vector gives the kernel predictor and the Schur complement almost surely. -/
theorem gaussian_posterior (hG : HasGaussianLaw (fun ω => (T ω, Y ω)) P)
    (hYm : Measurable Y) (hTm : Measurable T)
    (mY : ∀ i, ∫ ω, Y ω i ∂P = 0) (mT : ∫ ω, T ω ∂P = 0) (hC : (observationCov P Y).PosDef) :
    let k := queryCov P Y T
    let b := (observationCov P Y)⁻¹ *ᵥ k
    (P[T | observedSigma Y] =ᵐ[P] predict b Y) ∧
      (Var[T; P | observedSigma Y] =ᵐ[P] fun _ => Var[T; P] - k ⬝ᵥ b) := by
  have hm : (observedSigma Y) ≤ mΩ := hYm.comap_le
  let k := queryCov P Y T
  let b := (observationCov P Y)⁻¹ *ᵥ k
  let R := T - predict b Y
  let fst := ContinuousLinearMap.fst ℝ ℝ (I → ℝ)
  let snd := ContinuousLinearMap.snd ℝ ℝ (I → ℝ)
  have hT : MemLp T 2 P := (hG.map fst).memLp_two
  have hY (i : I) : MemLp (fun ω => Y ω i) 2 P :=
    (hG.map ((ContinuousLinearMap.proj i).comp snd)).memLp_two
  have hpred := predict_lp hY b
  have hpredeq : (weightMap b) ∘ Y = predict b Y := funext fun ω => weightMap_apply b (Y ω)
  have hpmeas : Measurable[observedSigma Y] (predict b Y) :=
    hpredeq ▸ (weightMap b).continuous.measurable.comp (Measurable.of_comap_le le_rfl)
  have hRm : Measurable R := hTm.sub (hpmeas.mono hm le_rfl)
  have hR : MemLp R 2 P := hT.sub hpred
  have hmean : ∫ ω, R ω ∂P = 0 := by
    rw [show R = T - predict b Y from rfl, integral_sub' (hT.integrable one_le_two)
      (hpred.integrable one_le_two), centered_prediction_unbiased hY mY mT b, sub_self]
  have hind : IndepFun R Y P := gaussian_residual_independent hG hY hT (solve_system hC k)
  have hrm : Measurable[MeasurableSpace.comap R inferInstance] R := Measurable.of_comap_le le_rfl
  have hzero := condExp_indep_eq hRm.comap_le hm hrm.stronglyMeasurable hind
  have hsq := condExp_indep_eq hRm.comap_le hm (hrm.pow_const 2).stronglyMeasurable hind
  have hsub := condExp_sub (hT.integrable one_le_two) (hpred.integrable one_le_two)
    (observedSigma Y)
  rw [condExp_of_stronglyMeasurable hm hpmeas.stronglyMeasurable (hpred.integrable
    one_le_two)] at hsub
  change (P[T | observedSigma Y] =ᵐ[P] predict b Y) ∧
    (Var[T; P | observedSigma Y] =ᵐ[P] fun _ => Var[T; P] - k ⬝ᵥ b)
  have hpost : P[T | observedSigma Y] =ᵐ[P] predict b Y := by
    filter_upwards [hsub, hzero] with ω h₁ h₂
    change _ = (P[T | observedSigma Y]) ω - predict b Y ω at h₁
    change (P[R | observedSigma Y]) ω = ∫ ω, R ω ∂P at h₂
    rw [hmean] at h₂
    exact sub_eq_zero.mp (h₁.symm.trans h₂)
  refine ⟨hpost, ?_⟩
  have he : (T - P[T | observedSigma Y]) ^ 2 =ᵐ[P] R ^ 2 := by
    filter_upwards [hpost] with ω hω
    simp only [Pi.pow_apply, Pi.sub_apply, hω, R]
  have hvar : ∫ ω, R ω ^ 2 ∂P = Var[T; P] - k ⬝ᵥ b := by
    have hv := variance_eq_sub hR
    rw [hmean, zero_pow (by decide : 2 ≠ 0), sub_zero] at hv
    exact hv.symm.trans (linear_prediction_variance hY hT hC)
  unfold condVar
  exact (condExp_congr_ae he).trans (hsq.trans (Filter.Eventually.of_forall fun _ => hvar))

/-- Moment assumptions for a scalar query, a latent training kernel, and
a positive diagonal observation noise variance. -/
structure KernelPotentialModel (P : Measure Ω) (Y : Ω → I → ℝ) (T : Ω → ℝ)
    (K : Matrix I I ℝ) (k : I → ℝ) (r : ℝ) : Prop where
  kernel_psd : K.PosSemidef
  noise_pos : 0 < r
  training_cov : observationCov P Y = K + r • 1
  query_cov : queryCov P Y T = k
  training_lp : ∀ i, MemLp (fun ω => Y ω i) 2 P
  query_lp : MemLp T 2 P
  training_mean : ∀ i, ∫ ω, Y ω i ∂P = 0
  query_mean : ∫ ω, T ω ∂P = 0

/-- Prediction bounds under the covariance assumptions. -/
theorem KernelPotentialModel_bridge {K : Matrix I I ℝ} {k : I → ℝ} {r : ℝ}
    (h : KernelPotentialModel P Y T K k r) :
    let b := (K + r • 1)⁻¹ *ᵥ k
    (∫ ω, predict b Y ω ∂P = ∫ ω, T ω ∂P) ∧
      (∀ c ≠ b, Var[T - predict b Y; P] < Var[T - predict c Y; P]) ∧
      Var[T - predict b Y; P] = Var[T; P] - k ⬝ᵥ b := by
  have hC : (observationCov P Y).PosDef := h.training_cov ▸
    Matrix.PosDef.posSemidef_add h.kernel_psd (Matrix.PosDef.one.smul h.noise_pos)
  have hb := kernel_best_linear_unbiased h.training_lp h.query_lp h.training_mean h.query_mean hC
  have hv := linear_prediction_variance h.training_lp h.query_lp hC
  dsimp only at hb hv ⊢
  rw [h.training_cov, h.query_cov] at hb hv
  exact ⟨hb.1, hb.2, hv⟩

private theorem three_point_mean (f : Fin 3 → ℝ) :
    ∫ ω, f ω ∂uniformOn Set.univ = (f 0 + f 1 + f 2) / 3 := by
  rw [integral_fintype .of_finite]
  simp [Fin.sum_univ_three, measureReal_def, uniformOn_univ]
  ring

/-- In a centred three-point prior the query is determined by the observation,
but uncorrelated with it. The linear prediction error has variance two. -/
theorem covariance_only_counterexample :
    let P := uniformOn (Set.univ : Set (Fin 3))
    let Y := fun (i : Fin 3) (_ : Unit) => (![(-1), 0, 1] : Fin 3 → ℝ) i
    let T := fun i => 3 * Y i () ^ 2 - 2
    KernelPotentialModel P Y T ((1 / 3 : ℝ) • 1) 0 (1 / 3) ∧
      Var[T - predict ((observationCov P Y)⁻¹ *ᵥ queryCov P Y T) Y; P] = 2 ∧
      Var[T; P | observedSigma Y] = 0 := by
  dsimp only
  let P := uniformOn (Set.univ : Set (Fin 3))
  let Y := fun (i : Fin 3) (_ : Unit) => (![(-1), 0, 1] : Fin 3 → ℝ) i
  let T := fun i => 3 * Y i () ^ 2 - 2
  have hm : KernelPotentialModel P Y T ((1 / 3 : ℝ) • 1) 0 (1 / 3) := by
    refine ⟨Matrix.PosSemidef.one.smul (by norm_num), by norm_num, ?_, ?_,
      fun _ => .of_discrete, .of_discrete, ?_, ?_⟩
    · ext i j
      cases i
      cases j
      unfold observationCov
      rw [Matrix.of_apply, covariance_eq_sub .of_discrete .of_discrete]
      norm_num [P, three_point_mean, Y, Matrix.one_apply]
    · funext i
      unfold queryCov
      rw [covariance_eq_sub .of_discrete .of_discrete]
      norm_num [P, three_point_mean, T, Y]
    · intro i
      norm_num [P, three_point_mean, Y]
    · norm_num [P, three_point_mean, T, Y]
  refine ⟨hm, ?_, ?_⟩
  · have hv : Var[T; P] = 2 := by
      rw [variance_eq_sub (MemLp.of_discrete (f := T))]
      norm_num [P, three_point_mean, T, Y]
    change Var[T - predict ((observationCov P Y)⁻¹ *ᵥ queryCov P Y T) Y; P] = 2
    rw [hm.query_cov]
    have hz : predict 0 Y = 0 := funext fun ω => zero_dotProduct _
    simpa [hz] using hv
  · have hY : Measurable[observedSigma Y] Y := Measurable.of_comap_le le_rfl
    have hT : Measurable[observedSigma Y] T := by
      exact (measurable_const.mul (((measurable_pi_apply ()).comp hY).pow_const 2)).sub
        measurable_const
    have hle : observedSigma Y ≤ (inferInstance : MeasurableSpace (Fin 3)) :=
      (Measurable.of_discrete (f := Y)).comap_le
    change Var[T; P | observedSigma Y] = 0
    rw [condVar, condExp_of_stronglyMeasurable hle hT.stronglyMeasurable (.of_finite), sub_self]
    simp

end Prediction

end FormalChem.ComputationalChemistry.KernelMachineLearningPotentials
