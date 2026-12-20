import Chemlib.Thermodynamics.EntropyProduction
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Onsager reciprocity from microscopic reversibility

Onsager, *Reciprocal Relations in Irreversible Processes* I and II (1931).
We use orthonormal coordinates in a finite-dimensional space of centered
equilibrium observables. Its dot product is the equilibrium expectation of a
product. The propagator acts on the later observable (the second index of the
covariance). This convention puts the transposed drift on the right in the
regression equation.

## ModelAssumptions

Equilibrium is stationary. Reversing an interval exchanges the endpoints and
applies an orthogonal involution to both observables. The measured observables
have definite time-reversal parity. Regression postulates the macroscopic
linear drift for the right derivative of their equilibrium correlations.
The static covariance is the inverse entropy curvature times a positive
Boltzmann constant. Nonnegative entropy production is a separate hypothesis.
-/

namespace FormalChem.Thermodynamics.OnsagerReciprocity

open Chemlib.Thermodynamics
open Matrix Set
open scoped Matrix
open EntropyProduction (Force System)

noncomputable section

abbrev Square (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

/-- Evolution of centered equilibrium observables in orthonormal coordinates.
The balance identity is imposed on arbitrary microscopic observables, before
choosing the thermodynamic channels. Only forward intervals are used. -/
structure Equilibrium (m : ℕ) where
  T : ℝ → ℝ → Square m
  R : Square m
  involution : R * R = 1
  orthogonal : Rᵀ * R = 1
  initial : ∀ s, T s s = 1
  compose : ∀ s t u, s ≤ t → t ≤ u → T s t * T t u = T s u
  contraction : ∀ s t, s ≤ t → ∀ f : Force m,
    (T s t *ᵥ f) ⬝ᵥ (T s t *ᵥ f) ≤ f ⬝ᵥ f
  stationary : ∀ s t a, s ≤ t → T (s + a) (t + a) = T s t
  reverse : ∀ s t, s ≤ t → ∀ f h : Force m,
    f ⬝ᵥ T s t *ᵥ h = (R *ᵥ h) ⬝ᵥ T (-t) (-s) *ᵥ (R *ᵥ f)

structure Channels {m : ℕ} (E : Equilibrium m) (n : ℕ) where
  obs : Fin n → Force m
  sign : Fin n → ℝ
  parity : ∀ i, sign i = 1 ∨ sign i = -1
  reverse_obs : ∀ i, E.R *ᵥ obs i = sign i • obs i

variable {m n : ℕ} {E : Equilibrium m} (A : Channels E n)

/-- The first index refers to the observable at time zero. -/
def covariance (t : ℝ) : Square n := fun i j => A.obs i ⬝ᵥ E.T 0 t *ᵥ A.obs j

theorem correlation_reversal {t : ℝ} (ht : 0 ≤ t) (i j : Fin n) :
    covariance A t i j = A.sign i * A.sign j * covariance A t j i := by
  have hs : E.T (-t) 0 = E.T 0 t := by
    simpa using E.stationary 0 t (-t) ht
  unfold covariance
  rw [E.reverse 0 t ht, neg_zero, hs, A.reverse_obs, A.reverse_obs,
    Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul]
  simp only [smul_eq_mul]
  ring

private theorem sign_product (same : ∀ i j, A.sign i = A.sign j) (i j : Fin n) :
    A.sign i * A.sign j = 1 := by
  rw [same i j]
  rcases A.parity j with h | h <;> rw [h] <;> norm_num

theorem correlation_symmetric (same : ∀ i j, A.sign i = A.sign j) {t : ℝ} (ht : 0 ≤ t) :
    (covariance A t)ᵀ = covariance A t := by
  ext i j
  simpa only [transpose_apply, sign_product A same, one_mul] using correlation_reversal A ht j i

/-- The upstream quadratic force-flux form evaluated with the entropy curvature. -/
def entropy (g : System n) (S₀ : ℝ) (a : Force n) := S₀ - (1 / 2 : ℝ) * EntropyProduction.sigma g a

def force (g : System n) (a : Force n) : Force n := -EntropyProduction.flux g a

theorem entropy_differential (g : System n) (S₀ : ℝ) (a h : Force n) :
    fderiv ℝ (entropy g S₀) a h = h ⬝ᵥ force g a := by
  have hd := (hasFDerivAt_const S₀ a).sub ((EntropyProduction.sigma_hasFDerivAt g a).const_smul
    (1 / 2 : ℝ))
  change fderiv ℝ ((fun _ : Force n => S₀) - (1 / 2 : ℝ) • EntropyProduction.sigma g) a h = _
  rw [hd.fderiv]
  change 0 - 1 / 2 * (2 * EntropyProduction.form g a h) = _
  rw [EntropyProduction.form_symmetric, EntropyProduction.form_apply, force, dotProduct_neg]
  ring

theorem flux_drift (L : Square n) (g : System n) (a : Force n) :
    L *ᵥ force g a = -((L * g.L) *ᵥ a) := by
  simp [force, EntropyProduction.flux, Matrix.mulVec_neg, Matrix.mulVec_mulVec]

/-- Regression for the later observable at initial lag, entry by entry. -/
def Regression (g : System n) (L : Square n) : Prop :=
  ∀ i j, HasDerivWithinAt (fun t => covariance A t i j)
    (-((covariance A 0 * g.Lᵀ * Lᵀ) i j)) (Ici 0) 0

/-- Applying the same force-flux drift to each correlation row implements
Onsager regression. Passing to components gives the transposed drift. -/
theorem regression_of_force_law (g : System n) (L : Square n)
    (law : ∀ i, HasDerivWithinAt (fun t => covariance A t i)
      (L *ᵥ force g (covariance A 0 i)) (Ici 0) 0) : Regression A g L := by
  intro i j
  have hd := hasDerivWithinAt_pi.mp (law i) j
  apply hd.congr_deriv
  rw [force, EntropyProduction.flux, Matrix.mulVec_neg]
  simp only [Pi.neg_apply, Matrix.mul_apply_eq_vecMul, Matrix.vecMul_transpose]

theorem reciprocal_relations (g : System n) (L : Square n) {k : ℝ} (hk : 0 < k)
    (static : covariance A 0 = k • g.L⁻¹) (reg : Regression A g L) (i j : Fin n) :
    L i j = A.sign i * A.sign j * L j i := by
  have cancel : covariance A 0 * g.Lᵀ * Lᵀ = k • Lᵀ := by
    rw [static, g.symmetry, smul_mul_assoc, g.L.nonsing_inv_mul (g.L.isUnit_iff_isUnit_det.mp
      g.positive.isUnit), smul_mul_assoc, one_mul]
  have hd (p q : Fin n) : HasDerivWithinAt (fun t => covariance A t p q)
      (-(k * L q p)) (Ici 0) 0 := by
    have h := reg p q
    rw [cancel] at h
    exact h
  have hrev := ((hd i j).const_mul (A.sign j * A.sign i)).congr
    (f₁ := fun t => covariance A t j i)
    (fun t ht => correlation_reversal A ht j i) (correlation_reversal A le_rfl j i)
  have he := (hd j i).derivWithin (uniqueDiffWithinAt_Ici 0)
  rw [hrev.derivWithin (uniqueDiffWithinAt_Ici 0)] at he
  apply mul_left_cancel₀ hk.ne' (b := L i j) (c := A.sign i * A.sign j * L j i)
  linarith only [he]

theorem reciprocal_symmetric (g : System n) (L : Square n) {k : ℝ} (hk : 0 < k)
    (static : covariance A 0 = k • g.L⁻¹) (reg : Regression A g L)
    (same : ∀ i j, A.sign i = A.sign j) : Lᵀ = L := by
  ext i j
  simpa only [transpose_apply, sign_product A same, one_mul] using
    reciprocal_relations A g L hk static reg j i

def production (L : Square n) (X : Force n) : ℝ := X ⬝ᵥ L *ᵥ X

theorem production_upstream (S : System n) (X : Force n) :
    production S.L X = EntropyProduction.sigma S X ∧
    production S.L X = ∑ i, EntropyProduction.flux S X i * X i :=
  ⟨rfl, EntropyProduction.sigma_flux_force S X⟩

def symmetricPart (L : Square n) : Square n := (1 / 2 : ℝ) • (L + Lᵀ)

theorem production_symmetric_part (L : Square n) (X : Force n) :
    production L X = production (symmetricPart L) X := by
  simp only [production, symmetricPart, Matrix.smul_mulVec, Matrix.add_mulVec, dotProduct_smul,
    dotProduct_add, dotProduct_transpose_mulVec, smul_eq_mul]
  ring

theorem second_law_iff (L : Square n) :
    (∀ X, 0 ≤ production L X) ↔ (symmetricPart L).PosSemidef := by
  have herm : (symmetricPart L).IsHermitian := by
    ext i j
    simp [symmetricPart, add_comm, mul_add]
  rw [Matrix.posSemidef_iff_dotProduct_mulVec, and_iff_right herm]
  simp only [star_trivial]
  exact forall_congr' fun X => by rw [production_symmetric_part L X]; rfl

/-- The two-channel principal minor also covers coincident indices and zero
diagonal entries, without dividing by a conductance. -/
theorem cross_coupling_bounds (L : Square n) (sym : Lᵀ = L)
    (law : ∀ X, 0 ≤ production L X) (i j : Fin n) :
    0 ≤ L i i ∧ L i j ^ 2 ≤ L i i * L j j := by
  have psd : L.PosSemidef := Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (by simpa [Matrix.IsHermitian] using sym) (by simpa [production] using law)
  have minor := (psd.submatrix ![i,j]).det_nonneg
  have hij : L j i = L i j := congrArg (fun M : Square n => M i j) sym
  rw [Matrix.det_fin_two] at minor
  change 0 ≤ L i i * L j j - L i j * L j i at minor
  rw [hij] at minor
  exact ⟨psd.diag_nonneg, by nlinarith⟩

/-! ### Coupled diffusion and heat-flow example

In units with identity curvature and Boltzmann constant two, the sum and
difference of the channels relax at rates one and three. The microscopic
coordinates are the corresponding orthonormal equilibrium modes.
-/

namespace Coupled

private def rate : Fin 2 → ℝ := ![1, 3]

private def kernel (s t : ℝ) : Square 2 :=
  diagonal (fun i => Real.exp (-rate i * (t - s)))

def equilibrium : Equilibrium 2 where
  T := kernel
  R := 1
  involution := one_mul _
  orthogonal := by simp
  initial := by simp [kernel]
  compose := by
    intro s t u _ _
    rw [kernel, kernel, kernel, diagonal_mul_diagonal]
    congr 1
    funext i
    rw [← Real.exp_add]
    congr 1
    ring
  contraction := by
    intro s t hst f
    simp only [kernel, mulVec_diagonal, dotProduct]
    apply Finset.sum_le_sum
    intro i _
    have hr : 0 ≤ rate i := by fin_cases i <;> norm_num [rate]
    have he := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr)
      (sub_nonneg.mpr hst))
    have hsq := mul_le_mul he he (Real.exp_pos _).le zero_le_one
    nlinarith only [mul_le_mul_of_nonneg_right hsq (sq_nonneg (f i))]
  stationary := by
    intro s t a _
    simp [kernel]
  reverse := by
    intro s t _ f h
    simp only [one_mulVec, kernel, neg_sub_neg, mulVec_diagonal, dotProduct]
    apply Finset.sum_congr rfl
    intro i _
    ring

private def weight : Fin 2 → ℝ := ![1, -1]

def channels : Channels equilibrium 2 where
  obs := fun i => ![1, weight i]
  sign := fun _ => 1
  parity := fun _ => Or.inl rfl
  reverse_obs := by simp [equilibrium]

def curvature : System 2 where
  L := 1
  symmetry := transpose_one
  positive := Matrix.PosDef.one

def transport : Square 2 := !![2, -1; -1, 2]

/-- In physical channel coordinates the diagonal is the sum of the two
exponentials and the off-diagonal is their difference. -/
theorem covariance_explicit (t : ℝ) :
    covariance channels t =
      !![Real.exp (-t) + Real.exp (-3*t), Real.exp (-t) - Real.exp (-3*t);
         Real.exp (-t) - Real.exp (-3*t), Real.exp (-t) + Real.exp (-3*t)] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [covariance, channels, equilibrium, kernel, rate, weight, dotProduct, mulVec_diagonal,
      Fin.sum_univ_two] <;> ring

theorem static_covariance : covariance channels 0 = (2 : ℝ) • curvature.L⁻¹ := by
  rw [covariance_explicit]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [curvature, Matrix.one_apply]

/-- Diagonalizing the transport matrix identifies the same covariance with
the matrix exponential of the macroscopic drift. -/
theorem covariance_matrix_exp (t : ℝ) :
    covariance channels t = NormedSpace.exp ((-t) • transport) * covariance channels 0 := by
  let U : (Square 2)ˣ :=
    { val := !![1, 1; 1, -1]
      inv := !![1/2, 1/2; 1/2, -1/2]
      val_inv := by
        ext i j
        fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]
      inv_val := by
        ext i j
        fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two] }
  let d : Fin 2 → ℝ := ![-t, -3*t]
  have diag : (-t) • transport = (U : Square 2) * diagonal d * (↑(U⁻¹) : Square 2) := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [U, d, transport, Matrix.mul_apply, vecMul_diagonal, Fin.sum_univ_two]
      <;> ring
  rw [diag, Matrix.exp_units_conj U, Matrix.exp_diagonal, Pi.exp_def, ← Real.exp_eq_exp_ℝ,
    covariance_explicit, static_covariance]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [U, d, curvature, Matrix.mul_apply, Matrix.vecMul, Matrix.diagonal, dotProduct,
      Fin.sum_univ_two, Matrix.vecHead, Matrix.vecTail] <;> ring

/-- Each covariance row follows the physical flux law throughout the
relaxation. This also checks the generator of the explicit propagator. -/
theorem covariance_evolution (t : ℝ) (i : Fin 2) :
    HasDerivAt (fun u => covariance channels u i)
      (transport *ᵥ force curvature (covariance channels t i)) t := by
  have slow : HasDerivAt (fun u : ℝ => Real.exp (-u)) (-Real.exp (-t)) t := by
    simpa using (hasDerivAt_id t).neg.exp
  have fast : HasDerivAt (fun u : ℝ => Real.exp (-3*u)) (Real.exp (-3*t) * (-3)) t := by
    simpa using ((hasDerivAt_id t).const_mul (-3 : ℝ)).exp
  apply hasDerivAt_pi.mpr
  intro j
  simp_rw [covariance_explicit]
  fin_cases i <;> fin_cases j <;>
    first
    | apply (slow.add fast).congr_deriv
    | apply (slow.sub fast).congr_deriv
  all_goals
    simp [force, EntropyProduction.flux, curvature, transport, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two]
    ring

theorem regression : Regression channels curvature transport :=
  regression_of_force_law channels curvature transport fun i =>
    (covariance_evolution 0 i).hasDerivWithinAt

theorem second_law (X : Force 2) : 0 ≤ production transport X := by
  change 0 ≤ X ⬝ᵥ transport *ᵥ X
  simp [transport, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  nlinarith [sq_nonneg (X 0 - X 1), sq_nonneg (X 0), sq_nonneg (X 1)]

theorem coupled_reciprocity :
    (∀ t ≥ 0, (covariance channels t)ᵀ = covariance channels t) ∧
    transportᵀ = transport ∧ transport 0 1 = -1 ∧ (symmetricPart transport).PosSemidef ∧
    ∀ i j, 0 ≤ transport i i ∧ transport i j ^ 2 ≤ transport i i * transport j j := by
  have sym := reciprocal_symmetric channels curvature transport (by norm_num : (0 : ℝ) < 2)
    static_covariance regression (fun _ _ => rfl)
  exact ⟨fun _ ht => correlation_symmetric channels (fun _ _ => rfl) ht,
    sym, rfl, (second_law_iff transport).mp second_law,
    cross_coupling_bounds transport sym second_law⟩

end Coupled

end

end FormalChem.Thermodynamics.OnsagerReciprocity
