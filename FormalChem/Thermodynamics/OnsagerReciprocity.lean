module

public import Chemlib.Foundations.Premises
public import Chemlib.Thermodynamics.EntropyProduction
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Onsager reciprocity from microscopic reversibility

The propagator acts on the later observable, indexed by the second channel.
Consequently the transposed macroscopic drift acts on the right of the
covariance matrix. The abstract argument uses orthonormal coordinates for
the equilibrium inner product. The finite Markov model in `Microscopic`
retains the equilibrium weights and reverses the external field explicitly.

References include Onsager, *Reciprocal Relations in Irreversible Processes*
I and II (1931), Casimir, *On Onsager's Principle of Microscopic Reversibility*
(1945), and de Groot and Mazur, *Non-Equilibrium Thermodynamics* (1962).

## ModelAssumptions

- **Premise structure.** `Equilibrium` assumes stationary, contractive evolution
  with reversal by an orthogonal involution. `Microscopic.Model` specifies a
  finite Markov generator, a positive probability law invariant under state
  reversal, extended detailed balance, and centered observables of definite
  parity. The regression bridge takes a separate `BoltzmannConstant` record.
- **Physical idealizations.** The Markov generator is time homogeneous at
  fixed field. Both descriptions exchange the endpoints under time reversal.
- **Validity regime.** Macroscopic regression assumes linear response near
  equilibrium and static covariance equal to the inverse entropy curvature
  times a positive Boltzmann constant. No numerical perturbation threshold
  or independent dimensionless expansion parameter is specified.
- **Failure modes.** A field held fixed under reversal or a driven stationary
  current can invalidate a fixed-field symmetry claim.
- **Regime-independent results.** The microscopic hypotheses yield stationarity,
  correlation reversal, and nonnegative production through a Dirichlet form
  without assuming regression. In the abstract setting nonnegative production
  remains a separate hypothesis.
-/

@[expose] public section

namespace FormalChem.Thermodynamics.OnsagerReciprocity

open Chemlib.Thermodynamics
open Matrix Set
open scoped Matrix
open EntropyProduction (Force System)

noncomputable section

/-- Real square matrices on the state coordinates. -/
abbrev Square (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

/-- Evolution of centered equilibrium observables in orthonormal coordinates.
The balance identity is imposed on arbitrary microscopic observables, before
choosing the thermodynamic channels. Only forward intervals are used. -/
structure Equilibrium (m : ℕ) where
  /-- Evolution operators. -/
  T : ℝ → ℝ → Square m
  /-- Time-reversal matrix. -/
  R : Square m
  /-- Reversal squares to the identity. -/
  involution : R * R = 1
  /-- Orthogonal reversal. -/
  orthogonal : Rᵀ * R = 1
  /-- Identity at equal times. -/
  initial : ∀ s, T s s = 1
  /-- Composition of forward evolution. -/
  compose : ∀ s t u, s ≤ t → t ≤ u → T s t * T t u = T s u
  /-- Contraction of observables. -/
  contraction : ∀ s t, s ≤ t → ∀ f : Force m,
    (T s t *ᵥ f) ⬝ᵥ (T s t *ᵥ f) ≤ f ⬝ᵥ f
  /-- Time translation invariance. -/
  stationary : ∀ s t a, s ≤ t → T (s + a) (t + a) = T s t
  /-- Microscopic reversibility. -/
  reverse : ∀ s t, s ≤ t → ∀ f h : Force m,
    f ⬝ᵥ T s t *ᵥ h = (R *ᵥ h) ⬝ᵥ T (-t) (-s) *ᵥ (R *ᵥ f)

/-- Observables with specified time-reversal parity. -/
structure Channels {m : ℕ} (E : Equilibrium m) (n : ℕ) where
  /-- Channel observables. -/
  obs : Fin n → Force m
  /-- Reversal signs. -/
  sign : Fin n → ℝ
  /-- Each sign is plus or minus one. -/
  parity : ∀ i, sign i = 1 ∨ sign i = -1
  /-- Parity action on each observable. -/
  reverse_obs : ∀ i, E.R *ᵥ obs i = sign i • obs i

variable {m n : ℕ} {E : Equilibrium m} (A : Channels E n)

/-- The first index refers to the observable at time zero. -/
def covariance (t : ℝ) : Square n := fun i j => A.obs i ⬝ᵥ E.T 0 t *ᵥ A.obs j

/-- Time reversal exchanges the correlation indices. -/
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

/-- Symmetry of correlations under the parity condition. -/
theorem correlation_symmetric (same : ∀ i j, A.sign i = A.sign j) {t : ℝ} (ht : 0 ≤ t) :
    (covariance A t)ᵀ = covariance A t := by
  ext i j
  simpa only [transpose_apply, sign_product A same, one_mul] using correlation_reversal A ht j i

/-- The upstream quadratic force-flux form evaluated with the entropy curvature. -/
def entropy (g : System n) (S₀ : ℝ) (a : Force n) := S₀ - (1 / 2 : ℝ) * EntropyProduction.sigma g a

/-- Thermodynamic force from entropy curvature. -/
def force (g : System n) (a : Force n) : Force n := -EntropyProduction.flux g a

/-- Differential of the entropy. -/
theorem entropy_differential (g : System n) (S₀ : ℝ) (a h : Force n) :
    fderiv ℝ (entropy g S₀) a h = h ⬝ᵥ force g a := by
  have hd := (hasFDerivAt_const S₀ a).sub ((EntropyProduction.sigma_hasFDerivAt g a).const_smul
    (1 / 2 : ℝ))
  change fderiv ℝ ((fun _ : Force n => S₀) - (1 / 2 : ℝ) • EntropyProduction.sigma g) a h = _
  rw [hd.fderiv]
  change 0 - 1 / 2 * (2 * EntropyProduction.form g a h) = _
  rw [EntropyProduction.form_symmetric, EntropyProduction.form_apply, force, dotProduct_neg]
  ring

/-- Flux induced by the drift. -/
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

/-- Onsager–Casimir relations for the transport coefficients. -/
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

/-- Symmetry for equal reversal parity. -/
theorem reciprocal_symmetric (g : System n) (L : Square n) {k : ℝ} (hk : 0 < k)
    (static : covariance A 0 = k • g.L⁻¹) (reg : Regression A g L)
    (same : ∀ i j, A.sign i = A.sign j) : Lᵀ = L := by
  ext i j
  simpa only [transpose_apply, sign_product A same, one_mul] using
    reciprocal_relations A g L hk static reg j i

/-- Entropy production by the transport law. -/
def production (L : Square n) (X : Force n) : ℝ := X ⬝ᵥ L *ᵥ X

/-- Agreement with the shared entropy production formula. -/
theorem production_upstream (S : System n) (X : Force n) :
    production S.L X = EntropyProduction.sigma S X ∧
    production S.L X = ∑ i, EntropyProduction.flux S X i * X i :=
  ⟨rfl, EntropyProduction.sigma_flux_force S X⟩

/-- Symmetric part of the transport matrix. -/
def symmetricPart (L : Square n) : Square n := (1 / 2 : ℝ) • (L + Lᵀ)

/-- Only the symmetric part contributes to entropy production. -/
theorem production_symmetric_part (L : Square n) (X : Force n) :
    production L X = production (symmetricPart L) X := by
  simp only [production, symmetricPart, Matrix.smul_mulVec, Matrix.add_mulVec, dotProduct_smul,
    dotProduct_add, dotProduct_transpose_mulVec, smul_eq_mul]
  ring

/-- Matrix criterion for the second law. -/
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

/-- Equilibrium evolution of the example. -/
@[no_expose] def equilibrium : Equilibrium 2 where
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

/-- Observable channels of the example. -/
@[no_expose] def channels : Channels equilibrium 2 where
  obs := fun i => ![1, weight i]
  sign := fun _ => 1
  parity := fun _ => Or.inl rfl
  reverse_obs := by simp [equilibrium]

/-- Entropy curvature of the example. -/
def curvature : System 2 where
  L := 1
  symmetry := transpose_one
  positive := Matrix.PosDef.one

/-- Transport matrix of the example. -/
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

/-- Static covariance of the channels. -/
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
    fin_cases i <;> fin_cases j <;> norm_num [U, d, transport, Matrix.mul_apply, vecMul_diagonal,
      Fin.sum_univ_two]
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

/-- Regression of the example observables. -/
theorem regression : Regression channels curvature transport :=
  regression_of_force_law channels curvature transport fun i =>
    (covariance_evolution 0 i).hasDerivWithinAt

/-- Nonnegative production in the example. -/
theorem second_law (X : Force 2) : 0 ≤ production transport X := by
  change 0 ≤ X ⬝ᵥ transport *ᵥ X
  simp [transport, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  nlinarith [sq_nonneg (X 0 - X 1), sq_nonneg (X 0), sq_nonneg (X 1)]

/-- Reciprocity of the coupled channels. -/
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

/-! ### A finite Markov generator in a time-reversal-odd field -/

namespace Microscopic

/-- The same equilibrium law describes both field orientations. The generator
acts on column observables. Stationarity follows from balance and the row sums. -/
structure Model (Ω : Type*) [Fintype Ω] [Nonempty Ω] (n : ℕ) where
  /-- Equilibrium probability of each microstate. -/
  π : Ω → ℝ
  /-- Each microstate has positive probability. -/
  positive : ∀ x, 0 < π x
  /-- The equilibrium law has unit mass. -/
  normalized : ∑ x, π x = 1
  /-- Time reversal on microstates. -/
  rev : Ω → Ω
  /-- Reversing twice restores the original state. -/
  involutive : Function.Involutive rev
  /-- Reversal preserves the equilibrium weight. -/
  invariant : ∀ x, π (rev x) = π x
  /-- Generator at external field `B`, with rates in inverse time units. -/
  Q : ℝ → Matrix Ω Ω ℝ
  /-- The generator annihilates constant observables. -/
  rows : ∀ B x, ∑ y, Q B x y = 0
  /-- Rates between distinct states are nonnegative. -/
  rates : ∀ B x y, x ≠ y → 0 ≤ Q B x y
  /-- Reversing a stationary jump exchanges its endpoints and negates the field. -/
  balance : ∀ B x y, π x * Q B x y = π (rev y) * Q (-B) (rev y) (rev x)
  /-- Thermodynamic fluctuations measured on the microstates. -/
  A : Fin n → Ω → ℝ
  /-- Each fluctuation has zero equilibrium mean. -/
  centered : ∀ i, ∑ x, π x * A i x = 0
  /-- Time-reversal parity of each channel. -/
  ε : Fin n → ℝ
  /-- Even channels have sign one and odd channels have sign minus one. -/
  sign : ∀ i, ε i = 1 ∨ ε i = -1
  /-- The sign gives the action of reversal on the observable. -/
  parity : ∀ i x, A i (rev x) = ε i * A i x

variable {Ω : Type*} [Fintype Ω] [Nonempty Ω] {n : ℕ}

/-- Negative initial derivative of the equilibrium correlation. -/
def response (M : Model Ω n) (B : ℝ) (i j : Fin n) : ℝ :=
  -(∑ x, ∑ y, M.π x * M.A i x * M.Q B x y * M.A j y)

/-- A symmetric two-state chain with unit jump rates and one even channel. -/
def twoState : Model (Fin 2) 1 where
  π := fun _ => 1 / 2
  positive := by intro _x; norm_num
  normalized := by norm_num [Fin.sum_univ_two]
  rev := id
  involutive := fun _ => rfl
  invariant := fun _ => rfl
  Q := fun _ => !![-1, 1; 1, -1]
  rows := by intro _B x; fin_cases x <;> norm_num [Fin.sum_univ_two]
  rates := by intro _B x y h; fin_cases x <;> fin_cases y <;> norm_num at *
  balance := by intro _B x y; fin_cases x <;> fin_cases y <;> rfl
  A := fun _ => ![1, -1]
  centered := by intro _i; norm_num [Fin.sum_univ_two]
  ε := fun _ => 1
  sign := fun _ => Or.inl rfl
  parity := by intro _i x; simp

/-- The unit-variance fluctuation relaxes initially at rate two. -/
theorem twoState_response : response twoState 0 0 0 = 2 := by
  norm_num [response, twoState, Fin.sum_univ_two]

variable (M : Model Ω n)

/-- Summing extended detailed balance over the initial state gives stationarity. -/
theorem stationary (B : ℝ) (y : Ω) : ∑ x, M.π x * M.Q B x y = 0 := by
  calc
    _ = ∑ x, M.π (M.rev y) * M.Q (-B) (M.rev y) x :=
      Fintype.sum_bijective M.rev M.involutive.bijective _ _ fun x => M.balance B x y
    _ = 0 := by rw [← Finset.mul_sum, M.rows, mul_zero]

private theorem reverse_pairing {P R : Matrix Ω Ω ℝ}
    (h : ∀ x y, M.π x * P x y = M.π (M.rev y) * R (M.rev y) (M.rev x)) (i j : Fin n) :
    (∑ x, ∑ y, M.π x * M.A i x * P x y * M.A j y) =
      M.ε i * M.ε j * ∑ x, ∑ y, M.π x * M.A j x * R x y * M.A i y := by
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum]
  symm
  refine Fintype.sum_bijective M.rev M.involutive.bijective _ _ fun x => ?_
  refine Fintype.sum_bijective M.rev M.involutive.bijective _ _ fun y => ?_
  have he := h (M.rev y) (M.rev x)
  rw [M.involutive x, M.involutive y] at he
  rw [M.parity, M.parity, mul_right_comm (M.π (M.rev y)) _ (P _ _), he]
  ring

/-- Channel exchange reverses the field and contributes both parity factors. -/
theorem reciprocity (B : ℝ) (i j : Fin n) :
    response M B i j = M.ε i * M.ε j * response M (-B) j i := by
  unfold response
  rw [reverse_pairing M (M.balance B) i j, mul_neg]

/-- The parity matrix conjugates the response at the reversed field. -/
theorem reciprocity_matrix (B : ℝ) :
    (of (response M B))ᵀ = diagonal M.ε * of (response M (-B)) * diagonal M.ε := by
  ext i j
  rw [transpose_apply, mul_diagonal, diagonal_mul, of_apply, of_apply, reciprocity M B]
  ring

section Evolution

variable [DecidableEq Ω]

/-- The equilibrium weight composed with state reversal intertwines the forward
generator with the transpose of the field-reversed generator. -/
private def reversalWeight : Matrix Ω Ω ℝ :=
  of fun x y => if M.rev x = y then M.π x else 0

private theorem balance_iff (P R : Matrix Ω Ω ℝ) :
    SemiconjBy (reversalWeight M) P Rᵀ ↔
      ∀ x y, M.π x * P x y = M.π (M.rev y) * R (M.rev y) (M.rev x) := by
  have entry (x y : Ω) :
      (reversalWeight M * P) (M.rev x) y = (Rᵀ * reversalWeight M) (M.rev x) y ↔
        M.π x * P x y = M.π (M.rev y) * R (M.rev y) (M.rev x) := by
    simp [Matrix.mul_apply, reversalWeight, M.involutive x, M.invariant,
      M.involutive.eq_iff (y := y), mul_ite, mul_comm]
  constructor
  · intro h x y
    exact (entry x y).mp (congrArg (fun K : Matrix Ω Ω ℝ => K (M.rev x) y) h.eq)
  · intro h
    apply Matrix.ext
    intro x y
    obtain ⟨z, rfl⟩ := M.involutive.surjective x
    exact (entry z y).mpr (h z y)

/-- Balance extends to every iterate, including the identity at order zero. -/
theorem iterated_correlation_reversal (B : ℝ) (k : ℕ) (i j : Fin n) :
    (∑ x, ∑ y, M.π x * M.A i x * (M.Q B ^ k) x y * M.A j y) =
      M.ε i * M.ε j * ∑ x, ∑ y, M.π x * M.A j x * (M.Q (-B) ^ k) x y * M.A i y := by
  apply reverse_pairing M _ i j
  rw [← balance_iff, transpose_pow]
  exact ((balance_iff M _ _).mpr (M.balance B)).pow_right k

/-- Equilibrium correlation at lag `t`. For nonnegative lags the matrix
exponential is the transition semigroup of the chain. -/
def correlation (B t : ℝ) : Square n := of fun i j =>
  ∑ x, ∑ y, M.π x * M.A i x * NormedSpace.exp (t • M.Q B) x y * M.A j y

/-- The static covariance is independent of the field. -/
theorem correlation_zero (B : ℝ) (i j : Fin n) :
    correlation M B 0 i j = ∑ x, M.π x * M.A i x * M.A j x := by
  simp [correlation, Matrix.one_apply, mul_ite, ite_mul]

open scoped Matrix.Norms.Operator

/-- The equilibrium correlation reverses at all physical lags. The matrix
exponential identity also extends to negative real arguments. -/
theorem correlation_reversal (B t : ℝ) (i j : Fin n) :
    correlation M B t i j = M.ε i * M.ε j * correlation M (-B) t j i := by
  unfold correlation
  apply reverse_pairing M _ i j
  rw [← balance_iff, ← Matrix.exp_transpose, transpose_smul]
  exact (((balance_iff M _ _).mpr (M.balance B)).smul_right t).exp_right

/-- The response is the negative initial slope, with the generator acting
on the observable in the second channel. -/
theorem correlation_hasDerivAt_zero (B : ℝ) (i j : Fin n) :
    HasDerivAt (fun t => correlation M B t i j) (-response M B i j) 0 := by
  have hd : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • M.Q B)) (M.Q B) 0 := by
    simpa using! hasDerivAt_exp_smul_const (M.Q B) (0 : ℝ)
  simp only [correlation, of_apply, response, neg_neg]
  refine HasDerivAt.fun_sum fun x _ => HasDerivAt.fun_sum fun y _ => ?_
  have hxy := (entryLinearMap ℝ ℝ x y).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 hd
  exact (hxy.const_mul (M.π x * M.A i x)).mul_const (M.A j y)

end Evolution

/-! ### Dissipation at fixed field -/

private theorem dirichlet (B : ℝ) (f : Ω → ℝ) :
    -(∑ x, ∑ y, f x * (M.π x * M.Q B x y) * f y) =
      (1 / 2 : ℝ) * ∑ x, ∑ y, M.π x * M.Q B x y * (f y - f x) ^ 2 := by
  have row : (∑ x, ∑ y, M.π x * M.Q B x y * f x ^ 2) = 0 := by
    apply Finset.sum_eq_zero
    intro x _
    rw [← Finset.sum_mul, ← Finset.mul_sum, M.rows, mul_zero, zero_mul]
  have col : (∑ x, ∑ y, M.π x * M.Q B x y * f y ^ 2) = 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro y _
    rw [← Finset.sum_mul, stationary, zero_mul]
  have expand (x y : Ω) :
      M.π x * M.Q B x y * (f y - f x) ^ 2 =
        M.π x * M.Q B x y * f y ^ 2 + M.π x * M.Q B x y * f x ^ 2 -
          2 * (f x * (M.π x * M.Q B x y) * f y) := by ring
  simp_rw [expand, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [row, col]
  ring

/-- The force selects the observable `f = ∑ i, X i • A i`. Its Dirichlet
form measures the dissipation, including at nonzero field. -/
theorem production_dirichlet (B : ℝ) (X : Force n) :
    production (of (response M B)) X =
      (1 / 2 : ℝ) * ∑ x, ∑ y, M.π x * M.Q B x y *
        ((∑ i, X i * M.A i y) - (∑ i, X i * M.A i x)) ^ 2 := by
  classical
  let A := of M.A
  let W := of fun x y => M.π x * M.Q B x y
  have factor : of (response M B) = -(A * W * Aᵀ) := by
    ext i j
    rw [Matrix.neg_apply, Matrix.mul_mul_apply, transpose_transpose,
      ← Matrix.toBilin'_apply', Matrix.toBilin'_apply]
    simp only [of_apply, response, A, W, mul_assoc, mul_left_comm, mul_comm]
  rw [production, factor, Matrix.neg_mulVec, dotProduct_neg, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.mulVec_transpose,
    ← Matrix.toBilin'_apply', Matrix.toBilin'_apply]
  exact dirichlet M B (X ᵥ* A)

/-- Diagonal terms vanish, so only off-diagonal rates need to be nonnegative. -/
theorem second_law (B : ℝ) (X : Force n) : 0 ≤ production (of (response M B)) X := by
  rw [production_dirichlet]
  refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => ?_)
  by_cases h : x = y
  · simp [h]
  · exact mul_nonneg (mul_nonneg (M.positive x).le (M.rates B x y h)) (sq_nonneg _)

/-- The force-flux quadratic form is nonnegative for every field orientation. -/
theorem entropy_production (B : ℝ) (X : Fin n → ℝ) :
    0 ≤ ∑ i, ∑ j, X i * response M B i j * X j := by
  simpa only [production, ← Matrix.toBilin'_apply', Matrix.toBilin'_apply, of_apply] using
    second_law M B X

/-- Only the symmetric part contributes to the macroscopic quadratic form. -/
theorem dissipative_posSemidef (B : ℝ) :
    (symmetricPart (of (response M B))).PosSemidef :=
  (second_law_iff _).mp (second_law M B)

/-! ### Macroscopic regression -/

section Regression

variable [DecidableEq Ω] (k : Chemlib.Foundations.Premises.BoltzmannConstant) (g : System n)

/-- With the later observable in the second slot, regression of each
correlation row identifies the negative initial slope with `kB • Lᵀ`. -/
theorem response_of_regression (B : ℝ) (L : Square n)
    (static : correlation M B 0 = k.kB • g.L⁻¹)
    (law : ∀ i, HasDerivWithinAt (fun t => correlation M B t i)
      (L *ᵥ force g (correlation M B 0 i)) (Ici 0) 0) :
    of (response M B) = k.kB • Lᵀ := by
  have cancel : correlation M B 0 * (L * g.L)ᵀ = k.kB • Lᵀ := by
    rw [transpose_mul, ← Matrix.mul_assoc, static, g.symmetry, smul_mul_assoc,
      g.L.nonsing_inv_mul (g.L.isUnit_iff_isUnit_det.mp g.positive.isUnit),
      smul_mul_assoc, one_mul]
  ext i j
  have hd := hasDerivWithinAt_pi.mp (law i) j
  rw [flux_drift, Pi.neg_apply, ← Matrix.vecMul_transpose, ← Matrix.mul_apply_eq_vecMul,
    cancel] at hd
  have he := (correlation_hasDerivAt_zero M B i j).hasDerivWithinAt.derivWithin
    (uniqueDiffWithinAt_Ici 0)
  rw [hd.derivWithin (uniqueDiffWithinAt_Ici 0)] at he
  exact neg_injective he.symm

/-- Regression transfers both field-reversed reciprocity and the second law
to the transport family. The entropy curvature is positive definite, while
the dissipative transport may have a nontrivial kernel. -/
theorem transport_of_regression (L : ℝ → Square n)
    (static : ∀ B, correlation M B 0 = k.kB • g.L⁻¹)
    (law : ∀ B i, HasDerivWithinAt (fun t => correlation M B t i)
      (L B *ᵥ force g (correlation M B 0 i)) (Ici 0) 0) (B : ℝ) :
    (∀ i j, L B i j = M.ε i * M.ε j * L (-B) j i) ∧
      (symmetricPart (L B)).PosSemidef := by
  have identify (b : ℝ) := response_of_regression M k g b (L b) (static b) (law b)
  constructor
  · intro i j
    have entry (b : ℝ) (p q : Fin n) : response M b p q = k.kB * L b q p :=
      congrArg (fun K : Square n => K p q) (identify b)
    apply mul_left_cancel₀ k.kB_pos.ne'
    rw [← entry, reciprocity, entry]
    ring
  · apply (second_law_iff _).mp
    intro X
    have h := second_law M B X
    rw [identify, production, Matrix.smul_mulVec, dotProduct_smul,
      dotProduct_transpose_mulVec, smul_eq_mul] at h
    exact nonneg_of_mul_nonneg_right h k.kB_pos

end Regression

/-! ### Field reversal and a driven cycle -/

private def cycle : Square 3 := !![-1, 1, 0; 0, -1, 1; 1, 0, -1]

private def jumpRate (B : ℝ) := ((1 + B) / 2) ^ 2

/-- A uniform three-state ring. The clockwise and counterclockwise rates
are exchanged by field reversal. At unit field only clockwise jumps remain. -/
@[no_expose] def threeState : Model (Fin 3) 2 where
  π := fun _ => 1 / 3
  positive := by intro _x; norm_num
  normalized := by norm_num [Fin.sum_univ_three]
  rev := id
  involutive := fun _ => rfl
  invariant := fun _ => rfl
  Q := fun B => jumpRate B • cycle + jumpRate (-B) • cycleᵀ
  rows := by
    intro B x
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Finset.sum_add_distrib, ← Finset.mul_sum]
    fin_cases x <;> norm_num [cycle, Fin.sum_univ_three]
  rates := by
    have nonneg (x y : Fin 3) (h : x ≠ y) : 0 ≤ cycle x y := by
      fin_cases x <;> fin_cases y <;> norm_num [cycle] at *
    intro B x y h
    exact add_nonneg (mul_nonneg (sq_nonneg _) (nonneg x y h))
      (mul_nonneg (sq_nonneg _) (nonneg y x h.symm))
  balance := by
    intro B x y
    simp [add_comm]
  A := ![![1, -1, 0], ![1, 1, -2]]
  centered := by intro i; fin_cases i <;> norm_num [Fin.sum_univ_three]
  ε := fun _ => 1
  sign := fun _ => Or.inl rfl
  parity := by intro i x; simp

/-- The even channels have opposite cross coefficients at unit field.
Reversing the field restores the exchanged coefficient. -/
theorem threeState_response :
    response threeState 1 0 1 = -1 ∧ response threeState 1 1 0 = 1 ∧
      response threeState (-1) 1 0 = -1 := by
  have h : response threeState 1 0 1 = -1 ∧ response threeState 1 1 0 = 1 := by
    norm_num [response, threeState, jumpRate, cycle, Fin.sum_univ_three]
  refine ⟨h.1, h.2, ?_⟩
  rw [reciprocity, neg_neg, h.1]
  norm_num [threeState]

/-- Use the same clockwise rates as a fixed drive in the absence of a field.
The resulting chain is stationary but violates ordinary detailed balance
and reciprocity for two even channels. -/
theorem driven_cycle :
    let Q := threeState.Q 1
    let π := threeState.π
    let A := threeState.A
    (∀ x, ∑ y, Q x y = 0) ∧ (∀ x y, x ≠ y → 0 ≤ Q x y) ∧
    (∀ y, ∑ x, π x * Q x y = 0) ∧ (¬ ∀ x y, π x * Q x y = π y * Q y x) ∧
    -(∑ x, ∑ y, π x * A 0 x * Q x y * A 1 y) ≠
      -(∑ x, ∑ y, π x * A 1 x * Q x y * A 0 y) := by
  refine ⟨threeState.rows 1, threeState.rates 1, stationary threeState 1, ?_, ?_⟩
  · intro h
    have h01 := h 0 1
    norm_num [threeState, jumpRate, cycle] at h01
  · change response threeState 1 0 1 ≠ response threeState 1 1 0
    rw [threeState_response.1, threeState_response.2.1]
    norm_num

end Microscopic

end

end FormalChem.Thermodynamics.OnsagerReciprocity
