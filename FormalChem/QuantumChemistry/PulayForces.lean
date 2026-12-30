module

public import Chemlib.QuantumChemistry.GaussianIntegrals
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Pulay forces and analytic gradients in finite basis sets

## Physical Scope

We differentiate in one real nuclear coordinate. The real AO Hamiltonian and overlap
are symmetric at the evaluation point. Occupied orbitals have unit occupation and are
overlap-orthonormal along the path. The symmetric multiplier matrix is held fixed
when differentiating the constraint. Energy derivatives have the gradient sign;
the corresponding force is their negative.

Scope note: Generalized MO stationarity cancels the
coefficient response. Motion of the basis still differentiates the Hamiltonian
and overlap integrals. A fixed basis suffices for Hellmann–Feynman exactness;
accidental cancellation for a moving basis is possible. The Gaussian example
has just one contracted trial function, so it is variationally stationary even
though its energy changes under a fixed rank-one Hamiltonian.

P. Pulay, *Ab initio calculation of force constants and equilibrium geometries in
polyatomic molecules I. Theory*, Molecular Physics **17** (1969), 197–204.
- Quantities use the units and types declared by this module.
- Positivity and regularity hypotheses mark its admissible regime.
- Equations follow the stated coordinates and constitutive conventions.
- Results cover the finite or asymptotic regime in their hypotheses.
- Behavior outside those hypotheses is not inferred by these results.
-/

@[expose] public section

namespace FormalChem.QuantumChemistry.PulayForces

noncomputable section

open Matrix
open scoped Matrix Topology

variable {a b d : Type*}

/-- Ordinary nuclear derivatives of each entry of a finite matrix. -/
def HasMatrixDerivAt (A : ℝ → Matrix a b ℝ) (V : Matrix a b ℝ) (r : ℝ) : Prop :=
  ∀ i j, HasDerivAt (fun x => A x i j) (V i j) r

private theorem transpose_deriv {A : ℝ → Matrix a b ℝ} {V r}
    (h : HasMatrixDerivAt A V r) : HasMatrixDerivAt (fun x => (A x)ᵀ) Vᵀ r :=
  fun i j => h j i

private theorem product_deriv [Fintype b] {A : ℝ → Matrix a b ℝ} {B : ℝ → Matrix b d ℝ}
    {U V r} (hA : HasMatrixDerivAt A U r) (hB : HasMatrixDerivAt B V r) :
    HasMatrixDerivAt (fun x => A x * B x) (U * B r + A r * V) r := by
  intro i j
  simp only [Matrix.add_apply, Matrix.mul_apply, ← Finset.sum_add_distrib]
  apply HasDerivAt.fun_sum
  intro k _
  exact (hA i k).mul (hB k j)

private theorem trace_deriv [Fintype a] {A : ℝ → Matrix a a ℝ} {U r}
    (h : HasMatrixDerivAt A U r) : HasDerivAt (fun x => (A x).trace) U.trace r :=
  HasDerivAt.fun_sum fun i _ => h i i

variable [Fintype a]

/-- The three product-rule terms of the AO bilinear form in moving columns. -/
theorem gram_deriv {C : ℝ → Matrix a b ℝ} {M : ℝ → Matrix a a ℝ} {D V r}
    (hC : HasMatrixDerivAt C D r) (hM : HasMatrixDerivAt M V r) :
    HasMatrixDerivAt (fun x => (C x)ᵀ * M x * C x)
      (Dᵀ * M r * C r + (C r)ᵀ * V * C r + (C r)ᵀ * M r * D) r := by
  simpa only [Matrix.add_mul] using product_deriv (product_deriv (transpose_deriv hC) hM) hC

/-- Differentiating the full occupied-orbital orthonormality constraint. -/
theorem orthonormality_deriv [DecidableEq b]
    {C : ℝ → Matrix a b ℝ} {S : ℝ → Matrix a a ℝ} {D V r}
    (hC : HasMatrixDerivAt C D r) (hS : HasMatrixDerivAt S V r)
    (hN : ∀ᶠ x in 𝓝 r, (C x)ᵀ * S x * C x = 1) :
    Dᵀ * S r * C r + (C r)ᵀ * V * C r + (C r)ᵀ * S r * D = 0 := by
  ext i j
  apply (gram_deriv hC hS i j).unique
  apply (hasDerivAt_const r ((1 : Matrix b b ℝ) i j)).congr_of_eventuallyEq
  filter_upwards [hN] with x hx
  exact congrArg (fun M : Matrix b b ℝ => M i j) hx

variable [Fintype b]

/-- Occupation-one density for real orbitals. -/
def density (C : Matrix a b ℝ) := C * Cᵀ

/-- Energy-weighted density; in canonical orbitals the multiplier is diagonal. -/
def weightedDensity (C : Matrix a b ℝ) (eps : Matrix b b ℝ) := C * eps * Cᵀ

private theorem swap_trace (C D : Matrix a b ℝ) (M : Matrix a a ℝ) (hM : Mᵀ = M) :
    (Cᵀ * M * D).trace = (Dᵀ * M * C).trace := by
  rw [← trace_transpose (Cᵀ * M * D)]
  simp only [transpose_mul, transpose_transpose, hM, Matrix.mul_assoc]

private theorem weighted_swap (C D : Matrix a b ℝ) (M : Matrix a a ℝ)
    (eps : Matrix b b ℝ) (hM : Mᵀ = M) (he : epsᵀ = eps) :
    (Cᵀ * M * D * eps).trace = (Dᵀ * M * C * eps).trace := by
  rw [← trace_transpose (Cᵀ * M * D * eps)]
  simp only [transpose_mul, transpose_transpose, hM, he]
  rw [trace_mul_comm eps]
  simp only [Matrix.mul_assoc]

private theorem weighted_middle (C : Matrix a b ℝ) (V : Matrix a a ℝ) (eps : Matrix b b ℝ) :
    (Cᵀ * V * C * eps).trace = (weightedDensity C eps * V).trace := by
  rw [Matrix.mul_assoc (Cᵀ * V) C eps,
    trace_mul_comm (Cᵀ * V)]
  simp only [weightedDensity, Matrix.mul_assoc]

private theorem raw_energy_deriv {C : ℝ → Matrix a b ℝ} {H : ℝ → Matrix a a ℝ} {D V r}
    (hC : HasMatrixDerivAt C D r) (hH : HasMatrixDerivAt H V r) (symH : (H r)ᵀ = H r) :
    HasDerivAt (fun x => (density (C x) * H x).trace)
      ((density (C r) * V).trace + 2 * (Dᵀ * H r * C r).trace) r := by
  have cycle (B : Matrix a b ℝ) (A : Matrix a a ℝ) :
      (Bᵀ * A * B).trace = (density B * A).trace := trace_mul_cycle ..
  have h := trace_deriv (gram_deriv hC hH)
  simp only [trace_add, swap_trace (C r) D _ symH, cycle] at h
  exact h.congr_deriv (by ring)

/-- The full nuclear gradient, including the response away from a stationary point.
The two explicit Hamiltonian derivatives refer to the operator and the basis. -/
theorem gradient_decomposition [DecidableEq b]
    {C : ℝ → Matrix a b ℝ} {H S : ℝ → Matrix a a ℝ} {D V F B r}
    (eps : Matrix b b ℝ) (he : epsᵀ = eps)
    (hC : HasMatrixDerivAt C D r) (hH : HasMatrixDerivAt H (F + B) r)
    (hS : HasMatrixDerivAt S V r) (symH : (H r)ᵀ = H r) (symS : (S r)ᵀ = S r)
    (hN : ∀ᶠ x in 𝓝 r, (C x)ᵀ * S x * C x = 1) :
    HasDerivAt (fun x => (density (C x) * H x).trace)
      ((density (C r) * F).trace +
        ((density (C r) * B).trace - (weightedDensity (C r) eps * V).trace) +
        2 * (Dᵀ * (H r * C r - S r * C r * eps)).trace) r := by
  have h := congrArg (fun X : Matrix b b ℝ => (X * eps).trace) (orthonormality_deriv hC hS hN)
  simp only [Matrix.add_mul, trace_add, Matrix.zero_mul, trace_zero,
    weighted_swap (C r) D _ eps symS he, weighted_middle] at h
  apply (raw_energy_deriv hC hH symH).congr_deriv
  simp only [Matrix.mul_add, Matrix.mul_sub, trace_add, trace_sub, Matrix.mul_assoc] at *
  linarith

/-- MO stationarity cancels the coefficient response exactly. -/
theorem stationary_response_zero (C D : Matrix a b ℝ) (H S : Matrix a a ℝ)
    (eps : Matrix b b ℝ) (h : H * C = S * C * eps) :
    2 * (Dᵀ * (H * C - S * C * eps)).trace = 0 := by simp [h]

/-- The analytic gradient at a stationary set of normalized orbitals. -/
theorem stationary_gradient [DecidableEq b]
    {C : ℝ → Matrix a b ℝ} {H S : ℝ → Matrix a a ℝ} {D V K r}
    (eps : Matrix b b ℝ) (he : epsᵀ = eps)
    (hC : HasMatrixDerivAt C D r) (hH : HasMatrixDerivAt H K r)
    (hS : HasMatrixDerivAt S V r) (symH : (H r)ᵀ = H r) (symS : (S r)ᵀ = S r)
    (hN : ∀ᶠ x in 𝓝 r, (C x)ᵀ * S x * C x = 1) (hs : H r * C r = S r * C r * eps) :
    HasDerivAt (fun x => (density (C x) * H x).trace)
      ((density (C r) * K).trace - (weightedDensity (C r) eps * V).trace) r := by
  have h := gradient_decomposition (F := K) (B := 0) eps he hC (by simpa using hH)
    hS symH symS hN
  rw [stationary_response_zero _ _ _ _ _ hs] at h
  simpa [sub_eq_add_neg] using h

section AtomicOrbitals

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

section
omit [Fintype a]

/-- Matrix elements of an operator in an AO family in a real inner product space. -/
def integrals (chi : a → E) (K : E →L[ℝ] E) : Matrix a a ℝ :=
  fun i j => inner ℝ (chi i) (K (chi j))

/-- The Gram matrix of the underlying basis functions. -/
def overlap (chi : a → E) : Matrix a a ℝ := fun i j => inner ℝ (chi i) (chi j)

/-- Terms from motion of the bra and ket at fixed operator. -/
def basisDerivative (chi velocity : a → E) (K : E →L[ℝ] E) : Matrix a a ℝ :=
  fun i j => inner ℝ (velocity i) (K (chi j)) + inner ℝ (chi i) (K (velocity j))

/-- Differentiating actual matrix elements identifies the two parts of the AO Hamiltonian
derivative and the overlap derivative. -/
theorem integral_derivatives {chi : ℝ → a → E} {K : ℝ → E →L[ℝ] E} {v L r}
    (hc : ∀ i, HasDerivAt (fun x => chi x i) (v i) r) (hk : HasDerivAt K L r) :
    HasMatrixDerivAt (fun x => integrals (chi x) (K x))
      (integrals (chi r) L + basisDerivative (chi r) v (K r)) r ∧
    HasMatrixDerivAt (fun x => overlap (chi x))
      (fun i j => inner ℝ (v i) (chi r j) + inner ℝ (chi r i) (v j)) r := by
  constructor
  · intro i j
    apply ((hc i).inner ℝ (hk.clm_apply (hc j))).congr_deriv
    simp only [Matrix.add_apply, integrals, basisDerivative, inner_add_right]
    ring
  · intro i j
    exact ((hc i).inner ℝ (hc j)).congr_deriv (add_comm ..)

/-- Zero AO velocities remove both basis-derivative terms at the evaluation point. -/
theorem fixed_basis_derivatives {chi : ℝ → a → E} {K : ℝ → E →L[ℝ] E} {L r}
    (hc : ∀ i, HasDerivAt (fun x => chi x i) 0 r) (hk : HasDerivAt K L r) :
    basisDerivative (chi r) 0 (K r) = 0 ∧
    HasMatrixDerivAt (fun x => integrals (chi x) (K x)) (integrals (chi r) L) r ∧
    HasMatrixDerivAt (fun x => overlap (chi x)) 0 r := by
  have h := integral_derivatives (v := 0) hc hk
  have hz : basisDerivative (chi r) 0 (K r) = 0 := by ext; simp [basisDerivative]
  refine ⟨hz, by simpa [hz] using h.1, fun i j => ?_⟩
  simpa using h.2 i j

end

/-- Pure Hellmann–Feynman gradient for stationary MOs and coordinate-independent AOs. -/
theorem fixed_basis_hellmann_feynman [DecidableEq b]
    {chi : ℝ → a → E} {K : ℝ → E →L[ℝ] E} {C : ℝ → Matrix a b ℝ} {D L r}
    (eps : Matrix b b ℝ) (he : epsᵀ = eps)
    (hc : ∀ i, HasDerivAt (fun x => chi x i) 0 r) (hk : HasDerivAt K L r)
    (hC : HasMatrixDerivAt C D r) (symH : (integrals (chi r) (K r))ᵀ = integrals (chi r) (K r))
    (hN : ∀ᶠ x in 𝓝 r, (C x)ᵀ * overlap (chi x) * C x = 1)
    (hs : integrals (chi r) (K r) * C r = overlap (chi r) * C r * eps) :
    HasDerivAt (fun x => (density (C x) * integrals (chi x) (K x)).trace)
      ((density (C r) * integrals (chi r) L).trace) r := by
  have symS : (overlap (chi r))ᵀ = overlap (chi r) := by
    ext i j
    exact real_inner_comm ..
  obtain ⟨_, hH, hS⟩ := fixed_basis_derivatives hc hk
  simpa using stationary_gradient eps he hC hH hS symH symS hN hs

end AtomicOrbitals

private theorem quadratic_deriv {c : ℝ → a → ℝ} {M : ℝ → Matrix a a ℝ} {v V r}
    (hc : ∀ i, HasDerivAt (fun x => c x i) (v i) r) (hM : HasMatrixDerivAt M V r)
    (symM : (M r)ᵀ = M r) :
    HasDerivAt (fun x => c x ⬝ᵥ (M x *ᵥ c x))
      (c r ⬝ᵥ (V *ᵥ c r) + 2 * (v ⬝ᵥ (M r *ᵥ c r))) r := by
  let col (u : a → ℝ) : Matrix a Unit ℝ := fun i _ => u i
  have hc' : HasMatrixDerivAt (fun x => col (c x)) (col v) r := fun i _ => hc i
  have entry (u w : a → ℝ) (A : Matrix a a ℝ) :
      ((col u)ᵀ * A * col w).trace = u ⬝ᵥ (A *ᵥ w) := by
    rw [Matrix.mul_assoc]
    rw [trace, Fintype.sum_unique, Matrix.diag_apply, Matrix.mul_apply]
    rfl
  have h := trace_deriv (gram_deriv hc' hM)
  simp only [trace_add, swap_trace (col (c r)) (col v) _ symM, entry] at h
  exact h.congr_deriv (by ring)

/-- Single-orbital normalized Rayleigh quotient. The denominator is identically one
locally; differentiating it produces the overlap term and the residual multiplied by
the coefficient velocity. -/
theorem normalized_rayleigh_deriv {c : ℝ → a → ℝ} {H S : ℝ → Matrix a a ℝ} {v K V r}
    (hc : ∀ i, HasDerivAt (fun x => c x i) (v i) r)
    (hH : HasMatrixDerivAt H K r) (hS : HasMatrixDerivAt S V r)
    (symH : (H r)ᵀ = H r) (symS : (S r)ᵀ = S r)
    (hn : ∀ᶠ x in 𝓝 r, c x ⬝ᵥ (S x *ᵥ c x) = 1) :
    let e := c r ⬝ᵥ (H r *ᵥ c r)
    HasDerivAt (fun x => (c x ⬝ᵥ (H x *ᵥ c x)) / (c x ⬝ᵥ (S x *ᵥ c x)))
      (c r ⬝ᵥ (K *ᵥ c r) - e * (c r ⬝ᵥ (V *ᵥ c r)) +
        2 * (v ⬝ᵥ (H r *ᵥ c r - e • (S r *ᵥ c r)))) r := by
  dsimp only
  have h0 := (quadratic_deriv hc hS symS).unique ((hasDerivAt_const r 1).congr_of_eventuallyEq hn)
  apply ((quadratic_deriv hc hH symH).congr_deriv ?_).congr_of_eventuallyEq
  · filter_upwards [hn] with x hx
    simp [hx]
  · rw [dotProduct_sub, dotProduct_smul, smul_eq_mul]
    linear_combination (c r ⬝ᵥ (H r *ᵥ c r)) * h0

section GaussianExample

open Chemlib.QuantumChemistry.GaussianIntegrals Real MeasureTheory

/-- Off-diagonal overlap of two unit-exponent s primitives centered at 0 and R. -/
def movingOverlap (r : ℝ) : ℝ := overlap1D 1 1 0 r 0 0

private theorem ss_integral (A B : ℝ) :
    overlap1D 1 1 A B 0 0 = √(π / 2) * exp (-(1 / 2) * (A - B) ^ 2) := by
  rw [overlap_ss_1D (by norm_num) (by norm_num)]
  norm_num [ssFactor1D, reducedExponent]

private theorem moving_closed (r : ℝ) :
    movingOverlap r = √(π / 2) * exp (-(1 / 2) * r ^ 2) := by
  simp [movingOverlap, ss_integral]

private theorem moving_pos (r : ℝ) : 0 < movingOverlap r := by
  rw [moving_closed]
  positivity

/-- Moving just one center differentiates the upstream Gaussian overlap integral. -/
theorem moving_overlap_deriv (r : ℝ) :
    HasDerivAt movingOverlap (-r * movingOverlap r) r := by
  simp_rw [funext moving_closed]
  apply ((((hasDerivAt_pow 2 r).const_mul (-(1 / 2 : ℝ))).exp).const_mul _).congr_deriv
  simp
  ring

/-- One contracted AO, with a fixed and a displaced primitive. -/
def contractedAO (r x : ℝ) := g1D 1 0 0 x + g1D 1 r 0 x

/-- The one-by-one overlap matrix entry for the contracted basis. -/
def contractedNorm (r : ℝ) := ∫ x, contractedAO r x * contractedAO r x

/-- The AO Hamiltonian integral for the fixed operator f ↦ g₀ ⟨g₀,f⟩. -/
def rankOneIntegral (r : ℝ) := (∫ x, g1D 1 0 0 x * contractedAO r x) ^ 2

private theorem primitive_pair_integrable (A B : ℝ) :
    Integrable (fun x => g1D 1 A 0 x * g1D 1 B 0 x) := by
  simp only [g1D, pow_zero, one_mul]
  simp_rw [gaussian_product_1D (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1)]
  exact ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 + 1)).comp_sub_right
    (center 1 1 A B)).const_mul _

private theorem contracted_formulas (r : ℝ) :
    contractedNorm r = 2 * (√(π / 2) + movingOverlap r) ∧
    rankOneIntegral r = (√(π / 2) + movingOverlap r) ^ 2 := by
  have half (A : ℝ) : (∫ x, g1D 1 A 0 x * contractedAO r x) =
      overlap1D 1 1 A 0 0 0 + overlap1D 1 1 A r 0 0 := by
    simp only [contractedAO, mul_add, overlap1D]
    exact integral_add (primitive_pair_integrable A 0) (primitive_pair_integrable A r)
  have integrableHalf (A : ℝ) : Integrable (fun x => g1D 1 A 0 x * contractedAO r x) := by
    simp only [contractedAO, mul_add]
    exact (primitive_pair_integrable A 0).fun_add (primitive_pair_integrable A r)
  have normSum : contractedNorm r =
      (∫ x, g1D 1 0 0 x * contractedAO r x) + ∫ x, g1D 1 r 0 x * contractedAO r x := by
    change (∫ x, (g1D 1 0 0 x + g1D 1 r 0 x) * contractedAO r x) = _
    simp_rw [add_mul]
    exact integral_add (integrableHalf 0) (integrableHalf r)
  constructor
  · rw [normSum, half, half, moving_closed]
    simp [ss_integral]
    ring
  · rw [rankOneIntegral, half, moving_closed]
    simp [ss_integral]

/-- At every positive separation the scalar generalized eigenproblem is stationary
at E = H/S. Its fixed-operator gradient equals the full Pulay term
H'/S − E S'/S = −R ⟨g₀,gᵣ⟩/2, strictly negative. The overlap derivative and
the normalized energy derivative are both calculated from the actual integrals. -/
theorem stationary_gaussian_pulay {r : ℝ} (hr : 0 < r) :
    let e := rankOneIntegral r / contractedNorm r
    0 < contractedNorm r ∧ rankOneIntegral r = e * contractedNorm r ∧
    HasDerivAt contractedNorm (-2 * r * movingOverlap r) r ∧
    deriv contractedNorm r ≠ 0 ∧
    HasDerivAt (fun x => rankOneIntegral x / contractedNorm x)
      (-r * movingOverlap r / 2) r ∧
    (deriv rankOneIntegral r - e * deriv contractedNorm r) / contractedNorm r =
      -r * movingOverlap r / 2 ∧ -r * movingOverlap r / 2 < 0 := by
  let u (x : ℝ) := √(π / 2) + movingOverlap x
  have hu : HasDerivAt u (-r * movingOverlap r) r := (moving_overlap_deriv r).const_add _
  have us : 0 < u r := add_pos (by positivity) (moving_pos r)
  have normEq : contractedNorm = fun x => 2 * u x := funext fun x => (contracted_formulas x).1
  have hamEq : rankOneIntegral = fun x => u x ^ 2 := funext fun x => (contracted_formulas x).2
  have hn : HasDerivAt contractedNorm (-2 * r * movingOverlap r) r := by
    rw [normEq]
    exact (hu.const_mul 2).congr_deriv (by ring)
  have hh : HasDerivAt rankOneIntegral (2 * u r * (-r * movingOverlap r)) r := by
    rw [hamEq]
    exact (hu.pow 2).congr_deriv (by ring)
  have pos : 0 < contractedNorm r := by rw [normEq]; exact mul_pos (by norm_num) us
  dsimp only
  refine ⟨pos, (div_mul_cancel₀ _ pos.ne').symm, hn, ?_, ?_, ?_, ?_⟩
  · rw [hn.deriv]
    exact mul_ne_zero (mul_ne_zero (by norm_num) hr.ne') (moving_pos r).ne'
  · apply (hh.div hn pos.ne').congr_deriv
    rw [hamEq, normEq]
    field_simp [us.ne']
    ring
  · rw [hn.deriv, hh.deriv, hamEq, normEq]
    field_simp [us.ne']
    ring
  · exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos hr) (moving_pos r))
      (by norm_num)

end GaussianExample
end
end FormalChem.QuantumChemistry.PulayForces
