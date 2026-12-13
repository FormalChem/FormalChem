import Chemlib.QuantumChemistry.AngularMomentum
import Mathlib.Analysis.Quaternion
import Mathlib.Analysis.Normed.Field.UnitBall
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Algebra.MvPolynomial.PDeriv

/-!
# Spherical harmonic addition theorem

The spinor construction uses the middle weight of the symmetric power of
degree `2 * ℓ`. The binomial theorem contracts two copies of this multiplet.
The relative spinor overlap gives the cosine of the angle through the Bloch map.
-/

namespace FormalChem.QuantumChemistry.AdditionTheorem

noncomputable section

open Polynomial Finset Complex
open scoped ComplexConjugate

/-- Unit directions in Cartesian coordinates. -/
abbrev Direction := {u : Fin 3 → ℝ // u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1}

private def spinor (u : Direction) := (Chemlib.QuantumChemistry.SpinHalf.bloch_sphere_surjective u.property).choose

private theorem pure_spinor (u : Direction) : Chemlib.QuantumChemistry.SpinHalf.IsPureState (spinor u) :=
  (Chemlib.QuantumChemistry.SpinHalf.bloch_sphere_surjective u.property).choose_spec.1

private theorem bloch_spinor (u : Direction) : Chemlib.QuantumChemistry.SpinHalf.blochVector (spinor u) = u.val :=
  (Chemlib.QuantumChemistry.SpinHalf.bloch_sphere_surjective u.property).choose_spec.2

private def lin (a b : ℂ) : ℂ[X] := C a + C b * X

private theorem lin_coeff (a b : ℂ) (n k : ℕ) :
    ((lin a b) ^ n).coeff k = (n.choose k : ℂ) * a ^ (n-k) * b ^ k := by
  classical
  rw [lin, add_comm, add_pow, finsetSum_coeff]
  simp only [mul_pow, ← C_pow, ← C_eq_natCast, coeff_mul_C, coeff_C_mul_X_pow]
  by_cases hk : k ≤ n
  · rw [sum_eq_single k]
    · simp; ring
    · intro i _ hi
      simp [Ne.symm hi]
    · simp [hk]
  · have h := Nat.choose_eq_zero_of_lt (by omega : n < k)
    rw [h, Nat.cast_zero, zero_mul, zero_mul]
    apply sum_eq_zero
    intro i hi
    have : i ≠ k := by simp only [mem_range] at hi; omega
    simp [Ne.symm this]

private def row (l j : ℕ) (a b c d : ℂ) : ℂ[X] :=
  lin a c ^ j * lin b d ^ (2*l-j)

private def entry (l j : ℕ) (a b c d : ℂ) := (row l j a b c d).coeff l

private theorem entry_conj (l j : ℕ) (a b c d : ℂ) :
    conj (entry l j a b c d) = entry l j (conj a) (conj b) (conj c) (conj d) := by
  simp only [entry, row, lin, ← coeff_map, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_add, map_C, map_X]

private theorem contract (l : ℕ) (a b c d : ℂ) (U V : ℂ[X]) :
    ∑ j ∈ range (2*l+1), C ((2*l).choose j : ℂ) * C (entry l j a b c d) *
        U^j * V^(2*l-j) =
    C ((2*l).choose l : ℂ) * (C a * U + C b * V)^l * (C c * U + C d * V)^l := by
  apply Polynomial.funext
  intro t
  simp only [eval_finsetSum, eval_mul, eval_C, eval_pow, eval_add]
  let u := U.eval t
  let v := V.eval t
  have e : (C u * lin a c + C v * lin b d : ℂ[X]) =
      lin (a*u+b*v) (c*u+d*v) := by simp only [lin, C_add, C_mul]; ring
  have h := congrArg (fun p : ℂ[X] => p.coeff l)
    ((add_pow (C u * lin a c) (C v * lin b d) (2*l)).symm)
  rw [e, lin_coeff, show 2*l-l=l by omega] at h
  rw [← h, finsetSum_coeff]
  apply sum_congr rfl
  intro j _
  change _ = (((C u * lin a c)^j * (C v * lin b d)^(2*l-j) * _ : ℂ[X]).coeff l)
  rw [show ((C u * lin a c)^j * (C v * lin b d)^(2*l-j) * ((2*l).choose j : ℂ[X])) =
    C ((2*l).choose j : ℂ) * C (u^j * v^(2*l-j)) * row l j a b c d by
      simp only [row, mul_pow, C_mul, C_pow, C_eq_natCast]; ring]
  simp only [mul_assoc, coeff_C_mul, entry, u, v]
  ring

/-- Legendre polynomial in the binomial (Bernstein) form of Rodrigues' formula. -/
def legendre (l : ℕ) : ℝ[X] :=
  ∑ k ∈ range (l+1), C ((l.choose k : ℝ)^2) *
    (C (1/2) * (X+1))^(l-k) * (C (1/2) * (X-1))^k

private theorem middle (l : ℕ) (a b c d : ℂ) :
    (lin a b ^ l * lin c d ^ l).coeff l =
    ∑ k ∈ range (l+1), (l.choose k : ℂ)^2 * (a*d)^(l-k) * (b*c)^k := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (f := fun i j =>
    (lin a b ^ l).coeff i * (lin c d ^ l).coeff j)]
  apply sum_congr rfl
  intro k hk
  have h : k ≤ l := by simpa only [mem_range, Nat.lt_succ_iff] using hk
  rw [lin_coeff, lin_coeff, Nat.choose_symm h, show l-(l-k)=k by omega]
  simp only [mul_pow]
  ring

/-- Magnetic indices are ordered from `ℓ` through `-ℓ`. -/
def harmonic (l : ℕ) (j : Fin (2*l+1)) (u : Direction) : ℂ :=
  (Real.sqrt (((2*l+1 : ℕ) : ℝ) / (4*Real.pi) *
    ((2*l).choose j : ℝ) / ((2*l).choose l : ℝ)) : ℝ) *
    entry l j (spinor u 0) (spinor u 1) (-conj (spinor u 1)) (conj (spinor u 0))

private def amplitude (l j : ℕ) (p : Fin 2 → ℂ) :=
  entry l j (p 0) (p 1) (-conj (p 1)) (conj (p 0))

private theorem contraction (l : ℕ) (p q : Fin 2 → ℂ) (hp : Chemlib.QuantumChemistry.SpinHalf.IsPureState p)
    (hq : Chemlib.QuantumChemistry.SpinHalf.IsPureState q) :
    ∑ j ∈ range (2*l+1), ((2*l).choose j : ℂ) * amplitude l j p * conj (amplitude l j q) =
    ((2*l).choose l : ℂ) * ((legendre l).eval (Chemlib.QuantumChemistry.SpinHalf.dot (Chemlib.QuantumChemistry.SpinHalf.blochVector p)
      (Chemlib.QuantumChemistry.SpinHalf.blochVector q)) : ℝ) := by
  let A := Chemlib.QuantumChemistry.SpinHalf.overlap p q
  let B := p 1 * q 0 - p 0 * q 1
  let U := lin (conj (q 0)) (-q 1)
  let V := lin (conj (q 1)) (q 0)
  have eqA : A = p 0 * conj (q 0) + p 1 * conj (q 1) := by
    simp [A, Chemlib.QuantumChemistry.SpinHalf.overlap, Fin.sum_univ_two]
  have first : C (p 0) * U + C (p 1) * V = lin A B := by
    simp only [U, V, lin, eqA, B, C_sub, C_add, C_mul, C_neg]; ring
  have second : C (-conj (p 1)) * U + C (conj (p 0)) * V =
      lin (-conj B) (conj A) := by
    simp only [U, V, lin, eqA, B, map_sub, map_mul, map_add, conj_conj, C_neg]
    ring
  have he := congrArg (fun f : ℂ[X] => f.coeff l)
    (contract l (p 0) (p 1) (-conj (p 1)) (conj (p 0)) U V)
  rw [first, second, mul_assoc, coeff_C_mul, middle, finsetSum_coeff] at he
  have hz : ∀ j, conj (amplitude l j q) = (U^j * V^(2*l-j)).coeff l := by
    intro j
    unfold amplitude
    rw [entry_conj]
    simp only [map_neg, conj_conj, entry, row, U, V]
  simp_rw [hz]
  calc
    _ = _ := ?_
    _ = _ := he
    _ = _ := ?_
  · apply sum_congr rfl
    intro j _
    simp only [mul_assoc, coeff_C_mul, amplitude]
  · congr 1
    let t := Chemlib.QuantumChemistry.SpinHalf.dot (Chemlib.QuantumChemistry.SpinHalf.blochVector p) (Chemlib.QuantumChemistry.SpinHalf.blochVector q)
    have ha : normSq A = (1+t)/2 := by
      linarith [Chemlib.QuantumChemistry.SpinHalf.overlap_normSq_eq_bloch p q hp hq]
    have hb : normSq B + normSq A = 1 := by
      rw [eqA]
      simp only [Chemlib.QuantumChemistry.SpinHalf.IsPureState, Fin.sum_univ_two] at hp hq
      have h := congrArg₂ (· * ·) hp hq
      simp only [normSq_apply, B, add_re, add_im, sub_re, sub_im, mul_re, mul_im,
        conj_re, conj_im, mul_one] at h ⊢
      linarith only [h]
    change _ = Complex.ofReal ((legendre l).eval t)
    simp only [legendre, eval_finsetSum, eval_mul, eval_pow, eval_add, eval_sub, eval_C, eval_X,
      eval_one, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_natCast]
    apply sum_congr rfl
    intro j _
    rw [mul_conj, mul_neg, mul_conj, ha, show normSq B = (1-t)/2 by linarith]
    push_cast
    congr 2 <;> ring

/-- The addition theorem for every integer angular momentum and every pair of directions. -/
theorem addition_theorem (l : ℕ) (u v : Direction) :
    ((4 * Real.pi / (2*l+1) : ℝ) : ℂ) *
      (∑ j : Fin (2*l+1), harmonic l j u * conj (harmonic l j v)) =
    ((legendre l).eval (Chemlib.QuantumChemistry.SpinHalf.dot u.val v.val) : ℝ) := by
  let s : ℝ := (2*l+1)/(4*Real.pi)
  let n := (2*l).choose l
  have hn : 0 < n := Nat.choose_pos (by omega)
  have hs : 0 < s := by dsimp [s]; positivity
  have hprod (j : Fin (2*l+1)) : harmonic l j u * conj (harmonic l j v) =
      ((s / n : ℝ) : ℂ) * (((2*l).choose j : ℂ) *
        amplitude l j (spinor u) * conj (amplitude l j (spinor v))) := by
    simp only [harmonic, map_mul, conj_ofReal, amplitude]
    push_cast
    let w : ℝ := s * ((2*l).choose j) / n
    have hw : 0 ≤ w := by dsimp [w]; positivity
    change ((Real.sqrt w : ℝ) : ℂ) * _ * (((Real.sqrt w : ℝ) : ℂ) * _) = _
    have h := congrArg Complex.ofReal (Real.sq_sqrt hw)
    push_cast at h
    calc
      _ = ((Real.sqrt w : ℂ)^2) * (entry .. * conj (entry ..)) := by ring
      _ = _ := by rw [h]; dsimp [w]; push_cast; ring
  simp_rw [hprod]
  rw [← mul_sum, Fin.sum_univ_eq_sum_range (fun j => ((2*l).choose j : ℂ) * amplitude l j (spinor u) * conj (amplitude l j (spinor v))), contraction l _ _ (pure_spinor u) (pure_spinor v),
    bloch_spinor, bloch_spinor]
  dsimp [s, n]
  push_cast
  have hh : (((2*l).choose l : ℕ) : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hd : (2*(l : ℂ)+1) ≠ 0 := by exact_mod_cast (by positivity : (2*(l : ℝ)+1) ≠ 0)
  field_simp [hh, hd, Real.pi_ne_zero]

@[simp] theorem legendre_one (l : ℕ) : (legendre l).eval 1 = 1 := by
  simp only [legendre, eval_finsetSum, eval_mul, eval_C, eval_add, eval_sub, eval_X, eval_one, eval_pow]
  norm_num [zero_pow_eq]

/-- The Unsöld sum is independent of direction. -/
theorem unsold (l : ℕ) (u : Direction) :
    ∑ j : Fin (2*l+1), ‖harmonic l j u‖^2 = (2*l+1)/(4*Real.pi) := by
  have h := addition_theorem l u u
  have hu : Chemlib.QuantumChemistry.SpinHalf.dot u.val u.val = 1 := by
    simpa [Chemlib.QuantumChemistry.SpinHalf.dot, Fin.sum_univ_three, sq] using u.property
  simp_rw [hu, legendre_one, mul_conj, ← Complex.sq_norm] at h
  rw [← Complex.ofReal_sum, ← Complex.ofReal_mul] at h
  have e := Complex.ofReal_injective h
  field_simp at e ⊢
  linarith

/-- Electron density of a doubly occupied orbital for each magnetic index. -/
def density (l : ℕ) (R : ℝ → ℂ) (r : ℝ) (u : Direction) : ℝ :=
  2 * ‖R r‖^2 * ∑ j : Fin (2*l+1), ‖harmonic l j u‖^2

theorem closed_subshell (l : ℕ) (R : ℝ → ℂ) (r : ℝ) (u : Direction) :
    density l R r u = (2*l+1)/(2*Real.pi) * ‖R r‖^2 := by
  rw [density, unsold]
  ring

theorem density_direction_independent (l : ℕ) (R : ℝ → ℂ) (r : ℝ) (u v : Direction) :
    density l R r u = density l R r v := by rw [closed_subshell, closed_subshell]

theorem s_subshell (R : ℝ → ℂ) (r : ℝ) (u : Direction) :
    density 0 R r u = 1/(2*Real.pi) * ‖R r‖^2 := by simp [closed_subshell]

theorem p_subshell (R : ℝ → ℂ) (r : ℝ) (u : Direction) :
    density 1 R r u = 3/(2*Real.pi) * ‖R r‖^2 := by norm_num [closed_subshell]

theorem d_subshell (R : ℝ → ℂ) (r : ℝ) (u : Direction) :
    density 2 R r u = 5/(2*Real.pi) * ‖R r‖^2 := by norm_num [closed_subshell]

open scoped Matrix

private theorem rotation_dot (g : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (u v : Fin 3 → ℝ) :
    Chemlib.QuantumChemistry.SpinHalf.dot (g.val *ᵥ u) (g.val *ᵥ v) = Chemlib.QuantumChemistry.SpinHalf.dot u v := by
  have h := (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp
    (Matrix.mem_specialOrthogonalGroup_iff.mp g.property).1
  change (g.val *ᵥ u) ⬝ᵥ (g.val *ᵥ v) = u ⬝ᵥ v
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, h, Matrix.vecMul_one]

/-- Action of a proper orthogonal matrix on a unit direction. -/
def rotate (g : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (u : Direction) : Direction :=
  ⟨g.val *ᵥ u.val, by
    simpa only [Chemlib.QuantumChemistry.SpinHalf.dot, Fin.sum_univ_three, ← sq] using
      (rotation_dot g u.val u.val).trans (by
        simpa only [Chemlib.QuantumChemistry.SpinHalf.dot, Fin.sum_univ_three, ← sq] using u.property)⟩

theorem kernel_rotation_invariant (l : ℕ) (g : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (u v : Direction) :
    ∑ j : Fin (2*l+1), harmonic l j (rotate g u) * conj (harmonic l j (rotate g v)) =
      ∑ j : Fin (2*l+1), harmonic l j u * conj (harmonic l j v) := by
  have hn : ((4*Real.pi/(2*l+1) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (by positivity : (4*Real.pi/(2*l+1) : ℝ) ≠ 0)
  apply mul_left_cancel₀ hn
  rw [addition_theorem, addition_theorem]
  simp only [rotate, rotation_dot]

theorem density_rotation_invariant (l : ℕ) (R : ℝ → ℂ) (r : ℝ)
    (g : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (u : Direction) :
    density l R r (rotate g u) = density l R r u := density_direction_independent ..

/-- Rodrigues' characterization with the classical normalization. -/
theorem legendre_rodrigues (l : ℕ) :
    (2^l * (l.factorial : ℝ[X])) * legendre l =
      derivative^[l] ((X^2 - 1 : ℝ[X])^l) := by
  rw [show (X^2-1 : ℝ[X]) = (X-1)*(X+1) by ring, mul_pow, iterate_derivative_mul,
    legendre, mul_sum]
  apply sum_congr rfl
  intro k hk
  have h : k ≤ l := by simpa using hk
  rw [← C_1 (R := ℝ), iterate_derivative_X_sub_pow, iterate_derivative_X_add_pow,
    show l-(l-k)=k by omega]
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose,
    Nat.choose_symm h, ← Nat.choose_mul_factorial_mul_factorial h]
  simp only [nsmul_eq_mul, Nat.cast_mul, C_pow, C_eq_natCast, C_1, mul_pow]
  have ht : (2 : ℝ[X])^l * C (1/2 : ℝ)^(l-k) * C (1/2 : ℝ)^k = 1 := by
    rw [mul_assoc, ← pow_add, Nat.sub_add_cancel h, ← mul_pow]
    rw [show (2 : ℝ[X]) * C (1/2 : ℝ) = 1 by
      norm_cast; rw [← C_ofNat, ← C_mul]; norm_num, one_pow]
  linear_combination (norm := ring)
    ((l.choose k : ℝ[X])^3 * (k.factorial : ℝ[X]) * ((l-k).factorial : ℝ[X]) *
      (X+1)^(l-k)*(X-1)^k) * (ht)

open MeasureTheory
open scoped Quaternion

/-- The compact spin group acts on directions through the Hopf map. -/
abbrev SpinGroup := Metric.sphere (0 : ℍ) 1

local instance : MeasurableSpace SpinGroup := borel SpinGroup
local instance : BorelSpace SpinGroup := ⟨rfl⟩

private def spinHaar : Measure SpinGroup :=
  Measure.haarMeasure ⟨⟨Set.univ, isCompact_univ⟩, by simp [Set.univ_nonempty]⟩

private instance : IsProbabilityMeasure spinHaar := ⟨Measure.haarMeasure_self⟩
private instance : spinHaar.IsMulLeftInvariant := by unfold spinHaar; infer_instance

private def qa (q : ℍ) : ℂ := ⟨q.re, q.imI⟩
private def qb (q : ℍ) : ℂ := ⟨q.imJ, -q.imK⟩
private def qp (q : ℍ) : Fin 2 → ℂ := ![qa q, qb q]

private theorem qp_pure (q : SpinGroup) : Chemlib.QuantumChemistry.SpinHalf.IsPureState (qp q.val) := by
  have h : ‖q.val‖ = 1 := by simp
  have hn := Quaternion.normSq_eq_norm_mul_self q.val
  rw [h, mul_one, Quaternion.normSq_def'] at hn
  simpa [Chemlib.QuantumChemistry.SpinHalf.IsPureState, qp, qa, qb, Fin.sum_univ_two, normSq_apply, sq, add_assoc] using hn

/-- The image of a spin frame on the physical unit sphere. -/
def hopf (q : SpinGroup) : Direction :=
  ⟨Chemlib.QuantumChemistry.SpinHalf.blochVector (qp q.val), by
    simpa [Chemlib.QuantumChemistry.SpinHalf.dot, Fin.sum_univ_three, sq] using Chemlib.QuantumChemistry.SpinHalf.blochVector_dot_self (qp_pure q)⟩

theorem hopf_surjective : Function.Surjective hopf := by
  intro u
  let p := spinor u
  let q : ℍ := ⟨(p 0).re, (p 0).im, (p 1).re, -(p 1).im⟩
  have hp : qp q = p := by
    funext i
    fin_cases i <;> simp [qp, qa, qb, q]
  have hq : ‖q‖ = 1 := by
    have h := pure_spinor u
    change Chemlib.QuantumChemistry.SpinHalf.IsPureState p at h
    simp only [Chemlib.QuantumChemistry.SpinHalf.IsPureState, Fin.sum_univ_two, Complex.normSq_apply] at h
    have hn := Quaternion.normSq_eq_norm_mul_self q
    rw [Quaternion.normSq_def'] at hn
    dsimp [q] at hn
    nlinarith [norm_nonneg q]
  refine ⟨⟨q, by simpa using hq⟩, Subtype.ext ?_⟩
  change Chemlib.QuantumChemistry.SpinHalf.blochVector (qp q) = u.val
  rw [hp]
  exact bloch_spinor u

/-- Integration against the rotation-invariant area of total mass `4π`,
expressed using unit mass Haar measure on spin frames. -/
def surfaceIntegral (f : Direction → ℂ) : ℂ :=
  (4 * Real.pi : ℝ) * ∫ q, f (hopf q) ∂spinHaar

theorem surface_area : surfaceIntegral (fun _ => 1) = (4*Real.pi : ℝ) := by
  simp [surfaceIntegral]

private def band (l j : ℕ) (p : Fin 2 → ℂ) : ℂ := ((2*l).choose j : ℂ) * amplitude l j p

private theorem generating (l : ℕ) (p : Fin 2 → ℂ) :
    ∑ j ∈ range (2*l+1), C (band l j p) * X^j =
      C ((2*l).choose l : ℂ) *
      ((C (p 0) * X + C (p 1)) * (C (-conj (p 1)) * X + C (conj (p 0))))^l := by
  simpa only [band, amplitude, C_mul, one_pow, mul_one, mul_pow, mul_assoc] using
    contract l (p 0) (p 1) (-conj (p 1)) (conj (p 0)) X 1

private theorem bloch_components (v : Fin 2 → ℂ) :
    v 1 * conj (v 0) =
      ((Chemlib.QuantumChemistry.SpinHalf.blochVector v 0 : ℂ) + I * Chemlib.QuantumChemistry.SpinHalf.blochVector v 1)/2 ∧
    (v 0 * conj (v 0) - v 1 * conj (v 1)) = (Chemlib.QuantumChemistry.SpinHalf.blochVector v 2 : ℂ) := by
  constructor <;> apply Complex.ext <;>
    norm_num [Chemlib.QuantumChemistry.SpinHalf.blochVector, Chemlib.QuantumChemistry.SpinHalf.spinExpectation, Chemlib.QuantumChemistry.SpinHalf.pauli, Chemlib.QuantumChemistry.SpinHalf.sigma1,
      Chemlib.QuantumChemistry.SpinHalf.sigma2, Chemlib.QuantumChemistry.SpinHalf.sigma3, Fin.sum_univ_two, Matrix.of_apply, Complex.add_re,
      Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im] <;> ring

private theorem frame_product (v : Fin 2 → ℂ) :
    (C (v 0) * X + C (v 1)) * (C (-conj (v 1)) * X + C (conj (v 0))) =
    C (v 1 * conj (v 0)) + C (v 0 * conj (v 0) - v 1 * conj (v 1)) * X -
    C (conj (v 1) * v 0) * X^2 := by simp only [C_mul, C_sub, C_neg]; ring

private theorem band_eq_of_bloch (l j : ℕ) (hj : j ≤ 2*l) {p q : Fin 2 → ℂ}
    (h : Chemlib.QuantumChemistry.SpinHalf.blochVector p = Chemlib.QuantumChemistry.SpinHalf.blochVector q) : band l j p = band l j q := by
  have h1 := (bloch_components p).1.trans (h ▸ (bloch_components q).1.symm)
  have h2 := (bloch_components p).2.trans (h ▸ (bloch_components q).2.symm)
  have h3 := congrArg (starRingEnd ℂ) h1
  simp only [map_mul, conj_conj] at h3
  have gen := generating l p
  rw [frame_product, h1, h2, h3, ← frame_product, ← generating l q] at gen
  simpa only [finsetSum_coeff, coeff_C_mul_X_pow, sum_ite_eq, mem_range, Nat.lt_succ_iff, hj,
    ite_true] using congrArg (fun f : ℂ[X] => f.coeff j) gen

private theorem band_continuous (l j : ℕ) :
    Continuous (fun q : SpinGroup => band l j (qp q.val)) := by
  have A : Continuous (fun q : SpinGroup => qa q.val) := by
      simp only [qa, Complex.mk_eq_add_mul_I]
      exact (Complex.continuous_ofReal.comp (Quaternion.continuous_re.comp continuous_subtype_val)).add
        ((Complex.continuous_ofReal.comp (Quaternion.continuous_imI.comp continuous_subtype_val)).mul continuous_const)
  have B : Continuous (fun q : SpinGroup => qb q.val) := by
      simp only [qb, Complex.mk_eq_add_mul_I]
      exact (Complex.continuous_ofReal.comp (Quaternion.continuous_imJ.comp continuous_subtype_val)).add
        ((Complex.continuous_ofReal.comp (Quaternion.continuous_imK.comp continuous_subtype_val).neg).mul continuous_const)
  simp only [band, amplitude, entry, row, coeff_mul, lin_coeff, qp, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  fun_prop
private def wave (l : ℕ) (q : ℍ) (z : ℂ) : ℂ :=
  ((2*l).choose l : ℂ) * ((qa q*z + qb q) * (-conj (qb q)*z + conj (qa q)))^l

private theorem wave_sum (l : ℕ) (q : ℍ) (z : ℂ) :
    wave l q z = ∑ j ∈ range (2*l+1), band l j (qp q)*z^j := by
  simpa only [wave, qp, Matrix.cons_val_zero, Matrix.cons_val_one, eval_finsetSum, eval_mul,
    eval_C, eval_pow, eval_X, eval_add] using congrArg (eval z) (generating l (qp q)).symm

private def axial (l : ℕ) (q : ℍ) : ℂ :=
  (((2*l).choose l : ℂ) * (qa q * (-conj (qb q)))^l) *
    conj (((2*l).choose l : ℂ) * (qa q * (-conj (qb q)))^l)

private theorem wave_average (l : ℕ) (z : ℂ) :
    ∫ q : SpinGroup, wave l q.val z * conj (wave l q.val z) ∂spinHaar =
      (∫ q : SpinGroup, axial l q.val ∂spinHaar) * (1 + z*conj z)^(2*l) := by
  let r : ℍ := ⟨z.re,z.im,-1,0⟩
  have hr : ‖r‖ ≠ 0 := by
    intro e
    have h := congrArg QuaternionAlgebra.imJ (norm_eq_zero.mp e)
    norm_num [r] at h
  let k : SpinGroup := ⟨‖r‖⁻¹ • r, by simp [norm_smul, hr]⟩
  have hrk : r = ‖r‖ • k.val := by simp [k, smul_smul, hr]
  have hnorm : (‖r‖ : ℂ)^2 = 1+z*conj z := by
    rw [mul_conj, ← Complex.ofReal_one, ← Complex.ofReal_add, ← Complex.ofReal_pow]
    congr 1
    rw [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
    simp [r, normSq_apply, sq]; ring
  have hcoord (q : ℍ) :
      qa (r*q) = qa q * z + qb q ∧
      -conj (qb (r*q)) = -conj (qb q)*z + conj (qa q) := by
    constructor <;> apply Complex.ext <;>
      simp [qa, qb, r, mul_re, mul_im, add_re, add_im] <;> ring
  have he (q : SpinGroup) :
      wave l q.val z * conj (wave l q.val z) =
        (1 + z*conj z)^(2*l) * axial l (k*q).val := by
    rw [wave, ← (hcoord q.val).1, ← (hcoord q.val).2, ← hnorm, show r * q.val = ‖r‖ • (k.val*q.val) by rw [← smul_mul_assoc, ← hrk]]
    have ca (r : ℝ) (x : ℍ) : qa (r • x) = (r : ℂ)*qa x := by
      apply Complex.ext <;> simp [qa, mul_re, mul_im]
    have cb (r : ℝ) (x : ℍ) : qb (r • x) = (r : ℂ)*qb x := by
      apply Complex.ext <;> simp [qb, mul_re, mul_im]
    simp only [ca, cb, axial, Metric.unitSphere.coe_mul, map_mul, map_neg, map_pow, conj_ofReal,
      conj_conj, map_natCast, mul_pow, ← pow_mul]
    ring
  simp_rw [he]
  rw [integral_const_mul, integral_mul_left_eq_self (fun q : SpinGroup => axial l q.val) k,
    mul_comm]
private def gram (l i j : ℕ) : ℂ :=
  ∫ q : SpinGroup, band l i (qp q.val) * conj (band l j (qp q.val)) ∂spinHaar

private theorem gram_diag_poly (l : ℕ) (z : ℂ) :
    ∑ i ∈ range (2*l+1), ∑ j ∈ range (2*l+1), gram l i j*z^i*(conj z)^j =
    (∫ q : SpinGroup, axial l q.val ∂spinHaar) * (1+z*conj z)^(2*l) := by
  rw [← wave_average]
  have h (q : SpinGroup) : wave l q.val z * conj (wave l q.val z) =
      ∑ i ∈ range (2*l+1), ∑ j ∈ range (2*l+1),
        band l i (qp q.val) * conj (band l j (qp q.val)) * (z^i*(conj z)^j) := by
    rw [wave_sum, map_sum, sum_mul]
    apply sum_congr rfl
    intro i _
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    simp only [map_mul, map_pow]
    ring
  have hc (i j : ℕ) : Continuous (fun q : SpinGroup =>
      band l i (qp q.val) * conj (band l j (qp q.val)) * (z^i*(conj z)^j)) := by
    have hi := band_continuous l i
    have hj := band_continuous l j
    fun_prop
  simp_rw [h]
  rw [integral_finsetSum _ (fun i _ => (continuous_finsetSum _ fun j _ => hc i j
    ).integrable_of_hasCompactSupport (.of_compactSpace _))]
  apply sum_congr rfl
  intro i _
  rw [integral_finsetSum _ (fun j _ => (hc i j).integrable_of_hasCompactSupport (.of_compactSpace _))]
  apply sum_congr rfl
  intro j _
  rw [integral_mul_const, gram, mul_assoc]

private theorem gram_poly (l : ℕ) (z w : ℂ) :
    ∑ i ∈ range (2*l+1), ∑ j ∈ range (2*l+1), gram l i j*z^i*w^j =
    (∫ q : SpinGroup, axial l q.val ∂spinHaar) * (1+z*w)^(2*l) := by
  let a := (z+conj w)/2
  let b := -(z-conj w)*I/2
  let U := lin a b
  let V := lin (conj a) (conj b)
  have e : ∑ i ∈ range (2*l+1), ∑ j ∈ range (2*l+1), C (gram l i j)*U^i*V^j =
      C (∫ q : SpinGroup, axial l q.val ∂spinHaar) * (1+U*V)^(2*l) := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply (Set.infinite_range_of_injective Complex.ofReal_injective).mono
    rintro x ⟨t, rfl⟩
    have hv : V.eval (t : ℂ) = conj (U.eval (t : ℂ)) := by simp [U,V,lin]
    simp only [Set.mem_ofPred_eq, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_add, eval_one, hv]
    exact gram_diag_poly l _
  have hu : U.eval I = z := by simp [U,lin,a,b]; ring_nf; simp [I_sq]; ring
  have hv : V.eval I = w := by simp [V,lin,a,b, map_ofNat]; ring_nf; simp [I_sq]; ring
  simpa only [eval_finsetSum, eval_mul, eval_C, eval_pow, eval_add, eval_one, hu, hv] using
    congrArg (eval I) e

private theorem gram_value (l i j : ℕ) (hi : i ≤ 2*l) (hj : j ≤ 2*l) :
    gram l i j = if i = j then
      (∫ q : SpinGroup, axial l q.val ∂spinHaar) * ((2*l).choose i : ℂ) else 0 := by
  let c := ∫ q : SpinGroup, axial l q.val ∂spinHaar
  have hz (w : ℂ) :
      ∑ i ∈ range (2*l+1), C (∑ j ∈ range (2*l+1), gram l i j*w^j) * X^i =
        C c * lin 1 w ^(2*l) := by
    apply Polynomial.funext
    intro z
    simpa only [eval_finsetSum, eval_mul, eval_pow, eval_C, eval_X, lin, eval_add, sum_mul,
      mul_right_comm _ (w^_) (z^_), mul_comm w z, c] using gram_poly l z w
  have h (w : ℂ) := congrArg (fun f : ℂ[X] => f.coeff i) (hz w)
  simp only [finsetSum_coeff, coeff_C_mul_X_pow, sum_ite_eq, mem_range, Nat.lt_succ_iff, hi,
    ite_true] at h
  simp only [coeff_C_mul, lin_coeff, one_pow, mul_one] at h
  have e : ∑ j ∈ range (2*l+1), C (gram l i j)*X^j = C (c*((2*l).choose i : ℂ))*X^i := by
    apply Polynomial.funext
    intro w
    simpa only [eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, mul_assoc] using h w
  simpa only [finsetSum_coeff, coeff_C_mul_X_pow, sum_ite_eq, mem_range, Nat.lt_succ_iff, hj,
    ite_true, @eq_comm _ j i, c] using congrArg (fun f : ℂ[X] => f.coeff j) e
/-- Conversion from polynomial coefficients to area-normalized magnetic components. -/
def componentScale (l : ℕ) (j : Fin (2*l+1)) : ℝ :=
  Real.sqrt (((2*l+1 : ℕ) : ℝ) / (4*Real.pi) *
    ((2*l).choose j : ℝ) / ((2*l).choose l : ℝ)) / ((2*l).choose j : ℝ)

private theorem harmonic_hopf (l : ℕ) (j : Fin (2*l+1)) (q : SpinGroup) :
    harmonic l j (hopf q) = (componentScale l j : ℂ) * band l j (qp q.val) := by
  have hj : 0 < (2*l).choose j := Nat.choose_pos (by omega)
  rw [← band_eq_of_bloch l j (by omega) (bloch_spinor (hopf q))]
  simp only [componentScale, harmonic, amplitude, band, Complex.ofReal_div]
  push_cast
  field_simp [show ((2*l).choose j : ℂ) ≠ 0 by exact_mod_cast hj.ne']

private def orbitalGram (l : ℕ) (i j : Fin (2*l+1)) : ℂ :=
  ∫ q, harmonic l i (hopf q) * conj (harmonic l j (hopf q)) ∂spinHaar

private theorem orbital_gram_value (l : ℕ) (i j : Fin (2*l+1)) :
    orbitalGram l i j = if i = j then
      (((2*l+1 : ℕ) : ℂ)/(4*Real.pi) / ((2*l).choose l : ℂ)) *
        (∫ q : SpinGroup, axial l q.val ∂spinHaar) else 0 := by
  have h (q : SpinGroup) :
      harmonic l i (hopf q) * conj (harmonic l j (hopf q)) =
        ((componentScale l i : ℂ)*componentScale l j) *
          (band l i (qp q.val)*conj (band l j (qp q.val))) := by
    rw [harmonic_hopf, harmonic_hopf, map_mul, conj_ofReal]; ring
  unfold orbitalGram
  simp_rw [h]
  rw [integral_const_mul, ← gram, gram_value l _ _ (by omega) (by omega)]
  split_ifs with he hj hj
  · subst j
    have hpos : 0 < (2*l).choose (i : ℕ) := Nat.choose_pos (by omega)
    have hsq : componentScale l i ^ 2 * ((2*l).choose i : ℝ) =
        ((2*l+1 : ℕ) : ℝ)/(4*Real.pi) / ((2*l).choose l : ℝ) := by
      rw [componentScale, div_pow, Real.sq_sqrt (by positivity)]
      field_simp
    have hc := congrArg Complex.ofReal hsq
    push_cast at hc ⊢
    linear_combination (∫ q : SpinGroup, axial l q.val ∂spinHaar)*hc
  · exact (hj (Fin.ext he)).elim
  · exact (he (congrArg Fin.val hj)).elim
  · ring

/-- Orthogonality and unit norm in the sphere's area measure. -/
theorem harmonic_orthonormal (l : ℕ) (i j : Fin (2*l+1)) :
    surfaceIntegral (fun u => harmonic l i u * conj (harmonic l j u)) =
      if i = j then 1 else 0 := by
  let d : ℂ := (((2*l+1 : ℕ) : ℂ)/(4*Real.pi) / ((2*l).choose l : ℂ)) *
        (∫ q : SpinGroup, axial l q.val ∂spinHaar)
  have trace : ∑ i : Fin (2*l+1), orbitalGram l i i =
      (((2*l+1 : ℕ) : ℝ)/(4*Real.pi) : ℝ) := by
    unfold orbitalGram
    rw [← integral_finsetSum _ (fun i _ => (continuous_mul_of i).integrable_of_hasCompactSupport
      (.of_compactSpace _))]
    have h (q : SpinGroup) : (∑ i : Fin (2*l+1), harmonic l i (hopf q) * conj (harmonic l i (hopf q)))
        = (((2*l+1 : ℕ) : ℝ)/(4*Real.pi) : ℝ) := by
      simp_rw [mul_conj, ← Complex.sq_norm]
      rw [← Complex.ofReal_sum, unsold]
      norm_cast
    simp_rw [h]
    simp
  have htrace : ((2*l+1 : ℕ) : ℂ)*d = (((2*l+1 : ℕ) : ℝ)/(4*Real.pi) : ℝ) := by
    simpa [orbital_gram_value, d] using trace
  have hd : (4*(Real.pi : ℂ))*d = 1 := by
    push_cast at htrace
    have hn : (2*(l : ℂ)+1) ≠ 0 := by exact_mod_cast (by positivity : 2*(l : ℝ)+1 ≠ 0)
    field_simp [show (Real.pi : ℂ) ≠ 0 by exact_mod_cast Real.pi_ne_zero] at htrace
    linear_combination (norm := ring) htrace
  change ((4 * Real.pi : ℝ) : ℂ) * orbitalGram l i j = _
  rw [orbital_gram_value]
  split_ifs
  · simpa only [Complex.ofReal_mul, Complex.ofReal_ofNat, d] using hd
  · simp
where
  continuous_mul_of (k : Fin (2*l+1)) :
      Continuous (fun q => harmonic l k (hopf q) * conj (harmonic l k (hopf q))) := by
    simp_rw [harmonic_hopf]
    have hk := band_continuous l k
    fun_prop
open Chemlib.QuantumChemistry.AngularMomentum
attribute [local instance 100] LieRing.ofAssociativeRing

/-- The lowering operator on binary forms of degree `2ℓ`, in one affine chart. -/
def lowerOp (l : ℕ) : Module.End ℂ ℂ[X] :=
  LinearMap.mulLeft ℂ (C (2*l : ℂ) * X) - LinearMap.mulLeft ℂ (X^2) * derivative

/-- The magnetic projection on binary forms. -/
def projection (l : ℕ) : Module.End ℂ ℂ[X] :=
  (l : ℂ) • 1 - LinearMap.mulLeft ℂ X * derivative

def orbitalX (l : ℕ) : Module.End ℂ ℂ[X] := (1/2 : ℂ) • (derivative + lowerOp l)
def orbitalY (l : ℕ) : Module.End ℂ ℂ[X] := (-I/2) • (derivative - lowerOp l)

private theorem ladder_ops (l : ℕ) :
    raising (orbitalX l) (orbitalY l) = derivative ∧ lowering (orbitalX l) (orbitalY l) = lowerOp l := by
  constructor <;> simp only [raising, lowering, orbitalX, orbitalY, smul_smul] <;>
    match_scalars <;> ring_nf <;> norm_num [I_sq]

private theorem cartesian_of_ladders {A : Type*} [Ring A] [Algebra ℂ A] (E F Z : A)
    (rel : ⁅E,F⁆ = (2 : ℂ) • Z ∧ ⁅Z,E⁆ = E ∧ ⁅F,Z⁆ = F) :
    Cartesian ((1/2 : ℂ) • (E+F)) ((-I/2) • (E-F)) Z := by
  obtain ⟨hef, hze, hfz⟩ := rel
  have hfe : ⁅F,E⁆ = -((2 : ℂ) • Z) := by rw [← hef, lie_skew]
  have hez : ⁅E,Z⁆ = -E := by simpa only [hze] using (lie_skew E Z).symm
  have hzf : ⁅Z,F⁆ = -F := by simpa only [hfz] using (lie_skew Z F).symm
  constructor <;>
    simp only [smul_lie, lie_smul, lie_add, lie_sub, add_lie, sub_lie, lie_self, hef, hze,
      hfz, hfe, hez, hzf, smul_smul] <;>
    match_scalars <;> ring_nf <;> norm_num [I_sq]

/-- The differential spin representation obeys the upstream Cartesian commutators. -/
theorem orbital_cartesian (l : ℕ) : Cartesian (orbitalX l) (orbitalY l) (projection l) := by
  let E : Module.End ℂ ℂ[X] := derivative
  let F := lowerOp l
  let Z := projection l
  have rel : ⁅E,F⁆ = (2 : ℂ) • Z ∧ ⁅Z,E⁆ = E ∧ ⁅F,Z⁆ = F := by
    refine ⟨?_, ?_, ?_⟩ <;> apply LinearMap.ext <;> intro p
    all_goals
      simp only [E, F, Z, Ring.lie_def, projection, lowerOp, mul_apply_eq_comp, LinearMap.sub_apply,
        LinearMap.smul_apply, one_apply_eq_self, LinearMap.mulLeft_apply, smul_eq_C_mul,
        map_sub, derivative_mul, derivative_natCast, derivative_ofNat, derivative_X, derivative_X_pow, C_mul, C_ofNat,
        C_eq_natCast, Nat.cast_ofNat, Nat.reduceSub, pow_one, zero_mul, mul_zero, mul_one,
        one_mul, zero_add, add_zero]
      ring
  exact cartesian_of_ladders E F Z rel

private theorem lower_monomial (l k : ℕ) : lowerOp l (X^k) =
    (2*(l : ℂ)-k) • (X^(k+1) : ℂ[X]) := by
  simp only [lowerOp, LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.mulLeft_apply,
    derivative_X_pow, smul_eq_C_mul, C_sub, C_mul, C_ofNat, C_eq_natCast]
  cases k with
  | zero => simp
  | succ k => simp only [Nat.add_one_sub_one, pow_succ, Nat.cast_succ]; ring

private theorem monomial_rung (l j : ℕ) (hj : j ≤ 2*l) :
    rung (lowering (orbitalX l) (orbitalY l)) 1 j =
      ((2*l).descFactorial j : ℂ) • (X^j : ℂ[X]) := by
  rw [(ladder_ops l).2]
  induction j with
  | zero => simp [rung]
  | succ j ih =>
    rw [rung, ih (by omega), map_smul, lower_monomial, smul_smul, Nat.descFactorial_succ,
      Nat.cast_mul, Nat.cast_sub (by omega)]
    push_cast
    ring_nf

/-- The middle-weight component after a spin frame acts on a binary form. -/
def zonalComponent (l : ℕ) (u : Direction) (f : ℂ[X]) : ℂ :=
  ∑ j ∈ range (2*l+1), f.coeff j * amplitude l j (spinor u)

/-- The spherical functions are the middle matrix coefficients of precisely the
magnetic eigenvectors of the spin-`ℓ` multiplet. The Casimir value is obtained
by lowering the highest vector with the upstream angular momentum theorem. -/
theorem harmonic_multiplet (l : ℕ) (j : Fin (2*l+1)) :
    projection l (X^(j : ℕ)) = ((l : ℂ)-j) • (X^(j : ℕ) : ℂ[X]) ∧
    casimir (orbitalX l) (orbitalY l) (projection l) (X^(j : ℕ)) =
      ((l : ℂ)*(l+1)) • (X^(j : ℕ) : ℂ[X]) ∧
    ∀ u : Direction, harmonic l j u =
      (Real.sqrt (((2*l+1 : ℕ) : ℝ)/(4*Real.pi) *
        ((2*l).choose j : ℝ) / ((2*l).choose l : ℝ)) : ℝ) *
      zonalComponent l u (X^(j : ℕ)) := by
  have hv : projection l 1 = (l : ℂ) • (1 : ℂ[X]) := by simp [projection]
  have ht : raising (orbitalX l) (orbitalY l) 1 = 0 := by rw [(ladder_ops l).1]; simp
  have hj : (j : ℕ) ≤ 2*l := by omega
  have hn : (((2*l).descFactorial j : ℕ) : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.descFactorial_pos.mpr hj).ne'
  have hz := descendant_weight (orbital_cartesian l) hv (j : ℕ)
  have hc := casimir_descendant (orbital_cartesian l) hv ht (j : ℕ)
  rw [monomial_rung l j hj, map_smul, smul_comm] at hz hc
  refine ⟨?_, ?_, ?_⟩
  · exact (smul_right_injective _ hn) hz
  · exact (smul_right_injective _ hn) hc
  · intro u
    simp [harmonic, zonalComponent, coeff_X_pow, ite_mul, sum_ite_eq', j.isLt, amplitude]
/-- The degree of the normalized Rodrigues polynomial. -/
theorem legendre_natDegree (l : ℕ) : (legendre l).natDegree = l := by
  let p := ((X^2-1 : ℝ[X])^l)
  have hp : p.natDegree = l+l := by
    rw [show p = (X^2 - C (1 : ℝ))^l by simp [p], natDegree_pow, natDegree_X_pow_sub_C]
    omega
  have hmon : p.Monic := (monic_X_pow_sub_one (by decide : 2 ≠ 0)).pow l
  have e := legendre_rodrigues l
  have en : (derivative^[l] p).natDegree = (legendre l).natDegree := by
    rw [← show 2^l * (l.factorial : ℝ[X]) * legendre l = derivative^[l] p from e,
      show (2^l * (l.factorial : ℝ[X])) = C ((2 : ℝ)^l * l.factorial) by simp [C_ofNat],
      natDegree_C_mul (by positivity)]
  rw [← en]
  apply le_antisymm
  · simpa [hp] using natDegree_iterate_derivative p l
  · apply le_natDegree_of_ne_zero
    rw [coeff_iterate_derivative, ← hp, hmon.coeff_natDegree, hp, nsmul_eq_mul, mul_one]
    exact_mod_cast (Nat.descFactorial_pos.mpr (by omega : l ≤ l+l)).ne'

/-- Coefficients in the auxiliary variable index the magnetic components.
The three coefficients of this linear form constitute a complex null vector. -/
private def weights : Fin 3 → ℂ[X] :=
  ![C (1/2) * (1-X^2), C (I/2) * (1+X^2), X]

private def spatialForm : MvPolynomial (Fin 3) ℂ[X] :=
  ∑ i : Fin 3, MvPolynomial.C (weights i) * MvPolynomial.X i

/-- The generating polynomial of the regular solid harmonics in Cartesian coordinates. -/
def solidGenerator (l : ℕ) : MvPolynomial (Fin 3) ℂ[X] := spatialForm^l

theorem solid_homogeneous (l : ℕ) : (solidGenerator l).IsHomogeneous l := by
  have h : spatialForm.IsHomogeneous 1 :=
    MvPolynomial.IsHomogeneous.sum _ _ _ (fun i _ => MvPolynomial.isHomogeneous_C_mul_X ..)
  simpa only [solidGenerator, one_mul] using h.pow l

theorem solid_harmonic (l : ℕ) :
    ∑ i : Fin 3, MvPolynomial.pderiv i (MvPolynomial.pderiv i (solidGenerator l)) = 0 := by
  have dh (i : Fin 3) : MvPolynomial.pderiv i spatialForm = MvPolynomial.C (weights i) := by
    simp [spatialForm, MvPolynomial.pderiv_X, Pi.single_apply]
  have null : ∑ i : Fin 3, weights i ^ 2 = 0 := by
    apply Polynomial.funext
    intro z
    simp [Fin.sum_univ_three, weights]
    ring_nf
    simp [I_sq]
  have d2 (i : Fin 3) : MvPolynomial.pderiv i (MvPolynomial.pderiv i (solidGenerator l)) =
      ((l : MvPolynomial (Fin 3) ℂ[X]) * ((l-1 : ℕ) : MvPolynomial (Fin 3) ℂ[X]) * spatialForm^((l-1)-1)) *
        MvPolynomial.C (weights i ^ 2) := by
    simp only [solidGenerator, MvPolynomial.pderiv_pow, dh, MvPolynomial.pderiv_mul,
      MvPolynomial.pderiv_C, map_pow]
    simp
    ring
  simp_rw [d2]
  rw [← mul_sum, ← map_sum, null, map_zero, mul_zero]

/-- Restricting the Cartesian solid harmonic to the unit sphere gives the
same normalized function as the spin-frame definition. -/
theorem harmonic_from_solid (l : ℕ) (j : Fin (2*l+1)) (u : Direction) :
    harmonic l j u = (componentScale l j : ℂ) * ((2*l).choose l : ℂ) *
      (MvPolynomial.eval (fun i => C (u.val i : ℂ)) (solidGenerator l)).coeff j := by
  let p := spinor u
  obtain ⟨h1,h2⟩ := bloch_components p
  rw [show Chemlib.QuantumChemistry.SpinHalf.blochVector p = u.val from bloch_spinor u] at h1 h2
  have h3 := congrArg (starRingEnd ℂ) h1
  simp only [map_mul, map_add, map_div₀, conj_conj, conj_ofReal, conj_I, map_ofNat] at h3
  have hf : MvPolynomial.eval (fun i => C (u.val i : ℂ)) spatialForm =
      (C (p 0) * X + C (p 1)) * (C (-conj (p 1)) * X + C (conj (p 0))) := by
    rw [frame_product, h1, h2, h3]
    apply Polynomial.funext
    intro z
    simp [spatialForm, Fin.sum_univ_three, weights]
    ring
  have gen := generating l p
  rw [← hf] at gen
  have hj := j.isLt
  have h := congrArg (fun f : ℂ[X] => f.coeff j) gen
  simp only [finsetSum_coeff, coeff_C_mul_X_pow, sum_ite_eq, mem_range, hj, ite_true] at h
  simp only [solidGenerator, MvPolynomial.eval_pow]
  rw [mul_assoc, ← coeff_C_mul, ← h]
  have hn : (((2*l).choose j : ℕ) : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (by omega : (j : ℕ) ≤ 2*l)).ne'
  simp only [componentScale, band, harmonic, amplitude, Complex.ofReal_div, Complex.ofReal_natCast, p]
  field_simp [hn]

end
end FormalChem.QuantumChemistry.AdditionTheorem
