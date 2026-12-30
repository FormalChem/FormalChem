module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# One-dimensional tight-binding bands

## Physical Scope

The chain has one orbital per site, real nearest-neighbor hopping, and no
interactions or spin–orbit coupling. In the monatomic chain the lattice
constant is positive and the hopping is nonzero. The theorems below formalize
the prescribed dispersion `disp` and its first two wave-vector derivatives
`dispDeriv` (`E′`) and `dispCurv` (`E″`); physically these correspond to `ħ`
times the group velocity and `ħ²` divided by the effective mass wherever the
curvature is nonzero (neither `ħ` nor an effective-mass symbol is formalized).

The SSH chain has two sites per unit cell of length `a` and alternating real
hoppings `t1` and `t2`. The direct gap compares the two energies at the same
wave vector. Dimerization is prescribed independently of lattice energetics.

## SSH spectrum

The squared branch energy is nonnegative for all real hopping amplitudes.
Its lower bound in terms of the hopping magnitudes also handles opposite signs.
- Quantities use the units and types declared by this module.
- Positivity and regularity hypotheses mark its admissible regime.
- Equations follow the stated coordinates and constitutive conventions.
- Results cover the finite or asymptotic regime in their hypotheses.
- Behavior outside those hypotheses is not inferred by these results.
-/

@[expose] public section

namespace FormalChem.MaterialsAndSolidState.BandTheory

noncomputable section

/-- Monatomic tight-binding dispersion. -/
def disp (ε0 t a : ℝ) (k : ℝ) : ℝ := ε0 - 2 * t * Real.cos (k * a)

/-- Dispersion slope, equal to ħ times the group velocity. -/
def dispDeriv (t a : ℝ) (k : ℝ) : ℝ := 2 * t * a * Real.sin (k * a)

/-- Band curvature with respect to the wave vector. -/
def dispCurv (t a : ℝ) (k : ℝ) : ℝ := 2 * t * a ^ 2 * Real.cos (k * a)

/-- Squared energy of either SSH branch, measured from the common on-site energy. -/
def sshBranchSq (t1 t2 a : ℝ) (k : ℝ) : ℝ :=
  t1 ^ 2 + t2 ^ 2 + 2 * t1 * t2 * Real.cos (k * a)

/-- Direct gap between the two SSH branches. -/
def sshGap (t1 t2 a : ℝ) (k : ℝ) : ℝ := 2 * Real.sqrt (sshBranchSq t1 t2 a k)

/-- The reciprocal lattice vector is a period of the band. -/
theorem disp_periodic (ε0 t a : ℝ) (ha : a ≠ 0) (k : ℝ) :
    disp ε0 t a (k + 2 * Real.pi / a) = disp ε0 t a k := by
  simp [disp, add_mul, div_mul_cancel₀ _ ha, Real.cos_add_two_pi]

/-- Reversing momentum preserves the band energy. -/
theorem disp_even (ε0 t a : ℝ) (k : ℝ) : disp ε0 t a (-k) = disp ε0 t a k := by
  simp [disp]

/-- The band slope differentiates the dispersion. -/
theorem dispDeriv_hasDerivAt (ε0 t a : ℝ) (k : ℝ) :
    HasDerivAt (disp ε0 t a) (dispDeriv t a k) k := by
  have hphase := (hasDerivAt_id k).mul_const a
  apply ((hphase.cos.const_mul (2 * t)).const_sub ε0).congr_deriv
  dsimp [dispDeriv]
  ring

/-- The curvature differentiates the band slope. -/
theorem dispCurv_hasDerivAt (t a : ℝ) (k : ℝ) :
    HasDerivAt (dispDeriv t a) (dispCurv t a k) k := by
  have hphase := (hasDerivAt_id k).mul_const a
  apply (hphase.sin.const_mul (2 * t * a)).congr_deriv
  dsimp [dispCurv]
  ring

/-- The second derivative equals the band curvature. -/
theorem disp_second_deriv (ε0 t a : ℝ) (k : ℝ) :
    HasDerivAt (deriv (disp ε0 t a)) (dispCurv t a k) k := by
  have h : deriv (disp ε0 t a) = dispDeriv t a :=
    funext fun x => (dispDeriv_hasDerivAt ε0 t a x).deriv
  rw [h]
  exact dispCurv_hasDerivAt t a k

/-- Group velocity vanishes at the zone center. -/
theorem groupVel_zero_center (t a : ℝ) : dispDeriv t a 0 = 0 := by
  simp [dispDeriv]

/-- Group velocity vanishes at the zone boundary. -/
theorem groupVel_zero_boundary (t a : ℝ) (ha : a ≠ 0) :
    dispDeriv t a (Real.pi / a) = 0 := by
  simp [dispDeriv, div_mul_cancel₀ _ ha]

/-- The band bottom has positive curvature. -/
theorem curv_bottom_pos (t a : ℝ) (ht : 0 < t) (ha : a ≠ 0) : 0 < dispCurv t a 0 := by
  simpa [dispCurv] using mul_pos (mul_pos zero_lt_two ht) (sq_pos_of_ne_zero ha)

/-- The band top has negative curvature. -/
theorem curv_top_neg (t a : ℝ) (ht : 0 < t) (ha : a ≠ 0) :
    dispCurv t a (Real.pi / a) < 0 := by
  simpa [dispCurv, div_mul_cancel₀ _ ha] using curv_bottom_pos t a ht ha

/-- Inflection points occur at zeros of the phase cosine. -/
theorem curv_eq_zero_iff (t a : ℝ) (ht : t ≠ 0) (ha : a ≠ 0) (k : ℝ) :
    dispCurv t a k = 0 ↔ Real.cos (k * a) = 0 := by
  simp [dispCurv, ht, ha]

private theorem sshBranchSq_lower_bound (t1 t2 a k : ℝ) :
    (|t1| - |t2|) ^ 2 ≤ sshBranchSq t1 t2 a k := by
  have h : |t1 * t2 * Real.cos (k * a)| ≤ |t1| * |t2| := by
    rw [abs_mul, abs_mul]
    exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)
  have hcross := (abs_le.mp h).1
  unfold sshBranchSq
  nlinarith only [hcross, sq_abs t1, sq_abs t2]

/-- The squared SSH branch energy is nonnegative. -/
theorem sshBranchSq_nonneg (t1 t2 a k : ℝ) : 0 ≤ sshBranchSq t1 t2 a k :=
  (sq_nonneg _).trans (sshBranchSq_lower_bound t1 t2 a k)

/-- Hopping magnitudes bound the direct gap from below. -/
theorem sshGap_ge (t1 t2 a k : ℝ) : 2 * |(|t1| - |t2|)| ≤ sshGap t1 t2 a k := by
  simpa [sshGap, Real.sqrt_sq_eq_abs] using
    mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (sshBranchSq_lower_bound t1 t2 a k)) zero_le_two

/-- The zone boundary realizes the minimum gap for like signs. -/
theorem ssh_gap_global (t1 t2 a : ℝ) (ht1 : 0 < t1) (ht2 : 0 < t2) (ha : 0 < a) :
    sshGap t1 t2 a (Real.pi / a) = 2 * |t1 - t2| ∧
      ∀ k : ℝ, 2 * |t1 - t2| ≤ sshGap t1 t2 a k := by
  constructor
  · have hb : sshBranchSq t1 t2 a (Real.pi / a) = (t1 - t2) ^ 2 := by
      simp only [sshBranchSq, div_mul_cancel₀ _ ha.ne', Real.cos_pi]
      ring
    rw [sshGap, hb, Real.sqrt_sq_eq_abs]
  · intro k
    simpa [abs_of_pos ht1, abs_of_pos ht2] using sshGap_ge t1 t2 a k

/-- The zone center realizes the minimum gap for opposite signs. -/
theorem ssh_gap_opposite_sign (t1 t2 a : ℝ) (hopp : t1 * t2 < 0) :
    sshGap t1 t2 a 0 = 2 * |(|t1| - |t2|)| ∧
      ∀ k : ℝ, 2 * |(|t1| - |t2|)| ≤ sshGap t1 t2 a k := by
  refine ⟨?_, sshGap_ge t1 t2 a⟩
  have hprod : |t1| * |t2| = -(t1 * t2) := by rw [← abs_mul, abs_of_neg hopp]
  have hc : sshBranchSq t1 t2 a 0 = (|t1| - |t2|) ^ 2 := by
    simp only [sshBranchSq, zero_mul, Real.cos_zero, mul_one]
    nlinarith only [hprod, sq_abs t1, sq_abs t2]
  rw [sshGap, hc, Real.sqrt_sq_eq_abs]

/-- Unequal hopping magnitudes open a gap. -/
theorem peierls_gap (t1 t2 a : ℝ) (ht : |t1| ≠ |t2|) (k : ℝ) : 0 < sshGap t1 t2 a k :=
  (mul_pos zero_lt_two (abs_pos.mpr (sub_ne_zero.mpr ht))).trans_le (sshGap_ge t1 t2 a k)

/-- Gap closure requires equal hoppings and a phase cosine of minus one. -/
theorem sshGap_zero_iff (t1 t2 a : ℝ) (ha : a ≠ 0) (ht1 : 0 < t1) (ht2 : 0 < t2) (k : ℝ) :
    sshGap t1 t2 a k = 0 ↔ t1 = t2 ∧ Real.cos (k * a) = -1 := by
  have _ := ha -- The lattice is nondegenerate; the criterion only uses the phase k * a.
  constructor
  · intro hgap
    have ht : t1 = t2 := by
      by_contra hne
      have h := peierls_gap t1 t2 a (by simpa [abs_of_pos ht1, abs_of_pos ht2] using hne) k
      exact h.ne' hgap
    subst t2
    have hs : sshBranchSq t1 t1 a k = 0 := by
      simpa [sshGap, Real.sqrt_eq_zero (sshBranchSq_nonneg t1 t1 a k)] using hgap
    have hf : (2 * t1 ^ 2) * (Real.cos (k * a) + 1) = 0 := by
      calc
        _ = sshBranchSq t1 t1 a k := by unfold sshBranchSq; ring
        _ = 0 := hs
    have hc := (mul_eq_zero.mp hf).resolve_left (by positivity)
    exact ⟨rfl, by linarith⟩
  · rintro ⟨rfl, hc⟩
    have hs : sshBranchSq t1 t1 a k = 0 := by rw [sshBranchSq, hc]; ring
    simp [sshGap, hs]

/-! ## Real-space lattice operators and their Bloch states -/

open scoped ComplexConjugate

/-- Nearest-neighbor Hamiltonian on the infinite monatomic chain. -/
def tbHamiltonian (ε0 t : ℝ) (ψ : ℤ → ℂ) (n : ℤ) : ℂ :=
  (ε0 : ℂ) * ψ n - (t : ℂ) * (ψ (n + 1) + ψ (n - 1))

/-- Plane wave evaluated at lattice sites of spacing `a`. -/
def blochWave (a k : ℝ) (n : ℤ) : ℂ :=
  Complex.exp (Complex.I * ((k * (n : ℝ) * a : ℝ) : ℂ))

private theorem blochWave_next (a k : ℝ) (n : ℤ) :
    blochWave a k (n + 1) = blochWave a k n * Complex.exp (Complex.I * ↑(k * a)) := by
  unfold blochWave
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem blochWave_prev (a k : ℝ) (n : ℤ) :
    blochWave a k (n - 1) = blochWave a k n * Complex.exp (-Complex.I * ↑(k * a)) := by
  unfold blochWave
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- The Bloch wave has the tight-binding dispersion as eigenvalue. -/
theorem tbHamiltonian_bloch_eigenstate (ε0 t a k : ℝ) (n : ℤ) :
    tbHamiltonian ε0 t (blochWave a k) n = (disp ε0 t a k : ℂ) * blochWave a k n := by
  rw [tbHamiltonian, blochWave_next, blochWave_prev, disp, mul_comm Complex.I,
    neg_mul, mul_comm Complex.I, ← neg_mul]
  push_cast
  rw [Complex.cos]
  ring

/-- Intercell hopping connects B in cell `n - 1` to A in cell `n`. -/
def sshHamiltonian (t1 t2 : ℝ) (ψ : ℤ → ℂ × ℂ) (n : ℤ) : ℂ × ℂ :=
  ((t1 : ℂ) * (ψ n).2 + (t2 : ℂ) * (ψ (n - 1)).2,
   (t1 : ℂ) * (ψ n).1 + (t2 : ℂ) * (ψ (n + 1)).1)

/-- Upper off-diagonal entry in the Bloch representation. -/
def sshCoupling (t1 t2 a k : ℝ) : ℂ :=
  (t1 : ℂ) + (t2 : ℂ) * Complex.exp (-Complex.I * ((k * a : ℝ) : ℂ))

/-- The squared coupling modulus gives the squared branch energy. -/
theorem sshCoupling_normSq_eq (t1 t2 a k : ℝ) :
    Complex.normSq (sshCoupling t1 t2 a k) = sshBranchSq t1 t2 a k := by
  rw [sshCoupling, Complex.normSq_add, Complex.normSq_mul, Complex.normSq_ofReal,
    Complex.normSq_ofReal, Complex.normSq_eq_norm_sq, Complex.norm_exp, sshBranchSq]
  simp [Complex.mul_re, Complex.exp_re]
  ring

private theorem sshHamiltonian_bloch (t1 t2 a k : ℝ) (u v : ℂ) :
    sshHamiltonian t1 t2 (fun n => (u * blochWave a k n, v * blochWave a k n)) =
      fun n => (sshCoupling t1 t2 a k * v * blochWave a k n,
        conj (sshCoupling t1 t2 a k) * u * blochWave a k n) := by
  funext n
  simp only [sshHamiltonian, blochWave_prev, blochWave_next, sshCoupling, map_add,
    map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_neg, Complex.conj_I, neg_neg]
  exact Prod.ext (by dsimp; ring) (by dsimp; ring)

/-- The squared lattice operator acts by the same scalar on both sublattices. -/
theorem sshHamiltonian_bloch_sq (t1 t2 a k : ℝ) (u v : ℂ) (n : ℤ) :
    let ψ := fun j => (u * blochWave a k j, v * blochWave a k j)
    sshHamiltonian t1 t2 (sshHamiltonian t1 t2 ψ) n =
      ((sshBranchSq t1 t2 a k : ℂ) * (ψ n).1, (sshBranchSq t1 t2 a k : ℂ) * (ψ n).2) := by
  dsimp only
  rw [sshHamiltonian_bloch, sshHamiltonian_bloch, ← sshCoupling_normSq_eq, ← Complex.mul_conj]
  exact Prod.ext (by dsimp; ring) (by dsimp; ring)

/-- Both signed branches have amplitudes `(d, E)`. At a band touching this
particular pair vanishes and the Bloch operator is zero on both sublattices. -/
theorem sshHamiltonian_bloch_eigenstates (t1 t2 a k s : ℝ) (hs : s = -1 ∨ s = 1) (n : ℤ) :
    let e : ℂ := ↑(s * Real.sqrt (sshBranchSq t1 t2 a k))
    let ψ := fun j => (sshCoupling t1 t2 a k * blochWave a k j, e * blochWave a k j)
    sshHamiltonian t1 t2 ψ n = e • ψ n := by
  intro e ψ
  have he : e ^ 2 = (sshBranchSq t1 t2 a k : ℂ) := by
    unfold e
    rw [← Complex.ofReal_pow, mul_pow, Real.sq_sqrt (sshBranchSq_nonneg _ _ _ _)]
    rcases hs with rfl | rfl <;> simp
  unfold ψ
  rw [sshHamiltonian_bloch]
  apply Prod.ext
  · change _ * e * _ = e * (_ * _)
    ring
  · change conj _ * _ * _ = e * (e * _)
    rw [← mul_assoc, ← sq, he, ← sshCoupling_normSq_eq, ← Complex.mul_conj, mul_comm (conj _)]

/-- The direct gap is the difference of two Bloch eigenvalues. Even when they
coincide, a nonzero state exists by taking a single sublattice. -/
theorem sshGap_bloch_eigenvalues (t1 t2 a k : ℝ) :
    let E := Real.sqrt (sshBranchSq t1 t2 a k)
    let isBranch := fun e : ℝ => ∃ u v : ℂ,
      let ψ := fun n => (u * blochWave a k n, v * blochWave a k n)
      ψ 0 ≠ 0 ∧ ∀ n, sshHamiltonian t1 t2 ψ n = (e : ℂ) • ψ n
    isBranch E ∧ isBranch (-E) ∧ sshGap t1 t2 a k = E - (-E) := by
  intro E isBranch
  have branch (s : ℝ) (hs : s = -1 ∨ s = 1) : isBranch (s * E) := by
    by_cases hd : sshCoupling t1 t2 a k = 0
    · have hE : E = 0 := by simp [E, ← sshCoupling_normSq_eq, hd]
      refine ⟨1, 0, ?_, fun n => ?_⟩
      · simp [blochWave]
      · rw [sshHamiltonian_bloch]
        simp [hd, hE]
    · refine ⟨sshCoupling t1 t2 a k, ↑(s * E), ?_, sshHamiltonian_bloch_eigenstates t1 t2 a k s hs⟩
      simp [blochWave, hd]
  exact ⟨by simpa only [one_mul] using branch 1 (.inr rfl),
    by simpa only [neg_one_mul] using branch (-1) (.inl rfl),
    by unfold sshGap E; ring⟩

end

end FormalChem.MaterialsAndSolidState.BandTheory
