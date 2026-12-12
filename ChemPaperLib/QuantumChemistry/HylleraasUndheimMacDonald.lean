import ChemPaperLib.QuantumChemistry.PerturbationSeries
import ChemPaperLib.Foundations.CourantFischer

/-!
# Hylleraas–Undheim–MacDonald interlacing

In a finite real or complex basis, the Hamiltonian is Hermitian. An orthonormal
trial frame has columns spanning the trial space. In that frame the Ritz matrix
is the compression of the Hamiltonian. With arbitrary independent trial columns
the overlap matrix instead enters the generalized eigenvalue equation.

`stage2_catalog_fix` (CAT-QC-008, KT2): in increasing spectral order each Ritz
energy decreases or stays equal when the trial space grows. The exact energy
is a lower bound. For a one-dimensional enlargement the old energy lies between two
consecutive new energies.

References: Hylleraas and Undheim (1930), Z. Phys. 65, 759–772;
MacDonald (1933), Phys. Rev. 43, 830–833.
-/

noncomputable section

namespace ChemPaperLib.QuantumChemistry.HylleraasUndheimMacDonald

open Matrix Module WithLp
open ChemPaperLib.Foundations.CourantFischer
open scoped InnerProductSpace ComplexOrder

variable {K n m l : Type*} [RCLike K] [Fintype n] [DecidableEq n]
  [Fintype m] [DecidableEq m] [Fintype l] [DecidableEq l]

/-- Columns synthesizing a trial vector from orthonormal coordinates. -/
structure TrialFrame (K n m : Type*) [RCLike K] [Fintype n] [DecidableEq m] where
  columns : Matrix n m K
  orthonormal : columnsᴴ * columns = 1

variable (P : TrialFrame K n m) (Q : TrialFrame K n l)

/-- The trial subspace in ambient coordinates. -/
def trialSpace := LinearMap.range P.columns.mulVecLin

/-- Matrix of the projected Hamiltonian in the trial frame. -/
def projectedHamiltonian (A : Matrix n n K) := P.columnsᴴ * A * P.columns

variable {A : Matrix n n K} (hA : A.IsHermitian)

/-- Ritz energies, indexed from the bottom of the spectrum. -/
def ritzEnergy (k : Fin (Fintype.card m)) : ℝ :=
  ascendingEigenvalue (isHermitian_conjTranspose_mul_mul P.columns hA) k

omit [DecidableEq n] in
private theorem frameRank : P.columns.rank = Fintype.card m := by
  apply le_antisymm P.columns.rank_le_card_width
  simpa only [P.orthonormal, rank_one] using rank_mul_le_right P.columnsᴴ P.columns

include P in
omit [DecidableEq n] in
private theorem frameDim : Fintype.card m ≤ Fintype.card n :=
  (frameRank P).symm.le.trans P.columns.rank_le_card_height

omit [DecidableEq n] in
/-- Reconstructing the Ritz action gives the orthogonally projected ambient action. -/
theorem projected_action (c : m → K) :
    P.columns *ᵥ (projectedHamiltonian P A *ᵥ c) =
      (P.columns * P.columnsᴴ) *ᵥ (A *ᵥ (P.columns *ᵥ c)) := by
  simp only [projectedHamiltonian, ← mulVec_mulVec]

/-- Every trial energy is an upper bound for the exact energy at the same index. -/
theorem exact_le_ritz (k : Fin (Fintype.card m)) :
    ascendingEigenvalue hA ⟨k, k.isLt.trans_le (frameDim P)⟩ ≤ ritzEnergy P hA k := by
  have hd := frameDim P
  exact (compression_interlacing hA P.columns P.orthonormal
    (d := Fintype.card n - Fintype.card m) (by omega) k).1

omit [DecidableEq n] in
private theorem nestedFactor (h : trialSpace P ≤ trialSpace Q) :
    Q.columns * (Q.columnsᴴ * P.columns) = P.columns := by
  apply ext_of_mulVec_single
  intro i
  obtain ⟨y, hy⟩ := h (LinearMap.mem_range_self P.columns.mulVecLin (Pi.single i 1))
  change Q.columns *ᵥ y = P.columns *ᵥ Pi.single i 1 at hy
  rw [← mulVec_mulVec, ← mulVec_mulVec, ← hy, mulVec_mulVec y, Q.orthonormal, one_mulVec]

omit [DecidableEq n] in
private theorem nestedDim (h : trialSpace P ≤ trialSpace Q) : Fintype.card m ≤ Fintype.card l := by
  rw [← frameRank P, ← frameRank Q]
  exact Submodule.finrank_mono h

omit [DecidableEq n] in
/-- Interlacing for nested frames in arbitrary coordinates and any codimension. -/
theorem nested_interlacing (h : trialSpace P ≤ trialSpace Q) {d : ℕ}
    (hd : Fintype.card l = Fintype.card m + d) (k : Fin (Fintype.card m)) :
    ritzEnergy Q hA ⟨k, by omega⟩ ≤ ritzEnergy P hA k ∧
      ritzEnergy P hA k ≤ ritzEnergy Q hA ⟨k.val + d, by omega⟩ := by
  let T := Q.columnsᴴ * P.columns
  have hf : Q.columns * T = P.columns := nestedFactor P Q h
  have hf' : Tᴴ * Q.columnsᴴ = P.columnsᴴ := by
    simpa only [conjTranspose_mul] using congrArg conjTranspose hf
  have ht : Tᴴ * T = 1 := calc
    Tᴴ * T = Tᴴ * (Q.columnsᴴ * Q.columns) * T := by rw [Q.orthonormal, Matrix.mul_one]
    _ = (Tᴴ * Q.columnsᴴ) * (Q.columns * T) := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hf, hf', P.orthonormal]
  have hc : Tᴴ * (Q.columnsᴴ * A * Q.columns) * T = P.columnsᴴ * A * P.columns := calc
    _ = (Tᴴ * Q.columnsᴴ) * A * (Q.columns * T) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hf, hf']
  simpa only [ritzEnergy, hc] using compression_interlacing
    (isHermitian_conjTranspose_mul_mul Q.columns hA) T ht hd k

omit [DecidableEq n] in
/-- Each successive Ritz approximation descends under trial-space inclusion. -/
theorem ritz_monotone (h : trialSpace P ≤ trialSpace Q) (k : Fin (Fintype.card m)) :
    ritzEnergy Q hA ⟨k, k.isLt.trans_le (nestedDim P Q h)⟩ ≤ ritzEnergy P hA k := by
  have hl := nestedDim P Q h
  exact (nested_interlacing P Q hA h (d := Fintype.card l - Fintype.card m) (by omega) k).1

omit [DecidableEq n] in
/-- For a one-dimensional enlargement the bracketing levels are neighbors. -/
theorem hum_interlacing (h : trialSpace P ≤ trialSpace Q)
    (hd : Fintype.card l = Fintype.card m + 1) (k : Fin (Fintype.card m)) :
    ritzEnergy Q hA ⟨k, by omega⟩ ≤ ritzEnergy P hA k ∧
      ritzEnergy P hA k ≤ ritzEnergy Q hA ⟨k.val + 1, by omega⟩ :=
  nested_interlacing P Q hA h hd k

/-- A frame spanning the whole space gives exact energies in every basis. -/
theorem ritz_eq_exact_of_top (h : trialSpace P = ⊤) (k : Fin (Fintype.card m)) :
    ritzEnergy P hA k = ascendingEigenvalue hA ⟨k, k.isLt.trans_le (frameDim P)⟩ := by
  have hd : Fintype.card n = Fintype.card m := by
    rw [← frameRank P]
    change _ = finrank K (trialSpace P)
    rw [h, finrank_top, finrank_pi]
  have hi := compression_interlacing hA P.columns P.orthonormal (d := 0) (by omega) k
  exact le_antisymm hi.2 hi.1

/-- The bounds apply to the perturbation-series Hamiltonian at real coupling. -/
theorem perturbation_ritz_bound {s : ℕ} (M : PerturbationSeries.ModelAssumptions s)
    (t : ℝ) (P : TrialFrame ℂ (Option (Fin s)) m) (k : Fin (Fintype.card m)) :
    let H := M.unperturbedMatrix + (t : ℂ) • M.perturbation
    ∃ hH : H.IsHermitian,
      ascendingEigenvalue hH ⟨k, k.isLt.trans_le (frameDim P)⟩ ≤ ritzEnergy P hH k := by
  have ht : ((t : ℂ) • M.perturbation).IsHermitian := by
    simp [Matrix.IsHermitian, M.perturbation_hermitian.eq, conjTranspose_smul]
  exact ⟨M.unperturbed_hermitian.add ht, exact_le_ritz P _ k⟩

omit [DecidableEq m] in
/-- Independent columns in an arbitrary trial basis give a positive overlap matrix. -/
theorem overlap_posDef (B : Matrix n m K) (hB : Function.Injective B.mulVec) :
    (Bᴴ * B).PosDef := by
  simpa using (Matrix.PosDef.one : (1 : Matrix n n K).PosDef).conjTranspose_mul_mul_same hB

local notation "V" => EuclideanSpace K m

private def form (H : Matrix m m K) (c : V) := RCLike.re (inner K (H.toEuclideanLin c) c)

/-- Generalized Rayleigh quotient in coordinates with overlap matrix S. -/
def generalizedRayleigh (H S : Matrix m m K) (c : V) := form H c / form S c

private theorem pullback_form (B : Matrix n m K) (A : Matrix n n K) (c : V) :
    form (Bᴴ * A * B) c = form A (B.toEuclideanLin c) := by
  unfold form
  change RCLike.re (inner K (Matrix.toLpLin 2 2 (Bᴴ * A * B) c) c) = _
  rw [Matrix.toLpLin_mul_same, Matrix.toLpLin_mul_same]
  change RCLike.re (inner K (Bᴴ.toEuclideanLin (A.toEuclideanLin (B.toEuclideanLin c))) c) = _
  rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left]

/-- In arbitrary trial columns, the matrix pencil quotient is exactly the
ambient quotient of the vector represented by the coefficients. -/
theorem trial_basis_rayleigh (B : Matrix n m K) (A : Matrix n n K) (c : V) :
    generalizedRayleigh (Bᴴ * A * B) (Bᴴ * B) c = rayleigh A (B.toEuclideanLin c) := by
  have h := pullback_form B (1 : Matrix n n K) c
  rw [Matrix.mul_one] at h
  rw [generalizedRayleigh, pullback_form, h]
  change _ / RCLike.re (inner K (Matrix.toLpLin 2 2 1 _) _) = _
  rw [Matrix.toLpLin_one, LinearMap.id_apply, ← @norm_sq_eq_re_inner K]
  rfl

private theorem form_pos {S : Matrix m m K} (hS : S.PosDef) {c : V} (hc : c ≠ 0) :
    0 < form S c := by
  rw [form, inner_re_symm, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  exact hS.re_dotProduct_pos ((ofLp_eq_zero 2).ne.mpr hc)

private theorem form_derivative {H : Matrix m m K} (hH : H.IsHermitian) (c v : V) :
    HasDerivAt (fun t : ℝ => form H (c + (t : K) • v))
      (2 * RCLike.re (inner K (H.toEuclideanLin c) v)) 0 := by
  let b := 2 * RCLike.re (inner K (H.toEuclideanLin c) v)
  have hs := isSymmetric_toEuclideanLin_iff.mpr hH
  have poly (t : ℝ) : form H (c + (t : K) • v) = form H c + t * b + t ^ 2 * form H v := by
    simp only [form, map_add, map_smul, inner_add_left, inner_add_right, inner_smul_real_left,
      inner_smul_real_right, RCLike.smul_re, hs v c, inner_re_symm v (H.toEuclideanLin c), b]
    ring
  simp_rw [poly]
  simpa [b, Pi.add_def] using
    (((hasDerivAt_const (0 : ℝ) (form H c)).add ((hasDerivAt_id' (0 : ℝ)).mul_const b)).add
      (((hasDerivAt_id' (0 : ℝ)).pow 2).mul_const (form H v)))

variable {H S : Matrix m m K}

/-- A nonzero stationary coefficient vector solves the generalized eigenproblem,
and every solution at its quotient has zero derivative along every real line. -/
theorem stationary_iff (hH : H.IsHermitian) (hS : S.PosDef) {c : V} (hc : c ≠ 0) :
    (∀ v : V, HasDerivAt (fun t : ℝ => generalizedRayleigh H S (c + (t : K) • v)) 0 0) ↔
      H.toEuclideanLin c = (generalizedRayleigh H S c : K) • S.toEuclideanLin c := by
  let y := H.toEuclideanLin c - (generalizedRayleigh H S c : K) • S.toEuclideanLin c
  have hd := form_pos hS hc
  have derivative (v : V) :
      HasDerivAt (fun t : ℝ => generalizedRayleigh H S (c + (t : K) • v))
        (2 * RCLike.re (inner K y v) / form S c) 0 := by
    have h := (form_derivative hH c v).fun_div (form_derivative hS.isHermitian c v)
      (by simpa using hd.ne')
    apply h.congr_deriv
    simp only [y, inner_sub_left, map_sub, inner_smul_real_left, RCLike.smul_re,
      generalizedRayleigh, RCLike.ofReal_zero, zero_smul, add_zero]
    field_simp [hd.ne']
  constructor
  · intro h
    have hz := (derivative y).unique (h y)
    rw [← @norm_sq_eq_re_inner K] at hz
    have : y = 0 := by
      by_contra hn
      have : 0 < 2 * ‖y‖ ^ 2 / form S c := by positivity
      linarith
    exact sub_eq_zero.mp this
  · intro he v
    simpa only [y, he, sub_self, inner_zero_left, map_zero, mul_zero, zero_div] using derivative v

/-- Secular roots are exactly the attained stationary values in any positive metric. -/
theorem secular_iff_stationary_value (hH : H.IsHermitian) (hS : S.PosDef) (e : ℝ) :
    (H - (e : K) • S).det = 0 ↔
      ∃ c : V, c ≠ 0 ∧ generalizedRayleigh H S c = e ∧
        ∀ v : V, HasDerivAt (fun t : ℝ => generalizedRayleigh H S (c + (t : K) • v)) 0 0 := by
  rw [← Matrix.exists_mulVec_eq_zero_iff]
  simp only [sub_mulVec, smul_mulVec, sub_eq_zero]
  constructor
  · rintro ⟨x, hx, he⟩
    let c := toLp 2 x
    have hc : c ≠ 0 := (toLp_eq_zero 2).ne.mpr hx
    have he' : H.toEuclideanLin c = (e : K) • S.toEuclideanLin c := congrArg (toLp 2) he
    have hr : generalizedRayleigh H S c = e := by
      unfold generalizedRayleigh form
      rw [he', inner_smul_real_left, RCLike.smul_re]
      exact mul_div_cancel_right₀ e (form_pos hS hc).ne'
    exact ⟨c, hc, hr, (stationary_iff hH hS hc).mpr (hr.symm ▸ he')⟩
  · rintro ⟨c, hc, rfl, hs⟩
    exact ⟨ofLp c, (ofLp_eq_zero 2).ne.mpr hc, congrArg ofLp ((stationary_iff hH hS hc).mp hs)⟩

/-- A three-level nearest-neighbor Hamiltonian with couplings 3 and 4. -/
def chainHamiltonian : Matrix (Fin 3) (Fin 3) ℝ := !![0, 3, 0; 3, 0, 4; 0, 4, 0]

theorem chain_hermitian : chainHamiltonian.IsHermitian := by
  apply IsHermitian.ext
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [chainHamiltonian]

private theorem singular_at_level {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.IsHermitian) (k : Fin (Fintype.card (Fin d))) :
    (algebraMap ℝ _ (ascendingEigenvalue hM k) - M).det = 0 := by
  have h : ascendingEigenvalue hM k ∈ spectrum ℝ M := by
    rw [hM.spectrum_real_eq_range_eigenvalues]
    exact ⟨(Fintype.equivOfCardEq (Fintype.card_fin _)) k.rev, by
      simp [Matrix.IsHermitian.eigenvalues, ascendingEigenvalue]⟩
  simpa only [spectrum.mem_iff, isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not] using h

/-- The leading coordinate line and plane give strict descent for the lowest
level and strict interlacing at both enlargements of the trial space. -/
theorem strict_chain_witness :
    let plane := chain_hermitian.submatrix (Fin.castSuccEmb : Fin 2 ↪ Fin 3)
    let line := plane.submatrix (Fin.castSuccEmb : Fin 1 ↪ Fin 2)
    ascendingEigenvalue chain_hermitian 0 < ascendingEigenvalue plane 0 ∧
      ascendingEigenvalue plane 0 < ascendingEigenvalue line 0 ∧
      ascendingEigenvalue line 0 < ascendingEigenvalue plane 1 ∧
      ∀ k : Fin 2,
        ascendingEigenvalue chain_hermitian k.castSucc < ascendingEigenvalue plane k ∧
        ascendingEigenvalue plane k < ascendingEigenvalue chain_hermitian k.succ := by
  let plane := chain_hermitian.submatrix (Fin.castSuccEmb : Fin 2 ↪ Fin 3)
  let line := plane.submatrix (Fin.castSuccEmb : Fin 1 ↪ Fin 2)
  have small : ascendingEigenvalue line 0 = 0 := by
    have h := singular_at_level line 0
    simpa [det_fin_one, algebraMap_eq_diagonal, line, plane, chainHamiltonian] using h
  have mid (i : Fin (Fintype.card (Fin 2))) :
      ascendingEigenvalue plane i ^ 2 = 9 := by
    have h := singular_at_level plane i
    simp [det_fin_two, algebraMap_eq_diagonal, chainHamiltonian] at h ⊢
    nlinarith
  have large (i : Fin (Fintype.card (Fin 3))) :
      ascendingEigenvalue chain_hermitian i * (ascendingEigenvalue chain_hermitian i ^ 2 - 25) = 0 := by
    have h := singular_at_level chain_hermitian i
    generalize ascendingEigenvalue chain_hermitian i = e at h ⊢
    simp [det_fin_three, algebraMap_eq_diagonal, chainHamiltonian] at h
    linear_combination h
  have apart (i j) : ascendingEigenvalue chain_hermitian i ≠ ascendingEigenvalue plane j := by
    intro he
    have h := large i
    rw [he, mid] at h
    nlinarith [mid j]
  have strict (k : Fin (Fintype.card (Fin 2))) := principal_interlacing_codim_one
    chain_hermitian (Fin.castSuccEmb : Fin 2 ↪ Fin 3) (by decide) k
  have bracket := principal_interlacing_codim_one plane (Fin.castSuccEmb : Fin 1 ↪ Fin 2) (by decide) 0
  refine ⟨lt_of_le_of_ne (strict 0).1 (apart 0 0), lt_of_le_of_ne bracket.1 ?_,
    lt_of_le_of_ne bracket.2 ?_, fun k => ⟨lt_of_le_of_ne (strict k).1 (apart _ _),
      lt_of_le_of_ne (strict k).2 (apart _ _).symm⟩⟩
  · intro he
    nlinarith [mid 0, he.trans small]
  · intro he
    nlinarith [mid 1, he.symm.trans small]

end ChemPaperLib.QuantumChemistry.HylleraasUndheimMacDonald
