module

public import Chemlib.QuantumChemistry.PerturbationSeries
public import Chemlib.QuantumChemistry.DegeneratePerturbation
public import FormalChem.Structure.CharacterTables
public import FormalChem.OrganicAndInorganic.JahnTellerTheorem
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Matrix.Spectrum

/-!
# Electronic selection rules and linear splitting

## Physical Scope
- Quantities use the units and types declared by this module.
- Positivity and regularity hypotheses mark its admissible regime.
- Equations follow the stated coordinates and constitutive conventions.
- Results cover the finite or asymptotic regime in their hypotheses.
- Behavior outside those hypotheses is not inferred by these results.
-/

@[expose] public section

noncomputable section

namespace FormalChem.QuantumChemistry.JahnTeller

open Module Representation FormalChem.Structure.CharacterTables
open scoped Matrix BigOperators ComplexConjugate

variable {G : Type} [Group G] {d : ℕ}

/-- Complex matrix on the orbital space. -/
abbrev OrbitalMatrix (d : ℕ) := Matrix (Fin d) (Fin d) ℂ

/-- Symmetric tensors in an orbital basis. Transposition is complex linear. -/
def symmetricTensors (d : ℕ) : Submodule ℂ (OrbitalMatrix d) where
  carrier := {A | Aᵀ = A}
  zero_mem' := Matrix.transpose_zero
  add_mem' := fun {A B} h k => by change (A + B)ᵀ = A + B; rw [Matrix.transpose_add, h, k]
  smul_mem' := fun c A h => by change (c • A)ᵀ = c • A; rw [Matrix.transpose_smul, h]

private def symmetrize (d : ℕ) : OrbitalMatrix d →ₗ[ℂ] symmetricTensors d where
  toFun A := ⟨(2 : ℂ)⁻¹ • (A + Aᵀ), by
    change (_ • _)ᵀ = _
    rw [Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_transpose, add_comm]⟩
  map_add' A B := by ext i j; simp; ring
  map_smul' c A := by ext i j; simp; ring

/-- Action on the symmetric tensor square, in matrix coordinates. -/
def symmetricSquare (R : G →* OrbitalMatrix d) : Representation ℂ G (symmetricTensors d) where
  toFun g :=
    { toFun := fun A => ⟨R g * A.val * (R g)ᵀ, by
        change (_ * _ * _)ᵀ = _
        rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
          show A.valᵀ = A.val from A.property, Matrix.mul_assoc]⟩
      map_add' := fun A B => Subtype.ext (by dsimp; rw [mul_add, add_mul])
      map_smul' := fun c A => Subtype.ext (by dsimp; rw [Matrix.mul_smul, Matrix.smul_mul]) }
  map_one' := by ext A : 1; apply Subtype.ext; simp
  map_mul' g h := by ext A : 1; apply Subtype.ext; simp [Matrix.transpose_mul, Matrix.mul_assoc]

/-- Character of the symmetric tensor square. -/
def symmetricCharacter (χ : G → ℂ) (g : G) : ℂ := (χ g ^ 2 + χ (g ^ 2)) / 2

/-- Character of the alternating tensor square. -/
def alternatingCharacter (χ : G → ℂ) (g : G) : ℂ := (χ g ^ 2 - χ (g ^ 2)) / 2

/-- The two square characters sum to the tensor character. -/
theorem tensor_character_split {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) (g : G) :
    (ρ.tprod ρ).character g = symmetricCharacter ρ.character g +
      alternatingCharacter ρ.character g := by
  rw [char_tensor]
  simp only [Pi.mul_apply, symmetricCharacter, alternatingCharacter]
  ring

theorem matrix_coords (A : OrbitalMatrix d) (i j : Fin d) :
    (Matrix.stdBasis ℂ (Fin d) (Fin d)).repr A (i,j) = A i j := by
  let b := Matrix.stdBasis ℂ (Fin d) (Fin d)
  have h := congrArg (fun M : OrbitalMatrix d => M i j) (b.sum_repr A)
  simpa [b, Fintype.sum_prod_type, Matrix.stdBasis_eq_single, Matrix.single_apply,
    Matrix.sum_apply, ite_and] using h

/-- Computing the trace on the symmetric subspace by inserting the symmetrizer
in the full matrix space gives the symmetric-square character formula. -/
theorem symmetric_square_character (R : G →* OrbitalMatrix d) (g : G) :
    (symmetricSquare R).character g = symmetricCharacter (fun h => (R h).trace) g := by
  let S := symmetricTensors d
  let f := S.subtype.comp (symmetricSquare R g)
  let p := symmetrize d
  have h : p.comp f = symmetricSquare R g := by
    ext A : 1
    apply Subtype.ext
    let B := symmetricSquare R g A
    change (2 : ℂ)⁻¹ • (B.val + B.valᵀ) = B.val
    rw [show B.valᵀ = B.val from B.property, ← two_smul ℂ, smul_smul]
    norm_num
  change LinearMap.trace ℂ _ _ = _
  rw [← h, LinearMap.trace_comp_comm', LinearMap.trace_eq_matrix_trace ℂ (Matrix.stdBasis ℂ _ _)]
  simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type, LinearMap.toMatrix_apply,
    matrix_coords, Matrix.stdBasis_eq_single]
  have entry (A : OrbitalMatrix d) : (f.comp p) A =
      R g * ((2 : ℂ)⁻¹ • (A + Aᵀ)) * (R g)ᵀ := rfl
  simp only [entry, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul,
    Matrix.transpose_single, mul_add, add_mul, Matrix.add_apply,
    Matrix.mul_apply, Matrix.single_apply, Matrix.transpose_apply]
  simp only [mul_ite, mul_zero, mul_one, Finset.mem_univ, ite_true, ite_and, ite_mul, zero_mul,
    Finset.sum_ite_eq]
  simp only [mul_assoc, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    symmetricCharacter, pow_two, Finset.mul_sum, Finset.sum_mul, map_mul, Matrix.mul_apply,
    div_eq_inv_mul, mul_add, add_left_inj]
  exact Finset.sum_comm

/-- Dimension of the symmetric square. -/
theorem symmetric_square_dimension (R : G →* OrbitalMatrix d) :
    (finrank ℂ (symmetricTensors d) : ℂ) = d * ((d : ℂ) + 1) / 2 := by
  have h := symmetric_square_character R 1
  rw [Representation.char_one] at h
  simp [symmetricCharacter, Matrix.trace_one] at h
  linear_combination h

section Selection

variable [Fintype G] {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]

/-- Dimension of the space of allowed mode-to-symmetric-tensor coupling maps. -/
theorem coupling_multiplicity (R : G →* OrbitalMatrix d) (Q : Representation ℂ G W) :
    characterInner Q.character (symmetricCharacter fun g => (R g).trace) =
      finrank ℂ (IntertwiningMap Q (symmetricSquare R)) := by
  rw [← character_multiplicity, funext (symmetric_square_character R)]

/-- The multiplicity is real, so placing the symmetric square in the
conjugated argument of the character inner product gives the same integer. -/
theorem symmetric_square_multiplicity (R : G →* OrbitalMatrix d) (Q : Representation ℂ G W) :
    characterInner (symmetricCharacter fun g => (R g).trace) Q.character =
      finrank ℂ (IntertwiningMap Q (symmetricSquare R)) := by
  simpa [characterInner, mul_comm] using congrArg conj (coupling_multiplicity R Q)

/-- Positive multiplicity characterizes an allowed coupling. -/
theorem symmetry_allowed_iff (R : G →* OrbitalMatrix d) (Q : Representation ℂ G W) :
    (∃ C : IntertwiningMap Q (symmetricSquare R), C ≠ 0) ↔
      0 < (characterInner Q.character (symmetricCharacter fun g => (R g).trace)).re := by
  rw [coupling_multiplicity]
  simp only [Complex.natCast_re, Nat.cast_pos, Nat.pos_iff_ne_zero]
  exact not_forall.symm.trans (not_congr
    (finrank_zero_iff_forall_zero (K := ℂ) (V := IntertwiningMap Q (symmetricSquare R)))).symm

private abbrev scalarRep (G : Type) [Group G] := trivial ℂ G ℂ

private instance : IsIrreducible (scalarRep G) where
  exists_pair_ne := ⟨⊥, ⊤, fun h => (bot_ne_top : (⊥ : Submodule ℂ ℂ) ≠ ⊤)
    (congrArg Subrepresentation.toSubmodule h)⟩
  eq_bot_or_eq_top S := (eq_bot_or_eq_top S.toSubmodule).imp
    (fun h => Subrepresentation.toSubmodule_injective h)
    (fun h => Subrepresentation.toSubmodule_injective h)

omit [Fintype G] in
private theorem intertwiner_zero [Finite G] {U : Type}
    [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
    (Q : Representation ℂ G W) (T : Representation ℂ G U)
    [IsIrreducible Q] [IsIrreducible T] (hne : ¬ Nonempty (Q.Equiv T))
    (L : IntertwiningMap Q T) : L = 0 := by
  let : Fintype G := Fintype.ofFinite G
  have h := first_orthogonality Q T
  rw [character_multiplicity, ite_eq_right hne] at h
  exact (finrank_zero_iff_forall_zero.mp (by exact_mod_cast h)) L

-- Retain the public enumeration parameters used by the finite sums in the proofs.
set_option linter.unusedFintypeInType false in
/-- Conjugation makes the trace invariant. Its restriction to a nontrivial
irreducible mode is therefore zero by character orthogonality. -/
theorem nontotal_conjugation_trace (R : G →* OrbitalMatrix d)
    (Q : Representation ℂ G W) [IsIrreducible Q] (hne : ¬ Nonempty (Q.Equiv (trivial ℂ G ℂ)))
    (C : W →ₗ[ℂ] OrbitalMatrix d) (equivariant : ∀ g w, C (Q g w) = R g * C w * R g⁻¹)
    (q : W) : (C q).trace = 0 := by
  let t := (Matrix.traceLinearMap (Fin d) ℂ ℂ).comp C
  let L : IntertwiningMap Q (scalarRep G) := ⟨t, fun g => by
    apply LinearMap.ext
    intro w
    change (C (Q g w)).trace = (C w).trace
    rw [equivariant, Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← map_mul,
      inv_mul_cancel, map_one, one_mul]⟩
  exact DFunLike.congr_fun (intertwiner_zero Q (scalarRep G) hne L) q

set_option linter.unusedFintypeInType false in
/-- A nontrivial irreducible mode induces a traceless perturbation. -/
theorem nontotal_trace_zero (R : G →* OrbitalMatrix d)
    (orth : ∀ g, (R g)ᵀ = R g⁻¹) (Q : Representation ℂ G W) [IsIrreducible Q]
    (hne : ¬ Nonempty (Q.Equiv (trivial ℂ G ℂ)))
    (C : IntertwiningMap Q (symmetricSquare R)) (q : W) : (C q).val.trace = 0 := by
  apply nontotal_conjugation_trace R Q hne ((symmetricTensors d).subtype.comp C.toLinearMap) _ q
  intro g w
  change (C (Q g w)).val = R g * (C w).val * R g⁻¹
  rw [C.isIntertwining, ← orth]
  rfl

set_option linter.unusedFintypeInType false in
/-- Some symmetry moves each nonzero displacement in a nontrivial mode. -/
theorem nontotal_displacement_lowers_symmetry (Q : Representation ℂ G W) [IsIrreducible Q]
    (hne : ¬ Nonempty (Q.Equiv (trivial ℂ G ℂ))) {q : W} (hq : q ≠ 0) :
    ∃ g, Q g q ≠ q := by
  by_contra! h
  let L : IntertwiningMap (scalarRep G) Q :=
    ⟨LinearMap.toSpanSingleton ℂ W q, fun g => by apply LinearMap.ext; intro c; simp [scalarRep, h]⟩
  have hz := intertwiner_zero (scalarRep G) Q (fun ⟨e⟩ => hne ⟨e.symm⟩) L
  have := DFunLike.congr_fun hz 1
  exact hq (by simpa [L] using this)

end Selection

/-- Action in electronic coordinates underlying the symmetric tensor action. -/
def electronicRep (R : G →* OrbitalMatrix d) : Representation ℂ G (Fin d → ℂ) :=
  Matrix.toLinAlgEquiv'.toMonoidHom.comp R

/-- Schur's lemma identifies the invariant symmetric tensors of an absolutely
irreducible orthogonal orbital block with scalar matrices. -/
theorem invariant_tensor_iff_scalar (R : G →* OrbitalMatrix d) [IsIrreducible (electronicRep R)]
    (orth : ∀ g, (R g)ᵀ = R g⁻¹) (A : symmetricTensors d) :
    (∀ g, symmetricSquare R g A = A) ↔ ∃ c : ℂ, A.val = c • 1 := by
  constructor
  · intro h
    have comm (g : G) : A.val * R g = R g * A.val := by
      have he := congrArg (fun B : symmetricTensors d => B.val * R g) (h g)
      change R g * A.val * (R g)ᵀ * R g = A.val * R g at he
      simpa [orth, Matrix.mul_assoc, ← map_mul] using he.symm
    let L : IntertwiningMap (electronicRep R) (electronicRep R) :=
      ⟨A.val.toLin', fun g => by
        change A.val.mulVecLin.comp (R g).mulVecLin = (R g).mulVecLin.comp A.val.mulVecLin
        rw [← Matrix.mulVecLin_mul, ← Matrix.mulVecLin_mul, comm]⟩
    obtain ⟨c, hc⟩ := IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed.2 L
    refine ⟨c, Matrix.toLinAlgEquiv'.injective ?_⟩
    rw [map_smul, map_one]
    exact congrArg IntertwiningMap.toLinearMap hc.symm
  · rintro ⟨c, hc⟩ g
    apply Subtype.ext
    change R g * A.val * (R g)ᵀ = A.val
    simp [hc, orth, ← map_mul]

/-- Multiplicity of the totally symmetric component. -/
theorem totally_symmetric_multiplicity (R : G →* OrbitalMatrix d) [NeZero d]
    [IsIrreducible (electronicRep R)] (orth : ∀ g, (R g)ᵀ = R g⁻¹) :
    finrank ℂ (IntertwiningMap (trivial ℂ G ℂ) (symmetricSquare R)) = 1 := by
  let I : symmetricTensors d := ⟨1, Matrix.transpose_one⟩
  have fixed := (invariant_tensor_iff_scalar R orth I).2 ⟨1, (one_smul _ _).symm⟩
  let L : IntertwiningMap (scalarRep G) (symmetricSquare R) :=
    ⟨LinearMap.toSpanSingleton ℂ _ I, fun g => by
      apply LinearMap.ext
      intro c
      simp [scalarRep, fixed]⟩
  have hL : L ≠ 0 := by
    intro h
    have hz := DFunLike.congr_fun h 1
    have hi : I = 0 := by simpa [L] using hz
    exact (one_ne_zero : (1 : OrbitalMatrix d) ≠ 0) (congrArg Subtype.val hi)
  apply (finrank_eq_one_iff_of_ne_zero' L hL).2
  intro M
  have hf (g : G) : symmetricSquare R g (M 1) = M 1 :=
    (M.isIntertwining (ρ := scalarRep G) (σ := symmetricSquare R) g 1).symm
  obtain ⟨c, hc⟩ := (invariant_tensor_iff_scalar R orth _).1 hf
  refine ⟨c, ?_⟩
  apply DFunLike.ext
  intro z
  have hz : M z = z • M 1 := by simpa using M.map_smul z (1 : ℂ)
  change c • (z • I) = M z
  rw [hz, smul_comm c z]
  exact congrArg (z • ·) (Subtype.ext hc.symm)

/-- In a trigonal pyramid the symmetric square of the electronic doublet
contains one scalar and one planar doublet. -/
theorem c3v_symmetric_square :
    symmetricCharacter (c3vRep 2).character = (c3vRep 0).character + (c3vRep 2).character := by
  have hs : ∀ g : C3v, c3vColumn (g ^ 2) = if c3vColumn g = 1 then 1 else 0 := by decide
  funext g
  simp only [symmetricCharacter, Pi.add_apply, c3v_character_entries, hs]
  generalize c3vColumn g = i
  fin_cases i <;> norm_num [c3vTable]

/-- Coupling multiplicities for a triangular doublet. -/
theorem c3v_coupling_multiplicities :
    let χ := symmetricCharacter (c3vRep 2).character
    characterInner χ (c3vRep 0).character = 1 ∧
    characterInner χ (c3vRep 1).character = 0 ∧
    characterInner χ (c3vRep 2).character = 1 := by
  have add (i : Fin 3) : characterInner ((c3vRep 0).character + (c3vRep 2).character)
      (c3vRep i).character = characterInner (c3vRep 0).character (c3vRep i).character +
      characterInner (c3vRep 2).character (c3vRep i).character := by
    simp [characterInner, add_mul, mul_add, Finset.sum_add_distrib]
  norm_num [c3v_symmetric_square, add, c3v_rows_orthonormal]

/-- The concrete planar orbital representation admits a one-dimensional space
of equivariant linear couplings from a vibrational E doublet. -/
theorem c3v_planar_coupling :
    let R := (Int.castRingHom ℂ).mapMatrix.toMonoidHom.comp planarInt
    finrank ℂ (IntertwiningMap (c3vRep 2).ρ (symmetricSquare R)) = 1 := by
  let R := (Int.castRingHom ℂ).mapMatrix.toMonoidHom.comp planarInt
  have hχ (g : C3v) : (R g).trace = (c3vRep 2).character g := by
    change (R g).trace = LinearMap.trace ℂ _ (R g).toLin'
    rw [Matrix.toLin'_apply', Matrix.trace_mulVecLin_eq]
  have h := symmetric_square_multiplicity R (c3vRep 2).ρ
  rw [funext hχ] at h
  exact_mod_cast h.symm.trans c3v_coupling_multiplicities.2.2

/-- Harmonic energy of an adapted orbital branch along a single normal coordinate. -/
def branchEnergy (E K s q : ℝ) : ℝ := E + s * q + K * q ^ 2 / 2

/-- Hamiltonian projected to the degenerate orbital space. -/
def projectedHamiltonian (E K q : ℝ) (V : OrbitalMatrix d) : OrbitalMatrix d :=
  ((E + K * q ^ 2 / 2 : ℝ) : ℂ) • 1 + (q : ℂ) • V

/-- The linear slope is the branch derivative at zero. -/
theorem branch_derivative (E K s : ℝ) : HasDerivAt (branchEnergy E K s) s 0 := by
  unfold branchEnergy
  have h := hasDerivAt_id (0 : ℝ)
  simpa using! ((h.const_mul s).const_add E).fun_add (((h.fun_pow 2).const_mul K).div_const 2)

/-- The full adapted eigenbasis diagonalizes the projected Hamiltonian for every
displacement. Each branch slope is its projected coupling eigenvalue. -/
theorem projected_branches (E K : ℝ) {V : OrbitalMatrix d} (h : V.IsHermitian) (i : Fin d) :
    (∀ q, (projectedHamiltonian E K q V) *ᵥ ⇑(h.eigenvectorBasis i) =
      (branchEnergy E K (h.eigenvalues i) q : ℂ) • ⇑(h.eigenvectorBasis i)) ∧
    HasDerivAt (branchEnergy E K (h.eigenvalues i)) (h.eigenvalues i) 0 := by
  refine ⟨fun q => ?_, branch_derivative ..⟩
  simp only [projectedHamiltonian, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    h.mulVec_eigenvectorBasis, RCLike.real_smul_eq_coe_smul (K := ℂ), smul_smul, ← add_smul]
  congr 1
  change ((E + K * q ^ 2 / 2 : ℝ) : ℂ) + (q : ℂ) * (h.eigenvalues i : ℂ) = _
  push_cast [branchEnergy]
  ring

/-- There are strictly lower energies at arbitrarily small positive displacements,
on the side where the smallest slope gives the bottom sheet. -/
theorem positive_ray_descent (E K s ε : ℝ) (hK : 0 < K) (hs : s < 0) (hε : 0 < ε) :
    ∃ q, 0 < q ∧ q < ε ∧ branchEnergy E K s q < branchEnergy E K s 0 := by
  let q := min (ε / 2) (-s / K)
  have hq : 0 < q := lt_min (by positivity) (div_pos (neg_pos.mpr hs) hK)
  have hk := (le_div_iff₀ hK).mp (show q ≤ -s / K from min_le_right _ _)
  refine ⟨q, hq, lt_of_le_of_lt (min_le_left _ _) (by linarith), ?_⟩
  simp only [branchEnergy, mul_zero, add_zero]
  nlinarith [mul_le_mul_of_nonneg_right hk hq.le, mul_neg_of_neg_of_pos hs hq]

section Perturbation
open Chemlib.QuantumChemistry.DegeneratePerturbation Filter
open scoped Topology InnerProductSpace
variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [FiniteDimensional ℂ X]

/-- Projecting a differentiable electronic eigenbranch onto the unperturbed
degenerate eigenspace gives a root of its secular determinant. -/
theorem secular_slope {H V : X →L[ℂ] X} {e : ℝ → ℝ} {u : ℝ → X} {v : X} {s E : ℝ}
    (hH : H.toLinearMap.IsSymmetric) (hb : Eigenbranch H V e u) (he : e 0 = E)
    (de : HasDerivAt e s 0) (du : HasDerivAt u v 0)
    (hu : u 0 ∈ Module.End.eigenspace H.toLinearMap (E : ℂ)) (hn : u 0 ≠ 0)
    (b : OrthonormalBasis (Fin d) ℂ (Module.End.eigenspace H.toLinearMap (E : ℂ))) :
    (secularMatrix b V - (s : ℂ) • 1).det = 0 :=
  (secular_determinant b _).2 <| Module.End.hasEigenvalue_of_hasEigenvector
    (secular_eigenvector hH hb he de du hu hn)

/-- The normalized reference row in the analytic perturbation model for an
adapted state gives the same slope as the projected harmonic branch. -/
theorem adapted_row_slope {D : Submodule ℂ X} {n : ℕ} (x : D) (hn : ‖x‖ = 1)
    (b : OrthonormalBasis (Fin n) ℂ Dᗮ) (E K s : ℝ) (levels : Fin n → ℝ)
    (gap : ∀ i, levels i ≠ E) (V : X →L[ℂ] X) (hV : V.toLinearMap.IsSymmetric)
    (hx : compression D V x = (s : ℂ) • x) :
    let M : Chemlib.QuantumChemistry.PerturbationSeries.PerturbationModel n :=
      splitModel x b E levels gap V hV
    ∃ (e : ℂ → ℂ) (w : ℂ → Fin n → ℂ), AnalyticAt ℂ e 0 ∧ e 0 = E ∧
      (∀ᶠ t in 𝓝 0, M.Eigenpair t (e t) (w t)) ∧
      deriv e 0 = ((deriv (branchEnergy E K s) (0 : ℝ) : ℝ) : ℂ) := by
  let M := splitModel x b E levels gap V hV
  obtain ⟨e, w, ha, hw, he, h0, hb⟩ := M.analytic_eigenpair
  have h := congrArg (fun y : D => ⟪x, y⟫_ℂ) hx
  change ⟪x, D.orthogonalProjectionOnto (V x)⟫_ℂ = ⟪x, (s : ℂ) • x⟫_ℂ at h
  rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left, inner_smul_right,
    inner_self_eq_norm_sq_to_K, hn] at h
  have hd : M.diagonal = s := congrArg Complex.re (by simpa using h : ⟪(x : X), V x⟫_ℂ = s)
  exact ⟨e, w, ha, he, hb, by
    rw [(M.first_order hw h0 hb).deriv, hd, (branch_derivative E K s).deriv]⟩
end Perturbation

/-- The extreme eigenvalues of a nonzero traceless Hermitian coupling have
opposite strict signs. -/
theorem strict_splitting {V : OrbitalMatrix d} (h : V.IsHermitian) (ht : V.trace = 0) (hn : V ≠ 0) :
    ∃ i j : Fin d, (∀ k, h.eigenvalues i ≤ h.eigenvalues k ∧ h.eigenvalues k ≤ h.eigenvalues j) ∧
      h.eigenvalues i < 0 ∧ 0 < h.eigenvalues j ∧ 0 < h.eigenvalues j - h.eigenvalues i := by
  have hs : ∑ i, h.eigenvalues i = 0 := by
    simpa [Complex.re_sum] using congrArg Complex.re (h.trace_eq_sum_eigenvalues.symm.trans ht)
  obtain ⟨k, hk⟩ := Function.ne_iff.mp (h.eigenvalues_eq_zero_iff.not.mpr hn)
  have he : ∃ i ∈ Finset.univ, h.eigenvalues i ≠ 0 := ⟨k, Finset.mem_univ _, hk⟩
  obtain ⟨m, _, hm⟩ := Finset.exists_neg_of_sum_zero_of_exists_nonzero _ hs he
  obtain ⟨n, _, hp⟩ := Finset.exists_pos_of_sum_zero_of_exists_nonzero _ hs he
  have hu : (Finset.univ : Finset (Fin d)).Nonempty := ⟨k, Finset.mem_univ _⟩
  obtain ⟨i, _, hi⟩ := Finset.univ.exists_min_image h.eigenvalues hu
  obtain ⟨j, _, hj⟩ := Finset.univ.exists_max_image h.eigenvalues hu
  have hneg := lt_of_le_of_lt (hi m (Finset.mem_univ _)) hm
  have hpos := lt_of_lt_of_le hp (hj n (Finset.mem_univ _))
  exact ⟨i, j, fun k => ⟨hi k (Finset.mem_univ _), hj k (Finset.mem_univ _)⟩,
    hneg, hpos, sub_pos.mpr (hneg.trans hpos)⟩

/-- A descending linear term destabilizes the harmonic origin. -/
theorem harmonic_instability (E K s : ℝ) (hK : 0 < K) (hs : s < 0) :
    ¬ IsLocalMin (branchEnergy E K s) 0 ∧ 0 < -s / K ∧
    (∀ q, branchEnergy E K s (-s / K) ≤ branchEnergy E K s q) ∧
    E - branchEnergy E K s (-s / K) = s ^ 2 / (2 * K) ∧ 0 < s ^ 2 / (2 * K) := by
  have completed (q : ℝ) : branchEnergy E K s q =
      E - s ^ 2 / (2 * K) + K / 2 * (q + s / K) ^ 2 := by
    unfold branchEnergy
    field_simp
    ring
  have low : branchEnergy E K s (-s / K) = E - s ^ 2 / (2 * K) := by simp [completed, neg_div]
  refine ⟨fun h => hs.ne ((branch_derivative E K s).deriv.symm.trans h.deriv_eq_zero),
    div_pos (neg_pos.mpr hs) hK, fun q => ?_, by rw [low]; ring,
      div_pos (sq_pos_of_ne_zero hs.ne) (by positivity)⟩
  rw [low, completed]
  exact le_add_of_nonneg_right (by positivity)

/-- Trace restricted to the symmetric electronic tensors. -/
def tensorTrace (d : ℕ) : symmetricTensors d →ₗ[ℂ] ℂ :=
  (Matrix.traceLinearMap (Fin d) ℂ ℂ).comp (symmetricTensors d).subtype

/-- Dimension of the traceless symmetric tensors. -/
theorem traceless_dimension (R : G →* OrbitalMatrix d) (hd : 2 ≤ d) :
    2 * (finrank ℂ (tensorTrace d).ker + 1) = d * (d + 1) ∧
    2 ≤ finrank ℂ (tensorTrace d).ker := by
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  have hr : (tensorTrace d).range = ⊤ := by
    apply LinearMap.range_eq_top.mpr
    intro z
    refine ⟨⟨(z / d) • 1, by change (_ • _)ᵀ = _; simp⟩, ?_⟩
    change ((z / d) • (1 : OrbitalMatrix d)).trace = z
    simp [Matrix.trace_smul, Matrix.trace_one, hd']
  have hk := (tensorTrace d).finrank_range_add_finrank_ker
  rw [hr, finrank_top, finrank_self] at hk
  have hc := symmetric_square_dimension R
  have : (2 : ℂ) * (finrank ℂ (symmetricTensors d) : ℂ) = d * ((d : ℂ) + 1) := by
    linear_combination 2 * hc
  have h : 2 * finrank ℂ (symmetricTensors d) = d * (d + 1) := by exact_mod_cast this
  rw [← hk, add_comm 1] at h
  exact ⟨h, by nlinarith [Nat.mul_le_mul hd (show 3 ≤ d + 1 by omega)]⟩

private theorem nontotal_constituent [Finite G] {U : Type} [AddCommGroup U] [Module ℂ U]
    [FiniteDimensional ℂ U] (σ : Representation ℂ G U)
    (hA : finrank ℂ (IntertwiningMap (scalarRep G) σ) = 1) (hd : finrank ℂ U ≠ 1) :
    ∃ i : IrrepIndex G, ¬ Nonempty (Representation.Equiv (model i).ρ (trivial ℂ G ℂ)) ∧
      ∃ C : IntertwiningMap (model i).ρ σ, C ≠ 0 := by
  let : Fintype G := Fintype.ofFinite G
  classical
  let A := scalarRep G
  let a := indexOf A
  have index (i : IrrepIndex G) : indexOf (model i).ρ = i := Subtype.ext i.property.choose_spec.2
  have χa : Representation.character (model a).ρ = A.character :=
    funext fun g => congrFun a.property.choose_spec.2 (.mk g)
  by_contra hn
  have off (i : IrrepIndex G) (hi : i ≠ a) :
      finrank ℂ (IntertwiningMap (model i).ρ σ) = 0 := by
    apply (finrank_zero_iff_forall_zero (K := ℂ) (V := IntertwiningMap (model i).ρ σ)).mpr
    intro C
    by_contra hc
    apply hn
    refine ⟨i, fun eqv => hi ?_, C, hc⟩
    rw [← index i]
    exact (irrep_index_eq_iff (model i).ρ A).mpr eqv
  have mult : (finrank ℂ (IntertwiningMap (model a).ρ σ) : ℂ) = 1 := by
    rw [← character_multiplicity (V := model a) (W := U) (model a).ρ σ, χa,
      character_multiplicity A σ]
    exact_mod_cast hA
  have h := character_decomposition (V := U) σ (1 : G)
  rw [Finset.sum_eq_single a (fun i _ hi => by rw [off i hi]; simp) (by simp),
    mult, one_mul, Representation.char_one] at h
  have ha : a.val (.mk (1 : G)) = 1 := by
    change A.character 1 = 1
    simp
  exact hd (by exact_mod_cast h.trans ha)

set_option linter.unusedFintypeInType false in
/-- The traceless square has positive dimension precisely when it supplies an
allowed non-totally-symmetric irrep. A separate selection rule tests whether
that irrep occurs among the nuclear vibrations. -/
theorem splitting_channel_iff [Fintype G] [NeZero d] (R : G →* OrbitalMatrix d)
    [IsIrreducible (electronicRep R)] (orth : ∀ g, (R g)ᵀ = R g⁻¹) :
    0 < finrank ℂ (tensorTrace d).ker ↔
    ∃ i : IrrepIndex G, ¬ Nonempty (Representation.Equiv (model i).ρ (trivial ℂ G ℂ)) ∧
      ∃ C : IntertwiningMap (model i).ρ (symmetricSquare R), C ≠ 0 := by
  constructor
  · intro hd
    apply nontotal_constituent (U := symmetricTensors d) (symmetricSquare R)
      (totally_symmetric_multiplicity R orth)
    intro dimS
    have oneI : (1 : OrbitalMatrix d) ≠ 0 := one_ne_zero
    let I : symmetricTensors d := ⟨1, Matrix.transpose_one⟩
    have hI : I ≠ 0 := fun e => oneI (congrArg Subtype.val e)
    have all_scalar := (finrank_eq_one_iff_of_ne_zero' I hI).1 dimS
    have zero (B : (tensorTrace d).ker) : B = 0 := by
      obtain ⟨c, hc⟩ := all_scalar B.val
      have ht : B.val.val.trace = 0 := B.property
      rw [← hc] at ht
      change (c • (1 : OrbitalMatrix d)).trace = 0 at ht
      have hc0 : c = 0 := by simpa [Matrix.trace_smul, smul_eq_mul, NeZero.ne d] using ht
      apply Subtype.ext
      simpa [hc0] using hc.symm
    exact hd.ne' ((finrank_zero_iff_forall_zero (K := ℂ) (V := (tensorTrace d).ker)).mpr zero)
  · rintro ⟨i, hne, C, hC⟩
    by_contra! hz
    have zero := (finrank_zero_iff_forall_zero (K := ℂ) (V := (tensorTrace d).ker)).mp
      (Nat.eq_zero_of_le_zero hz)
    apply hC
    apply DFunLike.ext
    intro x
    have ht := nontotal_trace_zero (W := model i) R orth (model i).ρ hne C x
    exact congrArg Subtype.val (zero (⟨C x, ht⟩ : (tensorTrace d).ker))

section Molecular
variable [Fintype G] {W U : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]

/-- A normal mode must occur in the actual vibration representation as well as
in the symmetric electronic square. An occurrence of an irrep is an embedding. -/
theorem vibrational_selection (R : G →* OrbitalMatrix d) (Q : Representation ℂ G W)
    [IsIrreducible Q] (vib : Representation ℂ G U) :
    ((∃ J : IntertwiningMap Q vib, Function.Injective J ∧ J ≠ 0) ∧
      ∃ C : IntertwiningMap Q (symmetricSquare R), C ≠ 0) ↔
    0 < (characterInner Q.character vib.character).re ∧
    0 < (characterInner Q.character (symmetricCharacter fun g => (R g).trace)).re := by
  rw [← symmetry_allowed_iff, character_multiplicity]
  apply and_congr_left
  intro _
  simp only [Complex.natCast_re, Nat.cast_pos, Nat.pos_iff_ne_zero]
  constructor
  · rintro ⟨J, _, hJ⟩ h
    exact hJ (finrank_zero_iff_forall_zero.mp h J)
  · intro h
    obtain ⟨J, hJ⟩ := not_forall.mp (fun hz => h (finrank_zero_iff_forall_zero.mpr hz))
    exact ⟨J, (IsIrreducible.injective_or_eq_zero J).resolve_right hJ, hJ⟩

end Molecular

open FormalChem.OrganicAndInorganic.JahnTellerTheorem
/-- The two normal coordinates are respectively diagonal and off-diagonal
in the real electronic doublet basis. -/
def doubletHamiltonian (E K F : ℝ) (q : ℝ × ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (E + K * (q.1 ^ 2 + q.2 ^ 2) / 2) • 1 + F • !![q.1, q.2; q.2, -q.1]

/-- Conjugating the traceless doublet coupling by a planar rotation rotates
the two normal coordinates through twice the angle. A mirror reverses the
off-diagonal coordinate. At a threefold rotation the doubled-angle pair
has the same character as the orbital doublet. -/
theorem doublet_covariance (c s : ℝ) (q : ℝ × ℝ) :
    let A := doubletHamiltonian 0 0 1
    let R : Matrix (Fin 2) (Fin 2) ℝ := !![c, -s; s, c]
    let S : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, -1]
    R * A q * Rᵀ = A ((c ^ 2 - s ^ 2) * q.1 - 2 * c * s * q.2,
      2 * c * s * q.1 + (c ^ 2 - s ^ 2) * q.2) ∧ S * A q * Sᵀ = A (q.1, -q.2) := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [doubletHamiltonian, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- Eigenvalue characterization for the doublet Hamiltonian. -/
theorem doublet_eigenvalues (E K F : ℝ) (hF : 0 < F) (q : ℝ × ℝ) (z : ℝ) :
    Module.End.HasEigenvalue (doubletHamiltonian E K F q).toLin' z ↔
      z = E + lowerSheet K F q ∨ z = E + upperSheet K F q := by
  have hr : radius q ^ 2 = q.1 ^ 2 + q.2 ^ 2 := Real.sq_sqrt (by positivity)
  have hf : ((doubletHamiltonian E K F q) - z • 1).det =
      (E + lowerSheet K F q - z) * (E + upperSheet K F q - z) := by
    simp [doubletHamiltonian, Matrix.det_fin_two, lowerSheet, upperSheet, radialEnergy,
      hr, abs_of_pos hF]
    linear_combination F ^ 2 * hr
  rw [Module.End.hasEigenvalue_iff, Module.End.eigenspace_def,
    ← LinearMap.det_eq_zero_iff_ker_ne_bot]
  change LinearMap.det ((doubletHamiltonian E K F q).toLin' - z • 1) = 0 ↔ _
  have hlin : ((doubletHamiltonian E K F q) - z • 1).toLin' =
      (doubletHamiltonian E K F q).toLin' - z • 1 := by simp; rfl
  rw [← hlin, Matrix.toLin'_apply', Matrix.det_mulVecLin, hf,
    mul_eq_zero, sub_eq_zero, sub_eq_zero]
  exact or_congr eq_comm eq_comm

/-- The conical gap closes precisely at the undistorted geometry. -/
theorem doublet_cone (E K F : ℝ) (hF : 0 < F) (q : ℝ × ℝ) :
    (E + upperSheet K F q) - (E + lowerSheet K F q) = 2 * F * radius q ∧
    (E + upperSheet K F q = E + lowerSheet K F q ↔ q = (0, 0)) := by
  simpa [abs_of_pos hF] using And.intro (conical_gap K F q) (sheets_meet_iff K F hF.ne' q)

/-- The global minimum set is the circle of radius F/K, with the given
positive energy gain relative to the crossing. -/
theorem doublet_trough (E K F : ℝ) (hK : 0 < K) (hF : 0 < F) (q : ℝ × ℝ) :
    ((∀ p, E + lowerSheet K F q ≤ E + lowerSheet K F p) ↔ radius q = F / K) ∧
    0 < F / K ∧
    (E + lowerSheet K F (0, 0)) - (E + lowerSheet K F (0, F / K)) = F ^ 2 / (2 * K) ∧
    0 < F ^ 2 / (2 * K) := by
  simp only [add_le_add_iff_left, add_sub_add_left_eq_sub]
  exact ⟨by simpa [abs_of_pos hF] using minimum_circle K F hK q, by positivity,
    by simpa [abs_of_pos hF] using stabilization_energy K F hK, by positivity⟩

/-- For a transverse bend of a linear molecule the axial half-turn forces
the linear doublet coupling to vanish. The two quadratic bending coordinates
are even under the same operation. -/
theorem linear_bend_parity (C : (ℝ × ℝ) →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℝ)
    (halfTurn : ∀ q, C (-q) = C q) :
    C = 0 ∧ ∀ x y : ℝ, (-x) ^ 2 - (-y) ^ 2 = x ^ 2 - y ^ 2 ∧
      2 * (-x) * (-y) = 2 * x * y := by
  refine ⟨?_, fun x y => by constructor <;> ring⟩
  apply LinearMap.ext
  intro q
  apply Matrix.ext
  intro i j
  have h := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℝ => A i j) (halfTurn q)
  simpa [CharZero.neg_eq_self_iff] using h

namespace RealDoublet

/-- Coordinates of a real symmetric traceless operator in an orthonormal doublet basis. -/
def operator (p : ℝ × ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![p.1,p.2; p.2,-p.1]

/-- Coordinates of a traceless symmetric doublet operator. -/
theorem operator_coordinates (A : Matrix (Fin 2) (Fin 2) ℝ) :
    (Aᵀ = A ∧ A.trace = 0) ↔ ∃! p, operator p = A := by
  constructor
  · rintro ⟨hs, ht⟩
    have off := congrFun (congrFun hs 0) 1
    change A 1 0 = A 0 1 at off
    change (∑ i, A i i) = 0 at ht
    rw [Fin.sum_univ_two] at ht
    refine ⟨(A 0 0,A 0 1), ?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [operator] <;> linarith
    · intro q h
      exact Prod.ext (congrFun (congrFun h 0) 0) (congrFun (congrFun h 0) 1)
  · rintro ⟨p,rfl,_⟩
    exact ⟨by ext i j; fin_cases i <;> fin_cases j <;> rfl,
      by simp [operator, Matrix.trace, Fin.sum_univ_two]⟩

private theorem ray_spectrum (E K t : ℝ) (ht : 0 ≤ t) (p : ℝ × ℝ) (z : ℝ) :
    Module.End.HasEigenvalue (((E + K*t^2/2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
      t • operator p).toLin') z ↔
      z = branchEnergy E K (-radius p) t ∨ z = branchEnergy E K (radius p) t := by
  let q : ℝ × ℝ := (t*p.1,t*p.2)
  have hr : radius q = t * radius p := by
    change Real.sqrt ((t*p.1)^2+(t*p.2)^2) = _
    rw [show (t*p.1)^2+(t*p.2)^2 = t^2*(p.1^2+p.2^2) by ring,
      Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht]
    rfl
  have mat : doubletHamiltonian (E+K*t^2/2) 0 1 q =
      (E + K*t^2/2) • 1 + t • operator p := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [doubletHamiltonian, operator, q]
  rw [← mat, doublet_eigenvalues _ _ _ zero_lt_one]
  simp only [lowerSheet, upperSheet, radialEnergy, hr, zero_mul, zero_div, zero_sub,
    abs_one, one_mul, zero_add, branchEnergy]
  ring_nf

/-- Spectrum of the derivative and the harmonic lower branch along the same real ray. -/
structure Splits (E K : ℝ) (p : ℝ × ℝ) : Prop where
  /-- The splitting radius is positive. -/
  gap : 0 < radius p
  /-- Spectrum of the linear doublet perturbation. -/
  spectrum : ∀ z, Module.End.HasEigenvalue (operator p).toLin' z ↔ z = -radius p ∨ z = radius p
  /-- Spectrum including harmonic restoring energy. -/
  harmonic_spectrum : ∀ t ≥ 0, ∀ z, Module.End.HasEigenvalue
    (((E + K*t^2/2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + t • operator p).toLin') z ↔
      z = branchEnergy E K (-radius p) t ∨ z = branchEnergy E K (radius p) t
  /-- Initial derivative of the lower energy branch. -/
  tangent : HasDerivAt (branchEnergy E K (-radius p)) (-radius p) 0
  /-- The descending branch stays below the crossing on the given interval. -/
  below_crossing : ∀ t, 0 < t → t < 2 * radius p / K → branchEnergy E K (-radius p) t < E
  /-- Arbitrarily small displacements lower the energy. -/
  descent : ∀ ε > 0, ∃ t, 0 < t ∧ t < ε ∧ branchEnergy E K (-radius p) t < E
  /-- The relaxed displacement minimizes branch energy. -/
  minimum : ∀ t, branchEnergy E K (-radius p) (radius p / K) ≤ branchEnergy E K (-radius p) t
  /-- Exact energy change at the minimum. -/
  stabilization : branchEnergy E K (-radius p) (radius p / K) - E = -(p.1^2 + p.2^2)/(2*K)

/-- A nonzero perturbation splits the doublet. -/
theorem split_of_nonzero (E K : ℝ) (hK : 0 < K) {p : ℝ × ℝ} (hp : p ≠ 0) : Splits E K p := by
  have hs : 0 < p.1^2 + p.2^2 := by
    by_contra! h
    apply hp
    change p = (0,0)
    exact Prod.ext (by nlinarith [sq_nonneg p.2, sq_nonneg p.1])
      (by nlinarith [sq_nonneg p.1, sq_nonneg p.2])
  have hr := Real.sqrt_pos.mpr hs
  change 0 < radius p at hr
  have h := harmonic_instability E K (-radius p) hK (neg_lt_zero.mpr hr)
  simp only [neg_neg, neg_sq] at h
  refine ⟨hr, fun z => ?_, fun t ht z => ray_spectrum E K t ht p z,
    branch_derivative .., fun t ht hlim => ?_, fun ε hε => ?_, h.2.2.1, ?_⟩
  · simpa [doubletHamiltonian, operator, lowerSheet, upperSheet, radialEnergy] using
      doublet_eigenvalues 0 0 1 (by norm_num) p z
  · have bound := (lt_div_iff₀ hK).mp hlim
    unfold branchEnergy
    nlinarith [mul_lt_mul_of_pos_right bound ht]
  · simpa [branchEnergy] using positive_ray_descent E K (-radius p) ε hK (neg_lt_zero.mpr hr) hε
  · have hsq : (radius p)^2 = _ := Real.sq_sqrt hs.le
    rw [hsq] at h
    rw [neg_div, ← h.2.2.2.1]
    ring

/-- A nonzero real intertwiner into traceless symmetric operators selects a physical
displacement. Its spectrum and stabilization use the actual derivative on that ray. -/
theorem equivariant_displacement {W : Type} [AddCommGroup W] [Module ℝ W]
    (Q : Representation ℝ G W) (R : G →* Matrix (Fin 2) (Fin 2) ℝ)
    (S : Representation ℝ G (ℝ × ℝ))
    (hS : ∀ g p, operator (S g p) = R g * operator p * (R g)ᵀ)
    (C : IntertwiningMap Q S) (hC : C ≠ 0) (E K : ℝ) (hK : 0 < K) :
    ∃ q : W, q ≠ 0 ∧ C q ≠ 0 ∧ (∀ t : ℝ, C (t • q) = t • C q) ∧
      (∀ g, operator (C (Q g q)) = R g * operator (C q) * (R g)ᵀ) ∧ Splits E K (C q) := by
  obtain ⟨q, hq⟩ : ∃ q, C q ≠ 0 := by
    by_contra! h
    exact hC (IntertwiningMap.ext (LinearMap.ext fun q => h q))
  exact ⟨q, fun e => hq (by simp [e]), hq, fun t => C.toLinearMap.map_smul t q,
    fun g => by rw [C.isIntertwining, hS], split_of_nonzero E K hK hq⟩

/-- One of the two real combinations of a nonzero complex mode and its conjugate
is nonzero. The phase choice also covers a purely imaginary mode. -/
theorem conjugate_pair_direction {ι : Type} {v : ι → ℂ} (hv : v ≠ 0) :
    ∃ (c : ℂ) (q : ι → ℝ), q ≠ 0 ∧ ∀ i, (q i : ℂ) = c * v i + conj (c * v i) := by
  by_cases hr : (fun i => 2*(v i).re) = (0 : ι → ℝ)
  · refine ⟨Complex.I, fun i => -2*(v i).im, ?_, fun i => ?_⟩
    · intro hi
      apply hv
      funext i
      apply Complex.ext
      · have := congrFun hr i
        simpa using this
      · have := congrFun hi i
        simpa using this
    · apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]; ring
  · refine ⟨1, _, hr, fun i => ?_⟩
    apply Complex.ext <;> simp; ring

/-- If the physical matrix element on a conjugate pair is nonzero, either its
real or its imaginary component produces a real symmetry-covariant splitting ray.
The two components are supplied in real nuclear coordinates by J. -/
theorem conjugate_pair_splitting {W ι : Type} [AddCommGroup W] [Module ℝ W]
    (Q : Representation ℝ G W) (S : Representation ℝ G (ℝ × ℝ))
    (R : G →* Matrix (Fin 2) (Fin 2) ℝ)
    (hS : ∀ g p, operator (S g p) = R g * operator p * (R g)ᵀ)
    (C : IntertwiningMap Q S) (J : W →ₗ[ℝ] (ι → ℝ)) (hJ : Function.Injective J) (u w : W)
    (v : ι → ℂ) (hv : ∀ i, v i = (J u i : ℂ) + Complex.I * (J w i : ℂ))
    (hF : C u ≠ 0 ∨ C w ≠ 0) (E K : ℝ) (hK : 0 < K) :
    ∃ (c : ℂ) (q : W), q ≠ 0 ∧ J q ≠ 0 ∧ (∀ i, (J q i : ℂ) = c*v i + conj (c*v i)) ∧
      (∀ t : ℝ, C (t • q) = t • C q) ∧
      (∀ g, operator (C (Q g q)) = R g * operator (C q) * (R g)ᵀ) ∧ Splits E K (C q) := by
  rcases hF with h | h
  · refine ⟨1/2,u,fun e => h (by simp [e]),
      fun e => h (by rw [hJ (e.trans J.map_zero.symm), map_zero]),
      fun i => ?_, fun t => C.toLinearMap.map_smul t u,
      fun g => by rw [C.isIntertwining,hS], split_of_nonzero E K hK h⟩
    rw [hv]
    simp [map_ofNat]
    ring
  · refine ⟨-Complex.I/2,w,fun e => h (by simp [e]),
      fun e => h (by rw [hJ (e.trans J.map_zero.symm), map_zero]),
      fun i => ?_, fun t => C.toLinearMap.map_smul t w,
      fun g => by rw [C.isIntertwining,hS], split_of_nonzero E K hK h⟩
    rw [hv]
    simp [map_ofNat]
    ring_nf
    simp [Complex.I_sq]

end RealDoublet

end FormalChem.QuantumChemistry.JahnTeller

end
