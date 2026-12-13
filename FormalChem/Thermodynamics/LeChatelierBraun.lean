import FormalChem.Thermodynamics.HeatCapacityRelations
import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Le Chatelier and Le Chatelier–Braun in local linear response

Reference: H. B. Callen, *Thermodynamics and an Introduction to Thermostatistics*,
2nd ed. (1985), §§8-4–8-5. In energy variables the force increment is `dP = M dX`,
where `M` is the Hessian at the equilibrium. Positive definiteness is the local
stability hypothesis on the independent coordinates. Strict convexity alone
can allow zero curvature at a point.

**stage2_catalog_fix (CAT-THERMO-008, KT3).** For imposed primary displacement,
relaxation at fixed secondary force reduces the primary stiffness from `A` to
`S = A - B D⁻¹ Bᵀ`. For imposed primary force it increases the susceptibility
from `A⁻¹` to `S⁻¹`. The constrained experiment fixes the secondary displacement.
Nonzero coupling gives a nonzero positive semidefinite stiffness difference.
Strict reduction in every direction requires injectivity of `Bᵀ` on displacements.

Matrices use the Löwner order. In the semidefinite case Mathlib's total matrix
inverse is zero on singular matrices. A physical inverse response on the whole
space requires a nonsingular Hessian.
-/

namespace FormalChem.Thermodynamics.LeChatelierBraun

open Matrix
open scoped MatrixOrder
noncomputable section

variable {n p q : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}

/-- The susceptibility of a locally stable energy Hessian. -/
theorem susceptibility_posDef (hM : M.PosDef) :
    M⁻¹.IsSymm ∧ M⁻¹.PosDef ∧ ∀ i, 0 < M⁻¹ i i :=
  ⟨hM.inv.isHermitian.isSymm, hM.inv, fun _ => hM.inv.diag_pos⟩

theorem susceptibility_posSemidef (hM : M.PosSemidef) :
    M⁻¹.IsSymm ∧ M⁻¹.PosSemidef :=
  ⟨hM.inv.isHermitian.isSymm, hM.inv⟩

/-- Reciprocity and nonnegative work for admissible responses, including singular Hessians. -/
theorem semidefinite_response (hM : M.PosSemidef) {u v p q : Fin n → ℝ}
    (hp : p = M *ᵥ u) (hq : q = M *ᵥ v) : u ⬝ᵥ q = v ⬝ᵥ p ∧ 0 ≤ u ⬝ᵥ p := by
  subst p
  subst q
  exact ⟨hM.isHermitian.isSymm.dotProduct_mulVec_comm, by simpa using hM.dotProduct_mulVec_nonneg u⟩

/-- Solve the linearized force law for the extensive increment. -/
theorem extensive_response (hM : M.PosDef) {dX dP : Fin n → ℝ}
    (h : dP = M *ᵥ dX) : M⁻¹ *ᵥ dP = dX := by
  let := hM.isUnit.invertible
  exact inv_mulVec_eq_vec h

/-- Conjugate forces in independent extensive coordinates. -/
def energyForces (U : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  fderiv ℝ U x (Pi.single i 1)

/-- The Jacobian of the conjugate forces is the Hessian in the coordinate basis. -/
def energyHessian (U : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :=
  LinearMap.toMatrix' (fderiv ℝ (energyForces U) x).toLinearMap

theorem potential_response {U : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hU : ContDiffAt ℝ 2 U x) (hM : (energyHessian U x).PosDef) (dX : Fin n → ℝ) :
    HasFDerivAt (energyForces U) (fderiv ℝ (energyForces U) x) x ∧
    (energyHessian U x)⁻¹ *ᵥ (fderiv ℝ (energyForces U) x dX) = dX := by
  constructor
  · apply DifferentiableAt.hasFDerivAt
    apply differentiableAt_pi.mpr
    intro i
    exact ((ContinuousLinearMap.apply ℝ ℝ (Pi.single i 1)).differentiableAt).comp x
      ((hU.fderiv_right (m := 1) (by decide)).differentiableAt_one)
  · apply extensive_response hM
    simp [energyHessian]

theorem single_force_response (hM : M.PosDef) (i : Fin n) {t : ℝ} (ht : 0 < t) :
    (M⁻¹ *ᵥ Pi.single i t) i = M⁻¹ i i * t ∧ 0 < (M⁻¹ *ᵥ Pi.single i t) i := by
  have he : (M⁻¹ *ᵥ Pi.single i t) i = M⁻¹ i i * t := dotProduct_single _ _ _
  exact ⟨he, he ▸ mul_pos hM.inv.diag_pos ht⟩

theorem response_work_pos (hM : M.PosDef) {dP : Fin n → ℝ} (h : dP ≠ 0) :
    0 < dP ⬝ᵥ (M⁻¹ *ᵥ dP) := by
  simpa using hM.inv.dotProduct_mulVec_pos h

variable {A : Matrix (Fin p) (Fin p) ℝ} {B : Matrix (Fin p) (Fin q) ℝ}
  {D : Matrix (Fin q) (Fin q) ℝ}

abbrev schur (A : Matrix (Fin p) (Fin p) ℝ) (B : Matrix (Fin p) (Fin q) ℝ)
    (D : Matrix (Fin q) (Fin q) ℝ) := A - B * D⁻¹ * Bᵀ

private theorem secondary_posDef (h : (fromBlocks A B Bᵀ D).PosDef) : D.PosDef :=
  h.submatrix Sum.inr_injective

/-- Solve the secondary equation at fixed secondary force, then substitute in the first. -/
theorem relaxed_force (h : (fromBlocks A B Bᵀ D).PosDef)
    {u : Fin p → ℝ} {v : Fin q → ℝ} (hv : Bᵀ *ᵥ u + D *ᵥ v = 0) :
    v = -(D⁻¹ *ᵥ (Bᵀ *ᵥ u)) ∧ A *ᵥ u + B *ᵥ v = schur A B D *ᵥ u := by
  let := (secondary_posDef h).isUnit.invertible
  have he := inv_mulVec_eq_vec (A := D) (neg_eq_of_add_eq_zero_right hv)
  rw [mulVec_neg] at he
  refine ⟨he.symm, ?_⟩
  rw [he.symm, mulVec_neg, schur, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, sub_eq_add_neg]

private theorem schur_posDef_iff (hD : D.PosDef) :
    (fromBlocks A B Bᵀ D).PosDef ↔ (schur A B D).PosDef := by
  let := hD.isUnit.invertible
  have hps := PosDef.fromBlocks₂₂ A B hD
  simp only [conjTranspose_eq_transpose_of_trivial] at hps
  have hu := isUnit_fromBlocks_iff_of_invertible₂₂ (A := A) (B := B) (C := Bᵀ) (D := D)
  rw [invOf_eq_nonsing_inv] at hu
  exact ⟨fun h => (hps.mp h.posSemidef).posDef_iff_isUnit.mpr (hu.mp h.isUnit),
    fun h => (hps.mpr h.posSemidef).posDef_iff_isUnit.mpr (hu.mpr h.isUnit)⟩

theorem relaxed_stiffness_bounds (h : (fromBlocks A B Bᵀ D).PosDef) :
    (schur A B D).PosDef ∧ schur A B D ≤ A := by
  have hD := secondary_posDef h
  refine ⟨(schur_posDef_iff hD).mp h, ?_⟩
  rw [Matrix.le_iff, schur, sub_sub_cancel]
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    hD.inv.posSemidef.mul_mul_conjTranspose_same B

/-- Strict reduction occurs precisely in directions that drive a secondary force. -/
theorem stiffness_drop_pos_iff (h : (fromBlocks A B Bᵀ D).PosDef) (u : Fin p → ℝ) :
    0 < u ⬝ᵥ ((A - schur A B D) *ᵥ u) ↔ Bᵀ *ᵥ u ≠ 0 := by
  have he : u ⬝ᵥ ((A - schur A B D) *ᵥ u) =
      (Bᵀ *ᵥ u) ⬝ᵥ (D⁻¹ *ᵥ (Bᵀ *ᵥ u)) := by
    simp only [schur, sub_sub_cancel, ← mulVec_mulVec, dotProduct_mulVec u, mulVec_transpose]
  rw [he]
  exact ⟨fun hp hz => by simp [hz] at hp, fun hu => by
    simpa using (secondary_posDef h).inv.dotProduct_mulVec_pos hu⟩

/-- Nonzero coupling gives strict inequality in the partial order. -/
theorem relaxed_stiffness_lt (h : (fromBlocks A B Bᵀ D).PosDef) (hB : B ≠ 0) :
    schur A B D < A := by
  refine lt_of_le_of_ne (relaxed_stiffness_bounds h).2 fun he => hB ?_
  ext i j
  have hz : Bᵀ *ᵥ Pi.single i 1 = 0 := by
    by_contra hn
    have hp := (stiffness_drop_pos_iff h _).mpr hn
    simp [he] at hp
  simpa [mulVec_single_one, col_apply] using congrFun hz j

theorem stiffness_drop_posDef (h : (fromBlocks A B Bᵀ D).PosDef)
    (hB : Function.Injective Bᵀ.mulVec) : (A - schur A B D).PosDef := by
  apply PosDef.of_dotProduct_mulVec_pos (Matrix.le_iff.mp (relaxed_stiffness_bounds h).2).isHermitian
  intro u hu
  simpa using (stiffness_drop_pos_iff h u).mpr (fun hz => hu (hB (hz.trans (mulVec_zero _).symm)))

/-- The primary block of the full susceptibility is exactly the inverse relaxed stiffness. -/
theorem susceptibility_block (h : (fromBlocks A B Bᵀ D).PosDef) :
    (fromBlocks A B Bᵀ D)⁻¹.toBlocks₁₁ = (schur A B D)⁻¹ := by
  let := (secondary_posDef h).isUnit.invertible
  let := h.isUnit.invertible
  let := invertibleOfFromBlocks₂₂Invertible A B Bᵀ D
  simpa only [invOf_eq_nonsing_inv, toBlocks_fromBlocks₁₁] using
    congrArg toBlocks₁₁ (invOf_fromBlocks₂₂_eq A B Bᵀ D)

theorem relaxed_susceptibility_bounds (h : (fromBlocks A B Bᵀ D).PosDef) :
    A⁻¹ ≤ (schur A B D)⁻¹ := by
  have hA : A.PosDef := h.submatrix Sum.inl_injective
  let := hA.isUnit.invertible
  let := h.isUnit.invertible
  let := invertibleOfFromBlocks₁₁Invertible A B Bᵀ D
  have he := congrArg toBlocks₁₁ (invOf_fromBlocks₁₁_eq A B Bᵀ D)
  simp only [invOf_eq_nonsing_inv, toBlocks_fromBlocks₁₁] at he
  have hp := (PosDef.fromBlocks₁₁ B D hA).mp (by
    simpa only [conjTranspose_eq_transpose_of_trivial] using h.posSemidef)
  have hc := hp.inv.mul_mul_conjTranspose_same (A⁻¹ * B)
  rw [← susceptibility_block h, he, Matrix.le_iff, add_sub_cancel_left]
  rw [conjTranspose_mul, hA.inv.isHermitian.eq] at hc
  simpa only [conjTranspose_eq_transpose_of_trivial,
    Matrix.mul_assoc] using hc

/-- Two scalar coordinates, represented by one primary and one secondary index. -/
abbrev scalarBlock (a : ℝ) : Matrix (Fin 1) (Fin 1) ℝ := of fun _ _ => a

abbrev responseMatrix (a b d : ℝ) :=
  fromBlocks (scalarBlock a) (scalarBlock b) (scalarBlock b)ᵀ (scalarBlock d)

private theorem scalar_schur (a b d : ℝ) :
    schur (scalarBlock a) (scalarBlock b) (scalarBlock d) = scalarBlock (a - b ^ 2 / d) := by
  ext i j
  simp [schur, Matrix.mul_apply, scalarBlock, Ring.inverse_eq_inv, div_eq_mul_inv, pow_two,
    mul_right_comm]

private theorem scalar_posDef {a : ℝ} : (scalarBlock a).PosDef ↔ 0 < a := by
  have he : scalarBlock a = diagonal (fun _ => a) := by
    ext i j
    simp [scalarBlock, Subsingleton.elim i j]
  simp [he, posDef_diagonal_iff]

theorem responseMatrix_posDef_iff {a b d : ℝ} :
    (responseMatrix a b d).PosDef ↔ 0 < d ∧ 0 < a - b ^ 2 / d := by
  constructor
  · intro h
    exact ⟨scalar_posDef.mp (secondary_posDef h),
      scalar_posDef.mp (scalar_schur a b d ▸ (relaxed_stiffness_bounds h).1)⟩
  · rintro ⟨hd, hs⟩
    apply (schur_posDef_iff (scalar_posDef.mpr hd)).mpr
    rw [scalar_schur]
    exact scalar_posDef.mpr hs

/-- Both scalar response inequalities and the measured primary entry of the full inverse. -/
theorem two_coordinate_bounds {a b d : ℝ} (h : (responseMatrix a b d).PosDef) :
    0 < a - b ^ 2 / d ∧ a - b ^ 2 / d ≤ a ∧
    a⁻¹ ≤ (a - b ^ 2 / d)⁻¹ ∧
    (responseMatrix a b d)⁻¹ (.inl 0) (.inl 0) = (a - b ^ 2 / d)⁻¹ := by
  have hk := relaxed_stiffness_bounds h
  have hc := relaxed_susceptibility_bounds h
  have he := susceptibility_block h
  rw [scalar_schur] at hk hc he
  refine ⟨scalar_posDef.mp hk.1, ?_, ?_, ?_⟩
  · exact sub_nonneg.mp ((Matrix.le_iff.mp hk.2).diag_nonneg (i := 0))
  · have hd := (Matrix.le_iff.mp hc).diag_nonneg (i := 0)
    simpa [Matrix.sub_apply, scalarBlock, Ring.inverse_eq_inv] using hd
  · simpa [responseMatrix, scalarBlock, Ring.inverse_eq_inv, toBlocks₁₁] using
      congrFun (congrFun he 0) 0

open Chemlib.Thermodynamics.MaxwellRelations HeatCapacityRelations Filter
open scoped Topology

variable {F v : Field} {x : State}

/-- In conjugate coordinates `(T, -p)`, the diagonal compliances are `Cp/T` and
`V κT`, and the coupling is `V α`. Fixing volume gives the Schur complement `Cv/T`. -/
theorem heatCapacity_schur (hF : ContDiffAt ℝ 2 F x) (c : VolumeBranch F v x)
    (hT : 0 < x.1) (hV : 0 < x.2) (hκ : 0 < isothermalCompressibility F v x) :
    cp F v x / x.1 - (x.2 * expansion F v x) ^ 2 / (x.2 * isothermalCompressibility F v x) =
      cv F x / x.1 := by
  have hm := mayer_identity hF c hV.ne'
  field_simp [hT.ne', hV.ne', hκ.ne'] at hm ⊢
  linear_combination hm

theorem heatCapacity_difference_nonneg (hF : ContDiffAt ℝ 2 F x) (c : VolumeBranch F v x)
    (hT : 0 < x.1) (hV : 0 < x.2) (hCv : 0 < cv F x) (hκ : 0 < isothermalCompressibility F v x) :
    0 ≤ cp F v x - cv F x := by
  have he := heatCapacity_schur hF c hT hV hκ
  have h := two_coordinate_bounds (responseMatrix_posDef_iff.mpr
    ⟨mul_pos hV hκ, he.symm ▸ div_pos hCv hT⟩)
  exact sub_nonneg.mpr ((div_le_div_iff_of_pos_right hT).mp (he ▸ h.2.1))

variable {t : ℝ → ℝ}

/-- Interchanging the two coordinates fixes entropy and gives the Schur complement `V κS`. -/
theorem compressibility_schur (hF : ContDiffAt ℝ 2 F x) (c : VolumeBranch F v x)
    (hT : 0 < x.1) (hV : 0 < x.2) (hCv : 0 < cv F x) (hκ : 0 < isothermalCompressibility F v x)
    (ht : DifferentiableAt ℝ t (pressure F x)) (h₀ : t (pressure F x) = x.1)
    (hs : (fun p => entropy F (fromTP v (t p, p))) =ᶠ[𝓝 (pressure F x)] fun _ => entropy F x) :
    x.2 * isothermalCompressibility F v x - (x.2 * expansion F v x) ^ 2 / (cp F v x / x.1) =
      x.2 * adiabaticCompressibility F v t x := by
  have hCp := hCv.trans_le (cv_le_cp hF c hT hV hκ)
  have hm := mayer_identity hF c hV.ne'
  have hr := cp_mul_adiabaticCompressibility hF c ht h₀ hs
  field_simp [hκ.ne'] at hm
  field_simp [hT.ne', hCp.ne']
  linear_combination hm - hr

theorem compressibility_difference_nonneg (hF : ContDiffAt ℝ 2 F x) (c : VolumeBranch F v x)
    (hT : 0 < x.1) (hV : 0 < x.2) (hCv : 0 < cv F x) (hκ : 0 < isothermalCompressibility F v x)
    (ht : DifferentiableAt ℝ t (pressure F x)) (h₀ : t (pressure F x) = x.1)
    (hs : (fun p => entropy F (fromTP v (t p, p))) =ᶠ[𝓝 (pressure F x)] fun _ => entropy F x) :
    0 ≤ isothermalCompressibility F v x - adiabaticCompressibility F v t x := by
  have hCp := hCv.trans_le (cv_le_cp hF c hT hV hκ)
  have hr := cp_mul_adiabaticCompressibility hF c ht h₀ hs
  have hKs := pos_of_mul_pos_right (hr.symm ▸ mul_pos hCv hκ) hCp.le
  have he := compressibility_schur hF c hT hV hCv hκ ht h₀ hs
  have h := two_coordinate_bounds (responseMatrix_posDef_iff.mpr
    ⟨div_pos hCp hT, he.symm ▸ mul_pos hV hKs⟩)
  exact sub_nonneg.mpr ((mul_le_mul_iff_right₀ hV).mp (he ▸ h.2.1))

end
end FormalChem.Thermodynamics.LeChatelierBraun
