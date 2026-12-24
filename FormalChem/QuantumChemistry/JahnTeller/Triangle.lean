import Batteries.Tactic.OpenPrivate
import FormalChem.QuantumChemistry.JahnTeller.FreeOrbit
import Mathlib.LinearAlgebra.Matrix.Permutation

/-!
# The equilateral triangle and its planar representation
-/

noncomputable section

namespace FormalChem.QuantumChemistry.JahnTeller

open Module Representation FormalChem.Structure.CharacterTables
open scoped Matrix BigOperators ComplexConjugate

open private matrix_coords from FormalChem.QuantumChemistry.JahnTeller.Selection

open private FreeOrbit.cross_orthogonal
  from FormalChem.QuantumChemistry.JahnTeller.FreeOrbit

namespace Triangle

abbrev Site := Fin 3
abbrev Displacements (k : Type) := Matrix Site Site k

/-- Positions are the three Cartesian unit vectors. Their molecular plane is
perpendicular to the threefold axis (1,1,1). -/
def position (i : Site) : Site → ℝ := fun j => if i = j then 1 else 0

theorem equilateral_nonlinear :
    (∀ i j : Site, i ≠ j → ∑ k, (position i k - position j k)^2 = 2) ∧
    (position 1 - position 0) ⨯₃ (position 2 - position 0) ≠ 0 := by
  constructor
  · intro i j h
    fin_cases i <;> fin_cases j <;> norm_num [position, Fin.sum_univ_three] at *
  · intro h
    simpa [cross_apply, position] using congrFun h 0

def sites : C3v →* Equiv.Perm Site where
  toFun
    | .r j => (Equiv.swap 0 1 * Equiv.swap 1 2) ^ j.val
    | .sr j => Equiv.swap 0 1 * (Equiv.swap 0 1 * Equiv.swap 1 2) ^ j.val
  map_one' := by decide
  map_mul' := by decide

theorem spatial_permutation (g : C3v) :
    spatialInt g = Matrix.permMatrixHom (R := ℤ) (sites g) := by revert g; decide

/-- The Cartesian vector and nuclear-site representations coincide in these axes. -/
def polar (k : Type) [Field k] : Representation k C3v (Site → k) :=
  Matrix.toLinAlgEquiv'.toMonoidHom.comp ((Matrix.permMatrixHom (R := k)).comp sites)

private theorem polar_apply {k : Type} [Field k] (g : C3v) (v : Site → k) (i : Site) :
    polar k g v i = v ((sites g).symm i) := by
  change (((sites g)⁻¹.permMatrix k) *ᵥ v) i = _
  rw [Matrix.permMatrix_mulVec]
  rfl

theorem cartesian_action (g : C3v) (v : Site → ℝ) (i : Site) :
    (c3vSpatial g).val *ᵥ v = polar ℝ g v ∧
    polar ℝ g (position i) = position (sites g i) := by
  constructor
  · change (Int.castRingHom ℝ).mapMatrix (spatialInt g) *ᵥ v =
      ((sites g)⁻¹.permMatrix ℝ) *ᵥ v
    rw [spatial_permutation]
    congr 1
    ext a b
    change (((sites g)⁻¹.permMatrix ℤ a b : ℤ) : ℝ) = (sites g)⁻¹.permMatrix ℝ a b
    simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, apply_ite]
  · ext j
    rw [polar_apply]
    simp [position, Equiv.eq_symm_apply]

/-- Rows label nuclei and columns Cartesian components. The same orthogonal
permutation acts on both indices, implementing the site and vector actions. -/
def nuclear (k : Type) [Field k] : Representation k C3v (Displacements k) where
  toFun g :=
    { toFun := fun D i j => D ((sites g).symm i) ((sites g).symm j)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_one' := by ext; simp [LinearMap.coe_mk]; rfl
  map_mul' g h := by ext; simp [LinearMap.coe_mk]; rfl

def translation {k : Type} (t : Site → k) : Displacements k := fun _ j => t j

def rotation (w : Site → ℝ) : Displacements ℝ := fun i => w ⨯₃ position i

theorem rigid_independent (t w : Site → ℝ) :
    translation t + rotation w = 0 ↔ t = 0 ∧ w = 0 := by
  constructor
  · intro h
    have entry (i j : Site) := congrArg (fun D : Displacements ℝ => D i j) h
    have ht : t = 0 := by
      ext i
      have e := entry i i
      fin_cases i <;> simpa [translation, rotation, cross_apply, position] using e
    refine ⟨ht, ?_⟩
    subst t
    have e₀ := entry 1 2
    have e₁ := entry 2 0
    have e₂ := entry 0 1
    simp [translation, rotation, cross_apply, position] at e₀ e₁ e₂
    ext i
    fin_cases i <;> assumption
  · rintro ⟨rfl,rfl⟩
    ext i j; simp [translation, rotation]

def pairing (D B : Displacements ℝ) : ℝ := ∑ i, ∑ j, D i j * B i j

/-- The three diagonal coordinates determine the symmetric displacement
matrix with zero column sums. Its rows are actual Cartesian displacements. -/
def shape {k : Type} [Field k] : (Site → k) →ₗ[k] Displacements k where
  toFun x i j := if i = j then 2*x i else (∑ l, x l) - 2*x i - 2*x j
  map_add' x y := by
    ext i j
    change (if i = j then _ else _) = ((if i = j then _ else _) : k) + ((if i = j then _ else _) : k)
    by_cases h : i = j <;> simp [h, Finset.sum_add_distrib] <;> ring
  map_smul' a x := by
    ext i j
    change (if i = j then _ else _) = a * (if i = j then _ else _)
    by_cases h : i = j <;> simp [h, Fin.sum_univ_three] <;> ring

private theorem shape_apply {k : Type} [Field k] (x : Site → k) (i j : Site) :
    shape x i j = if i = j then 2*x i else (∑ l, x l) - 2*x i - 2*x j := rfl

def internal := (shape (k := ℝ)).range

private theorem shape_injective {k : Type} [Field k] [CharZero k] :
    Function.Injective (shape (k := k)) := by
  intro x y h
  funext i
  have := congrArg (fun D : Displacements k => D i i) h
  simpa [shape_apply] using this

theorem internal_dimension : finrank ℝ internal = 3 := by
  rw [internal, LinearMap.finrank_range_of_inj shape_injective]
  simp

theorem shape_equivariant {k : Type} [Field k] (g : C3v) (x : Site → k) :
    nuclear k g (shape x) = shape (polar k g x) := by
  ext i j
  change (if _ = _ then _ else _) = (if i = j then _ else _)
  simp only [polar_apply, EmbeddingLike.apply_eq_iff_eq, Equiv.sum_comp]

theorem internal_invariant (g : C3v) {D : Displacements ℝ} (h : D ∈ internal) :
    nuclear ℝ g D ∈ internal := by
  obtain ⟨x, rfl⟩ := h
  exact ⟨_, (shape_equivariant g x).symm⟩

/-- Orthogonality uses the Cartesian mass metric (equal nuclear masses).
Rotations about any other origin differ by a uniform translation. -/
theorem internal_iff_orthogonal (D : Displacements ℝ) :
    D ∈ internal ↔ (∀ t, pairing D (translation t) = 0) ∧
      (∀ w, pairing D (rotation w) = 0) := by
  constructor
  · rintro ⟨x, rfl⟩
    constructor <;> intro v <;>
      simp [pairing, translation, rotation, position, cross_apply, shape_apply, Fin.sum_univ_three] <;> ring
  · rintro ⟨ht, hr⟩
    have t₀ := ht (position 0)
    have t₁ := ht (position 1)
    have t₂ := ht (position 2)
    have r₀ := hr (position 0)
    have r₁ := hr (position 1)
    have r₂ := hr (position 2)
    simp [pairing, translation, rotation, position, cross_apply, Fin.sum_univ_three] at t₀ t₁ t₂ r₀ r₁ r₂
    refine ⟨fun i => D i i / 2, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [shape_apply, Fin.sum_univ_three] <;> linarith

private def inverseLabels : C3v → Site → Site
  | .r j => ![![0,1,2], ![2,0,1], ![1,2,0]] j
  | .sr j => ![![1,0,2], ![0,2,1], ![2,1,0]] j

private theorem inverse_labels (g : C3v) (i : Site) : (sites g).symm i = inverseLabels g i := by
  revert g i; decide

private theorem column_label (g : C3v) : c3vColumn g =
    (match g with | .r j => ![0,1,1] j | .sr _ => 2) := by revert g; decide

private theorem orientation (g : C3v) :
    (spatialInt g).det = (match g with | .r _ => 1 | .sr _ => -1) := by revert g; decide

/-- An infinitesimal rotation transforms as an axial vector. -/
def axial (k : Type) [Field k] : Representation k C3v (Site → k) where
  toFun g := ((spatialInt g).det : k) • polar k g
  map_one' := by simp
  map_mul' g h := by simp [smul_smul, mul_comm]

theorem rigid_actions (g : C3v) (t w : Site → ℝ) :
    nuclear ℝ g (translation t) = translation (polar ℝ g t) ∧
    nuclear ℝ g (rotation w) = rotation (axial ℝ g w) := by
  constructor
  · ext i j
    exact (polar_apply g t j).symm
  · ext i j
    let v := position ((sites g).symm i)
    have act (x : Site → ℝ) := (cartesian_action g x i).1
    have hv : polar ℝ g v = position i := by
      simpa using (cartesian_action g w ((sites g).symm i)).2
    have hd : (c3vSpatial g).val.det = ((spatialInt g).det : ℝ) :=
      ((Int.castRingHom ℝ).map_det (spatialInt g)).symm
    have h := FreeOrbit.cross_orthogonal (c3vSpatial g).val
      ((Matrix.mem_orthogonalGroup_iff _ _).mp (c3vSpatial g).property) w v
    simp only [act, hv, hd] at h
    exact (polar_apply g (w ⨯₃ v) j).symm.trans (congrFun h.symm j)

private theorem polar_character (g : C3v) :
    (polar ℂ).character g = (![3,0,1] : Site → ℂ) (c3vColumn g) := by
  change LinearMap.trace ℂ _ ((sites g)⁻¹.permMatrix ℂ).toLin' = _
  rw [Matrix.trace_toLin'_eq]
  simp only [Matrix.trace, Matrix.diag_apply, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply,
    Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq]
  change (∑ i : Site, (if (sites g).symm i = i then (1 : ℂ) else 0)) = _
  simp only [inverse_labels, column_label, Fin.sum_univ_three]
  rcases g with ⟨l⟩ | ⟨l⟩ <;> fin_cases l <;> norm_num [inverseLabels]

private theorem nuclear_character (g : C3v) :
    (nuclear ℂ).character g = (![9,0,1] : Site → ℂ) (c3vColumn g) := by
  change LinearMap.trace ℂ _ _ = _
  rw [LinearMap.trace_eq_matrix_trace ℂ (Matrix.stdBasis ℂ Site Site)]
  simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type, LinearMap.toMatrix_apply,
    matrix_coords, Matrix.stdBasis_eq_single]
  change (∑ i : Site, ∑ j : Site, Matrix.single i j (1 : ℂ) ((sites g).symm i) ((sites g).symm j)) = _
  simp only [inverse_labels, Matrix.single_apply, Fin.sum_univ_three, column_label]
  rcases g with ⟨l⟩ | ⟨l⟩ <;> fin_cases l <;> norm_num [inverseLabels]

/-- Characters of the site and polar vectors, axial rotations, and all nine
displacements. The internal representation uses the three coordinates of
`shape`, whose range is exactly the rigid-motion orthogonal complement. -/
theorem displacement_characters (g : C3v) :
    let p := (polar ℂ).character g
    let a := (axial ℂ).character g
    let n := (nuclear ℂ).character g
    p = (![3,0,1] : Site → ℂ) (c3vColumn g) ∧
    a = ((spatialInt g).det : ℂ) * p ∧ a = (![3,0,-1] : Site → ℂ) (c3vColumn g) ∧
    n = p * p ∧ n = (![9,0,1] : Site → ℂ) (c3vColumn g) ∧ n - p - a = p ∧
    p = (c3vRep 0).character g + (c3vRep 2).character g ∧
    a = (c3vRep 1).character g + (c3vRep 2).character g := by
  have ha : (axial ℂ).character g = ((spatialInt g).det : ℂ) * (polar ℂ).character g := by
    change LinearMap.trace ℂ _ (((spatialInt g).det : ℂ) • polar ℂ g) = _
    rw [map_smul]; rfl
  simp only [ha, polar_character, nuclear_character, c3v_character_entries, orientation, column_label]
  rcases g with ⟨l⟩ | ⟨l⟩ <;> fin_cases l <;> norm_num [c3vTable]

/-- Restriction of the nine Cartesian displacements to the internal subspace. -/
noncomputable def vibrations (k : Type) [Field k] :
    Representation k C3v (shape (k := k)).range :=
  (⟨shape.range, fun g _ ⟨x,hx⟩ => hx ▸ ⟨_, (shape_equivariant g x).symm⟩⟩ :
    Subrepresentation (nuclear k)).toRepresentation

private def shapeEquiv {k : Type} [Field k] [CharZero k] : (polar k).Equiv (vibrations k) :=
  Representation.Equiv.mk (LinearEquiv.ofInjective shape shape_injective) fun g =>
    LinearMap.ext fun x => Subtype.ext (shape_equivariant g x).symm

theorem internal_character (g : C3v) :
    (vibrations ℂ).character g = (![3,0,1] : Site → ℂ) (c3vColumn g) ∧
    (vibrations ℂ).character g =
      (nuclear ℂ).character g - (polar ℂ).character g - (axial ℂ).character g := by
  rw [← char_iso shapeEquiv]
  exact ⟨polar_character g, (displacement_characters g).2.2.2.2.2.1.symm⟩

/-- Equal-length orthogonal basis (1,1,-2), (√3,-√3,0) for the E
coordinate plane. Its entries are internal shape coordinates. -/
def frame {k : Type} [Field k] (t : k) : (Fin 2 → k) →ₗ[k] (Site → k) where
  toFun q := ![q 0 + t*q 1, q 0 - t*q 1, -2*q 0]
  map_add' q p := by ext i; fin_cases i <;> simp <;> ring
  map_smul' a q := by ext i; fin_cases i <;> simp <;> ring

private theorem frame_apply {k : Type} [Field k] (t : k) (q : Fin 2 → k) :
    frame t q = ![q 0 + t*q 1, q 0 - t*q 1, -2*q 0] := rfl

private theorem frame_injective {k : Type} [Field k] [CharZero k] {t : k} (ht : t ≠ 0) :
    Function.Injective (frame t) := by
  intro x y h
  have h₂ := congrFun h 2
  have h₀ := congrFun h 0
  simp [frame_apply] at h₂ h₀
  ext i
  fin_cases i
  · exact h₂
  · simpa [h₂, ht] using h₀

def breathing : Submodule ℝ (Displacements ℝ) :=
  (shape.comp (LinearMap.pi fun _ : Site => LinearMap.id (R := ℝ) (M := ℝ))).range

def doubletModes : Submodule ℝ (Displacements ℝ) := (shape.comp (frame (Real.sqrt 3))).range

theorem mode_dimensions : finrank ℝ breathing = 1 ∧ finrank ℝ doubletModes = 2 := by
  constructor
  · unfold breathing
    rw [LinearMap.finrank_range_of_inj (f := shape.comp _) (fun _ _ h => congrFun (shape_injective h) 0)]
    simp
  · unfold doubletModes
    rw [LinearMap.finrank_range_of_inj (f := shape.comp (frame (Real.sqrt 3)))
      (fun _ _ h => frame_injective (by positivity : Real.sqrt 3 ≠ 0) (shape_injective h))]
    simp

/-- Every internal displacement splits uniquely into a uniform dilation and
two real E amplitudes. The breathing matrix is proportional to the positions
relative to the centroid. -/
theorem internal_normal_coordinates (D : Displacements ℝ) :
    D ∈ internal ↔ ∃! p : ℝ × (Fin 2 → ℝ),
      D = shape ((fun _ => p.1) + frame (Real.sqrt 3) p.2) := by
  have ht : (Real.sqrt 3)^2 = 3 := Real.sq_sqrt (by norm_num)
  constructor
  · rintro ⟨x, rfl⟩
    let b := (x 0 + x 1 + x 2)/3
    let q : Fin 2 → ℝ := ![(x 0 + x 1 - 2*x 2)/6, (x 0-x 1)*Real.sqrt 3/6]
    have hx : x = (fun _ => b) + frame (Real.sqrt 3) q := by
      ext i
      fin_cases i <;> simp [frame_apply, b, q] <;> ring_nf <;> rw [ht] <;> ring
    refine ⟨(b,q), congrArg shape hx, ?_⟩
    rintro ⟨c,v⟩ hv
    have e := shape_injective hv
    have e₀ := congrFun e 0
    have e₁ := congrFun e 1
    have e₂ := congrFun e 2
    simp [frame_apply] at e₀ e₁ e₂
    apply Prod.ext
    · dsimp [b]; linarith
    · ext i
      fin_cases i <;> simp [q]
      · linarith
      · linear_combination (Real.sqrt 3)/6 * (e₁ - e₀) - v 1/3 * ht
  · rintro ⟨p, hp, _⟩
    exact ⟨_, hp.symm⟩

theorem breathing_radial (b : ℝ) (i j : Site) :
    shape (fun _ => b) i j = 3*b*(position i j - 1/3) := by
  by_cases h : i = j <;> simp [shape_apply, position, h] <;> ring

theorem breathing_fixed (g : C3v) {D : Displacements ℝ} (h : D ∈ breathing) :
    nuclear ℝ g D = D := by
  obtain ⟨b, rfl⟩ := h
  change nuclear ℝ g (shape (fun _ => b)) = shape (fun _ => b)
  rw [shape_equivariant]
  exact congrArg shape (funext fun i => polar_apply g (fun _ => b) i)

private def planarAction {k : Type} [Field k] (t : k) : C3v → Matrix (Fin 2) (Fin 2) k
  | .r j => ![1, !![-1/2,t/2; -t/2,-1/2], !![-1/2,-t/2; t/2,-1/2]] j
  | .sr j => ![!![1,0; 0,-1], !![-1/2,t/2; t/2,1/2], !![-1/2,-t/2; -t/2,1/2]] j

private theorem frame_covariance {k : Type} [Field k] [CharZero k] {t : k} (ht : t^2 = 3)
    (g : C3v) (q : Fin 2 → k) :
    frame t (planarAction t g *ᵥ q) = polar k g (frame t q) := by
  have rotation (j : ZMod 3) : frame t (planarAction t (.r j) *ᵥ q) =
      polar k (.r j) (frame t q) := by
    ext i
    rw [polar_apply, inverse_labels]
    fin_cases j <;> fin_cases i <;>
      simp [frame_apply, planarAction, inverseLabels, dotProduct, Fin.sum_univ_two] <;>
      ring_nf <;> rw [ht] <;> ring
  have mirror (v : Fin 2 → k) : frame t (planarAction t (.sr 0) *ᵥ v) =
      polar k (.sr 0) (frame t v) := by
    ext i
    rw [polar_apply, inverse_labels]
    fin_cases i <;> simp [frame_apply, planarAction, inverseLabels, dotProduct, Fin.sum_univ_two,
      sub_eq_add_neg]
  cases g with
  | r j => exact rotation j
  | sr j =>
    have factor : planarAction t (.sr j) = planarAction t (.sr 0) * planarAction t (.r j) := by
      fin_cases j <;> simp [planarAction, neg_div]
    rw [factor, ← Matrix.mulVec_mulVec, mirror, rotation, ← mul_apply_eq_comp, ← map_mul,
      DihedralGroup.sr_mul_r, zero_add]

private theorem parameter_ne_zero {k : Type} [Field k] [CharZero k] {t : k} (ht : t^2 = 3) :
    t ≠ 0 := by rintro rfl; norm_num at ht

/-- The orthogonal E orbital action in the same two planar axes. -/
def planar {k : Type} [Field k] [CharZero k] (t : k) (ht : t^2 = 3) :
    C3v →* Matrix (Fin 2) (Fin 2) k where
  toFun := planarAction t
  map_one' := rfl
  map_mul' g h := by
    apply Matrix.toLin'.injective
    apply LinearMap.ext
    intro q
    apply frame_injective (parameter_ne_zero ht)
    simp only [Matrix.toLin'_apply, ← Matrix.mulVec_mulVec, frame_covariance ht, map_mul]
    rfl

private def planarTensor {k : Type} [Field k] (q : Fin 2 → k) : Matrix (Fin 2) (Fin 2) k :=
  !![q 0,-q 1; -q 1,-q 0]

private theorem planar_tensor {k : Type} [Field k] [CharZero k] {t : k} (ht : t^2 = 3)
    (g : C3v) (q : Fin 2 → k) :
    planarTensor (planarAction t g *ᵥ q) = planarAction t g * planarTensor q * (planarAction t g)ᵀ := by
  -- Covariance is multiplicative, so it suffices to check a rotation and a mirror.
  let R := planar t ht
  let P (x : C3v) := ∀ v, planarTensor (R x *ᵥ v) = R x * planarTensor v * (R x)ᵀ
  have mul {x y : C3v} (hx : P x) (hy : P y) : P (x * y) := by
    intro v
    rw [map_mul, ← Matrix.mulVec_mulVec, hx, hy, Matrix.transpose_mul]
    simp only [Matrix.mul_assoc]
  have rot : P (.r 1) := by
    intro v
    let A : Matrix (Fin 2) (Fin 2) k := !![-1/2,t/2; -t/2,-1/2]
    change planarTensor (A *ᵥ v) = A * planarTensor v * Aᵀ
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A, planarTensor, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;>
      ring_nf <;> rw [ht] <;> ring
  have mirror : P (.sr 0) := by
    intro v
    let A : Matrix (Fin 2) (Fin 2) k := !![1,0; 0,-1]
    change planarTensor (A *ᵥ v) = A * planarTensor v * Aᵀ
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A, planarTensor, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have rotation (j : ZMod 3) : P (.r j) := by
    rw [← ZMod.natCast_zmod_val j, ← DihedralGroup.r_one_pow]
    generalize j.val = n
    induction n with
    | zero => intro v; simp
    | succ n ih => rw [pow_succ]; exact mul ih rot
  suffices P g from this q
  cases g with
  | r j => exact rotation j
  | sr j => simpa only [DihedralGroup.sr_mul_r, zero_add] using mul mirror (rotation j)

end Triangle

end FormalChem.QuantumChemistry.JahnTeller

end
