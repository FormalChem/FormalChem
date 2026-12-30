module

public import FormalChem.QuantumChemistry.JahnTeller.Triangle

/-!
# Nuclear stabilizers and tetrahedral displacements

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

namespace OrbitStabilizer
open MulAction FreeOrbit

variable {X : Type} [Fintype X] [MulAction G X]

open Classical in
/-- Permutation character as the number of fixed sites. -/
theorem permutation_character (g : G) :
    (ofMulAction ℂ G X).character g = ∑ x : X, if g • x = x then 1 else 0 := by
  rw [Representation.character, LinearMap.trace_eq_matrix_trace ℂ (MonoidAlgebra.basis X ℂ)]
  simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply, MonoidAlgebra.basis_apply,
    ofMulAction_single]
  change (∑ x : X, (Finsupp.single (g • x) (1 : ℂ)) x) = _
  simp [Finsupp.single_apply, eq_comm]

open Classical in
/-- The fixed-coset formula for induction, with s choosing a transporter from
the representative x to each site. Its conjugated element belongs to Stab(x). -/
def inducedCharacter (x : X) (s : X → G) (hs : ∀ y, s y • x = y)
    (χ : stabilizer G x → ℂ) (g : G) : ℂ :=
  ∑ y : X, if h : g • y = y then χ ⟨(s y)⁻¹ * g * s y, by
    change ((s y)⁻¹ * g * s y) • x = x
    simp only [mul_smul, hs, h]
    exact (inv_smul_eq_iff).2 (hs y).symm⟩ else 0

open Classical in
/-- The Cartesian character equals the induced stabilizer character. -/
theorem orbit_induced_character (T : G →* SpatialMatrix) (x : X) (s : X → G)
    (hs : ∀ y, s y • x = y) (g : G) :
    (cartesian X T).character g =
      inducedCharacter x s hs (fun h => (polar T).character h.val) g := by
  rw [FreeOrbit.cartesian_character, permutation_character, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro y _
  by_cases h : g • y = y
  · simp only [h, ↓reduceIte, one_mul]
    simpa using ((polar T).char_conj g (s y)⁻¹).symm
  · simp [h]

variable [Fintype G]

open Classical in
private theorem weighted_sites (T : G →* SpatialMatrix) (i : IrrepIndex G) :
    characterInner (Representation.character (model i).ρ) (cartesian X T).character =
      (Nat.card G : ℂ)⁻¹ * ∑ x : X, ∑ h : stabilizer G x,
        conj ((Representation.character (model i).ρ) h.val) * (polar T).character h.val := by
  unfold characterInner
  congr 1
  simp_rw [FreeOrbit.cartesian_character, permutation_character, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_zero]
  rw [← Finset.sum_filter]
  exact Finset.sum_subtype (p := fun g : G => g ∈ stabilizer G x) _
    (fun g => by simp [mem_stabilizer_iff]) _

open Classical in
private theorem orbit_weight (f : G → ℂ) (hf : ∀ g k, f (k * g * k⁻¹) = f g)
    (x : X) :
    (Nat.card G : ℂ)⁻¹ * (∑ y : orbit G x, ∑ h : stabilizer G (y : X), f h.val) =
      (Nat.card (stabilizer G x) : ℂ)⁻¹ * ∑ h : stabilizer G x, f h.val := by
  have each (y : orbit G x) :
      ∑ h : stabilizer G (y : X), f h.val = ∑ h : stabilizer G x, f h.val := by
    obtain ⟨k, hk⟩ := y.property
    symm
    apply Fintype.sum_equiv (stabilizerEquivStabilizer hk.symm).toEquiv
    intro h
    rw [MulEquiv.toEquiv_eq_coe]
    change f h.val = f ((stabilizerEquivStabilizer hk.symm h : stabilizer G y.val) : G)
    rw [stabilizerEquivStabilizer_apply]
    exact (hf _ _).symm
  simp_rw [each]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card]
  rw [← card_orbit_mul_card_stabilizer_eq_card_group G x, Nat.cast_mul]
  let : Nonempty (orbit G x) := ⟨⟨x, mem_orbit_self x⟩⟩
  field_simp [NeZero.ne (Fintype.card (orbit G x) : ℂ),
    NeZero.ne (Fintype.card (stabilizer G x) : ℂ)]

open Classical in
/-- Inner product of the restricted orbital and polar characters on the site stabilizer. -/
def stabilizerAverage (T : G →* SpatialMatrix) (x : X) (i : IrrepIndex G) : ℂ :=
  characterInner (fun h : stabilizer G x => (Representation.character (model i).ρ) h.val)
    (fun h => (polar T).character h.val)

-- Retain the public enumeration parameters used by the finite sums in the proofs.
set_option linter.unusedFintypeInType false in
open Classical in
/-- Orbit multiplicity as a stabilizer character average. -/
theorem orbit_reciprocity (T : G →* SpatialMatrix) (x : X)
    (transitive : ∀ y : X, y ∈ orbit G x) (i : IrrepIndex G) :
    (multiplicity i (cartesian X T) : ℂ) = stabilizerAverage T x i := by
  rw [← character_multiplicity, weighted_sites]
  let e : X ≃ orbit G x := ⟨fun y => ⟨y, transitive y⟩, Subtype.val, fun _ => rfl, fun _ => rfl⟩
  let f := fun g : G => conj ((Representation.character (model i).ρ) g) * (polar T).character g
  have h := orbit_weight f (fun g k => by simp [f, Representation.char_conj]) x
  convert h using 2
  · exact Fintype.sum_equiv e _ _ (fun _ => rfl)
  · rfl

open Classical in
/-- Applied to a single orbit in a possibly intransitive molecule, the induction
and reciprocity formulas require no choice of transporter from the caller. -/
theorem single_orbit (T : G →* SpatialMatrix) (x : X) (i : IrrepIndex G) :
    let Y := orbit G x
    let a : Y := ⟨x, mem_orbit_self x⟩
    (∃ (s : Y → G) (hs : ∀ y, s y • a = y), (cartesian Y T).character =
      inducedCharacter a s hs (fun h => (polar T).character h.val)) ∧
    (multiplicity i (cartesian Y T) : ℂ) = stabilizerAverage T a i := by
  dsimp only
  let a : orbit G x := ⟨x, mem_orbit_self x⟩
  have trans (y : orbit G x) : ∃ g : G, g • a = y := MulAction.exists_smul_eq G a y
  choose s hs using trans
  refine ⟨⟨s, hs, funext (orbit_induced_character T a s hs)⟩, ?_⟩
  exact orbit_reciprocity T a (fun y => ⟨s y, hs y⟩) i

open Classical in
/-- Each distinct nuclear orbit contributes one stabilizer average. The two
rigid characters are removed once for a noncollinear configuration. -/
theorem vibration_multiplicity (T : G →* SpatialMatrix) (ht : ∀ g, (T g)ᵀ = T g⁻¹)
    (r : X → Fin 3 → ℝ) (hr : ∀ g x, r (g • x) = T g *ᵥ r x) (hn : Nonlinear r)
    (i : IrrepIndex G) :
    (multiplicity i (vibrations T ht r hr) : ℂ) =
      (∑ o : orbitRel.Quotient G X, characterInner
        (fun h : stabilizer G o.out => (Representation.character (model i).ρ) h.val)
        (fun h => (polar T).character h.val)) -
      multiplicity i (polar T) - multiplicity i (axial T) := by
  let f := fun g : G => conj ((Representation.character (model i).ρ) g) * (polar T).character g
  let w := fun x : X => ∑ h : stabilizer G x, f h.val
  have partition : ∑ x : X, w x = ∑ o : orbitRel.Quotient G X, ∑ y : orbit G o.out, w y.val := by
    rw [← Fintype.sum_sigma (fun z : (o : orbitRel.Quotient G X) × orbit G o.out => w z.2.val)]
    exact Fintype.sum_equiv (selfEquivSigmaOrbits G X) _ _ (fun _ => rfl)
  have hc := weighted_sites (X := X) T i
  change _ = _ * ∑ x : X, w x at hc
  rw [partition, Finset.mul_sum] at hc
  simp_rw [show ∀ o : orbitRel.Quotient G X, (Nat.card G : ℂ)⁻¹ *
      (∑ y : orbit G o.out, w y.val) = _ from fun o =>
      orbit_weight f (fun g k => by simp [f, Representation.char_conj]) o.out] at hc
  have add := FreeOrbit.multiplicities_add _ _ _
    (FreeOrbit.quotient_character (rigidMap T ht r hr) (FreeOrbit.rigid_inj T ht r hr hn)) i
  have prod := FreeOrbit.multiplicities_add _ _ _ (FreeOrbit.prod_character (polar T) (axial T)) i
  change multiplicity i (cartesian X T) = _ + multiplicity i (vibrations T ht r hr) at add
  rw [character_multiplicity] at hc
  change (multiplicity i (cartesian X T) : ℂ) = _ at hc
  rw [add, prod, Nat.cast_add, Nat.cast_add] at hc
  change _ = _ - _ - _
  unfold characterInner
  dsimp [f] at hc
  linear_combination hc

end OrbitStabilizer

namespace Tetrahedral

/-- Tetrahedral group acting by vertex permutations. -/
abbrev Td := Equiv.Perm (Fin 4)
/-- Nuclear sites of the tetrahedral geometry. -/
abbrev Site := Option (Fin 4)

/-- The four vertices are the sign triples with positive product. -/
def vertex : Fin 4 → Fin 3 → ℤ :=
  ![![1,1,1], ![1,-1,-1], ![-1,1,-1], ![-1,-1,1]]

/-- Axis j bisects the pair of radii through vertex zero and vertex j+1. -/
def axes (g : Td) : Matrix (Fin 3) (Fin 3) ℤ := fun i j =>
  if vertex (g 0) i = vertex (g j.succ) i then vertex (g 0) i else 0

private theorem axes_vertex : ∀ (g : Td) (v : Fin 4), axes g *ᵥ vertex v = vertex (g v) := by
  decide +kernel

private theorem determined {A B : Matrix (Fin 3) (Fin 3) ℤ}
    (h : ∀ v, A *ᵥ vertex v = B *ᵥ vertex v) : A = B := by
  ext i j
  have a := congrFun (h 0) i
  have b := congrFun (h j.succ) i
  fin_cases j <;> simp [vertex, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at a b ⊢ <;> omega

/-- Integer matrix action of vertex permutations. -/
def integral : Td →* Matrix (Fin 3) (Fin 3) ℤ where
  toFun := axes
  map_one' := by apply determined; simp [axes_vertex]
  map_mul' g h := by apply determined; simp [← Matrix.mulVec_mulVec, axes_vertex]

/-- Spatial representation of the tetrahedral group. -/
def spatial : Td →* FreeOrbit.SpatialMatrix :=
  (Int.castRingHom ℝ).mapMatrix.toMonoidHom.comp integral

private theorem integral_orthogonal : ∀ g : Td, (axes g)ᵀ = axes g⁻¹ := by
  decide +kernel

/-- Spatial matrices are orthogonal. -/
theorem orthogonal (g : Td) : (spatial g)ᵀ = spatial g⁻¹ :=
  congrArg (Int.castRingHom ℝ).mapMatrix (integral_orthogonal g)

instance : MulAction Td Site where
  smul g x := x.map g
  one_smul x := by cases x <;> rfl
  mul_smul g h x := by cases x <;> rfl

/-- Coordinates of the tetrahedral nuclear sites. -/
def position : Site → Fin 3 → ℝ
  | none => 0
  | some v => fun i => vertex v i

/-- The spatial action transports nuclear positions. -/
theorem position_covariant (g : Td) (x : Site) :
    position (g • x) = spatial g *ᵥ position x := by
  cases x with
  | none => exact (Matrix.mulVec_zero _).symm
  | some v =>
    ext i
    have e := congrArg (Int.castRingHom ℝ) (congrFun (axes_vertex g v).symm i)
    simpa [Matrix.mulVec, dotProduct, spatial, integral, position] using e

/-- The tetrahedral positions are noncollinear. -/
theorem nonlinear : FreeOrbit.Nonlinear position := by
  refine ⟨some 0, some 1, some 2, fun h => ?_⟩
  norm_num [position, vertex, cross_apply] at h

/-- Number of nuclear sites fixed by a symmetry. -/
def fixedCount (g : Td) : ℤ :=
  (∑ x : Fin 4, if g x = x then 1 else 0) + 1

/-- The images of the first two axes determine the permutation of opposite
edge pairs. The nonzero entry of each column gives the target axis. -/
def labels (g : Td) : C3v :=
  if axes g 0 0 ≠ 0 then (if axes g 1 1 ≠ 0 then .r 0 else .sr 1)
  else if axes g 1 0 ≠ 0 then (if axes g 0 1 ≠ 0 then .sr 0 else .r 1)
  else if axes g 0 1 ≠ 0 then .r 2 else .sr 2

/-- The signed permutation matrix has one nonzero entry in each column. -/
private theorem axis_support : ∀ (g : Td) (i j : Fin 3),
    integral g i j ≠ 0 ↔ Triangle.sites (labels g) j = i := by
  have h : ∀ (g : Td) (p : Fin 3 × Fin 3),
      integral g p.1 p.2 ≠ 0 ↔ Triangle.sites (labels g) p.2 = p.1 := by
    decide +kernel
  exact fun g i j => h g (i,j)

/-- Induced action on opposite edge pairs. -/
def edgeAction : Td →* C3v where
  toFun := labels
  map_one' := rfl
  map_mul' g h := by
    have faithful : Function.Injective Triangle.sites := by decide
    apply faithful
    rw [map_mul]
    apply Equiv.ext
    intro j
    apply (axis_support _ _ _).mp
    rw [map_mul, Matrix.mul_apply, Finset.sum_eq_single (Triangle.sites (labels h) j)]
    · exact mul_ne_zero ((axis_support ..).mpr rfl) ((axis_support ..).mpr rfl)
    · intro k _ hk
      exact mul_eq_zero_of_right _ (not_ne_iff.mp (mt (axis_support h k j).mp (Ne.symm hk)))
    · simp

/-- Orders of the nuclear site stabilizers. -/
theorem stabilizer_orders (x : Site) :
    Nat.card (MulAction.stabilizer Td x) = if x.isSome then 6 else 24 := by
  classical
  rw [Nat.card_eq_fintype_card]
  let s := Finset.univ.filter (fun g : Td => x.map g = x)
  have count : Fintype.card (MulAction.stabilizer Td x) = s.card :=
    Fintype.subtype_card s (fun _ => by simp [s]; rfl)
  rw [count]
  have h : ∀ y : Site, (Finset.univ.filter (fun g : Td => y.map g = y)).card =
      if y.isSome then 6 else 24 := by decide
  exact h x

/-- No nuclear site has a trivial stabilizer. -/
theorem no_free_orbit : ¬ ∃ x : Site, ∀ g : Td, g • x = x → g = 1 := by
  classical
  rintro ⟨x, hx⟩
  have h : Fintype.card (MulAction.stabilizer Td x) = 1 :=
    Fintype.card_eq_one_iff.mpr ⟨1, fun g => Subtype.ext (hx g g.property)⟩
  have hx' := stabilizer_orders x
  rw [Nat.card_eq_fintype_card, h] at hx'
  split at hx' <;> contradiction

/-- The spatial representation is faithful. -/
theorem faithful : Function.Injective spatial := by
  intro g h e
  apply Equiv.ext
  intro v
  have hpos := (position_covariant g (some v)).trans
    ((congrArg (fun A : FreeOrbit.SpatialMatrix => A *ᵥ position (some v)) e).trans
      (position_covariant h (some v)).symm)
  have hv : Function.Injective vertex := by decide
  apply hv
  funext i
  have hi := congrFun hpos i
  change (vertex (g v) i : ℝ) = (vertex (h v) i : ℝ) at hi
  exact_mod_cast hi

/-- Distinct tetrahedral vertices are equidistant. -/
theorem regular_vertices (u v : Fin 4) (h : u ≠ v) :
    ∑ i, (position (some u) i - position (some v) i)^2 = 8 := by
  fin_cases u <;> fin_cases v <;> norm_num [position, vertex, Fin.sum_univ_three] at *

/-- A spatial symmetry permuting the four vertices is uniquely determined by
that permutation because the vertex radii span all three Cartesian axes. -/
theorem full_vertex_symmetry (A : FreeOrbit.SpatialMatrix) (g : Td)
    (h : ∀ v, A *ᵥ position (some v) = position (some (g v))) : A = spatial g := by
  have eqn (v : Fin 4) : A *ᵥ position (some v) = spatial g *ᵥ position (some v) :=
    (h v).trans (position_covariant g (some v))
  ext i j
  have a := congrFun (eqn 0) i
  have b := congrFun (eqn j.succ) i
  fin_cases j <;> simp [position, vertex, Matrix.mulVec, dotProduct,
    Fin.sum_univ_three] at a b ⊢ <;>
    linarith

/-- Real spatial displacement vector. -/
abbrev Vector := Fin 3 → ℝ
/-- Real displacement field on the nuclear sites. -/
abbrev Cartesian := Site → Vector

/-- Cartesian action on real displacements. -/
def realCartesian : Representation ℝ Td Cartesian where
  toFun g :=
    { toFun := fun D x => spatial g *ᵥ D (g⁻¹ • x)
      map_add' := by intro a b; funext x; exact Matrix.mulVec_add ..
      map_smul' := by intro c a; funext x; exact Matrix.mulVec_smul (spatial g) c (a (g⁻¹ • x)) }
  map_one' := by ext D x i; simp
  map_mul' g h := by ext D x i; simp [mul_smul, Matrix.mulVec_mulVec]

/-- Rigid displacement from translation and infinitesimal rotation. -/
def rigid : Vector × Vector →ₗ[ℝ] Cartesian where
  toFun p x := p.1 + p.2 ⨯₃ position x
  map_add' a b := by funext x; simp [add_assoc, add_comm, add_left_comm]
  map_smul' c a := by funext x; simp [smul_add]

private theorem rigid_injective : Function.Injective rigid := by
  apply LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr ?_)
  rintro ⟨t,w⟩ h
  have ht : t = 0 := by simpa [rigid, position] using congrFun h none
  subst t
  have h0 := congrFun (congrFun h (some 0)) 0
  have h1 := congrFun (congrFun h (some 0)) 1
  have h2 := congrFun (congrFun h (some 1)) 1
  simp [rigid, position, vertex, cross_apply] at h0 h1 h2
  change ((0 : Vector), w) = (0,0)
  refine Prod.ext rfl ?_
  funext i
  fin_cases i <;> simp <;> linarith

private theorem rigid_transform (g : Td) (w v : Vector) :
    ((spatial g).det • (spatial g *ᵥ w)) ⨯₃ (spatial g *ᵥ v) = spatial g *ᵥ (w ⨯₃ v) := by
  apply FreeOrbit.cross_orthogonal
  rw [orthogonal, ← map_mul, mul_inv_cancel, map_one]

/-- Subrepresentation of rigid motions. -/
def rigidSubspace : Subrepresentation realCartesian where
  toSubmodule := rigid.range
  apply_mem_toSubmodule g := by
    rintro _ ⟨⟨t,w⟩,rfl⟩
    refine ⟨⟨spatial g *ᵥ t, (spatial g).det • (spatial g *ᵥ w)⟩, ?_⟩
    funext x
    change _ + _ ⨯₃ position x = spatial g *ᵥ (t + w ⨯₃ position (g⁻¹ • x))
    rw [Matrix.mulVec_add, ← rigid_transform, ← position_covariant, smul_inv_smul]

/-- Displacements modulo rigid motions. -/
abbrev Internal := Cartesian ⧸ rigid.range
/-- Real representation on internal displacements. -/
abbrev realVibration : Representation ℝ Td Internal := rigidSubspace.quotient

/-- Real dimensions of the Cartesian, rigid and internal spaces. -/
theorem real_dimensions :
    finrank ℝ Cartesian = 15 ∧ finrank ℝ rigid.range = 6 ∧ finrank ℝ Internal = 9 := by
  have c : finrank ℝ Cartesian = 15 := by
    simp [Cartesian, Vector, Site, Module.finrank_pi_fintype, Fintype.card_option]
  have r : finrank ℝ rigid.range = 6 := by
    rw [LinearMap.finrank_range_of_inj rigid_injective, Module.finrank_prod]
    norm_num [Vector]
  have q := rigid.range.finrank_quotient_add_finrank
  exact ⟨c,r,by change finrank ℝ (Cartesian ⧸ rigid.range) = 9; omega⟩

/-- Diagonal, trace-free strains stretch the three axes. The central nucleus stays fixed. -/
def strain : (Fin 2 → ℝ) →ₗ[ℝ] Cartesian where
  toFun q x i := position x i * Triangle.frame (Real.sqrt 3) q i
  map_add' a b := by ext x i; simp [mul_add]
  map_smul' c a := by ext x i; simp [mul_left_comm]

/-- Strain mode projected to the internal quotient. -/
def internalMode : (Fin 2 → ℝ) →ₗ[ℝ] Internal := rigid.range.mkQ.comp strain

private def diagonalComponent (D : Cartesian) (i : Fin 3) : ℝ :=
  ∑ v : Fin 4, (vertex v i : ℝ) * D (some v) i

/-- Projection preserves independent strain coordinates. -/
theorem internalMode_injective : Function.Injective internalMode := by
  apply LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr ?_)
  intro q h
  obtain ⟨⟨t,w⟩, e⟩ := (Submodule.Quotient.mk_eq_zero rigid.range).mp h
  have recover (i : Fin 3) : 4 * Triangle.frame (Real.sqrt 3) q i = 0 := by
    have hi := congrArg (diagonalComponent · i) e
    fin_cases i <;> simp [diagonalComponent, rigid, strain, position, vertex, cross_apply,
      Fin.sum_univ_four] at hi ⊢ <;> linarith
  apply Triangle.frame_injective (by positivity : Real.sqrt 3 ≠ 0)
  rw [map_zero]
  funext i
  exact (mul_eq_zero.mp (recover i)).resolve_left (by norm_num)

private theorem axis_coefficients : ∀ (g : Td) (v : Fin 4) (i j : Fin 3),
    integral g i j * vertex v j =
      if j = (Triangle.sites (edgeAction g)).symm i then vertex (g v) i else 0 := by
  intro g v i j
  have zero (k : Fin 3) (hk : k ≠ (Triangle.sites (edgeAction g)).symm i) :
      integral g i k = 0 := by
    contrapose! hk
    exact (Equiv.eq_symm_apply _).mpr ((axis_support g i k).mp hk)
  split
  · rename_i hj
    have e := congrFun (axes_vertex g v) i
    change (∑ k, integral g i k * vertex v k) = _ at e
    rw [Finset.sum_eq_single j] at e
    · exact e
    · intro k _ hk
      rw [zero k (hj ▸ hk), zero_mul]
    · simp
  · rename_i hj
    rw [zero j hj, zero_mul]

private theorem root_sq_real : (Real.sqrt 3)^2 = 3 := Real.sq_sqrt (by norm_num)

/-- Real orbital matrices for the active doublet. -/
abbrev realOrbitals := (Triangle.planar (Real.sqrt 3) (by exact root_sq_real)).comp edgeAction

/-- Strain transforms under the orbital action. -/
theorem strain_covariant (g : Td) (q : Fin 2 → ℝ) :
    realCartesian g (strain q) = strain (realOrbitals g *ᵥ q) := by
  funext x
  obtain ⟨y,rfl⟩ : ∃ y : Site, x = g • y := ⟨g⁻¹ • x, (smul_inv_smul g x).symm⟩
  change spatial g *ᵥ strain q (g⁻¹ • g • y) = _
  rw [inv_smul_smul]
  cases y with
  | none =>
    simp only [strain, LinearMap.coe_mk, AddHom.coe_mk, position,
      show g • (none : Site) = none from rfl, Pi.zero_apply, zero_mul]
    exact Matrix.mulVec_zero _
  | some v =>
    funext i
    let c := edgeAction g
    have cov := congrFun (Triangle.frame_covariance root_sq_real c q) i
    rw [Triangle.polar_apply] at cov
    change (∑ j, ((integral g i j : ℤ) : ℝ) * ((vertex v j :
      ℝ) * Triangle.frame (Real.sqrt 3) q j)) =
      (vertex (g v) i : ℝ) * Triangle.frame (Real.sqrt 3) (Triangle.planarAction
        (Real.sqrt 3) c *ᵥ q) i
    rw [cov]
    simp_rw [← mul_assoc, ← Int.cast_mul, axis_coefficients]
    simp [apply_ite (Int.cast : ℤ → ℝ), ite_mul, c]

/-- Projection to internal modes intertwines the orbital and vibration actions. -/
theorem internalMode_equivariant (g : Td) (q : Fin 2 → ℝ) :
    realVibration g (internalMode q) = internalMode (realOrbitals g *ᵥ q) :=
  congrArg rigid.range.mkQ (strain_covariant g q)

/-- First-order doublet perturbation from a distortion. -/
def derivative (F : ℝ) (q : Fin 2 → ℝ) := RealDoublet.operator (F*q 0,-F*q 1)

/-- The doublet perturbation transforms by conjugation. -/
theorem derivative_covariant (F : ℝ) (g : Td) (q : Fin 2 → ℝ) :
    derivative F (realOrbitals g *ᵥ q) = realOrbitals g * derivative F q * (realOrbitals g)ᵀ := by
  have h := Triangle.planar_tensor root_sq_real (edgeAction g) (F • q)
  rw [Matrix.mulVec_smul] at h
  simp only [derivative, RealDoublet.operator, neg_mul]
  exact h

/-- Splitting induced by the internal distortion. -/
theorem internal_splitting (E K F : ℝ) (hK : 0 < K) (hF : F ≠ 0) :
    internalMode ![1,0] ≠ 0 ∧ (∀ t : ℝ, internalMode (t • ![1,0]) = t • internalMode ![1,0] ∧
      derivative F (t • ![1,0]) = t • RealDoublet.operator (F,0)) ∧
    RealDoublet.Splits E K (F,0) := by
  refine ⟨fun h => ?_, fun t => ⟨map_smul .., ?_⟩, RealDoublet.split_of_nonzero E K hK
    (fun h => hF (congrArg Prod.fst h))⟩
  · have z := internalMode_injective (h.trans internalMode.map_zero.symm)
    simpa using congrFun z 0
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [derivative, RealDoublet.operator, mul_comm]

/-- Polar action on real displacement vectors. -/
abbrev realPolar := FreeOrbit.realElectronic spatial
/-- Axial action on real rotation vectors. -/
def realAxial : Representation ℝ Td Vector where
  toFun g := (spatial g).det • realPolar g
  map_one' := by simp
  map_mul' g h := by simp [Matrix.det_mul, smul_smul, mul_comm]

private def realRigidMap : IntertwiningMap (realPolar.prod realAxial) realCartesian where
  toLinearMap := rigid
  isIntertwining' g := by
    apply LinearMap.ext
    rintro ⟨t,w⟩
    funext x
    change _ + _ ⨯₃ position x = spatial g *ᵥ (t + w ⨯₃ position (g⁻¹ • x))
    rw [Matrix.mulVec_add, ← rigid_transform, ← position_covariant, smul_inv_smul]
    rfl

theorem real_trace_add (g : Td) : realCartesian.character g =
    realPolar.character g + realAxial.character g + realVibration.character g := by
  let ρ := realPolar.prod realAxial
  let I := realRigidMap
  let f := IntertwiningMap.equivLinearMapAsModule ρ realCartesian I
  have hf : Function.Injective f := rigid_injective
  obtain ⟨l,hl⟩ := MonoidAlgebra.exists_leftInverse_of_injective f (LinearMap.ker_eq_bot.mpr hf)
  let L := (IntertwiningMap.equivLinearMapAsModule realCartesian ρ).symm l
  have left (a : Vector × Vector) : L (I a) = a := DFunLike.congr_fun hl (ρ.asModuleEquiv.symm a)
  let q : IntertwiningMap realCartesian realVibration := ⟨rigid.range.mkQ, fun _ => rfl⟩
  let F := L.prod q
  have inj : Function.Injective F := by
    apply (LinearMap.ker_eq_bot.mp ?_ : Function.Injective F.toLinearMap)
    refine LinearMap.ker_eq_bot'.mpr fun b hb => ?_
    have hz : rigid.range.mkQ b = 0 := congrArg Prod.snd hb
    obtain ⟨a,ha⟩ := (Submodule.Quotient.mk_eq_zero rigid.range).mp hz
    have h0 : L b = 0 := congrArg Prod.fst hb
    have : a = 0 := (left a).symm.trans ((congrArg L ha).trans h0)
    simpa [this] using ha.symm
  have dim : finrank ℝ Cartesian = finrank ℝ ((Vector × Vector) × Internal) := by
    rw [real_dimensions.1, Module.finrank_prod, Module.finrank_prod, real_dimensions.2.2]
    norm_num [Vector]
  have iso := F.ofBijective ⟨inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim
    (f := F.toLinearMap)).mp inj⟩
  have h := congrFun (Representation.char_iso iso) g
  exact h.trans ((LinearMap.trace_prodMap' _ _).trans
    (congrArg (· + realVibration.character g) (LinearMap.trace_prodMap' _ _)))

private theorem cart_coords {k : Type} [Field k] (A : Matrix Site (Fin 3) k) (x :
    Site) (i : Fin 3) :
    (Matrix.stdBasis k Site (Fin 3)).repr A (x,i) = A x i := by
  let b := Matrix.stdBasis k Site (Fin 3)
  have h := congrArg (fun M : Matrix Site (Fin 3) k => M x i) (b.sum_repr A)
  simpa [b, Fintype.sum_prod_type, Matrix.stdBasis_eq_single, Matrix.single_apply,
    Matrix.sum_apply, ite_and] using h

theorem complex_cartesian_trace (g : Td) :
    (realCartesian.character g : ℂ) = (FreeOrbit.cartesian Site spatial).character g := by
  change (LinearMap.trace ℝ (Matrix Site (Fin 3) ℝ) _ :
    ℂ) = LinearMap.trace ℂ (Matrix Site (Fin 3) ℂ) _
  erw [LinearMap.trace_eq_matrix_trace ℝ (Matrix.stdBasis ℝ Site (Fin 3)),
    LinearMap.trace_eq_matrix_trace ℂ (Matrix.stdBasis ℂ Site (Fin 3))]
  simp only [Matrix.trace, Matrix.diag_apply, Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  rintro ⟨x,i⟩ _
  erw [LinearMap.toMatrix_apply, LinearMap.toMatrix_apply, cart_coords, cart_coords,
    Matrix.stdBasis_eq_single, Matrix.stdBasis_eq_single]
  change ((spatial g *ᵥ (Matrix.single x i (1 : ℝ) (g⁻¹ • x))) i : ℂ) =
    (Complex.ofRealHom.mapMatrix (spatial g) *ᵥ (Matrix.single x i (1 : ℂ) (g⁻¹ • x))) i
  simp [Matrix.mulVec, dotProduct, Matrix.single_apply, apply_ite Complex.ofReal]

end Tetrahedral

end FormalChem.QuantumChemistry.JahnTeller

end
