module

public import FormalChem.QuantumChemistry.JahnTeller.Selection
public import Mathlib.LinearAlgebra.CrossProduct

/-!
# Rigid motions and selection rules for a free nuclear orbit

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

namespace FreeOrbit

open scoped MonoidAlgebra TensorProduct

variable [Fintype G] {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

omit [Fintype G] in
/-- A degenerate complex irreducible orbital block forces noncommuting point operations. -/
theorem noncommuting_of_degenerate (R : Representation ℂ G V) [IsIrreducible R]
    (hd : 2 ≤ finrank ℂ V) : ∃ g h : G, g * h ≠ h * g := by
  by_contra! h
  let : IsMulCommutative G := ⟨⟨h⟩⟩
  have := IsIrreducible.finrank_eq_one_of_isMulCommutative R
  omega

/-- Complex dimension of an irreducible point-group representation. -/
abbrev degree (i : IrrepIndex G) := finrank ℂ (model i)

/-- Character multiplicity, expressed as the dimension of an intertwiner space. -/
abbrev multiplicity (i : IrrepIndex G) (ρ : Representation ℂ G V) :=
  finrank ℂ (IntertwiningMap (model i).ρ ρ)

omit [Fintype G] in
private theorem degree_pos (i : IrrepIndex G) : 0 < degree i := by
  let ρ : Representation ℂ G (model i) := (model i).ρ
  let : IsIrreducible ρ := i.property.choose_spec.1
  let : Nontrivial ρ.asModule := IsSimpleModule.nontrivial ℂ[G] _
  let : Nontrivial (model i) := ρ.asModuleEquiv.injective.nontrivial
  exact finrank_pos

private theorem dimension_sum (ρ : Representation ℂ G V) :
    ∑ i : IrrepIndex G, multiplicity i ρ * degree i = finrank ℂ V := by
  have h := character_decomposition ρ 1
  have hi (i : IrrepIndex G) : i.val (.mk 1) = (degree i : ℂ) :=
    (congrFun i.property.choose_spec.2 (.mk 1)).symm.trans (Representation.char_one (model i).ρ)
  simp only [hi, Representation.char_one] at h
  exact_mod_cast h.symm

omit [Fintype G] in
private theorem separating_constituent [Finite G] (ρ : Representation ℂ G V) {a b : G}
    (hn : ρ a ≠ ρ b) : ∃ i : IrrepIndex G,
    (model i).ρ a ≠ (model i).ρ b ∧ 0 < multiplicity i ρ := by
  let : Fintype G := Fintype.ofFinite G
  classical
  by_contra! hall
  let D := ρ a - ρ b
  have ranges (i : IrrepIndex G) : (isotypicProjector i ρ).range ≤ D.ker := by
    rw [projector_range, isotypicSubspace]
    refine iSup_le fun u v ⟨w, hw⟩ => ?_
    subst v
    by_cases hi : (model i).ρ a = (model i).ρ b
    · change ρ a (u w) - ρ b (u w) = 0
      rw [← u.isIntertwining, ← u.isIntertwining, hi, sub_self]
    · have hu := finrank_zero_iff_forall_zero.mp (Nat.eq_zero_of_le_zero (hall i hi)) u
      simp [hu]
  apply hn
  ext x
  have hx : x ∈ D.ker := by
    have hh := congrArg (fun L : Module.End ℂ V => L x) (projector_complete ρ)
    simp only [LinearMap.sum_apply, one_apply_eq_self] at hh
    rw [← hh]
    exact D.ker.sum_mem fun i _ => ranges i ⟨x, rfl⟩
  exact sub_eq_zero.mp hx

omit [Fintype G] in
private theorem large_constituent [Finite G] (ρ : Representation ℂ G V)
    (hn : ∃ g h : G, ρ (g * h) ≠ ρ (h * g)) :
    ∃ i : IrrepIndex G, 2 ≤ degree i ∧ 0 < multiplicity i ρ := by
  let : Fintype G := Fintype.ofFinite G
  obtain ⟨g, h, hgh⟩ := hn
  obtain ⟨i, hi, hm⟩ := separating_constituent ρ hgh
  refine ⟨i, ?_, hm⟩
  by_contra! hs
  have hd : degree i = 1 := by have := degree_pos i; omega
  obtain ⟨a, ha, _⟩ := LinearMap.existsUnique_eq_smul_id_of_finrank_eq_one hd ((model i).ρ g)
  obtain ⟨b, hb, _⟩ := LinearMap.existsUnique_eq_smul_id_of_finrank_eq_one hd ((model i).ρ h)
  apply hi
  ext x
  simp [map_mul, ha, hb, smul_smul, mul_comm]

omit [Fintype G] in
private theorem vector_bound [Finite G] (ρ : Representation ℂ G V) (hd : finrank ℂ V = 3)
    (hn : ∃ g h : G, ρ (g * h) ≠ ρ (h * g)) (i : IrrepIndex G) :
    degree i * multiplicity i ρ ≤ 3 ∧ (degree i = 1 → multiplicity i ρ ≤ 1) := by
  let : Fintype G := Fintype.ofFinite G
  classical
  let f := fun j : IrrepIndex G => multiplicity j ρ * degree j
  have hs : ∑ j, f j = 3 := (dimension_sum ρ).trans hd
  constructor
  · rw [mul_comm, ← hs]
    exact Finset.single_le_sum (fun j _ => Nat.zero_le (f j)) (Finset.mem_univ i)
  · intro hi
    obtain ⟨j, hj, hm⟩ := large_constituent ρ hn
    have hij : i ≠ j := by rintro rfl; omega
    have hsub := Finset.sum_le_sum_of_subset (f := f)
      (Finset.subset_univ ({i, j} : Finset (IrrepIndex G)))
    simp only [Finset.sum_insert (by simpa using hij : i ∉ ({j} : Finset _)),
      Finset.sum_singleton, hs, f, hi, mul_one] at hsub
    nlinarith

/-- Complex three-dimensional spatial transformation matrix. -/
abbrev SpatialMatrix := Matrix (Fin 3) (Fin 3) ℝ
/-- Three-component complex displacement vector. -/
abbrev Vector := Fin 3 → ℂ

/-- The complexified polar-vector action on Cartesian coordinates. -/
def polar (T : G →* SpatialMatrix) : Representation ℂ G Vector :=
  electronicRep (Complex.ofRealHom.mapMatrix.toMonoidHom.comp T)

/-- Axial vectors transform by the determinant twist of the polar action. -/
def axial (T : G →* SpatialMatrix) : Representation ℂ G Vector where
  toFun g := ((T g).det : ℂ) • polar T g
  map_one' := by simp
  map_mul' g h := by
    simp only [map_mul, Matrix.det_mul, Complex.ofReal_mul, smul_mul_assoc, mul_smul_comm,
      smul_smul, mul_comm]

omit [Fintype G] in
private theorem polar_injective (T : G →* SpatialMatrix) (hf : Function.Injective T) :
    Function.Injective (polar T) := by
  intro g h he
  apply hf
  have hm := Matrix.toLinAlgEquiv'.injective he
  ext i j
  exact Complex.ofReal_injective (congrArg (fun A : OrbitalMatrix 3 => A i j) hm)

omit [Fintype G] in
private theorem axial_noncommuting (T : G →* SpatialMatrix) (hf : Function.Injective T)
    {g h : G} (hn : g * h ≠ h * g) : axial T (g * h) ≠ axial T (h * g) := by
  intro he
  change ((T (g * h)).det : ℂ) • polar T (g * h) = ((T (h * g)).det : ℂ) • polar T (h * g) at he
  have hd : (T (h * g)).det = (T (g * h)).det := by simp [mul_comm]
  rw [hd] at he
  have hu : IsUnit ((T (g * h)).det) := (Group.isUnit (g * h)).map (Matrix.detMonoidHom.comp T)
  exact hn (polar_injective T hf ((smul_right_injective _
    (Complex.ofReal_ne_zero.mpr hu.ne_zero)) he))

-- Retain the public enumeration parameters used by the finite sums in the proofs.
set_option linter.unusedFintypeInType false in
/-- In three spatial dimensions neither the polar nor the axial action can
contain two copies of a line character when the faithful point group is nonabelian. The axial
action need not be faithful, but the determinant twist preserves noncommutation. -/
theorem rigid_multiplicities (T : G →* SpatialMatrix) (hf : Function.Injective T)
    (hn : ∃ g h : G, g * h ≠ h * g) (i : IrrepIndex G) :
    (degree i = 1 → multiplicity i (polar T) ≤ 1 ∧ multiplicity i (axial T) ≤ 1) ∧
    degree i * (multiplicity i (polar T) + multiplicity i (axial T)) ≤ 6 ∧
    multiplicity i (polar T) + multiplicity i (axial T) < 3 * degree i := by
  obtain ⟨g, h, hgh⟩ := hn
  have hd : finrank ℂ Vector = 3 := by simp [Vector]
  have hp := vector_bound (polar T) hd ⟨g, h, fun e => hgh (polar_injective T hf e)⟩ i
  have ha := vector_bound (axial T) hd ⟨g, h, axial_noncommuting T hf hgh⟩ i
  have h6 : degree i * (multiplicity i (polar T) + multiplicity i (axial T)) ≤ 6 := by
    rw [Nat.mul_add]; omega
  refine ⟨fun h => ⟨hp.2 h, ha.2 h⟩, h6, ?_⟩
  by_cases h : degree i = 1
  · have := hp.2 h; have := ha.2 h; omega
  · have hd2 : 2 ≤ degree i := by have := degree_pos i; omega
    nlinarith

variable {X : Type} [Fintype X] [MulAction G X]

/-- Cartesian displacement at a site transforms by the polar action after relabeling sites. -/
def cartesian (X : Type) [MulAction G X] (T : G →* SpatialMatrix) :
    Representation ℂ G (X → Vector) where
  toFun g :=
    { toFun := fun D x => polar T g (D (g⁻¹ • x))
      map_add' := by intro a b; ext x k; simp
      map_smul' := by intro c a; ext x k; simp }
  map_one' := by ext D x k; simp
  map_mul' g h := by ext D x k; simp [mul_smul]

/-- Complex coordinates of a real Cartesian position. -/
abbrev coord (r : Fin 3 → ℝ) : Vector := fun k => (r k : ℂ)

/-- A nonlinear molecule has three noncollinear sites. -/
def Nonlinear (r : X → Fin 3 → ℝ) : Prop :=
  ∃ a b c : X, (r b - r a) ⨯₃ (r c - r a) ≠ 0

private abbrev mat (T : G →* SpatialMatrix) : G →* OrbitalMatrix 3 :=
  Complex.ofRealHom.mapMatrix.toMonoidHom.comp T

omit [Fintype G] [Fintype X] in
private theorem coord_covariant (T : G →* SpatialMatrix) (r : X → Fin 3 → ℝ)
    (hr : ∀ g x, r (g • x) = T g *ᵥ r x) (g : G) (x : X) :
    coord (r (g • x)) = mat T g *ᵥ coord (r x) := by
  rw [hr]; ext k
  simp [coord, Matrix.mulVec, dotProduct, mat]

private theorem transpose_cross {R : Type} [CommRing R] (A : Matrix (Fin 3) (Fin 3) R)
    (u v : Fin 3 → R) :
    Aᵀ *ᵥ ((A *ᵥ u) ⨯₃ (A *ᵥ v)) = A.det • (u ⨯₃ v) := by
  ext k
  fin_cases k <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, cross_apply, Matrix.det_fin_three] <;> ring

theorem cross_orthogonal {R : Type} [CommRing R] (A : Matrix (Fin 3) (Fin 3) R)
    (h1 : A * Aᵀ = 1) (w v : Fin 3 → R) :
    (A.det • (A *ᵥ w)) ⨯₃ (A *ᵥ v) = A *ᵥ (w ⨯₃ v) := by
  have hd : A.det * A.det = 1 := by simpa using congrArg Matrix.det h1
  have h := congrArg (A.mulVec ·) (transpose_cross A w v)
  simp only [Matrix.mulVec_mulVec, h1, Matrix.one_mulVec, Matrix.mulVec_smul] at h
  rw [map_smul, LinearMap.smul_apply, h, smul_smul, hd, one_smul]

omit [Fintype G] in
private theorem transform_rotation (T : G →* SpatialMatrix) (ht : ∀ g, (T g)ᵀ = T g⁻¹)
    (g : G) (w v : Vector) :
    (axial T g w) ⨯₃ (polar T g v) = polar T g (w ⨯₃ v) := by
  let A := mat T g
  have htr : Aᵀ = mat T g⁻¹ := congrArg Complex.ofRealHom.mapMatrix (ht g)
  have h1 : A * Aᵀ = 1 := by rw [htr]; exact (map_mul (mat T) g g⁻¹).symm.trans (by simp)
  have hdet : ((T g).det : ℂ) = A.det := (Complex.ofRealHom.map_det (T g))
  change (((T g).det : ℂ) • (A *ᵥ w)) ⨯₃ (A *ᵥ v) = A *ᵥ (w ⨯₃ v)
  rw [hdet, cross_orthogonal A h1]

/-- The G-equivariant linear map assigns t + w × r to each nucleus.
For a noncollinear configuration, rigid_inj proves that it is an embedding. -/
def rigidMap (T : G →* SpatialMatrix) (ht : ∀ g, (T g)ᵀ = T g⁻¹)
    (r : X → Fin 3 → ℝ) (hr : ∀ g x, r (g • x) = T g *ᵥ r x) :
    IntertwiningMap ((polar T).prod (axial T)) (cartesian X T) where
  toLinearMap :=
    { toFun := fun p x => p.1 + p.2 ⨯₃ coord (r x)
      map_add' := by intro a b; funext x; simp [add_assoc, add_comm, add_left_comm]
      map_smul' := by intro c a; funext x; simp [smul_add] }
  isIntertwining' := by
    intro g; apply LinearMap.ext; intro p; funext x j
    change (polar T g p.1 + (axial T g p.2) ⨯₃ coord (r x)) j =
      polar T g (p.1 + p.2 ⨯₃ coord (r (g⁻¹ • x))) j
    rw [map_add]
    have hc := coord_covariant T r hr g (g⁻¹ • x)
    rw [smul_inv_smul] at hc
    rw [hc, ← transform_rotation T ht]
    rfl

omit [Fintype G] [Fintype X] in
theorem rigid_inj (T : G →* SpatialMatrix) (ht : ∀ g, (T g)ᵀ = T g⁻¹)
    (r : X → Fin 3 → ℝ) (hr : ∀ g x, r (g • x) = T g *ᵥ r x) (hn : Nonlinear r) :
    Function.Injective (rigidMap T ht r hr) := by
  obtain ⟨a, b, c, habc⟩ := hn
  apply (LinearMap.ker_eq_bot.mp ?_ : Function.Injective (rigidMap T ht r hr).toLinearMap)
  refine LinearMap.ker_eq_bot'.mpr ?_
  rintro ⟨t, w⟩ hw
  have atSite (x : X) : t + w ⨯₃ coord (r x) = 0 := congrFun hw x
  have diff (x : X) : w ⨯₃ (coord (r x) - coord (r a)) = 0 := by
    rw [map_sub, sub_eq_zero]
    exact add_left_cancel ((atSite x).trans (atSite a).symm)
  have hw0 : w = 0 := by
    by_contra h
    have line (x : X) : ∃ s : ℂ, s • w = coord (r x) - coord (r a) := by
      by_contra! hh
      exact (crossProduct_ne_zero_iff_linearIndependent.mpr
        ((LinearIndependent.pair_iff' h).mpr hh)) (diff x)
    obtain ⟨s, hs⟩ := line b
    obtain ⟨t', ht'⟩ := line c
    have z : (coord (r b) - coord (r a)) ⨯₃ (coord (r c) - coord (r a)) = 0 := by
      rw [← hs, ← ht']; simp [cross_self]
    apply habc
    ext k
    have hz := congrFun z k
    fin_cases k <;>
      simp only [map_sub, Fin.zero_eta, Fin.isValue, LinearMap.sub_apply,
        cross_apply, Nat.succ_eq_add_one, Nat.reduceAdd, coord, Pi.sub_apply, Matrix.cons_val_zero,
        Pi.zero_apply, Fin.mk_one, Matrix.cons_val_one, Fin.reduceFinMk,
        Matrix.cons_val] at hz ⊢ <;>
      exact_mod_cast hz
  subst w
  have := atSite a
  simpa using this

/-- Internal vibrations are Cartesian displacements modulo the rigid translations
and infinitesimal rotations of the given nuclear configuration. -/
def vibrations (T : G →* SpatialMatrix) (ht : ∀ g, (T g)ᵀ = T g⁻¹)
    (r : X → Fin 3 → ℝ) (hr : ∀ g x, r (g • x) = T g *ᵥ r x) :=
  (rigidMap T ht r hr).range.quotient

omit [Fintype G] in
theorem prod_character {A B : Type} [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
    [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
    (ρ : Representation ℂ G A) (σ : Representation ℂ G B) (g : G) :
    (ρ.prod σ).character g = ρ.character g + σ.character g :=
  LinearMap.trace_prodMap' _ _

omit [Fintype G] in
/-- Maschke gives an equivariant retraction. Pairing it with the quotient
map exhibits the ambient representation as a direct sum. -/
theorem quotient_character [Finite G] {A B : Type}
    [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
    [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
    {ρ : Representation ℂ G A} {σ : Representation ℂ G B} (I : IntertwiningMap ρ σ)
    (hi : Function.Injective I) (g : G) :
    σ.character g = ρ.character g + I.range.quotient.character g := by
  let : Fintype G := Fintype.ofFinite G
  let f := IntertwiningMap.equivLinearMapAsModule ρ σ I
  have hf : Function.Injective f := hi
  obtain ⟨l, hl⟩ := MonoidAlgebra.exists_leftInverse_of_injective f (LinearMap.ker_eq_bot.mpr hf)
  let L := (IntertwiningMap.equivLinearMapAsModule σ ρ).symm l
  have hL (a : A) : L (I a) = a := DFunLike.congr_fun hl (ρ.asModuleEquiv.symm a)
  let S := I.range.toSubmodule
  let q : IntertwiningMap σ I.range.quotient := ⟨S.mkQ, fun _ => rfl⟩
  let F := L.prod q
  have inj : Function.Injective F := by
    apply (LinearMap.ker_eq_bot.mp ?_ : Function.Injective F.toLinearMap)
    refine LinearMap.ker_eq_bot'.mpr fun b hb => ?_
    have hz : S.mkQ b = 0 := congrArg Prod.snd hb
    obtain ⟨a, ha⟩ := (Submodule.Quotient.mk_eq_zero S).mp hz
    have h0 : L b = 0 := congrArg Prod.fst hb
    have : a = 0 := (hL a).symm.trans ((congrArg L ha).trans h0)
    simpa [this] using ha.symm
  have sur : Function.Surjective F := by
    rintro ⟨a, c⟩
    obtain ⟨b, rfl⟩ := S.mkQ_surjective c
    refine ⟨b + I (a - L b), Prod.ext ?_ ?_⟩
    · change L (b + I (a - L b)) = a
      rw [map_add, hL]; abel
    · change S.mkQ (b + I _) = _
      have hz : S.mkQ (I (a - L b)) = 0 := (Submodule.Quotient.mk_eq_zero S).mpr ⟨_, rfl⟩
      rw [map_add, hz, add_zero]
  exact (congrFun (Representation.char_iso (F.ofBijective ⟨inj, sur⟩)) g).trans
    (prod_character _ _ _)

omit [Fintype G] in
theorem multiplicities_add [Finite G] {A B C : Type}
    [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
    [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
    [AddCommGroup C] [Module ℂ C] [FiniteDimensional ℂ C]
    (ρ : Representation ℂ G A) (σ : Representation ℂ G B) (τ : Representation ℂ G C)
    (h : ∀ g, ρ.character g = σ.character g + τ.character g) (i : IrrepIndex G) :
    multiplicity i ρ = multiplicity i σ + multiplicity i τ := by
  let : Fintype G := Fintype.ofFinite G
  have e : characterInner (Representation.character (model i).ρ) ρ.character =
      characterInner (Representation.character (model i).ρ) σ.character +
      characterInner (Representation.character (model i).ρ) τ.character := by
    simp [characterInner, h, mul_add, Finset.sum_add_distrib]
  simp only [character_multiplicity] at e
  exact_mod_cast e

/-- In site coordinates, tensoring the permutation and polar representations
assigns one Cartesian vector to each nucleus. -/
def cartesianTensor (X : Type) [Fintype X] [MulAction G X] (T : G →* SpatialMatrix) :
    ((ofMulAction ℂ G X).tprod (polar T)).Equiv (cartesian X T) := by
  classical
  let e := TensorProduct.equivFinsuppOfBasisLeft (N := Vector) (MonoidAlgebra.basis X ℂ) ≪≫ₗ
    Finsupp.linearEquivFunOnFinite ℂ Vector X
  refine Representation.Equiv.mk e (fun g => ?_)
  apply TensorProduct.ext'
  intro a v
  funext x
  change e ((ofMulAction ℂ G X g a) ⊗ₜ[ℂ] (polar T g v)) x =
    polar T g (e (a ⊗ₜ[ℂ] v) (g⁻¹ • x))
  have ev (b : ℂ[X]) (w : Vector) (y : X) : e (b ⊗ₜ[ℂ] w) y = b.coeff y • w :=
    TensorProduct.equivFinsuppOfBasisLeft_apply_tmul_apply _ _ _ _
  rw [ev, ev, coeff_ofMulAction, (polar T g).map_smul]

omit [Fintype G] [Fintype X] in
theorem cartesian_character [Finite X] (T : G →* SpatialMatrix) (g : G) :
    (cartesian X T).character g =
      (ofMulAction ℂ G X).character g * (polar T).character g := by
  let : Fintype X := Fintype.ofFinite X
  rw [← Representation.char_iso (cartesianTensor X T), char_tensor, Pi.mul_apply]

/-- Three copies of the regular representation in function coordinates, one
copy for each Cartesian component. Left translation acts on the group index. -/
def regularTriple (G : Type) [Group G] : Representation ℂ G (G → Vector) where
  toFun g :=
    { toFun := fun D h => D (g⁻¹ * h)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_one' := by ext; simp
  map_mul' g h := by ext; simp [mul_assoc]

/-- In the moving frame at h, a displacement D(h) has coordinates T(h)⁻¹D(h).
This untwists the diagonal action on a regular orbit. -/
def regularCartesianEquiv (T : G →* SpatialMatrix) :
    ((leftRegular ℂ G).tprod (polar T)).Equiv (regularTriple G) := by
  refine (cartesianTensor G T).trans ?_
  let e : (G → Vector) ≃ₗ[ℂ] (G → Vector) :=
    { toFun := fun D h => polar T h⁻¹ (D h)
      invFun := fun D h => polar T h (D h)
      left_inv := fun D => funext fun h => by dsimp only; rw [← mul_apply_eq_comp, ← map_mul]; simp
      right_inv := fun D => funext fun h => by dsimp only; rw [← mul_apply_eq_comp, ← map_mul]; simp
      map_add' := fun D B => funext fun h => (polar T h⁻¹).map_add (D h) (B h)
      map_smul' := fun c D => funext fun h => (polar T h⁻¹).map_smul c (D h) }
  refine Representation.Equiv.mk e (fun g => ?_)
  apply LinearMap.ext
  intro D; funext h
  change polar T h⁻¹ (polar T g (D (g⁻¹ * h))) = polar T (g⁻¹ * h)⁻¹ (D (g⁻¹ * h))
  rw [← mul_apply_eq_comp, ← map_mul, mul_inv_rev, inv_inv]

omit [Fintype G] [Fintype X] in
/-- Extending the regular basis vector at g to the nucleus g·x embeds the regular
representation into the site permutation representation on a free orbit. -/
theorem regular_site_embedding (x : X) (hx : ∀ g : G, g • x = x → g = 1) :
    ∃ I : IntertwiningMap (leftRegular ℂ G) (ofMulAction ℂ G X), Function.Injective I := by
  let f : G → X := fun g => g • x
  have hf : Function.Injective f := by
    intro g h e
    have he : h⁻¹ * g = 1 := hx _ (by
      rw [mul_smul]
      change h⁻¹ • f g = x
      rw [e]
      exact inv_smul_smul h x)
    exact inv_mul_eq_one.mp he |>.symm
  let L := (MonoidAlgebra.coeffLinearEquiv ℂ).symm.toLinearMap ∘ₗ
    Finsupp.lmapDomain ℂ ℂ f ∘ₗ (MonoidAlgebra.coeffLinearEquiv ℂ).toLinearMap
  refine ⟨⟨L, fun g => ?_⟩,
    (MonoidAlgebra.coeffLinearEquiv ℂ).symm.injective.comp
      ((Finsupp.mapDomain_injective hf).comp (MonoidAlgebra.coeffLinearEquiv ℂ).injective)⟩
  apply (MonoidAlgebra.basis G ℂ).ext
  intro h
  simp [L, MonoidAlgebra.basis_apply, leftRegular, f, mul_smul]

set_option linter.unusedFintypeInType false in
/-- The three regular copies supported on a free orbit embed equivariantly in
the Cartesian displacement space of the entire molecule. -/
theorem regular_cartesian_embedding (T : G →* SpatialMatrix) (x : X)
    (hx : ∀ g : G, g • x = x → g = 1) :
    ∃ J : IntertwiningMap (regularTriple G) (cartesian X T), Function.Injective J := by
  obtain ⟨I, hi⟩ := regular_site_embedding x hx
  let e := (regularCartesianEquiv T).symm
  let f := I.rTensor (polar T)
  let c := cartesianTensor X T
  have h : Function.Injective f :=
    Module.Flat.rTensor_preserves_injective_linearMap (M := Vector) I.toLinearMap hi
  exact ⟨c.toIntertwiningMap.comp (f.comp e.toIntertwiningMap), c.toLinearEquiv.injective.comp
    (h.comp e.toLinearEquiv.injective)⟩

set_option linter.unusedFintypeInType false in
/-- Tensoring the regular representation with Cartesian vectors gives three
regular characters, since the regular trace is supported at the identity. -/
theorem regular_cartesian_character (T : G →* SpatialMatrix) (g : G) :
    ((leftRegular ℂ G).tprod (polar T)).character g = 3 * (leftRegular ℂ G).character g := by
  classical
  rw [char_tensor, Pi.mul_apply]
  by_cases h : g = 1
  · subst g; simp [Vector, mul_comm]
  · simp [leftRegular, regular_character, h]

set_option linter.unusedFintypeInType false in
/-- The free orbit contributes at least three copies of the regular representation
to the nuclear Cartesian action, counted here on each irreducible constituent. -/
theorem cartesian_multiplicity (T : G →* SpatialMatrix) (x : X)
    (hx : ∀ g : G, g • x = x → g = 1) (i : IrrepIndex G) :
    3 * degree i ≤ multiplicity i (cartesian X T) := by
  obtain ⟨I, hI⟩ := regular_site_embedding x hx
  have hs := multiplicities_add (cartesian X T) ((leftRegular ℂ G).tprod (polar T))
    (I.range.quotient.tprod (polar T)) (fun g => by
      rw [cartesian_character, quotient_character I hI, add_mul]
      simp only [char_tensor, Pi.mul_apply]) i
  have hm : multiplicity i ((leftRegular ℂ G).tprod (polar T)) = 3 * degree i := by
    have e : characterInner (Representation.character (model i).ρ)
        ((leftRegular ℂ G).tprod (polar T)).character =
        3 * characterInner (fun g => i.val (.mk g)) (leftRegular ℂ G).character := by
      simp only [characterInner, regular_cartesian_character,
        show ∀ g, Representation.character (model i).ρ g = i.val (.mk g) from
          fun g => congrFun i.property.choose_spec.2 (.mk g)]
      simp_rw [show ∀ a b : ℂ, a * (3 * b) = 3 * (a * b) by intros; ring]
      rw [← Finset.mul_sum]; ring
    rw [character_multiplicity, regular_multiplicity] at e
    exact_mod_cast e
  omega

set_option linter.unusedFintypeInType false in
/-- For nonlinear geometry the quotient has the usual internal vibration character. -/
theorem vibrational_character (T : G →* SpatialMatrix) (ht : ∀ g, (T g)ᵀ = T g⁻¹)
    (r : X → Fin 3 → ℝ) (hr : ∀ g x, r (g • x) = T g *ᵥ r x) (hgeom : Nonlinear r) (g : G) :
    (vibrations T ht r hr).character g =
      (ofMulAction ℂ G X).character g * (polar T).character g -
        (polar T).character g - (axial T).character g := by
  have h := quotient_character (rigidMap T ht r hr) (rigid_inj T ht r hr hgeom) g
  rw [cartesian_character, prod_character] at h
  change _ = _ + (vibrations T ht r hr).character g at h
  linear_combination -h

omit [Fintype G] [Fintype X] in
private theorem internal_bound [Finite G] [Finite X] (T : G →* SpatialMatrix)
    (ht : ∀ g, (T g)ᵀ = T g⁻¹)
    (r : X → Fin 3 → ℝ) (hr : ∀ g x, r (g • x) = T g *ᵥ r x) (hgeom : Nonlinear r)
    (hfree : ∃ x : X, ∀ g : G, g • x = x → g = 1) (i : IrrepIndex G)
    (hrig : multiplicity i (polar T) + multiplicity i (axial T) < 3 * degree i) :
    3 * degree i - (multiplicity i (polar T) + multiplicity i (axial T)) ≤
      multiplicity i (vibrations T ht r hr) ∧ 0 < multiplicity i (vibrations T ht r hr) := by
  let : Fintype G := Fintype.ofFinite G
  let : Fintype X := Fintype.ofFinite X
  obtain ⟨x, hx⟩ := hfree
  have h := cartesian_multiplicity T x hx i
  let I := rigidMap T ht r hr
  have hc := multiplicities_add _ _ _ (quotient_character I (rigid_inj T ht r hr hgeom)) i
  have hp := multiplicities_add _ _ _ (prod_character (polar T) (axial T)) i
  change multiplicity i (cartesian X T) = multiplicity i ((polar T).prod (axial T)) +
    multiplicity i (vibrations T ht r hr) at hc
  omega

set_option linter.unusedFintypeInType false in
/-- Removing the six rigid motions leaves at least one copy of every irreducible
representation for a faithful non-abelian point group acting on a noncollinear
nuclear configuration with a free orbit. -/
theorem vibrational_multiplicity (T : G →* SpatialMatrix) (hf : Function.Injective T)
    (ht : ∀ g, (T g)ᵀ = T g⁻¹) (hn : ∃ g h : G, g * h ≠ h * g)
    (r : X → Fin 3 → ℝ) (hr : ∀ g x, r (g • x) = T g *ᵥ r x) (hgeom : Nonlinear r)
    (hfree : ∃ x : X, ∀ g : G, g • x = x → g = 1) (i : IrrepIndex G) :
    3 * degree i - (multiplicity i (polar T) + multiplicity i (axial T)) ≤
      multiplicity i (vibrations T ht r hr) ∧ 0 < multiplicity i (vibrations T ht r hr) :=
  internal_bound T ht r hr hgeom hfree i (rigid_multiplicities T hf hn i).2.2

set_option linter.unusedFintypeInType false in
/-- Free-orbit nonlinear molecules of any finite point group in O(3) have an
internal mode in the non-totally-symmetric electronic square of every absolutely
irreducible degenerate real orthogonal orbital block. The equilateral C₃ᵥ
triangle gives a separate witness with its three nuclei on mirror planes.
Strict first-order splitting also requires a nonvanishing physical linear
vibronic matrix element. Symmetry guarantees a nonzero coupling space. -/
theorem geometry_selection (T : G →* SpatialMatrix) (hf : Function.Injective T)
    (ht : ∀ g, (T g)ᵀ = T g⁻¹) (r : X → Fin 3 → ℝ)
    (hr : ∀ g x, r (g • x) = T g *ᵥ r x) (hgeom : Nonlinear r)
    (hfree : ∃ x : X, ∀ g : G, g • x = x → g = 1)
    (R : G →* OrbitalMatrix d) [IsIrreducible (electronicRep R)] (hd : 2 ≤ d)
    (orth : ∀ g, (R g)ᵀ = R g⁻¹) :
    ∃ i : IrrepIndex G, ¬ Nonempty (Representation.Equiv (model i).ρ (trivial ℂ G ℂ)) ∧
      (∃ J : IntertwiningMap (model i).ρ (vibrations T ht r hr), Function.Injective J ∧ J ≠ 0) ∧
      ∃ C : IntertwiningMap (model i).ρ (symmetricSquare R), C ≠ 0 := by
  let : NeZero d := ⟨by omega⟩
  have hn := noncommuting_of_degenerate (electronicRep R) (by simpa using hd)
  obtain ⟨i, hi, C, hC⟩ := (splitting_channel_iff R orth).mp (by
    have := (traceless_dimension R hd).2
    omega)
  let : IsIrreducible (model i).ρ := i.property.choose_spec.1
  refine ⟨i, hi, (vibrational_selection R (model i).ρ _).mpr ⟨?_,
    (symmetry_allowed_iff R (model i).ρ).mp ⟨C, hC⟩⟩⟩
  rw [character_multiplicity]
  simpa using (vibrational_multiplicity T hf ht hn r hr hgeom hfree i).2

section RealOrbitals

omit [Fintype G] in
private theorem degree_one [IsMulCommutative G] (i : IrrepIndex G) : degree i = 1 := by
  let : IsIrreducible (model i).ρ := i.property.choose_spec.1
  exact IsIrreducible.finrank_eq_one_of_isMulCommutative (model i).ρ

omit [Fintype G] in
private theorem simple_line {A : Type} [AddCommGroup A] [Module ℂ A] (ρ : Representation ℂ G A)
    (hd : finrank ℂ A = 1) : IsIrreducible ρ := by
  let : IsSimpleModule ℂ A := isSimpleModule_iff_finrank_eq_one.mpr hd
  exact {
    exists_pair_ne := ⟨⊥, ⊤, fun e => (bot_ne_top : (⊥ : Submodule ℂ A) ≠ ⊤)
      (congrArg Subrepresentation.toSubmodule e)⟩
    eq_bot_or_eq_top := fun S => (eq_bot_or_eq_top S.toSubmodule).imp
      (fun h => Subrepresentation.toSubmodule_injective h)
      (fun h => Subrepresentation.toSubmodule_injective h) }

omit [Fintype G] in
/-- In a real three-dimensional representation of an abelian group, a pair
of distinct conjugate characters occupies two dimensions with equal multiplicity. -/
private theorem abelian_vector_bound [Finite G] [IsMulCommutative G] (ρ : Representation ℂ G Vector)
    (hr : ∀ h, conj (ρ.character h) = ρ.character h) {g : G} (hg : ρ g ≠ ρ g⁻¹)
    (i : IrrepIndex G) : multiplicity i ρ ≤ 1 := by
  let : Fintype G := Fintype.ofFinite G
  classical
  obtain ⟨j, hj, hm⟩ := separating_constituent ρ hg
  let Q : Representation ℂ G (model j) := (model j).ρ
  let : IsIrreducible Q.dual := simple_line _ (by
    change finrank ℂ ((model j) →ₗ[ℂ] ℂ) = 1
    rw [Module.finrank_linearMap, finrank_self, mul_one]
    exact degree_one j)
  let k := indexOf Q.dual
  have χk (a : G) : Representation.character (model k).ρ a = Q.character a⁻¹ :=
    (congrFun k.property.choose_spec.2 (.mk a)).trans (Q.char_dual a)
  have hjk : j ≠ k := by
    intro e
    have he : Q.character g = Q.character g⁻¹ :=
      (congrArg (fun u : IrrepIndex G => Representation.character (model u).ρ g) e).trans (χk g)
    obtain ⟨a, ha, _⟩ := LinearMap.existsUnique_eq_smul_id_of_finrank_eq_one (degree_one j) (Q g)
    obtain ⟨b, hb, _⟩ := LinearMap.existsUnique_eq_smul_id_of_finrank_eq_one (degree_one j) (Q g⁻¹)
    change LinearMap.trace ℂ _ (Q g) = LinearMap.trace ℂ _ (Q g⁻¹) at he
    have hd : finrank ℂ (model j) = 1 := degree_one j
    have hab : a = b := by simpa [ha, hb, hd] using he
    exact hj (ha.trans ((congrArg (· • LinearMap.id) hab).trans hb.symm))
  have hmk : multiplicity k ρ = multiplicity j ρ := by
    have t : characterInner (Representation.character (model k).ρ) ρ.character =
        conj (characterInner Q.character ρ.character) := by
      simp [characterInner, χk, character_inverse, hr]
    rw [character_multiplicity, character_multiplicity] at t
    simpa using t
  have hsum : ∑ u : IrrepIndex G, multiplicity u ρ = 3 := by
    simpa only [degree_one, mul_one, Vector, Module.finrank_pi, finrank_self,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
        mul_one] using dimension_sum ρ
  have pair := Finset.sum_le_sum_of_subset (f := fun u => multiplicity u ρ)
    (Finset.subset_univ ({j, k} : Finset (IrrepIndex G)))
  simp only [Finset.sum_insert (by simpa using hjk : j ∉ ({k} : Finset _)),
    Finset.sum_singleton, hsum, hmk] at pair
  by_cases hij : i = j
  · subst i; omega
  by_cases hik : i = k
  · subst i; omega
  have triple := Finset.sum_le_sum_of_subset (f := fun u => multiplicity u ρ)
    (Finset.subset_univ ({i, j, k} : Finset (IrrepIndex G)))
  simp [hij, hik, hjk, hsum, hmk] at triple
  omega

omit [Fintype G] in
private theorem abelian_rigid_bound [Finite G] [IsMulCommutative G] (T : G →* SpatialMatrix)
    (hf : Function.Injective T) (ht : ∀ g, (T g)ᵀ = T g⁻¹) {g : G} (hg : g ≠ g⁻¹)
    (i : IrrepIndex G) : multiplicity i (polar T) + multiplicity i (axial T) < 3 * degree i := by
  let : Fintype G := Fintype.ofFinite G
  have tr (h : G) : (polar T).character h = ((T h).trace : ℂ) := by
    change LinearMap.trace ℂ _ (mat T h).toLin' = _
    rw [Matrix.toLin'_apply', Matrix.trace_mulVecLin_eq]
    simp [mat, Matrix.trace]
  have p := abelian_vector_bound (polar T) (fun h => by simp [tr]) (fun e => hg
    (polar_injective T hf e)) i
  have det (h : G) : (T h).det = (T h⁻¹).det := by rw [← ht, Matrix.det_transpose]
  have detu := (Group.isUnit g).map (Matrix.detMonoidHom.comp T)
  have hn : axial T g ≠ axial T g⁻¹ := by
    intro e
    change ((T g).det : ℂ) • polar T g = ((T g⁻¹).det : ℂ) • polar T g⁻¹ at e
    rw [← det] at e
    exact hg (polar_injective T hf (smul_right_injective _
      (Complex.ofReal_ne_zero.mpr detu.ne_zero) e))
  have a := abelian_vector_bound (axial T) (fun h => by
    change conj (LinearMap.trace ℂ Vector (((T h).det : ℂ) • polar T h)) = _
    simp only [map_smul, smul_eq_mul, map_mul, Complex.conj_ofReal]
    change _ * conj ((polar T).character h) = _
    rw [tr, Complex.conj_ofReal]
    change _ = LinearMap.trace ℂ Vector (((T h).det : ℂ) • polar T h)
    rw [map_smul]; exact congrArg (fun z : ℂ => ((T h).det : ℂ) • z) (tr h).symm) hn i
  rw [degree_one]; omega

/-- The orbital action before extension of scalars. -/
abbrev realElectronic (R : G →* Matrix (Fin d) (Fin d) ℝ) : Representation ℝ G (Fin d → ℝ) :=
  Matrix.toLinAlgEquiv'.toMonoidHom.comp R

/-- Entrywise complexification of real orbital matrices. -/
abbrev complexify (R : G →* Matrix (Fin d) (Fin d) ℝ) : G →* OrbitalMatrix d :=
  Complex.ofRealHom.mapMatrix.toMonoidHom.comp R

omit [Fintype G] in
private theorem moves_line (R : G →* Matrix (Fin d) (Fin d) ℝ)
    [IsIrreducible (realElectronic R)] (hd : 2 ≤ d) (j : Fin d) :
    ∃ g : G, ∃ k : Fin d, k ≠ j ∧ R g k j ≠ 0 := by
  classical
  by_contra! hall
  let e : Fin d → ℝ := Pi.single j 1
  have he : e ≠ 0 := by intro h; simpa [e] using congrFun h j
  let P := realElectronic R
  let S : Subrepresentation P :=
    { toSubmodule := ℝ ∙ e
      apply_mem_toSubmodule := by
        intro g v hv
        obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hv
        rw [map_smul]
        apply Submodule.smul_mem
        refine Submodule.mem_span_singleton.mpr ⟨R g j j, ?_⟩
        change _ = R g *ᵥ Pi.single j 1
        rw [Matrix.mulVec_single_one]
        funext k
        by_cases h : k = j
        · subst k; simp [e]
        · simp [e, Pi.single_eq_of_ne h, hall g k h] }
  rcases eq_bot_or_eq_top S with h|h
  · exact he (Submodule.span_singleton_eq_bot.mp (congrArg Subrepresentation.toSubmodule h))
  · have h' : ℝ ∙ e = ⊤ := congrArg Subrepresentation.toSubmodule h
    have t := finrank_span_singleton (K := ℝ) he
    rw [h', finrank_top] at t
    simp at t
    omega

omit [Fintype G] in
private theorem moving_not_involution [IsMulCommutative G]
    (R : G →* Matrix (Fin d) (Fin d) ℝ) [IsIrreducible (realElectronic R)]
    {g : G} {j k : Fin d} (hkj : k ≠ j) (hm : R g k j ≠ 0) : g ≠ g⁻¹ := by
  intro h
  let P := realElectronic R
  let L : IntertwiningMap P P := ⟨P g, fun a => by
    change P g * P a = P a * P g
    rw [← map_mul, ← map_mul, mul_comm']⟩
  let v : Fin d → ℝ := Pi.single j 1
  have hv : (P g v) k = R g k j := congrFun (Matrix.mulVec_single_one (R g) j) k
  have hv0 : v k = 0 := Pi.single_eq_of_ne hkj _
  have hn : L - 1 ≠ 0 := by
    intro hz
    have t := DFunLike.congr_fun (sub_eq_zero.mp hz) v
    exact hm (hv.symm.trans ((congrFun t k).trans hv0))
  have hinj := (IsIrreducible.injective_or_eq_zero (L-1)).resolve_right hn
  have hgg : g * g = 1 := by nth_rw 2 [h]; exact mul_inv_cancel g
  have hx : P g (P g v) = v := by
    rw [← mul_apply_eq_comp, ← map_mul, hgg, map_one, one_apply_eq_self]
  have hz : P g v + v = 0 := by
    apply hinj
    change P g (P g v + v) - (P g v + v) = P g 0 - 0
    rw [map_add, hx, map_zero]; abel
  have hh := congrFun hz k
  simp [hv, hv0, hm] at hh

set_option linter.unusedFintypeInType false in
/-- This form only requires irreducibility over the reals. It also covers real
doublets of abelian point groups whose complexifications split into conjugate
lines. Every nonlinear configuration with a free orbit has a non-totally-symmetric
internal mode and a nonzero symmetry-allowed linear coupling.
The equilateral C₃ᵥ triangle has its three nuclei on mirror planes. Strict
first-order splitting requires a nonzero physical linear vibronic matrix element. -/
theorem real_geometry_selection (T : G →* SpatialMatrix) (hf : Function.Injective T)
    (ht : ∀ g, (T g)ᵀ = T g⁻¹) (r : X → Fin 3 → ℝ)
    (hr : ∀ g x, r (g • x) = T g *ᵥ r x) (hgeom : Nonlinear r)
    (hfree : ∃ x : X, ∀ g : G, g • x = x → g = 1)
    (R : G →* Matrix (Fin d) (Fin d) ℝ) [IsIrreducible (realElectronic R)] (hd : 2 ≤ d) :
    ∃ i : IrrepIndex G, ¬ Nonempty (Representation.Equiv (model i).ρ (trivial ℂ G ℂ)) ∧
      (∃ J : IntertwiningMap (model i).ρ (vibrations T ht r hr), Function.Injective J ∧ J ≠ 0) ∧
      ∃ C : IntertwiningMap (model i).ρ (symmetricSquare (complexify R)), C ≠ 0 := by
  classical
  let j : Fin d := ⟨0, by omega⟩
  obtain ⟨g, k, hkj, hm⟩ := moves_line R hd j
  let A : symmetricTensors d := ⟨Matrix.single j j 1, Matrix.transpose_single ..⟩
  let σ := symmetricSquare (complexify R)
  have hσ : σ g ≠ σ 1 := by
    intro e
    have hh := congrArg (fun L : Module.End ℂ (symmetricTensors d) => (L A).val k k) e
    rw [map_one] at hh
    change (complexify R g * (Matrix.single j j 1 : OrbitalMatrix d) * (complexify R g)ᵀ) k k =
      (Matrix.single j j 1 : OrbitalMatrix d) k k at hh
    simp [Matrix.mul_apply, Matrix.single_apply, Ne.symm hkj, ite_and, complexify, hm] at hh
  obtain ⟨i, hi, hpos⟩ := separating_constituent σ hσ
  let Q : Representation ℂ G (model i) := (model i).ρ
  let : IsIrreducible Q := i.property.choose_spec.1
  have hnt : ¬ Nonempty (Q.Equiv (trivial ℂ G ℂ)) := by
    rintro ⟨E⟩
    apply hi
    apply LinearMap.ext
    intro w
    apply E.toLinearEquiv.injective
    exact (IntertwiningMap.isIntertwining Q (trivial ℂ G ℂ) E.toIntertwiningMap g w).trans
      (IntertwiningMap.isIntertwining Q (trivial ℂ G ℂ) E.toIntertwiningMap 1 w).symm
  have hb : multiplicity i (polar T) + multiplicity i (axial T) < 3 * degree i := by
    by_cases hn : ∃ a b : G, a * b ≠ b * a
    · exact (rigid_multiplicities T hf hn i).2.2
    · push Not at hn
      let : IsMulCommutative G := isMulCommutative_iff.mpr hn
      exact abelian_rigid_bound T hf ht (moving_not_involution R hkj hm) i
  have hv := (internal_bound T ht r hr hgeom hfree i hb).2
  refine ⟨i, hnt, (vibrational_selection (complexify R) Q _).mpr ⟨?_, ?_⟩⟩
  · rw [character_multiplicity]; simpa using hv
  · rw [coupling_multiplicity]; simpa using hpos

end RealOrbitals

end FreeOrbit

end FormalChem.QuantumChemistry.JahnTeller

end
