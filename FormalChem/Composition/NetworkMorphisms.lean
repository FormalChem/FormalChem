module

public import Chemlib.Composition.PlaceInvariants
public import Chemlib.Kinetics.MassAction
public import Mathlib.CategoryTheory.Types.Basic

/-!
# Network morphisms and steady states

A map sums multiplicities over species fibers, respects both reaction endpoints,
and can identify parallel channels. Pulling back a concentration makes its
mass-action monomials agree exactly. Pushing forward an arbitrary concentration
requires a separate kinetic hypothesis on the reaction fluxes. The functor uses
zeros of the mass-action field on the full real coordinate space. Surjectivity
on species carries positive equilibria to positive equilibria.

Reference: M. Feinberg, *Lectures on Chemical Reaction Networks* (1979), Lecture 5.

Scope note: A surjective image can change deficiency. The exact
change compares the dimensions lost from incidence and stoichiometric images.
Identifying A and B in the network 0 → A, 0 → A+B gives 0 → X, 0 → 2X.
Both reactions have constant mass-action flux, so the quotient also respects kinetics.

## Physical Scope
- Quantities use the units and types declared by this module.
- Positivity and regularity hypotheses mark its admissible regime.
- Equations follow the stated coordinates and constitutive conventions.
- Results cover the finite or asymptotic regime in their hypotheses.
- Behavior outside those hypotheses is not inferred by these results.
-/

@[expose] public section

namespace FormalChem.Composition.NetworkMorphisms

open Chemlib.Kinetics Chemlib.Kinetics.ReactionNetwork
open scoped BigOperators
noncomputable section

variable {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]
  [DecidableEq I] [DecidableEq J] [DecidableEq K]

/-- Sum the coordinates having a common image label. -/
def fiberSum {A : Type*} [AddCommMonoid A] (f : I → J) (x : I → A) (j : J) : A :=
  ∑ i ∈ Finset.univ.filter (fun i => f i = j), x i

private theorem fiberSum_id {A : Type*} [AddCommMonoid A] (x : I → A) :
    fiberSum id x = x := by
  funext i
  simp [fiberSum, Finset.sum_filter]

omit [Fintype K] [DecidableEq I] in
private theorem fiberSum_comp {A : Type*} [AddCommMonoid A] (f : I → J) (g : J → K)
    (x : I → A) : fiberSum (g ∘ f) x = fiberSum g (fiberSum f x) := by
  funext k
  simp [fiberSum, Finset.sum_fiberwise_eq_sum_filter, Function.comp_apply]

/-- The real linear map induced by a finite label map. -/
def push (f : I → J) : (I → ℝ) →ₗ[ℝ] (J → ℝ) where
  toFun := fiberSum f
  map_add' _ _ := by ext; simp [fiberSum, Finset.sum_add_distrib]
  map_smul' _ _ := by ext; simp [fiberSum, Finset.mul_sum]

omit [DecidableEq I] in
private theorem weighted_sum {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (f : I → J) (v : I → ℝ) (w : J → E) :
    (∑ j, fiberSum f v j • w j) = ∑ i, v i • w (f i) := by
  unfold fiberSum
  simp_rw [Finset.sum_smul]
  rw [← Finset.sum_fiberwise Finset.univ f (fun i => v i • w (f i))]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i hi => by
    rw [(Finset.mem_filter.mp hi).2]

omit [DecidableEq I] in
private theorem column_naturality {E F : Type*} [AddCommMonoid E] [Module ℝ E]
    [AddCommMonoid F] [Module ℝ F] (f : I → J) (L : E →ₗ[ℝ] F) (a : I → E) (b : J → F)
    (h : ∀ i, L (a i) = b (f i)) (v : I → ℝ) :
    L (columnMap a v) = columnMap b (push f v) := by
  change L (∑ i, v i • a i) = ∑ j, fiberSum f v j • b j
  simp [weighted_sum, h]

omit [Fintype J] in
private theorem push_single (f : I → J) (i : I) :
    push f (Pi.single i 1) = Pi.single (f i) 1 := by
  funext j
  simp [push, fiberSum, Pi.single_apply, eq_comm]

/-- A finite labelled network, bundled so that its label types may vary. -/
structure Network where
  /-- Species type. -/
  S : Type
  /-- Complex type. -/
  C : Type
  /-- Reaction type. -/
  R : Type
  [finiteS : Fintype S]
  [finiteC : Fintype C]
  [finiteR : Fintype R]
  [decS : DecidableEq S]
  [decC : DecidableEq C]
  [decR : DecidableEq R]
  /-- Reaction network on these carriers. -/
  net : ReactionNetwork S C R

attribute [instance] Network.finiteS Network.finiteC Network.finiteR
  Network.decS Network.decC Network.decR

variable {A B D : Network}

/-- Compatibility of labelled complexes and directed reaction endpoints. -/
structure Hom (A B : Network) where
  /-- Map of species. -/
  species : A.S → B.S
  /-- Map of complexes. -/
  complex : A.C → B.C
  /-- Map of reactions. -/
  reaction : A.R → B.R
  map_complex : ∀ c, fiberSum species (A.net.complexVec c) = B.net.complexVec (complex c)
  map_source : ∀ r, complex (A.net.source r) = B.net.source (reaction r)
  map_target : ∀ r, complex (A.net.target r) = B.net.target (reaction r)

/-- Identity network morphism. -/
def Hom.identity (A : Network) : Hom A A :=
  ⟨id, id, id, fun _ => by exact fiberSum_id _, fun _ => rfl, fun _ => rfl⟩

/-- Composition of network morphisms. -/
def Hom.then (f : Hom A B) (g : Hom B D) : Hom A D where
  species := g.species ∘ f.species
  complex := g.complex ∘ f.complex
  reaction := g.reaction ∘ f.reaction
  map_complex c := by rw [fiberSum_comp, f.map_complex, g.map_complex]; rfl
  map_source r := by simp [f.map_source, g.map_source]
  map_target r := by simp [f.map_target, g.map_target]

instance : CategoryTheory.Category Network where
  Hom := Hom
  id := Hom.identity
  comp := Hom.then

variable (f : Hom A B)

/-- Complex formation commutes with pushforward. -/
theorem complex_commutes (v : A.C → ℝ) :
    push f.species (A.net.complexMap v) = B.net.complexMap (push f.complex v) := by
  apply column_naturality
  intro c
  funext j
  have h := congrFun (f.map_complex c) j
  change (∑ i ∈ Finset.univ.filter (fun i => f.species i = j), _) = _
  simpa only [fiberSum, Nat.cast_sum] using congrArg (Nat.cast : ℕ → ℝ) h

/-- Linearized source and target send a channel weight to its endpoint. -/
theorem endpoint_commutes (a : A.R → A.C) (b : B.R → B.C)
    (h : ∀ r, f.complex (a r) = b (f.reaction r)) (v : A.R → ℝ) :
    push f.complex (push a v) = push b (push f.reaction v) := by
  change fiberSum f.complex (fiberSum a v) = fiberSum b (fiberSum f.reaction v)
  rw [← fiberSum_comp, ← fiberSum_comp, show f.complex ∘ a = b ∘ f.reaction from funext h]

/-- Endpoint incidence, before multiplying by the complex matrix. -/
theorem incidence_commutes (v : A.R → ℝ) :
    push f.complex (A.net.incidenceMap v) = B.net.incidenceMap (push f.reaction v) := by
  apply column_naturality
  intro r
  simp [incidenceColumn, push_single, f.map_target, f.map_source]

/-- Stoichiometry commutes with pushforward. -/
theorem stoichiometry_commutes (v : A.R → ℝ) :
    push f.species (A.net.complexMap (A.net.incidenceMap v)) =
      B.net.complexMap (B.net.incidenceMap (push f.reaction v)) := by
  rw [complex_commutes, incidence_commutes]

/-- Place invariants of the image give conserved pools in the source net. -/
theorem pullback_placeInvariant (y : B.S → ℚ)
    (hy : Chemlib.Composition.PlaceInvariants.IsLeftKernel
      (Chemlib.Composition.PetriNet.ofReactionNetwork B.net) y) :
    Chemlib.Composition.PlaceInvariants.IsLeftKernel (Chemlib.Composition.PetriNet.ofReactionNetwork
      A.net) (y ∘ f.species) := by
  funext r
  have pool (c : A.C) :
      (∑ j, y j * (B.net.complexVec (f.complex c) j : ℚ)) =
        ∑ i, y (f.species i) * (A.net.complexVec c i : ℚ) := by
    rw [← f.map_complex, ← Finset.sum_fiberwise Finset.univ f.species
      (fun i => y (f.species i) * (A.net.complexVec c i : ℚ))]
    apply Finset.sum_congr rfl
    intro j _
    simp only [fiberSum, Nat.cast_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]
  have h := congrFun hy (f.reaction r)
  simp only [Matrix.vecMul, dotProduct, Chemlib.Composition.PlaceInvariants.rationalIncidence,
    Matrix.map_apply,
    Int.coe_castRingHom, Chemlib.Composition.PetriNet.incidence,
      Chemlib.Composition.PetriNet.ofReactionNetwork, Int.cast_sub,
    Int.cast_natCast, mul_sub, Finset.sum_sub_distrib, Pi.zero_apply, Function.comp_apply] at h ⊢
  rwa [← f.map_target, ← f.map_source, pool, pool] at h

/-- Conservation along reachable markings. -/
theorem conserved_on_reachable (y : B.S → ℚ)
    (hy : Chemlib.Composition.PlaceInvariants.IsLeftKernel
      (Chemlib.Composition.PetriNet.ofReactionNetwork B.net) y)
    {m n : Chemlib.Composition.PetriNet.Marking A.S} (h : Chemlib.Composition.PetriNet.Reachable
      (Chemlib.Composition.PetriNet.ofReactionNetwork A.net) m n) :
    Chemlib.Composition.PlaceInvariants.weightedMass (y ∘ f.species) n =
      Chemlib.Composition.PlaceInvariants.weightedMass (y ∘ f.species) m :=
  Chemlib.Composition.PlaceInvariants.weightedMass_reachable (pullback_placeInvariant f y hy) h

/-- The mass-action rate of each labelled reaction. -/
def flux (A : Network) (k : Rates A.R) (x : A.S → ℝ) :=
  A.net.sourceFluxMap k (fun c => monomial (A.net.complexVec c) x)

/-- Pullback formula for complex monomials. -/
theorem monomial_pullback (x : B.S → ℝ) (c : A.C) :
    monomial (A.net.complexVec c) (x ∘ f.species) =
      monomial (B.net.complexVec (f.complex c)) x := by
  unfold monomial
  rw [← f.map_complex, ← Finset.prod_fiberwise Finset.univ f.species
    (fun i => (x ∘ f.species) i ^ A.net.complexVec c i)]
  apply Finset.prod_congr rfl
  intro j _
  simp only [fiberSum, ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_congr rfl fun i hi => by simp [(Finset.mem_filter.mp hi).2]

/-- Pullback formula for reaction flux. -/
theorem flux_pullback (k : Rates A.R) (x : B.S → ℝ) :
    push f.reaction (flux A k (x ∘ f.species)) = flux B (push f.reaction k) x := by
  funext r
  change (∑ i ∈ Finset.univ.filter (fun i => f.reaction i = r),
    k i * monomial (A.net.complexVec (A.net.source i)) (x ∘ f.species)) =
    (∑ i ∈ Finset.univ.filter (fun i => f.reaction i = r), k i) *
      monomial (B.net.complexVec (B.net.source r)) x
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun i hi => by
    rw [monomial_pullback, f.map_source, (Finset.mem_filter.mp hi).2]

/-- Transport of the vector field under a flux identity. -/
theorem vectorField_of_flux {k : Rates A.R} {l : Rates B.R} {x : A.S → ℝ} {z : B.S → ℝ}
    (h : push f.reaction (flux A k x) = flux B l z) :
    push f.species (A.net.massActionVF k x) = B.net.massActionVF l z := by
  change push _ (A.net.complexMap (A.net.incidenceMap (flux A k x))) = _
  rw [stoichiometry_commutes, h]
  rfl

/-- Vector field induced by flux pullback. -/
theorem vectorField_pullback (k : Rates A.R) (x : B.S → ℝ) :
    push f.species (A.net.massActionVF k (x ∘ f.species)) =
      B.net.massActionVF (push f.reaction k) x :=
  vectorField_of_flux f (flux_pullback f k x)

/-- Transport of complex balance under a flux identity. -/
theorem complexBalanced_of_flux {k : Rates A.R} {l : Rates B.R} {x : A.S → ℝ} {z : B.S → ℝ}
    (hz : IsPos z) (h : push f.reaction (flux A k x) = flux B l z)
    (hx : A.net.IsComplexBalanced k x) : B.net.IsComplexBalanced l z := by
  refine ⟨hz, ?_⟩
  change B.net.incidenceMap (flux B l z) = 0
  rw [← h, ← incidence_commutes, show A.net.incidenceMap (flux A k x) = 0 from hx.2, map_zero]

/-- Mass-action systems with fixed channel rate constants. -/
structure System extends Network where
  /-- Rate constant of each reaction. -/
  rate : Rates toNetwork.R

variable {P Q T : System}

/-- Exact lumping of channel fluxes at every aggregated concentration. -/
structure KineticHom (P Q : System) extends Hom P.toNetwork Q.toNetwork where
  map_flux : ∀ x, push reaction (flux P.toNetwork P.rate x) =
    flux Q.toNetwork Q.rate (push species x)

private theorem push_id (x : I → ℝ) : push id x = x := fiberSum_id x

omit [Fintype K] [DecidableEq I] in
private theorem push_comp (f : I → J) (g : J → K) (x : I → ℝ) :
    push (g ∘ f) x = push g (push f x) := fiberSum_comp f g x

instance : CategoryTheory.Category System where
  Hom := KineticHom
  id P := { Hom.identity P.toNetwork with
    map_flux := fun x => by change push id _ = flux _ _ (push id x); rw [push_id, push_id] }
  comp f g := { f.toHom.then g.toHom with
    map_flux := fun x => by
      change push (g.reaction ∘ f.reaction) _ = flux _ _ (push (g.species ∘ f.species) x)
      rw [push_comp, push_comp, f.map_flux, g.map_flux] }

/-- The object part includes all zeros of the polynomial mass-action field. -/
def SteadyStates (P : System) := {x : P.S → ℝ // P.net.massActionVF P.rate x = 0}

/-- Induced map on steady states. -/
def mapSteadyState (f : KineticHom P Q) (x : SteadyStates P) : SteadyStates Q :=
  ⟨push f.species x.val, by
    rw [← vectorField_of_flux f.toHom (f.map_flux x.val), x.property, map_zero]⟩

/-- Identities and composition transport steady concentrations functorially. -/
def steadyStateFunctor : CategoryTheory.Functor System (Type _) where
  obj := SteadyStates
  map f := TypeCat.ofHom (mapSteadyState f)
  map_id P := by
    apply CategoryTheory.ConcreteCategory.hom_ext
    intro x
    exact Subtype.ext (push_id x.val)
  map_comp f g := by
    apply CategoryTheory.ConcreteCategory.hom_ext
    intro x
    exact Subtype.ext (push_comp f.species g.species x.val)

omit [DecidableEq I] [Fintype J] in
private theorem push_positive {f : I → J} (hs : Function.Surjective f)
    {x : I → ℝ} (hx : IsPos x) : IsPos (push f x) := by
  intro j
  obtain ⟨i, hi⟩ := hs j
  exact Finset.sum_pos (fun a _ => hx a) ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩

/-- A species-surjective kinetic morphism preserves positive steady states. -/
theorem map_posEquilibrium (f : KineticHom P Q) (hs : Function.Surjective f.species)
    {x : P.S → ℝ} (hx : P.net.IsPosEquilibrium P.rate x) :
    Q.net.IsPosEquilibrium Q.rate (push f.species x) :=
  ⟨push_positive hs hx.1, (mapSteadyState f ⟨x, hx.2⟩).property⟩

/-- Complex flux balance descends to the positive aggregated concentration. -/
theorem map_complexBalanced (f : KineticHom P Q) (hs : Function.Surjective f.species)
    {x : P.S → ℝ} (hx : P.net.IsComplexBalanced P.rate x) :
    Q.net.IsComplexBalanced Q.rate (push f.species x) :=
  complexBalanced_of_flux f.toHom (push_positive hs hx.1) (f.map_flux x) hx

/-- Rank-nullity restricted to the subspace of admissible displacements. -/
private theorem rank_on {E F : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    [AddCommGroup F] [Module ℝ F] (L : E →ₗ[ℝ] F) (U : Submodule ℝ E) :
    Module.finrank ℝ (U.map L) + Module.finrank ℝ (LinearMap.ker L ⊓ U : Submodule ℝ E) =
      Module.finrank ℝ U := by
  have h := (L.domRestrict U).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict, ← U.finrank_map_subtype_eq (LinearMap.ker
    (L.domRestrict U))] at h
  have eqn : (LinearMap.ker (L.domRestrict U)).map U.subtype = LinearMap.ker L ⊓ U := by
    change ((LinearMap.ker L).comap U.subtype).map U.subtype = _
    rw [Submodule.map_comap_eq, Submodule.range_subtype, inf_comm]
  rwa [eqn] at h

omit [DecidableEq I] [Fintype J] in
private theorem push_surjective (f : I → J) (hf : Function.Surjective f) :
    Function.Surjective (push f) := by
  classical
  let _ := Fintype.ofSurjective f hf
  intro y
  obtain ⟨g, hg⟩ := hf.hasRightInverse
  exact ⟨push g y, by rw [← push_comp, show f ∘ g = id from funext hg, push_id]⟩

/-- Incidence motions lost when complex labels are identified. -/
def incidenceLoss (f : Hom A B) :=
  Module.finrank ℝ (LinearMap.ker (push f.complex) ⊓ LinearMap.range A.net.incidenceMap :
    Submodule ℝ (A.C → ℝ))

/-- Species displacements lost when species labels are identified. -/
def stoichLoss (f : Hom A B) :=
  Module.finrank ℝ (LinearMap.ker (push f.species) ⊓
    (LinearMap.range A.net.incidenceMap).map A.net.complexMap : Submodule ℝ (A.S → ℝ))

/-- Only surjectivity on reactions is needed for both image spaces to be exhausted. -/
theorem deficiency_image_balance (hr : Function.Surjective f.reaction) :
    B.net.deficiency + incidenceLoss f = A.net.deficiency + stoichLoss f := by
  let U := LinearMap.range A.net.incidenceMap
  let V := LinearMap.range B.net.incidenceMap
  have hi : U.map (push f.complex) = V := by
    apply le_antisymm
    · rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩
      exact ⟨_, (incidence_commutes f v).symm⟩
    · rintro _ ⟨w, rfl⟩
      obtain ⟨v, rfl⟩ := push_surjective _ hr w
      exact ⟨_, ⟨v, rfl⟩, incidence_commutes f v⟩
  have hs : (U.map A.net.complexMap).map (push f.species) = V.map B.net.complexMap := by
    rw [← hi, ← Submodule.map_comp, ← Submodule.map_comp]
    congr 1
    exact LinearMap.ext (complex_commutes f)
  have a := rank_on A.net.complexMap U
  have b := rank_on B.net.complexMap V
  have c := rank_on (push f.complex) U
  have d := rank_on (push f.species) (U.map A.net.complexMap)
  rw [hi] at c
  rw [hs] at d
  change Module.finrank ℝ (U.map A.net.complexMap) + A.net.deficiency = _ at a
  change Module.finrank ℝ (V.map B.net.complexMap) + B.net.deficiency = _ at b
  change Module.finrank ℝ V + incidenceLoss f = _ at c
  change Module.finrank ℝ (V.map B.net.complexMap) + stoichLoss f = _ at d
  omega

/-- Criterion for equality of deficiencies. -/
theorem deficiency_eq_iff (hr : Function.Surjective f.reaction) :
    A.net.deficiency = B.net.deficiency ↔ incidenceLoss f = stoichLoss f := by
  have := deficiency_image_balance f hr
  omega

/-- Criterion for a deficiency inequality. -/
theorem deficiency_le_iff (hr : Function.Surjective f.reaction) :
    B.net.deficiency ≤ A.net.deficiency ↔ stoichLoss f ≤ incidenceLoss f := by
  have := deficiency_image_balance f hr
  omega

open CategoryTheory in
/-- Deficiency is invariant under network isomorphism. -/
theorem deficiency_iso (e : A ≅ B) : A.net.deficiency = B.net.deficiency := by
  have h := e.hom_inv_id
  have h' := e.inv_hom_id
  have hc : e.inv.complex ∘ e.hom.complex = id := congrArg Hom.complex h
  have hs : e.inv.species ∘ e.hom.species = id := congrArg Hom.species h
  have hr : e.hom.reaction ∘ e.inv.reaction = id := congrArg Hom.reaction h'
  have inj {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
      (a : I → J) (b : J → I) (hab : b ∘ a = id) : Function.Injective (push a) := by
    apply Function.LeftInverse.injective (g := push b)
    intro x
    rw [← push_comp, hab, push_id]
  apply (deficiency_eq_iff e.hom (fun r => ⟨e.inv.reaction r, congrFun hr r⟩)).2
  have kc : LinearMap.ker (push e.hom.complex) = ⊥ := LinearMap.ker_eq_bot_of_injective (inj _ _ hc)
  have ks : LinearMap.ker (push e.hom.species) = ⊥ := LinearMap.ker_eq_bot_of_injective (inj _ _ hs)
  rw [incidenceLoss, stoichLoss, kc, ks, bot_inf_eq, bot_inf_eq]
  rw [finrank_bot, finrank_bot]

/-- Two zero-order reactions produce A and A+B, respectively. -/
abbrev splitFork : Network where
  S := Fin 2
  C := Fin 3
  R := Fin 2
  net := ⟨![![0, 0], ![1, 0], ![1, 1]], fun _ => 0, Fin.succ⟩

/-- The quotient produces X and 2X from the zero complex. -/
abbrev mergedFork : Network where
  S := Unit
  C := Fin 3
  R := Fin 2
  net := ⟨fun c _ => c.val, fun _ => 0, Fin.succ⟩

/-- Quotient morphism of a fork network. -/
def forkQuotient : Hom splitFork mergedFork where
  species := fun _ => ()
  complex := id
  reaction := id
  map_complex := by decide
  map_source _ := rfl
  map_target _ := rfl

/-- Equip both networks with the same arbitrary rate constants. Since both reactants
are the zero complex, the quotient aggregates flux at every concentration. -/
def kineticForkQuotient (k : Rates (Fin 2)) :
    KineticHom ⟨splitFork, k⟩ ⟨mergedFork, k⟩ where
  toHom := forkQuotient
  map_flux x := by
    change push id _ = _
    rw [push_id]
    funext r
    change k r * monomial (![0, 0] : Fin 2 → ℕ) x =
      k r * monomial (fun _ : Unit => 0) _
    simp [monomial, Fin.prod_univ_two]

private theorem split_deficiency : splitFork.net.deficiency = 0 := by
  apply Submodule.finrank_eq_zero.mpr
  apply eq_bot_iff.mpr
  intro x hx
  obtain ⟨hy, v, hv⟩ := hx
  have total := splitFork.net.sum_incidenceMap v
  rw [hv] at total
  change (∑ i : Fin 3, x i) = 0 at total
  rw [Fin.sum_univ_three] at total
  have h0 := congrFun (LinearMap.mem_ker.mp hy) (0 : Fin 2)
  have h1 := congrFun (LinearMap.mem_ker.mp hy) (1 : Fin 2)
  norm_num [splitFork, complexMap, columnMap, Fin.sum_univ_three, Finset.sum_apply] at h0 h1
  rw [Fin.sum_univ_three] at h0 h1
  norm_num at h0 h1
  change x = 0
  funext i
  change x i = 0
  fin_cases i <;> simp_all

private def defectVector : Fin 3 → ℝ := ![1, -2, 1]

private theorem merged_deficiency : mergedFork.net.deficiency = 1 := by
  have nonzero : defectVector ≠ 0 := fun h => by
    have := congrFun h 0
    norm_num [defectVector] at this
  unfold ReactionNetwork.deficiency
  rw [← finrank_span_singleton (K := ℝ) nonzero]
  apply congrArg (fun U : Submodule ℝ (Fin 3 → ℝ) => Module.finrank ℝ U)
  apply le_antisymm
  · intro x hx
    obtain ⟨hy, v, hv⟩ := hx
    have total := mergedFork.net.sum_incidenceMap v
    rw [hv] at total
    change (∑ i : Fin 3, x i) = 0 at total
    rw [Fin.sum_univ_three] at total
    have mass := congrFun (LinearMap.mem_ker.mp hy) ()
    norm_num [mergedFork, complexMap, columnMap, Fin.sum_univ_three, Finset.sum_apply] at mass
    rw [Fin.sum_univ_three] at mass
    norm_num at mass
    apply Submodule.mem_span_singleton.mpr
    refine ⟨x 2, ?_⟩
    funext i
    fin_cases i <;> norm_num [defectVector] <;> linarith
  · apply (Submodule.span_singleton_le_iff_mem ..).mpr
    constructor
    · apply LinearMap.mem_ker.mpr
      funext i
      norm_num [mergedFork, complexMap, columnMap, defectVector]
      rw [Fin.sum_univ_three]
      norm_num
    · refine ⟨![-2, 1], ?_⟩
      funext i
      fin_cases i <;>
        norm_num [mergedFork, incidenceMap, incidenceColumn, columnMap, Fin.sum_univ_two,
          Pi.single_apply, defectVector, Fin.succ] <;>
        rw [Fin.sum_univ_two] <;> norm_num <;> simp +decide
      norm_num

/-- All three label maps are onto, yet the deficiency increases from zero to one. -/
theorem surjective_deficiency_counterexample (k : Rates (Fin 2)) :
    Function.Surjective (kineticForkQuotient k).species ∧
    Function.Surjective (kineticForkQuotient k).complex ∧
    Function.Surjective (kineticForkQuotient k).reaction ∧
    splitFork.net.deficiency = 0 ∧ mergedFork.net.deficiency = 1 :=
  ⟨fun _ => ⟨(0 : Fin 2), rfl⟩, Function.surjective_id, Function.surjective_id, split_deficiency,
    merged_deficiency⟩

end
end FormalChem.Composition.NetworkMorphisms
