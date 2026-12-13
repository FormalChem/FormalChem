/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Pi
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Reaction networks and stoichiometric subspaces

## ModelAssumptions

- **Premise structure**: `ReactionNetwork` (3 local fields — `complexVec`, `source`, `target`; no
  parent).
- **Physical idealizations**: A directed reaction replaces one complex by another with natural
  species multiplicities.
- **Validity regime**: Finite sets support incidence sums and class counts. The network itself
  specifies no rates or concentration units.
- **Failure modes**: Coincident source and target give a zero reaction vector even for a labeled
  reaction.
- **Regime-independent results**: Every incidence column sums to zero independently of positivity
  or reversibility.
-/

namespace ChemPaperLib.Kinetics

open scoped BigOperators
noncomputable section

/-- Strict positivity of every coordinate. -/
def IsPos {S : Type*} (x : S → ℝ) : Prop := ∀ i, 0 < x i

/-- The reaction labels distinguish parallel channels, including projected loops. -/
structure ReactionNetwork (S C R : Type*) [Fintype S] [Fintype C] [Fintype R]
    [DecidableEq S] [DecidableEq C] [DecidableEq R] where
  /-- Species multiplicities of each complex. -/
  complexVec : C → S → ℕ
  /-- Source complex of a reaction. -/
  source : R → C
  /-- Target complex of a reaction. -/
  target : R → C

namespace ReactionNetwork

variable {S C R : Type*} [Fintype S] [Fintype C] [Fintype R]
  [DecidableEq S] [DecidableEq C] [DecidableEq R] (N : ReactionNetwork S C R)

/-- Complexes occurring as a source or target. -/
def reactionEndpoints : Finset C := Finset.univ.image N.source ∪ Finset.univ.image N.target

/-- Every complex occurs as a reaction endpoint. -/
def HasNoIsolatedComplexes : Prop := ∀ c, c ∈ N.reactionEndpoints

/-- Distinct labels have distinct species multiplicity vectors. -/
def HasDistinctComplexes := Function.Injective N.complexVec

/-- Target multiplicities minus source multiplicities over the reals. -/
def rxnVec (r : R) (i : S) : ℝ := N.complexVec (N.target r) i - (N.complexVec (N.source r) i : ℝ)

/-- Linear map taking a coefficient vector to the corresponding combination of columns. -/
def columnMap {ι E : Type*} [Fintype ι] [AddCommMonoid E] [Module ℝ E]
    (col : ι → E) : (ι → ℝ) →ₗ[ℝ] E where
  toFun v := ∑ j, v j • col j
  map_add' u v := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' a v := by simp [Finset.smul_sum, smul_smul]

/-- Linear map whose columns are the complex multiplicities. -/
def complexMap := columnMap (fun c i => (N.complexVec c i : ℝ))

/-- Target basis vector minus source basis vector. -/
def incidenceColumn (r : R) : C → ℝ := Pi.single (N.target r) 1 - Pi.single (N.source r) 1

/-- Linear map with one incidence column per reaction. -/
def incidenceMap := columnMap N.incidenceColumn

@[simp] theorem columnMap_single {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommMonoid E] [Module ℝ E] (col : ι → E) (i : ι) :
    columnMap col (Pi.single i 1) = col i := by
  simp [columnMap, Pi.single_apply, ite_smul]

@[simp] theorem incidenceMap_single (r : R) :
    N.incidenceMap (Pi.single r 1) = N.incidenceColumn r := columnMap_single _ _

@[simp] theorem complexMap_incidenceColumn (r : R) :
    N.complexMap (N.incidenceColumn r) = N.rxnVec r := by
  rw [incidenceColumn, map_sub]
  simp only [complexMap, columnMap_single]
  rfl

theorem sum_incidenceColumn (r : R) : ∑ c, N.incidenceColumn r c = 0 := by
  simp [incidenceColumn, Finset.sum_sub_distrib, Pi.single_apply]

theorem sum_incidenceMap (v : R → ℝ) : ∑ c, N.incidenceMap v c = 0 := by
  change ∑ c, (∑ r, v r • N.incidenceColumn r) c = 0
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_comm]
  simp [← Finset.mul_sum, sum_incidenceColumn]

/-- Real span of the reaction vectors. -/
def stoichSubspace := Submodule.span ℝ (Set.range N.rxnVec)

/-- Existence of a directed reaction from `a` to `b`. -/
def HasEdge (a b : C) : Prop := ∃ r, N.source r = a ∧ N.target r = b

/-- Complexes modulo undirected connectivity. -/
abbrev LinkageClass := Quotient (Relation.EqvGen.setoid N.HasEdge)

/-- Undirected component containing a complex. -/
def linkageClassOf (a : C) : N.LinkageClass := Quotient.mk _ a

/-- Reachability by a possibly empty directed path. -/
abbrev Reaches := Relation.ReflTransGen N.HasEdge

/-- Equivalence relation of mutual reachability. -/
def strongSetoid : Setoid C where
  r a b := N.Reaches a b ∧ N.Reaches b a
  iseqv := ⟨fun _ => ⟨.refl, .refl⟩, fun h => h.symm,
    fun h g => ⟨h.1.trans g.1, g.2.trans h.2⟩⟩

/-- Complexes modulo mutual reachability. -/
abbrev StrongLinkageClass := Quotient N.strongSetoid

/-- Strongly connected component containing a complex. -/
def strongClassOf (a : C) : N.StrongLinkageClass := Quotient.mk _ a

/-- No reaction leaves this strongly connected component. -/
def IsTerminalStrongLinkageClass (L : N.StrongLinkageClass) : Prop :=
  ∀ r, N.strongClassOf (N.source r) = L → N.strongClassOf (N.target r) = L

/-- Each reaction admits a directed return path. -/
def IsWeaklyReversible : Prop := ∀ r, N.Reaches (N.target r) (N.source r)

/-- Number of connected components of the underlying undirected network. -/
def numLinkageClasses := Nat.card N.LinkageClass

/-- The underlying network has exactly one linkage class. -/
def IsSingleLinkageClass : Prop := N.numLinkageClasses = 1

/-- Dimension of the incidence image killed by the complex map. -/
def deficiency := Module.finrank ℝ (LinearMap.ker N.complexMap ⊓ LinearMap.range N.incidenceMap :
    Submodule ℝ (C → ℝ))

/-- Reactions with source in the specified linkage class. -/
abbrev ClassReaction (L : N.LinkageClass) := {r : R // N.linkageClassOf (N.source r) = L}

/-- Span of the reaction vectors in one linkage class. -/
def linkageStoichSubspace (L : N.LinkageClass) :=
  Submodule.span ℝ (Set.range (fun r : N.ClassReaction L => N.rxnVec r.val))

/-- Deficiency computed using the incidence image of a single linkage class. -/
def linkageDeficiency (L : N.LinkageClass) : ℕ := by
  classical
  let I := columnMap (fun r : N.ClassReaction L => N.incidenceColumn r.val)
  exact Module.finrank ℝ (LinearMap.ker N.complexMap ⊓ LinearMap.range I : Submodule ℝ (C → ℝ))

/-- Positive states in the stoichiometric affine space through `c`. -/
def PosCompatClass (c x : S → ℝ) : Prop := IsPos x ∧ x - c ∈ N.stoichSubspace

/-- Nonnegative states in the stoichiometric affine space through `c`. -/
def ClosedCompatClass (c x : S → ℝ) : Prop := (∀ i, 0 ≤ x i) ∧ x - c ∈ N.stoichSubspace

/-- Every reaction producing a species in the set consumes one in the set. -/
def IsSiphon (σ : Finset S) : Prop := ∀ r,
  (∃ i ∈ σ, 0 < N.complexVec (N.target r) i) → ∃ j ∈ σ, 0 < N.complexVec (N.source r) j

theorem isSiphon_iff (σ : Finset S) : N.IsSiphon σ ↔ ∀ r,
    (∀ i ∈ σ, N.complexVec (N.source r) i = 0) → ∀ i ∈ σ, N.complexVec (N.target r) i = 0 := by
  simp only [IsSiphon, Nat.pos_iff_ne_zero]
  constructor
  · intro h r hs i hi
    by_contra ht
    obtain ⟨j, hj, hne⟩ := h r ⟨i, hi, ht⟩
    exact hne (hs j hj)
  · intro h r ht
    contrapose! ht
    simpa using h r ht

/-- Nonempty siphon realized as the exact zero set of a limiting compatible state. -/
def RealisableSiphon (x₀ : S → ℝ) (σ : Finset S) : Prop :=
  IsPos x₀ ∧ σ.Nonempty ∧ N.IsSiphon σ ∧
    ∃ x ∈ closure {u | N.PosCompatClass x₀ u}, ∀ i, x i = 0 ↔ i ∈ σ

/-- Restriction of a complex to the selected species. -/
def projectedComplex (σ : Finset S) (c : C) : σ → ℕ := fun i => N.complexVec c i

/-- Linkage class containing a complex whose projection is zero. -/
def IsSigmaBlindClass (σ : Finset S) (L : N.LinkageClass) : Prop :=
  ∃ c, N.linkageClassOf c = L ∧ N.projectedComplex σ c = 0

/-- Linkage class with no zero projected complex. -/
def IsSigmaActiveClass (σ : Finset S) (L : N.LinkageClass) : Prop := ¬ N.IsSigmaBlindClass σ L

/-- Both reaction endpoints project to zero. -/
def IsSigmaBlind (σ : Finset S) (r : R) : Prop :=
  N.projectedComplex σ (N.source r) = 0 ∧ N.projectedComplex σ (N.target r) = 0

/-- At least one endpoint has nonzero projection. -/
def IsSigmaActive (σ : Finset S) (r : R) : Prop := ¬ N.IsSigmaBlind σ r

/-- Both face subspaces use full coordinates, with zero entries on the siphon. -/
def S0Subspace (σ : Finset S) := N.stoichSubspace ⊓
  LinearMap.ker (LinearMap.pi (fun i : σ => LinearMap.proj (R := ℝ) (φ := fun _ : S => ℝ) i.val))

/-- Span of reaction vectors whose two endpoints project to zero. -/
def SblindSubspace (σ : Finset S) :=
  Submodule.span ℝ (Set.range (fun r : {r // N.IsSigmaBlind σ r} => N.rxnVec r.val))

theorem SblindSubspace_le_S0Subspace (σ : Finset S) : N.SblindSubspace σ ≤ N.S0Subspace σ := by
  apply Submodule.span_le.mpr
  rintro v ⟨r, rfl⟩
  refine ⟨Submodule.subset_span ⟨r.val, rfl⟩, ?_⟩
  change (fun i : σ => N.rxnVec r.val i.val) = 0
  funext i
  have hs : N.complexVec (N.source r.val) i = 0 := congrFun r.property.1 i
  have ht : N.complexVec (N.target r.val) i = 0 := congrFun r.property.2 i
  simp [rxnVec, hs, ht]

/-- Distinct projections of reaction endpoints. -/
abbrev EmbeddedComplex (σ : Finset S) := ↥(N.reactionEndpoints.image (N.projectedComplex σ))

/-- Projected vertex corresponding to a reaction endpoint. -/
def embeddedVertex (σ : Finset S) (c : C) (hc : c ∈ N.reactionEndpoints) : N.EmbeddedComplex σ :=
  ⟨_, Finset.mem_image_of_mem _ hc⟩

/-- Network obtained by projecting endpoints onto the selected species. -/
def embeddedNetwork (σ : Finset S) : ReactionNetwork σ (N.EmbeddedComplex σ) R where
  complexVec := Subtype.val
  source r := N.embeddedVertex σ (N.source r)
    (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ r)))
  target r := N.embeddedVertex σ (N.target r)
    (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ r)))

theorem embeddedNetwork_hasNoIsolatedComplexes (σ : Finset S) :
    (N.embeddedNetwork σ).HasNoIsolatedComplexes := by
  intro a
  obtain ⟨c, hc, hca⟩ := Finset.mem_image.mp a.property
  rcases Finset.mem_union.mp hc with hs | ht
  · obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hs
    exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨r, Finset.mem_univ _, Subtype.ext hca⟩)
  · obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp ht
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨r, Finset.mem_univ _, Subtype.ext hca⟩)

/-- Embedded linkage class excluding the zero vertex. -/
def IsActiveEmbeddedClass (σ : Finset S) (L : (N.embeddedNetwork σ).LinkageClass) : Prop :=
  ∀ a : N.EmbeddedComplex σ, (N.embeddedNetwork σ).linkageClassOf a = L → a.val ≠ 0

/-- Vertex belonging to an active embedded linkage class. -/
def IsActiveEmbeddedVertex (σ : Finset S) (a : N.EmbeddedComplex σ) : Prop :=
  N.IsActiveEmbeddedClass σ ((N.embeddedNetwork σ).linkageClassOf a)

/-- Active embedded class containing a coordinatewise minimal active vertex. -/
def IsMinimalActiveEmbeddedClass (σ : Finset S) (L : (N.embeddedNetwork σ).LinkageClass) : Prop :=
  N.IsActiveEmbeddedClass σ L ∧ ∃ a : N.EmbeddedComplex σ,
    (N.embeddedNetwork σ).linkageClassOf a = L ∧ ∀ b : N.EmbeddedComplex σ,
      N.IsActiveEmbeddedVertex σ b → b.val ≤ a.val → b = a

end ReactionNetwork
end
end ChemPaperLib.Kinetics
