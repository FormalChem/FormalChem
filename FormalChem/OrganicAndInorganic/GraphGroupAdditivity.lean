module

public import FormalChem.OrganicAndInorganic.BensonGroupAdditivity
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.Multiset.Basic

/-!
Labelled first coordination shells determine Benson group occurrences and their
additive contributions.

## Physical Scope
- Quantities use the units and types declared by this module.
- Positivity and regularity hypotheses mark its admissible regime.
- Equations follow the stated coordinates and constitutive conventions.
- Results cover the finite or asymptotic regime in their hypotheses.
- Behavior outside those hypotheses is not inferred by these results.
-/

@[expose] public section

namespace FormalChem.OrganicAndInorganic.GraphGroupAdditivity
open FormalChem.OrganicAndInorganic.BensonGroupAdditivity
open scoped BigOperators
noncomputable section

/-- Labelled first coordination shell of `v`: multiset of `(neighbor_label, bond_order)`. -/
@[nolint unusedArguments]
def firstShell {V L : Type*} [Fintype V] [DecidableEq V]
    (A : SimpleGraph V) [DecidableRel A.Adj]
    (bondOrder : V → V → ℕ) (label : V → L) (v : V) : Multiset (L × ℕ) :=
  (A.neighborFinset v).val.map (fun w => (label w, bondOrder v w))

/-- Central label and first coordination shell at a vertex. -/
def vertexEnv {V L : Type*} [Fintype V] [DecidableEq V]
    (A : SimpleGraph V) [DecidableRel A.Adj]
    (bondOrder : V → V → ℕ) (label : V → L) (v : V) : L × Multiset (L × ℕ) :=
  (label v, firstShell A bondOrder label v)

/-- Group assigned by the local environment classifier. -/
def groupAt {V L G : Type*} [Fintype V] [DecidableEq V]
    (A : SimpleGraph V) [DecidableRel A.Adj]
    (bondOrder : V → V → ℕ) (label : V → L)
    (classify : L × Multiset (L × ℕ) → G) (v : V) : G :=
  classify (vertexEnv A bondOrder label v)

/-- Multiset of classified vertex groups. -/
def groupMultiset {V L G : Type*} [Fintype V] [DecidableEq V]
    (A : SimpleGraph V) [DecidableRel A.Adj]
    (bondOrder : V → V → ℕ) (label : V → L)
    (classify : L × Multiset (L × ℕ) → G) : Multiset G :=
  Finset.univ.val.map (groupAt A bondOrder label classify)

/-- Group occurrences in the chosen vertex order. -/
def occurrencesList {V L G : Type*} [Fintype V] [DecidableEq V]
    (A : SimpleGraph V) [DecidableRel A.Adj]
    (bondOrder : V → V → ℕ) (label : V → L)
    (classify : L × Multiset (L × ℕ) → G) (enum : List V) : List G :=
  enum.map (groupAt A bondOrder label classify)

/-- A labeled graph isomorphism preserves the first shell. -/
theorem firstShell_map_iso {V V' L : Type*} [Fintype V] [DecidableEq V]
    [Fintype V'] [DecidableEq V']
    {A : SimpleGraph V} {A' : SimpleGraph V'} [DecidableRel A.Adj] [DecidableRel A'.Adj]
    (e : A ≃g A')
    {bondOrder : V → V → ℕ} {bondOrder' : V' → V' → ℕ}
    {label : V → L} {label' : V' → L}
    (hbond : ∀ v w, bondOrder' (e v) (e w) = bondOrder v w)
    (hlabel : ∀ v, label' (e v) = label v) (v : V) :
    firstShell A' bondOrder' label' (e v) = firstShell A bondOrder label v := by
  have hn : (A.neighborFinset v).map e.toEquiv.toEmbedding = A'.neighborFinset (e v) := by
    ext u
    obtain ⟨w, rfl⟩ := e.surjective u
    change (e.toEquiv.toEmbedding w ∈ (A.neighborFinset v).map e.toEquiv.toEmbedding) ↔ _
    rw [Finset.mem_map', SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset,
      e.map_adj_iff]
  unfold firstShell
  rw [← hn, Finset.map_val, Multiset.map_map]
  congr 1
  funext w
  change (label' (e w), bondOrder' (e v) (e w)) = _
  rw [hlabel, hbond]

/-- Transport of the full local environment under an isomorphism. -/
theorem vertexEnv_map_iso {V V' L : Type*} [Fintype V] [DecidableEq V]
    [Fintype V'] [DecidableEq V']
    {A : SimpleGraph V} {A' : SimpleGraph V'} [DecidableRel A.Adj] [DecidableRel A'.Adj]
    (e : A ≃g A')
    {bondOrder : V → V → ℕ} {bondOrder' : V' → V' → ℕ}
    {label : V → L} {label' : V' → L}
    (hbond : ∀ v w, bondOrder' (e v) (e w) = bondOrder v w)
    (hlabel : ∀ v, label' (e v) = label v) (v : V) :
    vertexEnv A' bondOrder' label' (e v) = vertexEnv A bondOrder label v := by
  simp only [vertexEnv, hlabel, firstShell_map_iso e hbond hlabel]

private theorem sum_enum {V M : Type*} [Fintype V] [AddCommMonoid M]
    (enum : List V) (hnodup : enum.Nodup) (hmem : ∀ v, v ∈ enum) (f : V → M) :
    (enum.map f).sum = ∑ v, f v := by
  classical
  have he : enum.toFinset = Finset.univ := Finset.eq_univ_of_forall fun v =>
    List.mem_toFinset.mpr (hmem v)
  rw [← List.sum_toFinset f hnodup, he]

/-- The group estimate is a sum over vertices plus a correction. -/
theorem estimate_eq_vertexSum {V L G : Type*} [Fintype V] [DecidableEq V]
    (A : SimpleGraph V) [DecidableRel A.Adj]
    (bondOrder : V → V → ℕ) (label : V → L)
    (classify : L × Multiset (L × ℕ) → G)
    (enum : List V) (hnodup : enum.Nodup) (hmem : ∀ v : V, v ∈ enum)
    (w : G → ℝ) (c : ℝ) :
    estimate w c (occurrencesList A bondOrder label classify enum) =
      c + ∑ v : V, w (groupAt A bondOrder label classify v) := by
  simp only [estimate, occurrencesList, List.map_map, sum_enum enum hnodup hmem,
    Function.comp_apply]

/-- Element counts are sums over vertices. -/
theorem composition_eq_vertexSum {V L G E : Type*} [Fintype V] [DecidableEq V]
    (A : SimpleGraph V) [DecidableRel A.Adj]
    (bondOrder : V → V → ℕ) (label : V → L)
    (classify : L × Multiset (L × ℕ) → G)
    (enum : List V) (hnodup : enum.Nodup) (hmem : ∀ v : V, v ∈ enum)
    (atoms : G → E → ℕ) (el : E) :
    composition atoms (occurrencesList A bondOrder label classify enum) el =
      ∑ v : V, atoms (groupAt A bondOrder label classify v) el := by
  simp only [composition, occurrencesList, List.map_map, sum_enum enum hnodup hmem,
    Function.comp_apply]

/-- Isomorphic graphs give permuted group lists. -/
theorem occurrences_perm_of_iso {V V' L G : Type*} [Fintype V] [DecidableEq V]
    [Fintype V'] [DecidableEq V']
    {A : SimpleGraph V} {A' : SimpleGraph V'} [DecidableRel A.Adj] [DecidableRel A'.Adj]
    (e : A ≃g A')
    (bondOrder : V → V → ℕ) (bondOrder' : V' → V' → ℕ)
    (label : V → L) (label' : V' → L)
    (classify : L × Multiset (L × ℕ) → G)
    (hbond : ∀ v w, bondOrder' (e v) (e w) = bondOrder v w)
    (hlabel : ∀ v, label' (e v) = label v)
    (enum : List V) (hnodup : enum.Nodup) (hmem : ∀ v, v ∈ enum)
    (enum' : List V') (hnodup' : enum'.Nodup) (hmem' : ∀ u, u ∈ enum') :
    (occurrencesList A' bondOrder' label' classify enum').Perm
      (occurrencesList A bondOrder label classify enum) := by
  have he : enum'.Perm (enum.map e) := by
    apply (List.perm_ext_iff_of_nodup hnodup' (hnodup.map e.injective)).2
    intro u
    obtain ⟨v, rfl⟩ := e.surjective u
    exact ⟨fun _ => List.mem_map.mpr ⟨v, hmem v, rfl⟩, fun _ => hmem' _⟩
  have hg : groupAt A' bondOrder' label' classify ∘ e = groupAt A bondOrder label classify := by
    funext v
    exact congrArg classify (vertexEnv_map_iso e hbond hlabel v)
  simpa only [occurrencesList, List.map_map,
    hg] using he.map (groupAt A' bondOrder' label' classify)

/-- The additive estimate is invariant under graph isomorphism. -/
theorem estimate_eq_of_iso {V V' L G : Type*} [Fintype V] [DecidableEq V]
    [Fintype V'] [DecidableEq V']
    {A : SimpleGraph V} {A' : SimpleGraph V'} [DecidableRel A.Adj] [DecidableRel A'.Adj]
    (e : A ≃g A')
    (bondOrder : V → V → ℕ) (bondOrder' : V' → V' → ℕ)
    (label : V → L) (label' : V' → L)
    (classify : L × Multiset (L × ℕ) → G)
    (hbond : ∀ v w, bondOrder' (e v) (e w) = bondOrder v w)
    (hlabel : ∀ v, label' (e v) = label v)
    (enum : List V) (hnodup : enum.Nodup) (hmem : ∀ v, v ∈ enum)
    (enum' : List V') (hnodup' : enum'.Nodup) (hmem' : ∀ u, u ∈ enum')
    (w : G → ℝ) (c : ℝ) :
    estimate w c (occurrencesList A' bondOrder' label' classify enum') =
      estimate w c (occurrencesList A bondOrder label classify enum) := by
  have hp := occurrences_perm_of_iso e bondOrder bondOrder' label label' classify
    hbond hlabel enum hnodup hmem enum' hnodup' hmem'
  exact congrArg (c + ·) (hp.map w).sum_eq

/-- The composition is invariant under graph isomorphism. -/
theorem composition_eq_of_iso {V V' L G E : Type*} [Fintype V] [DecidableEq V]
    [Fintype V'] [DecidableEq V']
    {A : SimpleGraph V} {A' : SimpleGraph V'} [DecidableRel A.Adj] [DecidableRel A'.Adj]
    (e : A ≃g A')
    (bondOrder : V → V → ℕ) (bondOrder' : V' → V' → ℕ)
    (label : V → L) (label' : V' → L)
    (classify : L × Multiset (L × ℕ) → G)
    (hbond : ∀ v w, bondOrder' (e v) (e w) = bondOrder v w)
    (hlabel : ∀ v, label' (e v) = label v)
    (enum : List V) (hnodup : enum.Nodup) (hmem : ∀ v, v ∈ enum)
    (enum' : List V') (hnodup' : enum'.Nodup) (hmem' : ∀ u, u ∈ enum')
    (atoms : G → E → ℕ) :
    composition atoms (occurrencesList A' bondOrder' label' classify enum') =
      composition atoms (occurrencesList A bondOrder label classify enum) := by
  exact composition_of_perm atoms (occurrences_perm_of_iso e bondOrder bondOrder' label label'
    classify hbond hlabel enum hnodup hmem enum' hnodup' hmem')

end
end FormalChem.OrganicAndInorganic.GraphGroupAdditivity
