module

public import FormalChem.Structure.ColourRefinement
public import Mathlib.Combinatorics.SimpleGraph.Star
public import FormalChem.Structure.TreeIsomorphism.RootedTrees
public import FormalChem.Structure.TreeIsomorphism.Radix
public import FormalChem.Structure.TreeIsomorphism.AHU

/-! # Canonical words for finite labelled trees

The alphabet has an opening token 0, a closing token 1, and a token
`a + 2` for each vertex label `a`. Children form a finite indexed family.
Their indices distinguish occurrences, including repeated branches. Removing the
root decomposes a finite graph tree into the components pointed at its neighbours.
Their cardinalities give the Jordan centroid criterion and the one- or two-element
set of roots used for the unrooted minimum.

The executable rooted construction numbers a whole depth at a time. It distributes
the child records by parent, radix-sorts the resulting variable-length tuples, and
assigns consecutive integers to adjacent distinct keys. Shorter keys sharing a
prefix come last because their next tree token is a closing bracket. Each rank keeps a
writer for emitting the final word in one traversal.

The work model counts unit-cost integer reads, writes, comparisons and list-cell
operations, with constant-time access to each input child. Passes carry fixed
instruction charges per visited slot. Index words can address the input and the
label alphabet. The constants in `ahuSteps` use these unit-cost word-RAM charges,
yielding an asymptotically linear bound for a fixed label alphabet. The graph
representation and its choice of branch enumerations serve as the mathematical
specification.

Reference: *The Design and Analysis of Computer Algorithms* (1974).

## TreeIsomorphismModel

1. `TreeIsomorphismModel V k` consists of a simple graph on `V`, a proof that it is a tree
   and a vertex labelling in `Fin k`. The unrooted construction assumes finite `V`.
2. Deleting the root separates its neighbours into disjoint branches. Each child
   contributes one word, including repeated copies of isomorphic branches.
3. An isomorphism preserves adjacency and labels. The order of children and the
   choice of vertex names have no chemical significance.
4. Cycles can connect two neighbours after the root is deleted. In a disconnected
   graph a root can miss entire components. Both cases invalidate this recursion.
5. Equality of the minimum centroid words characterizes labelled tree isomorphism.
   The linear work bound concerns rooted inputs with a fixed alphabet under the
   cost assumptions above. It excludes the conversion from a graph to such an input.

## Physical Scope
- Quantities use the units and types declared by this module.
- Positivity and regularity hypotheses mark its admissible regime.
- Equations follow the stated coordinates and constitutive conventions.
- Results cover the finite or asymptotic regime in their hypotheses.
- Behavior outside those hypotheses is not inferred by these results.
-/

@[expose] public section

namespace FormalChem.Structure.TreeIsomorphism

variable {k : ℕ}

open SimpleGraph Finset

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- The graph and its vertex labelling. Finiteness is supplied by the vertex type. -/
structure TreeIsomorphismModel (V : Type*) (k : ℕ) where
  /-- Molecular graph. -/
  graph : SimpleGraph V
  /-- Tree condition. -/
  tree : graph.IsTree
  /-- Vertex colors. -/
  label : V → Fin k

/-- Reachability by a walk whose support omits the deleted vertex. -/
def Avoid (G : SimpleGraph V) (v x y : V) : Prop :=
  ∃ p : G.Walk x y, v ∉ p.support

private theorem avoid_symm {v x y : V} (h : Avoid G v x y) : Avoid G v y x := by
  obtain ⟨p,hp⟩ := h
  exact ⟨p.reverse, by simpa using hp⟩

private theorem avoid_trans {v x y z : V} (h : Avoid G v x y) (j : Avoid G v y z) :
    Avoid G v x z := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨q,hq⟩ := j
  exact ⟨p.append q, fun hv => ((Walk.mem_support_append_iff p q).mp hv).elim hp hq⟩

/-- Avoidance is reachability after deleting the specified vertex. -/
theorem avoid_iff_reachable_induce {v x y : V} (hx : x ≠ v) (hy : y ≠ v) :
    Avoid G v x y ↔ (G.induce {z | z ≠ v}).Reachable ⟨x,hx⟩ ⟨y,hy⟩ := by
  constructor
  · rintro ⟨p,hp⟩
    exact ⟨p.induce {z | z ≠ v} (fun z hz he => hp (he ▸ hz))⟩
  · rintro ⟨p⟩
    refine ⟨p.map (Embedding.induce _).toHom, ?_⟩
    change v ∉ (p.map (Embedding.induce _).toHom).support
    simp only [Walk.support_map]
    rintro hm
    obtain ⟨z, _, he⟩ := List.mem_map.mp hm
    exact z.property he

section Finite

variable [Fintype V]

open scoped Classical in
/-- The component of the seed `w` after deleting `v`, empty when the seed is deleted. -/
noncomputable def branch (G : SimpleGraph V) (v w : V) : Finset V :=
  Finset.univ.filter (fun x => Avoid G v w x)

private theorem mem_branch {v w x : V} : x ∈ branch G v w ↔ Avoid G v w x := by
  classical
  simp [branch]

private theorem deleted_not_mem (v w : V) : v ∉ branch G v w := by
  rw [mem_branch]
  exact fun ⟨p,hp⟩ => hp p.end_mem_support

private theorem seed_mem {v w : V} (h : w ≠ v) : w ∈ branch G v w :=
  mem_branch.mpr ⟨.nil, by simpa using h.symm⟩

private theorem branch_eq {v x y : V} (h : x ∈ branch G v y) : branch G v x = branch G v y := by
  ext z
  simp only [mem_branch] at h ⊢
  exact ⟨avoid_trans h, avoid_trans (avoid_symm h)⟩

open scoped Classical in
private theorem branch_cover (ht : G.IsTree) {v w : V} (hne : v ≠ w) :
    branch G v w ∪ branch G w v = univ := by
  classical
  apply eq_univ_of_forall
  intro x
  obtain ⟨p,hp⟩ := ht.connected.exists_isPath x v
  by_cases h : w ∈ p.support
  · exact mem_union_left _ (mem_branch.mpr (avoid_symm
      ⟨p.takeUntil w h, Walk.endpoint_notMem_support_takeUntil hp h hne⟩))
  · exact mem_union_right _ (mem_branch.mpr (avoid_symm ⟨p,h⟩))

private theorem neighbor_seed (ht : G.IsTree) {v x : V} (hne : v ≠ x) :
    ∃ w, G.Adj v w ∧ x ∈ branch G v w := by
  obtain ⟨p,hp⟩ := ht.connected.exists_isPath v x
  cases p with
  | nil => exact (hne rfl).elim
  | cons e q => exact ⟨_,e,mem_branch.mpr ⟨q,(Walk.cons_isPath_iff e q).mp hp |>.2⟩⟩

private theorem branch_edge_reachable {v w x : V} (h : x ∈ branch G v w) :
    (G.deleteEdges {s(v,w)}).Reachable w x := by
  obtain ⟨p,hp⟩ := mem_branch.mp h
  exact reachable_deleteEdges_iff_exists_walk.mpr
    ⟨p, fun he => hp (p.fst_mem_support_of_mem_edges he)⟩

private theorem branch_disjoint (ht : G.IsTree) {v w : V} (h : G.Adj v w) :
    Disjoint (branch G v w) (branch G w v) := by
  classical
  apply Finset.disjoint_left.mpr
  intro x hx hy
  have hv := branch_edge_reachable hy
  rw [Sym2.eq_swap] at hv
  exact (isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp ht.isAcyclic h))
    (hv.trans (branch_edge_reachable hx).symm)

private theorem adjacent_sizes (ht : G.IsTree) {v w : V} (h : G.Adj v w) :
    (branch G v w).card + (branch G w v).card = Fintype.card V := by
  classical
  rw [← card_union_of_disjoint (branch_disjoint ht h), branch_cover ht h.ne, card_univ]

/-- The largest component after deleting a vertex. The singleton tree has maximum zero. -/
noncomputable def maxCompSize (G : SimpleGraph V) (v : V) : ℕ :=
  univ.sup fun w => (branch G v w).card

/-- Vertex whose removal leaves no component larger than half the tree. -/
def IsCentroid (G : SimpleGraph V) (v : V) : Prop :=
  maxCompSize G v ≤ Fintype.card V / 2

/-- Component criterion for a centroid. -/
theorem isCentroid_iff (v : V) :
    IsCentroid G v ↔ ∀ w, (branch G v w).card ≤ Fintype.card V / 2 := by
  simp [IsCentroid, maxCompSize, Finset.sup_le_iff]

open scoped Classical in
/-- Finite set of centroids. -/
noncomputable def centroids (G : SimpleGraph V) : Finset V :=
  univ.filter (IsCentroid G)

private theorem mem_centroids {v : V} : v ∈ centroids G ↔ IsCentroid G v := by
  classical
  simp [centroids]

private theorem centroid_of_min (ht : G.IsTree) (v : V)
    (hm : ∀ w, maxCompSize G v ≤ maxCompSize G w) : IsCentroid G v := by
  classical
  let := ht.connected.nonempty
  by_contra h
  have heavy : Fintype.card V / 2 < maxCompSize G v := Nat.lt_of_not_ge h
  obtain ⟨x, _, hx⟩ := univ.exists_mem_eq_sup univ_nonempty (fun w => (branch G v w).card)
  change maxCompSize G v = _ at hx
  have hpos : 0 < (branch G v x).card := by omega
  obtain ⟨z,hz⟩ := card_pos.mp hpos
  have hvz : v ≠ z := fun e => deleted_not_mem _ _ (e ▸ hz)
  obtain ⟨w,hw,hzw⟩ := neighbor_seed ht hvz
  have he : branch G v x = branch G v w := (branch_eq hz).symm.trans (branch_eq hzw)
  rw [he] at hx
  have ha := adjacent_sizes ht hw
  have smaller : maxCompSize G w < maxCompSize G v := by
    apply (Finset.sup_lt_iff (show 0 < maxCompSize G v by omega)).mpr
    intro y _
    by_cases hy : v ∈ branch G w y
    · rw [← branch_eq hy]
      omega
    · have sub : branch G w y ⊂ branch G v w := by
        apply Finset.ssubset_iff_of_subset _ |>.2
        · exact ⟨w,seed_mem hw.ne.symm,deleted_not_mem _ _⟩
        · intro b hb
          have all := branch_cover ht hw.ne
          have hbu : b ∈ branch G v w ∪ branch G w v := all ▸ mem_univ _
          exact (mem_union.mp hbu).resolve_right (fun h' =>
            hy (mem_branch.mpr (avoid_trans (mem_branch.mp hb) (avoid_symm (mem_branch.mp h')))))
      exact hx ▸ card_lt_card sub
  exact smaller.not_ge (hm w)

/-- Every finite tree has a vertex whose deletion leaves at most half its vertices
in each connected component. -/
theorem centroid_exists (ht : G.IsTree) : ∃ v, IsCentroid G v := by
  let := ht.connected.nonempty
  obtain ⟨v, _, hv⟩ := univ.exists_min_image (maxCompSize G) univ_nonempty
  exact ⟨v,centroid_of_min ht v (fun w => hv w (mem_univ _))⟩

open scoped Classical in
private theorem centroid_pair_counts (ht : G.IsTree) {v w : V} (hv : IsCentroid G v)
    (hw : IsCentroid G w) (hne : v ≠ w) :
    (branch G v w ∩ branch G w v).card = 0 ∧
    (branch G v w).card = Fintype.card V / 2 ∧
    (branch G w v).card = Fintype.card V / 2 ∧ 2 ∣ Fintype.card V := by
  classical
  have a := (isCentroid_iff v).mp hv w
  have b := (isCentroid_iff w).mp hw v
  have h := card_union_add_card_inter (branch G v w) (branch G w v)
  rw [branch_cover ht hne, card_univ] at h
  omega

/-- Distinct tree centroids are adjacent. -/
theorem centroids_adjacent (ht : G.IsTree) {v w : V} (hv : IsCentroid G v)
    (hw : IsCentroid G w) (hne : v ≠ w) : G.Adj v w := by
  classical
  obtain ⟨z,hz,hzw⟩ := neighbor_seed ht hne
  by_contra hn
  have hzw' : z ≠ w := fun e => hn (e ▸ hz)
  have h₁ : z ∈ branch G v w := mem_branch.mpr (avoid_symm (mem_branch.mp hzw))
  have h₂ : z ∈ branch G w v := mem_branch.mpr
    ⟨hz.toWalk, by simp [SimpleGraph.Adj.toWalk, Ne.symm hne, Ne.symm hzw']⟩
  have := card_pos.mpr (show (branch G v w ∩ branch G w v).Nonempty from ⟨z,mem_inter.mpr ⟨h₁,h₂⟩⟩)
  have := (centroid_pair_counts ht hv hw hne).1
  omega

/-- A tree has one or two centroids. -/
theorem centroid_card (ht : G.IsTree) : (centroids G).card = 1 ∨ (centroids G).card = 2 := by
  classical
  obtain ⟨v,hv⟩ := centroid_exists ht
  have pos := card_pos.mpr (show (centroids G).Nonempty from ⟨v,mem_centroids.mpr hv⟩)
  suffices (centroids G).card < 3 by omega
  by_contra! h
  obtain ⟨s,hs,hcard⟩ := exists_subset_card_eq h
  exact ht.isAcyclic.cliqueFree_three s ⟨fun _ ha _ hb hn =>
    centroids_adjacent ht (mem_centroids.mp (hs ha)) (mem_centroids.mp (hs hb)) hn, hcard⟩

open scoped Classical in
/-- Either endpoint of the balanced edge reaches precisely its own half after edge deletion. -/
theorem centroid_edge_halves (ht : G.IsTree) {v w : V} (hv : IsCentroid G v)
    (hw : IsCentroid G w) (hne : v ≠ w) :
    2 ∣ Fintype.card V ∧
    ∀ a ∈ ({v,w} : Finset V),
      ((G.deleteEdges {s(v,w)}).connectedComponentMk a).supp.ncard = Fintype.card V / 2 := by
  classical
  have counts := centroid_pair_counts ht hv hw hne
  have side {p q : V} (hpq : G.Adj p q) :
      ((G.deleteEdges {s(p,q)}).connectedComponentMk q).supp = ↑(branch G p q) := by
    ext z
    change (G.deleteEdges {s(p,q)}).connectedComponentMk z = _ ↔ _
    rw [ConnectedComponent.eq]
    constructor
    · intro hr
      have hu : z ∈ branch G p q ∪ branch G q p := branch_cover ht hpq.ne ▸ mem_univ _
      apply (mem_union.mp hu).resolve_right
      intro hz
      have hz' := branch_edge_reachable hz
      rw [Sym2.eq_swap] at hz'
      exact (isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp ht.isAcyclic hpq)) (hz'.trans hr)
    · exact fun hz => (branch_edge_reachable hz).symm
  classical
  have adj := centroids_adjacent ht hv hw hne
  refine ⟨counts.2.2.2, fun a ha => ?_⟩
  simp only [mem_insert, mem_singleton] at ha
  rcases ha with rfl | rfl
  · rw [Sym2.eq_swap, side adj.symm, Set.ncard_coe_finset, counts.2.2.1]
  · rw [side adj, Set.ncard_coe_finset, counts.2.1]

/-- The endpoint components are distinct and exhaust all components of the cut tree. -/
theorem centroid_edge_components (ht : G.IsTree) {v w : V} (hv : IsCentroid G v)
    (hw : IsCentroid G w) (hne : v ≠ w) :
    let cut := G.deleteEdges {s(v,w)}
    cut.connectedComponentMk v ≠ cut.connectedComponentMk w ∧
      ∀ c : cut.ConnectedComponent, c = cut.connectedComponentMk v ∨ c =
        cut.connectedComponentMk w := by
  classical
  have adj := centroids_adjacent ht hv hw hne
  refine ⟨fun he => (isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp ht.isAcyclic adj))
    (ConnectedComponent.eq.mp he), fun c => ?_⟩
  obtain ⟨x,rfl⟩ := c.exists_rep
  have hu : x ∈ branch G v w ∪ branch G w v := branch_cover ht hne ▸ mem_univ _
  rcases mem_union.mp hu with hx | hx
  · exact Or.inr (ConnectedComponent.eq.mpr (branch_edge_reachable hx).symm)
  · have hr := branch_edge_reachable hx
    rw [Sym2.eq_swap] at hr
    exact Or.inl (ConnectedComponent.eq.mpr hr.symm)

end Finite

private theorem avoid_map (e : G ≃g H) {r v x : V} (h : Avoid G r v x) :
    Avoid H (e r) (e v) (e x) := by
  obtain ⟨p,hp⟩ := h
  refine ⟨p.map e.toHom, ?_⟩
  simpa [Walk.support_map] using hp

private theorem avoid_iso (e : G ≃g H) (r v x : V) :
    Avoid H (e r) (e v) (e x) ↔ Avoid G r v x :=
  ⟨fun h => by simpa using avoid_map e.symm h, avoid_map e⟩

private theorem branch_iso [Fintype V] [Fintype W] (e : G ≃g H) (v w : V) :
    (branch G v w).map e.toEquiv.toEmbedding = branch H (e v) (e w) := by
  ext z
  obtain ⟨x,rfl⟩ := e.surjective z
  rw [mem_map_equiv, mem_branch, mem_branch, avoid_iso]
  exact (congrArg (Avoid G v w) (e.symm_apply_apply x)).to_iff

/-- Isomorphisms preserve the centroid property. -/
theorem centroid_iso [Fintype V] [Fintype W] (e : G ≃g H) (r : V) :
    IsCentroid H (e r) ↔ IsCentroid G r := by
  rw [isCentroid_iff, isCentroid_iff, ← Fintype.card_congr e.toEquiv, e.surjective.forall]
  simp only [← branch_iso e, card_map]

/-- Transport of the centroid set under isomorphism. -/
theorem centroids_map [Fintype V] [Fintype W] (e : G ≃g H) :
    (centroids G).map e.toEquiv.toEmbedding = centroids H := by
  ext z
  obtain ⟨x,rfl⟩ := e.surjective z
  rw [mem_map_equiv, mem_centroids, mem_centroids, centroid_iso]
  exact (congrArg (IsCentroid G) (e.symm_apply_apply x)).to_iff

universe u v

/-- A pointed finite tree, bundled so recursion can pass to a smaller vertex type. -/
structure Pointed (k : ℕ) where
  /-- Vertex type. -/
  V : Type u
  /-- Enumeration of the vertices. -/
  [vertices : Fintype V]
  /-- Labelled tree data. -/
  model : TreeIsomorphismModel V k
  /-- Chosen root. -/
  root : V

attribute [instance] Pointed.vertices

namespace Pointed

variable (P : Pointed.{u} k) (Q : Pointed.{v} k)

/-- Underlying graph of a pointed tree. -/
abbrev graph := P.model.graph
/-- Neighbors of the root. -/
abbrev Son := P.graph.neighborSet P.root

noncomputable instance : Fintype P.Son := Fintype.ofFinite _

private noncomputable def carrier (i : P.Son) := branch P.graph P.root i.val

private theorem part_connected (i : P.Son) :
    (P.graph.induce (P.carrier i : Set P.V)).Connected := by
  classical
  let r : P.carrier i := ⟨i.val, seed_mem i.property.ne.symm⟩
  have reach (x : P.carrier i) : (P.graph.induce (P.carrier i : Set P.V)).Reachable r x := by
    obtain ⟨p,hp⟩ := mem_branch.mp x.property
    exact ⟨p.induce (P.carrier i : Set P.V) (fun z hz => mem_branch.mpr
      ⟨p.takeUntil z hz, fun h => hp (p.support_takeUntil_subset_support hz h)⟩)⟩
  let : Nonempty (P.carrier i) := ⟨r⟩
  exact ⟨fun x y => (reach x).symm.trans (reach y)⟩

/-- Delete the root and point its child's component at that child. -/
@[no_expose] noncomputable def part (i : P.Son) : Pointed.{u} k where
  V := P.carrier i
  model := ⟨_, ⟨P.part_connected i, P.model.tree.isAcyclic.induce _⟩, fun x => P.model.label x.val⟩
  root := ⟨i.val,seed_mem i.property.ne.symm⟩

private theorem part_lt (i : P.Son) : Fintype.card (P.part i).V < Fintype.card P.V := by
  change Fintype.card (P.carrier i) < _
  rw [Fintype.card_coe, card_lt_iff_ne_univ]
  exact fun h => deleted_not_mem P.root i.val (show P.root ∈ P.carrier i from h ▸ mem_univ _)

private noncomputable def index := (Fintype.equivFin P.Son).symm

/-- Recursive rooted tree of a pointed graph. -/
@[no_expose] noncomputable def asTree (P : Pointed.{u} k) : RTree k :=
  .node (P.model.label P.root) _ fun i => (P.part (P.index i)).asTree
termination_by Fintype.card P.V
decreasing_by exact P.part_lt _

/-- A pointed, vertex-label-preserving graph isomorphism. -/
structure Iso where
  /-- Graph isomorphism. -/
  map : P.graph ≃g Q.graph
  /-- Preservation of the root. -/
  root_eq : map P.root = Q.root
  /-- Preservation of labels. -/
  label_eq : ∀ x, P.model.label x = Q.model.label (map x)

private def sonsMap (e : P.Iso Q) : P.Son ≃ Q.Son :=
  e.map.toEquiv.subtypeEquiv fun x => by
    change P.graph.Adj P.root x ↔ Q.graph.Adj Q.root (e.map x)
    rw [← e.root_eq, e.map.map_rel_iff]

private noncomputable def partMap (e : P.Iso Q) (i : P.Son) :
    (P.part i).Iso (Q.part (P.sonsMap Q e i)) := by
  let f : (P.part i).V ≃ (Q.part (P.sonsMap Q e i)).V :=
    e.map.toEquiv.subtypeEquiv fun x => by
      change x ∈ branch P.graph P.root i.val ↔ e.map x ∈ branch Q.graph Q.root (e.map i.val)
      rw [← e.root_eq, mem_branch, mem_branch, avoid_iso]
  exact ⟨⟨f, fun {x y} => e.map.map_rel_iff⟩, Subtype.ext rfl, fun x => e.label_eq x.val⟩

private theorem son_unique {i j : P.Son} (h : i.val ∈ P.carrier j) : i = j := by
  by_contra hn
  have hne : j.val ≠ i.val := fun he => hn (Subtype.ext he.symm)
  have back : i.val ∈ branch P.graph j.val P.root := mem_branch.mpr
    ⟨i.property.toWalk, by change j.val ∉ [P.root,i.val]; simp [j.property.ne.symm, hne]⟩
  exact Finset.disjoint_left.mp (branch_disjoint P.model.tree j.property) h back

private abbrev Address := Option (Σ i : P.Son, (P.part i).V)

private noncomputable def atAddress : P.Address → P.V
  | none => P.root
  | some ⟨_,x⟩ => x.val

private theorem address_bijective : Function.Bijective P.atAddress := by
  constructor
  · intro x y h
    rcases x with _ | ⟨i,x⟩ <;> rcases y with _ | ⟨j,y⟩
    · rfl
    · change P.root = y.val at h
      exact (deleted_not_mem _ _ (h.symm ▸ y.property : P.root ∈ P.carrier j)).elim
    · change x.val = P.root at h
      exact (deleted_not_mem _ _ (h ▸ x.property : P.root ∈ P.carrier i)).elim
    · change x.val = y.val at h
      have he := (branch_eq x.property).symm.trans (branch_eq (h.symm ▸ y.property))
      have hij : i = j := P.son_unique (show i.val ∈ branch P.graph P.root j.val from he ▸ seed_mem
          i.property.ne.symm)
      subst j
      obtain rfl : x = y := Subtype.ext h
      rfl
  · intro x
    by_cases h : P.root = x
    · exact ⟨none,h⟩
    obtain ⟨w,hw,hx⟩ := neighbor_seed P.model.tree h
    exact ⟨some ⟨⟨w,hw⟩,⟨x,hx⟩⟩,rfl⟩

private theorem root_adj (i : P.Son) (x : (P.part i).V) :
    P.graph.Adj P.root x.val ↔ x = (P.part i).root := by
  constructor
  · intro h
    have he := P.son_unique (i := ⟨x.val,h⟩) (j := i) x.property
    exact Subtype.ext (congrArg (fun j : P.Son => j.val) he)
  · rintro rfl
    exact i.property

private theorem different_parts {i j : P.Son} (h : i ≠ j) (x : (P.part i).V) (y : (P.part j).V) :
    ¬ P.graph.Adj x.val y.val := by
  intro ha
  have hx : P.root ≠ x.val := fun eq => deleted_not_mem _ _ (eq.symm ▸ x.property)
  have hy : P.root ≠ y.val := fun eq => deleted_not_mem _ _ (eq.symm ▸ y.property)
  have step : Avoid P.graph P.root x.val y.val :=
    ⟨ha.toWalk, by simp [SimpleGraph.Adj.toWalk, hx, hy]⟩
  have same : y.val ∈ P.carrier i := mem_branch.mpr (avoid_trans (mem_branch.mp x.property) step)
  have he := (branch_eq same).symm.trans (branch_eq y.property)
  exact h (P.son_unique (show i.val ∈ branch P.graph P.root j.val from he ▸ seed_mem
    i.property.ne.symm))

private noncomputable def glue (hr : P.model.label P.root = Q.model.label Q.root)
    (s : P.Son ≃ Q.Son) (e : ∀ i, (P.part i).Iso (Q.part (s i))) : P.Iso Q := by
  let a := Equiv.ofBijective P.atAddress P.address_bijective
  let b := Equiv.ofBijective Q.atAddress Q.address_bijective
  let m : P.Address ≃ Q.Address := (Equiv.sigmaCongr s fun i => (e i).map.toEquiv).optionCongr
  let f := (a.symm.trans m).trans b
  have at' (x : P.Address) : f (P.atAddress x) = Q.atAddress (m x) :=
    show f (a x) = b (m x) by simp [f]
  have adj : ∀ x y : P.Address, Q.graph.Adj (Q.atAddress (m x)) (Q.atAddress (m y)) ↔
      P.graph.Adj (P.atAddress x) (P.atAddress y) := by
    rintro (_ | ⟨i,x⟩) (_ | ⟨j,y⟩)
    · simp
    · change Q.graph.Adj Q.root ((e j).map y).val ↔ P.graph.Adj P.root y.val
      rw [Q.root_adj, P.root_adj, ← (e j).root_eq, (e j).map.injective.eq_iff]
    · rw [Q.graph.adj_comm, P.graph.adj_comm]
      change Q.graph.Adj Q.root ((e i).map x).val ↔ P.graph.Adj P.root x.val
      rw [Q.root_adj, P.root_adj, ← (e i).root_eq, (e i).map.injective.eq_iff]
    · by_cases h : i = j
      · subst j
        exact (e i).map.map_rel_iff
      · exact iff_of_false (Q.different_parts (s.injective.ne h) _ _) (P.different_parts h _ _)
  refine ⟨⟨f, fun {x y} => ?_⟩, at' none, fun x => ?_⟩
  · obtain ⟨x,rfl⟩ := P.address_bijective.surjective x
    obtain ⟨y,rfl⟩ := P.address_bijective.surjective y
    simpa only [at'] using adj x y
  · obtain ⟨x,rfl⟩ := P.address_bijective.surjective x
    change P.model.label _ = Q.model.label (f _)
    rw [at']
    rcases x with _ | ⟨i,x⟩
    · exact hr
    · exact (e i).label_eq x

/-- Equivalence between pointed and rooted isomorphisms. -/
theorem iso_iff_rootedIso (P : Pointed.{u} k) (Q : Pointed.{v} k) :
    Nonempty (P.Iso Q) ↔ RootedIso P.asTree Q.asTree := by
  rw [asTree, asTree, RootedIso]
  constructor
  · rintro ⟨e⟩
    let s := P.sonsMap Q e
    refine ⟨e.root_eq ▸ e.label_eq _, (P.index.trans s).trans Q.index.symm, fun i => ?_⟩
    simp only [Equiv.trans_apply, Equiv.apply_symm_apply]
    exact (iso_iff_rootedIso _ _).mp ⟨P.partMap Q e _⟩
  · rintro ⟨hr,s,he⟩
    let e := (P.index.symm.trans s).trans Q.index
    refine ⟨P.glue Q hr e (fun i => Classical.choice ((iso_iff_rootedIso _ _).mpr ?_))⟩
    simpa only [e, Equiv.trans_apply, Equiv.apply_symm_apply] using he (P.index.symm i)
termination_by Fintype.card P.V
decreasing_by all_goals exact P.part_lt _

private theorem asTree_size (P : Pointed k) : size P.asTree = Fintype.card P.V := by
  rw [asTree,size]
  have ih (i : Fin (Fintype.card P.Son)) := asTree_size (P.part (P.index i))
  simp_rw [ih]
  rw [P.index.sum_comp (fun i => Fintype.card (P.part i).V)]
  have e := Fintype.card_congr (Equiv.ofBijective P.atAddress P.address_bijective)
  simpa [Address] using e
termination_by Fintype.card P.V
decreasing_by exact P.part_lt _

end Pointed

section Unrooted

variable [Fintype V] [Fintype W]

/-- Centroids minimize the largest branch. -/
theorem centroid_iff_minimizes (ht : G.IsTree) (v : V) :
    IsCentroid G v ↔ ∀ w, maxCompSize G v ≤ maxCompSize G w := by
  refine ⟨fun hv w => ?_, centroid_of_min ht v⟩
  by_cases he : v = w
  · subst w; rfl
  by_cases hw : IsCentroid G w
  · exact le_trans hv ((centroid_pair_counts ht hv hw he).2.2.1 ▸
      (Finset.le_sup (f := fun x => (branch G w x).card) (mem_univ v)))
  · exact le_trans hv (Nat.le_of_lt (Nat.lt_of_not_ge hw))

variable (T : TreeIsomorphismModel V k) (U : TreeIsomorphismModel W k)

private def pointed (r : V) : Pointed k := ⟨V,T,r⟩

/-- Root a labelled tree at a specified vertex. -/
@[no_expose] noncomputable def rootAt (r : V) : RTree k := (pointed T r).asTree

/-- Rooting preserves the vertex count. -/
theorem rootAt_size (r : V) : size (rootAt T r) = Fintype.card V :=
  (pointed T r).asTree_size

/-- Existence of a label-preserving graph isomorphism. -/
def LabelledTreeIso : Prop := ∃ e : T.graph ≃g U.graph, ∀ x, T.label x = U.label (e x)

/-- Rooted equivalence criterion for two chosen roots. -/
theorem rootAt_iso_iff (r : V) (s : W) :
    RootedIso (rootAt T r) (rootAt U s) ↔
      ∃ e : T.graph ≃g U.graph, e r = s ∧ ∀ x, T.label x = U.label (e x) := by
  rw [rootAt, rootAt, ← Pointed.iso_iff_rootedIso]
  exact ⟨fun ⟨e⟩ => ⟨e.map,e.root_eq,e.label_eq⟩, fun ⟨e,h,l⟩ => ⟨⟨e,h,l⟩⟩⟩

private noncomputable def candidates : Finset (List ℕ) :=
  (centroids T.graph).image fun r => canonString (rootAt T r)

private theorem candidates_nonempty : (candidates T).Nonempty := by
  obtain ⟨v,h⟩ := centroid_exists T.tree
  exact ⟨_,mem_image_of_mem _ (mem_centroids.mpr h)⟩

/-- The lexicographically least word obtained by rooting at a centroid. -/
@[no_expose] noncomputable def unrootedCanon : List ℕ := (candidates T).min' (candidates_nonempty T)

/-- A centroid realizes the unrooted canonical word. -/
theorem unrootedCanon_attained : ∃ r, IsCentroid T.graph r ∧ canonString (rootAt T r) =
    unrootedCanon T := by
  obtain ⟨r,hr,he⟩ := mem_image.mp ((candidates T).min'_mem (candidates_nonempty T))
  exact ⟨r,mem_centroids.mp hr,he⟩

/-- Canonical words classify unrooted labelled trees. -/
theorem labelledTreeIso_iff_unrootedCanon : LabelledTreeIso T U ↔ unrootedCanon T =
    unrootedCanon U := by
  constructor
  · rintro ⟨e,hl⟩
    have same : candidates T = candidates U := by
      ext w
      simp only [candidates, mem_image, mem_centroids]
      rw [e.surjective.exists (p := fun a => IsCentroid U.graph a ∧ canonString (rootAt U a) = w)]
      apply exists_congr
      intro r
      rw [centroid_iso, (rootedIso_iff_canonString _ _).mp ((rootAt_iso_iff T U r (e r)).mpr
        ⟨e,rfl,hl⟩)]
    unfold unrootedCanon
    congr 1
  · intro h
    obtain ⟨r,_,hr⟩ := unrootedCanon_attained T
    obtain ⟨s,_,hs⟩ := unrootedCanon_attained U
    obtain ⟨e,_,hl⟩ := (rootAt_iso_iff T U r s).mp ((rootedIso_iff_canonString _ _).mpr
      (hr.trans (h.trans hs.symm)))
    exact ⟨e,hl⟩

/-- Equal words imply agreement under color refinement. -/
theorem refinement_of_equal_words [DecidableRel T.graph.Adj] [DecidableRel U.graph.Adj]
    (h : unrootedCanon T = unrootedCanon U) (round : ℕ) :
    ColourRefinement.histogram T.graph round = ColourRefinement.histogram U.graph round := by
  obtain ⟨e,_⟩ := (labelledTreeIso_iff_unrootedCanon T U).mpr h
  exact (ColourRefinement.histogram_iso _ e _).symm

end Unrooted

/-- Linear butane skeleton. -/
def butane : TreeIsomorphismModel (Fin 4) 1 := ⟨pathGraph 4, isTree_pathGraph_add_one 3, fun _ => 0⟩
/-- Branched butane skeleton. -/
def isobutane : TreeIsomorphismModel (Fin 4) 1 := ⟨starGraph 0, isTree_starGraph 0, fun _ => 0⟩

private theorem carbon_no_iso : ¬ Nonempty (butane.graph ≃g isobutane.graph) := by
  rintro ⟨e⟩
  have h : ∃ x : Fin 4, ∀ y, x ≠ y → (pathGraph 4).Adj x y := by
    refine ⟨e.symm 0,fun y hy => ?_⟩
    apply e.map_rel_iff.mp
    change (starGraph (0 : Fin 4)).Adj (e (e.symm 0)) (e y)
    rw [e.apply_symm_apply]
    exact starGraph_center_adj (fun he => hy (by simpa using congrArg e.symm he))
  simp only [pathGraph_adj] at h
  exact (by decide : ¬ ∃ x : Fin 4, ∀ y : Fin 4, x ≠ y → x.val + 1 = y.val ∨ y.val + 1 = x.val) h

/-- The path and the three-leaved star give distinct centroid words and stable 1-WL histograms. -/
theorem butane_isobutane_distinguished :
    unrootedCanon butane ≠ unrootedCanon isobutane ∧
    ColourRefinement.stableHistogram (pathGraph 4) ≠
      ColourRefinement.stableHistogram (starGraph (0 : Fin 4)) := by
  constructor
  · intro h
    obtain ⟨e,_⟩ := (labelledTreeIso_iff_unrootedCanon _ _).mpr h
    exact carbon_no_iso ⟨e⟩
  · intro h
    exact carbon_no_iso (ColourRefinement.trees_iso_of_stableHistogram_eq (pathGraph 4) (H :=
      starGraph (0 : Fin 4)) butane.tree isobutane.tree h)

private def swap01 := Equiv.swap (0 : Fin 4) 1

/-- Butane skeleton with permuted vertices. -/
@[no_expose] def reindexedButane : TreeIsomorphismModel (Fin 4) 1 :=
  ⟨_, (SimpleGraph.Iso.map swap01 butane.graph).isTree_iff.mp butane.tree, fun _ => 0⟩

/-- Vertex reindexing preserves the butane classification. -/
theorem butane_reindexing :
    (centroids butane.graph).map (Equiv.swap (0 : Fin 4) 1).toEmbedding =
      centroids reindexedButane.graph ∧
    unrootedCanon butane = unrootedCanon reindexedButane := by
  let e := SimpleGraph.Iso.map swap01 butane.graph
  exact ⟨centroids_map e, (labelledTreeIso_iff_unrootedCanon _ _).mp ⟨e,fun _ => rfl⟩⟩

end FormalChem.Structure.TreeIsomorphism
