import ChemPaperLib.Structure.ColourRefinement
import Mathlib.Combinatorics.SimpleGraph.Star
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Algebra.BigOperators.Fin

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
-/

namespace ChemPaperLib.Structure.TreeIsomorphism

variable {k : ℕ}

/-- Finite rooted trees with labels from a fixed alphabet. -/
inductive RTree (k : ℕ) where
  | node (label : Fin k) (arity : ℕ) (child : Fin arity → RTree k)

def size : RTree k → ℕ
  | .node _ _ c => (∑ i, size (c i)) + 1

/-- A rooted match preserves labels and bijectively matches the child occurrences. -/
def RootedIso : RTree k → RTree k → Prop
  | .node a m c, .node b n d =>
    a = b ∧ ∃ e : Fin m ≃ Fin n, ∀ i, RootedIso (c i) (d (e i))
termination_by structural t _ => t

private def sortedWords {m : ℕ} (f : Fin m → List ℕ) : List (List ℕ) :=
  List.ofFn (f ∘ Tuple.sort f)

/-- Write the label between the opening token and the sorted sequence of child words. -/
def canonString : RTree k → List ℕ
  | .node a _ c => 0 :: (a.val + 2) :: (sortedWords (fun i => canonString (c i))).flatten ++ [1]

/-- Find the suffix after the matching closing token, given the number of additional
open brackets nested inside the current pair. -/
def afterClose : List ℕ → ℕ → Option (List ℕ)
  | [], _ => none
  | 0 :: xs, n => afterClose xs (n + 1)
  | 1 :: xs, 0 => some xs
  | 1 :: xs, n + 1 => afterClose xs n
  | (_ + 2) :: xs, n => afterClose xs n

private theorem skip_forest (ws : List (List ℕ))
    (h : ∀ w ∈ ws, ∀ xs n, afterClose (w ++ xs) n = afterClose xs n) (xs : List ℕ) (n : ℕ) :
    afterClose (ws.flatten ++ xs) n = afterClose xs n := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    rw [List.flatten_cons, List.append_assoc, h w (by simp)]
    exact ih (fun z hz => h z (by simp [hz]))

private theorem skip_tree (t : RTree k) (xs : List ℕ) (n : ℕ) :
    afterClose (canonString t ++ xs) n = afterClose xs n := by
  induction t generalizing xs n with
  | node a m c ih =>
    simp only [canonString, List.cons_append, List.append_assoc,
      afterClose]
    rw [skip_forest]
    · rfl
    · intro w hw
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hw
      exact ih _

theorem parse_canonString (t : RTree k) (xs : List ℕ) :
    afterClose ((canonString t ++ xs).tail) 0 = some xs := by
  cases t with
  | node a m c =>
    simp only [canonString, List.cons_append, List.tail_cons, List.append_assoc,
      afterClose]
    rw [skip_forest]
    · rfl
    · intro w hw
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hw
      exact skip_tree _

theorem canonString_prefix_free (s t : RTree k) (xs ys : List ℕ)
    (h : canonString s ++ xs = canonString t ++ ys) : canonString s = canonString t ∧ xs = ys := by
  have e := congrArg (fun w : List ℕ => afterClose w.tail 0) h
  change afterClose _ _ = afterClose _ _ at e
  rw [parse_canonString, parse_canonString] at e
  obtain rfl := Option.some.inj e
  exact ⟨List.append_cancel_right h, rfl⟩

private theorem forest_inj (ws zs : List (List ℕ))
    (hw : ∀ w ∈ ws, ∃ t : RTree k, w = canonString t)
    (hz : ∀ z ∈ zs, ∃ t : RTree k, z = canonString t)
    (he : ws.flatten = zs.flatten) : ws = zs := by
  induction ws generalizing zs with
  | nil =>
    cases zs with
    | nil => rfl
    | cons z zs =>
      obtain ⟨⟨a,m,c⟩, rfl⟩ := hz z (by simp)
      simp [canonString] at he
  | cons w ws ih =>
    obtain ⟨t, rfl⟩ := hw w (by simp)
    cases zs with
    | nil => cases t; simp [canonString] at he
    | cons z zs =>
      obtain ⟨s, rfl⟩ := hz z (by simp)
      obtain ⟨h₁,h₂⟩ := canonString_prefix_free _ _ _ _ he
      rw [h₁, ih zs (fun w h => hw w (by simp [h])) (fun z h => hz z (by simp [h])) h₂]

private theorem sortedWords_eq_iff {m n : ℕ} (f : Fin m → List ℕ) (g : Fin n → List ℕ) :
    sortedWords f = sortedWords g ↔ ∃ e : Fin m ≃ Fin n, ∀ i, f i = g (e i) := by
  constructor
  · intro h
    have hn : m = n := by simpa [sortedWords] using congrArg List.length h
    subst n
    have hs := List.ofFn_injective h
    refine ⟨(Tuple.sort f).symm.trans (Tuple.sort g), fun i => ?_⟩
    simpa [Function.comp] using congrFun hs ((Tuple.sort f).symm i)
  · rintro ⟨e, he⟩
    obtain rfl : m = n := by simpa using Fintype.card_congr e
    change List.ofFn _ = List.ofFn _
    have h : f = g ∘ e := funext he
    rw [h, Tuple.comp_perm_comp_sort_eq_comp_sort]

/-- Recursively matching child occurrences is equivalent to equality of the bracket words. -/
theorem rootedIso_iff_canonString (s t : RTree k) : RootedIso s t ↔ canonString s = canonString t := by
  induction s generalizing t with
  | node a m c ih =>
    cases t with
    | node b n d =>
      let f := fun i => canonString (c i)
      let g := fun j => canonString (d j)
      have valid {p : ℕ} (c' : Fin p → RTree k) :
          ∀ w ∈ sortedWords (fun i => canonString (c' i)), ∃ t : RTree k, w = canonString t := by
        intro w hw
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hw
        exact ⟨_, rfl⟩
      change (a = b ∧ ∃ e : Fin m ≃ Fin n, ∀ i, RootedIso (c i) (d (e i))) ↔
        0 :: (a.val + 2) :: (sortedWords f).flatten ++ [1] =
        0 :: (b.val + 2) :: (sortedWords g).flatten ++ [1]
      simp only [List.cons.injEq, true_and, Nat.add_right_cancel_iff, Fin.val_inj,
        List.append_cancel_right_eq]
      apply and_congr_right
      intro _
      constructor
      · rintro ⟨e, he⟩
        exact congrArg List.flatten ((sortedWords_eq_iff f g).2 ⟨e, fun i => (ih i _).1 (he i)⟩)
      · intro h
        obtain ⟨e, he⟩ := (sortedWords_eq_iff f g).1 (forest_inj _ _ (valid c) (valid d) h)
        exact ⟨e, fun i => (ih i _).2 (he i)⟩

theorem canonString_length (t : RTree k) : (canonString t).length = 3 * size t := by
  induction t with
  | node a n c ih =>
    let f := fun i => canonString (c i)
    have p := (Tuple.sort f).ofFn_comp_perm f
    have hs := (p.map List.length).sum_eq
    simp only [canonString, List.length_cons, List.length_append, List.length_nil,
      List.length_flatten, sortedWords, size]
    rw [hs, List.map_ofFn, Fin.sum_ofFn]
    simp only [Function.comp_apply, f, ih]
    rw [← Finset.mul_sum]
    omega


open SimpleGraph Finset
open scoped Classical

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- The graph and its vertex labelling. Finiteness is supplied by the vertex type. -/
structure ModelAssumptions (V : Type*) (k : ℕ) where
  graph : SimpleGraph V
  tree : graph.IsTree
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

def IsCentroid (G : SimpleGraph V) (v : V) : Prop :=
  maxCompSize G v ≤ Fintype.card V / 2

theorem isCentroid_iff (v : V) :
    IsCentroid G v ↔ ∀ w, (branch G v w).card ≤ Fintype.card V / 2 := by
  simp [IsCentroid, maxCompSize, Finset.sup_le_iff]

noncomputable def centroids (G : SimpleGraph V) : Finset V :=
  univ.filter (IsCentroid G)

private theorem mem_centroids {v : V} : v ∈ centroids G ↔ IsCentroid G v := by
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

theorem centroid_card (ht : G.IsTree) : (centroids G).card = 1 ∨ (centroids G).card = 2 := by
  classical
  obtain ⟨v,hv⟩ := centroid_exists ht
  have pos := card_pos.mpr (show (centroids G).Nonempty from ⟨v,mem_centroids.mpr hv⟩)
  suffices (centroids G).card < 3 by omega
  by_contra! h
  obtain ⟨s,hs,hcard⟩ := exists_subset_card_eq h
  exact ht.isAcyclic.cliqueFree_three s ⟨fun _ ha _ hb hn =>
    centroids_adjacent ht (mem_centroids.mp (hs ha)) (mem_centroids.mp (hs hb)) hn, hcard⟩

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
      ∀ c : cut.ConnectedComponent, c = cut.connectedComponentMk v ∨ c = cut.connectedComponentMk w := by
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

theorem centroid_iso [Fintype V] [Fintype W] (e : G ≃g H) (r : V) :
    IsCentroid H (e r) ↔ IsCentroid G r := by
  rw [isCentroid_iff, isCentroid_iff, ← Fintype.card_congr e.toEquiv, e.surjective.forall]
  simp only [← branch_iso e, card_map]

theorem centroids_map [Fintype V] [Fintype W] (e : G ≃g H) :
    (centroids G).map e.toEquiv.toEmbedding = centroids H := by
  ext z
  obtain ⟨x,rfl⟩ := e.surjective z
  rw [mem_map_equiv, mem_centroids, mem_centroids, centroid_iso]
  exact (congrArg (IsCentroid G) (e.symm_apply_apply x)).to_iff

universe u v

/-- A pointed finite tree, bundled so recursion can pass to a smaller vertex type. -/
structure Pointed (k : ℕ) where
  V : Type u
  [vertices : Fintype V]
  model : ModelAssumptions V k
  root : V

attribute [instance] Pointed.vertices

namespace Pointed

variable (P : Pointed.{u} k) (Q : Pointed.{v} k)

abbrev graph := P.model.graph
abbrev Son := P.graph.neighborSet P.root

noncomputable instance : Fintype P.Son := Fintype.ofFinite _

private noncomputable def carrier (i : P.Son) := branch P.graph P.root i.val

private theorem part_connected (i : P.Son) :
    (P.graph.induce (P.carrier i : Set P.V)).Connected := by
  let r : P.carrier i := ⟨i.val, seed_mem i.property.ne.symm⟩
  have reach (x : P.carrier i) : (P.graph.induce (P.carrier i : Set P.V)).Reachable r x := by
    obtain ⟨p,hp⟩ := mem_branch.mp x.property
    exact ⟨p.induce (P.carrier i : Set P.V) (fun z hz => mem_branch.mpr
      ⟨p.takeUntil z hz, fun h => hp (p.support_takeUntil_subset_support hz h)⟩)⟩
  let : Nonempty (P.carrier i) := ⟨r⟩
  exact ⟨fun x y => (reach x).symm.trans (reach y)⟩

/-- Delete the root and point its child's component at that child. -/
noncomputable def part (i : P.Son) : Pointed.{u} k where
  V := P.carrier i
  model := ⟨_, ⟨P.part_connected i, P.model.tree.isAcyclic.induce _⟩, fun x => P.model.label x.val⟩
  root := ⟨i.val,seed_mem i.property.ne.symm⟩

private theorem part_lt (i : P.Son) : Fintype.card (P.part i).V < Fintype.card P.V := by
  change Fintype.card (P.carrier i) < _
  rw [Fintype.card_coe, card_lt_iff_ne_univ]
  exact fun h => deleted_not_mem P.root i.val (show P.root ∈ P.carrier i from h ▸ mem_univ _)

private noncomputable def index := (Fintype.equivFin P.Son).symm

noncomputable def asTree (P : Pointed.{u} k) : RTree k :=
  .node (P.model.label P.root) _ fun i => (P.part (P.index i)).asTree
termination_by Fintype.card P.V
decreasing_by exact P.part_lt _

/-- A pointed, vertex-label-preserving graph isomorphism. -/
structure Iso where
  map : P.graph ≃g Q.graph
  root_eq : map P.root = Q.root
  label_eq : ∀ x, P.model.label x = Q.model.label (map x)

private def sonsMap (e : P.Iso Q) : P.Son ≃ Q.Son :=
  e.map.toEquiv.subtypeEquiv fun x => by
    change P.graph.Adj P.root x ↔ Q.graph.Adj Q.root (e.map x)
    rw [← e.root_eq, e.map.map_rel_iff]

private def partMap (e : P.Iso Q) (i : P.Son) : (P.part i).Iso (Q.part (P.sonsMap Q e i)) := by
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

private def atAddress : P.Address → P.V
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
      have hij : i = j := P.son_unique (show i.val ∈ branch P.graph P.root j.val from he ▸ seed_mem i.property.ne.symm)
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
  exact h (P.son_unique (show i.val ∈ branch P.graph P.root j.val from he ▸ seed_mem i.property.ne.symm))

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

theorem centroid_iff_minimizes (ht : G.IsTree) (v : V) :
    IsCentroid G v ↔ ∀ w, maxCompSize G v ≤ maxCompSize G w := by
  refine ⟨fun hv w => ?_, centroid_of_min ht v⟩
  by_cases he : v = w
  · subst w; rfl
  by_cases hw : IsCentroid G w
  · exact le_trans hv ((centroid_pair_counts ht hv hw he).2.2.1 ▸
      (Finset.le_sup (f := fun x => (branch G w x).card) (mem_univ v)))
  · exact le_trans hv (Nat.le_of_lt (Nat.lt_of_not_ge hw))

variable (T : ModelAssumptions V k) (U : ModelAssumptions W k)

private def pointed (r : V) : Pointed k := ⟨V,T,r⟩

noncomputable def rootAt (r : V) : RTree k := (pointed T r).asTree

theorem rootAt_size (r : V) : size (rootAt T r) = Fintype.card V :=
  (pointed T r).asTree_size

def LabelledTreeIso : Prop := ∃ e : T.graph ≃g U.graph, ∀ x, T.label x = U.label (e x)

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
noncomputable def unrootedCanon : List ℕ := (candidates T).min' (candidates_nonempty T)

theorem unrootedCanon_attained : ∃ r, IsCentroid T.graph r ∧ canonString (rootAt T r) = unrootedCanon T := by
  obtain ⟨r,hr,he⟩ := mem_image.mp ((candidates T).min'_mem (candidates_nonempty T))
  exact ⟨r,mem_centroids.mp hr,he⟩

theorem labelledTreeIso_iff_unrootedCanon : LabelledTreeIso T U ↔ unrootedCanon T = unrootedCanon U := by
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

theorem refinement_of_equal_words [DecidableRel T.graph.Adj] [DecidableRel U.graph.Adj]
    (h : unrootedCanon T = unrootedCanon U) (round : ℕ) :
    ColourRefinement.histogram T.graph round = ColourRefinement.histogram U.graph round := by
  obtain ⟨e,_⟩ := (labelledTreeIso_iff_unrootedCanon T U).mpr h
  exact (ColourRefinement.histogram_iso _ e _).symm

end Unrooted

def butane : ModelAssumptions (Fin 4) 1 := ⟨pathGraph 4, isTree_pathGraph_add_one 3, fun _ => 0⟩
def isobutane : ModelAssumptions (Fin 4) 1 := ⟨starGraph 0, isTree_starGraph 0, fun _ => 0⟩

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
    exact carbon_no_iso (ColourRefinement.trees_iso_of_stableHistogram_eq (pathGraph 4) (H := starGraph (0 : Fin 4)) butane.tree isobutane.tree h)

private def swap01 := Equiv.swap (0 : Fin 4) 1

def reindexedButane : ModelAssumptions (Fin 4) 1 :=
  ⟨_, (SimpleGraph.Iso.map swap01 butane.graph).isTree_iff.mp butane.tree, fun _ => 0⟩

theorem butane_reindexing :
    (centroids butane.graph).map (Equiv.swap (0 : Fin 4) 1).toEmbedding = centroids reindexedButane.graph ∧
    unrootedCanon butane = unrootedCanon reindexedButane := by
  let e := SimpleGraph.Iso.map swap01 butane.graph
  exact ⟨centroids_map e, (labelledTreeIso_iff_unrootedCanon _ _).mp ⟨e,fun _ => rfl⟩⟩


namespace Radix

variable {α : Type*} {N : ℕ}

/-- Stable direct-address distribution. Visiting the input in reverse keeps each
bucket in input order. The tail-recursive fold passes the scratch array directly
to its next iteration so an exclusively owned array can be updated in place. -/
def scatter (digit : α → Fin N) (xs : List α) (buf : Vector (List α) N) : Vector (List α) N :=
  xs.reverse.foldl (fun b x =>
    let i := digit x
    b.set i.val (x :: b[i.val])) buf

private theorem scatter_get (digit : α → Fin N) (xs : List α) (buf : Vector (List α) N) (i : Fin N) :
    (scatter digit xs buf)[i.val] = xs.filter (fun x => digit x == i) ++ buf[i.val] := by
  rw [scatter, List.foldl_reverse]
  induction xs with
  | nil => simp
  | cons x xs ih =>
    by_cases h : digit x = i
    · simp [h,ih]
    · simp [Fin.val_ne_of_ne h,h,ih]

private def clear (keys : List (Fin N)) (buf : Vector (List α) N) :=
  keys.foldl (fun b i => b.set i.val []) buf

private theorem clear_get (keys : List (Fin N)) (buf : Vector (List α) N) (i : Fin N) :
    (clear keys buf)[i.val] = if i ∈ keys then [] else buf[i.val] := by
  induction keys generalizing buf with
  | nil => simp [clear]
  | cons a ks ih =>
    change (clear ks _)[i.val] = _
    rw [ih,Vector.getElem_set]
    simp only [List.mem_cons]
    grind [Fin.ext]

/-- With a sorted list of the occupied digits, clearing and collecting touch only
those buckets. The returned array is the scratch storage for the next pass. -/
def pass (keys : List (Fin N)) (digit : α → Fin N) (xs : List α) (buf : Vector (List α) N) :=
  let b := scatter digit xs (clear keys buf)
  (keys.flatMap (fun i => b[i.val]), b)

private theorem pass_spec (keys : List (Fin N)) (d : α → Fin N) (xs : List α) (b : Vector (List α) N) :
    (pass keys d xs b).1 = keys.flatMap (fun i => xs.filter (fun x => d x == i)) := by
  apply List.flatMap_congr
  intro i hi
  simp [scatter_get,clear_get,hi]

private theorem grouped_perm (ks : List (Fin N)) (hks : ks.Nodup) (d : α → Fin N) (xs : List α)
    (cover : ∀ x ∈ xs, d x ∈ ks) :
    (ks.flatMap fun i => xs.filter (fun x => d x == i)).Perm xs := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := cover x (by simp)
    have tail := ih fun y hy => cover y (by simp [hy])
    have go (ls : List (Fin N)) (hn : ls.Nodup) :
        (ls.flatMap fun i => (x :: xs).filter (fun y => d y == i)).Perm
          ((if d x ∈ ls then [x] else []) ++ ls.flatMap (fun i => xs.filter (fun y => d y == i))) := by
      induction ls with
      | nil => simp
      | cons a as hi =>
        have ht := hi (List.nodup_cons.mp hn).2
        by_cases e : d x = a
        · have hm := (List.nodup_cons.mp hn).1
          simp [e,hm] at ht ⊢
          exact ht.append_left _
        · by_cases hm : d x ∈ as
          · simp [e,hm] at ht ⊢
            exact (ht.append_left _).trans (List.perm_middle ..)
          · simp [e,hm] at ht ⊢
            exact ht.append_left _
    have step := go ks hks
    simp [hx] at step
    exact step.trans (tail.cons x)

private theorem pass_perm (ks : List (Fin N)) (hk : ks.Nodup) (d : α → Fin N) (xs : List α)
    (b : Vector (List α) N) (hc : ∀ x ∈ xs, d x ∈ ks) : (pass ks d xs b).1.Perm xs := by
  rw [pass_spec]
  exact grouped_perm ks hk d xs hc

/-- A dense pass enumerates all the digits once. -/
def dense (d : α → Fin N) (xs : List α) : List α :=
  (scatter d xs (Vector.replicate N [])).toList.flatten

private theorem dense_spec (d : α → Fin N) (xs : List α) :
    dense d xs = (List.finRange N).flatMap fun i => xs.filter (fun x => d x == i) := by
  unfold dense
  rw [← List.ofFn_getElem (xs := (scatter d xs _).toList)]
  simp [List.ofFn_eq_map, List.flatMap, scatter_get]

private theorem dense_perm (d : α → Fin N) (xs : List α) : (dense d xs).Perm xs := by
  rw [dense_spec]
  exact grouped_perm _ (List.nodup_finRange _) _ _ fun _ _ => List.mem_finRange _

private theorem dense_sorted (d : α → Fin N) (xs : List α) : (dense d xs).Pairwise (fun x y => d x ≤ d y) := by
  rw [dense_spec, List.pairwise_flatMap]
  constructor
  · intro i _
    apply List.pairwise_of_forall_mem_list
    simp +contextual
  · apply (List.pairwise_lt_finRange N).imp
    intro i j hij x hx y hy
    simpa [(List.mem_filter.mp hx).2 |> beq_iff_eq.mp, (List.mem_filter.mp hy).2 |> beq_iff_eq.mp] using hij.le

/-- Remove consecutive duplicate digits from a sorted column. -/
private def uniqueDigits : List (Fin N) → List (Fin N)
  | [] => []
  | a :: xs => if xs.head? = some a then uniqueDigits xs else a :: uniqueDigits xs

private theorem unique_spec (xs : List (Fin N)) (hs : xs.Pairwise (· ≤ ·)) :
    (uniqueDigits xs).Pairwise (· < ·) ∧ ∀ i, i ∈ uniqueDigits xs ↔ i ∈ xs := by
  induction xs with
  | nil => simp [uniqueDigits]
  | cons a xs ih =>
    obtain ⟨ht,hm⟩ := ih hs.tail
    have ha := (List.pairwise_cons.mp hs).1
    rw [uniqueDigits]
    split_ifs with h
    · have ham : a ∈ xs := List.mem_of_head? h
      exact ⟨ht,fun i => by rw [hm]; simp_all⟩
    · have hn : a ∉ xs := by
        cases xs with
        | nil => simp
        | cons b bs =>
          simp only [List.head?_cons, Option.some.injEq] at h
          simp only [List.mem_cons, not_or]
          exact ⟨Ne.symm h, fun hh => h (le_antisymm ((List.pairwise_cons.mp hs.tail).1 a hh)
            (ha b (by simp)))⟩
      simp only [List.pairwise_cons, List.mem_cons, hm, ht, and_true, iff_self, implies_true]
      exact fun b hb => lt_of_le_of_ne (ha b hb) (fun he => hn (he ▸ hb))

/-- Current suffix, consumed digits in reverse order, and the satellite record. -/
private structure Row (N : ℕ) (α : Type*) where
  suffix : List (Fin (N+1))
  past : List (Fin (N+1))
  val : α

private def peel {A : ℕ} (r : Row A α) : Option (Row A α) :=
  match r.suffix with
  | [] => none
  | d :: ds => some ⟨ds,d :: r.past,r.val⟩

private def first {A : ℕ} (r : Row A α) := r.past.headD 0

private def restore {A : ℕ} (r : Row A α) : Row A α :=
  ⟨first r :: r.suffix,r.past.tail,r.val⟩

private def terminal {A : ℕ} (r : Row A α) := r.suffix.isEmpty

/-- Stable least-significant-position radix sorting for variable-length keys.
Each column lists its occupied digits in increasing order. Finished keys go
last because the closing delimiter follows the opening delimiter. -/
private def sweep {A : ℕ} (cols : List (List (Fin (A+1)))) (xs : List (Row A α)) :
    List (Row A α) × Vector (List (Row A α)) (A+1) × ℕ :=
  match cols with
  | [] => (xs,Vector.replicate _ [],A+2)
  | keys :: rest =>
    let active := xs.filterMap peel
    let (ys,b,steps) := sweep rest active
    let (zs,b') := pass keys first ys b
    (zs.map restore ++ xs.filter terminal,b',1 + 3*keys.length + 3*xs.length + 9*active.length + steps)

private def Covered {A : ℕ} : List (List (Fin (A+1))) → List (Fin (A+1)) → Prop
  | _, [] => True
  | [], _::_ => False
  | keys::rest, d::ds => d ∈ keys ∧ Covered rest ds

private def word {A : ℕ} (r : Row A α) : List ℕ := r.suffix.map Fin.val ++ [A+1]

private theorem partition_rows {A : ℕ} (xs : List (Row A α)) :
    ((xs.filterMap peel).map restore ++ xs.filter terminal).Perm xs := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rcases x with ⟨s,past,val⟩
    cases s with
    | nil =>
      simp only [List.filterMap_cons,List.filter_cons,peel,terminal,List.isEmpty_nil,↓reduceIte] at *
      exact ((List.perm_middle ..).trans (ih.cons ⟨[],past,val⟩))
    | cons d ds => simpa [peel,terminal,restore,first] using ih.cons ⟨d::ds,past,val⟩

private theorem sweep_spec {A : ℕ} (cols : List (List (Fin (A+1)))) (xs : List (Row A α))
    (ordered : ∀ ks ∈ cols, ks.Pairwise (· < ·))
    (covers : ∀ x ∈ xs, Covered cols x.suffix) :
    (sweep cols xs).1.Perm xs ∧ (sweep cols xs).1.Pairwise (fun x y => word x ≤ word y) := by
  induction cols generalizing xs with
  | nil =>
    refine ⟨.refl _,List.pairwise_of_forall_mem_list fun x hx y hy => ?_⟩
    have empty (r : Row A α) (h : r ∈ xs) : r.suffix = [] := by
      have := covers r h
      cases he : r.suffix <;> simp_all [Covered]
    simp [word,empty _ hx,empty _ hy]
  | cons ks rest ih =>
    let sub := xs.filterMap peel
    have peel_mem {r : Row A α} (h : r ∈ sub) :
        Covered rest r.suffix ∧ first r ∈ ks := by
      obtain ⟨⟨ds,ps,x⟩,hx,he⟩ := List.mem_filterMap.mp h
      have hc := covers _ hx
      cases ds with
      | nil => simp [peel] at he
      | cons d ds =>
        obtain rfl : (⟨ds,d::ps,x⟩ : Row A α) = r := by simpa [peel] using he
        exact ⟨hc.2,hc.1⟩
    let ys := (sweep rest sub).1
    let buf := (sweep rest sub).2.1
    obtain ⟨hp,hord⟩ := ih sub (fun l hl => ordered l (by simp [hl])) (fun _ h => (peel_mem h).1)
    have hk := ordered ks (by simp)
    have hperm := pass_perm ks (hk.imp ne_of_lt) first ys buf (fun _ h => (peel_mem (hp.mem_iff.mp h)).2)
    change ((pass ks first ys buf).1.map restore ++ xs.filter terminal).Perm xs ∧ _
    refine ⟨((hperm.trans hp).map restore |>.append_right _).trans (partition_rows xs), ?_⟩
    change ((pass ks first ys buf).1.map restore ++ xs.filter terminal).Pairwise _
    rw [List.pairwise_append, List.pairwise_map, pass_spec, List.pairwise_flatMap]
    refine ⟨⟨?_,?_⟩,?_,?_⟩
    · intro i _
      apply List.Pairwise.imp_of_mem _ (hord.filter _)
      intro x y hx hy h
      have ex := beq_iff_eq.mp (List.mem_filter.mp hx).2
      have ey := beq_iff_eq.mp (List.mem_filter.mp hy).2
      simpa [word,restore,ex,ey] using List.cons_le_cons i.val h
    · apply hk.imp
      intro i j hij x hx y hy
      have ex := beq_iff_eq.mp (List.mem_filter.mp hx).2
      have ey := beq_iff_eq.mp (List.mem_filter.mp hy).2
      exact le_of_lt (List.Lex.rel (by simpa [restore,ex,ey] using hij : (first x).val < (first y).val))
    · apply List.pairwise_of_forall_mem_list
      intro x hx y hy
      have ex := List.mem_filter.mp hx |>.2
      have ey := List.mem_filter.mp hy |>.2
      simp only [terminal,List.isEmpty_iff] at ex ey
      simp [word,ex,ey]
    · intro x hx y hy
      obtain ⟨z,_,rfl⟩ := List.mem_map.mp hx
      have ey := List.mem_filter.mp hy |>.2
      simp only [terminal,List.isEmpty_iff] at ey
      change _ ≤ y.suffix.map Fin.val ++ [A+1]
      rw [ey]
      exact le_of_lt (List.Lex.rel (first z).isLt)

private theorem covered_of_lookup {A : ℕ} (cols : List (List (Fin (A+1)))) (ds : List (Fin (A+1)))
    (h : ∀ (i : ℕ) d, ds[i]? = some d → ∃ c, cols[i]? = some c ∧ d ∈ c) : Covered cols ds := by
  induction ds generalizing cols with
  | nil => cases cols <;> trivial
  | cons d ds ih =>
    obtain ⟨c,hc,hd⟩ := h 0 d rfl
    cases cols with
    | nil => cases hc
    | cons k ks =>
      obtain rfl := Option.some.inj hc
      exact ⟨hd,ih ks (fun i a hi => h (i+1) a hi)⟩

private def occurrences {A : ℕ} (xs : List (Row A α)) :=
  xs.flatMap (fun r => r.suffix.zipIdx)

private def position (n : ℕ) {β : Type*} (p : β × ℕ) : Fin (n+1) := ⟨min p.2 n,by omega⟩

private def columns {A : ℕ} (xs : List (Row A α)) :=
  let es := occurrences xs
  let ordered := dense Prod.fst es
  let table := scatter (position es.length) ordered (Vector.replicate _ [])
  table.toList.map fun col => uniqueDigits (col.map Prod.fst)

private theorem columns_spec {A : ℕ} (xs : List (Row A α)) :
    (∀ c ∈ columns xs, c.Pairwise (· < ·)) ∧ ∀ r ∈ xs, Covered (columns xs) r.suffix := by
  let es : List (Fin (A+1) × ℕ) := occurrences xs
  let ys := dense Prod.fst es
  let b := scatter (position es.length) ys (Vector.replicate _ [])
  have cell (i : Fin (es.length + 1)) :
      b[i.val]'i.isLt = ys.filter (fun x => position es.length x == i) := by simp [b,scatter_get]
  have ord (i : Fin (es.length + 1)) : ((b[i.val]'i.isLt).map Prod.fst).Pairwise (fun u v : Fin (A+1) => u ≤ v) := by
    apply List.pairwise_map.mpr
    rw [cell]
    exact (dense_sorted Prod.fst es).filter _
  have lookup (i : Fin (es.length+1)) :
      (columns xs)[i.val]? = some (uniqueDigits ((b[i.val]'i.isLt).map Prod.fst)) := by
    change (b.toList.map _)[i.val]? = _
    rw [List.getElem?_eq_getElem (by simpa using i.isLt)]
    simp
  constructor
  · intro c hc
    obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp hc
    have hj' : j < es.length+1 := by
      have := (List.getElem?_eq_some_iff.mp hj).1
      simpa [columns,es] using this
    rw [lookup ⟨j,hj'⟩] at hj
    exact Option.some.inj hj ▸ (unique_spec _ (ord ⟨j,hj'⟩)).1
  · intro r hr
    apply covered_of_lookup
    intro j d hj
    have elt : (d,j) ∈ es := List.mem_flatMap.mpr ⟨r,hr,List.mk_mem_zipIdx_iff_getElem?.mpr hj⟩
    have bound : j < es.length+1 := by
      have hlen : r.suffix.zipIdx.length ≤ es.length :=
        List.Sublist.length_le (List.sublist_flatten_of_mem (List.mem_map_of_mem (f := fun s : Row A α => s.suffix.zipIdx) hr))
      have := (List.getElem?_eq_some_iff.mp hj).1
      simp only [List.length_zipIdx] at hlen
      omega
    let i : Fin (es.length+1) := ⟨j,bound⟩
    refine ⟨_,lookup i, (unique_spec _ (ord i)).2 d |>.mpr ?_⟩
    apply List.mem_map.mpr
    refine ⟨(d,j),?_,rfl⟩
    rw [cell]
    apply List.mem_filter.mpr
    refine ⟨(dense_perm Prod.fst es).mem_iff.mpr elt,beq_iff_eq.mpr (Fin.ext ?_)⟩
    change min j es.length = j
    omega

/-- Sort integer tuples in reverse-prefix lexicographic order, with a satellite
record on each row. The two preprocessing distributions order digits and then
collect them by position. Their work schedule charges ten operations per alphabet
slot (with a sentinel), eighteen per digit occurrence, and four per input row.
The variable-length pass adds charges for the rows and buckets it visits. -/
def sortTuplesWithSteps {A : ℕ} (xs : List (List (Fin (A+1)) × α)) :
    List (List (Fin (A+1)) × α) × ℕ :=
  let rows := xs.map (fun x => (⟨x.1,[],x.2⟩ : Row A α))
  let (sorted,_,steps) := sweep (columns rows) rows
  let digits := (occurrences rows).length
  (sorted.map (fun r => (r.suffix,r.val)), 10*(A+2) + 18*digits + 4*xs.length + steps)

def sortTuples {A : ℕ} (xs : List (List (Fin (A+1)) × α)) := (sortTuplesWithSteps xs).1

theorem sortTuples_spec {A : ℕ} (xs : List (List (Fin (A+1)) × α)) :
    (sortTuples xs).Perm xs ∧ (sortTuples xs).Pairwise (fun x y =>
      x.1.map Fin.val ++ [A+1] ≤ y.1.map Fin.val ++ [A+1]) := by
  let rows := xs.map (fun x => (⟨x.1,[],x.2⟩ : Row A α))
  obtain ⟨hp,ho⟩ := sweep_spec (columns rows) rows (columns_spec rows).1 (columns_spec rows).2
  constructor
  · simpa [sortTuples,sortTuplesWithSteps,rows,Function.comp_def] using hp.map (fun r : Row A α => (r.suffix,r.val))
  · exact List.pairwise_map.mpr ho


private def mass {A : ℕ} (xs : List (Row A α)) := (xs.map (fun r => r.suffix.length)).sum

private theorem mass_peel {A : ℕ} (xs : List (Row A α)) :
    mass (xs.filterMap peel) + (xs.filterMap peel).length = mass xs := by
  induction xs with
  | nil => rfl
  | cons r xs ih =>
    rcases r with ⟨s,p,x⟩
    cases s <;> simp [mass,peel,List.filterMap_cons] at * <;> omega

private theorem unique_length (ds : List (Fin N)) : (uniqueDigits ds).length ≤ ds.length := by
  induction ds with
  | nil => rfl
  | cons d ds ih => rw [uniqueDigits]; split <;> simp <;> omega

private theorem columns_size {A : ℕ} (xs : List (Row A α)) :
    (columns xs).length = mass xs + 1 ∧ ((columns xs).map List.length).sum ≤ mass xs := by
  let es := occurrences xs
  let ys := dense Prod.fst es
  let b := scatter (position es.length) ys (Vector.replicate _ [])
  have he : es.length = mass xs := by
    simp [es,occurrences,List.flatMap,List.length_flatten,mass,Function.comp_def]
  have hf : b.toList.flatten.Perm ys := dense_perm (position es.length) ys
  have hb := hf.length_eq.trans (dense_perm Prod.fst es).length_eq
  rw [List.length_flatten] at hb
  replace hb := hb.trans he
  constructor
  · simpa [columns] using he
  · change ((b.toList.map _).map List.length).sum ≤ _
    rw [← hb,List.map_map]
    induction b.toList with
    | nil => rfl
    | cons c cs ih =>
      exact Nat.add_le_add (by simpa using unique_length (c.map Prod.fst)) ih

/-- Work charged to an LSD pass includes testing and peeling each active row,
clearing occupied buckets, stable insertion, collection, restoring the digit,
and appending finished rows. -/
private def sweepSteps {A : ℕ} (cs : List (List (Fin (A+1)))) (xs : List (Row A α)) :=
  (sweep cs xs).2.2

private theorem sweep_bound {A : ℕ} (cs : List (List (Fin (A+1)))) (xs : List (Row A α)) :
    sweepSteps cs xs ≤ A+2 + cs.length + 3 * (cs.map List.length).sum +
      12 * (mass xs + xs.length) := by
  induction cs generalizing xs with
  | nil => simp [sweepSteps,sweep]
  | cons ks cs ih =>
    have := mass_peel xs
    have := ih (xs.filterMap peel)
    have ha := List.length_filterMap_le (f := peel) (l := xs)
    change 1 + 3*ks.length + 3*xs.length + 9*(xs.filterMap peel).length + sweepSteps cs (xs.filterMap peel) ≤ _
    simp only [List.length_cons,List.map_cons,List.sum_cons]
    omega

/-- Word-RAM pass counter. Preprocessing visits key occurrences to enumerate
columns, distribute on digit and position, and compact the sorted digit lists. -/
def tupleSteps {A : ℕ} (xs : List (List (Fin (A+1)) × α)) := (sortTuplesWithSteps xs).2

theorem tupleSteps_bound {A : ℕ} (xs : List (List (Fin (A+1)) × α)) :
    tupleSteps xs ≤ 11 * (A+2) + 34 * (xs.map (fun p => p.1.length)).sum + 16 * xs.length + 1 := by
  let rows := xs.map (fun x => (⟨x.1,[],x.2⟩ : Row A α))
  have hc := columns_size rows
  have hs := sweep_bound (columns rows) rows
  have hm : mass rows = (xs.map (fun p => p.1.length)).sum := by simp [rows,mass,Function.comp_def]
  have ho : (occurrences rows).length = mass rows := by
    simp [occurrences,List.flatMap,List.length_flatten,mass,Function.comp_def]
  have hl : rows.length = xs.length := List.length_map _
  change 10 * (A+2) + 18 * (occurrences rows).length + 4 * xs.length + sweepSteps (columns rows) rows ≤ _
  omega

end Radix

namespace AHU

private def label : RTree k → Fin k | .node a _ _ => a
private def children : RTree k → List (RTree k) | .node _ _ c => List.ofFn c

/-- A forest at one depth; each item has a constant-time satellite field (its parent index). -/
private abbrev Item (k : ℕ) := RTree k × ℕ

private def nextFrom : ℕ → List (Item k) → List (Item k)
  | _, [] => []
  | i, x::xs => ((children x.1).map (fun t => (t,i))) ++ nextFrom (i+1) xs

private def weight (xs : List (Item k)) := (xs.map (fun x => size x.1)).sum

private theorem weight_conservation (xs : List (Item k)) (i : ℕ) :
    weight (nextFrom i xs) + xs.length = weight xs := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih =>
    rcases x with ⟨⟨a,m,c⟩,z⟩
    have := ih (i+1)
    simp [weight,nextFrom,children,size,List.map_ofFn,Fin.sum_ofFn,Function.comp_def] at *
    omega

private theorem children_of_parent (xs : List (Item k)) (i : ℕ) (j : Fin xs.length) :
    (((nextFrom i xs).filter (fun p => p.2 == i+j.val)).map Prod.fst) = children xs[j.val].1 := by
  have later (ys : List (Item k)) (s q : ℕ) (hq : q < s) :
      ((nextFrom s ys).filter fun p => p.2 == q) = [] := by
    induction ys generalizing s with
    | nil => rfl
    | cons x ys ih =>
      rw [nextFrom,List.filter_append,ih (s+1) (by omega)]
      simp [List.filter_map,Function.comp_def,Nat.ne_of_gt hq]
  induction xs generalizing i with
  | nil => exact Fin.elim0 j
  | cons x xs ih =>
    refine Fin.cases ?_ (fun j => ?_) j
    · simp [nextFrom,List.filter_append,List.filter_map,Function.comp_def,later _ _ _ (Nat.lt_succ_self i)]
    · have hn : i ≠ i + (j.val+1) := by omega
      have hb : (i == i + (j.val+1)) = false := beq_eq_false_iff_ne.mpr hn
      simpa [nextFrom,List.filter_append,List.filter_map,Function.comp_def,Nat.add_assoc,Nat.add_comm 1,hb] using
        ih (i+1) j

private theorem parent_bound (xs : List (Item k)) (i : ℕ) (p : Item k) (h : p ∈ nextFrom i xs) :
    p.2 < i + xs.length := by
  induction xs generalizing i with
  | nil => cases h
  | cons x xs ih =>
    simp only [nextFrom,List.mem_append,List.mem_map] at h
    rcases h with ⟨t,_,rfl⟩ | hh
    · simp
    · have := ih (i+1) hh
      simp; omega

private def stamp {β γ : Type*} [DecidableEq γ] (key : β → γ) (start : ℕ) : List β → List (ℕ × β)
  | [] => []
  | x::xs => (start,x) :: match xs with
    | [] => []
    | y::ys => stamp key (if key x = key y then start else start+1) (y::ys)

private theorem stamp_map {β γ : Type*} [DecidableEq γ] (key : β → γ) (s : ℕ) (xs : List β) :
    (stamp key s xs).map Prod.snd = xs := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih => cases xs <;> simp [stamp,ih]

private theorem stamp_bounds {β γ : Type*} [DecidableEq γ] (key : β → γ) (s : ℕ) (xs : List β)
    (p : ℕ × β) (hp : p ∈ stamp key s xs) : s ≤ p.1 ∧ p.1 < s+xs.length := by
  induction xs generalizing s with
  | nil => cases hp
  | cons x xs ih =>
    cases xs with
    | nil => simp [stamp] at hp; simp [hp]
    | cons y ys =>
      rw [stamp,List.mem_cons] at hp
      rcases hp with rfl | h
      · simp
      · have := ih _ h
        split_ifs at this <;> simp at * <;> omega

private theorem stamp_order {β γ : Type*} [LinearOrder γ] [DecidableEq γ] (key : β → γ) (s : ℕ) (xs : List β)
    (hs : xs.Pairwise (fun x y => key x ≤ key y)) :
    ∀ p ∈ stamp key s xs, ∀ q ∈ stamp key s xs, p.1 ≤ q.1 ↔ key p.2 ≤ key q.2 := by
  induction xs generalizing s with
  | nil => simp [stamp]
  | cons x xs ih =>
    cases xs with
    | nil => simp [stamp]
    | cons y ys =>
      let t := if key x = key y then s else s+1
      let tail := stamp key t (y::ys)
      have hy : (t,y) ∈ tail := by cases ys <;> simp [tail,stamp]
      have split (p : ℕ × β) (h : p ∈ tail) : s ≤ p.1 ∧ key x ≤ key p.2 ∧
          (p.1 ≤ s ↔ key p.2 ≤ key x) := by
        have lo := (stamp_bounds key t (y::ys) p h).1
        have ky := (ih t hs.tail (t,y) hy p h).mp lo
        have kx := (List.pairwise_cons.mp hs).1 y (by simp)
        by_cases he : key x = key y
        · simpa [t,he] using And.intro lo (And.intro ky (ih t hs.tail p h (t,y) hy))
        · have lt := lt_of_le_of_ne kx he
          have st : s < t := by simp [t,he]
          exact ⟨st.le.trans lo,kx.trans ky,iff_of_false (by omega) (not_le.mpr (lt_of_lt_of_le lt ky))⟩
      change ∀ p ∈ (s,x)::tail, ∀ q ∈ (s,x)::tail, _
      intro p hp q hq
      rcases List.mem_cons.mp hp with rfl | hp <;> rcases List.mem_cons.mp hq with rfl | hq
      · simp
      · exact iff_of_true (split _ hq).1 (split _ hq).2.1
      · exact (split _ hp).2.2
      · exact ih t hs.tail _ hp _ hq


private theorem stamp_sorted {β γ : Type*} [DecidableEq γ] (key : β → γ) (s : ℕ) (xs : List β) :
    (stamp key s xs).Pairwise (fun p q => p.1 ≤ q.1) := by
  induction xs generalizing s with
  | nil => simp [stamp]
  | cons x xs ih =>
    cases xs with
    | nil => simp [stamp]
    | cons y ys =>
      rw [stamp,List.pairwise_cons]
      refine ⟨fun p hp => ?_,ih _⟩
      have := (stamp_bounds _ _ _ _ hp).1
      split_ifs at this <;> omega

/-- A rank and a difference-list writer for the subtree, with its input satellite. -/
private structure Hit (k : ℕ) where
  rank : ℕ
  item : Item k
  emit : List ℕ → List ℕ

private def compact (cap a : ℕ) : Fin (cap+1) := ⟨min a cap,by omega⟩

private def signature (x : Item k) (kids : List (Hit k)) := (label x.1).val :: kids.map Hit.rank

private def writer (x : Item k) (kids : List (Hit k)) (tail : List ℕ) :=
  0 :: ((label x.1).val + 2) :: kids.foldr (fun h acc => h.emit acc) (1 :: tail)

private abbrev Payload (k : ℕ) := Item k × (List ℕ → List ℕ)
private abbrev Input (k cap : ℕ) := List (Fin (cap+1)) × Payload k

private def row (cap : ℕ) (x : Item k) (kids : List (Hit k)) : Input k cap :=
  ⟨(signature x kids).map (compact cap),x,writer x kids⟩

private def orderKey {cap : ℕ} (x : Input k cap) := x.1.map Fin.val ++ [cap+1]

private def buckets (n : ℕ) (below : List (Hit k)) :=
  Radix.scatter (fun h : Hit k => compact n h.item.2) below (Vector.replicate _ [])

private def rowsAt (xs : List (Item k)) (below : List (Hit k)) :=
  let cap := k + below.length
  let b := buckets xs.length below
  xs.mapFinIdx (fun i x hi => row cap x (b[i]'(by omega)))

private def makeHit {cap : ℕ} (p : ℕ × Input k cap) : Hit k := ⟨p.1,p.2.2.1,p.2.2.2⟩

private def liftLevel (xs : List (Item k)) (below : List (Hit k)) : List (Hit k) :=
  let sorted := Radix.sortTuples (rowsAt xs below)
  (stamp orderKey 0 sorted).map makeHit

private def number : List (Item k) → List (Hit k)
  | [] => []
  | x::xs => liftLevel (x::xs) (number (nextFrom 0 (x::xs)))
termination_by xs => weight xs
decreasing_by have := weight_conservation (x::xs) 0; simp only [List.length_cons] at this; omega

private structure Correct (xs : List (Item k)) (hs : List (Hit k)) : Prop where
  perm : (hs.map Hit.item).Perm xs
  sorted : hs.Pairwise (fun p q => p.rank ≤ q.rank)
  bounded : ∀ h ∈ hs, h.rank < xs.length
  order : ∀ p ∈ hs, ∀ q ∈ hs, p.rank ≤ q.rank ↔ canonString p.item.1 ≤ canonString q.item.1
  emits : ∀ h ∈ hs, ∀ tail, h.emit tail = canonString h.item.1 ++ tail

private theorem grouped_children (xs : List (Item k)) (below : List (Hit k))
    (hc : Correct (nextFrom 0 xs) below) (j : Fin xs.length) :
    let kids := (buckets xs.length below)[j.val]'(by omega)
    (kids.map fun h => h.item.1).Perm (children xs[j.val].1) ∧
      kids.Pairwise (fun p q => p.rank ≤ q.rank) ∧ ∀ p ∈ kids, p ∈ below := by
  have parent (h : Hit k) (hp : h ∈ below) : h.item.2 < xs.length := by
    simpa using parent_bound xs 0 h.item (hc.perm.mem_iff.mp (List.mem_map_of_mem hp))
  have eq : (buckets xs.length below)[j.val]'(by omega) =
      below.filter (fun h => h.item.2 == j.val) := by
    let ix : Fin (xs.length+1) := ⟨j.val,by omega⟩
    change (Radix.scatter _ below _)[ix.val] = _
    rw [Radix.scatter_get _ _ _ ix,Vector.getElem_replicate,List.append_nil]
    apply List.filter_congr
    intro h hh
    simp [ix,compact,Fin.ext_iff,Nat.min_eq_left (parent h hh).le]
  dsimp only
  rw [eq]
  refine ⟨?_,hc.sorted.filter _,fun p hp => (List.mem_filter.mp hp).1⟩
  have perm := (hc.perm.filter (fun t => t.2 == j.val)).map Prod.fst
  have target := children_of_parent xs 0 j
  simp only [Nat.zero_add] at target
  rw [← target]
  simpa [List.filter_map,Function.comp_def] using perm

private theorem child_words (x : Item k) (kids : List (Hit k))
    (hp : (kids.map (fun h => h.item.1)).Perm (children x.1))
    (hs : kids.Pairwise (fun p q => canonString p.item.1 ≤ canonString q.item.1)) :
    canonString x.1 = 0 :: ((label x.1).val+2) ::
      (kids.map (fun p => canonString p.item.1)).flatten ++ [1] := by
  rcases x with ⟨⟨a,m,c⟩,z⟩
  let f := fun i => canonString (c i)
  have he : kids.map (fun p => canonString p.item.1) = sortedWords f := by
    have p : (kids.map (fun p => canonString p.item.1)).Perm (List.ofFn f) := by
      simpa [children,List.map_ofFn,Function.comp_def,f] using hp.map canonString
    exact (p.trans ((Tuple.sort f).ofFn_comp_perm f).symm).eq_of_pairwise'
      (List.pairwise_map.mpr hs) (Tuple.monotone_sort f).sortedLE_ofFn.pairwise
  simp only [canonString,label,he,f]

private theorem writer_spec (x : Item k) (kids : List (Hit k))
    (hword : canonString x.1 = 0 :: ((label x.1).val+2) ::
        (kids.map (fun p => canonString p.item.1)).flatten ++ [1])
    (he : ∀ h ∈ kids, ∀ s, h.emit s = canonString h.item.1 ++ s) (tail : List ℕ) :
    writer x kids tail = canonString x.1 ++ tail := by
  have fold (s : List ℕ) : kids.foldr (fun h acc => h.emit acc) s =
      (kids.map (fun p => canonString p.item.1)).flatten ++ s := by
    clear hword
    induction kids with
    | nil => rfl
    | cons p ps ih =>
      simp only [List.foldr_cons, List.map_cons,List.flatten_cons,List.append_assoc]
      rw [he _ (by simp), ih (fun q h => he q (by simp [h]))]
  simp [writer,hword,fold,List.append_assoc]

/-- A strict comparison between two words survives arbitrary suffixes if the
smaller word is not a prefix of the larger one. -/
private theorem extend_lt {a b : List ℕ} (h : a < b) (hn : ¬ a <+: b) (s t : List ℕ) :
    a ++ s < b ++ t := by
  change List.Lex (· < ·) a b at h
  induction h with
  | nil => simp at hn
  | rel h => exact List.Lex.rel h
  | cons h ih =>
    apply List.Lex.cons
    apply ih
    simpa using hn

private theorem word_extend_lt {p q : RTree k} (h : canonString p < canonString q) (s t : List ℕ) :
    canonString p ++ s < canonString q ++ t := by
  apply extend_lt h _ s t
  rintro ⟨u,hu⟩
  exact h.ne (canonString_prefix_free p q u [] (by simpa using hu)).1

private def childText (hs : List (Hit k)) := (hs.map (fun h => canonString h.item.1)).flatten ++ [1]

private theorem compare_children {cap : ℕ} (universeHits : List (Hit k))
    (bound : ∀ h ∈ universeHits, h.rank < cap+1)
    (ord : ∀ p ∈ universeHits, ∀ q ∈ universeHits, p.rank ≤ q.rank ↔ canonString p.item.1 ≤ canonString q.item.1)
    (as bs : List (Hit k)) (ha : as ⊆ universeHits) (hb : bs ⊆ universeHits) :
    as.map Hit.rank ++ [cap+1] < bs.map Hit.rank ++ [cap+1] ↔ childText as < childText bs := by
  induction as generalizing bs with
  | nil =>
    cases bs with
    | nil => simp
    | cons b bs =>
      have hr := bound b (hb (by simp))
      have hc : childText (b::bs) < childText ([] : List (Hit k)) := by
        unfold childText
        simp only [List.map_cons,List.map_nil,List.flatten_cons,List.flatten_nil,List.nil_append]
        cases b.item.1; exact List.Lex.rel (show 0 < 1 by decide)
      exact iff_of_false (not_lt.mpr (le_of_lt (List.Lex.rel hr))) (not_lt.mpr hc.le)
  | cons a as ih =>
    cases bs with
    | nil =>
      refine iff_of_true (List.Lex.rel (bound a (ha (by simp)))) ?_
      unfold childText
      simp only [List.map_cons,List.map_nil,List.flatten_cons,List.flatten_nil,List.nil_append]
      cases a.item.1; exact List.Lex.rel (show 0 < 1 by decide)
    | cons b bs =>
      have h₁ := ord a (ha (by simp)) b (hb (by simp))
      have h₂ := ord b (hb (by simp)) a (ha (by simp))
      have ca : childText (a::as) = canonString a.item.1 ++ childText as := by simp [childText,List.append_assoc]
      have cb : childText (b::bs) = canonString b.item.1 ++ childText bs := by simp [childText,List.append_assoc]
      rw [ca,cb]
      rcases lt_trichotomy a.rank b.rank with h | h | h
      · exact iff_of_true (List.Lex.rel h) (word_extend_lt (lt_of_not_ge (fun e => h.not_ge (h₂.mpr e))) _ _)
      · have he := le_antisymm (h₁.mp h.le) (h₂.mp h.ge)
        simp only [List.map_cons,List.cons_append,h,he]
        rw [show ∀ (s t : List ℕ) (n : ℕ), n::s < n::t ↔ s < t from fun _ _ _ => List.lex_cons_iff]
        have tail := ih bs (fun _ hx => ha (by simp [hx])) (fun _ hx => hb (by simp [hx]))
        rw [tail]
        induction canonString b.item.1 with
        | nil => rfl
        | cons n ns h => exact h.trans List.lex_cons_iff.symm
      · exact iff_of_false (not_lt_of_gt (List.Lex.rel h))
          (not_lt_of_gt (word_extend_lt (lt_of_not_ge (fun e => h.not_ge (h₁.mpr e))) _ _))

private theorem rows_index (xs : List (Item k)) (below : List (Hit k)) {p : Input k (k+below.length)}
    (hp : p ∈ rowsAt xs below) :
    ∃ i : Fin xs.length, p = row _ xs[i.val] ((buckets xs.length below)[i.val]'(by omega)) := by
  rw [rowsAt,List.mapFinIdx_eq_ofFn] at hp
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hp
  exact ⟨i,rfl⟩

private theorem lift_correct (xs : List (Item k)) (below : List (Hit k)) (hc : Correct (nextFrom 0 xs) below) :
    Correct xs (liftLevel xs below) := by
  let cap := k + below.length
  let b := buckets xs.length below
  let kids (i : Fin xs.length) := b[i.val]'(by omega)
  let atRow (i : Fin xs.length) := row cap xs[i.val] (kids i)
  let rows := rowsAt xs below
  let sorted := Radix.sortTuples rows
  let stamps := stamp orderKey 0 sorted
  have out : liftLevel xs below = stamps.map makeHit := rfl
  obtain ⟨sortPerm,sortOrd⟩ := Radix.sortTuples_spec rows
  have rowPerm : (stamps.map (fun p => p.2.2.1)).Perm xs := by
    have h := sortPerm.map (fun p => p.2.1)
    have hm := stamp_map orderKey 0 sorted
    have hr : rows.map (fun p => p.2.1) = xs := by
      simp [rows,rowsAt,List.mapFinIdx_eq_ofFn,List.map_ofFn,Function.comp_def,row]
    rw [← hr]
    have comp : stamps.map (fun p => p.2.2.1) = sorted.map (fun p => p.2.1) := by
      conv_rhs => rw [← hm,List.map_map]
      rfl
    rw [comp]
    exact h
  have hlen : xs.length = sorted.length := by simpa [sorted,rows,rowsAt] using sortPerm.length_eq.symm
  have belowLen := hc.perm.length_eq
  simp only [List.length_map] at belowLen
  have small (h : Hit k) (hh : h ∈ below) : h.rank < cap+1 := by
    have := hc.bounded h hh
    dsimp [cap]; omega
  have localWords (i : Fin xs.length) : canonString xs[i.val].1 =
      0 :: ((label xs[i.val].1).val+2) :: childText (kids i) := by
    obtain ⟨perm,ord,sub⟩ := grouped_children xs below hc i
    apply child_words _ _ perm
    exact ord.imp_of_mem (fun hp hq h => (hc.order _ (sub _ hp) _ (sub _ hq)).mp h)
  have compactKey (i : Fin xs.length) : orderKey (atRow i) =
      (label xs[i.val].1).val :: ((kids i).map Hit.rank ++ [cap+1]) := by
    have hlabel := (label xs[i.val].1).isLt
    have sub := (grouped_children xs below hc i).2.2
    simp only [orderKey,atRow,row,signature,List.map_cons,List.map_map,List.cons_append]
    apply congrArg₂ List.cons
    · exact Nat.min_eq_left (by dsimp [cap]; omega)
    · apply congrArg (· ++ [cap+1])
      apply List.map_congr_left
      intro h hh
      exact Nat.min_eq_left (by have := small _ (sub _ hh); omega)
  have keyLt (i j : Fin xs.length) : orderKey (atRow i) < orderKey (atRow j) ↔
      canonString xs[i.val].1 < canonString xs[j.val].1 := by
    rw [compactKey,compactKey,localWords i,localWords j]
    change _ ↔ List.Lex (· < ·) (0 :: _) (0 :: _)
    rw [List.lex_cons_iff]
    have it := (grouped_children xs below hc i).2.2
    have jt := (grouped_children xs below hc j).2.2
    rcases lt_trichotomy (label xs[i.val].1).val (label xs[j.val].1).val with h | h | h
    · exact iff_of_true (List.Lex.rel h) (List.Lex.rel (by omega))
    · rw [h]
      exact List.lex_cons_iff.trans ((compare_children below small hc.order (kids i) (kids j) it jt).trans
        List.lex_cons_iff.symm)
    · exact iff_of_false (not_lt_of_gt (List.Lex.rel h))
        (asymm_of (List.Lex ((· < ·) : ℕ → ℕ → Prop)) (List.Lex.rel
          (show (label xs[j.val].1).val+2 < (label xs[i.val].1).val+2 by omega)))
  have inRow (p : ℕ × Input k cap) (hp : p ∈ stamps) : p.2 ∈ rows := by
    apply sortPerm.mem_iff.mp
    change p.2 ∈ sorted
    rw [← stamp_map orderKey 0 sorted]
    exact List.mem_map_of_mem hp
  rw [out]
  constructor
  · simpa [List.map_map,Function.comp_def,makeHit] using rowPerm
  · exact List.pairwise_map.mpr (stamp_sorted orderKey 0 sorted)
  · intro h hh
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hh
    simpa [makeHit,hlen] using (stamp_bounds orderKey 0 sorted p hp).2
  · intro p hp q hq
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hp
    obtain ⟨b',hb,rfl⟩ := List.mem_map.mp hq
    change a.1 ≤ b'.1 ↔ canonString a.2.2.1.1 ≤ canonString b'.2.2.1.1
    rw [stamp_order orderKey 0 sorted sortOrd a ha b' hb]
    obtain ⟨i,hi⟩ := rows_index _ _ (inRow _ ha)
    obtain ⟨j,hj⟩ := rows_index _ _ (inRow _ hb)
    rw [hi,hj]
    change orderKey (atRow i) ≤ orderKey (atRow j) ↔ canonString xs[i.val].1 ≤ canonString xs[j.val].1
    simpa only [not_lt] using not_congr (keyLt j i)
  · intro h hh tail
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hh
    obtain ⟨i,hi⟩ := rows_index _ _ (inRow _ hp)
    change p.2.2.2 tail = canonString p.2.2.1.1 ++ tail
    rw [hi]
    exact writer_spec _ _ (localWords i) (fun q hq => hc.emits q ((grouped_children xs below hc i).2.2 q hq)) tail

private theorem number_correct (xs : List (Item k)) : Correct xs (number xs) := by
  cases xs with
  | nil => constructor <;> simp [number]
  | cons x xs => rw [number]; exact lift_correct _ _ (number_correct _)
termination_by weight xs
decreasing_by have := weight_conservation (x::xs) 0; simp only [List.length_cons] at this; omega

/-- Rank each occurrence in a common forest of rooted subtrees. -/
def levelRanks (ts : List (RTree k)) :=
  (number (ts.map (fun t => (t,0)))).map fun h => (h.rank,h.item.1)

theorem levelRanks_spec (ts : List (RTree k)) :
    ((levelRanks ts).map Prod.snd).Perm ts ∧
    (∀ p ∈ levelRanks ts, p.1 < ts.length) ∧
    (∀ p ∈ levelRanks ts, ∀ q ∈ levelRanks ts,
      p.1 ≤ q.1 ↔ canonString p.2 ≤ canonString q.2) := by
  have hc := number_correct (ts.map (fun t => (t,0)))
  refine ⟨?_,?_,?_⟩
  · simpa [levelRanks,List.map_map,Function.comp_def] using hc.perm.map Prod.fst
  · intro p hp
    obtain ⟨h,hh,rfl⟩ := List.mem_map.mp hp
    simpa using hc.bounded h hh
  · intro p hp q hq
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hp
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hq
    exact hc.order a ha b hb

/-- The two trees are numbered together, so a rank has a common meaning at a given depth. -/
def rootIDs (s t : RTree k) : ℕ × ℕ :=
  let hs := number [(s,0),(t,1)]
  let idFor (i : ℕ) := ((hs.find? fun h => h.item.2 == i).map Hit.rank).getD 0
  (idFor 0,idFor 1)

theorem rootIDs_eq_iff (s t : RTree k) :
    (rootIDs s t).1 = (rootIDs s t).2 ↔ canonString s = canonString t := by
  let xs : List (Item k) := [(s,0),(t,1)]
  let hs := number xs
  have hc := number_correct xs
  have found {x : Item k} (hx : x ∈ xs) (hu : ∀ y ∈ xs, y.2 = x.2 → y = x) :
      ∃ p ∈ hs, p.item = x ∧ (hs.find? fun h => h.item.2 == x.2) = some p := by
    obtain ⟨q,hq,eq⟩ := List.mem_map.mp (hc.perm.mem_iff.mpr hx)
    have someP : (hs.find? fun h => h.item.2 == x.2).isSome :=
      List.find?_isSome.mpr ⟨q,hq,beq_iff_eq.mpr (congrArg Prod.snd eq)⟩
    obtain ⟨p,hp⟩ := Option.isSome_iff_exists.mp someP
    have hm := List.mem_of_find?_eq_some hp
    have pred := List.find?_some (p := fun h : Hit k => h.item.2 == x.2) hp
    exact ⟨p,hm,hu _ (hc.perm.mem_iff.mp (List.mem_map_of_mem hm)) (beq_iff_eq.mp pred),hp⟩
  obtain ⟨p,hp,ep,fp⟩ := found (x := (s,0)) (by simp [xs]) (by simp [xs])
  obtain ⟨q,hq,eq,fq⟩ := found (x := (t,1)) (by simp [xs]) (by simp [xs])
  change (Option.map Hit.rank _).getD 0 = (Option.map Hit.rank _).getD 0 ↔ _
  rw [fp,fq]
  change p.rank = q.rank ↔ _
  have a := hc.order p hp q hq
  have b := hc.order q hq p hp
  rw [ep,eq] at a b
  exact ⟨fun h => le_antisymm (a.mp h.le) (b.mp h.ge),fun h => le_antisymm (a.mpr h.le) (b.mpr h.ge)⟩

/-- Emit the sorted bracket word by following the child order from the integer passes. -/
def canonicalWord (t : RTree k) : List ℕ :=
  match number [(t,0)] with
  | [] => []
  | h::_ => h.emit []

theorem canonicalWord_eq (t : RTree k) : canonicalWord t = canonString t := by
  have hc := number_correct [(t,0)]
  generalize he : number [(t,0)] = hs at hc
  unfold canonicalWord
  rw [he]
  cases hs with
  | nil => have := hc.perm.length_eq; simp at this
  | cons h hs =>
    have hm : h ∈ h::hs := by simp
    have e := List.mem_singleton.mp (hc.perm.mem_iff.mp (List.mem_map_of_mem hm))
    simpa [e] using hc.emits _ hm []

private theorem next_length (xs : List (Item k)) (i : ℕ) :
    (nextFrom i xs).length = (xs.map (fun x => (children x.1).length)).sum := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih => simp [nextFrom,ih]

/-- Number of child-rank entries read over all occupied depths of a forest. -/
private def childEntries : List (Item k) → ℕ
  | [] => 0
  | x::xs => let ys := nextFrom 0 (x::xs); ys.length + childEntries ys
termination_by xs => weight xs
decreasing_by have := weight_conservation (x::xs) 0; simp only [List.length_cons] at this; omega

private theorem entries_count (xs : List (Item k)) :
    childEntries xs + xs.length = weight xs := by
  cases xs with
  | nil => simp [childEntries,weight]
  | cons x xs =>
    rw [childEntries]
    have := entries_count (nextFrom 0 (x::xs))
    have := weight_conservation (x::xs) 0
    omega
termination_by weight xs
decreasing_by have := weight_conservation (x::xs) 0; simp only [List.length_cons] at this; omega

def childRankEntries (t : RTree k) : ℕ := childEntries [(t,0)]

theorem childRankEntries_eq (t : RTree k) : childRankEntries t = size t - 1 := by
  have := entries_count [(t,0)]
  change childEntries [(t,0)] = _
  simp [weight] at this
  omega

private theorem row_mass (xs : List (Item k)) (below : List (Hit k)) (hc : Correct (nextFrom 0 xs) below) :
    ((rowsAt xs below).map (fun r => r.1.length)).sum = xs.length + (nextFrom 0 xs).length := by
  have keys : (rowsAt xs below).map (fun r => r.1.length) = xs.map (fun x => (children x.1).length + 1) := by
    apply List.ext_getElem
    · simp [rowsAt]
    · intro i hi _
      have h : i < xs.length := by simpa [rowsAt] using hi
      have hc' := (grouped_children xs below hc ⟨i,h⟩).1.length_eq
      simp only [List.length_map] at hc'
      simp [rowsAt,row,signature,hc']
  rw [keys,next_length]
  clear keys hc below
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons,List.sum_cons,List.length_cons]; omega

/-- Short-circuit integer-tuple equality, paired with its number of inspections.
The terminal list-constructor test takes one step. -/
private def inspect : List ℕ → List ℕ → Bool × ℕ
  | a::as, b::bs =>
    if a = b then let (same,n) := inspect as bs; (same,n+1) else (false,1)
  | [], [] => (true,1)
  | _, _ => (false,1)

private theorem inspect_eq (a b : List ℕ) : (inspect a b).1 = true ↔ a = b := by
  induction a generalizing b with
  | nil => cases b <;> simp [inspect]
  | cons x xs ih => cases b with
    | nil => simp [inspect]
    | cons y ys => by_cases h : x = y <;> simp [inspect,h,ih]

private def comparisons (a b : List ℕ) := (inspect a b).2

private theorem comparisons_le (a b : List ℕ) : comparisons a b ≤ a.length+1 := by
  induction a generalizing b with
  | nil => cases b <;> simp [comparisons,inspect]
  | cons x xs ih =>
    cases b with
    | nil => simp [comparisons,inspect]
    | cons y ys =>
      by_cases h : x = y
      · simpa [comparisons,inspect,h] using ih ys
      · simp [comparisons,inspect,h]

private def scanSteps {cap : ℕ} : List (Input k cap) → ℕ
  | [] => 0
  | [_] => 2
  | p::q::ps => 4 + 2*(p.1.length + q.1.length) + comparisons (orderKey p) (orderKey q) +
      scanSteps (q::ps)

private def scan {cap : ℕ} (start : ℕ) : List (Input k cap) → List (ℕ × Input k cap) × ℕ
  | [] => ([],0)
  | [x] => ([(start,x)],2)
  | x::y::ys =>
    let (same,tests) := inspect (orderKey x) (orderKey y)
    let (rs,n) := scan (if same then start else start+1) (y::ys)
    ((start,x)::rs, 4 + 2*(x.1.length+y.1.length) + tests + n)

private theorem scan_spec {cap : ℕ} (start : ℕ) (xs : List (Input k cap)) :
    scan start xs = (stamp orderKey start xs,scanSteps xs) := by
  induction xs generalizing start with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => rfl
    | cons y ys => simp [scan,stamp,scanSteps,comparisons,inspect_eq,ih]

private theorem scan_bound {cap : ℕ} (xs : List (Input k cap)) :
    scanSteps xs + 2*(xs.head?.map (fun p => p.1.length)).getD 0 ≤
      8*xs.length + 5*(xs.map (fun p => p.1.length)).sum := by
  induction xs with
  | nil => simp [scanSteps]
  | cons x xs ih =>
    cases xs with
    | nil => simp [scanSteps]; omega
    | cons y ys =>
      have h := comparisons_le (orderKey x) (orderKey y)
      have hlen : (orderKey x).length = x.1.length + 1 := by simp [orderKey]
      rw [hlen] at h
      simp only [scanSteps,List.head?_cons, Option.map_some,Option.getD_some,List.length_cons,List.map_cons,
        List.sum_cons] at ⊢
      simp only [List.head?_cons,Option.map_some,Option.getD_some,List.length_cons,List.map_cons,List.sum_cons] at ih
      omega

/-- Per-depth work for enumerating vertices and child entries, collecting children
by parent, sorting tuples, numbering adjacent keys and creating the output writers.
Integer array accesses and list-cell operations use the unit-cost word-RAM model. -/
private def levelSteps (xs : List (Item k)) (below : List (Hit k)) :=
  let rows := rowsAt xs below
  12 * xs.length + 14 * below.length + 5 + Radix.tupleSteps rows + scanSteps (Radix.sortTuples rows)

private theorem level_bound (xs : List (Item k)) (below : List (Hit k)) (hc : Correct (nextFrom 0 xs) below) (nonempty : xs ≠ []) :
    levelSteps xs below ≤ (11*k+116)*xs.length + 64*(nextFrom 0 xs).length + 28 := by
  let rows := rowsAt xs below
  have tuple := Radix.tupleSteps_bound rows
  have scan := scan_bound (Radix.sortTuples rows)
  have perm := (Radix.sortTuples_spec rows).1
  have lens := (perm.map (fun p => p.1.length)).sum_eq
  have er := perm.length_eq
  have hr : rows.length = xs.length := by simp [rows,rowsAt]
  have hm : (rows.map (fun p => p.1.length)).sum = xs.length + (nextFrom 0 xs).length := row_mass xs below hc
  have hb := hc.perm.length_eq
  simp only [List.length_map] at hb
  change 12*xs.length + 14*below.length + 5 + Radix.tupleSteps rows + scanSteps (Radix.sortTuples rows) ≤ _
  have pos := List.length_pos_iff.mpr nonempty
  have hk : 11*k ≤ 11*k*xs.length := Nat.le_mul_of_pos_right _ pos
  rw [lens,er,hr,hm] at scan
  rw [hr,hm] at tuple
  rw [Nat.add_mul]
  omega

private def forestSteps : List (Item k) → ℕ
  | [] => 0
  | x::xs =>
    let ys := nextFrom 0 (x::xs)
    levelSteps (x::xs) (number ys) + forestSteps ys
termination_by xs => weight xs
decreasing_by have := weight_conservation (x::xs) 0; simp only [List.length_cons] at this; omega

private theorem forest_bound (xs : List (Item k)) :
    forestSteps xs + 64*xs.length ≤ (11*k+208)*weight xs := by
  cases xs with
  | nil => simp [forestSteps,weight]
  | cons x xs =>
    let cur := x::xs
    let ys := nextFrom 0 cur
    have h := forest_bound ys
    have hl := level_bound cur (number ys) (number_correct ys) (List.cons_ne_nil _ _)
    change levelSteps cur (number ys) ≤ (11*k+116)*cur.length + 64*ys.length + 28 at hl
    have hw : weight ys + cur.length = weight cur := weight_conservation cur 0
    have pos : 0 < cur.length := Nat.zero_lt_succ _
    rw [forestSteps]
    change levelSteps cur (number ys) + forestSteps ys + 64*cur.length ≤ (11*k+208)*weight cur
    rw [← hw,Nat.mul_add]
    simp only [Nat.add_mul] at *
    omega
termination_by weight xs
decreasing_by have := weight_conservation (x::xs) 0; simp only [List.length_cons] at this; omega

/-- Enumerate the children once, recurse on their joint level, then return both
the parent ranks and the counted work. The digit columns and sorted rows are
shared between the output and the counter. -/
private def counted : List (Item k) → List (Hit k) × ℕ
  | [] => ([],0)
  | x::xs =>
    let cur := x::xs
    let (below,lowerSteps) := counted (nextFrom 0 cur)
    let (sorted,sortSteps) := Radix.sortTuplesWithSteps (rowsAt cur below)
    let (parents,rankSteps) := scan 0 sorted
    (parents.map makeHit,12*cur.length + 14*below.length + 5 + sortSteps + rankSteps + lowerSteps)
termination_by xs => weight xs
decreasing_by have := weight_conservation (x::xs) 0; simp only [List.length_cons] at this; omega

private theorem counted_spec (xs : List (Item k)) : counted xs = (number xs,forestSteps xs) := by
  cases xs with
  | nil => simp [counted,number,forestSteps]
  | cons x xs =>
    rw [counted,number,forestSteps,counted_spec (nextFrom 0 (x::xs))]
    simp only [scan_spec]
    rfl
termination_by weight xs
decreasing_by have := weight_conservation (x::xs) 0; simp only [List.length_cons] at this; omega

/-- Produce the canonical word and count the work on the same run. The final
traversal charges one step per written token and a further step per token for
traversal and reading the output. -/
def canonicalWordWithSteps (t : RTree k) : List ℕ × ℕ :=
  let (roots,n) := counted [(t,0)]
  let w := match roots with | [] => [] | h::_ => h.emit []
  (w,n+2*w.length)

theorem canonicalWordWithSteps_correct (t : RTree k) :
    (canonicalWordWithSteps t).1 = canonString t := by
  simpa [canonicalWordWithSteps,counted_spec,canonicalWord] using canonicalWord_eq t

def ahuSteps (t : RTree k) : ℕ := (canonicalWordWithSteps t).2

theorem ahuSteps_linear (t : RTree k) : ahuSteps t ≤ (11*k+214)*size t := by
  have h := forest_bound [(t,0)]
  simp only [weight,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero] at h
  have he : ahuSteps t = forestSteps [(t,0)] + 2*(canonicalWord t).length := by
    simp [ahuSteps,canonicalWordWithSteps,counted_spec,canonicalWord]
  rw [he,canonicalWord_eq,canonString_length]
  simp only [Nat.add_mul] at *
  omega

end AHU
end ChemPaperLib.Structure.TreeIsomorphism
