module

public import FormalChem.Structure.CanonicalLabelling
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph

/-! # Colour refinement on graphs and trees

We use the graph-independent round colours of `CanonicalLabelling.refine`. A histogram
records the colours themselves with multiplicity. At the common round given by the graph
order, the partition has stabilized and the colours include the neighbour data from the
preceding stable partition.

For trees, grow an isomorphism between connected induced subgraphs one vertex at a time.
Neighbour multiplicities supply a fresh vertex of the right colour. Acyclicity forces
each fresh vertex to have exactly one attachment to the old connected subgraph.

## Physical Scope
- Quantities use the units and types declared by this module.
- Positivity and regularity hypotheses mark its admissible regime.
- Equations follow the stated coordinates and constitutive conventions.
- Results cover the finite or asymptotic regime in their hypotheses.
- Behavior outside those hypotheses is not inferred by these results.
-/

@[expose] public section

namespace FormalChem.Structure.ColourRefinement

open CanonicalLabelling Finset SimpleGraph

variable {V W : Type*} [Fintype V] [Fintype W]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
variable {H : SimpleGraph W} [DecidableRel H.Adj]

/-- The new color determines the previous one. -/
theorem refinement_projects (k : ℕ) {u v : V}
    (h : refine G (k + 1) u = refine G (k + 1) v) : refine G k u = refine G k v :=
  colorPartition_succ_le G k h

/-- Criterion for an increase in the class count. -/
theorem classes_increase_iff (k : ℕ) :
    numClasses G k < numClasses G (k + 1) ↔
      colorPartition G (k + 1) ≠ colorPartition G k := by
  rw [ne_eq, ← numClasses_eq_iff, lt_iff_le_and_ne]
  exact ⟨fun h => Ne.symm h.2, fun h => ⟨numClasses_monotone G (Nat.le_succ k), Ne.symm h⟩⟩

/-- The truncated bound also covers the empty graph. -/
theorem stable_by_order_sub_one (m : ℕ) (hm : Fintype.card V - 1 ≤ m) :
    colorPartition G m = colorPartition G (Fintype.card V - 1) := by
  cases isEmpty_or_nonempty V with
  | inl hempty => ext u; exact isEmptyElim u
  | inr hV =>
    obtain ⟨k, hk, hs⟩ := exists_stable_round G
    exact (hs m (by omega)).trans (hs _ (by omega)).symm

/-- Equality of neighbour multisets gives equality of the multiplicity of every colour. -/
theorem stable_equitable {k : ℕ} (hs : colorPartition G (k + 1) = colorPartition G k)
    {u v : V} (huv : refine G k u = refine G k v) :
    (G.neighborFinset u).val.map (refine G k) = (G.neighborFinset v).val.map (refine G k) := by
  have h : refine G (k + 1) u = refine G (k + 1) v :=
    (le_of_eq hs.symm : colorPartition G k ≤ colorPartition G (k + 1)) huv
  exact congrArg Prod.snd h

open scoped Classical in
/-- At the stabilization bound, vertices in the same class have the same number
of neighbours of each given colour. -/
theorem stable_neighbour_counts (u v : V)
    (huv : refine G (Fintype.card V - 1) u = refine G (Fintype.card V - 1) v)
    (colour : Color (Fintype.card V - 1)) :
    ((G.neighborFinset u).filter (fun z => colour = refine G (Fintype.card V - 1) z)).card =
    ((G.neighborFinset v).filter (fun z => colour = refine G (Fintype.card V - 1) z)).card := by
  have hs := stable_by_order_sub_one G (Fintype.card V - 1 + 1) (Nat.le_succ _)
  simpa only [Multiset.count_map, ← Finset.filter_val, ← Finset.card_def] using
    congrArg (Multiset.count colour) (stable_equitable G hs huv)

/-- The finite multiset of all round colours, including repetitions. -/
def histogram (k : ℕ) : Multiset (Color k) := univ.val.map (refine G k)

/-- Graph order synchronizes the round indices across vertex types. -/
def stableHistogram : (k : ℕ) × Multiset (Color k) := ⟨Fintype.card V, histogram G _⟩

/-- Isomorphisms preserve colors. -/
theorem colours_iso (e : G ≃g H) (k : ℕ) (v : V) :
    refine H k (e v) = refine G k v := refine_iso e k v

/-- Isomorphisms preserve color histograms. -/
theorem histogram_iso (e : G ≃g H) (k : ℕ) : histogram H k = histogram G k := by
  unfold histogram
  rw [← Finset.map_univ_equiv e.toEquiv, Finset.map_val, Multiset.map_map]
  exact Multiset.map_congr rfl fun v _ => refine_iso e k v

/-- Isomorphisms preserve the stable histogram. -/
theorem stableHistogram_iso (e : G ≃g H) : stableHistogram H = stableHistogram G := by
  unfold stableHistogram
  rw [← Fintype.card_congr e.toEquiv, histogram_iso G e]

omit [Fintype V] in
private theorem singleton_connected (K : SimpleGraph V) (a : V) :
    (K.induce ({a} : Set V)).Connected := .of_subsingleton

omit [Fintype V] in
private theorem insert_connected (K : SimpleGraph V) [DecidableEq V] {s : Finset V}
    (hs : (K.induce (s : Set V)).Connected) {a x : V} (ha : a ∈ s) (hax : K.Adj a x) :
    (K.induce (↑(insert x s) : Set V)).Connected := by
  rw [Finset.coe_insert]
  simpa only [Set.singleton_union] using connected_induce_union
    (singleton_connected K x).preconnected hs.preconnected (Set.mem_singleton x) ha hax.symm

omit [Fintype V] in
/-- An outside vertex has at most one neighbour in a connected part of a forest. -/
private theorem attachment_unique {K : SimpleGraph V} (ht : K.IsAcyclic) {s : Finset V}
    (hs : (K.induce (s : Set V)).Connected) {x a b : V} (hx : x ∉ s)
    (ha : a ∈ s) (hb : b ∈ s) (hxa : K.Adj x a) (hxb : K.Adj x b) : a = b := by
  obtain ⟨p, hp⟩ := hs.exists_isPath ⟨a, ha⟩ ⟨b, hb⟩
  let i := (Embedding.induce (G := K) (s : Set V)).toHom
  have hpath : (p.map i).IsPath := hp.map Subtype.val_injective
  have hxout : x ∉ (p.map i).support := by
    rw [Walk.support_map]
    rintro hh
    obtain ⟨v, _, hv⟩ := List.mem_map.mp hh
    exact hx (hv ▸ v.property)
  have hlong := (Walk.cons_isPath_iff hxa (p.map i)).2 ⟨hpath, hxout⟩
  have he := ht.eq_snd_of_adj_start hlong hxb (Walk.end_mem_support _)
  exact ((p.map i).snd_cons hxa).symm.trans he.symm

private structure MatchOn {C : Type} (K : SimpleGraph V) (L : SimpleGraph W)
    (c : V → C) (d : W → C) (s : Finset V) (f : V → W) [DecidableEq W] : Prop where
  source_conn : (K.induce (s : Set V)).Connected
  target_conn : (L.induce (↑(s.image f) : Set W)).Connected
  inj : Set.InjOn f (s : Set V)
  adj : ∀ a ∈ s, ∀ b ∈ s, K.Adj a b ↔ L.Adj (f a) (f b)
  colour : ∀ a ∈ s, c a = d (f a)

private theorem fresh_neighbour {C : Type} [DecidableEq W] (c : V → C) (d : W → C)
    {s : Finset V} {f : V → W} (p : MatchOn G H c d s f)
    {a x : V} (ha : a ∈ s) (hx : x ∉ s) (hax : G.Adj a x)
    (hm : (G.neighborFinset a).val.map c = (H.neighborFinset (f a)).val.map d) :
    ∃ y ∉ s.image f, H.Adj (f a) y ∧ c x = d y := by
  classical
  let A := (G.neighborFinset a).filter (fun z => c x = c z)
  let B := (H.neighborFinset (f a)).filter (fun z => c x = d z)
  have hcard : A.card = B.card := by
    simpa only [Multiset.count_map, ← Finset.filter_val, ← Finset.card_def, A, B] using
      congrArg (Multiset.count (c x)) hm
  by_contra! h
  have hsub : B ⊆ (A ∩ s).image f := by
    intro y hy
    obtain ⟨hay, hcy⟩ := mem_filter.mp hy
    have hyin : y ∈ s.image f := by
      by_contra hno
      exact h y hno (by simpa using hay) hcy
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hyin
    apply mem_image_of_mem
    have hab := (p.adj a ha b hb).mpr (by simpa using hay)
    exact mem_inter.mpr ⟨mem_filter.mpr ⟨by simpa using hab, hcy.trans (p.colour b hb).symm⟩, hb⟩
  have hlt : A ∩ s ⊂ A := Finset.ssubset_iff_of_subset inter_subset_left |>.2
    ⟨x, mem_filter.mpr ⟨by simpa using hax, rfl⟩, fun hxs => hx (mem_inter.mp hxs).2⟩
  exact (card_lt_card hlt).not_ge (hcard ▸ (card_le_card hsub).trans card_image_le)

omit [Fintype V] [Fintype W] [DecidableRel G.Adj] [DecidableRel H.Adj] in
private theorem extend_match {C : Type} [DecidableEq V] [DecidableEq W]
    (c : V → C) (d : W → C) {s : Finset V} {f : V → W} (p : MatchOn G H c d s f)
    (hG : G.IsAcyclic) (hH : H.IsAcyclic) {a x : V} {y : W}
    (ha : a ∈ s) (hx : x ∉ s) (hy : y ∉ s.image f)
    (hax : G.Adj a x) (hay : H.Adj (f a) y) (hxy : c x = d y) :
    ∃ g, MatchOn G H c d (insert x s) g := by
  let g (z : V) := if z = x then y else f z
  have gx : g x = y := by simp [g]
  have gold {b : V} (hb : b ∈ s) : g b = f b := by simp [g, ne_of_mem_of_not_mem hb hx]
  have fresh {b : V} (hb : b ∈ s) : y ≠ f b := fun he => hy (he ▸ mem_image_of_mem f hb)
  have img : (insert x s).image g = insert y (s.image f) := by
    rw [image_insert, gx, image_congr (g := f) (fun b hb => gold hb)]
  have hfa : f a ∈ s.image f := mem_image_of_mem f ha
  have cross {b : V} (hb : b ∈ s) : G.Adj x b ↔ H.Adj y (f b) := by
    constructor
    · intro hadj
      have he := attachment_unique hG p.source_conn hx hb ha hadj hax.symm
      simpa only [he] using hay.symm
    · intro hadj
      have he := attachment_unique hH p.target_conn hy (mem_image_of_mem f hb) hfa hadj hay.symm
      have hba : b = a := p.inj hb ha he
      simpa only [hba] using hax.symm
  refine ⟨g, insert_connected G p.source_conn ha hax, ?_, ?_, ?_, ?_⟩
  · rw [img]
    exact insert_connected H p.target_conn hfa hay
  · intro b hb z hz he
    rcases mem_insert.mp hb with hbx | hbs <;> rcases mem_insert.mp hz with hzx | hzs
    · exact hbx.trans hzx.symm
    · subst b
      exact False.elim (fresh hzs (gx.symm.trans (he.trans (gold hzs))))
    · subst z
      exact False.elim (fresh hbs (gx.symm.trans (he.symm.trans (gold hbs))))
    · exact p.inj hbs hzs ((gold hbs).symm.trans (he.trans (gold hzs)))
  · intro b hb z hz
    rcases mem_insert.mp hb with hbx | hbs <;> rcases mem_insert.mp hz with hzx | hzs
    · simp [hbx, hzx]
    · rw [hbx, gx, gold hzs]
      exact cross hzs
    · rw [hzx, G.adj_comm b x, H.adj_comm (g b) (g x), gx, gold hbs]
      exact cross hbs
    · simpa only [gold hbs, gold hzs] using p.adj b hbs z hzs
  · intro b hb
    rcases mem_insert.mp hb with rfl | hb
    · simpa only [gx] using hxy
    · simpa only [gold hb] using p.colour b hb

/-- Extend a connected partial match until it covers the entire source tree. -/
private theorem complete_match {C : Type} [DecidableEq W]
    (c : V → C) (d : W → C) (hG : G.IsTree) (hH : H.IsTree)
    (balance : ∀ a b, c a = d b →
      (G.neighborFinset a).val.map c = (H.neighborFinset b).val.map d)
    (s : Finset V) (f : V → W) (p : MatchOn G H c d s f) :
    ∃ g, MatchOn G H c d univ g := by
  classical
  by_cases hfull : s = univ
  · exact ⟨f, hfull ▸ p⟩
  obtain ⟨v, hv⟩ := Classical.not_forall.mp (Finset.eq_univ_iff_forall.not.mp hfull)
  obtain ⟨⟨r, hr⟩⟩ := p.source_conn.nonempty
  obtain ⟨w⟩ := hG.connected.preconnected r v
  obtain ⟨edge, _, ha, hx⟩ := w.exists_boundary_dart (s : Set V) hr hv
  obtain ⟨y, hy, hay, hxy⟩ := fresh_neighbour G c d p ha hx edge.adj
    (balance _ _ (p.colour _ ha))
  obtain ⟨g, pg⟩ := extend_match G c d p hG.isAcyclic hH.isAcyclic ha hx hy edge.adj hay hxy
  exact complete_match c d hG hH balance _ g pg
termination_by Fintype.card V - s.card
decreasing_by
  classical
  have hlt := s.card_lt_iff_ne_univ.mpr hfull
  rw [Finset.card_insert_of_notMem hx]
  omega

private theorem mem_histogram (k : ℕ) (v : V) : refine G k v ∈ histogram G k :=
  Multiset.mem_map.mpr ⟨v, mem_univ v, rfl⟩

/-- The last refinement records the common transition from a stable colour to its
neighbour multiset, even when the two graphs have different vertex types. -/
private theorem trees_iso_at_round (hG : G.IsTree) (hH : H.IsTree) (k : ℕ)
    (hs : colorPartition G (k + 1) = colorPartition G k)
    (hh : histogram G (k + 1) = histogram H (k + 1)) : Nonempty (G ≃g H) := by
  classical
  have sameOrder : Fintype.card V = Fintype.card W := by
    simpa [histogram] using congrArg Multiset.card hh
  have balance (a : V) (b : W) (hab : refine G k a = refine H k b) :
      (G.neighborFinset a).val.map (refine G k) = (H.neighborFinset b).val.map (refine H k) := by
    have hb := mem_histogram H (k + 1) b
    rw [← hh] at hb
    obtain ⟨z, _, hz⟩ := Multiset.mem_map.mp hb
    have he : refine G (k + 1) z = refine H (k + 1) b := hz
    exact (stable_equitable G hs (hab.trans (congrArg Prod.fst he).symm)).trans (congrArg Prod.snd
      he)
  obtain ⟨a⟩ := hG.connected.nonempty
  have ha := mem_histogram G (k + 1) a
  rw [hh] at ha
  obtain ⟨b, _, hb⟩ := Multiset.mem_map.mp ha
  have he : refine H (k + 1) b = refine G (k + 1) a := hb
  have seed : MatchOn G H (refine G k) (refine H k) {a} (fun _ => b) := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [Finset.coe_singleton]
      exact singleton_connected G a
    · rw [Finset.image_singleton, Finset.coe_singleton]
      exact singleton_connected H b
    · simp
    · simp
    · intro z hz
      obtain rfl := mem_singleton.mp hz
      exact (congrArg Prod.fst he).symm
  obtain ⟨g, pg⟩ := complete_match G _ _ hG hH balance _ _ seed
  have bij := (Fintype.bijective_iff_injective_and_card g).mpr ⟨fun _ _ => pg.inj (mem_univ _)
    (mem_univ _), sameOrder⟩
  exact ⟨{ toEquiv := Equiv.ofBijective g bij
           map_rel_iff' := (pg.adj _ (mem_univ _) _ (mem_univ _)).symm }⟩

/-- The stable histogram determines a tree up to isomorphism. -/
theorem trees_iso_of_stableHistogram_eq (hG : G.IsTree) (hH : H.IsTree)
    (hh : stableHistogram G = stableHistogram H) : Nonempty (G ≃g H) := by
  have ho : Fintype.card V = Fintype.card W := congrArg Sigma.fst hh
  have hn := Fintype.card_pos_iff.mpr hG.connected.nonempty
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  unfold stableHistogram at hh
  rw [← ho, hk] at hh
  apply trees_iso_at_round G hG hH k _ (eq_of_heq (Sigma.mk.inj hh).2)
  simpa [hk] using stable_by_order_sub_one G (k + 1) (by omega)

/-- Two complete graphs on the consecutive blocks of three vertices. -/
def twoTriangles : SimpleGraph (Fin 6) where
  Adj x y := x ≠ y ∧ x.val / 3 = y.val / 3
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance : DecidableRel twoTriangles.Adj := fun _ _ => inferInstanceAs (Decidable (_ ≠ _ ∧ _ = _))

/-- Regularity of the six-cycle. -/
theorem cycleSix_regular : (cycleGraph 6).IsRegularOfDegree 2 :=
  fun _ => cycleGraph_degree_three_le (n := 3)

/-- Regularity of two disjoint triangles. -/
theorem twoTriangles_regular : twoTriangles.IsRegularOfDegree 2 := by
  intro v
  rw [SimpleGraph.degree, neighborFinset_eq_filter]
  revert v
  decide

private def regularColour (d : ℕ) : (k : ℕ) → Color k
  | 0 => ()
  | k + 1 => (regularColour d k, Multiset.replicate d (regularColour d k))

private theorem regular_colour {d : ℕ} (hr : G.IsRegularOfDegree d) (k : ℕ) (v : V) :
    refine G k v = regularColour d k := by
  induction k generalizing v with
  | zero => rfl
  | succ k ih =>
    have h : refine G k = fun _ => regularColour d k := funext ih
    apply Prod.ext (ih v)
    change (G.neighborFinset v).val.map _ = _
    rw [h, Multiset.map_const', ← card_def, card_neighborFinset_eq_degree, hr.degree_eq]
    rfl

/-- In both graphs every vertex has exactly the same colour, round by round. -/
theorem cycleSix_twoTriangles_colours (k : ℕ) (v w : Fin 6) :
    refine (cycleGraph 6) k v = refine twoTriangles k w :=
  (regular_colour _ cycleSix_regular k v).trans (regular_colour _ twoTriangles_regular k w).symm

/-- The example graphs stabilize at the initial round. -/
theorem cycleSix_twoTriangles_stable_zero (k : ℕ) :
    colorPartition (cycleGraph 6) k = colorPartition (cycleGraph 6) 0 ∧
    colorPartition twoTriangles k = colorPartition twoTriangles 0 := by
  constructor <;> apply Setoid.ext <;> intro v w
  · exact ⟨fun _ => rfl, fun _ => regular_same_color _ cycleSix_regular k v w⟩
  · exact ⟨fun _ => rfl, fun _ => regular_same_color _ twoTriangles_regular k v w⟩

/-- The example graphs have identical histograms. -/
theorem cycleSix_twoTriangles_histogram :
    stableHistogram (cycleGraph 6) = stableHistogram twoTriangles := by
  have h (k : ℕ) : histogram (cycleGraph 6) k = histogram twoTriangles k :=
    Multiset.map_congr rfl fun v _ => cycleSix_twoTriangles_colours k v v
  exact congrArg (Sigma.mk (β := fun k => Multiset (Color k)) _) (h _)

/-- The six-cycle is not isomorphic to two disjoint triangles. -/
theorem cycleSix_twoTriangles_not_iso : ¬ Nonempty (cycleGraph 6 ≃g twoTriangles) := by
  rintro ⟨e⟩
  have noTriangle : ¬ ∃ a b c, (cycleGraph 6).Adj a b ∧
      (cycleGraph 6).Adj b c ∧ (cycleGraph 6).Adj c a := by decide
  apply noTriangle
  exact ⟨e.symm 0, e.symm 1, e.symm 2, e.symm.map_rel_iff.mpr (by decide),
    e.symm.map_rel_iff.mpr (by decide), e.symm.map_rel_iff.mpr (by decide)⟩

end FormalChem.Structure.ColourRefinement
