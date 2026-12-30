module

public import Chemlib.Structure.DegreeSequences
public import Mathlib.Combinatorics.SimpleGraph.Star
public import Mathlib.Combinatorics.SimpleGraph.Sum
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Tactic.NormNum.RealSqrt

/-! # Randić connectivity index

Each undirected edge contributes the inverse geometric mean of its endpoint degrees.
The deficit from half the number of nonisolated vertices is an exact sum of squares.
For trees, each leaf accounts for a definite part of this deficit.

Reference: M. Randić, “On Characterization of Molecular Branching”, JACS 97 (1975),
6609–6615.

## Physical Scope
- Quantities use the units and types declared by this module.
- Positivity and regularity hypotheses mark its admissible regime.
- Equations follow the stated coordinates and constitutive conventions.
- Results cover the finite or asymptotic regime in their hypotheses.
- Behavior outside those hypotheses is not inferred by these results.
-/

@[expose] public section

namespace FormalChem.Structure.ConnectivityIndex

open Finset SimpleGraph
open Chemlib.Structure.DegreeSequences (degreeSequence)

noncomputable section

variable {V W : Type*} [Fintype V] [Fintype W]

open scoped Classical in
/-- Randić weight of an unordered pair, evaluated on edges in the index. -/
def edgeWeight (G : SimpleGraph V) : Sym2 V → ℝ :=
  Sym2.lift ⟨fun u v => 1 / Real.sqrt ((degreeSequence G u : ℝ) * degreeSequence G v),
    fun _ _ => by dsimp; rw [mul_comm]⟩

open scoped Classical in
/-- The Randić index counts each edge once. -/
def randicIndex (G : SimpleGraph V) : ℝ := ∑ e ∈ G.edgeFinset, edgeWeight G e

/-- Nonnegativity of the Randić index. -/
theorem randicIndex_nonneg (G : SimpleGraph V) : 0 ≤ randicIndex G :=
  by
    apply sum_nonneg
    rintro ⟨u,v⟩ _
    dsimp [edgeWeight]
    positivity

open scoped Classical in
private def potential (G : SimpleGraph V) (v : V) : ℝ := (Real.sqrt (degreeSequence G v))⁻¹

private theorem weight_pair (G : SimpleGraph V) (u v : V) :
    edgeWeight G s(u,v) = potential G u * potential G v := by
  simp [edgeWeight, potential, Real.sqrt_mul (Nat.cast_nonneg _), one_div, mul_comm]

private def ends (f : V → ℝ) : Sym2 V → ℝ :=
  Sym2.lift ⟨fun u v => f u + f v, fun _ _ => add_comm ..⟩

open scoped Classical in
/-- Sum endpoint charges by collecting the darts with a given initial vertex. -/
private theorem sum_ends (G : SimpleGraph V) (f : V → ℝ) :
    ∑ e ∈ G.edgeFinset, ends f e = ∑ v, (degreeSequence G v : ℝ) * f v := by
  let g (d : G.Dart) := f d.fst
  calc
    _ = ∑ e ∈ G.edgeFinset, ∑ d ∈ univ.filter (fun d : G.Dart => d.edge = e), g d := by
      apply sum_congr rfl
      rintro ⟨u,v⟩ he
      let d : G.Dart := ⟨(u,v), mem_edgeFinset.mp he⟩
      change ends f d.edge = ∑ a ∈ univ.filter (fun a : G.Dart => a.edge = d.edge), g a
      rw [d.edge_fiber, sum_pair d.symm_ne.symm]
      rfl
    _ = ∑ d, g d := sum_fiberwise_of_maps_to (fun d _ => mem_edgeFinset.mpr d.edge_mem) _
    _ = ∑ v, ∑ d ∈ univ.filter (fun d : G.Dart => d.fst = v), g d :=
      (sum_fiberwise_of_maps_to (fun _ _ => mem_univ _) _).symm
    _ = _ := by
      apply sum_congr rfl
      intro v _
      rw [sum_congr rfl (fun d hd => congrArg f (mem_filter.mp hd).2)]
      rw [sum_const, G.dart_fst_fiber_card_eq_degree, nsmul_eq_mul]
      rfl

private def defect (G : SimpleGraph V) : Sym2 V → ℝ :=
  Sym2.lift ⟨fun u v => (potential G u - potential G v)^2 / 2,
    fun u v => by ring⟩

private theorem defect_nonneg (G : SimpleGraph V) (e : Sym2 V) : 0 ≤ defect G e := by
  obtain ⟨u,v⟩ := e
  dsimp [defect]
  positivity

open scoped Classical in
/-- Number of vertices incident to an edge. -/
def activeCount (G : SimpleGraph V) := (univ.filter fun v => 0 < degreeSequence G v).card

open scoped Classical in
private theorem balance (G : SimpleGraph V) :
    randicIndex G + ∑ e ∈ G.edgeFinset, defect G e = activeCount G / (2 : ℝ) := by
  rw [randicIndex, ← sum_add_distrib]
  calc
    _ = ∑ e ∈ G.edgeFinset, ends (fun v => (potential G v)^2 / 2) e := by
      apply sum_congr rfl
      rintro ⟨u,v⟩ _
      rw [weight_pair]
      dsimp [ends, defect]
      ring
    _ = _ := by
      rw [sum_ends, activeCount, ← sum_boole, sum_div]
      apply sum_congr rfl
      intro v _
      by_cases h : degreeSequence G v = 0
      · simp [h]
      · have hp : 0 < degreeSequence G v := Nat.pos_of_ne_zero h
        simp [hp, potential, inv_pow, Real.sq_sqrt, ← mul_div_assoc, h]

open scoped Classical in
/-- Upper bound using nonisolated vertices. -/
theorem randicIndex_le_active (G : SimpleGraph V) :
    randicIndex G ≤ activeCount G / (2 : ℝ) := by
  linarith [balance G, sum_nonneg (fun e (_ : e ∈ G.edgeFinset) => defect_nonneg G e)]

/-- Half the vertex count bounds the index. -/
theorem randicIndex_le_half (G : SimpleGraph V) :
    randicIndex G ≤ Fintype.card V / (2 : ℝ) := by
  apply (randicIndex_le_active G).trans
  gcongr
  exact card_le_univ _

open scoped Classical in
private theorem potential_inj (G : SimpleGraph V) (u v : V) :
    potential G u = potential G v ↔ degreeSequence G u = degreeSequence G v := by
  simp [potential, Real.sqrt_inj (Nat.cast_nonneg _) (Nat.cast_nonneg _)]

open scoped Classical in
/-- Componentwise regularity is expressed by equal degrees at reachable vertices. -/
theorem randicIndex_eq_active_iff (G : SimpleGraph V) :
    randicIndex G = activeCount G / (2 : ℝ) ↔
      ∀ u v, G.Reachable u v → degreeSequence G u = degreeSequence G v := by
  have hb := balance G
  constructor
  · intro h u v hr
    have hz : ∑ e ∈ G.edgeFinset, defect G e = 0 := by linarith
    have hall := (sum_eq_zero_iff_of_nonneg fun e (_ : e ∈ G.edgeFinset) =>
      defect_nonneg G e).mp hz
    obtain ⟨p⟩ := hr
    induction p with
    | nil => rfl
    | @cons u w v ha _ ih =>
      apply Eq.trans _ ih
      apply (potential_inj G u w).mp
      have hd := hall s(u,w) (mem_edgeFinset.mpr ha)
      change (potential G u - potential G w)^2 / 2 = 0 at hd
      nlinarith [sq_nonneg (potential G u - potential G w)]
  · intro h
    have hz : ∑ e ∈ G.edgeFinset, defect G e = 0 := by
      apply sum_eq_zero
      rintro ⟨u,v⟩ he
      have ha : G.Adj u v := mem_edgeFinset.mp he
      have hh := (potential_inj G u v).mpr (h u v ha.reachable)
      simp [defect, hh]
    linarith

open scoped Classical in
/-- Equality criterion for the vertex bound. -/
theorem randicIndex_eq_half_iff (G : SimpleGraph V) :
    randicIndex G = Fintype.card V / (2 : ℝ) ↔
      (∀ v, 0 < degreeSequence G v) ∧
      ∀ u v, G.Reachable u v → degreeSequence G u = degreeSequence G v := by
  have hc : activeCount G ≤ Fintype.card V := card_le_univ _
  have he : activeCount G = Fintype.card V ↔ ∀ v, 0 < degreeSequence G v := by
    change _ = (univ : Finset V).card ↔ _
    simp only [activeCount, card_filter_eq_iff, mem_univ, true_implies]
  constructor
  · intro h
    have ha := randicIndex_le_active G
    have hl : (activeCount G : ℝ) ≤ Fintype.card V := by exact_mod_cast hc
    have hh : activeCount G = Fintype.card V := by
      exact_mod_cast (show (activeCount G : ℝ) = Fintype.card V by linarith)
    exact ⟨he.mp hh, (randicIndex_eq_active_iff G).mp (by rwa [hh])⟩
  · rintro ⟨hp, hr⟩
    rw [(randicIndex_eq_active_iff G).mpr hr, he.mpr hp]

open scoped Classical in
private theorem sum_edges (G : SimpleGraph V) :
    randicIndex G = ∑ e : G.edgeSet, edgeWeight G e :=
  sum_subtype _ (fun _ => mem_edgeFinset) _

open scoped Classical in
/-- Invariance under graph isomorphism. -/
theorem randicIndex_iso {G : SimpleGraph V} {H : SimpleGraph W} (i : G ≃g H) :
    randicIndex G = randicIndex H := by
  rw [sum_edges, sum_edges]
  apply Fintype.sum_equiv i.mapEdgeSet
  rintro ⟨⟨u,v⟩, _⟩
  have hd (x : V) : degreeSequence G x = degreeSequence H (i x) := by
    simpa only [degreeSequence, ← card_neighborSet_eq_degree] using
      Fintype.card_congr (i.mapNeighborSet x)
  change edgeWeight G s(u,v) = edgeWeight H s(i u,i v)
  simp only [edgeWeight, Sym2.lift_mk, hd]

open scoped Classical in
/-- Decomposition over connected components. -/
theorem randicIndex_components (G : SimpleGraph V) :
    randicIndex G = ∑ c : G.ConnectedComponent, randicIndex c.toSimpleGraph := by
  simp_rw [sum_edges]
  rw [← Fintype.sum_sigma (fun z : Σ c : G.ConnectedComponent, c.toSimpleGraph.edgeSet =>
    edgeWeight z.1.toSimpleGraph z.2)]
  symm
  apply Fintype.sum_equiv G.edgeSetEquivSigmaConnectedComponent.symm
  rintro ⟨c, ⟨⟨u,v⟩, _⟩⟩
  have hd (x : c) : degreeSequence c.toSimpleGraph x = degreeSequence G x := by
    convert! degree_induce_of_neighborSet_subset (G := G) (s := c.supp) (v := x)
      (fun _ ha => c.mem_supp_of_adj_mem_supp x.property ha) using 1
    simp only [degreeSequence, ← ncard_neighborSet]
    rfl
  change edgeWeight c.toSimpleGraph s(u,v) = edgeWeight G s(↑u,↑v)
  simp only [edgeWeight, Sym2.lift_mk, hd]

open scoped Classical in
private theorem degree_inl (G : SimpleGraph V) (H : SimpleGraph W) (x : V) :
    degreeSequence (G ⊕g H) (.inl x) = degreeSequence G x := by
  simp only [degreeSequence, degree, neighborFinset_eq_filter, Finset.card_eq_sum_ones, sum_filter,
    Fintype.sum_sum_type]
  simp [SimpleGraph.sum_adj]

open scoped Classical in
private theorem degree_inr (G : SimpleGraph V) (H : SimpleGraph W) (x : W) :
    degreeSequence (G ⊕g H) (.inr x) = degreeSequence H x := by
  simp only [degreeSequence, degree, neighborFinset_eq_filter, Finset.card_eq_sum_ones, sum_filter,
    Fintype.sum_sum_type]
  simp [SimpleGraph.sum_adj]

open scoped Classical in
/-- Additivity under disjoint union. -/
theorem randicIndex_disjointUnion (G : SimpleGraph V) (H : SimpleGraph W) :
    randicIndex (G ⊕g H) = randicIndex G + randicIndex H := by
  let l : Sym2 V ↪ Sym2 (V ⊕ W) := (Function.Embedding.inl : V ↪ V ⊕ W).sym2Map
  let r : Sym2 W ↪ Sym2 (V ⊕ W) := (Function.Embedding.inr : W ↪ V ⊕ W).sym2Map
  have hm : (G ⊕g H).edgeFinset = G.edgeFinset.map l ∪ H.edgeFinset.map r := by
    ext ⟨u,v⟩
    cases u <;> cases v <;>
      simp [l, r, mem_map, Sym2.exists, SimpleGraph.sum_adj] <;> grind [adj_comm]
  have hd : Disjoint (G.edgeFinset.map l) (H.edgeFinset.map r) := by
    rw [Finset.disjoint_left]
    rintro _ ha hb
    obtain ⟨⟨a,b⟩, _, rfl⟩ := mem_map.mp ha
    obtain ⟨⟨c,d⟩, _, h⟩ := mem_map.mp hb
    change s(Sum.inr c, Sum.inr d) = s(Sum.inl a, Sum.inl b) at h
    simp at h
  rw [randicIndex, hm, sum_union hd, sum_map, sum_map]
  congr 1
  · apply sum_congr rfl
    rintro ⟨u,v⟩ _
    change edgeWeight _ s(Sum.inl u, Sum.inl v) = edgeWeight G s(u,v)
    simp only [edgeWeight, Sym2.lift_mk, degree_inl]
  · apply sum_congr rfl
    rintro ⟨u,v⟩ _
    change edgeWeight _ s(Sum.inr u, Sum.inr v) = edgeWeight H s(u,v)
    simp only [edgeWeight, Sym2.lift_mk, degree_inr]

omit [Fintype V] in
open scoped Classical in
private theorem closed_of_connected {G : SimpleGraph V} (hc : G.Connected)
    {P : V → Prop} {u : V} (hu : P u) (step : ∀ x y, G.Adj x y → P x → P y) (v : V) : P v := by
  have hr := (reachable_iff_reflTransGen _ _).mp (hc.preconnected u v)
  induction hr with
  | refl => exact hu
  | tail _ ha ih => exact step _ _ ha ih

open scoped Classical in
private theorem neighbor_of_leaf {G : SimpleGraph V} (hc : G.Connected) (hn : 3 ≤ Fintype.card V)
    {u v : V} (ha : G.Adj u v) (hu : degreeSequence G u = 1) : 2 ≤ degreeSequence G v := by
  by_contra! h
  have hp : 0 < degreeSequence G v := ha.degree_pos_right
  have hv : degreeSequence G v = 1 := by omega
  have unique {x y z : V} (hx : degreeSequence G x = 1) (hy : G.Adj x y) (hz : G.Adj x z) :
      y = z := (degree_eq_one_iff_existsUnique_adj.mp hx).unique hy hz
  have cover : ∀ x : V, x ∈ ({u,v} : Finset V) := closed_of_connected hc (u := u)
    (mem_insert_self ..) (by
      intro x y hxy hx
      rcases mem_insert.mp hx with rfl | hx
      · simp [unique hu hxy ha]
      · obtain rfl := mem_singleton.mp hx
        simp [unique hv hxy ha.symm])
  have hl := card_le_card (show (univ : Finset V) ⊆ {u,v} from fun x _ => cover x)
  simp only [card_univ] at hl
  have := Finset.card_le_two (a := u) (b := v)
  omega

open scoped Classical in
private def leafCount (G : SimpleGraph V) := (univ.filter fun x => degreeSequence G x = 1).card

open scoped Classical in
/-- The handshake identity records every degree above two as an additional leaf. -/
private theorem leaf_balance {G : SimpleGraph V} (ht : G.IsTree) [Nontrivial V] :
    leafCount G = 2 + ∑ v, (degreeSequence G v - 2) := by
  have hd (v : V) : degreeSequence G v + (if degreeSequence G v = 1 then 1 else 0) =
      2 + (degreeSequence G v - 2) := by
    have hp : 0 < degreeSequence G v := ht.preconnected.degree_pos_of_nontrivial v
    split <;> omega
  have h := sum_congr (s₁ := (univ : Finset V)) rfl (fun v _ => hd v)
  simp only [sum_add_distrib, sum_const, card_univ, smul_eq_mul, sum_boole,
    Chemlib.Structure.DegreeSequences.degreeSum_eq_twice_edges] at h
  have he := ht.card_edgeFinset
  unfold leafCount
  norm_cast at h
  omega

private def leafPenalty : ℝ := (1 - (Real.sqrt 2)⁻¹)^2 / 2

private theorem penalty_value : leafPenalty = 3/4 - Real.sqrt 2 / 2 := by
  have h : (Real.sqrt 2)⁻¹ = Real.sqrt 2 / 2 := by
    field_simp
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  unfold leafPenalty
  rw [h]
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

private theorem penalty_pos : 0 < leafPenalty := by
  rw [penalty_value]
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), sq_nonneg (Real.sqrt 2 - 3/2)]

open scoped Classical in
private def charge (G : SimpleGraph V) (v : V) := if degreeSequence G v = 1 then leafPenalty else 0

open scoped Classical in
private theorem total_charge (G : SimpleGraph V) :
    ∑ e ∈ G.edgeFinset, ends (charge G) e = leafCount G * leafPenalty := by
  rw [sum_ends, leafCount, ← nsmul_eq_mul, ← sum_const, sum_filter]
  apply sum_congr rfl
  intro v _
  by_cases h : degreeSequence G v = 1 <;> simp [charge, h]

open scoped Classical in
private theorem leaf_defect {G : SimpleGraph V} {u v : V}
    (hu : degreeSequence G u = 1) (hv : 2 ≤ degreeSequence G v) :
    leafPenalty ≤ defect G s(u,v) := by
  have hroot : Real.sqrt 2 ≤ Real.sqrt (degreeSequence G v) := Real.sqrt_le_sqrt (by exact_mod_cast
      hv)
  have hinv := inv_anti₀ (by positivity : 0 < Real.sqrt 2) hroot
  have hone : (Real.sqrt 2)⁻¹ ≤ 1 := (inv_le_one₀ (by positivity)).mpr (by norm_num)
  simp only [defect, Sym2.lift_mk, potential, hu, Nat.cast_one, Real.sqrt_one, inv_one, leafPenalty]
  gcongr

open scoped Classical in
private theorem charge_le_defect {G : SimpleGraph V} (hc : G.Connected) (hn : 3 ≤ Fintype.card V)
    (e : Sym2 V) (he : e ∈ G.edgeFinset) : ends (charge G) e ≤ defect G e := by
  obtain ⟨u,v⟩ := e
  have ha : G.Adj u v := mem_edgeFinset.mp he
  by_cases hu : degreeSequence G u = 1
  · have hv := neighbor_of_leaf hc hn ha hu
    simpa [ends, charge, hu, show degreeSequence G v ≠ 1 by omega] using leaf_defect hu hv
  by_cases hv : degreeSequence G v = 1
  · rw [show Quot.mk _ (u,v) = s(v,u) from Sym2.eq_swap]
    simpa [ends, charge, hu, hv] using leaf_defect hv (neighbor_of_leaf hc hn ha.symm hv)
  simpa [ends, charge, hu, hv] using defect_nonneg G s(u,v)

open scoped Classical in
private theorem tree_balance {G : SimpleGraph V} (ht : G.IsTree) [Nontrivial V] :
    randicIndex G + ∑ e ∈ G.edgeFinset, defect G e = Fintype.card V / (2 : ℝ) := by
  simpa [activeCount, show ∀ v, 0 < degreeSequence G v from fun v =>
    ht.preconnected.degree_pos_of_nontrivial v]
    using balance G

private theorem tree_leaf_bound {G : SimpleGraph V} (ht : G.IsTree) (hn : 3 ≤ Fintype.card V) :
    randicIndex G + leafCount G * leafPenalty ≤ Fintype.card V / (2 : ℝ) := by
  let _ : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  rw [← tree_balance ht, ← total_charge]
  exact add_le_add le_rfl (sum_le_sum (charge_le_defect ht.connected hn))

/-- Upper bound for the index of a tree. -/
theorem randicIndex_tree_upper {G : SimpleGraph V} (ht : G.IsTree) (hn : 3 ≤ Fintype.card V) :
    randicIndex G ≤ (Fintype.card V - 3 : ℝ) / 2 + Real.sqrt 2 := by
  let _ : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hl : 2 ≤ leafCount G := by rw [leaf_balance ht]; omega
  have hle := mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ leafCount G by exact_mod_cast hl)
    penalty_pos.le
  linarith [tree_leaf_bound ht hn, penalty_value]

open scoped Classical in
private theorem eq_upper_iff_degree {G : SimpleGraph V} (ht : G.IsTree) (hn : 3 ≤ Fintype.card V) :
    randicIndex G = (Fintype.card V - 3 : ℝ) / 2 + Real.sqrt 2 ↔
    ∀ v, degreeSequence G v ≤ 2 := by
  let _ : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  constructor
  · intro he v
    have hle : (leafCount G : ℝ) * leafPenalty ≤ 2 * leafPenalty := by
      linarith [tree_leaf_bound ht hn, penalty_value]
    have hh : leafCount G ≤ 2 := by exact_mod_cast (le_of_mul_le_mul_right hle penalty_pos)
    have hv : degreeSequence G v - 2 ≤ ∑ x, (degreeSequence G x - 2) :=
      single_le_sum (f := fun x => degreeSequence G x - 2) (fun _ _ => Nat.zero_le _) (mem_univ v)
    rw [leaf_balance ht] at hh
    omega
  · intro hd
    have hl : leafCount G = 2 := by simp [leaf_balance ht, fun v => Nat.sub_eq_zero_of_le (hd v)]
    have hpair (u v : V) (ha : G.Adj u v) :
        defect G s(u,v) = ends (charge G) s(u,v) := by
      have hu := hd u
      have hv := hd v
      have hup : 0 < degreeSequence G u := ha.degree_pos_left
      have hvp : 0 < degreeSequence G v := ha.degree_pos_right
      by_cases h : degreeSequence G u = 1
      · have := neighbor_of_leaf ht.connected hn ha h
        simp [defect, ends, potential, charge, h, show degreeSequence G v = 2 by omega, leafPenalty]
      have h₂ : degreeSequence G u = 2 := by omega
      rcases show degreeSequence G v = 1 ∨ degreeSequence G v = 2 by omega with h₁ | h₁
      · simp [defect, ends, potential, charge, h₂, h₁, leafPenalty]
        ring
      · simp [defect, ends, potential, charge, h₂, h₁]
    have hs : ∑ e ∈ G.edgeFinset, defect G e = leafCount G * leafPenalty := by
      rw [← total_charge]
      apply sum_congr rfl
      rintro ⟨u,v⟩ he
      exact hpair u v (mem_edgeFinset.mp he)
    have hb := tree_balance ht
    rw [hs, hl, Nat.cast_ofNat] at hb
    linarith [penalty_value]

open scoped Classical in
private theorem path_degree_le_two {n : ℕ} (i : Fin n) : degreeSequence (pathGraph n) i ≤ 2 := by
  let s := (pathGraph n).neighborFinset i
  have hs : s.image Fin.val ⊆ {i.val - 1, i.val + 1} := by
    intro j hj
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hj
    have ha := pathGraph_adj.mp (((pathGraph n).mem_neighborFinset i k).mp hk)
    simp only [mem_insert, mem_singleton]
    omega
  have hc := card_le_card hs
  rw [card_image_of_injective _ Fin.val_injective] at hc
  simpa only [s, degreeSequence, card_neighborFinset_eq_degree, ← ncard_neighborSet] using
    hc.trans Finset.card_le_two

/-- Index of a path. -/
theorem randicIndex_path {n : ℕ} (hn : 3 ≤ n) :
    randicIndex (pathGraph n) = (n - 3 : ℝ) / 2 + Real.sqrt 2 := by
  have ht : (pathGraph n).IsTree := isTree_pathGraph.mpr (by omega)
  simpa using (eq_upper_iff_degree ht (by simpa using hn)).mpr path_degree_le_two

open scoped Classical in
/-- In a tree of maximum degree two, the path joining two leaves exhausts the graph. -/
private theorem path_iso_of_degree {G : SimpleGraph V} (ht : G.IsTree) [Nontrivial V]
    (hd : ∀ v, degreeSequence G v ≤ 2) : Nonempty (G ≃g pathGraph (Fintype.card V)) := by
  obtain ⟨u,v,huv,hu,hv⟩ := ht.exists_ne_and_degree_eq_one
  obtain ⟨p,hp⟩ := ht.connected.exists_isPath u v
  have hn : ¬p.Nil := fun h => huv h.eq
  have full (x : V) (hx : x ∈ p.toSubgraph.verts) :
      p.toSubgraph.neighborSet x = G.neighborSet x := by
    apply Set.eq_of_subset_of_ncard_le (p.toSubgraph.neighborSet_subset x)
    rw [ncard_neighborSet]
    by_cases hxu : x = u
    · subst x
      simp [hu, hp.neighborSet_toSubgraph_startpoint hn]
    by_cases hxv : x = v
    · subst x
      simp [hv, hp.neighborSet_toSubgraph_endpoint hn]
    obtain ⟨i, hi, hil⟩ := Walk.mem_support_iff_exists_getVert.mp (p.mem_verts_toSubgraph.mp hx)
    have hnz : i ≠ 0 := by rintro rfl; simp_all
    have hlt : i < p.length := lt_of_le_of_ne hil (by rintro rfl; simp_all)
    rw [← hi, hp.ncard_neighborSet_toSubgraph_internal_eq_two hnz hlt]
    exact hd _
  have hall : ∀ x, x ∈ p.toSubgraph.verts := closed_of_connected ht.connected (u := u)
    (p.mem_verts_toSubgraph.mpr p.start_mem_support) (by
      intro x y ha hx
      apply p.toSubgraph.neighborSet_subset_verts x
      rwa [full x hx])
  have htop : p.toSubgraph = ⊤ := top_unique ⟨fun x _ => hall x, fun {x y} ha => by
    change y ∈ p.toSubgraph.neighborSet x
    rwa [full x (hall x)]⟩
  have iso := hp.pathGraphIsoToSubgraph
  rw [htop] at iso
  let e := (iso.trans Subgraph.topIso).symm
  have hc : Fintype.card V = p.length + 1 := by simpa [e] using Fintype.card_congr e.toEquiv
  exact hc ▸ ⟨e⟩

/-- Equality criterion for the upper tree bound. -/
theorem randicIndex_tree_upper_eq_iff {G : SimpleGraph V} (ht : G.IsTree)
    (hn : 3 ≤ Fintype.card V) :
    randicIndex G = (Fintype.card V - 3 : ℝ) / 2 + Real.sqrt 2 ↔
      Nonempty (G ≃g pathGraph (Fintype.card V)) := by
  let _ : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  exact ⟨fun h => path_iso_of_degree ht ((eq_upper_iff_degree ht hn).mp h),
    fun ⟨e⟩ => (randicIndex_iso e).trans (randicIndex_path hn)⟩

/-- Counterexample on the three-vertex path. -/
theorem path_three_counterexample :
    randicIndex (pathGraph 3) = Real.sqrt 2 ∧ (3 - 1 : ℝ) / 2 < randicIndex (pathGraph 3) := by
  rw [randicIndex_path (by decide : 3 ≤ 3)]
  norm_num
  exact Real.one_lt_sqrt_two

open scoped Classical in
private theorem uniform_index (G : SimpleGraph V) (c : ℝ)
    (h : ∀ e ∈ G.edgeSet, edgeWeight G e = c) :
    randicIndex G = (Nat.card G.edgeSet : ℝ) * c := by
  rw [sum_edges, sum_congr rfl (fun e _ => h e.val e.property)]
  simp [Nat.card_eq_fintype_card]

open scoped Classical in
/-- Index of a star. -/
theorem randicIndex_star (r : V) :
    randicIndex (starGraph r) = Real.sqrt (Fintype.card V - 1 : ℝ) := by
  let m := Fintype.card V - 1
  have hc : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨r⟩
  have hm : (m : ℝ) = Fintype.card V - 1 := by simp [m, Nat.cast_sub hc]
  have he : Nat.card (starGraph r).edgeSet = m := by
    have h := (isTree_starGraph r).ncard_edgeSet_add_one
    rw [Nat.card_eq_fintype_card (α := V)] at h
    change Nat.card (starGraph r).edgeSet + 1 = _ at h
    omega
  have center (x : V) : degreeSequence (starGraph x) x = m := by
    simpa only [degreeSequence, ← ncard_neighborSet] using degree_starGraph_center (r := x)
  have leaf {x y : V} (h : x ≠ y) : degreeSequence (starGraph y) x = 1 := by
    simpa only [degreeSequence, ← ncard_neighborSet] using degree_starGraph_of_ne_center h
  have hw (e) (he : e ∈ (starGraph r).edgeSet) :
      edgeWeight (starGraph r) e = 1 / Real.sqrt m := by
    obtain ⟨u,v⟩ := e
    rcases starGraph_adj.mp (show (starGraph r).Adj u v from he) with ⟨hne, rfl | rfl⟩
    · simp [edgeWeight, center, leaf hne.symm]
    · simp [edgeWeight, center, leaf hne]
  rw [uniform_index _ _ hw, he, ← hm]
  have hs := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) m)
  by_cases hz : Real.sqrt (m : ℝ) = 0
  · simp [hz]
  · field_simp
    nlinarith

open scoped Classical in
private def degreeProduct (G : SimpleGraph V) : Sym2 V → ℝ :=
  Sym2.lift ⟨fun u v => (degreeSequence G u : ℝ) * degreeSequence G v, fun _ _ => mul_comm ..⟩

open scoped Classical in
/-- Orient the edges from one color class to the other. Completing the rectangle
of endpoint pairs bounds the sum of degree products by the square of the edge count. -/
private theorem bipartite_product_sum {G : SimpleGraph V} (hg : G.IsBipartite) :
    ∑ e ∈ G.edgeFinset, degreeProduct G e ≤ (G.edgeFinset.card : ℝ)^2 := by
  obtain ⟨a,b,hab⟩ := hg.exists_isBipartiteWith
  let s := a.toFinset
  let t := b.toFinset
  have hst : G.IsBipartiteWith s t := by simpa [s,t] using hab
  have ex (e : G.edgeSet) : ∃ p ∈ s ×ˢ t, s(p.1,p.2) = e.val := by
    obtain ⟨⟨u,v⟩, he⟩ := e
    rcases hst.mem_of_adj (show G.Adj u v from he) with ⟨hu,hv⟩ | ⟨hu,hv⟩
    · exact ⟨(u,v), mem_product.mpr ⟨hu,hv⟩, rfl⟩
    · exact ⟨(v,u), mem_product.mpr ⟨hv,hu⟩, Sym2.eq_swap⟩
  choose orient hmem hpair using ex
  have hinj : Function.Injective orient := fun x y h => Subtype.ext <|
    (hpair x).symm.trans ((congrArg (fun p : V × V => s(p.1,p.2)) h).trans (hpair y))
  let f (p : V × V) := (degreeSequence G p.1 : ℝ) * degreeSequence G p.2
  calc
    _ = ∑ e : G.edgeSet, degreeProduct G e := sum_subtype _ (fun _ => mem_edgeFinset) _
    _ = ∑ p ∈ univ.image orient, f p := by
      rw [sum_image (fun x _ y _ => @hinj x y)]
      apply sum_congr rfl
      intro e _
      rw [← hpair e]
      rfl
    _ ≤ ∑ p ∈ s ×ˢ t, f p := by
      apply sum_le_sum_of_subset_of_nonneg
      · exact image_subset_iff.mpr (fun e _ => hmem e)
      · intro p _ _
        dsimp [f]
        positivity
    _ = _ := by
      rw [sum_product]
      change ∑ u ∈ s, ∑ v ∈ t, (degreeSequence G u : ℝ) * degreeSequence G v = _
      simp_rw [← mul_sum]
      rw [← sum_mul, ← Nat.cast_sum, ← Nat.cast_sum]
      simp only [degreeSequence, isBipartiteWith_sum_degrees_eq_card_edges hst,
        isBipartiteWith_sum_degrees_eq_card_edges' hst, sq]

/-- Tangent bound for the inverse square root at m, with denominators cleared.
The remainder factors as (√x − √m)² (√x + 2√m). -/
private theorem tangent_bound {x m : ℝ} (hx : 0 < x) (hm : 0 < m) :
    3*m - x ≤ (2*m*Real.sqrt m) * (1 / Real.sqrt x) := by
  have hxp := Real.sqrt_pos.mpr hx
  rw [mul_one_div, le_div_iff₀ hxp]
  have hr : 0 ≤ (Real.sqrt x - Real.sqrt m)^2 * (Real.sqrt x + 2 * Real.sqrt m) :=
    mul_nonneg (sq_nonneg _) (by positivity)
  nlinarith only [hr, congrArg (· * Real.sqrt x) (Real.sq_sqrt hx.le),
    congrArg (· * Real.sqrt x) (Real.sq_sqrt hm.le),
    congrArg (· * Real.sqrt m) (Real.sq_sqrt hm.le)]

open scoped Classical in
/-- Lower bound for the index of a tree. -/
theorem randicIndex_tree_lower {G : SimpleGraph V} (ht : G.IsTree) (hn : 2 ≤ Fintype.card V) :
    Real.sqrt (Fintype.card V - 1 : ℝ) ≤ randicIndex G := by
  let m : ℝ := G.edgeFinset.card
  have hn' : (G.edgeFinset.card : ℝ) + 1 = Fintype.card V := by exact_mod_cast ht.card_edgeFinset
  have hm : 0 < m := by dsimp [m]; linarith [show (2:ℝ) ≤ Fintype.card V by exact_mod_cast hn]
  have he (e) (he : e ∈ G.edgeFinset) :
      3*m - degreeProduct G e ≤ (2*m*Real.sqrt m) * edgeWeight G e := by
    obtain ⟨u,v⟩ := e
    have ha : G.Adj u v := mem_edgeFinset.mp he
    apply tangent_bound _ hm
    exact mul_pos (Nat.cast_pos.mpr ha.degree_pos_left) (Nat.cast_pos.mpr ha.degree_pos_right)
  have hs := sum_le_sum he
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, ← mul_sum] at hs
  change m * (3*m) - _ ≤ 2*m*Real.sqrt m * randicIndex G at hs
  have hb : ∑ e ∈ G.edgeFinset, degreeProduct G e ≤ m^2 := bipartite_product_sum ht.isBipartite
  have hr := Real.sq_sqrt hm.le
  have hp : 0 < 2*m*Real.sqrt m := by positivity
  rw [show (Fintype.card V : ℝ) - 1 = m by dsimp [m]; linarith]
  apply le_of_mul_le_mul_left _ hp
  nlinarith only [hs, hb, congrArg (· * (2*m)) hr]

private def isopentaneEdges : Finset (Sym2 (Fin 5)) :=
  {s(0,1), s(0,2), s(0,3), s(3,4)}

/-- Carbon skeleton of 2-methylbutane. Vertex 0 is the tertiary carbon
and vertex 3 is the secondary carbon. -/
@[no_expose] def isopentane : SimpleGraph (Fin 5) := fromEdgeSet (↑isopentaneEdges)

open scoped Classical in
private theorem isopentane_degree (v : Fin 5) :
    degreeSequence isopentane v = ![3,1,1,2,1] v := by
  have he : isopentane.neighborFinset v = univ.filter (fun w =>
      s(v,w) ∈ isopentaneEdges ∧ v ≠ w) := by
    ext w
    rw [isopentane.mem_neighborFinset, mem_filter]
    simp only [mem_univ, true_and]
    rfl
  change (isopentane.neighborFinset v).card = _
  rw [he]
  fin_cases v <;> decide

open scoped Classical in
/-- Index of the isopentane skeleton. -/
theorem randicIndex_isopentane :
    randicIndex isopentane = 2 / Real.sqrt 3 + 1 / Real.sqrt 6 + 1 / Real.sqrt 2 := by
  have he : isopentane.edgeFinset = isopentaneEdges := by
    ext ⟨u,v⟩
    change s(u,v) ∈ isopentane.edgeFinset ↔ _
    rw [mem_edgeFinset]
    change (s(u,v) ∈ isopentaneEdges ∧ u ≠ v) ↔ _
    fin_cases u <;> fin_cases v <;> decide
  rw [randicIndex, he]
  simp only [isopentaneEdges, sum_insert (by decide : s(0,1) ∉ ({s(0,2),s(0,3),s(3,4)} :
      Finset (Sym2 (Fin 5)))), sum_insert (by decide : s(0,2) ∉ ({s(0,3),s(3,4)} :
      Finset (Sym2 (Fin 5)))), sum_insert (by decide : s(0,3) ∉ ({s(3,4)} :
      Finset (Sym2 (Fin 5)))), sum_singleton, edgeWeight, Sym2.lift_mk, isopentane_degree]
  norm_num [Matrix.cons_val_succ]
  ring

/-- Ordering of pentane isomers by branching. -/
theorem pentane_branching_order :
    randicIndex (starGraph (0 : Fin 5)) < randicIndex isopentane ∧
    randicIndex isopentane < randicIndex (pathGraph 5) := by
  rw [randicIndex_star, randicIndex_path (by decide : 3 ≤ 5), randicIndex_isopentane]
  norm_num
  have bounds {x a b : ℝ} (ha : 0 < a) (hb : 0 < b)
      (hl : a^2 < x) (hr : x < b^2) : a < Real.sqrt x ∧ Real.sqrt x < b :=
    ⟨(Real.lt_sqrt ha.le).mpr hl, (Real.sqrt_lt' hb).mpr hr⟩
  have h2 := bounds (x := 2) (a := 141/100) (b := 142/100)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 := bounds (x := 3) (a := 173/100) (b := 174/100)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h6 := bounds (x := 6) (a := 244/100) (b := 245/100)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have invroot {x : ℝ} (hx : 0 < x) : (Real.sqrt x)⁻¹ = Real.sqrt x / x := by
    field_simp
    nlinarith [Real.sq_sqrt hx.le]
  simp only [div_eq_mul_inv, invroot (by norm_num : (0:ℝ) < 3),
    invroot (by norm_num : (0:ℝ) < 6), invroot (by norm_num : (0:ℝ) < 2)]
  constructor <;> linarith

end
end FormalChem.Structure.ConnectivityIndex
