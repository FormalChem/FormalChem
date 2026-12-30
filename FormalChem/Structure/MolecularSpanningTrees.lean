module

public import Chemlib.Foundations.MatrixTree
public import Chemlib.Structure.MolecularGraph
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix

/-! # Kirchhoff enumeration of molecular skeletons

Spanning trees are simple graphs on the full vertex set. Each bond is oriented
from its smaller to its larger endpoint in a vertex numbering. The resulting
incidence Laplacian is the degree matrix minus the adjacency matrix.

Reference: N. Biggs, *Algebraic Graph Theory*, 2nd ed., Ch. 6 (1993).

## Physical Scope
- Quantities use the units and types declared by this module.
- Positivity and regularity hypotheses mark its admissible regime.
- Equations follow the stated coordinates and constitutive conventions.
- Results cover the finite or asymptotic regime in their hypotheses.
- Behavior outside those hypotheses is not inferred by these results.
-/

@[expose] public section

namespace FormalChem.Structure.MolecularSpanningTrees

open Chemlib.Foundations MatrixTree SimpleGraph Finset
open scoped Matrix BigOperators

noncomputable section

variable {V : Type*} (G : SimpleGraph V)

/-- Count connected acyclic spanning subgraphs of the molecular skeleton. -/
def treeCount : ℕ := Nat.card {T : SimpleGraph V // T ≤ G ∧ T.IsTree}

/-- Connectivity is equivalent to a positive tree count. -/
theorem treeCount_pos_iff_connected [Finite V] : 0 < treeCount G ↔ G.Connected := by
  classical
  rw [treeCount, Nat.card_pos_iff]
  simp only [and_iff_left (inferInstance : Finite {T : SimpleGraph V // T ≤ G ∧ T.IsTree})]
  constructor
  · rintro ⟨⟨T, hle, ht⟩⟩
    exact ht.connected.mono hle
  · intro h
    obtain ⟨T, hle, ht⟩ := h.exists_isTree_le
    exact ⟨⟨T, hle, ht⟩⟩

/-- A tree has one spanning tree. -/
theorem treeCount_of_isTree (h : G.IsTree) : treeCount G = 1 := by
  apply Nat.card_eq_one_iff_unique.mpr
  refine ⟨⟨fun a b => ?_⟩, ⟨⟨G, le_rfl, h⟩⟩⟩
  apply Subtype.ext
  have hm := isTree_iff_minimal_connected.mp h
  exact (hm.eq_of_le a.property.2.connected a.property.1).trans
    (hm.eq_of_le b.property.2.connected b.property.1).symm

/-- Choose the canonical orientation for the given ordering of the atoms. -/
def oriented [LinearOrder V] : MatrixTree.Graph V G.edgeSet where
  tail e := Sym2.lift ⟨min, min_comm⟩ e.val
  head e := Sym2.lift ⟨max, max_comm⟩ e.val

private theorem endpoints [LinearOrder V] (e : G.edgeSet) :
    s((oriented G).tail e, (oriented G).head e) = e.val := by
  rcases e with ⟨⟨u, v⟩, he⟩
  change s(min u v, max u v) = s(u, v)
  rcases le_total u v with h | h
  · simp [h]
  · simp [h, Sym2.eq_swap]

private def selected (s : Finset G.edgeSet) : SimpleGraph V :=
  fromEdgeSet (Subtype.val '' (s : Set G.edgeSet))

private theorem selected_edges (s : Finset G.edgeSet) :
    (selected G s).edgeSet = Subtype.val '' (s : Set G.edgeSet) := by
  rw [selected, edgeSet_fromEdgeSet]
  apply sdiff_eq_left.mpr
  exact Set.disjoint_left.mpr fun _ ⟨e, _, he⟩ => he ▸ G.not_isDiag_of_mem_edgeSet e.property

private theorem selected_le (s : Finset G.edgeSet) : selected G s ≤ G := by
  apply edgeSet_subset_edgeSet.mp
  rw [selected_edges]
  rintro _ ⟨e, _, rfl⟩
  exact e.property

private theorem selected_card (s : Finset G.edgeSet) :
    Nat.card (selected G s).edgeSet = s.card := by
  rw [Nat.card_coe_set_eq, selected_edges, Set.ncard_image_of_injective _ Subtype.val_injective]
  simp

private theorem selected_connected [LinearOrder V] [Nonempty V] (s : Finset G.edgeSet) :
    ((oriented G).restrict s).Connected ↔ (selected G s).Connected := by
  let H := (oriented G).restrict s
  have bond (e : s) : (selected G s).Adj (H.tail e) (H.head e) := by
    rw [← mem_edgeSet, selected_edges]
    exact ⟨e.val, e.property, (endpoints G e.val).symm⟩
  constructor
  · intro h
    let f : H.Component → (selected G s).ConnectedComponent :=
      Quot.lift (selected G s).connectedComponentMk (by
        rintro _ _ ⟨e, rfl, rfl⟩
        exact ConnectedComponent.sound (bond e).reachable)
    exact ⟨fun u v => ConnectedComponent.exact (congrArg f (h u v))⟩
  · intro h u v
    obtain ⟨p⟩ := h u v
    induction p with
    | nil => rfl
    | @cons a b c hab p ih =>
      apply Eq.trans _ ih
      rw [← mem_edgeSet, selected_edges] at hab
      obtain ⟨e, he, hab⟩ := hab
      let i : s := ⟨e, he⟩
      have hpair : s(H.tail i, H.head i) = s(a,b) := (endpoints G e).trans hab
      have heq : H.component (H.tail i) = H.component (H.head i) := Quot.sound ⟨i, rfl, rfl⟩
      rcases Sym2.eq_iff.mp hpair with h' | h' <;> rw [h'.1, h'.2] at heq
      · exact heq
      · exact heq.symm

private theorem selected_tree [Fintype V] [LinearOrder V] [Nonempty V] (s : Finset G.edgeSet) :
    (oriented G).IsSpanningTree s ↔ (selected G s).IsTree := by
  rw [MatrixTree.Graph.IsSpanningTree, selected_connected, isTree_iff_connected_and_card,
    selected_card, Nat.card_eq_fintype_card, and_comm]

private def labels [Fintype G.edgeSet] (T : SimpleGraph V) : Finset G.edgeSet := by
  classical exact univ.filter fun e => e.val ∈ T.edgeSet

private theorem labels_selected [Fintype G.edgeSet] (s : Finset G.edgeSet) :
    labels G (selected G s) = s := by
  classical
  ext e
  simp [labels, selected_edges, Subtype.val_injective.eq_iff]

private theorem selected_labels [Fintype G.edgeSet] {T : SimpleGraph V} (h : T ≤ G) :
    selected G (labels G T) = T := by
  classical
  apply edgeSet_inj.mp
  rw [selected_edges]
  ext e
  constructor
  · rintro ⟨i, hi, rfl⟩
    simpa [labels] using hi
  · intro he
    exact ⟨⟨e, edgeSet_mono h he⟩, by simp [labels, he], rfl⟩

/-- Agreement of the oriented and unoriented counts. -/
theorem oriented_treeCount_eq [Fintype V] [LinearOrder V] [Nonempty V] [Fintype G.edgeSet] :
    (oriented G).treeCount = treeCount G := by
  classical
  let trees := univ.filter (oriented G).IsSpanningTree
  change trees.card = Nat.card _
  rw [← Fintype.card_coe trees, ← Nat.card_eq_fintype_card]
  apply Nat.card_congr
  exact {
    toFun := fun s => ⟨selected G s.val, selected_le G _, (selected_tree G _).mp
      (mem_filter.mp s.property).2⟩
    invFun := fun T => ⟨labels G T.val, mem_filter.mpr ⟨mem_univ _, (selected_tree G _).mpr
      ((selected_labels G T.property.1).symm ▸ T.property.2)⟩⟩
    left_inv := fun s => Subtype.ext (labels_selected G s.val)
    right_inv := fun T => Subtype.ext (selected_labels G T.property.1) }


/-- The canonical incidence construction recovers the usual unweighted Laplacian. -/
theorem oriented_laplacian_eq [Fintype V] [LinearOrder V] [DecidableRel G.Adj] :
    (oriented G).laplacian = G.lapMatrix ℝ := by
  classical
  let H := oriented G
  have off (i j : V) (hne : i ≠ j) : H.laplacian i j = G.lapMatrix ℝ i j := by
    have term (e : G.edgeSet) :
        H.incidence i e * H.incidence j e = if e.val = s(i,j) then -1 else 0 := by
      have hpair : s(H.tail e, H.head e) = e.val := endpoints G e
      rw [← hpair]
      simp only [Sym2.eq_iff]
      simp only [MatrixTree.Graph.incidence, Matrix.of_apply]
      split_ifs <;> simp_all <;> grind
    change (∑ e, H.incidence i e * H.incidence j e) = _
    simp_rw [term]
    rw [SimpleGraph.lapMatrix, Matrix.sub_apply, degMatrix, Matrix.diagonal_apply_ne _ hne,
      adjMatrix_apply]
    by_cases hadj : G.Adj i j
    · let a : G.edgeSet := ⟨s(i,j), hadj⟩
      change (∑ e : G.edgeSet, if e.val = a.val then _ else _) = _
      simp [Subtype.val_injective.eq_iff, hadj]
    · have hn (e : G.edgeSet) : e.val ≠ s(i,j) := fun he => hadj (show s(i,j) ∈
        G.edgeSet from he ▸ e.property)
      simp [hn, hadj]
  ext i j
  by_cases h : i = j
  · subst j
    have h₁ : H.laplacian *ᵥ (fun _ => 1) = 0 :=
      (MatrixTree.laplacian_kernel_iff H _).2 fun _ => rfl
    have h₂ := G.lapMatrix_mulVec_one_eq_zero ℝ
    have row : ∑ j, H.laplacian i j = ∑ j, G.lapMatrix ℝ i j := by
      simpa [Matrix.mulVec, dotProduct] using (congrFun h₁ i).trans (congrFun h₂ i).symm
    rw [← sum_erase_add _ _ (mem_univ i), ← sum_erase_add _ _ (mem_univ i)] at row
    have rest : ∑ j ∈ univ.erase i, H.laplacian i j = ∑ j ∈ univ.erase i, G.lapMatrix ℝ i j :=
      sum_congr rfl fun j hj => off i j (ne_of_mem_erase hj).symm
    linarith
  · exact off i j h

section Numbered

variable {n : ℕ} (M : SimpleGraph (Fin (n + 1))) [DecidableRel M.Adj]

/-- A principal Laplacian minor counts spanning trees. -/
theorem principal_minor_eq_treeCount (i : Fin (n + 1)) :
    ((M.lapMatrix ℝ).submatrix i.succAbove i.succAbove).det = treeCount M := by
  rw [← oriented_laplacian_eq, MatrixTree.principal_cofactor_eq_treeCount, oriented_treeCount_eq]

/-- Each Laplacian cofactor counts spanning trees. -/
theorem cofactor_eq_treeCount (i j : Fin (n + 1)) :
    (-1 : ℝ) ^ (i.val + j.val) * ((M.lapMatrix ℝ).submatrix i.succAbove j.succAbove).det =
      treeCount M := by
  rw [← oriented_laplacian_eq, MatrixTree.cofactor_eq_treeCount, oriented_treeCount_eq]

/-- At zero, the derivative of det(XI − L) is the signed sum of principal cofactors. -/
theorem charpoly_derivative_at_zero :
    (M.lapMatrix ℝ).charpoly.derivative.eval 0 = (-1 : ℝ)^n *
      ∑ i : Fin (n+1), ((M.lapMatrix ℝ).submatrix i.succAbove i.succAbove).det := by
  rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative]
  rw [← oriented_laplacian_eq]
  simpa using MatrixTree.charpoly_linear_coeff_minors (oriented M)

/-- Linear coefficient of det(XI − L), expanded in principal cofactors. -/
theorem charpoly_coeff_one :
    (M.lapMatrix ℝ).charpoly.coeff 1 = (-1 : ℝ)^n * (n+1) * treeCount M := by
  rw [← oriented_laplacian_eq, MatrixTree.charpoly_linear_coeff_minors,
    oriented_laplacian_eq]
  simp [principal_minor_eq_treeCount, mul_assoc]

/-- Absolute linear coefficient of the characteristic polynomial. -/
theorem abs_charpoly_coeff_one :
    |(M.lapMatrix ℝ).charpoly.coeff 1| = (n+1 : ℝ) * treeCount M := by
  rw [charpoly_coeff_one, abs_mul, abs_mul, abs_pow]
  simp [abs_of_nonneg (show (0 : ℝ) ≤ n + 1 by positivity)]

/-- Reversing the determinant convention gives the same negative sign in all dimensions. -/
theorem reverse_charpoly_coeff_one :
    (((Polynomial.C : ℝ →+* Polynomial ℝ).mapMatrix (M.lapMatrix ℝ) -
      Matrix.scalar _ Polynomial.X).det).coeff 1 = -((n+1 : ℝ) * treeCount M) := by
  rw [← neg_sub]
  change ((-((M.lapMatrix ℝ).charmatrix)).det).coeff 1 = _
  rw [Matrix.det_neg, Fintype.card_fin, ← Matrix.charpoly]
  have h : (-1 : Polynomial ℝ) ^ (n+1) = Polynomial.C ((-1 : ℝ) ^ (n+1)) := by simp
  rw [h, Polynomial.coeff_C_mul, charpoly_coeff_one, pow_succ]
  have hs : ((-1 : ℝ)^n)^2 = 1 := by rw [← pow_mul, Nat.mul_comm, pow_mul]; simp
  linear_combination ((-((n : ℝ)+1) * treeCount M)) * hs

end Numbered

section Relabeling

variable {W : Type*}

private theorem treeCount_comap (e : W ≃ V) : treeCount (G.comap e) = treeCount G := by
  symm
  apply Nat.card_congr
  refine e.symm.simpleGraph.subtypeEquiv fun T => ?_
  change T ≤ G ∧ T.IsTree ↔ T.comap e ≤ G.comap e ∧ (T.comap e).IsTree
  have hle : T ≤ G ↔ T.comap e ≤ G.comap e := by
    refine ⟨fun h _ _ ha => h ha, fun h u v ha => ?_⟩
    simpa using @h (e.symm u) (e.symm v) (by simpa using ha)
  rw [hle, (Iso.comap e T).isTree_iff]

variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

private theorem lapMatrix_comap [Fintype W] [DecidableEq W] (e : W ≃ V) :
    (G.comap e).lapMatrix ℝ = Matrix.reindex e.symm e.symm (G.lapMatrix ℝ) := by
  ext i j
  have hd : (G.comap e).degree i = G.degree (e i) := by
    rw [← ncard_neighborSet, ← ncard_neighborSet]
    exact Nat.card_congr ((Iso.comap e G).mapNeighborSet i)
  by_cases h : i = j
  · subst j
    simp [lapMatrix, degMatrix, adjMatrix_apply, hd]
  · simp [lapMatrix, degMatrix, adjMatrix_apply, h]

/-- For any finite atom type, every entry of the adjugate is the spanning tree count. -/
theorem adjugate_eq_treeCount (i j : V) : (G.lapMatrix ℝ).adjugate j i = treeCount G := by
  have := Fintype.card_pos_iff.mpr (show Nonempty V from ⟨i⟩)
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : Fintype.card V ≠ 0)
  let e := (Fintype.equivFinOfCardEq hn).symm
  have h := cofactor_eq_treeCount (G.comap e) (e.symm i) (e.symm j)
  rw [← Matrix.adjugate_fin_succ_eq_det_submatrix, lapMatrix_comap, Matrix.adjugate_reindex,
    treeCount_comap] at h
  simpa [Matrix.reindex_apply] using h

/-- The signed coefficient formula also covers an empty vertex type. -/
theorem lapMatrix_charpoly_coeff_one :
    (G.lapMatrix ℝ).charpoly.coeff 1 =
      (-1 : ℝ)^(Fintype.card V - 1) * Fintype.card V * treeCount G := by
  cases hn : Fintype.card V with
  | zero =>
    have := Fintype.card_eq_zero_iff.mp hn
    rw [Matrix.charpoly_isEmpty, Polynomial.coeff_one]
    norm_num
  | succ n =>
    let e := (Fintype.equivFinOfCardEq hn).symm
    have h := charpoly_coeff_one (G.comap e)
    rw [lapMatrix_comap, Matrix.charpoly_reindex, treeCount_comap] at h
    simpa using h

/-- Tree count from the linear Laplacian coefficient. -/
theorem abs_lapMatrix_charpoly_coeff_one :
    |(G.lapMatrix ℝ).charpoly.coeff 1| = (Fintype.card V : ℝ) * treeCount G := by
  rw [lapMatrix_charpoly_coeff_one, abs_mul, abs_mul, abs_pow]
  simp

end Relabeling

section Unicyclic

variable [Finite V]

/-- Edge deletion criterion in the unicyclic case. -/
theorem delete_isTree_iff_not_isBridge (hc : G.Connected) (hcard : G.edgeSet.ncard = Nat.card V)
    {e : Sym2 V} (he : e ∈ G.edgeSet) :
    (G.deleteEdges {e}).IsTree ↔ ¬G.IsBridge e := by
  classical
  constructor
  · intro ht
    obtain ⟨u,v⟩ := e
    exact fun hb => hb (ht.connected u v)
  · intro hb
    apply isTree_iff_connected_and_card.mpr
    refine ⟨hc.preconnected.connected_deleteEdges_of_not_isBridge hb, ?_⟩
    rw [Nat.card_coe_set_eq, edgeSet_deleteEdges, Set.ncard_sdiff_singleton_add_one he, hcard]

/-- Each edge on the cycle can be deleted. Deleting an edge outside it leaves
the same cycle in the remaining graph. -/
theorem delete_isTree_iff_mem_cycle (hc : G.Connected) (hcard : G.edgeSet.ncard = Nat.card V)
    {v : V} {p : G.Walk v v} (hp : p.IsCycle) {e : Sym2 V} (he : e ∈ G.edgeSet) :
    (G.deleteEdges {e}).IsTree ↔ e ∈ p.edges := by
  constructor
  · intro ht
    by_contra hn
    exact ht.isAcyclic (p.toDeleteEdge e hn) (hp.transfer _)
  · intro hep
    exact (delete_isTree_iff_not_isBridge G hc hcard he).mpr
      (fun hb => hb.notMem_edges_of_isCycle hp hep)

/-- Uniqueness of the cycle up to its edge set (independent of start and direction). -/
theorem unicyclic_cycle_edges_unique (hc : G.Connected) (hcard : G.edgeSet.ncard = Nat.card V)
    {u v : V} {p : G.Walk u u} {q : G.Walk v v} (hp : p.IsCycle) (hq : q.IsCycle) :
    ∀ e, e ∈ p.edges ↔ e ∈ q.edges := by
  intro e
  by_cases he : e ∈ G.edgeSet
  · rw [← delete_isTree_iff_mem_cycle G hc hcard hp he,
    ← delete_isTree_iff_mem_cycle G hc hcard hq he]
  · exact iff_of_false (fun h => he (p.edges_subset_edgeSet h)) (fun h =>
    he (q.edges_subset_edgeSet h))

/-- Deletion gives a bijection between individual cycle edges and spanning trees. -/
theorem treeCount_eq_cycle_length (hc : G.Connected) (hcard : G.edgeSet.ncard = Nat.card V)
    {v : V} {p : G.Walk v v} (hp : p.IsCycle) : treeCount G = p.length := by
  classical
  let remove (e : p.edges.toFinset) : {T : SimpleGraph V // T ≤ G ∧ T.IsTree} :=
    ⟨G.deleteEdges {e.val}, G.deleteEdges_le _, (delete_isTree_iff_mem_cycle G hc hcard hp
      (p.edges_subset_edgeSet (List.mem_toFinset.mp e.property))).mpr
      (List.mem_toFinset.mp e.property)⟩
  have bij : Function.Bijective remove := by
    constructor
    · intro a b hab
      apply Subtype.ext
      have hsets := congrArg (fun T : {T : SimpleGraph V // T ≤ G ∧ T.IsTree} => T.val.edgeSet) hab
      change (G.deleteEdges {a.val}).edgeSet = (G.deleteEdges {b.val}).edgeSet at hsets
      simp only [edgeSet_deleteEdges] at hsets
      by_contra hne
      have ha : a.val ∈ G.edgeSet \ {b.val} := ⟨p.edges_subset_edgeSet
        (List.mem_toFinset.mp a.property), hne⟩
      rw [← hsets] at ha
      exact ha.2 rfl
    · rintro ⟨T, hle, ht⟩
      have hdiff := Set.ncard_sdiff_add_ncard_of_subset (edgeSet_mono hle)
      have hedge := ht.ncard_edgeSet_add_one
      have hone : (G.edgeSet \ T.edgeSet).ncard = 1 := by omega
      obtain ⟨e, he⟩ := Set.ncard_eq_one.mp hone
      have hem : e ∈ G.edgeSet \ T.edgeSet := he ▸ Set.mem_singleton _
      have hdel : G.deleteEdges {e} = T := he ▸ deleteEdges_sdiff_eq_of_le hle
      have hep := (delete_isTree_iff_mem_cycle G hc hcard hp hem.1).mp (hdel ▸ ht)
      exact ⟨⟨e, List.mem_toFinset.mpr hep⟩, Subtype.ext hdel⟩
  calc treeCount G = Nat.card p.edges.toFinset := (Nat.card_congr (Equiv.ofBijective remove
    bij)).symm
       _ = p.length := by rw [Nat.card_eq_fintype_card, Fintype.card_coe,
         List.toFinset_card_of_nodup hp.edges_nodup, p.length_edges]

end Unicyclic

/-- In the molecular cycle-rank convention, connected rank one is precisely E = V. -/
theorem cycleRank_one_iff [Fintype V] [DecidableEq V] [DecidableRel G.Adj] (hc : G.Connected) :
    Chemlib.Structure.MolecularGraph.cycleRank G = 1 ↔ G.edgeSet.ncard = Nat.card V := by
  have h := card_connectedComponent_eq_one_iff.mpr hc
  rw [Nat.card_eq_fintype_card] at h
  rw [Chemlib.Structure.MolecularGraph.cycleRank, edgeFinset_card, Set.fintypeCard_eq_ncard,
    Nat.card_eq_fintype_card, h]
  omega

/-- A graph of cycle rank one contains a cycle. -/
theorem exists_cycle_of_cycleRank_one [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (hc : G.Connected) (hr : Chemlib.Structure.MolecularGraph.cycleRank G = 1) :
    ∃ (v : V) (p : G.Walk v v), p.IsCycle ∧ 3 ≤ p.length ∧ treeCount G = p.length := by
  have := hc.nonempty
  have hcard := (cycleRank_one_iff G hc).mp hr
  obtain ⟨v, p, hp⟩ := exists_isCycle_of_card_le hcard.ge
  exact ⟨v, p, hp, hp.three_le_length, treeCount_eq_cycle_length G hc hcard hp⟩


/-- A ring of at least three carbon atoms has one spanning tree per bond. -/
theorem treeCount_cycleGraph (n : ℕ) : treeCount (cycleGraph (n+3)) = n+3 := by
  let R := cycleGraph (n+3)
  have hc : R.Connected := connected_cycleGraph_add_one
  have hcard : R.edgeSet.ncard = Nat.card (Fin (n+3)) := by
    have h := R.sum_degrees_eq_twice_card_edges
    change (∑ v, (cycleGraph (n+3)).degree v) = 2 * R.edgeFinset.card at h
    simp only [cycleGraph_degree_three_le, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul] at h
    rw [edgeFinset_card, Set.fintypeCard_eq_ncard] at h
    rw [Nat.card_eq_fintype_card, Fintype.card_fin]
    change (n+3) * 2 = 2 * R.edgeSet.ncard at h
    omega
  simpa using treeCount_eq_cycle_length R hc hcard (cycleGraph.isCycle_cycle (n := n))

/-- Spanning trees of cyclopropane. -/
theorem cyclopropane_treeCount : treeCount (cycleGraph 3) = 3 := treeCount_cycleGraph 0

/-- Spanning trees of cyclohexane. -/
theorem cyclohexane_treeCount : treeCount Chemlib.Structure.MolecularGraph.C6 = 6 := by
  have h : Chemlib.Structure.MolecularGraph.C6 = cycleGraph 6 := by
    ext i j
    simp only [Chemlib.Structure.MolecularGraph.C6, fromRel_adj, cycleGraph_adj]
    decide +revert
  rw [h]
  exact treeCount_cycleGraph 3

/-- The σ skeleton of methylcyclopropane has ring vertices 0, 1, 2 and
a pendant methyl carbon 3 bonded to 0. -/
def methylcyclopropane : SimpleGraph (Fin 4) :=
  fromRel fun i j => (i.val < 3 ∧ j.val < 3) ∨ (i = 0 ∧ j = 3)

/-- Spanning trees of methylcyclopropane. -/
theorem methylcyclopropane_treeCount : treeCount methylcyclopropane = 3 := by
  let M := methylcyclopropane
  have adj (i j : Fin 4) : M.Adj i j ↔ i ≠ j ∧
      ((i.val < 3 ∧ j.val < 3) ∨ (i = 0 ∧ j = 3) ∨ (j = 0 ∧ i = 3)) := by
    change (fromRel _).Adj i j ↔ _
    rw [fromRel_adj]
    tauto
  have reach (i : Fin 4) : M.Reachable 0 i := by
    by_cases hi : i = 0
    · subst i
      exact Reachable.rfl
    · apply Adj.reachable
      rw [adj]
      fin_cases i <;> simp_all
  have hc : M.Connected := ⟨fun i j => (reach i).symm.trans (reach j)⟩
  have hcard : M.edgeSet.ncard = Nat.card (Fin 4) := by
    change methylcyclopropane.edgeSet.ncard = _
    unfold methylcyclopropane
    rw [← Set.fintypeCard_eq_ncard, Nat.card_eq_fintype_card]
    decide
  let ringWalk : M.Walk 0 0 := .cons ((adj 0 1).mpr (by decide))
    (.cons ((adj 1 2).mpr (by decide)) (.cons ((adj 2 0).mpr (by decide)) .nil))
  have hp : ringWalk.IsCycle :=
    ⟨⟨⟨by change ([s(0,1), s(1,2), s(2,0)] : List (Sym2 (Fin 4))).Nodup; decide⟩,
      by simp [ringWalk]⟩, by change ([1,2,0] : List (Fin 4)).Nodup; decide⟩
  exact treeCount_eq_cycle_length M hc hcard hp

end
end FormalChem.Structure.MolecularSpanningTrees
