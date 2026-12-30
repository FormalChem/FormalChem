module

public import Chemlib.Structure.DegreeSequences
public import Chemlib.Structure.MolecularGraph
public import Chemlib.Structure.ChemicalGraph

/-! # Coordination number, degree bounds and molecular formula constraints

Reference: N. Trinajstić, *Chemical Graph Theory*, 2nd ed. (1992), Ch. 2.

## ValenceConstraintModel

A finite simple graph records the heavy atoms and their σ bonds. Each vertex
has a prescribed neutral valence. For single bonds its coordination number is
its degree, bounded by that valence. Implicit hydrogens fill the unused valences.
The carbon specialization uses valence four. For the organic formula the labels
C, N, O and X have valences 4, 3, 2 and 1. Each additional bond order consumes
one valence at each endpoint. The cycle and DBE formulas assume connectivity.

## Physical Scope
- Quantities use the units and types declared by this module.
- Positivity and regularity hypotheses mark its admissible regime.
- Equations follow the stated coordinates and constitutive conventions.
- Results cover the finite or asymptotic regime in their hypotheses.
- Behavior outside those hypotheses is not inferred by these results.
-/

@[expose] public section

namespace FormalChem.Structure.ValenceConstraints

open Finset Chemlib.Structure.DegreeSequences

noncomputable section

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

open scoped Classical in
/-- Local coordination bounds in a single-bonded skeleton. -/
structure ValenceConstraintModel (valence : V → ℕ) : Prop where
  /-- Degree does not exceed valence. -/
  degree_le : ∀ v, degreeSequence G v ≤ valence v

open scoped Classical in
/-- Complete each heavy atom to its assigned valence with hydrogen. -/
def implicitHydrogens (valence : V → ℕ) : ℕ :=
  ∑ v, (valence v - degreeSequence G v)

open scoped Classical in
/-- Degree sum counts each edge twice. -/
theorem handshaking : ∑ v, degreeSequence G v = 2 * G.edgeFinset.card :=
  degreeSum_eq_twice_edges G

open scoped Classical in
/-- Carbon coordination is at most four. -/
theorem carbon_maxDegree_le_four (h : ValenceConstraintModel G (fun _ => 4)) :
    G.maxDegree ≤ 4 :=
  G.maxDegree_le_of_forall_degree_le 4 h.degree_le

open scoped Classical in
/-- Every single bond uses two units of valence, one at each endpoint. -/
theorem valence_balance {valence : V → ℕ} (h : ValenceConstraintModel G valence) :
    implicitHydrogens G valence + 2 * G.edgeFinset.card = ∑ v, valence v := by
  rw [implicitHydrogens, ← handshaking, ← sum_add_distrib]
  exact sum_congr rfl fun v _ => Nat.sub_add_cancel (h.degree_le v)

open scoped Classical in
/-- Hydrogen count from total valence and edge count. -/
theorem implicitHydrogens_eq {valence : V → ℕ} (h : ValenceConstraintModel G valence) :
    implicitHydrogens G valence = (∑ v, valence v) - 2 * G.edgeFinset.card := by
  have := valence_balance G h
  omega

open scoped Classical in
private theorem carbon_balance (h : ValenceConstraintModel G (fun _ => 4)) :
    implicitHydrogens G (fun _ => 4) + 2 * G.edgeFinset.card = 4 * Fintype.card V := by
  simpa [mul_comm] using valence_balance G h

open scoped Classical in
/-- Edge bound for a carbon skeleton. -/
theorem carbon_edge_bound (h : ValenceConstraintModel G (fun _ => 4)) :
    G.edgeFinset.card ≤ 2 * Fintype.card V := by
  have := carbon_balance G h
  omega

/-- The hydrogen count of a carbon skeleton is even. -/
theorem carbon_hydrogens_even (h : ValenceConstraintModel G (fun _ => 4)) :
    Even (implicitHydrogens G (fun _ => 4)) := by
  have := carbon_balance G h
  rw [Nat.even_iff]
  omega

open scoped Classical in
/-- Edge count of a tree. -/
theorem tree_edge_count (h : G.IsTree) : G.edgeFinset.card + 1 = Fintype.card V :=
  h.card_edgeFinset

/-- Hydrogen count for an acyclic alkane. -/
theorem alkane_formula (h : ValenceConstraintModel G (fun _ => 4)) (ht : G.IsTree) :
    implicitHydrogens G (fun _ => 4) = 2 * Fintype.card V + 2 := by
  have := tree_edge_count G ht
  have := carbon_balance G h
  omega

open scoped Classical in
/-- The number of independent cycles in a connected skeleton. -/
def connectedCycleRank : ℕ := G.edgeFinset.card + 1 - Fintype.card V

open scoped Classical in
/-- Vertex bound for a connected graph. -/
theorem connected_vertex_bound (hc : G.Connected) :
    Fintype.card V ≤ G.edgeFinset.card + 1 := by
  simpa only [Nat.card_eq_fintype_card, G.edgeFinset_card] using
    hc.card_vert_le_card_edgeSet_add_one

open scoped Classical in
/-- Agreement of the two cycle ranks on connected graphs. -/
theorem connectedCycleRank_eq_cycleRank (hc : G.Connected) :
    (connectedCycleRank G : ℤ) = Chemlib.Structure.MolecularGraph.cycleRank G := by
  have hcomp := G.card_connectedComponent_eq_one_iff.mpr hc
  rw [Nat.card_eq_fintype_card] at hcomp
  rw [connectedCycleRank, Nat.cast_sub (connected_vertex_bound G hc),
    Chemlib.Structure.MolecularGraph.cycleRank, hcomp]
  push_cast
  omega

open scoped Classical in
/-- Zero cycle rank characterizes trees among connected graphs. -/
theorem connectedCycleRank_zero_iff_tree (hc : G.Connected) :
    connectedCycleRank G = 0 ↔ G.IsTree := by
  unfold connectedCycleRank
  have := connected_vertex_bound G hc
  constructor
  · intro hz
    apply Chemlib.Structure.MolecularGraph.isTree_of_connected_and_card G hc
    simpa only [Nat.card_eq_fintype_card, ← G.edgeFinset_card] using
      (show G.edgeFinset.card + 1 = Fintype.card V by omega)
  · intro ht
    rw [tree_edge_count G ht, Nat.sub_self]

/-- Balance between hydrogen count and cycle rank. -/
theorem carbon_hydrogens_add_twice_rank (h : ValenceConstraintModel G (fun _ => 4))
    (hc : G.Connected) :
    implicitHydrogens G (fun _ => 4) + 2 * connectedCycleRank G = 2 * Fintype.card V + 2 := by
  have := carbon_balance G h
  have := connected_vertex_bound G hc
  unfold connectedCycleRank
  omega

/-- Hydrogen count at a given cycle rank. -/
theorem carbon_hydrogens_of_rank (h : ValenceConstraintModel G (fun _ => 4)) (hc : G.Connected) :
    implicitHydrogens G (fun _ => 4) = 2 * Fintype.card V + 2 - 2 * connectedCycleRank G := by
  have := carbon_hydrogens_add_twice_rank G h hc
  omega

/-- Heavy-atom labels in the neutral, closed-shell organic valence model. -/
inductive OrganicAtom
  | carbon | nitrogen | oxygen | halogen
  deriving DecidableEq

/-- The constructor index recovers the original atom label under `ofNat`. -/
add_decl_doc OrganicAtom.ofNat_ctorIdx

/-- Standard valence of an organic atom. -/
def OrganicAtom.valence : OrganicAtom → ℕ
  | .carbon => 4
  | .nitrogen => 3
  | .oxygen => 2
  | .halogen => 1

/-- Number of atoms of a given kind. -/
def atomCount (atom : V → OrganicAtom) (kind : OrganicAtom) : ℕ :=
  (univ.filter fun v => atom v = kind).card

open scoped Classical in
/-- Additional bond orders incident at a vertex, above the σ skeleton. -/
def incidentExcess (extra : Sym2 V → ℕ) (v : V) : ℕ :=
  ∑ e ∈ G.edgeFinset, if v ∈ e.toFinset then extra e else 0

open scoped Classical in
/-- Incident excess counts each extra bond order twice. -/
theorem sum_incidentExcess (extra : Sym2 V → ℕ) :
    ∑ v, incidentExcess G extra v = 2 * ∑ e ∈ G.edgeFinset, extra e := by
  unfold incidentExcess
  rw [sum_comm, mul_sum]
  apply sum_congr rfl
  intro e he
  have endpoints : univ.filter (fun v => v ∈ e.toFinset) = e.toFinset := by
    ext v
    exact mem_filter.trans (and_iff_right (mem_univ v))
  rw [← sum_filter, endpoints, sum_const, smul_eq_mul, G.card_toFinset_mem_edgeFinset ⟨e, he⟩]

open scoped Classical in
/-- Each atom has enough valence for all its heavy-atom bond orders. -/
structure OrganicValenceConstraintModel (atom : V → OrganicAtom) (extra : Sym2 V → ℕ) : Prop where
  /-- Total bond order does not exceed valence. -/
  bondOrder_le : ∀ v, degreeSequence G v + incidentExcess G extra v ≤ (atom v).valence

open scoped Classical in
/-- Hydrogen count allowing multiple bonds. -/
def organicHydrogens (atom : V → OrganicAtom) (extra : Sym2 V → ℕ) : ℕ :=
  ∑ v, ((atom v).valence - (degreeSequence G v + incidentExcess G extra v))

open scoped Classical in
/-- DBE counts independent rings plus units of bond order beyond single bonds. -/
def degreeOfUnsaturation (extra : Sym2 V → ℕ) : ℕ :=
  connectedCycleRank G + ∑ e ∈ G.edgeFinset, extra e

open scoped Classical in
private theorem organic_valence_sum (atom : V → OrganicAtom) :
    (∑ v, (atom v).valence) + atomCount atom .halogen =
      2 * Fintype.card V + 2 * atomCount atom .carbon + atomCount atom .nitrogen := by
  have localCount (v : V) : (atom v).valence + (if atom v = .halogen then 1 else 0) =
      2 + (if atom v = .carbon then 2 else 0) + (if atom v = .nitrogen then 1 else 0) := by
    cases atom v <;> decide
  simpa [sum_add_distrib, sum_ite, atomCount, mul_comm] using
    (sum_congr rfl fun v (_ : v ∈ univ) => localCount v)

open scoped Classical in
/-- Valence balance for an organic formula. -/
theorem organic_formula_balance (atom : V → OrganicAtom) (extra : Sym2 V → ℕ)
    (h : OrganicValenceConstraintModel G atom extra) (hc : G.Connected) :
    2 * degreeOfUnsaturation G extra + organicHydrogens G atom extra + atomCount atom .halogen =
      2 * atomCount atom .carbon + 2 + atomCount atom .nitrogen := by
  have hv : organicHydrogens G atom extra + (∑ v, (degreeSequence G v + incidentExcess G extra v)) =
      ∑ v, (atom v).valence := by
    rw [organicHydrogens, ← sum_add_distrib]
    exact sum_congr rfl fun v _ => Nat.sub_add_cancel (h.bondOrder_le v)
  rw [sum_add_distrib, handshaking, sum_incidentExcess] at hv
  have := organic_valence_sum atom
  have := connected_vertex_bound G hc
  unfold degreeOfUnsaturation connectedCycleRank
  omega

/-- Twice the degree of unsaturation from atom counts. -/
theorem twice_dbe_eq (atom : V → OrganicAtom) (extra : Sym2 V → ℕ)
    (h : OrganicValenceConstraintModel G atom extra) (hc : G.Connected) :
    2 * degreeOfUnsaturation G extra = 2 * atomCount atom .carbon + 2 + atomCount atom .nitrogen
      - organicHydrogens G atom extra - atomCount atom .halogen := by
  have := organic_formula_balance G atom extra h hc
  omega

/-- Parity relation between nitrogen and hydrogen counts. -/
theorem nitrogen_rule (atom : V → OrganicAtom) (extra : Sym2 V → ℕ)
    (h : OrganicValenceConstraintModel G atom extra) (hc : G.Connected) :
    Odd (atomCount atom .nitrogen) ↔ Odd (organicHydrogens G atom extra +
      atomCount atom .halogen) := by
  have := organic_formula_balance G atom extra h hc
  simp only [Nat.odd_iff]
  omega

end

open scoped Classical in
/-- Existence of single-bond valence data. -/
theorem ValenceConstraintModel_nonempty :
    Nonempty (ValenceConstraintModel (⊥ : SimpleGraph (Fin 1)) (fun _ => 4)) :=
  ⟨⟨fun v => by simp [degreeSequence]⟩⟩

open scoped Classical in
/-- Existence of organic valence data. -/
theorem OrganicValenceConstraintModel_nonempty :
    Nonempty (OrganicValenceConstraintModel (⊥ : SimpleGraph (Fin 1)) (fun _ => .carbon) (fun _
  => 0)) :=
  ⟨⟨fun v => by simp [degreeSequence, incidentExcess]⟩⟩

section ChemicalGraphBridge

open Chemlib.Structure

variable {E V : Type*} [Fintype V]

open scoped Classical in
/-- Total single-bond order equals the degree. -/
theorem totalBondOrder_eq_degreeSequence_of_single
    (M : ChemicalGraph.LabeledMolecularGraph E V) [DecidableRel M.graph.Adj]
    (hs : ∀ e ∈ M.graph.edgeSet, M.bondOrder e = 1) (v : V) :
    ChemicalGraph.totalBondOrder M v = degreeSequence M.graph v := by
  calc
    _ = M.graph.degree v := by
      rw [← M.graph.card_neighborFinset_eq_degree, card_eq_sum_ones]
      exact sum_congr rfl fun u hu => hs _ ((M.graph.mem_neighborFinset _ _).mp hu)
    _ = degreeSequence M.graph v := by
      unfold degreeSequence
      congr 1
      exact Subsingleton.elim _ _

open scoped Classical in
/-- Single bonds carry no excess order. -/
theorem excessBondOrder_eq_zero_of_single
    (M : ChemicalGraph.LabeledMolecularGraph E V) [DecidableRel M.graph.Adj]
    (hs : ∀ e ∈ M.graph.edgeSet, M.bondOrder e = 1) :
    ChemicalGraph.excessBondOrder M = 0 := by
  exact sum_eq_zero fun e he => Nat.sub_eq_zero_of_le (hs e (M.graph.mem_edgeFinset.mp he)).le

variable (M : ChemicalGraph.LabeledMolecularGraph ChemicalGraph.OrganicElement V)
  [DecidableRel M.graph.Adj]

open scoped Classical in
/-- Single-bond hydrogen count agrees with Chemlib. -/
theorem implicitHydrogens_eq_chemlib_of_single
    (hs : ∀ e ∈ M.graph.edgeSet, M.bondOrder e = 1) :
    ChemicalGraph.implicitHydrogens M =
      implicitHydrogens M.graph (fun v => (M.elem v).neutralValence) := by
  simp only [ChemicalGraph.implicitHydrogens, implicitHydrogens,
    totalBondOrder_eq_degreeSequence_of_single M hs]

/-- Unsaturation equals cycle rank plus excess bond order. -/
theorem degreeOfUnsaturation_eq_rank_add_excess :
    ChemicalGraph.degreeOfUnsaturation M =
      connectedCycleRank M.graph + ChemicalGraph.excessBondOrder M := by
  unfold ChemicalGraph.degreeOfUnsaturation connectedCycleRank
  congr 5
  exact Subsingleton.elim _ _

end ChemicalGraphBridge

end FormalChem.Structure.ValenceConstraints
