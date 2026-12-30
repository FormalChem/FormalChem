module

public import Chemlib.Structure.DegreeSequences
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Sum

/-! # Canonical labelling and the Morgan algorithm

Morgan's extended connectivity sums and one-dimensional Weisfeiler–Lehman (1-WL)
colours are graph-isomorphism invariants. The colours retain the full multiset of
neighbour colours. Stabilization concerns equality of the induced partitions.
The disjoint union of a triangle and a square exhibits a stable class with two orbits.

Reference: H. L. Morgan, “The Generation of a Unique Machine Description for Chemical
Structures”, Journal of Chemical Documentation 5 (1965), 107–113.

## Physical Scope
- Quantities use the units and types declared by this module.
- Positivity and regularity hypotheses mark its admissible regime.
- Equations follow the stated coordinates and constitutive conventions.
- Results cover the finite or asymptotic regime in their hypotheses.
- Behavior outside those hypotheses is not inferred by these results.
-/

@[expose] public section

namespace FormalChem.Structure.CanonicalLabelling

open Finset

/-- A round determines the type of a colour independently of the vertex type. -/
def Color : ℕ → Type
  | 0 => Unit
  | k + 1 => Color k × Multiset (Color k)

variable {V W : Type*} [Fintype V] [Fintype W]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Uniform initial colours, followed by the old colour and all neighbour colours,
including repetitions. -/
def refine : (k : ℕ) → V → Color k
  | 0, _ => ()
  | k + 1, v => (refine k v, (G.neighborFinset v).val.map (refine k))

/-- Morgan extended connectivity starts from the labelled degree sequence. -/
noncomputable def ec : ℕ → V → ℕ
  | 0 => Chemlib.Structure.DegreeSequences.degreeSequence G
  | k + 1 => fun v => ∑ u ∈ G.neighborFinset v, ec k u

/-- Initial color in extended connectivity refinement. -/
theorem ec_zero (v : V) : ec G 0 v = G.degree v := by
  unfold ec Chemlib.Structure.DegreeSequences.degreeSequence SimpleGraph.degree
  congr 1
  ext
  simp

/-- Recursive step of connectivity refinement. -/
theorem ec_succ (k : ℕ) (v : V) :
    ec G (k + 1) v = ∑ u ∈ G.neighborFinset v, ec G k u := rfl

section Isomorphism

variable {G} {H : SimpleGraph W} [DecidableRel H.Adj] (φ : G ≃g H)

private theorem iso_neighbors (v : V) :
    H.neighborFinset (φ v) = (G.neighborFinset v).map φ.toEquiv.toEmbedding := by
  ext y
  obtain ⟨x, rfl⟩ := φ.surjective y
  simp only [SimpleGraph.mem_neighborFinset, mem_map_equiv, φ.map_rel_iff]
  exact (congrArg (G.Adj v) (φ.toEquiv.symm_apply_apply x).symm).to_iff

/-- Isomorphisms preserve refined labels. -/
theorem refine_iso (k : ℕ) (v : V) : refine H k (φ v) = refine G k v := by
  induction k generalizing v with
  | zero => rfl
  | succ k ih =>
    apply Prod.ext (ih v)
    change ((H.neighborFinset (φ v)).val.map _) = _
    rw [iso_neighbors φ, Finset.map_val, Multiset.map_map]
    exact Multiset.map_congr rfl fun x _ => ih x

/-- Isomorphisms preserve extended connectivity. -/
theorem ec_iso (k : ℕ) (v : V) : ec H k (φ v) = ec G k v := by
  induction k generalizing v with
  | zero => simp only [ec_zero, SimpleGraph.degree, iso_neighbors φ, card_map]
  | succ k ih =>
    rw [ec_succ, ec_succ, iso_neighbors φ, sum_map]
    exact sum_congr rfl fun x _ => ih x

end Isomorphism

/-- The equivalence relation identifies vertices with equal round-`k` colours. -/
def colorPartition (k : ℕ) : Setoid V := Setoid.ker (refine G k)

/-- Each round refines the color partition. -/
theorem colorPartition_succ_le (k : ℕ) :
    colorPartition G (k + 1) ≤ colorPartition G k :=
  fun _ _ h => congrArg Prod.fst h

private noncomputable def palette (k : ℕ) : Finset (Color k) := by
  classical
  exact univ.image (refine G k)

/-- The number of occupied colour classes. -/
@[no_expose] noncomputable def numClasses (k : ℕ) : ℕ := (palette G k).card

private theorem mem_palette (k : ℕ) (v : V) : refine G k v ∈ palette G k := by
  classical
  exact mem_image_of_mem _ (mem_univ v)

private def previous {k : ℕ} (c : Color (k + 1)) : Color k := c.1

private theorem project_palette (k : ℕ) :
    open scoped Classical in
    (palette G (k + 1)).image (previous (k := k)) = palette G k := by
  classical
  simp only [palette, image_image]
  rfl

/-- The number of color classes cannot decrease. -/
theorem numClasses_monotone : Monotone (numClasses G) := by
  classical
  apply monotone_nat_of_le_succ
  intro k
  unfold numClasses
  rw [← project_palette G k]
  exact card_image_le

/-- The vertex count bounds the number of classes. -/
theorem numClasses_le_card (k : ℕ) : numClasses G k ≤ Fintype.card V := by
  classical
  exact card_image_le

/-- Projection from the new palette onto the old one preserves cardinality exactly
when each old colour has a unique successor among the colours actually attained. -/
theorem numClasses_eq_iff (k : ℕ) :
    numClasses G (k + 1) = numClasses G k ↔
      colorPartition G (k + 1) = colorPartition G k := by
  classical
  unfold numClasses
  rw [← project_palette G k, eq_comm, card_image_iff]
  constructor
  · intro hinj
    apply le_antisymm (colorPartition_succ_le G k)
    intro x y h
    exact hinj (mem_palette G _ x) (mem_palette G _ y) h
  · intro heq a ha b hb hab
    obtain ⟨x, _, rfl⟩ := mem_image.mp ha
    obtain ⟨y, _, rfl⟩ := mem_image.mp hb
    exact (le_of_eq heq.symm : colorPartition G k ≤ colorPartition G (k + 1)) hab

/-- When an old colour determines its successor, applying that same function to
the neighbour multiset carries equality through one further round. -/
private theorem stable_step {k : ℕ} (h : colorPartition G (k + 1) = colorPartition G k) :
    colorPartition G (k + 2) = colorPartition G (k + 1) := by
  apply le_antisymm (colorPartition_succ_le G (k + 1))
  intro x y hxy
  have factor : (refine G (k + 1)).FactorsThrough (refine G k) :=
    fun _ _ he => (le_of_eq h.symm : colorPartition G k ≤ colorPartition G (k + 1)) he
  let : Nonempty (Color (k + 1)) := ⟨refine G (k + 1) x⟩
  obtain ⟨f, hf⟩ := (Function.factorsThrough_iff _).mp factor
  change refine G (k + 1) x = refine G (k + 1) y at hxy
  change refine G (k + 2) x = refine G (k + 2) y
  apply Prod.ext hxy
  change (G.neighborFinset x).val.map (refine G (k + 1)) =
    (G.neighborFinset y).val.map (refine G (k + 1))
  rw [hf, ← Multiset.map_map, ← Multiset.map_map]
  exact congrArg (Multiset.map f) (congrArg Prod.snd hxy)

/-- An unchanged class count implies stability. -/
theorem stable_of_numClasses_eq {k : ℕ} (h : numClasses G (k + 1) = numClasses G k)
    (m : ℕ) (hm : k ≤ m) : colorPartition G m = colorPartition G k := by
  have step (n : ℕ) (hn : k ≤ n) : colorPartition G (n + 1) = colorPartition G n := by
    induction n, hn using Nat.le_induction with
    | base => exact (numClasses_eq_iff G k).mp h
    | succ n _ ih => exact stable_step G ih
  induction m, hm using Nat.le_induction with
  | base => rfl
  | succ n hn ih => exact (step n hn).trans ih

/-- A stable round exists. -/
theorem exists_stable_round [Nonempty V] :
    ∃ k < Fintype.card V, ∀ m ≥ k, colorPartition G m = colorPartition G k := by
  suffices ∃ k < Fintype.card V, numClasses G (k + 1) = numClasses G k by
    obtain ⟨k, hk, heq⟩ := this
    exact ⟨k, hk, stable_of_numClasses_eq G heq⟩
  by_contra! h
  have growth (n : ℕ) (hn : n ≤ Fintype.card V) : n < numClasses G n := by
    induction n with
    | zero => exact card_pos.mpr ⟨_, mem_palette G 0 (Classical.arbitrary V)⟩
    | succ n ih =>
      have lower := ih (Nat.le_of_succ_le hn)
      have mono := numClasses_monotone G (Nat.le_succ n)
      have ne := h n (Nat.lt_of_succ_le hn)
      exact (Nat.succ_le_of_lt lower).trans_lt (lt_of_le_of_ne mono (Ne.symm ne))
  exact (growth _ le_rfl).not_ge (numClasses_le_card G _)

/-- Vertices in the same orbit have the same color. -/
theorem same_orbit_same_color {v w : V} (h : ∃ φ : G ≃g G, φ v = w) (k : ℕ) :
    refine G k v = refine G k w := by
  obtain ⟨φ, rfl⟩ := h
  exact (refine_iso φ k v).symm

/-- Regular graphs have uniform colors. -/
theorem regular_same_color {d : ℕ} (h : G.IsRegularOfDegree d) (k : ℕ) (v w : V) :
    refine G k v = refine G k w := by
  induction k generalizing v w with
  | zero => rfl
  | succ k ih =>
    have uniform : refine G k = fun _ => refine G k v := funext fun u => ih u v
    apply Prod.ext (ih v w)
    change (G.neighborFinset v).val.map _ = (G.neighborFinset w).val.map _
    rw [uniform]
    simp only [Multiset.map_const', ← Finset.card_def, G.card_neighborFinset_eq_degree, h.degree_eq]

/-- The disjoint union of the complete graph on three vertices and the four-cycle. -/
def triangleSquare : SimpleGraph (Fin 3 ⊕ Fin 4) :=
  (⊤ : SimpleGraph (Fin 3)) ⊕g SimpleGraph.cycleGraph 4

instance : DecidableRel triangleSquare.Adj
  | .inl x, .inl y => inferInstanceAs (Decidable (x ≠ y))
  | .inr x, .inr y => inferInstanceAs (Decidable ((SimpleGraph.cycleGraph 4).Adj x y))
  | .inl _, .inr _ | .inr _, .inl _ => isFalse (fun h => nomatch h)

/-- Both components have degree two at every vertex. -/
theorem triangleSquare_regular : triangleSquare.IsRegularOfDegree 2 := by
  intro v
  rw [SimpleGraph.degree, SimpleGraph.neighborFinset_eq_filter]
  revert v
  decide

/-- The triangle vertex lies on a triangle. The two neighbours of the square
vertex are nonadjacent, so no automorphism can map the former to the latter. -/
theorem triangleSquare_counterexample :
    (∀ k, refine triangleSquare k (.inl 0) = refine triangleSquare k (.inr 0)) ∧
      ¬ ∃ φ : triangleSquare ≃g triangleSquare, φ (.inl 0) = .inr 0 := by
  refine ⟨fun k => regular_same_color _ triangleSquare_regular k _ _, ?_⟩
  rintro ⟨φ, hφ⟩
  have noTriangle : ¬ ∃ a b, triangleSquare.Adj (.inr 0) a ∧
      triangleSquare.Adj a b ∧ triangleSquare.Adj (.inr 0) b := by decide
  apply noTriangle
  rw [← hφ]
  exact ⟨φ (.inl 1), φ (.inl 2), φ.map_rel_iff.mpr (by decide),
    φ.map_rel_iff.mpr (by decide), φ.map_rel_iff.mpr (by decide)⟩

end FormalChem.Structure.CanonicalLabelling
