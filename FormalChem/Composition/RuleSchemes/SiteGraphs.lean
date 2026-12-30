module

public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.Basic.Finite.Sum
public import Mathlib.Data.Fintype.Pi

/-! # Site graphs, embeddings and overlaps of placements

## Physical Scope
- Quantities use the units and types declared by this module.
- Positivity and regularity hypotheses mark its admissible regime.
- Equations follow the stated coordinates and constitutive conventions.
- Results cover the finite or asymptotic regime in their hypotheses.
- Behavior outside those hypotheses is not inferred by these results.
-/

@[expose] public section

namespace FormalChem.Composition.RuleSchemes

noncomputable section
open Function

/-- The two possible sites of an agent. -/
abbrev Port := Bool
/-- Optional pair of initial and final site states. -/
abbrev Edit := Option (Bool × Bool)

/-- The vertex carrier is independent for each pattern and host. -/
structure Graph (V : Type) where
  /-- Type of each agent. -/
  kind : V → Bool
  /-- Bonds between ports. -/
  bond : SimpleGraph (V × Port)
  bond_unique : ∀ ⦃x y z⦄, bond.Adj x y → bond.Adj x z → y = z
  /-- Optional state at each site. -/
  state : V → Port → Option Bool

open scoped Classical in
instance {V : Type} [Fintype V] : Fintype (Graph V) :=
  Fintype.ofInjective (fun G : Graph V => (G.kind, G.bond, G.state)) (by
    rintro ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ h
    simpa using h)

/-- State edits on a fixed typed bond graph. -/
structure Rule (V : Type) where
  /-- Agent types required by the rule. -/
  kind : V → Bool
  /-- Bonds required by the rule. -/
  bond : SimpleGraph (V × Port)
  bond_unique : ∀ ⦃x y z⦄, bond.Adj x y → bond.Adj x z → y = z
  /-- State edits at the sites. -/
  edit : V → Port → Edit

variable {V W X Y : Type}

/-- Pattern required before the edit. -/
def lhs (r : Rule V) : Graph V :=
  ⟨r.kind, r.bond, r.bond_unique, fun i p => (r.edit i p).map Prod.fst⟩

/-- Pattern produced by the edit. -/
def rhs (r : Rule V) : Graph V :=
  ⟨r.kind, r.bond, r.bond_unique, fun i p => (r.edit i p).map Prod.snd⟩

/-- Compatibility of a site requirement with a host state. -/
def SiteFits (u v : Option Bool) : Prop := u = none ∨ u = v

/-- Preservation of agent types, bonds and specified states. -/
def Preserves (P : Graph V) (G : Graph W) (f : V ↪ W) : Prop :=
  (∀ i, P.kind i = G.kind (f i)) ∧ P.bond ≤ G.bond.comap (f.prodMap (Function.Embedding.refl
    Port)) ∧
    ∀ i p, SiteFits (P.state i p) (G.state (f i) p)

/-- Injective pattern match in a host graph. -/
abbrev Embedding (P : Graph V) (G : Graph W) := {f : V ↪ W // Preserves P G f}

private theorem fits_trans {u v w : Option Bool} (h : SiteFits u v) (k : SiteFits v w) :
    SiteFits u w := by
  rcases h with h | rfl
  · exact Or.inl h
  · exact k

/-- Composition of pattern embeddings. -/
def composeEmbedding {P : Graph V} {G : Graph W} {H : Graph X}
    (e : Embedding P G) (f : Embedding G H) : Embedding P H :=
  ⟨e.val.trans f.val, fun i => (e.property.1 i).trans (f.property.1 _),
    fun _ _ h => f.property.2.1 (e.property.2.1 h),
    fun i p => by exact fits_trans (e.property.2.2 i p) (f.property.2.2 _ p)⟩

/-- Each scheme specifies a finite labelled species space (all sizes through capacity)
and finitely many rules, each with its own left-pattern size. -/
structure RuleScheme where
  /-- Maximum species size. -/
  capacity : ℕ
  /-- Rules in the scheme. -/
  rules : Finset (Σ n : ℕ, Rule (Fin n))

/-- Labelled site graph within the scheme capacity. -/
abbrev Species (S : RuleScheme) := Σ n : Fin (S.capacity + 1), Graph (Fin n.val)

/-- A partial overlap is an equivalence relation on the disjoint union that
identifies no two distinct vertices belonging to the same operand. -/
def Overlap (V W : Type) := {k : Setoid (V ⊕ W) //
  Injective (fun i : V => Quotient.mk k (.inl i)) ∧
  Injective (fun j : W => Quotient.mk k (.inr j))}

/-- Vertex set obtained by identifying overlapping agents. -/
abbrev Carrier (k : Overlap V W) := Quotient k.val

/-- Placement of the first pattern in the overlap. -/
def left (k : Overlap V W) : V ↪ Carrier k := ⟨_, k.property.1⟩
/-- Placement of the second pattern in the overlap. -/
def right (k : Overlap V W) : W ↪ Carrier k := ⟨_, k.property.2⟩

instance [Finite V] [Finite W] : Finite (Overlap V W) := by
  have : Finite (Setoid (V ⊕ W)) :=
    Finite.of_injective (@Setoid.r (V ⊕ W)) (fun _ _ h => Setoid.ext fun i j => congrFun
      (congrFun h i) j ▸ Iff.rfl)
  exact Subtype.finite

instance [Finite V] [Finite W] : Fintype (Overlap V W) := Fintype.ofFinite _

/-- Restrict a placement of the glued graph to its two components. -/
def splitPlacements (z : Σ k : Overlap V W, Carrier k ↪ X) : (V ↪ X) × (W ↪ X) :=
  ((left z.1).trans z.2, (right z.1).trans z.2)

private theorem quotient_pair (k : Overlap V W) (f : Carrier k ↪ X) :
    Sum.elim ((left k).trans f) ((right k).trans f) =
      fun a => f (Quotient.mk k.val a) := by
  funext a
  cases a <;> rfl

/-- The kernel of the two placements recovers their unique overlap. The remaining
choice is exactly one injective placement of the glued vertex set in the host. -/
def placementEquiv : (Σ k : Overlap V W, Carrier k ↪ X) ≃ (V ↪ X) × (W ↪ X) :=
  Equiv.ofBijective splitPlacements (by
  constructor
  · rintro ⟨k, f⟩ ⟨l, g⟩ h
    have eq := congrArg (fun z : (V ↪ X) × (W ↪ X) => Sum.elim z.1 z.2) h
    change Sum.elim ((left k).trans f) ((right k).trans f) =
      Sum.elim ((left l).trans g) ((right l).trans g) at eq
    rw [quotient_pair, quotient_pair] at eq
    have hk : k = l := by
      apply Subtype.ext
      apply Setoid.ext
      intro a b
      rw [← Quotient.eq, ← Quotient.eq, ← f.injective.eq_iff, ← g.injective.eq_iff,
        congrFun eq a, congrFun eq b]
    subst l
    congr 1
    ext x
    induction x using Quotient.ind with
    | _ a => exact congrFun eq a
  · rintro ⟨f, g⟩
    let u : V ⊕ W → X := Sum.elim f g
    let k : Overlap V W := ⟨Setoid.ker u,
      fun _ _ h => f.injective (Quotient.exact h), fun _ _ h => g.injective (Quotient.exact h)⟩
    let t : Carrier k ↪ X := ⟨Quotient.lift u (fun _ _ h => h), by
      intro a b
      induction a using Quotient.ind with
      | _ i =>
        induction b using Quotient.ind with
        | _ j => exact fun h => Quotient.sound h⟩
    exact ⟨⟨k, t⟩, rfl⟩)

/-- Two edits are compatible precisely when a site written by the first and
read by the second has the required intermediate state. -/
def compatible : Edit → Edit → Prop
  | some (_, b), some (c, _) => b = c
  | _, _ => True

/-- Sequential fusion of two site edits. -/
def fuse : Edit → Edit → Edit
  | some (a, _), some (_, d) => some (a, d)
  | none, v => v
  | u, none => u

/-- No vertices of the two patterns are identified. -/
def disjointOverlap (V W : Type) : Overlap V W :=
  ⟨⊥, fun _ _ h => Sum.inl.inj (Quotient.exact h), fun _ _ h => Sum.inr.inj (Quotient.exact h)⟩

/-- Both copies of the single kinase vertex are identified. -/
def coincidentOverlap : Overlap (Fin 1) (Fin 1) :=
  ⟨⊤, fun _ _ _ => Subsingleton.elim _ _, fun _ _ _ => Subsingleton.elim _ _⟩

/-- Phosphorylation changes the state at port false on a single agent. -/
def kinase : Rule (Fin 1) :=
  ⟨fun _ => false, ⊥, fun _ _ _ h => h.elim, fun _ p => if p then none else some (false, true)⟩

/-- Two agents joined at their true ports. Their false ports carry the two
independently specified phosphorylation states. -/
def dimer (a b : Bool) : Graph (Fin 2) where
  kind _ := false
  bond := ⟨fun u v => u.2 = true ∧ v.2 = true ∧ u.1 ≠ v.1,
    ⟨fun _ _ h => ⟨h.2.1, h.1, h.2.2.symm⟩⟩, ⟨fun _ h => h.2.2 rfl⟩⟩
  bond_unique := by decide
  state i p := if p then none else some (if i = 0 then a else b)

/-- Bond relation of the two-agent dimer. -/
theorem dimer_bond (a b : Bool) : (dimer a b).bond.Adj (0, true) (1, true) :=
  ⟨rfl, rfl, by decide⟩

/-- A state-preserving rule requiring the dimer's single bond. -/
def dimerRule : Rule (Fin 2) where
  kind := (dimer false false).kind
  bond := (dimer false false).bond
  bond_unique := (dimer false false).bond_unique
  edit _ _ := none

/-- Identify the two copies of agent zero and keep the two copies of agent one distinct. -/
def dimerFirstOverlap : Overlap (Fin 2) (Fin 2) :=
  let u : Fin 2 ⊕ Fin 2 → Fin 2 × Bool :=
    Sum.elim (fun i => (i, false)) (fun j => (j, decide (j ≠ 0)))
  ⟨Setoid.ker u, fun _ _ h => congrArg Prod.fst (Quotient.exact h : u _ = u _),
    fun _ _ h => congrArg Prod.fst (Quotient.exact h : u _ = u _)⟩

end
end FormalChem.Composition.RuleSchemes
