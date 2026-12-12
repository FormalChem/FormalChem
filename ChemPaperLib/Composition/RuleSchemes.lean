import ChemPaperLib.Composition.StochasticPetri
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Order.FixedPoints
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Finite site graphs and their rule operators

## ModelAssumptions

Agents have a binary type and two named sites with optional binary states. Bonds form a
matching on site endpoints: each site has at most one binding partner. An embedding preserves agent types, specified
states and present bonds. A state-edit rule retains its agents and bonds. The host may
have additional agents, site information and bonds. Species are labelled graphs.

An overlap identifies vertices of two patterns, injectively on each side. Its quotient
carries the union of the bond requirements and the sequentially fused site edits.
An overlap is admissible only if the union is still a matching.
Each admissible overlap occurs once, including the disjoint overlap. Labelled embeddings count
events; quotienting by pattern automorphisms forgets the labelling of an occurrence.
-/

namespace ChemPaperLib.Composition.RuleSchemes

noncomputable section
open scoped Classical
open Function

abbrev Port := Bool
abbrev Edit := Option (Bool × Bool)

/-- The vertex carrier is independent for each pattern and host. -/
structure Graph (V : Type) where
  kind : V → Bool
  bond : SimpleGraph (V × Port)
  bond_unique : ∀ ⦃x y z⦄, bond.Adj x y → bond.Adj x z → y = z
  state : V → Port → Option Bool

instance {V : Type} [Fintype V] : Fintype (Graph V) :=
  Fintype.ofInjective (fun G : Graph V => (G.kind, G.bond, G.state)) (by
    rintro ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ h
    simpa using h)

structure Rule (V : Type) where
  kind : V → Bool
  bond : SimpleGraph (V × Port)
  bond_unique : ∀ ⦃x y z⦄, bond.Adj x y → bond.Adj x z → y = z
  edit : V → Port → Edit

variable {V W X Y : Type}

def lhs (r : Rule V) : Graph V :=
  ⟨r.kind, r.bond, r.bond_unique, fun i p => (r.edit i p).map Prod.fst⟩

def rhs (r : Rule V) : Graph V :=
  ⟨r.kind, r.bond, r.bond_unique, fun i p => (r.edit i p).map Prod.snd⟩

def SiteFits (u v : Option Bool) : Prop := u = none ∨ u = v

private def ports (f : V ↪ W) : V × Port ↪ W × Port :=
  f.prodMap (Embedding.refl _)

def Preserves (P : Graph V) (G : Graph W) (f : V ↪ W) : Prop :=
  (∀ i, P.kind i = G.kind (f i)) ∧ P.bond ≤ G.bond.comap (ports f) ∧
    ∀ i p, SiteFits (P.state i p) (G.state (f i) p)

abbrev Embedding (P : Graph V) (G : Graph W) := {f : V ↪ W // Preserves P G f}

private theorem fits_trans {u v w : Option Bool} (h : SiteFits u v) (k : SiteFits v w) :
    SiteFits u w := by
  rcases h with h | rfl
  · exact Or.inl h
  · exact k

def composeEmbedding {P : Graph V} {G : Graph W} {H : Graph X}
    (e : Embedding P G) (f : Embedding G H) : Embedding P H :=
  ⟨e.val.trans f.val, fun i => (e.property.1 i).trans (f.property.1 _),
    fun _ _ h => f.property.2.1 (e.property.2.1 h),
    fun i p => fits_trans (e.property.2.2 i p) (f.property.2.2 _ p)⟩

private def spread {A : Type} (f : V ↪ W) (u : V → A) (d : A) : W → A :=
  Function.extend f u (fun _ => d)

@[simp] private theorem spread_at {A : Type} (f : V ↪ W) (u : V → A) (d : A) (i : V) :
    spread f u d (f i) = u i := f.injective.extend_apply _ _ _

private theorem spread_out {A : Type} (f : V ↪ W) (u : V → A) (d : A) {j : W}
    (h : ¬ ∃ i, f i = j) : spread f u d j = d := Function.extend_apply' _ _ _ h

private theorem spread_trans {A : Type} (f : V ↪ W) (g : W ↪ X) (u : V → A) (d : A) :
    spread (f.trans g) u d = spread g (spread f u d) d :=
  f.injective.extend_comp g.injective _ _

private def writeSite (u : Edit) (x : Option Bool) : Option Bool :=
  match u with
  | none => x
  | some (_, b) => some b

def productAt (r : Rule V) (f : V ↪ W) (G : Graph W) : Graph W :=
  { G with state := fun j p => writeSite (spread f (fun i => r.edit i p) none j) (G.state j p) }

theorem product_outside (r : Rule V) (f : V ↪ W) (G : Graph W) {j : W}
    (h : j ∉ Set.range f) : (productAt r f G).state j = G.state j := by
  funext p
  simp [productAt, spread_out _ _ _ h, writeSite]

def productEmbedding {r : Rule V} {G : Graph W} (e : Embedding (lhs r) G) :
    Embedding (rhs r) (productAt r e.val G) := by
  refine ⟨e.val, e.property.1, e.property.2.1, fun i p => ?_⟩
  simp only [rhs, productAt, spread_at]
  cases r.edit i p <;> simp [SiteFits, writeSite]

def extendRewrite {r : Rule V} {G : Graph W} {H : Graph X} (e : Embedding (lhs r) G)
    (f : Embedding G H) :
    Embedding (productAt r e.val G) (productAt r (composeEmbedding e f).val H) := by
  refine ⟨f.val, f.property.1, f.property.2.1, fun i p => ?_⟩
  simp only [productAt, composeEmbedding, spread_trans, spread_at]
  cases spread e.val (fun j => r.edit j p) none i with
  | none => exact f.property.2.2 i p
  | some v => exact Or.inr rfl

theorem rewrite_commutes {r : Rule V} {G : Graph W} {H : Graph X} (e : Embedding (lhs r) G)
    (f : Embedding G H) :
    composeEmbedding (productEmbedding e) (extendRewrite e f) =
      productEmbedding (composeEmbedding e f) := Subtype.ext rfl

/-- Each scheme specifies a finite labelled species space (all sizes through capacity)
and finitely many rules, each with its own left-pattern size. -/
structure RuleScheme where
  capacity : ℕ
  rules : Finset (Σ n : ℕ, Rule (Fin n))

abbrev Species (S : RuleScheme) := Σ n : Fin (S.capacity + 1), Graph (Fin n.val)

def Step (S : RuleScheme) (G H : Species S) : Prop :=
  ∃ r ∈ S.rules, ∃ e : Embedding (lhs r.2) G.2, (⟨G.1, productAt r.2 e.val G.2⟩ : Species S) = H

/-- Accumulated one-step expansion. -/
def expand (rules : RuleScheme) : Set (Species rules) →o Set (Species rules) where
  toFun S := S ∪ {H | ∃ G ∈ S, Step rules G H}
  monotone' := by
    rintro S T h H (hH | ⟨G, hG, step⟩)
    · exact Or.inl (h hH)
    · exact Or.inr ⟨G, h hG, step⟩

def seeded (rules : RuleScheme) (seed : Set (Species rules)) :
    Set (Species rules) →o Set (Species rules) where
  toFun S := seed ∪ expand rules S
  monotone' _ _ h := Set.union_subset_union_right _ ((expand rules).monotone h)

def reachable (rules : RuleScheme) (seed : Set (Species rules)) : Set (Species rules) :=
  (seeded rules seed).lfp

theorem reachable_isLeast (rules : RuleScheme) (seed : Set (Species rules)) :
    IsLeast {S | seeded rules seed S = S} (reachable rules seed) :=
  ⟨(seeded rules seed).map_lfp, fun _ h => (seeded rules seed).lfp_le_fixed h⟩

/-- The nth iterate permits at most n successive matched applications. -/
theorem reachable_eq_finite (rules : RuleScheme) (seed : Set (Species rules)) :
    reachable rules seed = ⋃ n : ℕ, (expand rules)^[n] seed := by
  let T := expand rules
  have fixed := (seeded rules seed).map_lfp
  change seed ∪ T (reachable rules seed) = reachable rules seed at fixed
  apply Set.Subset.antisymm
  · apply (seeded rules seed).lfp_le
    rintro H (h | h | ⟨G, hG, step⟩)
    · exact Set.mem_iUnion.mpr ⟨0, h⟩
    · exact h
    · obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hG
      apply Set.mem_iUnion.mpr
      refine ⟨n + 1, ?_⟩
      rw [Function.iterate_succ_apply']
      exact Or.inr ⟨G, hn, step⟩
  · apply Set.iUnion_subset
    intro n
    induction n with
    | zero => exact fixed ▸ Set.subset_union_left
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact ((expand rules).monotone ih).trans (fun _ h => fixed ▸ Or.inr h)

theorem reachable_iff_derivation (rules : RuleScheme) (seed : Set (Species rules))
    (H : Species rules) : H ∈ reachable rules seed ↔
      ∃ G ∈ seed, Relation.ReflTransGen (Step rules) G H := by
  have fixed := (seeded rules seed).map_lfp
  change seed ∪ expand rules (reachable rules seed) = reachable rules seed at fixed
  constructor
  · apply (seeded rules seed).lfp_le (a := {K | ∃ G ∈ seed, Relation.ReflTransGen (Step rules) G K})
    rintro K (h | h | ⟨J, ⟨G, hG, chain⟩, step⟩)
    · exact ⟨K, h, .refl⟩
    · exact h
    · exact ⟨G, hG, chain.tail step⟩
  · rintro ⟨G, hG, chain⟩
    induction chain with
    | refl => exact fixed ▸ Or.inl hG
    | tail _ step ih => exact fixed ▸ Or.inr (Or.inr ⟨_, ih, step⟩)

/-- A partial overlap is an equivalence relation on the disjoint union that
identifies no two distinct vertices belonging to the same operand. -/
def Overlap (V W : Type) := {k : Setoid (V ⊕ W) //
  Injective (fun i : V => Quotient.mk k (.inl i)) ∧
  Injective (fun j : W => Quotient.mk k (.inr j))}

abbrev Carrier (k : Overlap V W) := Quotient k.val

def left (k : Overlap V W) : V ↪ Carrier k := ⟨_, k.property.1⟩
def right (k : Overlap V W) : W ↪ Carrier k := ⟨_, k.property.2⟩

instance [Finite V] [Finite W] : Finite (Overlap V W) := by
  have : Finite (Setoid (V ⊕ W)) :=
    Finite.of_injective (@Setoid.r (V ⊕ W)) (fun _ _ h => Setoid.ext fun i j => congrFun (congrFun h i) j ▸ Iff.rfl)
  exact Subtype.finite

instance [Finite V] [Finite W] : Fintype (Overlap V W) := Fintype.ofFinite _

private def splitPlacements (z : Σ k : Overlap V W, Carrier k ↪ X) : (V ↪ X) × (W ↪ X) :=
  ((left z.1).trans z.2, (right z.1).trans z.2)

private theorem quotient_pair (k : Overlap V W) (f : Carrier k ↪ X) :
    Sum.elim ((left k).trans f) ((right k).trans f) =
      fun a => f (Quotient.mk k.val a) := by
  funext a
  cases a <;> rfl

/-- The kernel of the two placements recovers their unique overlap. The remaining
choice is exactly one injective placement of the glued vertex set in the host. -/
def placementEquiv : (Σ k : Overlap V W, Carrier k ↪ X) ≃ (V ↪ X) × (W ↪ X) := by
  apply Equiv.ofBijective splitPlacements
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
    exact ⟨⟨k, t⟩, rfl⟩

/-- Two edits are compatible precisely when a site written by the first and
read by the second has the required intermediate state. -/
def compatible : Edit → Edit → Prop
  | some (_, b), some (c, _) => b = c
  | _, _ => True

def fuse : Edit → Edit → Edit
  | some (a, _), some (_, d) => some (a, d)
  | none, v => v
  | u, none => u

private theorem local_matches (u v : Edit) (x : Option Bool) :
    (SiteFits (u.map Prod.fst) x ∧ SiteFits (v.map Prod.fst) (writeSite u x)) ↔
      compatible u v ∧ SiteFits ((fuse u v).map Prod.fst) x := by
  rcases u with _ | ⟨a, b⟩ <;> rcases v with _ | ⟨c, d⟩ <;>
    simp [SiteFits, writeSite, fuse, compatible, and_comm, eq_comm]

private theorem local_product (u v : Edit) (x : Option Bool) :
    writeSite v (writeSite u x) = writeSite (fuse u v) x := by
  cases u <;> cases v <;> rfl

private def editAt (r : Rule V) (f : V ↪ W) (j : W) (p : Port) :=
  spread f (fun i => r.edit i p) none j

private def gluedKind (r : Rule V) (s : Rule W) (k : Overlap V W) (x : Carrier k) :=
  Sum.elim r.kind s.kind x.out

private def mergedBond (r : Rule V) (s : Rule W) (k : Overlap V W) : SimpleGraph (Carrier k × Port) :=
  r.bond.map (ports (left k)) ⊔ s.bond.map (ports (right k))

def Admissible (r : Rule V) (s : Rule W) (k : Overlap V W) : Prop :=
  (∀ i j, left k i = right k j → r.kind i = s.kind j) ∧
    (∀ x p, compatible (editAt r (left k) x p) (editAt s (right k) x p)) ∧
    ∀ ⦃x y z⦄, (mergedBond r s k).Adj x y → (mergedBond r s k).Adj x z → y = z

def composite (r : Rule V) (s : Rule W) (k : Overlap V W)
    (h : Admissible r s k) : Rule (Carrier k) where
  kind := gluedKind r s k
  bond := mergedBond r s k
  bond_unique := h.2.2
  edit x p := fuse (editAt r (left k) x p) (editAt s (right k) x p)

private theorem kinds_glue (r : Rule V) (s : Rule W) (k : Overlap V W)
    (u : Carrier k → Bool) :
    ((∀ i, r.kind i = u (left k i)) ∧ (∀ j, s.kind j = u (right k j))) ↔
    (∀ i j, left k i = right k j → r.kind i = s.kind j) ∧
      ∀ x, gluedKind r s k x = u x := by
  have agree (h : ∀ i j, left k i = right k j → r.kind i = s.kind j)
      (a b : V ⊕ W) (e : Quotient.mk k.val a = Quotient.mk k.val b) :
      Sum.elim r.kind s.kind a = Sum.elim r.kind s.kind b := by
    cases a with
    | inl i =>
      cases b with
      | inl j => exact congrArg r.kind ((left k).injective e)
      | inr j => exact h i j e
    | inr i =>
      cases b with
      | inl j => exact (h j i e.symm).symm
      | inr j => exact congrArg s.kind ((right k).injective e)
  constructor
  · rintro ⟨hr, hs⟩
    refine ⟨fun i j e => (hr i).trans ((congrArg u e).trans (hs j).symm), fun x => ?_⟩
    have aux (a : V ⊕ W) : Sum.elim r.kind s.kind a = u (Quotient.mk k.val a) := by
      cases a with
      | inl i => exact hr i
      | inr j => exact hs j
    exact (aux x.out).trans (congrArg u x.out_eq)
  · rintro ⟨h, hu⟩
    have aux (a : V ⊕ W) : Sum.elim r.kind s.kind a = u (Quotient.mk k.val a) :=
      (agree h _ _ (Quotient.out_eq _).symm).trans (hu _)
    exact ⟨fun i => aux (.inl i), fun j => aux (.inr j)⟩

private theorem site_match_at (r : Rule V) (f : V ↪ W) (u : W → Port → Option Bool) :
    (∀ i p, SiteFits ((r.edit i p).map Prod.fst) (u (f i) p)) ↔
    ∀ j p, SiteFits ((editAt r f j p).map Prod.fst) (u j p) := by
  constructor
  · intro h j p
    by_cases hj : ∃ i, f i = j
    · obtain ⟨i, rfl⟩ := hj
      simpa [editAt] using h i p
    · exact Or.inl (by simp [editAt, spread_out _ _ _ hj])
  · intro h i p
    simpa [editAt] using h (f i) p

private theorem matches_composite (r : Rule V) (s : Rule W) (k : Overlap V W)
    (f : Carrier k ↪ X) (G : Graph X) :
    (Preserves (lhs r) G ((left k).trans f) ∧
      Preserves (lhs s) (productAt r ((left k).trans f) G) ((right k).trans f)) ↔
      ∃ h : Admissible r s k, Preserves (lhs (composite r s k h)) G f := by
  have hb : (r.bond ≤ G.bond.comap (ports ((left k).trans f)) ∧
      s.bond ≤ G.bond.comap (ports ((right k).trans f))) ↔
      mergedBond r s k ≤ G.bond.comap (ports f) := by
    simp only [mergedBond, sup_le_iff, SimpleGraph.map_le_iff_le_comap]
    rfl
  have hs := site_match_at r (left k) (fun x => G.state (f x))
  have ht := site_match_at s (right k) (fun x p =>
    writeSite (editAt r (left k) x p) (G.state (f x) p))
  have chem :
      ((∀ x p, SiteFits ((editAt r (left k) x p).map Prod.fst) (G.state (f x) p)) ∧
       (∀ x p, SiteFits ((editAt s (right k) x p).map Prod.fst)
         (writeSite (editAt r (left k) x p) (G.state (f x) p)))) ↔
      (∀ x p, compatible (editAt r (left k) x p) (editAt s (right k) x p)) ∧
      (∀ x p, SiteFits ((fuse (editAt r (left k) x p) (editAt s (right k) x p)).map Prod.fst)
        (G.state (f x) p)) := by
    simp only [← forall_and, local_matches]
  have hk := kinds_glue r s k (fun x => G.kind (f x))
  simp only [Preserves, lhs, productAt, Function.Embedding.trans_apply, spread_trans, spread_at]
  change (_ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ ∀ j p, SiteFits _ (writeSite (editAt r (left k) _ p) _)) ↔ _
  constructor
  · rintro ⟨⟨kr, br, mr⟩, ks, bs, ms⟩
    obtain ⟨hk₁, hk₂⟩ := hk.mp ⟨kr, ks⟩
    obtain ⟨hc₁, hc₂⟩ := chem.mp ⟨hs.mp mr, ht.mp ms⟩
    have bonds := hb.mp ⟨br, bs⟩
    exact ⟨⟨hk₁, hc₁, fun _ _ _ xy xz =>
      (ports f).injective (G.bond_unique (bonds xy) (bonds xz))⟩, hk₂, bonds, hc₂⟩
  · rintro ⟨⟨hk₁, hc₁, _⟩, hk₂, bonds, hc₂⟩
    obtain ⟨kr, ks⟩ := hk.mpr ⟨hk₁, hk₂⟩
    obtain ⟨mr, ms⟩ := chem.mpr ⟨hc₁, hc₂⟩
    exact ⟨⟨kr, (hb.mpr bonds).1, hs.mpr mr⟩, ks, (hb.mpr bonds).2, ht.mpr ms⟩

private theorem product_composite (r : Rule V) (s : Rule W) (k : Overlap V W) (h : Admissible r s k)
    (f : Carrier k ↪ X) (G : Graph X) :
    productAt s ((right k).trans f) (productAt r ((left k).trans f) G) =
      productAt (composite r s k h) f G := by
  unfold productAt
  congr 1
  funext j p
  by_cases h : ∃ x, f x = j
  · obtain ⟨x, rfl⟩ := h
    simp only [spread_trans, spread_at]
    exact local_product _ _ _
  · simp [spread_trans, spread_out _ _ _ h, writeSite]

abbrev Mixture (X : Type) := Graph X →₀ ℤ
abbrev Operator (X : Type) := Module.End ℤ (Mixture X)

/-- The partial linear operator at a prescribed injective vertex map. -/
def placed (r : Rule V) (f : V ↪ X) : Operator X :=
  Finsupp.lsum ℤ fun G => if Preserves (lhs r) G f then Finsupp.lsingle (productAt r f G) else 0

private theorem placed_single (r : Rule V) (f : V ↪ X) (G : Graph X) (c : ℤ) :
    placed r f (Finsupp.single G c) =
      if Preserves (lhs r) G f then Finsupp.single (productAt r f G) c else 0 := by
  rw [placed, Finsupp.lsum_single]
  split <;> rfl

private theorem placed_mul (r : Rule V) (s : Rule W) (k : Overlap V W) (f : Carrier k ↪ X) :
    placed s ((right k).trans f) * placed r ((left k).trans f) =
      if h : Admissible r s k then placed (composite r s k h) f else 0 := by
  apply Finsupp.lhom_ext
  intro G c
  rw [mul_apply_eq_comp, placed_single]
  have h := matches_composite r s k f G
  by_cases hr : Preserves (lhs r) G ((left k).trans f) <;>
    by_cases hs : Preserves (lhs s) (productAt r ((left k).trans f) G) ((right k).trans f) <;>
    by_cases ha : Admissible r s k <;> simp_all [placed_single, product_composite]

def action [Fintype V] (X : Type) [Fintype X] (r : Rule V) : Operator X :=
  ∑ f : V ↪ X, placed r f

theorem action_coefficient [Fintype V] [Fintype X] (r : Rule V) (G H : Graph X) :
    (action X r (Finsupp.single G 1)) H =
      ((Finset.univ.filter (fun f => Preserves (lhs r) G f ∧ productAt r f G = H)).card : ℤ) := by
  rw [action, LinearMap.sum_apply, Finsupp.finsetSum_apply, ← Finset.sum_boole]
  apply Finset.sum_congr rfl
  intro f _
  by_cases hm : Preserves (lhs r) G f <;> by_cases hp : productAt r f G = H <;>
    simp [placed_single, hm, hp]

theorem step_iff_positive_action (S : RuleScheme) (G H : Species S) :
    Step S G H ↔ ∃ r ∈ S.rules, ∃ K : Graph (Fin G.1.val), (⟨G.1, K⟩ : Species S) = H ∧
      0 < (action _ r.2 (Finsupp.single G.2 1)) K := by
  simp only [action_coefficient, Nat.cast_pos, Finset.card_pos, Finset.Nonempty,
    Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨r, hr, e, rfl⟩
    exact ⟨r, hr, _, rfl, e.val, e.property, rfl⟩
  · rintro ⟨r, hr, K, rfl, f, hf, rfl⟩
    exact ⟨r, hr, ⟨f, hf⟩, rfl⟩

/-- The sequential action decomposes over all admissible partial overlaps of the
two finite patterns. Each labelled pair of placements is counted exactly once. -/
theorem action_mul [Fintype V] [Fintype W] (X : Type) [Fintype X] (r : Rule V) (s : Rule W) :
    action X s * action X r =
      ∑ k : Overlap V W, if h : Admissible r s k then action X (composite r s k h) else 0 := by
  let term (p : (V ↪ X) × (W ↪ X)) := placed s p.2 * placed r p.1
  calc
    _ = ∑ p, term p := by
      simp only [action, Finset.mul_sum, Finset.sum_mul, Fintype.sum_prod_type, term]
    _ = ∑ z : Σ k : Overlap V W, Carrier k ↪ X, term (placementEquiv z) :=
      (Equiv.sum_comp placementEquiv term).symm
    _ = _ := by
      rw [Fintype.sum_sigma]
      apply Finset.sum_congr rfl
      intro k _
      change (∑ f : Carrier k ↪ X, placed s ((right k).trans f) * placed r ((left k).trans f)) = _
      simp_rw [placed_mul]
      split <;> simp_all [action]

/-- A rule is represented simultaneously on every finite labelled carrier. -/
abbrev OperatorFamily := ∀ n : ℕ, Operator (Fin n)

def ruleFamily [Fintype V] (r : Rule V) : OperatorFamily := fun n => action (Fin n) r

private theorem family_mul [Fintype V] [Fintype W] (r : Rule V) (s : Rule W) :
    ruleFamily s * ruleFamily r =
      ∑ k : Overlap V W, if h : Admissible r s k then ruleFamily (composite r s k h) else 0 := by
  funext n
  rw [Finset.sum_apply]
  change action (Fin n) s * action (Fin n) r = _
  rw [action_mul]
  apply Finset.sum_congr rfl
  intro k _
  split <;> rfl

private def generators : Set OperatorFamily :=
  {a | a = 1 ∨ ∃ (V : Type) (h : Fintype V) (r : Rule V), a = @ruleFamily V h r}

/-- Integral linear combinations of the identity and single-rule families. -/
def ruleSpan := Submodule.span ℤ generators

private theorem family_mem [Fintype V] (r : Rule V) : ruleFamily r ∈ ruleSpan :=
  Submodule.subset_span (Or.inr ⟨V, inferInstance, r, rfl⟩)

private theorem span_mul {a b : OperatorFamily} (ha : a ∈ ruleSpan) (hb : b ∈ ruleSpan) :
    a * b ∈ ruleSpan := by
  induction ha using Submodule.span_induction with
  | mem a ha =>
    induction hb using Submodule.span_induction with
    | mem b hb =>
      rcases ha with rfl | ⟨W, _, s, rfl⟩
      · rw [one_mul]; exact Submodule.subset_span hb
      rcases hb with rfl | ⟨V, _, r, rfl⟩
      · simpa using family_mem s
      rw [family_mul]
      apply Submodule.sum_mem
      intro k _
      split
      · exact family_mem _
      · exact ruleSpan.zero_mem
    | zero => simp
    | add _ _ _ _ h₁ h₂ => simpa [mul_add] using ruleSpan.add_mem h₁ h₂
    | smul c _ _ h => rw [mul_smul_comm]; exact ruleSpan.smul_mem c h
  | zero => simp
  | add _ _ _ _ h₁ h₂ => simpa [add_mul] using ruleSpan.add_mem h₁ h₂
  | smul c _ _ h => rw [smul_mul_assoc]; exact ruleSpan.smul_mem c h

/-- Elements of the concrete rule algebra are equal iff their actions agree at every size.
The overlap formula proves closure of the linear span itself. -/
def ruleAlgebra : Subalgebra ℤ OperatorFamily :=
  ruleSpan.toSubalgebra (Submodule.subset_span (Or.inl rfl)) (fun _ _ => span_mul)

def ruleAtom [Fintype V] (r : Rule V) : ruleAlgebra := ⟨ruleFamily r, family_mem r⟩

theorem basis_product [Fintype V] [Fintype W] (r : Rule V) (s : Rule W) :
    ruleAtom s * ruleAtom r =
      ∑ k : Overlap V W, if h : Admissible r s k then ruleAtom (composite r s k h) else 0 := by
  apply Subtype.ext
  change ruleFamily s * ruleFamily r = _
  change ruleFamily s * ruleFamily r = ruleAlgebra.val _
  rw [family_mul, map_sum]
  apply Finset.sum_congr rfl
  intro k _
  split <;> rfl

theorem rule_mul_assoc (a b c : ruleAlgebra) : (a * b) * c = a * (b * c) := mul_assoc _ _ _

/-- Evaluation at a host size is an integral algebra homomorphism. -/
def represent (n : ℕ) : ruleAlgebra →ₐ[ℤ] Operator (Fin n) :=
  (Pi.evalAlgHom ℤ _ n).comp ruleAlgebra.val

theorem represent_atom [Fintype V] (n : ℕ) (r : Rule V) :
    represent n (ruleAtom r) = action (Fin n) r := rfl

theorem represent_mul (n : ℕ) (a b : ruleAlgebra) :
    represent n (a * b) = represent n a * represent n b := map_mul _ _ _

/-- A labelled event records the injective placement and its actual product. -/
def ReactionInstance (r : Rule V) (G : Graph X) :=
  {z : (V ↪ X) × Graph X // Preserves (lhs r) G z.1 ∧ productAt r z.1 G = z.2}

def instanceEquiv (r : Rule V) (G : Graph X) : ReactionInstance r G ≃ Embedding (lhs r) G where
  toFun p := ⟨p.val.1, p.property.1⟩
  invFun e := ⟨(e.val, productAt r e.val G), e.property, rfl⟩
  left_inv p := Subtype.ext (Prod.ext rfl p.property.2)
  right_inv _ := rfl

instance [Fintype V] [Fintype X] (r : Rule V) (G : Graph X) : Fintype (ReactionInstance r G) :=
  Fintype.ofEquiv _ (instanceEquiv r G).symm

theorem instance_count [Fintype V] [Fintype X] (r : Rule V) (G : Graph X) :
    Fintype.card (ReactionInstance r G) = Fintype.card (Embedding (lhs r) G) :=
  Fintype.card_congr (instanceEquiv r G)

/-- A pattern automorphism preserves its typed sites and bonds in both directions. -/
abbrev Automorphism (P : Graph V) := {a : Equiv.Perm V //
  Preserves P P a.toEmbedding ∧ Preserves P P a.symm.toEmbedding}

private def relabel {P : Graph V} {G : Graph X} (e : Embedding P G) (a : Automorphism P) :
    Embedding P G := composeEmbedding ⟨a.val.toEmbedding, a.property.1⟩ e

private def imageRel (P : Graph V) (G : Graph X) : Setoid (Embedding P G) where
  r e f := ∃ a : Automorphism P, relabel e a = f
  iseqv := by
    refine ⟨fun e => ?_, ?_, ?_⟩
    · have hid : Preserves P P (Equiv.refl V).toEmbedding :=
        ⟨fun _ => rfl, fun _ _ h => h, fun _ _ => Or.inr rfl⟩
      exact ⟨⟨Equiv.refl V, hid, hid⟩, rfl⟩
    · rintro e _ ⟨a, rfl⟩
      refine ⟨⟨a.val.symm, a.property.2, a.property.1⟩, Subtype.ext ?_⟩
      ext i
      exact congrArg e.val (a.val.apply_symm_apply i)
    · rintro e _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
      refine ⟨⟨b.val.trans a.val, ?_, ?_⟩, rfl⟩
      · exact (composeEmbedding (P := P) (G := P) (H := P)
          ⟨b.val.toEmbedding, b.property.1⟩ ⟨a.val.toEmbedding, a.property.1⟩).property
      · exact (composeEmbedding (P := P) (G := P) (H := P)
          ⟨a.val.symm.toEmbedding, a.property.2⟩ ⟨b.val.symm.toEmbedding, b.property.2⟩).property

/-- An unlabelled occurrence in the host forgets exactly the labelling of the
embedded pattern, retaining its specified states and bonds. -/
abbrev ImageSubgraph (P : Graph V) (G : Graph X) := Quotient (imageRel P G)

private def labelImage (P : Graph V) (G : Graph X) (z : ImageSubgraph P G × Automorphism P) :
    Embedding P G := relabel z.1.out z.2

private theorem labelImage_class (P : Graph V) (G : Graph X) (q : ImageSubgraph P G)
    (a : Automorphism P) : Quotient.mk (imageRel P G) (labelImage P G (q, a)) = q :=
  (Quotient.sound (s := imageRel P G) (show (imageRel P G).r q.out _ from ⟨a, rfl⟩)).symm.trans
    q.out_eq

/-- Injectivity of the vertex placement makes the relabelling action free. -/
def imageAutEquiv (P : Graph V) (G : Graph X) :
    ImageSubgraph P G × Automorphism P ≃ Embedding P G := by
  apply Equiv.ofBijective (labelImage P G)
  constructor
  · rintro ⟨q, a⟩ ⟨u, b⟩ h
    have eq := congrArg (Quotient.mk (imageRel P G)) h
    rw [labelImage_class, labelImage_class] at eq
    subst u
    congr 1
    apply Subtype.ext
    ext i
    exact q.out.val.injective (congrArg (fun e : Embedding P G => e.val i) h)
  · intro e
    let q := Quotient.mk (imageRel P G) e
    obtain ⟨a, ha⟩ := Quotient.exact (s := imageRel P G) (Quotient.out_eq q)
    exact ⟨(q, a), ha⟩

theorem embedding_symmetry_factor [Fintype V] [Fintype X] (P : Graph V) (G : Graph X) :
    Fintype.card (Embedding P G) = Fintype.card (ImageSubgraph P G) * Fintype.card (Automorphism P) := by
  rw [← Fintype.card_prod]
  exact Fintype.card_congr (imageAutEquiv P G).symm

open ChemPaperLib.Composition.StochasticPetri ChemPaperLib.Composition.PetriNet

/-- One monomolecular channel per labelled event consumes the host and produces
the rewritten graph, including all the unmatched context. -/
def instanceNetwork [Fintype V] [Fintype X] (r : Rule V) (G : Graph X) (k : ℝ) (hk : 0 ≤ k) :
    Network (Graph X) (ReactionInstance r G) where
  input S _ := (Pi.single G 1 : Marking (Graph X)) S
  output S p := (Pi.single p.val.2 1 : Marking (Graph X)) S
  rate _ := k
  rate_nonneg _ := hk

theorem instance_activity [Fintype V] [Fintype X] (r : Rule V) (G : Graph X) (k : ℝ) (hk : 0 ≤ k)
    (x : Marking (Graph X)) :
    activity (instanceNetwork r G k hk) x = Fintype.card (Embedding (lhs r) G) * (k * x G) := by
  have h (p : ReactionInstance r G) :
      propensity (instanceNetwork r G k hk) x p = k * x G :=
    propensity_monomolecular (instanceNetwork r G k hk) x p G rfl
  simp [activity, h, instance_count]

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

/-- The shared true port would have two distinct partners, one from each dimer. -/
theorem dimer_first_overlap_not_admissible : ¬ Admissible dimerRule dimerRule dimerFirstOverlap := by
  intro h
  let k := dimerFirstOverlap
  have shared : left k 0 = right k 0 := Quotient.sound rfl
  have distinct : left k 1 ≠ right k 1 := fun e => Bool.false_ne_true
    (congrArg Prod.snd (Quotient.exact e : ((1 : Fin 2), false) = (1, true)))
  have bond : dimerRule.bond.Adj (0, true) (1, true) := dimer_bond false false
  have hl : (mergedBond dimerRule dimerRule k).Adj (left k 0, true) (left k 1, true) :=
    Or.inl ((SimpleGraph.map_adj_apply (f := ports (left k))).mpr bond)
  have hr : (mergedBond dimerRule dimerRule k).Adj (left k 0, true) (right k 1, true) := by
    rw [shared]
    exact Or.inr ((SimpleGraph.map_adj_apply (f := ports (right k))).mpr bond)
  exact distinct (congrArg Prod.fst (h.2.2 hl hr))

private def atAgent (j : X) : Fin 1 ↪ X := Equiv.embeddingUnique.symm j

private theorem kinase_at (j : Fin 2) (a b : Bool) :
    Preserves (lhs kinase) (dimer a b) (atAgent j) ↔ (if j = 0 then a else b) = false := by
  constructor
  · intro h
    have hx := h.2.2 0 false
    change some false = none ∨ some false = some (if j = 0 then a else b) at hx
    exact (Option.some.inj (hx.resolve_left (by decide))).symm
  · intro h
    refine ⟨fun _ => rfl, bot_le, fun i p => ?_⟩
    cases p with
    | false => exact Or.inr (congrArg some h.symm)
    | true => exact Or.inl rfl

private theorem edit_atAgent (j i : X) (p : Port) :
    spread (atAgent j) (fun v => kinase.edit v p) none i =
      if i = j then kinase.edit 0 p else none := by
  by_cases h : i = j
  · subst i
    simp only [↓reduceIte]
    exact spread_at (atAgent j) _ none 0
  · simp only [h, ↓reduceIte]
    exact spread_out _ _ _ (fun ⟨_, he⟩ => h he.symm)

private theorem kinase_product (j : Fin 2) (a b : Bool) :
    productAt kinase (atAgent j) (dimer a b) =
      if j = 0 then dimer true b else dimer a true := by
  fin_cases j
  all_goals
    first | change productAt kinase (atAgent 0) (dimer a b) = dimer true b
          | change productAt kinase (atAgent 1) (dimer a b) = dimer a true
    unfold productAt dimer
    congr 1
    funext i p
    rw [edit_atAgent]
    fin_cases i <;> cases p <;> norm_num [kinase, writeSite]

def kinaseScheme : RuleScheme := ⟨2, {⟨1, kinase⟩}⟩

private def onDimer (G : Graph (Fin 2)) : Species kinaseScheme := ⟨⟨2, by decide⟩, G⟩

def dimerSpecies (a b : Bool) : Species kinaseScheme := onDimer (dimer a b)

private theorem kinase_step (j : Fin 2) (a b : Bool) (h : (if j = 0 then a else b) = false) :
    Step kinaseScheme (dimerSpecies a b) (if j = 0 then dimerSpecies true b else dimerSpecies a true) := by
  refine ⟨⟨1, kinase⟩, Finset.mem_singleton_self _, ⟨atAgent j, (kinase_at j a b).mpr h⟩, ?_⟩
  change onDimer (productAt kinase (atAgent j) (dimer a b)) = _
  rw [kinase_product]
  split <;> rfl

theorem dimer_reachability : reachable kinaseScheme {dimerSpecies false false} =
    Set.range (fun ab : Bool × Bool => dimerSpecies ab.1 ab.2) := by
  apply Set.Subset.antisymm
  · apply (seeded _ _).lfp_le
    rintro G (h | h | ⟨_, ⟨⟨a, b⟩, rfl⟩, r, hr, e, rfl⟩)
    · exact ⟨(false, false), h.symm⟩
    · exact h
    · obtain rfl := Finset.mem_singleton.mp hr
      obtain ⟨j, hj⟩ := (Equiv.embeddingUnique (α := Fin 1) (β := Fin 2)).symm.surjective e.val
      change ∃ ab : Bool × Bool, dimerSpecies ab.1 ab.2 =
        onDimer (productAt kinase e.val (dimer a b))
      change atAgent j = e.val at hj
      rw [← hj, kinase_product]
      split
      · exact ⟨(true, b), rfl⟩
      · exact ⟨(a, true), rfl⟩
  · rintro _ ⟨⟨a, b⟩, rfl⟩
    apply (reachable_iff_derivation _ _ _).mpr
    refine ⟨_, Set.mem_singleton _, ?_⟩
    have l : Step _ (dimerSpecies false false) (dimerSpecies true false) := kinase_step 0 _ _ rfl
    have r (c : Bool) : Step _ (dimerSpecies c false) (dimerSpecies c true) := kinase_step 1 _ _ rfl
    cases a <;> cases b
    · exact .refl
    · exact .single (r false)
    · exact .single l
    · exact (Relation.ReflTransGen.single l).tail (r true)

theorem dimer_reachable_count : (reachable kinaseScheme {dimerSpecies false false}).ncard = 4 := by
  have h : Injective (fun ab : Bool × Bool => dimerSpecies ab.1 ab.2) := by
    rintro ⟨a, b⟩ ⟨c, d⟩ e
    have he : dimer a b = dimer c d := eq_of_heq (Sigma.mk.inj e).2
    exact Prod.ext (Option.some.inj (congrArg (fun G => Graph.state G 0 false) he))
      (Option.some.inj (congrArg (fun G => Graph.state G 1 false) he))
  rw [dimer_reachability, Set.ncard_range_of_injective h]
  simp [Nat.card_eq_fintype_card]

theorem dimer_embedding_count :
    Fintype.card (Embedding (lhs kinase) (dimer false false)) = 2 := by
  let e : Fin 2 ≃ Embedding (lhs kinase) (dimer false false) :=
    { toFun := fun j => ⟨atAgent j, (kinase_at _ _ _).mpr (by simp)⟩
      invFun := fun f => f.val 0
      left_inv := fun _ => rfl
      right_inv := fun f => Subtype.ext (Equiv.embeddingUnique.symm_apply_apply f.val) }
  exact (Fintype.card_congr e.symm).trans (Fintype.card_fin 2)

theorem dimer_matches_proper (e : Embedding (lhs kinase) (dimer false false)) :
    ¬ Surjective e.val := by
  intro h
  have := Fintype.card_le_of_surjective _ h
  simp at this

theorem dimer_instance_count : Fintype.card (ReactionInstance kinase (dimer false false)) = 2 := by
  rw [instance_count, dimer_embedding_count]

theorem dimer_activity (k : ℝ) (hk : 0 ≤ k) (x : Marking (Graph (Fin 2))) :
    activity (instanceNetwork kinase (dimer false false) k hk) x = 2 * (k * x (dimer false false)) := by
  rw [instance_activity, dimer_embedding_count]
  norm_num

/-- No vertices of the two patterns are identified. -/
def disjointOverlap (V W : Type) : Overlap V W :=
  ⟨⊥, fun _ _ h => Sum.inl.inj (Quotient.exact h), fun _ _ h => Sum.inr.inj (Quotient.exact h)⟩

/-- Both copies of the single kinase vertex are identified. -/
def coincidentOverlap : Overlap (Fin 1) (Fin 1) :=
  ⟨⊤, fun _ _ _ => Subsingleton.elim _ _, fun _ _ _ => Subsingleton.elim _ _⟩

private theorem single_edit (f : Fin 1 ↪ X) (x : X) (p : Port) :
    editAt kinase f x p = if x = f 0 then kinase.edit 0 p else none := by
  obtain ⟨j, rfl⟩ := (Equiv.embeddingUnique (α := Fin 1) (β := X)).symm.surjective f
  exact edit_atAgent j x p

theorem kinase_admissible (k : Overlap (Fin 1) (Fin 1)) :
    Admissible kinase kinase k ↔ k = disjointOverlap _ _ := by
  constructor
  · intro h
    have hn : left k 0 ≠ right k 0 := by
      intro he
      have bad := h.2.1 (left k 0) false
      simp only [single_edit, he, ↓reduceIte] at bad
      exact Bool.noConfusion bad
    apply Subtype.ext
    apply Setoid.ext
    intro a b
    change _ ↔ a = b
    rw [← Quotient.eq]
    constructor
    · intro eq
      cases a with
      | inl i =>
        cases b with
        | inl j => exact congrArg Sum.inl (Subsingleton.elim i j)
        | inr j =>
          change left k i = right k j at eq
          rw [Subsingleton.elim i 0, Subsingleton.elim j 0] at eq
          exact (hn eq).elim
      | inr i =>
        cases b with
        | inr j => exact congrArg Sum.inr (Subsingleton.elim i j)
        | inl j =>
          change right k i = left k j at eq
          rw [Subsingleton.elim i 0, Subsingleton.elim j 0] at eq
          exact (hn eq.symm).elim
    · rintro rfl
      rfl
  · rintro rfl
    refine ⟨fun _ _ _ => rfl, fun x p => ?_, ?_⟩
    · have hn : left (disjointOverlap (Fin 1) (Fin 1)) 0 ≠ right _ 0 :=
        fun h => Sum.inl_ne_inr (Quotient.exact h)
      rw [single_edit, single_edit]
      split <;> split <;> simp_all [compatible, kinase]
    · simp [mergedBond, kinase]

theorem kinase_overlaps :
    ¬ Admissible kinase kinase coincidentOverlap ∧
      Admissible kinase kinase (disjointOverlap (Fin 1) (Fin 1)) := by
  refine ⟨fun h => ?_, (kinase_admissible _).mpr rfl⟩
  have bad := h.2.1 (left coincidentOverlap 0) false
  have he : left coincidentOverlap 0 = right coincidentOverlap 0 := Quotient.sound trivial
  simp only [single_edit, he, ↓reduceIte] at bad
  exact Bool.noConfusion bad

/-- The entire square is one disjoint composite rule in the algebra. -/
theorem kinase_square :
    ruleAtom kinase * ruleAtom kinase =
      ruleAtom (composite kinase kinase (disjointOverlap _ _) kinase_overlaps.2) := by
  rw [basis_product, Finset.sum_eq_single (disjointOverlap _ _)]
  · simp [kinase_overlaps.2]
  · intro k _ hn
    simp [(kinase_admissible k).not.mpr hn]
  · simp

private theorem kinase_action (a b : Bool) :
    action (Fin 2) kinase (Finsupp.single (dimer a b) 1) =
      (if a = false then Finsupp.single (dimer true b) 1 else 0) +
      (if b = false then Finsupp.single (dimer a true) 1 else 0) := by
  rw [action, LinearMap.sum_apply, ← Equiv.sum_comp (Equiv.embeddingUnique (α := Fin 1) (β := Fin 2)).symm]
  rw [Fin.sum_univ_two]
  change placed kinase (atAgent 0) _ + placed kinase (atAgent 1) _ = _
  simp [placed_single, kinase_at, kinase_product]

/-- The two orders of the two disjoint matches produce the same doubly
phosphorylated dimer with coefficient two. -/
theorem dimer_composition :
    ((action (Fin 2) kinase * action (Fin 2) kinase) (Finsupp.single (dimer false false) 1))
      (dimer true true) = 2 := by
  simp [mul_apply_eq_comp, kinase_action]

/-- Swapping the two agents fixes the basal bonded pattern. Its two labelled
self-embeddings describe one unlabelled occurrence. -/
theorem dimer_symmetry :
    Fintype.card (Automorphism (dimer false false)) = 2 ∧
    Fintype.card (ImageSubgraph (dimer false false) (dimer false false)) = 1 := by
  let P := dimer false false
  have hp (f : Fin 2 ↪ Fin 2) : Preserves P P f := by
    refine ⟨fun _ => rfl, fun _ _ h => ⟨h.1, h.2.1, f.injective.ne h.2.2⟩, fun i p => Or.inr ?_⟩
    simp [P, dimer]
  have ha : Fintype.card (Automorphism P) = 2 := by
    rw [Fintype.card_congr (Equiv.subtypeUnivEquiv (fun f : Equiv.Perm (Fin 2) =>
      And.intro (hp f.toEmbedding) (hp f.symm.toEmbedding))), Fintype.card_perm]
    decide
  refine ⟨ha, ?_⟩
  have he : Fintype.card (Embedding P P) = 2 := by
    rw [Fintype.card_congr (Equiv.subtypeUnivEquiv hp), Fintype.card_embedding_eq]
    decide
  have hf := embedding_symmetry_factor P P
  change Fintype.card (ImageSubgraph P P) = 1
  simp only [← Nat.card_eq_fintype_card] at ha he hf ⊢
  rw [ha, he] at hf
  omega

end
end ChemPaperLib.Composition.RuleSchemes
