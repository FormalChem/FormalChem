module
public import Chemlib.Composition.SymmetricMonoidalNetworks
public import Chemlib.Kinetics.MassAction
public import Mathlib.LinearAlgebra.Finsupp.Pi
public import Mathlib.CategoryTheory.PathCategory.Basic
public import Mathlib.CategoryTheory.Category.RelCat
/-!
# Gray-boxing and steady-state black-boxing
Baez and Pollard, *A compositional framework for reaction networks* (2017),
doi:10.1142/S0129055X17500283.
## Physical Scope
The species, reactions and interfaces are finite. Both port maps are arbitrary.
Concentrations and signed currents are real, and each mass-action transition
has natural-number stoichiometry and a constant rate coefficient. The algebraic
laws allow arbitrary real coefficients, including ordinary positive chemical
rates. The closed formula for the reversible chain requires the sum of the two
rate constants out of the intermediate species to be nonzero.
- Quantities use the units and types declared by this module.
- Positivity and regularity hypotheses mark its admissible regime.
- Equations follow the stated coordinates and constitutive conventions.
- Results cover the finite or asymptotic regime in their hypotheses.
- Behavior outside those hypotheses is not inferred by these results.
-/
@[expose] public section
namespace FormalChem.Composition.BlackBoxing
open Chemlib.Kinetics
open Chemlib.Composition.SymmetricMonoidalNetworks (Cospan)
open Chemlib.Composition.OpenNetworks (Network Side)
open Chemlib.Composition.StoichiometricMonoid (Complex)
noncomputable section
attribute [local instance] Network.finitePlace Network.finiteTransition
attribute [local instance 10] Fintype.ofFinite Classical.decEq
variable {X Y Z U V P Q T : Type}
/-- Real-valued state on the internal places. -/
abbrev State (P : Type) := P → ℝ
/-- Concentration and flow at a boundary. -/
abbrev Boundary (X : Type) := State X × State X
/-- Push a flux forward by summing the currents on each fiber. -/
abbrev push [Finite X] [Finite P] (i : X → P) := FunOnFinite.linearMap ℝ ℝ i
private theorem push_comp [Finite X] [Finite Y] [Finite Z] (f : X → Y) (g : Y → Z)
    (v : State X) : push (g ∘ f) v = push g (push f v) :=
  DFunLike.congr_fun (FunOnFinite.linearMap_comp ℝ ℝ f g) v
/-- Generate exactly the port identifications of a serial composite. -/
inductive Seam (f : Y → P) (g : Y → Q) : P ⊕ Q → P ⊕ Q → Prop
  | port (y : Y) : Seam f g (.inl (f y)) (.inr (g y))
/-- Quotient identifying matching output and input places. -/
abbrev Glue (f : Y → P) (g : Y → Q) := Quot (Seam f g)
/-- Inclusion of the upstream places. -/
abbrev left (f : Y → P) (g : Y → Q) (p : P) : Glue f g := Quot.mk _ (.inl p)
/-- Inclusion of the downstream places. -/
abbrev right (f : Y → P) (g : Y → Q) (q : Q) : Glue f g := Quot.mk _ (.inr q)
instance {f : Y → P} {g : Y → Q} [Finite P] [Finite Q] : Finite (Glue f g) :=
  Finite.of_surjective (Quot.mk _) Quot.mk_surjective
private theorem seam_eq (f : Y → P) (g : Y → Q) (y : Y) :
    left f g (f y) = right f g (g y) := Quot.sound (.port y)

private def descend {f : Y → P} {g : Y → Q} {A : Type*}
    (a : P → A) (b : Q → A) (h : ∀ y, a (f y) = b (g y)) : Glue f g → A :=
  Quot.lift (Sum.elim a b) (by rintro _ _ ⟨y⟩; exact h y)

private theorem basis_ext {A E : Type*} [Finite A] [AddCommGroup E] [Module ℝ E]
    {l r : (A → ℝ) →ₗ[ℝ] E} (h : ∀ a, l (Pi.single a 1) = r (Pi.single a 1)) : l = r := by
  apply LinearMap.pi_ext
  intro a x
  have hs : Pi.single a x = x • (Pi.single a 1 : A → ℝ) := by
    ext j
    by_cases e : j = a <;> simp [e]
  rw [hs, map_smul, map_smul, h]
/-- Exactness at the glued species: opposite residuals come from a single
interface current, even when a boundary map identifies several ports. -/
theorem interface_current [Finite P] [Finite Q] [Finite Y] (f : Y → P) (g : Y → Q)
    (a : State P) (b : State Q) :
    push (left f g) a + push (right f g) b = 0 ↔
      ∃ j : State Y, push f j = a ∧ -(push g j) = b := by
  -- In the quotient by interface currents the two species basis vectors at each
  -- port agree. Descend these basis vectors along the pushout and extend linearly.
  let d := (push f).prod (-(push g))
  let K := LinearMap.range d
  let u := K.mkQ.comp (LinearMap.inl ℝ (State P) (State Q))
  let v := K.mkQ.comp (LinearMap.inr ℝ (State P) (State Q))
  let col := descend (f := f) (g := g) (fun p => u (Pi.single p 1))
    (fun q => v (Pi.single q 1)) (by
      intro y
      apply (Submodule.Quotient.eq K).2
      refine ⟨Pi.single y 1, ?_⟩
      simp [d])
  let h := ReactionNetwork.columnMap col
  have hl : h.comp (push (left f g)) = u := by
    apply basis_ext
    intro p
    simp [h, col, descend]
  have hr : h.comp (push (right f g)) = v := by
    apply basis_ext
    intro q
    simp [h, col, descend]
  constructor
  · intro hz
    have hk : K.mkQ (a,b) = 0 := calc
      K.mkQ (a,b) = u a + v b := by
        change _ = K.mkQ (a,0) + K.mkQ (0,b)
        rw [← map_add]; simp
      _ = h (push (left f g) a + push (right f g) b) := by
        rw [map_add, ← hl, ← hr]; rfl
      _ = 0 := by rw [hz, map_zero]
    obtain ⟨j, hj⟩ := (Submodule.Quotient.mk_eq_zero K).1 hk
    exact ⟨j, congrArg Prod.fst hj, congrArg Prod.snd hj⟩
  · rintro ⟨j, rfl, rfl⟩
    rw [map_neg, ← push_comp, ← push_comp]
    have eq : left f g ∘ f = right f g ∘ g := funext (seam_eq f g)
    rw [eq, add_neg_cancel]

/-- A vector field and its two boundary maps. -/
structure Dynamics (X Y P : Type) where
  /-- Input port map. -/
  input : X → P
  /-- Output port map. -/
  output : Y → P
  /-- Internal vector field. -/
  field : State P → State P

/-- Serial connection along the common boundary. -/
def serial [Finite P] [Finite Q] (n : Dynamics X Y P) (m : Dynamics Y Z Q) :
    Dynamics X Z (Glue n.output m.input) :=
  let l := left n.output m.input
  let r := right n.output m.input
  ⟨l ∘ n.input, r ∘ m.output, fun c => push l (n.field (c ∘ l)) + push r (m.field (c ∘ r))⟩

/-- Parallel dynamics on disjoint places. -/
def tensor [Finite P] [Finite Q] (n : Dynamics X Y P) (m : Dynamics U V Q) :
    Dynamics (X ⊕ U) (Y ⊕ V) (P ⊕ Q) :=
  ⟨Sum.map n.input m.input, Sum.map n.output m.output, fun c =>
    push Sum.inl (n.field (c ∘ Sum.inl)) + push Sum.inr (m.field (c ∘ Sum.inr))⟩

/-- Zero-field dynamics with the specified port maps. -/
def wire (i : X → P) (o : Y → P) : Dynamics X Y P := ⟨i, o, fun _ => 0⟩

/-- Inflows enter with positive sign and outflows with negative sign. -/
def blackBox [Finite X] [Finite Y] [Finite P] (n : Dynamics X Y P)
    (x : Boundary X) (y : Boundary Y) : Prop :=
  ∃ c : State P, c ∘ n.input = x.1 ∧ c ∘ n.output = y.1 ∧
    n.field c + push n.input x.2 - push n.output y.2 = 0

/-- Relational composition through a shared boundary. -/
def relComp {A B C : Type} (r : A → B → Prop) (s : B → C → Prop) (a : A) (c : C) :=
  ∃ b, r a b ∧ s b c

/-- Serial connection gives relational composition. -/
theorem blackBox_serial [Finite X] [Finite Y] [Finite Z] [Finite P] [Finite Q]
    (n : Dynamics X Y P) (m : Dynamics Y Z Q) :
    blackBox (serial n m) = relComp (blackBox n) (blackBox m) := by
  let l := left n.output m.input
  let r := right n.output m.input
  funext x z
  apply propext
  have balance (c : State (Glue n.output m.input)) :
      (serial n m).field c + push (serial n m).input x.2 - push (serial n m).output z.2 =
      push l (n.field (c ∘ l) + push n.input x.2) +
      push r (m.field (c ∘ r) - push m.output z.2) := by
    simp only [serial, push_comp, map_add, map_sub, l, r]; abel
  constructor
  · rintro ⟨c, hx, hz, hc⟩
    rw [balance] at hc
    obtain ⟨j, h1, h2⟩ := (interface_current _ _ _ _).1 hc
    refine ⟨⟨(c ∘ l) ∘ n.output, j⟩, ⟨c ∘ l, hx, rfl, ?_⟩, ⟨c ∘ r, ?_, hz, ?_⟩⟩
    · exact sub_eq_zero.mpr h1.symm
    · exact funext fun y => congrArg c (seam_eq _ _ y).symm
    · change m.field (c ∘ r) + push m.input j - push m.output z.2 = 0
      linear_combination (norm := abel) -h2
  · rintro ⟨y, ⟨a, hx, hy, ha⟩, ⟨b, hy', hz, hb⟩⟩
    let c := descend a b (fun t => congrFun (hy.trans hy'.symm) t)
    refine ⟨c, hx, hz, ?_⟩
    rw [balance]
    apply (interface_current _ _ _ _).2
    refine ⟨y.2, (sub_eq_zero.mp ha).symm, ?_⟩
    change -push m.input y.2 = m.field b - push m.output z.2
    linear_combination (norm := abel) -hb

private theorem push_split [Finite P] [Finite Q] (a : State P) (b : State Q) :
    push (Sum.inl : P → P ⊕ Q) a + push Sum.inr b = Sum.elim a b := by
  funext j
  cases j <;> simp [FunOnFinite.linearMap_apply_apply, Finset.sum_filter]

private theorem split_eta (w : P ⊕ Q → ℝ) :
    Sum.elim (w ∘ Sum.inl) (w ∘ Sum.inr) = w := funext (by rintro (_ | _) <;> rfl)

private theorem push_parallel [Finite X] [Finite Y] [Finite P] [Finite Q]
    (f : X → P) (g : Y → Q) (w : State (X ⊕ Y)) :
    push (Sum.map f g) w =
      Sum.elim (push f (w ∘ Sum.inl)) (push g (w ∘ Sum.inr)) := by
  conv_lhs => rw [← split_eta w, ← push_split, map_add, ← push_comp, ← push_comp]
  change push (Sum.inl ∘ f) _ + push (Sum.inr ∘ g) _ = _
  rw [push_comp, push_comp, push_split]

/-- Restriction of boundary values along a port map. -/
def restrictBoundary (i : X → Y) (y : Boundary Y) : Boundary X := (y.1 ∘ i, y.2 ∘ i)

/-- Parallel product of boundary relations. -/
def relTensor (r : Boundary X → Boundary Y → Prop) (s : Boundary U → Boundary V → Prop)
    (x : Boundary (X ⊕ U)) (y : Boundary (Y ⊕ V)) :=
  r (restrictBoundary Sum.inl x) (restrictBoundary Sum.inl y) ∧
  s (restrictBoundary Sum.inr x) (restrictBoundary Sum.inr y)

/-- Parallel dynamics give the product relation. -/
theorem blackBox_tensor [Finite X] [Finite Y] [Finite U] [Finite V] [Finite P] [Finite Q]
    (n : Dynamics X Y P) (m : Dynamics U V Q) :
    blackBox (tensor n m) = relTensor (blackBox n) (blackBox m) := by
  funext x y
  apply propext
  let a := restrictBoundary (Sum.inl : X → X ⊕ U) x
  let b := restrictBoundary (Sum.inr : U → X ⊕ U) x
  let d := restrictBoundary (Sum.inl : Y → Y ⊕ V) y
  let e := restrictBoundary (Sum.inr : V → Y ⊕ V) y
  have bal (c : State (P ⊕ Q)) :
      (tensor n m).field c + push (tensor n m).input x.2 - push (tensor n m).output y.2 = 0 ↔
      (n.field (c ∘ Sum.inl) + push n.input a.2 - push n.output d.2 = 0 ∧
       m.field (c ∘ Sum.inr) + push m.input b.2 - push m.output e.2 = 0) := by
    simp only [tensor, push_parallel, push_split]
    constructor
    · intro h
      exact ⟨funext fun p => congrFun h (.inl p), funext fun q => congrFun h (.inr q)⟩
    · rintro ⟨h, k⟩
      exact funext (by
        rintro (p | q)
        · exact congrFun h p
        · exact congrFun k q)
  constructor
  · rintro ⟨c, hi, ho, h⟩
    obtain ⟨h, k⟩ := (bal c).1 h
    exact ⟨⟨c ∘ Sum.inl, funext fun j => congrFun hi (.inl j),
      funext fun j => congrFun ho (.inl j), h⟩, ⟨c ∘ Sum.inr, funext fun j => congrFun hi (.inr j),
      funext fun j => congrFun ho (.inr j), k⟩⟩
  · rintro ⟨⟨c, hi, ho, h⟩, ⟨c', hi', ho', h'⟩⟩
    exact ⟨Sum.elim c c',
      funext (by
        rintro (j | j)
        · exact congrFun hi j
        · exact congrFun hi' j),
      funext (by
        rintro (j | j)
        · exact congrFun ho j
        · exact congrFun ho' j), (bal _).2 ⟨h, h'⟩⟩

/-- An identity wire imposes equality of boundary data. -/
theorem blackBox_identity [Finite X] :
    blackBox (wire (id : X → X) id) = Eq := by
  funext x y
  apply propext
  simp [blackBox, wire, Prod.ext_iff, sub_eq_zero]

/-- Add rate constants to the upstream decorated cospan. -/
structure Rated (X Y : Type) extends Cospan X Y where
  /-- Rate constant of each reaction. -/
  rate : Rates Transition

/-- The two endpoint occurrences of every transition index its complexes.
Coincident complexes and parallel reactions retain their original fluxes. -/
def kinetics (n : Rated X Y) :
    ReactionNetwork n.Place (n.Transition ⊕ n.Transition) n.Transition where
  complexVec := Sum.elim (fun t => n.stoich .input t) (fun t => n.stoich .output t)
  source := Sum.inl
  target := Sum.inr

/-- Mass-action dynamics associated to a rated network. -/
@[implicit_reducible] def grayBox (n : Rated X Y) : Dynamics X Y n.Place :=
  ⟨n.input, n.output, (kinetics n).massActionVF n.rate⟩

private def vector {A : Type} (s : Complex A) : State A := fun p => s p

private theorem vector_map [Finite P] [Finite Q] (f : P → Q) (s : Complex P) :
    vector (s.mapDomain f) = push f (vector s) := by
  induction s using Finsupp.induction_linear with
  | zero =>
    rw [Finsupp.mapDomain_zero]
    have hv : ∀ {A : Type}, vector (0 : Complex A) = 0 := by intro A; ext; simp [vector]
    rw [hv, hv, map_zero]
  | add a b ha hb =>
    have addv {A : Type} (u v : Complex A) : vector (u + v) = vector u + vector v := by
      ext; simp [vector]
    rw [Finsupp.mapDomain_add, addv, addv, map_add, ha, hb]
  | single a m =>
    have sing {A : Type} (i : A) (k : ℕ) : vector (Finsupp.single i k) = Pi.single i (k : ℝ) := by
      ext j; by_cases h : j = i <;> simp [vector, h]
    rw [Finsupp.mapDomain_single, sing, sing, FunOnFinite.linearMap_piSingle]

private theorem monomial_map [Finite P] [Finite Q] (f : P → Q) (s : Complex P) (c : State Q) :
    monomial (s.mapDomain f) c = monomial s (c ∘ f) := by
  unfold monomial
  rw [← Finsupp.prod_fintype (s.mapDomain f) (fun j k => c j ^ k) (fun _ => pow_zero _),
    ← Finsupp.prod_fintype s (fun j k => (c ∘ f) j ^ k) (fun _ => pow_zero _)]
  exact Finsupp.prod_mapDomain_index (fun _ => pow_zero _) (fun _ _ _ => pow_add ..)

private def contribution [Finite P] (s t : Complex P) (k : ℝ) (c : State P) : State P :=
  (k * monomial s c) • (vector t - vector s)

private theorem contribution_map [Finite P] [Finite Q] (f : P → Q) (s t : Complex P)
    (k : ℝ) (c : State Q) :
    contribution (s.mapDomain f) (t.mapDomain f) k c =
      push f (contribution s t k (c ∘ f)) := by
  simp only [contribution, monomial_map, vector_map, map_smul, map_sub]

private theorem field_sum (n : Rated X Y) (c : State n.Place) :
    (grayBox n).field c = ∑ t, contribution (n.stoich .input t) (n.stoich .output t)
      (n.rate t) c := (kinetics n).massActionVF_eq_sum n.rate c

/-- Disjoint union of reactions followed by the given maps on species. -/
abbrev merge (n : Rated X Y) (m : Rated U V) [Finite T]
    (l : n.Place → T) (r : m.Place → T) {A B : Type} (i : A → T) (o : B → T) : Rated A B where
  Place := T
  Transition := n.Transition ⊕ m.Transition
  stoich s := Sum.elim (fun t => (n.stoich s t).mapDomain l) (fun t => (m.stoich s t).mapDomain r)
  inlet := Function.Embedding.ofIsEmpty
  outlet := Function.Embedding.ofIsEmpty
  input := i
  output := o
  rate := Sum.elim n.rate m.rate

private theorem merge_field (n : Rated X Y) (m : Rated U V) [Finite T]
    (l : n.Place → T) (r : m.Place → T) {A B : Type} (i : A → T) (o : B → T) (c : State T) :
    (grayBox (merge n m l r i o)).field c =
      push l ((grayBox n).field (c ∘ l)) + push r ((grayBox m).field (c ∘ r)) := by
  rw [field_sum, field_sum, field_sum]
  let := Fintype.ofFinite n.Transition
  let := Fintype.ofFinite m.Transition
  simp only [merge]
  rw [Subsingleton.elim (Fintype.ofFinite (n.Transition ⊕ m.Transition)) (inferInstance : Fintype
    (n.Transition ⊕ m.Transition))]
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    contribution_map, map_sum]

/-- Serial composition of rated reaction networks. -/
@[implicit_reducible] def composeRated (n : Rated X Y) (m : Rated Y Z) : Rated X Z :=
  let l := left n.output m.input
  let r := right n.output m.input
  merge n m l r (l ∘ n.input) (r ∘ m.output)

/-- Parallel composition of rated reaction networks. -/
@[implicit_reducible] def tensorRated (n : Rated X Y) (m : Rated U V) : Rated (X ⊕ U) (Y ⊕ V) :=
  merge n m Sum.inl Sum.inr (Sum.map n.input m.input) (Sum.map n.output m.output)

/-- Mass-action dynamics respect serial composition. -/
theorem grayBox_serial (n : Rated X Y) (m : Rated Y Z) :
    grayBox (composeRated n m) = serial (grayBox n) (grayBox m) := by
  apply congrArg (Dynamics.mk _ _)
  exact funext (merge_field n m (left n.output m.input) (right n.output m.input) _ _)

/-- Mass-action dynamics respect parallel composition. -/
theorem grayBox_tensor (n : Rated X Y) (m : Rated U V) :
    grayBox (tensorRated n m) = tensor (grayBox n) (grayBox m) := by
  apply congrArg (Dynamics.mk _ _)
  exact funext (merge_field n m (Sum.inl : n.Place → n.Place ⊕ m.Place) Sum.inr _ _)

/-- Empty chemistry on a wiring cospan. Equivalences include the associator,
unitors and symmetry of finite disjoint union. -/
abbrev ratedWire [Finite P] (i : X → P) (o : Y → P) : Rated X Y where
  Place := P
  Transition := Empty
  stoich _ := Empty.elim
  inlet := Function.Embedding.ofIsEmpty
  outlet := Function.Embedding.ofIsEmpty
  input := i
  output := o
  rate := Empty.elim

/-- A rated wire induces zero-field dynamics. -/
theorem grayBox_wire [Finite P] (i : X → P) (o : Y → P) :
    grayBox (ratedWire i o) = wire i o := by
  apply congrArg (Dynamics.mk _ _)
  funext c
  exact (field_sum (ratedWire i o) c).trans (Finset.sum_of_isEmpty ..)

/-- The identity network induces identity wiring. -/
theorem grayBox_identity [Finite X] :
    grayBox (ratedWire (id : X → X) id) = wire id id := grayBox_wire _ _

private theorem push_equiv [Finite X] [Finite Y] (e : X ≃ Y) (v : State X) :
    push e v = v ∘ e.symm := by
  ext j
  simp [FunOnFinite.linearMap_apply_apply, ← e.eq_symm_apply, Finset.sum_filter]

/-- Boundary behavior of wiring along an equivalence. -/
theorem blackBox_wiring_equiv [Finite X] [Finite Y] (e : X ≃ Y) (x : Boundary X)
    (y : Boundary Y) :
    blackBox (wire e id) x y ↔ restrictBoundary e.symm x = y := by
  constructor
  · rintro ⟨c, hi, ho, h⟩
    change c = y.1 at ho
    have h1 : x.1 ∘ e.symm = y.1 := by
      rw [← hi, ← ho]; funext j; simp [wire]
    exact Prod.ext h1 (by simpa [wire, sub_eq_zero, push_equiv, restrictBoundary] using h)
  · rintro rfl
    exact ⟨x.1 ∘ e.symm, by ext j; simp [wire], rfl, by simp [wire, push_equiv, restrictBoundary]⟩

/-- Serial composition law for reaction behavior. -/
theorem blackBox_reaction_serial [Finite X] [Finite Y] [Finite Z]
    (n : Rated X Y) (m : Rated Y Z) :
    blackBox (grayBox (composeRated n m)) = relComp (blackBox (grayBox n)) (blackBox
      (grayBox m)) := by
  rw [grayBox_serial]; exact blackBox_serial _ _

/-- Tensor law for reaction behavior. -/
theorem blackBox_reaction_tensor [Finite X] [Finite Y] [Finite U] [Finite V]
    (n : Rated X Y) (m : Rated U V) :
    blackBox (grayBox (tensorRated n m)) = relTensor (blackBox (grayBox n)) (blackBox
      (grayBox m)) := by
  rw [grayBox_tensor]; exact blackBox_tensor _ _

/-- One first-order reversible reaction. False labels the left species and
the forward transition; true labels the right species and reverse transition. -/
abbrev reversible (kf kr : ℝ) : Rated Unit Unit where
  Place := Bool
  Transition := Bool
  stoich
    | .input, t => Finsupp.single t 1
    | .output, t => Finsupp.single (!t) 1
  inlet := Function.Embedding.ofIsEmpty
  outlet := Function.Embedding.ofIsEmpty
  input _ := false
  output _ := true
  rate t := if t then kr else kf

private theorem monomial_one [Finite P] (p : P) (c : State P) :
    monomial (Finsupp.single p 1 : Complex P) c = c p := by
  unfold monomial
  rw [← Finsupp.prod_fintype _ (fun j k => c j ^ k) (fun _ => pow_zero _)]
  simp

private theorem reversible_field (kf kr : ℝ) (c : State Bool) (p : Bool) :
    (grayBox (reversible kf kr)).field c p =
      if p then kf * c false - kr * c true else kr * c true - kf * c false := by
  rw [field_sum (reversible kf kr) c]
  rw [Subsingleton.elim (Fintype.ofFinite (reversible kf kr).Transition) Bool.fintype]
  change (∑ t : Bool, contribution (Finsupp.single t 1) (Finsupp.single (!t) 1)
    (if t then kr else kf) c) p = _
  cases p <;> simp [contribution, monomial_one, vector] <;> ring

/-- Boundary law of a reversible reaction. -/
theorem blackBox_reversible (kf kr : ℝ) (x y : Boundary Unit) :
    blackBox (grayBox (reversible kf kr)) x y ↔
      x.2 () = kf * x.1 () - kr * y.1 () ∧ y.2 () = x.2 () := by
  have bal (c : State Bool) :
      (grayBox (reversible kf kr)).field c + push (fun _ : Unit => false) x.2 -
        push (fun _ : Unit => true) y.2 = 0 ↔
        x.2 () = kf * c false - kr * c true ∧ y.2 () = x.2 () := by
    rw [funext_iff, Bool.forall_bool]
    simp only [Pi.sub_apply, Pi.add_apply, Pi.zero_apply, reversible_field,
      FunOnFinite.linearMap_apply_apply]
    simp only [Bool.false_eq_true, ↓reduceIte, Finset.univ_unique, PUnit.default_eq_unit,
      Finset.filter_true, Finset.sum_singleton, Bool.true_eq_false, Finset.filter_false,
        Finset.sum_empty, sub_zero, add_zero]
    constructor <;> rintro ⟨h, k⟩ <;> constructor <;> linarith
  constructor
  · rintro ⟨c, hi, ho, h⟩
    have hi' : c false = x.1 () := congrFun hi ()
    have ho' : c true = y.1 () := congrFun ho ()
    simpa [hi', ho'] using (bal c).1 h
  · intro h
    let c (p : Bool) := if p then y.1 () else x.1 ()
    exact ⟨c, funext (by rintro ⟨⟩; rfl), funext (by rintro ⟨⟩; rfl),
      (bal c).2 (by simpa [c] using h)⟩

/-- Eliminate the intermediate concentration of A ⇌ B ⇌ C. The denominator
is the total first-order rate out of B. Positive chemical rates imply its nonvanishing. -/
theorem reversible_chain (kf kr lf lr : ℝ) (h : kr + lf ≠ 0) (x z : Boundary Unit) :
    blackBox (grayBox (composeRated (reversible kf kr) (reversible lf lr))) x z ↔
      x.2 () = (kf * lf * x.1 () - kr * lr * z.1 ()) / (kr + lf) ∧
      z.2 () = x.2 () := by
  rw [blackBox_reaction_serial]
  simp only [relComp]
  constructor
  · rintro ⟨y, h1, h2⟩
    obtain ⟨hx, hy⟩ := (blackBox_reversible kf kr x y).1 h1
    obtain ⟨hz, hout⟩ := (blackBox_reversible lf lr y z).1 h2
    refine ⟨(eq_div_iff h).2 ?_, hout.trans hy⟩
    linear_combination lf * hx + kr * (hz - hy)
  · rintro ⟨hx, hz⟩
    let b := (kf * x.1 () + lr * z.1 ()) / (kr + lf)
    let y : Boundary Unit := (fun _ => b, x.2)
    refine ⟨y, (blackBox_reversible _ _ _ _).2 ⟨?_, rfl⟩, (blackBox_reversible _ _ _ _).2 ⟨?_, hz⟩⟩
    · dsimp [y, b]; rw [hx]; field_simp; ring
    · dsimp [y, b]; rw [hx]; field_simp; ring

/-- Coordinate changes preserve the two legs and transport the vector field. -/
structure DynIso [Finite P] [Finite Q] (n : Dynamics X Y P) (m : Dynamics X Y Q) where
  /-- Equivalence of species sets. -/
  species : P ≃ Q
  input : species ∘ n.input = m.input
  output : species ∘ n.output = m.output
  field : ∀ c, push species (n.field (c ∘ species)) = m.field c

/-- Gray-boxing respects all rate-preserving relabelings of the upstream networks. -/
def grayBoxIso {n m : Rated X Y}
    (e : Chemlib.Composition.SymmetricMonoidalNetworks.Relabel n.toCospan m.toCospan id id)
    (rate : ∀ t, m.rate (e.t t) = n.rate t) : DynIso (grayBox n) (grayBox m) where
  species := e.p
  input := funext (e.inp)
  output := funext (e.out)
  field c := by
    rw [field_sum, field_sum, map_sum]
    refine Fintype.sum_equiv e.t _ _ (fun t => ?_)
    rw [← e.st .input, ← e.st .output, contribution_map, rate]

/-- Isomorphic dynamical systems have the same boundary behavior. -/
theorem blackBox_iso [Finite X] [Finite Y] [Finite P] [Finite Q]
    {n : Dynamics X Y P} {m : Dynamics X Y Q} (e : DynIso n m) : blackBox n = blackBox m := by
  funext x y
  apply propext
  have he (c : State Q) :
      (c ∘ e.species) ∘ n.input = c ∘ m.input ∧
      (c ∘ e.species) ∘ n.output = c ∘ m.output := by
    simp [Function.comp_assoc, e.input, e.output]
  have balance (c : State Q) :
      n.field (c ∘ e.species) + push n.input x.2 - push n.output y.2 = 0 ↔
      m.field c + push m.input x.2 - push m.output y.2 = 0 := by
    have inj : Function.Injective (push e.species) := by
      intro a b h
      rw [push_equiv, push_equiv] at h
      exact funext fun i => by simpa using congrFun h (e.species i)
    rw [← inj.eq_iff, map_zero, map_sub, map_add, ← push_comp, ← push_comp, e.input,
      e.output, e.field]
  constructor
  · rintro ⟨c, hi, ho, hb⟩
    let c' := c ∘ e.species.symm
    have hc : c' ∘ e.species = c := by ext; simp [c']
    exact ⟨c', (he c').1 ▸ hc ▸ hi, (he c').2 ▸ hc ▸ ho, (balance c').1 (hc ▸ hb)⟩
  · rintro ⟨c, hi, ho, hb⟩
    exact ⟨c ∘ e.species, (he c).1.trans hi, (he c).2.trans ho, (balance c).2 hb⟩

/-! ## Categorical presentation

The generators are individual open systems. A path of generators can be
contracted by an actual pushout, an identity wire can be erased, and internal
labels can be changed. The quotient of the path category by these equations
allows the two semantics to be used as Mathlib functors.
-/

open CategoryTheory
open Chemlib.Composition.SymmetricMonoidalNetworks (OpenNetCat)

/-- A presentation on finite interfaces by cospan representatives. -/
structure Presentation where
  /-- Representatives between two boundaries. -/
  rep : OpenNetCat → OpenNetCat → Type 1
  /-- Identity representative. -/
  unit (x : OpenNetCat) : rep x x
  /-- Composition of representatives. -/
  comp {x y z : OpenNetCat} : rep x y → rep y z → rep x z
  /-- Isomorphism relation on representatives. -/
  iso {x y : OpenNetCat} : rep x y → rep x y → Prop

/-- Boundary object of a presentation. -/
structure Interface (d : Presentation) where
  /-- Port carrier. -/
  ports : OpenNetCat

instance (d : Presentation) : Quiver (Interface d) where
  Hom a b := d.rep a.ports b.ports

/-- Path of length one for a generating representative. -/
abbrev edge {d : Presentation} {a b : OpenNetCat} (f : d.rep a b) :=
  (Paths.of (Interface d)).map (X := ⟨a⟩) (Y := ⟨b⟩) f

/-- Equations identifying equivalent paths of generators. -/
inductive PathEquation (d : Presentation) : HomRel (Paths (Interface d))
  | unit (a : OpenNetCat) : PathEquation d (edge (d.unit a)) (𝟙 _)
  | comp {a b c : OpenNetCat} (f : d.rep a b) (g : d.rep b c) :
      PathEquation d (edge (d.comp f g)) (edge f ≫ edge g)
  | relabel {a b : OpenNetCat} {f g : d.rep a b} (h : d.iso f g) :
      PathEquation d (edge f) (edge g)

/-- Category presented by the path equations. -/
abbrev Presented (d : Presentation) := CategoryTheory.Quotient (PathEquation d)

/-- Object corresponding to a port set. -/
abbrev portObj (d : Presentation) (a : OpenNetCat) : Presented d :=
  (CategoryTheory.Quotient.functor (PathEquation d)).obj ((Paths.of _).obj ⟨a⟩)

/-- Arrow determined by a representative. -/
def generator {d : Presentation} {a b : OpenNetCat} (f : d.rep a b) :
    portObj d a ⟶ portObj d b := (CategoryTheory.Quotient.functor (PathEquation d)).map (edge f)

private theorem gen_unit (d : Presentation) (a : OpenNetCat) :
    generator (d.unit a) = 𝟙 _ := CategoryTheory.Quotient.sound _ (.unit a)

private theorem gen_comp (d : Presentation) {a b c : OpenNetCat} (f : d.rep a b) (g : d.rep b c) :
    generator (d.comp f g) = generator f ≫ generator g :=
      CategoryTheory.Quotient.sound _ (.comp f g)

private theorem gen_iso {d : Presentation} {a b : OpenNetCat} {f g : d.rep a b} (h : d.iso f g) :
    generator f = generator g := CategoryTheory.Quotient.sound _ (.relabel h)

set_option backward.isDefEq.respectTransparency false in
/-- Lift a compatible interpretation of generators to the presented category. -/
def interpret {C : Type*} [Category* C] (d : Presentation) (obj : OpenNetCat → C)
    (onRep : ∀ {a b : OpenNetCat}, d.rep a b → (obj a ⟶ obj b))
    (onUnit : ∀ a, onRep (d.unit a) = 𝟙 _)
    (onComp : ∀ {a b c} (f : d.rep a b) (g : d.rep b c), onRep (d.comp f g) = onRep f ≫ onRep g)
    (onIso : ∀ {a b} {f g : d.rep a b}, d.iso f g → onRep f = onRep g) : Presented d ⥤ C :=
  let p : Interface d ⥤q C := ⟨fun a => obj a.ports, onRep⟩
  CategoryTheory.Quotient.lift _ (Paths.lift p) (by
    rintro _ _ _ _ (⟨a⟩ | ⟨f,g⟩ | ⟨h⟩)
    · rw [CategoryTheory.Functor.map_id]; exact (Paths.lift_toPath p (X := ⟨a⟩) (Y :=
        ⟨a⟩) (d.unit a)).trans (onUnit a)
    · rw [CategoryTheory.Functor.map_comp]; simp only [edge, Paths.of_map,
        Paths.lift_toPath]; exact onComp f g
    · simp only [edge, Paths.of_map, Paths.lift_toPath]; exact onIso h)

/-- Presentation by rated reaction networks. -/
def reactionPresentation : Presentation where
  rep a b := Rated a b
  unit _ := ratedWire id id
  comp := composeRated
  iso := fun n m => ∃ e : Chemlib.Composition.SymmetricMonoidalNetworks.Relabel n.toCospan
    m.toCospan id id,
    ∀ t, m.rate (e.t t) = n.rate t

/-- Presentation by open dynamical systems. -/
def dynamicsPresentation : Presentation where
  rep a b := (p : OpenNetCat) × Dynamics a b p
  unit a := ⟨a, wire id id⟩
  comp := fun ⟨_, f⟩ ⟨_, g⟩ => ⟨⟨Glue f.output g.input⟩, serial f g⟩
  iso := fun ⟨_, f⟩ ⟨_, g⟩ => Nonempty (DynIso f g)

/-- Dynamic representative associated to a rated reaction. -/
def grayRep {a b : OpenNetCat} (n : Rated a b) : dynamicsPresentation.rep a b :=
  ⟨⟨n.Place⟩, grayBox n⟩

/-- Mass-action semantics on the category of rate-labeled reaction networks. -/
def grayBoxFunctor : Presented reactionPresentation ⥤ Presented dynamicsPresentation :=
  interpret reactionPresentation (portObj dynamicsPresentation)
    (fun n => generator (grayRep n)) (fun a => by
      change generator (d := dynamicsPresentation) ⟨a, grayBox (ratedWire id id)⟩ = _
      rw [grayBox_identity]; exact gen_unit _ _)
    (fun {a b c} f g => by
      change generator (d := dynamicsPresentation) (a := a) (b := c) ⟨⟨(composeRated f g).Place⟩,
        grayBox (composeRated f g)⟩ = _
      rw [grayBox_serial f g]; exact gen_comp _ (grayRep f) (grayRep g))
    (fun ⟨e,h⟩ => by exact gen_iso (d := dynamicsPresentation) ⟨grayBoxIso e h⟩)

/-- Morphism of relations induced by boundary behavior. -/
def relationHom {a b : OpenNetCat} (p : dynamicsPresentation.rep a b) :
    RelCat.Hom (Boundary a) (Boundary b) :=
  RelCat.Hom.ofRel {xy | blackBox p.2 xy.1 xy.2}

/-- The steady-state semantics lands in Mathlib's category of relations. -/
def blackBoxFunctor : Presented dynamicsPresentation ⥤ RelCat :=
  interpret (C := RelCat) dynamicsPresentation (fun a => Boundary a) (fun f => relationHom f)
    (fun a => by
      apply RelCat.Hom.ext
      ext ⟨x,y⟩
      exact Iff.of_eq (congrFun (congrFun (blackBox_identity (X := a)) x) y))
    (fun f g => by
      apply RelCat.Hom.ext
      ext ⟨x,z⟩
      exact Iff.of_eq (congrFun (congrFun (blackBox_serial f.2 g.2) x) z))
    (fun ⟨e⟩ => by
      apply RelCat.Hom.ext
      ext ⟨x,y⟩
      exact Iff.of_eq (congrFun (congrFun (blackBox_iso e) x) y))

private theorem interpret_generator {C : Type*} [Category* C] (d : Presentation)
    (obj : OpenNetCat → C) (onRep : ∀ {a b : OpenNetCat}, d.rep a b → (obj a ⟶ obj b))
    (hi hc he) {a b} (f : d.rep a b) :
    (interpret d obj onRep hi hc he).map (generator f) = onRep f := by
  let p : Interface d ⥤q C := ⟨fun a => obj a.ports, onRep⟩
  exact Paths.lift_toPath p (X := ⟨a⟩) (Y := ⟨b⟩) f

/-- Action of the dynamics functor on generators. -/
theorem grayBoxFunctor_map {a b : OpenNetCat} (n : Rated a b) :
    grayBoxFunctor.map (generator (d := reactionPresentation) (a := a) (b := b) n) =
      generator (grayRep (a := a) (b := b) n) :=
  interpret_generator ..

/-- Action of the boundary relation functor on generators. -/
theorem blackBoxFunctor_map {a b : OpenNetCat} (p : dynamicsPresentation.rep a b) :
    blackBoxFunctor.map (generator p) = relationHom p := interpret_generator ..

/-- Each morphism is represented by a single open system. Inductively contract
the last two cospans of a path using their pushout. -/
theorem generator_surjective (d : Presentation) (a b : OpenNetCat) :
    Function.Surjective (generator (d := d) (a := a) (b := b)) := by
  intro h
  obtain ⟨p, rfl⟩ := (CategoryTheory.Quotient.functor (PathEquation d)).map_surjective h
  have contract {z : Interface d} (q : Quiver.Path (⟨a⟩ : Interface d) z) :
      ∃ g : d.rep a z.ports, generator g = (CategoryTheory.Quotient.functor (PathEquation d)).map
        (X := (Paths.of _).obj ⟨a⟩) (Y := (Paths.of _).obj z) q := by
    induction q with
    | nil => exact ⟨d.unit _, gen_unit _ _⟩
    | cons q f ih =>
      obtain ⟨g, hg⟩ := ih
      refine ⟨d.comp g f, ?_⟩
      rw [gen_comp, hg]
      rfl
  exact contract p

/-- Disjoint interfaces correspond bijectively to pairs of boundary data. -/
def boundaryTensor (X Y : Type) : Boundary (X ⊕ Y) ≃ Boundary X × Boundary Y where
  toFun x := (restrictBoundary Sum.inl x, restrictBoundary Sum.inr x)
  invFun xy := (Sum.elim xy.1.1 xy.2.1, Sum.elim xy.1.2 xy.2.2)
  left_inv x := by exact Prod.ext (split_eta x.1) (split_eta x.2)
  right_inv _ := rfl

/-- The empty interface has exactly one boundary datum. -/
def boundaryUnit : Boundary Empty ≃ Unit where
  toFun _ := ()
  invFun _ := (Empty.elim, Empty.elim)
  left_inv _ := Prod.ext (funext fun i => i.elim) (funext fun i => i.elim)
  right_inv _ := rfl

/-- Equality with the ordinary product of relations under the tensor comparison. -/
theorem blackBox_product [Finite X] [Finite Y] [Finite U] [Finite V] [Finite P] [Finite Q]
    (n : Dynamics X Y P) (m : Dynamics U V Q)
    (x : Boundary X × Boundary U) (y : Boundary Y × Boundary V) :
    blackBox (tensor n m) ((boundaryTensor X U).symm x) ((boundaryTensor Y V).symm y) ↔
      blackBox n x.1 y.1 ∧ blackBox m x.2 y.2 := by
  rw [blackBox_tensor]
  rfl

/-- Under the tensor comparison, reassociating three interfaces reassociates
the three pairs of measurements. -/
theorem boundaryTensor_assoc (x : Boundary ((X ⊕ Y) ⊕ Z)) :
    let a := boundaryTensor (X ⊕ Y) Z x
    let b := boundaryTensor X (Y ⊕ Z) (restrictBoundary (Equiv.sumAssoc X Y Z).symm x)
    (b.1, (boundaryTensor Y Z b.2).1, (boundaryTensor Y Z b.2).2) =
      ((boundaryTensor X Y a.1).1, (boundaryTensor X Y a.1).2, a.2) := rfl

/-- Boundary product with the empty left interface. -/
theorem boundaryTensor_leftUnit (x : Boundary (Empty ⊕ X)) :
    (boundaryTensor Empty X x).2 = restrictBoundary (Equiv.emptySum Empty X).symm x := rfl

/-- Boundary product with the empty right interface. -/
theorem boundaryTensor_rightUnit (x : Boundary (X ⊕ Empty)) :
    (boundaryTensor X Empty x).1 = restrictBoundary (Equiv.sumEmpty X Empty).symm x := rfl

/-- Effect of interchanging the two boundary factors. -/
theorem boundaryTensor_swap (x : Boundary (X ⊕ Y)) :
    boundaryTensor Y X (restrictBoundary (Equiv.sumComm Y X) x) =
      (boundaryTensor X Y x).swap := rfl

/-- Tensor preservation on cospan representatives of the bundled gray-boxing functor. -/
theorem grayBoxFunctor_tensor {a b u v : OpenNetCat} (n : Rated a b) (m : Rated u v) :
    grayBoxFunctor.map (generator (d := reactionPresentation)
      (a := ⟨a ⊕ u⟩) (b := ⟨b ⊕ v⟩) (tensorRated n m)) =
      generator (d := dynamicsPresentation) (a := ⟨a ⊕ u⟩) (b := ⟨b ⊕ v⟩)
        ⟨⟨n.Place ⊕ m.Place⟩, tensor (grayBox n) (grayBox m)⟩ := by
  rw [grayBoxFunctor_map]
  exact congrArg (fun d : Dynamics (a ⊕ u) (b ⊕ v) (n.Place ⊕ m.Place) =>
    generator (d := dynamicsPresentation) (a := ⟨a ⊕ u⟩) (b := ⟨b ⊕ v⟩)
      ⟨⟨n.Place ⊕ m.Place⟩, d⟩) (grayBox_tensor n m)

/-- On representatives the bundled black-boxing functor takes disjoint union
to the cartesian product of relations, via the boundary comparison. -/
theorem blackBoxFunctor_tensor {a b u v : OpenNetCat} [Finite P] [Finite Q]
    (n : Dynamics a b P) (m : Dynamics u v Q)
    (x : Boundary a × Boundary u) (y : Boundary b × Boundary v) :
    (((boundaryTensor a u).symm x, (boundaryTensor b v).symm y) ∈
      (blackBoxFunctor.map (generator (d := dynamicsPresentation) (a := ⟨a ⊕ u⟩) (b := ⟨b ⊕ v⟩)
        ⟨⟨P ⊕ Q⟩, tensor n m⟩)).rel) ↔ blackBox n x.1 y.1 ∧ blackBox m x.2 y.2 := by
  erw [blackBoxFunctor_map (a := ⟨a ⊕ u⟩) (b := ⟨b ⊕ v⟩) ⟨⟨P ⊕ Q⟩, tensor n m⟩]
  exact blackBox_product n m x y

private def glueEquiv {f : Y → P} {g : Y → Q} {r : P ⊕ Q → P ⊕ Q → Prop}
    (h : ∀ x y, Seam f g x y ↔ r x y) : Glue f g ≃ Quot r where
  toFun := Quot.map id (fun _ _ hx => (h _ _).1 hx)
  invFun := Quot.map id (fun _ _ hx => (h _ _).2 hx)
  left_inv := by rintro ⟨_⟩; rfl
  right_inv := by rintro ⟨_⟩; rfl

open Chemlib.Composition.SymmetricMonoidalNetworks (arrow arrow_eq_iff)
open scoped MonoidalCategory

/-- Underlying network with rate data forgotten. -/
def forgetRates {a b : OpenNetCat} (n : Rated a b) : a ⟶ b := arrow n.toCospan

/-- Forgetting rates gives the serial composite in the upstream cospan category. -/
theorem forget_serial {a b c : OpenNetCat} (n : Rated a b) (m : Rated b c) :
    forgetRates (a := a) (b := c) (composeRated n m) = forgetRates (a := a) (b :=
      b) n ≫ forgetRates (a := b) (b := c) m := by
  apply arrow_eq_iff.mpr
  refine ⟨⟨glueEquiv (fun _ _ => ⟨?_, ?_⟩), Equiv.refl _, ?_, fun _ => rfl, fun _ => rfl⟩⟩
  · rintro ⟨y⟩; constructor
  · rintro ⟨y⟩; exact .port y
  · rintro s (t | t) <;> change Finsupp.mapDomain _ (Finsupp.mapDomain _ _) = Finsupp.mapDomain _ _
      <;> rw [← Finsupp.mapDomain_comp] <;> rfl

/-- Forgetting rates commutes with parallel composition. -/
theorem forget_tensor {a b c d : OpenNetCat} (n : Rated a b) (m : Rated c d) :
    forgetRates (a := a ⊗ c) (b := b ⊗ d) (tensorRated n m) =
      forgetRates (a := a) (b := b) n ⊗ₘ forgetRates (a := c) (b := d) m := rfl

/-- The braiding interchanges both the concentration and the current blocks. -/
theorem blackBox_symmetry [Finite X] [Finite Y] (x : Boundary (X ⊕ Y)) (y : Boundary (Y ⊕ X)) :
    blackBox (grayBox (ratedWire (Equiv.sumComm X Y) id)) x y ↔
      restrictBoundary (Equiv.sumComm Y X) x = y := by
  rw [grayBox_wire]
  exact blackBox_wiring_equiv _ _ _

end
end FormalChem.Composition.BlackBoxing
