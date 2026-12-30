module

public import FormalChem.Composition.MarkovComposition.Processes
public import Mathlib.LinearAlgebra.Matrix.Dual
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Compositional semantics of open Markov processes

Baez, Fong and Pollard, *A Compositional Framework for Markov Processes*
(J. Math. Phys. 57, 033301, 2016). We use the row generator of
`Dynamics.DetailedBalance`: the rate from `s` to `t` is `Q s t` off the
diagonal, and a population evolves by `p ᵥ* Q`.

## MarkovCompositionModel

A process has a finite apex, arbitrary maps from its finite port sets, and
a time-independent real generator with zero row sums and nonnegative
off-diagonal rates. Boundary currents are signed, positive into the input
and out of the output. The boundary relation uses the real linear space of
population solutions. Reversibility additionally requires a strictly positive
reference weight and pairwise detailed balance. Weights need only agree at
glued ports; normalization and irreducibility play no role.

## Physical Scope
- Quantities use the units and types declared by this module.
- Positivity and regularity hypotheses mark its admissible regime.
- Equations follow the stated coordinates and constitutive conventions.
- Results cover the finite or asymptotic regime in their hypotheses.
- Behavior outside those hypotheses is not inferred by these results.
-/

@[expose] public section

namespace FormalChem.Composition.MarkovComposition

open Matrix Finset
open scoped Matrix
open Chemlib.Dynamics.DetailedBalance (IsGenerator IsDetailedBalanced)
open Chemlib.Composition FormalChem.Composition

noncomputable section
variable {A B C D X Y Z W U V : Type}

/-- Markov generator with positive detailed-balance weights. -/
structure MarkovCompositionModel {S : Type} [Fintype S] (Q : Matrix S S ℝ) (weight : S → ℝ) :
  Prop where
  generator : IsGenerator Q
  positive : ∀ s, 0 < weight s
  balance : IsDetailedBalanced Q weight

private theorem transport_balance [Fintype A] (k : A → B) (Q : Matrix A A ℝ) (w : B → ℝ)
    (h : IsDetailedBalanced Q (w ∘ k)) : IsDetailedBalanced (transport k Q) w := by
  classical
  intro b c
  simp_rw [transport_entry, Finset.mul_sum]
  rw [Finset.sum_comm (f := fun j i => w c * (if k i = c ∧ k j = b then Q i j else 0))]
  apply sum_congr rfl; intro j _
  apply sum_congr rfl; intro i _
  by_cases e : k i = b ∧ k j = c
  · obtain ⟨rfl,rfl⟩ := e
    simpa using h i j
  · have e' : ¬(k j = c ∧ k i = b) := fun t => e t.symm
    simp [e,e']

/-- Compatible weights give detailed balance after gluing. -/
theorem serial_detailed_balance (M : Process X Y) (N : Process Y Z)
    {w : M.State → ℝ} {v : N.State → ℝ} (hm : MarkovCompositionModel M.Q w)
    (hn : MarkovCompositionModel N.Q v) (h : ∀ y, w (M.output y) = v (N.input y)) :
    MarkovCompositionModel (serial M N).Q (glue w v h) := by
  refine ⟨(serial M N).generator, ?_, ?_⟩
  · rintro ⟨s | s⟩
    · exact hm.positive s
    · exact hn.positive s
  · intro i j
    have eqn := transport_balance (inLeft M N) M.Q (glue w v h) hm.balance i j
    have eqn' := transport_balance (inRight M N) N.Q (glue w v h) hn.balance i j
    change glue w v h i * (transport (inLeft M N) M.Q i j + transport (inRight M N) N.Q i j) =
      glue w v h j * (transport (inLeft M N) M.Q j i + transport (inRight M N) N.Q j i)
    rw [mul_add, mul_add]
    exact congrArg₂ (· + ·) eqn eqn'

open Chemlib.Dynamics.DetailedBalance (weightedInner density_action selfAdjoint
  negative_semidefinite)

/-- Boundary pairing of the first trace's relative populations with the second
trace's signed currents. Identified ports may give a multivalued relation. -/
def boundaryWork [Fintype X] [Fintype Y] {m n} (M : Process X Y) (w : M.State → ℝ)
    (a : Layout X m) (b : Layout Y n) (u v : (Fin m → ℝ) × (Fin n → ℝ)) : ℝ :=
  current a v.1 ⬝ᵥ (value a u.1 / (w ∘ M.input)) -
    current b v.2 ⬝ᵥ (value b u.2 / (w ∘ M.output))

private theorem green_identity [Fintype X] [Fintype Y] {m n} (M : Process X Y)
    {w : M.State → ℝ} (h : MarkovCompositionModel M.Q w) (a : Layout X m) (b : Layout Y n)
    (u v : (Fin m → ℝ) × (Fin n → ℝ)) (p q : M.State → ℝ)
    (pi' : p ∘ M.input = value a u.1) (po' : p ∘ M.output = value b u.2)
    (hs : Steady M q (current a v.1) (current b v.2)) :
    boundaryWork M w a b u v = -weightedInner w (M.Q *ᵥ (q / w)) (p / w) := by
  have scale : (fun s => w s * (q / w) s) = q := by
    ext s; change w s * (q s / w s) = q s; field_simp [(h.positive s).ne']
  have hg := (steady_iff ..).mp hs (p / w)
  have ha : action M q (p / w) = weightedInner w (M.Q *ᵥ (q / w)) (p / w) := by
    unfold action dotProduct weightedInner
    apply sum_congr rfl; intro s _
    have e := density_action h.balance (q / w) s
    rw [scale] at e
    rw [e]
  rw [ha] at hg
  unfold boundaryWork
  rw [← pi', ← po']
  change current a v.1 ⬝ᵥ ((p / w) ∘ M.input) - current b v.2 ⬝ᵥ ((p / w) ∘ M.output) = _
  linarith

private theorem inner_comm {S : Type} [Fintype S] (w f g : S → ℝ) :
    weightedInner w f g = weightedInner w g f := by
  unfold weightedInner; apply sum_congr rfl; intro i _; ring

/-- Reciprocity of the boundary response. -/
theorem blackBox_reciprocity [Fintype X] [Fintype Y] {m n} (M : Process X Y) {w}
    (h : MarkovCompositionModel M.Q w) (a : Layout X m) (b : Layout Y n)
    {u v} (hu : u ∈ blackBox M a b) (hv : v ∈ blackBox M a b) :
    boundaryWork M w a b u v = boundaryWork M w a b v u := by
  obtain ⟨p,pi',po',hp⟩ := hu
  obtain ⟨q,qi',qo',hq⟩ := hv
  rw [green_identity M h a b u v p q pi' po' hq, green_identity M h a b v u q p qi' qo' hp,
    ← selfAdjoint h.balance, inner_comm w (q / w)]

/-- Dissipation inequality for the boundary response. -/
theorem blackBox_dissipation [Fintype X] [Fintype Y] {m n} (M : Process X Y) {w}
    (h : MarkovCompositionModel M.Q w) (a : Layout X m) (b : Layout Y n) {u}
    (hu : u ∈ blackBox M a b) : 0 ≤ boundaryWork M w a b u u := by
  obtain ⟨p,hi,ho,hs⟩ := hu
  rw [green_identity M h a b u u p p hi ho hs, inner_comm]
  exact neg_nonneg.mpr (negative_semidefinite M.generator h.balance h.positive _)

/-- Relabeling the apex preserves both legs and the entire generator pairing. -/
structure ProcessIso (M N : Process X Y) where
  /-- Equivalence of internal state spaces. -/
  apex : M.State ≃ N.State
  input : ∀ x, apex (M.input x) = N.input x
  output : ∀ y, apex (M.output y) = N.output y
  form : ∀ p f, action M (p ∘ apex) (f ∘ apex) = action N p f

/-- Matrix transformation under a process isomorphism. -/
theorem iso_matrix {M N : Process X Y} (e : ProcessIso M N) (i j : M.State) :
    M.Q i j = N.Q (e.apex i) (e.apex j) := by
  classical
  have pull (s : M.State) :
      (Pi.single (e.apex s) (1 : ℝ)) ∘ e.apex = Pi.single s 1 := by
    ext t; simp [Pi.single_apply]
  have H := e.form (Pi.single (e.apex i) 1) (Pi.single (e.apex j) 1)
  simpa only [pull, action, single_one_vecMul, dotProduct_single_one, Matrix.row] using H

/-- Input and output maps under a process isomorphism. -/
theorem iso_wiring {X Y : HypergraphCategory.FinCospan} {M N : Process X.obj Y.obj}
    (e : ProcessIso M N) : wiring M = wiring N :=
  (HypergraphCategory.diagram_eq_iff ..).mpr ⟨e.apex, e.input, e.output⟩

/-- Associator for serial composition. -/
def serialAssoc (M : Process X Y) (N : Process Y Z) (K : Process Z W) :
    ProcessIso (serial (serial M N) K) (serial M (serial N K)) := by
  let mn := serial M N
  let nk := serial N K
  let a := glue (inLeft M nk) (inRight M nk ∘ inLeft N K) (identify M.output nk.input)
  let b := glue (inLeft mn K ∘ inRight M N) (inRight mn K) (identify mn.output K.input)
  let e : (serial mn K).State ≃ (serial M nk).State := {
    toFun := glue a (inRight M nk ∘ inRight N K) (fun z => congrArg (inRight M nk)
      (identify N.output K.input z))
    invFun := glue (inLeft mn K ∘ inLeft M N) b (fun y => congrArg (inLeft mn K)
      (identify M.output N.input y))
    left_inv := by rintro ⟨t | t⟩ <;> first | rfl | rcases t with ⟨t | t⟩ <;> rfl
    right_inv := by rintro ⟨t | t⟩ <;> first | rfl | rcases t with ⟨t | t⟩ <;> rfl }
  refine ⟨e, fun _ => rfl, fun _ => rfl, fun p f => ?_⟩
  simp only [serial_action]
  exact add_assoc _ _ _

/-- Left unit isomorphism for serial composition. -/
def serialLeftUnit [Fintype X] (M : Process X Y) : ProcessIso (serial identity M) M := by
  let e : (serial identity M).State ≃ M.State :=
    ⟨glue M.input id (fun _ => rfl), inRight identity M,
      by
        rintro ⟨x | s⟩
        · exact (identify id M.input x).symm
        · rfl, fun _ => rfl⟩
  refine ⟨e, fun _ => rfl, fun _ => rfl, fun p f => ?_⟩
  rw [serial_action]
  change ((_ ᵥ* (0 : Matrix X X ℝ)) ⬝ᵥ _) + action M p f = _
  simp

/-- Right unit isomorphism for serial composition. -/
def serialRightUnit [Fintype Y] (M : Process X Y) : ProcessIso (serial M identity) M := by
  let e : (serial M identity).State ≃ M.State :=
    ⟨glue id M.output (fun _ => rfl), inLeft M identity,
      by
        rintro ⟨s | y⟩
        · rfl
        · exact identify M.output id y, fun _ => rfl⟩
  refine ⟨e, fun _ => rfl, fun _ => rfl, fun p f => ?_⟩
  rw [serial_action]
  change action M p f + ((_ ᵥ* (0 : Matrix Y Y ℝ)) ⬝ᵥ _) = _
  simp

/-- Interchange of serial and parallel composition. -/
def interchange {T : Type} (M : Process X Y) (N : Process U V) (K : Process Y Z) (P : Process V T) :
    ProcessIso (parallel (serial M K) (serial N P)) (serial (parallel M N) (parallel K P)) := by
  let mn := parallel M N
  let kp := parallel K P
  let a := glue (inLeft mn kp ∘ Sum.inl) (inRight mn kp ∘ Sum.inl)
    (fun y => identify mn.output kp.input (.inl y))
  let b := glue (inLeft mn kp ∘ Sum.inr) (inRight mn kp ∘ Sum.inr)
    (fun v => identify mn.output kp.input (.inr v))
  let back := glue (f := mn.output) (g := kp.input) (Sum.map (inLeft M K) (inLeft N P))
    (Sum.map (inRight M K) (inRight N P)) (by
      rintro (y | v)
      · exact congrArg Sum.inl (identify M.output K.input y)
      · exact congrArg Sum.inr (identify N.output P.input v))
  let e : (parallel (serial M K) (serial N P)).State ≃ (serial mn kp).State :=
    ⟨Sum.elim a b, back, by rintro (t | t) <;> rcases t with ⟨t | t⟩ <;> rfl,
      by rintro ⟨t | t⟩ <;> cases t <;> rfl⟩
  refine ⟨e, by rintro (x | u) <;> rfl, by rintro (z | t) <;> rfl, fun p f => ?_⟩
  simp only [serial_action, parallel_action]
  exact add_add_add_comm _ _ _ _

open CategoryTheory MonoidalCategory
open scoped MonoidalCategory

/-- Serial composition of process wiring. -/
theorem wiring_serial {X Y Z : HypergraphCategory.FinCospan} (M : Process X.obj Y.obj)
    (N : Process Y.obj Z.obj) : wiring (serial M N) = wiring M ≫ wiring N := by
  apply WideSubcategory.hom_ext _
  apply Chemlib.Composition.SymmetricMonoidalNetworks.arrow_eq_iff.mpr
  refine ⟨⟨⟨glue (fun s => Quot.mk _ (.inl s)) (fun t => Quot.mk _ (.inr t))
    (fun y => Quot.sound (by constructor)), Quot.lift (Sum.elim (inLeft M N) (inRight M N)) ?_,
      ?_, ?_⟩,
    (Equiv.emptySum Empty Empty).symm, fun _ t => t.elim, fun _ => rfl, fun _ => rfl⟩⟩
  · rintro _ _ ⟨y⟩; exact identify M.output N.input y
  · rintro ⟨s | s⟩ <;> rfl
  · rintro ⟨s | s⟩ <;> rfl

/-- Parallel composition of process wiring. -/
theorem wiring_parallel {X Y U V : HypergraphCategory.FinCospan} (M : Process X.obj Y.obj)
    (N : Process U.obj V.obj) : wiring (X := X ⊗ U) (Y := Y ⊗ V) (parallel M N) =
      wiring M ⊗ₘ wiring N := by
  apply WideSubcategory.hom_ext _
  apply Chemlib.Composition.SymmetricMonoidalNetworks.arrow_eq_iff.mpr
  exact ⟨⟨Equiv.refl _, (Equiv.emptySum Empty Empty).symm, fun _ t => t.elim,
    fun _ => rfl, fun _ => rfl⟩⟩

namespace ProcessIso

/-- Identity process isomorphism. -/
def refl (M : Process X Y) : ProcessIso M M :=
  ⟨.refl _, fun _ => rfl, fun _ => rfl, fun _ _ => rfl⟩

/-- Inverse process isomorphism. -/
def symm {M N : Process X Y} (e : ProcessIso M N) : ProcessIso N M where
  apex := e.apex.symm
  input x := e.apex.symm_apply_eq.mpr (e.input x).symm
  output y := e.apex.symm_apply_eq.mpr (e.output y).symm
  form p f := by
    simpa only [Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id] using
      (e.form (p ∘ e.apex.symm) (f ∘ e.apex.symm)).symm

/-- Composite process isomorphism. -/
def trans {M N K : Process X Y} (e : ProcessIso M N) (g : ProcessIso N K) : ProcessIso M K :=
  ⟨e.apex.trans g.apex, fun x => (congrArg g.apex (e.input x)).trans (g.input x),
    fun y => (congrArg g.apex (e.output y)).trans (g.output y),
    fun p f => (e.form (p ∘ g.apex) (f ∘ g.apex)).trans (g.form p f)⟩

private def gluedMap {M M' : Process X Y} {N N' : Process Y Z} (e : ProcessIso M M')
    (g : ProcessIso N N') : (serial M N).State → (serial M' N').State :=
  glue (inLeft M' N' ∘ e.apex) (inRight M' N' ∘ g.apex) (fun y => by
    dsimp only [Function.comp_apply]; rw [e.output, g.input]; exact identify _ _ y)

/-- Serial composition respects process isomorphisms. -/
@[no_expose] def serialCongr {M M' : Process X Y} {N N' : Process Y Z} (e : ProcessIso M M')
    (g : ProcessIso N N') : ProcessIso (serial M N) (serial M' N') where
  apex := ⟨gluedMap e g, gluedMap e.symm g.symm, by
    rintro ⟨s | t⟩
    · exact congrArg (inLeft M N) (e.apex.symm_apply_apply s)
    · exact congrArg (inRight M N) (g.apex.symm_apply_apply t), by
    rintro ⟨s | t⟩
    · exact congrArg (inLeft M' N') (e.apex.apply_symm_apply s)
    · exact congrArg (inRight M' N') (g.apex.apply_symm_apply t)⟩
  input x := congrArg (inLeft M' N') (e.input x)
  output z := congrArg (inRight M' N') (g.output z)
  form p f := by
    simp only [serial_action]
    exact congrArg₂ (· + ·) (e.form (p ∘ inLeft M' N') (f ∘ inLeft M' N'))
      (g.form (p ∘ inRight M' N') (f ∘ inRight M' N'))

/-- Parallel composition respects process isomorphisms. -/
def parallelCongr {M M' : Process X Y} {N N' : Process U V} (e : ProcessIso M M')
    (g : ProcessIso N N') : ProcessIso (parallel M N) (parallel M' N') where
  apex := e.apex.sumCongr g.apex
  input := by
    rintro (x | u)
    · exact congrArg Sum.inl (e.input x)
    · exact congrArg Sum.inr (g.input u)
  output := by
    rintro (y | v)
    · exact congrArg Sum.inl (e.output y)
    · exact congrArg Sum.inr (g.output v)
  form p f := by
    simp only [parallel_action]
    exact congrArg₂ (· + ·) (e.form (p ∘ Sum.inl) (f ∘ Sum.inl)) (g.form (p ∘ Sum.inr)
      (f ∘ Sum.inr))

end ProcessIso

/-- Finite boundary state space. -/
structure Interface where
  /-- Boundary state type. -/
  carrier : Type
  [finite : Fintype carrier]

attribute [instance] Interface.finite
instance : CoeSort Interface Type := ⟨Interface.carrier⟩

/-- Equivalence of processes up to state relabeling. -/
def processSetoid (X Y : Type) : Setoid (Process X Y) where
  r M N := Nonempty (ProcessIso M N)
  iseqv := ⟨fun M => ⟨.refl M⟩, fun h => h.map ProcessIso.symm,
    fun ⟨e⟩ ⟨g⟩ => ⟨e.trans g⟩⟩

/-- Process modulo internal state isomorphism. -/
abbrev Arrow (X Y : Type) := Quotient (processSetoid X Y)
/-- Arrow represented by an open process. -/
def arrow (M : Process X Y) : Arrow X Y := Quotient.mk _ M

private theorem arrow_eq {M N : Process X Y} (e : ProcessIso M N) : arrow M = arrow N :=
  Quotient.sound ⟨e⟩

private def composeArrow (a : Arrow X Y) (b : Arrow Y Z) : Arrow X Z :=
  Quotient.liftOn₂ a b (fun M N => arrow (serial M N))
    (fun _ _ _ _ ⟨e⟩ ⟨g⟩ => arrow_eq (e.serialCongr g))

private def tensorArrow (a : Arrow X Y) (b : Arrow U V) : Arrow (X ⊕ U) (Y ⊕ V) :=
  Quotient.liftOn₂ a b (fun M N => arrow (parallel M N))
    (fun _ _ _ _ ⟨e⟩ ⟨g⟩ => arrow_eq (e.parallelCongr g))

@[no_expose] instance : Category Interface where
  Hom X Y := Arrow X Y
  id _ := arrow identity
  comp := composeArrow
  id_comp := by rintro _ _ ⟨M⟩; exact arrow_eq (serialLeftUnit M)
  comp_id := by rintro _ _ ⟨M⟩; exact arrow_eq (serialRightUnit M)
  assoc := by rintro _ _ _ _ ⟨M⟩ ⟨N⟩ ⟨K⟩; exact arrow_eq (serialAssoc M N K)

private abbrev sumObj (X Y : Interface) : Interface := ⟨X ⊕ Y⟩
private abbrev emptyObj : Interface := ⟨Empty⟩

private abbrev wire [Fintype Y] (i : X → Y) : Process X Y :=
  { (identity : Process Y Y) with input := i }

private abbrev refoot (M : Process X Y) (i : U → X) (o : V → Y) : Process U V :=
  { M with input := M.input ∘ i, output := M.output ∘ o }

private theorem wire_action [Fintype Y] (i : X → Y) (p f : Y → ℝ) : action (wire i) p f = 0 := by
  change (p ᵥ* (0 : Matrix Y Y ℝ)) ⬝ᵥ f = 0
  simp

private theorem pre_wire [Fintype X] (i : U → X) (M : Process X Y) :
    composeArrow (arrow (wire i)) (arrow M) = arrow (refoot M i id) := by
  apply arrow_eq
  refine ⟨⟨glue M.input id (fun _ => rfl), inRight (wire i) M, ?_, fun _ => rfl⟩,
    fun _ => rfl, fun _ => rfl, fun p f => ?_⟩
  · rintro ⟨x | s⟩
    · exact (identify id M.input x).symm
    · rfl
  · rw [serial_action, wire_action, zero_add]; rfl

private theorem post_wire [Fintype V] (M : Process X Y) (o : Y ≃ V) :
    composeArrow (arrow M) (arrow (wire o)) = arrow (refoot M id o.symm) := by
  apply arrow_eq
  let e : (serial M (wire o)).State ≃ M.State :=
    ⟨glue id (M.output ∘ o.symm) (fun y => (congrArg M.output (o.symm_apply_apply y)).symm),
      inLeft M (wire o), by
      rintro ⟨s | v⟩
      · rfl
      · change left M.output o (M.output (o.symm v)) = right M.output o v
        simpa using identify M.output o (o.symm v), fun _ => rfl⟩
  refine ⟨e, fun _ => rfl, fun _ => rfl, fun p f => ?_⟩
  rw [serial_action, wire_action, add_zero]; rfl

private def forward {X Y : Interface} (i : X → Y) : X ⟶ Y := arrow (wire i)

private theorem forward_comp {X Y Z : Interface} (i : X → Y) (j : Y → Z) :
    forward i ≫ forward j = forward (j ∘ i) := pre_wire i (wire j)

private theorem tensor_forward {X Y U V : Interface} (i : X → Y) (j : U → V) :
    tensorArrow (forward i) (forward j) = forward (X := sumObj X U) (Y :=
      sumObj Y V) (Sum.map i j) := by
  apply arrow_eq
  refine ⟨Equiv.refl _, fun _ => rfl, by rintro (s | s) <;> rfl, fun p f => ?_⟩
  rw [parallel_action, wire_action, wire_action, wire_action, zero_add]

private def wireIso {X Y : Interface} (e : X ≃ Y) : X ≅ Y where
  hom := forward e
  inv := forward e.symm
  hom_inv_id := by rw [forward_comp, Equiv.symm_comp_self]; rfl
  inv_hom_id := by rw [forward_comp, Equiv.self_comp_symm]; rfl

@[no_expose] instance : MonoidalCategoryStruct Interface where
  tensorObj := sumObj
  tensorUnit := emptyObj
  tensorHom := tensorArrow
  whiskerLeft X _ _ f := tensorArrow (𝟙 X) f
  whiskerRight f X := tensorArrow f (𝟙 X)
  associator _ _ _ := wireIso (Equiv.sumAssoc _ _ _)
  leftUnitor _ := wireIso (Equiv.emptySum _ _)
  rightUnitor _ := wireIso (Equiv.sumEmpty _ _)

private theorem natural {X Y U V : Interface} (M : Process X Y) (N : Process U V)
    (i : X ≃ U) (o : Y ≃ V) (e : M.State ≃ N.State)
    (hi : ∀ x, e (M.input x) = N.input (i x)) (ho : ∀ y, e (M.output y) = N.output (o y))
    (hf : ∀ p f, action M (p ∘ e) (f ∘ e) = action N p f) :
    (arrow M : X ⟶ Y) ≫ forward o = forward i ≫ (arrow N : U ⟶ V) := by
  change composeArrow (arrow M) (arrow (wire o)) = composeArrow (arrow (wire i)) (arrow N)
  rw [post_wire, pre_wire]
  exact arrow_eq ⟨e, hi, fun v => by simpa using ho (o.symm v), hf⟩

private theorem tensor_id (X Y : Interface) : tensorArrow (𝟙 X) (𝟙 Y) = 𝟙 (X ⊗ Y) := by
  change tensorArrow (forward (X := X) (Y := X) id) (forward (X := Y) (Y := Y) id) =
    forward (X := X ⊗ Y) (Y := X ⊗ Y) id
  rw [tensor_forward, Sum.map_id_id]

private theorem tensor_comp {X Y Z U V W : Interface}
    (a : X ⟶ Y) (b : U ⟶ V) (c : Y ⟶ Z) (d : V ⟶ W) :
    (a ⊗ₘ b) ≫ (c ⊗ₘ d) = (a ≫ c) ⊗ₘ (b ≫ d) := by
  obtain ⟨M⟩ := a; obtain ⟨N⟩ := b; obtain ⟨K⟩ := c; obtain ⟨P⟩ := d
  exact (arrow_eq (interchange M N K P)).symm

private theorem assoc_nat {X Y Z U V W : Interface} (a : X ⟶ U) (b : Y ⟶ V) (c : Z ⟶ W) :
    ((a ⊗ₘ b) ⊗ₘ c) ≫ (α_ U V W).hom = (α_ X Y Z).hom ≫ (a ⊗ₘ (b ⊗ₘ c)) := by
  obtain ⟨M⟩ := a; obtain ⟨N⟩ := b; obtain ⟨K⟩ := c
  apply natural (X := (X ⊗ Y) ⊗ Z) (Y := (U ⊗ V) ⊗ W) (U := X ⊗ (Y ⊗ Z)) (V := U ⊗ (V ⊗ W))
    (parallel (parallel M N) K) (parallel M (parallel N K))
    (Equiv.sumAssoc _ _ _) (Equiv.sumAssoc _ _ _) (Equiv.sumAssoc _ _ _)
  · rintro ((x | x) | x) <;> rfl
  · rintro ((x | x) | x) <;> rfl
  · intro p f
    rw [parallel_action (parallel M N) K, parallel_action M (parallel N K), parallel_action M N,
      parallel_action N K]
    exact add_assoc _ _ _

private theorem left_nat {X Y : Interface} (a : X ⟶ Y) :
    emptyObj ◁ a ≫ (λ_ Y).hom = (λ_ X).hom ≫ a := by
  obtain ⟨M⟩ := a
  apply natural (X := emptyObj ⊗ X) (Y := emptyObj ⊗ Y) (U := X) (V := Y)
    (parallel (wire (id : Empty → Empty)) M) M
    (Equiv.emptySum _ _) (Equiv.emptySum _ _) (Equiv.emptySum _ _)
  · rintro (x | x) <;> first | rfl | exact x.elim
  · rintro (x | x) <;> first | rfl | exact x.elim
  · intro p f; rw [parallel_action, wire_action, zero_add]; rfl

private theorem right_nat {X Y : Interface} (a : X ⟶ Y) :
    a ▷ emptyObj ≫ (ρ_ Y).hom = (ρ_ X).hom ≫ a := by
  obtain ⟨M⟩ := a
  apply natural (X := X ⊗ emptyObj) (Y := Y ⊗ emptyObj) (U := X) (V := Y)
    (parallel M (wire (id : Empty → Empty))) M
    (Equiv.sumEmpty _ _) (Equiv.sumEmpty _ _) (Equiv.sumEmpty _ _)
  · rintro (x | x) <;> first | rfl | exact x.elim
  · rintro (x | x) <;> first | rfl | exact x.elim
  · intro p f; rw [parallel_action, wire_action, add_zero]; rfl

private theorem whisker_l (X : Interface) {Y Z : Interface} (f : Y → Z) :
    X ◁ forward f = forward (X := X ⊗ Y) (Y := X ⊗ Z) (Sum.map id f) :=
  tensor_forward id f
private theorem whisker_r {X Y : Interface} (f : X → Y) (Z : Interface) :
    forward f ▷ Z = forward (X := X ⊗ Z) (Y := Y ⊗ Z) (Sum.map f id) :=
  tensor_forward f id
private theorem assoc_hom (X Y Z : Interface) : (α_ X Y Z).hom = forward (Equiv.sumAssoc X Y Z) :=
    rfl
private theorem assoc_inv (X Y Z : Interface) : (α_ X Y Z).inv =
    forward (Equiv.sumAssoc X Y Z).symm := rfl
private theorem left_hom (X : Interface) : (λ_ X).hom = forward (Equiv.emptySum Empty X) := rfl
private theorem right_hom (X : Interface) : (ρ_ X).hom = forward (Equiv.sumEmpty X Empty) := rfl
private theorem forward_ext {X Y : Interface} {f g : X → Y} (h : ∀ x, f x = g x) :
    forward f = forward g := congrArg forward (funext h)

@[no_expose] instance : MonoidalCategory Interface where
  tensorHom_def := by
    intro X Y U V f g
    have h := (tensor_comp f (𝟙 U) (𝟙 Y) g).symm
    rw [Category.comp_id, Category.id_comp] at h
    exact h
  id_tensorHom_id := tensor_id
  tensorHom_comp_tensorHom := tensor_comp
  whiskerLeft_id := tensor_id
  id_whiskerRight := tensor_id
  associator_naturality := assoc_nat
  leftUnitor_naturality := left_nat
  rightUnitor_naturality := right_nat
  pentagon := by
    intro W X Y Z
    simp only [assoc_hom, whisker_l, whisker_r, forward_comp]
    apply forward_ext; rintro (((x | x) | x) | x) <;> rfl
  triangle := by
    intro X Y
    simp only [assoc_hom, left_hom, right_hom, whisker_l, whisker_r, forward_comp]
    apply forward_ext; rintro ((x | x) | x) <;> first | rfl | exact x.elim

private abbrev swap (X Y : Interface) : X ⊗ Y ≅ Y ⊗ X := wireIso (Equiv.sumComm _ _)

private theorem swap_nat {X Y U V : Interface} (a : X ⟶ Y) (b : U ⟶ V) :
    (a ⊗ₘ b) ≫ (swap Y V).hom = (swap X U).hom ≫ (b ⊗ₘ a) := by
  obtain ⟨M⟩ := a; obtain ⟨N⟩ := b
  apply natural (X := X ⊗ U) (Y := Y ⊗ V) (U := U ⊗ X) (V := V ⊗ Y)
    (parallel M N) (parallel N M) (Equiv.sumComm _ _) (Equiv.sumComm _ _) (Equiv.sumComm _ _)
  · rintro (x | x) <;> rfl
  · rintro (x | x) <;> rfl
  · intro p f
    rw [parallel_action M N, parallel_action N M]
    exact add_comm _ _

@[no_expose] instance : SymmetricCategory Interface where
  braiding := swap
  braiding_naturality_right X _ _ f := swap_nat (𝟙 X) f
  braiding_naturality_left f Z := swap_nat f (𝟙 Z)
  hexagon_forward := by
    intro X Y Z
    simp only [swap, wireIso, assoc_hom, whisker_l, whisker_r, forward_comp]
    apply forward_ext; rintro ((x | x) | x) <;> rfl
  hexagon_reverse := by
    intro X Y Z
    simp only [swap, wireIso, assoc_inv, whisker_l, whisker_r, forward_comp]
    apply forward_ext; rintro (x | (x | x)) <;> rfl
  symmetry := by
    intro X Y
    change forward (X := X ⊗ Y) (Y := Y ⊗ X) (Equiv.sumComm X Y) ≫
      forward (X := Y ⊗ X) (Y := X ⊗ Y) (Equiv.sumComm Y X) = forward id
    rw [forward_comp]; apply forward_ext; rintro (x | x) <;> rfl

private theorem iso_mem [Fintype X] [Fintype Y] {m n} {M N : Process X Y}
    (e : ProcessIso M N) (a : Layout X m) (b : Layout Y n) {u}
    (hu : u ∈ blackBox N a b) : u ∈ blackBox M a b := by
  obtain ⟨p,hi,ho,hs⟩ := hu
  refine ⟨p ∘ e.apex, funext fun x => (congrArg p (e.input x)).trans (congrFun hi x),
    funext fun y => (congrArg p (e.output y)).trans (congrFun ho y), (steady_iff ..).mpr ?_⟩
  intro f
  let g := f ∘ e.apex.symm
  have gf : g ∘ e.apex = f := by ext s; simp [g]
  have gi : g ∘ N.input = f ∘ M.input := funext fun x => by
    change f (e.apex.symm (N.input x)) = _
    rw [← e.input, Equiv.symm_apply_apply]; rfl
  have go : g ∘ N.output = f ∘ M.output := funext fun y => by
    change f (e.apex.symm (N.output y)) = _
    rw [← e.output, Equiv.symm_apply_apply]; rfl
  have H := (steady_iff ..).mp hs g
  rwa [← e.form p g, gf, gi, go] at H

/-- Isomorphic processes have identical boundary behavior. -/
theorem blackBox_iso [Fintype X] [Fintype Y] {m n} {M N : Process X Y}
    (e : ProcessIso M N) (a : Layout X m) (b : Layout Y n) : blackBox M a b = blackBox N a b :=
  le_antisymm (fun _ h => iso_mem e.symm a b h) (fun _ h => iso_mem e a b h)

private abbrev standardLayout (X : Interface) := Fintype.equivFin (X.carrier ⊕ X.carrier)

/-- Black-boxing on isomorphism classes; tensor comparisons are the changes of
port numbering exhibited in `blackBox_parallel`. -/
@[no_expose] def blackBoxFunctor : Interface ⥤ SignalFlowGraphs.Arity ℝ where
  obj X := Fintype.card (X.carrier ⊕ X.carrier)
  map {X Y} f := Quotient.liftOn f (fun M => blackBox M (standardLayout X) (standardLayout Y))
    (fun _ _ ⟨e⟩ => blackBox_iso e _ _)
  map_id X := blackBox_identity _
  map_comp := by rintro X Y Z ⟨M⟩ ⟨N⟩; exact blackBox_serial M N _ _ _

/-- Boundary laws for a composite process. -/
theorem composite_boundary_laws [Fintype X] [Fintype Y] [Fintype Z] {m n k}
    (M : Process X Y) (N : Process Y Z) {w v} (hm : MarkovCompositionModel M.Q w)
    (hn : MarkovCompositionModel N.Q v) (h : ∀ y, w (M.output y) = v (N.input y))
    (a : Layout X m) (b : Layout Y n) (c : Layout Z k) {u t}
    (hu : u ∈ SignalFlowGraphs.comp (blackBox M a b) (blackBox N b c))
    (ht : t ∈ SignalFlowGraphs.comp (blackBox M a b) (blackBox N b c)) :
    boundaryWork (serial M N) (glue w v h) a c u t = boundaryWork (serial M N)
      (glue w v h) a c t u ∧
    0 ≤ boundaryWork (serial M N) (glue w v h) a c u u := by
  rw [← blackBox_serial] at hu ht
  have H := serial_detailed_balance M N hm hn h
  exact ⟨blackBox_reciprocity _ H _ _ hu ht, blackBox_dissipation _ H _ _ hu⟩

namespace Example

/-- Unit rates in both directions and one port at each end. -/
abbrev edge : Process (Fin 1) (Fin 1) where
  State := Fin 2
  input := fun _ => 0
  output := fun _ => 1
  Q := !![-1, 1; 1, -1]
  generator := by
    constructor
    · intro i; fin_cases i <;> norm_num [Fin.sum_univ_two]
    · intro i j h; fin_cases i <;> fin_cases j <;> norm_num at *

/-- Detailed balance for a single edge. -/
theorem edge_reversible : MarkovCompositionModel edge.Q (fun _ => 1) := by
  refine ⟨edge.generator, fun _ => zero_lt_one, ?_⟩
  intro i j; change Fin 2 at i j
  fin_cases i <;> fin_cases j <;> norm_num [edge]

/-- Two edges connected in series. -/
abbrev chain := serial edge edge

/-- Detailed balance for the two-edge chain. -/
theorem chain_reversible : MarkovCompositionModel chain.Q (fun _ => 1) := by
  have H := serial_detailed_balance edge edge edge_reversible edge_reversible (fun _ => rfl)
  have he : glue (f := edge.output) (g := edge.input) (fun _ => (1 : ℝ)) (fun _ => 1)
      (fun _ => rfl) = fun _ => 1 := by funext s; obtain ⟨s | s⟩ := s <;> rfl
  rwa [he] at H

/-- Label the glued apex A=0, B=1, C=2. -/
def chainStates : chain.State ≃ Fin 3 where
  toFun := glue (f := edge.output) (g := edge.input) (![(0 : Fin 3),1]) (![1,2]) (fun _ => rfl)
  invFun := ![inLeft edge edge 0, inLeft edge edge 1, inRight edge edge 1]
  left_inv := by
    rintro ⟨s | s⟩
    · change Fin 2 at s; fin_cases s <;> rfl
    · change Fin 2 at s; fin_cases s
      · exact identify edge.output edge.input 0
      · rfl
  right_inv := by intro s; fin_cases s <;> rfl

private theorem edge_action (p f : edge.State → ℝ) :
    action edge p f = (p 0 - p 1) * (f 1 - f 0) := by
  change ((p ᵥ* (!![-1,1;1,-1] : Matrix (Fin 2) (Fin 2) ℝ)) ⬝ᵥ f) = _
  simp [vecMul, dotProduct, Fin.sum_univ_two]
  ring

/-- The chain matrix is a Markov generator. -/
theorem chain_generator (i j : Fin 3) : chain.Q (chainStates.symm i) (chainStates.symm j) =
    (!![-1,1,0; 1,-2,1; 0,1,-1] : Matrix (Fin 3) (Fin 3) ℝ) i j := by
  classical
  let a : chain.State → ℝ := (Pi.single i 1) ∘ chainStates
  let b : chain.State → ℝ := (Pi.single j 1) ∘ chainStates
  have pull (k : Fin 3) : (Pi.single k (1 : ℝ)) ∘ chainStates =
    Pi.single (chainStates.symm k) 1 := by
    ext t; simp [Pi.single_apply, ← chainStates.apply_eq_iff_eq]
  have H := serial_action edge edge a b
  rw [edge_action, edge_action] at H
  have ha : action chain a b = chain.Q (chainStates.symm i) (chainStates.symm j) := by
    simp only [action, a, b, pull, single_one_vecMul, dotProduct_single_one, row]
  rw [← ha, H]
  let d (k : Fin 3) : Fin 3 → ℝ := Pi.single k 1
  change (d i 0 - d i 1) * (d j 1 - d j 0) + (d i 1 - d i 2) * (d j 2 - d j 1) = _
  fin_cases i <;> fin_cases j <;> norm_num [d, Pi.single_apply]

private theorem edge_steady (p : edge.State → ℝ) (I O : Fin 1 → ℝ) :
    Steady edge p I O ↔ I 0 = p 0 - p 1 ∧ O 0 = p 0 - p 1 := by
  change (p ᵥ* (!![-1,1;1,-1] : Matrix (Fin 2) (Fin 2) ℝ) +
    push (fun _ => (0 : Fin 2)) I - push (fun _ => (1 : Fin 2)) O = 0) ↔ _
  rw [funext_iff, Fin.forall_fin_two]
  simp only [Pi.sub_apply, Pi.add_apply, Pi.zero_apply, push, vecMul, dotProduct,
    Fintype.sum_unique, Fin.sum_univ_two, incidence, of_apply]
  norm_num
  constructor <;> rintro ⟨h,g⟩ <;> constructor <;> linarith

/-- Closed equilibria of the chain are constant. -/
theorem chain_equilibrium (p : chain.State → ℝ) :
    p ᵥ* chain.Q = 0 ↔ ∃ c : ℝ, ∀ s, p s = c := by
  rw [closed_equilibrium_iff edge edge]
  simp only [edge_steady]
  constructor
  · rintro ⟨J, ⟨h,_h'⟩, _g,g'⟩
    have e := congrArg p (identify edge.output edge.input 0)
    refine ⟨p (inLeft edge edge 1), ?_⟩
    rintro ⟨s | s⟩
    · change Fin 2 at s
      fin_cases s
      · exact (sub_eq_zero.mp h.symm)
      · rfl
    · change Fin 2 at s
      fin_cases s
      · exact e.symm
      · exact (sub_eq_zero.mp g'.symm).symm.trans e.symm
  · rintro ⟨c,h⟩
    exact ⟨0, by simp [h]⟩

/-- Normalizing the glued equilibrium assigns mass one third to each of A, B and C. -/
theorem normalized_chain_equilibrium (p : chain.State → ℝ) :
    p ᵥ* chain.Q = 0 ∧ ∑ s, p s = 1 ↔ ∀ s, p s = 1 / 3 := by
  have card : Fintype.card chain.State = 3 := (Fintype.card_congr chainStates).trans
    (Fintype.card_fin 3)
  rw [chain_equilibrium]
  constructor
  · rintro ⟨⟨c,h⟩,hs⟩ s
    simp only [h, sum_const, card_univ, card, nsmul_eq_mul, Nat.cast_ofNat] at hs
    rw [h]; linarith
  · intro h
    exact ⟨⟨_,h⟩, by simp [h, card]⟩

/-- Coordinate layout for population and current on a single port. -/
def onePort : Layout (Fin 1) 2 := finSumFinEquiv

private theorem edge_box (x y : Fin 2 → ℝ) : (x,y) ∈ blackBox edge onePort onePort ↔
    x 1 = x 0 - y 0 ∧ y 1 = x 0 - y 0 := by
  rw [mem_blackBox]
  constructor
  · rintro ⟨p, hi, ho, hs⟩
    have a : p 0 = x 0 := congrFun hi 0
    have b : p 1 = y 0 := congrFun ho 0
    rw [← a, ← b]
    exact (edge_steady ..).mp hs
  · intro h
    refine ⟨![x 0, y 0], ?_, ?_, (edge_steady ..).mpr h⟩ <;>
      funext i <;> fin_cases i <;> rfl

/-- The two unit conductances in series give conductance one half. -/
theorem chain_blackBox (x z : Fin 2 → ℝ) : (x,z) ∈ blackBox chain onePort onePort ↔
    x 1 = (x 0 - z 0) / 2 ∧ z 1 = x 1 := by
  rw [blackBox_serial edge edge onePort onePort onePort, SignalFlowGraphs.mem_comp]
  simp only [edge_box]
  constructor
  · rintro ⟨y, ⟨h,g⟩, a,b⟩
    constructor <;> linarith
  · rintro ⟨h,g⟩
    refine ⟨![(x 0 + z 0) / 2, x 1], ?_⟩
    simp only [Fin.isValue, cons_val_zero, cons_val_one, cons_val_fin_one, and_self]
    constructor <;> first | constructor <;> linarith | linarith

end Example

end

end FormalChem.Composition.MarkovComposition
