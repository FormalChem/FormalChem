module

public import FormalChem.Composition.HypergraphCategory
public import Mathlib.LinearAlgebra.Matrix.Dual
public import Chemlib.Composition.SignalFlowGraphs
public import Chemlib.Dynamics.DetailedBalance

/-! # Open Markov processes, steady states and boundary relations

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

/-- A representative of a generator-decorated cospan. The categorical interfaces
are finite and the two boundary maps may identify ports. -/
structure Process (X Y : Type) where
  /-- Internal state type. -/
  State : Type
  [states : Fintype State]
  /-- Input state map. -/
  input : X → State
  /-- Output state map. -/
  output : Y → State
  /-- Infinitesimal generator. -/
  Q : Matrix State State ℝ
  generator : IsGenerator Q

attribute [instance] Process.states

/-- The diagonal rate is determined by outgoing transitions. -/
theorem diagonal_rate (M : Process X Y) (s : M.State) [DecidableEq M.State] :
    M.Q s s = -∑ t ∈ univ.erase s, M.Q s t := by
  have h := sum_erase_add (s := univ) (fun t => M.Q s t) (mem_univ s)
  rw [M.generator.row_sum] at h
  linarith

/-- Incidence matrix of a function. Multiplication on the right sums masses in fibers. -/
def incidence (k : A → B) : Matrix A B ℝ := by
  classical exact of fun a b => if k a = b then 1 else 0

private theorem inc_pull [Fintype B] (k : A → B) (v : B → ℝ) :
    incidence k *ᵥ v = v ∘ k := by
  classical ext a; simp [incidence, mulVec, dotProduct, ite_mul]

/-- Push weights along a state map. -/
def push [Fintype A] (k : A → B) (u : A → ℝ) := u ᵥ* incidence k

private theorem push_pair [Fintype A] [Fintype B] (k : A → B) (u : A → ℝ) (v : B → ℝ) :
    push k u ⬝ᵥ v = u ⬝ᵥ (v ∘ k) := by rw [push, ← dotProduct_mulVec, inc_pull]

/-- Sum every matrix entry over its two fibers, including the diagonal. -/
def transport [Fintype A] (k : A → B) (Q : Matrix A A ℝ) := (incidence k)ᵀ * Q * incidence k

/-- Each transported entry is the sum over its ordered pair of fibers. -/
theorem transport_entry [Fintype A] [DecidableEq B] (k : A → B) (Q : Matrix A A ℝ) (b c : B) :
    transport k Q b c = ∑ j, ∑ i, (if k i = b ∧ k j = c then Q i j else 0) := by
  classical
  unfold transport
  rw [Matrix.mul_apply]
  apply sum_congr rfl; intro j _
  rw [Matrix.mul_apply, sum_mul]
  apply sum_congr rfl; intro i _
  simp only [transpose_apply, incidence, of_apply]
  split_ifs <;> simp_all

private theorem transport_generator [Fintype A] [Fintype B] (k : A → B) {Q : Matrix A A ℝ}
    (h : IsGenerator Q) : IsGenerator (transport k Q) := by
  classical
  constructor
  · intro b
    have hz : Q *ᵥ (1 : A → ℝ) = 0 := by ext i; simp [mulVec, dotProduct, h.row_sum]
    have hc : incidence k *ᵥ (1 : B → ℝ) = 1 := inc_pull k _
    have H : transport k Q *ᵥ (1 : B → ℝ) = 0 := by
      rw [transport, ← mulVec_mulVec, hc, ← mulVec_mulVec, hz, mulVec_zero]
    simpa [mulVec, dotProduct] using congrFun H b
  · intro b c hbc
    rw [transport_entry]
    apply sum_nonneg; intro j _
    apply sum_nonneg; intro i _
    split_ifs with e
    · exact h.offDiag (fun hij => hbc (e.1.symm.trans ((congrArg k hij).trans e.2)))
    · rfl

private theorem add_generator [Fintype A] {Q R : Matrix A A ℝ}
    (h : IsGenerator Q) (g : IsGenerator R) : IsGenerator (Q+R) :=
  ⟨fun i => by simp [sum_add_distrib, h.row_sum, g.row_sum],
    fun e => add_nonneg (h.offDiag e) (g.offDiag e)⟩

/-- Identifications imposed at the shared interface. -/
inductive Seam (f : Y → A) (g : Y → B) : A ⊕ B → A ⊕ B → Prop
  | port (y : Y) : Seam f g (.inl (f y)) (.inr (g y))

/-- State space after interface identification. -/
abbrev Glued (f : Y → A) (g : Y → B) := Quot (Seam f g)
instance (f : Y → A) (g : Y → B) [Finite A] [Finite B] : Finite (Glued f g) :=
  Finite.of_surjective (Quot.mk _) Quot.mk_surjective

instance (f : Y → A) (g : Y → B) [Finite A] [Finite B] : Fintype (Glued f g) :=
  Fintype.ofFinite _

/-- Inclusion of the first state space. -/
abbrev left (f : Y → A) (g : Y → B) (a : A) : Glued f g := Quot.mk _ (.inl a)
/-- Inclusion of the second state space. -/
abbrev right (f : Y → A) (g : Y → B) (b : B) : Glued f g := Quot.mk _ (.inr b)

/-- Matching boundary states become equal. -/
theorem identify (f : Y → A) (g : Y → B) (y : Y) : left f g (f y) = right f g (g y) :=
  Quot.sound (.port y)

/-- Combine compatible state functions. -/
def glue {f : Y → A} {g : Y → B} (u : A → C) (v : B → C) (h : ∀ y, u (f y) = v (g y)) :
    Glued f g → C := Quot.lift (Sum.elim u v) (by rintro _ _ ⟨y⟩; exact h y)

/-- Uniqueness of the glued function. -/
theorem glue_unique {f : Y → A} {g : Y → B} (u : A → C) (v : B → C)
    (h : ∀ y, u (f y) = v (g y)) (p : Glued f g → C)
    (hl : p ∘ left f g = u) (hr : p ∘ right f g = v) : p = glue u v h := by
  funext t; obtain ⟨a | b⟩ := t
  · exact congrFun hl a
  · exact congrFun hr b

/-- Pushout of the underlying cospans, with both row generators summed on the quotient. -/
abbrev serial (M : Process X Y) (N : Process Y Z) : Process X Z :=
  let l := left M.output N.input
  let r := right M.output N.input
  letI := Fintype.ofFinite (Glued M.output N.input)
  ⟨_, l ∘ M.input, r ∘ N.output, transport l M.Q + transport r N.Q,
    by exact add_generator (transport_generator l M.generator) (transport_generator r N.generator)⟩

/-- Disjoint union of the apices, with independent dynamics on the two summands. -/
abbrev parallel (M : Process X Y) (N : Process U V) : Process (X ⊕ U) (Y ⊕ V) :=
  ⟨M.State ⊕ N.State, Sum.map M.input N.input, Sum.map M.output N.output,
    transport Sum.inl M.Q + transport Sum.inr N.Q,
    by exact add_generator (transport_generator _ M.generator) (transport_generator _ N.generator)⟩

/-- Identity process on a finite state space. -/
abbrev identity [Fintype X] : Process X X := ⟨X, id, id, 0, ⟨by simp, by simp⟩⟩

/-- Underlying arrow in the upstream finite-cospan hypergraph category. -/
def wiring {X Y : HypergraphCategory.FinCospan} (M : Process X.obj Y.obj) :
    Quiver.Hom X Y := HypergraphCategory.diagram M.input M.output

/-- Weak generator pairing. Point indicators recover every matrix entry. -/
def action (M : Process X Y) (p f : M.State → ℝ) := (p ᵥ* M.Q) ⬝ᵥ f

private theorem transport_action [Fintype A] [Fintype B] (k : A → B) (Q : Matrix A A ℝ)
    (p f : B → ℝ) :
    (p ᵥ* transport k Q) ⬝ᵥ f = ((p ∘ k) ᵥ* Q) ⬝ᵥ (f ∘ k) := by
  rw [transport, ← vecMul_vecMul, ← vecMul_vecMul, vecMul_transpose, inc_pull]
  exact push_pair k _ f

/-- Inclusion of the first apex in the pushout. -/
abbrev inLeft (M : Process X Y) (N : Process Y Z) := left M.output N.input
/-- Inclusion of the second apex in the pushout. -/
abbrev inRight (M : Process X Y) (N : Process Y Z) := right M.output N.input

private theorem two_actions {S : Type} [Fintype S] [Fintype A] [Fintype B]
    (l : A → S) (r : B → S) (Q : Matrix A A ℝ) (T : Matrix B B ℝ) (p f : S → ℝ) :
    (p ᵥ* (transport l Q + transport r T)) ⬝ᵥ f =
      ((p ∘ l) ᵥ* Q) ⬝ᵥ (f ∘ l) + ((p ∘ r) ᵥ* T) ⬝ᵥ (f ∘ r) := by
  rw [vecMul_add, add_dotProduct, transport_action, transport_action]

/-- Action of a serial composite. -/
theorem serial_action (M : Process X Y) (N : Process Y Z) (p f : (serial M N).State → ℝ) :
    action (serial M N) p f = action M (p ∘ inLeft M N) (f ∘ inLeft M N) +
      action N (p ∘ inRight M N) (f ∘ inRight M N) := two_actions (S :=
        (serial M N).State) _ _ _ _ _ _

/-- Action of a parallel composite. -/
theorem parallel_action (M : Process X Y) (N : Process U V) (p f : (parallel M N).State → ℝ) :
    action (parallel M N) p f = action M (p ∘ Sum.inl) (f ∘ Sum.inl) +
      action N (p ∘ Sum.inr) (f ∘ Sum.inr) := two_actions (S := (parallel M N).State) _ _ _ _ _ _

/-- Parallel composition preserves the generator conditions. -/
theorem parallel_generator (M : Process X Y) (N : Process U V) :
    (parallel M N).Q = Matrix.fromBlocks M.Q 0 0 N.Q := by
  classical
  ext (s | t) (i | j) <;>
    simp [transport_entry, ite_and]

/-- Steady-state balance with boundary currents. -/
def Steady [Fintype X] [Fintype Y] (M : Process X Y) (p : M.State → ℝ)
    (I : X → ℝ) (O : Y → ℝ) : Prop := p ᵥ* M.Q + push M.input I - push M.output O = 0

/-- Characterization of open steady states. -/
theorem steady_iff [Fintype X] [Fintype Y] (M : Process X Y) (p : M.State → ℝ)
    (I : X → ℝ) (O : Y → ℝ) : Steady M p I O ↔ ∀ f,
    action M p f + I ⬝ᵥ (f ∘ M.input) - O ⬝ᵥ (f ∘ M.output) = 0 := by
  classical
  have H (f : M.State → ℝ) :
      (p ᵥ* M.Q + push M.input I - push M.output O) ⬝ᵥ f =
        action M p f + I ⬝ᵥ (f ∘ M.input) - O ⬝ᵥ (f ∘ M.output) := by
    rw [sub_dotProduct, add_dotProduct, push_pair, push_pair, action]
  constructor
  · intro h f; unfold Steady at h; rw [← H, h, zero_dotProduct]
  · intro h; funext s
    simpa only [← H, dotProduct_single_one, Pi.zero_apply] using h (Pi.single s 1)

/-- A pair of residuals annihilating every compatible test potential is a signed
interface current. Dualizing the difference of the two restriction maps works
also for repeated and unused ports. -/
private theorem interface_current [Fintype A] [Fintype B] [Fintype Y]
    (o : Y → A) (i : Y → B) (a : A → ℝ) (b : B → ℝ)
    (h : ∀ f g, (∀ y, f (o y) = g (i y)) → a ⬝ᵥ f + b ⬝ᵥ g = 0) :
    ∃ J : Y → ℝ, (∀ f, a ⬝ᵥ f = J ⬝ᵥ (f ∘ o)) ∧ (∀ g, b ⬝ᵥ g = -(J ⬝ᵥ (g ∘ i))) := by
  classical
  let delta : ((A → ℝ) × (B → ℝ)) →ₗ[ℝ] (Y → ℝ) :=
    { toFun := fun t => t.1 ∘ o - t.2 ∘ i
      map_add' := by intro x z; ext y; change (x.1 (o y) + z.1 (o y)) - (x.2 (i y) +
        z.2 (i y)) = _; simp; ring
      map_smul' := by intro c x; ext y; exact (mul_sub c _ _).symm }
  let F := ((dotProductEquiv ℝ A a).coprod (dotProductEquiv ℝ B b))
  have hf : F ∈ (LinearMap.ker delta).dualAnnihilator := by
    rw [Submodule.mem_dualAnnihilator]
    intro t ht
    apply h
    intro y
    exact sub_eq_zero.mp (congrFun (show delta t = 0 from ht) y)
  rw [← LinearMap.range_dualMap_eq_dualAnnihilator_ker] at hf
  obtain ⟨j, hj⟩ := hf
  obtain ⟨J, rfl⟩ := (dotProductEquiv ℝ Y).surjective j
  have eqn (f : A → ℝ) (g : B → ℝ) :
      J ⬝ᵥ (f ∘ o - g ∘ i) = a ⬝ᵥ f + b ⬝ᵥ g := LinearMap.congr_fun hj (f,g)
  refine ⟨J, fun f => ?_, fun g => ?_⟩
  · simpa [Function.comp_def] using (eqn f 0).symm
  · simpa [Function.comp_def] using (eqn 0 g).symm

/-- Steady states of a serial composite via a common current. -/
theorem serial_steady_iff [Fintype X] [Fintype Y] [Fintype Z]
    (M : Process X Y) (N : Process Y Z) (p : (serial M N).State → ℝ) (I : X → ℝ)
    (O : Z → ℝ) : Steady (serial M N) p I O ↔
      ∃ J, Steady M (p ∘ inLeft M N) I J ∧ Steady N (p ∘ inRight M N) J O := by
  let a := (p ∘ inLeft M N) ᵥ* M.Q + push M.input I
  let b := (p ∘ inRight M N) ᵥ* N.Q - push N.output O
  constructor
  · intro hs
    have H (f g) (e : ∀ y, f (M.output y) = g (N.input y)) : a ⬝ᵥ f + b ⬝ᵥ g = 0 := by
      have eqn := (steady_iff ..).mp hs (glue f g e)
      rw [serial_action M N p (glue f g e)] at eqn
      change action M _ f + action N _ g + I ⬝ᵥ (f ∘ M.input) - O ⬝ᵥ (g ∘ N.output) = 0 at eqn
      simp only [a, b, add_dotProduct, sub_dotProduct, push_pair]
      unfold action at eqn
      linarith
    obtain ⟨J, h1, h2⟩ := interface_current M.output N.input a b H
    refine ⟨J, (steady_iff ..).mpr fun f => ?_, (steady_iff ..).mpr fun g => ?_⟩
    · simpa only [a, add_dotProduct, push_pair, action, sub_eq_zero] using h1 f
    · have hb := h2 g
      simp only [b, sub_dotProduct, push_pair] at hb
      unfold action
      linarith
  · rintro ⟨J, hm, hn⟩
    apply (steady_iff ..).mpr
    intro f
    have eqn := (steady_iff ..).mp hm (f ∘ inLeft M N)
    have eqn' := (steady_iff ..).mp hn (f ∘ inRight M N)
    have same : (f ∘ inLeft M N) ∘ M.output = (f ∘ inRight M N) ∘ N.input :=
      funext fun y => congrArg f (identify _ _ y)
    rw [same] at eqn
    rw [serial_action]
    change _ + I ⬝ᵥ ((f ∘ inLeft M N) ∘ M.input) - O ⬝ᵥ ((f ∘ inRight M N) ∘ N.output) = 0
    linarith

/-- Uniqueness of the glued steady state. -/
theorem steady_glue_unique [Fintype X] [Fintype Y] [Fintype Z]
    (M : Process X Y) (N : Process Y Z) {p q I J O}
    (hm : Steady M p I J) (hn : Steady N q J O) (h : ∀ y, p (M.output y) = q (N.input y)) :
    ∃! t, Steady (serial M N) t I O ∧ t ∘ inLeft M N = p ∧ t ∘ inRight M N = q :=
  ⟨glue p q h, ⟨(serial_steady_iff ..).mpr ⟨J, hm, hn⟩, rfl, rfl⟩,
    fun t ht => glue_unique p q h t ht.2.1 ht.2.2⟩

/-- Criterion for equilibrium of a closed composite. -/
theorem closed_equilibrium_iff [Fintype X] [Fintype Y] [Fintype Z]
    (M : Process X Y) (N : Process Y Z) (p : (serial M N).State → ℝ) :
    p ᵥ* (serial M N).Q = 0 ↔ ∃ J, Steady M (p ∘ inLeft M N) 0 J ∧
      Steady N (p ∘ inRight M N) J 0 := by
  simpa [Steady, push] using serial_steady_iff M N p 0 0

/-- Layout of the population and current coordinates in a numbered signal bank. -/
abbrev Layout (X : Type) (n : ℕ) := (X ⊕ X) ≃ Fin n

/-- Boundary population component. -/
def value {n} (a : Layout X n) (x : Fin n → ℝ) (i : X) := x (a (.inl i))
/-- Boundary current component. -/
def current {n} (a : Layout X n) (x : Fin n → ℝ) (i : X) := x (a (.inr i))
/-- Pair boundary populations with currents. -/
def pack {n} (a : Layout X n) (p j : X → ℝ) : Fin n → ℝ := Sum.elim p j ∘ a.symm

private theorem value_pack {n} (a : Layout X n) (p j : X → ℝ) : value a (pack a p j) = p := by
  ext; simp [value, pack]
private theorem current_pack {n} (a : Layout X n) (p j : X → ℝ) : current a (pack a p j) = j := by
  ext; simp [current, pack]

/-- Boundary relation obtained by eliminating internal states. -/
def blackBox [Fintype X] [Fintype Y] {m n} (M : Process X Y) (a : Layout X m) (b : Layout Y n) :
    SignalFlowGraphs.LinRel ℝ m n where
  carrier := {t | ∃ p, p ∘ M.input = value a t.1 ∧ p ∘ M.output = value b t.2 ∧
    Steady M p (current a t.1) (current b t.2)}
  zero_mem' := ⟨0, rfl, rfl, by change Steady M 0 0 0; simp [Steady, push]⟩
  add_mem' := by
    rintro x y ⟨p, hp, hq, hs⟩ ⟨q, gp, gq, gs⟩
    refine ⟨p+q, congrArg₂ (· + ·) hp gp, congrArg₂ (· + ·) hq gq, ?_⟩
    unfold Steady push at *
    change _ + ((current a x.1 + current a y.1) ᵥ* _) -
      ((current b x.2 + current b y.2) ᵥ* _) = 0
    simp only [add_vecMul]
    linear_combination hs + gs
  smul_mem' := by
    rintro c x ⟨p, hp, hq, hs⟩
    refine ⟨c • p, congrArg (c • ·) hp, congrArg (c • ·) hq, ?_⟩
    unfold Steady push at *
    change _ + ((c • current a x.1) ᵥ* _) - ((c • current b x.2) ᵥ* _) = 0
    simp only [smul_vecMul, ← smul_add, ← smul_sub, hs, smul_zero]

/-- Criterion for membership in the boundary relation. -/
theorem mem_blackBox [Fintype X] [Fintype Y] {m n} (M : Process X Y) (a : Layout X m)
    (b : Layout Y n) (x : Fin m → ℝ) (y : Fin n → ℝ) :
    (x,y) ∈ blackBox M a b ↔ ∃ p, p ∘ M.input = value a x ∧ p ∘ M.output = value b y ∧
      Steady M p (current a x) (current b y) := Iff.rfl

/-- Serial composition becomes composition of relations. -/
theorem blackBox_serial [Fintype X] [Fintype Y] [Fintype Z] {m n k}
    (M : Process X Y) (N : Process Y Z) (a : Layout X m) (b : Layout Y n) (c : Layout Z k) :
    blackBox (serial M N) a c = SignalFlowGraphs.comp (blackBox M a b) (blackBox N b c) := by
  ext ⟨x,z⟩
  rw [SignalFlowGraphs.mem_comp]
  constructor
  · rintro ⟨p, hp, hq, hs⟩
    obtain ⟨J, hm, hn⟩ := (serial_steady_iff ..).mp hs
    let v := (p ∘ inLeft M N) ∘ M.output
    have hv : (p ∘ inRight M N) ∘ N.input = v := funext fun y => congrArg p (identify _ _ y).symm
    refine ⟨pack b v J, ⟨p ∘ inLeft M N, hp, (value_pack ..).symm, ?_⟩,
      ⟨p ∘ inRight M N, hv.trans (value_pack ..).symm, hq, ?_⟩⟩
    · rwa [current_pack]
    · rwa [current_pack]
  · rintro ⟨y, ⟨p, hp, hq, hm⟩, ⟨q, gp, gq, hn⟩⟩
    have e (j) := congrFun (hq.trans gp.symm) j
    exact ⟨glue p q e, hp, gq, (serial_steady_iff ..).mpr ⟨_, hm, hn⟩⟩

private theorem push_id [Fintype X] (I : X → ℝ) : push id I = I := by
  classical
  ext i
  simp [push, incidence, vecMul, dotProduct, mul_ite]

private theorem identity_steady [Fintype X] (p I O : X → ℝ) :
    Steady identity p I O ↔ I = O := by
  change p ᵥ* (0 : Matrix X X ℝ) + push id I - push id O = 0 ↔ _
  simp [push_id, sub_eq_zero]

/-- Identity process gives the equality relation. -/
theorem blackBox_identity [Fintype X] {m} (a : Layout X m) :
    blackBox identity a a = SignalFlowGraphs.identity ℝ m := by
  ext ⟨x,y⟩
  rw [SignalFlowGraphs.mem_identity, mem_blackBox]
  constructor
  · rintro ⟨p, hp, hq, hs⟩
    have hv := hq.symm.trans hp
    have hj := (identity_steady _ _ _).mp hs
    ext k
    obtain ⟨i | i, rfl⟩ := a.surjective k
    · exact congrFun hv i
    · exact (congrFun hj i).symm
  · rintro rfl
    exact ⟨value a y, rfl, rfl, (identity_steady ..).mpr rfl⟩

private theorem split_pair [Fintype A] [Fintype B] (p f : A ⊕ B → ℝ) :
    p ⬝ᵥ f = (p ∘ Sum.inl) ⬝ᵥ (f ∘ Sum.inl) + (p ∘ Sum.inr) ⬝ᵥ (f ∘ Sum.inr) :=
  Fintype.sum_sum_type _

/-- Steady states of a parallel composite. -/
theorem parallel_steady_iff [Fintype X] [Fintype Y] [Fintype U] [Fintype V]
    (M : Process X Y) (N : Process U V) (p : M.State ⊕ N.State → ℝ) (I : X ⊕ U → ℝ)
    (O : Y ⊕ V → ℝ) : Steady (parallel M N) p I O ↔
      Steady M (p ∘ Sum.inl) (I ∘ Sum.inl) (O ∘ Sum.inl) ∧
      Steady N (p ∘ Sum.inr) (I ∘ Sum.inr) (O ∘ Sum.inr) := by
  simp only [steady_iff]
  have H (f : M.State ⊕ N.State → ℝ) :
      action (parallel M N) p f + I ⬝ᵥ (f ∘ (parallel M N).input) -
        O ⬝ᵥ (f ∘ (parallel M N).output) =
      (action M (p ∘ Sum.inl) (f ∘ Sum.inl) +
        (I ∘ Sum.inl) ⬝ᵥ ((f ∘ Sum.inl) ∘ M.input) - (O ∘ Sum.inl) ⬝ᵥ ((f ∘ Sum.inl) ∘ M.output)) +
      (action N (p ∘ Sum.inr) (f ∘ Sum.inr) +
        (I ∘ Sum.inr) ⬝ᵥ ((f ∘ Sum.inr) ∘ N.input) - (O ∘ Sum.inr) ⬝ᵥ ((f ∘ Sum.inr) ∘
          N.output)) := by
    rw [parallel_action M N p f, split_pair I, split_pair O]
    dsimp [Function.comp_def, parallel]
    ring
  simp_rw [H]
  constructor
  · intro h
    constructor
    · intro f
      simpa [Function.comp_def, action] using h (Sum.elim f 0)
    · intro g
      simpa [Function.comp_def, action] using h (Sum.elim 0 g)
  · rintro ⟨h,g⟩ f; rw [h, g, add_zero]

/-- Arrangement of parallel boundary data. -/
def tensorLayout {m n} (a : Layout X m) (b : Layout U n) : Layout (X ⊕ U) (m+n) :=
  ((Equiv.sumSumSumComm X U X U).trans (a.sumCongr b)).trans finSumFinEquiv

private theorem tensor_value {m n} (a : Layout X m) (b : Layout U n) (x : Fin m → ℝ)
    (u : Fin n → ℝ) : value (tensorLayout a b) (Fin.append x u) =
      Sum.elim (value a x) (value b u) := by
  funext i; cases i <;> simp [value, tensorLayout, Equiv.sumSumSumComm]
private theorem tensor_current {m n} (a : Layout X m) (b : Layout U n) (x : Fin m → ℝ)
    (u : Fin n → ℝ) : current (tensorLayout a b) (Fin.append x u) =
      Sum.elim (current a x) (current b u) := by
  funext i; cases i <;> simp [current, tensorLayout, Equiv.sumSumSumComm]

/-- Parallel composition becomes a product of relations. -/
theorem blackBox_parallel [Fintype X] [Fintype Y] [Fintype U] [Fintype V] {m n k l}
    (M : Process X Y) (N : Process U V) (a : Layout X m) (b : Layout Y n)
    (c : Layout U k) (d : Layout V l) : blackBox (parallel M N) (tensorLayout a c)
      (tensorLayout b d) = SignalFlowGraphs.tensor (blackBox M a b) (blackBox N c d) := by
  ext ⟨i,o⟩
  obtain ⟨x,u,rfl⟩ : ∃ x u, i = Fin.append (m := m) (n := k) x u :=
    ⟨_, _, Fin.append_castAdd_natAdd.symm⟩
  obtain ⟨y,v,rfl⟩ : ∃ y v, o = Fin.append (m := n) (n := l) y v :=
    ⟨_, _, Fin.append_castAdd_natAdd.symm⟩
  rw [SignalFlowGraphs.mem_tensor, mem_blackBox, mem_blackBox, mem_blackBox]
  simp only [tensor_value, tensor_current, parallel_steady_iff]
  constructor
  · rintro ⟨p,h,g,hm,hn⟩
    exact ⟨⟨p ∘ Sum.inl, funext fun j => congrFun h (.inl j), funext fun j => congrFun g (.inl j),
      hm⟩,
      ⟨p ∘ Sum.inr, funext fun j => congrFun h (.inr j), funext fun j => congrFun g (.inr j), hn⟩⟩
  · rintro ⟨⟨p,h,g,hm⟩, ⟨q,h',g',hn⟩⟩
    refine ⟨Sum.elim p q, ?_, ?_, hm, hn⟩
    · funext j; cases j with
      | inl j => exact congrFun h j
      | inr j => exact congrFun h' j
    · funext j; cases j with
      | inl j => exact congrFun g j
      | inr j => exact congrFun g' j

end
end FormalChem.Composition.MarkovComposition
