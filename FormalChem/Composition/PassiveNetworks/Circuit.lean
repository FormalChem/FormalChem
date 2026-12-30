module

public import FormalChem.Composition.PassiveNetworks.Dirichlet

/-!
# Phase banks, passive circuits and Lagrangian relations

## Physical Scope
- Quantities use the units and types declared by this module.
- Positivity and regularity hypotheses mark its admissible regime.
- Equations follow the stated coordinates and constitutive conventions.
- Results cover the finite or asymptotic regime in their hypotheses.
- Behavior outside those hypotheses is not inferred by these results.
-/

@[expose] public section

namespace FormalChem.Composition.PassiveNetworks

noncomputable section

open Matrix Chemlib.Composition
open scoped Matrix
open SignalFlowGraphs (Signal)

variable {b k e : ℕ}

/-- Port groupings retain the order of phase coordinates under tensor. -/
inductive Bank
  | ports (n : ℕ)
  | pair (left right : Bank)

namespace Bank

/-- Number of circuit ports. -/
abbrev count : Bank → ℕ
  | .ports n => n
  | .pair a b => a.count + b.count

/-- Dimension of the boundary representation. -/
abbrev width : Bank → ℕ
  | .ports n => n + n
  | .pair a b => a.width + b.width

end Bank

/-- Projection to the first group of coordinates. -/
def first (m n : ℕ) : Vec (m + n) →ₗ[ℝ] Vec m where
  toFun x := x ∘ Fin.castAdd n
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Projection to the second group of coordinates. -/
def last (m n : ℕ) : Vec (m + n) →ₗ[ℝ] Vec n where
  toFun x := x ∘ Fin.natAdd m
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem dot_append {m n : ℕ} (x i : Vec m) (y j : Vec n) :
    Fin.append x y ⬝ᵥ Fin.append i j = x ⬝ᵥ i + y ⬝ᵥ j := by
  unfold dotProduct
  rw [Fin.sum_univ_add]
  simp

namespace Bank

/-- Extract the potential or the oriented current coordinates from a phase bank. -/
def coordinates (current : Bool) : (a : Bank) → Vec a.width →ₗ[ℝ] Vec a.count
  | .ports n => if current then last n n else first n n
  | .pair a b => GraphicalLinearAlgebra.appendSignals.comp
      (((coordinates current a).comp (first a.width b.width)).prod
       ((coordinates current b).comp (last a.width b.width)))

/-- Voltage component of boundary data. -/
def voltage := coordinates false
/-- Flow component of boundary data. -/
def flow := coordinates true

/-- Power at a circuit boundary. -/
def portPower (a : Bank) (x : Vec a.width) : ℝ := a.voltage x ⬝ᵥ a.flow x

private theorem power_pair (a b : Bank) (x : Vec (a.pair b).width) :
    (a.pair b).portPower x = a.portPower (first _ _ x) + b.portPower (last _ _ x) :=
  dot_append ..

/-- Voltage of the first state paired with current of the second state. -/
def work (X : Bank) (x y : Vec X.width) := X.voltage x ⬝ᵥ X.flow y

/-- Transport an ordered coordinate vector across an equality of widths. -/
def reindex {m n : ℕ} (h : m = n) (x : Vec m) : Vec n := x ∘ Fin.cast h.symm

private theorem reindex_cancel {m n : ℕ} (h : m = n) (x : Vec n) :
    reindex h (reindex h.symm x) = x := by
  subst n
  rfl

/-- A regrouping reindexes ordered coordinates by an equality of widths. The transported
voltage-current pairing must agree for every pair of states. -/
structure Regroup (X Y : Bank) where
  width_eq : X.width = Y.width
  work_eq : ∀ x y, X.work x y = Y.work (reindex width_eq x) (reindex width_eq y)

theorem Regroup.reverse {X Y : Bank} (r : Regroup X Y) : Regroup Y X where
  width_eq := r.width_eq.symm
  work_eq x y := by simpa only [reindex_cancel] using
                      (r.work_eq (reindex r.width_eq.symm x) (reindex r.width_eq.symm y)).symm

private theorem work_append (X Y : Bank) (x u : Vec X.width) (y v : Vec Y.width) :
    (X.pair Y).work (Fin.append x y) (Fin.append u v) = X.work x u + Y.work y v := by
  change Fin.append (X.voltage (first _ _ _)) (Y.voltage (last _ _ _)) ⬝ᵥ
    Fin.append (X.flow (first _ _ _)) (Y.flow (last _ _ _)) = _
  simp only [dot_append, first, last, LinearMap.coe_mk, AddHom.coe_mk,
    Function.comp_def, Fin.append_left, Fin.append_right, work]

private theorem splitVec {m n : ℕ} (x : Vec (m + n)) :
    ∃ (a : Vec m) (b : Vec n), x = Fin.append a b :=
  ⟨first m n x,last m n x,Fin.append_castAdd_natAdd.symm⟩

theorem regroupAssoc (X Y Z : Bank) : Regroup ((X.pair Y).pair Z) (X.pair (Y.pair Z)) where
  width_eq := Nat.add_assoc ..
  work_eq x t := by
    obtain ⟨xy,z,rfl⟩ := splitVec x
    obtain ⟨x,y,rfl⟩ := splitVec xy
    obtain ⟨uv,w,rfl⟩ := splitVec t
    obtain ⟨u,v,rfl⟩ := splitVec uv
    have assocVec (a : Vec X.width) (b : Vec Y.width) (c : Vec Z.width) :
        reindex (Nat.add_assoc ..) (Fin.append (Fin.append a b) c) =
          Fin.append a (Fin.append b c) := by rw [Fin.append_assoc]; rfl
    simp only [assocVec, work_append, add_assoc]

private theorem empty_work (x y : Vec (ports 0).width) : (ports 0).work x y = 0 := by
  unfold work dotProduct
  exact Finset.sum_of_isEmpty _

theorem regroupLeft (X : Bank) : Regroup ((ports 0).pair X) X where
  width_eq := Nat.zero_add _
  work_eq x y := by
    obtain ⟨a,x,rfl⟩ := splitVec x
    obtain ⟨b,y,rfl⟩ := splitVec y
    rw [work_append]
    have h (i : Vec 0) (v : Vec X.width) :
        reindex (Nat.zero_add _) (Fin.append i v) = v := by
      rw [Fin.append_left_nil i v rfl]; rfl
    rw [h, h, empty_work a b, zero_add]

theorem regroupRight (X : Bank) : Regroup (X.pair (ports 0)) X where
  width_eq := Nat.add_zero _
  work_eq x y := by
    obtain ⟨x,a,rfl⟩ := splitVec x
    obtain ⟨y,b,rfl⟩ := splitVec y
    rw [work_append]
    rw [empty_work a b, add_zero]
    simp only [reindex, Fin.append_right_nil _ _ rfl, Fin.cast_refl, Function.comp_id]

end Bank

variable {X Y Z U : Bank}

/-- Concatenated input and output potentials, ordered inputs first. -/
def voltages (X Y : Bank) : (Vec X.width × Vec Y.width) →ₗ[ℝ] Vec (X.count + Y.count) :=
  GraphicalLinearAlgebra.appendSignals.comp (X.voltage.prodMap Y.voltage)

/-- Currents entering the device at both of its banks. -/
def currents (X Y : Bank) : (Vec X.width × Vec Y.width) →ₗ[ℝ] Vec (X.count + Y.count) :=
  GraphicalLinearAlgebra.appendSignals.comp (X.flow.prodMap (-Y.flow))

private theorem oriented_work (x : Vec X.width) (y : Vec Y.width) :
    voltages X Y (x,y) ⬝ᵥ currents X Y (x,y) = X.portPower x - Y.portPower y := by
  change Fin.append (X.voltage x) (Y.voltage y) ⬝ᵥ Fin.append (X.flow x) (-(Y.flow y)) = _
  rw [dot_append, dotProduct_neg, sub_eq_add_neg]
  rfl

/-- Finite expressions of real passive components and ideal connections. -/
inductive Circuit : Bank → Bank → Type
  | component {X Y : Bank} {k e : ℕ} (network : Network (X.count + Y.count) k e) : Circuit X Y
  | regroup {X Y : Bank} (r : X.Regroup Y) : Circuit X Y
  | wire (X : Bank) : Circuit X X
  | swap (X Y : Bank) : Circuit (X.pair Y) (Y.pair X)
  | series {X Y Z : Bank} (f : Circuit X Y) (g : Circuit Y Z) : Circuit X Z
  | tensor {X Y Z U : Bank} (f : Circuit X Y) (g : Circuit Z U) :
      Circuit (X.pair Z) (Y.pair U)

namespace Circuit

/-- Linear port semantics in the existing signal-flow PROP. -/
def blackBox : {X Y : Bank} → Circuit X Y → Rel X.width Y.width
  | _, _, .component N => N.behavior.comap ((voltages _ _).prod (currents _ _))
  | _, _, .regroup r => SignalFlowGraphs.castRel rfl r.width_eq (SignalFlowGraphs.identity ℝ _)
  | _, _, .wire X => SignalFlowGraphs.identity ℝ X.width
  | _, _, .swap X Y => SignalFlowGraphs.braiding ℝ X.width Y.width
  | _, _, .series f g => SignalFlowGraphs.comp f.blackBox g.blackBox
  | _, _, .tensor f g => SignalFlowGraphs.tensor f.blackBox g.blackBox

/-- Physical solutions retain total dissipation. Each component supplies its
internal potentials. A serial interface carries one potential and one oriented
current per port. The two currents entering the adjacent devices have opposite signs. -/
def Operates : {X Y : Bank} → Circuit X Y → Vec X.width → Vec Y.width → ℝ → Prop
  | X, Y, .component N, x, y, d =>
      ∃ u, N.internalCurrent (voltages X Y (x,y)) u = 0 ∧
        N.boundaryCurrent (voltages X Y (x,y)) u = currents X Y (x,y) ∧
        d = N.power (voltages X Y (x,y)) u
  | _, _, .regroup r, x, y, d => y = Bank.reindex r.width_eq x ∧ d = 0
  | _, _, .wire _, x, y, d => y = x ∧ d = 0
  | _, _, .swap X Y, x, y, d =>
      y = Fin.append (last X.width Y.width x) (first X.width Y.width x) ∧ d = 0
  | _, _, .series f g, x, z, d => ∃ y p q, f.Operates x y p ∧ g.Operates y z q ∧ d = p + q
  | _, _, .tensor f g, x, y, d => ∃ p q,
      f.Operates (first _ _ x) (first _ _ y) p ∧
      g.Operates (last _ _ x) (last _ _ y) q ∧ d = p + q

private theorem mem_reindex {m n : ℕ} (h : m = n) (x : Vec m) (y : Vec n) :
    (x, y) ∈ SignalFlowGraphs.castRel rfl h (SignalFlowGraphs.identity ℝ _) ↔
      y = Bank.reindex h x := by
  subst n
  rw [SignalFlowGraphs.mem_castRel, SignalFlowGraphs.mem_identity]
  rfl

private theorem mem_parallel {a b c d : ℕ} (R : Rel a b) (S : Rel c d)
    (x : Vec (a + c)) (y : Vec (b + d)) :
    (x,y) ∈ SignalFlowGraphs.tensor R S ↔
      (first _ _ x, first _ _ y) ∈ R ∧ (last _ _ x, last _ _ y) ∈ S := by
  obtain ⟨u,v,rfl⟩ : ∃ u v, x = Fin.append (m := a) (n := c) u v :=
    ⟨_, _, Fin.append_castAdd_natAdd.symm⟩
  obtain ⟨w,z,rfl⟩ : ∃ w z, y = Fin.append (m := b) (n := d) w z :=
    ⟨_, _, Fin.append_castAdd_natAdd.symm⟩
  rw [SignalFlowGraphs.mem_tensor]
  simp [first, last, Function.comp_def]

private theorem mem_swap {a b : ℕ} (x : Vec (a + b)) (y : Vec (b + a)) :
    (x,y) ∈ SignalFlowGraphs.braiding ℝ a b ↔ y = Fin.append (last a b x) (first a b x) := by
  obtain ⟨u,v,rfl⟩ : ∃ u v, x = Fin.append (m := a) (n := b) u v :=
    ⟨_, _, Fin.append_castAdd_natAdd.symm⟩
  rw [SignalFlowGraphs.mem_braiding]
  simp [first, last, Function.comp_def]

/-- Exact characterization of the circuit boundary relation. -/
theorem blackBox_exact (f : Circuit X Y) (x : Vec X.width) (y : Vec Y.width) :
    (x, y) ∈ f.blackBox ↔ ∃ d, f.Operates x y d := by
  induction f with
  | component N =>
    change (_, _) ∈ N.behavior ↔ _
    rw [N.mem_behavior]
    exact ⟨fun ⟨u,h,j⟩ => ⟨_, u, h, j, rfl⟩, fun ⟨_,u,h,j,_⟩ => ⟨u,h,j⟩⟩
  | regroup r => exact ⟨fun h => ⟨0,(mem_reindex ..).mp h,rfl⟩,
      fun ⟨_,h,_⟩ => (mem_reindex ..).mpr h⟩
  | wire => simp [blackBox, Operates]
  | swap => simp [blackBox, Operates, mem_swap]
  | series f g hf hg =>
    rw [blackBox, SignalFlowGraphs.mem_comp]
    simp_rw [hf, hg]
    exact ⟨fun ⟨w,⟨p,h⟩,q,j⟩ => ⟨_,w,p,q,h,j,rfl⟩,
      fun ⟨_,w,p,q,h,j,_⟩ => ⟨w,⟨p,h⟩,q,j⟩⟩
  | tensor f g hf hg =>
    rw [blackBox, mem_parallel]
    rw [hf,hg]
    exact ⟨fun ⟨⟨p,h⟩,q,j⟩ => ⟨_,p,q,h,j,rfl⟩, fun ⟨_,p,q,h,j,_⟩ => ⟨⟨p,h⟩,q,j⟩⟩

/-- Boundary behavior of a wire. -/
theorem blackBox_wire (X : Bank) : (wire X).blackBox = SignalFlowGraphs.identity ℝ X.width := rfl

/-- Boundary behavior of a swap. -/
theorem blackBox_swap (X Y : Bank) :
    (swap X Y).blackBox = SignalFlowGraphs.braiding ℝ X.width Y.width := rfl

/-- Boundary behavior of circuits in series. -/
theorem blackBox_series (f : Circuit X Y) (g : Circuit Y Z) :
    (f.series g).blackBox = SignalFlowGraphs.comp f.blackBox g.blackBox := rfl

/-- Boundary behavior of circuits in parallel. -/
theorem blackBox_tensor (f : Circuit X Y) (g : Circuit Z U) :
    (f.tensor g).blackBox = SignalFlowGraphs.tensor f.blackBox g.blackBox := rfl

/-- Power balance across the circuit. -/
theorem power_balance (f : Circuit X Y) {x : Vec X.width} {y : Vec Y.width} {d : ℝ}
    (h : f.Operates x y d) : d = X.portPower x - Y.portPower y ∧ 0 ≤ d := by
  induction f generalizing d with
  | component N =>
    obtain ⟨u,h,j,rfl⟩ := h
    exact ⟨(N.boundary_power _ u h).symm.trans (j ▸ oriented_work x y), N.power_nonneg ..⟩
  | regroup r =>
    obtain ⟨rfl,rfl⟩ := h
    exact ⟨(sub_eq_zero.mpr (r.work_eq x x)).symm, le_rfl⟩
  | wire =>
    obtain ⟨rfl,rfl⟩ := h
    simp
  | swap X Y =>
    obtain ⟨rfl,rfl⟩ := h
    constructor
    · rw [Bank.power_pair X Y, Bank.power_pair Y X]
      simp [first, last, Function.comp_def, add_comm]
    · exact le_rfl
  | series f g hf hg =>
    obtain ⟨w,p,q,h,j,rfl⟩ := h
    obtain ⟨hp,hpn⟩ := hf h
    obtain ⟨hq,hqn⟩ := hg j
    exact ⟨by linarith, add_nonneg hpn hqn⟩
  | tensor f g hf hg =>
    obtain ⟨p,q,h,j,rfl⟩ := h
    obtain ⟨hp,hpn⟩ := hf h
    obtain ⟨hq,hqn⟩ := hg j
    exact ⟨by rw [Bank.power_pair, Bank.power_pair, hp, hq]; ring, add_nonneg hpn hqn⟩

/-- Passivity of the circuit boundary relation. -/
theorem blackBox_passive (f : Circuit X Y) {x : Vec X.width} {y : Vec Y.width}
    (h : (x, y) ∈ f.blackBox) : 0 ≤ X.portPower x - Y.portPower y := by
  obtain ⟨d,hd⟩ := (f.blackBox_exact x y).mp h
  exact (f.power_balance hd).1 ▸ (f.power_balance hd).2

/-- The shared bank contributes opposite powers to the component balances. -/
theorem series_dissipation (f : Circuit X Y) (g : Circuit Y Z)
    {x : Vec X.width} {y : Vec Y.width} {z : Vec Z.width} {p q : ℝ}
    (hf : f.Operates x y p) (hg : g.Operates y z q) :
    (f.series g).Operates x z (p + q) ∧ p + q = X.portPower x - Z.portPower z := by
  refine ⟨⟨y,p,q,hf,hg,rfl⟩, ?_⟩
  rw [(f.power_balance hf).1, (g.power_balance hg).1]
  ring

end Circuit

@[local simp] private theorem first_append {m n : ℕ} (x : Vec m) (y : Vec n) :
    first m n (Fin.append x y) = x := funext (Fin.append_left x y)

@[local simp] private theorem last_append {m n : ℕ} (x : Vec m) (y : Vec n) :
    last m n (Fin.append x y) = y := funext (Fin.append_right x y)

private theorem append_split {m n : ℕ} (x : Vec (m + n)) :
    Fin.append (first m n x) (last m n x) = x := Fin.append_castAdd_natAdd

namespace Bank

private theorem width_eq (a : Bank) : a.width = a.count + a.count := by
  induction a with
  | ports => rfl
  | pair a b ha hb => dsimp only [width,count]; omega

private theorem coords_append (j : Bool) (a b : Bank) (x : Vec a.width) (y : Vec b.width) :
    coordinates j (a.pair b) (Fin.append x y) =
      Fin.append (coordinates j a x) (coordinates j b y) := by
  change Fin.append (coordinates j a (first _ _ (Fin.append x y))) (coordinates j b
    (last _ _ (Fin.append x y))) = _
  rw [first_append,last_append]

private theorem phase_surjective (a : Bank) :
    Function.Surjective (a.voltage.prod a.flow) := by
  rintro ⟨v,i⟩
  induction a with
  | ports n => exact ⟨Fin.append v i, Prod.ext (first_append ..) (last_append ..)⟩
  | pair a b ha hb =>
    obtain ⟨x,hx⟩ := ha (first _ _ v) (first _ _ i)
    obtain ⟨y,hy⟩ := hb (last _ _ v) (last _ _ i)
    refine ⟨Fin.append x y, Prod.ext ?_ ?_⟩
    · rw [show ((a.pair b).voltage.prod (a.pair b).flow (Fin.append x y)).1 =
        Fin.append (a.voltage x) (b.voltage y) from coords_append ..,
        show a.voltage x = _ from congrArg Prod.fst hx,
        show b.voltage y = _ from congrArg Prod.fst hy, append_split]
    · rw [show ((a.pair b).voltage.prod (a.pair b).flow (Fin.append x y)).2 =
        Fin.append (a.flow x) (b.flow y) from coords_append ..,
        show a.flow x = _ from congrArg Prod.snd hx,
        show b.flow y = _ from congrArg Prod.snd hy, append_split]

private theorem phase_injective (a : Bank) : Function.Injective (a.voltage.prod a.flow) := by
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank _).mpr a.phase_surjective
  simp [Vec, Signal, Module.finrank_prod, a.width_eq]

/-- The canonical symplectic form in the bank's phase-coordinate order. -/
def form (a : Bank) : Vec a.width →ₗ[ℝ] Module.Dual ℝ (Vec a.width) where
  toFun x := ((dotProductBilin ℝ ℝ (a.voltage x)).comp a.flow) -
    ((dotProductBilin ℝ ℝ (a.flow x)).comp a.voltage)
  map_add' x y := by simp [LinearMap.add_comp]; abel
  map_smul' c x := by simp [LinearMap.smul_comp, smul_sub]

private theorem form_apply (a : Bank) (x y : Vec a.width) :
    a.form x y = a.voltage x ⬝ᵥ a.flow y - a.flow x ⬝ᵥ a.voltage y := rfl

private theorem form_injective (a : Bank) : Function.Injective a.form := by
  intro x y h
  apply a.phase_injective
  apply Prod.ext <;> funext j
  · change a.voltage x j = a.voltage y j
    obtain ⟨z,hz⟩ := a.phase_surjective (0, Pi.single j 1)
    have eq := LinearMap.congr_fun h z
    simpa only [form_apply, show a.flow z = _ from congrArg Prod.snd hz,
      show a.voltage z = _ from congrArg Prod.fst hz, dotProduct_single_one,
      dotProduct_zero, sub_zero] using eq
  · change a.flow x j = a.flow y j
    obtain ⟨z,hz⟩ := a.phase_surjective (Pi.single j 1, 0)
    have eq := LinearMap.congr_fun h z
    simpa only [form_apply, show a.flow z = _ from congrArg Prod.snd hz,
      show a.voltage z = _ from congrArg Prod.fst hz, dotProduct_single_one,
      dotProduct_zero, zero_sub, neg_inj] using eq

private theorem form_surjective (a : Bank) : Function.Surjective a.form :=
  (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)).mp a.form_injective

private theorem form_pair (a b : Bank) (x u : Vec (a.pair b).width) :
    (a.pair b).form x u = a.form (first _ _ x) (first _ _ u) +
      b.form (last _ _ x) (last _ _ u) := by
  simp only [form_apply]
  change Fin.append (a.voltage (first _ _ x)) (b.voltage (last _ _ x)) ⬝ᵥ
      Fin.append (a.flow (first _ _ u)) (b.flow (last _ _ u)) -
    Fin.append (a.flow (first _ _ x)) (b.flow (last _ _ x)) ⬝ᵥ
      Fin.append (a.voltage (first _ _ u)) (b.voltage (last _ _ u)) = _
  rw [dot_append,dot_append]
  ring

private def exchange (a b : Bank) (x : Vec (a.pair b).width) : Vec (b.pair a).width :=
  Fin.append (last _ _ x) (first _ _ x)

private theorem exchange_twice (a b : Bank) (x : Vec (a.pair b).width) :
    exchange b a (exchange a b x) = x := by
  simp only [exchange, first_append, last_append, append_split]

private theorem exchange_form (a b : Bank) (x u : Vec (a.pair b).width) :
    (a.pair b).form x u = (b.pair a).form (exchange a b x) (exchange a b u) := by
  refine (form_pair a b x u).trans (Eq.trans ?_ (form_pair b a _ _).symm)
  simp only [exchange, first_append, last_append, add_comm]

end Bank

/-- A relation equals its symplectic orthogonal in the signed product of
input and output phase spaces. -/
def SelfOrthogonal (X Y : Bank) (R : Rel X.width Y.width) : Prop :=
  ∀ x y, (x, y) ∈ R ↔ ∀ u v, (u,v) ∈ R → X.form x u = Y.form y v

private theorem packed_form (x u : Vec X.width) (y v : Vec Y.width) :
    symplectic (voltages X Y (x,y), currents X Y (x,y))
      (voltages X Y (u,v), currents X Y (u,v)) = X.form x u - Y.form y v := by
  change Fin.append (X.voltage x) (Y.voltage y) ⬝ᵥ Fin.append (X.flow u) (-(Y.flow v)) -
    Fin.append (X.flow x) (-(Y.flow y)) ⬝ᵥ Fin.append (X.voltage u) (Y.voltage v) = _
  rw [dot_append,dot_append, dotProduct_neg, neg_dotProduct, Bank.form_apply,Bank.form_apply]
  ring

private theorem pack_surjective (X Y : Bank)
    (p : Vec (X.count + Y.count) × Vec (X.count + Y.count)) :
    ∃ x y, (voltages X Y (x,y),currents X Y (x,y)) = p := by
  obtain ⟨v,i⟩ := p
  obtain ⟨x,hx⟩ := X.phase_surjective (first _ _ v, first _ _ i)
  obtain ⟨y,hy⟩ := Y.phase_surjective (last _ _ v, -(last _ _ i))
  refine ⟨x,y,Prod.ext ?_ ?_⟩
  · change Fin.append (X.voltage x) (Y.voltage y) = _
    rw [show X.voltage x = _ from congrArg Prod.fst hx,
      show Y.voltage y = _ from congrArg Prod.fst hy, append_split]
  · change Fin.append (X.flow x) (-(Y.flow y)) = _
    rw [show X.flow x = _ from congrArg Prod.snd hx,
      show Y.flow y = _ from congrArg Prod.snd hy, neg_neg, append_split]

private theorem component_orthogonal (N : Network (X.count + Y.count) k e) :
    SelfOrthogonal X Y (Circuit.component N).blackBox := by
  intro x y
  change (voltages _ _ (x,y), currents _ _ (x,y)) ∈ N.behavior ↔ _
  rw [N.behavior_lagrangian.1]
  constructor
  · intro h u v huv
    exact sub_eq_zero.mp ((packed_form x u y v).symm.trans (h _ huv))
  · intro h p hp
    obtain ⟨u,v,rfl⟩ := pack_surjective X Y p
    rw [packed_form, h u v hp, sub_self]

/-- Elimination of a shared phase bank preserves maximal isotropy. A
functional vanishing on matched pairs factors through the mismatch map. -/
theorem series_orthogonal {R : Rel X.width Y.width} {S : Rel Y.width Z.width}
    (hr : SelfOrthogonal X Y R) (hs : SelfOrthogonal Y Z S) :
    SelfOrthogonal X Z (SignalFlowGraphs.comp R S) := by
  intro x z
  simp only [SignalFlowGraphs.mem_comp]
  constructor
  · rintro ⟨y,h,j⟩ u v ⟨w,hu,hv⟩
    exact ((hr x y).mp h u w hu).trans ((hs y z).mp j w v hv)
  · intro h
    let left := (LinearMap.fst ℝ _ _).comp R.subtype
    let midR := (LinearMap.snd ℝ _ _).comp R.subtype
    let midS := (LinearMap.fst ℝ _ _).comp S.subtype
    let right := (LinearMap.snd ℝ _ _).comp S.subtype
    let diff : (R × S) →ₗ[ℝ] Vec Y.width := midR.coprod (-midS)
    let work : Module.Dual ℝ (R × S) :=
      ((X.form x).comp left).coprod (-((Z.form z).comp right))
    have vanish : work ∈ LinearMap.range diff.dualMap := by
      rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker, Submodule.mem_dualAnnihilator]
      rintro ⟨⟨⟨u,w⟩,hu⟩,⟨⟨w',v⟩,hv⟩⟩ eq
      change w + -w' = 0 at eq
      have he : w = w' := sub_eq_zero.mp eq
      subst w'
      exact sub_eq_zero.mpr (h u v ⟨w,hu,hv⟩)
    obtain ⟨ell,he⟩ := vanish
    obtain ⟨y,rfl⟩ := Y.form_surjective ell
    refine ⟨y,(hr x y).mpr ?_,(hs y z).mpr ?_⟩
    · intro u w hu
      have hh := LinearMap.congr_fun he (⟨(u,w),hu⟩, (0 : S))
      change Y.form y (w + -0) = X.form x u + -(Z.form z 0) at hh
      simpa using hh.symm
    · intro w v hv
      have hh := LinearMap.congr_fun he ((0 : R),⟨(w,v),hv⟩)
      change Y.form y (0 + -w) = X.form x 0 + -(Z.form z v) at hh
      simpa using hh

theorem tensor_orthogonal {R : Rel X.width Y.width} {S : Rel Z.width U.width}
    (hr : SelfOrthogonal X Y R) (hs : SelfOrthogonal Z U S) :
    SelfOrthogonal (X.pair Z) (Y.pair U) (SignalFlowGraphs.tensor R S) := by
  intro x y
  constructor
  · simp only [Circuit.mem_parallel]
    rintro ⟨hx,hy⟩ u v ⟨hu,hv⟩
    exact (Bank.form_pair ..).trans (((congrArg₂ (· + ·) ((hr _ _).mp hx _ _ hu)
      ((hs _ _).mp hy _ _ hv))).trans (Bank.form_pair ..).symm)
  · intro h
    rw [Circuit.mem_parallel]
    constructor
    · apply (hr _ _).mpr
      intro u v huv
      have eq := h (Fin.append u 0) (Fin.append v 0)
        ((SignalFlowGraphs.mem_tensor R S ..).mpr ⟨huv,S.zero_mem⟩)
      change X.form (first _ _ x) u = Y.form (first _ _ y) v
      have eh := (Bank.form_pair X Z x (Fin.append u 0)).symm.trans
        (eq.trans (Bank.form_pair Y U y (Fin.append v 0)))
      simpa only [first_append, last_append, map_zero, add_zero] using eh
    · apply (hs _ _).mpr
      intro u v huv
      have eq := h (Fin.append 0 u) (Fin.append 0 v)
        ((SignalFlowGraphs.mem_tensor R S ..).mpr ⟨R.zero_mem,huv⟩)
      change Z.form (last _ _ x) u = U.form (last _ _ y) v
      have eh := (Bank.form_pair X Z x (Fin.append 0 u)).symm.trans
        (eq.trans (Bank.form_pair Y U y (Fin.append 0 v)))
      simpa only [first_append, last_append, map_zero, zero_add] using eh

/-- The circuit relation equals its symplectic orthogonal. -/
theorem Circuit.blackBox_selfOrthogonal (f : Circuit X Y) : SelfOrthogonal X Y f.blackBox := by
  induction f with
  | component N => exact component_orthogonal N
  | series _ _ hf hg => exact series_orthogonal hf hg
  | tensor _ _ hf hg => exact tensor_orthogonal hf hg
  | @regroup X Y r =>
    have form (x u : Vec X.width) :
        X.form x u = Y.form (Bank.reindex r.width_eq x) (Bank.reindex r.width_eq u) := by
      rw [Bank.form_apply, Bank.form_apply, dotProduct_comm (X.flow x),
        dotProduct_comm (Y.flow _)]
      exact congrArg₂ (· - ·) (r.work_eq x u) (r.work_eq u x)
    intro x y
    change (_,_) ∈ SignalFlowGraphs.castRel _ _ _ ↔ _
    rw [mem_reindex]
    constructor
    · rintro rfl u v hv
      rw [(mem_reindex ..).mp hv]
      exact form x u
    · intro h
      apply Y.form_injective
      apply LinearMap.ext
      intro v
      let u := Bank.reindex r.width_eq.symm v
      have hv : Bank.reindex r.width_eq u = v := Bank.reindex_cancel ..
      exact ((h u v ((mem_reindex ..).mpr hv.symm)).symm.trans (form x u)).trans
        (congrArg (Y.form _) hv)
  | wire X =>
    intro x y
    simp only [blackBox_wire, SignalFlowGraphs.mem_identity]
    constructor
    · rintro rfl u v (rfl : v = u)
      rfl
    · intro h
      exact X.form_injective (LinearMap.ext fun u => (h u u rfl).symm)
  | swap X Y =>
    intro x y
    simp only [blackBox_swap, Circuit.mem_swap]
    change y = Bank.exchange X Y x ↔ _
    constructor
    · rintro rfl u v (rfl : v = Bank.exchange X Y u)
      exact Bank.exchange_form X Y x u
    · intro h
      apply (Y.pair X).form_injective
      apply LinearMap.ext
      intro v
      let u := Bank.exchange Y X v
      have eq : Bank.exchange X Y u = v := Bank.exchange_twice Y X v
      exact ((h u v eq.symm).symm.trans (Bank.exchange_form X Y x u)).trans
        (congrArg ((Y.pair X).form (Bank.exchange X Y x)) eq)

private def signedForm (X Y : Bank) : (Vec X.width × Vec Y.width) →ₗ[ℝ]
    Module.Dual ℝ (Vec X.width × Vec Y.width) where
  toFun p := (X.form p.1).coprod (-(Y.form p.2))
  map_add' p q := by
    apply LinearMap.ext
    intro z
    simp [LinearMap.coprod_apply]
    abel
  map_smul' c p := by
    apply LinearMap.ext
    intro z
    simp [LinearMap.coprod_apply, mul_add]

private theorem signed_injective (X Y : Bank) : Function.Injective (signedForm X Y) := by
  intro p q eq
  apply Prod.ext
  · apply X.form_injective
    apply LinearMap.ext
    intro u
    have he := LinearMap.congr_fun eq (u,0)
    simpa [signedForm,LinearMap.coprod_apply] using he
  · apply Y.form_injective
    apply LinearMap.ext
    intro v
    have he := LinearMap.congr_fun eq (0,v)
    simpa [signedForm,LinearMap.coprod_apply] using he

/-- Dimension of a self-orthogonal relation. -/
theorem SelfOrthogonal.finrank_eq {R : Rel X.width Y.width} (h : SelfOrthogonal X Y R) :
    Module.finrank ℝ R = X.count + Y.count := by
  let a := LinearEquiv.ofInjectiveOfFinrankEq (signedForm X Y) (signed_injective X Y) (by simp)
  have ortho (p : Vec X.width × Vec Y.width) :
      p ∈ R ↔ a p ∈ R.dualAnnihilator := by
    rw [h p.1 p.2, Submodule.mem_dualAnnihilator]
    exact ⟨fun h ⟨u,v⟩ huv => sub_eq_zero.mpr (h u v huv),
      fun h u v huv => sub_eq_zero.mp (h (u,v) huv)⟩
  have image_eq : R.map a.toLinearMap = R.dualAnnihilator := by
    ext ell
    obtain ⟨p,rfl⟩ := a.surjective ell
    exact ⟨fun ⟨q,hq,he⟩ => (ortho _).mp (a.injective he ▸ hq),
      fun h => ⟨p,(ortho p).mpr h,rfl⟩⟩
  have dim := Subspace.finrank_add_finrank_dualAnnihilator_eq R
  rw [← image_eq, a.finrank_map_eq] at dim
  have dim' : Module.finrank ℝ R + Module.finrank ℝ R = X.width + Y.width := by
    simpa [Module.finrank_prod, Vec, Signal] using dim
  have hx := X.width_eq
  have hy := Y.width_eq
  omega

/-- Every circuit denotes a Lagrangian relation for the input symplectic form
minus the output form. Its dimension is the number of physical terminals. -/
theorem Circuit.blackBox_lagrangian (f : Circuit X Y) :
    SelfOrthogonal X Y f.blackBox ∧ Module.finrank ℝ f.blackBox = X.count + Y.count :=
  ⟨f.blackBox_selfOrthogonal, f.blackBox_selfOrthogonal.finrank_eq⟩

end
end FormalChem.Composition.PassiveNetworks
