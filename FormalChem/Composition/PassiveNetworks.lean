module
public import FormalChem.Composition.PassiveNetworks.Dirichlet
public import FormalChem.Composition.PassiveNetworks.RLGraph
public import FormalChem.Composition.PassiveNetworks.Circuit
public import Mathlib.CategoryTheory.Monoidal.Transport
/-!
# Passive linear networks, Dirichlet forms and black-boxing
## Physical Scope
Finite real port banks carry potentials and currents. A weighted incidence row
is the oriented potential drop times the square root of the conductance.
Zero conductances, parallel edges and floating internal components are allowed.
The quadratic power is the sum of conductance times squared drop, and the
variational Dirichlet energy is half this power. Internal potentials can be
nonunique while boundary currents are unique. Purely resistive graphs satisfy
the minimum-power principle and the real 1-Lipschitz Dirichlet contraction law.
At a common angular frequency, `RLGraph.behavior` retains full complex RMS
voltages and inward currents, including reactive currents in ideal inductors.
Complex bilinear reciprocity makes the terminal relation Lagrangian even when
the internal block is singular. The real part of the conjugated terminal work
is the positive semidefinite active power. It adds when shared port voltages
match and inward currents cancel. For the star with impedances i, i and 1,
taking absolute values of the boundary voltages increases active power.
When all reactances vanish, the real and imaginary KCL equations decouple.
Strictly positive edge resistances give a unique extension when each component
meets the boundary.

The real-resistive symmetric monoidal functor `CircuitCat.blackBoxFunctor`
uses inward currents at the input and outward currents at the output.
Morphisms identify circuits with the same feasible terminal states and power.
Serial connection and disjoint tensor descend to this quotient. Each circuit
in its image is passive. The real example `Examples.rlBranch` uses the active
conductance of a single isolated branch at a prescribed voltage drop.

Reference: J. C. Baez and B. Fong, *A compositional framework for passive
linear networks*, Theory and Applications of Categories 33 (2018), 1158–1222.
- Quantities use the units and types declared by this module.
- Positivity and regularity hypotheses mark its admissible regime.
- Equations follow the stated coordinates and constitutive conventions.
- Results cover the finite or asymptotic regime in their hypotheses.
- Behavior outside those hypotheses is not inferred by these results.
-/

@[expose] public section

namespace FormalChem.Composition.PassiveNetworks

noncomputable section

open Chemlib.Composition
open scoped Matrix
open SignalFlowGraphs (Signal)

variable {b k e : ℕ}
variable {X Y Z U : Bank}

open CategoryTheory
open scoped MonoidalCategory

-- Adapted from Chemlib.Composition.SignalFlowGraphs (FormalChem Contributors, Apache 2.0).
-- The upstream monoidal and symmetric instances hide their data across module boundaries.
-- Use the public linear relations and their laws for the concrete bank widths below.
namespace BankSignals

open Chemlib.Composition.SignalFlowGraphs

variable {K : Type*} {m n p q r s k l : ℕ}

private theorem splitSignal (x : Signal K (m + n)) :
    ∃ a b, x = Fin.append (m := m) (n := n) a b :=
  ⟨x ∘ Fin.castAdd n, x ∘ Fin.natAdd m, Fin.append_castAdd_natAdd.symm⟩

variable [Field K]

/-- Width objects are natural numbers. The field parameter keeps the category
instance local to the chosen signal space. -/
def Width (_K : Type*) := ℕ

open CategoryTheory

instance : Category (Width K) where
  Hom m n := LinRel K m n
  id m := identity K m
  comp f g := comp f g
  id_comp := identity_comp
  comp_id := comp_identity
  assoc := comp_assoc

private def transport (K : Type*) [Field K] {m n : ℕ} (h : m = n) : LinRel K m n :=
  castRel rfl h (identity K m)

private theorem transport_natural {a b c d : ℕ} (h : a = c) (j : b = d)
    (R : LinRel K a b) (S : LinRel K c d)
    (agree : ∀ x y, (x, y) ∈ R ↔ (x ∘ Fin.cast h.symm, y ∘ Fin.cast j.symm) ∈ S) :
    comp R (transport K j) = comp (transport K h) S := by
  subst c d
  change comp R (identity K b) = comp (identity K a) S
  rw [comp_identity, identity_comp]
  ext ⟨x, y⟩
  exact agree x y

omit [Field K] in
private theorem cast_assoc (a : Signal K m) (b : Signal K n) (c : Signal K k) :
    Fin.append (Fin.append a b) c ∘ Fin.cast (Nat.add_assoc m n k).symm =
      Fin.append a (Fin.append b c) := by
  rw [Fin.append_assoc]
  rfl

private theorem assoc_natural (R : LinRel K m n) (S : LinRel K p q) (T : LinRel K r s) :
    comp (tensor (tensor R S) T) (transport K (Nat.add_assoc n q s)) =
      comp (transport K (Nat.add_assoc m p r)) (tensor R (tensor S T)) := by
  apply transport_natural
  intro x y
  obtain ⟨x, c, rfl⟩ := splitSignal x
  obtain ⟨a, b, rfl⟩ := splitSignal x
  obtain ⟨y, f, rfl⟩ := splitSignal y
  obtain ⟨d, e, rfl⟩ := splitSignal y
  simp [cast_assoc, and_assoc]

private theorem left_natural (R : LinRel K m n) :
    comp (tensor (identity K 0) R) (transport K (Nat.zero_add n)) =
      comp (transport K (Nat.zero_add m)) R := by
  apply transport_natural
  intro x y
  obtain ⟨a, b, rfl⟩ := splitSignal x
  obtain ⟨c, d, rfl⟩ := splitSignal y
  rw [mem_tensor, mem_identity]
  rw [Fin.append_left_nil a b rfl, Fin.append_left_nil c d rfl]
  exact and_iff_right (Subsingleton.elim c a)

private theorem right_natural (R : LinRel K m n) :
    comp (tensor R (identity K 0)) (transport K (Nat.add_zero n)) =
      comp (transport K (Nat.add_zero m)) R := by
  apply transport_natural
  intro x y
  obtain ⟨a, b, rfl⟩ := splitSignal x
  obtain ⟨c, d, rfl⟩ := splitSignal y
  rw [mem_tensor, mem_identity]
  rw [Fin.append_right_nil a b rfl, Fin.append_right_nil c d rfl]
  exact and_iff_left (Subsingleton.elim d b)

private theorem tensor_transport {a b c d : ℕ} (h : a = c) (j : b = d) :
    tensor (transport K h) (transport K j) = transport K (congrArg₂ Nat.add h j) := by
  subst c d
  exact tensor_identity

private theorem comp_transport {a b c : ℕ} (h : a = b) (j : b = c) :
    comp (transport K h) (transport K j) = transport K (h.trans j) := by
  subst b c
  exact identity_comp _

/-- Relabel equal port counts by transporting each signal. -/
@[no_expose] def transportIso {a b : Width K} (h : a = b) : a ≅ b where
  hom := transport K h
  inv := transport K h.symm
  hom_inv_id := comp_transport h h.symm
  inv_hom_id := comp_transport h.symm h

instance : MonoidalCategoryStruct (Width K) where
  tensorObj m n := Nat.add m n
  tensorUnit := (0 : ℕ)
  tensorHom {_ _ _ _} f g := tensor f g
  whiskerLeft x {_ _} f := tensor (identity K x) f
  whiskerRight f x := tensor f (identity K x)
  associator x y z := transportIso (Nat.add_assoc x y z)
  leftUnitor x := transportIso (Nat.zero_add x)
  rightUnitor x := transportIso (Nat.add_zero x)

instance : MonoidalCategory (Width K) := MonoidalCategory.ofTensorHom
  (fun _ _ => tensor_identity) (by intros; rfl) (by intros; rfl)
  (fun f g h i => (tensor_comp f h g i).symm)
  (fun f g h => by exact assoc_natural f g h)
  (fun f => by exact left_natural f) (fun f => by exact right_natural f)
  (by
    intro a b c d
    change ℕ at a b c d
    change comp (tensor (transport K (Nat.add_assoc a b c)) (transport K (rfl : d = d)))
      (comp (transport K (Nat.add_assoc a (Nat.add b c) d))
        (tensor (transport K (rfl : a = a)) (transport K (Nat.add_assoc b c d)))) =
      comp (transport K (Nat.add_assoc (Nat.add a b) c d))
        (transport K (Nat.add_assoc a b (Nat.add c d)))
    rw [tensor_transport, tensor_transport, comp_transport, comp_transport, comp_transport])
  (by
    intro a b
    change ℕ at a b
    change comp (transport K (Nat.add_assoc a 0 b))
      (tensor (transport K (rfl : a = a)) (transport K (Nat.zero_add b))) =
      tensor (transport K (Nat.add_zero a)) (transport K (rfl : b = b))
    rw [tensor_transport, tensor_transport, comp_transport])

/-- The coherence isomorphisms are equality transports in the additive monoid
of arities. In particular the monoidal structure is strict. -/
private theorem arity_strict (a b c : Width K) :
    MonoidalCategory.associator a b c = eqToIso (C := Width K) (Nat.add_assoc a b c) ∧
    MonoidalCategory.leftUnitor a = eqToIso (C := Width K) (Nat.zero_add a) ∧
    MonoidalCategory.rightUnitor a = eqToIso (C := Width K) (Nat.add_zero a) := by
  have ht {i j : Width K} (h : i = j) : transportIso h = eqToIso h := by
    subst j
    rfl
  exact ⟨ht _, ht _, ht _⟩

private def Produces (R : LinRel K m n) (x : Signal K m) (y : Signal K n) :=
  ∀ v, (x, v) ∈ R ↔ v = y

private theorem produces_comp {R : LinRel K m n} {S : LinRel K n p}
    {x : Signal K m} {u : Signal K n} {y : Signal K p} (h : Produces R x u)
    (j : Produces S u y) : Produces (comp R S) x y := by
  intro v
  unfold Produces at h j
  simp [mem_comp, h, j]

private theorem produces_tensor {R : LinRel K m n} {S : LinRel K p q}
    {x : Signal K m} {y : Signal K n} {u : Signal K p} {v : Signal K q}
    (h : Produces R x y) (j : Produces S u v) :
    Produces (tensor R S) (Fin.append x u) (Fin.append y v) := by
  intro w
  obtain ⟨a, b, rfl⟩ := splitSignal w
  unfold Produces at h j
  rw [mem_tensor, h, j, ← mem_identity (Fin.append y v), ← tensor_identity, mem_tensor,
    mem_identity, mem_identity]

private theorem produces_id (x : Signal K m) : Produces (identity K m) x x := mem_identity x
private theorem produces_swap (x : Signal K m) (y : Signal K n) :
    Produces (braiding K m n) (Fin.append x y) (Fin.append y x) := mem_braiding x y

private theorem produces_transport {a b : ℕ} (h : a = b) (x : Signal K a) :
    Produces (transport K h) x (x ∘ Fin.cast h.symm) := by
  subst b
  exact produces_id x

private theorem produces_assoc (x : Signal K m) (y : Signal K n) (z : Signal K k) :
    Produces (transport K (Nat.add_assoc m n k)) (Fin.append (Fin.append x y) z)
      (Fin.append x (Fin.append y z)) :=
  cast_assoc x y z ▸ produces_transport _ _

private theorem produces_unassoc (x : Signal K m) (y : Signal K n) (z : Signal K k) :
    Produces (transport K (Nat.add_assoc m n k).symm) (Fin.append x (Fin.append y z))
      (Fin.append (Fin.append x y) z) := by
  rw [Fin.append_assoc]
  exact produces_transport _ _

private theorem rel_ext {R S : LinRel K m n} (h : ∀ x y, (x, y) ∈ R ↔ (x, y) ∈ S) : R = S :=
  SetLike.ext fun ⟨x, y⟩ => h x y

instance : SymmetricCategory (Width K) where
  braiding x y := {
    hom := braiding K x y
    inv := braiding K y x
    hom_inv_id := braiding_involution
    inv_hom_id := braiding_involution }
  braiding_naturality_right x _ _ f := braiding_naturality (identity K x) f
  braiding_naturality_left f z := braiding_naturality f (identity K z)
  symmetry _ _ := braiding_involution
  hexagon_forward a b c := by
    apply rel_ext (K := K)
    intro x y
    obtain ⟨v, z, rfl⟩ := splitSignal x
    obtain ⟨u, w, rfl⟩ := splitSignal v
    exact ((produces_comp (produces_assoc u w z)
      (produces_comp (produces_swap u (Fin.append w z)) (produces_assoc w z u))) y).trans
      (((produces_comp (produces_tensor (produces_swap u w) (produces_id z))
        (produces_comp (produces_assoc w u z)
          (produces_tensor (produces_id w) (produces_swap u z)))) y).symm)
  hexagon_reverse a b c := by
    apply rel_ext (K := K)
    intro x y
    obtain ⟨u, v, rfl⟩ := splitSignal x
    obtain ⟨w, z, rfl⟩ := splitSignal v
    exact ((produces_comp (produces_unassoc u w z)
      (produces_comp (produces_swap (Fin.append u w) z) (produces_unassoc z u w))) y).trans
      (((produces_comp (produces_tensor (produces_id u) (produces_swap w z))
        (produces_comp (produces_unassoc u z w)
          (produces_tensor (produces_swap u z) (produces_id w)))) y).symm)

end BankSignals

open Matrix

/-- Circuits are identified when they have the same physical terminal states
and dissipate the same power at each such state. By `Circuit.power_balance`,
the terminal states uniquely determine the dissipation `d`. -/
def CircuitEquiv (f g : Circuit X Y) : Prop :=
  ∀ x y d, f.Operates x y d ↔ g.Operates x y d

/-- Boundary semantics respect circuit equivalence. -/
theorem blackBox_respects {f g : Circuit X Y} :
    CircuitEquiv f g ↔ f.blackBox = g.blackBox := by
  constructor
  · intro h
    ext ⟨x,y⟩
    simp only [Circuit.blackBox_exact]
    exact exists_congr fun d => h x y d
  · intro he x y d
    have transfer {a b : Circuit X Y} (eq : a.blackBox = b.blackBox) (h : a.Operates x y d) :
        b.Operates x y d := by
      have hm := (a.blackBox_exact ..).mpr ⟨d,h⟩
      rw [eq, b.blackBox_exact] at hm
      obtain ⟨q,hq⟩ := hm
      exact ((b.power_balance hq).1.trans (a.power_balance h).1.symm) ▸ hq
    exact ⟨transfer he, transfer he.symm⟩

/-- A phase bank viewed as an object of the category of linear Lagrangian relations. -/
structure LagRel where
  /-- Space of boundary data. -/
  bank : Bank

namespace LagRel

/-- Morphisms are all linear relations equal to their signed symplectic orthogonal. -/
abbrev Hom (A B : LagRel) :=
  {R : Rel A.bank.width B.bank.width // SelfOrthogonal A.bank B.bank R}

/-- Lagrangian relation realized by a circuit. -/
def ofCircuit (f : Circuit X Y) : Hom ⟨X⟩ ⟨Y⟩ :=
  ⟨f.blackBox, f.blackBox_selfOrthogonal⟩

instance : Category LagRel where
  Hom := Hom
  id A := ofCircuit (.wire A.bank)
  comp f g := ⟨SignalFlowGraphs.comp f.val g.val, series_orthogonal f.property g.property⟩
  id_comp f := Subtype.ext (SignalFlowGraphs.identity_comp f.val)
  comp_id f := Subtype.ext (SignalFlowGraphs.comp_identity f.val)
  assoc f g h := Subtype.ext (SignalFlowGraphs.comp_assoc f.val g.val h.val)

/-- Forget maximal isotropy and keep the underlying signal relation. -/
def underlying : LagRel ⥤ BankSignals.Width ℝ where
  obj A := A.bank.width
  map f := f.val

instance : underlying.Faithful where
  map_injective := Subtype.ext

/-- Parallel composition on pairs of phase banks. -/
def tensor {A B C D : LagRel} (f : A ⟶ B) (g : C ⟶ D) :
    Hom ⟨A.bank.pair C.bank⟩ ⟨B.bank.pair D.bank⟩ :=
  ⟨SignalFlowGraphs.tensor f.val g.val, tensor_orthogonal f.property g.property⟩

private theorem regroup_map (r : Bank.Regroup X Y) :
    underlying.map (ofCircuit (.regroup r)) =
      eqToHom (C := BankSignals.Width ℝ) r.width_eq := by
  change SignalFlowGraphs.castRel rfl r.width_eq (SignalFlowGraphs.identity ℝ _) = _
  exact (show ∀ (i j : BankSignals.Width ℝ) (h : i = j),
    SignalFlowGraphs.castRel rfl h (SignalFlowGraphs.identity ℝ i) = eqToHom h
    from fun i j h => by subst j; rfl) _ _ _

/-- The isomorphism induced by a regrouping of phase banks. -/
def regroupIso (r : Bank.Regroup X Y) : (⟨X⟩ : LagRel) ≅ ⟨Y⟩ where
  hom := ofCircuit (.regroup r)
  inv := ofCircuit (.regroup (Bank.Regroup.reverse r))
  hom_inv_id := underlying.map_injective (by
    rw [Functor.map_comp, regroup_map, regroup_map]
    exact eqToHom_trans (C := BankSignals.Width ℝ) r.width_eq r.width_eq.symm)
  inv_hom_id := underlying.map_injective (by
    rw [Functor.map_comp, regroup_map, regroup_map]
    exact eqToHom_trans (C := BankSignals.Width ℝ) r.width_eq.symm r.width_eq)

instance : MonoidalCategoryStruct LagRel where
  tensorObj A B := ⟨A.bank.pair B.bank⟩
  tensorUnit := ⟨.ports 0⟩
  tensorHom := tensor
  whiskerLeft X _ _ f := tensor (𝟙 X) f
  whiskerRight f Y := tensor f (𝟙 Y)
  associator X Y Z := regroupIso (Bank.regroupAssoc X.bank Y.bank Z.bank)
  leftUnitor X := regroupIso (Bank.regroupLeft X.bank)
  rightUnitor X := regroupIso (Bank.regroupRight X.bank)

theorem identity_padding {m n : ℕ} (R : Rel m n) :
    R = SignalFlowGraphs.comp (SignalFlowGraphs.identity ℝ m)
      (SignalFlowGraphs.comp R (SignalFlowGraphs.identity ℝ n)) := by simp

/-- Coherence data for transport of the monoidal structure. -/
def inducing : Monoidal.InducingFunctorData underlying where
  μIso _ _ := Iso.refl _
  εIso := Iso.refl _
  tensorHom_eq _ _ := identity_padding _
  whiskerLeft_eq _ _ _ _ := identity_padding _
  whiskerRight_eq _ _ := identity_padding _
  associator_eq X Y Z := by
    apply (regroup_map (Bank.regroupAssoc X.bank Y.bank Z.bank)).trans
    have coherence (a b c : BankSignals.Width ℝ) :
        (α_ a b c).hom = (𝟙 _ ≫ (𝟙 (a ⊗ b) ⊗ₘ 𝟙 c)) ≫
          (α_ a b c).hom ≫ ((𝟙 a ⊗ₘ 𝟙 (b ⊗ c)) ≫ 𝟙 _) := by simp
    exact (congrArg Iso.hom (BankSignals.arity_strict (K :=
      ℝ) X.bank.width Y.bank.width Z.bank.width).1.symm).trans
      (coherence _ _ _)
  leftUnitor_eq X := by
    apply (regroup_map (Bank.regroupLeft X.bank)).trans
    have coherence (a : BankSignals.Width ℝ) :
        (λ_ a).hom = (𝟙 _ ≫ (𝟙 (𝟙_ _) ⊗ₘ 𝟙 a)) ≫ (λ_ a).hom := by simp
    exact (congrArg Iso.hom (BankSignals.arity_strict (K :=
      ℝ) X.bank.width X.bank.width X.bank.width).2.1.symm).trans
      (coherence _)
  rightUnitor_eq X := by
    apply (regroup_map (Bank.regroupRight X.bank)).trans
    have coherence (a : BankSignals.Width ℝ) :
        (ρ_ a).hom = (𝟙 _ ≫ (𝟙 a ⊗ₘ 𝟙 (𝟙_ _))) ≫ (ρ_ a).hom := by simp
    exact (congrArg Iso.hom (BankSignals.arity_strict (K :=
      ℝ) X.bank.width X.bank.width X.bank.width).2.2.symm).trans
      (coherence _)

instance : MonoidalCategory LagRel := Monoidal.induced underlying inducing

instance : underlying.Monoidal := Monoidal.fromInducedMonoidal underlying inducing

/-- Interchange the two phase banks. -/
def swapIso (X Y : LagRel) : X ⊗ Y ≅ Y ⊗ X where
  hom := ofCircuit (.swap X.bank Y.bank)
  inv := ofCircuit (.swap Y.bank X.bank)
  hom_inv_id := Subtype.ext SignalFlowGraphs.braiding_involution
  inv_hom_id := Subtype.ext SignalFlowGraphs.braiding_involution

theorem swap_preserved (X Y : LagRel) :
    Functor.LaxMonoidal.μ underlying X Y ≫ underlying.map (swapIso X Y).hom =
      (β_ (underlying.obj X) (underlying.obj Y)).hom ≫
        Functor.LaxMonoidal.μ underlying Y X := by
  let swap := SignalFlowGraphs.braiding ℝ X.bank.width Y.bank.width
  change SignalFlowGraphs.comp (SignalFlowGraphs.identity ℝ (X.bank.width + Y.bank.width)) swap =
    SignalFlowGraphs.comp swap (SignalFlowGraphs.identity ℝ (Y.bank.width + X.bank.width))
  simp

instance : BraidedCategory LagRel :=
  BraidedCategory.ofFaithful underlying swapIso swap_preserved

instance : underlying.Braided where
  braided := swap_preserved

instance : SymmetricCategory LagRel := SymmetricCategory.ofFaithful underlying

end LagRel

/-- Objects are finite banks with ordered phase coordinates. -/
abbrev CircuitCat := Bank

namespace CircuitCat

/-- Identify circuits with equal boundary behavior. -/
def behaviorSetoid (X Y : Bank) : Setoid (Circuit X Y) :=
  ⟨CircuitEquiv, ⟨fun _ => blackBox_respects.mpr rfl,
    fun h => blackBox_respects.mpr (blackBox_respects.mp h).symm,
    fun h j => blackBox_respects.mpr ((blackBox_respects.mp h).trans (blackBox_respects.mp j))⟩⟩

/-- Circuit morphisms modulo equivalence. -/
def Hom (X Y : Bank) := Quotient (behaviorSetoid X Y)

/-- Morphism represented by a circuit. -/
def ofCircuit (f : Circuit X Y) : Hom X Y := Quot.mk _ f

/-- Boundary semantics on circuit classes. -/
def blackBoxQuot : Hom X Y → Rel X.width Y.width := Quot.lift Circuit.blackBox
  (fun _ _ h => blackBox_respects.mp h)

theorem faithful : Function.Injective (@blackBoxQuot X Y) := by
  intro f g
  exact Quot.inductionOn f fun _ => Quot.inductionOn g fun _ h =>
    Quot.sound (blackBox_respects.mpr h)

/-- Serial composition of circuit classes. -/
def compose (f : Hom X Y) (g : Hom Y Z) : Hom X Z :=
  Quotient.map₂ Circuit.series (fun a b hf c d hg => blackBox_respects.mpr (by
    rw [Circuit.blackBox_series, Circuit.blackBox_series, blackBox_respects.mp
      (show CircuitEquiv a b from hf),
      blackBox_respects.mp (show CircuitEquiv c d from hg)])) f g

/-- Parallel composition on pairs of phase banks. -/
def tensor (f : Hom X Y) (g : Hom Z U) : Hom (X.pair Z) (Y.pair U) :=
  Quotient.map₂ Circuit.tensor (fun _ _ hf _ _ hg => blackBox_respects.mpr
    (congrArg₂ SignalFlowGraphs.tensor (blackBox_respects.mp hf) (blackBox_respects.mp hg))) f g

theorem map_compose (f : Hom X Y) (g : Hom Y Z) :
    blackBoxQuot (compose f g) = SignalFlowGraphs.comp (blackBoxQuot f) (blackBoxQuot g) :=
  Quot.inductionOn f fun _ => Quot.inductionOn g fun _ => rfl

theorem map_tensor (f : Hom X Y) (g : Hom Z U) :
    blackBoxQuot (tensor f g) = SignalFlowGraphs.tensor (blackBoxQuot f) (blackBoxQuot g) :=
  Quot.inductionOn f fun _ => Quot.inductionOn g fun _ => rfl

instance : Category CircuitCat where
  Hom := Hom
  id X := ofCircuit (.wire X)
  comp := compose
  id_comp f := faithful (by rw [map_compose]; exact SignalFlowGraphs.identity_comp _)
  comp_id f := faithful (by rw [map_compose]; exact SignalFlowGraphs.comp_identity _)
  assoc f g h := faithful (by simp only [map_compose, SignalFlowGraphs.comp_assoc])

/-- Black-boxing preserves the port bank and maps a circuit to its Lagrangian relation. -/
def blackBoxFunctor : CircuitCat ⥤ LagRel where
  obj X := ⟨X⟩
  map f := ⟨blackBoxQuot f, Quot.inductionOn f fun c => c.blackBox_selfOrthogonal⟩
  map_id _ := rfl
  map_comp f g := Subtype.ext (map_compose f g)

instance : blackBoxFunctor.Faithful where
  map_injective h := faithful (congrArg Subtype.val h)

/-- The isomorphism induced by a regrouping of phase banks. -/
def regroupIso (r : Bank.Regroup X Y) : X ≅ Y where
  hom := ofCircuit (.regroup r)
  inv := ofCircuit (.regroup (Bank.Regroup.reverse r))
  hom_inv_id := blackBoxFunctor.map_injective (by
    rw [Functor.map_comp]
    exact (LagRel.regroupIso r).hom_inv_id)
  inv_hom_id := blackBoxFunctor.map_injective (by
    rw [Functor.map_comp]
    exact (LagRel.regroupIso r).inv_hom_id)

instance : MonoidalCategoryStruct CircuitCat where
  tensorObj := Bank.pair
  tensorUnit := .ports 0
  tensorHom := tensor
  whiskerLeft X _ _ f := tensor (ofCircuit (.wire X)) f
  whiskerRight f Y := tensor f (ofCircuit (.wire Y))
  associator X Y Z := regroupIso (Bank.regroupAssoc X Y Z)
  leftUnitor X := regroupIso (Bank.regroupLeft X)
  rightUnitor X := regroupIso (Bank.regroupRight X)

/-- Coherence data for transport of the monoidal structure. -/
def inducing : Monoidal.InducingFunctorData blackBoxFunctor where
  μIso _ _ := Iso.refl _
  εIso := Iso.refl _
  tensorHom_eq f g := Subtype.ext ((map_tensor f g).trans (LagRel.identity_padding _))
  whiskerLeft_eq X _ _ f := Subtype.ext
    ((map_tensor (ofCircuit (.wire X)) f).trans (LagRel.identity_padding _))
  whiskerRight_eq f Y := Subtype.ext
    ((map_tensor f (ofCircuit (.wire Y))).trans (LagRel.identity_padding _))
  associator_eq X Y Z := by
    let A := blackBoxFunctor.obj X
    let B := blackBoxFunctor.obj Y
    let C := blackBoxFunctor.obj Z
    change (α_ A B C).hom = (𝟙 _ ≫ (𝟙 (A ⊗ B) ⊗ₘ 𝟙 C)) ≫
      (α_ A B C).hom ≫ ((𝟙 A ⊗ₘ 𝟙 (B ⊗ C)) ≫ 𝟙 _)
    simp
  leftUnitor_eq X := by
    let A := blackBoxFunctor.obj X
    change (λ_ A).hom = (𝟙 _ ≫ (𝟙 (𝟙_ LagRel) ⊗ₘ 𝟙 A)) ≫ (λ_ A).hom
    simp
  rightUnitor_eq X := by
    let A := blackBoxFunctor.obj X
    change (ρ_ A).hom = (𝟙 _ ≫ (𝟙 A ⊗ₘ 𝟙 (𝟙_ LagRel))) ≫ (ρ_ A).hom
    simp

instance : MonoidalCategory CircuitCat := Monoidal.induced blackBoxFunctor inducing

instance : blackBoxFunctor.Monoidal := Monoidal.fromInducedMonoidal blackBoxFunctor inducing

/-- Interchange the two phase banks. -/
def swapIso (X Y : CircuitCat) : X ⊗ Y ≅ Y ⊗ X where
  hom := ofCircuit (.swap X Y)
  inv := ofCircuit (.swap Y X)
  hom_inv_id := faithful SignalFlowGraphs.braiding_involution
  inv_hom_id := faithful SignalFlowGraphs.braiding_involution

theorem swap_preserved (X Y : CircuitCat) :
    Functor.LaxMonoidal.μ blackBoxFunctor X Y ≫ blackBoxFunctor.map (swapIso X Y).hom =
      (β_ (blackBoxFunctor.obj X) (blackBoxFunctor.obj Y)).hom ≫
        Functor.LaxMonoidal.μ blackBoxFunctor Y X := by
  change 𝟙 _ ≫ (LagRel.swapIso ⟨X⟩ ⟨Y⟩).hom = (LagRel.swapIso ⟨X⟩ ⟨Y⟩).hom ≫ 𝟙 _
  simp

instance : BraidedCategory CircuitCat :=
  BraidedCategory.ofFaithful blackBoxFunctor swapIso swap_preserved

instance : blackBoxFunctor.Braided where
  braided := swap_preserved

instance : SymmetricCategory CircuitCat := SymmetricCategory.ofFaithful blackBoxFunctor

/-- Identity law for quotient semantics. -/
theorem blackBoxQuot_id (X : CircuitCat) :
    blackBoxQuot (𝟙 X) = SignalFlowGraphs.identity ℝ X.width := rfl

/-- Composition law for quotient semantics. -/
theorem blackBoxQuot_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    blackBoxQuot (f ≫ g) = SignalFlowGraphs.comp (blackBoxQuot f) (blackBoxQuot g) :=
  map_compose f g

/-- Tensor law for quotient semantics. -/
theorem blackBoxQuot_tensor (f : X ⟶ Y) (g : Z ⟶ U) :
    blackBoxQuot (f ⊗ₘ g) = SignalFlowGraphs.tensor (blackBoxQuot f) (blackBoxQuot g) :=
  map_tensor f g

/-- Braiding law for quotient semantics. -/
theorem blackBoxQuot_braiding (X Y : CircuitCat) :
    blackBoxQuot (β_ X Y).hom = SignalFlowGraphs.braiding ℝ X.width Y.width := rfl

/-- The image consists of passive, maximal Lagrangian linear relations. -/
theorem image_lagrangian_passive (f : X ⟶ Y) :
    SelfOrthogonal X Y (blackBoxQuot f) ∧ Module.finrank ℝ (blackBoxQuot f) = X.count + Y.count ∧
      ∀ x y, (x, y) ∈ blackBoxQuot f → 0 ≤ X.portPower x - Y.portPower y :=
  Quot.inductionOn f fun a => ⟨a.blackBox_lagrangian.1, a.blackBox_lagrangian.2,
    fun _ _ h => a.blackBox_passive h⟩

/-- Each black-box morphism dissipates nonnegative power in its original bank coordinates. -/
theorem image_passive (f : X ⟶ Y) {x : Vec X.width} {y : Vec Y.width}
    (h : (x, y) ∈ (blackBoxFunctor.map f).val) : 0 ≤ X.portPower x - Y.portPower y :=
  (image_lagrangian_passive f).2.2 x y h

end CircuitCat

namespace Examples

/-- Branches between the same two terminals, with no hidden nodes. -/
def branches (g : Fin e → ℝ) (h : ∀ a, 0 ≤ g a) : ResistorGraph 2 0 e where
  src _ := .inl 0
  dst _ := .inl 1
  conductance := g
  nonneg := h

/-- Voltage and current packed into a terminal vector. -/
def terminal (v i : ℝ) : Vec (Bank.ports 1).width := ![v,i]

private theorem terminal_eta (x : Vec (Bank.ports 1).width) : terminal (x 0) (x 1) = x := by
  funext i
  change Fin 2 at i
  fin_cases i <;> rfl

private theorem terminal_power (v i : ℝ) : (Bank.ports 1).portPower (terminal v i) = v * i := by
  change (∑ a : Fin 1, _ * _) = _
  rw [Fin.sum_univ_one]
  rfl

private theorem branches_current (g : Fin e → ℝ) (h : ∀ a, 0 ≤ g a) (v : Vec 2) (u : Vec 0) :
    (branches g h).network.boundaryCurrent v u =
      ![(∑ a, g a) * (v 0 - v 1), -((∑ a, g a) * (v 0 - v 1))] := by
  let G := branches g h
  change G.network.boundaryᵀ *ᵥ G.network.drop v u = _
  rw [G.drop_split]
  funext i
  fin_cases i
  all_goals
    simp only [mulVec, dotProduct, ResistorGraph.network, Finset.sum_mul,
      ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro a _
    change G.weightedIncidence a _ * ((G.weightedIncidence *ᵥ Sum.elim v u) a) = _
    rw [G.weighted_drop]
    simp [G, branches, ResistorGraph.weightedIncidence, ResistorGraph.incidence,
      ← mul_assoc, Real.mul_self_sqrt (h a)]

/-- Parallel connection of two devices. -/
def parallelDevice (g : Fin e → ℝ) (h : ∀ a, 0 ≤ g a) :
    Circuit (.ports 1) (.ports 1) := .component (branches g h).network

/-- Boundary law for the parallel device. -/
theorem parallelDevice_law (g : Fin e → ℝ) (h : ∀ a, 0 ≤ g a) (v i w j : ℝ) :
    (terminal v i, terminal w j) ∈ (parallelDevice g h).blackBox ↔
      i = (∑ a, g a) * (v - w) ∧ j = i := by
  let x := (terminal v i, terminal w j)
  change (voltages _ _ x, currents _ _ x) ∈ (branches g h).network.behavior ↔ _
  rw [Network.mem_behavior]
  have hv : voltages (.ports 1) (.ports 1) x = ![v,w] := by
    funext t
    change Fin 2 at t
    fin_cases t <;> rfl
  have hj : currents (.ports 1) (.ports 1) x = ![i,-j] := by
    funext t
    change Fin 2 at t
    fin_cases t <;> rfl
  rw [hv, hj]
  simp only [branches_current, Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor
  · rintro ⟨u,_,eq⟩
    have h0 := congrFun eq 0
    have h1 := congrFun eq 1
    change _ = i at h0
    change -((∑ a, g a) * (v-w)) = -j at h1
    exact ⟨h0.symm, (neg_inj.mp h1).symm.trans h0⟩
  · rintro ⟨rfl,rfl⟩
    exact ⟨0, Subsingleton.elim .., rfl⟩

/-- Power of the parallel device. -/
theorem parallelDevice_power (g : Fin e → ℝ) (h : ∀ a, 0 ≤ g a) (v w : ℝ) :
    let i := (∑ a, g a) * (v - w)
    (parallelDevice g h).Operates (terminal v i) (terminal w i) ((∑ a, g a) * (v - w)^2) := by
  intro i
  obtain ⟨p,hp⟩ := ((parallelDevice g h).blackBox_exact ..).mp
    ((parallelDevice_law g h v i w i).mpr ⟨rfl,rfl⟩)
  have eq := ((parallelDevice g h).power_balance hp).1
  rw [terminal_power, terminal_power] at eq
  convert hp using 1
  dsimp [i] at eq ⊢
  linarith only [eq, show v * ((∑ a, g a) * (v-w)) - w * ((∑ a, g a) * (v-w)) =
    (∑ a, g a) * (v-w)^2 by ring]

/-- Resistor as a circuit device. -/
def resistor (r : ℝ) (hr : 0 < r) : Circuit (.ports 1) (.ports 1) :=
  parallelDevice (e := 1) (fun _ => r⁻¹) (fun _ => inv_nonneg.mpr hr.le)

/-- Resistor current–voltage law. -/
theorem resistor_law {r : ℝ} (hr : 0 < r) (v i w j : ℝ) :
    (terminal v i, terminal w j) ∈ (resistor r hr).blackBox ↔ v - w = r * i ∧ j = i := by
  rw [resistor, parallelDevice_law]
  simp only [Fin.sum_univ_one]
  constructor
  · rintro ⟨hi,rfl⟩
    exact ⟨by rw [hi, ← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul], rfl⟩
  · rintro ⟨h,rfl⟩
    exact ⟨by rw [h, ← mul_assoc, inv_mul_cancel₀ hr.ne', one_mul], rfl⟩

/-- Effective resistance of a series connection. -/
theorem series_resistance {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (v i w j : ℝ) :
    (terminal v i, terminal w j) ∈ ((resistor r hr).series (resistor s hs)).blackBox ↔
      v - w = (r + s) * i ∧ j = i := by
  rw [Circuit.blackBox_series, SignalFlowGraphs.mem_comp]
  constructor
  · rintro ⟨y,h,k⟩
    rw [← terminal_eta y] at h k
    obtain ⟨h,h'⟩ := (resistor_law hr ..).mp h
    obtain ⟨k,k'⟩ := (resistor_law hs ..).mp k
    rw [h'] at k
    exact ⟨by linarith, k'.trans h'⟩
  · rintro ⟨h,rfl⟩
    exact ⟨terminal (v - r*j) j, (resistor_law hr ..).mpr ⟨by ring,rfl⟩,
      (resistor_law hs ..).mpr ⟨by linarith,rfl⟩⟩

/-- Effective resistance of a parallel connection. -/
theorem parallel_resistance {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (v i w j : ℝ) :
    let g : Fin 2 → ℝ := ![r⁻¹,s⁻¹]
    let h : ∀ a, 0 ≤ g a := by
      intro a
      fin_cases a
      · exact inv_nonneg.mpr hr.le
      · exact inv_nonneg.mpr hs.le
    (terminal v i, terminal w j) ∈ (parallelDevice g h).blackBox ↔
      v - w = (r⁻¹ + s⁻¹)⁻¹ * i ∧ j = i := by
  intro g h
  rw [parallelDevice_law]
  simp only [g, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hn : r⁻¹ + s⁻¹ ≠ 0 := ne_of_gt (by positivity)
  constructor
  · rintro ⟨hi,rfl⟩
    exact ⟨by rw [hi, ← mul_assoc, inv_mul_cancel₀ hn, one_mul], rfl⟩
  · rintro ⟨h,rfl⟩
    exact ⟨by rw [h, ← mul_assoc, mul_inv_cancel₀ hn, one_mul], rfl⟩

/-- Real active conductance Re(1/Z) of one isolated branch at a prescribed real drop.
`RLGraph.behavior` gives the full phasor law, including the reactive current. -/
def rlBranch (r l w : ℝ) (hr : 0 < r) (_hl : 0 ≤ l) : ResistorGraph 2 0 1 :=
  branches (fun _ => (rlImpedance r l w)⁻¹.re) (fun _ => rl_passive hr.le l w)

/-- Dirichlet representation of the RL device. -/
theorem rl_dirichlet {r l : ℝ} (hr : 0 < r) (hl : 0 ≤ l) (w : ℝ) (v : Vec 2) :
    let N := (rlBranch r l w hr hl).network
    N.energy v 0 = (r / (r^2 + (w*l)^2)) * (v 0 - v 1)^2 / 2 ∧
      IsLagrangian N.behavior := by
  intro N
  refine ⟨?_, N.behavior_lagrangian⟩
  change (rlBranch r l w hr hl).network.power v 0 / 2 = _
  rw [ResistorGraph.dissipation, Fin.sum_univ_one]
  change (rlImpedance r l w)⁻¹.re * (v 0 - v 1)^2 / 2 = _
  rw [rl_admittance_real]

/-- Two series resistors with prescribed through-current: both individual
Joule losses occur in one physical solution and sum to the terminal power. -/
theorem series_joule {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (v i : ℝ) :
    let x := terminal (v + (r + s)*i) i
    let z := terminal v i
    ((resistor r hr).series (resistor s hs)).Operates x z (r*i^2 + s*i^2) ∧
      r*i^2 + s*i^2 = (Bank.ports 1).portPower x - (Bank.ports 1).portPower z := by
  intro x z
  let y := terminal (v + s*i) i
  have operate (t : ℝ) (ht : 0 < t) (a b : ℝ) (eq : a-b = t*i) :
      (resistor t ht).Operates (terminal a i) (terminal b i) (t*i^2) := by
    obtain ⟨p,hp⟩ := ((resistor t ht).blackBox_exact ..).mp ((resistor_law ht ..).mpr ⟨eq,rfl⟩)
    have h := ((resistor t ht).power_balance hp).1
    rw [terminal_power, terminal_power, ← sub_mul, eq] at h
    simpa only [h, pow_two, mul_assoc] using hp
  exact Circuit.series_dissipation _ _ (y := y)
    (operate r hr _ _ (by ring)) (operate s hs _ _ (by ring))

/-- Two identical RL branches at the same frequency, each with voltage drop
one. The real port relation composes at the midpoint, and each active power
equals the real part of the full complex branch current. -/
theorem rl_series_witness {r l : ℝ} (hr : 0 < r) (hl : 0 ≤ l) (w : ℝ) :
    let C : Circuit (.ports 1) (.ports 1) := .component (rlBranch r l w hr hl).network
    let j := (rlImpedance r l w)⁻¹ * (1 : ℂ)
    let g := r / (r^2 + (w*l)^2)
    j.re = g ∧ (C.series C).Operates (terminal 2 g) (terminal 0 g) (g + g) ∧
      (terminal 2 g, terminal 0 g) ∈ SignalFlowGraphs.comp C.blackBox C.blackBox ∧
      SelfOrthogonal (.ports 1) (.ports 1) (C.series C).blackBox ∧
      g + g = ((star (2 : ℂ)) * j).re := by
  intro C j g
  have hreal : j.re = g := by simpa [j,g] using rl_admittance_real r l w
  have branch (a b : ℝ) (h : a - b = 1) :
      C.Operates (terminal a g) (terminal b g) g := by
    have run := parallelDevice_power (e := 1) (fun _ => (rlImpedance r l w)⁻¹.re)
      (fun _ => rl_passive hr.le l w) a b
    simpa only [Fin.sum_univ_one, h, one_pow, mul_one, ← rl_admittance_real, g, C,
      rlBranch, parallelDevice] using run
  have h1 := branch 2 1 (by norm_num)
  have h2 := branch 1 0 (by norm_num)
  have hs := (C.series_dissipation C h1 h2).1
  refine ⟨hreal, hs, ((C.series C).blackBox_exact ..).mpr ⟨_,hs⟩,
    (C.series C).blackBox_lagrangian.1, ?_⟩
  simp [hreal, two_mul]

end Examples

end
end FormalChem.Composition.PassiveNetworks
