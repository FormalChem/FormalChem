import Chemlib.Composition.SignalFlowGraphs
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Free

/-!
# Graphical linear algebra over a field

Bonchi, Sobociński and Zanasi, *Interacting Hopf algebras*, §§5–6.
We use the matrix presentation of the two directed copies of the Hopf PROP.
The interaction schemata are the two sides of the span/cospan pushout:
replace a cospan by its matrix pullback, or a span by its matrix pushout.
The choice of finite bases names the wires at the newly created apex.
`Deriv` uses these matrix equations as primitive rewrite schemata. The
one-wire Hopf, Frobenius and mixed laws of Definitions 5.1 and 5.19 are
verified below on circuits. The completeness theorem is for the matrix
presentation (the span/cospan construction of §6).

## ModelAssumptions

Signals form finite ordered banks over a field. Converse means relational
converse, including for noninvertible maps. All linear maps between banks are
matrices in the standard bases. The target PROP and its coherence data are
those of `SignalFlowGraphs.Arity`.
-/

namespace FormalChem.Composition.GraphicalLinearAlgebra

noncomputable section

open Chemlib.Composition
open SignalFlowGraphs
open scoped Matrix

variable {K : Type*} [Field K] {a b c d m n p q : ℕ}

/-- Relations and their PROP structure are inherited from signal flow graphs. -/
abbrev LinRel (K : Type*) [Field K] (m n : ℕ) := SignalFlowGraphs.LinRel K m n
abbrev Arity (K : Type*) := SignalFlowGraphs.Arity K

abbrev Hom (K : Type*) [Field K] (m n : ℕ) := Signal K m →ₗ[K] Signal K n

private def coords (V : Type*) [AddCommGroup V] [Module K V] [FiniteDimensional K V] :=
  (Module.finBasis K V).equivFun

private def banks : (Signal K m × Signal K n) ≃ₗ[K] Signal K (m + n) :=
  LinearEquiv.ofBijective join ⟨by
    rintro ⟨x, y⟩ ⟨z, w⟩ h
    exact Prod.ext (funext fun i => by simpa [join] using congrFun h (Fin.castAdd n i))
      (funext fun i => by simpa [join] using congrFun h (Fin.natAdd m i)), by
    intro x
    exact ⟨(x ∘ Fin.castAdd n, x ∘ Fin.natAdd m), Fin.append_castAdd_natAdd⟩⟩

/-- Direct sum of matrices acting on adjacent banks. -/
def block (f : Hom K m n) (g : Hom K p q) : Hom K (m + p) (n + q) :=
  banks.toLinearMap.comp ((f.prodMap g).comp banks.symm.toLinearMap)

private theorem block_apply (f : Hom K m n) (g : Hom K p q) (x : Signal K m) (y : Signal K p) :
    block f g (Fin.append x y) = Fin.append (f x) (g y) := by
  change banks ((f.prodMap g) (banks.symm (banks (x, y)))) = _
  rw [LinearEquiv.symm_apply_apply]
  rfl

omit [Field K] in
private theorem split (x : Signal K (m + n)) : ∃ u v, x = Fin.append (m := m) (n := n) u v :=
  ⟨_, _, Fin.append_castAdd_natAdd.symm⟩

private def converse (R : LinRel K m n) : LinRel K n m :=
  R.comap (LinearEquiv.prodComm K _ _).toLinearMap

/-- Matrix syntax for the two copies of the Hopf PROP. -/
inductive Diagram (K : Type*) [Field K] : ℕ → ℕ → Type _ where
  | map {m n : ℕ} (f : Hom K m n) : Diagram K m n
  | rev {m n : ℕ} : Diagram K m n → Diagram K n m
  | seq {m n p : ℕ} : Diagram K m n → Diagram K n p → Diagram K m p
  | par {m n p q : ℕ} : Diagram K m n → Diagram K p q → Diagram K (m + p) (n + q)

namespace Diagram

def matrix (A : Matrix (Fin n) (Fin m) K) : Diagram K m n := .map A.mulVecLin

def wire (m : ℕ) : Diagram K m m := .map LinearMap.id
def add : Diagram K 2 1 := matrix (Matrix.of fun _ _ => 1)
def copy : Diagram K 1 2 := matrix (Matrix.of fun _ _ => 1)
def zero : Diagram K 0 1 := matrix 0
def discard : Diagram K 1 0 := matrix 0
def scalar (k : K) : Diagram K 1 1 := matrix (Matrix.of fun _ _ => k)
def antipode : Diagram K 1 1 := scalar (-1)
def span (f : Hom K p m) (g : Hom K p n) : Diagram K m n := (Diagram.map f).rev.seq (Diagram.map g)
def cospan (f : Hom K m p) (g : Hom K n p) : Diagram K m n := (Diagram.map f).seq (Diagram.map g).rev

end Diagram
open Diagram

/-- Compositional denotation in the symmetric monoidal PROP of finite linear relations. -/
def sem : {m n : ℕ} → Diagram K m n → LinRel K m n
  | _, _, .map f => f.graph
  | _, _, .rev f => converse (sem f)
  | _, _, .seq f g => comp (sem f) (sem g)
  | _, _, .par f g => tensor (sem f) (sem g)

theorem matrix_faithful (A B : Matrix (Fin n) (Fin m) K) :
    sem (matrix A) = sem (matrix B) ↔ A = B :=
  ofMatrix_injective.eq_iff

@[simp] theorem mem_span (f : Hom K p m) (g : Hom K p n) (x : Signal K m) (y : Signal K n) :
    (x, y) ∈ sem (span f g) ↔ ∃ t, x = f t ∧ y = g t := Iff.rfl

@[simp] theorem mem_cospan (f : Hom K m p) (g : Hom K n p) (x : Signal K m) (y : Signal K n) :
    (x, y) ∈ sem (cospan f g) ↔ f x = g y := by
  change (∃ t, t = f x ∧ t = g y) ↔ _
  simp

private def parameterize (R : LinRel K m n) :=
  R.subtype.comp (coords (K := K) R).symm.toLinearMap

private def spanLeft (R : LinRel K m n) := (LinearMap.fst K _ _).comp (parameterize R)
private def spanRight (R : LinRel K m n) := (LinearMap.snd K _ _).comp (parameterize R)

/-- Projections from a linear subspace, expressed in finite coordinates. -/
def subspaceSpan (R : LinRel K m n) : Diagram K m n := span (spanLeft R) (spanRight R)

private def projection (R : LinRel K m n) :=
  (coords (K := K) (_ ⧸ R)).toLinearMap.comp R.mkQ

private def cospanLeft (R : LinRel K m n) := (projection R).comp (LinearMap.inl K _ _)
private def cospanRight (R : LinRel K m n) := (projection R).comp (-LinearMap.inr K _ _)

/-- Maps into the quotient by a subspace. The sign on the right leg makes
equality of the two cosets equivalent to membership of the *pair*. -/
def quotientCospan (R : LinRel K m n) : Diagram K m n := cospan (cospanLeft R) (cospanRight R)

private theorem span_range (f : Hom K p m) (g : Hom K p n) :
    sem (span f g) = LinearMap.range (f.prod g) := by
  ext ⟨x, y⟩
  exact (mem_span ..).trans ⟨fun ⟨t, h, j⟩ => ⟨t, Prod.ext h.symm j.symm⟩,
    fun ⟨t, h⟩ => ⟨t, (congrArg Prod.fst h).symm, (congrArg Prod.snd h).symm⟩⟩

theorem sem_subspaceSpan (R : LinRel K m n) : sem (subspaceSpan R) = R := by
  ext ⟨x, y⟩
  change (∃ t, x = ((coords (K := K) R).symm t).val.1 ∧
    y = ((coords (K := K) R).symm t).val.2) ↔ _
  constructor
  · rintro ⟨t, rfl, rfl⟩
    exact ((coords (K := K) R).symm t).property
  · intro h
    refine ⟨coords (K := K) R ⟨(x, y), h⟩, ?_⟩
    simp

theorem sem_quotientCospan (R : LinRel K m n) : sem (quotientCospan R) = R := by
  ext ⟨x, y⟩
  rw [quotientCospan, mem_cospan]
  change coords (K := K) (_ ⧸ R) (R.mkQ (x, 0)) = coords (K := K) _ (R.mkQ (-(0, y))) ↔ _
  rw [EmbeddingLike.apply_eq_iff_eq, ← sub_eq_zero, ← map_sub, Submodule.mkQ_apply,
    Submodule.Quotient.mk_eq_zero]
  simp

/-- Pullback carrier of two matrix legs. -/
def fiber (f : Hom K m p) (g : Hom K n p) : LinRel K m n :=
  LinearMap.ker ((f.comp (LinearMap.fst K _ _)) - (g.comp (LinearMap.snd K _ _)))

private theorem fiber_eq (f : Hom K m p) (g : Hom K n p) : fiber f g = sem (cospan f g) := by
  ext ⟨x, y⟩
  rw [mem_cospan]
  exact sub_eq_zero

/-- The apex used by the cospan-to-span rule satisfies the pullback universal property. -/
theorem fiber_universal (f : Hom K m p) (g : Hom K n p)
    (u : Hom K q m) (v : Hom K q n) (h : f.comp u = g.comp v) :
    ∃! t : Signal K q →ₗ[K] fiber f g, (fiber f g).subtype.comp t = u.prod v := by
  let t := (u.prod v).codRestrict (fiber f g) (fun x => sub_eq_zero.mpr (LinearMap.congr_fun h x))
  exact ⟨t, rfl, fun z hz => LinearMap.ext fun x => Subtype.ext (LinearMap.congr_fun hz x)⟩

/-- With the sign convention of `quotientCospan`, the quotient by the joint
column space is a pushout of the legs of the span. -/
theorem pushout_universal (f : Hom K p m) (g : Hom K p n)
    (u : Hom K m q) (v : Hom K n q) (h : u.comp f = v.comp g) :
    let R := LinearMap.range (f.prod g)
    ∃! t : (_ ⧸ R) →ₗ[K] Signal K q,
      t.comp (R.mkQ.comp (LinearMap.inl K _ _)) = u ∧
      t.comp (R.mkQ.comp (-LinearMap.inr K _ _)) = v := by
  intro R
  let t := R.liftQ (u.coprod (-v)) (by
    rintro _ ⟨x, rfl⟩
    change u (f x) + -(v (g x)) = 0
    rw [← sub_eq_add_neg, sub_eq_zero]
    exact LinearMap.congr_fun h x)
  have hl : t.comp (R.mkQ.comp (LinearMap.inl K _ _)) = u := by
    apply LinearMap.ext
    intro x
    change u x + -(v 0) = u x
    simp
  have hr : t.comp (R.mkQ.comp (-LinearMap.inr K _ _)) = v := by
    apply LinearMap.ext
    intro y
    change u (-0) + -(v (-y)) = v y
    simp
  refine ⟨t, ⟨hl, hr⟩, ?_⟩
  rintro z ⟨zl, zr⟩
  apply LinearMap.ext
  intro w
  obtain ⟨⟨x, y⟩, rfl⟩ := R.mkQ_surjective w
  have hx := LinearMap.congr_fun (zl.trans hl.symm) x
  have hy := LinearMap.congr_fun (zr.trans hr.symm) (-y)
  change z (R.mkQ (x, 0)) = t (R.mkQ (x, 0)) at hx
  change z (R.mkQ (-(0, -y))) = t (R.mkQ (-(0, -y))) at hy
  simp only [Prod.neg_mk, neg_zero, neg_neg] at hy
  rw [show (x, y) = (x, 0) + (0, y) by simp, map_add, map_add, map_add, hx, hy]

/-- A pullback square in the category of finite matrices. -/
structure PullbackSquare (l : Hom K q m) (r : Hom K q n) (f : Hom K m p) (g : Hom K n p) : Prop where
  comm : f.comp l = g.comp r
  universal : ∀ {s} (u : Hom K s m) (v : Hom K s n), f.comp u = g.comp v →
    ∃! t : Hom K s q, l.comp t = u ∧ r.comp t = v

/-- A pushout square in the same category. -/
structure PushoutSquare (l : Hom K q m) (r : Hom K q n) (f : Hom K m p) (g : Hom K n p) : Prop where
  comm : f.comp l = g.comp r
  universal : ∀ {s} (u : Hom K m s) (v : Hom K n s), u.comp l = v.comp r →
    ∃! t : Hom K p s, t.comp f = u ∧ t.comp g = v

private theorem kernelSquare (f : Hom K m p) (g : Hom K n p) :
    PullbackSquare (spanLeft (fiber f g)) (spanRight (fiber f g)) f g := by
  let R := fiber f g
  let e := coords (K := K) R
  constructor
  · exact LinearMap.ext fun x => sub_eq_zero.mp (e.symm x).property
  · intro s u v h
    obtain ⟨t, ht, _⟩ := fiber_universal f g u v h
    refine ⟨e.toLinearMap.comp t, ⟨?_, ?_⟩, ?_⟩
    · apply LinearMap.ext
      intro x
      change ((e.symm (e (t x))).val).1 = _
      rw [LinearEquiv.symm_apply_apply]
      exact congrArg Prod.fst (LinearMap.congr_fun ht x)
    · apply LinearMap.ext
      intro x
      change ((e.symm (e (t x))).val).2 = _
      rw [LinearEquiv.symm_apply_apply]
      exact congrArg Prod.snd (LinearMap.congr_fun ht x)
    · rintro z ⟨hl, hr⟩
      apply LinearMap.ext
      intro x
      apply e.symm.injective
      change e.symm (z x) = e.symm (e (t x))
      rw [LinearEquiv.symm_apply_apply]
      exact Subtype.ext ((Prod.ext (LinearMap.congr_fun hl x)
        (LinearMap.congr_fun hr x)).trans (LinearMap.congr_fun ht x).symm)

private theorem quotientSquare (l : Hom K q m) (r : Hom K q n) :
    let R := LinearMap.range (l.prod r)
    PushoutSquare l r (cospanLeft R) (cospanRight R) := by
  intro R
  let e := coords (K := K) (_ ⧸ R)
  constructor
  · apply LinearMap.ext
    intro x
    apply (mem_cospan (cospanLeft R) (cospanRight R) (l x) (r x)).mp
    change (_, _) ∈ sem (quotientCospan R)
    rw [sem_quotientCospan]
    exact ⟨x, rfl⟩
  · intro s u v h
    obtain ⟨t, ⟨hl, hr⟩, hu⟩ := pushout_universal l r u v h
    refine ⟨t.comp e.symm.toLinearMap, ⟨?_, ?_⟩, ?_⟩
    · apply LinearMap.ext
      intro x
      change t (e.symm (e (R.mkQ (x, 0)))) = _
      rw [LinearEquiv.symm_apply_apply]
      exact LinearMap.congr_fun hl x
    · apply LinearMap.ext
      intro y
      change t (e.symm (e (R.mkQ (-(0, y))))) = _
      rw [LinearEquiv.symm_apply_apply]
      exact LinearMap.congr_fun hr y
    · rintro z ⟨zl, zr⟩
      have hz := hu (z.comp e.toLinearMap) ⟨zl, zr⟩
      apply LinearMap.ext
      intro y
      simpa [LinearMap.comp_apply] using LinearMap.congr_fun hz (e.symm y)

/-- Matrix distributive laws of the span/cospan presentation. Either rule
can use any universal square. A derivation uses only matrix identities,
universal properties in Mat and diagram contexts. -/
inductive Deriv : {m n : ℕ} → Diagram K m n → Diagram K m n → Prop where
  | refl {m n : ℕ} (f : Diagram K m n) : Deriv f f
  | symm {m n : ℕ} {f g : Diagram K m n} : Deriv f g → Deriv g f
  | trans {m n : ℕ} {f g h : Diagram K m n} : Deriv f g → Deriv g h → Deriv f h
  | seq {m n p : ℕ} {f f' : Diagram K m n} {g g' : Diagram K n p} :
      Deriv f f' → Deriv g g' → Deriv (f.seq g) (f'.seq g')
  | par {m n p q : ℕ} {f f' : Diagram K m n} {g g' : Diagram K p q} :
      Deriv f f' → Deriv g g' → Deriv (f.par g) (f'.par g')
  | rev {m n : ℕ} {f g : Diagram K m n} : Deriv f g → Deriv f.rev g.rev
  | assoc {m n p q : ℕ} (f : Diagram K m n) (g : Diagram K n p) (h : Diagram K p q) :
      Deriv ((f.seq g).seq h) (f.seq (g.seq h))
  | unit {m n : ℕ} (f : Diagram K m n) : Deriv ((wire m).seq f) f
  | maps {m n p : ℕ} (f : Hom K m n) (g : Hom K n p) : Deriv ((Diagram.map f).seq (Diagram.map g)) (.map (g.comp f))
  | blocks {m n p q : ℕ} (f : Hom K m n) (g : Hom K p q) : Deriv ((Diagram.map f).par (Diagram.map g)) (.map (block f g))
  | invol {m n : ℕ} (f : Diagram K m n) : Deriv f.rev.rev f
  | revUnit (m : ℕ) : Deriv (wire (K := K) m).rev (wire m)
  | revSeq {m n p : ℕ} (f : Diagram K m n) (g : Diagram K n p) : Deriv (f.seq g).rev (g.rev.seq f.rev)
  | revPar {m n p q : ℕ} (f : Diagram K m n) (g : Diagram K p q) : Deriv (f.par g).rev (f.rev.par g.rev)
  | interchange {m n p a b c : ℕ} (f : Diagram K m n) (g : Diagram K n p) (h : Diagram K a b) (j : Diagram K b c) :
      Deriv ((f.seq g).par (h.seq j)) ((f.par h).seq (g.par j))
  | pull {m n p q : ℕ} {l : Hom K q m} {r : Hom K q n} {f : Hom K m p} {g : Hom K n p} :
      PullbackSquare l r f g → Deriv (cospan f g) (span l r)
  | push {m n p q : ℕ} {l : Hom K q m} {r : Hom K q n} {f : Hom K m p} {g : Hom K n p} :
      PushoutSquare l r f g → Deriv (span l r) (cospan f g)

private theorem conv_mem (R : LinRel K m n) (x : Signal K m) (y : Signal K n) :
    (y, x) ∈ converse R ↔ (x, y) ∈ R := Iff.rfl

private theorem graph_mem (f : Hom K m n) (x : Signal K m) (y : Signal K n) :
    (x, y) ∈ sem (Diagram.map f) ↔ y = f x := Iff.rfl

theorem sound {f g : Diagram K m n} (h : Deriv f g) : sem f = sem g := by
  induction h with
  | refl => rfl
  | symm _ h => exact h.symm
  | trans _ _ h j => exact h.trans j
  | seq _ _ h j => exact congrArg₂ comp h j
  | par _ _ h j => exact congrArg₂ tensor h j
  | rev _ h => exact congrArg converse h
  | assoc => exact comp_assoc ..
  | unit => exact identity_comp _
  | maps f g => ext ⟨x, y⟩; simp [sem, mem_comp, LinearMap.mem_graph_iff]
  | blocks f g =>
    ext ⟨x, y⟩
    obtain ⟨u, v, rfl⟩ := split x
    obtain ⟨s, t, rfl⟩ := split y
    change (Fin.append u v, Fin.append s t) ∈ tensor (sem (Diagram.map f)) (sem (Diagram.map g)) ↔ _
    rw [mem_tensor, graph_mem, graph_mem, graph_mem, block_apply]
    exact ⟨fun ⟨rfl, rfl⟩ => rfl, fun h =>
      ⟨funext fun i => by simpa using congrFun h (Fin.castAdd _ i),
       funext fun i => by simpa using congrFun h (Fin.natAdd _ i)⟩⟩
  | invol f => rfl
  | revUnit => ext ⟨x, y⟩; exact eq_comm
  | revSeq f g =>
    ext ⟨x, y⟩
    simp only [sem, conv_mem, mem_comp, and_comm]
  | revPar f g =>
    ext ⟨x, y⟩
    obtain ⟨u, v, rfl⟩ := split x
    obtain ⟨s, t, rfl⟩ := split y
    simp only [sem, conv_mem, mem_tensor]
  | interchange => exact tensor_comp ..
  | @pull m n p q l r f g sq =>
    obtain ⟨t, ⟨hl, hr⟩, _⟩ := sq.universal _ _ (kernelSquare f g).comm
    ext ⟨x, y⟩
    rw [mem_span]
    constructor
    · intro h
      rw [← fiber_eq, ← sem_subspaceSpan (fiber f g)] at h
      obtain ⟨z, hx, hy⟩ := (mem_span ..).mp h
      exact ⟨t z, hx.trans (LinearMap.congr_fun hl z).symm, hy.trans (LinearMap.congr_fun hr z).symm⟩
    · rintro ⟨z, rfl, rfl⟩
      exact (mem_cospan ..).mpr (LinearMap.congr_fun sq.comm z)
  | @push m n p q l r f g sq =>
    obtain ⟨t, ⟨hl, hr⟩, _⟩ := sq.universal _ _ (quotientSquare l r).comm
    ext ⟨x, y⟩
    rw [mem_cospan]
    constructor
    · intro h
      obtain ⟨z, rfl, rfl⟩ := (mem_span ..).mp h
      exact LinearMap.congr_fun sq.comm z
    · intro h
      rw [span_range, ← sem_quotientCospan (LinearMap.range (l.prod r))]
      exact (mem_cospan ..).mpr (((LinearMap.congr_fun hl x).symm.trans (congrArg t h)).trans
        (LinearMap.congr_fun hr y))

private theorem backwards (u : Hom K a b) (v : Hom K b c) :
    Deriv ((Diagram.map v).rev.seq (Diagram.map u).rev) (Diagram.map (v.comp u)).rev :=
  (Deriv.revSeq _ _).symm.trans (.rev (.maps _ _))

private theorem chain {i j k : ℕ} (l : Hom K i m) (r : Hom K i n)
    (u : Hom K j n) (v : Hom K j p) (s : Hom K k i) (t : Hom K k j)
    (h : Deriv (cospan r u) (span s t)) :
    Deriv ((span l r).seq (span u v)) (span (l.comp s) (v.comp t)) := by
  unfold span
  apply (Deriv.assoc _ _ _).trans
  apply (Deriv.seq (.refl _) (Deriv.assoc _ _ _).symm).trans
  apply (Deriv.seq (.refl _) (.seq h (.refl _))).trans
  apply (Deriv.seq (.refl _) (.assoc _ _ _)).trans
  apply (Deriv.assoc _ _ _).symm.trans
  exact .seq (backwards s l) (.maps t v)

theorem span_normal_form (f : Diagram K m n) :
    ∃ (k : ℕ) (l : Hom K k m) (r : Hom K k n), Deriv f (span l r) := by
  induction f with
  | map f =>
    exact ⟨_, LinearMap.id, f, ((Deriv.seq (.revUnit _) (.refl _)).trans (.unit _)).symm⟩
  | rev f ih =>
    obtain ⟨_, l, r, h⟩ := ih
    exact ⟨_, r, l, (Deriv.rev h).trans ((Deriv.revSeq _ _).trans (.seq (.refl _) (.invol _)))⟩
  | seq f g ih jh =>
    obtain ⟨_, l, r, h⟩ := ih
    obtain ⟨_, u, v, j⟩ := jh
    exact ⟨_, _, _, (Deriv.seq h j).trans (chain l r u v _ _ (.pull (kernelSquare r u)))⟩
  | par f g ih jh =>
    obtain ⟨_, l, r, h⟩ := ih
    obtain ⟨_, u, v, j⟩ := jh
    refine ⟨_, block l u, block r v, (Deriv.par h j).trans ((Deriv.interchange _ _ _ _).trans ?_)⟩
    exact .seq ((Deriv.revPar _ _).symm.trans (.rev (.blocks _ _))) (.blocks _ _)

theorem cospan_normal_form (f : Diagram K m n) : Deriv f (quotientCospan (sem f)) := by
  obtain ⟨_, l, r, h⟩ := span_normal_form f
  rw [sound h, span_range]
  exact h.trans (.push (quotientSquare l r))

/-- Completeness uses the common quotient of the joint column space. -/
theorem complete (f g : Diagram K m n) : sem f = sem g ↔ Deriv f g := by
  refine ⟨fun h => ?_, sound⟩
  exact (cospan_normal_form f).trans (h ▸ (cospan_normal_form g).symm)

/-- Mirroring any generator equation gives its opposite-color Hopf equation. -/
theorem mirror_law (f g : Diagram K m n) : sem f.rev = sem g.rev ↔ sem f = sem g := by
  constructor
  · intro h
    exact congrArg converse h
  · exact congrArg converse

/-- Hom-sets of the presented PROP. -/
def presentedSetoid (K : Type*) [Field K] (m n : ℕ) : Setoid (Diagram K m n) :=
  ⟨Deriv, ⟨Deriv.refl, Deriv.symm, Deriv.trans⟩⟩

abbrev IH (K : Type*) [Field K] (m n : ℕ) := Quotient (presentedSetoid K m n)

/-- The interpretation of the presented hom-set is a bijection. -/
def interpretation : IH K m n ≃ LinRel K m n where
  toFun := Quotient.lift sem (fun _ _ h => sound h)
  invFun R := Quotient.mk _ (subspaceSpan R)
  left_inv := by
    intro x
    induction x using Quotient.inductionOn with
    | _ f => exact Quotient.sound ((complete _ _).mp (sem_subspaceSpan _))
  right_inv := sem_subspaceSpan

namespace IH

def seq : IH K m n → IH K n p → IH K m p :=
  Quotient.map₂ Diagram.seq fun {_ _} h {_ _} j => Deriv.seq h j

def par : IH K m n → IH K p q → IH K (m + p) (n + q) :=
  Quotient.map₂ Diagram.par fun {_ _} h {_ _} j => Deriv.par h j

theorem interpretation_seq (f : IH K m n) (g : IH K n p) :
    interpretation (seq f g) = comp (interpretation f) (interpretation g) :=
  Quotient.inductionOn₂ f g fun _ _ => rfl

theorem interpretation_par (f : IH K m n) (g : IH K p q) :
    interpretation (par f g) = tensor (interpretation f) (interpretation g) :=
  Quotient.inductionOn₂ f g fun _ _ => rfl

end IH

/-- Close each output against the converse of the one-wire zero source. -/
def zeros : (n : ℕ) → Diagram K 0 n
  | 0 => wire 0
  | n + 1 => (zeros n).par Diagram.zero

/-- Discard a bank one wire at a time. -/
def drops : (n : ℕ) → Diagram K n 0
  | 0 => wire 0
  | n + 1 => (drops n).par Diagram.discard

private theorem sem_zeros (n : ℕ) (e : Signal K 0) (x : Signal K n) :
    (e, x) ∈ sem (zeros n) ↔ x = 0 := by
  induction n with
  | zero => simp [Subsingleton.elim x 0, Subsingleton.elim e 0, zeros, wire, sem,
      LinearMap.mem_graph_iff]
  | succ n ih =>
    obtain ⟨a, b, rfl⟩ := split (m := n) (n := 1) x
    rw [show e = Fin.append (0 : Signal K 0) (0 : Signal K 0) from Subsingleton.elim ..,
      zeros, sem, mem_tensor]
    change (_ ∧ (0, b) ∈ ofMatrix (0 : Matrix (Fin 1) (Fin 0) K)) ↔ _
    rw [← Subsingleton.elim e (0 : Signal K 0), ih, mem_ofMatrix, Matrix.zero_mulVec]
    constructor
    · rintro ⟨rfl, rfl⟩
      exact (join (K := K) (m := n) (n := 1)).map_zero
    · intro h
      exact ⟨funext fun i => by simpa using congrFun h (Fin.castAdd 1 i),
        funext fun i => by simpa using congrFun h (Fin.natAdd n i)⟩

private theorem sem_drops (n : ℕ) (x : Signal K n) (e : Signal K 0) :
    (x, e) ∈ sem (drops n) := by
  induction n with
  | zero => exact Subsingleton.elim ..
  | succ n ih =>
    obtain ⟨a, b, rfl⟩ := split (m := n) (n := 1) x
    rw [show e = Fin.append e e from Subsingleton.elim .., drops, sem, mem_tensor]
    exact ⟨ih a, Subsingleton.elim ..⟩

def kernel (f : Diagram K m n) : Diagram K m 0 := f.seq (zeros n).rev
def image (f : Diagram K m n) : Diagram K 0 n := (drops m).rev.seq f
def indeterminacy (f : Diagram K m n) : Diagram K 0 n := (zeros m).seq f

theorem mem_kernel (f : Diagram K m n) (x : Signal K m) :
    (x, 0) ∈ sem (kernel f) ↔ (x, 0) ∈ sem f := by
  simp [kernel, sem, mem_comp, conv_mem, sem_zeros]

theorem mem_image (f : Diagram K m n) (y : Signal K n) :
    (0, y) ∈ sem (image f) ↔ ∃ x, (x, y) ∈ sem f := by
  simp [image, sem, mem_comp, conv_mem, sem_drops]

theorem mem_indeterminacy (f : Diagram K m n) (y : Signal K n) :
    (0, y) ∈ sem (indeterminacy f) ↔ (0, y) ∈ sem f := by
  simp [indeterminacy, sem, mem_comp, sem_zeros]

def imageSpace (f : Diagram K m n) : Submodule K (Signal K n) :=
  (sem (image f)).comap (LinearMap.inr K _ _)

/-- The vector-space cokernel is the quotient of the output bank by the
image. Its coordinates give a matrix diagram with exactly this kernel. -/
def cokernelMap (f : Diagram K m n) : Hom K n (Module.finrank K (_ ⧸ imageSpace f)) :=
  (coords (K := K) (_ ⧸ imageSpace f)).toLinearMap.comp (imageSpace f).mkQ

theorem cokernel_surjective (f : Diagram K m n) : Function.Surjective (cokernelMap f) :=
  (coords (K := K) _).surjective.comp (imageSpace f).mkQ_surjective

theorem mem_cokernel_kernel (f : Diagram K m n) (y : Signal K n) :
    y ∈ LinearMap.ker (cokernelMap f) ↔ ∃ x, (x, y) ∈ sem f := by
  change coords (K := K) (_ ⧸ imageSpace f) ((imageSpace f).mkQ y) = 0 ↔ _
  rw [map_eq_zero_iff _ (coords (K := K) _).injective, Submodule.mkQ_apply,
    Submodule.Quotient.mk_eq_zero]
  exact mem_image f y

/-- Every linear observation annihilating the diagram's outputs factors
uniquely through the cokernel map. -/
theorem cokernel_universal (f : Diagram K m n) (g : Hom K n p)
    (h : ∀ x y, (x, y) ∈ sem f → g y = 0) :
    ∃! u : Hom K (Module.finrank K (_ ⧸ imageSpace f)) p, u.comp (cokernelMap f) = g := by
  have vanishes : imageSpace f ≤ LinearMap.ker g := by
    intro y hy
    obtain ⟨x, hx⟩ := (mem_image f y).mp hy
    exact h x y hx
  let u := ((imageSpace f).liftQ g vanishes).comp (coords (K := K) _).symm.toLinearMap
  have hu : u.comp (cokernelMap f) = g := by
    apply LinearMap.ext
    intro y
    change (imageSpace f).liftQ g vanishes ((coords (K := K) _).symm
      (coords (K := K) _ ((imageSpace f).mkQ y))) = g y
    rw [LinearEquiv.symm_apply_apply]
    rfl
  refine ⟨u, hu, fun v hv => LinearMap.ext fun z => ?_⟩
  obtain ⟨y, rfl⟩ := cokernel_surjective f z
  exact LinearMap.congr_fun (hv.trans hu.symm) y

theorem matrix_kernel (A : Matrix (Fin n) (Fin m) K) (x : Signal K m) :
    (x, 0) ∈ sem (kernel (matrix A)) ↔ x ∈ LinearMap.ker A.mulVecLin := by
  rw [mem_kernel]
  exact eq_comm

theorem matrix_image (A : Matrix (Fin n) (Fin m) K) (y : Signal K n) :
    (0, y) ∈ sem (image (matrix A)) ↔ y ∈ LinearMap.range A.mulVecLin := by
  rw [mem_image]
  exact exists_congr fun _ => eq_comm


/-- Structural permutation interchanging the middle two banks. -/
def middle (a b c d : ℕ) : Diagram K ((a + b)+(c + d)) ((a + c)+(b + d)) :=
  let unpack := banks.symm.trans (banks.symm.prodCongr banks.symm)
  let perm := LinearEquiv.prodProdProdComm K (Signal K a) (Signal K b) (Signal K c) (Signal K d)
  .map ((unpack.trans perm).trans ((banks.prodCongr banks).trans banks)).toLinearMap

private theorem ev_middle (x : Signal K a) (y : Signal K b) (z : Signal K c) (w : Signal K d)
    (t : Signal K ((a + c)+(b + d))) :
    (Fin.append (Fin.append x y) (Fin.append z w), t) ∈ sem (middle a b c d) ↔
    t = Fin.append (Fin.append x z) (Fin.append y w) := by
  change t = banks ((banks.prodCongr banks) ((LinearEquiv.prodProdProdComm K _ _ _ _)
    ((banks.symm.prodCongr banks.symm) (banks.symm (banks (banks (x, y), banks (z, w))))))) ↔ _
  simp only [LinearEquiv.symm_apply_apply, LinearEquiv.prodCongr_apply]
  rfl

private theorem ev_seq (f : Diagram K m n) (g : Diagram K n p) (x : Signal K m) (z : Signal K p) :
    (x, z) ∈ sem (f.seq g) ↔ ∃ t, (x, t) ∈ sem f ∧ (t, z) ∈ sem g := Iff.rfl

private theorem ev_rev (f : Diagram K m n) (x : Signal K m) (y : Signal K n) :
    (y, x) ∈ sem f.rev ↔ (x, y) ∈ sem f := Iff.rfl

private theorem ev_par (f : Diagram K m n) (g : Diagram K p q)
    (x : Signal K (m + p)) (y : Signal K (n + q)) : (x, y) ∈ sem (f.par g) ↔
    (x ∘ Fin.castAdd p, y ∘ Fin.castAdd q) ∈ sem f ∧
    (x ∘ Fin.natAdd m, y ∘ Fin.natAdd n) ∈ sem g := Iff.rfl

private theorem ev_id (x y : Signal K m) : (x, y) ∈ sem (wire m) ↔ y = x := Iff.rfl

private theorem ev_add (x : Signal K 2) (y : Signal K 1) :
    (x, y) ∈ sem Diagram.add ↔ y 0 = x 0 + x 1 := by
  change y = _ *ᵥ x ↔ _
  simp [funext_iff, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.forall_fin_one]

private theorem ev_copy (x : Signal K 1) (y : Signal K 2) :
    (x, y) ∈ sem Diagram.copy ↔ y 0 = x 0 ∧ y 1 = x 0 := by
  change y = _ *ᵥ x ↔ _
  simp [funext_iff, Matrix.mulVec, dotProduct, Fin.forall_fin_two]

private theorem ev_scalar (c : K) (x y : Signal K 1) :
    (x, y) ∈ sem (scalar c) ↔ y 0 = c * x 0 := by
  change y = _ *ᵥ x ↔ _
  simp [funext_iff, Matrix.mulVec, dotProduct, Fin.forall_fin_one]

private theorem ev_zero (e : Signal K 0) (x : Signal K 1) :
    (e, x) ∈ sem Diagram.zero ↔ x 0 = 0 := by
  change x = (0 : Matrix _ _ K) *ᵥ e ↔ _
  simp [funext_iff, Fin.forall_fin_one]

private theorem ev_drop (x : Signal K 1) (e : Signal K 0) : (x, e) ∈ sem Diagram.discard :=
  Subsingleton.elim ..

private theorem ev_middle4 (x y : Signal K 4) : (x, y) ∈ sem (middle 1 1 1 1) ↔
    y 0 = x 0 ∧ y 1 = x 2 ∧ y 2 = x 1 ∧ y 3 = x 3 := by
  obtain ⟨u, v, rfl⟩ := split (m := 2) (n := 2) x
  obtain ⟨s, t, rfl⟩ := split (m := 1) (n := 1) u
  obtain ⟨w, z, rfl⟩ := split (m := 1) (n := 1) v
  rw [ev_middle]
  simp [funext_iff, Fin.forall_fin_succ, Fin.append, Fin.addCases]

/-- Binary symmetry, in the ordinary order of the two coordinates. -/
def swap : Diagram K 2 2 := middle 0 1 1 0

private theorem ev_swap (x y : Signal K 2) :
    (x, y) ∈ sem swap ↔ y 0 = x 1 ∧ y 1 = x 0 := by
  obtain ⟨u, v, rfl⟩ := split (m := 1) (n := 1) x
  obtain ⟨s, t, rfl⟩ := split (m := 0) (n := 1) u
  obtain ⟨w, z, rfl⟩ := split (m := 1) (n := 0) v
  rw [swap, ev_middle]
  simp [funext_iff, Fin.forall_fin_two, Fin.append, Fin.addCases]

private theorem extRel {R S : LinRel K m n} (h : ∀ x y, (x, y) ∈ R ↔ (x, y) ∈ S) :
    R = S := SetLike.ext fun ⟨x, y⟩ => h x y

/-- Evaluate the fixed finite interfaces of the displayed generator equations. -/
local macro "ports" : tactic => `(tactic|
  (apply extRel
   intro x y
   simp -index only [antipode, ev_seq, ev_rev, ev_par, ev_add, ev_copy,
     ev_id, ev_scalar, ev_zero, ev_drop, ev_middle4, ev_swap]
   try simp only [funext_iff, Fin.forall_fin_one,
     Fin.forall_fin_two, IsEmpty.forall_iff, Fin.exists_fin_succ_pi, Fin.exists_fin_zero_pi,
     Function.comp_apply, Fin.cons_zero, Fin.cons_succ, true_and, and_true]
   try simp [Nat.reduceAdd, ev_add, ev_copy, ev_scalar, ev_drop, ev_zero, ev_id, ev_middle4,
     ev_swap, Fin.castAdd, Fin.natAdd, Fin.cons, Fin.cases, Fin.induction, Fin.induction.go, and_assoc,
     add_assoc, add_comm, add_left_comm, mul_assoc, mul_add, add_mul]
   try grind))

local infixl:70 " ≫ " => Diagram.seq
local infixl:75 " ⊗ₘ " => Diagram.par
local notation:55 f:56 " ≐ " g:56 => sem (K := K) f = sem g

/-- White commutative monoid and its unit. -/
theorem monoid_laws :
    (Diagram.add ⊗ₘ wire 1) ≫ Diagram.add ≐ (wire 1 ⊗ₘ Diagram.add) ≫ Diagram.add ∧
    swap ≫ Diagram.add ≐ Diagram.add ∧
    (Diagram.zero ⊗ₘ wire 1) ≫ Diagram.add ≐ wire 1 ∧
    (wire 1 ⊗ₘ Diagram.zero) ≫ Diagram.add ≐ wire 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ports

/-- Black cocommutative comonoid and its counit. -/
theorem comonoid_laws :
    Diagram.copy ≫ (Diagram.copy ⊗ₘ wire 1) ≐ Diagram.copy ≫ (wire 1 ⊗ₘ Diagram.copy) ∧
    Diagram.copy ≫ swap ≐ Diagram.copy ∧
    Diagram.copy ≫ (Diagram.discard ⊗ₘ wire 1) ≐ wire 1 ∧
    Diagram.copy ≫ (wire 1 ⊗ₘ Diagram.discard) ≐ wire 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ports

/-- Copy and discard preserve addition and zero. -/
theorem bialgebra_laws :
    Diagram.add ≫ Diagram.copy ≐ (Diagram.copy ⊗ₘ Diagram.copy) ≫ middle 1 1 1 1 ≫ (Diagram.add ⊗ₘ Diagram.add) ∧
    Diagram.zero ≫ Diagram.copy ≐ Diagram.zero ⊗ₘ Diagram.zero ∧
    Diagram.add ≫ Diagram.discard ≐ Diagram.discard ⊗ₘ Diagram.discard ∧
    Diagram.zero ≫ Diagram.discard ≐ wire 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ports

/-- Ring operations on scalar boxes and their monoid and comonoid homomorphism laws. -/
theorem scalar_laws (k l : K) :
    scalar k ≫ scalar l ≐ scalar (l * k) ∧
    scalar 1 ≐ wire 1 ∧
    scalar 0 ≐ Diagram.discard ≫ Diagram.zero ∧
    Diagram.copy ≫ (scalar k ⊗ₘ scalar l) ≫ Diagram.add ≐ scalar (k + l) ∧
    Diagram.add ≫ scalar k ≐ (scalar k ⊗ₘ scalar k) ≫ Diagram.add ∧
    scalar k ≫ Diagram.copy ≐ Diagram.copy ≫ (scalar k ⊗ₘ scalar k) ∧
    Diagram.zero ≫ scalar k ≐ Diagram.zero ∧
    scalar k ≫ Diagram.discard ≐ Diagram.discard := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ports

/-- Both convolution inverses and agreement of the two antipodes. -/
theorem antipode_laws :
    Diagram.copy ≫ (antipode ⊗ₘ wire 1) ≫ Diagram.add ≐ Diagram.discard ≫ Diagram.zero ∧
    Diagram.copy ≫ (wire 1 ⊗ₘ antipode) ≫ Diagram.add ≐ Diagram.discard ≫ Diagram.zero ∧
    antipode.rev ≐ antipode := by
  refine ⟨?_, ?_, ?_⟩ <;> ports

/-- Black Frobenius and special laws (W4/B3). -/
theorem copy_frobenius_laws :
    sem (K := K) ((Diagram.copy.par (wire 1)).seq ((wire 1).par Diagram.copy.rev)) =
      sem (Diagram.copy.rev.seq Diagram.copy) ∧
    sem (K := K) (((wire 1).par Diagram.copy).seq (Diagram.copy.rev.par (wire 1))) =
      sem (Diagram.copy.rev.seq Diagram.copy) ∧
    Diagram.copy ≫ Diagram.copy.rev ≐ wire 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> ports

/-- White Frobenius and special laws (W3/B4). -/
theorem add_frobenius_laws :
    sem (K := K) ((Diagram.add.rev.par (wire 1)).seq ((wire 1).par Diagram.add)) =
      sem (Diagram.add.seq Diagram.add.rev) ∧
    sem (K := K) (((wire 1).par Diagram.add.rev).seq (Diagram.add.par (wire 1))) =
      sem (Diagram.add.seq Diagram.add.rev) ∧
    Diagram.add.rev ≫ Diagram.add ≐ wire 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> ports
  · rename_i x y
    constructor
    · rintro ⟨t, h, j⟩; grind
    · intro h; exact ⟨x 0 - y 0, by grind, by grind⟩
  · rename_i x y
    constructor
    · rintro ⟨t, h, j⟩; grind
    · intro h; exact ⟨x 1 - y 1, by grind, by grind⟩
  · rename_i x y
    exact ⟨fun ⟨_, _, h, j⟩ => j.trans h.symm, fun h => ⟨x 0, 0, by simp, by simpa using h⟩⟩

/-- Nullary interactions and the signed cups and caps (W2, W5–6, B2, B5–6). -/
theorem interaction_units :
    Diagram.zero ≫ Diagram.zero.rev ≐ wire 0 ∧
    Diagram.discard.rev ≫ Diagram.discard ≐ wire 0 ∧
    Diagram.zero ≫ Diagram.add.rev ≐ Diagram.discard.rev ≫ Diagram.copy ≫ (wire 1 ⊗ₘ antipode) ∧
    Diagram.add ≫ Diagram.zero.rev ≐ (wire 1 ⊗ₘ antipode.rev) ≫ Diagram.copy.rev ≫ Diagram.discard ∧
    Diagram.discard.rev ≫ Diagram.copy ≐ Diagram.zero ≫ Diagram.add.rev ≫ (wire 1 ⊗ₘ antipode.rev) ∧
    Diagram.copy.rev ≫ Diagram.discard ≐ (wire 1 ⊗ₘ antipode) ≫ Diagram.add ≫ Diagram.zero.rev := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ports

/-- Mixed scalar sliding (W7–8 and B7–8), including the zero scalar. -/
theorem interaction_scalars (k : K) :
    (scalar k ⊗ₘ wire 1) ≫ Diagram.copy.rev ≐ (wire 1 ⊗ₘ (scalar k).rev) ≫ Diagram.copy.rev ≫ scalar k ∧
    Diagram.copy ≫ (wire 1 ⊗ₘ (scalar k).rev) ≐ (scalar k).rev ≫ Diagram.copy ≫ (scalar k ⊗ₘ wire 1) ∧
    ((scalar k).rev ⊗ₘ wire 1) ≫ Diagram.add ≐ (wire 1 ⊗ₘ scalar k) ≫ Diagram.add ≫ (scalar k).rev ∧
    Diagram.add.rev ≫ (wire 1 ⊗ₘ scalar k) ≐ scalar k ≫ Diagram.add.rev ≫ ((scalar k).rev ⊗ₘ wire 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ports
  · rename_i x y
    constructor
    · rintro ⟨t, h, j⟩; grind
    · intro h; exact ⟨y 0 - x 1, by grind, by grind⟩
  · rename_i x y
    constructor
    · rintro ⟨t, h, j⟩; grind
    · intro h; exact ⟨x 0 - y 0, by grind, by grind⟩

/-- Cancellation of a nonzero scalar against its mirror (W1 and B1). -/
theorem invertible_scalar_laws (k : K) (hk : k ≠ 0) :
    scalar k ≫ (scalar k).rev ≐ wire 1 ∧
    (scalar k).rev ≫ scalar k ≐ wire 1 := by
  refine ⟨?_, ?_⟩ <;> ports
  rename_i x y
  exact ⟨fun ⟨_, h, j⟩ => j.trans h.symm, fun h =>
    ⟨k⁻¹ * x 0, by simp [hk], by simp [hk, h]⟩⟩

/-- Uncompressed diagrams. The only structural nodes are identities, a
permutation of four adjacent banks, serial and parallel composition and mirror. -/
inductive Circuit (K : Type*) : ℕ → ℕ → Type _ where
  | wire (n : ℕ) : Circuit K n n
  | middle (a b c d : ℕ) : Circuit K ((a + b)+(c + d)) ((a + c)+(b + d))
  | add : Circuit K 2 1
  | copy : Circuit K 1 2
  | zero : Circuit K 0 1
  | discard : Circuit K 1 0
  | scalar (k : K) : Circuit K 1 1
  | seq {m n p : ℕ} : Circuit K m n → Circuit K n p → Circuit K m p
  | par {m n p q : ℕ} : Circuit K m n → Circuit K p q → Circuit K (m + p) (n + q)
  | rev {m n : ℕ} : Circuit K m n → Circuit K n m

namespace Circuit

def diagram : {m n : ℕ} → Circuit K m n → Diagram K m n
  | _, _, .wire n => Diagram.wire n
  | _, _, .middle a b c d => GraphicalLinearAlgebra.middle a b c d
  | _, _, .add => Diagram.add
  | _, _, .copy => Diagram.copy
  | _, _, .zero => Diagram.zero
  | _, _, .discard => Diagram.discard
  | _, _, .scalar k => Diagram.scalar k
  | _, _, .seq f g => (diagram f).seq (diagram g)
  | _, _, .par f g => (diagram f).par (diagram g)
  | _, _, .rev f => (diagram f).rev

def fork : (m : ℕ) → Circuit K m (m + m)
  | 0 => .wire 0
  | m + 1 => ((fork m).par .copy).seq (.middle m m 1 1)

def drop : (m : ℕ) → Circuit K m 0
  | 0 => .wire 0
  | m + 1 => (drop m).par .discard

private theorem drop_eq (m : ℕ) : (drop (K := K) m).diagram = drops m := by
  induction m with
  | zero => rfl
  | succ m ih => exact congrArg (fun d => Diagram.par d Diagram.discard) ih

private theorem ev_fork (m : ℕ) (x : Signal K m) (y : Signal K (m + m)) :
    (x, y) ∈ sem (fork m).diagram ↔ y = Fin.append x x := by
  induction m with
  | zero =>
    change y = x ↔ y = _
    exact iff_of_true (Subsingleton.elim (α := Signal K 0) ..) (Subsingleton.elim (α := Signal K 0) ..)
  | succ m ih =>
    obtain ⟨u, v, rfl⟩ := split (m := m) (n := 1) x
    change (_, y) ∈ sem (((fork m).diagram.par Diagram.copy).seq (GraphicalLinearAlgebra.middle m m 1 1)) ↔ _
    rw [ev_seq]
    constructor
    · rintro ⟨w, h, j⟩
      obtain ⟨s, t, rfl⟩ := split (m := m + m) (n := 2) w
      obtain ⟨z, w, rfl⟩ := split (m := 1) (n := 1) t
      rw [show sem (Diagram.par _ _) = tensor _ _ from rfl, mem_tensor] at h
      obtain ⟨hs, ht⟩ := h
      rw [ih] at hs
      rw [ev_copy] at ht
      have hz : z = v := funext fun i => Subsingleton.elim i 0 ▸ ht.1
      have hw : w = v := funext fun i => Subsingleton.elim i 0 ▸ ht.2
      subst s z w
      exact (ev_middle ..).mp j
    · rintro rfl
      refine ⟨Fin.append (Fin.append u u) (Fin.append v v), ?_, (ev_middle ..).mpr rfl⟩
      rw [show sem (Diagram.par _ _) = tensor _ _ from rfl, mem_tensor]
      exact ⟨(ih ..).mpr rfl, (ev_copy ..).mpr ⟨rfl, rfl⟩⟩

/-- One scalar box per column followed by an addition tree. -/
def row : {m : ℕ} → (Fin m → K) → Circuit K m 1
  | 0, _ => .zero
  | m + 1, v => ((row (v ∘ Fin.castSucc)).par (.scalar (v (Fin.last m)))).seq .add

private theorem ev_row {m : ℕ} (v : Fin m → K) (x : Signal K m) (y : Signal K 1) :
    (x, y) ∈ sem (row v).diagram ↔ y 0 = dotProduct v x := by
  induction m generalizing y with
  | zero => simpa [row, diagram, dotProduct] using ev_zero x y
  | succ m ih =>
    obtain ⟨u, w, rfl⟩ := split (m := m) (n := 1) x
    change (_, y) ∈ sem (((row (v ∘ Fin.castSucc)).diagram.par (Diagram.scalar (v (Fin.last m)))).seq Diagram.add) ↔ _
    rw [ev_seq]
    have sum_eq : dotProduct v (Fin.append u w) =
        dotProduct (v ∘ Fin.castSucc) u + v (Fin.last m) * w 0 := by
      rw [dotProduct, Fin.sum_univ_castSucc]
      exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ =>
        congrArg (v i.castSucc * ·) (Fin.append_left u w i))
        (congrArg (v (Fin.last m) * ·) (Fin.append_right u w 0))
    rw [sum_eq]
    constructor
    · rintro ⟨t, h, g⟩
      obtain ⟨s, t, rfl⟩ := split (m := 1) (n := 1) t
      rw [sem, mem_tensor] at h
      obtain ⟨hs, ht⟩ := h
      exact ((ev_add ..).mp g).trans (congrArg₂ (· + ·) ((ih ..).mp hs) ((ev_scalar ..).mp ht))
    · intro h
      refine ⟨Fin.append (m := 1) (n := 1) (fun _ => dotProduct (v ∘ Fin.castSucc) u)
        (fun _ => v (Fin.last m) * w 0), ?_, (ev_add ..).mpr h⟩
      rw [sem, mem_tensor]
      exact ⟨(ih ..).mpr rfl, (ev_scalar ..).mpr rfl⟩

/-- Construct a circuit for a matrix by adjoining one output row at a time. -/
def ofMatrix : {n : ℕ} → Matrix (Fin n) (Fin m) K → Circuit K m n
  | 0, _ => drop m
  | n + 1, A => (fork m).seq ((ofMatrix (A.submatrix Fin.castSucc id)).par (row (A (Fin.last n))))

theorem ofMatrix_correct (A : Matrix (Fin n) (Fin m) K) :
    sem (ofMatrix A).diagram = SignalFlowGraphs.ofMatrix A := by
  apply extRel
  intro x y
  induction n with
  | zero =>
    rw [ofMatrix, drop_eq]
    exact iff_of_true (sem_drops ..) (Subsingleton.elim ..)
  | succ n ih =>
    obtain ⟨u, v, rfl⟩ := split (m := n) (n := 1) y
    change (_, _) ∈ sem ((diagram (fork m)).seq (Diagram.par _ _)) ↔ _
    rw [ev_seq]
    simp only [ev_fork, exists_eq_left]
    rw [sem, mem_tensor, ih, mem_ofMatrix, ev_row, mem_ofMatrix]
    constructor
    · rintro ⟨rfl, h⟩
      funext i
      cases i using Fin.addCases with
      | left i => exact Fin.append_left _ _ i
      | right i => exact Subsingleton.elim i 0 ▸ (Fin.append_right _ _ 0).trans h
    · intro h
      exact ⟨funext fun i => (Fin.append_left u v i).symm.trans (congrFun h (Fin.castAdd 1 i)),
        (Fin.append_right u v 0).symm.trans (congrFun h (Fin.natAdd n 0))⟩

/-- Expand every matrix label into an ordinary generator circuit. -/
def expand : {m n : ℕ} → Diagram K m n → Circuit K m n
  | _, _, .map f => ofMatrix (LinearMap.toMatrix' f)
  | _, _, .seq f g => (expand f).seq (expand g)
  | _, _, .par f g => (expand f).par (expand g)
  | _, _, .rev f => (expand f).rev

theorem expand_correct (f : Diagram K m n) : Deriv (expand f).diagram f := by
  induction f with
  | map f =>
    apply (complete _ _).mp
    rw [expand, ofMatrix_correct]
    ext ⟨x, y⟩
    rw [mem_ofMatrix, LinearMap.toMatrix'_mulVec, graph_mem]
  | seq _ _ h j => exact .seq h j
  | par _ _ h j => exact .par h j
  | rev _ h => exact .rev h

/-- Equality of ordinary generator circuits in the matrix presentation. -/
theorem presented_eq (f g : Circuit K m n) :
    (Quotient.mk (presentedSetoid K m n) f.diagram : IH K m n) = Quotient.mk _ g.diagram ↔
      sem f.diagram = sem g.diagram :=
  Quotient.eq.trans (complete _ _).symm

/-- Every relation has an expression using only the one-wire algebraic
generators and structural wiring. -/
theorem expressive (R : LinRel K m n) : ∃ f : Circuit K m n, sem f.diagram = R :=
  ⟨expand (subspaceSpan R), (sound (expand_correct _)).trans (sem_subspaceSpan R)⟩

/-- An ordinary circuit for the quotient projection, with one output per
dimension of the cokernel. -/
def cokernel (f : Circuit K m n) : Circuit K n (Module.finrank K (_ ⧸ imageSpace f.diagram)) :=
  ofMatrix (LinearMap.toMatrix' (cokernelMap f.diagram))

theorem cokernel_kernel (f : Circuit K m n) :
    Deriv (kernel (cokernel f).diagram).rev (image f.diagram) := by
  apply (complete _ _).mp
  apply extRel
  intro e y
  have he : e = 0 := Subsingleton.elim ..
  subst e
  rw [ev_rev, mem_kernel, cokernel, ofMatrix_correct, mem_ofMatrix, LinearMap.toMatrix'_mulVec,
    mem_image, ← mem_cokernel_kernel, LinearMap.mem_ker]
  exact eq_comm

end Circuit

end
end FormalChem.Composition.GraphicalLinearAlgebra
