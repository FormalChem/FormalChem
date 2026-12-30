module

public import Chemlib.Composition.SignalFlowGraphs
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.Free

/-! # Matrix diagrams, linear relations and their kernels and cokernels

## Physical Scope
- Quantities use the units and types declared by this module.
- Positivity and regularity hypotheses mark its admissible regime.
- Equations follow the stated coordinates and constitutive conventions.
- Results cover the finite or asymptotic regime in their hypotheses.
- Behavior outside those hypotheses is not inferred by these results.
-/

@[expose] public section

namespace FormalChem.Composition.GraphicalLinearAlgebra

noncomputable section

open Chemlib.Composition
open SignalFlowGraphs
open scoped Matrix

variable {K : Type*} [Field K] {a b c d m n p q : ℕ}

/-- Relations and their PROP structure are inherited from signal flow graphs. -/
abbrev LinRel (K : Type*) [Field K] (m n : ℕ) := SignalFlowGraphs.LinRel K m n
/-- Number of coordinates at a boundary. -/
abbrev Arity (K : Type*) := SignalFlowGraphs.Arity K

/-- Linear maps between the indicated signal spaces. -/
abbrev Hom (K : Type*) [Field K] (m n : ℕ) := Signal K m →ₗ[K] Signal K n

/-- Reverse a linear relation by exchanging its two boundaries. -/
def converse (R : LinRel K m n) : LinRel K n m :=
  R.comap (LinearEquiv.prodComm K _ _).toLinearMap

/-- Matrix syntax for the two copies of the Hopf PROP. -/
inductive Diagram (K : Type*) [Field K] : ℕ → ℕ → Type _ where
  | map {m n : ℕ} (f : Hom K m n) : Diagram K m n
  | rev {m n : ℕ} : Diagram K m n → Diagram K n m
  | seq {m n p : ℕ} : Diagram K m n → Diagram K n p → Diagram K m p
  | par {m n p q : ℕ} : Diagram K m n → Diagram K p q → Diagram K (m + p) (n + q)

namespace Diagram

/-- Diagram for the graph of a matrix. -/
def matrix (A : Matrix (Fin n) (Fin m) K) : Diagram K m n := .map A.mulVecLin

/-- Identity wiring. -/
def wire (m : ℕ) : Diagram K m m := .map LinearMap.id
/-- Addition of two signals. -/
def add : Diagram K 2 1 := matrix (Matrix.of fun _ _ => 1)
/-- Duplication of one signal. -/
def copy : Diagram K 1 2 := matrix (Matrix.of fun _ _ => 1)
/-- Zero-valued source. -/
def zero : Diagram K 0 1 := matrix 0
/-- Discard a signal. -/
def discard : Diagram K 1 0 := matrix 0
/-- Multiplication by a scalar. -/
def scalar (k : K) : Diagram K 1 1 := matrix (Matrix.of fun _ _ => k)
/-- Additive inversion. -/
def antipode : Diagram K 1 1 := scalar (-1)
/-- Relation presented by a common source. -/
def span (f : Hom K p m) (g : Hom K p n) : Diagram K m n := (Diagram.map f).rev.seq (Diagram.map g)
/-- Relation presented by a common target. -/
def cospan (f : Hom K m p) (g : Hom K n p) : Diagram K m n :=
    (Diagram.map f).seq (Diagram.map g).rev

end Diagram
open Diagram

/-- Compositional denotation in the symmetric monoidal PROP of finite linear relations. -/
def sem : {m n : ℕ} → Diagram K m n → LinRel K m n
  | _, _, .map f => f.graph
  | _, _, .rev f => converse (sem f)
  | _, _, .seq f g => comp (sem f) (sem g)
  | _, _, .par f g => tensor (sem f) (sem g)

/-- Matrix diagrams distinguish distinct matrices. -/
theorem matrix_faithful (A B : Matrix (Fin n) (Fin m) K) :
    sem (matrix A) = sem (matrix B) ↔ A = B :=
  by
    have he (M : Matrix (Fin n) (Fin m) K) : sem (matrix M) = ofMatrix M := by
      ext ⟨x, y⟩
      rw [mem_ofMatrix]
      rfl
    rw [he, he, ofMatrix_injective.eq_iff]

/-- Membership criterion for a span. -/
@[simp] theorem mem_span (f : Hom K p m) (g : Hom K p n) (x : Signal K m) (y : Signal K n) :
    (x, y) ∈ sem (span f g) ↔ ∃ t, x = f t ∧ y = g t := by
  rw [span, sem, mem_comp]
  rfl

/-- Membership criterion for a cospan. -/
@[simp] theorem mem_cospan (f : Hom K m p) (g : Hom K n p) (x : Signal K m) (y : Signal K n) :
    (x, y) ∈ sem (cospan f g) ↔ f x = g y := by
  rw [cospan, sem, mem_comp]
  change (∃ t, t = f x ∧ t = g y) ↔ _
  simp

/-- Pullback carrier of two matrix legs. -/
def fiber (f : Hom K m p) (g : Hom K n p) : LinRel K m n :=
  LinearMap.ker ((f.comp (LinearMap.fst K _ _)) - (g.comp (LinearMap.snd K _ _)))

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
structure PullbackSquare (l : Hom K q m) (r : Hom K q n) (f : Hom K m p)
    (g : Hom K n p) : Prop where
  comm : f.comp l = g.comp r
  universal : ∀ {s} (u : Hom K s m) (v : Hom K s n), f.comp u = g.comp v →
    ∃! t : Hom K s q, l.comp t = u ∧ r.comp t = v

/-- A pushout square in the same category. -/
structure PushoutSquare (l : Hom K q m) (r : Hom K q n) (f : Hom K m p) (g : Hom K n p) : Prop where
  comm : f.comp l = g.comp r
  universal : ∀ {s} (u : Hom K m s) (v : Hom K n s), u.comp l = v.comp r →
    ∃! t : Hom K p s, t.comp f = u ∧ t.comp g = v

private theorem conv_mem (R : LinRel K m n) (x : Signal K m) (y : Signal K n) :
    (y, x) ∈ converse R ↔ (x, y) ∈ R := Iff.rfl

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
    obtain ⟨a, b, rfl⟩ : ∃ a b, x = Fin.append (m := n) (n := 1) a b :=
      ⟨_, _, Fin.append_castAdd_natAdd.symm⟩
    rw [show e = Fin.append (0 : Signal K 0) (0 : Signal K 0) from Subsingleton.elim ..,
      zeros, sem, mem_tensor]
    rw [← Subsingleton.elim e (0 : Signal K 0), ih, Diagram.zero, matrix, sem,
      LinearMap.mem_graph_iff, Matrix.mulVecLin_apply, Matrix.zero_mulVec]
    constructor
    · rintro ⟨rfl, rfl⟩
      funext i
      exact Fin.addCases (fun j => by simp) (fun j => by simp) i
    · intro h
      exact ⟨funext fun i => by simpa using congrFun h (Fin.castAdd 1 i),
        funext fun i => by simpa using congrFun h (Fin.natAdd n i)⟩

private theorem sem_drops (n : ℕ) (x : Signal K n) (e : Signal K 0) :
    (x, e) ∈ sem (drops n) := by
  induction n with
  | zero => exact Subsingleton.elim ..
  | succ n ih =>
    obtain ⟨a, b, rfl⟩ : ∃ a b, x = Fin.append (m := n) (n := 1) a b :=
      ⟨_, _, Fin.append_castAdd_natAdd.symm⟩
    rw [show e = Fin.append e e from Subsingleton.elim .., drops, sem, mem_tensor]
    exact ⟨ih a, Subsingleton.elim ..⟩

/-- Inputs related to zero. -/
def kernel (f : Diagram K m n) : Diagram K m 0 := f.seq (zeros n).rev
/-- Outputs related to some input. -/
def image (f : Diagram K m n) : Diagram K 0 n := (drops m).rev.seq f
/-- Outputs related to zero input. -/
def indeterminacy (f : Diagram K m n) : Diagram K 0 n := (zeros m).seq f

/-- Characterization of kernel membership. -/
theorem mem_kernel (f : Diagram K m n) (x : Signal K m) :
    (x, 0) ∈ sem (kernel f) ↔ (x, 0) ∈ sem f := by
  simp [kernel, sem, mem_comp, conv_mem, sem_zeros]

/-- Characterization of image membership. -/
theorem mem_image (f : Diagram K m n) (y : Signal K n) :
    (0, y) ∈ sem (image f) ↔ ∃ x, (x, y) ∈ sem f := by
  simp [image, sem, mem_comp, conv_mem, sem_drops]

/-- Characterization of indeterminate outputs. -/
theorem mem_indeterminacy (f : Diagram K m n) (y : Signal K n) :
    (0, y) ∈ sem (indeterminacy f) ↔ (0, y) ∈ sem f := by
  simp [indeterminacy, sem, mem_comp, sem_zeros]

/-- Image subspace used for the quotient. -/
def imageSpace (f : Diagram K m n) : Submodule K (Signal K n) :=
  (sem (image f)).comap (LinearMap.inr K _ _)

/-- The vector-space cokernel is the quotient of the output bank by the
image. Its coordinates give a matrix diagram with exactly this kernel. -/
def cokernelMap (f : Diagram K m n) : Hom K n (Module.finrank K (_ ⧸ imageSpace f)) :=
  (Module.finBasis K (_ ⧸ imageSpace f)).equivFun.toLinearMap.comp (imageSpace f).mkQ

/-- The cokernel projection is surjective. -/
theorem cokernel_surjective (f : Diagram K m n) : Function.Surjective (cokernelMap f) :=
  (Module.finBasis K _).equivFun.surjective.comp (imageSpace f).mkQ_surjective

/-- Membership in the kernel of the cokernel. -/
theorem mem_cokernel_kernel (f : Diagram K m n) (y : Signal K n) :
    y ∈ LinearMap.ker (cokernelMap f) ↔ ∃ x, (x, y) ∈ sem f := by
  change (Module.finBasis K (_ ⧸ imageSpace f)).equivFun ((imageSpace f).mkQ y) = 0 ↔ _
  rw [map_eq_zero_iff _ (Module.finBasis K _).equivFun.injective, Submodule.mkQ_apply,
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
  let u := ((imageSpace f).liftQ g vanishes).comp (Module.finBasis K _).equivFun.symm.toLinearMap
  have hu : u.comp (cokernelMap f) = g := by
    apply LinearMap.ext
    intro y
    change (imageSpace f).liftQ g vanishes ((Module.finBasis K _).equivFun.symm
      ((Module.finBasis K _).equivFun ((imageSpace f).mkQ y))) = g y
    rw [LinearEquiv.symm_apply_apply]
    rfl
  refine ⟨u, hu, fun v hv => LinearMap.ext fun z => ?_⟩
  obtain ⟨y, rfl⟩ := cokernel_surjective f z
  exact LinearMap.congr_fun (hv.trans hu.symm) y

/-- Kernel of a matrix diagram. -/
theorem matrix_kernel (A : Matrix (Fin n) (Fin m) K) (x : Signal K m) :
    (x, 0) ∈ sem (kernel (matrix A)) ↔ x ∈ LinearMap.ker A.mulVecLin := by
  rw [mem_kernel]
  exact eq_comm

/-- Image of a matrix diagram. -/
theorem matrix_image (A : Matrix (Fin n) (Fin m) K) (y : Signal K n) :
    (0, y) ∈ sem (image (matrix A)) ↔ y ∈ LinearMap.range A.mulVecLin := by
  rw [mem_image]
  exact exists_congr fun _ => eq_comm

end
end FormalChem.Composition.GraphicalLinearAlgebra
