import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Basic.Real.Basic
import Mathlib.Logic.Function.Iterate

/-!
Rooted-tree response formulas of Fancher and Horowitz (arXiv:2607.12096v1).
Rates are indexed by source and then destination.
-/

open scoped BigOperators

namespace FancherHorowitz

/-- An arborescence whose edges point toward the root. The root's parent
is a fixed point of the parent map and does not represent an edge. -/
@[ext]
structure RootedTree {N : ℕ} (G : Fin N → Fin N → Prop) (r : Fin N) where
  parent : Fin N → Fin N
  root_fixed : parent r = r
  valid_edge : ∀ v, v ≠ r → G v (parent v)
  reaches_root : ∀ v, (parent^[N]) v = r

variable {N : ℕ} {G : Fin N → Fin N → Prop} {r : Fin N}

namespace RootedTree

instance : DecidableEq (RootedTree G r) := fun T S =>
  decidable_of_iff (T.parent = S.parent) ⟨RootedTree.ext, congrArg RootedTree.parent⟩

private def parentEquiv :
    RootedTree G r ≃
      {p : Fin N → Fin N // p r = r ∧ (∀ v, v ≠ r → G v (p v)) ∧
        (∀ v, (p^[N]) v = r)} where
  toFun T := ⟨T.parent, T.root_fixed, T.valid_edge, T.reaches_root⟩
  invFun p := ⟨p, p.property.1, p.property.2.1, p.property.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance [DecidableRel G] : Fintype (RootedTree G r) :=
  Fintype.ofEquiv _ parentEquiv.symm

def usesEdge (T : RootedTree G r) (e : Fin N × Fin N) : Bool :=
  decide (e.1 ≠ r ∧ T.parent e.1 = e.2)

@[simp] theorem usesEdge_root (T : RootedTree G r) (v : Fin N) :
    T.usesEdge (r, v) = false := by simp [usesEdge]

end RootedTree

abbrev TreeFamily (G : Fin N → Fin N → Prop) := ∀ r, RootedTree G r

instance [DecidableRel G] : Fintype (TreeFamily G) :=
  inferInstanceAs (Fintype (∀ r, RootedTree G r))

def edgeMultiset (σ : TreeFamily G) (e : Fin N × Fin N) : ℕ :=
  (Finset.univ.filter fun r => (σ r).usesEdge e).card

def IsUniquelyConstructable (G : Fin N → Fin N → Prop) (α : TreeFamily G) : Prop :=
  ∀ σ : TreeFamily G, edgeMultiset σ = edgeMultiset α → σ = α

noncomputable section

def treeWeight (W : Fin N → Fin N → ℝ) (T : RootedTree G r) : ℝ :=
  ∏ v ∈ Finset.univ.erase r, W v (T.parent v)

variable (G) [DecidableRel G]

def treeSum (W : Fin N → Fin N → ℝ) (r : Fin N) : ℝ :=
  ∑ T : RootedTree G r, treeWeight W T

def steadyState (W : Fin N → Fin N → ℝ) (r : Fin N) : ℝ :=
  treeSum G W r / ∑ k, treeSum G W k

def P_mat (W : Fin N → Fin N → ℝ) (r : Fin N) (e : Fin N × Fin N) : ℝ :=
  (∑ T : RootedTree G r, if T.usesEdge e then treeWeight W T else 0) / treeSum G W r

variable {G}

def M_mat (σ : TreeFamily G) (r : Fin N) (e : Fin N × Fin N) : ℝ :=
  if (σ r).usesEdge e then 1 else 0

def G_factor (d : Fin N × Fin N → ℝ) (σ : TreeFamily G) (r : Fin N) : ℝ :=
  ∑ e, M_mat σ r e * d e

variable (G)

def F_vec (W : Fin N → Fin N → ℝ) (d : Fin N × Fin N → ℝ) (r : Fin N) : ℝ :=
  ∑ e, P_mat G W r e * d e

/-- The centered log response in Eq. (5). -/
def logResponse (W : Fin N → Fin N → ℝ) (d : Fin N × Fin N → ℝ) (r : Fin N) : ℝ :=
  F_vec G W d r - ∑ k, steadyState G W k * F_vec G W d k

/-- Convex weights supported on the uniquely constructable families. -/
def UniqueWeights (θ : TreeFamily G → ℝ) : Prop :=
  (∀ σ, 0 ≤ θ σ) ∧ (∀ σ, ¬ IsUniquelyConstructable G σ → θ σ = 0) ∧ (∑ σ, θ σ = 1)

/-- The tree-edge marginals lie in the hull of the unique-family incidence matrices. -/
def ConjectureA (W : Fin N → Fin N → ℝ) : Prop :=
  ∃ θ : TreeFamily G → ℝ, UniqueWeights G θ ∧
    ∀ r e, P_mat G W r e = ∑ σ, θ σ * M_mat σ r e

/-- Equation (6) with one choice of weights for every perturbation. -/
def ConjectureB (W : Fin N → Fin N → ℝ) : Prop :=
  ∃ θ : TreeFamily G → ℝ, UniqueWeights G θ ∧
    ∀ d r, logResponse G W d r =
      ∑ σ, θ σ * (G_factor d σ r - ∑ k, steadyState G W k * G_factor d σ k)

/-- Equation (6) for a fixed perturbation. -/
def ConjectureC (W : Fin N → Fin N → ℝ) (d : Fin N × Fin N → ℝ) : Prop :=
  ∃ θ : TreeFamily G → ℝ, UniqueWeights G θ ∧
    ∀ r, logResponse G W d r =
      ∑ σ, θ σ * (G_factor d σ r - ∑ k, steadyState G W k * G_factor d σ k)

/-- Covariance with respect to a normalized weight vector `π`. -/
def covariance (π Q H : Fin N → ℝ) : ℝ :=
  ∑ r, π r * Q r * (H r - ∑ k, π k * H k)

end

end FancherHorowitz
