module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Chemlib.Foundations.JensenConvexity
public import Chemlib.Foundations.Farkas
public import Mathlib.Analysis.Calculus.Deriv.AffineMap
public import Mathlib.Analysis.Convex.Continuous
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Data.EReal.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Affine constraints and Lagrangian duality

The first entry of a homogeneous coordinate vector is the constant coordinate.
Each constraint specifies a slack, required to be nonnegative or zero.
For a globally convex real-valued objective (`ConvexOn ℝ univ P.objective`),
separation of the strict epigraph from a feasible level gives an affine
minorant, and homogeneous Farkas certificates express this minorant using the
constraint slacks, including when the primal infimum is not attained.

## KKTDualityModel

1. `Program` stores an objective, affine rows and equality indices. `KKT` requires primal and
   dual feasibility, complementary slackness and stationarity. `KKTDualityModel` requires a
   globally convex differentiable objective and Slater feasibility.
2. The finite program represents constraints exactly by affine equalities and inequalities.
3. No physical scale or dimensionless cutoff enters. Slater requires strict slack on inequality
   rows while respecting equalities.
4. With a nonconvex objective a stationary feasible point can fail to minimize the objective.
5. `feasible_convex` follows from the constraint rows alone, independently of the objective.

## Physical Scope
- Quantities use the units and types declared by this module.
- Positivity and regularity hypotheses mark its admissible regime.
- Equations follow the stated coordinates and constitutive conventions.
- Results cover the finite or asymptotic regime in their hypotheses.
- Behavior outside those hypotheses is not inferred by these results.
-/

@[expose] public section

namespace FormalChem.Foundations.KKTDuality

noncomputable section
open Set Matrix
open scoped BigOperators

/-- Real coordinate vectors of length `n`. -/
abbrev Vec (n : Nat) := Fin n → ℝ

/-- Objective and affine constraint data for a finite optimization problem. -/
structure Program (n m : Nat) where
  /-- Function to minimize. -/
  objective : Vec n → ℝ
  /-- Affine constraint coefficients with the constant column first. -/
  rows : Matrix (Fin m) (Fin (n + 1)) ℝ
  /-- Indices of constraints imposed as equalities. -/
  equalities : Set (Fin m)

variable {n m : Nat} (P : Program n m)

/-- Affine slack of constraint `i` at a candidate point. -/
def slack (x : Vec n) (i : Fin m) : ℝ := P.rows i ⬝ᵥ vecCons 1 x

/-- Nonnegative slacks with zero slack on equality constraints. -/
def Feasible (x : Vec n) : Prop :=
  (∀ i, 0 ≤ slack P x i) ∧ ∀ i ∈ P.equalities, slack P x i = 0

/-- Existence of a feasible point strict on all inequality constraints. -/
def Slater : Prop := ∃ x, Feasible P x ∧ ∀ i ∉ P.equalities, 0 < slack P x i

/-- Nonnegative multipliers on the inequality constraints. -/
def DualFeasible (w : Vec m) : Prop := ∀ i ∉ P.equalities, 0 ≤ w i

/-- Objective minus the multiplier-weighted sum of slacks. -/
def lagrangian (w : Vec m) (x : Vec n) : ℝ :=
  P.objective x - ∑ i, w i * slack P x i

/-- Infimum of the Lagrangian over primal points. -/
def dualFunction (w : Vec m) : EReal := ⨅ x, (lagrangian P w x : EReal)

/-- Infimum of the objective over feasible points. -/
def primalValue : EReal := ⨅ x : {x // Feasible P x}, (P.objective x : EReal)

/-- Supremum of the dual function over feasible multipliers. -/
def dualValue : EReal := ⨆ w : {w // DualFeasible P w}, dualFunction P w

/-- A feasible point minimizing the objective. -/
def Optimal (x : Vec n) : Prop := Feasible P x ∧ ∀ y, Feasible P y → P.objective x ≤ P.objective y

/-- Stationarity uses the actual Frechet derivative of the Lagrangian. -/
structure KKT (x : Vec n) (w : Vec m) : Prop where
  primal : Feasible P x
  dual : DualFeasible P w
  complementary : ∀ i, w i * slack P x i = 0
  stationary : HasFDerivAt (𝕜 := ℝ) (lagrangian P w) 0 x

private theorem slack_mix (x y : Vec n) (a b : ℝ) (hab : a + b = 1) (i : Fin m) :
    slack P (a • x + b • y) i = a * slack P x i + b * slack P y i := by
  simp [slack, dotProduct_add, dotProduct_smul, smul_eq_mul]
  linear_combination -vecHead (P.rows i) * hab

/-- The feasible set is convex. -/
theorem feasible_convex : Convex ℝ {x | Feasible P x} := by
  intro x hx y hy a b ha hb hab
  exact ⟨fun i => (slack_mix P x y a b hab i) ▸
    add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i)),
    fun i hi => by rw [slack_mix P x y a b hab, hx.2 i hi, hy.2 i hi]; ring⟩

/-- A convex objective gives a convex Lagrangian for fixed multipliers. -/
theorem lagrangian_convex (hf : ConvexOn ℝ univ P.objective) (w : Vec m) :
    ConvexOn ℝ univ (lagrangian P w) := by
  refine ⟨convex_univ, ?_⟩
  intro x hx y hy a b ha hb hab
  have h := hf.2 hx hy ha hb hab
  simp only [smul_eq_mul, lagrangian, slack_mix P x y a b hab] at *
  simp_rw [mul_add, mul_left_comm (w _) a, mul_left_comm (w _) b,
    Finset.sum_add_distrib, ← Finset.mul_sum]
  linarith

private theorem term_nonneg {x : Vec n} {w : Vec m} (hx : Feasible P x)
    (hw : DualFeasible P w) (i : Fin m) : 0 ≤ w i * slack P x i := by
  by_cases he : i ∈ P.equalities
  · simp [hx.2 i he]
  · exact mul_nonneg (hw i he) (hx.1 i)

/-- Feasible primal and dual points bound the Lagrangian by the objective. -/
theorem lagrangian_le_objective {x : Vec n} {w : Vec m} (hx : Feasible P x)
    (hw : DualFeasible P w) : lagrangian P w x ≤ P.objective x :=
  sub_le_self _ (Finset.sum_nonneg fun i _ => term_nonneg P hx hw i)

/-- Every feasible dual value bounds every feasible objective from below. -/
theorem weak_duality {x : Vec n} {w : Vec m} (hx : Feasible P x) (hw : DualFeasible P w) :
    dualFunction P w ≤ (P.objective x : EReal) :=
  (iInf_le _ x).trans (EReal.coe_le_coe_iff.mpr (lagrangian_le_objective P hx hw))

/-- The dual optimum is bounded above by the primal optimum. -/
theorem weak_duality_values : dualValue P ≤ primalValue P := by
  exact iSup_le fun w => le_iInf fun x => weak_duality P x.property w.property

private theorem conic_certificate {d : Nat} {I : Type*} [Fintype I]
    (rows : Matrix I (Fin d) ℝ) (v : Vec d)
    (h : ∀ z, (∀ i, 0 ≤ rows i ⬝ᵥ z) → 0 ≤ v ⬝ᵥ z) :
    ∃ w : I → ℝ, (∀ i, 0 ≤ w i) ∧ ∀ z, v ⬝ᵥ z = ∑ i, w i * (rows i ⬝ᵥ z) := by
  obtain ⟨w, hw, hv⟩ := (Chemlib.Foundations.Farkas.farkas_eq rowsᵀ v).2 (fun z hz => by
    rw [dotProduct_comm]
    exact h z (by simpa [mulVec] using hz))
  refine ⟨w, hw, fun z => ?_⟩
  rw [← hv, mulVec_transpose, ← dotProduct_mulVec]
  rfl

/-- Homogenize a valid affine inequality, including the recession directions
at height zero, then eliminate the negative copies of equality rows. -/
private theorem affine_certificate (v : Vec (n + 1)) {x₀ : Vec n} (hx₀ : Feasible P x₀)
    (h : ∀ x, Feasible P x → 0 ≤ v ⬝ᵥ vecCons 1 x) :
    ∃ w, DualFeasible P w ∧ ∀ x, (∑ i, w i * slack P x i) ≤ v ⬝ᵥ vecCons 1 x := by
  classical
  let extra (i : Fin m) := if i ∈ P.equalities then -P.rows i else 0
  let rows : Matrix ((Fin m ⊕ Fin m) ⊕ Unit) (Fin (n + 1)) ℝ :=
    Sum.elim (Sum.elim P.rows extra) (fun _ => vecCons 1 0)
  have positive (z : Vec (n + 1)) (ht : 0 < vecHead z) (hz : ∀ i, 0 ≤ rows i ⬝ᵥ z) :
      0 ≤ v ⬝ᵥ z := by
    let x := (vecHead z)⁻¹ • vecTail z
    have he : vecHead z • vecCons 1 x = z := by
      ext j
      refine Fin.cases (by simp [vecHead]) (fun k => ?_) j
      change z 0 * ((z 0)⁻¹ * z k.succ) = z k.succ
      change 0 < z 0 at ht
      rw [← mul_assoc, mul_inv_cancel₀ ht.ne', one_mul]
    have scale (a : Vec (n + 1)) : a ⬝ᵥ z = vecHead z * (a ⬝ᵥ vecCons 1 x) := by
      conv_lhs => rw [← he, dotProduct_smul, smul_eq_mul]
    apply (scale v).symm ▸ mul_nonneg ht.le
    apply h
    constructor
    · intro i
      have hp := hz (.inl (.inl i))
      change 0 ≤ P.rows i ⬝ᵥ z at hp
      rw [scale] at hp
      exact nonneg_of_mul_nonneg_right hp ht
    · intro i hi
      have hn := hz (.inl (.inr i))
      change 0 ≤ extra i ⬝ᵥ z at hn
      simp only [hi, ↓reduceIte, neg_dotProduct, Left.nonneg_neg_iff, extra] at hn
      have hp := hz (.inl (.inl i))
      change 0 ≤ P.rows i ⬝ᵥ z at hp
      have := (scale (P.rows i)).symm.trans (le_antisymm hn hp)
      exact (mul_eq_zero.mp this).resolve_left ht.ne'
  let z₀ := vecCons 1 x₀
  have h₀ (i) : 0 ≤ rows i ⬝ᵥ z₀ := by
    rcases i with (i | i) | u
    · exact hx₀.1 i
    · change 0 ≤ extra i ⬝ᵥ z₀
      by_cases hi : i ∈ P.equalities
      · simp only [extra, ite_eq_left hi, neg_dotProduct, Left.nonneg_neg_iff]
        exact (hx₀.2 i hi).le
      · simp [extra, hi]
    · simp [rows, z₀]
  obtain ⟨u, hu, repr⟩ := conic_certificate rows v (by
    intro z hz
    have ht : 0 ≤ vecHead z := by simpa [rows] using hz (.inr ())
    have perturb (s : ℝ) (hs : 0 < s) : 0 ≤ v ⬝ᵥ z + s * (v ⬝ᵥ z₀) := by
      rw [← smul_eq_mul, ← dotProduct_smul, ← dotProduct_add]
      apply positive
      · change 0 < z 0 + s * 1
        change 0 ≤ z 0 at ht
        linarith
      · intro i
        rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
        exact add_nonneg (hz i) (mul_nonneg hs.le (h₀ i))
    have hc : Continuous (fun s : ℝ => v ⬝ᵥ z + s * (v ⬝ᵥ z₀)) := by fun_prop
    simpa using (isClosed_Ici.mem_of_tendsto (hc.continuousWithinAt (x := 0) (s := Ioi 0))
      (Filter.eventually_of_mem self_mem_nhdsWithin perturb)))
  let w (i : Fin m) := u (.inl (.inl i)) - if i ∈ P.equalities then u (.inl (.inr i)) else 0
  refine ⟨w, fun i hi => by simpa [w, hi] using hu (.inl (.inl i)), fun x => ?_⟩
  have hr := repr (vecCons 1 x)
  simp only [Fintype.sum_sum_type, rows, Sum.elim_inl, Sum.elim_inr,
    Fintype.sum_unique, cons_dotProduct_cons, zero_dotProduct, add_zero, mul_one] at hr
  rw [hr, ← Finset.sum_add_distrib]
  refine (le_of_eq (Finset.sum_congr rfl fun i _ => ?_)).trans
    (le_add_of_nonneg_right (hu (.inr ())))
  change w i * slack P x i = u (.inl (.inl i)) * slack P x i +
    u (.inl (.inr i)) * (extra i ⬝ᵥ vecCons 1 x)
  by_cases hi : i ∈ P.equalities <;> simp only [w, extra, hi, ite_true, ite_false,
    neg_dotProduct, zero_dotProduct, slack] <;> ring

private theorem affine_minorant (hf : ConvexOn ℝ univ P.objective) {x₀ : Vec n}
    (hx₀ : Feasible P x₀) (p : ℝ) (hp : ∀ x, Feasible P x → p ≤ P.objective x) :
    ∃ v : Vec (n + 1), (∀ x, Feasible P x → 0 ≤ v ⬝ᵥ vecCons 1 x) ∧
      ∀ x, v ⬝ᵥ vecCons 1 x ≤ P.objective x - p := by
  let S : Set (Vec n × ℝ) := {z | P.objective z.1 < z.2}
  let T : Set (Vec n × ℝ) := {x | Feasible P x} ×ˢ {p}
  have hS : Convex ℝ S := by simpa [S] using hf.convex_strict_epigraph
  have hopen : IsOpen S := isOpen_lt
    ((continuousOn_univ.mp (hf.continuousOn isOpen_univ)).comp continuous_fst) continuous_snd
  obtain ⟨l, c, hs, ht⟩ := geometric_hahn_banach_open hS hopen
    ((feasible_convex P).prod (convex_singleton p)) (t := T)
    (Set.disjoint_left.mpr fun z hz h => (hp z.1 h.1).not_gt (h.2 ▸ hz))
  let q := -l (0, 1)
  have split (x : Vec n) (t : ℝ) : l (x, t) = l (x, 0) - t * q := by
    have he : (x, t) = (x, 0) + t • (0, (1 : ℝ)) := by simp
    rw [he, map_add, map_smul]
    simp [q]
  have high (x : Vec n) (t : ℝ) (he : P.objective x < t) : l (x, 0) - t * q < c :=
    split x t ▸ hs (x, t) he
  have low (x : Vec n) (hx : Feasible P x) : c ≤ l (x, 0) - p * q :=
    split x p ▸ ht (x, p) ⟨hx, rfl⟩
  have hq : 0 < q := by
    have h₁ := high x₀ (P.objective x₀ + 1) (by linarith)
    have h₂ := low x₀ hx₀
    by_contra! hn
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hp x₀ hx₀)) hn]
  have upper (x : Vec n) : l (x, 0) - P.objective x * q ≤ c := by
    by_contra! bad
    have h := high x ((l (x, 0) - c) / q) ((lt_div_iff₀ hq).2 (by linarith))
    rw [div_mul_cancel₀ _ hq.ne'] at h
    linarith
  let a (j : Fin n) := l (Pi.single j 1, 0)
  have coordinate (x : Vec n) : a ⬝ᵥ x = l (x, 0) := by
    have he : (∑ j, x j • (Pi.single j (1 : ℝ), (0 : ℝ))) = (x, 0) := by
      apply Prod.ext
      · ext i
        change (AddMonoidHom.fst (Vec n) ℝ (∑ j, x j • (Pi.single j 1, 0))) i = x i
        rw [map_sum]
        simp [Finset.sum_apply, Pi.single_apply]
      · change AddMonoidHom.snd (Vec n) ℝ (∑ j, x j • (Pi.single j 1, 0)) = 0
        rw [map_sum]
        simp
    rw [← he, map_sum]
    simp only [map_smul, smul_eq_mul, a, dotProduct, mul_comm]
  let v := vecCons (-c / q - p) (q⁻¹ • a)
  have eval (x : Vec n) : v ⬝ᵥ vecCons 1 x = (l (x, 0) - c) / q - p := by
    simp only [v, cons_dotProduct_cons, mul_one, smul_dotProduct, smul_eq_mul, coordinate]
    ring
  refine ⟨v, fun x hx => ?_, fun x => ?_⟩
  · rw [eval, sub_nonneg, le_div_iff₀ hq]
    linarith [low x hx]
  · rw [eval, sub_le_sub_iff_right, div_le_iff₀ hq]
    linarith [upper x]

/-- For a globally convex real-valued objective (`ConvexOn ℝ univ P.objective`), every finite
lower bound on a nonempty affine feasible set has a multiplier certificate valid on the entire
ambient space. -/
theorem lower_bound_multipliers (hf : ConvexOn ℝ univ P.objective) {x₀ : Vec n}
    (hx₀ : Feasible P x₀) (p : ℝ) (hp : ∀ x, Feasible P x → p ≤ P.objective x) :
    ∃ w, DualFeasible P w ∧ ∀ x, p ≤ lagrangian P w x := by
  obtain ⟨v, hv, hminor⟩ := affine_minorant P hf hx₀ p hp
  obtain ⟨w, hw, hrepr⟩ := affine_certificate P v hx₀ hv
  exact ⟨w, hw, fun x => by unfold lagrangian; linarith [hrepr x, hminor x]⟩

/-- For a globally convex real-valued objective (`ConvexOn ℝ univ P.objective`) with affine
constraints, feasibility already suffices for zero duality gap (both when the primal infimum is
`-∞` and when it is finite). At a finite primal value the displayed multiplier attains the dual
maximum. -/
theorem dual_attainment (hf : ConvexOn ℝ univ P.objective) {x₀ : Vec n} (hx₀ : Feasible P x₀) :
    ∃ w, DualFeasible P w ∧ dualFunction P w = primalValue P := by
  have bound (w : Vec m) (hw : DualFeasible P w) : dualFunction P w ≤ primalValue P :=
    le_iInf fun x => weak_duality P x.property hw
  by_cases hb : primalValue P = ⊥
  · have hw : DualFeasible P 0 := fun _ _ => le_rfl
    exact ⟨0, hw, le_antisymm (bound 0 hw) (hb ▸ bot_le)⟩
  have point (x : Vec n) (hx : Feasible P x) : primalValue P ≤ (P.objective x : EReal) :=
    iInf_le (fun y : {y // Feasible P y} => (P.objective y : EReal)) ⟨x, hx⟩
  have ht := ((point x₀ hx₀).trans_lt (EReal.coe_lt_top _)).ne
  have hc := EReal.coe_toReal ht hb
  obtain ⟨w, hw, h⟩ := lower_bound_multipliers P hf hx₀ (primalValue P).toReal
    (fun x hx => EReal.coe_le_coe_iff.mp (hc ▸ point x hx))
  refine ⟨w, hw, le_antisymm (bound w hw) ?_⟩
  rw [← hc]
  exact le_iInf fun x => EReal.coe_le_coe_iff.mpr (h x)

/-- Slater's condition gives equality of primal and dual values for a convex objective. -/
theorem strong_duality_of_slater (hf : ConvexOn ℝ univ P.objective) (hs : Slater P) :
    dualValue P = primalValue P := by
  obtain ⟨x, hx, _⟩ := hs
  obtain ⟨w, hw, he⟩ := dual_attainment P hf hx
  exact le_antisymm (weak_duality_values P) (he ▸ le_iSup_of_le ⟨w, hw⟩ le_rfl)

private theorem tight_of_zero_gap {x : Vec n} {w : Vec m} (hx : Feasible P x)
    (hw : DualFeasible P w) (he : dualFunction P w = (P.objective x : EReal)) :
    lagrangian P w x = P.objective x ∧ ∀ y, lagrangian P w x ≤ lagrangian P w y := by
  have h (y : Vec n) : P.objective x ≤ lagrangian P w y :=
    EReal.coe_le_coe_iff.mp (he ▸ iInf_le _ y)
  have eqn := le_antisymm (lagrangian_le_objective P hx hw) (h x)
  exact ⟨eqn, eqn ▸ h⟩

/-- A zero duality gap forces complementary slackness. -/
theorem complementary_slackness {x : Vec n} {w : Vec m} (hx : Feasible P x)
    (hw : DualFeasible P w) (he : dualFunction P w = (P.objective x : EReal)) :
    ∀ i, w i * slack P x i = 0 := by
  have ht := (tight_of_zero_gap P hx hw he).1
  unfold lagrangian at ht
  exact fun i => (Finset.sum_eq_zero_iff_of_nonneg
    (fun j _ => term_nonneg P hx hw j)).mp (by linarith) i (Finset.mem_univ _)

/-- The support of any optimal multiplier is contained in the active set
of every primal optimum. Equality multipliers may have either sign. -/
theorem support_subset_active (hf : ConvexOn ℝ univ P.objective) {x : Vec n} {w : Vec m}
    (hx : Optimal P x) (hw : DualFeasible P w) (he : dualFunction P w = dualValue P) :
    Function.support w ⊆ {i | slack P x i = 0} := by
  obtain ⟨u, hu, hm⟩ := lower_bound_multipliers P hf hx.1 _ hx.2
  have hle : (P.objective x : EReal) ≤ dualFunction P u :=
    le_iInf fun y => EReal.coe_le_coe_iff.mpr (hm y)
  have eqn := le_antisymm (weak_duality P hx.1 hw)
    (he ▸ hle.trans (le_iSup_of_le ⟨u, hu⟩ le_rfl))
  exact fun i hi => (mul_eq_zero.mp (complementary_slackness P hx.1 hw eqn i)).resolve_left hi

private theorem stationary_of_min {x : Vec n} {w : Vec m} (hd : DifferentiableAt ℝ P.objective x)
    (h : ∀ y, lagrangian P w x ≤ lagrangian P w y) :
    HasFDerivAt (𝕜 := ℝ) (lagrangian P w) 0 x := by
  have hm : IsLocalMin (lagrangian P w) x := Filter.Eventually.of_forall h
  have hd' : DifferentiableAt ℝ (lagrangian P w) x := by
    unfold lagrangian slack
    simp only [dotProduct_cons, mul_one]
    unfold dotProduct
    fun_prop
  simpa [hm.fderiv_eq_zero] using hd'.hasFDerivAt

/-- An optimal point admits KKT multipliers under the regularity assumptions. -/
theorem kkt_necessary (hf : ConvexOn ℝ univ P.objective) {x : Vec n}
    (hd : DifferentiableAt ℝ P.objective x) (hx : Optimal P x) :
    ∃ w, KKT P x w := by
  obtain ⟨w, hw, hm⟩ := lower_bound_multipliers P hf hx.1 _ hx.2
  have he := le_antisymm (weak_duality P hx.1 hw) (le_iInf fun y => EReal.coe_le_coe_iff.mpr (hm y))
  exact ⟨w, hx.1, hw, complementary_slackness P hx.1 hw he,
    stationary_of_min P hd (tight_of_zero_gap P hx.1 hw he).2⟩

private theorem min_of_stationary (hf : ConvexOn ℝ univ P.objective) {x : Vec n} {w : Vec m}
    (h : HasFDerivAt (𝕜 := ℝ) (lagrangian P w) 0 x) (y : Vec n) :
    lagrangian P w x ≤ lagrangian P w y := by
  let g : ℝ →ᵃ[ℝ] Vec n := AffineMap.lineMap x y
  have hg : HasDerivAt g (y - x) 0 := AffineMap.hasDerivAt_lineMap
  have h0 : g 0 = x := AffineMap.lineMap_apply_zero x y
  have h1 : g 1 = y := AffineMap.lineMap_apply_one x y
  have hd : HasDerivAt (lagrangian P w ∘ g) 0 0 := by
    simpa using (h0 ▸ h : HasFDerivAt (𝕜 := ℝ) (lagrangian P w) 0 (g 0)).comp_hasDerivAt 0 hg
  have hc := (lagrangian_convex P hf w).comp_affineMap g
  have hs := hc.le_slope_of_hasDerivAt (x := 0) (y := 1) (mem_univ _) (mem_univ _) zero_lt_one hd
  simpa [slope_def_field, h0, h1] using hs

/-- The KKT conditions imply optimality for a convex objective. -/
theorem kkt_sufficient (hf : ConvexOn ℝ univ P.objective) {x : Vec n} {w : Vec m}
    (h : KKT P x w) : Optimal P x := by
  have ht : lagrangian P w x = P.objective x := by simp [lagrangian, h.complementary]
  exact ⟨h.primal, fun y hy => ht ▸
    (min_of_stationary P hf h.stationary y).trans (lagrangian_le_objective P hy h.dual)⟩

/-- Existence of KKT multipliers characterizes optimality under the stated assumptions. -/
theorem optimal_iff_kkt (hf : ConvexOn ℝ univ P.objective) {x : Vec n}
    (hd : DifferentiableAt ℝ P.objective x) : Optimal P x ↔ ∃ w, KKT P x w :=
  ⟨kkt_necessary P hf hd, fun ⟨_, h⟩ => kkt_sufficient P hf h⟩

/-- For feasible pairs the KKT conditions characterize a zero duality gap. -/
theorem kkt_iff_zero_gap (hf : ConvexOn ℝ univ P.objective) {x : Vec n} {w : Vec m}
    (hd : DifferentiableAt ℝ P.objective x) (hx : Feasible P x) (hw : DualFeasible P w) :
    KKT P x w ↔ dualFunction P w = (P.objective x : EReal) := by
  constructor
  · intro h
    apply le_antisymm (weak_duality P hx hw)
    apply le_iInf
    intro y
    apply EReal.coe_le_coe_iff.mpr
    have he : lagrangian P w x = P.objective x := by simp [lagrangian, h.complementary]
    exact he ▸ min_of_stationary P hf h.stationary y
  · intro he
    exact ⟨hx, hw, complementary_slackness P hx hw he,
      stationary_of_min P hd (tight_of_zero_gap P hx hw he).2⟩

/-- Convexity, differentiability and strict feasibility of the program. -/
structure KKTDualityModel (P : Program n m) : Prop where
  convex : ConvexOn ℝ univ P.objective
  differentiable : Differentiable ℝ P.objective
  slater : Slater P

/-- In minimizing the square on the nonnegative half-line, zero is
optimal and the active inequality has a zero optimal multiplier. -/
theorem active_with_zero_multiplier :
    ∃ (Q : Program 1 1) (x : Vec 1) (w : Vec 1), KKTDualityModel Q ∧
      Optimal Q x ∧ KKT Q x w ∧ dualFunction Q w = dualValue Q ∧
      (0 : Fin 1) ∉ Q.equalities ∧ slack Q x 0 = 0 ∧ w 0 = 0 := by
  let Q : Program 1 1 := ⟨fun x => (x 0) ^ 2, fun _ => vecCons 0 (fun _ => 1), ∅⟩
  have hs (x : Vec 1) (i : Fin 1) : slack Q x i = x 0 := by
    simp [slack, Q, dotProduct]
  have hx : Feasible Q 0 := ⟨fun i => (hs 0 i).ge, by simp [Q]⟩
  have hstrict : Slater Q := ⟨1, ⟨fun i => by simp [hs], by simp [Q]⟩, fun i _ => by simp [hs]⟩
  have hc : ConvexOn ℝ univ Q.objective := by
    simpa [Q, Function.comp_def] using
      Chemlib.Foundations.JensenConvexity.convex_sq.comp_linearMap (LinearMap.proj
          (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0)
  have hd : Differentiable ℝ Q.objective := by dsimp [Q]; simp only [pow_two]; fun_prop
  have opt : Optimal Q 0 := ⟨hx, fun y _ => by simpa [Q] using sq_nonneg (y 0)⟩
  have hw : DualFeasible Q 0 := fun _ _ => le_rfl
  have minimum (y : Vec 1) : lagrangian Q 0 0 ≤ lagrangian Q 0 y := by
    simpa [lagrangian, Q] using sq_nonneg (y 0)
  have hk : KKT Q 0 0 := ⟨hx, hw, by simp, stationary_of_min Q (hd 0) minimum⟩
  have tight := (kkt_iff_zero_gap Q hc (hd 0) hx hw).mp hk
  have upper : dualValue Q ≤ (Q.objective 0 : EReal) := iSup_le fun w =>
      weak_duality Q hx w.property
  exact ⟨Q, 0, 0, ⟨hc, hd, hstrict⟩, opt, hk,
    le_antisymm (le_iSup_of_le ⟨0, hw⟩ le_rfl) (tight ▸ upper), by simp [Q], hs 0 0, rfl⟩

/-- At a Slater witness any positive inequality multiplier makes the weak
bound strict. Globally the values agree and KKT characterizes minimizers. -/
theorem kktDualityModel_bridge (M : KKTDualityModel P) :
    dualValue P = primalValue P ∧ (∀ x, Optimal P x ↔ ∃ w, KKT P x w) ∧
      ∃ x, Feasible P x ∧ ∀ w, DualFeasible P w → (∃ i ∉ P.equalities, 0 < w i) →
        dualFunction P w < (P.objective x : EReal) := by
  obtain ⟨x, hx, hs⟩ := M.slater
  refine ⟨strong_duality_of_slater P M.convex M.slater,
    fun y => optimal_iff_kkt P M.convex (M.differentiable y), x, hx, ?_⟩
  rintro w hw ⟨i, hi, hp⟩
  have hsum := Finset.sum_pos' (fun j _ => term_nonneg P hx hw j)
    ⟨i, Finset.mem_univ _, mul_pos hp (hs i hi)⟩
  exact (iInf_le _ x).trans_lt (EReal.coe_lt_coe_iff.mpr (sub_lt_self _ hsum))

end

end FormalChem.Foundations.KKTDuality
