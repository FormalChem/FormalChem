module

public import Chemlib.StatisticalMechanics.BoltzmannGibbs
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Topology.Algebra.Module.ModuleTopology

/-!
# Umbrella sampling and the finite WHAM equations

At inverse temperature β, a hard window S restricts the canonical law and a
finite potential V tilts it by exp(-βV). PMFs below use bin probabilities.

The histogram model uses positive sampled window totals and occupied bins.
Its kernel is the known Boltzmann bias factor, with zero for excluded bins.
The joint convex objective in reduced window free energies f and log bin
masses u is the Poisson negative log likelihood up to data-only terms.
Matching row and column totals gives WHAM. Eliminating the bin masses gives
MBAR when each sample has its own bin. Identifiability concerns existing
finite solutions. Sampling-limit variance comparisons require a statistical
model for repeated sampling and a specified class of estimators.

## UmbrellaSamplingModel

1. `UmbrellaSamplingModel` gives nonnegative bias kernels and histograms on finite windows and bins.
   Every observed entry has positive kernel weight and every row and column has positive counts.
2. Each window reweights the same underlying distribution by its own kernel.
3. Boltzmann bias energies enter as dimensionless βV. No small-bias expansion is required.
4. Disconnected window support can leave the relative normalization of components undetermined.
5. `windowLaw_sum_one` normalizes one window on a nonempty finite set at positive β without
   histogram data.

## Physical Scope
- Quantities use the units and types declared by this module.
- Positivity and regularity hypotheses mark its admissible regime.
- Equations follow the stated coordinates and constitutive conventions.
- Results cover the finite or asymptotic regime in their hypotheses.
- Behavior outside those hypotheses is not inferred by these results.
-/

@[expose] public section

noncomputable section

open scoped BigOperators
open Chemlib.StatisticalMechanics.BoltzmannGibbs

namespace FormalChem.ComputationalChemistry.UmbrellaSamplingWHAM

variable {X I : Type*} [Fintype X] [Fintype I]

section Canonical

variable [Nonempty X] [DecidableEq X]

/-- Ratio of the restricted biased and full unbiased partition functions. -/
def windowPartition (β : ℝ) (E V : X → ℝ) (S : Finset X) : ℝ :=
  ∑ x ∈ S, boltz β E x * Real.exp (-(β * V x))

/-- Canonical law for the total energy E + V, restricted to S. -/
def windowLaw (β : ℝ) (E V : X → ℝ) (S : Finset X) (x : X) : ℝ :=
  if x ∈ S then Real.exp (-(β * (E x + V x))) / (∑ y ∈ S, Real.exp (-(β * (E y + V y))))
  else 0

/-- Reduced free-energy difference of the biased window relative to the full ensemble. -/
def windowOffset (β : ℝ) (E V : X → ℝ) (S : Finset X) : ℝ :=
  -Real.log (windowPartition β E V S)

omit [DecidableEq X] in
/-- Each biased window has positive normalization. -/
theorem windowPartition_pos {β : ℝ} (hβ : 0 < β) (E V : X → ℝ) {S : Finset X}
    (hS : S.Nonempty) : 0 < windowPartition β E V S :=
  Finset.sum_pos (fun x _ => mul_pos (boltz_pos β E hβ x) (Real.exp_pos _)) hS

private theorem windowLaw_eq_tilt {β : ℝ} (hβ : 0 < β) (E V : X → ℝ) (S : Finset X) (x : X) :
    windowLaw β E V S x =
      if x ∈ S then boltz β E x * Real.exp (-(β * V x)) / windowPartition β E V S else 0 := by
  have factor (y : X) : Real.exp (-(β * (E y + V y))) =
      (boltz β E y * Real.exp (-(β * V y))) * Z β E := by
    rw [mul_add, neg_add_rev, Real.exp_add, boltz]
    field_simp [(Z_pos β E hβ).ne']
  unfold windowLaw windowPartition
  simp only [factor, ← Finset.sum_mul, mul_div_mul_right _ _ (Z_pos β E hβ).ne']

/-- The window probabilities sum to one. -/
theorem windowLaw_sum_one {β : ℝ} (hβ : 0 < β) (E V : X → ℝ) {S : Finset X}
    (hS : S.Nonempty) : ∑ x, windowLaw β E V S x = 1 := by
  simp only [windowLaw_eq_tilt hβ, Finset.sum_ite_mem, Finset.univ_inter, ← Finset.sum_div]
  exact div_self (windowPartition_pos hβ E V hS).ne'

/-- Recovering the unbiased law by reweighting one window. -/
theorem singleWindow_reweight {β : ℝ} (hβ : 0 < β) (E V : X → ℝ) {S : Finset X}
    (hS : S.Nonempty) (x : X) :
    windowLaw β E V S x * Real.exp (β * V x - windowOffset β E V S) =
      if x ∈ S then boltz β E x else 0 := by
  by_cases hx : x ∈ S
  · simp only [windowLaw_eq_tilt hβ, hx, ite_true, windowOffset, sub_neg_eq_add, Real.exp_add,
      Real.exp_log (windowPartition_pos hβ E V hS), Real.exp_neg]
    field_simp [(windowPartition_pos hβ E V hS).ne', (Real.exp_pos (β * V x)).ne']
  · simp [windowLaw, hx]

/-- Aggregate over a populated reaction-coordinate bin inside the window before taking its PMF. -/
theorem singleWindow_pmf {β : ℝ} (hβ : 0 < β) (E V : X → ℝ) {S B : Finset X}
    (hB : B.Nonempty) (hBS : B ⊆ S) :
    0 < ∑ x ∈ B, boltz β E x ∧
    -Real.log (∑ x ∈ B, windowLaw β E V S x *
      Real.exp (β * V x - windowOffset β E V S)) / β =
      -Real.log (∑ x ∈ B, boltz β E x) / β := by
  refine ⟨Finset.sum_pos (fun x _ => boltz_pos β E hβ x) hB, ?_⟩
  congr 3
  exact Finset.sum_congr rfl fun x hx => by
    rw [singleWindow_reweight hβ E V (hB.mono hBS), ite_eq_left (hBS hx)]

end Canonical

/-- Histogram entries may be effective counts. A positive entry requires support. -/
structure UmbrellaSamplingModel (I X : Type*) [Fintype I] [Fintype X] where
  /-- Window bias weights. -/
  kernel : I → X → ℝ
  /-- Histogram of sampled bins. -/
  hist : I → X → ℝ
  kernel_nonneg : ∀ i x, 0 ≤ kernel i x
  hist_nonneg : ∀ i x, 0 ≤ hist i x
  supported : ∀ i x, 0 < hist i x → 0 < kernel i x
  row_pos : ∀ i, 0 < ∑ x, hist i x
  col_pos : ∀ x, 0 < ∑ i, hist i x

variable (M : UmbrellaSamplingModel I X)

/-- Sample size of a window. -/
def count (i : I) := ∑ x, M.hist i x
/-- Pooled count in a bin. -/
def pooled (x : X) := ∑ i, M.hist i x
/-- Window and bin log parameters. -/
abbrev Parameters (I X : Type*) := (I → ℝ) × (X → ℝ)

/-- Additive log predictor for a window and bin. -/
def predictor (p : Parameters I X) (i : I) (x : X) := p.1 i + p.2 x
/-- Sample count weighted by the bias kernel. -/
def exposure (i : I) (x : X) := count M i * M.kernel i x
/-- Expected count in a window and bin. -/
def meanCount (p : Parameters I X) (i : I) (x : X) :=
  exposure M i x * Real.exp (predictor p i x)

/-- Count fitting objective. -/
def objective (p : Parameters I X) : ℝ :=
  ∑ i, ∑ x, (meanCount M p i x - M.hist i x * predictor p i x)

/-- Directional score of the count model. -/
def score (p d : Parameters I X) : ℝ :=
  ∑ i, ∑ x, (meanCount M p i x - M.hist i x) * predictor d i x

/-- Agreement of fitted and observed margins. -/
def Balanced (p : Parameters I X) : Prop :=
  (∀ i, ∑ x, meanCount M p i x = count M i) ∧
  (∀ x, ∑ i, meanCount M p i x = pooled M x)

/-- WHAM normalization denominator for a bin. -/
def denominator (f : I → ℝ) (x : X) := ∑ i, exposure M i x * Real.exp (f i)

/-- Estimated unbiased mass of a bin. -/
def binMass (f : I → ℝ) (x : X) := pooled M x / denominator M f x

/-- WHAM expresses both the inverse window normalizers and the bin masses. -/
def WHAM (p : Parameters I X) : Prop :=
  (∀ i, Real.exp (-p.1 i) = ∑ x, M.kernel i x * Real.exp (p.2 x)) ∧
  (∀ x, Real.exp (p.2 x) = binMass M p.1 x)

/-- Overlap relation between sampling windows. -/
def Overlap (i j : I) := ∃ x, 0 < M.kernel i x ∧ 0 < M.kernel j x
/-- Connectivity of the window overlap relation. -/
def Connected := ∀ i j, Relation.ReflTransGen (Overlap M) i j

private theorem exposure_nonneg (i : I) (x : X) : 0 ≤ exposure M i x :=
  mul_nonneg (M.row_pos i).le (M.kernel_nonneg i x)

private theorem covered (x : X) : ∃ i, 0 < M.kernel i x := by
  obtain ⟨i, _, hi⟩ := (Finset.sum_pos_iff_of_nonneg (fun i _ => M.hist_nonneg i x)).mp
    (M.col_pos x)
  exact ⟨i, M.supported i x hi⟩

private theorem denominator_pos (f : I → ℝ) (x : X) : 0 < denominator M f x := by
  obtain ⟨i, hi⟩ := covered M x
  exact Finset.sum_pos' (fun j _ => mul_nonneg (exposure_nonneg M j x) (Real.exp_pos _).le)
    ⟨i, Finset.mem_univ _, mul_pos (mul_pos (M.row_pos i) hi) (Real.exp_pos _)⟩

omit [Fintype I] [Fintype X] in
private theorem predictor_mix (a b : ℝ) (p q : Parameters I X) (i : I) (x : X) :
    predictor (a • p + b • q) i x = a * predictor p i x + b * predictor q i x := by
  change (a * _ + b * _) + (a * _ + b * _) = a * (_ + _) + b * (_ + _)
  ring

/-- Convexity of the fitting objective. -/
theorem objective_convex : ConvexOn ℝ Set.univ (objective M) := by
  refine ⟨convex_univ, ?_⟩
  intro p _ q _ a b ha hb hab
  simp only [objective, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun x _ => ?_
  have h := convexOn_exp.2 (Set.mem_univ (predictor p i x))
    (Set.mem_univ (predictor q i x)) ha hb hab
  simp only [smul_eq_mul] at h
  simp only [meanCount, predictor_mix]
  linarith only [mul_le_mul_of_nonneg_left h (exposure_nonneg M i x)]

omit [Fintype I] [Fintype X] in
private theorem predictor_line (p d : Parameters I X) (t : ℝ) (i : I) (x : X) :
    predictor (p + t • d) i x = predictor p i x + t * predictor d i x := by
  change (_ + t * _) + (_ + t * _) = (_ + _) + t * (_ + _)
  ring

/-- Directional derivative in terms of the score. -/
theorem objective_directional_derivative (p d : Parameters I X) :
    HasDerivAt (fun t : ℝ => objective M (p + t • d)) (score M p d) 0 := by
  unfold objective score meanCount
  simp only [predictor_line]
  apply HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun x _ => ?_
  have h := ((hasDerivAt_id (0 : ℝ)).mul_const (predictor d i x)).const_add (predictor p i x)
  apply ((h.exp.const_mul (exposure M i x)).sub (h.const_mul (M.hist i x))).congr_deriv
  simp
  ring

private theorem score_margins (p d : Parameters I X) :
    score M p d =
      (∑ i, ((∑ x, meanCount M p i x) - count M i) * d.1 i) +
      ∑ x, ((∑ i, meanCount M p i x) - pooled M x) * d.2 x := by
  unfold score predictor count pooled
  simp only [← Finset.sum_sub_distrib, Finset.sum_mul, mul_add, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i x => (meanCount M p i x - M.hist i x) * d.2 x)]

/-- Vanishing derivatives in every direction are equivalent to both margins matching. -/
theorem stationary_iff_balanced (p : Parameters I X) :
    (∀ d, deriv (fun t : ℝ => objective M (p + t • d)) 0 = 0) ↔ Balanced M p := by
  classical
  simp only [(objective_directional_derivative M p _).deriv, score_margins]
  constructor
  · intro h
    constructor
    · intro i
      have hi := h ((fun j => if j = i then 1 else 0), fun _ => 0)
      simpa [mul_ite, sub_eq_zero] using hi
    · intro x
      have hx := h ((fun _ => 0), fun y => if y = x then 1 else 0)
      simpa [mul_ite, sub_eq_zero] using hx
  · rintro ⟨hr, hc⟩ d
    simp [hr, hc]

/-- Margin balance is equivalent to the WHAM equations. -/
theorem balanced_iff_wham (p : Parameters I X) : Balanced M p ↔ WHAM M p := by
  have row (i : I) : ∑ x, meanCount M p i x =
      count M i * (Real.exp (p.1 i) * ∑ x, M.kernel i x * Real.exp (p.2 x)) := by
    simp only [Finset.mul_sum, meanCount, predictor, exposure, Real.exp_add]
    apply Finset.sum_congr rfl fun x _ => ?_
    ring
  have col (x : X) : ∑ i, meanCount M p i x = Real.exp (p.2 x) * denominator M p.1 x := by
    simp only [denominator, Finset.mul_sum, meanCount, predictor, Real.exp_add]
    apply Finset.sum_congr rfl fun i _ => ?_
    ring
  unfold Balanced WHAM binMass
  simp only [row, col, Real.exp_neg]
  apply and_congr <;> apply forall_congr' <;> intro j
  · have hN : count M j ≠ 0 := (M.row_pos j).ne'
    have he := (Real.exp_pos (p.1 j)).ne'
    constructor
    · intro h
      field_simp
      apply mul_left_cancel₀ hN
      linear_combination -h
    · intro h
      rw [← h, mul_inv_cancel₀ he, mul_one]
  · exact (eq_div_iff (denominator_pos M p.1 j).ne').symm

/-- Elimination of log bin masses gives the usual free-energy fixed-point system. -/
theorem wham_iff_mbar (f : I → ℝ) :
    (∃ u : X → ℝ, WHAM M (f, u)) ↔
      ∀ i, Real.exp (-f i) = ∑ x, M.kernel i x * (pooled M x / denominator M f x) := by
  constructor
  · rintro ⟨u, hr, hc⟩ i
    simpa only [hc, binMass] using hr i
  · intro hr
    have h (x : X) : 0 < binMass M f x := div_pos (M.col_pos x) (denominator_pos M f x)
    refine ⟨fun x => Real.log (binMass M f x), fun i => ?_, fun x => Real.exp_log (h x)⟩
    change Real.exp (-f i) = ∑ x, M.kernel i x * Real.exp (Real.log (binMass M f x))
    simp_rw [Real.exp_log (h _)]
    exact hr i

/-- The same additive constant shifts reduced free energies and oppositely shifts log masses. -/
def shift (p : Parameters I X) (c : ℝ) : Parameters I X :=
  (fun i => p.1 i + c, fun x => p.2 x - c)

omit [Fintype I] [Fintype X] in
private theorem predictor_shift (p : Parameters I X) (c : ℝ) (i : I) (x : X) :
    predictor (shift p c) i x = predictor p i x := by unfold predictor shift; dsimp; ring

/-- The objective is invariant under a common gauge shift. -/
theorem objective_gauge (p : Parameters I X) (c : ℝ) :
    objective M (shift p c) = objective M p := by simp [objective, meanCount, predictor_shift]

/-- Gauge shifts preserve the WHAM equations. -/
theorem wham_gauge (p : Parameters I X) (c : ℝ) : WHAM M (shift p c) ↔ WHAM M p := by
  simp only [← balanced_iff_wham, Balanced, meanCount, predictor_shift]

private theorem exp_gap_nonneg (a b : ℝ) : 0 ≤ (Real.exp a - Real.exp b) * (a - b) := by
  rcases le_total a b with h | h
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (Real.exp_le_exp.mpr h)) (sub_nonpos.mpr h)
  · exact mul_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr h)) (sub_nonneg.mpr h)

/-- Strict monotonicity of exp identifies each supported cell predictor at a solution. -/
theorem solutions_agree_on_support {p q : Parameters I X} (hp : WHAM M p) (hq : WHAM M q)
    (i : I) (x : X) (hx : 0 < M.kernel i x) : predictor p i x = predictor q i x := by
  let d : Parameters I X := p - q
  have hd (j : I) (y : X) : predictor d j y = predictor p j y - predictor q j y := by
    change (p.1 j - q.1 j) + (p.2 y - q.2 y) = (p.1 j + p.2 y) - (q.1 j + q.2 y)
    ring
  have zeroScore (r : Parameters I X) (hr : WHAM M r) : score M r d = 0 := by
    rw [← (objective_directional_derivative M r d).deriv]
    exact (stationary_iff_balanced M r).2 ((balanced_iff_wham M r).2 hr) d
  let gap (j : I) (y : X) := exposure M j y *
    ((Real.exp (predictor p j y) - Real.exp (predictor q j y)) *
    (predictor p j y - predictor q j y))
  have hg (j : I) (y : X) : 0 ≤ gap j y :=
    mul_nonneg (exposure_nonneg M j y) (exp_gap_nonneg _ _)
  have hz : ∑ j, ∑ y, gap j y = 0 := by
    calc
      _ = score M p d - score M q d := by
        simp only [score, ← Finset.sum_sub_distrib, hd, meanCount]
        apply Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun y _ => ?_
        unfold gap
        ring
      _ = 0 := by rw [zeroScore p hp, zeroScore q hq, sub_self]
  have hi := (Finset.sum_eq_zero_iff_of_nonneg
    (fun j _ => Finset.sum_nonneg (fun y _ => hg j y))).mp hz i (Finset.mem_univ i)
  have hix := (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => hg i y)).mp hi x (Finset.mem_univ x)
  have hprod := (mul_eq_zero.mp hix).resolve_left (mul_pos (M.row_pos i) hx).ne'
  rcases mul_eq_zero.mp hprod with h | h
  · exact Real.exp_injective (sub_eq_zero.mp h)
  · exact sub_eq_zero.mp h

/-- Window overlap propagates one offset along paths. Every occupied bin is covered. -/
theorem connected_unique_mod_gauge [Nonempty I] (hc : Connected M) {p q : Parameters I X}
    (hp : WHAM M p) (hq : WHAM M q) : ∃ c, q = shift p c := by
  let root : I := Classical.choice ‹Nonempty I›
  let c := q.1 root - p.1 root
  have step {i j : I} (hij : Overlap M i j) : q.1 i - p.1 i = q.1 j - p.1 j := by
    obtain ⟨x, hi, hj⟩ := hij
    have h₁ := solutions_agree_on_support M hp hq i x hi
    have h₂ := solutions_agree_on_support M hp hq j x hj
    unfold predictor at h₁ h₂
    linarith
  have offsets (i : I) : q.1 i - p.1 i = c := by
    induction hc root i with
    | refl => rfl
    | tail _ he ih => exact (step he).symm.trans ih
  refine ⟨c, Prod.ext (funext fun i => ?_) (funext fun x => ?_)⟩
  · change q.1 i = p.1 i + c
    linarith [offsets i]
  · obtain ⟨i, hi⟩ := covered M x
    have h := solutions_agree_on_support M hp hq i x hi
    unfold predictor at h
    change q.2 x = p.2 x - c
    linarith [offsets i, h]

private def separateWindows : UmbrellaSamplingModel Bool Bool where
  kernel i x := if i = x then 1 else 0
  hist i x := if i = x then 1 else 0
  kernel_nonneg i x := by split <;> norm_num
  hist_nonneg i x := by split <;> norm_num
  supported _ _ h := h
  row_pos i := by cases i <;> norm_num [Fintype.sum_bool]
  col_pos x := by cases x <;> norm_num [Fintype.sum_bool]

/-- Two disjoint one-bin windows admit independent shifts, even with all margins positive. -/
theorem disconnected_nonidentifiable :
    ∃ (M : UmbrellaSamplingModel Bool Bool) (p q : Parameters Bool Bool),
      ¬ Connected M ∧ WHAM M p ∧ WHAM M q ∧ ¬ ∃ c, q = shift p c := by
  let f (i : Bool) : ℝ := if i then 1 else 0
  let q : Parameters Bool Bool := (f, fun x => -f x)
  refine ⟨separateWindows, 0, q, ?_, ?_, ?_, ?_⟩
  · intro hc
    have diag {i j : Bool} (h : Overlap separateWindows i j) : i = j := by
      obtain ⟨x, hi, hj⟩ := h
      cases i <;> cases j <;> cases x <;> simp_all [separateWindows]
    have same {j : Bool} (h : Relation.ReflTransGen (Overlap separateWindows) false j) :
        false = j := by
      induction h with
      | refl => rfl
      | tail _ he ih => exact ih.trans (diag he)
    exact Bool.false_ne_true (same (hc false true))
  · apply (balanced_iff_wham _ _).mp
    constructor <;> intro b <;> cases b <;>
      norm_num [count, pooled, meanCount, predictor, exposure, separateWindows, Fintype.sum_bool]
  · apply (balanced_iff_wham _ _).mp
    constructor <;> intro b <;> cases b <;>
      norm_num [count, pooled, meanCount, predictor, exposure, separateWindows, Fintype.sum_bool,
        q, f]
  · rintro ⟨c, he⟩
    have h₀ := congrArg (fun r : Parameters Bool Bool => r.1 false) he
    have h₁ := congrArg (fun r : Parameters Bool Bool => r.1 true) he
    simp [q, f, shift] at h₀ h₁
    linarith

/-- Exact equilibrium histograms solve WHAM at the canonical free energies and log masses. -/
theorem UmbrellaSamplingModel_bridge [Nonempty X] {β : ℝ} (hβ : 0 < β) (E : X → ℝ)
    (hHist : ∀ i x, M.hist i x = count M i * (M.kernel i x * boltz β E x /
      (∑ y, M.kernel i y * boltz β E y))) :
    WHAM M ((fun i => -Real.log (∑ y, M.kernel i y * boltz β E y)),
      fun x => Real.log (boltz β E x)) := by
  let z (i : I) := ∑ y, M.kernel i y * boltz β E y
  have hz (i : I) : 0 < z i := by
    obtain ⟨x, _, hx⟩ :=
      (Finset.sum_pos_iff_of_nonneg (fun y _ => M.hist_nonneg i y)).mp (M.row_pos i)
    exact Finset.sum_pos' (fun y _ => mul_nonneg (M.kernel_nonneg i y) (boltz_pos β E hβ y).le)
      ⟨x, Finset.mem_univ _, mul_pos (M.supported i x hx) (boltz_pos β E hβ x)⟩
  let p : Parameters I X := (fun i => -Real.log (z i), fun x => Real.log (boltz β E x))
  have fit (i : I) (x : X) : meanCount M p i x = M.hist i x := by
    rw [hHist]
    change count M i * M.kernel i x * Real.exp (-Real.log (z i) + Real.log (boltz β E x)) =
      count M i * (M.kernel i x * boltz β E x / z i)
    rw [Real.exp_add, Real.exp_neg, Real.exp_log (hz i), Real.exp_log (boltz_pos β E hβ x)]
    ring
  apply (balanced_iff_wham M p).mp
  constructor <;> intro j <;> simp only [fit, count, pooled]

private def overlappingWindows : UmbrellaSamplingModel Bool Bool where
  kernel i x := if i && x then 3 else 1
  hist i x := if i then (if x then 3 else 1) else 2
  kernel_nonneg i x := by cases i <;> cases x <;> norm_num
  hist_nonneg i x := by cases i <;> cases x <;> norm_num
  supported i x _ := by cases i <;> cases x <;> norm_num
  row_pos i := by cases i <;> norm_num [Fintype.sum_bool]
  col_pos x := by cases x <;> norm_num [Fintype.sum_bool]

/-- Two connected windows with different biases, different offsets, and positive bin masses. -/
theorem model_exists : ∃ (M : UmbrellaSamplingModel Bool Bool) (p : Parameters Bool Bool),
    Connected M ∧ WHAM M p ∧ M.kernel true false ≠ M.kernel true true ∧ p.1 false ≠ p.1 true := by
  let f (i : Bool) : ℝ := if i then -Real.log 2 else 0
  let p : Parameters Bool Bool := (f, fun _ => -Real.log 2)
  refine ⟨overlappingWindows, p, ?_, ?_, by norm_num [overlappingWindows], ?_⟩
  · intro i j
    apply Relation.ReflTransGen.single
    exact ⟨false, by cases i <;> norm_num [overlappingWindows],
      by cases j <;> norm_num [overlappingWindows]⟩
  · apply (balanced_iff_wham _ _).mp
    constructor <;> intro b <;> cases b <;>
      norm_num [count, pooled, meanCount, predictor, exposure, overlappingWindows, Fintype.sum_bool,
        p, f, Real.exp_add, Real.exp_neg, Real.exp_log]
  · have _h := Real.log_pos (show (1 : ℝ) < 2 by norm_num)
    simp [p, f]
    linarith

end FormalChem.ComputationalChemistry.UmbrellaSamplingWHAM
