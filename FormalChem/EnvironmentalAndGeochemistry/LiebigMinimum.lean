module

public import Mathlib.Basic.NNReal.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Tactic.NormNum

/-!
# Liebig's law of the minimum

Each resource imposes an independent upper bound on growth, determined by its own
supply. Realized growth is the supremum of jointly feasible growth rates.
Positive fixed quotas determine the resource constraints by material balance.

## Physical Scope
- Quantities use the units and types declared by this module.
- Positivity and regularity hypotheses mark its admissible regime.
- Equations follow the stated coordinates and constitutive conventions.
- Results cover the finite or asymptotic regime in their hypotheses.
- Behavior outside those hypotheses is not inferred by these results.
-/

@[expose] public section

namespace FormalChem.EnvironmentalAndGeochemistry.LiebigMinimum

open scoped NNReal

noncomputable section

variable {ι : Type*}

/-- Each resource must support the proposed growth rate. -/
def Feasible (rate : ι → ℝ≥0 → ℝ≥0) (s : ι → ℝ≥0) (g : ℝ≥0) : Prop :=
  ∀ i, g ≤ rate i (s i)

/-- The greatest sustainable output, specified independently of any minimum formula. -/
def growth (rate : ι → ℝ≥0 → ℝ≥0) (s : ι → ℝ≥0) : ℝ≥0 :=
  sSup {g | Feasible rate s g}

/-- A limiting resource has no greater capacity than any other resource. -/
def IsLimiting (rate : ι → ℝ≥0 → ℝ≥0) (s : ι → ℝ≥0) (i : ι) : Prop :=
  ∀ j, rate i (s i) ≤ rate j (s j)

variable [Fintype ι] [Nonempty ι]
variable (rate : ι → ℝ≥0 → ℝ≥0) (s : ι → ℝ≥0)

/-- Feasible growth rates are bounded by the smallest resource capacity. -/
theorem feasible_iff_le_minimum (g : ℝ≥0) :
    Feasible rate s g ↔ g ≤ Finset.univ.inf' Finset.univ_nonempty (fun i => rate i (s i)) := by
  constructor
  · exact fun h => Finset.le_inf' _ _ (fun i _ => h i)
  · exact fun h i => h.trans (Finset.inf'_le _ (Finset.mem_univ i))

/-- Growth equals the minimum resource capacity. -/
theorem growth_eq_minimum :
    growth rate s = Finset.univ.inf' Finset.univ_nonempty (fun i => rate i (s i)) := by
  apply IsGreatest.csSup_eq
  exact ⟨(feasible_iff_le_minimum rate s _).2 le_rfl,
    fun _ hg => (feasible_iff_le_minimum rate s _).1 hg⟩

omit [Fintype ι] in
private theorem growth_feasible [Finite ι] : Feasible rate s (growth rate s) := by
  let := Fintype.ofFinite ι
  exact (feasible_iff_le_minimum rate s _).2 (growth_eq_minimum rate s).le

omit [Fintype ι] in
private theorem feasible_le_growth [Finite ι] {g : ℝ≥0} (hg : Feasible rate s g) : g ≤
    growth rate s := by
  let := Fintype.ofFinite ι
  rw [growth_eq_minimum]
  exact (feasible_iff_le_minimum rate s g).1 hg

omit [Fintype ι] in
private theorem growth_at [Finite ι] {i : ι} (hi : IsLimiting rate s i) :
    growth rate s = rate i (s i) :=
  le_antisymm (growth_feasible rate s i) (feasible_le_growth rate s hi)

set_option linter.unusedFintypeInType false in
/-- Some resource attains the limiting capacity. -/
theorem exists_limiting_resource : ∃ i, IsLimiting rate s i ∧ growth rate s = rate i (s i) := by
  obtain ⟨i, _, he⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun j => rate j (s j))
  have h : growth rate s = rate i (s i) := (growth_eq_minimum rate s).trans he
  exact ⟨i, fun j => h ▸ growth_feasible rate s j, h⟩

set_option linter.unusedFintypeInType false in
/-- Increasing every capacity cannot reduce growth. -/
theorem growth_mono {t : ι → ℝ≥0} (h : ∀ i, rate i (s i) ≤ rate i (t i)) :
    growth rate s ≤ growth rate t :=
  feasible_le_growth rate t (fun i => (growth_feasible rate s i).trans (h i))

set_option linter.unusedFintypeInType false in
/-- Scale invariance of each capacity implies scale invariance of growth. -/
theorem growth_scale_invariant_of_individual
    (h : ∀ i c x, 0 < c → rate i (c * x) = rate i x) (c : ℝ≥0) (hc : 0 < c) :
    growth rate (fun i => c * s i) = growth rate s := by
  simp only [growth_eq_minimum, h _ _ _ hc]

/-- The second capacity can vary freely above a constant first capacity. -/
private def cappedPair : Bool → ℝ≥0 → ℝ≥0
  | false, _ => 1
  | true, x => 1 + x

private theorem cappedPair_limiting (t : Bool → ℝ≥0) : IsLimiting cappedPair t false := by
  intro j
  cases j <;> simp [cappedPair]

/-- Scale invariant growth need not imply scale invariant capacities. -/
theorem scale_invariance_converse_counterexample :
    ∃ r : Bool → ℝ≥0 → ℝ≥0,
      (∀ (c : ℝ≥0), 0 < c → ∀ t : Bool → ℝ≥0, growth r (fun i => c * t i) = growth r t) ∧
      ¬ (∀ i (c x : ℝ≥0), 0 < c → r i (c * x) = r i x) := by
  refine ⟨cappedPair, fun c _ t => ?_, fun h => ?_⟩
  · exact (growth_at _ _ (cappedPair_limiting _)).trans (growth_at _ t (cappedPair_limiting t)).symm
  · have he := h true 2 1 (by norm_num)
    norm_num [cappedPair] at he

section Enrichment

variable [DecidableEq ι]

omit [Fintype ι] in
private theorem update_mono [Finite ι] (i : ι) (y : ℝ≥0) (hy : rate i (s i) ≤ rate i y) :
    growth rate s ≤ growth rate (Function.update s i y) := by
  let := Fintype.ofFinite ι
  apply growth_mono
  intro j
  by_cases hj : j = i
  · subst j
    simpa using hy
  · simp [Function.update_of_ne hj]

omit [Fintype ι] in
private theorem unchanged_of_other_limit [Finite ι] {i j : ι} (hji : j ≠ i)
    (hj : IsLimiting rate s j)
    (y : ℝ≥0) (hy : rate i (s i) ≤ rate i y) :
    growth rate (Function.update s i y) = growth rate s := by
  apply le_antisymm _ (update_mono rate s i y hy)
  rw [growth_at rate s hj]
  simpa [Function.update_of_ne hji] using growth_feasible rate (Function.update s i y) j

set_option linter.unusedFintypeInType false in
/-- Enriching a nonlimiting resource leaves growth unchanged. -/
theorem nonlimiting_enrichment_eq (i : ι) (hi : growth rate s < rate i (s i))
    (y : ℝ≥0) (hy : rate i (s i) ≤ rate i y) :
    growth rate (Function.update s i y) = growth rate s := by
  obtain ⟨j, hj, he⟩ := exists_limiting_resource rate s
  have hji : j ≠ i := by
    rintro rfl
    exact hi.ne he
  exact unchanged_of_other_limit rate s hji hj y hy

set_option linter.unusedFintypeInType false in
/-- Every positive forward difference quotient vanishes for a nonlimiting resource
with nondecreasing response. The subtraction here is in the reals. -/
theorem nonlimiting_marginal_zero (i : ι) (hi : growth rate s < rate i (s i))
    (hm : Monotone (rate i)) (y : ℝ≥0) (hy : s i < y) :
    ((growth rate (Function.update s i y) : ℝ) - (growth rate s : ℝ)) /
      ((y : ℝ) - (s i : ℝ)) = 0 := by
  rw [nonlimiting_enrichment_eq rate s i hi y (hm hy.le)]
  simp

set_option linter.unusedFintypeInType false in
/-- Growth increment when a limiting resource is enriched. -/
theorem limiting_growth_increment (i : ι) (y : ℝ≥0) (hi : IsLimiting rate s i)
    (hy : IsLimiting rate (Function.update s i y) i) :
    (growth rate (Function.update s i y) : ℝ) - (growth rate s : ℝ) =
      (rate i y : ℝ) - (rate i (s i) : ℝ) := by
  simp [growth_at rate s hi, growth_at rate _ hy]

set_option linter.unusedFintypeInType false in
/-- Criterion for enrichment of a limiting resource to increase growth. -/
theorem limiting_enrichment_strict_iff (i : ι) (y : ℝ≥0) (hi : IsLimiting rate s i)
    (hy : IsLimiting rate (Function.update s i y) i) :
    growth rate s < growth rate (Function.update s i y) ↔ rate i (s i) < rate i y := by
  simp [growth_at rate s hi, growth_at rate _ hy]

set_option linter.unusedFintypeInType false in
/-- An unchanged tied resource prevents any growth increase. -/
theorem tied_enrichment_eq {i j : ι} (hji : j ≠ i) (hj : IsLimiting rate s j)
    (htie : rate i (s i) = rate j (s j)) (y : ℝ≥0) (hy : rate j (s j) ≤ rate i y) :
    growth rate (Function.update s i y) = growth rate s :=
  unchanged_of_other_limit rate s hji hj y (htie ▸ hy)

/-- Even a permanently unique limiting resource can have a flat response. -/
theorem limiting_plateau_counterexample :
    ∃ (r : Bool → ℝ≥0 → ℝ≥0) (s₀ : Bool → ℝ≥0),
      (∀ i, Monotone (r i)) ∧ ∀ y > s₀ false,
        (∀ j, j ≠ false → r false y < r j (Function.update s₀ false y j)) ∧
        IsLimiting r s₀ false ∧ IsLimiting r (Function.update s₀ false y) false ∧
        growth r (Function.update s₀ false y) = growth r s₀ := by
  refine ⟨cappedPair, fun _ => 1, ?_, fun y _ => ⟨?_, cappedPair_limiting _,
    cappedPair_limiting _, ?_⟩⟩
  · intro i a b hab
    cases i
    · exact le_rfl
    · exact add_le_add_right hab 1
  · intro j hj
    cases j <;> norm_num [cappedPair, Function.update] at *
  · simp only [growth_at _ _ (cappedPair_limiting _), cappedPair]

set_option linter.unusedFintypeInType false in
/-- A bottleneck may switch. Strict improvement requires every unchanged capacity
to exceed the old output, as well as the new capacity of the enriched resource. -/
theorem enrichment_strict_iff (i : ι) (y : ℝ≥0) :
    growth rate s < growth rate (Function.update s i y) ↔
      growth rate s < rate i y ∧ ∀ j, j ≠ i → growth rate s < rate j (s j) := by
  constructor
  · intro h
    have hall (j : ι) := h.trans_le (growth_feasible rate (Function.update s i y) j)
    exact ⟨by simpa using hall i, fun j hj => by simpa [Function.update_of_ne hj] using hall j⟩
  · rintro ⟨hi, hother⟩
    obtain ⟨j, _, he⟩ := exists_limiting_resource rate (Function.update s i y)
    rw [he]
    by_cases hj : j = i
    · subst j
      simpa using hi
    · simpa [Function.update_of_ne hj] using hother j hj

end Enrichment

/-- Feasible outputs from the resource budgets, before solving any inequalities. -/
def budgetGrowth (q s : ι → ℝ≥0) : ℝ≥0 :=
  sSup {g | ∀ i, g * q i ≤ s i}

omit [Fintype ι] [Nonempty ι] in
private theorem budget_eq_growth (q : ι → ℝ≥0) (hq : ∀ i, 0 < q i) :
    budgetGrowth q s = growth (fun i x => x / q i) s := by
  unfold budgetGrowth growth
  congr 1
  ext g
  exact forall_congr' (fun i => (le_div_iff₀ (hq i)).symm)

/-- The smallest supply to quota ratio determines growth under fixed quotas. -/
theorem budget_growth_eq_minimum (q : ι → ℝ≥0) (hq : ∀ i, 0 < q i) :
    budgetGrowth q s = Finset.univ.inf' Finset.univ_nonempty (fun i => s i / q i) :=
  (budget_eq_growth s q hq).trans (growth_eq_minimum _ _)

set_option linter.unusedFintypeInType false in
/-- Fixed quotas make growth homogeneous of degree one, including at zero supply. -/
theorem budget_growth_scales (q : ι → ℝ≥0) (hq : ∀ i, 0 < q i) (c : ℝ≥0) :
    budgetGrowth q (fun i => c * s i) = c * budgetGrowth q s := by
  obtain ⟨i, hi, he⟩ := exists_limiting_resource (fun j x => x / q j) s
  have scaled : IsLimiting (fun j x => x / q j) (fun j => c * s j) i := by
    intro j
    simpa only [mul_div_assoc] using mul_le_mul_of_nonneg_left (hi j) (zero_le : 0 ≤ c)
  simp only [budget_eq_growth _ q hq, growth_at _ _ scaled, he, mul_div_assoc]

end

end FormalChem.EnvironmentalAndGeochemistry.LiebigMinimum
