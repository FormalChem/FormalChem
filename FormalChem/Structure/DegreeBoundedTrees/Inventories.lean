module

public import FormalChem.Structure.AlkaneIsomers
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.RingTheory.PowerSeries.Expand

/-! # Finite tree classes and coefficient bounds from height inventories

## Physical Scope
- Quantities use the units and types declared by this module.
- Positivity and regularity hypotheses mark its admissible regime.
- Equations follow the stated coordinates and constitutive conventions.
- Results cover the finite or asymptotic regime in their hypotheses.
- Behavior outside those hypotheses is not inferred by these results.
-/

@[expose] public section

namespace FormalChem.Structure.DegreeBoundedTrees

open AlkaneIsomers
open scoped Polynomial PowerSeries

/-- Labelled representatives with the degree bound imposed at every vertex. -/
abbrev LabelledTree (n : ℕ) :=
  {G : SimpleGraph (Fin n) // G.IsTree ∧ ∀ v, Nat.card (G.neighborSet v) ≤ 4}

/-- Isomorphism classes of trees of order `n` and maximum degree four. -/
def TreeIsoClass (n : ℕ) := Quotient (α := LabelledTree n) {
  r := fun G H => Nonempty (G.val ≃g H.val)
  iseqv := ⟨fun _ => ⟨RelIso.refl _⟩, fun ⟨f⟩ => ⟨f.symm⟩,
    fun ⟨f⟩ ⟨g⟩ => ⟨f.trans g⟩⟩ }

/-- Finiteness of tree isomorphism classes. -/
theorem finite_tree_iso_class (n : ℕ) : Finite (TreeIsoClass n) := by
  unfold TreeIsoClass
  infer_instance

noncomputable section

/-- Nonempty planted trees, with up to three children at every vertex. -/
def plantedSeries : PowerSeries ℚ := (PowerSeries.mk fun n => (radical n : ℚ)) - 1

/-- Free-tree inventory from the stabilized center decomposition. -/
def freeSeries : PowerSeries ℚ := (PowerSeries.mk fun n => (alkane n : ℚ)) - 1

/-- Coefficient counting planted trees. -/
theorem planted_coeff (n : ℕ) :
    PowerSeries.coeff (n+1) plantedSeries = (Nat.card (Planted (n+1)) : ℚ) := by
  simp [plantedSeries, PowerSeries.coeff_one, card_planted]

/-- Coefficient counting unrooted trees. -/
theorem free_coeff (n : ℕ) :
    PowerSeries.coeff (n+1) freeSeries = (centerInventory (n+1)).coeff (n+1) := by
  simp [freeSeries, PowerSeries.coeff_one, alkane_eq_center_coeff (n+1) (n+1) le_rfl]

private lemma planted_first_ten_1 : PowerSeries.coeff 1 plantedSeries = 1 := by
  rw [planted_coeff, card_planted]
  decide
private lemma planted_first_ten_2 : PowerSeries.coeff 2 plantedSeries = 1 := by
  rw [planted_coeff, card_planted]
  decide
private lemma planted_first_ten_3 : PowerSeries.coeff 3 plantedSeries = 2 := by
  rw [planted_coeff, card_planted]
  decide
private lemma planted_first_ten_4 : PowerSeries.coeff 4 plantedSeries = 4 := by
  rw [planted_coeff, card_planted]
  decide
private lemma planted_first_ten_5 : PowerSeries.coeff 5 plantedSeries = 8 := by
  rw [planted_coeff, card_planted]
  decide
private lemma planted_first_ten_6 : PowerSeries.coeff 6 plantedSeries = 17 := by
  rw [planted_coeff, card_planted]
  decide
private lemma planted_first_ten_7 : PowerSeries.coeff 7 plantedSeries = 39 := by
  rw [planted_coeff, card_planted]
  decide
private lemma planted_first_ten_8 : PowerSeries.coeff 8 plantedSeries = 89 := by
  rw [planted_coeff, card_planted]
  decide
private lemma planted_first_ten_9 : PowerSeries.coeff 9 plantedSeries = 211 := by
  rw [planted_coeff, card_planted]
  decide
private lemma planted_first_ten_10 : PowerSeries.coeff 10 plantedSeries = 507 := by
  rw [planted_coeff, card_planted]
  decide

/-- First ten planted-tree counts. -/
theorem planted_first_ten :
    ((List.range 10).map fun n => PowerSeries.coeff (n+1) plantedSeries) =
      [1,1,2,4,8,17,39,89,211,507] := by
  change [PowerSeries.coeff 1 plantedSeries, PowerSeries.coeff 2 plantedSeries,
    PowerSeries.coeff 3 plantedSeries, PowerSeries.coeff 4 plantedSeries,
    PowerSeries.coeff 5 plantedSeries, PowerSeries.coeff 6 plantedSeries,
    PowerSeries.coeff 7 plantedSeries, PowerSeries.coeff 8 plantedSeries,
    PowerSeries.coeff 9 plantedSeries, PowerSeries.coeff 10 plantedSeries] = _
  simp only [planted_first_ten_1, planted_first_ten_2, planted_first_ten_3, planted_first_ten_4,
    planted_first_ten_5, planted_first_ten_6, planted_first_ten_7, planted_first_ten_8,
    planted_first_ten_9, planted_first_ten_10]

/-- First ten unrooted-tree counts. -/
theorem free_first_ten :
    ((List.range 10).map fun n => PowerSeries.coeff (n+1) freeSeries) =
      [1,1,1,2,3,5,9,18,35,75] := by
  have h := congrArg (List.map (fun z : ℤ => (z : ℚ))) alkane_initial
  simpa [freeSeries, PowerSeries.coeff_one, List.range, Function.comp_def] using h

private def positivePolynomials : Subsemiring ℚ[X] where
  carrier := {p | ∀ n, 0 ≤ p.coeff n}
  one_mem' n := by simp [Polynomial.coeff_one]; split <;> norm_num
  zero_mem' _n := by simp
  add_mem' hp hq n := by simpa using add_nonneg (hp n) (hq n)
  mul_mem' hp hq n := by
    rw [Polynomial.coeff_mul]
    exact Finset.sum_nonneg fun k _ => mul_nonneg (hp k.1) (hq k.2)

private theorem height_positive (h : ℕ) : heightInventory h ∈ positivePolynomials := by
  induction h with
  | zero => exact positivePolynomials.one_mem
  | succ h ih =>
    have hx : Polynomial.X ∈ positivePolynomials := by
      intro n
      simp only [Polynomial.coeff_X]
      split <;> norm_num
    have hex (k : ℕ) (hk : 0 < k) : Polynomial.expand ℚ k (heightInventory h) ∈
        positivePolynomials := by
      intro n
      rw [Polynomial.coeff_expand hk]
      split <;> first | exact ih _ | exact le_rfl
    apply positivePolynomials.add_mem positivePolynomials.one_mem
    apply positivePolynomials.mul_mem hx
    have mulNat (k : ℕ) {p : ℚ[X]} (hp : p ∈ positivePolynomials) :=
      positivePolynomials.mul_mem (natCast_mem positivePolynomials k) hp
    have hh := positivePolynomials.add_mem (positivePolynomials.add_mem
      (positivePolynomials.pow_mem ih 3) (mulNat 3 (positivePolynomials.mul_mem ih
        (hex 2 (by decide))))) (mulNat 2 (hex 3 (by decide)))
    intro n
    exact mul_nonneg (by norm_num : (0 : ℚ) ≤ 1/6) (hh n)

private theorem height_eval_step (h : ℕ) (x : ℚ) :
    (heightInventory (h+1)).eval x =
      let f := fun r => (heightInventory h).eval r
      1 + x * (1/6 * (f x ^ 3 + 3 * (f x * f (x^2)) + 2 * f (x^3))) := by
  simp [heightInventory, symmetricTriple, Polynomial.expand_eval, mul_add]
  ring

private theorem height_eval_nonneg (h : ℕ) {x : ℚ} (hx : 0 ≤ x) :
    0 ≤ (heightInventory h).eval x := by
  rw [Polynomial.eval_eq_sum, Polynomial.sum]
  exact Finset.sum_nonneg fun k _ => mul_nonneg (height_positive h k) (pow_nonneg hx _)

private theorem height_eval_bounds (h : ℕ) :
    (∀ x : ℚ, 0 ≤ x → x ≤ 1/10 → (heightInventory h).eval x ≤ 3/2) ∧
    (∀ x : ℚ, 0 ≤ x → x ≤ 3/10 → (heightInventory h).eval x ≤ 2) := by
  induction h with
  | zero => constructor <;> intros <;> norm_num [heightInventory]
  | succ h ih =>
    have step (x A B : ℚ) (hx : 0 ≤ x) (hu : x ≤ 3/10)
        (hA : (heightInventory h).eval x ≤ A) (hB : x ≤ B) :
        (heightInventory (h+1)).eval x ≤ 1 + B*(1/6*(A^3 + 3*(A*(3/2))+2*(3/2))) := by
      have hb : x^2 ≤ 1/10 := by nlinarith [mul_nonneg (sub_nonneg.mpr hu) (by linarith : 0 ≤
          3/10+x)]
      have hc : x^3 ≤ 1/10 := by nlinarith [mul_nonneg (sq_nonneg x) (by linarith : 0 ≤ 1-x)]
      have h2 := ih.1 _ (sq_nonneg x) hb
      have h3 := ih.1 _ (pow_nonneg hx 3) hc
      have ha := height_eval_nonneg h hx
      have hb' := height_eval_nonneg h (sq_nonneg x)
      have hc' := height_eval_nonneg h (pow_nonneg hx 3)
      rw [height_eval_step]
      dsimp only
      gcongr <;> linarith
    constructor
    · intro x hx hu
      exact (step x _ _ hx (by linarith) (ih.1 x hx hu) hu).trans (by norm_num)
    · intro x hx hu
      exact (step x _ _ hx hu (ih.2 x hx hu) hu).trans (by norm_num)

/-- A uniform bound from the height recurrence evaluated at 3/10. -/
theorem planted_exponential_bound (n : ℕ) : (radical n : ℚ) ≤ 2*(10/3 : ℚ)^n := by
  let p := heightInventory n
  have h : p.coeff n * (3/10 : ℚ)^n ≤ p.eval (3/10) := by
    rw [Polynomial.eval_eq_sum, Polynomial.sum]
    by_cases hn : n ∈ p.support
    · exact Finset.single_le_sum (fun k _ => mul_nonneg (height_positive n k)
        (pow_nonneg (by norm_num : (0:ℚ) ≤ 3/10) k)) hn
    · rw [Polynomial.notMem_support_iff.mp hn, zero_mul]
      exact Finset.sum_nonneg fun k _ => mul_nonneg (height_positive n k)
        (pow_nonneg (by norm_num : (0:ℚ) ≤ 3/10) k)
  have hh := h.trans ((height_eval_bounds n).2 _ (by norm_num) le_rfl)
  change (heightInventory n).coeff n * _ ≤ _ at hh
  rw [height_stabilizes n n le_rfl] at hh
  calc
    _ = (radical n * (3/10 : ℚ)^n) * (10/3 : ℚ)^n := by
      rw [mul_assoc, ← mul_pow]; norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_right hh (by positivity)

end
end FormalChem.Structure.DegreeBoundedTrees
