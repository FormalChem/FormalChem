import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Nearest-neighbour pairs on a periodic triangular adsorption lattice

Each upward triangle contributes its three bonds exactly once on a triangular torus.
Each site occurs at three triangle corners. For a three-colour-compatible cell with
N sites and H occupied sites the sharp minimum occupied-bond count is
max(0, 3H − N, 6H − 3N). This is the nearest-neighbour inequality (f1) in
Table I of Kaburagi and Kanamori (1974), doi:10.7567/JJAPS.2S2.145.
Here the finite-cell construction attains the bound at every integer H from
0 to N. Dividing by the 3N bonds gives the minimum pair fraction.

The Tafel flux below assumes one site type and common forward/reverse constants per
bond. Tan et al., J. Phys. Chem. C (2013), doi:10.1021/jp405760z, use adjacent-site
conditional probabilities for a multi-site Pt(111) model (Supporting Information).
-/

namespace ChemPaperLib.SurfaceAndCatalysis.TriangularPairs

open Finset
open scoped BigOperators

/-- The upward triangle based at x has corners x, east x and north x. -/
structure Cell (V : Type*) where
  east : Equiv.Perm V
  north : Equiv.Perm V
  color : V → ZMod 3
  east_color (x : V) : color (east x) = color x + 1
  north_color (x : V) : color (north x) = color x - 1

/-- Rectangular periodic coordinates with the third bond direction joining the
east and north corners. Positive periods divisible by three realize the Pt(111)
single-site triangular model. -/
def torus (m n : ℕ) (hm : 3 ∣ m) (hn : 3 ∣ n) : Cell (ZMod m × ZMod n) where
  east := Equiv.addRight ((1, 0) : ZMod m × ZMod n)
  north := Equiv.addRight ((0, 1) : ZMod m × ZMod n)
  color x := ZMod.castHom hm (ZMod 3) x.1 - ZMod.castHom hn (ZMod 3) x.2
  east_color := by
    rintro ⟨i, j⟩
    change ZMod.castHom hm (ZMod 3) (i + 1) - ZMod.castHom hn (ZMod 3) (j + 0) =
      (ZMod.castHom hm (ZMod 3) i - ZMod.castHom hn (ZMod 3) j) + 1
    simp only [map_add, map_one, add_zero]
    ring
  north_color := by
    rintro ⟨i, j⟩
    change ZMod.castHom hm (ZMod 3) (i + 0) - ZMod.castHom hn (ZMod 3) (j + 1) =
      (ZMod.castHom hm (ZMod 3) i - ZMod.castHom hn (ZMod 3) j) - 1
    simp only [map_add, map_one, add_zero]
    ring

private def bit (b : Bool) : ℤ := if b then 1 else 0
private def corners (a b c : Bool) : ℤ := bit a + bit b + bit c
private def pairs (a b c : Bool) : ℤ := bit a * bit b + bit b * bit c + bit c * bit a

variable {V : Type*} [Fintype V] [DecidableEq V]

private def occupied (S : Finset V) (x : V) : Bool := decide (x ∈ S)

/-- Number of occupied nearest-neighbour bonds. -/
def pairCount (g : Cell V) (S : Finset V) : ℤ :=
  ∑ x, pairs (occupied S x) (occupied S (g.east x)) (occupied S (g.north x))

def minimumCount (N H : ℕ) : ℤ :=
  max 0 (max (3 * (H : ℤ) - N) (6 * (H : ℤ) - 3 * N))

private theorem total_corners (g : Cell V) (S : Finset V) :
    ∑ x, corners (occupied S x) (occupied S (g.east x)) (occupied S (g.north x)) =
      3 * (S.card : ℤ) := by
  have occ : (∑ x, bit (occupied S x)) = (S.card : ℤ) := by simp [bit, occupied]
  simp only [corners, sum_add_distrib]
  rw [Equiv.sum_comp g.east (fun x => bit (occupied S x)),
      Equiv.sum_comp g.north (fun x => bit (occupied S x)), occ]
  ring

private theorem local_lower (a b c : Bool) :
    0 ≤ pairs a b c ∧ corners a b c - 1 ≤ pairs a b c ∧
      2 * corners a b c - 3 ≤ pairs a b c := by
  cases a <;> cases b <;> cases c <;> decide

theorem pairCount_lower (g : Cell V) (S : Finset V) :
    minimumCount (Fintype.card V) S.card ≤ pairCount g S := by
  let k := fun x => corners (occupied S x) (occupied S (g.east x)) (occupied S (g.north x))
  let b := fun x => pairs (occupied S x) (occupied S (g.east x)) (occupied S (g.north x))
  have h x := local_lower (occupied S x) (occupied S (g.east x)) (occupied S (g.north x))
  have one : ∑ x, (k x - 1) ≤ ∑ x, b x := sum_le_sum fun x _ => (h x).2.1
  have two : ∑ x, (2 * k x - 3) ≤ ∑ x, b x := sum_le_sum fun x _ => (h x).2.2
  have total : ∑ x, k x = 3 * (S.card : ℤ) := total_corners g S
  rw [sum_sub_distrib, total] at one
  rw [sum_sub_distrib, ← mul_sum, total] at two
  simp only [sum_const, card_univ, nsmul_eq_mul, mul_one] at one two
  change max 0 (max _ _) ≤ ∑ x, b x
  exact max_le (sum_nonneg fun x _ => (h x).1) (max_le one (by linarith))

/-- Fill colours in order. Occupancy is arbitrary on the current colour. -/
private abbrev allowed (stage : Fin 3) (color : ZMod 3) (b : Bool) : Prop :=
  (color.val < stage.val → b = true) ∧ (stage.val < color.val → b = false)

private def offset (stage : Fin 3) : ℤ :=
  if stage = 0 then 0 else if stage = 1 then 1 else 3

private theorem local_exact : ∀ (s : Fin 3) (c : ZMod 3) (a b d : Bool),
    allowed s c a → allowed s (c + 1) b → allowed s (c - 1) d →
    pairs a b d = (s.val : ℤ) * corners a b d - offset s := by decide

private def below (g : Cell V) (s : Fin 3) :=
  Finset.univ.filter fun x => (g.color x).val < s.val

private def through (g : Cell V) (s : Fin 3) :=
  Finset.univ.filter fun x => (g.color x).val ≤ s.val

omit [DecidableEq V] in
private theorem cutoff (g : Cell V) (k : ℕ) (hk : k ≤ Fintype.card V) :
    ∃ s : Fin 3, (below g s).card ≤ k ∧ k ≤ (through g s).card := by
  have h01 : below g 1 = through g 0 := by ext x; simp [below, through]
  have h12 : below g 2 = through g 1 := by
    ext x
    simp only [below, through, mem_filter, mem_univ, true_and]
    change (g.color x).val < 2 ↔ (g.color x).val ≤ 1
    omega
  have h2 : through g 2 = univ := by
    ext x
    have hx := (g.color x).val_lt
    simp only [through, mem_filter, mem_univ, true_and, iff_true]
    change (g.color x).val ≤ 2
    omega
  by_cases z : k ≤ (through g 0).card
  · exact ⟨0, by simp [below], z⟩
  by_cases o : k ≤ (through g 1).card
  · exact ⟨1, h01 ▸ (Nat.le_of_lt (lt_of_not_ge z)), o⟩
  · exact ⟨2, h12 ▸ (Nat.le_of_lt (lt_of_not_ge o)), by simpa [h2] using hk⟩

private theorem plane_le_minimum (s : Fin 3) (n k : ℕ) :
    (s.val : ℤ) * (3 * (k : ℤ)) - (n : ℤ) * offset s ≤ minimumCount n k := by
  fin_cases s <;> norm_num [minimumCount, offset] <;> omega

/-- At every realizable number of H atoms there is a configuration attaining
the lower bound. No equilibrium or independence assumption is used. -/
theorem exists_minimizing_configuration (g : Cell V) (k : ℕ) (hk : k ≤ Fintype.card V) :
    ∃ S : Finset V, S.card = k ∧ pairCount g S = minimumCount (Fintype.card V) k := by
  obtain ⟨stage, hlo, hhi⟩ := cutoff g k hk
  have sub : below g stage ⊆ through g stage :=
    fun x hx => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2.le⟩
  obtain ⟨S, hlow, hupp, hsize⟩ := exists_subsuperset_card_eq sub hlo hhi
  have ok (x : V) : allowed stage (g.color x) (occupied S x) := by
    constructor
    · intro hx
      have hm := hlow (mem_filter.mpr ⟨mem_univ x, hx⟩)
      simp [occupied, hm]
    · intro hx
      have hn : x ∉ S := fun hmem => (not_le_of_gt hx) (mem_filter.mp (hupp hmem)).2
      simp [occupied, hn]
  have localEq (x : V) := local_exact stage (g.color x) _ _ _ (ok x)
    (by simpa [g.east_color] using ok (g.east x))
    (by simpa [g.north_color] using ok (g.north x))
  have total : pairCount g S = (stage.val : ℤ) * (3 * (S.card : ℤ)) -
      (Fintype.card V : ℤ) * offset stage := by
    unfold pairCount
    simp_rw [localEq]
    rw [sum_sub_distrib, ← mul_sum, total_corners]
    simp
  refine ⟨S, hsize, ?_⟩
  rw [← hsize]
  exact le_antisymm (total.trans_le (plane_le_minimum stage _ _)) (pairCount_lower g S)

noncomputable def pairFraction (g : Cell V) (S : Finset V) : ℝ :=
  (pairCount g S : ℝ) / (3 * Fintype.card V)

/-- The minimum occupied-bond fraction, including an attaining configuration
at the specified site coverage k/N. -/
theorem isLeast_pairFraction (g : Cell V) [Nonempty V] (k : ℕ) (hk : k ≤ Fintype.card V) :
    let θ := (k : ℝ) / Fintype.card V
    IsLeast {p : ℝ | ∃ S : Finset V, S.card = k ∧ p = pairFraction g S}
      (max 0 (max (θ - 1 / 3) (2 * θ - 1))) := by
  dsimp only
  have hn : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have hd : (0 : ℝ) < 3 * Fintype.card V := by positivity
  have normalized :
      (minimumCount (Fintype.card V) k : ℝ) / (3 * Fintype.card V) =
        max 0 (max ((k : ℝ) / Fintype.card V - 1 / 3)
          (2 * ((k : ℝ) / Fintype.card V) - 1)) := by
    unfold minimumCount
    push_cast
    rw [← max_div_div_right hd.le, ← max_div_div_right hd.le, zero_div]
    congr 2 <;> field_simp
    ring
  rw [← normalized]
  constructor
  · obtain ⟨S, hS, hpair⟩ := exists_minimizing_configuration g k hk
    exact ⟨S, hS, by simp [pairFraction, hpair]⟩
  · rintro p ⟨S, hS, rfl⟩
    have lower := pairCount_lower g S
    rw [hS] at lower
    exact div_le_div_of_nonneg_right (by exact_mod_cast lower) hd.le

set_option maxRecDepth 4096 in
/-- Twelve atoms on 36 sites: one colour class is isolated, while two full
adjacent rows produce 24 occupied bonds among the same 108 nearest neighbours. -/
theorem six_by_six_same_coverage :
    let g := torus 6 6 (by decide) (by decide)
    let isolated := Finset.univ.filter fun x : ZMod 6 × ZMod 6 => g.color x = 0
    let rows := Finset.univ.filter fun x : ZMod 6 × ZMod 6 => x.1.val < 2
    isolated.card = 12 ∧ rows.card = 12 ∧ pairCount g isolated = 0 ∧ pairCount g rows = 24 := by
  decide

private theorem complement_pairs (a b c : Bool) :
    pairs (!a) (!b) (!c) = 3 - 2 * corners a b c + pairs a b c := by
  cases a <;> cases b <;> cases c <;> decide

theorem vacancy_pair_count (g : Cell V) (S : Finset V) :
    pairCount g Sᶜ = 3 * (Fintype.card V : ℤ) - 6 * (S.card : ℤ) + pairCount g S := by
  have flip (x : V) : occupied Sᶜ x = !(occupied S x) := by simp [occupied]
  unfold pairCount
  simp_rw [flip, complement_pairs]
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, total_corners]
  simp
  ring

/-- Per-bond error in the net Tafel flux from replacing both joint fractions
with independent occupancies. Rates are uniform over identical bonds. -/
theorem tafel_mean_field_error (g : Cell V) (S : Finset V) [Nonempty V] (kf kr : ℝ) :
    let N : ℝ := Fintype.card V
    let θ := S.card / N
    let p := pairFraction g S
    let q := pairFraction g Sᶜ
    (kf * p - kr * q) - (kf * θ ^ 2 - kr * (1 - θ) ^ 2) =
      (kf - kr) * (p - θ ^ 2) := by
  dsimp only [pairFraction]
  rw [vacancy_pair_count]
  push_cast
  have hn : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  field_simp [hn]
  ring

end ChemPaperLib.SurfaceAndCatalysis.TriangularPairs
