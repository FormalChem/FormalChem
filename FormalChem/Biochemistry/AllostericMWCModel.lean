import Chemlib.Biochemistry.ProteinLigandBindingAdair
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The concerted two-state Monod–Wyman–Changeux model

The two summands of the partition function describe whole oligomers. All sites within
one conformation have the same affinity. Saturation is the logarithmic activity
derivative of the partition function divided by the number of sites. The Hill slope is
the logarithmic activity derivative of the saturation odds, evaluated at any positive
activity. Writing the site count as `k + 1` includes the single-site boundary.

Two further qualifications matter. At the thermodynamic median activity the
constant and highest-degree terms of the binding polynomial balance. Half saturation
instead requires the balance in `half_saturation_iff`. At three sites the median can
give 187/368 saturation. Also, positive Hill cooperativity does not imply a linear-axis
inflection. For two sites with partition coefficients A, 2B, C, positive curvature
somewhere on the positive axis is equivalent to A C > 2 B². The example c = 1/2,
L = 2 is strictly concave throughout. An effector shifting the relative weights
changes the saturation in the direction determined by which conformation binds
the substrate more tightly.
-/

namespace FormalChem.Biochemistry.AllostericMWCModel

noncomputable section
open Filter Topology

/-- Reduced ligand activity is measured relative to the R-state dissociation constant.
The unligated T/R population ratio is L and the T/R association-constant ratio is c. -/
def partition (n : ℕ) (c L a : ℝ) := (1 + a) ^ n + L * (1 + c * a) ^ n

/-- Probability of the whole oligomer being relaxed. -/
def relaxedFraction (n : ℕ) (c L a : ℝ) := (1 + a) ^ n / partition n c L a

/-- Fractional occupancy from the activity derivative of the binding polynomial. -/
def saturation (n : ℕ) (c L a : ℝ) := a * deriv (partition n c L) a / (n * partition n c L a)

/-- Local slope of the log odds against log activity, using d/d(log a) = a d/da. -/
def hillSlope (n : ℕ) (c L a : ℝ) :=
  a * deriv (fun x => Real.log (saturation n c L x / (1 - saturation n c L x))) a

private def r (k : ℕ) (a : ℝ) := (1 + a) ^ k
private def t (k : ℕ) (c L a : ℝ) := L * (1 + c * a) ^ k

private theorem weights {a c L : ℝ} (k : ℕ) (ha : 0 ≤ a) (hc : 0 ≤ c) (hL : 0 ≤ L) :
    0 < r k a ∧ 0 ≤ t k c L a := by
  unfold r t
  constructor <;> positivity

private theorem splitPartition (k : ℕ) (c L a : ℝ) :
    partition (k + 1) c L a =
      r k a + t k c L a + a * (r k a + c * t k c L a) := by
  simp only [partition, r, t, pow_succ]
  ring

private theorem affineDeriv (b x : ℝ) :
    HasDerivAt (fun y : ℝ => 1 + b * y) b x := by
  simpa using! (((hasDerivAt_id x).const_mul b).const_add 1)

private theorem partitionDeriv (k : ℕ) (c L a : ℝ) :
    HasDerivAt (partition (k + 1) c L)
      (((k + 1 : ℕ) : ℝ) * (r k a + c * t k c L a)) a := by
  have h := ((((hasDerivAt_id a).const_add 1).pow (k + 1)).add
    (((affineDeriv c a).pow (k + 1)).const_mul L))
  apply h.congr_deriv
  simp [r, t]
  ring

/-- Normalizing the two state weights gives the R probability and the complementary T probability. -/
theorem relaxedFraction_formula (n : ℕ) {c L a : ℝ}
    (hc : 0 ≤ c) (hL : 0 ≤ L) (ha : 0 ≤ a) :
    relaxedFraction n c L a = 1 / (1 + L * ((1 + c * a) / (1 + a)) ^ n) ∧
    1 - relaxedFraction n c L a = L * (1 + c * a) ^ n / partition n c L a := by
  have hZ : 0 < partition n c L a := by unfold partition; positivity
  have hR : 0 < (1 + a) ^ n := by positivity
  have hD : 0 < 1 + L * ((1 + c * a) / (1 + a)) ^ n := by positivity
  unfold relaxedFraction
  constructor
  · apply (div_eq_div_iff hZ.ne' hD.ne').2
    rw [div_pow]
    unfold partition
    field_simp
  · field_simp [hZ.ne']
    simp [partition, mul_comm]

/-- Occupying a distinguished site leaves k other sites in the same conformation. -/
theorem saturation_formula (k : ℕ) (c L a : ℝ) :
    saturation (k + 1) c L a =
      a * ((1 + a) ^ k + c * (L * (1 + c * a) ^ k)) / partition (k + 1) c L a := by
  unfold saturation
  rw [(partitionDeriv k c L a).deriv]
  have hn : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  simp only [r, t, div_mul_eq_div_div]
  field_simp

private theorem sat (k : ℕ) (c L a : ℝ) :
    saturation (k + 1) c L a =
      a * (r k a + c * t k c L a) /
        (r k a + t k c L a + a * (r k a + c * t k c L a)) := by
  rw [saturation_formula, splitPartition]
  rfl

/-- Exact occupied-to-vacant odds at positive activity. -/
theorem saturation_odds (k : ℕ) {c L a : ℝ}
    (hc : 0 ≤ c) (hL : 0 ≤ L) (ha : 0 < a) :
    saturation (k + 1) c L a / (1 - saturation (k + 1) c L a) =
      a * ((1 + a) ^ k + c * (L * (1 + c * a) ^ k)) / ((1 + a) ^ k + L * (1 + c * a) ^ k) := by
  change _ = a * (r k a + c * t k c L a) / (r k a + t k c L a)
  obtain ⟨hr, ht⟩ := weights k ha.le hc hL
  rw [sat]
  have hz : 0 < r k a + t k c L a + a * (r k a + c * t k c L a) := by positivity
  have vacant : 1 - a * (r k a + c * t k c L a) / (r k a + t k c L a + a * (r k a + c * t k c L a)) =
      (r k a + t k c L a) / (r k a + t k c L a + a * (r k a + c * t k c L a)) := by
    field_simp [hz.ne']
    ring
  rw [vacant]
  exact div_div_div_cancel_right₀ hz.ne' _ _

private theorem powerDeriv (k : ℕ) (b a : ℝ) (h : 1 + b * a ≠ 0) :
    HasDerivAt (fun x : ℝ => (1 + b * x) ^ k) (k * (1 + b * a) ^ k * b / (1 + b * a)) a := by
  apply ((affineDeriv b a).pow k).congr_deriv
  cases k with
  | zero => simp
  | succ k => simp only [Nat.add_one_sub_one, pow_succ]; field_simp

/-- The excess over unity is proportional to the squared affinity difference. -/
theorem hillSlope_formula (k : ℕ) {c L a : ℝ}
    (hc : 0 ≤ c) (hL : 0 ≤ L) (ha : 0 < a) :
    hillSlope (k + 1) c L a = 1 + k *
      (a * (1 + a) ^ k * (L * (1 + c * a) ^ k) * (1 - c) ^ 2 /
      ((1 + a) * (1 + c * a) * ((1 + a) ^ k + c * (L * (1 + c * a) ^ k)) * ((1 + a) ^ k + L * (1 + c * a) ^ k))) := by
  obtain ⟨hr, ht⟩ := weights k ha.le hc hL
  have hs : 0 < 1 + a := by positivity
  have hv : 0 < 1 + c * a := by positivity
  have hd : 0 < r k a + c * t k c L a := by positivity
  have hu : 0 < r k a + t k c L a := by positivity
  have hR : HasDerivAt (r k) (k * r k a / (1 + a)) a := by
    unfold r
    simpa using powerDeriv k 1 a (by simpa using hs.ne')
  have hT : HasDerivAt (t k c L) (k * t k c L a * c / (1 + c * a)) a := by
    apply ((powerDeriv k c a hv.ne').const_mul L).congr_deriv
    unfold t
    ring
  have h := (((hasDerivAt_id a).mul (hR.add (hT.const_mul c))).div (hR.add hT) hu.ne').log
    (show a * (r k a + c * t k c L a) / (r k a + t k c L a) ≠ 0 by positivity)
  have heq : (fun x => Real.log (saturation (k + 1) c L x / (1 - saturation (k + 1) c L x))) =ᶠ[𝓝 a]
      (fun x => Real.log (x * (r k x + c * t k c L x) / (r k x + t k c L x))) := by
    filter_upwards [lt_mem_nhds ha] with x hx using congrArg Real.log (saturation_odds k hc hL hx)
  unfold hillSlope
  simp only [Pi.add_apply, Pi.mul_apply, Pi.div_apply, id_eq] at h
  rw [heq.deriv_eq, h.deriv]
  change _ = 1 +
    k * (a * r k a * t k c L a * (1 - c) ^ 2 /
    ((1 + a) * (1 + c * a) * (r k a + c * t k c L a) * (r k a + t k c L a)))
  field_simp [ha.ne', hs.ne', hv.ne', hd.ne', hu.ne']
  ring

/-- A positive activity gives strictly interior occupancy, including when c or L is zero. -/
theorem saturation_mem_unitInterval (k : ℕ) {c L a : ℝ}
    (hc : 0 ≤ c) (hL : 0 ≤ L) (ha : 0 < a) :
    0 < saturation (k + 1) c L a ∧ saturation (k + 1) c L a < 1 := by
  obtain ⟨hr, ht⟩ := weights k ha.le hc hL
  rw [sat]
  constructor
  · positivity
  · apply (div_lt_one (by positivity)).2
    linarith

private theorem excess_le_one {b d c a : ℝ}
    (hb : 0 < b) (hd : 0 ≤ d) (hc : 0 ≤ c) (ha : 0 < a) :
    a * b * d * (1 - c) ^ 2 / ((1 + a) * (1 + c * a) * (b + c * d) * (b + d)) ≤ 1 := by
  apply (div_le_one (by positivity)).2
  have h : 0 ≤ (1 + a) * (1 + c * a) * (b ^ 2 + c * d ^ 2) +
      b * d * (1 + c + 4 * c * a + c * (1 + c) * a ^ 2) := by positivity
  linarith only [show (1 + a) * (1 + c * a) * (b + c * d) * (b + d) - a * b * d * (1 - c) ^ 2 =
      (1 + a) * (1 + c * a) * (b ^ 2 + c * d ^ 2) + b * d * (1 + c + 4 * c * a + c * (1 + c) * a ^ 2) by ring, h]

/-- Negative Hill cooperativity is impossible, and the slope never exceeds the site count. -/
theorem hillSlope_bounds (k : ℕ) {c L a : ℝ} (hc : 0 ≤ c) (hL : 0 ≤ L) (ha : 0 < a) :
    1 ≤ hillSlope (k + 1) c L a ∧ hillSlope (k + 1) c L a ≤ (k : ℝ) + 1 := by
  rw [hillSlope_formula k hc hL ha]
  obtain ⟨hr, ht⟩ := weights k ha.le hc hL
  constructor
  · apply le_add_of_nonneg_right
    positivity
  · have h := mul_le_mul_of_nonneg_left (excess_le_one hr ht hc ha) (Nat.cast_nonneg (α := ℝ) k)
    dsimp only [r, t] at h
    linarith

/-- The Hill slope exceeds one exactly when the oligomer has at least two sites,
the T state has positive weight and the substrate affinities differ. -/
theorem hillSlope_gt_one_iff (k : ℕ) {c L a : ℝ} (hc : 0 ≤ c) (hL : 0 ≤ L) (ha : 0 < a) :
    1 < hillSlope (k + 1) c L a ↔ 0 < k ∧ 0 < L ∧ c ≠ 1 := by
  rw [hillSlope_formula k hc hL ha]
  constructor
  · intro h
    refine ⟨Nat.pos_of_ne_zero (fun hk => ?_), lt_of_le_of_ne hL (fun hEq => ?_), fun he => ?_⟩
    · simp [hk] at h
    · simp [← hEq] at h
    · simp [he] at h
  · rintro ⟨hk, hL', hne⟩
    have hsq := sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm hne))
    exact lt_add_of_pos_right _ (by positivity)

/-- At fixed activity the effect of replacing L₁ by L₂ is determined by both
the change in T/R weight and the ordering of the substrate affinities. -/
theorem saturation_shift_iff (k : ℕ) {c L₁ L₂ a : ℝ}
    (hc : 0 ≤ c) (h₁ : 0 ≤ L₁) (h₂ : 0 ≤ L₂) (ha : 0 < a) :
    saturation (k + 1) c L₂ a < saturation (k + 1) c L₁ a ↔ 0 < (L₂ - L₁) * (1 - c) := by
  rw [sat, sat]
  unfold t
  have hb := (weights k ha.le hc h₁).1
  rw [div_lt_div_iff₀ (by positivity) (by positivity), ← sub_pos]
  have hf : 0 < a * r k a * (1 + c * a) ^ k := by positivity
  convert (mul_pos_iff_of_pos_left hf : 0 < a * r k a * (1 + c * a) ^ k * ((L₂ - L₁) * (1 - c)) ↔ _) using 2
  ring

/-- An independent effector site contributes one binding factor in each conformation. -/
def effectiveL (L e Kt Kr : ℝ) := L * (1 + Kt * e) / (1 + Kr * e)

/-- For positive effector activity, the effective T/R ratio decreases exactly when
the effector favors R, and increases exactly when it favors T. -/
theorem effectiveL_bias {L e Kt Kr : ℝ} (hL : 0 < L) (he : 0 < e) (hr : 0 ≤ Kr) :
    (effectiveL L e Kt Kr < L ↔ Kt < Kr) ∧ (L < effectiveL L e Kt Kr ↔ Kr < Kt) := by
  unfold effectiveL
  rw [div_lt_iff₀ (by positivity), lt_div_iff₀ (by positivity)]
  constructor <;> constructor <;> intro h
  · by_contra! hn
    nlinarith [mul_nonneg hL.le (mul_nonneg (sub_nonneg.mpr hn) he.le)]
  · nlinarith [mul_pos hL (mul_pos (sub_pos.mpr h) he)]
  · by_contra! hn
    nlinarith [mul_nonneg hL.le (mul_nonneg (sub_nonneg.mpr hn) he.le)]
  · nlinarith [mul_pos hL (mul_pos (sub_pos.mpr h) he)]

/-- Exact balance between occupied and vacant marked-site weights at half saturation. -/
theorem half_saturation_iff (k : ℕ) {c L a : ℝ} (hc : 0 ≤ c) (hL : 0 ≤ L) (ha : 0 ≤ a) :
    saturation (k + 1) c L a = 1 / 2 ↔
      (a - 1) * (1 + a) ^ k + (c * a - 1) * L * (1 + c * a) ^ k = 0 := by
  rw [sat, div_eq_div_iff (by
    obtain ⟨hr, ht⟩ := weights k ha hc hL
    positivity) (by norm_num)]
  unfold r t
  constructor <;> intro h <;> linarith only [h]

/-- The constant and top-degree terms balance at activity 2 in this trimer,
yet the occupancy differs from one half. -/
theorem median_activity_counterexample :
    (1 + (64 / 9 : ℝ) * (1 / 8) ^ 3) * 2 ^ 3 = 1 + 64 / 9 ∧
    saturation 3 (1 / 8) (64 / 9) 2 = 187 / 368 ∧ (187 / 368 : ℝ) ≠ 1 / 2 := by
  rw [saturation_formula 2]
  norm_num [partition]

private def quad (A B C x : ℝ) := A + B * x + C * x ^ 2

private theorem quadDeriv (A B C x : ℝ) :
    HasDerivAt (quad A B C) (B + 2 * C * x) x := by
  apply (((hasDerivAt_const x A).add ((hasDerivAt_id x).const_mul B)).add
    (((hasDerivAt_id x).pow 2).const_mul C)).congr_deriv
  simp
  ring

private theorem twoSite_rational (c L : ℝ) :
    saturation 2 c L = (fun x => quad 0 (1 + L * c) (1 + L * c ^ 2) x /
      quad (1 + L) (2 * (1 + L * c)) (1 + L * c ^ 2) x) := by
  funext x
  rw [saturation_formula 1]
  unfold partition quad
  congr 1 <;> ring

private theorem rationalDeriv (A B C x : ℝ) (h : quad A (2 * B) C x ≠ 0) :
    HasDerivAt (fun y => quad 0 B C y / quad A (2 * B) C y)
      (quad (A * B) (2 * A * C) (B * C) x / (quad A (2 * B) C x) ^ 2) x := by
  apply ((quadDeriv 0 B C x).div (quadDeriv A (2 * B) C x) h).congr_deriv
  unfold quad
  ring

/-- The sign of this cubic gives the sign of the two-site second derivative, with
A, 2B and C the coefficients of the partition function in increasing degree. -/
def curvatureNumerator (A B C x : ℝ) :=
  A * (A * C - 2 * B ^ 2) - 3 * A * B * C * x - 3 * A * C ^ 2 * x ^ 2 - B * C ^ 2 * x ^ 3

private theorem rationalCurvature (A B C x : ℝ) (h : quad A (2 * B) C x ≠ 0) :
    deriv (deriv (fun y => quad 0 B C y / quad A (2 * B) C y)) x =
    2 * curvatureNumerator A B C x / (quad A (2 * B) C x) ^ 3 := by
  have hne := (quadDeriv A (2 * B) C x).continuousAt.eventually_ne h
  have heq := hne.mono fun y hy => (rationalDeriv A B C y hy).deriv
  rw [Filter.EventuallyEq.deriv_eq heq]
  have hd := ((quadDeriv (A * B) (2 * A * C) (B * C) x).div
    ((quadDeriv A (2 * B) C x).pow 2) (pow_ne_zero 2 h)).deriv
  simp only [Pi.pow_apply] at hd
  refine hd.trans ?_
  field_simp [h]
  unfold quad curvatureNumerator
  ring

/-- Exact curvature on the physical activity axis. -/
theorem twoSite_curvature {c L a : ℝ} (hc : 0 ≤ c) (hL : 0 ≤ L) (ha : 0 ≤ a) :
    let A := 1 + L
    let B := 1 + L * c
    let C := 1 + L * c ^ 2
    deriv (deriv (saturation 2 c L)) a =
      2 * curvatureNumerator A B C a / (A + 2 * B * a + C * a ^ 2) ^ 3 := by
  dsimp only
  rw [twoSite_rational]
  apply rationalCurvature
  unfold quad
  positivity

private theorem curvature_pos_iff {A B C : ℝ} (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) :
    (∃ x > 0, 0 < curvatureNumerator A B C x) ↔ 2 * B ^ 2 < A * C := by
  constructor
  · rintro ⟨x, hx, hp⟩
    unfold curvatureNumerator at hp
    by_contra! hn
    linarith [mul_nonpos_of_nonneg_of_nonpos hA.le (sub_nonpos.mpr hn),
      show 0 ≤ 3 * A * B * C * x by positivity, show 0 ≤ 3 * A * C ^ 2 * x ^ 2 by positivity,
      show 0 ≤ B * C ^ 2 * x ^ 3 by positivity]
  · intro h
    have hp : 0 < curvatureNumerator A B C 0 := by
      simpa [curvatureNumerator] using mul_pos hA (sub_pos.mpr h)
    have hcont : Continuous (curvatureNumerator A B C) := by unfold curvatureNumerator; fun_prop
    exact (hcont.continuousAt.eventually_const_lt hp).exists_gt

/-- Sharp two-site criterion for a convex region on the positive linear activity axis.
The cubic in the curvature formula decreases to negative infinity there. -/
theorem twoSite_convex_region_iff {c L : ℝ} (hc : 0 ≤ c) (hL : 0 ≤ L) :
    (∃ a > 0, 0 < deriv (deriv (saturation 2 c L)) a) ↔
      2 * (1 + L * c) ^ 2 < (1 + L) * (1 + L * c ^ 2) := by
  rw [← curvature_pos_iff (show 0 < 1 + L by positivity)
    (show 0 < 1 + L * c by positivity) (show 0 < 1 + L * c ^ 2 by positivity)]
  apply exists_congr
  intro a
  apply and_congr_right
  intro ha
  rw [twoSite_curvature hc hL ha.le, div_pos_iff_of_pos_right (by positivity),
    mul_pos_iff_of_pos_left (by norm_num : (0 : ℝ) < 2)]

/-- With c = 1/2 and L = 2 a cooperative dimer is strictly concave at every
nonnegative activity, excluding an S-shaped saturation curve on this axis. -/
theorem sigmoidal_counterexample {a : ℝ} (ha : 0 ≤ a) :
    deriv (deriv (saturation 2 (1 / 2) 2)) a < 0 := by
  rw [twoSite_curvature (by norm_num) (by norm_num) ha]
  apply div_neg_of_neg_of_pos _ (by positivity)
  apply mul_neg_of_pos_of_neg (by norm_num)
  norm_num [curvatureNumerator]
  nlinarith [sq_nonneg a, pow_nonneg ha 3]

/-- Interior domain of the strictly cooperative MWC model. The natural k counts
the other sites seen by a distinguished site. -/
structure ModelAssumptions where
  k : ℕ
  c : ℝ
  L : ℝ
  a : ℝ
  other_site : 0 < k
  affinity_nonneg : 0 ≤ c
  affinities_differ : c ≠ 1
  ratio_pos : 0 < L
  activity_pos : 0 < a

theorem modelAssumptions_nonempty : Nonempty ModelAssumptions :=
  ⟨⟨1, 1 / 2, 2, 1, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩

/-- Every admissible parameter set gives interior occupancy and a Hill response
strictly above unity bounded by the oligomer size. -/
theorem modelAssumptions_bridge (m : ModelAssumptions) :
    0 < saturation (m.k + 1) m.c m.L m.a ∧ saturation (m.k + 1) m.c m.L m.a < 1 ∧
    1 < hillSlope (m.k + 1) m.c m.L m.a ∧ hillSlope (m.k + 1) m.c m.L m.a ≤ (m.k : ℝ) + 1 := by
  obtain ⟨hpos, hlt⟩ := saturation_mem_unitInterval m.k m.affinity_nonneg m.ratio_pos.le m.activity_pos
  exact ⟨hpos, hlt, (hillSlope_gt_one_iff m.k m.affinity_nonneg m.ratio_pos.le m.activity_pos).2
    ⟨m.other_site, m.ratio_pos, m.affinities_differ⟩,
    (hillSlope_bounds m.k m.affinity_nonneg m.ratio_pos.le m.activity_pos).2⟩

open Chemlib.Biochemistry.ProteinLigandBindingAdair

/-- Each occupancy class combines the relaxed and tense binomial weights.
The two conformations share a single equilibrium weight L for the whole protein. -/
theorem partition_eq_bindingPolynomial (n : ℕ) (c L a : ℝ) :
    partition n c L a =
      bindingPolynomial n (fun i => (n.choose i : ℝ) * (1 + L * c ^ i)) a := by
  unfold partition
  rw [show (1 + a) ^ n = bindingPolynomial n (independentCoefficients n 1) a by
        rw [independent_bindingPolynomial, one_mul],
    ← independent_bindingPolynomial, bindingPolynomial_expansion, bindingPolynomial_expansion,
    bindingPolynomial_expansion, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [independentCoefficients, one_pow]
  ring

/-- MWC saturation is Adair fractional occupancy for the combined two-state weights,
including at zero activity where the first moment vanishes. -/
theorem saturation_eq_fractionalOccupancy (n : ℕ) (c L a : ℝ) :
    saturation n c L a =
      fractionalOccupancy n (fun i => (n.choose i : ℝ) * (1 + L * c ^ i)) a := by
  let β := fun i => (n.choose i : ℝ) * (1 + L * c ^ i)
  have hp : partition n c L = bindingPolynomial n β :=
    funext (partition_eq_bindingPolynomial n c L)
  unfold saturation fractionalOccupancy meanOccupancy
  rw [hp, ← div_mul_eq_div_div, mul_comm (n : ℝ)]
  by_cases ha : a = 0
  · subst a
    have hz : firstMomentSum n β 0 = 0 := by
      unfold firstMomentSum weightedSum
      apply Finset.sum_eq_zero
      intro i _
      cases i <;> simp
    rw [zero_mul, hz]
  · rw [(bindingPolynomial_hasDerivAt_firstMoment n β ha).deriv, mul_div_cancel₀ _ ha]

end
end FormalChem.Biochemistry.AllostericMWCModel
