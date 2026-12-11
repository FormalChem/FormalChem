import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Goldbeter–Koshland single-site modification cycle

The unmodified and modified substrate fractions are `1-w` and `w`. With rates
in units of the phosphatase capacity, `r` is the kinase/phosphatase capacity
ratio and `a,b` are the respective Michaelis constants in units of total substrate.
The positive steady-state odds give a radical formula regular even at `r=1`.

For CAT-BIO-012 the Hill coefficient is the local logarithmic odds slope at
half response. Both constants tending to zero force this coefficient to infinity.
At fixed sum, equal constants minimize it. At fixed product `k²`, equality
maximizes it for `k ≤ 1/2`, with a tie for all pairs at `k = 1/2`.

The linear activity response is sigmoid exactly when `a*b < 1+a`. At equal
activities its value is `b/(a+b)` and its slope is `a*b*(1+a+b)/(a+b)^3`.
For `(a,b)=(t³,t)` the slope tends to zero as t decreases to zero. In the
first-order regime the ratio `a/b → k` sets the hyperbola `r/(r+k)`.
-/

namespace ChemPaperLib.Biochemistry.ZeroOrderUltrasensitivity

noncomputable section

open Filter Set
open scoped Topology

/-- Positive dimensionless activities and saturation parameters. -/
structure ModelAssumptions where
  r : ℝ
  a : ℝ
  b : ℝ
  activity_pos : 0 < r
  kinase_constant_pos : 0 < a
  phosphatase_constant_pos : 0 < b

/-- Steady state equates the two normalized Michaelis–Menten velocities. -/
def RateBalance (r a b w : ℝ) : Prop :=
  r * (1 - w) / (a + (1 - w)) = w / (b + w)

/-- Activity ratio required to maintain a given interior fraction. -/
def activity (a b w : ℝ) : ℝ := w / (b + w) * (1 + a / (1 - w))

private def odds (r a b : ℝ) : ℝ :=
  let c := 1 + a - r * (1 + b)
  (Real.sqrt (c ^ 2 + 4 * a * r * b) - c) / (2 * a)

/-- Physical steady-state fraction, expressed in terms of the positive odds root. -/
def wStar (r a b : ℝ) : ℝ := odds r a b / (1 + odds r a b)

/-- The quadratic degenerates to a linear equation when the activities agree. -/
theorem balance_iff_quadratic {r a b w : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hw : w ∈ Icc 0 1) :
    RateBalance r a b w ↔
      (1 - r) * w ^ 2 + (r * (1 - b) - 1 - a) * w + r * b = 0 := by
  unfold RateBalance
  rw [div_eq_div_iff (by linarith [hw.2]) (by linarith [hw.1])]
  constructor <;> intro h <;> linear_combination h

private theorem odds_spec {r a b : ℝ} (hr : 0 < r) (ha : 0 < a) (hb : 0 < b) :
    0 < odds r a b ∧
    a * odds r a b ^ 2 + (1 + a - r * (1 + b)) * odds r a b = r * b := by
  let c := 1 + a - r * (1 + b)
  have hp : 0 < 4 * a * r * b := by positivity
  have hd := Real.sq_sqrt (show 0 ≤ c ^ 2 + 4 * a * r * b by positivity)
  have hs := Real.sqrt_nonneg (c ^ 2 + 4 * a * r * b)
  change 0 < (√(c ^ 2 + 4 * a * r * b) - c) / (2 * a) ∧
    a * ((√(c ^ 2 + 4 * a * r * b) - c) / (2 * a)) ^ 2 +
    c * ((√(c ^ 2 + 4 * a * r * b) - c) / (2 * a)) = r * b
  constructor
  · apply div_pos _ (by positivity)
    by_contra! h
    nlinarith [mul_nonneg (show 0 ≤ c - √(c ^ 2 + 4 * a * r * b) by linarith)
      (show 0 ≤ c + √(c ^ 2 + 4 * a * r * b) by linarith)]
  · generalize √(c ^ 2 + 4 * a * r * b) = z at hd ⊢
    field_simp
    linear_combination hd

private theorem root_spec {r a b : ℝ} (hr : 0 < r) (ha : 0 < a) (hb : 0 < b) :
    wStar r a b ∈ Ioo 0 1 ∧ RateBalance r a b (wStar r a b) := by
  obtain ⟨hq, he⟩ := odds_spec hr ha hb
  have hd : 0 < 1 + odds r a b := by linarith
  have hw : wStar r a b ∈ Ioo 0 1 :=
    ⟨div_pos hq hd, (div_lt_one hd).2 (by linarith)⟩
  refine ⟨hw, (balance_iff_quadratic ha hb ⟨hw.1.le, hw.2.le⟩).2 ?_⟩
  unfold wStar
  field_simp
  linear_combination -he

private theorem balance_iff_activity {r a b w : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hw : w ∈ Ioo 0 1) : RateBalance r a b w ↔ activity a b w = r := by
  unfold RateBalance activity
  have h₁ : 0 < 1 - w := sub_pos.mpr hw.2
  have h₂ := add_pos ha h₁
  have h₃ := add_pos hb hw.1
  field_simp
  constructor <;> intro h <;> linear_combination -h

private theorem activity_mono {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    StrictMonoOn (activity a b) (Ioo 0 1) := by
  intro x hx y hy hxy
  have hf : x / (b + x) < y / (b + y) := by
    apply (div_lt_div_iff₀ (add_pos hb hx.1) (add_pos hb hy.1)).2
    nlinarith [mul_pos hb (sub_pos.mpr hxy)]
  have hg : a / (1 - x) ≤ a / (1 - y) :=
    div_le_div_of_nonneg_left ha.le (sub_pos.mpr hy.2) (by linarith)
  unfold activity
  exact mul_lt_mul_of_lt_of_le_of_nonneg_of_pos hf (by linarith)
    (div_nonneg hx.1.le (add_pos hb hx.1).le) (by positivity [sub_pos.mpr hy.2])

private theorem root_activity {r a b : ℝ} (hr : 0 < r) (ha : 0 < a) (hb : 0 < b) :
    activity a b (wStar r a b) = r :=
  (balance_iff_activity ha hb (root_spec hr ha hb).1).1 (root_spec hr ha hb).2

/-- The radical is the only interior rate-balanced fraction. -/
theorem unique_physical_root {r a b : ℝ} (hr : 0 < r) (ha : 0 < a) (hb : 0 < b) :
    wStar r a b ∈ Ioo 0 1 ∧ ∀ w ∈ Ioo 0 1, RateBalance r a b w ↔ w = wStar r a b := by
  refine ⟨(root_spec hr ha hb).1, fun w hw => ⟨fun h => ?_, fun h => h ▸ (root_spec hr ha hb).2⟩⟩
  apply (activity_mono ha hb).injOn hw (root_spec hr ha hb).1
  rw [(balance_iff_activity ha hb hw).1 h, root_activity hr ha hb]

theorem modelAssumptions_bridge (m : ModelAssumptions) :
    ∃! w, w ∈ Ioo 0 1 ∧ RateBalance m.r m.a m.b w := by
  obtain ⟨hw, hu⟩ := unique_physical_root m.activity_pos m.kinase_constant_pos m.phosphatase_constant_pos
  exact ⟨_, ⟨hw, (hu _ hw).2 rfl⟩, fun w h => (hu w h.1).1 h.2⟩

theorem modelAssumptions_nonempty : Nonempty ModelAssumptions :=
  ⟨⟨1, 1, 1, one_pos, one_pos, one_pos⟩⟩

theorem response_strictMonoOn {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    StrictMonoOn (fun r => wStar r a b) (Ioi 0) := by
  intro r hr s hs hrs
  apply ((activity_mono ha hb).lt_iff_lt (root_spec hr ha hb).1 (root_spec hs ha hb).1).1
  simpa only [root_activity hr ha hb, root_activity hs ha hb] using hrs

/-- Half activation occurs at the ratio of the two half-substrate denominators. -/
theorem half_activation {r a b : ℝ} (hr : 0 < r) (ha : 0 < a) (hb : 0 < b) :
    wStar r a b = 1 / 2 ↔ r = (1 + 2 * a) / (1 + 2 * b) := by
  have hw : (1 / 2 : ℝ) ∈ Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  have he : activity a b (1 / 2) = (1 + 2 * a) / (1 + 2 * b) := by
    unfold activity
    have hd : 0 < b + 1 / 2 := by linarith
    field_simp
    ring
  rw [eq_comm, ← (unique_physical_root hr ha hb).2 _ hw, balance_iff_activity ha hb hw, he, eq_comm]

private def slope (a b w : ℝ) : ℝ :=
  a / (1 + b) / (1 - w) ^ 2 + (b * (1 + b + a) / (1 + b)) / (b + w) ^ 2

private theorem slope_pos {a b w : ℝ} (ha : 0 < a) (hb : 0 < b) (hw : w ∈ Ioo 0 1) :
    0 < slope a b w := by
  unfold slope
  positivity [sub_pos.mpr hw.2, hw.1]

private theorem activity_deriv {a b w : ℝ} (hb : 0 < b) (hw : w ∈ Ioo 0 1) :
    HasDerivAt (activity a b) (slope a b w) w := by
  have h₁ := (sub_pos.mpr hw.2).ne'
  have h₂ := (add_pos hb hw.1).ne'
  have h₃ : 0 < 1 + b := by linarith
  have hd := (((hasDerivAt_const w (a / (1 + b))).div
    ((hasDerivAt_const w (1 : ℝ)).sub (hasDerivAt_id w)) h₁).const_add 1).sub
    ((hasDerivAt_const w (b * (1 + b + a) / (1 + b))).div ((hasDerivAt_id w).const_add b) h₂)
  apply HasDerivAt.congr_of_eventuallyEq (f := fun x => 1 + a / (1 + b) / (1 - x) -
    (b * (1 + b + a) / (1 + b)) / (b + x)) ?_
  · filter_upwards [Ioo_mem_nhds hw.1 hw.2] with x hx
    unfold activity
    field_simp [(sub_pos.mpr hx.2).ne', (add_pos hb hx.1).ne', h₃.ne']
    ring
  · convert hd using 1
    · rfl
    · simp [slope]
      ring

private theorem response_deriv {a b r : ℝ} (hr : 0 < r) (ha : 0 < a) (hb : 0 < b) :
    HasDerivAt (fun s => wStar s a b) (slope a b (wStar r a b))⁻¹ r := by
  have hw := (root_spec hr ha hb).1
  apply HasDerivAt.of_local_left_inverse (g := fun s => wStar s a b) _ (activity_deriv hb hw) (slope_pos ha hb hw).ne'
  · filter_upwards [lt_mem_nhds hr] with s hs using root_activity hs ha hb
  · have hq : ContinuousAt (fun s => odds s a b) r := by unfold odds; fun_prop
    exact hq.div (continuousAt_const.add hq) (by dsimp; linarith [(odds_spec hr ha hb).1])

/-- Both the switch value and its linear-activity slope depend on the two constants. -/
theorem equal_activity_value_and_slope {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    wStar 1 a b = b / (a + b) ∧
    deriv (fun r => wStar r a b) 1 = a * b * (1 + a + b) / (a + b) ^ 3 := by
  have hs := add_pos ha hb
  have hw : b / (a + b) ∈ Ioo 0 1 := ⟨div_pos hb hs, (div_lt_one hs).2 (by linarith)⟩
  have he : wStar 1 a b = b / (a + b) := by
    symm
    apply ((unique_physical_root one_pos ha hb).2 _ hw).1
    apply (balance_iff_quadratic ha hb ⟨hw.1.le, hw.2.le⟩).2
    field_simp
    ring
  refine ⟨he, ?_⟩
  rw [(response_deriv one_pos ha hb).deriv, he]
  have h₁ : 1 - b / (a + b) = a / (a + b) := by field_simp; ring
  have h₂ : b + b / (a + b) = b * (1 + a + b) / (a + b) := by field_simp; ring
  unfold slope
  rw [h₁, h₂, inv_eq_iff_eq_inv]
  field_simp
  ring

/-- Relative change of the modified/unmodified odds per relative activity change,
evaluated at half response (the odds equal one there). -/
def hillCoefficient (a b : ℝ) : ℝ :=
  let r := (1 + 2 * a) / (1 + 2 * b)
  r * deriv (fun s => wStar s a b / (1 - wStar s a b)) r

/-- Exact midpoint log-odds sensitivity. -/
theorem hillCoefficient_formula {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    hillCoefficient a b = (a / (1 + 2 * a) + b / (1 + 2 * b))⁻¹ := by
  have hr : 0 < (1 + 2 * a) / (1 + 2 * b) := by positivity
  let r := (1 + 2 * a) / (1 + 2 * b)
  have hhalf : wStar r a b = 1 / 2 := (half_activation hr ha hb).2 rfl
  have hw := response_deriv (r := r) hr ha hb
  have hden : 1 - wStar r a b ≠ 0 := by rw [hhalf]; norm_num
  have hodds := hw.div ((hasDerivAt_const r (1 : ℝ)).sub hw) hden
  have he : deriv (fun s => wStar s a b / (1 - wStar s a b)) r =
      4 * (slope a b (1 / 2))⁻¹ := by
    apply hodds.deriv.trans
    change ((slope a b (wStar r a b))⁻¹ * (1 - wStar r a b) -
      wStar r a b * (0 - (slope a b (wStar r a b))⁻¹)) / (1 - wStar r a b) ^ 2 = _
    rw [hhalf]
    ring
  change r * deriv (fun s => wStar s a b / (1 - wStar s a b)) r = _
  rw [he, ← mul_assoc, mul_comm r]
  dsimp [r]
  unfold slope
  have h₁ : 0 < 1 + b := by positivity
  have h₂ : 0 < b + 1 / 2 := by positivity
  have h₃ : 0 < 1 + 2 * b := by positivity
  have h₄ : 0 < 1 + 2 * a := by positivity
  have h₅ : 0 < a / (1 + 2 * a) + b / (1 + 2 * b) := by positivity
  have h₆ := slope_pos ha hb (w := 1 / 2) ⟨by norm_num, by norm_num⟩
  unfold slope at h₆
  rw [← div_eq_mul_inv, inv_eq_one_div, div_eq_div_iff h₆.ne' h₅.ne']
  field_simp
  ring

private theorem hillTerm_lt {x y : ℝ} (hx : 0 < x) (hxy : x < y) :
    x / (1 + 2 * x) < y / (1 + 2 * y) := by
  apply (div_lt_div_iff₀ (by linarith) (by linarith)).2
  nlinarith

/-- Reducing either Michaelis constant increases the midpoint sensitivity. -/
theorem hillCoefficient_strictAnti {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hac : a ≤ c) (hbd : b ≤ d) (hlt : a < c ∨ b < d) :
    hillCoefficient c d < hillCoefficient a b := by
  rw [hillCoefficient_formula (ha.trans_le hac) (hb.trans_le hbd), hillCoefficient_formula ha hb]
  have hc := ha.trans_le hac
  have hd := hb.trans_le hbd
  apply (inv_lt_inv₀ (by positivity) (by positivity)).2
  have hle {x y : ℝ} (hx : 0 < x) (h : x ≤ y) : x / (1 + 2 * x) ≤ y / (1 + 2 * y) := by
    rcases h.lt_or_eq with H | rfl
    · exact (hillTerm_lt hx H).le
    · rfl
  rcases hlt with h | h
  · exact add_lt_add_of_lt_of_le (hillTerm_lt ha h) (hle hb hbd)
  · exact add_lt_add_of_le_of_lt (hle ha hac) (hillTerm_lt hb h)

/-- Joint divergence along arbitrary positive paths approaching the origin. -/
theorem hillCoefficient_tendsto_atTop {ι : Type*} {l : Filter ι} {a b : ι → ℝ}
    (ha : Tendsto a l (𝓝[>] 0)) (hb : Tendsto b l (𝓝[>] 0)) :
    Tendsto (fun i => hillCoefficient (a i) (b i)) l atTop := by
  obtain ⟨ha, hpa⟩ := tendsto_nhdsWithin_iff.mp ha
  obtain ⟨hb, hpb⟩ := tendsto_nhdsWithin_iff.mp hb
  have term {f : ι → ℝ} (hf : Tendsto f l (𝓝 0)) :
      Tendsto (fun i => f i / (1 + 2 * f i)) l (𝓝 0) := by
    simpa [Pi.div_def] using hf.div (tendsto_const_nhds.add (tendsto_const_nhds.mul hf))
      (show (1 : ℝ) + 2 * 0 ≠ 0 by norm_num)
  apply Tendsto.congr' _ (tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr
    ⟨show Tendsto (fun i => a i / (1 + 2 * a i) + b i / (1 + 2 * b i)) l (𝓝 0) by
      simpa using (term ha).add (term hb), ?_⟩))
  · filter_upwards [hpa, hpb] with i hi hj using (hillCoefficient_formula hi hj).symm
  · filter_upwards [hpa, hpb] with i hi hj
    change 0 < a i at hi
    change 0 < b i at hj
    rw [mem_Ioi]
    positivity

private theorem hill_fixed_product {a b k : ℝ} (ha : 0 < a) (hb : 0 < b) (hk : 0 < k)
    (hp : a * b = k ^ 2) :
    hillCoefficient a b ≤ hillCoefficient k k ↔ a = b ∨ k ≤ 1 / 2 := by
  rw [hillCoefficient_formula ha hb, hillCoefficient_formula hk hk,
    inv_le_inv₀ (by positivity) (by positivity)]
  have hgap : a / (1 + 2 * a) + b / (1 + 2 * b) - (k / (1 + 2 * k) + k / (1 + 2 * k)) =
      (1 - 2 * k) * (a + b - 2 * k) / ((1 + 2 * a) * (1 + 2 * b) * (1 + 2 * k)) := by
    field_simp
    linear_combination 4 * hp
  have hden : 0 < (1 + 2 * a) * (1 + 2 * b) * (1 + 2 * k) := by positivity
  have hsum : 0 ≤ a + b - 2 * k := by
    by_contra! h
    nlinarith [mul_pos (show 0 < 2 * k - a - b by linarith) (show 0 < 2 * k + a + b by positivity),
      sq_nonneg (a - b)]
  have he : a + b - 2 * k = 0 ↔ a = b := by
    constructor
    · intro h
      nlinarith [sq_nonneg (a - b), show (a + b) ^ 2 = (2 * k) ^ 2 by rw [show a + b = 2 * k by linarith]]
    · rintro rfl
      have heq : a = k := (mul_self_inj_of_nonneg ha.le hk.le).mp (by nlinarith)
      linarith
  rw [← sub_nonneg, hgap, le_div_iff₀ hden, zero_mul]
  constructor
  · intro h
    by_cases eq : a = b
    · exact Or.inl eq
    · right
      have hpos := lt_of_le_of_ne hsum (Ne.symm (he.not.mpr eq))
      by_contra! hlt
      exact (mul_neg_of_neg_of_pos (by linarith : 1 - 2 * k < 0) hpos).not_ge h
  · rintro (eq | h)
    · rw [he.2 eq, mul_zero]
    · exact mul_nonneg (by linarith) hsum

/-- At fixed sum the symmetric choice minimizes the midpoint Hill coefficient.
The equal-sum pairs (1,1) and (1/2,3/2) strictly reverse the proposed maximum.
At fixed product k², symmetry maximizes the coefficient precisely for k ≤ 1/2
when compared with unequal pairs. -/
theorem hillCoefficient_symmetry {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (hillCoefficient ((a + b) / 2) ((a + b) / 2) ≤ hillCoefficient a b) ∧
    (hillCoefficient ((a + b) / 2) ((a + b) / 2) = hillCoefficient a b ↔ a = b) ∧
    (hillCoefficient 1 1 < hillCoefficient (1 / 2) (3 / 2)) ∧
    (∀ k > 0, a * b = k ^ 2 → (hillCoefficient a b ≤ hillCoefficient k k ↔ a = b ∨ k ≤ 1 / 2)) := by
  have hm : 0 < (a + b) / 2 := by positivity
  have H : (a + b) / 2 / (1 + 2 * ((a + b) / 2)) + (a + b) / 2 / (1 + 2 * ((a + b) / 2)) -
      (a / (1 + 2 * a) + b / (1 + 2 * b)) =
      (a - b) ^ 2 / ((1 + a + b) * (1 + 2 * a) * (1 + 2 * b)) := by
    field_simp
    ring
  have h₁ : 0 < a / (1 + 2 * a) + b / (1 + 2 * b) := by positivity
  have h₂ : 0 < (a + b) / 2 / (1 + 2 * ((a + b) / 2)) + (a + b) / 2 / (1 + 2 * ((a + b) / 2)) := by positivity
  refine ⟨?_, ?_, ?_, fun k hk h => hill_fixed_product ha hb hk h⟩ <;>
    try rw [hillCoefficient_formula hm hm, hillCoefficient_formula ha hb]
  · have hn : 0 ≤ (a - b) ^ 2 / ((1 + a + b) * (1 + 2 * a) * (1 + 2 * b)) := by positivity
    exact (inv_le_inv₀ h₂ h₁).2 (by linarith)
  · rw [inv_inj]
    constructor
    · intro h
      rw [h, sub_self, eq_comm, div_eq_zero_iff] at H
      rcases H with z | z
      · nlinarith
      · have : 0 < (1 + a + b) * (1 + 2 * a) * (1 + 2 * b) := by positivity
        linarith
    · rintro rfl
      ring_nf
  · rw [hillCoefficient_formula one_pos one_pos, hillCoefficient_formula (by norm_num) (by norm_num)]
    norm_num

/-- The exact slope criterion at equal activities. Equal or proportionally
shrinking constants satisfy it, while arbitrary positive paths need not. -/
theorem switch_slope_diverges_iff {ι : Type*} {l : Filter ι} {a b : ι → ℝ}
    (ha : Tendsto a l (𝓝[>] 0)) (hb : Tendsto b l (𝓝[>] 0)) :
    Tendsto (fun i => deriv (fun r => wStar r (a i) (b i)) 1) l atTop ↔
    Tendsto (fun i => a i * b i / (a i + b i) ^ 3) l atTop := by
  obtain ⟨ha, hpa⟩ := tendsto_nhdsWithin_iff.mp ha
  obtain ⟨hb, hpb⟩ := tendsto_nhdsWithin_iff.mp hb
  have hf : Tendsto (fun i => 1 + a i + b i) l (𝓝 1) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add ha).add hb
  have he : (fun i => deriv (fun r => wStar r (a i) (b i)) 1) =ᶠ[l]
      fun i => (a i * b i / (a i + b i) ^ 3) * (1 + a i + b i) := by
    filter_upwards [hpa, hpb] with i hi hj
    rw [(equal_activity_value_and_slope hi hj).2]
    ring
  rw [tendsto_congr' he]
  constructor
  · intro h
    have H := h.atTop_mul_pos one_pos (by simpa using hf.inv₀ one_ne_zero)
    apply H.congr'
    filter_upwards [hpa, hpb] with i hi hj
    change 0 < a i at hi
    change 0 < b i at hj
    change _ * (1 + a i + b i)⁻¹ = _
    field_simp
  · exact fun h => h.atTop_mul_pos one_pos hf

/-- The slope diverges along every fixed positive ray. It tends to zero on
the asymmetric path (t³,t), even as the midpoint Hill coefficient diverges. -/
theorem switch_slope_path_examples {c : ℝ} (hc : 0 < c) :
    Tendsto (fun t => deriv (fun r => wStar r (c * t) t) 1) (𝓝[>] 0) atTop ∧
    Tendsto (fun t => deriv (fun r => wStar r (t ^ 3) t) 1) (𝓝[>] 0) (𝓝 0) := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hp : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  have hk : Tendsto (fun t : ℝ => c * t) (𝓝[>] 0) (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨by simpa using (tendsto_const_nhds (x := c)).mul ht, hp.mono fun t h => mul_pos hc h⟩
  constructor
  · apply (switch_slope_diverges_iff hk tendsto_id).2
    have h := tendsto_inv_nhdsGT_zero.const_mul_atTop (show 0 < c / (1 + c) ^ 3 by positivity)
    apply h.congr'
    filter_upwards [hp] with t h
    change c / (1 + c) ^ 3 * t⁻¹ = _
    have ht' : c * t + t = (1 + c) * t := by ring
    simp only [id_eq]
    rw [ht']
    field_simp
  · have h : Tendsto (fun t : ℝ => t * (1 + t ^ 3 + t) / (1 + t ^ 2) ^ 3) (𝓝[>] 0) (𝓝 0) := by
      have hcont : ContinuousAt (fun t : ℝ => t * (1 + t ^ 3 + t) / (1 + t ^ 2) ^ 3) 0 := by
        fun_prop (disch := norm_num)
      simpa [Function.comp_def] using hcont.tendsto.comp ht
    apply h.congr'
    filter_upwards [hp] with t ht
    rw [(equal_activity_value_and_slope (pow_pos ht 3) ht).2]
    have he : t ^ 3 + t = (1 + t ^ 2) * t := by ring
    rw [he]
    field_simp

/-- Pointwise step limits on both sides of the activity threshold. -/
theorem zero_order_step {ι : Type*} {l : Filter ι} {a b : ι → ℝ} {r : ℝ} (hr : 0 < r)
    (ha : Tendsto a l (𝓝[>] 0)) (hb : Tendsto b l (𝓝[>] 0)) :
    (r < 1 → Tendsto (fun i => wStar r (a i) (b i)) l (𝓝 0)) ∧
    (1 < r → Tendsto (fun i => wStar r (a i) (b i)) l (𝓝 1)) := by
  obtain ⟨ha, hpa⟩ := tendsto_nhdsWithin_iff.mp ha
  obtain ⟨hb, hpb⟩ := tendsto_nhdsWithin_iff.mp hb
  constructor
  · intro h
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (show Tendsto (fun i => r * b i / (1 - r)) l (𝓝 0) by simpa using (hb.const_mul r).div_const (1 - r))
    · filter_upwards [hpa, hpb] with i hi hj using (root_spec hr hi hj).1.1.le
    · filter_upwards [hpa, hpb] with i hi hj
      obtain ⟨hw, hbal⟩ := root_spec hr hi hj
      have he := (balance_iff_quadratic hi hj ⟨hw.1.le, hw.2.le⟩).1 hbal
      apply (le_div_iff₀ (sub_pos.mpr h)).2
      apply le_of_mul_le_mul_right (a := 1 - wStar r (a i) (b i)) _ (sub_pos.mpr hw.2)
      nlinarith only [he, mul_nonneg (le_of_lt hi) hw.1.le]
  · intro h
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (show Tendsto (fun i => 1 - a i / (r - 1)) l (𝓝 1) by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (ha.div_const (r - 1))) tendsto_const_nhds
    · filter_upwards [hpa, hpb] with i hi hj
      obtain ⟨hw, hbal⟩ := root_spec hr hi hj
      have he := (balance_iff_quadratic hi hj ⟨hw.1.le, hw.2.le⟩).1 hbal
      suffices hbound : 1 - wStar r (a i) (b i) ≤ a i / (r - 1) by linarith
      apply (le_div_iff₀ (sub_pos.mpr h)).2
      apply le_of_mul_le_mul_right (a := wStar r (a i) (b i)) _ hw.1
      nlinarith only [he, mul_nonneg (mul_nonneg hr.le (le_of_lt hj)) (sub_nonneg.mpr hw.2.le)]
    · filter_upwards [hpa, hpb] with i hi hj using (root_spec hr hi hj).1.2.le

/-- First-order response when the phosphatase constant grows and the relative
kinase constant approaches k. The converse makes the scale condition necessary.
At r=1, paths (t,t) and (2t,t) give respectively 1/2 and 1/3 for all t>0. -/
theorem first_order_michaelian {ι : Type*} {l : Filter ι} {a b : ι → ℝ} {r k : ℝ}
    (hr : 0 < r) (hk : 0 ≤ k) (ha : ∀ᶠ i in l, 0 < a i) (hb : Tendsto b l atTop) :
    Tendsto (fun i => wStar r (a i) (b i)) l (𝓝 (r / (r + k))) ↔
    Tendsto (fun i => a i / b i) l (𝓝 k) := by
  let w := fun i => wStar r (a i) (b i)
  have hp := hb.eventually_gt_atTop 0
  have hw : ∀ᶠ i in l, w i ∈ Ioo 0 1 := by
    filter_upwards [ha, hp] with i hi hj using (root_spec hr hi hj).1
  have hsmall : Tendsto (fun i => w i * (1 - w i) / b i) l (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (tendsto_inv_atTop_zero.comp hb)
    · filter_upwards [hw, hp] with i h p using div_nonneg (mul_nonneg h.1.le (sub_nonneg.mpr h.2.le)) p.le
    · filter_upwards [hw, hp] with i h p
      change _ ≤ (b i)⁻¹
      rw [← one_div]
      apply div_le_div_of_nonneg_right _ p.le
      nlinarith [sq_nonneg (w i), h.2]
  let n := fun i => r + (r - 1) * (w i * (1 - w i) / b i)
  have hn : Tendsto n l (𝓝 r) := by
    simpa [n] using (tendsto_const_nhds (x := r)).add (hsmall.const_mul (r - 1))
  have he : ∀ᶠ i in l, n i = w i * (r + a i / b i) := by
    filter_upwards [ha, hp, hw] with i hi hj h
    have hbal := (balance_iff_quadratic hi hj ⟨h.1.le, h.2.le⟩).1 (root_spec hr hi hj).2
    change (1 - r) * w i ^ 2 + (r * (1 - b i) - 1 - a i) * w i + r * b i = 0 at hbal
    unfold n
    field_simp
    linear_combination hbal
  have hsum := add_pos_of_pos_of_nonneg hr hk
  constructor
  · intro hresp
    have hlim := (hn.div hresp (div_pos hr hsum).ne').sub (tendsto_const_nhds (x := r))
    have cancel : r / (r / (r + k)) - r = k := by field_simp; ring
    rw [cancel] at hlim
    apply hlim.congr'
    filter_upwards [he, hw] with i H h
    change n i / w i - r = _
    rw [H, mul_div_cancel_left₀ _ h.1.ne']
    ring
  · intro hratio
    apply (hn.div ((tendsto_const_nhds (x := r)).add hratio) hsum.ne').congr'
    filter_upwards [he, ha, hp] with i H hi hj
    change n i / (r + a i / b i) = w i
    exact (div_eq_iff (show 0 < r + a i / b i by positivity).ne').2 H

/-- Second derivative with respect to the linear activity ratio. -/
def responseCurvature (a b : ℝ) := deriv (deriv (fun r => wStar r a b))

private def curvatureNumerator (a b w : ℝ) :=
  a * (b + w) ^ 3 - b * (1 + b + a) * (1 - w) ^ 3

set_option maxHeartbeats 800000 in
private theorem curvature_formula {r a b : ℝ} (hr : 0 < r) (ha : 0 < a) (hb : 0 < b) :
    let w := wStar r a b
    responseCurvature a b r =
      -2 * curvatureNumerator a b w / ((1 + b) * (1 - w) ^ 3 * (b + w) ^ 3 * (slope a b w) ^ 3) := by
  let w := wStar r a b
  have hw : w ∈ Ioo 0 1 := (root_spec hr ha hb).1
  have hs := slope_pos ha hb hw
  have h₁ := sub_pos.mpr hw.2
  have h₂ := add_pos hb hw.1
  let d := 2 * a / (1 + b) / (1 - w) ^ 3 - 2 * (b * (1 + b + a)) / (1 + b) / (b + w) ^ 3
  have hd : HasDerivAt (slope a b) d w := by
    have hd₁ := ((hasDerivAt_const w (a / (1 + b))).div
      (((hasDerivAt_const w (1 : ℝ)).sub (hasDerivAt_id w)).pow 2) (pow_ne_zero 2 h₁.ne'))
    have hd₂ := ((hasDerivAt_const w (b * (1 + b + a) / (1 + b))).div
      (((hasDerivAt_id w).const_add b).pow 2) (pow_ne_zero 2 h₂.ne'))
    convert hd₁.add hd₂ using 1
    · rfl
    · dsimp [d]
      field_simp
      ring
  have hcomp : HasDerivAt (fun s => slope a b (wStar s a b)) (d * (slope a b w)⁻¹) r :=
    HasDerivAt.comp (h₂ := slope a b) (h := fun s => wStar s a b) r hd (response_deriv hr ha hb)
  have hdw := hcomp.inv hs.ne'
  have he : deriv (fun s => wStar s a b) =ᶠ[𝓝 r] fun s => (slope a b (wStar s a b))⁻¹ := by
    filter_upwards [lt_mem_nhds hr] with s h using (response_deriv h ha hb).deriv
  change responseCurvature a b r = -2 * curvatureNumerator a b w /
    ((1 + b) * (1 - w) ^ 3 * (b + w) ^ 3 * (slope a b w) ^ 3)
  unfold responseCurvature
  rw [(hdw.congr_of_eventuallyEq he).deriv]
  change -(d * (slope a b w)⁻¹) / (slope a b w) ^ 2 = _
  unfold d curvatureNumerator
  field_simp

/-- Precisely when a*b < 1+a there is a change from positive to negative
curvature on the positive linear activity axis. Otherwise curvature is negative
throughout; (a,b)=(1,2) is an explicit nonsigmoidal example. -/
theorem response_shape {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (a * b < 1 + a → ∃ s > 0, responseCurvature a b s = 0 ∧
      (∀ r ∈ Ioo 0 s, 0 < responseCurvature a b r) ∧
      (∀ r > s, responseCurvature a b r < 0)) ∧
    (1 + a ≤ a * b → ∀ r > 0, responseCurvature a b r < 0) := by
  have hm : StrictMono (curvatureNumerator a b) := by
    intro x y hxy
    have hc : StrictMono (fun t : ℝ => t ^ 3) := (show Odd 3 by decide).strictMono_pow
    exact sub_lt_sub (mul_lt_mul_of_pos_left (hc (show b + x < b + y by linarith)) ha)
      (mul_lt_mul_of_pos_left (hc (show 1 - y < 1 - x by linarith)) (by positivity))
  have hzero : curvatureNumerator a b 0 = b * (1 + b) * (a * b - 1 - a) := by unfold curvatureNumerator; ring
  have hone : 0 < curvatureNumerator a b 1 := by simp [curvatureNumerator]; positivity
  have hden {r : ℝ} (hr : 0 < r) :
      0 < (1 + b) * (1 - wStar r a b) ^ 3 * (b + wStar r a b) ^ 3 * (slope a b (wStar r a b)) ^ 3 := by
    obtain ⟨hw, _⟩ := root_spec hr ha hb
    positivity [sub_pos.mpr hw.2, hw.1, slope_pos ha hb hw]
  constructor
  · intro h
    have hneg : curvatureNumerator a b 0 < 0 := by
      rw [hzero]
      exact mul_neg_of_pos_of_neg (by positivity) (by linarith)
    obtain ⟨u, hu, he⟩ := intermediate_value_Icc (zero_le_one : (0 : ℝ) ≤ 1)
      (f := curvatureNumerator a b) (by unfold curvatureNumerator; fun_prop) ⟨hneg.le, hone.le⟩
    have hu' : u ∈ Ioo 0 1 := ⟨hm.lt_iff_lt.mp (he ▸ hneg), hm.lt_iff_lt.mp (he ▸ hone)⟩
    let s := activity a b u
    have hs : 0 < s := by unfold s activity; positivity [hu'.1, sub_pos.mpr hu'.2]
    have hw : wStar s a b = u := by
      symm
      exact ((unique_physical_root hs ha hb).2 u hu').1 ((balance_iff_activity ha hb hu').2 rfl)
    refine ⟨s, hs, ?_, ?_, ?_⟩
    · rw [curvature_formula hs ha hb]
      simp [hw, he]
    · intro r hr
      have hlt : curvatureNumerator a b (wStar r a b) < curvatureNumerator a b (wStar s a b) :=
        hm (response_strictMonoOn ha hb (show r ∈ Ioi 0 from hr.1) hs hr.2)
      rw [hw, he] at hlt
      rw [curvature_formula hr.1 ha hb]
      exact div_pos (by linarith) (hden hr.1)
    · intro r hr
      have hlt : curvatureNumerator a b (wStar s a b) < curvatureNumerator a b (wStar r a b) :=
        hm (response_strictMonoOn ha hb (show s ∈ Ioi 0 from hs) (hs.trans hr) hr)
      rw [hw, he] at hlt
      rw [curvature_formula (hs.trans hr) ha hb]
      exact div_neg_of_neg_of_pos (by linarith) (hden (hs.trans hr))
  · intro h r hr
    have hn : 0 ≤ curvatureNumerator a b 0 := by
      rw [hzero]
      exact mul_nonneg (by positivity) (by linarith)
    have hp := hn.trans_lt (hm (root_spec hr ha hb).1.1)
    rw [curvature_formula hr ha hb]
    exact div_neg_of_neg_of_pos (by linarith) (hden hr)

end
end ChemPaperLib.Biochemistry.ZeroOrderUltrasensitivity
