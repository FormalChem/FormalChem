module

public import Mathlib.Analysis.Convex.Slope
public import Chemlib.ChemicalEngineering.BubbleDewPoint
public import FormalChem.ChemicalEngineering.Separations

/-! # McCabe–Thiele graphical stage construction for binary distillation

Reference: McCabe & Thiele, *Ind. Eng. Chem.* **17** (1925) 605–608.

We work with a binary mixture of constant relative volatility `1 < α`. The equilibrium vapor
fraction `yStar α x = α x / (1 + (α - 1) x)` and its inverse liquid fraction
`xStar α y = y / (α - (α - 1) y)` are strictly increasing bijections of `[0,1]`, with
`x < yStar α x` on `(0,1)`; these reuse the constant-relative-volatility content of
`BubbleDewPoint` (see `yStar_eq_relativeVolatility_vapor`).

Under constant molar overflow, the two operating lines meet on the vertical feed line at
the saturated-liquid feed fraction. This intersection is an equilibrium pinch at minimum reflux.
The graphical recursion starts at the distillate and counts the first equilibrium contact as
stage one. The first passage at or below the specified bottoms gives the whole-stage count.

The integer stage count is antitone in reflux. The initial state and first contact are
independent of reflux. Strict improvement starts at the second contact while the compared
columns are still operating. At total reflux, Fenske's logarithmic value is a real stage
requirement; the whole-stage count rounds it up.

## Physical Scope
- Quantities use the units and types declared by this module.
- Positivity and regularity hypotheses mark its admissible regime.
- Equations follow the stated coordinates and constitutive conventions.
- Results cover the finite or asymptotic regime in their hypotheses.
- Behavior outside those hypotheses is not inferred by these results.
-/

@[expose] public section

namespace FormalChem.ChemicalEngineering.McCabeThiele

open Chemlib.ChemicalEngineering FormalChem.ChemicalEngineering

noncomputable section

/-- Equilibrium vapor mole fraction at constant relative volatility `α`. -/
def yStar (α x : ℝ) : ℝ := α * x / (1 + (α - 1) * x)

/-- Inverse equilibrium: liquid mole fraction in equilibrium with vapor `y`. -/
def xStar (α y : ℝ) : ℝ := y / (α - (α - 1) * y)

/-- Odds transform `x/(1-x)`, in which equilibrium is multiplication by `α`. -/
def oddsRatio (x : ℝ) : ℝ := x / (1 - x)

variable {α : ℝ}

/-- Positivity of the vapor-curve denominator. -/
theorem yStar_denom_pos (hα : 1 < α) {x : ℝ} (hx : 0 ≤ x) : 0 < 1 + (α - 1) * x := by
  nlinarith

/-- Positivity of the inverse-curve denominator. -/
theorem xStar_denom_pos (hα : 1 < α) {y : ℝ} (hy : y ≤ 1) : 0 < α - (α - 1) * y := by
  nlinarith

/-- Vapor composition at zero liquid fraction. -/
@[simp] theorem yStar_zero (α : ℝ) : yStar α 0 = 0 := by simp [yStar]

/-- Liquid composition at zero vapor fraction. -/
@[simp] theorem xStar_zero (α : ℝ) : xStar α 0 = 0 := by simp [xStar]

/-- Vapor composition at unit liquid fraction. -/
theorem yStar_one (hα : 1 < α) : yStar α 1 = 1 := by
  rw [yStar, show (1:ℝ) + (α - 1) * 1 = α by ring, mul_one, div_self (ne_of_gt (by linarith))]

/-- Liquid composition at unit vapor fraction. -/
theorem xStar_one : xStar α 1 = 1 := by
  rw [xStar, show α - (α - 1) * 1 = 1 by ring, div_one]

/-- The vapor fraction is nonnegative. -/
theorem yStar_nonneg (hα : 1 < α) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ yStar α x :=
  div_nonneg (by nlinarith) (yStar_denom_pos hα hx).le

/-- The vapor fraction is at most one. -/
theorem yStar_le_one (hα : 1 < α) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : yStar α x ≤ 1 := by
  rw [yStar, div_le_one (yStar_denom_pos hα hx0)]; nlinarith

/-- The liquid fraction is nonnegative. -/
theorem xStar_nonneg (hα : 1 < α) {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) : 0 ≤ xStar α y :=
  div_nonneg hy0 (xStar_denom_pos hα hy1).le

/-- The liquid fraction is at most one. -/
theorem xStar_le_one (hα : 1 < α) {y : ℝ} (hy1 : y ≤ 1) : xStar α y ≤ 1 := by
  rw [xStar, div_le_one (xStar_denom_pos hα hy1)]; nlinarith

/-- `xStar` inverts `yStar` on the nonnegative liquid fractions. -/
theorem xStar_yStar (hα : 1 < α) {x : ℝ} (hx : 0 ≤ x) : xStar α (yStar α x) = x := by
  have _hd : (0 : ℝ) < 1 + (α - 1) * x := yStar_denom_pos hα hx
  have _ha : (0 : ℝ) < α := by linarith
  have hden2 : α - (α - 1) * yStar α x = α / (1 + (α - 1) * x) := by
    rw [yStar]; field_simp; ring
  rw [xStar, hden2, yStar]
  field_simp

/-- `yStar` inverts `xStar` on the vapor fractions at most `1`. -/
theorem yStar_xStar (hα : 1 < α) {y : ℝ} (hy : y ≤ 1) : yStar α (xStar α y) = y := by
  have hd : (0 : ℝ) < α - (α - 1) * y := xStar_denom_pos hα hy
  have _ha : (0 : ℝ) < α := by linarith
  have hden2 : 1 + (α - 1) * xStar α y = α / (α - (α - 1) * y) := by
    rw [xStar]; field_simp; ring
  rw [yStar, hden2, xStar]
  field_simp
  rw [mul_div_assoc, div_self (ne_of_gt (show (0 : ℝ) < α - y * (α - 1) by nlinarith)), mul_one]

/-- The vapor equilibrium curve increases strictly. -/
theorem yStar_strictMonoOn (hα : 1 < α) : StrictMonoOn (yStar α) (Set.Ici 0) := by
  intro a ha b hb hab
  rw [yStar, yStar, div_lt_div_iff₀ (yStar_denom_pos hα ha) (yStar_denom_pos hα hb)]
  nlinarith [ha, mul_pos (sub_pos.mpr hα) (sub_pos.mpr hab)]

/-- The inverse equilibrium curve increases strictly. -/
theorem xStar_strictMonoOn (hα : 1 < α) : StrictMonoOn (xStar α) (Set.Iic 1) := by
  intro a ha b hb hab
  rw [xStar, xStar, div_lt_div_iff₀ (xStar_denom_pos hα ha) (xStar_denom_pos hα hb)]
  nlinarith [mul_pos (sub_pos.mpr hα) (sub_pos.mpr hab)]

/-- Equilibrium enrichment: the vapor is richer than the liquid strictly inside `(0,1)`. -/
theorem yStar_gt_self (hα : 1 < α) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) : x < yStar α x := by
  rw [yStar, lt_div_iff₀ (yStar_denom_pos hα hx0.le)]
  nlinarith [mul_pos (mul_pos (sub_pos.mpr hα) hx0) (sub_pos.mpr hx1)]

/-- The vapor curve preserves the unit interval. -/
theorem yStar_mapsTo (hα : 1 < α) : Set.MapsTo (yStar α) (Set.Icc 0 1) (Set.Icc 0 1) :=
  fun _ hx => ⟨yStar_nonneg hα hx.1, yStar_le_one hα hx.1 hx.2⟩

/-- The inverse curve preserves the unit interval. -/
theorem xStar_mapsTo (hα : 1 < α) : Set.MapsTo (xStar α) (Set.Icc 0 1) (Set.Icc 0 1) :=
  fun _ hy => ⟨xStar_nonneg hα hy.1 hy.2, xStar_le_one hα hy.2⟩

/-- `yStar α` is a strictly increasing bijection of `[0,1]` with analytic inverse `xStar α`. -/
theorem yStar_bijOn (hα : 1 < α) : Set.BijOn (yStar α) (Set.Icc 0 1) (Set.Icc 0 1) :=
  Set.InvOn.bijOn ⟨fun _ hx => xStar_yStar hα hx.1, fun _ hy => yStar_xStar hα hy.2⟩
    (yStar_mapsTo hα) (xStar_mapsTo hα)

/-- In the odds coordinate `x/(1-x)` the inverse equilibrium is division by `α`. -/
theorem oddsRatio_xStar (hα : 1 < α) {y : ℝ} (hy1 : y < 1) :
    oddsRatio (xStar α y) = oddsRatio y / α := by
  have hD : (0 : ℝ) < α - (α - 1) * y := xStar_denom_pos hα hy1.le
  have _h1y : (0 : ℝ) < 1 - y := by linarith
  have _ha : (0 : ℝ) < α := by linarith
  have hsub : (1:ℝ) - xStar α y = α * (1 - y) / (α - (α - 1) * y) := by
    rw [xStar, eq_comm, div_eq_iff hD.ne', sub_mul, one_mul, div_mul_cancel₀ _ hD.ne']
    ring
  unfold oddsRatio
  rw [hsub, xStar, div_div_div_cancel_right₀ hD.ne', div_div, mul_comm (1 - y) α]

/-- Expansion identity for the inverse equilibrium: `xStar` has slope `α/den²`. -/
theorem xStar_sub (hα : 1 < α) {a b : ℝ} (ha : a ≤ 1) (hb : b ≤ 1) :
    xStar α a - xStar α b = α * (a - b) / ((α - (α - 1) * a) * (α - (α - 1) * b)) := by
  have hda : (0 : ℝ) < α - (α - 1) * a := xStar_denom_pos hα ha
  have hdb : (0 : ℝ) < α - (α - 1) * b := xStar_denom_pos hα hb
  rw [xStar, xStar, div_sub_div _ _ hda.ne' hdb.ne']
  congr 1
  ring

/-- `xStar` expands differences at least by factor `1/α`: a quantitative Lipschitz-below bound. -/
theorem xStar_sub_ge (hα : 1 < α) {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b)
    (hab : b ≤ a) : (a - b) / α ≤ xStar α a - xStar α b := by
  have hb1 : b ≤ 1 := hab.trans ha1
  have hda : (0 : ℝ) < α - (α - 1) * a := xStar_denom_pos hα ha1
  have hdb : (0 : ℝ) < α - (α - 1) * b := xStar_denom_pos hα hb1
  have ha : (0 : ℝ) < α := by linarith
  have hDaα : α - (α - 1) * a ≤ α := by nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ α - 1) ha0]
  have hDbα : α - (α - 1) * b ≤ α := by nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ α - 1) hb0]
  have hprod : (α - (α - 1) * a) * (α - (α - 1) * b) ≤ α * α :=
    mul_le_mul hDaα hDbα hdb.le ha.le
  rw [xStar_sub hα ha1 hb1, div_le_div_iff₀ ha (mul_pos hda hdb)]
  nlinarith [mul_le_mul_of_nonneg_left hprod (show (0 : ℝ) ≤ a - b by linarith)]

private theorem chord_gap (hα : 1 < α) {a x b : ℝ} (ha : 0 ≤ a) (hax : a ≤ x) (hxb : x ≤ b) :
    (b - a) * yStar α x - ((b - x) * yStar α a + (x - a) * yStar α b)
      = α * (α - 1) * (x - a) * (b - x) * (b - a)
        / ((1 + (α - 1) * a) * (1 + (α - 1) * x) * (1 + (α - 1) * b)) := by
  have hda : (0 : ℝ) < 1 + (α - 1) * a := yStar_denom_pos hα ha
  have hdx : (0 : ℝ) < 1 + (α - 1) * x := yStar_denom_pos hα (ha.trans hax)
  have hdb : (0 : ℝ) < 1 + (α - 1) * b := yStar_denom_pos hα (ha.trans (hax.trans hxb))
  rw [yStar, yStar, yStar, ← mul_div_assoc, ← mul_div_assoc, ← mul_div_assoc,
      div_add_div _ _ hda.ne' hdb.ne', div_sub_div _ _ hdx.ne' (mul_pos hda hdb).ne',
      div_eq_div_iff (mul_pos hdx (mul_pos hda hdb)).ne' (mul_pos (mul_pos hda hdx) hdb).ne']
  ring

/-- Strict chord inequality for the equilibrium curve on the physical interval. -/
theorem yStar_strict_chord (hα : 1 < α) {a x b : ℝ} (ha : 0 ≤ a) (hax : a < x) (hxb : x < b) :
    (b-x)*yStar α a + (x-a)*yStar α b < (b-a)*yStar α x := by
  apply sub_pos.mp
  rw [chord_gap hα ha hax.le hxb.le]
  have hnum := mul_pos (mul_pos (zero_lt_one.trans hα) (sub_pos.mpr hα)) (sub_pos.mpr hax)
  exact div_pos (mul_pos (mul_pos hnum (sub_pos.mpr hxb)) (sub_pos.mpr (hax.trans hxb)))
    (mul_pos (mul_pos (yStar_denom_pos hα ha) (yStar_denom_pos hα (ha.trans hax.le)))
      (yStar_denom_pos hα (ha.trans (hax.trans hxb).le)))

/-- Strict concavity of the equilibrium curve. -/
theorem yStar_strictConcaveOn (hα : 1 < α) : StrictConcaveOn ℝ (Set.Ici 0) (yStar α) := by
  apply strictConcaveOn_of_slope_strict_anti_adjacent (convex_Ici _)
  intro a x b ha _ hax hxb
  rw [div_lt_div_iff₀ (sub_pos.mpr hxb) (sub_pos.mpr hax)]
  linarith only [yStar_strict_chord hα ha hax hxb]

/-- Concavity inequality for the equilibrium curve. -/
theorem yStar_concave (hα : 1 < α) {a x b : ℝ} (ha : 0 ≤ a) (hax : a ≤ x) (hxb : x ≤ b) :
    (b - x) * yStar α a + (x - a) * yStar α b ≤ (b - a) * yStar α x := by
  rcases hax.eq_or_lt with rfl | hax
  · simp
  rcases hxb.eq_or_lt with rfl | hxb
  · simp
  exact (yStar_strict_chord hα ha hax hxb).le

/-- The binary Raoult–Dalton model in `BubbleDewPoint` gives the constant-volatility curve. -/
theorem yStar_eq_relativeVolatility_vapor
    (n : Chemlib.ChemicalEngineering.BubbleDewPoint.BubbleDewSystem Bool)
    (hx0 : 0 < n.x true) (hx1 : n.x true < 1) (hyf : 0 < n.y false)
    (hα : 1 < n.sat true / n.sat false) :
    n.y true = yStar (n.sat true / n.sat false) (n.x true) := by
  set α := n.sat true / n.sat false
  have hxf : 0 < n.x false := by
    have h := n.liquid_sum; rw [Fintype.sum_bool] at h; linarith
  have hrv := Chemlib.ChemicalEngineering.BubbleDewPoint.relative_volatility n true false hx0 hxf
  have hxsum := n.liquid_sum; rw [Fintype.sum_bool] at hxsum
  have hyf' : n.y false = 1 - n.y true := by
    have h := n.vapor_sum; rw [Fintype.sum_bool] at h; linarith
  have hxf' : n.x false = 1 - n.x true := by linarith
  have h1x : (0 : ℝ) < 1 - n.x true := by linarith
  have h1y : (0 : ℝ) < 1 - n.y true := by rw [← hyf']; exact hyf
  rw [hxf', hyf'] at hrv
  field_simp [hx0.ne', h1x.ne', h1y.ne'] at hrv
  rw [yStar, eq_div_iff (yStar_denom_pos hα hx0.le).ne']
  linear_combination hrv

/-- Binary column with saturated liquid feed, a total condenser, and constant relative volatility.
-/
structure Column where
  /-- Relative volatility. -/
  vol : ℝ
  /-- Bottoms mole fraction. -/
  bottoms : ℝ
  /-- Feed mole fraction. -/
  feed : ℝ
  /-- Distillate mole fraction. -/
  distillate : ℝ
  vol_gt_one : 1 < vol
  bottoms_pos : 0 < bottoms
  bottoms_lt_feed : bottoms < feed
  feed_lt_distillate : feed < distillate
  distillate_lt_one : distillate < 1

namespace Column

variable (c : Column)

private theorem bd : c.bottoms < c.distillate := c.bottoms_lt_feed.trans c.feed_lt_distillate
private theorem feed_pos : 0 < c.feed := c.bottoms_pos.trans c.bottoms_lt_feed
private theorem feed_lt_one : c.feed < 1 := c.feed_lt_distillate.trans c.distillate_lt_one
private theorem feed_gap : c.feed < yStar c.vol c.feed :=
  yStar_gt_self c.vol_gt_one c.feed_pos c.feed_lt_one

/-- Distillate-to-vapor flow ratio D/V under constant molar overflow. Zero is total reflux. -/
def weight (R : ℝ) := 1 / (R + 1)

/-- Feed-pinch threshold. A negative value means every nonnegative reflux clears the feed pinch. -/
def minReflux := (c.distillate - yStar c.vol c.feed) / (yStar c.vol c.feed - c.feed)

private def spanRatio := (c.distillate - c.feed) / (c.feed - c.bottoms)

private theorem span_pos : 0 < c.spanRatio :=
  div_pos (sub_pos.mpr c.feed_lt_distillate) (sub_pos.mpr c.bottoms_lt_feed)

private theorem span_feed : (c.feed - c.bottoms) * c.spanRatio = c.distillate - c.feed := by
  unfold spanRatio
  field_simp [(sub_pos.mpr c.bottoms_lt_feed).ne']

/-- Rectifying operating line. -/
def rect (t x : ℝ) := x + t * (c.distillate - x)
/-- Stripping operating line. -/
@[no_expose] def strip (t x : ℝ) := x + t * ((x - c.bottoms) * c.spanRatio)
/-- Lower envelope of the rectifying and stripping lines. -/
def operating (t x : ℝ) := min (c.rect t x) (c.strip t x)

/-- Rectifying balance in reflux coordinates. -/
theorem rect_balance {R : ℝ} (hR : 0 ≤ R) (x : ℝ) :
    c.rect (weight R) x = R/(R+1)*x + c.distillate/(R+1) := by
  unfold rect weight
  field_simp [show R+1 ≠ 0 by linarith]
  ring

/-- Total and light-component balances above a plate, with reflux L and product flow D. -/
theorem rect_of_flow_balances {L D V x y : ℝ} (hL : 0 ≤ L) (hD : 0 < D)
    (htotal : V = L + D) (hlight : V * y = L * x + D * c.distillate) :
    y = c.rect (weight (L / D)) x := by
  have hV : 0 < L + D := add_pos_of_nonneg_of_pos hL hD
  have hw : weight (L / D) = D / (L + D) := by
    unfold weight
    rw [div_add_one hD.ne', one_div, inv_div]
  rw [hw, rect]
  field_simp [hV.ne']
  subst V
  linear_combination hlight

/-- For a saturated liquid feed the vapor flow V is unchanged across the feed.
Overall product balance determines W/D, and the stripping balance determines y. -/
theorem strip_of_flow_balances {L D W V x y : ℝ} (hL : 0 ≤ L) (hD : 0 < D)
    (hV : V = L + D)
    (hproducts : D * c.distillate + W * c.bottoms = (D + W) * c.feed)
    (hlight : V * y = (V + W) * x - W * c.bottoms) :
    y = c.strip (weight (L/D)) x := by
  have hv := add_pos_of_nonneg_of_pos hL hD
  have hs : D * c.spanRatio = W := by
    unfold spanRatio
    rw [← mul_div_assoc, div_eq_iff (sub_pos.mpr c.bottoms_lt_feed).ne']
    linarith only [hproducts]
  have hw : weight (L/D) = D/(L+D) := by
    unfold weight
    rw [div_add_one hD.ne', one_div, inv_div]
  subst V
  rw [strip, hw]
  field_simp [hv.ne']
  linear_combination hlight + (c.bottoms-x)*hs

/-- Slope of the rectifying line. -/
theorem rect_slope {R : ℝ} (hR : 0 < R) : R/(R+1) ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨div_pos hR (by linarith), (div_lt_one (by linarith)).2 (by linarith)⟩

/-- The rectifying line fixes the distillate composition. -/
@[simp] theorem rect_distillate (t : ℝ) : c.rect t c.distillate = c.distillate := by simp [rect]
/-- The stripping line fixes the bottoms composition. -/
@[simp] theorem strip_bottoms (t : ℝ) : c.strip t c.bottoms = c.bottoms := by simp [strip]

/-- Intersection on the saturated-liquid q-line x = feed. -/
theorem feed_intersection (t : ℝ) : c.strip t c.feed = c.rect t c.feed := by
  simp [rect, strip, c.span_feed]

private theorem line_difference (t x : ℝ) :
    c.strip t x - c.rect t x = t * ((1 + c.spanRatio) * (x - c.feed)) := by
  unfold strip rect
  linear_combination t * c.span_feed

/-- Intersection criterion at the feed. -/
theorem feed_intersection_iff {t x : ℝ} (ht : 0 < t) :
    c.strip t x = c.rect t x ↔ x = c.feed := by
  rw [← sub_eq_zero, c.line_difference, mul_eq_zero, mul_eq_zero]
  simp [ht.ne', (show 0 < 1 + c.spanRatio by linarith [c.span_pos]).ne', sub_eq_zero]

/-- Operating line on the rectifying section. -/
theorem operating_rect {t x : ℝ} (ht : 0 ≤ t) (hx : c.feed ≤ x) :
    c.operating t x = c.rect t x := by
  apply min_eq_left
  apply sub_nonneg.mp
  rw [c.line_difference]
  exact mul_nonneg ht (mul_nonneg (by linarith [c.span_pos]) (sub_nonneg.mpr hx))

/-- Operating line on the stripping section. -/
theorem operating_strip {t x : ℝ} (ht : 0 ≤ t) (hx : x ≤ c.feed) :
    c.operating t x = c.strip t x := by
  apply min_eq_right
  apply sub_nonpos.mp
  rw [c.line_difference]
  exact mul_nonpos_of_nonneg_of_nonpos ht
    (mul_nonpos_of_nonneg_of_nonpos (by linarith [c.span_pos]) (sub_nonpos.mpr hx))

private theorem weight_bounds {R : ℝ} (hR : 0 ≤ R) : weight R ∈ Set.Ioc (0 : ℝ) 1 :=
  ⟨one_div_pos.mpr (by linarith), (div_le_one (by linarith)).2 (by linarith)⟩

private theorem weight_mem {R : ℝ} (hR : 0 ≤ R) : weight R ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨(weight_bounds hR).1.le, (weight_bounds hR).2⟩

/-- Pinch condition at the feed. -/
theorem feed_pinch : c.rect (weight c.minReflux) c.feed = yStar c.vol c.feed := by
  have hd := sub_pos.mpr c.feed_gap
  have hf := sub_pos.mpr c.feed_lt_distillate
  have h : c.minReflux + 1 =
      (c.distillate - c.feed) / (yStar c.vol c.feed - c.feed) := by
    unfold minReflux
    field_simp [hd.ne']
    ring
  simp only [rect, weight, h, one_div, inv_div, div_mul_cancel₀ _ hf.ne']
  ring

/-- Criterion for the feed point to lie below equilibrium. -/
theorem feed_below_iff {R : ℝ} (hR : 0 ≤ R) :
    c.rect (weight R) c.feed < yStar c.vol c.feed ↔ c.minReflux < R := by
  unfold rect weight minReflux
  rw [div_lt_iff₀ (sub_pos.mpr c.feed_gap), one_div_mul_eq_div, ← lt_sub_iff_add_lt',
    div_lt_iff₀ (by linarith : 0 < R+1)]
  constructor <;> intro h <;> linarith

private theorem chord_below {a b x u v : ℝ} (ha : 0 ≤ a) (hx : x ∈ Set.Icc a b)
    (hleft : u * a + v < yStar c.vol a) (hright : u * b + v < yStar c.vol b) :
    u*x+v < yStar c.vol x := by
  rcases hx.1.eq_or_lt with he | hax
  · simpa [← he] using hleft
  rcases hx.2.eq_or_lt with he | hxb
  · simpa [he] using hright
  have h := yStar_strict_chord c.vol_gt_one ha hax hxb
  have h' := add_lt_add (mul_lt_mul_of_pos_left hleft (sub_pos.mpr hxb))
    (mul_lt_mul_of_pos_left hright (sub_pos.mpr hax))
  apply (mul_lt_mul_iff_right₀ (sub_pos.mpr (hax.trans hxb))).mp
  calc
    (b-a)*(u*x+v) = (b-x)*(u*a+v)+(x-a)*(u*b+v) := by ring
    _ < _ := h'.trans h

private theorem rect_below {t : ℝ} (hf : c.rect t c.feed < yStar c.vol c.feed)
    {x : ℝ} (hx : x ∈ Set.Icc c.feed c.distillate) : c.rect t x < yStar c.vol x := by
  have form (z : ℝ) : c.rect t z = (1-t)*z + t*c.distillate := by unfold rect; ring
  rw [form] at hf ⊢
  apply c.chord_below c.feed_pos.le hx hf
  rw [← form, c.rect_distillate]
  exact yStar_gt_self c.vol_gt_one (c.bottoms_pos.trans c.bd) c.distillate_lt_one

/-- Criterion for the rectifying line to lie below equilibrium. -/
theorem rect_below_iff {R : ℝ} (hR : 0 ≤ R) :
    (∀ x ∈ Set.Ico c.feed c.distillate, c.rect (weight R) x < yStar c.vol x) ↔
      c.minReflux < R := by
  constructor
  · intro h
    exact (c.feed_below_iff hR).mp (h _ ⟨le_rfl, c.feed_lt_distillate⟩)
  · intro h x hx
    exact c.rect_below ((c.feed_below_iff hR).mpr h) ⟨hx.1, hx.2.le⟩

private theorem operating_below {t : ℝ} (ht : 0 ≤ t)
    (hf : c.rect t c.feed < yStar c.vol c.feed) {x : ℝ}
    (hx : x ∈ Set.Icc c.bottoms c.distillate) : c.operating t x < yStar c.vol x := by
  rcases le_total c.feed x with h | h
  · rw [c.operating_rect ht h]
    exact c.rect_below hf ⟨h, hx.2⟩
  · rw [c.operating_strip ht h]
    have form (z : ℝ) : c.strip t z = (1+t*c.spanRatio)*z - t*c.spanRatio*c.bottoms := by
      unfold strip; ring
    simp only [form, sub_eq_add_neg]
    apply c.chord_below c.bottoms_pos.le (show x ∈ Set.Icc c.bottoms c.feed from ⟨hx.1, h⟩)
    · rw [← sub_eq_add_neg, ← form, c.strip_bottoms]
      exact yStar_gt_self c.vol_gt_one c.bottoms_pos (c.bd.trans c.distillate_lt_one)
    · rwa [← sub_eq_add_neg, ← form, c.feed_intersection]


/-- The vertical move to the appropriate operating line precedes the horizontal move to VLE. -/
def step (t x : ℝ) := xStar c.vol (c.operating t x)

/-- At minimum reflux a step started at the feed returns to the feed. -/
theorem feed_pinch_fixed : c.step (weight c.minReflux) c.feed = c.feed := by
  simp [step, operating, c.feed_intersection, c.feed_pinch, xStar_yStar c.vol_gt_one c.feed_pos.le]

/-- Composition sequence along successive contacts. -/
def traj (t : ℝ) : ℕ → ℝ
  | 0 => c.distillate
  | n+1 => c.step t (traj t n)

private theorem op_mono {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : Monotone (c.operating t) := by
  intro x y h
  apply min_le_min
  · unfold rect
    nlinarith only [mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr h)]
  · unfold strip
    nlinarith only [h, mul_nonneg ht.1 (mul_nonneg (sub_nonneg.mpr h) c.span_pos.le)]

private theorem op_dist {t : ℝ} (ht : 0 ≤ t) : c.operating t c.distillate = c.distillate := by
  rw [c.operating_rect ht c.feed_lt_distillate.le, c.rect_distillate]

private theorem op_le_dist {t x : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (hx : x ≤ c.distillate) :
    c.operating t x ≤ c.distillate := (c.op_mono ht hx).trans_eq (c.op_dist ht.1)

private theorem inverse_lt {x : ℝ} (hx : 0 < x) (hx' : x < 1) : xStar c.vol x < x := by
  exact (xStar_strictMonoOn c.vol_gt_one hx'.le (yStar_le_one c.vol_gt_one hx.le hx'.le)
    (yStar_gt_self c.vol_gt_one hx hx')).trans_eq (xStar_yStar c.vol_gt_one hx.le)

private theorem step_lt_dist {t x : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (hx : x ≤ c.distillate) :
    c.step t x < c.distillate :=
  ((xStar_strictMonoOn c.vol_gt_one).monotoneOn
    ((c.op_le_dist ht hx).trans c.distillate_lt_one.le) c.distillate_lt_one.le
      (c.op_le_dist ht hx)).trans_lt
    (c.inverse_lt (c.bottoms_pos.trans c.bd) c.distillate_lt_one)

private theorem traj_le_dist {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (n : ℕ) :
    c.traj t n ≤ c.distillate := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact (c.step_lt_dist ht ih).le

/-- Composition after the first contact. -/
theorem first_contact {t : ℝ} (ht : 0 ≤ t) : c.traj t 1 = xStar c.vol c.distillate := by
  change xStar c.vol (c.operating t c.distillate) = _
  rw [c.op_dist ht]

private theorem step_lt {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hf : c.rect t c.feed < yStar c.vol c.feed) {x : ℝ}
    (hx : x ∈ Set.Icc c.bottoms c.distillate) : c.step t x < x := by
  have hx0 := c.bottoms_pos.le.trans hx.1
  have hy := c.operating_below ht.1 hf hx
  exact (xStar_strictMonoOn c.vol_gt_one ((c.op_le_dist ht hx.2).trans c.distillate_lt_one.le)
    (yStar_le_one c.vol_gt_one hx0 (hx.2.trans c.distillate_lt_one.le)) hy).trans_eq
      (xStar_yStar c.vol_gt_one hx0)

private theorem continuous_operating (t : ℝ) : Continuous (c.operating t) := by
  unfold operating rect strip
  fun_prop

private theorem reaches_of_feed_below {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hf : c.rect t c.feed < yStar c.vol c.feed) : ∃ n, c.traj t n ≤ c.bottoms := by
  let gap := fun x => x - c.step t x
  have hc : ContinuousOn gap (Set.Icc c.bottoms c.distillate) := by
    change ContinuousOn (fun x => x - c.operating t x / (c.vol - (c.vol-1)*c.operating t x)) _
    apply continuousOn_id.sub
    apply (c.continuous_operating t).continuousOn.div
    · exact continuousOn_const.sub (continuousOn_const.mul (c.continuous_operating t).continuousOn)
    · intro x hx
      exact (xStar_denom_pos c.vol_gt_one ((c.op_le_dist ht hx.2).trans c.distillate_lt_one.le)).ne'
  obtain ⟨a, ha, hm⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr c.bd.le) hc
  have hg : 0 < gap a := sub_pos.mpr (c.step_lt ht hf ha)
  by_contra! hn
  have bound (n : ℕ) : c.traj t n ≤ c.distillate - n * gap a := by
    induction n with
    | zero => simp [traj]
    | succ n ih =>
      have h := hm (show c.traj t n ∈ Set.Icc c.bottoms c.distillate from
        ⟨(hn n).le, c.traj_le_dist ht n⟩)
      change gap a ≤ c.traj t n - c.step t (c.traj t n) at h
      change c.step t (c.traj t n) ≤ _
      rw [Nat.cast_succ, add_mul, one_mul]
      linarith
  obtain ⟨n, hn'⟩ := exists_nat_gt ((c.distillate - c.bottoms) / gap a)
  have := (div_lt_iff₀ hg).mp hn'
  linarith [bound n, hn n]

/-- The graphical construction reaches the bottoms specification exactly above feed pinch. -/
theorem reaches_iff {R : ℝ} (hR : 0 ≤ R) :
    (∃ n, c.traj (weight R) n ≤ c.bottoms) ↔ c.minReflux < R := by
  have hw := weight_bounds hR
  have ht : weight R ∈ Set.Icc (0 : ℝ) 1 := ⟨hw.1.le, hw.2⟩
  rw [← c.feed_below_iff hR]
  refine ⟨?_, c.reaches_of_feed_below ht⟩
  rintro ⟨n, hn⟩
  by_contra! hf
  have barrier (k : ℕ) : c.feed ≤ c.traj (weight R) k := by
    induction k with
    | zero => exact c.feed_lt_distillate.le
    | succ k ih =>
      have hop := c.op_mono ht ih
      rw [c.operating_rect ht.1 le_rfl] at hop
      have h := (xStar_strictMonoOn c.vol_gt_one).monotoneOn
        (yStar_le_one c.vol_gt_one c.feed_pos.le c.feed_lt_one.le)
        ((c.op_le_dist ht (c.traj_le_dist ht k)).trans c.distillate_lt_one.le) (hf.trans hop)
      rwa [xStar_yStar c.vol_gt_one c.feed_pos.le] at h
  exact (not_le_of_gt c.bottoms_lt_feed) ((barrier n).trans hn)

/-- The count exists only for a feasible reflux and counts the first liquid at or below bottoms. -/
def stageCount (R : ℝ) (hR : 0 ≤ R) (h : c.minReflux < R) : ℕ :=
  Nat.find ((c.reaches_iff hR).mpr h)

/-- First-passage characterization of the stage count. -/
theorem stageCount_spec {R : ℝ} (hR : 0 ≤ R) (h : c.minReflux < R) :
    c.traj (weight R) (c.stageCount R hR h) ≤ c.bottoms ∧
    ∀ n < c.stageCount R hR h, c.bottoms < c.traj (weight R) n :=
  ⟨Nat.find_spec ((c.reaches_iff hR).mpr h), fun _ hn => lt_of_not_ge (Nat.find_min _ hn)⟩


/-- A whole-stage threshold can be read directly at contact n. Once reached, the
algebraically continued trajectory stays below the bottoms specification. -/
theorem stageCount_le_iff {R : ℝ} (hR : 0 ≤ R) (h : c.minReflux < R) (n : ℕ) :
    c.stageCount R hR h ≤ n ↔ c.traj (weight R) n ≤ c.bottoms := by
  refine ⟨?_, Nat.find_min' ((c.reaches_iff hR).mpr h)⟩
  intro hn
  induction n, hn using Nat.le_induction with
  | base => exact (c.stageCount_spec hR h).1
  | succ n _ ih =>
    have ht := weight_mem hR
    have hop := c.op_mono ht ih
    rw [c.operating_strip ht.1 c.bottoms_lt_feed.le, c.strip_bottoms] at hop
    have hb := c.bd.trans c.distillate_lt_one
    exact ((xStar_strictMonoOn c.vol_gt_one).monotoneOn (hop.trans hb.le) hb.le hop).trans
      (c.inverse_lt c.bottoms_pos hb).le

private theorem operating_le_weight {t u x : ℝ} (htu : t ≤ u)
    (hx : x ∈ Set.Icc c.bottoms c.distillate) : c.operating t x ≤ c.operating u x := by
  apply min_le_min <;> apply add_le_add_right
  · exact mul_le_mul_of_nonneg_right htu (sub_nonneg.mpr hx.2)
  · exact mul_le_mul_of_nonneg_right htu (mul_nonneg (sub_nonneg.mpr hx.1) c.span_pos.le)

private theorem operating_lt_weight {t u x : ℝ} (htu : t < u)
    (hx : x ∈ Set.Ioo c.bottoms c.distillate) : c.operating t x < c.operating u x := by
  apply lt_min
  · apply (min_le_left _ _).trans_lt
    exact add_lt_add_right (mul_lt_mul_of_pos_right htu (sub_pos.mpr hx.2)) _
  · apply (min_le_right _ _).trans_lt
    exact add_lt_add_right (mul_lt_mul_of_pos_right htu (mul_pos (sub_pos.mpr hx.1) c.span_pos)) _

private theorem traj_compare {t u : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (hu : u ∈ Set.Icc (0 : ℝ) 1)
    (htu : t ≤ u) (n : ℕ) (h : ∀ j < n, c.bottoms < c.traj u j) :
    c.traj t n ≤ c.traj u n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    have hle := c.op_mono ht (ih (fun j hj => h j (Nat.lt_succ_of_lt hj)))
    have hx := c.operating_le_weight htu ⟨(h n n.lt_succ_self).le, c.traj_le_dist hu n⟩
    exact (xStar_strictMonoOn c.vol_gt_one).monotoneOn
      ((c.op_le_dist ht (c.traj_le_dist ht n)).trans c.distillate_lt_one.le)
      ((c.op_le_dist hu (c.traj_le_dist hu n)).trans c.distillate_lt_one.le) (hle.trans hx)

private theorem weight_anti {R S : ℝ} (hR : 0 ≤ R) (h : R < S) : weight S < weight R :=
  one_div_lt_one_div_of_lt (by linarith) (by linarith)

private theorem traj_lt_of_weight_lt {t u : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hu : u ∈ Set.Icc (0 : ℝ) 1) (htu : t < u) (n : ℕ)
    (before : ∀ j ≤ n + 1, c.bottoms < c.traj u j) : c.traj t (n + 2) < c.traj u (n + 2) := by
  have hle := c.traj_compare ht hu htu.le (n+1) (fun j hj => before j hj.le)
  have hx := c.operating_lt_weight htu
    (show c.traj u (n+1) ∈ Set.Ioo c.bottoms c.distillate from
      ⟨before _ le_rfl, c.step_lt_dist hu (c.traj_le_dist hu n)⟩)
  exact xStar_strictMonoOn c.vol_gt_one
    ((c.op_le_dist ht (c.traj_le_dist ht (n+1))).trans c.distillate_lt_one.le)
    ((c.op_le_dist hu (c.traj_le_dist hu (n+1))).trans c.distillate_lt_one.le)
    ((c.op_mono ht hle).trans_lt hx)

/-- Every contact from stage two through the lower-reflux column's first passage improves
strictly. -/
theorem traj_strictAnti_R {R S : ℝ} (hR : 0 ≤ R) (hRS : R < S) (h : c.minReflux < R)
    (n : ℕ) (hn : n + 1 < c.stageCount R hR h) :
    c.traj (weight S) (n+2) < c.traj (weight R) (n+2) := by
  exact c.traj_lt_of_weight_lt (weight_mem (hR.trans hRS.le)) (weight_mem hR)
    (weight_anti hR hRS) n (fun j hj => (c.stageCount_spec hR h).2 j (hj.trans_lt hn))

/-- Monotonic dependence of stage count on reflux. -/
theorem stageCount_antitone {R S : ℝ} (hR : 0 ≤ R) (h : c.minReflux < R) (hRS : R ≤ S) :
    c.stageCount S (hR.trans hRS) (h.trans_le hRS) ≤ c.stageCount R hR h := by
  have hw : weight S ≤ weight R := by
    rcases hRS.eq_or_lt with rfl | h'
    · rfl
    · exact (weight_anti hR h').le
  have spec := c.stageCount_spec hR h
  apply Nat.find_min' ((c.reaches_iff (hR.trans hRS)).mpr (h.trans_le hRS))
  exact (c.traj_compare (weight_mem (hR.trans hRS)) (weight_mem hR) hw _ spec.2).trans spec.1

/-- Operating line at total reflux. -/
@[simp] theorem operating_total (x : ℝ) : c.operating 0 x = x := by simp [operating, rect, strip]

/-- Single equilibrium step at total reflux. -/
theorem total_step (x : ℝ) : c.step 0 x = xStar c.vol x := by simp [step]

private theorem total_mem (n : ℕ) : c.traj 0 n ∈ Set.Ioo (0 : ℝ) 1 := by
  induction n with
  | zero => exact ⟨c.bottoms_pos.trans c.bd, c.distillate_lt_one⟩
  | succ n ih =>
    change c.step 0 (c.traj 0 n) ∈ _
    rw [c.total_step]
    exact ⟨div_pos ih.1 (xStar_denom_pos c.vol_gt_one ih.2.le), (c.inverse_lt ih.1 ih.2).trans ih.2⟩

/-- Exact Fenske recurrence along the graphical trajectory at total reflux. -/
theorem total_odds (n : ℕ) : oddsRatio (c.traj 0 n) = oddsRatio c.distillate / c.vol ^ n := by
  induction n with
  | zero => simp [traj]
  | succ n ih =>
    change oddsRatio (c.step 0 (c.traj 0 n)) = _
    rw [c.total_step, oddsRatio_xStar c.vol_gt_one (c.total_mem n).2, ih, div_div, pow_succ]

/-- Fenske identities for successive contacts. -/
theorem fenske_equations :
    c.vol ^ Separations.fenskeNmin c.vol c.bottoms c.distillate =
        oddsRatio c.distillate / oddsRatio c.bottoms ∧
    Separations.fenskeNmin c.vol c.bottoms c.distillate =
        Real.log (c.distillate*(1-c.bottoms)/((1-c.distillate)*c.bottoms)) / Real.log c.vol := by
  refine ⟨Separations.fenskeNmin_spec c.vol_gt_one c.bottoms_pos c.bd c.distillate_lt_one, ?_⟩
  unfold Separations.fenskeNmin
  simp [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]

private theorem odds_le_iff {x y : ℝ} (hx : x < 1) (hy : y < 1) :
    oddsRatio x ≤ oddsRatio y ↔ x ≤ y := by
  unfold oddsRatio
  rw [div_le_div_iff₀ (sub_pos.mpr hx) (sub_pos.mpr hy)]
  constructor <;> intro h <;> linarith

/-- Condition for reaching the target at total reflux. -/
theorem total_reaches_iff (n : ℕ) :
    c.traj 0 n ≤ c.bottoms ↔ Separations.fenskeStages c.vol c.bottoms c.distillate ≤ n := by
  have hv := zero_lt_one.trans c.vol_gt_one
  have hb := c.bd.trans c.distillate_lt_one
  have ho : 0 < oddsRatio c.bottoms := div_pos c.bottoms_pos (sub_pos.mpr hb)
  rw [← odds_le_iff (c.total_mem n).2 hb, c.total_odds, div_le_iff₀ (pow_pos hv _),
    mul_comm (oddsRatio c.bottoms), ← div_le_iff₀ ho, ← c.fenske_equations.1,
    ← Real.rpow_natCast, Real.rpow_le_rpow_left_iff c.vol_gt_one, Separations.fenskeStages,
    Nat.ceil_le]

/-- Criterion for passing strictly below the target. -/
theorem total_strictly_below_iff (n : ℕ) :
    c.traj 0 n < c.bottoms ↔ Separations.fenskeNmin c.vol c.bottoms c.distillate < (n : ℝ) := by
  have hv := zero_lt_one.trans c.vol_gt_one
  have hb := c.bd.trans c.distillate_lt_one
  have ho : 0 < oddsRatio c.bottoms := div_pos c.bottoms_pos (sub_pos.mpr hb)
  have odds_lt : c.traj 0 n < c.bottoms ↔ oddsRatio (c.traj 0 n) < oddsRatio c.bottoms :=
    lt_iff_lt_of_le_iff_le' (odds_le_iff hb (c.total_mem n).2).symm
      (odds_le_iff (c.total_mem n).2 hb).symm
  rw [odds_lt, c.total_odds, div_lt_iff₀ (pow_pos hv _), mul_comm (oddsRatio c.bottoms),
    ← div_lt_iff₀ ho, ← c.fenske_equations.1, ← Real.rpow_natCast,
    Real.rpow_lt_rpow_left_iff c.vol_gt_one]

/-- Fenske lower bound on the number of stages. -/
theorem stageCount_ge_fenske {R : ℝ} (hR : 0 ≤ R) (h : c.minReflux < R) :
    Separations.fenskeStages c.vol c.bottoms c.distillate ≤ c.stageCount R hR h := by
  have spec := c.stageCount_spec hR h
  exact (c.total_reaches_iff _).mp ((c.traj_compare ⟨le_rfl, zero_le_one⟩ (weight_mem hR)
    (weight_mem hR).1 _ spec.2).trans spec.1)


open Filter
open scoped Topology

private theorem trajectory_continuousAt {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) (n : ℕ) :
    ContinuousAt (fun t => c.traj t n) u := by
  induction n with
  | zero => exact continuousAt_const
  | succ n ih =>
    have hop : ContinuousAt (fun t => c.operating t (c.traj t n)) u := by
      unfold operating rect strip
      exact (ih.add (continuousAt_id.mul (continuousAt_const.sub ih))).min
        (ih.add (continuousAt_id.mul ((ih.sub continuousAt_const).mul continuousAt_const)))
    apply hop.div (continuousAt_const.sub (continuousAt_const.mul hop))
    change c.vol - (c.vol-1)*c.operating u (c.traj u n) ≠ 0
    exact (xStar_denom_pos c.vol_gt_one ((c.op_le_dist hu (c.traj_le_dist hu n)).trans
      c.distillate_lt_one.le)).ne'

/-- Continuity of a finite trajectory in reflux. -/
theorem traj_continuousAt_reflux {R : ℝ} (hR : 0 ≤ R) (n : ℕ) :
    ContinuousAt (fun S => c.traj (weight S) n) R := by
  apply (c.trajectory_continuousAt (weight_mem hR) n).comp
  exact continuousAt_const.div (continuousAt_id.add continuousAt_const) (by
    change R + 1 ≠ 0
    linarith)

/-- Finite-reflux stage compositions converge contact by contact to the Fenske trajectory. -/
theorem tendsto_traj_total (n : ℕ) :
    Tendsto (fun R => c.traj (weight R) n) atTop (𝓝 (c.traj 0 n)) := by
  apply (c.trajectory_continuousAt ⟨le_rfl, zero_le_one⟩ n).tendsto.comp
  change Tendsto (fun R : ℝ => 1 / (R+1)) atTop (𝓝 0)
  simpa [Function.comp_def, one_div] using
    (tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop (1:ℝ) tendsto_id))

/-- If the last total-reflux contact overshoots bottoms, sufficiently large finite reflux
attains the Fenske whole-stage count. -/
theorem eventually_stageCount_eq_fenske
    (hround : Separations.fenskeNmin c.vol c.bottoms c.distillate <
      (Separations.fenskeStages c.vol c.bottoms c.distillate : ℝ)) :
    ∀ᶠ R in atTop, ∀ (hR : 0 ≤ R) (h : c.minReflux < R),
      c.stageCount R hR h = Separations.fenskeStages c.vol c.bottoms c.distillate := by
  have hcross := (c.total_strictly_below_iff _).mpr hround
  filter_upwards [(c.tendsto_traj_total _).eventually_lt_const hcross] with R hr hR h
  exact le_antisymm (Nat.find_min' ((c.reaches_iff hR).mpr h) hr.le) (c.stageCount_ge_fenske hR h)


/-- An exact whole-stage hit at total reflux (after the reflux-independent first contact)
requires an extra contact at every finite reflux. At sufficiently large reflux one extra suffices.
-/
theorem integral_total_reflux_boundary (n : ℕ) (hexact : c.traj 0 (n + 2) = c.bottoms) :
    Separations.fenskeStages c.vol c.bottoms c.distillate = n+2 ∧
    (∀ R (hR : 0 ≤ R) (h : c.minReflux < R), n+2 < c.stageCount R hR h) ∧
    (∀ᶠ R in atTop, ∀ (hR : 0 ≤ R) (h : c.minReflux < R), c.stageCount R hR h = n+3) := by
  have down (k : ℕ) : c.traj 0 (k+1) < c.traj 0 k := by
    change c.step 0 (c.traj 0 k) < _
    rw [c.total_step]
    exact c.inverse_lt (c.total_mem k).1 (c.total_mem k).2
  have prev : c.bottoms < c.traj 0 (n+1) := hexact ▸ down (n+1)
  have hupper := (c.total_reaches_iff _).mp hexact.le
  have hlower := mt (c.total_reaches_iff (n+1)).mpr prev.not_ge
  have hN : Separations.fenskeStages c.vol c.bottoms c.distillate = n+2 := by omega
  have more (R : ℝ) (hR : 0 ≤ R) (h : c.minReflux < R) : n+2 < c.stageCount R hR h := by
    have hge := c.stageCount_ge_fenske hR h
    rw [hN] at hge
    have spec := c.stageCount_spec hR h
    rcases hge.eq_or_lt with he | he
    · exfalso
      have hlt := c.traj_lt_of_weight_lt ⟨le_rfl, zero_le_one⟩ (weight_mem hR)
        (weight_bounds hR).1 n (fun j hj => spec.2 j (lt_of_le_of_lt hj (by omega)))
      rw [hexact, he] at hlt
      exact hlt.not_ge spec.1
    · exact he
  refine ⟨hN, more, ?_⟩
  have next_lt : c.traj 0 (n+3) < c.bottoms := (down (n+2)).trans_eq hexact
  filter_upwards [(c.tendsto_traj_total _).eventually_lt_const next_lt] with R hr hR h
  exact le_antisymm (Nat.find_min' ((c.reaches_iff hR).mpr h) hr.le) (more R hR h)

end Column
end
end FormalChem.ChemicalEngineering.McCabeThiele
