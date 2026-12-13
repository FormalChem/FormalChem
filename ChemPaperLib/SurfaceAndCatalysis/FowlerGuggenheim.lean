/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
import ChemPaperLib.Foundations.Premises
import ChemPaperLib.SurfaceAndCatalysis.LangmuirIsotherm
import ChemPaperLib.StatisticalMechanics.BoltzmannGibbs
import Mathlib.Order.Monotone.Union

/-!
# Fowler-Guggenheim adsorption on a mean-field surface lattice

Independent occupation gives probability x ^ 2 that both ends of a bond are
occupied. A lattice of coordination z has z / 2 bonds per site.
Write W = z * w for the effective interaction and t = k_B * T for thermal energy
(or t = R * T with molar energies). The ideal lattice mixing term and the pair
energy W * x ^ 2 / 2 give the Bragg-Williams Helmholtz free energy per site.
Gas activity is p / p0 and the reduced interaction is a = W / t.

The isotherm has an S loop exactly for a < -4. At a = -4 the two turning
points meet at half coverage and the isotherm is still strictly increasing.
Thus the surface mean-field critical temperature is -z * w / (4 * R) in molar units.
The proposed denominator 2 gives a false loop prediction even for R = T = 1,
z * w = -3. The three roots in the loop describe stationary coverages.

## ModelAssumptions

- **Premise structure**: `ModelAssumptions` (`extends PositiveTemperature`; 2 inherited fields `T`
  [`K`], `T_pos : 0 < T` and 11 local fields: thermal constant `k` [`J·K⁻¹` or `J·mol⁻¹·K⁻¹`,
  `k_pos`], lattice coordination number `z : ℕ` [dimensionless, `z_pos`], pairwise lateral
  interaction energy `w` [`J` or `J·mol⁻¹`, unrestricted sign], gas pressure `p` and reference
  pressure `p0` [matching pressure units, `p_pos`, `p0_pos`], and dimensionless surface coverage
  `x` [`interior_coverage : x ∈ Ioo 0 1`]).
- **Physical idealizations**: Encodes the Bragg–Williams mean-field lattice-gas Helmholtz free
  energy per site (`freeEnergy`) for localized monolayer adsorption on equivalent sites of
  coordination `z`, approximating occupied-pair probability by `x ^ 2` with effective interaction
  `W = z * w` and ideal-gas activity `q = p / p0` (`stationary_iff_isotherm`, `frumkin_iff`,
  `boltzmann_site_odds`), reducing to the Langmuir isotherm at `W = 0`
  (`zero_interaction_iff_langmuir`); short-range correlations, multilayer adsorption, site
  heterogeneity, and Maxwell equal-area tie-line construction are excluded.
- **Validity regime**: Governed on interior coverages `x ∈ (0, 1)` by the dimensionless lateral
  interaction ratio `a = W / (k * T) = z * w / (k * T)`: `logActivity a` is strictly increasing on
  `(0, 1)` if and only if `-4 ≤ a` (`strictMonoOn_iff`, including all repulsive/ideal cases `W ≥ 0`
  in `repulsive_strictMonoOn`), exhibits the unique critical inflection point if and only if
  `a = -4` (`W = -4 * k * T`) and `x = 1 / 2` (`critical_point_iff`, `critical_interaction_iff`),
  and fails to be strictly increasing on `(0, 1)` if and only if `a < -4`, equivalently
  `T < -W / (4 * k)` (`strictMonoOn_iff`, `loop_temperature_iff`); for `a < -4`,
  `subcritical_branches` produces two symmetric spinodal turning points and
  `subcritical_three_coverages` proves the existence of an open log-activity interval
  `Ioo low high` (`low < high`) such that every `y ∈ Ioo low high` admits exactly three interior
  stationary coverages.
- **Failure modes**: Taking `x ∉ Ioo 0 1` hits the logarithmic boundary singularities (where
  totalized `Real.log 0 = 0`), so `freeEnergy_hasDerivAt`, `stationary_iff_isotherm`,
  `frumkin_iff`, `zero_interaction_iff_langmuir`, `logActivity_hasDerivAt`, `critical_point_iff`,
  `critical_interaction_iff`, and `modelAssumptions_bridge` no longer apply; taking `k ≤ 0` or
  `T ≤ 0` invalidates `stationary_iff_isotherm`, `boltzmann_site_odds`, `loop_temperature_iff`,
  `critical_interaction_iff`, and `modelAssumptions_bridge` (with `t = 0` collapsing `W / t` to `0`
  and `t < 0` reversing `loop_temperature_iff`); taking `p ≤ 0` or `p0 ≤ 0` removes `frumkin_iff`,
  `boltzmann_site_odds`, and `zero_interaction_iff_langmuir`; and taking `z = 0` breaks the
  `w < -4 * t / z` equivalence in `modelAssumptions_bridge`.
- **Regime-independent results**: `logActivity_hasDerivAt`, `critical_point_iff`,
  `strictMonoOn_iff`, `subcritical_branches`, and `subcritical_three_coverages` hold in the
  dimensionless parameter `a : ℝ` independently of `k`, `T`, `z`, `w`, `p`, and `p0`;
  `freeEnergy_hasDerivAt` holds for all real `t` and `W` whenever `x ∈ Ioo 0 1`;
  `zero_interaction_iff_langmuir` requires only `0 < p`, `0 < p0`, and `x ∈ Ioo 0 1`; and
  `factor_two_counterexample` is an unconditional closed witness.
-/

namespace ChemPaperLib.SurfaceAndCatalysis.FowlerGuggenheim

noncomputable section

open Set Real
open ChemPaperLib.StatisticalMechanics.BoltzmannGibbs (boltz boltz_ratio)
open ChemPaperLib.SurfaceAndCatalysis.LangmuirIsotherm (coverage coverage_over_vacancy)

/-- Mean-field adsorption parameters with a positive temperature and an interior coverage. -/
structure ModelAssumptions extends Foundations.Premises.PositiveTemperature where
  /-- Thermal constant converting temperature to energy. -/
  k : ℝ
  /-- Coordination number. -/
  z : ℕ
  /-- Pair interaction energy. -/
  w : ℝ
  /-- Adsorbate pressure. -/
  p : ℝ
  /-- Reference pressure. -/
  p0 : ℝ
  /-- Fractional coverage. -/
  x : ℝ
  k_pos : 0 < k
  z_pos : 0 < z
  p_pos : 0 < p
  p0_pos : 0 < p0
  interior_coverage : x ∈ Ioo 0 1

/-- Mixing and mean-field interaction terms in the site free energy. -/
def freeEnergy (t W x : ℝ) : ℝ :=
  t * (x * log x + (1 - x) * log (1 - x)) + W / 2 * x ^ 2

/-- Log coverage odds plus the reduced interaction contribution. -/
def logActivity (a x : ℝ) : ℝ := log x - log (1 - x) + a * x

/-- Coverage derivative of log activity on the open unit interval. -/
def slope (a x : ℝ) : ℝ := 1 / (x * (1 - x)) + a

theorem modelAssumptions_nonempty : Nonempty ModelAssumptions :=
  ⟨{ k := 1, T := 1, z := 4, w := -1, p := 1, p0 := 1, x := 1 / 2,
     k_pos := one_pos, T_pos := one_pos, z_pos := by decide, p_pos := one_pos,
     p0_pos := one_pos, interior_coverage := by constructor <;> norm_num }⟩

theorem freeEnergy_hasDerivAt (t W : ℝ) {x : ℝ} (hx : x ∈ Ioo 0 1) :
    HasDerivAt (freeEnergy t W) (t * log (x / (1 - x)) + W * x) x := by
  have hid := hasDerivAt_id x
  have hv := hid.const_sub (1 : ℝ)
  have hx0 := hx.1.ne'
  have hv0 := (sub_pos.mpr hx.2).ne'
  apply ((((hid.mul (hid.log hx0)).add (hv.mul (hv.log hv0))).const_mul t).add
    ((hid.pow 2).const_mul (W / 2))).congr_deriv
  rw [Real.log_div hx0 hv0]
  simp only [id_eq, one_mul, Nat.cast_ofNat]
  field_simp
  ring

/-- Equality of the lattice and gas chemical potentials is stationarity. -/
theorem stationary_iff_isotherm {t W p p0 x : ℝ} (ht : 0 < t) (hx : x ∈ Ioo 0 1) :
    deriv (fun y => freeEnergy t W y - t * log (p / p0) * y) x = 0 ↔
      log (p / p0) = log (x / (1 - x)) + W / t * x := by
  have h := ((freeEnergy_hasDerivAt t W hx).fun_sub
    ((hasDerivAt_id x).const_mul (t * log (p / p0)))).deriv
  simp only [id_eq, mul_one] at h
  rw [h]
  field_simp [ht.ne']
  constructor <;> intro h <;> linarith

/-- Activity times the lateral Boltzmann factor equals the occupation odds. -/
theorem frumkin_iff {a q x : ℝ} (hq : 0 < q) (hx : x ∈ Ioo 0 1) :
    log q = logActivity a x ↔ x / (1 - x) = q * exp (-(a * x)) := by
  have hv := sub_pos.mpr hx.2
  rw [logActivity, ← Real.log_div hx.1.ne' hv.ne']
  constructor
  · intro h
    rw [← Real.exp_log hq, ← Real.exp_add]
    rw [show log q + -(a * x) = log (x / (1 - x)) by linarith, Real.exp_log (div_pos hx.1 hv)]
  · intro h
    have hh := congrArg log h
    rw [Real.log_mul hq.ne' (Real.exp_pos _).ne', Real.log_exp] at hh
    linarith

/-- The occupied and vacant single-site energies differ by W*x - t*log q. -/
theorem boltzmann_site_odds {t W q x : ℝ} (ht : 0 < t) (hq : 0 < q) :
    let E := fun b : Bool => if b then W * x - t * log q else 0
    boltz (1 / t) E true / boltz (1 / t) E false = q * exp (-(W / t * x)) := by
  dsimp only
  rw [boltz_ratio _ _ (one_div_pos.mpr ht)]
  simp only [Bool.false_eq_true, ite_false, ite_true, sub_zero]
  rw [← Real.exp_log hq, ← Real.exp_add, Real.log_exp]
  congr 1
  field_simp
  ring

theorem zero_interaction_iff_langmuir {p p0 x : ℝ} (hp : 0 < p) (h0 : 0 < p0)
    (hx : x ∈ Ioo 0 1) :
    log (p / p0) = logActivity 0 x ↔ x = coverage (1 / p0) p := by
  rw [frumkin_iff (div_pos hp h0) hx]
  simp only [zero_mul, neg_zero, Real.exp_zero, mul_one]
  have hk := one_div_pos.mpr h0
  constructor
  · intro h
    unfold coverage
    apply (eq_div_iff (show 1 + 1 / p0 * p ≠ 0 by positivity)).2
    have h' := (div_eq_div_iff (sub_pos.mpr hx.2).ne' h0.ne').1 h
    field_simp
    linarith
  · rintro rfl
    rw [coverage_over_vacancy hk hp]
    ring

theorem logActivity_hasDerivAt (a : ℝ) {x : ℝ} (hx : x ∈ Ioo 0 1) :
    HasDerivAt (logActivity a) (slope a x) x := by
  have hid := hasDerivAt_id x
  have hv := (sub_pos.mpr hx.2).ne'
  apply (((hid.log hx.1.ne').sub ((hid.const_sub 1).log hv)).add (hid.const_mul a)).congr_deriv
  simp only [id_eq, slope, mul_one]
  field_simp [hx.1.ne', hv]
  ring

private theorem slope_mul (a : ℝ) {x : ℝ} (hx : x ∈ Ioo 0 1) :
    slope a x * (x * (1 - x)) = 1 + a * x * (1 - x) := by
  have hd := (mul_pos hx.1 (sub_pos.mpr hx.2)).ne'
  rw [slope, add_mul, div_mul_cancel₀ _ hd]
  ring

private theorem continuousOn_logActivity (a : ℝ) : ContinuousOn (logActivity a) (Ioo 0 1) :=
  fun _ hx => (logActivity_hasDerivAt a hx).continuousAt.continuousWithinAt

/-- The critical point is the unique simultaneous zero of slope and curvature. -/
theorem critical_point_iff (a : ℝ) {x : ℝ} (hx : x ∈ Ioo 0 1) :
    slope a x = 0 ∧ deriv (slope a) x = 0 ↔ a = -4 ∧ x = 1 / 2 := by
  have hd := (mul_pos hx.1 (sub_pos.mpr hx.2)).ne'
  have hid := hasDerivAt_id x
  have H : HasDerivAt (slope a) ((2 * x - 1) / (x * (1 - x)) ^ 2) x := by
    apply (((hasDerivAt_const x (1 : ℝ)).div
      (hid.mul (hid.const_sub 1)) hd).add_const a).congr_deriv
    simp only [Pi.mul_apply, id_eq]
    ring
  rw [H.deriv]
  constructor
  · rintro ⟨hs, hc⟩
    have he := (div_eq_zero_iff.mp hc).resolve_right (pow_ne_zero 2 hd)
    have hhalf : x = 1 / 2 := by linarith
    rw [hhalf] at hs
    norm_num [slope] at hs
    exact ⟨by linarith, hhalf⟩
  · rintro ⟨rfl, rfl⟩
    norm_num [slope]

private theorem increasing_of_threshold {a : ℝ} (ha : -4 ≤ a) :
    StrictMonoOn (logActivity a) (Ioo 0 1) := by
  have pos {x : ℝ} (hx : x ∈ Ioo 0 1) (hne : x ≠ 1 / 2) : 0 < deriv (logActivity a) x := by
    rw [(logActivity_hasDerivAt a hx).deriv]
    have hd := mul_pos hx.1 (sub_pos.mpr hx.2)
    have hsq := sq_pos_of_ne_zero (show 2 * x - 1 ≠ 0 by intro h; exact hne (by linarith))
    have hprod := mul_nonneg (show 0 ≤ a + 4 by linarith) hd.le
    exact pos_of_mul_pos_left (by rw [slope_mul a hx]; nlinarith) hd.le
  have hl : StrictMonoOn (logActivity a) (Ioc 0 (1 / 2)) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioc ..)
      ((continuousOn_logActivity a).mono (fun x hx => ⟨hx.1, by linarith [hx.2]⟩))
    rw [interior_Ioc]
    exact fun x hx => pos ⟨hx.1, by linarith [hx.2]⟩ hx.2.ne
  have hr : StrictMonoOn (logActivity a) (Ico (1 / 2) 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Ico ..)
      ((continuousOn_logActivity a).mono (fun x hx => ⟨by linarith [hx.1], hx.2⟩))
    rw [interior_Ico]
    exact fun x hx => pos ⟨by linarith [hx.1], hx.2⟩ hx.1.ne'
  rw [← Ioc_union_Ico_eq_Ioo (show (0 : ℝ) < 1 / 2 by norm_num) (show (1 : ℝ) / 2 < 1 by norm_num)]
  exact hl.union hr (isGreatest_Ioc (by norm_num)) (isLeast_Ico (by norm_num))

/-- Two symmetric spinodals divide the isotherm into increasing, decreasing,
and increasing branches. Their squared separation is 1 + 4/a. -/
theorem subcritical_branches {a : ℝ} (ha : a < -4) :
    ∃ l ∈ Ioo (0 : ℝ) (1 / 2), (1 - 2 * l) ^ 2 = 1 + 4 / a ∧ slope a l = 0 ∧ slope a (1 - l) = 0 ∧
      StrictMonoOn (logActivity a) (Ioc 0 l) ∧
      StrictAntiOn (logActivity a) (Icc l (1 - l)) ∧
      StrictMonoOn (logActivity a) (Ico (1 - l) 1) := by
  let n := fun x : ℝ => 1 + a * x * (1 - x)
  have hn : Continuous n := by dsimp [n]; fun_prop
  have half : (0 : ℝ) < 1 / 2 := by norm_num
  obtain ⟨l, hl, hroot⟩ := intermediate_value_Ioo' half.le hn.continuousOn
    (show (0 : ℝ) ∈ Ioo (n (1 / 2)) (n 0) by dsimp [n]; constructor <;> linarith)
  have hl0 := hl.1
  have hll := hl.2
  have hl1 : l < 1 := by linarith
  have hu0 : 0 < 1 - l := by linarith
  have hu1 : 1 - l < 1 := by linarith
  have hlu : l < 1 - l := by linarith
  have factor {x : ℝ} (hx : x ∈ Ioo 0 1) :
      slope a x * (x * (1 - x)) = a * (x - l) * (1 - l - x) := by
    rw [slope_mul a hx]
    dsimp [n] at hroot
    linear_combination hroot
  have zeroAt {x : ℝ} (hx : x ∈ Ioo 0 1) (h : x = l ∨ x = 1 - l) : slope a x = 0 := by
    apply (mul_eq_zero.mp _).resolve_right (mul_pos hx.1 (sub_pos.mpr hx.2)).ne'
    rw [factor hx]
    rcases h with rfl | rfl <;> ring
  have subsetMid : Icc l (1 - l) ⊆ Ioo 0 1 := fun _ h => ⟨hl0.trans_le h.1, h.2.trans_lt hu1⟩
  have gap : (1 - 2 * l) ^ 2 = 1 + 4 / a := by
    dsimp [n] at hroot
    field_simp [show a ≠ 0 by linarith]
    linear_combination -4 * hroot
  refine ⟨l, hl, gap, zeroAt ⟨hl0, hl1⟩ (Or.inl rfl), zeroAt ⟨hu0, hu1⟩ (Or.inr rfl), ?_, ?_, ?_⟩
  · apply strictMonoOn_of_deriv_pos (convex_Ioc ..) ((continuousOn_logActivity a).mono
      (fun _ h => ⟨h.1, h.2.trans_lt hl1⟩))
    rw [interior_Ioc]
    intro x hx
    have hi : x ∈ Ioo 0 1 := ⟨hx.1, hx.2.trans hl1⟩
    rw [(logActivity_hasDerivAt a hi).deriv]
    apply pos_of_mul_pos_left (b := x * (1 - x)) _ (mul_pos hi.1 (sub_pos.mpr hi.2)).le
    rw [factor hi]
    exact mul_pos (mul_pos_of_neg_of_neg (by linarith) (sub_neg.mpr hx.2))
      (sub_pos.mpr (hx.2.trans hlu))
  · apply strictAntiOn_of_deriv_neg (convex_Icc ..) ((continuousOn_logActivity a).mono subsetMid)
    rw [interior_Icc]
    intro x hx
    have hi := subsetMid (Ioo_subset_Icc_self hx)
    rw [(logActivity_hasDerivAt a hi).deriv]
    apply neg_of_mul_neg_left (b := x * (1 - x)) _ (mul_pos hi.1 (sub_pos.mpr hi.2)).le
    rw [factor hi]
    exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith) (sub_pos.mpr hx.1))
      (sub_pos.mpr hx.2)
  · apply strictMonoOn_of_deriv_pos (convex_Ico ..) ((continuousOn_logActivity a).mono
      (fun _ h => ⟨hu0.trans_le h.1, h.2⟩))
    rw [interior_Ico]
    intro x hx
    have hi : x ∈ Ioo 0 1 := ⟨hu0.trans hx.1, hx.2⟩
    rw [(logActivity_hasDerivAt a hi).deriv]
    apply pos_of_mul_pos_left (b := x * (1 - x)) _ (mul_pos hi.1 (sub_pos.mpr hi.2)).le
    rw [factor hi]
    exact mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos (by linarith) (sub_pos.mpr (hlu.trans hx.1)))
      (sub_neg.mpr hx.1)

theorem strictMonoOn_iff (a : ℝ) : StrictMonoOn (logActivity a) (Ioo 0 1) ↔ -4 ≤ a := by
  refine ⟨fun hm => ?_, increasing_of_threshold⟩
  by_contra! ha
  obtain ⟨l, hl, _, _, _, _, hanti, _⟩ := subcritical_branches ha
  have hlt : l < 1 - l := by linarith [hl.2]
  have hh := hanti (left_mem_Icc.mpr hlt.le) (right_mem_Icc.mpr hlt.le) hlt
  exact hh.not_gt (hm ⟨hl.1, by linarith [hl.2]⟩ ⟨by linarith [hl.2], by linarith [hl.1]⟩ hlt)

theorem repulsive_strictMonoOn {t W : ℝ} (ht : 0 < t) (hW : 0 ≤ W) :
    StrictMonoOn (logActivity (W / t)) (Ioo 0 1) :=
  increasing_of_threshold (by linarith [div_nonneg hW ht.le])

/-- Per-particle k or the molar gas constant can serve as the thermal constant. -/
theorem loop_temperature_iff {k T W : ℝ} (hk : 0 < k) (hT : 0 < T) :
    ¬ StrictMonoOn (logActivity (W / (k * T))) (Ioo 0 1) ↔ T < -W / (4 * k) := by
  rw [strictMonoOn_iff, not_le, div_lt_iff₀ (mul_pos hk hT), lt_div_iff₀ (by positivity)]
  constructor <;> intro h <;> linarith

theorem factor_two_counterexample :
    (1 : ℝ) < -(-3) / (2 * 1) ∧ StrictMonoOn (logActivity ((-3) / (1 * 1))) (Ioo 0 1) := by
  exact ⟨by norm_num, increasing_of_threshold (by norm_num)⟩

/-- In physical units the simultaneous horizontal tangent and vanishing
curvature occur exactly at W = -4*k*T and half coverage. -/
theorem critical_interaction_iff {k T W x : ℝ} (hk : 0 < k) (hT : 0 < T) (hx : x ∈ Ioo 0 1) :
    slope (W / (k * T)) x = 0 ∧ deriv (slope (W / (k * T))) x = 0 ↔ W = -4 * k * T ∧ x = 1 / 2 := by
  rw [critical_point_iff _ hx, div_eq_iff (mul_pos hk hT).ne', mul_assoc]

/-- The residual extends continuously to empty and full coverage, where its
signs bracket every finite log activity. -/
private def residual (a y x : ℝ) : ℝ := x * exp (a * x) - (1 - x) * exp y

private theorem residual_eq (a y : ℝ) {x : ℝ} (hx : x ∈ Ioo 0 1) :
    residual a y x = (1 - x) * (exp (logActivity a x) - exp y) := by
  rw [residual, logActivity, ← Real.log_div hx.1.ne' (sub_pos.mpr hx.2).ne', Real.exp_add,
    Real.exp_log (div_pos hx.1 (sub_pos.mpr hx.2))]
  field_simp [(sub_pos.mpr hx.2).ne']

/-- For every log activity strictly between the two turning values there are
exactly three interior coverages, one on each branch. -/
theorem subcritical_three_coverages {a : ℝ} (ha : a < -4) :
    ∃ low high : ℝ, low < high ∧ ∀ y ∈ Ioo low high,
      ∃ x₁ x₂ x₃ : ℝ, 0 < x₁ ∧ x₁ < x₂ ∧ x₂ < x₃ ∧ x₃ < 1 ∧
        ∀ x ∈ Ioo (0 : ℝ) 1, logActivity a x = y ↔ x = x₁ ∨ x = x₂ ∨ x = x₃ := by
  obtain ⟨l, hl, _, _, _, leftBranch, middleBranch, rightBranch⟩ := subcritical_branches ha
  let u := 1 - l
  have hl0 := hl.1
  have hlu : l < u := by dsimp [u]; linarith [hl.2]
  have hu1 : u < 1 := by dsimp [u]; linarith
  have hlI : l ∈ Ioo (0 : ℝ) 1 := ⟨hl0, hlu.trans hu1⟩
  have huI : u ∈ Ioo (0 : ℝ) 1 := ⟨hl0.trans hlu, hu1⟩
  refine ⟨logActivity a u, logActivity a l,
    middleBranch (left_mem_Icc.mpr hlu.le) (right_mem_Icc.mpr hlu.le) hlu, ?_⟩
  intro y hy
  have hc : Continuous (residual a y) := by unfold residual; fun_prop
  have h0 : residual a y 0 < 0 := by simpa [residual] using Real.exp_pos y
  have h1 : 0 < residual a y 1 := by simpa [residual] using Real.exp_pos a
  have hlpos : 0 < residual a y l := by
    rw [residual_eq a y hlI]
    exact mul_pos (sub_pos.mpr hlI.2) (sub_pos.mpr (Real.exp_lt_exp.mpr hy.2))
  have huneg : residual a y u < 0 := by
    rw [residual_eq a y huI]
    exact mul_neg_of_pos_of_neg (sub_pos.mpr huI.2) (sub_neg.mpr (Real.exp_lt_exp.mpr hy.1))
  obtain ⟨x₁, h₁, e₁⟩ := intermediate_value_Ioo hl0.le hc.continuousOn ⟨h0, hlpos⟩
  obtain ⟨x₂, h₂, e₂⟩ := intermediate_value_Ioo' hlu.le hc.continuousOn ⟨huneg, hlpos⟩
  obtain ⟨x₃, h₃, e₃⟩ := intermediate_value_Ioo hu1.le hc.continuousOn ⟨huneg, h1⟩
  have root {x : ℝ} (hx : x ∈ Ioo 0 1) (he : residual a y x = 0) : logActivity a x = y := by
    rw [residual_eq a y hx] at he
    exact Real.exp_injective (sub_eq_zero.mp
        ((mul_eq_zero.mp he).resolve_left (sub_pos.mpr hx.2).ne'))
  have H₁ := root ⟨h₁.1, h₁.2.trans hlI.2⟩ e₁
  have H₂ := root ⟨hl0.trans h₂.1, h₂.2.trans hu1⟩ e₂
  have H₃ := root ⟨huI.1.trans h₃.1, h₃.2⟩ e₃
  refine ⟨x₁, x₂, x₃, h₁.1, h₁.2.trans h₂.1, h₂.2.trans h₃.1, h₃.2, ?_⟩
  intro x hx
  constructor
  · intro h
    by_cases hxl : x ≤ l
    · exact Or.inl (leftBranch.injOn ⟨hx.1, hxl⟩ ⟨h₁.1, h₁.2.le⟩ (h.trans H₁.symm))
    by_cases hxu : x ≤ u
    · exact Or.inr (Or.inl (middleBranch.injOn ⟨le_of_not_ge hxl, hxu⟩
        ⟨h₂.1.le, h₂.2.le⟩ (h.trans H₂.symm)))
    · exact Or.inr (Or.inr (rightBranch.injOn ⟨le_of_not_ge hxu, hx.2⟩
        ⟨h₃.1.le, h₃.2⟩ (h.trans H₃.symm)))
  · rintro (rfl | rfl | rfl) <;> assumption

theorem modelAssumptions_bridge (M : ModelAssumptions) :
    let t := M.k * M.T
    let W := M.z * M.w
    let q := M.p / M.p0
    (deriv (fun x => freeEnergy t W x - t * log q * x) M.x = 0 ↔
      M.x / (1 - M.x) = q * exp (-(W / t * M.x))) ∧
    (¬ StrictMonoOn (logActivity (W / t)) (Ioo 0 1) ↔ M.w < -4 * t / M.z) := by
  dsimp only
  have ht := mul_pos M.k_pos M.T_pos
  have hz : 0 < (M.z : ℝ) := by exact_mod_cast M.z_pos
  constructor
  · rw [stationary_iff_isotherm ht M.interior_coverage, ← frumkin_iff (div_pos M.p_pos M.p0_pos)
      M.interior_coverage, logActivity, Real.log_div M.interior_coverage.1.ne'
        (sub_pos.mpr M.interior_coverage.2).ne']
  · rw [strictMonoOn_iff, not_le, div_lt_iff₀ ht, lt_div_iff₀ hz]
    constructor <;> intro h <;> linarith

end
end ChemPaperLib.SurfaceAndCatalysis.FowlerGuggenheim
