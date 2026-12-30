module

public import FormalChem.Electrochemistry.CottrellResponse
public import Mathlib.Analysis.Calculus.LHopital
public import Mathlib.Tactic.NormNum.RealSqrt

/-!
# Sand transition time for constant-current chronopotentiometry

A single species diffuses on the half-line from uniform bulk concentration. The imposed
current density is the positive magnitude of a Faradaic consumption current. Diffusivity
is constant, with no migration, convection, charging or homogeneous reaction. The first
zero of the surface concentration ends the physical single-species diffusion regime.

Reference: *Electrochemical Methods: Fundamentals and Applications*, 2nd ed., Ch. 11.

## SandEquationModel

- **Dimensions and positivity**: `SandEquationModel n F cb D j` constrains electron number `n`
  (dimensionless, `electrons_pos : 0 < n`), Faraday constant `F` (`C·mol⁻¹`, `faraday_pos : 0 <
  F`), uniform initial bulk concentration `cb` (`mol·m⁻³`, `bulk_pos : 0 < cb`), constant
  diffusivity `D` (`m²·s⁻¹`, `diffusivity_pos : 0 < D`), and imposed Faradaic current density
  magnitude `j` (`A·m⁻²`, `current_pos : 0 < j`).
- **Model choices**: Semi-infinite one-dimensional planar Fick diffusion (`diffusion_equation`,
  `concentration_bulk`, `concentration_initial`) of a single electroactive species from uniform
  initial concentration `cb` under a constant inward surface flux `j / (n * F)` (`surface_flux`).
  Migration, convection, capacitive double-layer charging, coupled homogeneous reactions,
  finite-domain confinement, and secondary electrode processes after surface depletion are
  excluded.
- **Validity window**: Physical single-species diffusion holds on the dimensionless time window
  `0 ≤ t / τ < 1` (`0 ≤ t < transitionTime n F cb D j`), where surface concentration decreases
  strictly (`surface_strictAntiOn`), stays positive (`surface_pos_before`), and hits zero
  uniquely at `t = transitionTime n F cb D j` (`surface_at_transition`, `surface_zero_iff`).
  Across all `j > 0`, the Sand product `j * √τ = n * F * cb * √(π * D) / 2` is
  current-independent (`sand_product`, `sand_total_current`, `sand_product_independent`,
  `identify_concentration_diffusivity`) and stands in the exact ratio `π / 2` to the unit-area
  Cottrell product (`sand_cottrell_ratio`).
- **Failure modes**: For `t > transitionTime n F cb D j`, the analytical continuation yields a
  negative surface concentration (`surface_neg_after`), marking exit from the single-species
  constant-flux regime. Violating `electrons_pos`, `faraday_pos`, `diffusivity_pos`, or
  `current_pos` at `0` causes Lean's `x / 0 = 0` to collapse `concentration` to `cb` or
  `transitionTime` to `0` (physically, `j = 0` never depletes), removing the hypotheses of
  `concentration_surface`, `transitionTime_pos`, `sand_product`, `surface_strictAntiOn`, and
  `surface_zero_iff`; violating `bulk_pos` at `cb = 0` zeroes `transitionTime` (breaking
  `transitionTime_pos` and leaving the pre-depletion interval `0 ≤ t < transitionTime` of
  `surface_pos_before` empty), whereas `cb < 0` leaves the physical positive-concentration domain
  and removes the `SandEquationModel` hypothesis of `transitionTime_pos`, `sand_product`, and
  `surface_pos_before` even though `transitionTime` remains strictly positive because it depends
  on `cb ^ 2`. Outside `SandEquationModel`, `concentration_time_zero` holds unconditionally for
  all real parameters and `transitionTime_scaling` holds for arbitrary real `n`, `F`, `cb`, `D`,
  `j` given `0 < k`; `concentration_eq`, `concentration_bulk`, `concentration_hasDerivAt_space`,
  `gradient_eq_cottrell_depletion`, `surface_flux`, and `diffusion_equation` require only `0 < D`
  and `0 < t` (holding even for `j ≤ 0`, `cb ≤ 0`, or `t > τ`); and `concentration_initial`
  requires only `0 < D` and `0 ≤ x`.
- **Prerequisite structure**: `SandEquationModel` (5 local fields, `Prop`-valued predicate indexed
  by `n F cb D j : ℝ`; no parent).

## Physical Scope
- Quantities use the units and types declared by this module.
- Positivity and regularity hypotheses mark its admissible regime.
- Equations follow the stated coordinates and constitutive conventions.
- Results cover the finite or asymptotic regime in their hypotheses.
- Behavior outside those hypotheses is not inferred by these results.
-/

@[expose] public section

namespace FormalChem.Electrochemistry.SandEquation

open Filter Real Set
open scoped Topology
open Chemlib.EnvironmentalAndGeochemistry.ContaminantTransport
  (erfc erfc_zero erfc_hasDerivAt erfc_tendsto_atTop)

noncomputable section

private def width (D t : ℝ) := 2 * √(D * t)

-- The primitive of minus the Gaussian tail in the similarity coordinate.
private def primitive (u : ℝ) := exp (-(u ^ 2)) / √π - u * erfc u

private theorem primitive_hasDerivAt (u : ℝ) : HasDerivAt primitive (-(erfc u)) u := by
  apply (((((hasDerivAt_id u).pow 2).neg.exp.div_const (√π)).sub
    ((hasDerivAt_id u).mul (erfc_hasDerivAt u)))).congr_deriv
  simp only [Pi.neg_apply, Pi.pow_apply, id_eq, Nat.cast_ofNat, Nat.add_one_sub_one,
      pow_one, mul_one]
  ring

/-- Constant-flux concentration profile, extended to the initial uniform datum at time zero. -/
@[no_expose] def concentration (n F cb D j x t : ℝ) : ℝ :=
  cb - j / (n * F * D) * (width D t * primitive (x / width D t))

/-- The similarity solution in dimensional variables. -/
theorem concentration_eq (n F cb j x : ℝ) {D t : ℝ} (hD : 0 < D) (ht : 0 < t) :
    concentration n F cb D j x t = cb - j / (n * F * √D) *
      (2 * √(t / π) * exp (-(x ^ 2) / (4 * D * t)) -
        x / √D * erfc (x / (2 * √(D * t)))) := by
  have hd := Real.sq_sqrt hD.le
  have hdt := Real.sq_sqrt (mul_pos hD ht).le
  have he : -((x / (2 * √(D * t))) ^ 2) = -(x ^ 2) / (4 * D * t) := by
    rw [div_pow, mul_pow, hdt]
    ring
  unfold concentration primitive width
  rw [he, Real.sqrt_div ht.le, Real.sqrt_mul hD.le]
  generalize erfc _ = e
  generalize exp _ = g
  simp only [div_eq_mul_inv, mul_inv_rev]
  rw [← hd, Real.sqrt_sq (Real.sqrt_nonneg _)]
  field_simp [(Real.sqrt_pos.mpr hD).ne', (Real.sqrt_pos.mpr ht).ne']

/-- The initial concentration takes the prescribed bulk value. -/
theorem concentration_time_zero (n F cb D j x : ℝ) :
    concentration n F cb D j x 0 = cb := by simp [concentration, width]

private theorem primitive_limit : Tendsto primitive atTop (𝓝 0) := by
  have hs : Tendsto (fun u : ℝ => u ^ 2) atTop atTop := tendsto_pow_atTop (by decide)
  have hg := tendsto_exp_neg_atTop_nhds_zero.comp hs
  have hm := (tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hs
  have hquot := HasDerivAt.lhopital_zero_atTop_on_Ioi (a := (0 : ℝ))
    (fun u _ => erfc_hasDerivAt u) (fun _ hu => hasDerivAt_inv (ne_of_gt hu))
    (fun u hu => neg_ne_zero.mpr (inv_ne_zero (pow_ne_zero 2 (ne_of_gt hu))))
    erfc_tendsto_atTop tendsto_inv_atTop_zero (l := 𝓝 (0 : ℝ)) (by
      simpa [Function.comp_def, mul_assoc, mul_comm, mul_left_comm] using hm.const_mul (2 / √π))
  change Tendsto (fun u => primitive u) _ _
  simpa [primitive, Function.comp_def, mul_comm] using (hg.div_const (√π)).sub hquot

/-- The concentration approaches its bulk value far from the electrode. -/
theorem concentration_bulk (n F cb j : ℝ) {D t : ℝ} (hD : 0 < D) (ht : 0 < t) :
    Tendsto (fun x => concentration n F cb D j x t) atTop (𝓝 cb) := by
  have hw : 0 < (width D t)⁻¹ := by unfold width; positivity
  have hp := primitive_limit.comp (tendsto_id.atTop_mul_const hw)
  simpa [concentration, Function.comp_def, div_eq_mul_inv] using
    ((hp.const_mul (width D t)).const_mul (j / (n * F * D))).const_sub cb

/-- The early-time limit away from the electrode equals the bulk concentration. -/
theorem concentration_initial (n F cb j : ℝ) {D x : ℝ} (hD : 0 < D) (hx : 0 ≤ x) :
    Tendsto (concentration n F cb D j x) (𝓝[>] 0) (𝓝 cb) := by
  change Tendsto (fun t => concentration n F cb D j x t) _ _
  have h : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hw : Tendsto (width D) (𝓝[>] 0) (𝓝 0) := by
    change Tendsto (fun t => width D t) _ _
    simpa [width] using ((h.const_mul D).sqrt.const_mul 2)
  rcases hx.eq_or_lt with rfl | hx
  · simpa [concentration] using
      ((hw.mul_const (primitive 0)).const_mul (j / (n * F * D))).const_sub cb
  · have hw' : Tendsto (width D) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨hw, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact mul_pos zero_lt_two (Real.sqrt_pos.mpr (mul_pos hD ht))
    have hp := primitive_limit.comp ((tendsto_inv_nhdsGT_zero.comp hw').const_mul_atTop hx)
    simpa [concentration, Function.comp_def, div_eq_mul_inv] using
      ((hw.mul hp).const_mul (j / (n * F * D))).const_sub cb

/-- The spatial gradient equals the imposed flux divided by diffusivity, times the
complementary error function. The smooth spatial extension includes the surface. -/
theorem concentration_hasDerivAt_space (n F cb j x : ℝ) {D t : ℝ} (hD : 0 < D) (ht : 0 < t) :
    HasDerivAt (fun y => concentration n F cb D j y t)
      (j / (n * F * D) * erfc (x / (2 * √(D * t)))) x := by
  have hw : width D t ≠ 0 := by unfold width; positivity
  apply (((((primitive_hasDerivAt _).comp x ((hasDerivAt_id x).div_const (width D t))).const_mul
    (width D t)).const_mul (j / (n * F * D))).const_sub cb).congr_deriv
  change -(j / (n * F * D) * (width D t * (-erfc (x / width D t) * (1 / width D t)))) =
    j / (n * F * D) * erfc (x / width D t)
  generalize erfc _ = e
  field_simp [hw]

/-- The normalized gradient is the unit-bulk Cottrell depletion at the same point. -/
theorem gradient_eq_cottrell_depletion (n F cb j x : ℝ) {D t : ℝ} (hD : 0 < D) (ht : 0 < t) :
    deriv (fun y => concentration n F cb D j y t) x =
      j / (n * F * D) * (1 - CottrellResponse.concentration 1 D x t) := by
  rw [(concentration_hasDerivAt_space n F cb j x hD ht).deriv,
    CottrellResponse.depletion_eq_erfc, one_mul]

/-- The inward consumption flux at the electrode, using the derivative from the solution side. -/
theorem surface_flux (n F cb j : ℝ) {D t : ℝ} (hD : 0 < D) (ht : 0 < t) :
    D * derivWithin (fun x => concentration n F cb D j x t) (Ici 0) 0 = j / (n * F) := by
  rw [(concentration_hasDerivAt_space n F cb j 0 hD ht).hasDerivWithinAt.derivWithin
    (uniqueDiffOn_Ici _ _ (show (0 : ℝ) ≤ 0 by rfl))]
  rw [zero_div, erfc_zero, mul_one, ← div_div, mul_div_cancel₀ _ hD.ne']

/-- Fick's second law for the explicit constant-flux solution. -/
theorem diffusion_equation (n F cb j x : ℝ) {D t : ℝ} (hD : 0 < D) (ht : 0 < t) :
    deriv (concentration n F cb D j x) t =
      D * deriv (deriv (fun y => concentration n F cb D j y t)) x := by
  let q := j / (n * F * D)
  let w := width D t
  have hw : w ≠ 0 := by dsimp [w, width]; positivity
  have hd : HasDerivAt (fun s : ℝ => D * s) D t := by simpa using (hasDerivAt_id t).const_mul D
  have hw' : HasDerivAt (width D) (2 * (D / w)) t :=
    (hd.sqrt (mul_pos hD ht).ne').const_mul 2
  have hu := (hasDerivAt_const t x).div hw' hw
  have ht' := ((hw'.mul ((primitive_hasDerivAt _).comp t hu)).const_mul q).const_sub cb
  have hx' := ((erfc_hasDerivAt _).comp x ((hasDerivAt_id x).div_const w)).const_mul q
  rw [show deriv (concentration n F cb D j x) t = _ from ht'.deriv,
    show deriv (fun y => concentration n F cb D j y t) = _ from
      funext fun y => (concentration_hasDerivAt_space n F cb j y hD ht).deriv]
  change _ = D * deriv (fun y => q * erfc (y / w)) x
  rw [show deriv (fun y => q * erfc (y / w)) x = _ from hx'.deriv]
  change -(q * (2 * (D / w) * primitive (x / w) +
    w * (-erfc (x / w) * ((0 * w - x * (2 * (D / w))) / w ^ 2)))) =
    D * (q * (-(2 / √π) * exp (-((x / w) ^ 2)) * (1 / w)))
  unfold primitive
  generalize erfc _ = e
  generalize exp _ = g
  field_simp [hw]
  ring

/-- Positive material and operating parameters for a consuming electrode. -/
structure SandEquationModel (n F cb D j : ℝ) : Prop where
  electrons_pos : 0 < n
  faraday_pos : 0 < F
  bulk_pos : 0 < cb
  diffusivity_pos : 0 < D
  current_pos : 0 < j

/-- Duration of the diffusion-controlled single-species regime. -/
def transitionTime (n F cb D j : ℝ) : ℝ := π * D * (n * F * cb) ^ 2 / (4 * j ^ 2)

variable {n F cb D j : ℝ}

/-- The surface concentration decreases according to a square root law. -/
theorem concentration_surface (h : SandEquationModel n F cb D j) (t : ℝ) :
    concentration n F cb D j 0 t = cb - 2 * j * √t / (n * F * √(π * D)) := by
  simp only [concentration, primitive, width, zero_div, zero_pow (by decide : 2 ≠ 0), neg_zero,
    exp_zero, zero_mul, sub_zero, Real.sqrt_mul h.diffusivity_pos.le, Real.sqrt_mul pi_pos.le]
  field_simp [h.electrons_pos.ne', h.faraday_pos.ne', h.diffusivity_pos.ne',
    (Real.sqrt_pos.mpr h.diffusivity_pos).ne', (Real.sqrt_pos.mpr pi_pos).ne']
  linear_combination -(2 * j * √t) * Real.sq_sqrt h.diffusivity_pos.le

/-- The Sand transition time is positive. -/
theorem transitionTime_pos (h : SandEquationModel n F cb D j) : 0 < transitionTime n F cb D j := by
  rcases h with ⟨hn, hF, hc, hD, hj⟩
  unfold transitionTime
  positivity

/-- Sand's equation in current density. -/
theorem sand_product (h : SandEquationModel n F cb D j) :
    j * √(transitionTime n F cb D j) = n * F * cb * √(π * D) / 2 := by
  rcases h with ⟨hn, hF, hc, hD, hj⟩
  rw [transitionTime, Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity : 0 ≤ π * D),
    Real.sqrt_sq (by positivity), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
    Real.sqrt_sq hj.le, show √(4 : ℝ) = 2 by norm_num]
  field_simp

/-- Total current equals density times the electrode area. -/
theorem sand_total_current (h : SandEquationModel n F cb D j) (A : ℝ) :
    (j * A) * √(transitionTime n F cb D j) = n * F * A * cb * √(π * D) / 2 := by
  linear_combination A * sand_product h

/-- The Sand product is independent of imposed current density. -/
theorem sand_product_independent (h : SandEquationModel n F cb D j) {k : ℝ} (hk : 0 < k) :
    j * √(transitionTime n F cb D j) = k * √(transitionTime n F cb D k) :=
  (sand_product h).trans (sand_product {h with current_pos := hk}).symm

/-- Inversion of the measured product uniquely recovers the bulk concentration times √D. -/
theorem identify_concentration_diffusivity (h : SandEquationModel n F cb D j) (p : ℝ) :
    j * √(transitionTime n F cb D j) = p ↔ cb * √D = 2 * p / (n * F * √π) := by
  rw [sand_product h, Real.sqrt_mul pi_pos.le,
    eq_div_iff (mul_ne_zero (mul_ne_zero h.electrons_pos.ne' h.faraday_pos.ne')
      (Real.sqrt_pos.mpr pi_pos).ne')]
  constructor <;> intro he <;> linarith only [he]

/-- Transition time obeys inverse square scaling in current density. -/
theorem transitionTime_scaling (n F cb D j : ℝ) {k : ℝ} (_hk : 0 < k) :
    transitionTime n F cb D (k * j) = transitionTime n F cb D j / k ^ 2 := by
  simp only [transitionTime, mul_pow, div_eq_mul_inv, mul_inv_rev]
  ring

/-- Comparison at equal material parameters and unit area (Cottrell current density). -/
theorem sand_cottrell_ratio (h : SandEquationModel n F cb D j) {t : ℝ} (ht : 0 < t) :
    (j * √(transitionTime n F cb D j)) / (CottrellResponse.current n F 1 cb D t * √t) =
      π / 2 := by
  rw [sand_product h, CottrellResponse.current_scaling n F 1 cb h.diffusivity_pos ht,
    CottrellResponse.cottrellCoefficient, Real.sqrt_mul pi_pos.le, mul_one]
  field_simp [h.electrons_pos.ne', h.faraday_pos.ne', h.bulk_pos.ne',
    (Real.sqrt_pos.mpr h.diffusivity_pos).ne', (Real.sqrt_pos.mpr pi_pos).ne']
  ring_nf
  rw [Real.sq_sqrt pi_pos.le]

/-- Surface concentration decreases strictly in time. -/
theorem surface_strictAntiOn (h : SandEquationModel n F cb D j) :
    StrictAntiOn (concentration n F cb D j 0) (Ici 0) := by
  intro a ha b _ hab
  rw [concentration_surface h, concentration_surface h]
  apply sub_lt_sub_left
  have hn := h.electrons_pos
  have hF := h.faraday_pos
  have hD := h.diffusivity_pos
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt ha hab)
    (mul_pos zero_lt_two h.current_pos)) (by positivity)

/-- Surface concentration vanishes at the transition time. -/
theorem surface_at_transition (h : SandEquationModel n F cb D j) :
    concentration n F cb D j 0 (transitionTime n F cb D j) = 0 := by
  rw [concentration_surface h, mul_assoc, sand_product h, sub_eq_zero, eq_comm,
    div_eq_iff (mul_ne_zero (mul_ne_zero h.electrons_pos.ne' h.faraday_pos.ne')
      (Real.sqrt_pos.mpr (mul_pos pi_pos h.diffusivity_pos)).ne')]
  ring

/-- Surface concentration stays positive before transition. -/
theorem surface_pos_before (h : SandEquationModel n F cb D j) {t : ℝ}
    (ht : 0 ≤ t) (he : t < transitionTime n F cb D j) :
    0 < concentration n F cb D j 0 t := by
  have hs := surface_strictAntiOn h (a := t) (b := transitionTime n F cb D j)
    ht (transitionTime_pos h).le he
  simpa only [surface_at_transition h] using hs

/-- Beyond depletion the mathematical continuation predicts a negative concentration. -/
theorem surface_neg_after (h : SandEquationModel n F cb D j) {t : ℝ}
    (ht : transitionTime n F cb D j < t) : concentration n F cb D j 0 t < 0 := by
  have hs := surface_strictAntiOn h (a := transitionTime n F cb D j) (b := t)
    (transitionTime_pos h).le ((transitionTime_pos h).trans ht).le ht
  simpa only [surface_at_transition h] using hs

/-- The transition time is the unique zero of the surface concentration. -/
theorem surface_zero_iff (h : SandEquationModel n F cb D j) {t : ℝ} (ht : 0 ≤ t) :
    concentration n F cb D j 0 t = 0 ↔ t = transitionTime n F cb D j := by
  constructor
  · intro hz
    exact (surface_strictAntiOn h).injOn ht (transitionTime_pos h).le
      (hz.trans (surface_at_transition h).symm)
  · rintro rfl
    exact surface_at_transition h

/-- At unit material parameters, doubling the current takes the transition from π/4 to π/16. -/
theorem worked_example : SandEquationModel 1 1 1 1 1 ∧
    transitionTime 1 1 1 1 1 = π / 4 ∧ transitionTime 1 1 1 1 2 = π / 16 := by
  refine ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ?_, ?_⟩ <;>
    norm_num [transitionTime]

end
end FormalChem.Electrochemistry.SandEquation
