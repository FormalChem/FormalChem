import Chemlib.Electrochemistry.LimitingCurrent
import Chemlib.ChemicalEngineering.Transport
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Rotating disk electrode and the Levich equation

## ModelAssumptions

The disk rotates steadily in laminar flow. In the concentration boundary layer the
axial velocity follows the quadratic near-wall von Karman law. The single dilute
species has constant diffusivity, zero surface concentration, and a fixed positive
bulk concentration. Uniform accessibility neglects edge effects. The parameter
`a` is supplied by the hydrodynamic model. Its nominal value is used only in the
numerical corollaries. Radius is the length convention for all dimensionless groups.
-/

namespace FormalChem.Electrochemistry.RotatingDisk

open Filter MeasureTheory Set Topology
open Chemlib.Electrochemistry

noncomputable section

/-- Coefficient in the exponential obtained by integrating the axial velocity over depth. -/
def cubicRate (a D nu w : ℝ) : ℝ :=
  a * w ^ (3 / 2 : ℝ) / (3 * D * nu ^ (1 / 2 : ℝ))

def axialVelocity (a nu w z : ℝ) : ℝ :=
  -(a * w ^ (3 / 2 : ℝ) / nu ^ (1 / 2 : ℝ)) * z ^ 2

def kernel (b z : ℝ) : ℝ := Real.exp (-b * z ^ 3)

def thickness (b : ℝ) : ℝ := ∫ z in Ioi (0 : ℝ), kernel b z

def cubicIntegral : ℝ := thickness 1

def concentration (b bulk z : ℝ) : ℝ :=
  (bulk / thickness b) * ∫ s in (0 : ℝ)..z, kernel b s

def thicknessFactor (a : ℝ) : ℝ := cubicIntegral * (3 / a) ^ (1 / 3 : ℝ)

private theorem kernel_cont (b : ℝ) : Continuous (kernel b) := by unfold kernel; fun_prop

private theorem kernel_integrable {b : ℝ} (hb : 0 < b) : IntegrableOn (kernel b) (Ioi 0) := by
  unfold kernel
  simpa [Real.rpow_natCast] using
    (integrableOn_rpow_mul_exp_neg_mul_rpow (s := 0) (p := (3 : ℕ))
      (by norm_num) (by norm_num) hb)

private theorem thickness_gamma {b : ℝ} (hb : 0 < b) :
    thickness b = b ^ (-1 / 3 : ℝ) * Real.Gamma (4 / 3) := by
  simpa [thickness, kernel, Real.rpow_natCast, show ((3 : ℝ)⁻¹ + 1) = 4 / 3 by norm_num] using
    (integral_exp_neg_mul_rpow (p := (3 : ℕ)) (by norm_num) hb)

theorem cubicIntegral_eq_gamma : cubicIntegral = Real.Gamma (4 / 3) := by
  simp [cubicIntegral, thickness_gamma]

theorem thickness_pos {b : ℝ} (hb : 0 < b) : 0 < thickness b := by
  rw [thickness_gamma hb]
  exact mul_pos (Real.rpow_pos_of_pos hb _) (Real.Gamma_pos_of_pos (by norm_num))

theorem concentration_zero (b bulk : ℝ) : concentration b bulk 0 = 0 := by simp [concentration]

theorem concentration_at_infinity {b : ℝ} (hb : 0 < b) (bulk : ℝ) :
    Tendsto (concentration b bulk) atTop (𝓝 bulk) := by
  have h := (intervalIntegral_tendsto_integral_Ioi 0 (kernel_integrable hb) tendsto_id).const_mul
    (bulk / thickness b)
  change Tendsto (concentration b bulk) atTop (𝓝 (bulk / thickness b * thickness b)) at h
  rwa [div_mul_cancel₀ _ (thickness_pos hb).ne'] at h

theorem concentration_hasDerivAt (b bulk z : ℝ) :
    HasDerivAt (concentration b bulk) (bulk / thickness b * kernel b z) z :=
  (intervalIntegral.integral_hasDerivAt_right ((kernel_cont b).intervalIntegrable 0 z)
    (kernel_cont b).aestronglyMeasurable.stronglyMeasurableAtFilter
    (kernel_cont b).continuousAt).const_mul _

private theorem kernel_hasDerivAt (b z : ℝ) :
    HasDerivAt (kernel b) (kernel b z * (-3 * b * z ^ 2)) z := by
  apply ((((hasDerivAt_id z).fun_pow 3).const_mul (-b)).exp).congr_deriv
  dsimp [kernel]
  ring

/-- Steady axial convection and diffusion balance throughout the similarity profile. -/
theorem concentration_ode (a D nu w bulk z : ℝ) (hD : 0 < D) (hv : 0 < nu) :
    let c := concentration (cubicRate a D nu w) bulk
    D * deriv (deriv c) z = axialVelocity a nu w z * deriv c z := by
  let b := cubicRate a D nu w
  have hg : deriv (concentration b bulk) = fun s => bulk / thickness b * kernel b s :=
    funext fun s => (concentration_hasDerivAt b bulk s).deriv
  change D * deriv (deriv (concentration b bulk)) z = _ * deriv (concentration b bulk) z
  rw [hg, ((kernel_hasDerivAt b z).const_mul (bulk / thickness b)).deriv]
  dsimp only
  unfold b cubicRate axialVelocity
  field_simp [hD.ne', (Real.rpow_pos_of_pos hv (1 / 2 : ℝ)).ne']

theorem thickness_eq_surface_ratio (b : ℝ) {bulk : ℝ} (hc : 0 < bulk) :
    bulk / deriv (concentration b bulk) 0 = thickness b := by
  rw [(concentration_hasDerivAt ..).deriv]
  simp [kernel, hc.ne']

private theorem rate_pos {a D nu w : ℝ} (ha : 0 < a) (hD : 0 < D)
    (hv : 0 < nu) (hw : 0 < w) : 0 < cubicRate a D nu w := by unfold cubicRate; positivity

private theorem constant_on_ray {f : ℝ → ℝ} (hd : ∀ x ≥ 0, HasDerivAt f 0 x)
    {z : ℝ} (hz : 0 ≤ z) : f z = f 0 :=
  constant_of_has_deriv_right_zero (a := 0) (b := z)
    (fun x hx => (hd x hx.1).continuousAt.continuousWithinAt)
    (fun x hx => (hd x hx.1).hasDerivWithinAt) z ⟨hz, le_rfl⟩

/-- For any solution on the physical half-line, division of its gradient by the
similarity kernel gives a constant. The two boundary conditions fix both
integration constants, hence the normalized integral profile is unique. -/
theorem concentration_unique {a D nu w bulk : ℝ} (ha : 0 < a) (hD : 0 < D)
    (hv : 0 < nu) (hw : 0 < w) {c g : ℝ → ℝ} (hc : ∀ x ≥ 0, HasDerivAt c (g x) x)
    (hode : ∀ x ≥ 0, HasDerivAt g (axialVelocity a nu w x * g x / D) x)
    (hz : c 0 = 0) (hinf : Tendsto c atTop (𝓝 bulk)) :
    EqOn c (concentration (cubicRate a D nu w) bulk) (Ici 0) := by
  let b := cubicRate a D nu w
  have hb : 0 < b := rate_pos ha hD hv hw
  have hg (x : ℝ) (hx : 0 ≤ x) : g x = g 0 * kernel b x := by
    have hd (s : ℝ) (hs : 0 ≤ s) : HasDerivAt (fun t => g t / kernel b t) 0 s := by
      have hvel : axialVelocity a nu w s / D = -3 * b * s ^ 2 := by
        dsimp [axialVelocity, b, cubicRate]
        ring
      apply ((hode s hs).fun_div (kernel_hasDerivAt b s) (Real.exp_pos _).ne').congr_deriv
      rw [show axialVelocity a nu w s * g s / D = axialVelocity a nu w s / D * g s by ring,
        hvel]
      ring
    have h := constant_on_ray hd hx
    rw [show kernel b 0 = 1 by simp [kernel], div_one] at h
    exact (div_eq_iff (Real.exp_pos _).ne').mp h
  let v := g 0 * thickness b
  have heq (x : ℝ) (hx : 0 ≤ x) : c x = concentration b v x := by
    have hd (s : ℝ) (hs : 0 ≤ s) : HasDerivAt (fun t => c t - concentration b v t) 0 s := by
      apply ((hc s hs).fun_sub (concentration_hasDerivAt b v s)).congr_deriv
      simp [v, (thickness_pos hb).ne', hg s hs]
    have h := constant_on_ray hd hx
    exact sub_eq_zero.mp (by simpa only [hz, concentration_zero, sub_zero] using h)
  have hvlim : v = bulk := tendsto_nhds_unique (concentration_at_infinity hb v)
    (hinf.congr' ((eventually_ge_atTop (0 : ℝ)).mono heq))
  intro x hx
  exact hvlim ▸ heq x hx

theorem thickness_eq {a D nu w : ℝ} (ha : 0 < a) (hD : 0 < D) (hv : 0 < nu) (hw : 0 < w) :
    thickness (cubicRate a D nu w) =
      thicknessFactor a * D ^ (1 / 3 : ℝ) * nu ^ (1 / 6 : ℝ) * w ^ (-1 / 2 : ℝ) := by
  rw [thickness_gamma (rate_pos ha hD hv hw), ← cubicIntegral_eq_gamma]
  unfold cubicRate thicknessFactor
  rw [show (-1 / 3 : ℝ) = -(1 / 3) by ring, Real.rpow_neg (by positivity),
    ← Real.inv_rpow (by positivity),
    inv_div, show 3 * D * nu ^ (1 / 2 : ℝ) / (a * w ^ (3 / 2 : ℝ)) =
      (3 / a * D * nu ^ (1 / 2 : ℝ)) / w ^ (3 / 2 : ℝ) by ring]
  rw [Real.div_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow (by positivity) hD.le, ← Real.rpow_mul hv.le, ← Real.rpow_mul hw.le]
  norm_num
  rw [Real.rpow_neg hw.le]
  ring

/-- Current density from the upstream limiting-current law at the effective Nernst thickness. -/
def currentDensity (a n F D nu w bulk : ℝ) : ℝ :=
  LimitingCurrent.limitingCurrent n F D (thickness (cubicRate a D nu w)) bulk

/-- Faraday conversion of the wall gradient using the same sign convention as
the positive diffusion-limited consumption current in the upstream model. -/
theorem current_eq_surface_gradient (a n F D nu w bulk : ℝ) :
    currentDensity a n F D nu w bulk =
      n * F * D * deriv (concentration (cubicRate a D nu w) bulk) 0 := by
  rw [currentDensity, (concentration_hasDerivAt ..).deriv]
  unfold LimitingCurrent.limitingCurrent LimitingCurrent.massTransfer
  simp [kernel]
  ring

def levichSlope (a n F D nu bulk : ℝ) : ℝ :=
  (thicknessFactor a)⁻¹ * n * F * D ^ (2 / 3 : ℝ) * nu ^ (-1 / 6 : ℝ) * bulk

theorem levich_plot {a D nu w : ℝ} (ha : 0 < a) (hD : 0 < D) (hv : 0 < nu) (hw : 0 < w)
    (n F bulk : ℝ) :
    currentDensity a n F D nu w bulk = levichSlope a n F D nu bulk * Real.sqrt w := by
  have hδ : 0 < thickness (cubicRate a D nu w) :=
    thickness_pos (rate_pos ha hD hv hw)
  have hLim : LimitingCurrent.limitingCurrent n F D
      (thickness (cubicRate a D nu w)) bulk =
      n * F * D * bulk / thickness (cubicRate a D nu w) := by
    unfold LimitingCurrent.limitingCurrent LimitingCurrent.massTransfer
    field_simp [hδ.ne']
  rw [currentDensity, hLim, thickness_eq ha hD hv hw]
  unfold levichSlope
  have hd : D = D ^ (2 / 3 : ℝ) * D ^ (1 / 3 : ℝ) := by
    rw [← Real.rpow_add hD]; norm_num
  rw [show (-1 / 2 : ℝ) = -(1 / 2) by ring, Real.rpow_neg hw.le, ← Real.sqrt_eq_rpow,
    show (-1 / 6 : ℝ) = -(1 / 6) by ring, Real.rpow_neg hv.le]
  conv_lhs => lhs; rw [hd]
  have hfac : 0 < thicknessFactor a := by
    unfold thicknessFactor cubicIntegral
    exact mul_pos (thickness_pos one_pos) (Real.rpow_pos_of_pos (by positivity) _)
  field_simp [hfac.ne', (Real.sqrt_pos.2 hw).ne', (Real.rpow_pos_of_pos hD (1 / 3 : ℝ)).ne',
    (Real.rpow_pos_of_pos hv (1 / 6 : ℝ)).ne']

theorem current_div_sqrt {a D nu w : ℝ} (ha : 0 < a) (hD : 0 < D) (hv : 0 < nu) (hw : 0 < w)
    (n F bulk : ℝ) :
    currentDensity a n F D nu w bulk / Real.sqrt w = levichSlope a n F D nu bulk := by
  rw [levich_plot ha hD hv hw, mul_div_cancel_right₀ _ (Real.sqrt_pos.2 hw).ne']

theorem current_strictMono_rotation {a D nu n F bulk : ℝ} (ha : 0 < a) (hD : 0 < D)
    (hv : 0 < nu) (hn : 0 < n) (hF : 0 < F) (hc : 0 < bulk) :
    StrictMonoOn (fun w => currentDensity a n F D nu w bulk) (Ioi 0) := by
  intro x hx y hy hxy
  dsimp only
  rw [levich_plot ha hD hv hx, levich_plot ha hD hv hy]
  apply mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt hx.le hxy)
  unfold levichSlope thicknessFactor cubicIntegral
  have := thickness_pos (b := 1) one_pos
  positivity

theorem current_scale_rotation {a D nu w l : ℝ} (ha : 0 < a) (hD : 0 < D)
    (hv : 0 < nu) (hw : 0 < w) (hl : 0 < l) (n F bulk : ℝ) :
    currentDensity a n F D nu (l * w) bulk = Real.sqrt l * currentDensity a n F D nu w bulk := by
  rw [levich_plot ha hD hv (mul_pos hl hw), levich_plot ha hD hv hw, Real.sqrt_mul hl.le]
  ring

theorem thickness_scale_rotation {a D nu w l : ℝ} (ha : 0 < a) (hD : 0 < D)
    (hv : 0 < nu) (hw : 0 < w) (hl : 0 < l) :
    thickness (cubicRate a D nu (l * w)) = l ^ (-1 / 2 : ℝ) * thickness (cubicRate a D nu w) := by
  rw [thickness_eq ha hD hv (mul_pos hl hw), thickness_eq ha hD hv hw, Real.mul_rpow hl.le hw.le]
  ring

theorem current_scale_diffusivity {a D nu w l : ℝ} (ha : 0 < a) (hD : 0 < D)
    (hv : 0 < nu) (hw : 0 < w) (hl : 0 < l) (n F bulk : ℝ) :
    currentDensity a n F (l * D) nu w bulk =
      l ^ (2 / 3 : ℝ) * currentDensity a n F D nu w bulk := by
  rw [levich_plot ha (mul_pos hl hD) hv hw, levich_plot ha hD hv hw]
  unfold levichSlope
  rw [Real.mul_rpow hl.le hD.le]
  ring

theorem current_scale_viscosity {a D nu w l : ℝ} (ha : 0 < a) (hD : 0 < D)
    (hv : 0 < nu) (hw : 0 < w) (hl : 0 < l) (n F bulk : ℝ) :
    currentDensity a n F D (l * nu) w bulk =
      l ^ (-1 / 6 : ℝ) * currentDensity a n F D nu w bulk := by
  rw [levich_plot ha hD (mul_pos hl hv) hw, levich_plot ha hD hv hw]
  unfold levichSlope
  rw [Real.mul_rpow hl.le hv.le]
  ring

def totalCurrent (r a n F D nu w bulk : ℝ) : ℝ :=
  Real.pi * r ^ 2 * currentDensity a n F D nu w bulk

theorem totalCurrent_scale_radius (l r a n F D nu w bulk : ℝ) :
    totalCurrent (l * r) a n F D nu w bulk = l ^ 2 * totalCurrent r a n F D nu w bulk := by
  unfold totalCurrent; ring

theorem density_independent_radius {r : ℝ} (hr : 0 < r) (a n F D nu w bulk : ℝ) :
    totalCurrent r a n F D nu w bulk / (Real.pi * r ^ 2) = currentDensity a n F D nu w bulk := by
  unfold totalCurrent
  field_simp [Real.pi_pos.ne', hr.ne']

def sherwood (r a D nu w : ℝ) : ℝ :=
  LimitingCurrent.massTransfer D (thickness (cubicRate a D nu w)) * r / D

def reynolds (r nu w : ℝ) : ℝ := w * r ^ 2 / nu

def schmidt (nu D : ℝ) : ℝ := nu / D

theorem sherwood_relation {r a D nu w : ℝ} (hr : 0 < r) (ha : 0 < a) (hD : 0 < D)
    (hv : 0 < nu) (hw : 0 < w) :
    sherwood r a D nu w = (thicknessFactor a)⁻¹ * Real.sqrt (reynolds r nu w) *
      (schmidt nu D) ^ (1 / 3 : ℝ) := by
  unfold sherwood LimitingCurrent.massTransfer reynolds schmidt
  rw [thickness_eq ha hD hv hw, Real.sqrt_div (by positivity), Real.sqrt_mul hw.le,
    Real.sqrt_sq hr.le, Real.div_rpow hv.le hD.le, Real.sqrt_eq_rpow nu,
    show (1 / 2 : ℝ) = 1 / 3 + 1 / 6 by norm_num, Real.rpow_add hv,
    show (-1 / 2 : ℝ) = -(1 / 2) by ring, Real.rpow_neg hw.le, ← Real.sqrt_eq_rpow]
  have hn := (Real.rpow_pos_of_pos hv (1 / 3 : ℝ)).ne'
  field_simp [hD.ne', hn]

/-! ### Certification of the numerical coefficients

Log-convexity brackets the cube of a Gamma value one third of the way between
two arguments. Shift the arguments by 1536 using the exact Gamma recurrence;
the resulting endpoint comparisons are rational.
-/

private theorem gamma_third_cube {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    Real.Gamma ((2 * s + t) / 3) ^ 3 ≤ Real.Gamma s ^ 2 * Real.Gamma t := by
  have h := Real.Gamma_mul_add_mul_le_rpow_Gamma_mul_rpow_Gamma hs ht
    (a := 2 / 3) (b := 1 / 3) (by norm_num) (by norm_num) (by norm_num)
  rw [show 2 / 3 * s + 1 / 3 * t = (2 * s + t) / 3 by ring] at h
  have hh := pow_le_pow_left₀ (Real.Gamma_pos_of_pos (by positivity)).le h 3
  rw [mul_pow, ← Real.rpow_mul_natCast (Real.Gamma_pos_of_pos hs).le,
    ← Real.rpow_mul_natCast (Real.Gamma_pos_of_pos ht).le] at hh
  norm_num at hh
  exact hh

private def shiftRatio : ℕ → ℚ
  | 0 => 1
  | n + 1 => shiftRatio n * (n + 4 / 3) / (n + 1)

private theorem gamma_shift (n : ℕ) :
    Real.Gamma (n + 4 / 3) = (shiftRatio n : ℝ) * Real.Gamma (4 / 3) * Real.Gamma (n + 1) := by
  induction n with
  | zero => simp [shiftRatio]
  | succ n ih =>
    rw [Nat.cast_succ, show (n : ℝ) + 1 + 4 / 3 = (n + 4 / 3) + 1 by ring,
      Real.Gamma_add_one (by positivity : (n : ℝ) + 4 / 3 ≠ 0), ih,
      Real.Gamma_add_one (by positivity : (n : ℝ) + 1 ≠ 0), shiftRatio]
    push_cast
    field_simp

private theorem gamma_shift_bounds (n : ℕ) :
    let r := (shiftRatio n : ℝ) * Real.Gamma (4 / 3)
    (n : ℝ) + 1 / 3 ≤ r ^ 3 ∧ r ^ 3 ≤ n + 1 := by
  let x : ℝ := n
  let r := (shiftRatio n : ℝ) * Real.Gamma (4 / 3)
  have hs : Real.Gamma (x + 4 / 3) = r * Real.Gamma (x + 1) := gamma_shift n
  have hp : 0 < Real.Gamma (x + 1) ^ 3 := pow_pos (Real.Gamma_pos_of_pos (by positivity)) 3
  have h1 := gamma_third_cube (s := x + 1) (t := (x + 1) + 1) (by positivity) (by positivity)
  rw [show (2 * (x + 1) + ((x + 1) + 1)) / 3 = x + 4 / 3 by ring, hs,
    Real.Gamma_add_one (by positivity : x + 1 ≠ 0)] at h1
  have h2 := gamma_third_cube (s := x + 4 / 3) (t := x + 1 / 3) (by positivity) (by positivity)
  rw [show (2 * (x + 4 / 3) + (x + 1 / 3)) / 3 = x + 1 by ring, hs] at h2
  have hrec : (x + 1 / 3) * Real.Gamma (x + 1 / 3) = r * Real.Gamma (x + 1) := by
    rw [← Real.Gamma_add_one (by positivity), ← hs]
    congr 1; ring
  change x + 1 / 3 ≤ r ^ 3 ∧ r ^ 3 ≤ x + 1
  constructor
  · apply le_of_mul_le_mul_right _ hp
    calc
      (x + 1 / 3) * Real.Gamma (x + 1) ^ 3
          ≤ (x + 1 / 3) * ((r * Real.Gamma (x + 1)) ^ 2 * Real.Gamma (x + 1 / 3)) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = (r * Real.Gamma (x + 1)) ^ 2 * ((x + 1 / 3) * Real.Gamma (x + 1 / 3)) := by ring
      _ = r ^ 3 * Real.Gamma (x + 1) ^ 3 := by rw [hrec]; ring
  · apply le_of_mul_le_mul_right _ hp
    calc
      r ^ 3 * Real.Gamma (x + 1) ^ 3 = (r * Real.Gamma (x + 1)) ^ 3 := (mul_pow ..).symm
      _ ≤ _ := h1
      _ = (x + 1) * Real.Gamma (x + 1) ^ 3 := by ring

set_option maxRecDepth 16384 in
private theorem cubicIntegral_enclosure : 0.89291 < cubicIntegral ∧ cubicIntegral < 0.89305 := by
  obtain ⟨hl, hu⟩ := gamma_shift_bounds 1536
  let q := shiftRatio 1536
  have hq : (0 : ℚ) < q := by decide +kernel
  have hlq : (q * (89291 / 100000)) ^ 3 < 1536 + 1 / 3 := by decide +kernel
  have huq : (1537 : ℚ) < (q * (89305 / 100000)) ^ 3 := by decide +kernel
  have hp : (0 : ℝ) < q := by exact_mod_cast hq
  have hlo : ((q : ℝ) * 0.89291) ^ 3 < 1536 + 1 / 3 := by
    rw [show (0.89291 : ℝ) = 89291 / 100000 by norm_num]
    have h := (Rat.cast_lt (K := ℝ)).2 hlq
    push_cast at h
    exact h
  have hup : (1537 : ℝ) < ((q : ℝ) * 0.89305) ^ 3 := by
    rw [show (0.89305 : ℝ) = 89305 / 100000 by norm_num]
    have h := (Rat.cast_lt (K := ℝ)).2 huq
    push_cast at h
    exact h
  rw [cubicIntegral_eq_gamma]
  have ho : Odd (3 : ℕ) := by decide
  constructor
  · apply lt_of_mul_lt_mul_left _ hp.le
    exact ho.pow_lt_pow.mp (hlo.trans_le hl)
  · apply lt_of_mul_lt_mul_left _ hp.le
    exact ho.pow_lt_pow.mp (hu.trans_lt (by convert hup using 1; norm_num))

theorem cubicIntegral_bounds : 0.892 < cubicIntegral ∧ cubicIntegral < 0.894 := by
  obtain ⟨hl, hu⟩ := cubicIntegral_enclosure
  constructor <;> linarith

theorem levich_rounding_bounds :
    1.61 < thicknessFactor 0.51023 ∧ thicknessFactor 0.51023 < 1.615 ∧
    0.6195 < (thicknessFactor 0.51023)⁻¹ ∧ (thicknessFactor 0.51023)⁻¹ < 0.6205 := by
  let k := (3 / 0.51023 : ℝ) ^ (1 / 3 : ℝ)
  have hk : k ^ 3 = 3 / 0.51023 := by
    dsimp [k]
    rw [← Real.rpow_mul_natCast (by norm_num)]
    norm_num
  have ho : Odd (3 : ℕ) := by decide
  have hkl : 1.804894 < k := ho.pow_lt_pow.mp (by rw [hk]; norm_num)
  have hku : k < 1.804895 := ho.pow_lt_pow.mp (by rw [hk]; norm_num)
  obtain ⟨hl, hu⟩ := cubicIntegral_enclosure
  have hlow := mul_lt_mul_of_pos_left hkl (by norm_num : (0 : ℝ) < 0.89291) |>.trans
    (mul_lt_mul_of_pos_right hl (by linarith : 0 < k))
  have hhigh := (mul_lt_mul_of_pos_right hu (by linarith : 0 < k)).trans
    (mul_lt_mul_of_pos_left hku (by norm_num : (0 : ℝ) < 0.89305))
  change 1.61 < cubicIntegral * k ∧ cubicIntegral * k < 1.615 ∧
    0.6195 < (cubicIntegral * k)⁻¹ ∧ (cubicIntegral * k)⁻¹ < 0.6205
  have hpos : 0 < cubicIntegral * k := by linarith
  rw [← one_div, lt_div_iff₀ hpos, div_lt_iff₀ hpos]
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem levich_factor_bounds :
    1.61 < thicknessFactor 0.51023 ∧ thicknessFactor 0.51023 < 1.62 ∧
    0.619 < (thicknessFactor 0.51023)⁻¹ ∧ (thicknessFactor 0.51023)⁻¹ < 0.622 := by
  obtain ⟨hl, hu, il, iu⟩ := levich_rounding_bounds
  exact ⟨hl, by linarith, by linarith, by linarith⟩

end
end FormalChem.Electrochemistry.RotatingDisk
