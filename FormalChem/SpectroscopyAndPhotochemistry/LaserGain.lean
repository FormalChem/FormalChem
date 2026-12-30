module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Chemlib.SpectroscopyAndPhotochemistry.EinsteinCoefficients

/-!
# Small-signal gain, laser threshold and homogeneous gain saturation

A homogeneously broadened two-level gain medium amplifies a collimated beam.
The model is built on the upstream `EinsteinCoefficients` development: the
weighted detailed-balance relation `g₁ B₁₂ = g₂ B₂₁` turns the net stimulated
process (stimulated emission minus absorption) into a quantity proportional to
the population inversion `ΔN = N₂ - (g₂/g₁) N₁`, and the stimulated cross
section `σ > 0` is a positive multiple of `B₂₁`. The linear gain coefficient is
`g(ΔN) = σ ΔN`.

Three blocks are developed.

* **Beam propagation.** The paraxial transport equation `dI/dz = g I` has the
  unique solution `I(z) = I₀ exp(g z)`; the beam is amplified, transparent or
  absorbed exactly as `ΔN` is positive, zero or negative. In thermal
  equilibrium (Boltzmann populations at `T > 0`) the inversion is always
  negative, so a medium in equilibrium cannot provide optical gain.

* **Resonator threshold.** One round trip multiplies the intensity by
  `G_rt = R₁ R₂ exp(2(g - αᵢ)L)`. For a lossy cavity the round-trip gain equals
  one exactly at the positive threshold `g_th = αᵢ + (1/2L) ln(1/(R₁R₂))`, and
  exceeds one precisely when `g > g_th`, equivalently `ΔN > g_th/σ`.

* **Gain saturation.** The steady-state rate equations give the saturated gain
  `g(I) = g₀/(1 + I/I_s)`, strictly decreasing from `g₀` through `g₀/2` at
  `I = I_s` toward `0`. For the intracavity photon-flux equation
  `dI/dt = c_cav (g(I) - g_th) I`, the proved theorems establish rest-point
  uniqueness and the sign of the vector field everywhere (without proving ODE
  trajectory convergence). Below threshold `I = 0` is the unique nonnegative
  rest point and the photon flux is strictly negative for all `I > 0`; above
  threshold `I = 0` remains a rest point, the unique positive rest point
  `I_ss = I_s(g₀/g_th - 1)` clamps the gain to `g(I_ss) = g_th` and grows
  linearly with `g₀`, and the photon flux is strictly positive on `(0, I_ss)`
  and strictly negative for `I > I_ss`.

Reference: O. Svelto, *Principles of Lasers*, 5th ed. (Springer, 2010), Ch. 2.

## Physical Scope
- Quantities use the units and types declared by this module.
- Positivity and regularity hypotheses mark its admissible regime.
- Equations follow the stated coordinates and constitutive conventions.
- Results cover the finite or asymptotic regime in their hypotheses.
- Behavior outside those hypotheses is not inferred by these results.
-/

@[expose] public section

namespace FormalChem.SpectroscopyAndPhotochemistry.LaserGain

open Filter
open scoped Topology

noncomputable section

/-- A homogeneously broadened two-level gain medium. The upstream Einstein
coefficients `B₁₂`, `B₂₁` and the statistical weights carried by `atom` satisfy
the weighted detailed-balance relation. `lineShape` collects the positive
lineshape, photon-energy and group-velocity factors of the cross section. -/
structure GainMedium where
  /-- Atomic levels and statistical weights. -/
  atom : Chemlib.SpectroscopyAndPhotochemistry.EinsteinCoefficients.EinsteinCoefficientSystem
  /-- Absorption coefficient. -/
  B12 : ℝ
  /-- Stimulated emission coefficient. -/
  B21 : ℝ
  /-- Spectral factor in the cross section. -/
  lineShape : ℝ
  /-- Positive emission coefficient. -/
  B21_pos : 0 < B21
  /-- Positive spectral factor. -/
  lineShape_pos : 0 < lineShape
  /-- Detailed balance of the weighted coefficients. -/
  einstein : atom.g1 * B12 = atom.g2 * B21

namespace GainMedium

variable (med : GainMedium)

/-- Net stimulated-emission cross section, a positive multiple of `B₂₁`. -/
def crossSection : ℝ := med.lineShape * med.B21

/-- Population inversion `ΔN = N₂ - (g₂/g₁) N₁`. -/
def inversion (N1 N2 : ℝ) : ℝ := N2 - (med.atom.g2 / med.atom.g1) * N1

/-- Linear (small-signal) gain coefficient `g(ΔN) = σ ΔN`. -/
def linearGain (ΔN : ℝ) : ℝ := med.crossSection * ΔN

/-- Net stimulated rate density: stimulated emission `N₂ B₂₁` minus absorption
`N₁ B₁₂`, driven by the photon field `u`. -/
def netStimulatedRate (N1 N2 u : ℝ) : ℝ := (N2 * med.B21 - N1 * med.B12) * u

/-- The stimulated emission cross section is positive. -/
theorem crossSection_pos : 0 < med.crossSection :=
  mul_pos med.lineShape_pos med.B21_pos

/-- Using `g₁ B₁₂ = g₂ B₂₁`, the net stimulated process is proportional to the
population inversion: the absorption term `N₁ B₁₂` is exactly `N₁ (g₂/g₁) B₂₁`. -/
theorem netStimulatedRate_eq (N1 N2 u : ℝ) :
    med.netStimulatedRate N1 N2 u = med.B21 * med.inversion N1 N2 * u := by
  have hg1 : med.atom.g1 ≠ 0 := med.atom.g1_pos.ne'
  have hB12 : med.B12 = med.atom.g2 * med.B21 / med.atom.g1 := by
    rw [eq_div_iff hg1]; linear_combination med.einstein
  rw [netStimulatedRate, inversion, hB12]
  field_simp

end GainMedium

/-! ## Beam propagation along the amplifier -/

/-- Intensity profile `I(z) = I₀ exp(g z)`, the candidate solution of the
transport equation. -/
def intensity (I0 g z : ℝ) : ℝ := I0 * Real.exp (g * z)

/-- `I(z) = I₀ exp(g z)` solves the propagation equation `dI/dz = g I`. -/
theorem intensity_hasDerivAt (I0 g z : ℝ) :
    HasDerivAt (intensity I0 g) (g * intensity I0 g z) z := by
  have hlin : HasDerivAt (fun z => g * z) g z := by
    simpa using (hasDerivAt_id z).const_mul g
  have hexp : HasDerivAt (fun z => Real.exp (g * z)) (Real.exp (g * z) * g) z := hlin.exp
  have hmul := hexp.const_mul I0
  have hval : I0 * (Real.exp (g * z) * g) = g * intensity I0 g z := by
    rw [intensity]; ring
  exact hval ▸ hmul

/-- Uniqueness: any differentiable solution of `dI/dz = g I` with value `I₀` at
`z = 0` equals `I₀ exp(g z)`. The function `f(z) exp(-g z)` has zero derivative,
hence is constant. -/
theorem intensity_unique {I0 g : ℝ} (f : ℝ → ℝ)
    (hf : ∀ z, HasDerivAt f (g * f z) z) (h0 : f 0 = I0) (z : ℝ) :
    f z = intensity I0 g z := by
  have hderiv : ∀ w, HasDerivAt (fun w => f w * Real.exp (-(g * w))) 0 w := by
    intro w
    have he : HasDerivAt (fun w => Real.exp (-(g * w))) (Real.exp (-(g * w)) * -g) w := by
      have hlin0 : HasDerivAt (fun w => g * w) g w := by
        simpa using (hasDerivAt_id w).const_mul g
      exact hlin0.neg.exp
    have hmul := (hf w).mul he
    have hval : g * f w * Real.exp (-(g * w)) + f w * (Real.exp (-(g * w)) * -g) = 0 := by ring
    exact hval ▸ hmul
  have hdiff : Differentiable ℝ (fun w => f w * Real.exp (-(g * w))) :=
    fun w => (hderiv w).differentiableAt
  have hzero : ∀ w, deriv (fun w => f w * Real.exp (-(g * w))) w = 0 :=
    fun w => (hderiv w).deriv
  have key := is_const_of_deriv_eq_zero hdiff hzero z 0
  rw [h0] at key
  simp only [mul_zero, neg_zero, Real.exp_zero, mul_one] at key
  rw [Real.exp_neg] at key
  rw [intensity]
  field_simp at key
  linear_combination key

/-- Amplification over a length `L > 0` happens exactly when the gain
coefficient is positive. -/
theorem intensity_gt_iff {I0 g L : ℝ} (hI0 : 0 < I0) (hL : 0 < L) :
    I0 < intensity I0 g L ↔ 0 < g := by
  rw [intensity, lt_mul_iff_one_lt_right hI0, Real.one_lt_exp_iff,
    mul_pos_iff_of_pos_right hL]

/-- Transparency: the output equals the input exactly at zero gain. -/
theorem intensity_eq_iff {I0 g L : ℝ} (hI0 : 0 < I0) (hL : 0 < L) :
    intensity I0 g L = I0 ↔ g = 0 := by
  rw [intensity, mul_eq_left₀ hI0.ne', Real.exp_eq_one_iff, mul_eq_zero,
    or_iff_left hL.ne']

/-- Absorption: the output is below the input exactly at negative gain. -/
theorem intensity_lt_iff {I0 g L : ℝ} (hI0 : 0 < I0) (hL : 0 < L) :
    intensity I0 g L < I0 ↔ g < 0 := by
  rw [intensity, mul_lt_iff_lt_one_right hI0, Real.exp_lt_one_iff]
  constructor
  · intro h
    by_contra hg
    exact absurd h (not_lt.mpr (mul_nonneg (not_lt.mp hg) hL.le))
  · intro h
    exact mul_neg_of_neg_of_pos h hL

/-- Amplification happens exactly for a positive population inversion. -/
theorem amplification_iff (med : GainMedium) {ΔN I0 L : ℝ} (hI0 : 0 < I0) (hL : 0 < L) :
    I0 < intensity I0 (med.linearGain ΔN) L ↔ 0 < ΔN := by
  rw [intensity_gt_iff hI0 hL, GainMedium.linearGain,
    mul_pos_iff_of_pos_left med.crossSection_pos]

/-- Transparency happens exactly at zero inversion. -/
theorem transparency_iff (med : GainMedium) {ΔN I0 L : ℝ} (hI0 : 0 < I0) (hL : 0 < L) :
    intensity I0 (med.linearGain ΔN) L = I0 ↔ ΔN = 0 := by
  rw [intensity_eq_iff hI0 hL, GainMedium.linearGain, mul_eq_zero,
    or_iff_right med.crossSection_pos.ne']

/-- Absorption happens exactly for a negative inversion. -/
theorem absorption_iff (med : GainMedium) {ΔN I0 L : ℝ} (hI0 : 0 < I0) (hL : 0 < L) :
    intensity I0 (med.linearGain ΔN) L < I0 ↔ ΔN < 0 := by
  rw [intensity_lt_iff hI0 hL, GainMedium.linearGain]
  constructor
  · intro h
    by_contra hΔ
    exact absurd h (not_lt.mpr (mul_nonneg med.crossSection_pos.le (not_lt.mp hΔ)))
  · intro h
    exact mul_neg_of_pos_of_neg med.crossSection_pos h

/-- Populations in thermal equilibrium at `T > 0` have a strictly negative
inversion: a medium in equilibrium cannot amplify. Reuses the upstream
Boltzmann ratio from `Chemlib.SpectroscopyAndPhotochemistry.EinsteinCoefficients.Equilibrium`. -/
theorem thermal_no_inversion (med : GainMedium) {T N1 N2 A21 B12 B21 u : ℝ} (hT : 0 < T)
    (eqm : Chemlib.SpectroscopyAndPhotochemistry.EinsteinCoefficients.Equilibrium med.atom T N1 N2
      A21 B12 B21 u) :
    med.inversion N1 N2 < 0 := by
  have hN1 : 0 < N1 := eqm.lower_pos
  have hr : 0 < med.atom.g2 / med.atom.g1 := div_pos med.atom.g2_pos med.atom.g1_pos
  have hexp_lt :
      Real.exp (-(Chemlib.SpectroscopyAndPhotochemistry.EinsteinCoefficients.thermalExponent
        med.atom T)) < 1 := by
    rw [Real.exp_lt_one_iff, neg_lt_zero]
    exact Real.one_lt_exp_iff.mp
      (Chemlib.SpectroscopyAndPhotochemistry.EinsteinCoefficients.thermalExponential_gt_one med.atom
      hT)
  have hN2 : N2 = N1 * (med.atom.g2 / med.atom.g1 *
      Real.exp (-(Chemlib.SpectroscopyAndPhotochemistry.EinsteinCoefficients.thermalExponent
        med.atom T))) := by
    have hb := eqm.boltzmann
    field_simp [hN1.ne'] at hb
    linear_combination hb
  rw [GainMedium.inversion, hN2]
  have hfac : N1 * (med.atom.g2 / med.atom.g1 *
      Real.exp (-(Chemlib.SpectroscopyAndPhotochemistry.EinsteinCoefficients.thermalExponent
        med.atom T)))
      - med.atom.g2 / med.atom.g1 * N1
      = med.atom.g2 / med.atom.g1 * N1
        * (Real.exp (-(Chemlib.SpectroscopyAndPhotochemistry.EinsteinCoefficients.thermalExponent
          med.atom T)) - 1) := by ring
  rw [hfac]
  exact mul_neg_of_pos_of_neg (mul_pos hr hN1) (by linarith)

/-! ## Resonator round-trip threshold -/

/-- Intensity multiplier after one round trip of a linear cavity of length `L`
with distributed gain `g`, distributed loss `αᵢ` and mirror reflectivities
`R₁`, `R₂`. -/
def roundTripGain (R1 R2 g αi L : ℝ) : ℝ := R1 * R2 * Real.exp (2 * (g - αi) * L)

/-- Threshold gain `g_th = αᵢ + (1/2L) ln(1/(R₁R₂))`. -/
def thresholdGain (R1 R2 αi L : ℝ) : ℝ := αi + 1 / (2 * L) * Real.log (1 / (R1 * R2))

/-- The threshold gain is strictly positive for any physically lossy cavity
(either output coupling `R₁R₂ < 1` or internal loss `αᵢ > 0`). -/
theorem thresholdGain_pos {R1 R2 αi L : ℝ} (hL : 0 < L) (hαi : 0 ≤ αi)
    (hR1 : 0 < R1) (hR1' : R1 ≤ 1) (hR2 : 0 < R2) (hR2' : R2 ≤ 1)
    (hloss : R1 * R2 < 1 ∨ 0 < αi) : 0 < thresholdGain R1 R2 αi L := by
  have hP : 0 < R1 * R2 := mul_pos hR1 hR2
  have hPle : R1 * R2 ≤ 1 := le_trans (mul_le_of_le_one_right hR1.le hR2') hR1'
  have hcoef : 0 < 1 / (2 * L) := by positivity
  have hlog_nonneg : 0 ≤ Real.log (1 / (R1 * R2)) := by
    rw [one_div, Real.log_inv]
    linarith [Real.log_nonpos hP.le hPle]
  rw [thresholdGain]
  rcases hloss with h | h
  · have hlogpos : 0 < Real.log (1 / (R1 * R2)) := by
      rw [one_div, Real.log_inv]; linarith [Real.log_neg hP h]
    have := mul_pos hcoef hlogpos
    linarith
  · have := mul_nonneg hcoef.le hlog_nonneg
    linarith

/-- Linear bridge: `g = g_th ⟺ 2(g - αᵢ)L = ln(1/(R₁R₂))`. -/
private theorem gain_eq_thresholdGain_iff {R1 R2 g αi L : ℝ} (hL : 0 < L) :
    g = thresholdGain R1 R2 αi L ↔ 2 * (g - αi) * L = Real.log (1 / (R1 * R2)) := by
  rw [thresholdGain]
  constructor
  · intro h; subst h; field_simp; ring
  · intro h; field_simp; linear_combination h

/-- The round-trip gain equals one exactly at threshold. -/
theorem roundTripGain_eq_one_iff {R1 R2 g αi L : ℝ} (hL : 0 < L)
    (hR1 : 0 < R1) (hR2 : 0 < R2) :
    roundTripGain R1 R2 g αi L = 1 ↔ g = thresholdGain R1 R2 αi L := by
  have hP : 0 < R1 * R2 := mul_pos hR1 hR2
  have hPinv : (0 : ℝ) < 1 / (R1 * R2) := by positivity
  rw [gain_eq_thresholdGain_iff hL, roundTripGain]
  constructor
  · intro h
    have hexp : Real.exp (2 * (g - αi) * L) = 1 / (R1 * R2) := by
      rw [eq_div_iff hP.ne']; linear_combination h
    have := congrArg Real.log hexp
    rwa [Real.log_exp] at this
  · intro h
    rw [h, Real.exp_log hPinv, mul_one_div, div_self hP.ne']

/-- Linear bridge: `g_th < g ⟺ ln(1/(R₁R₂)) < 2(g - αᵢ)L`. -/
private theorem thresholdGain_lt_iff {R1 R2 g αi L : ℝ} (hL : 0 < L) :
    thresholdGain R1 R2 αi L < g ↔ Real.log (1 / (R1 * R2)) < 2 * (g - αi) * L := by
  rw [thresholdGain]
  have h2L : (0 : ℝ) < 2 * L := by positivity
  rw [show αi + 1 / (2 * L) * Real.log (1 / (R1 * R2)) < g
      ↔ 1 / (2 * L) * Real.log (1 / (R1 * R2)) < g - αi from by
        constructor <;> intro h <;> linarith]
  rw [one_div_mul_eq_div, div_lt_iff₀ h2L,
    show (g - αi) * (2 * L) = 2 * (g - αi) * L from by ring]

/-- The round-trip gain exceeds one exactly above threshold, equivalently when
the inversion exceeds `g_th/σ`. -/
theorem roundTripGain_gt_one_iff {R1 R2 g αi L : ℝ} (hL : 0 < L)
    (hR1 : 0 < R1) (hR2 : 0 < R2) :
    1 < roundTripGain R1 R2 g αi L ↔ thresholdGain R1 R2 αi L < g := by
  have hP : 0 < R1 * R2 := mul_pos hR1 hR2
  have hPinv : (0 : ℝ) < 1 / (R1 * R2) := by positivity
  rw [roundTripGain,
    show R1 * R2 * Real.exp (2 * (g - αi) * L)
      = Real.exp (2 * (g - αi) * L) * (R1 * R2) from by ring,
    ← div_lt_iff₀ hP, ← Real.log_lt_iff_lt_exp hPinv, thresholdGain_lt_iff hL]

/-- Above threshold in terms of the inversion: `g_th < σ ΔN ⟺ ΔN > g_th/σ`. -/
theorem gain_above_threshold_iff (med : GainMedium) {gth ΔN : ℝ} :
    gth < med.linearGain ΔN ↔ gth / med.crossSection < ΔN := by
  rw [GainMedium.linearGain, div_lt_iff₀ med.crossSection_pos, mul_comm ΔN med.crossSection]

/-! ## Homogeneous gain saturation and the intracavity steady state -/

/-- Saturated gain `g(I) = g₀/(1 + I/I_s)`. -/
def saturatedGain (g0 Is I : ℝ) : ℝ := g0 / (1 + I / Is)

/-- Steady-state inversion under pumping and stimulated emission. -/
def ssInversion (ΔN0 Is I : ℝ) : ℝ := ΔN0 / (1 + I / Is)

/-- Two-level steady-state balance: the small-signal inversion `ΔN₀` is depleted
by stimulated emission, which removes `ΔN · (I/I_s)` of inversion. -/
structure SaturationBalance (ΔN0 Is I ΔN : ℝ) : Prop where
  /-- Steady population balance. -/
  balance : ΔN0 - ΔN = ΔN * (I / Is)

/-- Solving the steady-state balance gives the saturated Lorentzian inversion. -/
theorem ssInversion_eq {ΔN0 Is I ΔN : ℝ} (hIs : 0 < Is) (hI : 0 ≤ I)
    (hbal : SaturationBalance ΔN0 Is I ΔN) : ΔN = ssInversion ΔN0 Is I := by
  have hden : 0 < 1 + I / Is := by have := div_nonneg hI hIs.le; linarith
  rw [ssInversion, eq_div_iff hden.ne']
  linear_combination -hbal.balance

/-- The saturated gain follows from the saturated inversion: `g(I) = σ ΔN(I) =
g₀/(1 + I/I_s)` with `g₀ = σ ΔN₀`. -/
theorem saturatedGain_from_inversion (med : GainMedium) (ΔN0 Is I : ℝ) :
    med.crossSection * ssInversion ΔN0 Is I
      = saturatedGain (med.crossSection * ΔN0) Is I := by
  rw [ssInversion, saturatedGain]; ring

/-- `g(0) = g₀`. -/
theorem saturatedGain_zero (g0 Is : ℝ) : saturatedGain g0 Is 0 = g0 := by
  rw [saturatedGain]; simp

/-- At the saturation intensity the gain is halved: `g(I_s) = g₀/2`. -/
theorem saturatedGain_half (g0 Is : ℝ) (hIs : 0 < Is) :
    saturatedGain g0 Is Is = g0 / 2 := by
  rw [saturatedGain, div_self hIs.ne']; norm_num

/-- The saturated gain is strictly decreasing in intensity on `[0, ∞)`. -/
theorem saturatedGain_strictAntiOn {g0 Is : ℝ} (hg0 : 0 < g0) (hIs : 0 < Is) :
    StrictAntiOn (saturatedGain g0 Is) (Set.Ici 0) := by
  intro a ha b _ hab
  have ha0 : (0 : ℝ) ≤ a := ha
  rw [saturatedGain, saturatedGain]
  refine div_lt_div_of_pos_left hg0 ?_ ?_
  · have := div_nonneg ha0 hIs.le; linarith
  · gcongr

/-- As the intensity grows without bound the saturated gain tends to zero. -/
theorem saturatedGain_tendsto_zero {g0 Is : ℝ} (hIs : 0 < Is) :
    Tendsto (saturatedGain g0 Is) atTop (𝓝 0) := by
  have hden : Tendsto (fun I => 1 + I / Is) atTop atTop :=
    tendsto_atTop_add_const_left atTop 1 (tendsto_id.atTop_div_const hIs)
  exact tendsto_const_nhds.div_atTop hden

/-- Photon-flux vector field `dI/dt = c_cav (g(I) - g_th) I`. -/
def photonFlux (g0 Is gth ccav I : ℝ) : ℝ :=
  ccav * (saturatedGain g0 Is I - gth) * I

/-- `I = 0` is always a rest point of the photon-flux equation. -/
theorem photonFlux_zero (g0 Is gth ccav : ℝ) : photonFlux g0 Is gth ccav 0 = 0 := by
  rw [photonFlux]; ring

/-- Clamped steady-state intensity `I_ss = I_s(g₀/g_th - 1)`. -/
def Iss (g0 Is gth : ℝ) : ℝ := Is * (g0 / gth - 1)

/-- `I_ss` is an affine, increasing function of the small-signal gain `g₀`. -/
theorem Iss_eq (g0 Is gth : ℝ) : Iss g0 Is gth = Is / gth * g0 - Is := by
  rw [Iss]; ring

/-- `I_ss` grows strictly and linearly with the small-signal gain. -/
theorem Iss_strictMono {Is gth : ℝ} (hgth : 0 < gth) (hIs : 0 < Is) :
    StrictMono (fun g0 => Iss g0 Is gth) := by
  intro a b hab
  simp only [Iss]
  have hdiv : a / gth < b / gth := by gcongr
  nlinarith [mul_lt_mul_of_pos_left hdiv hIs]

/-- Above threshold the steady-state intensity is strictly positive. -/
theorem Iss_pos {g0 Is gth : ℝ} (hg0gt : gth < g0) (hgth : 0 < gth) (hIs : 0 < Is) :
    0 < Iss g0 Is gth := by
  rw [Iss]
  have : 1 < g0 / gth := (one_lt_div₀ hgth).mpr hg0gt
  exact mul_pos hIs (by linarith)

/-- Gain clamping: at the positive steady state the saturated gain is pinned to
the threshold gain. -/
theorem gain_clamping {g0 Is gth : ℝ} (hg0gt : gth < g0) (hgth : 0 < gth) (hIs : 0 < Is) :
    saturatedGain g0 Is (Iss g0 Is gth) = gth := by
  have hg0 : 0 < g0 := lt_trans hgth hg0gt
  have hden : 1 + Iss g0 Is gth / Is = g0 / gth := by rw [Iss]; field_simp; ring
  have hcancel : g0 / (g0 / gth) = gth := by
    rw [div_div_eq_mul_div, mul_comm g0 gth, mul_div_assoc, div_self hg0.ne', mul_one]
  rw [saturatedGain, hden, hcancel]

/-- Above threshold `I_ss` solves the photon-flux rest-point equation. -/
theorem Iss_rest {g0 Is gth : ℝ} (hg0gt : gth < g0) (hgth : 0 < gth) (hIs : 0 < Is)
    (ccav : ℝ) : photonFlux g0 Is gth ccav (Iss g0 Is gth) = 0 := by
  rw [photonFlux, gain_clamping hg0gt hgth hIs]; ring

/-! ### Below threshold: `I = 0` is the unique nonnegative rest point, with negative flux for `I >
0` -/

/-- Below (or at) threshold the saturated gain stays strictly under threshold for
every positive intensity. -/
theorem below_threshold_sat_lt {g0 Is gth : ℝ} (hg0le : g0 ≤ gth) (hgth : 0 < gth)
    (hIs : 0 < Is) {I : ℝ} (hI : 0 < I) : saturatedGain g0 Is I < gth := by
  have hd : 0 < I / Is := div_pos hI hIs
  have hden : 0 < 1 + I / Is := by linarith
  rw [saturatedGain, div_lt_iff₀ hden]
  nlinarith [mul_pos hgth hd]

/-- Below threshold the photon flux is strictly negative for every positive
intensity. -/
theorem below_threshold_flux_neg {g0 Is gth ccav : ℝ} (hg0le : g0 ≤ gth) (hgth : 0 < gth)
    (hIs : 0 < Is) (hccav : 0 < ccav) {I : ℝ} (hI : 0 < I) :
    photonFlux g0 Is gth ccav I < 0 := by
  rw [photonFlux]
  have h1 : saturatedGain g0 Is I - gth < 0 := by
    have := below_threshold_sat_lt hg0le hgth hIs hI; linarith
  exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hccav h1) hI

/-- Below threshold `I = 0` is the unique nonnegative rest point. -/
theorem below_threshold_unique_rest {g0 Is gth ccav : ℝ} (hg0le : g0 ≤ gth) (hgth : 0 < gth)
    (hIs : 0 < Is) (hccav : 0 < ccav) {I : ℝ} (hI : 0 ≤ I) :
    photonFlux g0 Is gth ccav I = 0 ↔ I = 0 := by
  constructor
  · intro h
    rcases hI.lt_or_eq with hlt | heq
    · exact absurd h (below_threshold_flux_neg hg0le hgth hIs hccav hlt).ne
    · exact heq.symm
  · intro h; rw [h]; exact photonFlux_zero g0 Is gth ccav

/-! ### Above threshold: `I = 0` remains a rest point, and `I_ss` is the unique positive rest
point -/

/-- Above threshold `I = 0` is the unique nonnegative rest point apart from
`I_ss`; the unique positive rest point is `I_ss`. -/
theorem above_threshold_unique_rest {g0 Is gth ccav : ℝ} (hg0gt : gth < g0) (hgth : 0 < gth)
    (hIs : 0 < Is) (hccav : 0 < ccav) {I : ℝ} (hI : 0 < I) :
    photonFlux g0 Is gth ccav I = 0 ↔ I = Iss g0 Is gth := by
  constructor
  · intro h
    have hci : ccav * I ≠ 0 := (mul_pos hccav hI).ne'
    have hfac : saturatedGain g0 Is I - gth = 0 := by
      have hz : (saturatedGain g0 Is I - gth) * (ccav * I) = 0 := by
        rw [photonFlux] at h; linear_combination h
      exact (mul_eq_zero.mp hz).resolve_right hci
    have hsat : saturatedGain g0 Is I = gth := by linarith
    have hden : 0 < 1 + I / Is := by have := div_pos hI hIs; linarith
    rw [saturatedGain, div_eq_iff hden.ne'] at hsat
    have hstep : g0 / gth = 1 + I / Is := by
      rw [div_eq_iff hgth.ne']; linear_combination hsat
    rw [Iss, hstep]; field_simp; ring
  · intro h; rw [h]; exact Iss_rest hg0gt hgth hIs ccav

/-- For `0 < I < I_ss` the photon flux is strictly positive (`I = 0` remains a
rest point). -/
theorem above_threshold_flux_pos {g0 Is gth ccav : ℝ} (hg0gt : gth < g0) (hgth : 0 < gth)
    (hIs : 0 < Is) (hccav : 0 < ccav) {I : ℝ} (hI : 0 < I) (hlt : I < Iss g0 Is gth) :
    0 < photonFlux g0 Is gth ccav I := by
  have hg0 : 0 < g0 := lt_trans hgth hg0gt
  have hsa := saturatedGain_strictAntiOn hg0 hIs
  have hgt : gth < saturatedGain g0 Is I := by
    have := hsa (Set.mem_Ici.mpr hI.le)
      (Set.mem_Ici.mpr (Iss_pos hg0gt hgth hIs).le) hlt
    rwa [gain_clamping hg0gt hgth hIs] at this
  rw [photonFlux]
  exact mul_pos (mul_pos hccav (by linarith)) hI

/-- For `I > I_ss` the photon flux is strictly negative. Together with
`above_threshold_flux_pos` and `above_threshold_unique_rest`, this establishes the
vector-field sign around `I_ss` on `I > 0` (`I = 0` remains a rest point, and no
ODE trajectory convergence theorem is formalized here). -/
theorem above_threshold_flux_neg {g0 Is gth ccav : ℝ} (hg0gt : gth < g0) (hgth : 0 < gth)
    (hIs : 0 < Is) (hccav : 0 < ccav) {I : ℝ} (hlt : Iss g0 Is gth < I) :
    photonFlux g0 Is gth ccav I < 0 := by
  have hg0 : 0 < g0 := lt_trans hgth hg0gt
  have hIsspos := Iss_pos hg0gt hgth hIs
  have hI : 0 < I := lt_trans hIsspos hlt
  have hsa := saturatedGain_strictAntiOn hg0 hIs
  have hlt' : saturatedGain g0 Is I < gth := by
    have := hsa (Set.mem_Ici.mpr hIsspos.le) (Set.mem_Ici.mpr hI.le) hlt
    rwa [gain_clamping hg0gt hgth hIs] at this
  rw [photonFlux]
  exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hccav (by linarith)) hI

end

end FormalChem.SpectroscopyAndPhotochemistry.LaserGain
