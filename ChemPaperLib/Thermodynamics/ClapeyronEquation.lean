/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
import ChemPaperLib.Thermodynamics.ChemicalEquilibrium
import ChemPaperLib.EnvironmentalAndGeochemistry.PhaseBoundaryClapeyron

/-!
# Clapeyron and Clausius–Clapeyron equations for phase coexistence

For a pure substance, the chemical potential is the molar Gibbs energy.
With jumps oriented from the first phase to the second, differentiating their
equality along the pressure graph gives Δv dp/dT = Δs. At coexistence the
enthalpy jump is T Δs. The reciprocal-temperature plot and pressure ratios below
follow from these identities. Pressures inside logarithms are expressed in a
common fixed unit.

Reference: Callen, *Thermodynamics and an Introduction to Thermostatistics*,
2nd ed. (1985), Ch. 9.

## ModelAssumptions

- **Premise structure**: `IdealVapourAt` (5 local fields — `temperature_pos`, `pressure_pos`,
  `gasConstant_pos`, `idealGas`, `condensedVolume`; extends `CoexistenceAt ph p T` with 4
  inherited fields — `first_diff`, `second_diff`, `pressure_diff`, `equilibrium`).
- **Physical idealizations**: Coexisting phases have equal chemical potential. The vapor obeys the
  ideal gas law and condensed volume is set to zero.
- **Validity regime**: Positive pressure, absolute temperature and gas constant allow the ideal
  volume substitution.
- **Failure modes**: Finite condensed volume changes the volume difference and can require a
  correction to the ideal slope.
- **Regime-independent results**: The tangent identity uses differentiable coexistence alone,
  before the vapor approximation.

The two phases contain one nonreacting component. The local coexistence model
of `PhaseBoundaryClapeyron` requires differentiable molar Gibbs potentials
and a differentiable pressure graph on which the potentials agree locally.
Entropy and volume are the negative temperature partial and the pressure
partial. The exact slope in enthalpy form requires positive absolute
temperature and a nonzero volume jump. For the reduced vapour law,
`IdealVapourAt` adds positive pressure and gas constant, an ideal vapour and
zero condensed molar volume. Integration assumes constant molar enthalpy of
vaporization throughout the temperature interval.

## Scope and Catalog Clarifications

The catalogue's phrase “negligible vapour volume” reverses the approximation.
It is the condensed molar volume that is small compared with the vapour molar
volume. Setting the former to zero gives Δv = RT/p. Retaining it gives the
exact correction factor below. Critical points are excluded by the nonzero
volume jump. The slope of the straight-line plot measures the latent heat.
Its relation to the entropy at boiling is exact under the model. An empirical
Trouton estimate for that entropy requires separate data.
-/

namespace ChemPaperLib.Thermodynamics.ClapeyronEquation

open ChemPaperLib.EnvironmentalAndGeochemistry.PhaseBoundaryClapeyron
open MaxwellRelations GibbsHelmholtz Set Filter
open scoped Topology

noncomputable section

variable {ph : Phases} {p : ℝ → ℝ} {T R : ℝ}

/-- In a molar internal-energy chart the Gibbs differential recovers the
physical molar entropy, volume and enthalpy used in the coexistence model. -/
theorem gibbs_molar_properties {U : Field} {q : State → State} {z : State}
    (h : GibbsAt U q z) :
    molarEntropy (gibbs U q) z = (q z).1 ∧ molarVolume (gibbs U q) z = (q z).2 ∧
    molarEnthalpy (gibbs U q) z = enthalpyTP U q z := by
  have hd := (gibbs_differential h.energy h.state h.temp_eq h.pressure_eq).fderiv
  have hs : molarEntropy (gibbs U q) z = (q z).1 := by
    simp [molarEntropy, hd, oneForm]
  refine ⟨hs, by simp [molarVolume, hd, oneForm], ?_⟩
  rw [molarEnthalpy, hs]
  unfold gibbs enthalpyTP
  ring

/-- The chain rule for the two equal potentials gives both forms of the
Clapeyron slope. Equality at the coexistence point also fixes the latent heat. -/
theorem clapeyron (h : CoexistenceAt ph p T) (hT : 0 < T)
    (hv : jump molarVolume ph (T, p T) ≠ 0) :
    jump molarEnthalpy ph (T, p T) = T * jump molarEntropy ph (T, p T) ∧
    deriv p T = jump molarEntropy ph (T, p T) / jump molarVolume ph (T, p T) ∧
    deriv p T = jump molarEnthalpy ph (T, p T) / (T * jump molarVolume ph (T, p T)) :=
  ⟨coexistence_enthalpy_jump h.equilibrium.eq_of_nhds, clapeyron_entropy_slope h hv,
    clapeyron_enthalpy_slope h hT.ne' hv⟩

/-- An entropy-increasing transition slopes upwards on expansion and downwards
on contraction. The latter case includes melting of ordinary ice. -/
theorem slope_sign_of_entropy_gain (h : CoexistenceAt ph p T)
    (hs : 0 < jump molarEntropy ph (T, p T)) :
    (0 < jump molarVolume ph (T, p T) → 0 < deriv p T) ∧
    (jump molarVolume ph (T, p T) < 0 → deriv p T < 0) := by
  constructor
  · intro hv
    rw [clapeyron_entropy_slope h hv.ne']
    exact div_pos hs hv
  · intro hv
    rw [clapeyron_entropy_slope h hv.ne]
    exact div_neg_of_pos_of_neg hs hv

/-- Local assumptions for condensation/vaporization with the first phase
assigned zero volume and the second phase obeying the ideal gas law. -/
structure IdealVapourAt (ph : Phases) (p : ℝ → ℝ) (R T : ℝ) : Prop
    extends CoexistenceAt ph p T where
  temperature_pos : 0 < T
  pressure_pos : 0 < p T
  gasConstant_pos : 0 < R
  idealGas : p T * molarVolume ph.second (T, p T) = R * T
  condensedVolume : molarVolume ph.first (T, p T) = 0

/-- Differential Clausius–Clapeyron in temperature and inverse temperature.
The enthalpy may vary with temperature. -/
theorem clausiusClapeyron (h : IdealVapourAt ph p R T) :
    HasDerivAt (fun t => Real.log (p t)) (jump molarEnthalpy ph (T, p T) / (R * T ^ 2)) T ∧
    HasDerivAt (fun x => Real.log (p x⁻¹)) (-(jump molarEnthalpy ph (T, p T)) / R) T⁻¹ := by
  have hd := clausiusClapeyron_log_hasDerivAt h.toCoexistenceAt h.temperature_pos
    h.pressure_pos h.gasConstant_pos h.idealGas h.condensedVolume
  refine ⟨hd, ?_⟩
  have hi := hasDerivAt_inv (inv_ne_zero h.temperature_pos.ne')
  have hd' : HasDerivAt (fun t => Real.log (p t))
      (jump molarEnthalpy ph (T, p T) / (R * T ^ 2)) (T⁻¹)⁻¹ := by simpa using hd
  apply (hd'.comp T⁻¹ hi).congr_deriv
  simp only [inv_inv, inv_pow]
  field_simp [h.temperature_pos.ne']

/-- For an ideal vapour above a condensed phase of finite positive volume,
the exact pressure slope is the reduced slope divided by 1 − v_cond/v_vap.
A positive latent heat therefore gives a strict underestimate. -/
theorem finite_volume_correction (h : CoexistenceAt ph p T)
    (hT : 0 < T) (hp : 0 < p T) (hR : 0 < R)
    (hgas : p T * molarVolume ph.second (T, p T) = R * T)
    (hc : 0 < molarVolume ph.first (T, p T))
    (hv : molarVolume ph.first (T, p T) < molarVolume ph.second (T, p T)) :
    let ratio := molarVolume ph.first (T, p T) / molarVolume ph.second (T, p T)
    let reduced := p T * jump molarEnthalpy ph (T, p T) / (R * T ^ 2)
    deriv p T = reduced / (1 - ratio) ∧
      (0 < jump molarEnthalpy ph (T, p T) → reduced < deriv p T) := by
  dsimp only
  have hvap := hc.trans hv
  have hr := div_lt_one hvap |>.2 hv
  have hratio := div_pos hc hvap
  have hd := sub_pos.mpr hr
  have hj : 0 < jump molarVolume ph (T, p T) := sub_pos.mpr hv
  have he := clapeyron_enthalpy_slope h hT.ne' hj.ne'
  have factor : deriv p T = (p T * jump molarEnthalpy ph (T, p T) / (R * T ^ 2)) /
      (1 - molarVolume ph.first (T, p T) / molarVolume ph.second (T, p T)) := by
    rw [he, eq_div_iff hd.ne', show jump molarVolume ph (T, p T) =
      molarVolume ph.second (T, p T) - molarVolume ph.first (T, p T) from rfl,
      show R * T ^ 2 = (R * T) * T by ring, ← hgas]
    field_simp [hT.ne', hp.ne', hvap.ne', (sub_pos.mpr hv).ne']
  refine ⟨factor, fun hL => ?_⟩
  rw [factor, lt_div_iff₀ hd]
  have hpos := div_pos (mul_pos hp hL) (mul_pos hR (sq_pos_of_pos hT))
  nlinarith [mul_pos hpos hratio]

variable {I : Set ℝ} {a b L : ℝ}

/-- Positive latent heat and expansion make the exact coexistence pressure
strictly increasing on an interval, with continuity at included endpoints. -/
theorem exact_pressure_strictMonoOn (hI : Convex ℝ I) (hc : ContinuousOn p I)
    (h : ∀ t ∈ interior I, CoexistenceAt ph p t) (hT : ∀ t ∈ interior I, 0 < t)
    (hv : ∀ t ∈ interior I, 0 < jump molarVolume ph (t, p t))
    (hL : ∀ t ∈ interior I, 0 < jump molarEnthalpy ph (t, p t)) : StrictMonoOn p I := by
  apply strictMonoOn_of_deriv_pos hI hc
  intro t ht
  rw [clapeyron_enthalpy_slope (h t ht) (hT t ht).ne' (hv t ht).ne']
  exact div_pos (hL t ht) (mul_pos (hT t ht) (hv t ht))

/-- The corresponding strict monotonicity in the reduced ideal-vapour model. -/
theorem vapour_pressure_strictMonoOn (hI : Convex ℝ I) (hc : ContinuousOn p I)
    (h : ∀ t ∈ interior I, IdealVapourAt ph p R t)
    (hL : ∀ t ∈ interior I, 0 < jump molarEnthalpy ph (t, p t)) : StrictMonoOn p I := by
  apply strictMonoOn_of_deriv_pos hI hc
  intro t ht
  obtain m := h t ht
  rw [(clausiusClapeyron_pressure_hasDerivAt m.toCoexistenceAt m.temperature_pos
    m.pressure_pos m.gasConstant_pos m.idealGas m.condensedVolume).deriv]
  exact div_pos (mul_pos m.pressure_pos (hL t ht))
    (mul_pos m.gasConstant_pos (sq_pos_of_pos m.temperature_pos))

/-- For two external pressures attained on the vapour curve, the higher
external pressure has the higher boiling temperature. -/
theorem boiling_temperature_order (hI : Convex ℝ I) (hc : ContinuousOn p I)
    (h : ∀ t ∈ interior I, IdealVapourAt ph p R t)
    (hL : ∀ t ∈ interior I, 0 < jump molarEnthalpy ph (t, p t))
    (ha : a ∈ I) (hb : b ∈ I) {pa pb : ℝ} (ea : p a = pa) (eb : p b = pb) :
    pa < pb ↔ a < b := by
  rw [← ea, ← eb]
  exact (vapour_pressure_strictMonoOn hI hc h hL).lt_iff_lt ha hb

section ConstantLatentHeat

variable (hI : Convex ℝ I) (h : ∀ t ∈ I, IdealVapourAt ph p R t)
    (hL : ∀ t ∈ I, jump molarEnthalpy ph (t, p t) = L)
    (ha : a ∈ I) (hb : b ∈ I)
include hI h hL ha hb

/-- Two-temperature integrated Clausius–Clapeyron law. -/
theorem integrated_log_pressure :
    Real.log (p b / p a) = -(L / R) * (1 / b - 1 / a) := by
  rw [clausiusClapeyron_two_temperatures hI ha hb (h a ha).gasConstant_pos
    (fun t ht => (h t ht).toCoexistenceAt) (fun t ht => (h t ht).temperature_pos)
    (fun t ht => (h t ht).pressure_pos) (fun t ht => (h t ht).idealGas)
    (fun t ht => (h t ht).condensedVolume) hL]
  ring

/-- Vapour pressure at b in terms of the measured pressure at a. -/
theorem exponential_vapour_pressure :
    p b = p a * Real.exp (-(L / R) * (1 / b - 1 / a)) := by
  rw [← integrated_log_pressure hI h hL ha hb,
    Real.exp_log (div_pos (h b hb).pressure_pos (h a ha).pressure_pos)]
  field_simp [(h a ha).pressure_pos.ne']

/-- In inverse temperature coordinates the log pressure is affine with slope
−L/R and intercept log p(a) + L/(Ra). -/
theorem inverse_temperature_line :
    Real.log (p b) = (Real.log (p a) + L / R * a⁻¹) - L / R * b⁻¹ := by
  have he := integrated_log_pressure hI h hL ha hb
  rw [Real.log_div (h b hb).pressure_pos.ne' (h a ha).pressure_pos.ne'] at he
  simp only [one_div] at he
  linarith

/-- At a reference boiling temperature a, the fitted slope −L/R equals
−a Δs(a)/R. This is the entropy entering a Trouton estimate. -/
theorem boiling_entropy_plot :
    Real.log (p b / p a) =
      -(a * jump molarEntropy ph (a, p a) / R) * (1 / b - 1 / a) := by
  have hLa := coexistence_enthalpy_jump (h a ha).equilibrium.eq_of_nhds
  rw [integrated_log_pressure hI h hL ha hb, ← hLa, hL a ha]

end ConstantLatentHeat

/-- Affine molar Gibbs potential with constant entropy and volume. -/
def affineGibbs (offset entropy volume : ℝ) (z : State) : ℝ :=
  offset + oneForm (-entropy) volume z

private theorem affine_differential (c s v : ℝ) (z : State) :
    HasFDerivAt (affineGibbs c s v) (oneForm (-s) v) z := by
  exact (oneForm (-s) v).hasFDerivAt.const_add c

private theorem affine_jumps (a b s u v w : ℝ) (z : State) :
    let ph : Phases := ⟨affineGibbs a s v, affineGibbs b u w⟩
    jump molarEntropy ph z = u - s ∧ jump molarVolume ph z = w - v := by
  simp [jump, molarEntropy, molarVolume, (affine_differential _ _ _ _).fderiv, oneForm]

/-- Liquid and vapour with molar volumes 1 and 2, respectively. Their
potentials agree on p = T, where the exact pressure slope is +1. -/
theorem liquid_vapour_example (hT : 0 < T) :
    let ph : Phases := ⟨affineGibbs 0 0 1, affineGibbs 0 1 2⟩
    CoexistenceAt ph id T ∧ jump molarVolume ph (T, T) = 1 ∧
      jump molarEnthalpy ph (T, T) = T ∧ deriv (id : ℝ → ℝ) T = 1 := by
  dsimp only
  let ph : Phases := ⟨affineGibbs 0 0 1, affineGibbs 0 1 2⟩
  have hc : CoexistenceAt ph id T := by
    refine ⟨(affine_differential ..).differentiableAt,
      (affine_differential ..).differentiableAt, differentiableAt_id, ?_⟩
    exact Eventually.of_forall fun t => by simp [ph, affineGibbs, oneForm]; ring
  obtain ⟨hs, hv⟩ := affine_jumps 0 0 0 1 1 2 (T, T)
  norm_num at hs hv
  obtain ⟨hl, hd, _⟩ := clapeyron hc hT (hv ▸ one_ne_zero)
  exact ⟨hc, hv, by simpa only [ph, id_eq, hs, mul_one] using hl,
    by simpa only [ph, id_eq, hs, hv, div_one] using hd⟩

/-- A melting model with solid volume 2, liquid volume 1 and entropy of
fusion 1. Its positive-pressure branch p = 3 − T has slope −1. -/
theorem ice_like_melting_example (hT : 0 < T) (htop : T < 3) :
    let ph : Phases := ⟨affineGibbs 0 0 2, affineGibbs 3 1 1⟩
    let p := fun t : ℝ => 3 - t
    CoexistenceAt ph p T ∧ 0 < p T ∧ jump molarVolume ph (T, p T) = -1 ∧
      jump molarEnthalpy ph (T, p T) = T ∧ deriv p T = -1 := by
  let ph : Phases := ⟨affineGibbs 0 0 2, affineGibbs 3 1 1⟩
  let p := fun t : ℝ => 3 - t
  have hc : CoexistenceAt ph p T := by
    refine ⟨(affine_differential ..).differentiableAt,
      (affine_differential ..).differentiableAt,
          ((hasDerivAt_id T).const_sub 3).differentiableAt, ?_⟩
    exact Eventually.of_forall fun t => by simp [ph, p, affineGibbs, oneForm]; ring
  obtain ⟨hs, hv⟩ := affine_jumps 0 3 0 1 2 1 (T, p T)
  norm_num at hs hv
  obtain ⟨hl, hd, _⟩ := clapeyron hc hT (hv ▸ (by norm_num))
  exact ⟨hc, sub_pos.mpr htop, hv, by simpa only [ph, hs, mul_one] using hl,
    by simpa only [ph, hs, hv, div_neg, div_one] using hd⟩

/-- A reduced ideal-vapour model with R = 1 and constant latent heat 1.
The potentials 0 and 1 + T log p coexist along p(T) = exp(−1/T). -/
theorem constant_latent_heat_example (hT : 0 < T) :
    let ph : Phases := ⟨fun _ => 0, fun z => 1 + z.1 * Real.log z.2⟩
    let p := fun t : ℝ => Real.exp (-t⁻¹)
    IdealVapourAt ph p 1 T ∧ jump molarEnthalpy ph (T, p T) = 1 := by
  let p := fun t : ℝ => Real.exp (-t⁻¹)
  let z : State := (T, p T)
  let g : Potential := fun y => 1 + y.1 * Real.log y.2
  let ph : Phases := ⟨fun _ => 0, g⟩
  have hp : 0 < z.2 := Real.exp_pos _
  have hd : HasFDerivAt g (z.1 • z.2⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℝ +
      Real.log z.2 • ContinuousLinearMap.fst ℝ ℝ ℝ) z :=
    (((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := z)).mul
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.log hp.ne')).const_add 1
  have hs : molarEntropy g z = -Real.log (p T) := by
    unfold molarEntropy
    rw [hd.fderiv]
    simp [z]
  have hv : molarVolume g z = T * (p T)⁻¹ := by
    unfold molarVolume
    rw [hd.fderiv]
    simp [z]
  have dp : DifferentiableAt ℝ p T := ((hasDerivAt_inv hT.ne').neg.exp).differentiableAt
  have hc : CoexistenceAt ph p T := by
    refine ⟨differentiableAt_const _, hd.differentiableAt, dp, ?_⟩
    filter_upwards [eventually_ne_nhds hT.ne'] with t ht
    simp [ph, g, p, ht]
  have m : IdealVapourAt ph p 1 T := by
    refine ⟨hc, hT, hp, zero_lt_one, ?_, ?_⟩
    · change p T * molarVolume g z = 1 * T
      rw [hv]
      field_simp [show p T ≠ 0 from hp.ne']
    · simp [ph, molarVolume]
  refine ⟨m, ?_⟩
  rw [coexistence_enthalpy_jump hc.equilibrium.eq_of_nhds]
  change T * (molarEntropy g z - molarEntropy (fun _ => 0) z) = 1
  rw [hs]
  simp [molarEntropy, p, hT.ne']

end
end ChemPaperLib.Thermodynamics.ClapeyronEquation
