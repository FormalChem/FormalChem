module

public import FormalChem.AnalyticalChemistry.ConductometricTitration
public import FormalChem.AnalyticalChemistry.IonSelectiveElectrodeSelectivity
public import FormalChem.AnalyticalChemistry.IsotopePatternMassSpectrometry
public import FormalChem.AnalyticalChemistry.PolyproticSpeciationAndTitration
public import FormalChem.AnalyticalChemistry.PrincipalComponentCalibration
public import FormalChem.AnalyticalChemistry.RedoxIndicatorTransition
public import FormalChem.AnalyticalChemistry.SignalAveragingAndFiltering
public import FormalChem.AnalyticalChemistry.StandardAdditionAndInternalStandard
public import FormalChem.AnalyticalChemistry.VanDeemterDerivation
public import FormalChem.SpectroscopyAndPhotochemistry.CircularDichroism
public import FormalChem.SpectroscopyAndPhotochemistry.LaserGain
public import FormalChem.SpectroscopyAndPhotochemistry.MoessbauerEffect

/-!
# Spectral readout and independent analytical calibrations

## Physical scope

The pH curve is a separate constant-volume calibration indexed by delivered base per
reference volume. Its use as an endpoint coordinate requires only strict monotonicity.
The electrochemical comparison uses matched temperature and positive ionic charge.
Optical channels see identical linear amplification. The line profile is centred before
smoothing. The final loss uses separately calibrated weights to express mass variance,
column dispersion and spectral residual in common units.

## Physical Scope
- Quantities use the units and types declared by this module.
- Positivity and regularity hypotheses mark its admissible regime.
- Equations follow the stated coordinates and constitutive conventions.
- Results cover the finite or asymptotic regime in their hypotheses.
- Behavior outside those hypotheses is not inferred by these results.
-/

@[expose] public section

namespace FormalChem.AnalyticalChemistry.AnalyticalSpectroscopySynthesis

open FormalChem.SpectroscopyAndPhotochemistry

open ConductometricTitration PolyproticSpeciationAndTitration in
/-- A mismatch in the pH coordinate forces a strict conductivity penalty at a strong endpoint. -/
theorem endpoint_penalty {n : ℕ} {K : ℕ → ℝ} {Ca Kw : ℝ}
    (p : PolyproticSpeciationAndTitration.PolyproticSpeciationModel n K Ca Kw)
    (s : ConductometricTitration.ConductometricTitrationModel) (m : MolarConductivities)
    (hH : m.cation < m.hydrogen) (hB : 0 < m.cation + m.hydroxide)
    {v : ℝ} (hv : 0 ≤ v) :
    corrected s m .strong (equivalenceVolume s) < corrected s m .strong v ↔
      titrationPH p (s.baseConcentration * v / s.initialVolume) ≠
        titrationPH p (s.acidMoles / s.initialVolume) := by
  rw [ne_eq, (titrationPH_strictMono p).injective.eq_iff,
    div_left_inj₀ s.volume_pos.ne', stoichiometry_iff]
  exact ⟨fun h e => (ne_of_lt h) (by rw [e]), strong_unique_minimum s m hH hB hv⟩

open IonSelectiveElectrodeSelectivity RedoxIndicatorTransition in
/-- A cation electrode reports the same potential increment as a matched redox couple. -/
theorem matched_nernst_increment (M : RedoxIndicatorTransition.RedoxIndicatorTransitionModel)
    (n : ℕ+) {E : ℝ → ℝ} {ref x y : ℝ}
    (h : IonSelectiveElectrodeSelectivity.IonSelectiveElectrodeModel E ref M.R M.T M.F (n : ℕ))
    (hx : 0 < x) (hy : 0 < y) :
    E x - E y = potential M n (x / y) - M.formalPotential := by
  rw [nernstPotentialDifference h hx hy, potential_eq_log_ratio M n (div_pos hx hy),
    add_sub_cancel_left, nernstFactor, Int.cast_natCast]

open LaserGain CircularDichroism StandardAdditionAndInternalStandard in
/-- Common laser amplification cancels from the normalized circular dichroism signal. -/
theorem amplified_dichroism {I g z : ℝ} (hI : 0 < I) (hg : 0 < g) (hz : 0 < z)
    (left right : ℝ) :
    kuhnFactor (channelSignal (intensity I g z) 1 left)
      (channelSignal (intensity I g z) 1 right) = kuhnFactor left right := by
  have hi := hI.trans ((intensity_gt_iff hI hz).mpr hg)
  simp only [kuhnFactor, channelSignal, one_mul, ← mul_sub, ← mul_add, mul_div_assoc]
  rw [← mul_div_assoc, mul_div_mul_left _ _ hi.ne']

open SignalAveragingAndFiltering in
/-- Rectangular smoothing strictly displaces a Mössbauer half-height point outwards. -/
theorem broadened_half_height {Γ a center E x : ℝ} (hΓ : 0 < Γ) (ha : 0 < a)
    (hE : MoessbauerEffect.lorentzian Γ center E = 1 / 2)
    (hx : smoothedLine (Γ / 2) a x = smoothedLine (Γ / 2) a 0 / 2) :
    |E - center| < |x| := by
  have hg := half_pos hΓ
  rw [(MoessbauerEffect.lorentzian_halfMax_iff hΓ center E).mp hE,
    (smoothedLine_half_max hg ha x).mp hx]
  exact lt_of_mul_lt_mul_left
    (lorentzian_resolution_loss hg ha (show (0 : ℝ) < 1 from zero_lt_one)).2.2.1
    (by norm_num)

open IsotopePatternMassSpectrometry PrincipalComponentCalibration VanDeemterDerivation
open Chemlib.AnalyticalChemistry.Chromatography

/-- Best rank-limited reconstruction and optimal flow bound a joint LC-MS loss from below. -/
theorem separation_loss_bound {ι σ : Type*} [Fintype ι] [Fintype σ]
    {P : PathEnsemble ι} {D κ df Df u w : ℝ} (M : DispersionMixture ι σ P D κ df Df)
    (hD : 0 < D) (hκ : 0 < κ) (hf : 0 < df) (hF : 0 < Df) (hu : 0 < u) (hw : 0 ≤ w)
    (atoms : List (Polynomial ℝ)) (ha : ∀ A ∈ atoms, IsEnvelope A) (scale : ℝ) (hscale : 0 ≤ scale)
    {m n : ℕ} (X Y : Design m n) (k : ℕ)
    (hr : Module.finrank ℝ (LinearMap.range Y) ≤ k) :
    scale * (atoms.map massVariance).sum +
        w * hMin (lengthVariance P / meanLength P) (2 * D) (2 * κ * df ^ 2 / Df) +
        discarded X k ≤
      scale * massVariance atoms.prod + w * plateHeight M u + frobeniusSq (X - Y) := by
  rw [← truncated_frobenius_error]
  have hm := mul_le_mul_of_nonneg_left (molecular_moments_add atoms ha).2.ge hscale
  exact add_le_add (add_le_add hm (mul_le_mul_of_nonneg_left
    ((derived_plateHeight_min_attainable M hD hκ hf hF).1 u hu) hw))
    (frobenius_best_approximation X Y k hr)

end FormalChem.AnalyticalChemistry.AnalyticalSpectroscopySynthesis
