module

public import Chemlib.Foundations.QuantityBridge
public import Chemlib.NuclearAndRadiochemistry.RadiationAttenuation
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Radiation dose quantities and shielding estimators

The mass coordinate parametrizes deposited energy. Radiation weighting is applied
within a tissue, then normalized tissue weights give the effective dose.

A steady, isotropic point source of a single energy emits the same number of
particles per unit time through every enclosing sphere. Finite source size and air
scatter are neglected. A homogeneous shield removes a constant fraction of the
uncollided beam per unit path length. The scattered contribution relative to the
transmitted primary dose is empirical and can depend on thickness. Geometry,
shielding and source strength are held fixed during each exposure.

Catalog reference: Knoll, Radiation Detection and Measurement (4th ed., 2010), Ch. 17.

## RadiationDoseModel

- **Premise structure**: `RadiationDoseModel` combines `SphereBalance` and `HomogeneousRemoval`
  with source strength, conversion, two radii, shield thickness, scatter fraction and duration.
  `DoseWeightingAssumptions` also fixes deposits, masses and both sets of weights.
  Its uniform deposition model requires positive masses and normalized tissue weights.
  Half- and tenth-value layers apply to primary beams at positive removal coefficients.
  They need not attenuate the scattered dose by the same factor.
- **Physical idealizations**: An isotropic point source illuminates a homogeneous slab. Scatter
  is specified relative to the transmitted primary at the selected thickness.
- **Validity regime**: Both radii are positive. Removal, path length, scatter and exposure time
  are nonnegative, with fixed geometry throughout the exposure.
- **Failure modes**: At the origin the inverse square law is singular. Spatially varying
  attenuation or time-dependent output requires a different exposure integral.
- **Regime-independent results**: `exposureDose_constant` holds for any constant rate and
  duration. Tissue weighting is independent of the source geometry.

## Physical Scope
- Quantities use the units and types declared by this module.
- Positivity and regularity hypotheses mark its admissible regime.
- Equations follow the stated coordinates and constitutive conventions.
- Results cover the finite or asymptotic regime in their hypotheses.
- Behavior outside those hypotheses is not inferred by these results.
-/

@[expose] public section

namespace FormalChem.NuclearAndRadiochemistry.RadiationDoseShielding

noncomputable section

open scoped BigOperators

/-- Local absorbed dose for deposited energy as a function of irradiated mass. -/
def absorbedDose (energy : ℝ → ℝ) (mass : ℝ) : ℝ := deriv energy mass

/-- Radiation types contribute additively to the equivalent dose in one tissue. -/
def equivalentDose {R : Type*} (types : Finset R) (weight dose : R → ℝ) : ℝ :=
  ∑ i ∈ types, weight i * dose i

/-- Tissue contributions to effective dose, using tissue equivalent doses. -/
def effectiveDose {T : Type*} [Fintype T] (weight equivalent : T → ℝ) : ℝ :=
  ∑ i, weight i * equivalent i

/-- The mass derivative of deposited energy determines dose. -/
theorem absorbedDose_of_energy_derivative {energy : ℝ → ℝ} {mass D : ℝ}
    (h : HasDerivAt energy D mass) : absorbedDose energy mass = D := h.deriv

/-- A uniform deposition density gives the same dose in every mass element. -/
theorem absorbedDose_uniform (offset density mass : ℝ) :
    absorbedDose (fun m => offset + density * m) mass = density := by
  apply absorbedDose_of_energy_derivative
  simpa using ((hasDerivAt_id mass).const_mul density).const_add offset

/-- Equivalent dose for a single radiation type. -/
theorem equivalentDose_single {R : Type*} (i : R) (weight dose : R → ℝ) :
    equivalentDose {i} weight dose = weight i * dose i := by
  simp [equivalentDose]

/-- Uniform tissue exposure gives the common equivalent dose. -/
theorem effectiveDose_uniform {T : Type*} [Fintype T] {weight : T → ℝ}
    (hnorm : ∑ i, weight i = 1) (H : ℝ) : effectiveDose weight (fun _ => H) = H := by
  simp [effectiveDose, ← Finset.sum_mul, hnorm]

/-- Normalized nonnegative tissue weights preserve a common interval of doses. -/
theorem effectiveDose_bounds {T : Type*} [Fintype T] {weight H : T → ℝ} {lo hi : ℝ}
    (hw : ∀ i, 0 ≤ weight i) (hnorm : ∑ i, weight i = 1)
    (hH : ∀ i, lo ≤ H i ∧ H i ≤ hi) :
    lo ≤ effectiveDose weight H ∧ effectiveDose weight H ≤ hi := by
  constructor
  · calc lo = effectiveDose weight (fun _ => lo) := (effectiveDose_uniform hnorm lo).symm
         _ ≤ effectiveDose weight H :=
           Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hH i).1 (hw i)
  · calc effectiveDose weight H ≤ effectiveDose weight (fun _ => hi) :=
           Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hH i).2 (hw i)
         _ = hi := effectiveDose_uniform hnorm hi

/-- Area times uniform radial fluence (or fluence rate) equals the source total. -/
def SphereBalance (fluence : ℝ → ℝ) (source : ℝ) : Prop :=
  ∀ r, 0 < r → fluence r * (4 * Real.pi * r ^ 2) = source

/-- Sphere balance fixes the fluence. -/
theorem fluence_of_sphere_balance {fluence : ℝ → ℝ} {source r : ℝ}
    (balance : SphereBalance fluence source) (hr : 0 < r) :
    fluence r = source / (4 * Real.pi * r ^ 2) :=
  (eq_div_iff (by positivity)).2 (balance r hr)

/-- Fluence follows the inverse-square law. -/
theorem fluence_inverse_square {fluence : ℝ → ℝ} {source r₀ r : ℝ}
    (balance : SphereBalance fluence source) (h₀ : 0 < r₀) (hr : 0 < r) :
    fluence r = fluence r₀ * (r₀ / r) ^ 2 := by
  rw [fluence_of_sphere_balance balance hr, fluence_of_sphere_balance balance h₀]
  field_simp [Real.pi_ne_zero, h₀.ne', hr.ne']

/-- Dose per unit fluence times the uncollided fluence rate at a given radius. -/
def doseRate (conversion : ℝ) (flux : ℝ → ℝ) (r : ℝ) : ℝ := conversion * flux r

/-- Dose rate follows the inverse-square law. -/
theorem doseRate_inverse_square {flux : ℝ → ℝ} {source r₀ r : ℝ}
    (balance : SphereBalance flux source) (h₀ : 0 < r₀) (hr : 0 < r) (conversion : ℝ) :
    doseRate conversion flux r = doseRate conversion flux r₀ * (r₀ / r) ^ 2 := by
  unfold doseRate
  rw [fluence_inverse_square balance h₀ hr, mul_assoc]

/-- Doubling distance quarters the dose rate. -/
theorem doseRate_double_distance {flux : ℝ → ℝ} {source r : ℝ}
    (balance : SphereBalance flux source) (hr : 0 < r) (conversion : ℝ) :
    doseRate conversion flux (2 * r) = doseRate conversion flux r / 4 := by
  rw [doseRate_inverse_square balance hr (by positivity : 0 < 2 * r) conversion]
  field_simp [hr.ne']
  ring

/-- Unit incident transmission and local removal on the physical thickness half-line. -/
def HomogeneousRemoval (transmission : ℝ → ℝ) (mu : ℝ) : Prop :=
  transmission 0 = 1 ∧ ∀ x ∈ Set.Ici 0,
    HasDerivWithinAt transmission (-mu * transmission x) (Set.Ici 0) x

/-- Constant removal gives exponential transmission. -/
theorem transmission_of_removal {transmission : ℝ → ℝ} {mu x : ℝ}
    (removal : HomogeneousRemoval transmission mu) (hx : 0 ≤ x) :
    transmission x = Real.exp (-(mu * x)) := by
  exact Chemlib.NuclearAndRadiochemistry.RadiationAttenuation.normalized_intensity_eq_exp_of_within
    removal.1 removal.2 hx

/-- Transmission is positive and at most one. -/
theorem transmission_bounds {transmission : ℝ → ℝ} {mu x : ℝ}
    (removal : HomogeneousRemoval transmission mu) (hmu : 0 ≤ mu) (hx : 0 ≤ x) :
    0 < transmission x ∧ transmission x ≤ 1 := by
  rw [transmission_of_removal removal hx]
  exact ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hmu hx))⟩

/-- Empirical scattered dose relative to the primary is added to the primary. -/
def shieldedRate (incident transmission scatterFraction : ℝ) : ℝ :=
  incident * transmission + scatterFraction * (incident * transmission)

/-- Ratio of total dose to primary dose for a given relative scatter contribution. -/
def buildupFactor (scatterFraction : ℝ) : ℝ := 1 + scatterFraction

/-- Shielded dose rate including buildup. -/
theorem shieldedRate_with_buildup {transmission : ℝ → ℝ} {mu x : ℝ}
    (removal : HomogeneousRemoval transmission mu) (hx : 0 ≤ x) (incident scatter : ℝ) :
    shieldedRate incident (transmission x) scatter =
      incident * Real.exp (-(mu * x)) * buildupFactor scatter := by
  rw [transmission_of_removal removal hx]
  unfold shieldedRate buildupFactor
  ring

/-- Scattering cannot reduce the primary contribution. -/
theorem primaryRate_le_shieldedRate {incident transmission scatter : ℝ}
    (hi : 0 ≤ incident) (ht : 0 ≤ transmission) (hs : 0 ≤ scatter) :
    incident * transmission ≤ shieldedRate incident transmission scatter := by
  unfold shieldedRate
  exact le_add_of_nonneg_right (mul_nonneg hs (mul_nonneg hi ht))

/-- Integrate dose rate over the exposure interval. -/
def exposureDose (rate : ℝ → ℝ) (duration : ℝ) : ℝ := ∫ t in (0 : ℝ)..duration, rate t

/-- Constant exposure integrates to rate times duration. -/
theorem exposureDose_constant (rate duration : ℝ) :
    exposureDose (fun _ => rate) duration = duration * rate := by
  simp [exposureDose]

/-- Combined effects of duration, distance and shielding. -/
theorem time_distance_shielding {flux transmission : ℝ → ℝ} {source mu r₀ r x : ℝ}
    (balance : SphereBalance flux source) (h₀ : 0 < r₀) (hr : 0 < r)
    (removal : HomogeneousRemoval transmission mu) (hx : 0 ≤ x)
    (conversion duration scatter : ℝ) :
    exposureDose (fun _ => shieldedRate (doseRate conversion flux r) (transmission x) scatter)
      duration = duration * doseRate conversion flux r₀ * (r₀ / r) ^ 2 *
        Real.exp (-(mu * x)) * buildupFactor scatter := by
  rw [exposureDose_constant, shieldedRate_with_buildup removal hx,
    doseRate_inverse_square balance h₀ hr]
  ring

/-- One steady exposure with an unshielded reference measurement. -/
structure RadiationDoseModel where
  /-- Particle emission rate. -/
  source : ℝ
  /-- Unshielded fluence rate versus radius. -/
  flux : ℝ → ℝ
  /-- Dose per unit fluence. -/
  conversion : ℝ
  /-- Reference radius. -/
  r₀ : ℝ
  /-- Exposure radius. -/
  r : ℝ
  /-- Linear removal coefficient. -/
  mu : ℝ
  /-- Primary transmission versus path length. -/
  transmission : ℝ → ℝ
  /-- Shield path length. -/
  x : ℝ
  /-- Scattered dose divided by transmitted primary dose. -/
  scatter : ℝ
  /-- Exposure time. -/
  duration : ℝ
  /-- The source emits particles. -/
  source_pos : 0 < source
  /-- Every enclosing sphere carries the same current. -/
  balance : SphereBalance flux source
  /-- Positive fluence produces positive dose. -/
  conversion_pos : 0 < conversion
  /-- The reference lies away from the source. -/
  reference_pos : 0 < r₀
  /-- The exposure lies away from the source. -/
  radius_pos : 0 < r
  /-- The shield cannot amplify the primary beam. -/
  mu_nonneg : 0 ≤ mu
  /-- Transmission starts at unity and follows first-order removal. -/
  removal : HomogeneousRemoval transmission mu
  /-- The path includes the unshielded limit. -/
  x_nonneg : 0 ≤ x
  /-- Scatter adds a nonnegative contribution. -/
  scatter_nonneg : 0 ≤ scatter
  /-- Exposure runs forward in time. -/
  duration_nonneg : 0 ≤ duration

/-- A unit source with inverse-square flux and one attenuation length of shielding. -/
theorem RadiationDoseModel_nonempty : Nonempty RadiationDoseModel := by
  refine ⟨⟨1, fun r => 1 / (4 * Real.pi * r ^ 2), 1, 1, 2, 1, fun x => Real.exp (-x),
    1, 1 / 2, 1, by norm_num, ?_, by norm_num, by norm_num, by norm_num, by norm_num,
    ?_, by norm_num, by norm_num, by norm_num⟩⟩
  · intro r hr
    exact div_mul_cancel₀ _ (by positivity : 4 * Real.pi * r ^ 2 ≠ 0)
  · refine ⟨by simp, fun x _ => ?_⟩
    simpa [mul_comm] using ((hasDerivAt_id' x).neg.exp.hasDerivWithinAt (s := Set.Ici 0))

/-- Primary transmission stays strictly positive and cannot exceed unity. -/
theorem RadiationDoseModel.primary_bounds (m : RadiationDoseModel) :
    0 < m.transmission m.x ∧ m.transmission m.x ≤ 1 :=
  transmission_bounds m.removal m.mu_nonneg m.x_nonneg

/-- Omitting scatter gives a lower bound on the dose rate behind the shield. -/
theorem RadiationDoseModel.primary_le_total (m : RadiationDoseModel) :
    doseRate m.conversion m.flux m.r * m.transmission m.x ≤
      shieldedRate (doseRate m.conversion m.flux m.r) (m.transmission m.x) m.scatter := by
  apply primaryRate_le_shieldedRate _ m.primary_bounds.1.le m.scatter_nonneg
  unfold doseRate
  rw [fluence_of_sphere_balance m.balance m.radius_pos]
  exact mul_nonneg m.conversion_pos.le (div_nonneg m.source_pos.le (by positivity))

/-- Predict total exposure from the unshielded dose rate at the reference radius. -/
theorem RadiationDoseModel.exposure_from_reference (m : RadiationDoseModel) :
    exposureDose (fun _ => shieldedRate (doseRate m.conversion m.flux m.r)
      (m.transmission m.x) m.scatter) m.duration =
      m.duration * doseRate m.conversion m.flux m.r₀ * (m.r₀ / m.r) ^ 2 *
        Real.exp (-(m.mu * m.x)) * buildupFactor m.scatter :=
  time_distance_shielding m.balance m.reference_pos m.radius_pos m.removal m.x_nonneg
    m.conversion m.duration m.scatter

open Chemlib.Foundations.Units Chemlib.Foundations.QuantityBridge

/-- Uniform deposits by tissue and radiation type, with a homogeneous shield. -/
structure DoseWeightingAssumptions (T R : Type*) [Fintype T] [Fintype R] where
  /-- Weight assigned to each tissue. -/
  tissue : T → ℝ
  /-- Weight assigned to each radiation type. -/
  radiation : R → ℝ
  /-- Mass of each tissue. -/
  mass : T → Quantity (base .mass)
  /-- Energy deposited by tissue and radiation type. -/
  deposit : T → R → Quantity Energy
  /-- Tissue weights sum to unity. -/
  normalized : ∑ i, tissue i = 1
  /-- Tissue weights are nonnegative. -/
  tissue_nonneg : ∀ i, 0 ≤ tissue i
  /-- Radiation weights are nonnegative. -/
  radiation_nonneg : ∀ j, 0 ≤ radiation j
  /-- Every tissue mass is positive. -/
  mass_pos : ∀ i, 0 < (mass i).value
  /-- Deposited energy is nonnegative. -/
  deposit_nonneg : ∀ i j, 0 ≤ (deposit i j).value
  /-- Linear attenuation coefficient. -/
  mu : ℝ
  /-- The attenuation coefficient is positive. -/
  mu_pos : 0 < mu
  /-- Transmission as a function of shield thickness. -/
  beam : ℝ → ℝ
  /-- The beam satisfies homogeneous removal. -/
  removal : HomogeneousRemoval beam mu

/-- One tissue, one radiation type and one attenuation length. -/
theorem doseWeighting_nonempty : Nonempty (DoseWeightingAssumptions Unit Unit) := by
  refine ⟨⟨fun _ => 1, fun _ => 1, fun _ => ⟨1⟩, fun _ _ => ⟨1⟩, by simp,
    fun _ => zero_le_one, fun _ => zero_le_one, fun _ => zero_lt_one,
    fun _ _ => zero_le_one, 1, zero_lt_one, fun x => Real.exp (-x), by simp, ?_⟩⟩
  intro x _
  simpa [mul_comm] using ((hasDerivAt_id' x).neg.exp.hasDerivWithinAt (s := Set.Ici 0))

variable {T R : Type*} [Fintype T] [Fintype R] (s : DoseWeightingAssumptions T R)

/-- Uniform deposition gives absorbed energy per unit mass in gray. -/
def uniformDose (i : T) (j : R) : Quantity (Energy - base .mass) :=
  s.deposit i j / s.mass i

/-- Differentiating the linear deposition profile recovers the dose coordinate. -/
theorem uniformDose_derivative (i : T) (j : R) :
    absorbedDose (fun m => 0 + (uniformDose s i j).value * m) (s.mass i).value =
      (s.deposit i j).value / (s.mass i).value :=
  absorbedDose_uniform 0 _ _

/-- The ratio of two absorbed doses is independent of coherent units. -/
theorem dose_ratio_units (u : Chemlib.Foundations.UnitSystems.UnitScale) (i : T) (j k : R) :
    (sameDimRatio (uniformDose s i j) (uniformDose s i k)).value =
      Chemlib.Foundations.UnitSystems.toUnits u (uniformDose s i j) /
        Chemlib.Foundations.UnitSystems.toUnits u (uniformDose s i k) :=
  sameDimRatio_in_units u _ _

/-- Radiation-weighted equivalent dose of a tissue. -/
def tissueDose (i : T) :=
  equivalentDose Finset.univ s.radiation (fun j => (uniformDose s i j).value)

/-- Each tissue is bounded by the sum of all equivalent doses. -/
theorem weightedDose_bounds :
    0 ≤ effectiveDose s.tissue (tissueDose s) ∧
      effectiveDose s.tissue (tissueDose s) ≤ ∑ i, tissueDose s i := by
  have h (i : T) : 0 ≤ tissueDose s i :=
    Finset.sum_nonneg fun j _ => mul_nonneg (s.radiation_nonneg j)
      (div_nonneg (s.deposit_nonneg i j) (s.mass_pos i).le)
  exact effectiveDose_bounds s.tissue_nonneg s.normalized fun i =>
    ⟨h i, Finset.single_le_sum (fun j _ => h j) (Finset.mem_univ i)⟩

/-- Thickness for attenuation by any factor greater than unity. -/
theorem valueLayer {k : ℝ} (hk : 1 < k) :
    s.beam (Real.log k / s.mu) = 1 / k := by
  rw [transmission_of_removal s.removal (div_pos (Real.log_pos hk) s.mu_pos).le,
    mul_div_cancel₀ _ s.mu_pos.ne', Real.exp_neg, Real.exp_log (zero_lt_one.trans hk), one_div]

/-- The half- and tenth-value layers for the unscattered beam. -/
theorem half_tenth_value_layers :
    s.beam (Real.log 2 / s.mu) = 1 / 2 ∧ s.beam (Real.log 10 / s.mu) = 1 / 10 :=
  ⟨valueLayer s (by norm_num), valueLayer s (by norm_num)⟩

end

end FormalChem.NuclearAndRadiochemistry.RadiationDoseShielding
