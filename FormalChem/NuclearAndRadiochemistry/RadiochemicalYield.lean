module

public import Chemlib.Meta.ChemTactics
public import Chemlib.NuclearAndRadiochemistry.RadiocarbonDating

/-!
# Radiochemical yield, carrier and specific activity

A calibrated count rate measures the recovered fraction of the activity at the assay
time. The reference and assay times are separated by single-parent exponential decay.
At a common time the radioactive mass and the inactive carrier mass add, while only
radioactive atoms contribute activity. Mixing is homogeneous and chemical recovery
does not discriminate between isotopes. All specific activities are per unit mass.

Reference: Friedlander, Kennedy, Macias and Miller, Nuclear and Radiochemistry,
3rd ed. (1981), Ch. 9.

## RadiochemicalYieldModel

- **Premise structure**: `RadiochemicalYieldModel` specifies radioactive and carrier masses,
  molar mass,
  Avogadro constant, decay rate, assay delay, recovery and detector efficiency.
  `IsotopeDilutionAssumptions` adds a measured half-life and an aliquot fraction.
- **Physical idealizations**: The initial activity comes from the radioactive mass alone. The
  detector responds linearly to recovered activity after single-parent decay.
  The homogeneous aliquot masses and corrected activity refer to the mixing time.
- **Validity regime**: Positive radioactive mass and efficiency give a nonzero calibration.
  Recovery may vanish and the carrier mass may be zero.
  Dilution inversion requires positive carrier mass and half-life, with both recovery
  and the aliquot fraction in (0, 1].
- **Failure modes**: Zero efficiency loses the recovery signal. Daughter activity or
  isotope-selective recovery invalidates the count model.
  Zero recovery prevents inference of the initial mass from delayed counts.
- **Regime-independent results**: `specificActivity_eq_massFraction` is an algebraic identity for
  arbitrary real inputs.

## Physical Scope
- Quantities use the units and types declared by this module.
- Positivity and regularity hypotheses mark its admissible regime.
- Equations follow the stated coordinates and constitutive conventions.
- Results cover the finite or asymptotic regime in their hypotheses.
- Behavior outside those hypotheses is not inferred by these results.
-/

@[expose] public section

noncomputable section

namespace FormalChem.NuclearAndRadiochemistry.RadiochemicalYield

open Chemlib.NuclearAndRadiochemistry.RadiocarbonDating (activity)

/-- Observed rate for a detector of constant efficiency and a single recovery fraction. -/
def countRate (initial rate elapsed recovery efficiency : ℝ) : ℝ :=
  efficiency * (recovery * activity initial rate elapsed)

/-- Ratio of the calibrated recovered activity to a specified reference activity. -/
def yieldRatio (counts efficiency reference : ℝ) : ℝ :=
  (counts / efficiency) / reference

/-- At the assay time the pre-separation activity is the measured activity divided
by the chemical recovery. Detector calibration converts counts to measured activity. -/
theorem trueActivity_of_measured {initial rate t recovery efficiency : ℝ}
    (hr : 0 < recovery) (he : 0 < efficiency) :
    countRate initial rate t recovery efficiency / efficiency / recovery =
      activity initial rate t := by
  unfold countRate
  field_simp

/-- A yield referenced to the initial activity retains the decay factor. -/
theorem uncorrectedYield_eq {initial rate t recovery efficiency : ℝ}
    (hi : 0 < initial) (he : 0 < efficiency) :
    yieldRatio (countRate initial rate t recovery efficiency) efficiency initial =
      recovery * Real.exp (-(rate * t)) := by
  unfold yieldRatio countRate activity
  field_simp

/-- Referencing to the surviving feed activity gives the chemical recovery. -/
theorem decayCorrectedYield_eq {initial rate t recovery efficiency : ℝ}
    (hi : 0 < initial) (he : 0 < efficiency) :
    yieldRatio (countRate initial rate t recovery efficiency) efficiency
      (activity initial rate t) = recovery := by
  have ha := (Chemlib.NuclearAndRadiochemistry.RadiocarbonDating.activity_pos (lam :=
    rate) (t := t) hi).ne'
  unfold yieldRatio countRate
  field_simp

/-- Multiplying the uncorrected yield by the inverse survival factor corrects the time. -/
theorem decayCorrectedYield_of_uncorrected {initial rate t recovery efficiency : ℝ}
    (hi : 0 < initial) (he : 0 < efficiency) :
    yieldRatio (countRate initial rate t recovery efficiency) efficiency
        (activity initial rate t) =
      yieldRatio (countRate initial rate t recovery efficiency) efficiency initial *
        Real.exp (rate * t) := by
  rw [decayCorrectedYield_eq hi he, uncorrectedYield_eq hi he, mul_assoc, ← Real.exp_add]
  simp

/-- The time at which a positive initial activity halves determines the decay constant. -/
theorem rate_of_halfLife {initial rate halfLife : ℝ} (hi : 0 < initial) (hr : 0 < rate)
    (half : activity initial rate halfLife = initial / 2) :
    rate = Real.log 2 / halfLife := by
  have ht := Chemlib.NuclearAndRadiochemistry.RadiocarbonDating.age_activity (t := halfLife) hi hr
  rw [half, Chemlib.NuclearAndRadiochemistry.RadiocarbonDating.age_half_life hi] at ht
  rw [← ht]
  field_simp [Real.log_pos (by norm_num : (1 : ℝ) < 2) |>.ne']

/-- Single-nuclide activity is the rate per nucleus times the number of nuclei.
The radioactive mass divided by its molar mass gives the amount in moles. -/
def massActivity (rate avogadro molarMass radioactiveMass : ℝ) : ℝ :=
  rate * ((radioactiveMass / molarMass) * avogadro)

/-- Specific activity of a mixture at a common reference time. -/
def specificActivity (totalActivity radioactiveMass carrierMass : ℝ) : ℝ :=
  totalActivity / (radioactiveMass + carrierMass)

/-- Activity per radioactive mass follows from atom counting. -/
theorem activity_eq_mass_mul {rate avogadro molarMass radioactiveMass : ℝ} :
    massActivity rate avogadro molarMass radioactiveMass =
      radioactiveMass * (avogadro * rate / molarMass) := by
  unfold massActivity
  ring

/-- Mass balance expresses specific activity as the pure value times the active mass fraction. -/
theorem specificActivity_eq_massFraction (rate avogadro molarMass radioactiveMass carrier : ℝ) :
    specificActivity (massActivity rate avogadro molarMass radioactiveMass)
      radioactiveMass carrier =
      (avogadro * rate / molarMass) * (radioactiveMass / (radioactiveMass + carrier)) := by
  rw [specificActivity, activity_eq_mass_mul]
  ring

/-- With no stable carrier the specific activity is independent of the amount present. -/
theorem carrierFree_specificActivity {rate avogadro molarMass radioactiveMass : ℝ}
    (hm : 0 < radioactiveMass) :
    specificActivity (massActivity rate avogadro molarMass radioactiveMass) radioactiveMass 0 =
      avogadro * rate / molarMass := by
  simp [specificActivity_eq_massFraction, hm.ne']

/-- Inactive carrier can only reduce activity per unit total mass. -/
theorem specificActivity_le_carrierFree {rate avogadro molarMass radioactiveMass carrier : ℝ}
    (hr : 0 < rate) (ha : 0 < avogadro) (hM : 0 < molarMass)
    (hm : 0 < radioactiveMass) (hc : 0 ≤ carrier) :
    specificActivity (massActivity rate avogadro molarMass radioactiveMass)
      radioactiveMass carrier ≤
      avogadro * rate / molarMass := by
  rw [specificActivity_eq_massFraction]
  apply mul_le_of_le_one_right (by positivity)
  exact (div_le_one (by positivity)).mpr (by linarith)

/-- The pure-nuclide upper bound is attained precisely when the carrier mass vanishes. -/
theorem specificActivity_eq_max_iff {rate avogadro molarMass radioactiveMass carrier : ℝ}
    (hr : 0 < rate) (ha : 0 < avogadro) (hM : 0 < molarMass)
    (hm : 0 < radioactiveMass) (hc : 0 ≤ carrier) :
    specificActivity (massActivity rate avogadro molarMass radioactiveMass)
      radioactiveMass carrier =
      avogadro * rate / molarMass ↔ carrier = 0 := by
  constructor
  · intro h
    rw [specificActivity_eq_massFraction] at h
    have hf : radioactiveMass / (radioactiveMass + carrier) = 1 := by
      apply mul_left_cancel₀ (by positivity : avogadro * rate / molarMass ≠ 0)
      simpa using h
    have := (div_eq_iff (by positivity : radioactiveMass + carrier ≠ 0)).mp hf
    linarith
  · rintro rfl
    exact carrierFree_specificActivity hm

/-- The measured half-life and the molar mass determine the carrier-free specific activity. -/
theorem carrierFree_specificActivity_of_halfLife {rate avogadro molarMass radioactiveMass
    initial halfLife : ℝ} (hm : 0 < radioactiveMass) (hi : 0 < initial) (hr : 0 < rate)
    (half : activity initial rate halfLife = initial / 2) :
    specificActivity (massActivity rate avogadro molarMass radioactiveMass) radioactiveMass 0 =
      avogadro * Real.log 2 / (molarMass * halfLife) := by
  rw [carrierFree_specificActivity hm, rate_of_halfLife hi hr half]
  ring

/-- The carrier-free mass producing an observed activity is proportional to the half-life. -/
theorem carrierFree_mass_of_activity_halfLife {rate avogadro molarMass mass observed
    initial halfLife : ℝ} (hi : 0 < initial) (hr : 0 < rate) (ha : 0 < avogadro)
    (hM : 0 < molarMass) (half : activity initial rate halfLife = initial / 2)
    (assay : massActivity rate avogadro molarMass mass = observed) :
    mass = observed * molarMass * halfLife / (avogadro * Real.log 2) := by
  have ht := Chemlib.NuclearAndRadiochemistry.RadiocarbonDating.age_activity (t := halfLife) hi hr
  rw [half, Chemlib.NuclearAndRadiochemistry.RadiocarbonDating.age_half_life hi] at ht
  rw [← assay, activity_eq_mass_mul, ← ht]
  field_simp [Real.log_pos (by norm_num : (1 : ℝ) < 2) |>.ne']

/-- At fixed positive activity, higher specific activity requires strictly less mass. -/
theorem mass_lt_of_specificActivity_gt {observed massLow massHigh : ℝ}
    (ho : 0 < observed) (hl : 0 < massLow) (hh : 0 < massHigh)
    (h : specificActivity observed massLow 0 < specificActivity observed massHigh 0) :
    massHigh < massLow := by
  simp only [specificActivity, add_zero] at h
  exact lt_of_mul_lt_mul_left ((div_lt_div_iff₀ hl hh).mp h) ho.le

/-- An isotope-independent recovery multiplies both activity and total mass by the
same fraction, so a homogeneous recovered aliquot has the bulk specific activity. -/
theorem aliquot_specificActivity {observed spikeMass unknownMass fraction : ℝ}
    (hf : 0 < fraction) :
    specificActivity (fraction * observed) (fraction * spikeMass) (fraction * unknownMass) =
      specificActivity observed spikeMass unknownMass := by
  unfold specificActivity
  rw [← mul_add, mul_div_mul_left _ _ hf.ne']

/-- Direct isotope dilution: an inactive unknown mixed with a spike of known mass and
specific activity is quantified from the specific activity of any recovered aliquot. -/
theorem isotopeDilution_unknownMass {spikeMass unknownMass spikeSpecific measured fraction : ℝ}
    (hs : 0 < spikeMass) (hu : 0 ≤ unknownMass) (hm : 0 < measured) (hf : 0 < fraction)
    (assay : specificActivity (fraction * (spikeMass * spikeSpecific))
      (fraction * spikeMass) (fraction * unknownMass) = measured) :
    unknownMass = spikeMass * (spikeSpecific / measured - 1) := by
  rw [aliquot_specificActivity hf, specificActivity] at assay
  have balance := (div_eq_iff (by positivity : spikeMass + unknownMass ≠ 0)).mp assay
  field_simp
  linarith

/-- Reference mixture and calibrated assay of a single radionuclide. -/
structure RadiochemicalYieldModel where
  /-- Parent decay constant in inverse time. -/
  rate : ℝ
  /-- Number of atoms per mole. -/
  avogadro : ℝ
  /-- Mass per mole of parent atoms. -/
  molarMass : ℝ
  /-- Reference mass of radioactive parent. -/
  mass : ℝ
  /-- Inactive carrier mass at the reference time. -/
  carrier : ℝ
  /-- Delay from reference to counting. -/
  elapsed : ℝ
  /-- Fraction of radioactive material recovered. -/
  recovery : ℝ
  /-- Probability of detecting a decay. -/
  efficiency : ℝ
  /-- The parent decays. -/
  rate_pos : 0 < rate
  /-- The atom count per mole is positive. -/
  avogadro_pos : 0 < avogadro
  /-- Conversion from mass to moles is positive. -/
  molarMass_pos : 0 < molarMass
  /-- The reference contains radioactive material. -/
  mass_pos : 0 < mass
  /-- Carrier-free material is allowed. -/
  carrier_nonneg : 0 ≤ carrier
  /-- Counting starts at or after the reference time. -/
  elapsed_nonneg : 0 ≤ elapsed
  /-- Recovery ranges from total loss to complete recovery. -/
  recovery_mem : recovery ∈ Set.Icc (0 : ℝ) 1
  /-- The detector has nonzero efficiency at most one. -/
  efficiency_mem : efficiency ∈ Set.Ioc (0 : ℝ) 1

/-- A mixed sample with partial recovery and imperfect detection in scaled units. -/
theorem RadiochemicalYieldModel_nonempty : Nonempty RadiochemicalYieldModel :=
  ⟨⟨1, 1, 1, 1, 1, 1, 1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num [Set.mem_Icc],
    by norm_num [Set.mem_Ioc]⟩⟩

private theorem initial_pos (m : RadiochemicalYieldModel) :
    0 < massActivity m.rate m.avogadro m.molarMass m.mass :=
  mul_pos m.rate_pos (mul_pos (div_pos m.mass_pos m.molarMass_pos) m.avogadro_pos)

/-- Calibration at assay time recovers the chemical fraction even after decay. -/
theorem RadiochemicalYieldModel.corrected_yield (m : RadiochemicalYieldModel) :
    let a := massActivity m.rate m.avogadro m.molarMass m.mass
    yieldRatio (countRate a m.rate m.elapsed m.recovery m.efficiency) m.efficiency
      (activity a m.rate m.elapsed) = m.recovery :=
  decayCorrectedYield_eq (initial_pos m) m.efficiency_mem.1

/-- Using the original reference retains the parent survival factor. -/
theorem RadiochemicalYieldModel.uncorrected_yield (m : RadiochemicalYieldModel) :
    let a := massActivity m.rate m.avogadro m.molarMass m.mass
    yieldRatio (countRate a m.rate m.elapsed m.recovery m.efficiency) m.efficiency a =
      m.recovery * Real.exp (-(m.rate * m.elapsed)) :=
  uncorrectedYield_eq (initial_pos m) m.efficiency_mem.1

/-- The mixture attains the pure parent specific activity exactly without carrier. -/
theorem RadiochemicalYieldModel.max_iff_carrier_free (m : RadiochemicalYieldModel) :
    specificActivity (massActivity m.rate m.avogadro m.molarMass m.mass) m.mass m.carrier =
      m.avogadro * m.rate / m.molarMass ↔ m.carrier = 0 :=
  specificActivity_eq_max_iff m.rate_pos m.avogadro_pos m.molarMass_pos m.mass_pos
    m.carrier_nonneg

/-- A dilution experiment with a known time calibration and a recoverable sample. -/
structure IsotopeDilutionAssumptions extends RadiochemicalYieldModel where
  /-- Positive recovery fraction. -/
  recovery_pos : 0 < recovery
  /-- Positive carrier amount. -/
  carrier_pos : 0 < carrier
  /-- Aliquot fraction. -/
  aliquot : ℝ
  /-- The aliquot lies in the allowed fraction range. -/
  aliquot_mem : aliquot ∈ Set.Ioc (0 : ℝ) 1
  /-- Radionuclide half-life. -/
  halfLife : ℝ
  /-- The half-life is positive. -/
  halfLife_pos : 0 < halfLife
  /-- One half-life halves the activity. -/
  half : activity (massActivity rate avogadro molarMass mass) rate halfLife =
    massActivity rate avogadro molarMass mass / 2

/-- A unit decay rate gives a half-life of log 2 in the same time units. -/
theorem isotopeDilutionAssumptions_nonempty : Nonempty IsotopeDilutionAssumptions := by
  refine ⟨⟨⟨1, 1, 1, 1, 1, 1, 1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num [Set.mem_Icc],
    by norm_num [Set.mem_Ioc]⟩, by norm_num, by norm_num, 1 / 3, by norm_num [Set.mem_Ioc],
    Real.log 2, Real.log_pos (by norm_num), ?_⟩⟩
  norm_num [activity, massActivity, Real.exp_neg, Real.exp_log]

namespace IsotopeDilutionAssumptions

variable (a : IsotopeDilutionAssumptions)

/-- Fraction of the original sample reaching the counter. -/
def fraction : ℝ := a.recovery * a.aliquot

/-- Reference activity before separation. -/
def initial : ℝ := massActivity a.rate a.avogadro a.molarMass a.mass

/-- Delayed count rate of the recovered aliquot. -/
def counts : ℝ := countRate a.initial a.rate a.elapsed a.fraction a.efficiency

/-- Recovered aliquot specific activity referred back to mixing time. -/
def measured : ℝ := specificActivity (a.counts / a.efficiency * Real.exp (a.rate * a.elapsed))
  (a.fraction * a.mass) (a.fraction * a.carrier)

/-- Sampling after partial recovery still gives a physical fraction. -/
theorem fraction_mem : a.fraction ∈ Set.Ioc (0 : ℝ) 1 :=
  ⟨mul_pos a.recovery_pos a.aliquot_mem.1,
    (mul_le_of_le_one_right a.recovery_pos.le a.aliquot_mem.2).trans a.recovery_mem.2⟩

/-- Correcting the detector, sampling and recovery yields the activity at counting time. -/
theorem true_activity :
    a.counts / a.efficiency / a.fraction = activity a.initial a.rate a.elapsed :=
  trueActivity_of_measured a.fraction_mem.1 a.efficiency_mem.1

/-- Decay correction restores the bulk specific activity despite aliquot losses. -/
theorem aliquot_specific :
    a.measured = specificActivity a.initial a.mass a.carrier := by
  have hc := (div_eq_iff a.fraction_mem.1.ne').mp a.true_activity
  have h : a.counts / a.efficiency * Real.exp (a.rate * a.elapsed) = a.fraction * a.initial := by
    rw [hc, activity, Real.exp_neg]
    field_simp
  rw [measured, h, aliquot_specificActivity a.fraction_mem.1]

/-- A half-life measurement calibrates the pure spike independently of its mass. -/
theorem spike_specific :
    specificActivity a.initial a.mass 0 = a.avogadro * Real.log 2 / (a.molarMass * a.halfLife) :=
  carrierFree_specificActivity_of_halfLife a.mass_pos (initial_pos a.toRadiochemicalYieldModel)
    a.rate_pos a.half

/-- Invert the count-derived dilution using only the calibrated pure specific activity. -/
theorem carrier_from_dilution :
    a.carrier = a.mass *
      (a.avogadro * Real.log 2 / (a.molarMass * a.halfLife) / a.measured - 1) := by
  have hm : 0 < a.measured := by
    rw [a.aliquot_specific]
    exact div_pos (initial_pos a.toRadiochemicalYieldModel) (add_pos a.mass_pos a.carrier_pos)
  rw [← a.spike_specific]
  apply isotopeDilution_unknownMass a.mass_pos a.carrier_nonneg hm a.fraction_mem.1
  rw [aliquot_specificActivity a.fraction_mem.1, a.aliquot_specific,
    show a.mass * specificActivity a.initial a.mass 0 = a.initial by
      rw [specificActivity, add_zero, mul_div_cancel₀ _ a.mass_pos.ne']]

end IsotopeDilutionAssumptions

/-- A positive detector efficiency preserves strict positivity of the initial activity. -/
theorem calibratedActivity_pos (m : RadiochemicalYieldModel) :
    0 < m.efficiency * (m.rate * m.avogadro * m.mass / m.molarMass) := by
  have he := m.efficiency_mem.1
  have hr := m.rate_pos
  have ha := m.avogadro_pos
  have hm := m.mass_pos
  have hw := m.molarMass_pos
  chemlib_pos

end FormalChem.NuclearAndRadiochemistry.RadiochemicalYield
