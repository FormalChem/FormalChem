module

public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Grunwald-Winstein solvent scale

## GrunwaldWinsteinModel

At fixed positive thermal energy RT, the ionisation-limited step has a positive
solvent-independent prefactor. The reactant and transition-state free energies
respond linearly to an ionising field and a second solvent coordinate (for
example, nucleophilicity). Their coupling differences govern the barrier.
The effective charge separation is the change in coupling to the ionising
field. Identifying it with a microscopic charge requires a physical model.

The tert-butyl chloride calibration reaction has nonzero charge separation
and zero differential coupling to the second coordinate. Its measured log
rate ratio defines Y relative to a chosen standard solvent. All logarithms
of rates below act on dimensionless ratios. Scatter refers to exact data.

## Physical Scope
- Quantities use the units and types declared by this module.
- Positivity and regularity hypotheses mark its admissible regime.
- Equations follow the stated coordinates and constitutive conventions.
- Results cover the finite or asymptotic regime in their hypotheses.
- Behavior outside those hypotheses is not inferred by these results.
-/

@[expose] public section

namespace FormalChem.OrganicAndInorganic.GrunwaldWinsteinSolventScale

noncomputable section

/-- Solvent coordinates for the two response channels. -/
structure Solvent where
  /-- Ionising solvent coordinate. -/
  ionising : ℝ
  /-- Specific solvent coordinate. -/
  specific : ℝ

/-- Energy and solvent response parameters of a chemical state. -/
structure State where
  /-- Intrinsic state energy. -/
  intrinsic : ℝ
  /-- Charge response coefficient. -/
  charge : ℝ
  /-- Specific response coefficient. -/
  specific : ℝ

/-- State energy in a specified solvent. -/
def State.energy (a : State) (s : Solvent) : ℝ :=
  a.intrinsic - a.charge * s.ionising - a.specific * s.specific

/-- Reactant and transition states with kinetic parameters. -/
structure Reaction where
  /-- Reactant state. -/
  reactant : State
  /-- Transition state. -/
  transition : State
  /-- Rate prefactor. -/
  prefactor : ℝ
  /-- The rate prefactor is positive. -/
  prefactor_pos : 0 < prefactor

/-- Change in charge separation on activation. -/
def Reaction.chargeSeparation (r : Reaction) : ℝ := r.transition.charge - r.reactant.charge

/-- Change in the specific solvent response on activation. -/
def Reaction.specificResponse (r : Reaction) : ℝ := r.transition.specific - r.reactant.specific

/-- Reaction rate in a specified solvent. -/
def Reaction.rate (r : Reaction) (rt : ℝ) (s : Solvent) : ℝ :=
  r.prefactor * Real.exp (-(r.transition.energy s - r.reactant.energy s) / rt)

/-- Logarithmic rate change relative to a standard solvent. -/
def Reaction.logRateRatio (r : Reaction) (rt : ℝ) (o s : Solvent) : ℝ :=
  Real.logb 10 (r.rate rt s / r.rate rt o)

/-- Reference reaction and thermal scale for solvent calibration. -/
structure GrunwaldWinsteinModel where
  /-- Thermal energy scale. -/
  thermalEnergy : ℝ
  /-- The thermal energy is positive. -/
  thermalEnergy_pos : 0 < thermalEnergy
  /-- Reference reaction for calibration. -/
  reference : Reaction
  /-- The reference changes charge separation. -/
  reference_charge_ne : reference.chargeSeparation ≠ 0
  /-- The reference has no specific response. -/
  reference_specific_zero : reference.specificResponse = 0

/-- Solvent ionising power measured by the reference reaction. -/
def ionisingPower (M : GrunwaldWinsteinModel) (o s : Solvent) : ℝ :=
  M.reference.logRateRatio M.thermalEnergy o s

/-- Charge response relative to the reference reaction. -/
def sensitivity (M : GrunwaldWinsteinModel) (r : Reaction) : ℝ :=
  r.chargeSeparation / M.reference.chargeSeparation

private theorem scale_ne (M : GrunwaldWinsteinModel) : M.thermalEnergy * Real.log 10 ≠ 0 :=
  (mul_pos M.thermalEnergy_pos (Real.log_pos (by norm_num))).ne'

/-- The reaction rate is positive. -/
theorem rate_pos (r : Reaction) (rt : ℝ) (s : Solvent) : 0 < r.rate rt s :=
  mul_pos r.prefactor_pos (Real.exp_pos _)

/-- Cancellation of the prefactor and intrinsic energies leaves the solvent work. -/
theorem logRateRatio_of_state_energies (r : Reaction) (rt : ℝ) (o s : Solvent) :
    r.logRateRatio rt o s =
      (r.chargeSeparation * (s.ionising - o.ionising) +
       r.specificResponse * (s.specific - o.specific)) / (rt * Real.log 10) := by
  unfold Reaction.logRateRatio Real.logb Reaction.rate
  rw [mul_div_mul_left _ _ r.prefactor_pos.ne', ← Real.exp_sub, Real.log_exp]
  unfold State.energy Reaction.chargeSeparation Reaction.specificResponse
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

/-- The standard solvent has zero ionising power. -/
theorem ionisingPower_at_standard (M : GrunwaldWinsteinModel) (o : Solvent) :
    ionisingPower M o o = 0 := by
  simp [ionisingPower, logRateRatio_of_state_energies]

/-- Calibration formula for the reference solvent response. -/
theorem ionisingPower_of_reference (M : GrunwaldWinsteinModel) (o s : Solvent) :
    ionisingPower M o s = M.reference.chargeSeparation * (s.ionising - o.ionising) /
      (M.thermalEnergy * Real.log 10) := by
  simp [ionisingPower, logRateRatio_of_state_energies, M.reference_specific_zero]

/-- The reference reaction has unit sensitivity. -/
theorem reference_unit_sensitivity (M : GrunwaldWinsteinModel) : sensitivity M M.reference = 1 :=
  div_self M.reference_charge_ne

/-- Two-parameter solvent dependence of the log rate ratio. -/
theorem two_parameter_relation (M : GrunwaldWinsteinModel) (r : Reaction) (o s : Solvent) :
    r.logRateRatio M.thermalEnergy o s = sensitivity M r * ionisingPower M o s +
      r.specificResponse / (M.thermalEnergy * Real.log 10) * (s.specific - o.specific) := by
  rw [logRateRatio_of_state_energies, ionisingPower_of_reference]
  unfold sensitivity
  field_simp [M.reference_charge_ne, M.thermalEnergy_pos.ne',
    (Real.log_pos (show (1 : ℝ) < 10 by norm_num)).ne']

/-- The original correlation holds exactly when the second coordinate does no differential work. -/
theorem grunwaldWinstein_relation (M : GrunwaldWinsteinModel) (r : Reaction) (o s : Solvent) :
    r.logRateRatio M.thermalEnergy o s = sensitivity M r * ionisingPower M o s ↔
      r.specificResponse = 0 ∨ s.specific = o.specific := by
  rw [two_parameter_relation, add_eq_left, mul_eq_zero, div_eq_zero_iff, sub_eq_zero]
  simp [scale_ne M]

/-- Two distinct calibrated powers identify the relative charge separation from observed rates. -/
theorem sensitivity_from_solvent_pair (M : GrunwaldWinsteinModel) (r : Reaction) (o a b : Solvent)
    (ha : r.specificResponse = 0 ∨ a.specific = o.specific)
    (hb : r.specificResponse = 0 ∨ b.specific = o.specific)
    (hy : ionisingPower M o a ≠ ionisingPower M o b) :
    (r.logRateRatio M.thermalEnergy o a - r.logRateRatio M.thermalEnergy o b) /
      (ionisingPower M o a - ionisingPower M o b) = sensitivity M r := by
  rw [(grunwaldWinstein_relation M r o a).2 ha, (grunwaldWinstein_relation M r o b).2 hb,
    ← mul_sub, mul_div_cancel_right₀ _ (sub_ne_zero.mpr hy)]

/-- Equal sensitivities characterize equal charge separation changes. -/
theorem sensitivity_eq_iff_charge_separation_eq (M : GrunwaldWinsteinModel) (a b : Reaction) :
    sensitivity M a = sensitivity M b ↔ a.chargeSeparation = b.chargeSeparation := by
  simp [sensitivity, M.reference_charge_ne]

/-- Rate ratio invariance under matched solvent responses. -/
theorem equal_sensitivity_rate_ratio (M : GrunwaldWinsteinModel) (a b : Reaction) (o s : Solvent)
    (hm : sensitivity M a = sensitivity M b)
    (hn : a.specificResponse = b.specificResponse ∨ s.specific = o.specific) :
    a.rate M.thermalEnergy s / b.rate M.thermalEnergy s =
      a.rate M.thermalEnergy o / b.rate M.thermalEnergy o := by
  have h : a.logRateRatio M.thermalEnergy o s = b.logRateRatio M.thermalEnergy o s := by
    rw [two_parameter_relation, two_parameter_relation, hm]
    rcases hn with hn | hn <;> simp [hn]
  have h' := Real.logb_injOn_pos (show (1 : ℝ) < 10 by norm_num)
    (Set.mem_Ioi.mpr (div_pos (rate_pos a _ s) (rate_pos a _ o)))
    (Set.mem_Ioi.mpr (div_pos (rate_pos b _ s) (rate_pos b _ o))) h
  apply (div_eq_div_iff (rate_pos b _ s).ne' (rate_pos b _ o).ne').2
  simpa only [mul_comm] using
    (div_eq_div_iff (rate_pos a _ o).ne' (rate_pos b _ o).ne').1 h'

/-- Exact identifiability on the sampled solvents, including a scale identically zero. -/
theorem common_slope_iff (M : GrunwaldWinsteinModel) (r : Reaction) (o : Solvent)
    {ι : Type*} (sample : ι → Solvent) :
    (∃ m : ℝ, ∀ i, r.logRateRatio M.thermalEnergy o (sample i) =
      m * ionisingPower M o (sample i)) ↔
    r.specificResponse = 0 ∨ ∃ c : ℝ, ∀ i,
      (sample i).specific - o.specific = c * ionisingPower M o (sample i) := by
  let l := r.specificResponse / (M.thermalEnergy * Real.log 10)
  have hlog (i : ι) := two_parameter_relation M r o (sample i)
  change ∀ i, _ = _ + l * _ at hlog
  constructor
  · rintro ⟨m, hm⟩
    by_cases h : r.specificResponse = 0
    · exact Or.inl h
    right
    have hl : l ≠ 0 := div_ne_zero h (scale_ne M)
    refine ⟨(m - sensitivity M r) / l, fun i => ?_⟩
    rw [div_mul_eq_mul_div, eq_div_iff hl]
    linarith only [hm i, hlog i]
  · rintro (h | ⟨c, hc⟩)
    · exact ⟨sensitivity M r, fun i => (grunwaldWinstein_relation M r o _).2 (Or.inl h)⟩
    · refine ⟨sensitivity M r + l * c, fun i => ?_⟩
      rw [hlog, hc]
      ring

/-- Scatter about every calibrated line has a one- or two-observation witness. -/
theorem scatter_iff_observable_witness {ι : Type*} (Y L : ι → ℝ) :
    (¬ ∃ m : ℝ, ∀ i, L i = m * Y i) ↔
      (∃ i, Y i = 0 ∧ L i ≠ 0) ∨ (∃ i j, L i * Y j ≠ L j * Y i) := by
  classical
  constructor
  · intro h
    by_contra! hw
    apply h
    by_cases hY : ∃ i, Y i ≠ 0
    · obtain ⟨i, hi⟩ := hY
      exact ⟨L i / Y i, fun j => by
        rw [div_mul_eq_mul_div, eq_div_iff hi]
        exact hw.2 j i⟩
    · push Not at hY
      exact ⟨0, fun i => by simpa using hw.1 i (hY i)⟩
  · rintro (⟨i, hy, hl⟩ | ⟨i, j, hij⟩) ⟨m, hm⟩
    · exact hl (by simp [hm, hy])
    · exact hij (by rw [hm i, hm j]; ring)

/-- Different second coordinates at the same power force different observed log ratios. -/
theorem matched_power_scatter (M : GrunwaldWinsteinModel) (r : Reaction) (o a b : Solvent)
    (hn : r.specificResponse ≠ 0) (hy : ionisingPower M o a = ionisingPower M o b)
    (hab : a.specific ≠ b.specific) :
    r.logRateRatio M.thermalEnergy o a ≠ r.logRateRatio M.thermalEnergy o b := by
  rw [two_parameter_relation, two_parameter_relation, hy, ne_eq, add_right_inj]
  exact fun h => hab (sub_left_inj.mp
    (mul_left_cancel₀ (div_ne_zero hn (scale_ne M)) h))

/-- An active collinear coordinate changes the fitted slope and produces no scatter. -/
theorem proportional_second_coordinate_fit (M : GrunwaldWinsteinModel) (r : Reaction) (o : Solvent)
    {ι : Type*} (sample : ι → Solvent) (c : ℝ) (hc : c ≠ 0) (hn : r.specificResponse ≠ 0)
    (h : ∀ i, (sample i).specific - o.specific = c * ionisingPower M o (sample i)) :
    ∃ m : ℝ, m ≠ sensitivity M r ∧ ∀ i,
      r.logRateRatio M.thermalEnergy o (sample i) = m * ionisingPower M o (sample i) := by
  refine ⟨sensitivity M r + r.specificResponse / (M.thermalEnergy * Real.log 10) * c, ?_, ?_⟩
  · simpa using mul_ne_zero (div_ne_zero hn (scale_ne M)) hc
  · intro i
    rw [two_parameter_relation, h]
    ring

/-- An explicit solvent series has Y = t and a varying second coordinate t.
Both couplings are active: the observed slope is two while the charge sensitivity is one.
This also exhibits a calibration satisfying all the model assumptions. -/
theorem collinear_series_counterexample :
    ∃ (M : GrunwaldWinsteinModel) (r : Reaction) (o : Solvent) (sample : ℝ → Solvent),
      r.specificResponse ≠ 0 ∧ sensitivity M r = 1 ∧ ∀ t : ℝ,
        (sample t).specific - o.specific = t ∧ ionisingPower M o (sample t) = t ∧
        r.logRateRatio M.thermalEnergy o (sample t) = 2 * t := by
  have hq : Real.log 10 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  let ground : State := ⟨0, 0, 0⟩
  let ref : Reaction := ⟨ground, ⟨1, Real.log 10, 0⟩, 1, one_pos⟩
  let r : Reaction := ⟨ground, ⟨1, Real.log 10, Real.log 10⟩, 1, one_pos⟩
  let M : GrunwaldWinsteinModel := ⟨1, one_pos, ref, by simpa only [ref, ground,
    Reaction.chargeSeparation, sub_zero] using hq,
    by simp [ref, ground, Reaction.specificResponse]⟩
  refine ⟨M, r, ⟨0, 0⟩, fun t => ⟨t, t⟩, ?_, ?_, fun t => ⟨sub_zero _, ?_, ?_⟩⟩
  · simpa only [r, ground, Reaction.specificResponse, sub_zero] using hq
  · simp [M, ref, r, ground, sensitivity, Reaction.chargeSeparation, hq]
  · rw [ionisingPower_of_reference]
    simp [M, ref, ground, Reaction.chargeSeparation, hq]
  · rw [logRateRatio_of_state_energies]
    simp [M, r, ground, Reaction.chargeSeparation, Reaction.specificResponse]
    field_simp [hq]
    ring

/-- Calibration and rate identities under the model assumptions. -/
theorem GrunwaldWinsteinModel_bridge (M : GrunwaldWinsteinModel) (r : Reaction) (o s : Solvent) :
    0 < M.reference.rate M.thermalEnergy s ∧ sensitivity M M.reference = 1 ∧
    (ionisingPower M o s = 0 ↔ s.ionising = o.ionising) ∧
    (r.logRateRatio M.thermalEnergy o s = sensitivity M r * ionisingPower M o s ↔
      r.specificResponse = 0 ∨ s.specific = o.specific) := by
  refine ⟨rate_pos _ _ _, reference_unit_sensitivity M, ?_, grunwaldWinstein_relation M r o s⟩
  rw [ionisingPower_of_reference, div_eq_zero_iff, mul_eq_zero, sub_eq_zero]
  simp [M.reference_charge_ne, scale_ne M]

/-- Solvent-induced change of the transition barrier relative to the standard. -/
def Reaction.barrierShift (r : Reaction) (o s : Solvent) : ℝ :=
  (r.transition.energy s - r.reactant.energy s) -
    (r.transition.energy o - r.reactant.energy o)

/-- A common Eyring prefactor cancels before taking logarithms. -/
theorem eyring_rate_ratio (r : Reaction) (rt : ℝ) (o s : Solvent) :
    r.rate rt s / r.rate rt o = Real.exp (-r.barrierShift o s / rt) := by
  unfold Reaction.rate Reaction.barrierShift
  rw [mul_div_mul_left _ _ r.prefactor_pos.ne', ← Real.exp_sub, ← sub_div, neg_sub_neg,
    neg_sub]

/-- Inverting the measured decimal log ratio recovers the barrier change in energy units. -/
theorem barrierShift_of_rates (r : Reaction) {rt : ℝ} (ht : 0 < rt) (o s : Solvent) :
    r.barrierShift o s = -(rt * Real.log 10) * r.logRateRatio rt o s := by
  rw [Reaction.logRateRatio, Real.logb, eyring_rate_ratio, Real.log_exp]
  field_simp [ht.ne', (Real.log_pos (show (1 : ℝ) < 10 by norm_num)).ne']

/-- A linear perturbation of the activation barrier is necessary and sufficient
for the extended correlation in any prescribed solvent coordinates Y and N. -/
theorem eyring_two_parameter_iff (r : Reaction) {rt : ℝ} (ht : 0 < rt)
    (o s : Solvent) (m l Y N : ℝ) :
    r.logRateRatio rt o s = m * Y + l * N ↔
      r.barrierShift o s = -(rt * Real.log 10) * (m * Y + l * N) := by
  rw [barrierShift_of_rates r ht]
  exact (mul_right_inj' (neg_ne_zero.mpr
    (mul_pos ht (Real.log_pos (show (1 : ℝ) < 10 by norm_num))).ne')).symm

/-- With zero second coupling the original relation fixes the entire barrier shift. -/
theorem eyring_single_parameter_iff (r : Reaction) {rt : ℝ} (ht : 0 < rt)
    (o s : Solvent) (m Y : ℝ) :
    r.logRateRatio rt o s = m * Y ↔
      r.barrierShift o s = -(rt * Real.log 10) * (m * Y) := by
  simpa using eyring_two_parameter_iff r ht o s m 0 Y (s.specific - o.specific)

/-- A double ratio removes both substrate prefactors. The solvent favours the
substrate with the smaller change in activation free energy. -/
theorem selectivity_increases_iff (a b : Reaction) {rt : ℝ} (ht : 0 < rt)
    (o s : Solvent) :
    a.rate rt o / b.rate rt o < a.rate rt s / b.rate rt s ↔
      a.barrierShift o s < b.barrierShift o s := by
  have h : a.rate rt o / b.rate rt o < a.rate rt s / b.rate rt s ↔
      b.rate rt s / b.rate rt o < a.rate rt s / a.rate rt o := by
    rw [div_lt_div_iff₀ (rate_pos b rt o) (rate_pos b rt s),
      div_lt_div_iff₀ (rate_pos b rt o) (rate_pos a rt o), mul_comm (b.rate rt s)]
  rw [h, eyring_rate_ratio, eyring_rate_ratio, Real.exp_lt_exp,
    div_lt_div_iff_of_pos_right ht, neg_lt_neg_iff]

/-- Two noncollinear solvent shifts separate the two couplings of a substrate. -/
theorem recover_two_couplings (M : GrunwaldWinsteinModel) (r : Reaction) (o a b : Solvent)
    (D : ℝ) (hd : D = ionisingPower M o a * (b.specific - o.specific) -
      ionisingPower M o b * (a.specific - o.specific)) (hne : D ≠ 0) :
    let A := r.logRateRatio M.thermalEnergy o a
    let B := r.logRateRatio M.thermalEnergy o b
    (A * (b.specific - o.specific) - B * (a.specific - o.specific)) / D =
      sensitivity M r ∧
    (ionisingPower M o a * B - ionisingPower M o b * A) / D =
      r.specificResponse / (M.thermalEnergy * Real.log 10) := by
  dsimp only
  rw [two_parameter_relation, two_parameter_relation, div_eq_iff hne, div_eq_iff hne, hd]
  constructor <;> ring

end

end FormalChem.OrganicAndInorganic.GrunwaldWinsteinSolventScale
