import Chemlib.MaterialsAndSolidState.EinsteinHeatCapacity
import FormalChem.StatisticalMechanics.DebyeModel

/-!
# Corresponding states and acoustic scaling for Debye solids

## ModelAssumptions

We use the isotropic Debye continuum with three linear acoustic branches, a common
positive sound speed, a sharp cutoff counting three modes per atom, and positive
volume, atom count, reduced Planck constant and Boltzmann constant. Temperature is
positive. Sound-speed comparisons hold the other material parameters fixed.
Atomic spacing denotes the cube root of the volume per atom.
The low-temperature comparison uses an Einstein solid with positive oscillator
frequency and positive material constants. Both heat capacities are harmonic lattice
contributions.

Reference: P. Debye, Zur Theorie der spezifischen Wärmen, Ann. Phys. (1912).
-/

namespace FormalChem.MaterialsAndSolidState.DebyeHeatCapacity

noncomputable section

open Real Set Filter Topology MeasureTheory
open Chemlib.StatisticalMechanics FormalChem.StatisticalMechanics

open DebyeModel (ModelAssumptions)

private theorem atom_pos (M : ModelAssumptions) : 0 < (M.N : ℝ) := Nat.cast_pos.mpr M.sites_pos

private theorem classical_pos (M : ModelAssumptions) : 0 < 3 * (M.N : ℝ) * M.kB :=
  mul_pos (mul_pos (by norm_num) (atom_pos M)) M.kB_pos

private theorem temperature_pos (M : ModelAssumptions) : 0 < DebyeModel.debyeTemperature M := by
  unfold DebyeModel.debyeTemperature DebyeModel.cutoff
  exact div_pos (mul_pos M.hbar_pos (mul_pos M.speed_pos
    (Real.rpow_pos_of_pos (div_pos (mul_pos (by positivity) (atom_pos M)) M.volume_pos) _)))
    M.kB_pos

/-- Universal heat capacity in units of the classical value, at reduced temperature y. -/
def reducedCapacity (y : ℝ) : ℝ :=
  3 * y ^ 3 * ∫ x in 0..1 / y, DebyeModel.kernel x

theorem corresponding_states (M : ModelAssumptions) {T : ℝ} (hT : 0 < T) :
    DebyeModel.heatCapacity M T / (3 * M.N * M.kB) =
      reducedCapacity (T / DebyeModel.debyeTemperature M) := by
  rw [DebyeModel.heatCapacity_integral M hT, reducedCapacity, one_div_div,
    div_eq_iff (classical_pos M).ne']
  ring

/-- With unit frequency cutoff at unit speed, the Debye temperature equals the sound speed. -/
def referenceSolid (v : ℝ) (hv : 0 < v) : ModelAssumptions where
  N := 1
  V := 6 * π ^ 2
  soundSpeed := v
  hbar := 1
  toBoltzmannConstant := ⟨1, zero_lt_one⟩
  sites_pos := by decide
  volume_pos := by positivity
  speed_pos := hv
  hbar_pos := zero_lt_one

private theorem reference_temperature (v : ℝ) (hv : 0 < v) :
    DebyeModel.debyeTemperature (referenceSolid v hv) = v := by
  simp [DebyeModel.debyeTemperature, DebyeModel.cutoff, referenceSolid, Real.pi_ne_zero]

private theorem reference_capacity {y : ℝ} (hy : 0 < y) :
    reducedCapacity y = DebyeModel.heatCapacity (referenceSolid 1 zero_lt_one) y / 3 := by
  have h := (corresponding_states (referenceSolid 1 zero_lt_one) hy).symm
  rw [reference_temperature, div_one] at h
  simpa [referenceSolid] using h

/-- The upstream strict integral comparison applies at every reduced temperature
via a single solid with unit Debye temperature. -/
theorem reducedCapacity_strictMono : StrictMonoOn reducedCapacity (Ioi 0) := by
  intro x hx y hy hxy
  rw [reference_capacity hx, reference_capacity hy]
  exact div_lt_div_of_pos_right (DebyeModel.heatCapacity_strictMono _ hx hy hxy) (by norm_num)

theorem reducedCapacity_bounds {y : ℝ} (hy : 0 < y) :
    0 < reducedCapacity y ∧ reducedCapacity y < 1 := by
  rw [reference_capacity hy]
  obtain ⟨hp, hu⟩ := DebyeModel.heatCapacity_bounds (referenceSolid 1 zero_lt_one) hy
  exact ⟨div_pos hp (by norm_num), (div_lt_one (by norm_num)).mpr (by
    simpa [referenceSolid] using hu)⟩

theorem heatCapacity_bounds (M : ModelAssumptions) {T : ℝ} (hT : 0 < T) :
    0 < DebyeModel.heatCapacity M T ∧ DebyeModel.heatCapacity M T < 3 * M.N * M.kB :=
  DebyeModel.heatCapacity_bounds M hT

theorem reducedCapacity_strictAnti_theta {T : ℝ} (hT : 0 < T) :
    StrictAntiOn (fun theta => reducedCapacity (T / theta)) (Ioi 0) := by
  intro a ha b hb hab
  exact reducedCapacity_strictMono (div_pos hT hb) (div_pos hT ha)
    (div_lt_div_of_pos_left hT ha hab)

/-- At fixed classical capacity the material with larger Debye temperature
has strictly smaller heat capacity at every positive temperature. -/
theorem heatCapacity_lt_of_theta_lt (A B : ModelAssumptions) {T : ℝ} (hT : 0 < T)
    (hc : 3 * (A.N : ℝ) * A.kB = 3 * (B.N : ℝ) * B.kB)
    (ht : DebyeModel.debyeTemperature A < DebyeModel.debyeTemperature B) :
    DebyeModel.heatCapacity B T < DebyeModel.heatCapacity A T := by
  have h := reducedCapacity_strictAnti_theta hT (temperature_pos A) (temperature_pos B) ht
  change reducedCapacity (T / DebyeModel.debyeTemperature B) <
    reducedCapacity (T / DebyeModel.debyeTemperature A) at h
  rw [← corresponding_states B hT, ← corresponding_states A hT, hc] at h
  exact (div_lt_div_iff_of_pos_right (classical_pos B)).mp h

theorem reducedCapacity_cubic_law :
    Tendsto (fun y => reducedCapacity y / y ^ 3) (𝓝[>] 0) (𝓝 (4 * π ^ 4 / 5)) := by
  have h := (DebyeModel.heatCapacity_cubic_law (referenceSolid 1 zero_lt_one)).div_const 3
  rw [reference_temperature] at h
  simp only [referenceSolid, Nat.cast_one, mul_one, div_one] at h
  convert h.congr' _ using 1
  · congr 1
    ring
  · filter_upwards [self_mem_nhdsWithin] with y hy
    rw [reference_capacity hy, div_right_comm]
    rfl

theorem reducedCapacity_tendsto_zero : Tendsto reducedCapacity (𝓝[>] 0) (𝓝 0) := by
  have hy : Tendsto (fun y : ℝ => y) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have h := reducedCapacity_cubic_law.mul (hy.pow 3)
  simp only [zero_pow (by decide : 3 ≠ 0), mul_zero] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact div_mul_cancel₀ _ (pow_ne_zero 3 (ne_of_gt (show 0 < y from hy)))

theorem reducedCapacity_tendsto_one : Tendsto reducedCapacity atTop (𝓝 1) := by
  have h := (DebyeModel.heatCapacity_tendsto_dulongPetit (referenceSolid 1 zero_lt_one)).div_const 3
  apply (tendsto_congr' ((eventually_gt_atTop (0 : ℝ)).mono fun _ hy => reference_capacity hy)).mpr
  simpa [referenceSolid] using h

/-- Exponential freeze-out divided by the acoustic cubic law tends to zero,
allowing unrelated positive characteristic temperatures in the two solids. -/
theorem einstein_to_debye_tendsto_zero (M : ModelAssumptions) (s : Chemlib.MaterialsAndSolidState.EinsteinHeatCapacity.Solid)
    (hs : Chemlib.MaterialsAndSolidState.EinsteinHeatCapacity.ModelAssumptions s) :
    Tendsto (fun T => Chemlib.MaterialsAndSolidState.EinsteinHeatCapacity.heatCapacity s T / DebyeModel.heatCapacity M T)
      (𝓝[>] 0) (𝓝 0) := by
  have he : 0 < s.theta := div_pos (mul_pos hs.planck_pos hs.frequency_pos) hs.boltzmann_pos
  have hx : Tendsto (fun T : ℝ => s.theta / T) (𝓝[>] 0) atTop := by
    simpa [div_eq_mul_inv] using tendsto_inv_nhdsGT_zero.const_mul_atTop he
  have hpow := (tendsto_pow_mul_exp_neg_atTop_nhds_zero 5).comp hx
  have hp := hpow.const_mul (3 * (s.atoms : ℝ) * s.boltzmann *
    (DebyeModel.debyeTemperature M / s.theta) ^ 3)
  have hEin := (Chemlib.MaterialsAndSolidState.EinsteinHeatCapacity.heatCapacity_decay_ratio hs).mul hp
  have hc : 0 < 12 * π ^ 4 / 5 * M.N * M.kB :=
    mul_pos (mul_pos (by positivity) (atom_pos M)) M.kB_pos
  have h := hEin.div (DebyeModel.heatCapacity_cubic_law M) hc.ne'
  simp only [mul_zero, zero_div] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with T hT
  have ht : T ≠ 0 := ne_of_gt (show 0 < T from hT)
  have hn := (Nat.cast_pos.mpr hs.atoms_pos : 0 < (s.atoms : ℝ)).ne'
  dsimp only [Pi.div_apply, Function.comp_apply]
  field_simp [ht, hn, hs.boltzmann_pos.ne', he.ne', (temperature_pos M).ne']

/-- Three polarizations times the integral of the radial k-space mode density. -/
theorem waveNumber_count_iff (M : ModelAssumptions) (omega : ℝ) :
    3 * (M.V / (2 * π ^ 2)) * (∫ k in 0..omega / M.soundSpeed, k ^ 2) = 3 * M.N ↔
      omega = M.soundSpeed * (6 * π ^ 2 * M.N / M.V) ^ (1 / 3 : ℝ) := by
  rw [← DebyeModel.cutoff, ← DebyeModel.modeCount_eq_iff, DebyeModel.modeCount]
  rw [integral_pow]
  norm_num
  ring_nf

theorem debyeTemperature_formula (M : ModelAssumptions) :
    DebyeModel.debyeTemperature M = M.hbar * M.soundSpeed / M.kB *
      (6 * π ^ 2 * M.N / M.V) ^ (1 / 3 : ℝ) := by
  unfold DebyeModel.debyeTemperature DebyeModel.cutoff
  ring

def atomicSpacing (M : ModelAssumptions) : ℝ := (M.V / M.N) ^ (1 / 3 : ℝ)

private theorem spacing_pos (M : ModelAssumptions) : 0 < atomicSpacing M :=
  Real.rpow_pos_of_pos (div_pos M.volume_pos (atom_pos M)) _

theorem debyeTemperature_spacing (M : ModelAssumptions) :
    DebyeModel.debyeTemperature M = M.hbar * M.soundSpeed / (M.kB * atomicSpacing M) *
      (6 * π ^ 2) ^ (1 / 3 : ℝ) := by
  rw [debyeTemperature_formula, atomicSpacing,
    show 6 * π ^ 2 * M.N / M.V = (6 * π ^ 2) / (M.V / M.N) by rw [div_div_eq_mul_div],
    Real.div_rpow (by positivity) (div_pos M.volume_pos (atom_pos M)).le]
  ring

theorem debyeTemperature_inverse_spacing (A B : ModelAssumptions)
    (h : A.hbar * A.soundSpeed / A.kB = B.hbar * B.soundSpeed / B.kB) :
    DebyeModel.debyeTemperature B =
      (atomicSpacing A / atomicSpacing B) * DebyeModel.debyeTemperature A := by
  simp only [debyeTemperature_spacing, ← div_div, h]
  field_simp [(spacing_pos A).ne']

/-- Vary only the acoustic speed of a given solid. -/
def withSoundSpeed (M : ModelAssumptions) (v : ℝ) (hv : 0 < v) : ModelAssumptions :=
  { M with soundSpeed := v, speed_pos := hv }

theorem debyeTemperature_speed_scaling (M : ModelAssumptions) {v : ℝ} (hv : 0 < v) :
    DebyeModel.debyeTemperature (withSoundSpeed M v hv) =
      v / M.soundSpeed * DebyeModel.debyeTemperature M := by
  simp only [debyeTemperature_formula, withSoundSpeed]
  field_simp [M.speed_pos.ne']

theorem debyeTemperature_lt_of_speed_lt (M : ModelAssumptions) {v w : ℝ}
    (hv : 0 < v) (hw : 0 < w) (hvw : v < w) :
    DebyeModel.debyeTemperature (withSoundSpeed M v hv) <
      DebyeModel.debyeTemperature (withSoundSpeed M w hw) := by
  simp only [debyeTemperature_speed_scaling]
  exact mul_lt_mul_of_pos_right (div_lt_div_of_pos_right hvw M.speed_pos) (temperature_pos M)

theorem heatCapacity_lt_of_speed_lt (M : ModelAssumptions) {v w T : ℝ}
    (hv : 0 < v) (hw : 0 < w) (hvw : v < w) (hT : 0 < T) :
    DebyeModel.heatCapacity (withSoundSpeed M w hw) T <
      DebyeModel.heatCapacity (withSoundSpeed M v hv) T :=
  heatCapacity_lt_of_theta_lt _ _ hT rfl (debyeTemperature_lt_of_speed_lt M hv hw hvw)

/-- A closed interval of admissible speeds gives reversed heat-capacity bounds. -/
theorem soundSpeed_bounds (M : ModelAssumptions) {lo hi T : ℝ} (hlo : 0 < lo) (hT : 0 < T)
    (hl : lo ≤ M.soundSpeed) (hu : M.soundSpeed ≤ hi) :
    DebyeModel.heatCapacity (withSoundSpeed M hi (M.speed_pos.trans_le hu)) T ≤
      DebyeModel.heatCapacity M T ∧ DebyeModel.heatCapacity M T ≤
      DebyeModel.heatCapacity (withSoundSpeed M lo hlo) T := by
  constructor
  · rcases hu.eq_or_lt with rfl | h
    · exact le_rfl
    · exact (heatCapacity_lt_of_speed_lt M M.speed_pos (M.speed_pos.trans h) h hT).le
  · rcases hl.eq_or_lt with rfl | h
    · exact le_rfl
    · exact (heatCapacity_lt_of_speed_lt M hlo M.speed_pos h hT).le

/-- With one atom in volume 6π² and unit constants, doubling speed from one
to two doubles the Debye temperature and strictly lowers the heat capacity at T = 1. -/
theorem worked_example :
    let A := referenceSolid 1 zero_lt_one
    let B := withSoundSpeed A 2 (by norm_num)
    DebyeModel.debyeTemperature A = 1 ∧ DebyeModel.debyeTemperature B = 2 ∧
      0 < DebyeModel.heatCapacity B 1 ∧
      DebyeModel.heatCapacity B 1 < DebyeModel.heatCapacity A 1 ∧
      DebyeModel.heatCapacity A 1 < 3 := by
  let A := referenceSolid 1 zero_lt_one
  let B := withSoundSpeed A 2 (by norm_num)
  refine ⟨reference_temperature 1 zero_lt_one, reference_temperature 2 (by norm_num),
    (heatCapacity_bounds B zero_lt_one).1, ?_, ?_⟩
  · exact heatCapacity_lt_of_speed_lt A zero_lt_one (by norm_num : (0 : ℝ) < 2)
      (by norm_num) zero_lt_one
  · simpa [A, referenceSolid] using (heatCapacity_bounds A zero_lt_one).2

end

end FormalChem.MaterialsAndSolidState.DebyeHeatCapacity
