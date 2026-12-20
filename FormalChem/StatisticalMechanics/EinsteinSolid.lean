import Chemlib.Foundations.Premises
import Chemlib.StatisticalMechanics.HarmonicOscillatorEnsemble
import Chemlib.StatisticalMechanics.MicrocanonicalEnsemble
import Chemlib.MaterialsAndSolidState.DulongPetit
import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv

/-!
# Einstein solid, harmonic partition function and Dulong-Petit limit

## ModelAssumptions

A positive number of distinguishable sites have three independent harmonic modes each,
with the same positive frequency. Planck's reduced constant and Boltzmann's constant
are positive. The canonical formulas apply at positive inverse temperature or positive
absolute temperature. Volume and frequency are fixed in the temperature derivative.

Reference: Pathria and Beale, *Statistical Mechanics*, 3rd ed. (2011), Ch. 3.
-/

namespace FormalChem.StatisticalMechanics.EinsteinSolid

open Chemlib.Foundations.Premises
open Chemlib.StatisticalMechanics.HarmonicOscillatorEnsemble

noncomputable section
open Filter Topology Real
open Chemlib.MaterialsAndSolidState.DulongPetit
open Chemlib.StatisticalMechanics.MicrocanonicalEnsemble (shellEntropy boltzmann_entropy)

structure ModelAssumptions extends BoltzmannConstant where
  N : ℕ
  hbar : ℝ
  omega : ℝ
  sites_pos : 0 < N
  hbar_pos : 0 < hbar
  omega_pos : 0 < omega

theorem modelAssumptions_nonempty : Nonempty ModelAssumptions :=
  ⟨{ N := 1, hbar := 1, omega := 1, kB := 1
     sites_pos := one_pos, hbar_pos := one_pos, omega_pos := one_pos, kB_pos := one_pos }⟩

variable (M : ModelAssumptions)

/-- Energy of one excitation quantum. -/
def quantum := M.hbar * M.omega

/-- Einstein temperature. -/
def theta := quantum M / M.kB

def inverseTemperature (T : ℝ) := 1 / (M.kB * T)

/-- The offset is zero for excitation energies and one half for absolute energies. -/
def level (offset : ℝ) (n : ℕ) := quantum M * (n + offset)

def modeSum (offset β : ℝ) := ∑' n : ℕ, exp (-β * level M offset n)

/-- Independent modes contribute one partition factor per mode. -/
def partition (offset β : ℝ) := ∏ _ : Fin (3 * M.N), modeSum M offset β

def meanEnergy (offset β : ℝ) := -deriv (fun b => log (partition M offset b)) β

def heatCapacity (T : ℝ) := deriv (fun t => meanEnergy M (1 / 2) (inverseTemperature M t)) T

private theorem quantum_pos : 0 < quantum M := mul_pos M.hbar_pos M.omega_pos

private theorem theta_pos : 0 < theta M := div_pos (quantum_pos M) M.kB_pos

/-- Excitation occupations with a prescribed sum of quanta. -/
def occupationShell (q : ℕ) :=
  (Finset.univ : Finset (Fin (3 * M.N))).finsuppAntidiag q

theorem occupationShell_card (q : ℕ) :
    (occupationShell M q).card = (q + 3 * M.N - 1).choose q := by
  simp [occupationShell, Finset.card_finsuppAntidiag_nat_eq_choose, Nat.add_comm]

theorem occupationShell_entropy (q : ℕ) :
    shellEntropy M.kB (occupationShell M q) = M.kB * log ((q + 3 * M.N - 1).choose q) := by
  have hN := M.sites_pos
  have hcard : 0 < (occupationShell M q).card := by
    rw [occupationShell_card]
    exact Nat.choose_pos (by omega)
  rw [boltzmann_entropy (Finset.card_pos.mp hcard), occupationShell_card]

private theorem shifted_sum (β : ℝ) :
    modeSum M 0 β = excitationPartition (β * quantum M) := by
  simp only [modeSum, level, add_zero, excitationPartition, neg_mul, ← mul_assoc]
  exact tsum_congr fun n => by rw [mul_comm (β * quantum M), mul_assoc]

private theorem absolute_sum (β : ℝ) :
    modeSum M (1 / 2) β = zpePartition (β * quantum M) := by
  simp only [modeSum, level, zpePartition, neg_mul, mul_assoc]

theorem modeSum_shifted {β : ℝ} (hβ : 0 < β) :
    modeSum M 0 β = (1 - exp (-(β * quantum M)))⁻¹ := by
  rw [shifted_sum, excitationPartition_eq (mul_pos hβ (quantum_pos M))]

theorem modeSum_absolute {β : ℝ} (hβ : 0 < β) :
    modeSum M (1 / 2) β = exp (-(β * quantum M) / 2) / (1 - exp (-(β * quantum M))) := by
  rw [absolute_sum, zpePartition_eq (mul_pos hβ (quantum_pos M))]

theorem partition_shifted {β : ℝ} (hβ : 0 < β) :
    partition M 0 β = ((1 - exp (-(β * quantum M)))⁻¹) ^ (3 * M.N) := by
  simp [partition, modeSum_shifted M hβ]

theorem partition_absolute {β : ℝ} (hβ : 0 < β) :
    partition M (1 / 2) β =
      (exp (-(β * quantum M) / 2) / (1 - exp (-(β * quantum M)))) ^ (3 * M.N) := by
  simp only [partition, modeSum_absolute M hβ, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private theorem log_partition (offset β : ℝ) :
    log (partition M offset β) = 3 * M.N * log (modeSum M offset β) := by
  simp [partition, Real.log_pow]

theorem meanEnergy_shifted {β : ℝ} (hβ : 0 < β) :
    meanEnergy M 0 β = 3 * M.N * quantum M / (exp (β * quantum M) - 1) := by
  have hx := mul_pos hβ (quantum_pos M)
  have hd := ((log_excitationPartition_hasDerivAt hx).comp β
    ((hasDerivAt_id β).mul_const (quantum M))).const_mul (3 * (M.N : ℝ))
  simp only [Function.comp_def, id_eq, meanOccupation_eq hx] at hd
  simp_rw [meanEnergy, log_partition, shifted_sum, hd.deriv]
  ring

theorem meanEnergy_absolute {β : ℝ} (hβ : 0 < β) :
    meanEnergy M (1 / 2) β =
      (3 / 2) * M.N * quantum M + 3 * M.N * quantum M / (exp (β * quantum M) - 1) := by
  have hx := mul_pos hβ (quantum_pos M)
  have hd := ((log_zpePartition_hasDerivAt hx).comp β
    ((hasDerivAt_id β).mul_const (quantum M))).const_mul (3 * (M.N : ℝ))
  simp only [Function.comp_def, id_eq, meanOccupation_eq hx] at hd
  simp_rw [meanEnergy, log_partition, absolute_sum, hd.deriv]
  ring

private theorem inverseTemperature_mul_quantum (t : ℝ) :
    inverseTemperature M t * quantum M = theta M / t := by
  unfold inverseTemperature theta
  ring

theorem meanEnergy_hasDerivAt_temperature {T : ℝ} (hT : 0 < T) :
    HasDerivAt (fun t => meanEnergy M (1 / 2) (inverseTemperature M t))
      (3 * M.N * M.kB * (theta M / T) ^ 2 * exp (theta M / T) /
        (exp (theta M / T) - 1) ^ 2) T := by
  have hd := (hasDerivAt_modeMeanEnergy (kB := M.kB) (theta_pos M) hT).const_mul
    (3 * (M.N : ℝ))
  refine HasDerivAt.congr_of_eventuallyEq (f := fun t =>
    3 * (M.N : ℝ) * modeMeanEnergy M.kB (theta M) t) ?_ ?_
  · convert hd using 1
    unfold modeHeatCapacity
    ring
  · filter_upwards [lt_mem_nhds hT] with t ht
    have hb : 0 < inverseTemperature M t := div_pos one_pos (mul_pos M.kB_pos ht)
    rw [meanEnergy_absolute M hb, inverseTemperature_mul_quantum, modeMeanEnergy,
      show M.kB * theta M = quantum M by
        unfold theta
        field_simp [M.kB_pos.ne']]
    ring

theorem heatCapacity_eq {T : ℝ} (hT : 0 < T) :
    heatCapacity M T = 3 * M.N * M.kB * (theta M / T) ^ 2 * exp (theta M / T) /
      (exp (theta M / T) - 1) ^ 2 :=
  (meanEnergy_hasDerivAt_temperature M hT).deriv

theorem heatCapacity_bounds {T : ℝ} (hT : 0 < T) :
    0 < heatCapacity M T ∧ heatCapacity M T < 3 * M.N * M.kB := by
  have hx := div_pos (theta_pos M) hT
  have hden := sub_pos.mpr (Real.one_lt_exp_iff.mpr hx)
  have hn : 0 < (M.N : ℝ) := by exact_mod_cast M.sites_pos
  have hscale : 0 < 3 * M.N * M.kB := mul_pos (by positivity) M.kB_pos
  rw [heatCapacity_eq M hT]
  constructor
  · positivity
  · have h := mul_lt_of_lt_one_right hscale (einsteinFactor_lt_one hx)
    simpa only [einsteinFactor, mul_div_assoc, mul_assoc] using h

/-- In the high-temperature limit the exponential difference quotient tends to one. -/
theorem heatCapacity_tendsto_dulongPetit :
    Tendsto (heatCapacity M) atTop (𝓝 (3 * M.N * M.kB)) := by
  have hx : Tendsto (fun T : ℝ => theta M / T) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa [div_eq_mul_inv] using tendsto_inv_atTop_zero.const_mul (theta M)
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT using div_pos (theta_pos M) hT
  have h := (singleModeHeatCapacity_tendsto_one.comp hx).const_mul (3 * M.N * M.kB)
  rw [mul_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  simp only [Function.comp_apply, singleModeHeatCapacity, heatCapacity_eq M hT, mul_div_assoc,
    mul_assoc]

private theorem tendsto_theta_div :
    Tendsto (fun T : ℝ => theta M / T) (𝓝[>] 0) atTop := by
  simpa [div_eq_mul_inv] using
    (tendsto_inv_nhdsGT_zero : Tendsto (fun T : ℝ => T⁻¹) (𝓝[>] 0) atTop).const_mul_atTop
      (theta_pos M)

private theorem correction_tendsto_one :
    Tendsto (fun T => ((1 - exp (-(theta M / T))) ^ 2)⁻¹) (𝓝[>] 0) (𝓝 1) := by
  have hz := Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_theta_div M)
  have h := ((tendsto_const_nhds (x := (1 : ℝ))).sub hz).pow 2
  simpa using h.inv₀ (by norm_num)

private theorem heatCapacity_expForm {T : ℝ} (hT : 0 < T) :
    heatCapacity M T = (3 * M.N * M.kB * (theta M / T) ^ 2 * exp (-(theta M / T))) *
      ((1 - exp (-(theta M / T))) ^ 2)⁻¹ := by
  rw [heatCapacity_eq M hT, Real.exp_neg]
  have hx := Real.one_lt_exp_iff.mpr (div_pos (theta_pos M) hT)
  have he := Real.exp_ne_zero (theta M / T)
  have hd := (sub_pos.mpr hx).ne'
  have hi : 1 - (exp (theta M / T))⁻¹ ≠ 0 := by
    rw [← Real.exp_neg]
    exact (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (div_pos (theta_pos M) hT)))).ne'
  field_simp

/-- The leading low-temperature term, including its prefactor, is asymptotically exact. -/
theorem heatCapacity_lowTemperature_ratio :
    Tendsto (fun T => heatCapacity M T /
      (3 * M.N * M.kB * (theta M / T) ^ 2 * exp (-(theta M / T)))) (𝓝[>] 0) (𝓝 1) := by
  refine (correction_tendsto_one M).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with T hT
  have hx := div_pos (theta_pos M) (show 0 < T from hT)
  have hn : 0 < (M.N : ℝ) := by exact_mod_cast M.sites_pos
  have hk := M.kB_pos
  rw [heatCapacity_expForm M hT, mul_div_cancel_left₀ _ (by positivity)]

theorem heatCapacity_tendsto_zero :
    Tendsto (heatCapacity M) (𝓝[>] 0) (𝓝 0) := by
  have h := (singleModeHeatCapacity_tendsto_zero.comp (tendsto_theta_div M)).const_mul
    (3 * M.N * M.kB)
  rw [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with T hT
  simp only [Function.comp_apply, singleModeHeatCapacity, heatCapacity_eq M hT, mul_div_assoc,
    mul_assoc]

end

end FormalChem.StatisticalMechanics.EinsteinSolid
