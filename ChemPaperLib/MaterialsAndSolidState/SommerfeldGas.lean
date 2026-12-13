import ChemPaperLib.Foundations.Premises
import ChemPaperLib.StatisticalMechanics.IdealGasAndEnsembles
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Three-dimensional Sommerfeld gas

## ModelAssumptions

Two spin states per periodic-box momentum, a continuum of modes with cell volume
`(2π)³/V`, dispersion `E = ℏ² k²/(2m)`, independent occupations and a rigid box.
Energy is measured from the band bottom. The density of states includes the box
volume. Thermal energy is `θ = k_B T`. Low-temperature coefficients refer to
fixed particle number. We pair particle and hole energies about μ and compute the
tail moment by a geometric series and the Basel sum. Dominated convergence
is applied separately to the integral and its temperature derivative.

Reference: Ashcroft and Mermin, *Solid State Physics* (1976), Ch. 2.
-/

noncomputable section
open Real Filter Set MeasureTheory
open scoped Topology

namespace ChemPaperLib.MaterialsAndSolidState.SommerfeldGas

open ChemPaperLib.Foundations.Premises

structure ModelAssumptions extends BoltzmannConstant where
  volume : ℝ
  mass : ℝ
  hbar : ℝ
  density : ℝ
  volume_pos : 0 < volume
  mass_pos : 0 < mass
  hbar_pos : 0 < hbar
  density_pos : 0 < density

/-- The kinetic coefficient in the quadratic dispersion relation. -/
def kinetic (M : ModelAssumptions) := M.hbar ^ 2 / (2 * M.mass)

private theorem kinetic_pos (M : ModelAssumptions) : 0 < kinetic M :=
  div_pos (sq_pos_of_pos M.hbar_pos) (mul_pos (by norm_num) M.mass_pos)

/-- Count both spin states in a ball of wave vectors of radius `k`. -/
def modeCount (V k : ℝ) := 2 * V / (2 * π) ^ 3 * (4 * π / 3 * k ^ 3)

def prefactor (M : ModelAssumptions) :=
  M.volume / (2 * π ^ 2) * (kinetic M)⁻¹ ^ (3 / 2 : ℝ)

def dos (M : ModelAssumptions) (E : ℝ) := prefactor M * √E

def fermiEnergy (M : ModelAssumptions) := kinetic M * (3 * π ^ 2 * M.density) ^ (2 / 3 : ℝ)

private theorem prefactor_pos (M : ModelAssumptions) : 0 < prefactor M :=
  mul_pos (div_pos M.volume_pos (by positivity)) (rpow_pos_of_pos (inv_pos.mpr (kinetic_pos M)) _)

private theorem fermi_pos (M : ModelAssumptions) : 0 < fermiEnergy M :=
  mul_pos (kinetic_pos M) (rpow_pos_of_pos (mul_pos (by positivity) M.density_pos) _)

private theorem modes (M : ModelAssumptions) {E : ℝ} (h : 0 ≤ E) :
    modeCount M.volume (√(E / kinetic M)) = 2 / 3 * prefactor M * E ^ (3 / 2 : ℝ) := by
  rw [modeCount, sqrt_eq_rpow, ← rpow_mul_natCast (div_nonneg h (kinetic_pos M).le)]
  push_cast
  rw [show (1 / 2 : ℝ) * 3 = 3 / 2 by norm_num, div_eq_mul_inv E,
    mul_rpow h (inv_nonneg.mpr (kinetic_pos M).le)]
  unfold prefactor
  field_simp
  ring

theorem densityOfStates_from_modes (M : ModelAssumptions) {E : ℝ} (h : 0 < E) :
    HasDerivAt (fun u => modeCount M.volume (√(u / kinetic M))) (dos M E) E := by
  apply HasDerivAt.congr_of_eventuallyEq _ (Filter.eventuallyEq_of_mem (Ioi_mem_nhds h)
    (fun y hy => modes M (le_of_lt hy)))
  apply ((Real.hasDerivAt_rpow_const (p := 3 / 2) (Or.inl h.ne')).const_mul
    (2 / 3 * prefactor M)).congr_deriv
  rw [dos, sqrt_eq_rpow, show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num]
  ring

def occupation (θ μ E : ℝ) := (1 + exp ((E - μ) / θ))⁻¹

theorem occupation_zeroTemperature (μ E : ℝ) :
    Tendsto (fun θ => occupation θ μ E) (𝓝[>] 0)
      (𝓝 (if E < μ then 1 else if E = μ then 1 / 2 else 0)) := by
  rcases lt_trichotomy E μ with h | rfl | h
  · simp only [ite_eq_left h, occupation, div_eq_mul_inv]
    have ht := tendsto_id.inv_tendsto_nhdsGT_zero.const_mul_atTop_of_neg (sub_neg.mpr h)
    simpa using ((tendsto_exp_atBot.comp ht).const_add 1).inv₀ (by norm_num)
  · norm_num [occupation, one_div]
  · simp only [ite_eq_right h.not_gt, ite_eq_right h.ne', occupation, div_eq_mul_inv]
    have ht := tendsto_id.inv_tendsto_nhdsGT_zero.const_mul_atTop (sub_pos.mpr h)
    exact tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left _ _ (tendsto_exp_atTop.comp ht))

theorem particleCount_integral (M : ModelAssumptions) {E : ℝ} (_h : 0 ≤ E) :
    (∫ e in 0..E, dos M e) = 2 / 3 * prefactor M * E ^ (3 / 2 : ℝ) := by
  unfold dos
  simp_rw [sqrt_eq_rpow]
  rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by norm_num))]
  norm_num
  ring_nf

theorem fermiEnergy_from_density (M : ModelAssumptions) {E : ℝ} (h : 0 ≤ E) :
    (∫ e in 0..E, dos M e) = M.volume * M.density ↔ E = fermiEnergy M := by
  have hF : (fermiEnergy M) ^ (3 / 2 : ℝ) =
      (kinetic M) ^ (3 / 2 : ℝ) * (3 * π ^ 2 * M.density) := by
    rw [fermiEnergy, mul_rpow (kinetic_pos M).le (rpow_nonneg (mul_nonneg (by positivity) M.density_pos.le) _),
      ← rpow_mul (mul_nonneg (by positivity) M.density_pos.le)]
    norm_num
  have normF : 2 / 3 * prefactor M * (fermiEnergy M) ^ (3 / 2 : ℝ) = M.volume * M.density := by
    rw [hF, prefactor, inv_rpow (kinetic_pos M).le]
    field_simp [(rpow_pos_of_pos (kinetic_pos M) (3 / 2 : ℝ)).ne']

  rw [particleCount_integral M h, ← normF, mul_right_inj' (mul_pos (by norm_num) (prefactor_pos M)).ne']
  exact (rpow_left_inj h (fermi_pos M).le (by norm_num))

theorem energy_integral (M : ModelAssumptions) {E : ℝ} (h : 0 ≤ E) :
    (∫ e in 0..E, e * dos M e) = 2 / 5 * prefactor M * E ^ (5 / 2 : ℝ) := by
  have he : ∀ e ∈ uIcc 0 E, e * dos M e = prefactor M * e ^ (3 / 2 : ℝ) := by
    intro e he
    have hn := (uIcc_of_le h ▸ he).1
    rw [dos, sqrt_eq_rpow, show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, rpow_add_one' hn (by norm_num)]
    ring
  rw [intervalIntegral.integral_congr he, intervalIntegral.integral_const_mul,
    integral_rpow (Or.inl (by norm_num))]
  norm_num
  ring_nf

theorem meanEnergy_zero (M : ModelAssumptions) :
    (∫ e in 0..fermiEnergy M, e * dos M e) / (M.volume * M.density) =
      3 / 5 * fermiEnergy M := by
  rw [← (fermiEnergy_from_density M (fermi_pos M).le).mpr rfl, particleCount_integral M (fermi_pos M).le,
    energy_integral M (fermi_pos M).le, show (5 / 2 : ℝ) = 3 / 2 + 1 by norm_num,
    rpow_add_one (fermi_pos M).ne']
  field_simp [(prefactor_pos M).ne', (rpow_pos_of_pos (fermi_pos M) (3 / 2 : ℝ)).ne']

/-- Vary the volume while holding particle number fixed. -/
def groundEnergyAtVolume (M : ModelAssumptions) (V : ℝ) :=
  3 / 5 * (M.volume * M.density) * kinetic M *
    (3 * π ^ 2 * (M.volume * M.density) / V) ^ (2 / 3 : ℝ)

theorem degeneracyPressure (M : ModelAssumptions) :
    -deriv (groundEnergyAtVolume M) M.volume =
      2 / 3 * (∫ e in 0..fermiEnergy M, e * dos M e) / M.volume := by
  have hN := (div_eq_iff (mul_pos M.volume_pos M.density_pos).ne').mp (meanEnergy_zero M)
  have h := (hasDerivAt_const M.volume (3 * π ^ 2 * (M.volume * M.density))).div
    (hasDerivAt_id M.volume) M.volume_pos.ne'
  have hp := (h.rpow_const (p := 2 / 3) (Or.inl (by
    dsimp; exact (div_pos (mul_pos (by positivity) (mul_pos M.volume_pos M.density_pos))
      M.volume_pos).ne'))).const_mul (3 / 5 * (M.volume * M.density) * kinetic M)
  rw [show deriv (groundEnergyAtVolume M) M.volume = _ from hp.deriv, hN]
  simp only [Pi.div_apply, id_eq, zero_mul, zero_sub, mul_one]
  have he : 3 * π ^ 2 * (M.volume * M.density) / M.volume = 3 * π ^ 2 * M.density := by
    field_simp [M.volume_pos.ne']
  rw [he, rpow_sub_one (mul_pos (by positivity) M.density_pos).ne', fermiEnergy]
  field_simp [M.volume_pos.ne', M.density_pos.ne']

private def boseMoment (x : ℝ) := x / (exp x - 1)

private theorem bose_integral : (∫ x in Ioi 0, boseMoment x) = π ^ 2 / 6 := by
  let term (n : ℕ) (x : ℝ) := x * exp (-((n + 1 : ℝ) * x))
  have zeta : HasSum (fun n : ℕ => 1 / (n + 1 : ℝ) ^ 2) (π ^ 2 / 6) := by
    simpa using (hasSum_nat_add_iff' 1).mpr hasSum_zeta_two
  have value (n : ℕ) : (∫ x in Ioi 0, term n x) = 1 / (n + 1 : ℝ) ^ 2 := by
    have h := integral_rpow_mul_exp_neg_mul_Ioi (a := 2) (r := n + 1) (by norm_num) (by positivity)
    have hg := Real.Gamma_nat_eq_factorial 1
    norm_num at hg
    norm_num [term, hg, div_pow] at h ⊢
    exact h
  have pos : ∀ᵐ x : ℝ ∂volume.restrict (Ioi 0), 0 < x := ae_restrict_mem measurableSet_Ioi
  have hint (n : ℕ) : IntegrableOn (term n) (Ioi 0) :=
    .of_integral_ne_zero (by rw [value]; positivity)
  have hn (n : ℕ) : (∫ x in Ioi 0, ‖term n x‖) = 1 / (n + 1 : ℝ) ^ 2 := by
    rw [← value]
    apply integral_congr_ae
    filter_upwards [pos] with x hx using Real.norm_of_nonneg (mul_nonneg hx.le (exp_pos _).le)
  have hs := hasSum_integral_of_summable_integral_norm hint (by simpa only [hn] using zeta.summable)
  rw [show (∫ x in Ioi 0, boseMoment x) = ∫ x in Ioi 0, ∑' n, term n x by
    apply integral_congr_ae
    filter_upwards [pos] with x hx
    have e : ∀ n : ℕ, term n x = (x * exp (-x)) * exp (-x) ^ n := by
      intro n
      dsimp [term]
      rw [← Real.exp_nat_mul, mul_assoc x, ← exp_add]
      congr 2
      ring
    simp_rw [e, tsum_mul_left, tsum_geometric_of_lt_one (exp_pos _).le
      (exp_lt_one_iff.mpr (neg_lt_zero.mpr hx)), boseMoment, exp_neg]
    field_simp [(exp_pos x).ne', (one_lt_exp_iff.mpr hx).ne',
      sub_ne_zero.mpr (one_lt_exp_iff.mpr hx).ne']]
  exact (hs.congr_fun (fun n => (value n).symm)).unique zeta

/-- First moment of the particle tail of the Fermi–Dirac step. -/
theorem fermiDirac_tailMoment :
    (∫ x : ℝ in Ioi 0, x / (1 + exp x)) = π ^ 2 / 12 := by
  have hb : IntegrableOn boseMoment (Ioi 0) :=
    .of_integral_ne_zero (by rw [bose_integral]; positivity)
  have h2 : IntegrableOn (fun x => boseMoment (2 * x)) (Ioi 0) := by
    simpa using (integrableOn_Ioi_comp_mul_left_iff boseMoment 0 (by norm_num : (0 : ℝ) < 2)).mpr
      (by simpa using hb)
  calc
    _ = ∫ x : ℝ in Ioi 0, boseMoment x - boseMoment (2 * x) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro x hx
      have hx' : 1 < exp x := one_lt_exp_iff.mpr hx
      simp only [boseMoment, two_mul, exp_add]
      field_simp [show exp x - 1 ≠ 0 by linarith, show exp x ^ 2 - 1 ≠ 0 by nlinarith,
        show exp x * exp x - 1 ≠ 0 by nlinarith,
        show 1 + exp x ≠ 0 by linarith]
      ring
    _ = _ := by
      rw [integral_sub hb h2, integral_comp_mul_left_Ioi _ _ (by norm_num : (0 : ℝ) < 2)]
      norm_num [bose_integral]
      ring

private def tail (x : ℝ) := 1 / (1 + exp x)
private def kernel (x : ℝ) := exp x / (1 + exp x) ^ 2

private theorem tail_deriv (x : ℝ) : HasDerivAt tail (-kernel x) x := by
  have h := ((Real.hasDerivAt_exp x).const_add 1).inv (by positivity)
  unfold tail kernel
  simpa [one_div, neg_div, Pi.inv_def] using h

private theorem tail_bounds (x : ℝ) : 0 ≤ tail x ∧ tail x ≤ exp (-x) := by
  unfold tail
  rw [exp_neg, ← one_div]
  exact ⟨by positivity, one_div_le_one_div_of_le (exp_pos _) (by linarith)⟩

private theorem kernel_bounds (x : ℝ) : 0 ≤ kernel x ∧ kernel x ≤ exp (-x) := by
  unfold kernel
  rw [exp_neg, div_le_iff₀ (by positivity : (0 : ℝ) < (1 + exp x) ^ 2)]
  constructor
  · positivity
  · rw [inv_mul_eq_div, le_div_iff₀ (exp_pos _)]
    nlinarith [exp_pos x]

private theorem expMoment_int (n : ℕ) {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun x : ℝ => x ^ n * exp (-(a * x))) (Ioi 0) := by
  apply Integrable.of_integral_ne_zero
  have h := integral_rpow_mul_exp_neg_mul_Ioi (a := (n : ℝ) + 1) (by positivity) ha
  simp only [add_sub_cancel_right, Real.rpow_natCast] at h
  rw [h]
  positivity

private theorem tailMoment_int (n : ℕ) :
    IntegrableOn (fun x => x ^ n * tail x) (Ioi 0) := by
  apply (expMoment_int n zero_lt_one).mono'
  · unfold tail; fun_prop (disch := intro z; positivity)
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with x hx
    change 0 < x at hx
    simpa [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hx.le _) (tail_bounds x).1)] using
      mul_le_mul_of_nonneg_left (tail_bounds x).2 (pow_nonneg hx.le n)

private theorem kernelMoment_int (n : ℕ) :
    IntegrableOn (fun x => x ^ n * kernel x) (Ioi 0) := by
  apply (expMoment_int n zero_lt_one).mono'
  · unfold kernel; fun_prop (disch := intro z; positivity)
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with x hx
    change 0 < x at hx
    simpa [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hx.le _) (kernel_bounds x).1)] using
      mul_le_mul_of_nonneg_left (kernel_bounds x).2 (pow_nonneg hx.le n)

private theorem kernel_secondMoment : (∫ x in Ioi 0, x ^ 2 * kernel x) = π ^ 2 / 6 := by
  have h (x : ℝ) : HasDerivAt (fun y => y ^ 2 * tail y)
      (2 * (x * tail x) - x ^ 2 * kernel x) x := by
    convert ((hasDerivAt_pow 2 x).mul (tail_deriv x)) using 1; ring
  have hi : IntegrableOn (fun x => x * tail x) (Ioi 0) := by simpa using tailMoment_int 1
  have bound : Tendsto (fun x => x ^ 2 * tail x) atTop (𝓝 0) := by
    apply squeeze_zero' _ _ (tendsto_pow_mul_exp_neg_atTop_nhds_zero 2)
    · exact .of_forall fun x => mul_nonneg (sq_nonneg _) (tail_bounds x).1
    · exact .of_forall fun x => mul_le_mul_of_nonneg_left (tail_bounds x).2 (sq_nonneg _)
  have hv := integral_Ioi_of_hasDerivAt_of_tendsto' (a := 0) (fun x _ => h x)
    ((hi.const_mul 2).sub (kernelMoment_int 2)) bound
  rw [integral_sub (hi.const_mul 2) (kernelMoment_int 2), integral_const_mul] at hv
  simp only [tail, mul_one_div, zero_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_div, sub_zero] at hv
  linarith [fermiDirac_tailMoment]

/-- Particle–hole difference at equal distances from a positive chemical potential,
in units of that potential. The square root vanishes below the band bottom. -/
def particleDifference (y : ℝ) := √(1 + y) - √(1 - y)

def energyDifference (y : ℝ) := (1 + y) * √(1 + y) - (1 - y) * √(1 - y)

private structure Profile (D : ℝ → ℝ) (s : ℝ) : Prop where
  cont : Continuous D
  zero : D 0 = 0
  slope : HasDerivAt D s 0
  bound : ∀ y, 0 ≤ y → |D y| ≤ 4 * (y * (1 + y))

private theorem sqrtDiff_bound {y : ℝ} (hy : 0 ≤ y) :
    0 ≤ particleDifference y ∧ particleDifference y ≤ 2 * y := by
  have hp : 1 ≤ √(1 + y) := one_le_sqrt.mpr (by linarith)
  have hm : √(1 - y) ≤ 1 := sqrt_le_one.mpr (by linarith)
  have hd := sqrt_le_sqrt (show 1 - y ≤ 1 + y by linarith)
  unfold particleDifference
  refine ⟨sub_nonneg.mpr hd, ?_⟩
  by_cases h : 0 ≤ 1 - y
  · nlinarith [sq_sqrt h, sq_sqrt (show 0 ≤ 1 + y by linarith),
      mul_nonneg (sub_nonneg.mpr hd) (show 0 ≤ √(1 + y) + √(1 - y) - 1 by linarith [sqrt_nonneg (1 - y)])]
  · rw [sqrt_eq_zero_of_nonpos (by linarith : 1 - y ≤ 0)]
    nlinarith [(sqrt_le_self_iff.mpr (Or.inr (show 1 ≤ 1 + y by linarith)))]

private theorem rootDerivs :
    HasDerivAt (fun y : ℝ => √(1 + y)) (1 / 2) 0 ∧
    HasDerivAt (fun y : ℝ => √(1 - y)) (-(1 / 2)) 0 := by
  constructor
  · convert ((hasDerivAt_id (0 : ℝ)).const_add 1).sqrt (by norm_num) using 1 <;> norm_num
  · convert ((hasDerivAt_id (0 : ℝ)).const_sub 1).sqrt (by norm_num) using 1 <;> norm_num

private theorem particleProfile : Profile particleDifference 1 := by
  refine ⟨by unfold particleDifference; fun_prop, by simp [particleDifference], ?_, ?_⟩
  · unfold particleDifference
    convert rootDerivs.1.sub rootDerivs.2 using 1; norm_num [Pi.sub_def, Pi.mul_def]
  · intro y hy
    rw [abs_of_nonneg (sqrtDiff_bound hy).1]
    nlinarith [(sqrtDiff_bound hy).2, sq_nonneg y]

private theorem energyProfile : Profile energyDifference 3 := by
  refine ⟨by unfold energyDifference; fun_prop, by simp [energyDifference], ?_, ?_⟩
  · unfold energyDifference
    convert (((hasDerivAt_id (0 : ℝ)).const_add 1).mul rootDerivs.1).sub
      (((hasDerivAt_id (0 : ℝ)).const_sub 1).mul rootDerivs.2) using 1 <;> norm_num [Pi.sub_def, Pi.mul_def]
  · intro y hy
    have hd : energyDifference y = particleDifference y + y * (√(1 + y) + √(1 - y)) := by
      unfold energyDifference particleDifference; ring
    have h := sqrtDiff_bound hy
    rw [hd, abs_of_nonneg (add_nonneg h.1 (mul_nonneg hy (by positivity)))]
    have hp := sqrt_le_self_iff.mpr (Or.inr (show 1 ≤ 1 + y by linarith))
    have hm := sqrt_le_one.mpr (show 1 - y ≤ 1 by linarith)
    nlinarith [mul_nonneg hy (show 0 ≤ (1 + y + 1) - (√(1 + y) + √(1 - y)) by linarith),
      sq_nonneg y]

private theorem scaled_limit {D W : ℝ → ℝ} {s : ℝ} (h : Profile D s)
    (hW : Continuous W) (hp : ∀ x, 0 ≤ W x)
    (hi : IntegrableOn (fun x => x * W x) (Ioi 0))
    (hj : IntegrableOn (fun x => x ^ 2 * W x) (Ioi 0)) :
    Tendsto (fun t => ∫ x in Ioi 0, D (t * x) / t * W x) (𝓝[>] 0)
      (𝓝 (s * ∫ x in Ioi 0, x * W x)) := by
  rw [← integral_const_mul]
  apply tendsto_integral_filter_of_dominated_convergence
    (fun x => 4 * (x * W x + x ^ 2 * W x))
  · exact .of_forall fun t => (((h.cont.comp (continuous_const.mul continuous_id)).div_const t).mul
      hW).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))]
      with t (ht : 0 < t) (ht' : t < 1)
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with x (hx : 0 < x)
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos ht, abs_of_nonneg (hp x)]
    have hb : |D (t * x)| / t ≤ 4 * (x * (1 + x)) := by
      rw [div_le_iff₀ ht]
      calc
        _ ≤ 4 * (t * x * (1 + t * x)) := h.bound _ (mul_pos ht hx).le
        _ ≤ 4 * (x * (1 + x)) * t := by
          have := mul_le_mul_of_nonneg_right ht'.le hx.le
          nlinarith [mul_nonneg (mul_pos ht hx).le (show 0 ≤ x - t * x by linarith)]
    calc
      _ ≤ 4 * (x * (1 + x)) * W x := mul_le_mul_of_nonneg_right hb (hp x)
      _ = _ := by ring
  · exact (hi.add hj).const_mul 4
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with x (hx : 0 < x)
    have ht : Tendsto (fun t : ℝ => t * x) (𝓝[>] 0) (𝓝[≠] 0) := by
      apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
      · simpa using (tendsto_nhdsWithin_of_tendsto_nhds
          (s := Ioi (0 : ℝ)) ((tendsto_id (x := 𝓝 (0 : ℝ))).mul_const x))
      · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t) using (mul_pos ht hx).ne'
    have hs := (h.slope.tendsto_slope.comp ht).mul_const (x * W x)
    apply hs.congr'
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    simp only [Function.comp_apply, slope_def_field, h.zero, sub_zero]
    field_simp [hx.ne', ht.ne']

/-- Ratio to the zero-temperature integral at the same chemical potential.
`t = k_B T / μ`; positive and negative energies relative to μ have been paired. -/
def thermalFactor (c : ℝ) (D : ℝ → ℝ) (t : ℝ) :=
  if 0 < t then 1 + c * ∫ y in Ioi 0, D y / (1 + exp (y / t)) else 1

private theorem rescale {t : ℝ} (ht : 0 < t) (f : ℝ → ℝ) :
    (∫ y in Ioi 0, f y) = t * ∫ x in Ioi 0, f (t * x) := by
  simpa using (integral_comp_mul_left_Ioi' f 0 ht).symm

private theorem factor_limit {D : ℝ → ℝ} {s : ℝ} (h : Profile D s) (c : ℝ) :
    Tendsto (fun t => (thermalFactor c D t - 1) / t ^ 2) (𝓝[>] 0) (𝓝 (c * s * (π ^ 2 / 12))) := by
  have hi : IntegrableOn (fun x => x * tail x) (Ioi 0) := by simpa using tailMoment_int 1
  have hv := (scaled_limit h (W := tail) (by unfold tail; fun_prop (disch := intro z; positivity))
    (fun x => (tail_bounds x).1) hi (tailMoment_int 2)).const_mul c
  simp only [tail, mul_one_div, fermiDirac_tailMoment, ← mul_assoc] at hv
  apply hv.congr'
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  rw [thermalFactor, ite_eq_left ht, rescale ht (fun y => D y / (1 + exp (y / t)))]
  simp only [mul_div_cancel_left₀ _ ht.ne', add_sub_cancel_left]
  simp_rw [div_right_comm (D (t * _)) t (1 + _)]
  rw [integral_div]
  field_simp [ht.ne']

private theorem factor_tends_one {D : ℝ → ℝ} {s : ℝ} (h : Profile D s) (c : ℝ) :
    Tendsto (thermalFactor c D) (𝓝[>] 0) (𝓝 1) := by
  have ht : Tendsto (fun t : ℝ => t ^ 2) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_id.mono_left (nhdsWithin_le_nhds (a := (0 : ℝ)) (s := Ioi 0))).pow 2
  have hv := ((factor_limit h c).mul ht).add_const 1
  simp only [mul_zero, zero_add] at hv
  apply hv.congr'
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  field_simp [ht.ne']
  ring

private theorem polyEnvelope (n : ℕ) {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun x => (x ^ n + x ^ (n + 1)) * exp (-(a * x))) (Ioi 0) := by
  simpa only [Pi.add_def, add_mul] using (expMoment_int n ha).add (expMoment_int (n + 1) ha)

private theorem factor_deriv {D : ℝ → ℝ} {s t : ℝ} (h : Profile D s) (c : ℝ) (ht : 0 < t) :
    HasDerivAt (thermalFactor c D)
      (c * ∫ y in Ioi 0, D y * (y / t ^ 2 * kernel (y / t))) t := by
  let F (u y : ℝ) := D y * tail (y / u)
  let F' (u y : ℝ) := D y * (y / u ^ 2 * kernel (y / u))
  let a := 1 / (2 * t)
  have ha : 0 < a := by dsimp [a]; positivity
  have dom {u y : ℝ} (hu : u ∈ Ioo (t / 2) (2 * t)) (hy : 0 < y) :
      exp (-(y / u)) ≤ exp (-(a * y)) := by
    apply exp_le_exp.mpr
    dsimp [a]
    have hu' : 0 < u := by linarith [hu.1]
    rw [one_div_mul_eq_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left hy.le hu' hu.2.le
  have tmem : t ∈ Ioo (t / 2) (2 * t) := ⟨by linarith, by linarith⟩
  have hF : IntegrableOn (F t) (Ioi 0) := by
    apply ((polyEnvelope 1 ha).const_mul 4).mono'
    · exact (h.cont.mul (by unfold tail; fun_prop (disch := intro z; positivity))).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with y (hy : 0 < y)
      dsimp only [F]
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (tail_bounds _).1]
      calc
        _ ≤ 4 * (y * (1 + y)) * exp (-(a * y)) :=
          mul_le_mul (h.bound _ hy.le) ((tail_bounds _).2.trans (dom tmem hy))
            (tail_bounds _).1 (by positivity)
        _ = _ := by ring
  have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F')
    (μ := volume.restrict (Ioi 0)) (Ioo_mem_nhds tmem.1 tmem.2)
    (.of_forall fun u => (h.cont.mul (by unfold tail; fun_prop (disch := intro z; positivity))).aestronglyMeasurable)
    hF (h.cont.mul (by unfold kernel; fun_prop (disch := intro z; positivity))).aestronglyMeasurable
    (bound := fun y => (16 / t ^ 2) * ((y ^ 2 + y ^ 3) * exp (-(a * y)))) ?_
    ((polyEnvelope 2 ha).const_mul _) ?_
  · apply ((hd.2.const_mul c).const_add 1).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds ht] with u (hu : 0 < u)
    simp [thermalFactor, hu, F, tail, div_eq_mul_inv]
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with y (hy : 0 < y)
    intro u hu
    have hu' : 0 < u := by linarith [hu.1]
    have hj : y / u ^ 2 ≤ 4 * y / t ^ 2 := by
      rw [div_le_div_iff₀ (sq_pos_of_pos hu') (sq_pos_of_pos ht)]
      nlinarith [mul_nonneg hy.le (mul_nonneg (show 0 ≤ 2 * u - t by linarith [hu.1])
        (show 0 ≤ 2 * u + t by linarith))]
    dsimp only [F']
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg
      (mul_nonneg (div_nonneg hy.le (sq_nonneg _)) (kernel_bounds _).1)]
    calc
      _ ≤ (4 * (y * (1 + y))) * ((4 * y / t ^ 2) * exp (-(a * y))) :=
        mul_le_mul (h.bound _ hy.le) (mul_le_mul hj ((kernel_bounds _).2.trans (dom hu hy))
          (kernel_bounds _).1 (by positivity)) (by positivity [ (kernel_bounds (y / u)).1 ]) (by positivity)
      _ = _ := by ring
  · apply Eventually.of_forall
    intro y u hu
    have hu' : 0 < u := by linarith [hu.1]
    have inner := (hasDerivAt_const u y).div (hasDerivAt_id u) hu'.ne'
    convert (((tail_deriv (y / u)).comp u inner).const_mul (D y)) using 1 <;>
      simp [F, F', id_eq]; ring

private theorem factor_deriv_limit {D : ℝ → ℝ} {s : ℝ} (h : Profile D s) (c : ℝ) :
    Tendsto (fun t => deriv (thermalFactor c D) t / t) (𝓝[>] 0) (𝓝 (c * s * (π ^ 2 / 6))) := by
  -- On positive x the weight is x times the even derivative kernel.
  let W := fun x : ℝ => |x| * kernel x
  have eqW {x : ℝ} (hx : 0 ≤ x) : W x = x * kernel x := by simp [W, abs_of_nonneg hx]
  have hint (n : ℕ) : IntegrableOn (fun x => x ^ n * W x) (Ioi 0) := by
    apply (kernelMoment_int (n + 1)).congr_fun _ measurableSet_Ioi
    intro x hx
    dsimp only
    rw [eqW (le_of_lt hx), pow_succ]; ring
  have hv := (scaled_limit h (W := W) (by dsimp [W]; unfold kernel; fun_prop (disch := intro z; positivity))
    (fun x => mul_nonneg (abs_nonneg _) (kernel_bounds x).1) (by simpa using hint 1)
    (hint 2)).const_mul c
  have hm : (∫ x in Ioi 0, x * W x) = π ^ 2 / 6 := by
    rw [← kernel_secondMoment]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx; dsimp only; rw [eqW (le_of_lt hx)]; ring
  rw [hm, ← mul_assoc] at hv
  apply hv.congr'
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  rw [(factor_deriv h c ht).deriv, rescale ht (fun y => D y * _)]
  simp only [mul_div_cancel_left₀ _ ht.ne']
  rw [mul_div_assoc, mul_div_cancel_left₀ _ ht.ne']
  apply congrArg (c * ·)
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  dsimp only
  rw [eqW (le_of_lt hx)]
  field_simp [ht.ne']

/-- Exact excess above the filled sea from a pair of energies μ(1 ± y).
Weights vanish below the bottom of the spectrum. -/
private theorem particleHole_pair (t y upper lower : ℝ) :
    upper * occupation t 1 (1 + y) + lower * occupation t 1 (1 - y) - lower =
      (upper - lower) / (1 + exp (y / t)) := by
  unfold occupation
  rw [show 1 + y - 1 = y by ring, show 1 - y - 1 = -y by ring, neg_div, exp_neg]
  field_simp [(exp_pos (y / t)).ne', show 1 + exp (y / t) ≠ 0 by positivity,
    show exp (y / t) + 1 ≠ 0 by positivity]
  ring

abbrev numberFactor := thermalFactor (3 / 2) particleDifference
abbrev energyFactor := thermalFactor (5 / 2) energyDifference

private theorem compact_lower {w : ℝ → ℝ} (hw : Continuous w)
    (hz : ∀ x, x ≤ 0 → w x = 0) :
    IntegrableOn (fun y => w (1 - y)) (Ioi 0) ∧
    (∫ y in Ioi 0, w (1 - y)) = ∫ x in 0..1, w x := by
  have he (x : ℝ) (hx : x ∈ Ioi 1) : w (1 - x) = 0 := hz _ (sub_nonpos.mpr (le_of_lt hx))
  have hi : IntegrableOn (fun y => w (1 - y)) (Ioi 1) :=
    (integrableOn_zero (μ := volume)).congr_fun (fun x hx => (he x hx).symm) measurableSet_Ioi
  have hc : Continuous (fun y : ℝ => w (1 - y)) := hw.comp (continuous_const.sub continuous_id)
  constructor
  · rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1)]
    exact (hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self).union hi
  · rw [← intervalIntegral.integral_interval_add_Ioi' (hc.intervalIntegrable 0 1) hi,
      setIntegral_eq_zero_of_forall_eq_zero he, add_zero, intervalIntegral.integral_comp_sub_left]
    norm_num

/-- Split the exact Fermi integral at its chemical potential, then reflect the lower half. -/
private theorem occupation_integral {w : ℝ → ℝ} (hw : Continuous w) (hz : ∀ x, x ≤ 0 → w x = 0)
    {D : ℝ → ℝ} {s t : ℝ} (h : Profile D s) (ht : 0 < t)
    (hD : ∀ y, D y = w (1 + y) - w (1 - y)) :
    (∫ x in Ioi 0, w x * occupation t 1 x) = (∫ x in 0..1, w x) +
      ∫ y in Ioi 0, D y / (1 + exp (y / t)) := by
  let f (x : ℝ) := w x * occupation t 1 x
  have hc : Continuous f := hw.mul (by unfold occupation; fun_prop (disch := intro z; positivity))
  have hfz (x : ℝ) (hx : x ≤ 0) : f x = 0 := by simp [f, hz _ hx]
  have hl := compact_lower hc hfz
  have h0 := compact_lower hw hz
  let R (y : ℝ) := D y / (1 + exp (y / t))
  have hR : IntegrableOn R (Ioi 0) := by
    apply ((polyEnvelope 1 (one_div_pos.mpr ht)).const_mul 4).mono'
    · exact (h.cont.div (by fun_prop) (fun x => by positivity)).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with x (hx : 0 < x)
      change ‖D x / (1 + exp (x / t))‖ ≤ _
      rw [Real.norm_eq_abs, div_eq_mul_one_div, abs_mul, abs_of_pos (by positivity : 0 < 1 / (1 + exp (x / t)))]
      calc
        _ ≤ (4 * (x * (1 + x))) * exp (-(x / t)) := mul_le_mul (h.bound x hx.le)
            (tail_bounds _).2 (tail_bounds _).1 (by positivity)
        _ = _ := by rw [one_div_mul_eq_div]; ring
  have hp (y : ℝ) : f (1 + y) = w (1 - y) + R y - f (1 - y) := by
    have hh := particleHole_pair t y (w (1 + y)) (w (1 - y))
    dsimp [f, R]; rw [hD]; linarith
  have upper := (h0.1.add hR).sub hl.1
  have emb : MeasurableEmbedding (fun x : ℝ => 1 + x) := (Homeomorph.addLeft (1 : ℝ)).measurableEmbedding
  have pres := measurePreserving_add_left (volume : Measure ℝ) (1 : ℝ)
  have hup : IntegrableOn f (Ioi 1) := by
    rw [← pres.map_eq, emb.integrableOn_map_iff, preimage_const_add_Ioi, sub_self]
    exact upper.congr_fun (fun x _ => (hp x).symm) measurableSet_Ioi
  have trans := pres.setIntegral_preimage_emb emb f (Ioi 1)
  rw [preimage_const_add_Ioi, sub_self] at trans
  change (∫ x in Ioi 0, f x) = _ + ∫ y in Ioi 0, R y
  rw [← intervalIntegral.integral_interval_add_Ioi' (hc.intervalIntegrable 0 1) hup, ← trans]
  simp_rw [hp]
  have hi : IntegrableOn (fun y => w (1 - y) + R y) (Ioi 0) := h0.1.add hR
  rw [integral_sub hi hl.1, integral_add h0.1 hR, hl.2, h0.2]
  ring

/-- Both exact finite-temperature Fermi–Dirac moments, in energy units μ = 1. -/
theorem fermiDirac_moments {t : ℝ} (ht : 0 < t) :
    (∫ x in Ioi 0, √x * occupation t 1 x) = 2 / 3 * numberFactor t ∧
    (∫ x in Ioi 0, (x * √x) * occupation t 1 x) = 2 / 5 * energyFactor t := by
  have cold : (∫ x : ℝ in 0..1, √x) = 2 / 3 := by
    simp_rw [sqrt_eq_rpow]; rw [integral_rpow (Or.inl (by norm_num))]; norm_num
  have coldE : (∫ x : ℝ in 0..1, x * √x) = 2 / 5 := by
    have eqn (x : ℝ) (hx : x ∈ uIcc 0 1) : x * √x = x ^ (3 / 2 : ℝ) := by
      rw [uIcc_of_le zero_le_one] at hx
      rw [sqrt_eq_rpow, show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, rpow_add_one' hx.1 (by norm_num)]
      ring
    rw [intervalIntegral.integral_congr eqn, integral_rpow (Or.inl (by norm_num))]; norm_num
  constructor
  · rw [occupation_integral continuous_sqrt (fun _ => sqrt_eq_zero_of_nonpos) particleProfile ht
      (fun _ => rfl), cold]
    simp only [numberFactor, thermalFactor, ite_eq_left ht]; ring
  · rw [occupation_integral (w := fun x => x * √x) (continuous_id.mul continuous_sqrt)
      (fun x hx => by simp [sqrt_eq_zero_of_nonpos hx])
      energyProfile ht (fun _ => rfl), coldE]
    simp only [energyFactor, thermalFactor, ite_eq_left ht]; ring

/-- Quadratic Sommerfeld corrections at fixed positive chemical potential. -/
theorem sommerfeldExpansion :
    Tendsto (fun t => (numberFactor t - 1) / t ^ 2) (𝓝[>] 0) (𝓝 (π ^ 2 / 8)) ∧
    Tendsto (fun t => (energyFactor t - 1) / t ^ 2) (𝓝[>] 0) (𝓝 (5 * π ^ 2 / 8)) := by
  constructor
  · convert factor_limit particleProfile (3 / 2) using 2; ring
  · convert factor_limit energyProfile (5 / 2) using 2; ring

private theorem numberFactor_pos (t : ℝ) : 0 < numberFactor t := by
  have h : 0 ≤ ∫ y in Ioi 0, particleDifference y / (1 + exp (y / t)) := by
    apply setIntegral_nonneg measurableSet_Ioi
    intro x hx
    exact div_nonneg (sqrtDiff_bound (le_of_lt hx)).1 (by positivity)
  unfold numberFactor thermalFactor
  split <;> linarith

/-- Parametrize the fixed-density branch by `t = k_B T / μ`. -/
def chemicalPotential (M : ModelAssumptions) (t : ℝ) :=
  fermiEnergy M * numberFactor t ^ (-(2 / 3) : ℝ)

def temperature (M : ModelAssumptions) (t : ℝ) := chemicalPotential M t * t / M.kB

/-- Exact energy along the same branch, obtained from the integrated energy DOS. -/
def internalEnergy (M : ModelAssumptions) (t : ℝ) :=
  (3 / 5 * (M.volume * M.density) * fermiEnergy M) *
    (numberFactor t ^ (-(5 / 3) : ℝ) * energyFactor t)

/-- Constant-volume, constant-particle-number derivative along the thermal branch. -/
def heatCapacity (M : ModelAssumptions) (t : ℝ) :=
  deriv (internalEnergy M) t / deriv (temperature M) t

private theorem mu_pos (M : ModelAssumptions) (t : ℝ) : 0 < chemicalPotential M t :=
  mul_pos (fermi_pos M) (rpow_pos_of_pos (numberFactor_pos t) _)

private theorem number_normalization (M : ModelAssumptions) (t : ℝ) :
    (∫ e in 0..chemicalPotential M t, dos M e) * numberFactor t = M.volume * M.density ∧
    M.kB * temperature M t / chemicalPotential M t = t := by
  constructor
  · rw [← (fermiEnergy_from_density M (fermi_pos M).le).mpr rfl,
      particleCount_integral M (fermi_pos M).le, particleCount_integral M (mu_pos M t).le]
    rw [chemicalPotential, mul_rpow (fermi_pos M).le (rpow_nonneg (numberFactor_pos t).le _),
      ← rpow_mul (numberFactor_pos t).le]
    norm_num
    rw [rpow_neg_one]
    field_simp [(numberFactor_pos t).ne']
  · unfold temperature
    field_simp [M.kB_pos.ne', (mu_pos M t).ne']

/-- The branch has precisely the prescribed particle number and its energy is the
first moment of the occupied DOS at the same physical temperature. -/
theorem fixedNumber (M : ModelAssumptions) {t : ℝ} (ht : 0 < t) :
    (∫ e in Ioi 0, dos M e * occupation (M.kB * temperature M t) (chemicalPotential M t) e) =
        M.volume * M.density ∧
    (∫ e in Ioi 0, e * dos M e * occupation (M.kB * temperature M t) (chemicalPotential M t) e) =
        internalEnergy M t := by
  let μ := chemicalPotential M t
  have hm : 0 < μ := mu_pos M t
  have occ (x : ℝ) : occupation (M.kB * temperature M t) μ (μ * x) = occupation t 1 x := by
    unfold occupation temperature
    change (1 + exp ((μ * x - μ) / (M.kB * (μ * t / M.kB))))⁻¹ = _
    congr 3
    field_simp [M.kB_pos.ne', ht.ne', hm.ne']
  have nd (x : ℝ) : dos M (μ * x) * occupation (M.kB * temperature M t) μ (μ * x) =
      (prefactor M * √μ) * (√x * occupation t 1 x) := by
    rw [occ, dos, sqrt_mul hm.le]; ring
  have ed (x : ℝ) : μ * x * dos M (μ * x) * occupation (M.kB * temperature M t) μ (μ * x) =
      (μ * prefactor M * √μ) * (x * √x * occupation t 1 x) := by
    rw [occ, dos, sqrt_mul hm.le]; ring
  have half3 (x : ℝ) (hx : 0 < x) : x ^ (3 / 2 : ℝ) = √x * x := by
    rw [sqrt_eq_rpow, show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, rpow_add_one hx.ne']
  have half5 (x : ℝ) (hx : 0 < x) : x ^ (5 / 2 : ℝ) = √x * x * x := by
    rw [show (5 / 2 : ℝ) = 3 / 2 + 1 by norm_num, rpow_add_one hx.ne', half3 x hx]
  constructor
  · change (∫ e in Ioi 0, dos M e * occupation _ μ e) = _
    rw [rescale hm, show (∫ e in Ioi 0, dos M (μ * e) * occupation _ μ (μ * e)) = _ from
      integral_congr_ae (.of_forall nd), integral_const_mul, (fermiDirac_moments ht).1]
    have h := (number_normalization M t).1
    rw [particleCount_integral M hm.le, half3 μ hm] at h
    linarith
  · change (∫ e in Ioi 0, e * dos M e * occupation _ μ e) = _
    rw [rescale hm, show (∫ e in Ioi 0, μ * e * dos M (μ * e) * occupation _ μ (μ * e)) = _ from
      integral_congr_ae (.of_forall ed), integral_const_mul, (fermiDirac_moments ht).2]
    have he := (div_eq_iff (mul_pos M.volume_pos M.density_pos).ne').mp (meanEnergy_zero M)
    rw [energy_integral M (fermi_pos M).le] at he
    have hpow : μ ^ (5 / 2 : ℝ) = (fermiEnergy M) ^ (5 / 2 : ℝ) * numberFactor t ^ (-(5 / 3) : ℝ) := by
      dsimp [μ, chemicalPotential]
      rw [mul_rpow (fermi_pos M).le (rpow_nonneg (numberFactor_pos t).le _),
        ← rpow_mul (numberFactor_pos t).le]
      norm_num
    unfold internalEnergy
    calc
      _ = (2 / 5 * prefactor M * μ ^ (5 / 2 : ℝ)) * energyFactor t := by rw [half5 μ hm]; ring
      _ = _ := by rw [hpow]; linear_combination (numberFactor t ^ (-(5 / 3) : ℝ) * energyFactor t) * he

private theorem factorDiff {D : ℝ → ℝ} {s t : ℝ} (h : Profile D s) (c : ℝ) (ht : 0 < t) :
    HasDerivAt (thermalFactor c D) (deriv (thermalFactor c D) t) t :=
  (factor_deriv h c ht).differentiableAt.hasDerivAt

private theorem numPow_lim (p : ℝ) :
    Tendsto (fun t => numberFactor t ^ p) (𝓝[>] 0) (𝓝 1) := by
  simpa using (factor_tends_one particleProfile (3 / 2)).rpow_const (p := p) (Or.inl one_ne_zero)

private theorem numPow_deriv (p : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun u => numberFactor u ^ p)
      (deriv numberFactor t * p * numberFactor t ^ (p - 1)) t :=
  (factorDiff particleProfile (3 / 2) ht).rpow_const (Or.inl (numberFactor_pos t).ne')

private theorem numPow_rate (p : ℝ) :
    Tendsto (fun t => deriv (fun u => numberFactor u ^ p) t / t) (𝓝[>] 0) (𝓝 (p * π ^ 2 / 4)) := by
  have hv := ((factor_deriv_limit particleProfile (3 / 2)).mul_const p).mul (numPow_lim (p - 1))
  convert hv.congr' ?_ using 2
  · ring
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  rw [(numPow_deriv p ht).deriv]
  ring

private theorem right_zero : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
  tendsto_nhdsWithin_of_tendsto_nhds tendsto_id

private theorem mu_limit (M : ModelAssumptions) :
    Tendsto (chemicalPotential M) (𝓝[>] 0) (𝓝 (fermiEnergy M)) := by
  unfold chemicalPotential
  simpa using (numPow_lim (-(2 / 3))).const_mul (fermiEnergy M)

private theorem mu_rate (M : ModelAssumptions) :
    Tendsto (fun t => deriv (chemicalPotential M) t / t) (𝓝[>] 0)
      (𝓝 (-(fermiEnergy M * π ^ 2 / 6))) := by
  have hv := (numPow_rate (-(2 / 3))).const_mul (fermiEnergy M)
  convert hv.congr' ?_ using 2
  · ring
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  rw [show deriv (chemicalPotential M) t = _ from
    ((numPow_deriv (-(2 / 3)) ht).const_mul (fermiEnergy M)).deriv,
    (numPow_deriv _ ht).deriv]
  ring

/-- Fixed-number chemical-potential shift, with the remainder expressed by a limit. -/
theorem chemicalPotential_lowTemperature (M : ModelAssumptions) :
    Tendsto (fun t => (chemicalPotential M t / fermiEnergy M - 1) /
      (M.kB * temperature M t / fermiEnergy M) ^ 2) (𝓝[>] 0) (𝓝 (-(π ^ 2 / 12))) := by
  have hdd : Tendsto (fun t => (deriv (chemicalPotential M) t) / (2 * t)) (𝓝[>] 0)
      (𝓝 (-(fermiEnergy M * π ^ 2 / 12))) := by
    convert (mu_rate M).div_const 2 using 2 <;> ring
  have hquad := HasDerivAt.lhopital_zero_nhdsGT
    (f := fun t => chemicalPotential M t - fermiEnergy M) (g := fun t : ℝ => t ^ 2)
    (f' := deriv (chemicalPotential M)) (g' := fun t => 2 * t)
    (by filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
        exact (((numPow_deriv (-(2 / 3)) ht).const_mul (fermiEnergy M)).differentiableAt.hasDerivAt
          (f := chemicalPotential M)).sub_const _)
    (by exact .of_forall fun t => by simpa using hasDerivAt_pow 2 t)
    (by filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t) using (mul_pos two_pos ht).ne')
    (by simpa using (mu_limit M).sub_const (fermiEnergy M)) (by simpa using right_zero.pow 2) hdd
  have hv := (hquad.mul_const (fermiEnergy M)).div ((mu_limit M).pow 2) (pow_ne_zero _ (fermi_pos M).ne')
  convert hv.congr' ?_ using 2
  · field_simp [(fermi_pos M).ne']
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  simp only [Pi.div_apply, temperature]
  field_simp [M.kB_pos.ne', (mu_pos M t).ne', (fermi_pos M).ne', ht.ne']

private theorem energy_rate (M : ModelAssumptions) :
    Tendsto (fun t => deriv (internalEnergy M) t / t) (𝓝[>] 0)
      (𝓝 (M.volume * M.density * fermiEnergy M * π ^ 2 / 2)) := by
  let p : ℝ := -(5 / 3)
  have hv := (((numPow_rate p).mul (factor_tends_one energyProfile (5 / 2))).add
    ((numPow_lim p).mul (factor_deriv_limit energyProfile (5 / 2)))).const_mul
      (3 / 5 * (M.volume * M.density) * fermiEnergy M)
  convert hv.congr' ?_ using 2
  · dsimp [p]; ring
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  have hd := (((numPow_deriv p ht).mul (factorDiff energyProfile (5 / 2) ht)).const_mul
    (3 / 5 * (M.volume * M.density) * fermiEnergy M)).deriv
  rw [show deriv (internalEnergy M) t = _ from hd, (numPow_deriv p ht).deriv]
  ring

private theorem temp_rate (M : ModelAssumptions) :
    Tendsto (deriv (temperature M)) (𝓝[>] 0) (𝓝 (fermiEnergy M / M.kB)) := by
  have hv := (((mu_rate M).mul (right_zero.pow 2)).add (mu_limit M)).div_const M.kB
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_add] at hv
  apply hv.congr'
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  have hm : DifferentiableAt ℝ (chemicalPotential M) t :=
    ((numPow_deriv (-(2 / 3)) ht).const_mul (fermiEnergy M)).differentiableAt
  rw [show deriv (temperature M) t = _ from ((hm.hasDerivAt.mul (hasDerivAt_id t)).div_const M.kB).deriv]
  simp only [id_eq, mul_one]
  field_simp [ht.ne']

private theorem heat_rate (M : ModelAssumptions) :
    Tendsto (fun t => heatCapacity M t / temperature M t) (𝓝[>] 0)
      (𝓝 (π ^ 2 / 2 * (M.volume * M.density) * M.kB ^ 2 / fermiEnergy M)) := by
  have hn := (div_pos (fermi_pos M) M.kB_pos).ne'
  have hv := ((energy_rate M).div (temp_rate M) hn).div ((mu_limit M).div_const M.kB) hn
  convert hv.congr' ?_ using 2
  · field_simp [(fermi_pos M).ne', M.kB_pos.ne']
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  simp only [Pi.div_apply, heatCapacity]
  change _ = _ / (chemicalPotential M t * t / M.kB)
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  ring

private theorem dos_fermi (M : ModelAssumptions) :
    dos M (fermiEnergy M) * fermiEnergy M = 3 / 2 * (M.volume * M.density) := by
  have h := (fermiEnergy_from_density M (fermi_pos M).le).mpr rfl
  rw [particleCount_integral M (fermi_pos M).le, show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num,
    rpow_add_one (fermi_pos M).ne'] at h
  unfold dos
  rw [sqrt_eq_rpow]
  linarith

/-- Linear coefficient of the actual fixed-volume energy derivative. -/
theorem heatCapacity_linear (M : ModelAssumptions) :
    Tendsto (fun t => heatCapacity M t / temperature M t) (𝓝[>] 0)
      (𝓝 (π ^ 2 / 3 * M.kB ^ 2 * dos M (fermiEnergy M))) := by
  convert heat_rate M using 2
  field_simp [(fermi_pos M).ne']
  linear_combination 2 * M.kB ^ 2 * dos_fermi M

/-- Density convention of the catalog, with T_F = E_F / k_B. -/
theorem heatCapacity_density (M : ModelAssumptions) :
    Tendsto (fun t => (heatCapacity M t / M.volume) /
      (temperature M t / (fermiEnergy M / M.kB))) (𝓝[>] 0) (𝓝 (π ^ 2 / 2 * M.density * M.kB)) := by
  have hv := ((heat_rate M).div_const M.volume).mul_const (fermiEnergy M / M.kB)
  convert hv.congr' ?_ using 2
  · field_simp [M.volume_pos.ne', M.kB_pos.ne', (fermi_pos M).ne']
  exact .of_forall fun t => by simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]; ring

theorem model_exists : ∃ M : ModelAssumptions, fermiEnergy M = 1 ∧
    (∫ e in 0..1, dos M e) = 1 := by
  let M : ModelAssumptions :=
    { volume := 3 * π ^ 2, mass := 1 / 2, hbar := 1, kB := 1, density := 1 / (3 * π ^ 2)
      volume_pos := by positivity
      mass_pos := by norm_num
      hbar_pos := one_pos, kB_pos := one_pos
      density_pos := by positivity }
  have hn : 3 * π ^ 2 * M.density = 1 := by dsimp [M]; field_simp
  have hf : fermiEnergy M = 1 := by rw [fermiEnergy, hn]; norm_num [kinetic, M]
  refine ⟨M, hf, ?_⟩
  exact ((fermiEnergy_from_density M zero_le_one).mpr hf.symm).trans hn

open ChemPaperLib.StatisticalMechanics.IdealGasAndEnsembles in
private theorem oneMode (θ μ E : ℝ) :
    grandW (1 / θ) μ 1 (fun n => (n.val : ℝ) * E) 1 = occupation θ μ E := by
  unfold grandW grandZ
  rw [Fin.sum_univ_two]
  change (exp ((1 / θ) * μ * 1) * exp (-((1 / θ) * (1 * E)))) /
    (exp ((1 / θ) * μ * 0) * exp (-((1 / θ) * (0 * E))) +
      exp ((1 / θ) * μ * 1) * exp (-((1 / θ) * (1 * E)))) = _
  simp only [mul_one, one_mul, mul_zero, zero_mul, neg_zero, exp_zero]
  rw [← exp_add, show 1 / θ * μ + -(1 / θ * E) = -((E - μ) / θ) by ring, exp_neg, occupation]
  field_simp [(exp_pos ((E - μ) / θ)).ne', show 1 + exp ((E - μ) / θ) ≠ 0 by positivity,
    show exp ((E - μ) / θ) + 1 ≠ 0 by positivity]
  exact add_comm _ _

open ChemPaperLib.StatisticalMechanics.IdealGasAndEnsembles in
theorem modelAssumptions_bridge (M : ModelAssumptions) :
    0 < fermiEnergy M ∧ 0 < dos M (fermiEnergy M) ∧
    (∫ e in 0..fermiEnergy M, dos M e) = M.volume * M.density ∧
    Tendsto (temperature M) (𝓝[>] 0) (𝓝[>] 0) ∧
    (∀ᶠ t in 𝓝[>] 0, 0 < deriv (temperature M) t) ∧
    (∀ (T μ E : ℝ), 0 < T →
      grandW (1 / (M.kB * T)) μ 1 (fun n => (n.val : ℝ) * E) 1 = occupation (M.kB * T) μ E) := by
  refine ⟨fermi_pos M, mul_pos (prefactor_pos M) (sqrt_pos_of_pos (fermi_pos M)),
    (fermiEnergy_from_density M (fermi_pos M).le).mpr rfl, ?_,
    (temp_rate M).eventually (Ioi_mem_nhds (div_pos (fermi_pos M) M.kB_pos)), fun _ μ E _ => oneMode _ μ E⟩
  apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
  · unfold temperature
    simpa using ((mu_limit M).mul right_zero).div_const M.kB
  · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t) using
      div_pos (mul_pos (mu_pos M t) ht) M.kB_pos

end ChemPaperLib.MaterialsAndSolidState.SommerfeldGas
