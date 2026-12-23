import FormalChem.StatisticalMechanics.PlanckRadiation
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Tactic.NormNum.RealSqrt

/-!
# Bose–Einstein condensation in the three-dimensional ideal gas

We take the thermodynamic limit of a homogeneous, noninteracting gas with one
internal state. Energies are measured from the ground state. With quadratic
dispersion and dimensionless energy `x = E/(k T)`, the continuum density of
states gives the measure `(2/√π) √x dx / λ³`. The ground state is counted
separately. The formulas for `wavelength`, `excited` and `saturated_density`
apply at `0 < T`. The condensate fraction lies in `[0, 1)` throughout this
domain and vanishes at and above the critical temperature.

At finite volume we retain the continuum approximation for excited states
and add the geometric ground-state occupation divided by volume. For every
positive volume and temperature, number conservation determines a unique
fugacity in `(0, 1)`. Below the critical temperature these fugacities tend
to one as volume grows. The ground-state density and condensate fraction
limits then follow from continuity of the Bose series and number conservation.

Scope note: the saturation condition is `n λ³ = ζ(3/2)`. The factor
comes from the full Bose occupation at saturation. We prove it lies strictly
between two and three. Reference: Pathria and Beale, *Statistical Mechanics*,
3rd ed., chapter 7.
-/

namespace FormalChem.StatisticalMechanics.BoseEinsteinCondensation

noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology

private abbrev s : ℝ := 3 / 2
private def coeff (j : ℕ) : ℝ := 1 / ((j : ℝ) + 1) ^ s

private lemma coeff_pos (j : ℕ) : 0 < coeff j := by unfold coeff; positivity

private lemma coeff_sum : Summable coeff := by
  unfold coeff
  simpa using (summable_nat_add_iff 1).mpr
    (Real.summable_one_div_nat_rpow.mpr (by norm_num : 1 < s))

private lemma majorant {z : ℝ} (hz : z ∈ Icc 0 1) (j k : ℕ) :
    ‖z ^ k * coeff j‖ ≤ coeff j := by
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hz.1 _) (coeff_pos _).le)]
  exact mul_le_of_le_one_left (coeff_pos _).le (pow_le_one₀ hz.1 hz.2)

private lemma term_sum {z : ℝ} (hz : z ∈ Icc 0 1) (p : ℕ → ℕ) :
    Summable (fun j => z ^ p j * coeff j) :=
  coeff_sum.of_norm_bounded (fun j => majorant hz j (p j))

/-- Fugacity series for the polylogarithm of order three halves. -/
def bose (z : ℝ) : ℝ := ∑' j : ℕ, z ^ (j+1) * coeff j

theorem bose_hasSum {z : ℝ} (hz : z ∈ Icc 0 1) :
    HasSum (fun j : ℕ => z ^ (j+1) / ((j : ℝ)+1) ^ (3/2 : ℝ)) (bose z) := by
  simpa [bose, coeff, div_eq_mul_inv] using (term_sum hz (·+1)).hasSum

theorem bose_continuous : ContinuousOn bose (Icc 0 1) := by
  apply continuousOn_tsum (fun j => (continuous_id.pow (j+1)).continuousOn.mul continuousOn_const)
    coeff_sum
  exact fun j z hz => majorant hz j (j+1)

private lemma bose_diff {a b : ℝ} (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1) (hab : a ≤ b) :
    b - a ≤ bose b - bose a := by
  have tail (z : ℝ) (hz : z ∈ Icc 0 1) := (term_sum hz (·+1)).tsum_eq_zero_add
  rw [bose, bose, tail _ ha, tail _ hb]
  have ht := ((summable_nat_add_iff 1).mpr (term_sum ha (·+1))).tsum_le_tsum
    (fun j => mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha.1 hab _) (coeff_pos _).le)
    ((summable_nat_add_iff 1).mpr (term_sum hb (·+1)))
  simp [coeff] at ht ⊢
  linarith

theorem bose_strictMono : StrictMonoOn bose (Icc 0 1) :=
  fun _ ha _ hb h => by linarith [bose_diff ha hb h.le]

theorem bose_zero : bose 0 = 0 := by simp [bose]

/-- Saturation value, given by the convergent real Dirichlet series. -/
def zetaThreeHalves : ℝ := bose 1

theorem saturation_zeta : (zetaThreeHalves : ℂ) = riemannZeta (3/2) := by
  rw [zetaThreeHalves, (bose_hasSum (right_mem_Icc.mpr zero_le_one)).tsum_eq.symm,
    Complex.ofReal_tsum, zeta_eq_tsum_one_div_nat_add_one_cpow (by norm_num)]
  apply tsum_congr
  intro j
  simp [Complex.ofReal_div, Complex.ofReal_cpow (by positivity : 0 ≤ (j : ℝ) + 1)]

theorem bose_le_saturation {z : ℝ} (hz : z ∈ Icc 0 1) : bose z ≤ zetaThreeHalves :=
  bose_strictMono.monotoneOn hz ⟨zero_le_one, le_rfl⟩ hz.2

/-- The dimensionless three-dimensional excited-state integrand. -/
def kernel (z x : ℝ) : ℝ := √x / (z⁻¹ * exp x - 1)

private def mode (z : ℝ) (j : ℕ) (x : ℝ) :=
  z ^ (j+1) * (√x * exp (-(((j : ℝ)+1) * x)))

private lemma mode_series {z x : ℝ} (hz : z ∈ Ioc 0 1) (hx : 0 < x) :
    ∑' j, mode z j x = kernel z x := by
  have h (j : ℕ) : mode z j x = √x * exp (-(((j : ℝ)+1) * (x - log z))) := by
    rw [mode, show -(((j : ℝ)+1) * (x-log z)) =
      ((j+1 : ℕ) : ℝ) * log z + -(((j : ℝ)+1) * x) by push_cast; ring,
      exp_add, exp_nat_mul, exp_log hz.1]
    ring
  simp_rw [h, tsum_mul_left, PlanckRadiation.bose_kernel_series
    (sub_pos.mpr ((log_nonpos hz.1.le hz.2).trans_lt hx)), exp_sub, exp_log hz.1]
  simp [kernel, div_eq_mul_inv, mul_comm]

private lemma mode_integral {z : ℝ} (j : ℕ) :
    ∫ x in Ioi 0, mode z j x = (√π / 2) * (z ^ (j+1) * coeff j) := by
  have hg : Gamma s = √π / 2 := by
    rw [show s = 1/2 + 1 by norm_num, Gamma_add_one (by norm_num), Gamma_one_half_eq]
    ring
  have hi := integral_rpow_mul_exp_neg_mul_Ioi (a := s) (by norm_num)
    (show 0 < (j : ℝ)+1 by positivity)
  rw [show s-1 = 1/2 by norm_num, hg, div_rpow (by norm_num) (by positivity),
    one_rpow] at hi
  simp_rw [← sqrt_eq_rpow] at hi
  simp only [mode, integral_const_mul, hi, coeff]
  ring

private lemma integrated_series {z : ℝ} (hz : z ∈ Ioc 0 1) :
    ∫ x in Ioi 0, kernel z x = (√π / 2) * bose z := by
  have hm (j : ℕ) : IntegrableOn (mode z j) (Ioi 0) :=
    .of_integral_ne_zero (by rw [mode_integral]; positivity [coeff_pos j, hz.1, pi_pos])
  have hn (j : ℕ) : ∫ x in Ioi 0, ‖mode z j x‖ = ∫ x in Ioi 0, mode z j x := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x _
    unfold mode
    exact Real.norm_of_nonneg (by positivity [hz.1])
  have hs : Summable (fun j => ∫ x in Ioi 0, ‖mode z j x‖) := by
    simp_rw [hn, mode_integral]
    exact (term_sum ⟨hz.1.le, hz.2⟩ (·+1)).mul_left _
  calc
    _ = ∫ x in Ioi (0 : ℝ), ∑' j, mode z j x :=
      setIntegral_congr_fun measurableSet_Ioi (fun _ hx => (mode_series hz hx).symm)
    _ = _ := by rw [← integral_tsum_of_summable_integral_norm hm hs]; simp_rw [mode_integral,
                  tsum_mul_left, bose]

theorem kernel_integrable {z : ℝ} (hz : z ∈ Ioc 0 1) : IntegrableOn (kernel z) (Ioi 0) := by
  have h := bose_strictMono (left_mem_Icc.mpr zero_le_one) ⟨hz.1.le, hz.2⟩ hz.1
  rw [bose_zero] at h
  exact .of_integral_ne_zero (by rw [integrated_series hz]; positivity [pi_pos])

theorem bose_integral {z : ℝ} (hz : z ∈ Ioc 0 1) :
    (2 / √π) * (∫ x in Ioi 0, kernel z x) = bose z := by
  rw [integrated_series hz]
  field_simp [ne_of_gt (sqrt_pos.2 pi_pos)]

/-- Compare the two tails starting at four and five with the integral from four. -/
theorem zeta_bounds : 2 < zetaThreeHalves ∧ zetaThreeHalves < 3 := by
  let f (x : ℝ) := x ^ (-s)
  have hs : Summable (fun j : ℕ => f j) := by
    simp_rw [f, rpow_neg (Nat.cast_nonneg _), ← one_div]
    exact summable_one_div_nat_rpow.mpr (by norm_num)
  have ha : AntitoneOn f (Ici (4 : ℝ)) := fun a ha _ _ hab =>
    rpow_le_rpow_of_nonpos (lt_of_lt_of_le (by norm_num) ha) hab (by norm_num)
  have hp (t : ℝ) (ht : t ∈ Ioi (4 : ℝ)) : 0 ≤ f t :=
    rpow_nonneg (le_trans (by norm_num : (0 : ℝ) ≤ 4) (mem_Ioi.mp ht).le) _
  have lo := ha.integral_le_tsum_comp_add 4 hs hp
  have hi := ha.tsum_comp_add_le_integral 4 (integrableOn_Ioi_rpow_of_lt (by norm_num)
    (by norm_num)) hp
  have hfour : ∫ x in Ioi (4 : ℝ), f x = 1 := by
    rw [integral_Ioi_rpow_of_lt (by norm_num) (by norm_num)]
    norm_num [s, show -(3 / 2 : ℝ) + 1 = -(1/2) by norm_num, rpow_neg,
      ← sqrt_eq_rpow]
  have z : zetaThreeHalves = ∑' j : ℕ, f (j+1 : ℕ) := by
    unfold zetaThreeHalves bose
    apply tsum_congr
    intro j
    simp [coeff, f, rpow_neg (by positivity : 0 ≤ (j : ℝ)+1)]
  have hsplit := ((summable_nat_add_iff 1).mpr hs).sum_add_tsum_nat_add
  have lower := hsplit 3
  have upper := hsplit 4
  change ∑ j ∈ Finset.range 3, f (j+1 : ℕ) + _ = _ at lower
  change ∑ j ∈ Finset.range 4, f (j+1 : ℕ) + _ = _ at upper
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    Nat.cast_one] at lower upper
  change f 1 + f 2 + f 3 + (∑' j : ℕ, f (j+4 : ℕ)) = _ at lower
  change f 1 + f 2 + f 3 + f 4 + (∑' j : ℕ, f (j+4+1 : ℕ)) = _ at upper
  rw [z]
  have f1 : f 1 = 1 := by simp [f]
  have f2 : 0 < f 2 := rpow_pos_of_pos (by norm_num) _
  have f3 : 0 < f 3 := rpow_pos_of_pos (by norm_num) _
  have bound (x : ℝ) (hx : 1 ≤ x) : f x ≤ 1/x := by
    change x ^ (-s) ≤ 1/x
    rw [one_div, ← rpow_neg_one]
    apply rpow_le_rpow_of_exponent_le hx
    norm_num
  have f4 : f 4 < 1/6 := by
    change (4 : ℝ) ^ (-s) < 1/6
    rw [show -s = -(1/2) + (-1) by norm_num, rpow_add (by norm_num),
      rpow_neg (by norm_num), ← sqrt_eq_rpow, rpow_neg_one]
    norm_num
  norm_cast at lo hi
  rw [hfour] at lo hi
  constructor
  · linarith only [lower, lo, f1, f2, f3]
  · rw [← upper, f1]
    calc
      _ < 1 + 1/2 + 1/3 + 1/6 + (1 : ℝ) :=
        add_lt_add_of_lt_of_le (add_lt_add_of_le_of_lt
          (add_le_add (add_le_add_right (bound 2 (by norm_num)) 1) (bound 3 (by norm_num))) f4) hi
      _ = 3 := by norm_num

/-- Parameters for a gas of spinless bosons at fixed positive number density. -/
structure Gas where
  hbar : ℝ
  mass : ℝ
  k : ℝ
  density : ℝ
  hbar_pos : 0 < hbar
  mass_pos : 0 < mass
  k_pos : 0 < k
  density_pos : 0 < density

namespace Gas
variable (G : Gas)

/-- Constant in the squared wavelength law `λ² = scale / T`. -/
def scale := 2 * π * G.hbar ^ 2 / (G.mass * G.k)

private lemma scale_pos : 0 < G.scale := by
  unfold scale
  positivity [G.hbar_pos, G.mass_pos, G.k_pos, pi_pos]

/-- Thermal de Broglie wavelength. The Planck constant is `2 π ℏ`. -/
def wavelength (T : ℝ) := √(G.scale / T)

theorem wavelength_formula {T : ℝ} (hT : 0 < T) :
    G.wavelength T = (2 * π * G.hbar) / √(2 * π * G.mass * G.k * T) := by
  have hd : 0 < 2 * π * G.mass * G.k * T := by positivity [G.mass_pos, G.k_pos, pi_pos]
  have he : G.scale / T = (2 * π * G.hbar)^2 / (2 * π * G.mass * G.k * T) := by
    unfold scale
    field_simp
  rw [wavelength, he, sqrt_div (sq_nonneg _), sqrt_sq (by positivity [G.hbar_pos, pi_pos])]

private lemma cube {T : ℝ} (hT : 0 < T) :
    G.wavelength T ^ 3 = (G.scale / T) ^ s := by
  rw [wavelength, sqrt_eq_rpow, ← rpow_mul_natCast (div_pos G.scale_pos hT).le]
  norm_num [s]

private lemma volume_pos {T : ℝ} (hT : 0 < T) : 0 < G.wavelength T ^ 3 := by
  rw [G.cube hT]
  exact rpow_pos_of_pos (div_pos G.scale_pos hT) _

/-- Number density of particles in the continuum of excited states. -/
def excited (T z : ℝ) :=
  ((2 / √π) * ∫ x in Ioi 0, kernel z x) / G.wavelength T ^ 3

theorem excited_series {z : ℝ} (T : ℝ) (hT : 0 < T) (hz : z ∈ Ioc 0 1) :
    G.excited T z = bose z / G.wavelength T ^ 3 := by
  rw [excited, div_left_inj₀ (G.volume_pos hT).ne', bose_integral hz]

theorem saturated_density (T : ℝ) (hT : 0 < T) :
    G.excited T 1 = zetaThreeHalves / G.wavelength T ^ 3 :=
  G.excited_series T hT ⟨zero_lt_one, le_rfl⟩

theorem saturated_density_scaling {T : ℝ} (hT : 0 < T) :
    G.excited T 1 = (zetaThreeHalves / G.scale ^ (3/2 : ℝ)) * T ^ (3/2 : ℝ) := by
  rw [G.saturated_density T hT, G.cube hT, div_rpow G.scale_pos.le hT.le]
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  ring

/-- Critical temperature at fixed number density. -/
def critical := G.scale * (G.density / zetaThreeHalves) ^ (2/3 : ℝ)

private lemma zeta_pos : 0 < zetaThreeHalves := lt_trans (by norm_num) zeta_bounds.1

theorem critical_pos : 0 < G.critical :=
  mul_pos G.scale_pos (rpow_pos_of_pos (div_pos G.density_pos zeta_pos) _)

theorem critical_formula :
    G.k * G.critical = (2 * π * G.hbar ^ 2 / G.mass) *
      (G.density / zetaThreeHalves) ^ (2/3 : ℝ) := by
  unfold critical scale
  field_simp [G.k_pos.ne']

private lemma critical_power :
    G.critical ^ s = G.scale ^ s * (G.density / zetaThreeHalves) := by
  rw [critical, mul_rpow G.scale_pos.le (by positivity [G.density_pos, zeta_pos]),
    ← rpow_mul (div_pos G.density_pos zeta_pos).le, show (2/3 : ℝ) * s = 1 by norm_num, rpow_one]

private lemma relative_density {T : ℝ} (hT : 0 < T) :
    G.excited T 1 / G.density = (T / G.critical) ^ s := by
  rw [G.saturated_density_scaling hT, div_rpow hT.le G.critical_pos.le, G.critical_power]
  field_simp [G.density_pos.ne', zeta_pos.ne', (rpow_pos_of_pos G.scale_pos s).ne']

theorem critical_characterization {T : ℝ} (hT : 0 < T) :
    G.density * G.wavelength T ^ 3 = zetaThreeHalves ↔ T = G.critical := by
  have hw := G.volume_pos hT
  have hr := G.relative_density hT
  rw [G.saturated_density T hT] at hr
  constructor
  · intro h
    rw [← h] at hr
    rw [mul_div_cancel_right₀ _ hw.ne', div_self G.density_pos.ne'] at hr
    have he : (T / G.critical) ^ s = (1 : ℝ) ^ s := by
      rw [one_rpow]
      exact hr.symm
    exact (div_eq_one_iff_eq G.critical_pos.ne').mp
      ((rpow_left_inj (div_pos hT G.critical_pos).le zero_le_one (by norm_num : s ≠ 0)).mp he)
  · rintro rfl
    rw [div_self G.critical_pos.ne', one_rpow, div_eq_one_iff_eq G.density_pos.ne',
      div_eq_iff hw.ne'] at hr
    exact hr.symm

theorem critical_existsUnique :
    ∃! T : ℝ, 0 < T ∧ G.density * G.wavelength T ^ 3 = zetaThreeHalves :=
  ⟨G.critical, ⟨G.critical_pos, (G.critical_characterization G.critical_pos).2 rfl⟩,
    fun _ h => (G.critical_characterization h.1).1 h.2⟩

private lemma normal_load {T : ℝ} (hT : G.critical < T) :
    G.density * G.wavelength T ^ 3 ∈ Ioo 0 zetaThreeHalves := by
  have ht := G.critical_pos.trans hT
  have h := G.relative_density ht
  have hr : 1 < (T/G.critical)^s := one_lt_rpow ((one_lt_div G.critical_pos).mpr hT) (by norm_num)
  rw [← h, one_lt_div G.density_pos, G.saturated_density T ht,
    lt_div_iff₀ (G.volume_pos ht)] at hr
  exact ⟨mul_pos G.density_pos (G.volume_pos ht), hr⟩

theorem normal_existsUnique {T : ℝ} (hT : G.critical < T) :
    ∃! z : ℝ, z ∈ Ioo 0 1 ∧ G.excited T z = G.density := by
  have ht := G.critical_pos.trans hT
  have hw := G.volume_pos ht
  have h := G.normal_load hT
  rw [← bose_zero] at h
  obtain ⟨z, hz, he⟩ := intermediate_value_Ioo zero_le_one bose_continuous h
  refine ⟨z, ⟨hz, ?_⟩, ?_⟩
  · rw [G.excited_series T ht ⟨hz.1, hz.2.le⟩, he, mul_div_cancel_right₀ _ hw.ne']
  · rintro w ⟨hw', hwe⟩
    rw [G.excited_series T ht ⟨hw'.1, hw'.2.le⟩, div_eq_iff hw.ne'] at hwe
    exact bose_strictMono.injOn ⟨hw'.1.le, hw'.2.le⟩ ⟨hz.1.le, hz.2.le⟩ (hwe.trans he.symm)

/-- Equilibrium fugacity, extended by saturation at and below the transition. -/
def fugacity (T : ℝ) : ℝ :=
  if h : G.critical < T then (G.normal_existsUnique h).exists.choose else 1

private lemma fugacity_spec {T : ℝ} (hT : G.critical < T) :
    G.fugacity T ∈ Ioo 0 1 ∧ bose (G.fugacity T) = G.density * G.wavelength T ^ 3 := by
  rw [fugacity, dite_eq_left hT]
  have ht := G.critical_pos.trans hT
  obtain ⟨hz, he⟩ := (G.normal_existsUnique hT).exists.choose_spec
  rw [G.excited_series T ht ⟨hz.1, hz.2.le⟩, div_eq_iff (G.volume_pos ht).ne'] at he
  exact ⟨hz, he⟩

/-- Inverse of the fugacity relation with zero ground-state energy. -/
def chemicalPotential (T : ℝ) := G.k * T * log (G.fugacity T)

theorem normal_chemicalPotential {T : ℝ} (hT : G.critical < T) :
    G.chemicalPotential T < 0 ∧ exp (G.chemicalPotential T / (G.k*T)) = G.fugacity T := by
  have hz := (G.fugacity_spec hT).1
  have hk := mul_pos G.k_pos (G.critical_pos.trans hT)
  unfold chemicalPotential
  exact ⟨mul_neg_of_pos_of_neg hk (log_neg hz.1 hz.2),
    by rw [mul_comm (G.k*T), mul_div_cancel_right₀ _ hk.ne', exp_log hz.1]⟩

private lemma load_at_critical :
    Tendsto (fun T => G.density * G.wavelength T ^ 3) (𝓝[>] G.critical) (𝓝 zetaThreeHalves) := by
  rw [← (G.critical_characterization G.critical_pos).2 rfl]
  apply ContinuousAt.continuousWithinAt
  unfold wavelength
  fun_prop (disch := exact G.critical_pos.ne')

theorem fugacity_at_critical : Tendsto G.fugacity (𝓝[>] G.critical) (𝓝 1) := by
  have lower := (tendsto_const_nhds (x := (1 : ℝ) - zetaThreeHalves)).add G.load_at_critical
  rw [sub_add_cancel] at lower
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lower tendsto_const_nhds
  · filter_upwards [self_mem_nhdsWithin] with T hT
    obtain ⟨hz, he⟩ := G.fugacity_spec hT
    have hd := bose_diff ⟨hz.1.le, hz.2.le⟩ (right_mem_Icc.mpr zero_le_one) hz.2.le
    change 1 - G.fugacity T ≤ zetaThreeHalves - _ at hd
    rw [he] at hd
    linarith
  · filter_upwards [self_mem_nhdsWithin] with T hT using (G.fugacity_spec hT).1.2.le

theorem chemicalPotential_at_critical :
    Tendsto G.chemicalPotential (𝓝[>] G.critical) (𝓝[<] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have hl := G.fugacity_at_critical.log (by norm_num)
    rw [log_one] at hl
    change Tendsto (fun T => G.k * T * log (G.fugacity T)) _ _
    rw [← mul_zero (G.k * G.critical)]
    exact (((tendsto_const_nhds (x := G.k)).mul (tendsto_id.mono_left (nhdsWithin_le_nhds (a := G.critical)
        (s := Ioi G.critical)))).mul hl)
  · filter_upwards [self_mem_nhdsWithin] with T hT using (G.normal_chemicalPotential hT).1

theorem load_high :
    Tendsto (fun T => G.density * G.wavelength T ^ 3) atTop (𝓝 0) := by
  have h : Tendsto (fun T : ℝ => G.scale / T) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  simpa [wavelength] using (tendsto_const_nhds (x := G.density)).mul (h.sqrt.pow 3)

theorem fugacity_high : Tendsto G.fugacity atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds G.load_high
  · filter_upwards [eventually_gt_atTop G.critical] with T hT using (G.fugacity_spec hT).1.1.le
  · filter_upwards [eventually_gt_atTop G.critical] with T hT
    obtain ⟨hz, he⟩ := G.fugacity_spec hT
    simpa [bose_zero, he] using bose_diff (left_mem_Icc.mpr zero_le_one) ⟨hz.1.le, hz.2.le⟩ hz.1.le

theorem boltzmann_limit :
    Tendsto (fun T => G.fugacity T / (G.density * G.wavelength T ^ 3)) atTop (𝓝 1) := by
  let H (z : ℝ) := ∑' j : ℕ, z ^ j * coeff j
  have hc : ContinuousOn H (Icc 0 1) :=
    continuousOn_tsum (fun j => (continuous_id.pow j).continuousOn.mul continuousOn_const)
      coeff_sum (fun j _ hz => majorant hz j j)
  have hz : Tendsto G.fugacity atTop (𝓝[Icc 0 1] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨G.fugacity_high, by
      filter_upwards [eventually_gt_atTop G.critical] with T hT
      exact Ioo_subset_Icc_self (G.fugacity_spec hT).1⟩
  have hzero : H 0 = 1 := by
    rw [show H 0 = _ from (term_sum (left_mem_Icc.mpr zero_le_one) id).tsum_eq_zero_add]
    simp [coeff]
  have hh := (hc 0 (left_mem_Icc.mpr zero_le_one)).tendsto.comp hz
  rw [hzero] at hh
  have hi := hh.inv₀ (by norm_num)
  rw [inv_one] at hi
  refine hi.congr' ?_
  filter_upwards [eventually_gt_atTop G.critical] with T hT
  obtain ⟨hpos, he⟩ := G.fugacity_spec hT
  have hf (z : ℝ) : bose z = z * H z := by
    simp only [bose, H, ← tsum_mul_left, pow_succ']
    apply tsum_congr
    intro j
    ring
  rw [← he, hf]
  dsimp only [Function.comp_apply, Pi.inv_apply]
  field_simp [hpos.1.ne']

theorem condensed_capacity {T z : ℝ} (ht : 0 < T) (hT : T < G.critical) (hz : z ∈ Ioc 0 1) :
    G.excited T z ≤ G.excited T 1 ∧ G.excited T 1 < G.density := by
  constructor
  · rw [G.excited_series T ht hz, G.saturated_density T ht]
    exact div_le_div_of_nonneg_right (bose_le_saturation ⟨hz.1.le, hz.2⟩) (G.volume_pos ht).le
  · have hr := rpow_lt_one (div_pos ht G.critical_pos).le ((div_lt_one G.critical_pos).mpr hT)
      (by norm_num : 0 < s)
    rwa [← G.relative_density ht, div_lt_one G.density_pos] at hr

/-- The geometric mean ground-state occupation at finite fugacity, obtained
from the upstream single-mode canonical expectation with gap `-log z`. -/
theorem ground_occupation {z : ℝ} (hz : z ∈ Ioo 0 1) :
    PlanckRadiation.occupation 1 1 (-log z) = z / (1-z) := by
  rw [PlanckRadiation.occupation_eq zero_lt_one zero_lt_one (neg_pos.mpr (log_neg hz.1 hz.2))]
  simp only [one_mul, exp_neg, exp_log hz.1]
  rw [show z⁻¹ - 1 = (1-z)/z by field_simp [hz.1.ne']]
  simp [div_eq_mul_inv, mul_comm]

/-- The ground state of a single mode has mean occupation `z/(1-z)`.
A macroscopic positive remainder forces limiting fugacity one. -/
theorem condensed_pinning {T μ n0 : ℝ} (ht : 0 < T) (hT : T < G.critical) (hμ : μ ≤ 0)
    (zV : ℝ → ℝ) (hzV : Tendsto zV atTop (𝓝 (exp (μ/(G.k*T)))))
    (hn0 : Tendsto (fun V => (zV V / (1-zV V)) / V) atTop (𝓝 n0))
    (hcount : n0 + G.excited T (exp (μ/(G.k*T))) = G.density) : μ = 0 := by
  by_contra hne
  have hneg := lt_of_le_of_ne hμ hne
  have hz := exp_lt_one_iff.mpr (div_neg_of_neg_of_pos hneg (mul_pos G.k_pos ht))
  have hzero := (hzV.div (tendsto_const_nhds.sub hzV) (sub_pos.mpr hz).ne').div_atTop tendsto_id
  have he : n0 = 0 := tendsto_nhds_unique hn0 hzero
  have hc := (G.condensed_capacity ht hT ⟨exp_pos _, hz.le⟩)
  linarith

/-- Fraction of particles left in the ground state after filling the continuum. -/
def condensateFraction (T : ℝ) := max 0 ((G.density - G.excited T 1) / G.density)

private lemma relative_deficit {T : ℝ} (hT : 0 < T) :
    (G.density - G.excited T 1) / G.density = 1 - (T / G.critical) ^ s := by
  rw [sub_div, div_self G.density_pos.ne', G.relative_density hT]

theorem condensate_fraction {T : ℝ} (hT : 0 < T) (hTc : T ≤ G.critical) :
    G.condensateFraction T = 1 - (T / G.critical) ^ (3 / 2 : ℝ) := by
  rw [condensateFraction, G.relative_deficit hT]
  exact max_eq_right (sub_nonneg.mpr (rpow_le_one (div_pos hT G.critical_pos).le
    ((div_le_one G.critical_pos).mpr hTc) (by norm_num)))

theorem condensate_vanishes_above_critical {T : ℝ} (hT : G.critical ≤ T) :
    G.condensateFraction T = 0 := by
  rw [condensateFraction, G.relative_deficit (G.critical_pos.trans_le hT)]
  exact max_eq_left (sub_nonpos.mpr (one_le_rpow ((one_le_div G.critical_pos).mpr hT)
    (by norm_num)))

theorem condensate_mem_unitInterval {T : ℝ} (hT : 0 < T) :
    G.condensateFraction T ∈ Ico 0 1 := by
  rw [condensateFraction, G.relative_deficit hT]
  exact ⟨le_max_left .., max_lt zero_lt_one
    (sub_lt_self _ (rpow_pos_of_pos (div_pos hT G.critical_pos) _))⟩

theorem equilibrium_condensate_fraction {T μ n0 : ℝ} (ht : 0 < T) (hT : T < G.critical)
    (hμ : μ ≤ 0) (zV : ℝ → ℝ) (hzV : Tendsto zV atTop (𝓝 (exp (μ/(G.k*T)))))
    (hn0 : Tendsto (fun V => (zV V / (1-zV V)) / V) atTop (𝓝 n0))
    (hcount : n0 + G.excited T (exp (μ/(G.k*T))) = G.density) :
    n0 / G.density = 1 - (T/G.critical) ^ (3/2 : ℝ) := by
  rw [G.condensed_pinning ht hT hμ zV hzV hn0 hcount, zero_div, exp_zero] at hcount
  rw [← G.relative_deficit ht, ← hcount, add_sub_cancel_right]

theorem condensate_positive {T : ℝ} (ht : 0 < T) (hT : T < G.critical) :
    0 < G.condensateFraction T :=
  lt_max_of_lt_right (div_pos
    (sub_pos.mpr (G.condensed_capacity ht hT ⟨zero_lt_one, le_rfl⟩).2) G.density_pos)

/-- Number density at `V > 0`, `T > 0` and `0 < z < 1`, with an explicit
ground state and the continuum approximation for excited states. -/
def finiteVolumeDensity (V T z : ℝ) : ℝ :=
  (z / (1 - z)) / V + G.excited T z

private lemma finiteVolumeDensity_strictMono {V T : ℝ} (hV : 0 < V) (hT : 0 < T) :
    StrictMonoOn (G.finiteVolumeDensity V T) (Ioo 0 1) := by
  intro a ha b hb hab
  rw [finiteVolumeDensity, finiteVolumeDensity, G.excited_series T hT ⟨ha.1, ha.2.le⟩,
    G.excited_series T hT ⟨hb.1, hb.2.le⟩]
  apply add_lt_add
  · rw [div_lt_div_iff_of_pos_right hV, div_lt_div_iff₀ (sub_pos.mpr ha.2) (sub_pos.mpr hb.2)]
    linarith
  · exact (div_lt_div_iff_of_pos_right (G.volume_pos hT)).mpr
      (bose_strictMono (Ioo_subset_Icc_self ha) (Ioo_subset_Icc_self hb) hab)

/-- Number conservation determines the finite-volume fugacity uniquely. -/
theorem finiteVolume_fugacity_existsUnique {V T : ℝ} (hV : 0 < V) (hT : 0 < T) :
    ∃! z : ℝ, z ∈ Ioo 0 1 ∧ G.finiteVolumeDensity V T z = G.density := by
  -- Multiply the density difference by 1 - z to extend it continuously to both endpoints.
  let F (z : ℝ) := z / V - (G.density - bose z / G.wavelength T ^ 3) * (1 - z)
  have hc : ContinuousOn F (Icc 0 1) :=
    (continuousOn_id.div_const V).sub ((continuousOn_const.sub
      (bose_continuous.div_const _)).mul (continuousOn_const.sub continuousOn_id))
  have hsign : 0 ∈ Ioo (F 0) (F 1) := by
    simp [F, bose_zero, G.density_pos, hV]
  obtain ⟨z, hz, he⟩ := intermediate_value_Ioo zero_le_one hc hsign
  have hsol : G.finiteVolumeDensity V T z = G.density := by
    rw [finiteVolumeDensity, G.excited_series T hT ⟨hz.1, hz.2.le⟩, ← eq_sub_iff_add_eq,
      div_right_comm, div_eq_iff (sub_pos.mpr hz.2).ne']
    exact sub_eq_zero.mp he
  exact ⟨z, ⟨hz, hsol⟩, fun _ hw =>
    (G.finiteVolumeDensity_strictMono hV hT).injOn hw.1 hz (hw.2.trans hsol.symm)⟩

/-- Below the transition, finite-volume number conservation forces fugacity
to one and fixes the limiting ground-state density and fraction. -/
theorem finiteVolume_condensed_limit {T : ℝ} (ht : 0 < T) (hT : T < G.critical)
    {zV : ℝ → ℝ} (hz : ∀ V > 0, zV V ∈ Ioo 0 1 ∧ G.finiteVolumeDensity V T (zV V) = G.density) :
    Tendsto zV atTop (𝓝 1) ∧
    Tendsto (fun V => (zV V / (1 - zV V)) / V) atTop (𝓝 (G.density - G.excited T 1)) ∧
    Tendsto (fun V => ((zV V / (1 - zV V)) / V) / G.density) atTop
      (𝓝 (1 - (T / G.critical) ^ (3 / 2 : ℝ))) := by
  have hpos := eventually_gt_atTop (0 : ℝ)
  have hpin : Tendsto zV atTop (𝓝 1) := by
    apply tendsto_order.mpr
    constructor
    · intro a ha
      obtain ⟨b, hb, hb1⟩ := exists_between (max_lt zero_lt_one ha)
      obtain ⟨hb0, hab⟩ := max_lt_iff.mp hb
      have hlim : Tendsto (fun V => G.finiteVolumeDensity V T b) atTop (𝓝 (G.excited T b)) := by
        simpa only [finiteVolumeDensity, id_eq, zero_add] using
          ((tendsto_const_nhds (x := b / (1 - b))).div_atTop tendsto_id).add
            (tendsto_const_nhds (x := G.excited T b))
      obtain ⟨hle, hlt⟩ := G.condensed_capacity ht hT ⟨hb0, hb1.le⟩
      filter_upwards [hpos, hlim.eventually (gt_mem_nhds (hle.trans_lt hlt))] with V hV hbelow
      obtain ⟨hzV, he⟩ := hz V hV
      apply hab.trans
      rw [← (G.finiteVolumeDensity_strictMono hV ht).lt_iff_lt ⟨hb0, hb1⟩ hzV, he]
      exact hbelow
    · intro a ha
      filter_upwards [hpos] with V hV using (hz V hV).1.2.trans ha
  have hw : Tendsto zV atTop (𝓝[Icc 0 1] 1) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hpin, ?_⟩
    filter_upwards [hpos] with V hV using Ioo_subset_Icc_self (hz V hV).1
  have hexc : Tendsto (fun V => G.excited T (zV V)) atTop (𝓝 (G.excited T 1)) := by
    rw [G.excited_series T ht ⟨zero_lt_one, le_rfl⟩]
    refine (((bose_continuous 1 (right_mem_Icc.mpr zero_le_one)).tendsto.comp hw).div_const
      (G.wavelength T ^ 3)).congr' ?_
    filter_upwards [hpos] with V hV
    exact (G.excited_series T ht (Ioo_subset_Ioc_self (hz V hV).1)).symm
  have hground : Tendsto (fun V => (zV V / (1 - zV V)) / V) atTop
      (𝓝 (G.density - G.excited T 1)) := by
    refine (tendsto_const_nhds.sub hexc).congr' ?_
    filter_upwards [hpos] with V hV
    exact (eq_sub_iff_add_eq.mpr (hz V hV).2).symm
  refine ⟨hpin, hground, ?_⟩
  rw [← G.relative_deficit ht]
  exact hground.div_const _

/-- The equilibrium fugacity is unique on positive volumes. Its values at
nonpositive volumes are immaterial to the thermodynamic limit. -/
theorem thermodynamic_limit_condensation {T : ℝ} (ht : 0 < T) (hT : T < G.critical) :
    ∃ zV : ℝ → ℝ,
      (∀ V > 0, zV V ∈ Ioo 0 1 ∧ G.finiteVolumeDensity V T (zV V) = G.density) ∧
      (∀ w : ℝ → ℝ, (∀ V > 0, w V ∈ Ioo 0 1 ∧ G.finiteVolumeDensity V T (w V) = G.density) →
        EqOn w zV (Ioi 0)) ∧
      Tendsto zV atTop (𝓝 1) ∧
      Tendsto (fun V => (zV V / (1 - zV V)) / V) atTop (𝓝 (G.density - G.excited T 1)) ∧
      Tendsto (fun V => ((zV V / (1 - zV V)) / V) / G.density) atTop
        (𝓝 (1 - (T / G.critical) ^ (3 / 2 : ℝ))) := by
  let zV (V : ℝ) := if hV : 0 < V then (G.finiteVolume_fugacity_existsUnique hV ht).exists.choose
    else 0
  have hz : ∀ V > 0, zV V ∈ Ioo 0 1 ∧ G.finiteVolumeDensity V T (zV V) = G.density := by
    intro V hV
    simp only [zV, dite_eq_left hV]
    exact (G.finiteVolume_fugacity_existsUnique hV ht).exists.choose_spec
  refine ⟨zV, hz, ?_, G.finiteVolume_condensed_limit ht hT hz⟩
  intro w hw V hV
  exact (G.finiteVolume_fugacity_existsUnique hV ht).unique (hw V hV) (hz V hV)

/-- A condensed state obtained from the finite-volume equilibrium solutions. -/
theorem condensed_state_exists {T : ℝ} (ht : 0 < T) (hT : T < G.critical) :
    ∃ (n0 : ℝ) (zV : ℝ → ℝ), 0 < n0 ∧ n0 + G.excited T 1 = G.density ∧
      (∀ V > 0, zV V ∈ Ioo 0 1) ∧ Tendsto zV atTop (𝓝 1) ∧
      Tendsto (fun V => (zV V / (1 - zV V)) / V) atTop (𝓝 n0) := by
  obtain ⟨zV, hz, _, hpin, hground, _⟩ := G.thermodynamic_limit_condensation ht hT
  exact ⟨G.density - G.excited T 1, zV,
    sub_pos.mpr (G.condensed_capacity ht hT ⟨zero_lt_one, le_rfl⟩).2, sub_add_cancel ..,
    fun V hV => (hz V hV).1, hpin, hground⟩

theorem condensate_decreasing : StrictAntiOn G.condensateFraction (Ioo 0 G.critical) := by
  intro a ha b hb hab
  rw [G.condensate_fraction ha.1 ha.2.le, G.condensate_fraction hb.1 hb.2.le]
  exact sub_lt_sub_left (rpow_lt_rpow (div_pos ha.1 G.critical_pos).le
    ((div_lt_div_iff_of_pos_right G.critical_pos).mpr hab) (by norm_num)) _

private lemma fraction_limit (a : ℝ) :
    Tendsto (fun T : ℝ => 1 - (T/G.critical)^s) (𝓝 a) (𝓝 (1 - (a/G.critical)^s)) := by
  apply Continuous.tendsto
  fun_prop (disch := norm_num [s])

theorem condensate_at_zero : Tendsto G.condensateFraction (𝓝[>] 0) (𝓝 1) := by
  have h := (G.fraction_limit 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  simp [zero_rpow (by norm_num : s ≠ 0)] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds G.critical_pos)] with T ht hT
  exact (G.condensate_fraction ht (le_of_lt hT)).symm

theorem condensate_at_critical : Tendsto G.condensateFraction (𝓝[<] G.critical) (𝓝 0) := by
  have h := (G.fraction_limit G.critical).mono_left (nhdsWithin_le_nhds (s := Iio G.critical))
  rw [div_self G.critical_pos.ne', one_rpow, sub_self] at h
  apply h.congr'
  filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds G.critical_pos),
    self_mem_nhdsWithin] with T ht hT
  exact (G.condensate_fraction ht (le_of_lt hT)).symm

end Gas
end
end FormalChem.StatisticalMechanics.BoseEinsteinCondensation
