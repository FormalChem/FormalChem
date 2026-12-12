import ChemPaperLib.StatisticalMechanics.PlanckRadiation
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.Normed.Group.FunctionSeries

/-!
# Bose–Einstein condensation in the three-dimensional ideal gas

We take the thermodynamic limit of a homogeneous, noninteracting gas with one
internal state. Energies are measured from the ground state. With quadratic
dispersion and dimensionless energy `x = E/(k T)`, the continuum density of
states gives the measure `(2/√π) √x dx / λ³`. The ground state is counted
separately. The finite-volume ground-state occupation is geometric. Number conservation
and its large-volume limit determine the chemical potential below saturation.

Scope note: the saturation condition is `n λ³ = ζ(3/2)`. The factor
comes from the full Bose occupation at saturation. We prove it lies strictly
between two and three. Reference: Pathria and Beale, *Statistical Mechanics*,
3rd ed., chapter 7.
-/

namespace ChemPaperLib.StatisticalMechanics.BoseEinsteinCondensation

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

/-- Number density of particles in the continuum of excited states. -/
def excited (T z : ℝ) :=
  ((2 / √π) * ∫ x in Ioi 0, kernel z x) / G.wavelength T ^ 3

theorem excited_series {z : ℝ} (T : ℝ) (hz : z ∈ Ioc 0 1) :
    G.excited T z = bose z / G.wavelength T ^ 3 := by rw [excited, bose_integral hz]

theorem saturated_density (T : ℝ) :
    G.excited T 1 = zetaThreeHalves / G.wavelength T ^ 3 :=
  G.excited_series T ⟨zero_lt_one, le_rfl⟩

theorem saturated_density_scaling {T : ℝ} (hT : 0 < T) :
    G.excited T 1 = (zetaThreeHalves / G.scale ^ (3/2 : ℝ)) * T ^ (3/2 : ℝ) := by
  rw [G.saturated_density, G.cube hT, div_rpow G.scale_pos.le hT.le]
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
  have hw : 0 < G.wavelength T ^ 3 := by rw [G.cube hT]; positivity [G.scale_pos]
  have hr := G.relative_density hT
  rw [G.saturated_density] at hr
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

private lemma volume_pos {T : ℝ} (hT : 0 < T) : 0 < G.wavelength T ^ 3 := by
  rw [G.cube hT]
  exact rpow_pos_of_pos (div_pos G.scale_pos hT) _

private lemma normal_load {T : ℝ} (hT : G.critical < T) :
    G.density * G.wavelength T ^ 3 ∈ Ioo 0 zetaThreeHalves := by
  have ht := G.critical_pos.trans hT
  have h := G.relative_density ht
  have hr : 1 < (T/G.critical)^s := one_lt_rpow ((one_lt_div G.critical_pos).mpr hT) (by norm_num)
  rw [← h, one_lt_div G.density_pos, G.saturated_density, lt_div_iff₀ (G.volume_pos ht)] at hr
  exact ⟨mul_pos G.density_pos (G.volume_pos ht), hr⟩

theorem normal_existsUnique {T : ℝ} (hT : G.critical < T) :
    ∃! z : ℝ, z ∈ Ioo 0 1 ∧ G.excited T z = G.density := by
  have hw := G.volume_pos (G.critical_pos.trans hT)
  have h := G.normal_load hT
  rw [← bose_zero] at h
  obtain ⟨z, hz, he⟩ := intermediate_value_Ioo zero_le_one bose_continuous h
  refine ⟨z, ⟨hz, ?_⟩, ?_⟩
  · rw [G.excited_series T ⟨hz.1, hz.2.le⟩, he, mul_div_cancel_right₀ _ hw.ne']
  · rintro w ⟨hw', hwe⟩
    rw [G.excited_series T ⟨hw'.1, hw'.2.le⟩, div_eq_iff hw.ne'] at hwe
    exact bose_strictMono.injOn ⟨hw'.1.le, hw'.2.le⟩ ⟨hz.1.le, hz.2.le⟩ (hwe.trans he.symm)

/-- Equilibrium fugacity, extended by saturation at and below the transition. -/
def fugacity (T : ℝ) : ℝ :=
  if h : G.critical < T then (G.normal_existsUnique h).exists.choose else 1

private lemma fugacity_spec {T : ℝ} (hT : G.critical < T) :
    G.fugacity T ∈ Ioo 0 1 ∧ bose (G.fugacity T) = G.density * G.wavelength T ^ 3 := by
  rw [fugacity, dite_eq_left hT]
  obtain ⟨hz, he⟩ := (G.normal_existsUnique hT).exists.choose_spec
  rw [G.excited_series T ⟨hz.1, hz.2.le⟩, div_eq_iff (G.volume_pos (G.critical_pos.trans hT)).ne'] at he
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
  · rw [G.excited_series T hz, G.saturated_density]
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

/-- Ground-state density as the remainder after filling the saturated continuum. -/
def condensateFraction (T : ℝ) := (G.density - G.excited T 1) / G.density

theorem condensate_fraction {T : ℝ} (hT : 0 < T) :
    G.condensateFraction T = 1 - (T/G.critical) ^ (3/2 : ℝ) := by
  rw [condensateFraction, sub_div, div_self G.density_pos.ne', G.relative_density hT]

theorem equilibrium_condensate_fraction {T μ n0 : ℝ} (ht : 0 < T) (hT : T < G.critical)
    (hμ : μ ≤ 0) (zV : ℝ → ℝ) (hzV : Tendsto zV atTop (𝓝 (exp (μ/(G.k*T)))))
    (hn0 : Tendsto (fun V => (zV V / (1-zV V)) / V) atTop (𝓝 n0))
    (hcount : n0 + G.excited T (exp (μ/(G.k*T))) = G.density) :
    n0 / G.density = 1 - (T/G.critical) ^ (3/2 : ℝ) := by
  rw [G.condensed_pinning ht hT hμ zV hzV hn0 hcount, zero_div, exp_zero] at hcount
  rw [← G.condensate_fraction ht, condensateFraction, ← hcount, add_sub_cancel_right]

theorem condensate_positive {T : ℝ} (ht : 0 < T) (hT : T < G.critical) :
    0 < G.condensateFraction T :=
  div_pos (sub_pos.mpr (G.condensed_capacity ht hT ⟨zero_lt_one, le_rfl⟩).2) G.density_pos

/-- Existence of a condensed thermodynamic state. For the density left after
saturation, choose finite-volume fugacities giving precisely that many
ground-state particles per unit volume. -/
theorem condensed_state_exists {T : ℝ} (ht : 0 < T) (hT : T < G.critical) :
    ∃ (n0 : ℝ) (zV : ℝ → ℝ), 0 < n0 ∧ n0 + G.excited T 1 = G.density ∧
      (∀ V > 0, zV V ∈ Ioo 0 1) ∧ Tendsto zV atTop (𝓝 1) ∧
      Tendsto (fun V => (zV V / (1 - zV V)) / V) atTop (𝓝 n0) := by
  let d := G.density - G.excited T 1
  have hd : 0 < d := sub_pos.mpr (G.condensed_capacity ht hT ⟨zero_lt_one, le_rfl⟩).2
  let z (V : ℝ) := 1 - 1 / (1 + d * V)
  refine ⟨d, z, hd, sub_add_cancel .., ?_, ?_, ?_⟩
  · intro V hV
    have h : 0 < d * V := mul_pos hd hV
    constructor
    · exact sub_pos.mpr ((div_lt_one (by linarith)).mpr (by linarith))
    · exact sub_lt_self _ (one_div_pos.mpr (by linarith))
  · have h := tendsto_id.const_mul_atTop hd
    have hden := tendsto_atTop_add_const_left atTop (1 : ℝ) h
    simpa [z] using (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hden)
  · apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with V hV
    have hden : 0 < 1 + d * V := by positivity
    simp only [z, sub_sub_cancel]
    field_simp [hden.ne', hV.ne']
    ring

theorem condensate_decreasing : StrictAntiOn G.condensateFraction (Ioo 0 G.critical) := by
  intro a ha b hb hab
  rw [G.condensate_fraction ha.1, G.condensate_fraction hb.1]
  exact sub_lt_sub_left (rpow_lt_rpow (div_pos ha.1 G.critical_pos).le
    ((div_lt_div_iff_of_pos_right G.critical_pos).mpr hab) (by norm_num)) _

private lemma fraction_limit (a : ℝ) :
    Tendsto (fun T : ℝ => 1 - (T/G.critical)^s) (𝓝 a) (𝓝 (1 - (a/G.critical)^s)) := by
  apply Continuous.tendsto
  fun_prop (disch := norm_num [s])

theorem condensate_at_zero : Tendsto G.condensateFraction (𝓝[>] 0) (𝓝 1) := by
  have h := (G.fraction_limit 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  simp [zero_rpow (by norm_num : s ≠ 0)] at h
  exact h.congr' (by filter_upwards [self_mem_nhdsWithin] with T hT using (G.condensate_fraction hT).symm)

theorem condensate_at_critical : Tendsto G.condensateFraction (𝓝[<] G.critical) (𝓝 0) := by
  have h := (G.fraction_limit G.critical).mono_left (nhdsWithin_le_nhds (s := Iio G.critical))
  rw [div_self G.critical_pos.ne', one_rpow, sub_self] at h
  apply h.congr'
  filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds G.critical_pos)] with T hT
  exact (G.condensate_fraction hT).symm

end Gas
end
end ChemPaperLib.StatisticalMechanics.BoseEinsteinCondensation
