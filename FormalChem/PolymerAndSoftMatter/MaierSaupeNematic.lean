module

public import Mathlib.Analysis.Calculus.Taylor
public import Chemlib.Foundations.Premises
public import Chemlib.StatisticalMechanics.CanonicalInterface
public import Chemlib.StatisticalMechanics.BoltzmannGibbs
public import Mathlib.Probability.Moments.MGFAnalytic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Maier-Saupe free energy

The uniform axis measure is uniform in u = |cos(theta)| on [0,1].
In thermal units x = U S / (k_B T), t = k_B T / U, the potential is
t x^2 / 2 - log Z(x). Positive U and positive thermal energy are required.
The finite canonical ensemble is recovered on finite angular grids.
The order equation reads (3/2) * (mean(u^2) - 1/3). At zero coupling
the physical free energy is identically zero, so the catalog transition
statement requires a strictly positive aligning interaction.

The cubic Taylor coefficient controls the slope of 2 log Z(x) / x^2
at zero. Maximizing this quotient constructs coexistence for the full
free energy. A moment recurrence excludes oblate global equilibria.

## MaierSaupeNematicModel

- **Premise structure**: `MaierSaupeNematicModel` supplies T, Boltzmann constant and coupling U.
- **Physical idealizations**: The mean field couples to the second Legendre polynomial.
- **Validity regime**: Positive U and absolute temperature, with a uniform axis measure.
- **Failure modes**: At zero coupling the physical potential loses its isolated minima.
- **Regime-independent results**: The axis partition is positive at every real field.

## Physical Scope
- Quantities use the units and types declared by this module.
- Positivity and regularity hypotheses mark its admissible regime.
- Equations follow the stated coordinates and constitutive conventions.
- Results cover the finite or asymptotic regime in their hypotheses.
- Behavior outside those hypotheses is not inferred by these results.
-/

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
namespace FormalChem.PolymerAndSoftMatter.MaierSaupeNematic

/-- Second Legendre polynomial of the orientation cosine. -/
def p2 (u : ℝ) : ℝ := (3 * u ^ 2 - 1) / 2

/-- Isotropic reference measure for molecular orientation. -/
abbrev axisMeasure : Measure ℝ := volume.restrict (Ioc 0 1)

/-- Orientational partition function. -/
def partition := mgf p2 axisMeasure
/-- Logarithm of the orientational partition function. -/
def logPartition := cgf p2 axisMeasure
/-- Reduced mean-field potential. -/
def potential (t x : ℝ) := t * x ^ 2 / 2 - logPartition x
/-- Mean value of the orientational order parameter. -/
def orderMean (x : ℝ) :=
  (∫ u, p2 u * Real.exp (x * p2 u) ∂axisMeasure) / partition x

/-- Normalized weights on a finite orientation grid. -/
theorem finite_grid_weights {ι : Type*} [Fintype ι] [Nonempty ι] (u : ι → ℝ) (x : ℝ) :
    (∑ i, Real.exp (x * p2 (u i)) /
      Chemlib.StatisticalMechanics.BoltzmannGibbs.Z 1 (fun j => -(x * p2 (u j)))) = 1 := by
  simpa [Chemlib.StatisticalMechanics.BoltzmannGibbs.boltz] using
    Chemlib.StatisticalMechanics.BoltzmannGibbs.boltz_sum_one 1 (fun j => -(x * p2 (u j))) one_pos

private lemma domain (x : ℝ) : x ∈ interior (integrableExpSet p2 axisMeasure) := by
  have he : integrableExpSet p2 axisMeasure = univ := by
    apply eq_univ_of_forall
    intro y
    change IntegrableOn _ (Ioc (0 : ℝ) 1)
    apply IntegrableOn.mono_set _ Ioc_subset_Icc_self
    exact (show Continuous (fun u : ℝ => Real.exp (y * p2 u)) by unfold p2; fun_prop
      ).continuousOn.integrableOn_compact isCompact_Icc
  simp [he]

private lemma unit_mass : axisMeasure.real univ = 1 := by
  simp [axisMeasure, Measure.real, Real.volume_Ioc]

private lemma part_zero : partition 0 = 1 := (mgf_zero' ..).trans unit_mass

private lemma log_zero : logPartition 0 = 0 := by
  change Real.log (partition 0) = 0
  simp [part_zero]

private lemma smooth (n : ℕ) : ContDiff ℝ n logPartition :=
  contDiff_iff_contDiffAt.mpr fun x => (analyticAt_cgf (domain x)).contDiffAt

private lemma moments :
    (∫ u, p2 u ∂axisMeasure) = 0 ∧
    (∫ u, p2 u ^ 2 ∂axisMeasure) = 1 / 5 ∧
    (∫ u, p2 u ^ 3 ∂axisMeasure) = 2 / 35 := by
  simp only [axisMeasure, ← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
  have calcInt (f F : ℝ → ℝ) (hc : Continuous f) (hd : ∀ u, HasDerivAt F (f u) u) :
      (∫ u in (0:ℝ)..1, f u) = F 1 - F 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hd u) (hc.intervalIntegrable ..)
  unfold p2
  have h := hasDerivAt_id (𝕜 := ℝ)
  constructor
  · rw [calcInt _ (fun u => (u^3-u)/2) (by fun_prop) (fun u =>
      (((h u).pow 3).sub (h u) |>.div_const 2).congr_deriv (by simp))]
    norm_num
  constructor
  · rw [calcInt _ (fun u => (9*u^5/5-2*u^3+u)/4) (by fun_prop) (fun u =>
      (((((h u).pow 5).const_mul 9 |>.div_const 5).sub (((h u).pow 3).const_mul 2)
        |>.add (h u) |>.div_const 4)).congr_deriv (by simp; ring))]
    norm_num
  · rw [calcInt _ (fun u => (27*u^7/7-27*u^5/5+3*u^3-u)/8) (by fun_prop) (fun u =>
      (((((h u).pow 7).const_mul 27 |>.div_const 7).sub
        (((h u).pow 5).const_mul 27 |>.div_const 5) |>.add (((h u).pow 3).const_mul 3)
        |>.sub (h u) |>.div_const 8)).congr_deriv (by simp; ring))]
    norm_num

private lemma d1 : deriv logPartition 0 = 0 := by
  rw [logPartition, deriv_cgf_zero (domain 0), moments.1, zero_div]

private lemma d2 : iteratedDeriv 2 logPartition 0 = 1 / 5 := by
  rw [logPartition, iteratedDeriv_two_cgf (domain 0)]
  change _ / partition 0 - deriv logPartition 0 ^ 2 = _
  simp [part_zero, d1, moments.2.1]

private lemma d3 : iteratedDeriv 3 logPartition 0 = 2 / 35 := by
  have hid : iteratedDeriv 2 logPartition = fun x =>
      (∫ u, p2 u ^ 2 * Real.exp (x * p2 u) ∂axisMeasure) / partition x -
        deriv logPartition x ^ 2 := funext fun x => iteratedDeriv_two_cgf (domain x)
  rw [iteratedDeriv_succ, hid]
  have hpart := hasDerivAt_mgf (domain 0)
  have hnum := hasDerivAt_integral_pow_mul_exp_real (domain 0) 2
  have hfirst := ((show ContDiff ℝ 2 (deriv logPartition) from
    (smooth 3).deriv').differentiable (by decide)).differentiableAt (x := 0)
  have h := ((hnum.fun_div hpart (show partition 0 ≠ 0 by rw [part_zero]; norm_num)).sub
    (hfirst.hasDerivAt.pow 2)).deriv
  refine h.trans ?_
  have hz : mgf p2 axisMeasure 0 = 1 := part_zero
  norm_num [hz, moments.1, moments.2.2, d1]

/-- Self-consistency for the exponential orientation law. -/
theorem exponential_self_consistency (t x : ℝ) :
    deriv (potential t) x = 0 ↔ t * x = orderMean x := by
  have hd : deriv (potential t) x = t * x - orderMean x := by
    have h := (((((hasDerivAt_id x).pow 2).const_mul t).div_const 2).sub
      (analyticAt_cgf (domain x)).differentiableAt.hasDerivAt).deriv
    refine h.trans ?_
    rw [deriv_cgf (domain x)]
    unfold orderMean partition
    simp
    ring
  rw [hd, sub_eq_zero]

/-- The isotropic state is stationary. -/
theorem isotropic_stationary (t : ℝ) : deriv (potential t) 0 = 0 := by
  apply (exponential_self_consistency ..).2
  simp [orderMean, moments.1]

/-- Isotropic moments of the second Legendre polynomial. -/
theorem isotropic_moments :
    (∫ u, p2 u ∂axisMeasure) = 0 ∧ (∫ u, p2 u ^ 2 ∂axisMeasure) = 1/5 ∧
    (∫ u, p2 u ^ 3 ∂axisMeasure) = 2/35 := moments

private lemma isotropic_curvature (t : ℝ) : iteratedDeriv 2 (potential t) 0 = t - 1/5 := by
  have he : potential t = (fun x : ℝ => (t/2) * x^2) - logPartition :=
    funext fun x => by simp [potential]; ring
  rw [he, iteratedDeriv_sub (by fun_prop) (smooth 2).contDiffAt,
    iteratedDeriv_const_mul_field, iteratedDeriv_pow, d2]
  norm_num [Nat.descFactorial]

/-- Curvature sign at the isotropic spinodal. -/
theorem spinodal_sign (t : ℝ) :
    iteratedDeriv 2 (potential t) 0 = t - 1/5 ∧
    (iteratedDeriv 2 (potential t) 0 < 0 ↔ t < 1/5) ∧
    (iteratedDeriv 2 (potential t) 0 = 0 ↔ t = 1/5) ∧
    (0 < iteratedDeriv 2 (potential t) 0 ↔ 1/5 < t) := by
  rw [isotropic_curvature]
  exact ⟨rfl, sub_neg, sub_eq_zero, sub_pos⟩

private lemma log_expansion :
    (fun x : ℝ => logPartition x - (x^2/10 + x^3/105)) =o[𝓝 0] fun x => x^3 := by
  have h := taylor_isLittleO_univ (x₀ := 0) (smooth 3)
  have hp (x : ℝ) : taylorWithinEval logPartition 3 univ 0 x = x^2/10 + x^3/105 := by
    norm_num [taylorWithinEval_succ, taylor_within_zero_eval, iteratedDerivWithin_univ,
      iteratedDeriv_one, d1, d2, d3, log_zero, Nat.factorial, smul_eq_mul]
    ring
  simpa only [hp, sub_zero] using h

/-- Local Landau expansion about the isotropic state. -/
theorem landau_expansion (t : ℝ) :
    (fun x : ℝ => potential t x - ((t-1/5)*x^2/2 - x^3/105)) =o[𝓝 0] fun x => x^3 := by
  convert log_expansion.neg_left using 1
  ext x
  simp [potential]
  ring

/-- Temperature at which a specified field has the same free energy as zero,
with its removable singularity filled by the spinodal temperature. -/
def crossing (x : ℝ) := if x = 0 then 1/5 else 2 * logPartition x / x^2

private lemma crossing_slope : HasDerivAt crossing (2/105) 0 := by
  rw [hasDerivAt_iff_tendsto_slope, slope_fun_def_field]
  have h := log_expansion.tendsto_div_nhds_zero.mono_left
    (nhdsWithin_le_nhds : 𝓝[≠] (0 : ℝ) ≤ 𝓝 0)
  have h' := (h.const_mul 2).add_const (2/105)
  convert h'.congr' ?_ using 1
  · norm_num
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hn : x ≠ 0 := hx
  simp [crossing, hn]
  field_simp
  ring

private lemma crossing_cont : Continuous crossing := continuous_iff_continuousAt.mpr fun x => by
  by_cases hx : x = 0
  · subst x
    exact crossing_slope.continuousAt
  · apply ContinuousAt.congr_of_eventuallyEq _ (f := fun y : ℝ => 2 * logPartition y / y^2)
    · filter_upwards [eventually_ne_nhds hx] with y hy
      simp [crossing, hy]
    · exact (continuousAt_const.mul (smooth 0).continuous.continuousAt).div
        (by fun_prop) (pow_ne_zero _ hx)

private lemma p2_bound {u : ℝ} (hu : u ∈ Ioc (0 : ℝ) 1) : |p2 u| ≤ 1 := by
  obtain ⟨hl, hr⟩ := hu
  rw [abs_le]
  unfold p2
  constructor <;> nlinarith [sq_nonneg u, mul_nonneg (sub_nonneg.mpr hr) (by linarith : 0 ≤ 1+u)]

private lemma bound_log (x : ℝ) : logPartition x ≤ |x| := by
  have hi : Integrable (fun u => Real.exp (x * p2 u)) axisMeasure :=
    interior_subset (s := integrableExpSet p2 axisMeasure) (domain x)
  have hm : axisMeasure ≠ 0 := by
    intro he
    have h := unit_mass
    simp [he] at h
  apply (Real.log_le_iff_le_exp (mgf_pos' hm hi)).mpr
  calc
    partition x ≤ ∫ _, Real.exp |x| ∂axisMeasure := by
      apply integral_mono_ae hi (integrable_const _)
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      apply Real.exp_le_exp.mpr
      calc
        x * p2 u ≤ |x * p2 u| := le_abs_self _
        _ ≤ |x| * 1 := by rw [abs_mul]; gcongr; exact p2_bound hu
        _ = _ := mul_one _
    _ = _ := by simp [integral_const]

private def moment (n : ℕ) := ∫ u, p2 u ^ n ∂axisMeasure

private lemma axis_int {f : ℝ → ℝ} (hf : Continuous f) : Integrable f axisMeasure :=
  (hf.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self

/-- Canonical orientational density relative to the uniform axis measure. -/
def density (x u : ℝ) := Real.exp (x*p2 u) / partition x

/-- Normalization and second moment representation of the order. -/
theorem orientational_order (x : ℝ) :
    (∫ u, density x u ∂axisMeasure) = 1 ∧
    orderMean x = (3/2:ℝ) * ((∫ u, u^2 * density x u ∂axisMeasure) - 1/3) := by
  have hm : axisMeasure ≠ 0 := by
    intro h
    have hh := unit_mass
    simp [h] at hh
  have hz : 0 < partition x := mgf_pos' hm (interior_subset (s := integrableExpSet p2 axisMeasure)
    (domain x))
  have hnorm : (∫ u, density x u ∂axisMeasure) = 1 := by
    unfold density
    rw [integral_div]
    exact div_self hz.ne'
  refine ⟨hnorm, ?_⟩
  have hc : Continuous (density x) := by unfold density p2; fun_prop
  have he (u : ℝ) : p2 u * Real.exp (x*p2 u) / partition x =
      (3/2:ℝ) * (u^2 * density x u) - (1/2:ℝ) * density x u := by
    unfold density p2
    ring
  rw [orderMean, ← integral_div]
  simp_rw [he]
  rw [integral_sub (axis_int (by fun_prop)) (axis_int (by fun_prop)),
    integral_const_mul, integral_const_mul, hnorm]
  ring

/-- Integration by parts of u (1-u^2) P2(u)^(n+1) gives a positive recurrence. -/
private lemma moment_rec (n : ℕ) :
    (2*(n+1:ℝ)+3) * moment (n+2) = (n+1:ℝ) * (moment n + moment (n+1)) := by
  let g := fun u : ℝ => (n+1:ℝ) * (p2 u^n + p2 u^(n+1)) -
    (2*(n+1:ℝ)+3) * p2 u^(n+2)
  have hd (u : ℝ) : HasDerivAt (fun v : ℝ => (3/2:ℝ)*v*(1-v^2)*p2 v^(n+1)) (g u) u := by
    have h := hasDerivAt_id u
    have hp : HasDerivAt p2 ((3* (2*u))/2) u := by
      unfold p2
      exact (((h.pow 2).const_mul 3).sub_const 1 |>.div_const 2).congr_deriv (by simp)
    apply ((((h.const_mul (3/2:ℝ)).mul ((h.pow 2).const_sub 1)).mul (hp.pow (n+1)))).congr_deriv
    simp [g, pow_succ, p2]
    ring
  have hc : Continuous g := by unfold g p2; fun_prop
  have hz : (∫ u, g u ∂axisMeasure) = 0 := by
    rw [← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1),
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hd u) (hc.intervalIntegrable ..)]
    norm_num
  have hi (k : ℕ) := axis_int (show Continuous (fun u => p2 u^k) by unfold p2; fun_prop)
  unfold g at hz
  rw [integral_sub (axis_int (by unfold p2; fun_prop)) (axis_int (by unfold p2; fun_prop)),
    integral_const_mul, integral_const_mul, integral_add (hi n) (hi (n+1))] at hz
  unfold moment
  linarith

private lemma moment_nonneg (n : ℕ) : 0 ≤ moment n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [moment]
  | one => simp [moment, moments.1]
  | more n h k =>
    have hpos : 0 ≤ (n+1:ℝ) * (moment n + moment (n+1)) := by positivity
    rw [← moment_rec] at hpos
    exact nonneg_of_mul_nonneg_right hpos (by positivity)

private lemma partition_series (x : ℝ) :
    HasSum (fun n : ℕ => x^n / n.factorial * moment n) (partition x) := by
  let f := fun (n : ℕ) (u : ℝ) => (x*p2 u)^n / n.factorial
  have hi (n : ℕ) : Integrable (f n) axisMeasure := axis_int (by unfold f p2; fun_prop)
  have hs : Summable fun n => ∫ u, ‖f n u‖ ∂axisMeasure := by
    apply Summable.of_nonneg_of_le (fun n => integral_nonneg fun _ => norm_nonneg _)
      _ (NormedSpace.expSeries_div_summable |x|)
    intro n
    calc
      _ ≤ ∫ _, |x|^n / (n.factorial:ℝ) ∂axisMeasure := by
        apply integral_mono_ae (hi n).norm (integrable_const _)
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
        simp only [norm_div, norm_pow, norm_mul, Real.norm_eq_abs, RCLike.norm_natCast, f]
        gcongr
        simpa using mul_le_mul_of_nonneg_left (p2_bound hu) (abs_nonneg x)
      _ = _ := by simp
  have h := hasSum_integral_of_summable_integral_norm hi hs
  have he (u : ℝ) : (∑' n, f n u) = Real.exp (x*p2 u) := by
    rw [Real.exp_eq_exp_ℝ]
    exact (NormedSpace.expSeries_div_hasSum_exp _).tsum_eq
  have hf (n : ℕ) : (∫ u, f n u ∂axisMeasure) = x^n / n.factorial * moment n := by
    rw [moment, ← integral_const_mul]
    congr 1
    ext u
    simp [f, mul_pow]
    ring
  simpa only [hf, he, partition, mgf] using h

/-- Preference for the prolate branch. -/
theorem prolate_preferred {x : ℝ} (hx : 0 < x) : logPartition (-x) < logPartition x := by
  have hp (z : ℝ) : 0 < partition z := by
    apply mgf_pos' _ (interior_subset (s := integrableExpSet p2 axisMeasure) (domain z))
    intro h
    have hm := unit_mass
    simp [h] at hm
  apply Real.strictMonoOn_log (hp _) (hp _)
  change partition (-x) < partition x
  rw [← (partition_series (-x)).tsum_eq, ← (partition_series x).tsum_eq]
  apply Summable.tsum_lt_tsum (i := 3) _ _ (partition_series (-x)).summable
    (partition_series x).summable
  · intro n
    apply mul_le_mul_of_nonneg_right _ (moment_nonneg n)
    apply div_le_div_of_nonneg_right _ (by positivity)
    calc
      (-x)^n ≤ |(-x)^n| := le_abs_self _
      _ = _ := by rw [abs_pow, abs_neg, abs_of_pos hx]
  · have hm : moment 3 = 2/35 := moments.2.2
    rw [hm]
    norm_num [Nat.factorial]
    nlinarith [pow_pos hx 3]

private lemma crossing_max : ∃ a : ℝ, 0 < a ∧ 1/5 < crossing a ∧ ∀ x, crossing x ≤ crossing a := by
  have h0 : (0:ℝ) ∈ Icc (-20) 20 := by constructor <;> norm_num
  obtain ⟨a, _, hm⟩ := isCompact_Icc.exists_isMaxOn ⟨0, h0⟩ crossing_cont.continuousOn
  have hz : crossing 0 = 1/5 := by simp [crossing]
  have ha : 1/5 < crossing a := by
    apply lt_of_le_of_ne (hz ▸ hm h0)
    intro he
    have hl : IsMaxOn crossing (Icc (-20) 20) 0 := fun x hx => by rw [hz, he]; exact hm hx
    have hd := (hl.isLocalMax (Icc_mem_nhds (by norm_num) (by norm_num))).deriv_eq_zero
    rw [crossing_slope.deriv] at hd
    norm_num at hd
  have hall (x : ℝ) : crossing x ≤ crossing a := by
    by_cases hx : x ∈ Icc (-20) 20
    · exact hm hx
    have hab : 20 < |x| := by
      by_contra! h
      exact hx (abs_le.mp h)
    have hn : x ≠ 0 := by rintro rfl; norm_num at hab
    apply le_trans _ ha.le
    rw [crossing, ite_eq_right hn, div_le_iff₀ (sq_pos_of_ne_zero hn), ← sq_abs]
    nlinarith [bound_log x, mul_nonneg (by linarith : 0 ≤ |x| - 20) (abs_nonneg x)]
  refine ⟨a, ?_, ha, hall⟩
  rcases lt_trichotomy a 0 with h | h | h
  · have hprefer := prolate_preferred (x := -a) (by linarith)
    simp only [neg_neg] at hprefer
    have hbad := hall (-a)
    rw [crossing, ite_eq_right (neg_ne_zero.mpr h.ne), crossing, ite_eq_right h.ne, neg_sq] at hbad
    exact False.elim ((div_lt_div_of_pos_right (by linarith : 2*logPartition a <
      2*logPartition (-a)) (sq_pos_of_ne_zero h.ne)).not_ge hbad)
  · subst a
    linarith
  · exact h

/-- Field attaining the highest crossing temperature. -/
@[no_expose] def transitionField := Classical.choose crossing_max
/-- Reduced temperature at the maximizing crossing. -/
def transitionTemperature := crossing transitionField

/-- Transition field and temperature bounds and maximality. -/
theorem transition_spec :
    0 < transitionField ∧ 1/5 < transitionTemperature ∧
      ∀ x, crossing x ≤ transitionTemperature := Classical.choose_spec crossing_max

private lemma factor (t x : ℝ) : potential t x = (t-crossing x)*x^2/2 := by
  by_cases hx : x = 0
  · simp [potential, hx, log_zero]
  · simp [potential, crossing, hx]
    field_simp

/-- Coexistence of isotropic and ordered states at the transition. -/
theorem coexistence :
    potential transitionTemperature 0 = 0 ∧
    potential transitionTemperature transitionField = 0 ∧
    (∀ x, 0 ≤ potential transitionTemperature x) ∧
    0 < transitionTemperature * transitionField := by
  refine ⟨by simp [potential, log_zero], by simp [factor, transitionTemperature], ?_,
    mul_pos (by linarith [transition_spec.2.1]) transition_spec.1⟩
  intro x
  rw [factor]
  exact div_nonneg (mul_nonneg (sub_nonneg.mpr (transition_spec.2.2 _)) (sq_nonneg _)) (by norm_num)

/-- Free energy ordering above the transition. -/
theorem above_transition {t : ℝ} (ht : transitionTemperature < t) {x : ℝ} (hx : x ≠ 0) :
    potential t 0 < potential t x := by
  rw [factor, factor]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_div]
  exact div_pos (mul_pos (sub_pos.mpr ((transition_spec.2.2 x).trans_lt ht))
    (sq_pos_of_ne_zero hx)) two_pos

private lemma minimum_exists {t : ℝ} (ht : 0 < t) :
    ∃ a, ∀ x, potential t a ≤ potential t x := by
  let R := 2/t
  have hr : 0 < R := div_pos two_pos ht
  have h0 : 0 ∈ Icc (-R) R := ⟨by linarith, hr.le⟩
  have hc : Continuous (potential t) :=
    (show Continuous (fun x : ℝ => t * x^2/2) by fun_prop).sub (smooth 0).continuous
  obtain ⟨a, _, hm⟩ := isCompact_Icc.exists_isMinOn ⟨0, h0⟩ hc.continuousOn
  use a
  intro x
  by_cases hx : x ∈ Icc (-R) R
  · exact hm hx
  apply (hm h0).trans
  have hab : R < |x| := lt_of_not_ge fun h => hx (abs_le.mp h)
  have hx' := (div_lt_iff₀ ht).mp hab
  have hb := bound_log x
  unfold potential
  rw [log_zero, ← sq_abs x]
  nlinarith [mul_nonneg (abs_nonneg x) (sub_nonneg.mpr hx'.le)]

/-- Free energy ordering below the transition. -/
theorem below_transition {t : ℝ} (ht : 0 < t) (hc : t < transitionTemperature) :
    ∃ a, 0 < a ∧ potential t a < potential t 0 ∧ ∀ x, potential t a ≤ potential t x := by
  obtain ⟨a, hm⟩ := minimum_exists ht
  have hlt : potential t a < potential t 0 := by
    apply (hm transitionField).trans_lt
    rw [factor, factor, ← transitionTemperature]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_div]
    exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (sub_neg.mpr hc)
      (sq_pos_of_pos transition_spec.1)) two_pos
  refine ⟨a, ?_, hlt, hm⟩
  rcases lt_trichotomy a 0 with h | rfl | h
  · have hp := prolate_preferred (x := -a) (by linarith)
    have hh := hm (-a)
    simp only [neg_neg, potential, neg_sq] at hp hh
    linarith
  · exact (lt_irrefl _ hlt).elim
  · exact h

/-- Every ordered equilibrium below coexistence is separated from zero in field.
Multiplication by t converts this bound to the physical order parameter S. -/
theorem equilibrium_jump {t a : ℝ} (hc : t < transitionTemperature) (ha : 0 ≤ a)
    (hm : ∀ x, potential t a ≤ potential t x) :
    transitionField ≤ a := by
  have h := hm transitionField
  have h1 := coexistence.2.2.1 a
  have h2 := coexistence.2.1
  unfold potential at h h1 h2
  by_contra! hh
  have hsq : a^2 < transitionField^2 := by
    nlinarith [mul_pos (sub_pos.mpr hh) (add_pos_of_pos_of_nonneg transition_spec.1 ha)]
  nlinarith [mul_pos (sub_pos.mpr hc) (sub_pos.mpr hsq)]

/-- Orientational free energy functional. -/
def freeEnergy (U thermal S : ℝ) := U*S^2/2 - thermal*logPartition (U*S/thermal)

/-- Zero coupling makes the entire physical free energy flat at every positive
temperature. A transition with a unique isotropic high-temperature phase
requires a positive aligning coupling. -/
theorem zero_coupling_flat (thermal S : ℝ) : freeEnergy 0 thermal S = 0 := by
  simp [freeEnergy, log_zero]

open Chemlib.Foundations.Premises Chemlib.StatisticalMechanics.CanonicalSystem

/-- Thermal state, aligning energy per molecule and trial order parameter. -/
structure MaierSaupeNematicModel extends ThermalState, BoltzmannConstant where
  /-- Interaction strength. -/
  U : ℝ
  /-- The orientational coupling is positive. -/
  coupling_pos : 0 < U
  /-- Orientational order parameter. -/
  S : ℝ

/-- An isotropic trial state with unit positive scales. -/
theorem MaierSaupeNematicModel_nonempty : Nonempty MaierSaupeNematicModel :=
  ⟨⟨⟨⟨1, zero_lt_one⟩, ⟨1, zero_lt_one⟩⟩, ⟨1, zero_lt_one⟩, 1, zero_lt_one, 0⟩⟩

variable (s : MaierSaupeNematicModel)

/-- Orientational field at temperature T. -/
def field := s.U * s.S / (s.kB * s.T)

/-- The single-axis energy at fixed mean field. -/
def orientationEnergy (u : ℝ) := -(s.U * s.S) * p2 u

private def meanOrientation := -(s.U * s.S) * orderMean (field s)
private def orientationVariance :=
  ∫ u, (orientationEnergy s u - meanOrientation s) ^ 2 * density (field s) u ∂axisMeasure

private theorem partition_positive (x : ℝ) : 0 < partition x := by
  apply mgf_pos' _ (interior_subset (s := integrableExpSet p2 axisMeasure) (domain x))
  intro h
  have hm := unit_mass
  simp [h] at hm

/-- Canonical orientation ensemble at fixed order, before the mean-field correction. -/
@[no_expose] instance : CanonicalEnsemble MaierSaupeNematicModel where
  invTemp m := (m.kB * m.T)⁻¹
  partitionZ m := partition (field m)
  meanEnergy := meanOrientation
  energyVariance := orientationVariance
  freeEnergy m := -(m.kB * m.T) * logPartition (field m)
  heatCapacity m := (m.kB * m.T)⁻¹ ^ 2 * orientationVariance m
  partitionZ_pos m := partition_positive _
  energyVariance_nonneg m := integral_nonneg fun _ =>
    mul_nonneg (sq_nonneg _) (div_pos (Real.exp_pos _) (partition_positive _)).le
  heatCapacity_eq _ := rfl
  freeEnergy_eq m := by rw [one_div, inv_inv]; rfl

/-- Adding the double-counting correction recovers the physical free energy. -/
theorem canonical_freeEnergy :
    freeEnergy s.U (s.kB * s.T) s.S = s.U * s.S ^ 2 / 2 + CanonicalEnsemble.freeEnergy s := by
  change _ = _ + (-(s.kB * s.T) * logPartition (field s))
  rw [neg_mul, ← sub_eq_add_neg]
  rfl

/-- Physical free energy equals thermal energy times the reduced potential. -/
theorem physical_potential (S : ℝ) :
    freeEnergy s.U (s.kB * s.T) S = s.kB * s.T *
      potential (s.kB * s.T / s.U) (s.U * S / (s.kB * s.T)) := by
  unfold freeEnergy potential
  field_simp [s.kB_pos.ne', s.T_pos.ne', s.coupling_pos.ne']

/-- Coexistence temperature in kelvins. -/
def transitionKelvin := s.U * transitionTemperature / s.kB

/-- Physical coexistence occurs at strictly positive temperature. -/
theorem transitionKelvin_pos : 0 < transitionKelvin s :=
  div_pos (mul_pos s.coupling_pos (by linarith [transition_spec.2.1])) s.kB_pos

/-- At coexistence both isotropic and ordered states attain the global minimum. -/
theorem physical_coexistence (h : s.T = transitionKelvin s) :
    let F := freeEnergy s.U (s.kB * s.T)
    let S := transitionTemperature * transitionField
    0 < S ∧ F 0 = 0 ∧ F S = 0 ∧ ∀ u, 0 ≤ F u := by
  have ht : s.kB * s.T / s.U = transitionTemperature := by
    rw [h, transitionKelvin]
    field_simp [s.kB_pos.ne', s.coupling_pos.ne']
  have hx : s.U * (transitionTemperature * transitionField) / (s.kB * s.T) =
      transitionField := by
    rw [← ht]
    field_simp [s.kB_pos.ne', s.T_pos.ne', s.coupling_pos.ne']
  refine ⟨coexistence.2.2.2, ?_, ?_, fun u => ?_⟩
  · simp [freeEnergy, log_zero]
  · rw [physical_potential, ht, hx, coexistence.2.1, mul_zero]
  · rw [physical_potential, ht]
    exact mul_nonneg (mul_pos s.kB_pos s.T_pos).le (coexistence.2.2.1 _)

/-- Above the dimensional transition every nonzero order raises the free energy. -/
theorem isotropic_above_transition (h : transitionKelvin s < s.T) {S : ℝ} (hS : S ≠ 0) :
    freeEnergy s.U (s.kB * s.T) 0 < freeEnergy s.U (s.kB * s.T) S := by
  have ht : transitionTemperature < s.kB * s.T / s.U := by
    rw [lt_div_iff₀ s.coupling_pos]
    linarith [(div_lt_iff₀ s.kB_pos).mp h]
  rw [physical_potential, physical_potential, mul_zero, zero_div]
  exact mul_lt_mul_of_pos_left (above_transition ht
    (div_ne_zero (mul_ne_zero s.coupling_pos.ne' hS) (mul_pos s.kB_pos s.T_pos).ne'))
    (mul_pos s.kB_pos s.T_pos)

end FormalChem.PolymerAndSoftMatter.MaierSaupeNematic
