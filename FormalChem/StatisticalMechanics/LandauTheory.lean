module

public import Chemlib.Foundations.Premises
public import Chemlib.StatisticalMechanics.CanonicalInterface
public import Chemlib.StatisticalMechanics.CanonicalSystem
public import FormalChem.StatisticalMechanics.LatticeGas
public import Chemlib.StatisticalMechanics.MeanFieldMagnetization
public import Mathlib.Analysis.Calculus.Taylor

/-!
# Landau expansion at a continuous magnetic transition

## Physical Scope

The order parameter and its conjugate field are real scalars. The quartic coefficient
is positive and constant. The quadratic coefficient is linear in temperature with
positive slope. The reference free energy is constant, so entropy and heat capacity
below refer to the ordering contribution. A positive critical temperature makes
the heat-capacity jump strictly positive. In the Weiss model the exchange energy
is `k * Tc`, with positive Boltzmann constant and critical temperature.
- Quantities use the units and types declared by this module.
- Positivity and regularity hypotheses mark its admissible regime.
- Equations follow the stated coordinates and constitutive conventions.
- Results cover the finite or asymptotic regime in their hypotheses.
- Behavior outside those hypotheses is not inferred by these results.
-/

@[expose] public section

namespace FormalChem.StatisticalMechanics.LandauTheory

noncomputable section
open Real Set Filter Topology

/-- Free energy density in a uniform field. -/
def freeEnergy (f0 a b h m : ℝ) := f0 + a / 2 * m^2 + b / 4 * m^4 - h*m

/-- External field for which the energy is stationary at a given magnetization. -/
def equationOfState (a b m : ℝ) := a*m + b*m^3

/-- Derivative of the Landau potential. -/
theorem freeEnergy_hasDerivAt (f0 a b h m : ℝ) :
    HasDerivAt (freeEnergy f0 a b h) (equationOfState a b m - h) m := by
  apply (((((hasDerivAt_id m).pow 2).const_mul (a/2)).const_add f0).add
    (((hasDerivAt_id m).pow 4).const_mul (b/4))).sub
    ((hasDerivAt_id m).const_mul h) |>.congr_deriv
  unfold equationOfState
  simp only [id_eq]
  ring

private theorem field_hasDerivAt (a b m : ℝ) :
    HasDerivAt (equationOfState a b) (a + 3*b*m^2) m := by
  apply (((hasDerivAt_id m).const_mul a).add (((hasDerivAt_id m).pow 3).const_mul b)).congr_deriv
  simp only [id_eq]
  ring

/-- Curvature of the Landau potential. -/
theorem freeEnergy_curvature (f0 a b h m : ℝ) :
    iteratedDeriv 2 (freeEnergy f0 a b h) m = a + 3*b*m^2 := by
  rw [iteratedDeriv_succ, iteratedDeriv_one, show deriv (freeEnergy f0 a b h) =
    fun x => equationOfState a b x - h from funext fun x => (freeEnergy_hasDerivAt ..).deriv]
  exact ((field_hasDerivAt a b m).sub_const h).deriv

/-- Global zero-field equilibrium. -/
def Equilibrium (f0 a b m : ℝ) := ∀ x, freeEnergy f0 a b 0 m ≤ freeEnergy f0 a b 0 x

private theorem origin_strict {f0 a b x : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hx : x ≠ 0) :
    freeEnergy f0 a b 0 0 < freeEnergy f0 a b 0 x := by
  simp only [freeEnergy, zero_pow (by decide : 2 ≠ 0), zero_pow (by decide : 4 ≠ 0),
    zero_mul, mul_zero, add_zero, sub_zero]
  linarith [mul_nonneg (show 0 ≤ a/2 by positivity) (sq_nonneg x),
    mul_pos (show 0 < b/4 by positivity) (show 0 < x^4 by positivity)]

private theorem completed_square (f0 a b x : ℝ) (hb : b ≠ 0) :
    freeEnergy f0 a b 0 x = f0 - a^2/(4*b) + b/4 * (x^2 - (-a/b))^2 := by
  unfold freeEnergy
  field_simp
  ring

/-- The equilibrium set, including the degenerate quartic minimum at criticality. -/
theorem equilibrium_iff (f0 a b m : ℝ) (hb : 0 < b) :
    Equilibrium f0 a b m ↔ if 0 ≤ a then m = 0
      else m = sqrt (-a/b) ∨ m = -sqrt (-a/b) := by
  split_ifs with ha
  · constructor
    · intro h
      by_contra hn
      exact (origin_strict ha hb hn).not_ge (h 0)
    · rintro rfl x
      rcases eq_or_ne x 0 with rfl | hx
      · exact le_rfl
      · exact (origin_strict ha hb hx).le
  · have hs := Real.sq_sqrt (div_nonneg (neg_nonneg.mpr (le_of_not_ge ha)) hb.le)
    have he : Equilibrium f0 a b m ↔ m^2 = -a/b := by
      constructor
      · intro h
        have hmin := h (sqrt (-a/b))
        rw [completed_square _ _ _ _ hb.ne', completed_square _ _ _ _ hb.ne', hs] at hmin
        by_contra hn
        linarith [mul_pos (show 0 < b/4 by positivity) (sq_pos_of_ne_zero (sub_ne_zero.mpr hn))]
      · intro hm x
        rw [completed_square _ _ _ _ hb.ne', completed_square _ _ _ _ hb.ne', hm]
        nlinarith [mul_nonneg (show 0 ≤ b/4 by positivity) (sq_nonneg (x^2 - -a/b))]
    rw [he]
    nth_rw 1 [← hs]
    exact sq_eq_sq_iff_eq_or_eq_neg

/-- Criterion for the origin to be the unique minimum. -/
theorem zero_unique_iff (f0 a b : ℝ) (hb : 0 < b) :
    (∀ m, Equilibrium f0 a b m ↔ m = 0) ↔ 0 ≤ a := by
  constructor
  · intro h
    by_contra ha
    have hp : 0 < sqrt (-a/b) := Real.sqrt_pos.2 (div_pos (neg_pos.2 (lt_of_not_ge ha)) hb)
    have he := (h (sqrt (-a/b))).mp ((equilibrium_iff _ _ _ _ hb).mpr (by simp [ha]))
    exact hp.ne' he
  · intro ha m
    simpa [ha] using equilibrium_iff f0 a b m hb

/-- Characterization of ordered equilibria. -/
theorem nonzero_equilibrium_iff (f0 a b : ℝ) (hb : 0 < b) :
    (∃ m, Equilibrium f0 a b m ∧ m ≠ 0) ↔ a < 0 := by
  constructor
  · rintro ⟨m, hm, hn⟩
    exact lt_of_not_ge fun ha => hn (((zero_unique_iff _ _ _ hb).mpr ha m).mp hm)
  · intro ha
    exact ⟨_, (equilibrium_iff _ _ _ _ hb).mpr (by simp [ha.not_ge]),
      (Real.sqrt_pos.2 (div_pos (neg_pos.2 ha) hb)).ne'⟩

/-- For negative quadratic coefficient the origin is a strict local maximum. -/
theorem origin_unstable {a : ℝ} (f0 b : ℝ) (ha : a < 0) :
    ∀ᶠ x in 𝓝[≠] (0:ℝ), freeEnergy f0 a b 0 x < freeEnergy f0 a b 0 0 := by
  have hc : Continuous (fun x : ℝ => a/2 + b/4*x^2) := by fun_prop
  have hn := hc.continuousAt (x := 0) |>.eventually_lt (continuousAt_const (y := (0:ℝ)))
    (by simp; linarith)
  filter_upwards [nhdsWithin_le_nhds hn, self_mem_nhdsWithin] with x hx hx0
  have hneg := mul_neg_of_pos_of_neg (sq_pos_of_ne_zero (show x ≠ 0 from hx0)) hx
  simp only [freeEnergy]
  linarith only [hneg]

/-- Stability at the origin. -/
theorem origin_stable {a b : ℝ} (f0 : ℝ) (ha : 0 < a) (hb : 0 < b) :
    0 < iteratedDeriv 2 (freeEnergy f0 a b 0) 0 ∧
    ∀ x ≠ 0, freeEnergy f0 a b 0 0 < freeEnergy f0 a b 0 x :=
  ⟨by simpa [freeEnergy_curvature] using ha, fun _ hx => origin_strict ha.le hb hx⟩

/-- Curvature in the ordered phase. -/
theorem ordered_curvature {a b m : ℝ} (f0 : ℝ) (ha : a < 0) (hb : 0 < b)
    (hm : Equilibrium f0 a b m) :
    iteratedDeriv 2 (freeEnergy f0 a b 0) m = -2*a ∧ 0 < -2*a := by
  have hs := Real.sq_sqrt (div_nonneg (neg_nonneg.mpr ha.le) hb.le)
  have he := (equilibrium_iff _ _ _ _ hb).mp hm
  simp only [ite_eq_right ha.not_ge] at he
  have hsq : m^2 = -a/b := by rcases he with rfl | rfl <;> simpa using hs
  rw [freeEnergy_curvature, hsq]
  exact ⟨by field_simp; ring, by linarith⟩

/-- Magnitude of the equilibrium magnetization, extended by zero above criticality. -/
def magnetization (a0 b c T : ℝ) := sqrt (a0/b * (c-T))

/-- Equilibrium free energy as a function of temperature. -/
def minimumEnergy (f0 a0 b c T : ℝ) :=
  if T < c then f0 - a0^2/(4*b)*(c-T)^2 else f0

/-- The equilibrium magnetization attains the minimum. -/
theorem minimum_attained {a0 b : ℝ} (f0 c T : ℝ) (ha : 0 < a0) (hb : 0 < b) :
    Equilibrium f0 (a0*(T-c)) b (magnetization a0 b c T) ∧
    freeEnergy f0 (a0*(T-c)) b 0 (magnetization a0 b c T) = minimumEnergy f0 a0 b c T := by
  have he : -(a0*(T-c))/b = a0/b*(c-T) := by ring
  rw [equilibrium_iff _ _ _ _ hb]
  by_cases h : T < c
  · have hn := mul_neg_of_pos_of_neg ha (sub_neg.mpr h)
    have hs := Real.sq_sqrt (mul_nonneg (div_nonneg ha.le hb.le) (sub_nonneg.mpr h.le))
    simp only [magnetization, ite_eq_right hn.not_ge, he, true_or, true_and, minimumEnergy,
      ite_eq_left h, eq_self]
    rw [completed_square _ _ _ _ hb.ne', he, hs]
    ring
  · have hp := mul_nonneg ha.le (sub_nonneg.mpr (le_of_not_gt h))
    have hm := Real.sqrt_eq_zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos
      (div_nonneg ha.le hb.le) (sub_nonpos.mpr (le_of_not_gt h)))
    simp [magnetization, minimumEnergy, freeEnergy, hp, h, hm]

/-- Every minimizer has the same magnitude, on either side and at the transition. -/
theorem equilibrium_magnitude {a0 b c T m : ℝ} (f0 : ℝ) (ha : 0 < a0) (hb : 0 < b)
    (hm : Equilibrium f0 (a0 * (T - c)) b m) : |m| = magnetization a0 b c T := by
  have he := (equilibrium_iff _ _ _ _ hb).mp hm
  have hpos := (minimum_attained f0 c T ha hb).1
  have hp := (equilibrium_iff _ _ _ _ hb).mp hpos
  split_ifs at he hp with h
  · simp [he, hp]
  · have hn : -(a0*(T-c))/b = a0/b*(c-T) := by ring
    rw [hn] at he
    rcases he with rfl | rfl <;> simp [magnetization, Real.sqrt_nonneg]

/-- Temperature criterion for the ordered phase. -/
theorem temperature_phase_iff {a0 b : ℝ} (f0 c T : ℝ) (ha : 0 < a0) (hb : 0 < b) :
    ((∀ m, Equilibrium f0 (a0*(T-c)) b m ↔ m = 0) ↔ c ≤ T) ∧
    ((∃ m, Equilibrium f0 (a0*(T-c)) b m ∧ m ≠ 0) ↔ T < c) := by
  rw [zero_unique_iff _ _ _ hb, nonzero_equilibrium_iff _ _ _ hb]
  simp [ha, mul_neg_iff, ha.not_gt]

/-- Scaling of the order parameter near criticality. -/
theorem order_parameter_scaling {a0 b : ℝ} (c T : ℝ) (ha : 0 < a0) (hb : 0 < b) :
    magnetization a0 b c T = sqrt (a0/b) * (c-T)^(1/2:ℝ) := by
  rw [magnetization, Real.sqrt_mul (div_nonneg ha.le hb.le)]
  rw [Real.sqrt_eq_rpow (c-T)]

/-- Continuity of the order parameter at the transition. -/
theorem continuous_transition (a0 b c : ℝ) :
    ContinuousAt (magnetization a0 b c) c ∧
    Tendsto (magnetization a0 b c) (𝓝[<] c) (𝓝 0) := by
  have hc : Continuous (magnetization a0 b c) := by unfold magnetization; fun_prop
  exact ⟨hc.continuousAt, by simpa [magnetization] using
    (hc.continuousAt (x := c)).continuousWithinAt (s := Iio c) |>.tendsto⟩

/-- Ordering entropy and heat capacity in the temperature variable. -/
def entropy (f0 a0 b c T : ℝ) := -deriv (minimumEnergy f0 a0 b c) T

/-- Heat capacity derived from the minimum energy. -/
def heatCapacity (f0 a0 b c T : ℝ) := -T * iteratedDeriv 2 (minimumEnergy f0 a0 b c) T

private theorem ordered_energy_derivative (f0 a0 b c T : ℝ) :
    HasDerivAt (fun t : ℝ => f0 - a0^2/(4*b)*(c-t)^2) (a0^2/(2*b)*(c-T)) T := by
  apply (((((hasDerivAt_id T).const_sub c).pow 2).const_mul (a0^2/(4*b))).const_sub f0).congr_deriv
  simp only [id_eq]
  ring

/-- Temperature derivative of the minimum energy. -/
theorem minimumEnergy_hasDerivAt (f0 a0 b c T : ℝ) :
    HasDerivAt (minimumEnergy f0 a0 b c) (a0^2/(2*b)*max (c-T) 0) T := by
  rcases lt_trichotomy T c with h | rfl | h
  · rw [max_eq_left (sub_nonneg.mpr h.le)]
    apply (ordered_energy_derivative ..).congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds h] with t ht using ite_eq_left ht
  · simp only [sub_self, max_self, mul_zero]
    apply hasDerivAt_iff_tendsto_slope_left_right.mpr
    have hl := (ordered_energy_derivative f0 a0 b T T).tendsto_slope.mono_left
      (nhdsWithin_mono T (show Iio T ⊆ {T}ᶜ from fun _ ht => ne_of_lt ht))
    have hr := (hasDerivAt_const T f0).tendsto_slope.mono_left
      (nhdsWithin_mono T (show Ioi T ⊆ {T}ᶜ from fun _ ht => ne_of_gt ht))
    constructor
    · apply (show Tendsto _ _ (𝓝 (0:ℝ)) from by simpa using hl).congr'
      filter_upwards [self_mem_nhdsWithin] with t ht
      simp [slope_def_field, minimumEnergy, show t < T from ht]
    · apply hr.congr'
      filter_upwards [self_mem_nhdsWithin] with t ht
      simp [slope_def_field, minimumEnergy, not_lt.mpr (le_of_lt (show T < t from ht))]
  · rw [max_eq_right (sub_nonpos.mpr h.le), mul_zero]
    apply (hasDerivAt_const T f0).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds h] with t ht using ite_eq_right (not_lt.mpr (le_of_lt ht))

/-- The entropy has the same value from both phases at the transition. -/
theorem entropy_continuous (f0 a0 b c : ℝ) :
    Continuous (entropy f0 a0 b c) ∧ entropy f0 a0 b c c = 0 := by
  have he : entropy f0 a0 b c = fun t => -(a0^2/(2*b)*max (c-t) 0) := by
    funext t
    rw [entropy, (minimumEnergy_hasDerivAt ..).deriv]
  rw [he]
  exact ⟨by fun_prop, by simp⟩

/-- Heat capacity away from the critical point. -/
theorem heatCapacity_off_critical (f0 a0 b c T : ℝ) (hne : T ≠ c) :
    heatCapacity f0 a0 b c T = if T < c then T * (a0^2/(2*b)) else 0 := by
  rw [heatCapacity, iteratedDeriv_succ, iteratedDeriv_one, show deriv (minimumEnergy f0 a0 b c) =
    fun t => a0^2/(2*b)*max (c-t) 0 from funext fun t => (minimumEnergy_hasDerivAt ..).deriv]
  rcases lt_or_gt_of_ne hne with h | h
  · have hd := ((hasDerivAt_id T).const_sub c).const_mul (a0^2/(2*b))
    have he : (fun t : ℝ => a0^2/(2*b)*max (c-t) 0) =ᶠ[𝓝 T] fun t => a0^2/(2*b)*(c-t) := by
      filter_upwards [Iio_mem_nhds h] with t ht
      rw [max_eq_left (sub_nonneg.mpr (le_of_lt ht))]
    simp only [id_eq] at hd
    rw [he.deriv_eq, hd.deriv, ite_eq_left h]
    ring
  · have he : (fun t : ℝ => a0^2/(2*b)*max (c-t) 0) =ᶠ[𝓝 T] fun _ => 0 := by
      filter_upwards [Ioi_mem_nhds h] with t ht
      simp [max_eq_right (sub_nonpos.mpr (show c ≤ t from le_of_lt ht))]
    rw [he.deriv_eq, (hasDerivAt_const T (0:ℝ)).deriv, mul_zero, ite_eq_right h.not_gt]

/-- Finite left and right heat capacities, with their strictly positive difference. -/
theorem heatCapacity_jump {a0 b c : ℝ} (f0 : ℝ) (ha : 0 < a0) (hb : 0 < b) (hc : 0 < c) :
    Tendsto (heatCapacity f0 a0 b c) (𝓝[<] c) (𝓝 (a0^2*c/(2*b))) ∧
    Tendsto (heatCapacity f0 a0 b c) (𝓝[>] c) (𝓝 0) ∧ 0 < a0^2*c/(2*b) := by
  refine ⟨?_, ?_, by positivity⟩
  · rw [show a0^2*c/(2*b) = c*(a0^2/(2*b)) by ring]
    apply (((continuous_id.mul continuous_const).continuousAt (x := c)).tendsto.mono_left
      nhdsWithin_le_nhds).congr'
    filter_upwards [self_mem_nhdsWithin] with T hT
    change T < c at hT
    rw [heatCapacity_off_critical _ _ _ _ _ (ne_of_lt hT), ite_eq_left hT]
    rfl
  · apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with T hT
    change c < T at hT
    rw [heatCapacity_off_critical _ _ _ _ _ (ne_of_gt hT), ite_eq_right (not_lt.mpr (le_of_lt hT))]

/-- Discontinuity of the heat capacity. -/
theorem heatCapacity_discontinuous {a0 b c : ℝ} (f0 : ℝ) (ha : 0 < a0) (hb : 0 < b) (hc : 0 < c) :
    ¬ ContinuousAt (heatCapacity f0 a0 b c) c := by
  intro h
  obtain ⟨hl, hr, hp⟩ := heatCapacity_jump f0 ha hb hc
  have el := tendsto_nhds_unique hl (h.continuousWithinAt (s := Iio c)).tendsto
  have er := tendsto_nhds_unique hr (h.continuousWithinAt (s := Ioi c)).tendsto
  exact hp.ne' (el.trans er.symm)

/-- A differentiable local solution of the equation of state through zero field. -/
def ResponseBranch (a b m chi : ℝ) := ∃ M : ℝ → ℝ, M 0 = m ∧
  (∀ᶠ h in 𝓝 0, equationOfState a b (M h) = h) ∧ HasDerivAt M chi 0

private theorem local_response {a b m : ℝ} (hz : equationOfState a b m = 0)
    (hd : a + 3 * b * m ^ 2 ≠ 0) : ResponseBranch a b m (a + 3*b*m^2)⁻¹ := by
  have hs : HasStrictDerivAt (equationOfState a b) (a + 3*b*m^2) m := by
    apply ContDiffAt.hasStrictDerivAt (n := 1) _ (field_hasDerivAt ..) one_ne_zero
    unfold equationOfState
    fun_prop
  exact ⟨_, hz ▸ (hs.eventually_left_inverse hd).self_of_nhds,
    hz ▸ hs.eventually_right_inverse hd, hz ▸ (hs.to_localInverse hd).hasDerivAt⟩

/-- Susceptibility above the transition. -/
theorem susceptibility_above {a0 c T : ℝ} (b : ℝ) (ha : 0 < a0) (h : c < T) :
    ResponseBranch (a0*(T-c)) b 0 (1/(a0*(T-c))) := by
  simpa [one_div] using local_response (a := a0*(T-c)) (b := b) (m := 0)
    (by simp [equationOfState]) (by simpa using (mul_pos ha (sub_pos.mpr h)).ne')

/-- Both symmetry-related ordered phases have the same differential susceptibility. -/
theorem susceptibility_below {a0 b c T m : ℝ} (f0 : ℝ) (ha : 0 < a0) (hb : 0 < b)
    (h : T < c) (hm : Equilibrium f0 (a0 * (T - c)) b m) :
    ResponseBranch (a0*(T-c)) b m (1/(2*a0*(c-T))) := by
  have hn := mul_neg_of_pos_of_neg ha (sub_neg.mpr h)
  obtain ⟨hd, hp⟩ := ordered_curvature f0 hn hb hm
  rw [freeEnergy_curvature] at hd
  have hz : equationOfState (a0*(T-c)) b m = 0 := by
    unfold equationOfState
    linear_combination m/3 * hd
  have hr := local_response hz (hd ▸ hp.ne')
  rwa [hd, show -2*(a0*(T-c)) = 2*a0*(c-T) by ring, ← one_div] at hr

/-- Exact susceptibility amplitude ratio at equal positive temperature offsets. -/
theorem susceptibility_ratio {a0 b d : ℝ} (f0 c : ℝ) (ha : 0 < a0) (hb : 0 < b) (hd : 0 < d) :
    ∃ upper lower : ℝ, ResponseBranch (a0*d) b 0 upper ∧
      ResponseBranch (a0*(-d)) b (magnetization a0 b c (c-d)) lower ∧ upper/lower = 2 := by
  refine ⟨1/(a0*d), 1/(2*a0*d), ?_, ?_, by field_simp⟩
  · simpa using susceptibility_above (c := c) (T := c+d) b ha (by linarith)
  · have hr := susceptibility_below f0 ha hb (show c-d < c by linarith)
      (minimum_attained f0 c (c-d) ha hb).1
    simpa using hr

/-- Signed real cube root (including negative fields). -/
def signedCubeRoot (x : ℝ) := if x < 0 then -((-x)^(1/3:ℝ)) else x^(1/3:ℝ)

/-- Field dependence on the critical isotherm. -/
theorem critical_isotherm {b : ℝ} (h m : ℝ) (hb : 0 < b) :
    equationOfState 0 b m = h ↔ m = signedCubeRoot (h/b) := by
  have hr (x : ℝ) (hx : 0 ≤ x) : (x^(1/3:ℝ))^3 = x := by
    simpa [one_div] using Real.rpow_inv_natCast_pow hx (by decide : 3 ≠ 0)
  have hc (x : ℝ) : (signedCubeRoot x)^3 = x := by
    unfold signedCubeRoot
    split_ifs with hx
    · rw [(by decide : Odd 3).neg_pow, hr _ (neg_nonneg.mpr hx.le), neg_neg]
    · exact hr _ (le_of_not_gt hx)
  simp only [equationOfState, zero_mul, zero_add]
  rw [mul_comm b, ← eq_div_iff hb.ne']
  rw [← (show Odd 3 by decide).pow_inj (a := m) (b := signedCubeRoot (h/b)), hc]

/-- On the ordered branch the condensation energy is exactly m²/(8 chi).
Its quadratic temperature power gives the Rushbrooke equality for the jump (alpha = 0),
the square-root order parameter and the simple susceptibility pole. -/
theorem rushbrooke_scaling {a0 b c T : ℝ} (f0 : ℝ) (ha : 0 < a0) (hb : 0 < b) (ht : T < c) :
    ∃ chi : ℝ, ResponseBranch (a0*(T-c)) b (magnetization a0 b c T) chi ∧
      f0 - minimumEnergy f0 a0 b c T = magnetization a0 b c T ^ 2 / (8*chi) ∧
      (0:ℝ) + 2*(1/2) + 1 = 2 := by
  refine ⟨_, susceptibility_below f0 ha hb ht (minimum_attained f0 c T ha hb).1, ?_, by norm_num⟩
  rw [minimumEnergy, ite_eq_left ht, magnetization,
    Real.sq_sqrt (mul_nonneg (div_nonneg ha.le hb.le) (sub_nonneg.mpr ht.le))]
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  ring

open Chemlib.StatisticalMechanics
open MeanFieldMagnetization

/-- Temperature-dependent quadratic and quartic coefficients of the Weiss Taylor polynomial. -/
def weissQuadratic (beta K : ℝ) := K*(1-beta*K)

/-- Quartic term of the Weiss expansion. -/
def weissQuartic (beta K : ℝ) := K*(beta*K)^3/3

private theorem weiss_derivatives {beta : ℝ} (K : ℝ) (hn : beta ≠ 0) :
    let F := mfFreeEnergy beta K 0
    deriv F 0 = 0 ∧ iteratedDeriv 2 F 0 = weissQuadratic beta K ∧
    iteratedDeriv 3 F 0 = 0 ∧ iteratedDeriv 4 F 0 = 6*weissQuartic beta K := by
  let q := beta*K
  let u (x : ℝ) := tanh (q*x)
  have hu (x : ℝ) : HasDerivAt u ((1-u x^2)*q) x := by
    simpa [u, Function.comp_def] using
      (hasDerivAt_tanh (q*x)).comp x ((hasDerivAt_id x).const_mul q)
  have hd1 : deriv (mfFreeEnergy beta K 0) = fun x => K*(x-u x) := by
    funext x
    simpa [q, u, mul_assoc] using (mfFreeEnergy_hasDerivAt beta K 0 x hn).deriv
  have hd2 : iteratedDeriv 2 (mfFreeEnergy beta K 0) =
      fun x => K*(1-(1-u x^2)*q) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd1]
    exact funext fun x => (((hasDerivAt_id x).sub (hu x)).const_mul K).deriv
  have hd3 : iteratedDeriv 3 (mfFreeEnergy beta K 0) =
      fun x => (2*K*q^2)*(u x*(1-u x^2)) := by
    rw [iteratedDeriv_succ, hd2]
    funext x
    have hd := ((((((hu x).pow 2).const_sub 1).mul_const q).const_sub 1).const_mul K).deriv
    simp only [Pi.pow_apply] at hd
    rw [hd]
    ring
  have hd4 := (((hu 0).mul (((hu 0).pow 2).const_sub 1)).const_mul (2*K*q^2)).deriv
  simp only [Pi.mul_apply, Pi.pow_apply] at hd4
  dsimp only
  rw [hd1, hd2, hd3, iteratedDeriv_succ, hd3, hd4]
  simp [weissQuadratic, weissQuartic, u, q]
  ring

/-- The quartic polynomial approximates the actual log-cosh free energy with a
two-sided Peano remainder in magnetization, at every nonzero inverse temperature. -/
theorem weiss_quartic_expansion {beta : ℝ} (K : ℝ) (hn : beta ≠ 0) :
    (fun m => mfFreeEnergy beta K 0 m -
      freeEnergy (mfFreeEnergy beta K 0 0) (weissQuadratic beta K) (weissQuartic beta K) 0 m)
      =o[𝓝 0] (fun m : ℝ => m^4) := by
  have hs : ContDiff ℝ 4 (mfFreeEnergy beta K 0) := by
    unfold mfFreeEnergy
    fun_prop (disch := intro x; positivity)
  obtain ⟨h1,h2,h3,h4⟩ := weiss_derivatives K hn
  have ht (m : ℝ) : taylorWithinEval (mfFreeEnergy beta K 0) 4 univ 0 m =
      freeEnergy (mfFreeEnergy beta K 0 0) (weissQuadratic beta K) (weissQuartic beta K) 0 m := by
    norm_num [taylorWithinEval_succ, taylor_within_zero_eval, iteratedDerivWithin_univ,
      iteratedDeriv_one, h1, h2, h3, h4, Nat.factorial, freeEnergy, smul_eq_mul]
    ring
  simpa only [ht, sub_zero] using taylor_isLittleO_univ (x₀ := 0) (n := 4) hs

/-- For exchange K = k Tc, the quadratic coefficient crosses zero with slope k,
and the quartic coefficient in the b m⁴ / 4 convention equals k Tc / 3. -/
theorem weiss_critical_coefficients {k c : ℝ} (hk : 0 < k) (hc : 0 < c) :
    weissQuadratic (k*c)⁻¹ (k*c) = 0 ∧
    HasDerivAt (fun T => weissQuadratic (k*T)⁻¹ (k*c)) k c ∧
    weissQuartic (k*c)⁻¹ (k*c) = k*c/3 ∧ 0 < k*c/3 := by
  have hn := (mul_pos hk hc).ne'
  refine ⟨by rw [weissQuadratic, inv_mul_cancel₀ hn]; ring, ?_,
    by rw [weissQuartic, inv_mul_cancel₀ hn]; ring, by positivity⟩
  have hd := (((((hasDerivAt_id c).const_mul k).inv hn).mul_const (k*c)).const_sub 1).const_mul
      (k*c)
  apply hd.congr_deriv
  dsimp
  field_simp

/-- The jump predicted by the critical Weiss Taylor coefficients, per spin. -/
theorem weiss_heatCapacity_jump {k c : ℝ} (f0 : ℝ) (hk : 0 < k) (hc : 0 < c) :
    let a0 := deriv (fun T => weissQuadratic (k*T)⁻¹ (k*c)) c
    let b := weissQuartic (k*c)⁻¹ (k*c)
    Tendsto (heatCapacity f0 a0 b c) (𝓝[<] c) (𝓝 (3*k/2)) ∧
    Tendsto (heatCapacity f0 a0 b c) (𝓝[>] c) (𝓝 0) := by
  obtain ⟨_, ha, hb, hp⟩ := weiss_critical_coefficients hk hc
  dsimp only
  rw [ha.deriv, hb]
  obtain ⟨hl,hr,_⟩ := heatCapacity_jump f0 hk hp hc
  rw [show k^2*c/(2*(k*c/3)) = 3*k/2 by field_simp] at hl
  exact ⟨hl,hr⟩

/-- The ratios of the full Weiss and Landau magnetizations, ordered susceptibilities
and positive-field critical isotherms all tend to one in physical units. -/
theorem weiss_scaling_amplitudes {k c : ℝ} (hk : 0 < k) (hc : 0 < c) :
    Tendsto (fun T => spontaneous (T/c) / magnetization k (k*c/3) c T)
      (𝓝[<] c) (𝓝 1) ∧
    Tendsto (fun T => MeanFieldMagnetization.susceptibility k c T (spontaneous (T/c)) /
      (1/(2*k*(c-T)))) (𝓝[<] c) (𝓝 1) ∧
    Tendsto (fun h => criticalMagnetization (h/(k*c)) / signedCubeRoot (h/(k*c/3)))
      (𝓝[>] 0) (𝓝 1) := by
  refine ⟨?_, ?_, ?_⟩
  · have hl := (magnetization_temperature_limit hc).div_const (sqrt 3)
    apply (show Tendsto _ _ (𝓝 (1:ℝ)) from by simpa using hl).congr'
    apply Eventually.of_forall
    intro T
    have h : k/(k*c/3)*(c-T) = 3*(1-T/c) := by field_simp
    simp only [magnetization, h, Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 3)]
    ring
  · have hl := (susceptibility_amplitude_below hk hc).const_mul (2*k)
    apply (show Tendsto _ _ (𝓝 (1:ℝ)) from by convert hl using 2; field_simp).congr'
    apply Eventually.of_forall
    intro T
    simp only [one_div, div_inv_eq_mul]
    ring
  · have h3 : (3:ℝ)^(1/3:ℝ) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
    have hl := (critical_isotherm_limit hk hc).div_const ((3:ℝ)^(1/3:ℝ))
    apply (show Tendsto _ _ (𝓝 (1:ℝ)) from by simpa [h3] using hl).congr'
    filter_upwards [self_mem_nhdsWithin] with h hh
    have hp : 0 < h/(k*c/3) := div_pos (show 0 < h from hh) (by positivity)
    have he : h/(k*c/3) = 3*(h/(k*c)) := by ring
    rw [signedCubeRoot, ite_eq_right hp.not_gt, he,
      Real.mul_rpow (by norm_num : (0:ℝ) ≤ 3) (div_nonneg (le_of_lt hh) (mul_pos hk hc).le)]
    simp only [one_div, div_div, mul_comm ((h/(k*c))^((3:ℝ)⁻¹))]

/-! ### The heat capacity of the untruncated Weiss free energy -/

private def weissArgument (c T : ℝ) := c * spontaneous (T/c) / T

private theorem reduced_mem {c T : ℝ} (hc : 0 < c) (ht : T ∈ Ioo 0 c) :
    T/c ∈ Ioo 0 1 := ⟨div_pos ht.1 hc, (div_lt_one hc).mpr ht.2⟩

private theorem weiss_solution {c T m : ℝ} (hc : 0 < c) (ht : T ∈ Ioo 0 c) (hm : 0 < m) :
    m = tanh (c*m/T) ↔ m = spontaneous (T/c) := by
  have hr := reduced_mem hc ht
  have hp := (spontaneous_mem hr).1
  have he := ordered_solutions (β := (T/c)⁻¹) (K := 1) hr (by simp) m
  simp only [SelfConsistent, one_mul, add_zero, inv_div] at he
  rw [show (c/T)*m = c*m/T by ring] at he
  simpa [show m ≠ -spontaneous (T/c) by linarith, hm.ne'] using he

private theorem weiss_tanh {c T : ℝ} (hc : 0 < c) (ht : T ∈ Ioo 0 c) :
    tanh (weissArgument c T) = spontaneous (T/c) :=
  ((weiss_solution hc ht (spontaneous_mem (reduced_mem hc ht)).1).mpr rfl).symm

/-- A zero inverse response denominator would give a zero field derivative in the
upstream response formula, contradicting differentiation of its own field equation. -/
private theorem weiss_den_ne {c T : ℝ} (hc : 0 < c) (ht : T ∈ Ioo 0 c) :
    T - c*(1-spontaneous (T/c)^2) ≠ 0 := by
  intro hz
  obtain ⟨M,_hM,he,hD⟩ := MeanFieldMagnetization.susceptibility_below (k := 1) one_pos hc ht
  simp only [MeanFieldMagnetization.susceptibility, hz, mul_zero, div_zero] at hD
  have hd := (((hD.const_mul c).add (hasDerivAt_id 0)).const_mul T⁻¹)
  have hd' := ((hasDerivAt_tanh _).comp 0 hd).congr_of_eventuallyEq
    (show M =ᶠ[𝓝 0] fun h => tanh (T⁻¹*(c*M h+h)) by
      filter_upwards [he] with t h using (by simpa only [SelfConsistent, one_mul] using h))
  have eq := hD.unique hd'
  simp only [mul_zero, zero_add, mul_one] at eq
  exact (mul_pos (sub_pos.mpr (tanh_sq_lt_one _)) (inv_pos.mpr ht.1)).ne' eq.symm

private theorem weiss_argument_derivative {c T : ℝ} (hc : 0 < c) (ht : T ∈ Ioo 0 c) :
    HasDerivAt (weissArgument c)
      (-(weissArgument c T) / (T-c*(1-spontaneous (T/c)^2))) T := by
  let x := weissArgument c T
  let W (y : ℝ) := c*tanh y/y
  have hx : 0 < x := div_pos (mul_pos hc (spontaneous_mem (reduced_mem hc ht)).1) ht.1
  have he : tanh x = spontaneous (T/c) := weiss_tanh hc ht
  have hw : W x = T := by
    unfold W
    rw [div_eq_iff hx.ne', he]
    dsimp [x, weissArgument]
    field_simp [ht.1.ne']
  let d := (c*(1-spontaneous (T/c)^2)-T)/x
  have hn := weiss_den_ne hc ht
  have hd : d ≠ 0 := div_ne_zero (sub_ne_zero.mpr (sub_ne_zero.mp hn).symm) hx.ne'
  have hW : HasStrictDerivAt W d x := by
    apply ContDiffAt.hasStrictDerivAt (n := 1) _ _ one_ne_zero
    · unfold W
      simp_rw [tanh_eq_sinh_div_cosh]
      fun_prop (disch := first | exact hx.ne' | exact (cosh_pos _).ne')
    · apply (((hasDerivAt_tanh x).const_mul c).div (hasDerivAt_id x) hx.ne').congr_deriv
      have hw' := (div_eq_iff hx.ne').mp hw
      change c*tanh x = T*x at hw'
      dsimp only [d, id_eq]
      rw [he] at hw' ⊢
      field_simp
      linarith
  let G := hW.localInverse W d x hd
  have hg : G T = x := hw ▸ (hW.eventually_left_inverse hd).self_of_nhds
  have hi : ∀ᶠ t in 𝓝 T, W (G t) = t := hw ▸ hW.eventually_right_inverse hd
  have hG : HasDerivAt G d⁻¹ T := hw ▸ (hW.to_localInverse hd).hasDerivAt
  have hp : ∀ᶠ t in 𝓝 T, 0 < G t := hG.continuousAt.eventually
    (Ioi_mem_nhds (show 0 < G T by rwa [hg]))
  have hloc : weissArgument c =ᶠ[𝓝 T] G := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2, hi, hp] with t hmem hwt hpos
    have heq := (div_eq_iff hpos.ne').mp hwt
    change c*tanh (G t) = t*G t at heq
    have hxt : c*tanh (G t)/t = G t := (div_eq_iff hmem.1.ne').mpr (by linarith only [heq])
    have hm := (weiss_solution hc hmem (tanh_pos hpos)).mp (by rw [hxt])
    simpa only [weissArgument, ← hm] using hxt
  apply (hG.congr_of_eventuallyEq hloc).congr_deriv
  simp only [d, inv_div]
  dsimp only [x]
  rw [← neg_sub T (c*(1-spontaneous (T/c)^2)), div_neg, neg_div]

/-- The original Weiss free energy evaluated at its equilibrium magnetization. -/
def weissEquilibriumEnergy (k c T : ℝ) := mfFreeEnergy (k*T)⁻¹ (k*c) 0
  (if T < c then spontaneous (T/c) else 0)

private def weissEntropyTerm (x : ℝ) := x*tanh x - log (2*cosh x)

private theorem log_partition_deriv (x : ℝ) :
    HasDerivAt (fun y => log (2*cosh y)) (tanh x) x := by
  apply (((Real.hasDerivAt_cosh x).const_mul 2).log (by positivity)).congr_deriv
  rw [tanh_eq_sinh_div_cosh]
  ring

private theorem weiss_entropy_deriv (x : ℝ) :
    HasDerivAt weissEntropyTerm (x*(1-tanh x^2)) x := by
  apply (((hasDerivAt_id x).mul (hasDerivAt_tanh x)).sub (log_partition_deriv x)).congr_deriv
  simp

private theorem stationary_path_deriv {X : ℝ → ℝ} {T v k c : ℝ} (hd : HasDerivAt X v T)
    (he : (c * (1 - tanh (X T) ^ 2) - T) * v = X T) :
    HasDerivAt (fun t => (k*c)*(tanh (X t))^2/2 - (k*t)*log (2*cosh (X t)))
      (k*weissEntropyTerm (X T)) T := by
  have hm := (hasDerivAt_tanh _).comp T hd
  have hl := (log_partition_deriv _).comp T hd
  have hm2 := ((hm.pow 2).const_mul (k*c)).div_const 2
  apply (hm2.sub (((hasDerivAt_id T).const_mul k).mul hl)).congr_deriv
  simp only [Function.comp_apply, id_eq, Nat.reduceSub, pow_one, Nat.cast_ofNat, mul_one,
    weissEntropyTerm]
  linear_combination k*tanh (X T) * he

private theorem weiss_energy_deriv {k c T : ℝ} (hk : 0 < k) (hc : 0 < c) (ht : T ∈ Ioo 0 c) :
    HasDerivAt (weissEquilibriumEnergy k c) (k*weissEntropyTerm (weissArgument c T)) T := by
  have hv : (c*(1-tanh (weissArgument c T)^2)-T) *
      (-weissArgument c T/(T-c*(1-spontaneous (T/c)^2))) = weissArgument c T := by
    rw [weiss_tanh hc ht, ← neg_sub T (c*(1-spontaneous (T/c)^2))]
    field_simp [weiss_den_ne hc ht]
  apply (stationary_path_deriv (weiss_argument_derivative hc ht) hv).congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with t hmem
  simp only [weissEquilibriumEnergy, ite_eq_left hmem.2, mfFreeEnergy, add_zero, inv_inv,
    weiss_tanh hc hmem]
  rw [show (k*t)⁻¹*(k*c*spontaneous (t/c)) = weissArgument c t by
      unfold weissArgument; field_simp [hk.ne', hmem.1.ne']]

private theorem weiss_heat_ordered {k c T : ℝ} (hk : 0 < k) (hc : 0 < c) (ht : T ∈ Ioo 0 c) :
    -T * iteratedDeriv 2 (weissEquilibriumEnergy k c) T =
      (k*c)^2/T * spontaneous (T/c)^2 * MeanFieldMagnetization.susceptibility k c T
        (spontaneous (T/c)) := by
  have he : deriv (weissEquilibriumEnergy k c) =ᶠ[𝓝 T] fun t => k*weissEntropyTerm (weissArgument c
      t) := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with t hmem using (weiss_energy_deriv hk hc hmem).deriv
  have hd := (((weiss_entropy_deriv _).comp T (weiss_argument_derivative hc ht)).const_mul k).deriv
  simp only [Function.comp_apply] at hd
  rw [iteratedDeriv_succ, iteratedDeriv_one, he.deriv_eq, hd, weiss_tanh hc ht]
  unfold weissArgument MeanFieldMagnetization.susceptibility
  field_simp [weiss_den_ne hc ht, ht.1.ne', hk.ne']

/-- One-sided heat capacities of the full log-cosh free energy on the equilibrium
branches. The exact Weiss model and its critical quartic expansion have the same jump. -/
theorem weiss_equilibrium_heatCapacity_jump {k c : ℝ} (hk : 0 < k) (hc : 0 < c) :
    let C := fun T => -T*iteratedDeriv 2 (weissEquilibriumEnergy k c) T
    Tendsto C (𝓝[<] c) (𝓝 (3*k/2)) ∧ Tendsto C (𝓝[>] c) (𝓝 0) := by
  have hsq := (magnetization_temperature_limit hc).pow 2
  have hchi := susceptibility_amplitude_below hk hc
  have hcoef : Tendsto (fun T : ℝ => (k*c)^2/T/c) (𝓝[<] c) (𝓝 ((k*c)^2/c/c)) :=
    ((tendsto_const_nhds.div (tendsto_id.mono_left nhdsWithin_le_nhds) hc.ne').div_const c)
  constructor
  · have hl := (hcoef.mul hsq).mul hchi
    apply (show Tendsto _ _ (𝓝 (3*k/2)) from by
      convert hl using 2
      rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
      field_simp).congr'
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds hc)] with t hlt hgt
    have ht : t ∈ Ioo 0 c := ⟨hgt,hlt⟩
    rw [weiss_heat_ordered hk hc ht]
    change (k*c)^2/t/c * (spontaneous (t/c)/sqrt (1-t/c))^2 *
      ((c-t)*MeanFieldMagnetization.susceptibility k c t (spontaneous (t/c))) = _
    have hs := sub_pos.mpr ((div_lt_one hc).mpr ht.2)
    rw [div_pow, Real.sq_sqrt hs.le]
    rw [show 1-t/c = (c-t)/c by field_simp]
    field_simp [(sub_pos.mpr ht.2).ne', hc.ne', ht.1.ne']
  · apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with T h
    have he : weissEquilibriumEnergy k c =ᶠ[𝓝 T] fun t => -k*log 2*t := by
      filter_upwards [Ioi_mem_nhds (show c < T from h)] with t ht
      simp [weissEquilibriumEnergy, (show c < t from ht).not_gt, mfFreeEnergy]
      ring
    rw [iteratedDeriv_succ, iteratedDeriv_one, he.deriv.deriv_eq,
      show deriv (fun t : ℝ => -k*log 2*t) = fun _ => -k*log 2 from
        funext fun t => by simp]
    simp

open Chemlib.Foundations.Premises CanonicalSystem

/-- With the independent lattice gas as reference, the ordered Landau minimum
lowers its grand potential by a quadratic term in the undercooling. -/
theorem lattice_ordered_minimum {V : Type*} [Fintype V] [LinearOrder V]
    (G : LatticeGas.Bonds V) (state : ThermalState) (mu : ℝ) {a0 b c : ℝ}
    (ha : 0 < a0) (hb : 0 < b) (ht : state.T < c) :
    freeEnergy (CanonicalEnsemble.freeEnergy (LatticeGas.ensemble G state 0 mu))
      (a0 * (state.T - c)) b 0 (magnetization a0 b c state.T) =
        -(state.R * state.T) * (Fintype.card V * log (1 + exp (1 / (state.R * state.T) * mu))) -
          a0 ^ 2 / (4 * b) * (c - state.T) ^ 2 := by
  rw [(minimum_attained _ c state.T ha hb).2, minimumEnergy, ite_eq_left ht,
    LatticeGas.independent_grandPotential]

end
end FormalChem.StatisticalMechanics.LandauTheory
