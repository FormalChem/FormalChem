module

public import Chemlib.Kinetics.LindemannFalloff

/-!
# Isothermal chain branching

At fixed temperature the initiation, branching and termination rates are constant.
Growth means unbounded concentration in infinite time. A constant initiation source
changes both the critical trajectory and the induction-time limit. The pressure
model assumes fixed composition and bath concentration proportional to pressure.
The coupled model tracks radicals and a precursor that releases secondary radicals.

Semenov, *Chemical Kinetics and Chain Reactions* (1935), Ch. 2.

## Physical Scope
- Quantities use the units and types declared by this module.
- Positivity and regularity hypotheses mark its admissible regime.
- Equations follow the stated coordinates and constitutive conventions.
- Results cover the finite or asymptotic regime in their hypotheses.
- Behavior outside those hypotheses is not inferred by these results.
-/

@[expose] public section

namespace FormalChem.Kinetics.ChainBranching

open Chemlib.Kinetics
noncomputable section
open Filter Topology Set

/-- Net branching rate after losses. -/
def netRate (f g : ℝ) := f - g

/-- The net rate depends continuously on branching and loss rates. -/
theorem netRate_continuous : Continuous (fun p : ℝ × ℝ => netRate p.1 p.2) :=
  continuous_fst.sub continuous_snd

/-- Criticality occurs when branching balances loss. -/
theorem critical_iff (f g : ℝ) : netRate f g = 0 ↔ f = g := sub_eq_zero

/-- Radical balance with initial concentration at time zero. -/
def IsSolution (w r initial : ℝ) (n : ℝ → ℝ) : Prop :=
  n 0 = initial ∧ ∀ t, HasDerivAt n (w + r * n t) t

/-- Explicit concentration for constant initiation and net branching. -/
def concentration (w r initial : ℝ) : ℝ → ℝ :=
  if r = 0 then fun t => initial + w * t
  else fun t => (initial + w / r) * Real.exp (r * t) - w / r

private theorem expRateDeriv (r t : ℝ) :
    HasDerivAt (fun s => Real.exp (r * s)) (Real.exp (r * t) * r) t := by
  simpa using ((hasDerivAt_id t).const_mul r).exp

/-- The explicit concentration solves the initial value problem. -/
theorem concentration_isSolution (w r initial : ℝ) :
    IsSolution w r initial (concentration w r initial) := by
  constructor
  · by_cases hr : r = 0 <;> simp [concentration, hr]
  · intro t
    by_cases hr : r = 0
    · subst r
      simpa [concentration] using ((hasDerivAt_id t).const_mul w).const_add initial
    · simp only [concentration, ite_eq_right hr]
      apply (((expRateDeriv r t).const_mul (initial + w / r)).sub_const (w / r)).congr_deriv
      field_simp
      ring

/-- The difference of any two trajectories has a constant integrating factor product. -/
theorem solution_iff {w r initial : ℝ} {n : ℝ → ℝ} :
    IsSolution w r initial n ↔ n = concentration w r initial := by
  refine ⟨fun h => ?_, fun e => e ▸ concentration_isSolution ..⟩
  let u := concentration w r initial
  have hu : IsSolution w r initial u := concentration_isSolution ..
  let d := fun t => (n t - u t) * Real.exp (-r * t)
  have hd (t : ℝ) : HasDerivAt d 0 t := by
    apply (((h.2 t).fun_sub (hu.2 t)).fun_mul (expRateDeriv (-r) t)).congr_deriv
    ring
  funext t
  have hc := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
    (fun s => (hd s).deriv) t 0
  change (n t - u t) * Real.exp (-r * t) = (n 0 - u 0) * _ at hc
  rw [h.1, hu.1, sub_self, zero_mul] at hc
  exact sub_eq_zero.mp ((mul_eq_zero.mp hc).resolve_right (Real.exp_pos _).ne')

/-- Steady concentration in the subcritical regime. -/
def steadyState (w r : ℝ) := w / (-r)

/-- Subcritical concentration is an exponential relaxation to equilibrium. -/
theorem subcritical_formula {w r initial : ℝ} (hr : r < 0) (t : ℝ) :
    concentration w r initial t =
      steadyState w r + (initial - steadyState w r) * Real.exp (r * t) := by
  simp only [concentration, ite_eq_right hr.ne, steadyState, div_neg]
  ring

/-- The steady balance uniquely determines the subcritical concentration. -/
theorem subcritical_steady_state {w f g : ℝ} (hw : 0 < w) (h : f < g) :
    steadyState w (netRate f g) = w / (g - f) ∧ 0 < steadyState w (netRate f g) ∧
    ∀ n : ℝ, w + netRate f g * n = 0 ↔ n = steadyState w (netRate f g) := by
  have hr : netRate f g < 0 := sub_neg.mpr h
  refine ⟨by simp [steadyState, netRate], div_pos hw (neg_pos.mpr hr), fun n => ?_⟩
  rw [steadyState, eq_div_iff (neg_ne_zero.mpr hr.ne)]
  constructor <;> intro e <;> linarith only [e]

/-- The subcritical solution converges to its steady state. -/
theorem subcritical_limit {w r initial : ℝ} (hr : r < 0) :
    Tendsto (concentration w r initial) atTop (𝓝 (steadyState w r)) := by
  simp_rw [funext (subcritical_formula (w := w) (initial := initial) hr)]
  have he := Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg hr)
  simpa [Function.comp_def] using
    (he.const_mul (initial - steadyState w r)).const_add (steadyState w r)

/-- The initial displacement determines the direction of relaxation. -/
theorem subcritical_monotone {w r initial : ℝ} (hr : r < 0) :
    (initial ≤ steadyState w r → Monotone (concentration w r initial)) ∧
    (steadyState w r ≤ initial → Antitone (concentration w r initial)) := by
  have he {x y : ℝ} (h : x ≤ y) : Real.exp (r * y) ≤ Real.exp (r * x) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left h hr.le)
  constructor <;> intro h x y hxy <;> simp only [subcritical_formula hr]
  · exact add_le_add_right (mul_le_mul_of_nonpos_left (he hxy) (sub_nonpos.mpr h)) _
  · exact add_le_add_right (mul_le_mul_of_nonneg_left (he hxy) (sub_nonneg.mpr h)) _

/-- At criticality positive initiation gives unbounded linear growth. -/
theorem critical_growth {w initial : ℝ} (hw : 0 < w) :
    (∀ t, concentration w 0 initial t = initial + w * t) ∧
    Tendsto (concentration w 0 initial) atTop atTop := by
  constructor
  · intro t
    simp [concentration]
  · simpa [concentration] using
      tendsto_atTop_add_const_left atTop initial (tendsto_id.const_mul_atTop hw)

/-- Supercritical branching gives unbounded growth. -/
theorem supercritical_growth {w r initial : ℝ} (hw : 0 < w) (hr : 0 < r) (hi : 0 ≤ initial) :
    (∀ t, concentration w r initial t = (initial + w / r) * Real.exp (r * t) - w / r) ∧
    StrictMono (concentration w r initial) ∧ Tendsto (concentration w r initial) atTop atTop := by
  have ha := add_pos_of_nonneg_of_pos hi (div_pos hw hr)
  simp only [concentration, ite_eq_right hr.ne']
  refine ⟨fun _ => trivial, fun x y h => ?_, ?_⟩
  · exact sub_lt_sub_right (mul_lt_mul_of_pos_left
      (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left h hr)) ha) _
  · have he := Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hr)
    simpa [Function.comp_def, sub_eq_add_neg] using
      tendsto_atTop_add_const_right atTop (-(w / r)) (he.const_mul_atTop ha)

/-- The boundary separates finite relaxation from unbounded long-time growth. -/
theorem runaway_iff {w initial r : ℝ} (hw : 0 < w) (hi : 0 ≤ initial) :
    Tendsto (concentration w r initial) atTop atTop ↔ 0 ≤ r := by
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · exact iff_of_false (not_tendsto_atTop_of_tendsto_nhds (subcritical_limit hr)) hr.not_ge
  · exact iff_of_true (critical_growth hw).2 le_rfl
  · exact iff_of_true (supercritical_growth hw hr hi).2.2 hr.le

/-- It is the indicator of unbounded growth that jumps. The subcritical
steady states themselves diverge as the boundary is approached. -/
theorem runaway_indicator_discontinuous {w initial : ℝ} (hw : 0 < w) (hi : 0 ≤ initial) :
    ¬ ContinuousAt ({r : ℝ | Tendsto (concentration w r initial) atTop atTop}.indicator
      (fun _ => (1 : ℝ))) 0 := by
  classical
  have he : {r : ℝ | Tendsto (concentration w r initial) atTop atTop} = Ici 0 := by
    ext r
    exact runaway_iff hw hi
  rw [he]
  intro h
  have ht := h.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio 0))
  have hleft : Tendsto ((Ici (0 : ℝ)).indicator (fun _ => (1 : ℝ))) (𝓝[<] 0) (𝓝 0) := by
    apply (tendsto_const_nhds (x := (0 : ℝ))).congr'
    filter_upwards [self_mem_nhdsWithin] with r hr
    simp [not_le.mpr (show r < 0 from hr)]
  have := tendsto_nhds_unique ht hleft
  simp at this

/-- The subcritical steady state diverges on approach to criticality. -/
theorem steadyState_diverges {w : ℝ} (hw : 0 < w) :
    Tendsto (steadyState w) (𝓝[<] 0) atTop := by
  have hn : Tendsto (fun r : ℝ => -r) (𝓝[<] 0) (𝓝[>] 0) := by
    simpa using (tendsto_neg_nhdsLT (a := (0 : ℝ)))
  exact ((tendsto_inv_nhdsGT_zero.comp hn).const_mul_atTop hw)

/-- Induction time for constant positive initiation and zero initial radicals. -/
def inductionTime (w r threshold : ℝ) :=
  if r = 0 then threshold / w else Real.log (1 + r * threshold / w) / r

/-- The induction time characterizes threshold attainment from zero. -/
theorem induction_hits_iff {w r threshold : ℝ} (hw : 0 < w)
    (hd : 0 < 1 + r * threshold / w) (t : ℝ) :
    concentration w r 0 t = threshold ↔ t = inductionTime w r threshold := by
  by_cases hr : r = 0
  · subst r
    simp [concentration, inductionTime, eq_div_iff hw.ne', mul_comm]
  simp only [concentration, inductionTime, ite_eq_right hr, zero_add, eq_div_iff hr]
  have hexp : w / r * Real.exp (r * t) - w / r = threshold ↔
      Real.exp (r * t) = 1 + r * threshold / w := by
    constructor <;> intro h <;> field_simp [hr, hw.ne'] at h ⊢ <;> linarith only [h]
  rw [hexp, ← Real.exp_log hd, Real.exp_injective.eq_iff]
  simp [mul_comm]

/-- The admissible induction time is positive. -/
theorem inductionTime_pos {w r threshold : ℝ} (hw : 0 < w) (hc : 0 < threshold)
    (hd : 0 < 1 + r * threshold / w) : 0 < inductionTime w r threshold := by
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · simp only [inductionTime, ite_eq_right hr.ne]
    have hn := div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hr hc) hw
    exact div_pos_of_neg_of_neg (Real.log_neg hd (by linarith)) hr
  · simpa [inductionTime] using div_pos hc hw
  · simp only [inductionTime, ite_eq_right hr.ne']
    exact div_pos (Real.log_pos (by linarith [div_pos (mul_pos hr hc) hw])) hr

/-- A subcritical threshold must lie below the steady concentration. -/
theorem subcritical_threshold_domain {w r threshold : ℝ} (hw : 0 < w) (hr : r < 0) :
    0 < 1 + r * threshold / w ↔ threshold < steadyState w r := by
  rw [steadyState, lt_div_iff₀ (neg_pos.mpr hr)]
  rw [← neg_lt_iff_pos_add, ← neg_div, div_lt_iff₀ hw]
  constructor <;> intro h <;> linarith only [h]

/-- Turning off net branching leaves a finite induction time when initiation persists. -/
theorem inductionTime_continuous_at_zero {w : ℝ} (threshold : ℝ) :
    ContinuousAt (fun r => inductionTime w r threshold) 0 := by
  have hd : HasDerivAt (fun r : ℝ => Real.log (1 + r * threshold / w)) (threshold / w) 0 := by
    simpa using ((((hasDerivAt_id (0 : ℝ)).mul_const threshold).div_const w).const_add 1).log
      (by simp)
  rw [continuousAt_iff_punctured_nhds]
  simp only [inductionTime, ↓reduceIte]
  apply hd.tendsto_slope.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  have h : r ≠ 0 := hr
  simp [slope_fun_def_field, h]

/-- Threshold time for homogeneous exponential growth. -/
def homogeneousInductionTime (initial threshold r : ℝ) := Real.log (threshold / initial) / r

/-- Threshold attainment characterizes the homogeneous induction time. -/
theorem homogeneous_hits_iff {initial threshold r : ℝ} (hi : 0 < initial)
    (hc : initial < threshold) (hr : 0 < r) (t : ℝ) :
    concentration 0 r initial t = threshold ↔ t = homogeneousInductionTime initial threshold r := by
  simp only [concentration, ite_eq_right hr.ne', zero_div, add_zero, sub_zero,
      homogeneousInductionTime,
    eq_div_iff hr.ne']
  rw [mul_comm initial, ← eq_div_iff hi.ne', ← Real.exp_log (div_pos (hi.trans hc) hi),
    Real.exp_injective.eq_iff]
  simp [mul_comm]

/-- The homogeneous induction time diverges as positive net growth vanishes. -/
theorem homogeneous_induction_diverges {initial threshold : ℝ} (hi : 0 < initial)
    (hc : initial < threshold) :
    Tendsto (homogeneousInductionTime initial threshold) (𝓝[>] 0) atTop :=
  tendsto_inv_nhdsGT_zero.const_mul_atTop (Real.log_pos ((one_lt_div hi).mpr hc))

/-- Fixed-temperature slice. The coefficients may be evaluated at any temperature. -/
def pressureRate (b w k p : ℝ) := b * p - w / p - k * p ^ 2

/-- At fixed composition both bath concentration and excited partner concentration
scale with pressure. The collisional loss of that pair then scales quadratically. -/
theorem pressure_stabilization (rates : LindemannFalloff.RateConstants)
    (b w bath partner p : ℝ) :
    pressureRate b w (rates.kr * bath * partner) p =
      b * p - w / p - LindemannFalloff.deactivationFlux rates (bath * p) (partner * p) := by
  unfold pressureRate LindemannFalloff.deactivationFlux
  ring

/-- In the upstream balance with zero free reactant, the generator's first
component measures precisely the collisional return of the excited partner. -/
theorem pressureRate_from_generator (rates : LindemannFalloff.RateConstants)
    (b w bath partner p : ℝ) :
    pressureRate b w (rates.kr * bath * partner) p = b * p - w / p -
      ((LindemannFalloff.generator rates (bath * p)).mulVec ![0, partner * p]) 0 := by
  rw [pressure_stabilization, LindemannFalloff.generator_mulVec]
  simp [LindemannFalloff.reactantBalance, LindemannFalloff.activationFlux]

private def cubic (b w k p : ℝ) := p ^ 2 * (b - k * p) - w

private theorem pressure_eq_div (b w k : ℝ) {p : ℝ} (hp : 0 < p) :
    pressureRate b w k p = cubic b w k p / p := by
  unfold pressureRate cubic
  field_simp
  ring

private def peak (b k : ℝ) := 2 * b / (3 * k)

private theorem peak_pos {b k : ℝ} (hb : 0 < b) (hk : 0 < k) : 0 < peak b k := by
  unfold peak
  positivity

private theorem cubic_peak (b w : ℝ) {k : ℝ} (hk : 0 < k) :
    cubic b w k (peak b k) = (4 * b ^ 3 - 27 * w * k ^ 2) / (27 * k ^ 2) := by
  unfold cubic peak
  field_simp
  ring

private theorem cubic_monotonicity {b k : ℝ} (w : ℝ) (hk : 0 < k) (hb : 0 < b) :
    StrictMonoOn (cubic b w k) (Icc 0 (peak b k)) ∧
    StrictAntiOn (cubic b w k) (Ici (peak b k)) := by
  have hc : Continuous (cubic b w k) := by unfold cubic; fun_prop
  have hd (p : ℝ) : deriv (cubic b w k) p = p * (2 * b - 3 * k * p) := by
    have h := (((hasDerivAt_id p).pow 2).fun_mul
      ((hasDerivAt_id p).const_mul k |>.const_sub b)).sub_const w
    change deriv (fun x : ℝ => x ^ 2 * (b - k * x) - w) p = _
    apply (h.congr_deriv ?_).deriv
    dsimp
    ring
  constructor
  · apply strictMonoOn_of_deriv_pos (convex_Icc ..) hc.continuousOn
    intro p hp
    rw [interior_Icc] at hp
    have h := (lt_div_iff₀ (by positivity : 0 < 3 * k)).mp hp.2
    rw [hd]
    exact mul_pos hp.1 (by linarith only [h])
  · apply strictAntiOn_of_deriv_neg (convex_Ici _) hc.continuousOn
    intro p hp
    rw [interior_Ici] at hp
    have h : 2 * b < p * (3 * k) := (div_lt_iff₀ (by positivity : 0 < 3 * k)).mp hp
    rw [hd]
    exact mul_neg_of_pos_of_neg ((peak_pos hb hk).trans hp) (by linarith only [h])

private theorem cubic_le_peak {b w k p : ℝ} (hb : 0 < b) (hk : 0 < k) (hp : 0 ≤ p) :
    cubic b w k p ≤ cubic b w k (peak b k) := by
  obtain ⟨hm, ha⟩ := cubic_monotonicity w hk hb
  have hz := (peak_pos hb hk).le
  rcases le_total p (peak b k) with h | h
  · exact hm.monotoneOn ⟨hp, h⟩ ⟨hz, le_rfl⟩ h
  · exact ha.antitoneOn self_mem_Ici h h

/-- Two positive simple crossings and the sign throughout the entire physical domain. -/
theorem two_pressure_limits {b w k : ℝ} (hb : 0 < b) (hw : 0 < w) (hk : 0 < k)
    (habove : 27 * w * k ^ 2 < 4 * b ^ 3) :
    ∃ p1 p2 : ℝ, 0 < p1 ∧ p1 < p2 ∧ ∀ p > 0,
      (pressureRate b w k p = 0 ↔ p = p1 ∨ p = p2) ∧
      (0 < pressureRate b w k p ↔ p1 < p ∧ p < p2) ∧
      (pressureRate b w k p < 0 ↔ p < p1 ∨ p2 < p) := by
  let q := cubic b w k
  let z := peak b k
  have hz : 0 < z := peak_pos hb hk
  have hzEnd : z < b / k := by
    dsimp [z, peak]
    rw [div_lt_div_iff₀ (by positivity) hk]
    nlinarith [mul_pos hb hk]
  have h0 : q 0 < 0 := by simpa [q, cubic] using hw
  have hEnd : q (b / k) < 0 := by
    have h : k * (b / k) = b := by field_simp
    simpa [q, cubic, h] using hw
  have htop : 0 < q z := by
    dsimp [q, z]
    rw [cubic_peak b w hk]
    exact div_pos (sub_pos.mpr habove) (by positivity)
  have hq : Continuous q := by unfold q cubic; fun_prop
  obtain ⟨x, hx, hex⟩ := intermediate_value_Icc hz.le hq.continuousOn
    (show 0 ∈ Icc (q 0) (q z) from ⟨h0.le, htop.le⟩)
  obtain ⟨y, hy, hey⟩ := intermediate_value_Icc' hzEnd.le hq.continuousOn
    (show 0 ∈ Icc (q (b / k)) (q z) from ⟨hEnd.le, htop.le⟩)
  have hx0 : 0 < x := hx.1.lt_of_ne (fun e => h0.ne (e ▸ hex))
  have hxz : x < z := hx.2.lt_of_ne (fun e => htop.ne' (e ▸ hex))
  have hzy : z < y := hy.1.lt_of_ne (fun e => htop.ne' (e ▸ hey))
  obtain ⟨hm, ha⟩ := cubic_monotonicity w hk hb
  refine ⟨x, y, hx0, hxz.trans hzy, fun p hp => ?_⟩
  rw [pressure_eq_div b w k hp, div_eq_zero_iff, div_pos_iff_of_pos_right hp,
    div_lt_iff₀ hp, zero_mul]
  change (q p = 0 ∨ p = 0 ↔ _) ∧ (0 < q p ↔ _) ∧ (q p < 0 ↔ _)
  rcases le_or_gt p z with h | h
  · have hp' : p ∈ Icc 0 z := ⟨hp.le, h⟩
    have h1 : q p < q x ↔ p < x := hm.lt_iff_lt hp' hx
    have h2 : q x < q p ↔ x < p := hm.lt_iff_lt hx hp'
    grind
  · have hp' : p ∈ Ici z := h.le
    have h1 : q p < q y ↔ y < p := ha.lt_iff_gt hp' hy.1
    have h2 : q y < q p ↔ p < y := ha.lt_iff_gt hy.1 hp'
    grind

/-- Below the pressure threshold the net rate is negative at every positive pressure. -/
theorem below_pressure_tip {b w k : ℝ} (hb : 0 < b) (hk : 0 < k)
    (hbelow : 4 * b ^ 3 < 27 * w * k ^ 2) {p : ℝ} (hp : 0 < p) : pressureRate b w k p < 0 := by
  rw [pressure_eq_div b w k hp, div_lt_iff₀ hp, zero_mul]
  apply (cubic_le_peak hb hk hp.le).trans_lt
  rw [cubic_peak b w hk]
  exact div_neg_of_neg_of_pos (sub_neg.mpr hbelow) (by positivity)

/-- At the tip the two roots coalesce and the rate is nonpositive on both sides. -/
theorem at_pressure_tip {b w k : ℝ} (hb : 0 < b) (hk : 0 < k)
    (htip : 4 * b ^ 3 = 27 * w * k ^ 2) {p : ℝ} (hp : 0 < p) :
    pressureRate b w k p ≤ 0 ∧ (pressureRate b w k p = 0 ↔ p = 2 * b / (3 * k)) := by
  have hz : cubic b w k (peak b k) = 0 := by rw [cubic_peak b w hk, htip]; simp
  have hmax := cubic_le_peak (w := w) hb hk hp.le
  rw [pressure_eq_div b w k hp]
  refine ⟨div_nonpos_of_nonpos_of_nonneg (hz ▸ hmax) hp.le, ?_⟩
  rw [div_eq_zero_iff]
  obtain ⟨hm, ha⟩ := cubic_monotonicity w hk hb
  change _ ↔ p = peak b k
  refine ⟨fun he => ?_, fun e => Or.inl (e ▸ hz)⟩
  have hq := (he.resolve_right hp.ne').trans hz.symm
  rcases le_total p (peak b k) with h | h
  · exact hm.injOn ⟨hp.le, h⟩ ⟨(peak_pos hb hk).le, le_rfl⟩ hq
  · exact ha.injOn h self_mem_Ici hq

/-- Radical and precursor balances. The off-diagonal coefficients describe
secondary radical release and precursor formation, respectively. -/
def CoupledBalance (u b c v : ℝ) (n s : ℝ → ℝ) : Prop :=
  ∀ t, HasDerivAt n (u * n t + b * s t) t ∧ HasDerivAt s (c * n t + v * s t) t

/-- Jacobian of the two-component branching system. -/
def jacobian (u b c v : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![u, b; c, v]

/-- The Jacobian acts by the two linearized balance equations. -/
theorem jacobian_mulVec (u b c v n s : ℝ) :
    (jacobian u b c v).mulVec ![n, s] = ![u * n + b * s, c * n + v * s] := by
  ext i
  fin_cases i <;> simp [jacobian, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private theorem jacobian_trace (u b c v : ℝ) : (jacobian u b c v).trace = u + v := by
  simp [jacobian, Matrix.trace, Fin.sum_univ_two]

private theorem jacobian_det (u b c v : ℝ) : (jacobian u b c v).det = u * v - b * c := by
  rw [jacobian, Matrix.det_fin_two_of]

private theorem jacobian_roots {b c : ℝ} (u v : ℝ) (hb : 0 < b) (hc : 0 < c) :
    ∃ lo hi : ℝ, lo < hi ∧ lo + hi = (jacobian u b c v).trace ∧
      lo * hi = (jacobian u b c v).det ∧
      ∀ z : ℝ, z ∈ spectrum ℝ (jacobian u b c v) ↔ z = lo ∨ z = hi := by
  let gap := Real.sqrt ((u - v) ^ 2 + 4 * b * c)
  have hd : 0 < (u - v) ^ 2 + 4 * b * c := add_pos_of_nonneg_of_pos (sq_nonneg _) (by positivity)
  have hg : 0 < gap := Real.sqrt_pos.mpr hd
  have hg2 : gap ^ 2 = (u - v) ^ 2 + 4 * b * c := Real.sq_sqrt hd.le
  let lo := (u + v - gap) / 2
  let hi := (u + v + gap) / 2
  have hs : lo + hi = (jacobian u b c v).trace := by rw [jacobian_trace]; dsimp [lo, hi]; ring
  have hp : lo * hi = (jacobian u b c v).det := by
    rw [jacobian_det]
    dsimp [lo, hi]
    linear_combination -hg2 / 4
  refine ⟨lo, hi, by dsimp [lo, hi]; linarith only [hg], hs, hp, fun z => ?_⟩
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot.def, Matrix.charpoly_fin_two]
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_mul, Polynomial.eval_C, ← hs, ← hp]
  rw [show z ^ 2 - (lo + hi) * z + lo * hi = (z - lo) * (z - hi) by ring, mul_eq_zero]
  simp only [sub_eq_zero]

/-- With positive coupling both eigenvalues are real. Positive spectral growth
and strict decay of every mode each have a trace/determinant characterization. -/
theorem trace_det_criterion {b c : ℝ} (u v : ℝ) (hb : 0 < b) (hc : 0 < c) :
    let j := jacobian u b c v
    ((∃ z : ℝ, z ∈ spectrum ℝ j ∧ 0 < z) ↔ 0 < j.trace ∨ j.det < 0) ∧
    ((∀ z : ℝ, z ∈ spectrum ℝ j → z < 0) ↔ j.trace < 0 ∧ 0 < j.det) := by
  dsimp only
  obtain ⟨lo, hi, hlt, hs, hp, hspec⟩ := jacobian_roots u v hb hc
  simp_rw [hspec, ← hs, ← hp, mul_neg_iff, mul_pos_iff]
  constructor
  · constructor
    · rintro ⟨z, rfl | rfl, hz⟩ <;> grind
    · intro h
      exact ⟨hi, Or.inr rfl, by grind⟩
  · constructor
    · intro h
      have hhi := h hi (Or.inr rfl)
      grind
    · rintro h z (rfl | rfl) <;> grind

private theorem eigenmode_balance {u b c v z : ℝ} (hz : (z - u) * (z - v) = b * c) :
    CoupledBalance u b c v (fun t => (z - v) * Real.exp (z * t)) (fun t => c *
        Real.exp (z * t)) := by
  intro t
  constructor
  · apply ((expRateDeriv z t).const_mul (z - v)).congr_deriv
    linear_combination Real.exp (z * t) * hz
  · apply ((expRateDeriv z t).const_mul c).congr_deriv
    ring

/-- Initially a unit radical seed with no precursor is consumed. Sufficient
precursor feedback nevertheless gives a trajectory with unbounded radical growth. -/
theorem delayed_runaway {u b c v : ℝ} (hu : u < 0) (hv : v < 0) (hb : 0 < b)
    (hc : 0 < c) (hfeedback : u * v < b * c) :
    ∃ n s : ℝ → ℝ, CoupledBalance u b c v n s ∧ n 0 = 1 ∧ s 0 = 0 ∧
      deriv n 0 < 0 ∧ Tendsto n atTop atTop := by
  obtain ⟨lo, hi, hlt, hs, hp, _⟩ := jacobian_roots u v hb hc
  rw [jacobian_trace] at hs
  rw [jacobian_det] at hp
  have hprod : lo * hi < 0 := by linarith
  have ⟨hlo, hhi⟩ : lo < 0 ∧ 0 < hi := by rcases mul_neg_iff.mp hprod with h | h <;> grind
  have hmhi := eigenmode_balance (u := u) (b := b) (c := c) (v := v) (z := hi)
    (by linear_combination hi * hs - hp)
  have hmlo := eigenmode_balance (u := u) (b := b) (c := c) (v := v) (z := lo)
    (by linear_combination lo * hs - hp)
  let n := fun t => ((hi - v) * Real.exp (hi * t) - (lo - v) * Real.exp (lo * t)) / (hi - lo)
  let s := fun t => (c * Real.exp (hi * t) - c * Real.exp (lo * t)) / (hi - lo)
  have hgap := sub_pos.mpr hlt
  have hbal : CoupledBalance u b c v n s := by
    intro t
    constructor
    · apply (((hmhi t).1.fun_sub (hmlo t).1).div_const (hi - lo)).congr_deriv
      dsimp [n, s]
      ring
    · apply (((hmhi t).2.fun_sub (hmlo t).2).div_const (hi - lo)).congr_deriv
      dsimp [n, s]
      ring
  have hn : n 0 = 1 := by simp [n, div_eq_iff hgap.ne']
  have hs0 : s 0 = 0 := by simp [s]
  refine ⟨n, s, hbal, hn, hs0, ?_, ?_⟩
  · simpa [((hbal 0).1).deriv, hn, hs0] using hu
  · have hfast := Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hhi)
    have hslow := Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg hlo)
    have hsum := (hfast.const_mul_atTop (sub_pos.mpr (hv.trans hhi))).atTop_add
      (hslow.const_mul (lo - v)).neg
    simpa [n, sub_eq_add_neg, Function.comp_def, div_eq_mul_inv] using
      hsum.atTop_mul_const (inv_pos.mpr hgap)

end
end FormalChem.Kinetics.ChainBranching
