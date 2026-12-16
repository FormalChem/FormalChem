import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Van der Waals equation, critical point and corresponding states

At fixed temperature the pure-fluid mean-field equation determines pressure as a
function of molar volume. Its two volume derivatives determine the critical state.
Below the critical temperature the positive-slope interval is part of the
unphysical loop of the homogeneous equation of state.

Reference: H. E. Stanley, Introduction to Phase Transitions and Critical Phenomena
(1971), Chapter 2.

## ModelAssumptions

- **Premise structure**: `ModelAssumptions (a b R : ℝ) : Prop` (no parent; 3 local fields: strict positivity of the attraction parameter `attraction_pos : 0 < a` [`Pa·m⁶·mol⁻²`], excluded molar volume `excludedVolume_pos : 0 < b` [`m³·mol⁻¹`], and molar gas constant `gasConstant_pos : 0 < R` [`J·mol⁻¹·K⁻¹`], with `T` in `K`, molar volume `V` in `m³·mol⁻¹`, and `pressure` in `Pa`).
- **Physical idealizations**: Encodes the homogeneous single-component van der Waals mean-field equation of state `pressure a b R T V = R * T / (V - b) - a / V ^ 2`, combining hard-core excluded volume `b` with a uniform mean-field attraction `-a / V^2`; excludes critical fluctuations (fixing the universal mean-field compressibility `Z_c = 3 / 8` in `critical_compressibility`), Maxwell equal-area phase coexistence (retaining the mechanically unstable subcritical spinodal interval `∂p/∂V > 0` in `subcritical_spinodal_interval`), and temperature-dependent intermolecular parameters.
- **Validity regime**: Applies on the physical fluid domain `b < V` (dimensionless `reducedVolume b V > 1 / 3` in `reducedVolume_gt_third`) and positive temperature `0 < T`, governed by the dimensionless reduced coordinates `reducedTemperature`, `reducedVolume`, and `reducedPressure` (`corresponding_states_equation`, `reducedPressure_eq`, `corresponding_states`): supercritical isotherms (`reducedTemperature > 1`, i.e., `T > 8 * a / (27 * R * b)`) are strictly decreasing on `(b, ∞)` (`supercritical_deriv_neg`, `supercritical_strictAntiOn`), the unique critical point sits at `T_c = 8 * a / (27 * R * b)`, `V_c = 3 * b`, `p_c = a / (27 * b^2)` (`isCritical_iff`, `existsUnique_criticalPoint`, `critical_constants_iff`, `modelAssumptions_bridge`), and subcritical isotherms (`0 < T < T_c`) exhibit an unstable spinodal interval containing `3 * b` (`subcritical_deriv_pos`, `subcritical_spinodal_interval`).
- **Failure modes**: Taking `V ≤ b` leaves the physical `b < V` branch so `pressure_hasDerivAt`, `pressure_deriv_hasDerivAt`, `supercritical_deriv_neg`, `reducedVolume_gt_third`, `corresponding_states_equation`, `reducedPressure_eq`, `corresponding_states`, and `IsCritical` no longer apply (the algebraic poles lie specifically at `V = b` and `V = 0`, where division-by-zero totalization collapses the singular term, whereas on `0 < V < b` both denominators are nonzero—e.g., `a = R = T = V = 1, b = 2` evaluates to `-2`—so `0 < V < b` exits the physical branch without triggering Lean division by zero); violating `attraction_pos`, `excludedVolume_pos`, or `gasConstant_pos` breaks `isCritical_iff`, `existsUnique_criticalPoint`, `critical_pressure`, `critical_compressibility`, `corresponding_states_equation`, and `modelAssumptions_bridge` (zero parameters collapse critical scales to `0` by totalization); and entering the subcritical regime `T < 8 * a / (27 * R * b)` breaks `supercritical_strictAntiOn` via `subcritical_deriv_pos` and `subcritical_spinodal_interval`.
- **Regime-independent results**: `pressure_hasDerivAt` and `pressure_deriv_hasDerivAt` require only `0 < b` and `b < V` (holding for arbitrary real `a`, `R`, and `T`, including subcritical or non-positive `T`); `reducedVolume_gt_third` requires only `0 < b` and `b < V`; `corresponding_states_equation`, `reducedPressure_eq`, and `corresponding_states` hold for all real `T` (supercritical, subcritical, or non-positive) given `ModelAssumptions a b R` and `b < V`; and `subcritical_deriv_pos` holds for all `T < 8 * a / (27 * R * b)` without requiring `0 < T`.
-/

namespace FormalChem.Thermodynamics.VanDerWaals

open Set
open scoped Topology
noncomputable section

/-- The attraction coefficient, excluded molar volume and gas constant are positive. -/
structure ModelAssumptions (a b R : ℝ) : Prop where
  attraction_pos : 0 < a
  excludedVolume_pos : 0 < b
  gasConstant_pos : 0 < R

theorem modelAssumptions_nonempty : Nonempty (ModelAssumptions 1 1 1) :=
  ⟨⟨one_pos, one_pos, one_pos⟩⟩

def pressure (a b R T V : ℝ) : ℝ := R * T / (V - b) - a / V ^ 2

/-- A physical stationary inflection is specified using the derivatives of the EOS. -/
def IsCritical (a b R T V : ℝ) : Prop :=
  0 < T ∧ b < V ∧ deriv (pressure a b R T) V = 0 ∧ deriv (deriv (pressure a b R T)) V = 0

variable {a b R T V : ℝ}

/-- Configurational molar Helmholtz free energy, up to an arbitrary purely
temperature-dependent ideal-gas kinetic term `c(T)`. The entropy and internal
energy below likewise refer only to the configurational contribution. -/
def helmholtzFreeEnergy (a b R T V : ℝ) : ℝ := -R * T * Real.log (V - b) - a / V

/-- Configurational molar entropy. -/
def vdwEntropy (b R V : ℝ) : ℝ := R * Real.log (V - b)

/-- Configurational molar internal energy from the mean-field attraction. -/
def vdwInternalEnergy (a V : ℝ) : ℝ := -a / V

theorem helmholtzFreeEnergy_hasDerivAt_volume (hb : 0 < b) (hV : b < V) :
    HasDerivAt (helmholtzFreeEnergy a b R T) (-pressure a b R T V) V := by
  have hi := hasDerivAt_id V
  have hlog := (hi.sub_const b).log (sub_pos.mpr hV).ne'
  have hatt := (hasDerivAt_const V a).div hi (hb.trans hV).ne'
  apply ((hlog.const_mul (-R * T)).sub hatt).congr_deriv
  simp only [pressure, id_eq]
  ring

theorem pressure_eq_neg_deriv_helmholtz (hb : 0 < b) (hV : b < V) :
    pressure a b R T V = -deriv (helmholtzFreeEnergy a b R T) V := by
  rw [(helmholtzFreeEnergy_hasDerivAt_volume hb hV).deriv, neg_neg]

theorem helmholtzFreeEnergy_hasDerivAt_temp :
    HasDerivAt (fun t => helmholtzFreeEnergy a b R t V) (-vdwEntropy b R V) T := by
  have h := ((hasDerivAt_id T).const_mul (-R)).mul_const (Real.log (V - b))
  apply (h.sub_const (a / V)).congr_deriv
  simp [vdwEntropy]

theorem helmholtz_legendre_internalEnergy :
    helmholtzFreeEnergy a b R T V + T * vdwEntropy b R V = vdwInternalEnergy a V := by
  unfold helmholtzFreeEnergy vdwEntropy vdwInternalEnergy
  ring

theorem vdwInternalEnergy_hasDerivAt_volume (hV : V ≠ 0) :
    HasDerivAt (vdwInternalEnergy a) (a / V ^ 2) V := by
  apply ((hasDerivAt_const V (-a)).div (hasDerivAt_id V) hV).congr_deriv
  simp

/-- On the fluid branch, `T (∂p/∂T)ᵥ - p` equals the volume derivative of
the internal energy. The temperature dependence alone is affine. -/
theorem thermodynamic_internal_pressure (_hb : 0 < b) (_hV : b < V) :
    T * deriv (fun t => pressure a b R t V) T - pressure a b R T V = a / V ^ 2 := by
  have hp : HasDerivAt (fun t => pressure a b R t V) (R / (V - b)) T := by
    simpa only [pressure, id_eq, mul_one] using
      ((((hasDerivAt_id T).const_mul R).div_const (V - b)).sub_const (a / V ^ 2))
  rw [hp.deriv, pressure]
  ring

theorem pressure_hasDerivAt (hb : 0 < b) (hV : b < V) :
    HasDerivAt (pressure a b R T) (2 * a / V ^ 3 - R * T / (V - b) ^ 2) V := by
  have hv := (hb.trans hV).ne'
  have hd := (sub_pos.mpr hV).ne'
  have hi := hasDerivAt_id V
  have h₁ := (hasDerivAt_const V (R * T)).div (hi.sub_const b) hd
  have h₂ := (hasDerivAt_const V a).div (hi.pow 2) (pow_ne_zero 2 hv)
  apply (h₁.sub h₂).congr_deriv
  simp only [id_eq, Pi.pow_apply, Nat.cast_ofNat]
  field_simp [hv, hd]
  ring

theorem pressure_deriv_hasDerivAt (hb : 0 < b) (hV : b < V) :
    HasDerivAt (deriv (pressure a b R T))
      (2 * R * T / (V - b) ^ 3 - 6 * a / V ^ 4) V := by
  have hv := (hb.trans hV).ne'
  have hd := (sub_pos.mpr hV).ne'
  have hi := hasDerivAt_id V
  have h₁ := (hasDerivAt_const V (2 * a)).div (hi.pow 3) (pow_ne_zero 3 hv)
  have h₂ := (hasDerivAt_const V (R * T)).div ((hi.sub_const b).pow 2) (pow_ne_zero 2 hd)
  apply HasDerivAt.congr_of_eventuallyEq (f := fun v => 2 * a / v ^ 3 - R * T / (v - b) ^ 2)
  · apply (h₁.sub h₂).congr_deriv
    simp only [id_eq, Pi.pow_apply, Nat.cast_ofNat]
    field_simp [hv, hd]
    ring
  · filter_upwards [lt_mem_nhds hV] with v hvb using (pressure_hasDerivAt hb hvb).deriv

theorem isCritical_iff (M : ModelAssumptions a b R) :
    IsCritical a b R T V ↔ T = 8 * a / (27 * R * b) ∧ V = 3 * b := by
  obtain ⟨ha, hb, hR⟩ := M
  constructor
  · rintro ⟨_, hV, h₁, h₂⟩
    have hv := (hb.trans hV).ne'
    have hd := (sub_pos.mpr hV).ne'
    rw [(pressure_hasDerivAt hb hV).deriv, sub_eq_zero] at h₁
    rw [(pressure_deriv_hasDerivAt hb hV).deriv, sub_eq_zero] at h₂
    have e₁ := (div_eq_div_iff (pow_ne_zero 3 hv) (pow_ne_zero 2 hd)).mp h₁
    have e₂ := (div_eq_div_iff (pow_ne_zero 3 hd) (pow_ne_zero 4 hv)).mp h₂
    -- Eliminate the common temperature term before cancelling the positive factors.
    have cancel : 2 * a * (V - b) ^ 2 * (3 * b - V) = 0 := by
      linear_combination 2 * V * e₁ + e₂
    have hvol : V = 3 * b := by
      have hz := (mul_eq_zero.mp cancel).resolve_left (by positivity)
      linarith
    subst V
    refine ⟨(eq_div_iff (by positivity)).mpr ?_, rfl⟩
    apply mul_right_cancel₀ (pow_ne_zero 2 hb.ne')
    linear_combination -e₁
  · rintro ⟨rfl, rfl⟩
    have hV : b < 3 * b := by linarith
    refine ⟨by positivity, hV, ?_, ?_⟩
    · rw [(pressure_hasDerivAt hb hV).deriv]
      field_simp [hb.ne', hR.ne', (sub_pos.mpr hV).ne']
      ring
    · rw [(pressure_deriv_hasDerivAt hb hV).deriv]
      field_simp [hb.ne', hR.ne', (sub_pos.mpr hV).ne']
      ring

theorem existsUnique_criticalPoint (M : ModelAssumptions a b R) :
    ∃! q : ℝ × ℝ, IsCritical a b R q.1 q.2 := by
  refine ⟨(8 * a / (27 * R * b), 3 * b), (isCritical_iff M).2 ⟨rfl, rfl⟩, ?_⟩
  intro q hq
  obtain ⟨hT, hV⟩ := (isCritical_iff M).1 hq
  exact Prod.ext hT hV

theorem critical_pressure (M : ModelAssumptions a b R) (hc : IsCritical a b R T V) :
    pressure a b R T V = a / (27 * b ^ 2) := by
  obtain ⟨rfl, rfl⟩ := (isCritical_iff M).1 hc
  unfold pressure
  have hd : 3 * b - b ≠ 0 := by linarith [M.excludedVolume_pos]
  field_simp [M.excludedVolume_pos.ne', M.gasConstant_pos.ne', hd]
  ring

theorem critical_constants_iff (M : ModelAssumptions a b R) (p : ℝ) :
    IsCritical a b R T V ∧ p = pressure a b R T V ↔
      T = 8 * a / (27 * R * b) ∧ V = 3 * b ∧ p = a / (27 * b ^ 2) := by
  constructor
  · rintro ⟨hc, rfl⟩
    exact ⟨((isCritical_iff M).1 hc).1, ((isCritical_iff M).1 hc).2, critical_pressure M hc⟩
  · rintro ⟨ht, hv, hp⟩
    have hc := (isCritical_iff M).2 ⟨ht, hv⟩
    exact ⟨hc, hp.trans (critical_pressure M hc).symm⟩

theorem critical_compressibility (M : ModelAssumptions a b R) (hc : IsCritical a b R T V) :
    pressure a b R T V * V / (R * T) = 3 / 8 := by
  rw [critical_pressure M hc]
  obtain ⟨rfl, rfl⟩ := (isCritical_iff M).1 hc
  field_simp [M.attraction_pos.ne', M.excludedVolume_pos.ne', M.gasConstant_pos.ne']

theorem supercritical_deriv_neg (M : ModelAssumptions a b R)
    (hT : 8 * a / (27 * R * b) < T) (hV : b < V) :
    deriv (pressure a b R T) V < 0 := by
  obtain ⟨ha, hb, hR⟩ := M
  have hv := hb.trans hV
  have ht := (div_lt_iff₀ (by positivity : 0 < 27 * R * b)).mp hT
  rw [(pressure_hasDerivAt hb hV).deriv, sub_neg]
  apply (div_lt_div_iff₀ (pow_pos hv 3) (pow_pos (sub_pos.mpr hV) 2)).2
  apply lt_of_mul_lt_mul_left (a := 27 * b) _ (by positivity)
  -- The gap 4 V^3 - 27 b (V - b)^2 factors into two nonnegative terms.
  have factor : 0 ≤ (V - 3 * b) ^ 2 * (4 * V - 3 * b) :=
    mul_nonneg (sq_nonneg _) (by linarith)
  linarith only [mul_lt_mul_of_pos_right ht (pow_pos hv 3),
    mul_nonneg (by positivity : 0 ≤ 2 * a) factor]

theorem supercritical_strictAntiOn (M : ModelAssumptions a b R) (hT : 8 * a / (27 * R * b) < T) :
    StrictAntiOn (pressure a b R T) (Ioi b) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioi b)
  · intro v hv
    exact (pressure_hasDerivAt M.excludedVolume_pos hv).continuousAt.continuousWithinAt
  · intro v hv
    exact supercritical_deriv_neg M hT (interior_subset hv)

theorem subcritical_deriv_pos (M : ModelAssumptions a b R) (hT : T < 8 * a / (27 * R * b)) :
    0 < deriv (pressure a b R T) (3 * b) := by
  obtain ⟨_, hb, hR⟩ := M
  have hV : b < 3 * b := by linarith
  have ht := (lt_div_iff₀ (by positivity : 0 < 27 * R * b)).mp hT
  rw [(pressure_hasDerivAt hb hV).deriv, sub_pos]
  apply (div_lt_div_iff₀ (pow_pos (sub_pos.mpr hV) 2) (pow_pos (by positivity) 3)).2
  linarith only [mul_lt_mul_of_pos_right ht (pow_pos hb 2)]

theorem subcritical_spinodal_interval (M : ModelAssumptions a b R) (_hT : 0 < T)
    (ht : T < 8 * a / (27 * R * b)) :
    ∃ l u : ℝ, 3 * b ∈ Ioo l u ∧ Ioo l u ⊆ {v | b < v ∧ 0 < deriv (pressure a b R T) v} := by
  have hV : b < 3 * b := by linarith [M.excludedVolume_pos]
  have hc := (pressure_deriv_hasDerivAt (a := a) (R := R) (T := T)
    M.excludedVolume_pos hV).continuousAt
  exact ((lt_mem_nhds hV).and (continuousAt_const.eventually_lt hc
    (subcritical_deriv_pos M ht))).exists_Ioo_subset

/-- Reduced coordinates use the scales identified by the critical-point equations. -/
def reducedVolume (b V : ℝ) : ℝ := V / (3 * b)
def reducedTemperature (a b R T : ℝ) : ℝ := T / (8 * a / (27 * R * b))
def reducedPressure (a b R T V : ℝ) : ℝ := pressure a b R T V / (a / (27 * b ^ 2))

theorem reducedVolume_gt_third (hb : 0 < b) (hV : b < V) : 1 / 3 < reducedVolume b V := by
  unfold reducedVolume
  apply (lt_div_iff₀ (by positivity)).2
  linarith

theorem corresponding_states_equation (M : ModelAssumptions a b R) (hV : b < V) :
    (reducedPressure a b R T V + 3 / reducedVolume b V ^ 2) * (3 * reducedVolume b V - 1) =
      8 * reducedTemperature a b R T := by
  unfold reducedPressure reducedVolume reducedTemperature pressure
  field_simp [M.attraction_pos.ne', M.excludedVolume_pos.ne', M.gasConstant_pos.ne',
    (M.excludedVolume_pos.trans hV).ne', (sub_pos.mpr hV).ne']
  ring

theorem reducedPressure_eq (M : ModelAssumptions a b R) (hV : b < V) :
    reducedPressure a b R T V =
      8 * reducedTemperature a b R T / (3 * reducedVolume b V - 1) - 3 / reducedVolume b V ^ 2 := by
  have hd : 3 * reducedVolume b V - 1 ≠ 0 := by
    linarith [reducedVolume_gt_third M.excludedVolume_pos hV]
  exact eq_sub_iff_add_eq.mpr ((eq_div_iff hd).2 (corresponding_states_equation M hV))

theorem corresponding_states {a' b' R' T' V' : ℝ} (M : ModelAssumptions a b R)
    (M' : ModelAssumptions a' b' R') (hV : b < V) (hV' : b' < V')
    (ht : reducedTemperature a b R T = reducedTemperature a' b' R' T')
    (hv : reducedVolume b V = reducedVolume b' V') :
    reducedPressure a b R T V = reducedPressure a' b' R' T' V' := by
  rw [reducedPressure_eq M hV, reducedPressure_eq M' hV', ht, hv]

theorem modelAssumptions_bridge (M : ModelAssumptions a b R) :
    ∃! q : ℝ × ℝ, IsCritical a b R q.1 q.2 ∧
      0 < pressure a b R q.1 q.2 ∧ 0 < R * q.1 ∧
      pressure a b R q.1 q.2 * q.2 / (R * q.1) = 3 / 8 := by
  obtain ⟨q, hq, unique⟩ := existsUnique_criticalPoint M
  have hp : 0 < pressure a b R q.1 q.2 := by
    rw [critical_pressure M hq]
    exact div_pos M.attraction_pos (mul_pos (by norm_num) (pow_pos M.excludedVolume_pos 2))
  exact ⟨q, ⟨hq, hp, mul_pos M.gasConstant_pos hq.1, critical_compressibility M hq⟩,
    fun x hx => unique x hx.1⟩

end
end FormalChem.Thermodynamics.VanDerWaals
