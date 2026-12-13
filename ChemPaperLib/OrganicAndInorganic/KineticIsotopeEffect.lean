/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
import ChemPaperLib.NuclearAndRadiochemistry.IsotopeAndStability
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Primary kinetic isotope effects in harmonic transition-state theory

Use energy units with hbar = k_B = 1. On each Born-Oppenheimer surface the
electronic energy and local force constant are shared by both isotopes. The
mass enters only in the kinetic term. The common transition-state prefactor
and electronic Boltzmann factor cancel in the rate ratio. All other modes
cancel, and tunneling is excluded. A real, stable transition-state mode has
positive curvature. A removed reaction coordinate has no partition factor;
it is represented by `none`, never by a zero-frequency oscillator.

The Bigeleisen-Mayer vibrational quotient contains a thermal excitation
factor in addition to the exponential of the net zero-point energy gap.
In the cold or high-frequency limit their ratio tends to one. At high
temperature the full quotient tends to sqrt(mD/mH) for a removed mode and
to one for a retained mode. The ZPE-only prediction tends to one in both
cases. Mass ordering alone cannot guarantee a normal effect: stiffening
at the transition state gives a strictly inverse effect.

Reference: Melander and Saunders, Reaction Rates of Isotopic Molecules
(1980), Ch. 2. For the symmetry argument see Westheimer (1961),
Chemical Reviews 61, 265-273, doi:10.1021/cr60211a004.

For the Westheimer comparison, a symmetric framework stretch has a
mass-independent squared-frequency contribution b > 0. Its hydrogen
displacement is proportional to the signed donor/acceptor imbalance x,
so its inverse-mass contribution to the squared frequency is c*x^2/m.
At balance the retained stretch has equal frequencies for H and D and
its partition factors cancel exactly. Away from balance they attenuate
the KIE. This projected-mode hypothesis is stronger than reflection
symmetry: an even curvature profile can give the opposite ordering.

## ModelAssumptions

- **Premise structure**: `ModelAssumptions` (10 local fields — `light`, `heavy`, `reactant`,
  `transition`, `temperature`, `light_pos`, `mass_order`, `transition_pos`, `softening`,
  `temperature_pos`; no parent).
- **Physical idealizations**: Isotopes share electronic surfaces and harmonic force constants.
  Only masses differ.
- **Validity regime**: Positive temperature, ordered positive masses and a softer retained
  transition mode define the normal-effect regime in reduced units.
- **Failure modes**: Identical masses give equal vibrational factors and remove the isotope
  contrast.
- **Regime-independent results**: Subtracting the two state gaps gives the net zero-point gap
  without any low-temperature limit.
-/

namespace ChemPaperLib.OrganicAndInorganic.KineticIsotopeEffect

noncomputable section

open Filter Set
open scoped Topology
open ChemPaperLib.NuclearAndRadiochemistry.IsotopeAndStability

/-- Harmonic potential with an electronic energy offset. -/
def potential (offset k x : ℝ) : ℝ := offset + k * x ^ 2 / 2

/-- Angular frequency from force constant and mass. -/
def frequency (k m : ℝ) : ℝ := Real.sqrt k / Real.sqrt m

/-- Harmonic zero-point energy in reduced units. -/
def zpe (k m : ℝ) : ℝ := frequency k m / 2

/-- The Hessian of the shared local potential and the oscillator equation. -/
theorem harmonic_forceLaw (offset x : ℝ) {k m : ℝ} (hk : 0 < k) (hm : 0 < m) :
    deriv (deriv (potential offset k)) x = k ∧ m * frequency k m ^ 2 = k := by
  have hd (y : ℝ) : HasDerivAt (potential offset k) (k * y) y := by
    apply (((((hasDerivAt_id y).pow 2).const_mul k).div_const 2).const_add offset).congr_deriv
    simp
    ring
  constructor
  · rw [show deriv (potential offset k) = fun y => k * y from funext fun y => (hd y).deriv]
    simp
  · rw [frequency, div_pow, Real.sq_sqrt hk.le, Real.sq_sqrt hm.le]
    field_simp

private theorem energy_pos {k m : ℝ} (hk : 0 < k) (hm : 0 < m) : 0 < zpe k m :=
  div_pos (div_pos (Real.sqrt_pos.2 hk) (Real.sqrt_pos.2 hm)) (by norm_num)

private theorem energy_order {k H D : ℝ} (hk : 0 < k) (hH : 0 < H) (hm : H < D) :
    zpe k D < zpe k H :=
  div_lt_div_of_pos_right (div_lt_div_of_pos_left (Real.sqrt_pos.2 hk)
    (Real.sqrt_pos.2 hH) (Real.sqrt_lt_sqrt hH.le hm)) (by norm_num)

/-- Denominator of the oscillator partition sum at reduced zero-point energy `x`. -/
def excitation (x : ℝ) : ℝ := 1 - Real.exp (-(2 * x))

/-- Quantum oscillator partition function at zero-point energy `e`. -/
def partition (e T : ℝ) : ℝ := Real.exp (-(e / T)) / excitation (e / T)

/-- Sum of the Boltzmann weights for the levels (2n+1)e, with ground energy e. -/
theorem harmonic_partition_sum {e T : ℝ} (he : 0 < e) (ht : 0 < T) :
    HasSum (fun n : ℕ => Real.exp (-((2 * n + 1) * e / T))) (partition e T) := by
  have hx := div_pos he ht
  have h := (hasSum_geometric_of_lt_one (Real.exp_pos (-(2 * (e / T)))).le
    (Real.exp_lt_one_iff.mpr (by linarith : -(2 * (e / T)) < 0))).mul_left (Real.exp (-(e / T)))
  convert h using 1
  · funext n
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    ring
  · simp [partition, excitation, div_eq_mul_inv]

/-- Partition factor of the retained mode, or one for an absent mode. -/
def statePartition (s : Option ℝ) (m T : ℝ) : ℝ :=
  s.elim 1 (fun k => partition (zpe k m) T)

/-- Transition-state rate including the vibrational partition ratio. -/
def rate (prefactor barrier r : ℝ) (s : Option ℝ) (m T : ℝ) : ℝ :=
  prefactor * Real.exp (-(barrier / T)) * statePartition s m T / partition (zpe r m) T

/-- The single-mode vibrational H/D factor at one stationary point. -/
def modeFactor (k H D T : ℝ) : ℝ := kieRatio 1 (zpe k H) (zpe k D) T

/-- Isotope factor of the retained transition mode, or one if absent. -/
def stateFactor (s : Option ℝ) (H D T : ℝ) : ℝ := s.elim 1 (fun k => modeFactor k H D T)

/-- Reactant isotope factor divided by the transition-state factor. -/
def kie (r : ℝ) (s : Option ℝ) (H D T : ℝ) : ℝ := modeFactor r H D T / stateFactor s H D T

/-- Light minus heavy zero-point energy for one mode. -/
def gap (k H D : ℝ) : ℝ := zpe k H - zpe k D

/-- Reactant zero-point isotope gap minus the transition-state gap. -/
def netGap (r : ℝ) (s : Option ℝ) (H D : ℝ) : ℝ :=
  gap r H D - s.elim 0 (fun k => gap k H D)

/-- Isotope effect from the net zero-point gap alone. -/
def zpeKIE (r : ℝ) (s : Option ℝ) (H D T : ℝ) : ℝ := Real.exp (netGap r s H D / T)

/-- Arrhenius rate with the electronic barrier shifted by the difference
between transition-state and reactant ground energies. -/
def groundRate (p b r : ℝ) (s : Option ℝ) (m T : ℝ) : ℝ :=
  p * Real.exp (-((b + s.elim 0 (fun k => zpe k m) - zpe r m) / T))

private theorem sinh_factor (x : ℝ) : 2 * Real.sinh x = Real.exp x * excitation x := by
  rw [Real.sinh_eq, excitation, mul_sub, ← Real.exp_add]
  rw [show x + -(2*x) = -x by ring]
  ring

private theorem partition_sinh (e T : ℝ) :
    partition e T = (2 * Real.sinh (e / T))⁻¹ := by
  rw [partition, sinh_factor, mul_inv_rev, Real.exp_neg, div_eq_mul_inv, mul_comm]

/-- The full partition-function quotient and the ground-state approximation
follow from the same electronic barrier and prefactor for both isotopes. -/
theorem bigeleisenMayer_rateRatio {p : ℝ} (hp : 0 < p) (b r : ℝ) (s : Option ℝ) (H D T : ℝ) :
    rate p b r s H T / rate p b r s D T = kie r s H D T ∧
    groundRate p b r s H T / groundRate p b r s D T = zpeKIE r s H D T := by
  constructor
  · cases s <;> simp [rate, statePartition, kie, stateFactor, modeFactor, kieRatio,
      partition_sinh, div_eq_mul_inv, mul_inv_rev, hp.ne', (Real.exp_pos _).ne', mul_comm,
      mul_left_comm, mul_assoc]
  · unfold groundRate zpeKIE
    rw [mul_div_mul_left _ _ hp.ne', ← Real.exp_sub]
    congr 1
    cases s <;> simp only [netGap, gap, Option.elim_some, Option.elim_none] <;> ring

private theorem mode_pos {k H D T : ℝ} (hk : 0 < k) (hH : 0 < H) (hD : 0 < D) (ht : 0 < T) :
    0 < modeFactor k H D T := by
  simp only [modeFactor, kieRatio, one_mul]
  exact div_pos (Real.sinh_pos_iff.2 (div_pos (energy_pos hk hH) ht))
    (Real.sinh_pos_iff.2 (div_pos (energy_pos hk hD) ht))

private theorem mode_strictMono {H D T : ℝ} (hH : 0 < H) (hm : H < D) (ht : 0 < T) :
    StrictMonoOn (fun k => modeFactor k H D T) (Ioi 0) := by
  have hanti := kieRatio_strictAnti_T (c := (1:ℝ)) zero_lt_one
    (energy_pos (k := 1) zero_lt_one (hH.trans hm)) (energy_order zero_lt_one hH hm)
  have equiv (k : ℝ) : modeFactor k H D T =
      kieRatio 1 (zpe 1 H) (zpe 1 D) (T / Real.sqrt k) := by
    simp only [modeFactor, kieRatio, zpe, frequency, Real.sqrt_one, one_mul]
    congr 2 <;> simp only [div_eq_mul_inv, mul_inv_rev, inv_inv] <;> ring
  intro x hx y hy hxy
  change modeFactor x H D T < modeFactor y H D T
  rw [equiv, equiv]
  exact hanti (div_pos ht (Real.sqrt_pos.2 hy)) (div_pos ht (Real.sqrt_pos.2 hx))
    (div_lt_div_of_pos_left ht (Real.sqrt_pos.2 hx) (Real.sqrt_lt_sqrt (le_of_lt hx) hxy))

/-- For a retained real mode, softening is necessary and sufficient. -/
theorem retained_normal_iff {r s H D T : ℝ} (hr : 0 < r) (hs : 0 < s)
    (hH : 0 < H) (hm : H < D) (ht : 0 < T) :
    1 < kie r (some s) H D T ↔ s < r :=
  (one_lt_div (mode_pos hs hH (hH.trans hm) ht)).trans ((mode_strictMono hH hm ht).lt_iff_lt hs hr)

/-- Explicit ordered masses with an inverse isotope effect for every positive temperature. -/
theorem stiffening_inverse {T : ℝ} (ht : 0 < T) : kie 1 (some 4) 1 4 T < 1 := by
  change modeFactor 1 1 4 T / modeFactor 4 1 4 T < 1
  apply (div_lt_one (mode_pos (k := 4) (H := 1) (D := 4)
    (by norm_num) (by norm_num) (by norm_num) ht)).2
  exact mode_strictMono (by norm_num) (by norm_num) ht (by norm_num) (by norm_num) (by norm_num)

/-- Ratio of light and heavy excitation denominators. -/
def thermal (k H D T : ℝ) : ℝ := excitation (zpe k H / T) / excitation (zpe k D / T)

private theorem mode_split (k H D T : ℝ) :
    modeFactor k H D T = Real.exp (gap k H D / T) * thermal k H D T := by
  simp only [modeFactor, kieRatio, one_mul, gap, sub_div, Real.exp_sub, thermal,
    div_mul_div_comm, ← sinh_factor]
  ring

/-- Exact factorization into the ground-state prediction and the excitation correction. -/
theorem kie_zpe_factorization (r : ℝ) (s : Option ℝ) (H D T : ℝ) :
    kie r s H D T = zpeKIE r s H D T *
      (thermal r H D T / s.elim 1 (fun k => thermal k H D T)) := by
  cases s <;> simp [kie, zpeKIE, netGap, stateFactor, mode_split, sub_div, Real.exp_sub,
    div_mul_div_comm]

private theorem exc_pos {x : ℝ} (hx : 0 < x) : 0 < excitation x :=
  sub_pos.2 (Real.exp_lt_one_iff.2 (by linarith))

/-- For a lost mode, even the positive ZPE-only prediction strictly underestimates the full KIE. -/
theorem removed_exceeds_zpe {r H D T : ℝ} (hr : 0 < r) (hH : 0 < H) (hm : H < D) (ht : 0 < T) :
    1 < zpeKIE r none H D T ∧ zpeKIE r none H D T < kie r none H D T := by
  have he := energy_order hr hH hm
  constructor
  · simpa [zpeKIE, netGap, gap] using Real.one_lt_exp_iff.2 (div_pos (sub_pos.2 he) ht)
  · rw [kie_zpe_factorization]
    simp only [Option.elim_none, div_one]
    apply (lt_mul_iff_one_lt_right (Real.exp_pos _)).2
    apply (one_lt_div (exc_pos (div_pos (energy_pos hr (hH.trans hm)) ht))).2
    apply sub_lt_sub_left (Real.exp_lt_exp.2 ?_) 1
    linarith [div_lt_div_of_pos_right he ht]

/-- All retained vibrational modes have positive curvature. -/
def stable (s : Option ℝ) : Prop := s.elim True (fun k => 0 < k)

private theorem excitation_cold {e : ℝ} (he : 0 < e) :
    Tendsto (fun T => excitation (e / T)) (𝓝[>] 0) (𝓝 1) := by
  have h := Real.tendsto_exp_atBot.comp
    (tendsto_inv_nhdsGT_zero.const_mul_atTop_of_neg (show -(2 * e) < 0 by linarith))
  have h' : Tendsto (fun t : ℝ => Real.exp (-(2 * (e / t)))) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Function.comp_def, neg_mul, div_eq_mul_inv, mul_assoc] using h
  simpa [excitation] using tendsto_const_nhds.sub h' (a := (1 : ℝ))

private theorem thermal_cold {k H D : ℝ} (hk : 0 < k) (hH : 0 < H) (hD : 0 < D) :
    Tendsto (thermal k H D) (𝓝[>] 0) (𝓝 1) := by
  unfold thermal
  simpa only [Pi.div_def, div_one] using (excitation_cold (energy_pos hk hH)).div
    (excitation_cold (energy_pos hk hD)) one_ne_zero

/-- Relative, not additive, error vanishes on cooling. This includes a removed mode. -/
theorem lowTemperature_zpe_limit {r H D : ℝ} {s : Option ℝ} (hr : 0 < r)
    (hs : stable s) (hH : 0 < H) (hD : 0 < D) :
    Tendsto (fun T => kie r s H D T / zpeKIE r s H D T) (𝓝[>] 0) (𝓝 1) := by
  have right : Tendsto (fun T => s.elim 1 (fun k => thermal k H D T)) (𝓝[>] 0) (𝓝 1) := by
    cases s with
    | none => exact tendsto_const_nhds
    | some k => exact thermal_cold hs hH hD
  simpa only [kie_zpe_factorization, zpeKIE, mul_div_cancel_left₀ _ (Real.exp_pos _).ne',
    div_one, Pi.div_def] using (thermal_cold hr hH hD).div right one_ne_zero

private theorem normalized (r : ℝ) (s : Option ℝ) (H D T : ℝ) :
    kie r s H D T / zpeKIE r s H D T =
      thermal r H D T / s.elim 1 (fun k => thermal k H D T) := by
  rw [kie_zpe_factorization, zpeKIE, mul_div_cancel_left₀ _ (Real.exp_pos _).ne']

private theorem scaled_thermal (r H D T : ℝ) {a : ℝ} (ha : 0 < a) :
    thermal r H D (T / a) = thermal (a ^ 2 * r) H D T := by
  have energy (k m : ℝ) : zpe (a ^ 2 * k) m = a * zpe k m := by
    rw [zpe, frequency, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha.le, zpe, frequency]
    ring
  have arg (v : ℝ) : v / (T / a) = a * v / T := by
    simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
    ring
  simp only [thermal, energy, arg]

private theorem scaled_normalized (r H D T : ℝ) (s : Option ℝ) {a : ℝ} (ha : 0 < a) :
    kie r s H D (T / a) / zpeKIE r s H D (T / a) =
      kie (a ^ 2 * r) (s.map (a ^ 2 * ·)) H D T / zpeKIE (a ^ 2 * r) (s.map (a ^ 2 * ·)) H D T := by
  rw [normalized, normalized]
  cases s <;> simp only [Option.map_none, Option.map_some, Option.elim_some, Option.elim_none,
    scaled_thermal _ _ _ _ ha]

/-- Scaling all force constants by a^2 multiplies every frequency by a. -/
theorem highFrequency_zpe_limit {r H D T : ℝ} {s : Option ℝ} (hr : 0 < r)
    (hs : stable s) (hH : 0 < H) (hD : 0 < D) (ht : 0 < T) :
    Tendsto (fun a : ℝ => kie (a ^ 2 * r) (s.map (a ^ 2 * ·)) H D T /
      zpeKIE (a ^ 2 * r) (s.map (a ^ 2 * ·)) H D T) atTop (𝓝 1) := by
  have cool : Tendsto (fun a : ℝ => T / a) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_id.const_div_atTop _,
      (eventually_gt_atTop (0 : ℝ)).mono fun _ ha => div_pos ht ha⟩
  apply ((lowTemperature_zpe_limit hr hs hH hD).comp cool).congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with a ha
  exact scaled_normalized r H D T s ha

/-- Strict temperature dependence and both endpoints of the positive-gap ground-state model. -/
theorem zpe_temperature_law {r H D : ℝ} {s : Option ℝ} (hg : 0 < netGap r s H D) :
    StrictAntiOn (zpeKIE r s H D) (Ioi 0) ∧
    Tendsto (zpeKIE r s H D) (𝓝[>] 0) atTop ∧ Tendsto (zpeKIE r s H D) atTop (𝓝 1) := by
  refine ⟨fun _ hx _ _ hxy => Real.exp_lt_exp.2 (div_lt_div_of_pos_left hg hx hxy), ?_, ?_⟩
  · unfold zpeKIE
    simpa only [Function.comp_def, div_eq_mul_inv] using
      Real.tendsto_exp_atTop.comp (tendsto_inv_nhdsGT_zero.const_mul_atTop hg)
  · unfold zpeKIE
    simpa only [Real.exp_zero, id_eq] using
      (tendsto_id.const_div_atTop (netGap r s H D)).rexp

private theorem mode_hot {k H D : ℝ} (hk : 0 < k) (hH : 0 < H) (hm : H < D) :
    Tendsto (modeFactor k H D) atTop (𝓝 (Real.sqrt (D / H))) := by
  have hD := hH.trans hm
  have he : zpe k H / zpe k D = Real.sqrt (D / H) := by
    rw [Real.sqrt_div hD.le]
    unfold zpe frequency
    field_simp [(Real.sqrt_pos.2 hk).ne', (Real.sqrt_pos.2 hH).ne', (Real.sqrt_pos.2 hD).ne']
  rw [← he]
  exact tendsto_kieRatio_atTop zero_lt_one (energy_pos hk hD) (energy_order hk hH hm)

/-- Lost mode: the classical limit strictly exceeds one for ordered masses. -/
theorem removed_classical_limit {r H D : ℝ} (hr : 0 < r) (hH : 0 < H) (hm : H < D) :
    Tendsto (kie r none H D) atTop (𝓝 (Real.sqrt (D / H))) ∧ 1 < Real.sqrt (D / H) := by
  refine ⟨?_, ?_⟩
  · unfold kie
    simpa [stateFactor] using mode_hot hr hH hm
  · simpa using Real.sqrt_lt_sqrt zero_le_one ((one_lt_div hH).2 hm)

/-- Retained stable mode: the two classical mass factors cancel. -/
theorem retained_classical_limit {r s H D : ℝ} (hr : 0 < r) (hs : 0 < s)
    (hH : 0 < H) (hm : H < D) : Tendsto (kie r (some s) H D) atTop (𝓝 1) := by
  have hn := (Real.sqrt_pos.2 (div_pos (hH.trans hm) hH)).ne'
  unfold kie
  simpa [Pi.div_def, stateFactor, hn] using (mode_hot hr hH hm).div (mode_hot hs hH hm) hn

private theorem kie_strictAnti_curvature {r H D T : ℝ} (hr : 0 < r) (hH : 0 < H)
    (hm : H < D) (ht : 0 < T) : StrictAntiOn (fun s => kie r (some s) H D T) (Ioi 0) := by
  intro x hx y hy hxy
  exact div_lt_div_of_pos_left (mode_pos hr hH (hH.trans hm) ht)
    (mode_pos hx hH (hH.trans hm) ht) (mode_strictMono hH hm ht hx hy hxy)

/-- Projected stretch ground energy. The mobile isotope's squared displacement
weights its inverse-mass contribution to the squared angular frequency. -/
def transferZPE (b c x m : ℝ) : ℝ := Real.sqrt (b + c * x ^ 2 / m) / 2

/-- Isotope effect using the transfer coordinate’s transition-state zero-point energies. -/
def transferKIE (r b c x H D T : ℝ) : ℝ :=
  modeFactor r H D T / kieRatio 1 (transferZPE b c x H) (transferZPE b c x D) T

/-- At balance the isotope-insensitive framework stretch cancels, attaining
the lost-mode value. Every nonzero imbalance strictly lowers the full KIE. -/
theorem westheimer_symmetric_max {r b c H D T : ℝ} (hr : 0 < r) (hb : 0 < b)
    (hc : 0 < c) (hH : 0 < H) (hm : H < D) (ht : 0 < T) (x : ℝ) :
    transferKIE r b c 0 H D T = kie r none H D T ∧
    transferKIE r b c x H D T ≤ transferKIE r b c 0 H D T ∧
    (transferKIE r b c x H D T = transferKIE r b c 0 H D T ↔ x = 0) := by
  have zeroFactor : kieRatio 1 (transferZPE b c 0 H) (transferZPE b c 0 D) T = 1 := by
    have h := (Real.sinh_pos_iff.2 (div_pos (div_pos
        (Real.sqrt_pos.2 hb) (by norm_num : (0:ℝ)<2)) ht)).ne'
    simp [transferZPE, kieRatio, h]
  simp only [transferKIE, zeroFactor, div_one, kie, stateFactor, Option.elim_none]
  refine ⟨trivial, ?_⟩
  by_cases hx : x = 0
  · simp [hx, zeroFactor]
  · have hD := hH.trans hm
    have hload := mul_pos hc (sq_pos_of_ne_zero hx)
    have hd : 0 < b + c * x ^ 2 / D := add_pos hb (div_pos hload hD)
    have order : transferZPE b c x D < transferZPE b c x H :=
      div_lt_div_of_pos_right (Real.sqrt_lt_sqrt hd.le
        (add_lt_add_right (div_lt_div_of_pos_left hload hH hm) b)) (by norm_num)
    have hg := kieRatio_gt_one zero_lt_one (div_pos (Real.sqrt_pos.2 hd) (by norm_num))
      order ht
    have hlt := div_lt_self (mode_pos hr hH hD ht) hg
    exact ⟨hlt.le, iff_of_false hlt.ne hx⟩

/-- An even, positive curvature profile with weaker stretching away from balance
gives a strictly larger KIE there, despite exact reflection symmetry. -/
theorem symmetry_alone_counterexample {T : ℝ} (ht : 0 < T) :
    let curvature := fun x : ℝ => 2 / (1 + x ^ 2)
    (∀ x, curvature (-x) = curvature x ∧ 0 < curvature x) ∧
    kie 4 (some (curvature 0)) 1 4 T < kie 4 (some (curvature 1)) 1 4 T := by
  dsimp
  constructor
  · intro x
    exact ⟨by ring_nf, by positivity⟩
  · apply kie_strictAnti_curvature (by norm_num) (by norm_num) (by norm_num) ht <;> norm_num

/-- Ordered isotope masses and a softened positive mode at positive temperature. -/
structure ModelAssumptions where
  /-- Light isotope mass. -/
  light : ℝ
  /-- Heavy isotope mass. -/
  heavy : ℝ
  /-- Reactant force constant. -/
  reactant : ℝ
  /-- Transition-state force constant. -/
  transition : ℝ
  /-- Temperature in energy units. -/
  temperature : ℝ
  light_pos : 0 < light
  mass_order : light < heavy
  transition_pos : 0 < transition
  softening : transition < reactant
  temperature_pos : 0 < temperature

theorem modelAssumptions_nonempty : Nonempty ModelAssumptions :=
  ⟨⟨1, 4, 4, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩

/-- A softened stable stretch has a normal KIE, a positive net ZPE loss,
and classical cancellation for the full partition-function quotient. -/
theorem modelAssumptions_bridge (a : ModelAssumptions) :
    1 < kie a.reactant (some a.transition) a.light a.heavy a.temperature ∧
    0 < netGap a.reactant (some a.transition) a.light a.heavy ∧
    Tendsto (kie a.reactant (some a.transition) a.light a.heavy) atTop (𝓝 1) := by
  have hr := a.transition_pos.trans a.softening
  refine ⟨(retained_normal_iff hr a.transition_pos a.light_pos a.mass_order a.temperature_pos).2
    a.softening, ?_, retained_classical_limit hr a.transition_pos a.light_pos a.mass_order⟩
  have factor (k : ℝ) : gap k a.light a.heavy = Real.sqrt k * gap 1 a.light a.heavy := by
    simp only [gap, zpe, frequency, Real.sqrt_one]
    ring
  have diff := mul_lt_mul_of_pos_right (Real.sqrt_lt_sqrt a.transition_pos.le a.softening)
    (sub_pos.2 (energy_order (k := 1) zero_lt_one a.light_pos a.mass_order))
  change 0 < gap a.reactant a.light a.heavy - gap a.transition a.light a.heavy
  rw [factor, factor a.transition]
  exact sub_pos.2 diff

end

end ChemPaperLib.OrganicAndInorganic.KineticIsotopeEffect
