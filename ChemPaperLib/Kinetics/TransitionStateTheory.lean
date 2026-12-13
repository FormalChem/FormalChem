/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
import ChemPaperLib.Foundations.Premises
import ChemPaperLib.Kinetics.CollisionTheory

/-!
# Canonical transition state theory

## ModelAssumptions

- **Premise structure**: `ModelAssumptions` (15 local fields — `mass`, `planck`, `trans`,
  `surface`, `reactant`, `qSurface`, `qReactant`, `mass_pos`, `planck_pos`, `trans_nonneg`,
  `trans_le_one`, `reactant_pos`, `qSurface_pos`, `qReactant_pos`, `quasiEquilibrium`; extends
  `ThermalState`, `BoltzmannConstant` with 6 inherited fields — `T`, `T_pos`, `R`, `R_pos`, `kB`,
  `kB_pos`).
- **Physical idealizations**: Canonical motion normal to a dividing surface is separable and
  surface populations obey quasi-equilibrium.
- **Validity regime**: Positive mass, thermal scales and partition sums support a transmission
  coefficient in `[0,1]`.
- **Failure modes**: Zero transmission gives zero flux rate despite positive population weights.
- **Regime-independent results**: The population balance converts a population ratio into a
  partition ratio whenever both denominators are nonzero.

One separable classical reaction coordinate crosses a dividing surface. Integrating
its positive normal velocity against the canonical momentum weight supplies kB*T.
The phase-space cell supplies h. The surface partition sum excludes that coordinate
and its momentum; the reactant partition sum includes all reactant factors. Both
sums use a common energy zero and compatible standard states. Quasi-equilibrium
equates the surface/reactant population ratio to this reduced partition ratio.
The reactant population, both sums, mass, temperature and physical constants are
positive. A scalar transmission between zero and one weights forward crossings;
ideal transition state theory uses one.

The partition formula without a transmission factor requires unit transmission.
An affine Eyring plot uses inverse temperature and a constant transmission. At
known positive transmission, affinity is equivalent to an affine activation Gibbs
energy in temperature. The intercept includes log(kappa*kB/h). Distinct entropies
and transmissions can give identical rates, and a temperature-dependent enthalpy
can yield a curved plot even at unit transmission. The slope and extrapolated intercept of the
local tangent still recover the local enthalpy and entropy when dG/dT = -S
at fixed pressure and the transmission is known and constant.
-/

namespace ChemPaperLib.Kinetics.TransitionStateTheory

open ChemPaperLib.Foundations.Premises

noncomputable section

open MeasureTheory Filter Topology

/-- One-way canonical flux integral for the momentum normal to the surface. -/
def normalFlux (kB T mass : ℝ) : ℝ :=
  ∫ p in Set.Ioi (0 : ℝ), (p / mass) * Real.exp (-(p ^ 2 / (2 * mass * kB * T)))

/-- Flux per reactant population, including the phase-space cell and transmission. -/
def surfaceRate (trans kB T mass planck surface reactant : ℝ) : ℝ :=
  trans * surface * normalFlux kB T mass / (planck * reactant)

/-- Molar barrier from the dimensionless standard-state partition ratio. -/
def activationGibbs (R T qSurface qReactant : ℝ) : ℝ :=
  -(R * T) * Real.log (qSurface / qReactant)

/-- Eyring rate as a function of the molar Gibbs barrier. -/
def eyringRate (trans kB planck R T barrier : ℝ) : ℝ :=
  (trans * kB / planck) * T * Real.exp (-(barrier / (R * T)))

/-- Logarithmic ordinate at inverse temperature x for a barrier function G. -/
def plot (trans kB planck R : ℝ) (G : ℝ → ℝ) (x : ℝ) : ℝ :=
  Real.log (eyringRate trans kB planck R x⁻¹ (G x⁻¹) / x⁻¹)

/-- Reduced surface weights and populations in the same standard state. -/
structure ModelAssumptions extends ThermalState, BoltzmannConstant where
  /-- Effective mass of the reaction coordinate. -/
  mass : ℝ
  /-- Planck constant setting the phase-space cell. -/
  planck : ℝ
  /-- Transmission coefficient. -/
  trans : ℝ
  /-- Population at the dividing surface. -/
  surface : ℝ
  /-- Reactant population. -/
  reactant : ℝ
  /-- Reduced partition sum at the dividing surface. -/
  qSurface : ℝ
  /-- Reactant partition sum. -/
  qReactant : ℝ
  mass_pos : 0 < mass
  planck_pos : 0 < planck
  trans_nonneg : 0 ≤ trans
  trans_le_one : trans ≤ 1
  reactant_pos : 0 < reactant
  qSurface_pos : 0 < qSurface
  qReactant_pos : 0 < qReactant
  quasiEquilibrium : surface * qReactant = reactant * qSurface

/-- The normal velocity and the mass dependence of the momentum weight cancel. -/
theorem normalFlux_eq {kB T mass : ℝ} (hk : 0 < kB) (hT : 0 < T) (hm : 0 < mass) :
    normalFlux kB T mass = kB * T := by
  let b := (2 * mass * kB * T)⁻¹
  have hb : 0 < b := by dsimp [b]; positivity
  have moment := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := 1) two_pos (by norm_num) hb
  norm_num [Real.rpow_neg_one] at moment
  have integrand (p : ℝ) :
      p / mass * Real.exp (-(p ^ 2 / (2 * mass * kB * T))) =
        mass⁻¹ * (p * Real.exp (-(b * p ^ 2))) := by
    dsimp [b]
    ring_nf
  simp only [normalFlux, integrand, integral_const_mul, moment]
  dsimp [b]
  field_simp

/-- Applying quasi-equilibrium after evaluating the one-way flux removes populations. -/
theorem surfaceRate_eq_partition (M : ModelAssumptions) :
    surfaceRate M.trans M.kB M.T M.mass M.planck M.surface M.reactant =
      M.trans * (M.kB * M.T / M.planck * (M.qSurface / M.qReactant)) := by
  rw [surfaceRate, normalFlux_eq M.kB_pos M.T_pos M.mass_pos]
  field_simp [M.planck_pos.ne', M.reactant_pos.ne', M.qReactant_pos.ne']
  linear_combination M.trans * M.kB * M.T * M.quasiEquilibrium

/-- With positive partition sums the uncorrected partition rate is exact precisely at
unit transmission, and strictly overestimates the rate at any smaller transmission. -/
theorem partitionRate_unit_condition (M : ModelAssumptions) :
    let ideal := M.kB * M.T / M.planck * (M.qSurface / M.qReactant)
    let rate := surfaceRate M.trans M.kB M.T M.mass M.planck M.surface M.reactant
    (rate = ideal ↔ M.trans = 1) ∧ (rate < ideal ↔ M.trans < 1) := by
  dsimp only
  rw [surfaceRate_eq_partition]
  have hp := mul_pos (div_pos (mul_pos M.kB_pos M.T_pos) M.planck_pos)
    (div_pos M.qSurface_pos M.qReactant_pos)
  exact ⟨by simpa only [one_mul] using (mul_left_inj' (a := M.trans) (b := 1) hp.ne'),
    by simpa only [one_mul] using (mul_lt_mul_iff_left₀ (b := M.trans) (c := 1) hp)⟩

/-- Eyring's Gibbs expression follows from the flux and the partition free energy. -/
theorem surfaceRate_eq_eyring (M : ModelAssumptions) :
    surfaceRate M.trans M.kB M.T M.mass M.planck M.surface M.reactant =
      eyringRate M.trans M.kB M.planck M.R M.T
        (activationGibbs M.R M.T M.qSurface M.qReactant) := by
  rw [surfaceRate_eq_partition, eyringRate, activationGibbs]
  rw [show -(-(M.R * M.T) * Real.log (M.qSurface / M.qReactant) / (M.R * M.T)) =
      Real.log (M.qSurface / M.qReactant) by field_simp [M.R_pos.ne', M.T_pos.ne']]
  rw [Real.exp_log (div_pos M.qSurface_pos M.qReactant_pos)]
  ring

/-- An entropy weight times an enthalpic Boltzmann weight gives G = H - T*S. -/
theorem activationGibbs_decomposition {qSurface qReactant R T H S : ℝ}
    (hR : 0 < R) (hT : 0 < T)
    (hq : qSurface / qReactant = Real.exp (S / R) * Real.exp (-(H / (R * T)))) :
    activationGibbs R T qSurface qReactant = H - T * S := by
  rw [activationGibbs, hq, ← Real.exp_add, Real.log_exp]
  field_simp
  ring

private theorem plot_value {trans kB planck R x : ℝ} (G : ℝ → ℝ)
    (hc : 0 < trans * kB / planck) (hx : 0 < x) :
    plot trans kB planck R G x =
      Real.log (trans * kB / planck) - G x⁻¹ / (R * x⁻¹) := by
  rw [plot, eyringRate, mul_assoc, mul_div_assoc, mul_div_cancel_left₀ _ (inv_ne_zero hx.ne'),
    Real.log_mul hc.ne' (Real.exp_ne_zero _), Real.log_exp, sub_eq_add_neg]

/-- Exact condition for an affine Eyring ordinate, pointwise on x = 1/T > 0. -/
theorem eyringPlot_affine_iff {trans kB planck R x H S : ℝ} (G : ℝ → ℝ)
    (hc : 0 < trans * kB / planck) (hR : 0 < R) (hx : 0 < x) :
    (plot trans kB planck R G x = Real.log (trans * kB / planck) + S / R - H / R * x) ↔
      G x⁻¹ = H - x⁻¹ * S := by
  rw [plot_value G hc hx]
  field_simp
  constructor <;> intro h <;> linarith

private theorem affine_value {trans kB planck R x H S : ℝ}
    (hc : 0 < trans * kB / planck) (hR : 0 < R) (hx : 0 < x) :
    plot trans kB planck R (fun T => H - T * S) x =
      Real.log (trans * kB / planck) + S / R - H / R * x :=
  (eyringPlot_affine_iff _ hc hR hx).2 rfl

/-- At fixed pressure dG/dT = -S and H = G + T*S. The local slope is -H/R,
including for a curved plot and temperature-dependent activation parameters. -/
theorem eyringPlot_hasDerivAt {trans kB planck R x S : ℝ} {G : ℝ → ℝ}
    (hc : 0 < trans * kB / planck) (hR : 0 < R) (hx : 0 < x)
    (hG : HasDerivAt G (-S) x⁻¹) :
    HasDerivAt (plot trans kB planck R G) (-((G x⁻¹ + x⁻¹ * S) / R)) x := by
  have hd := (hasDerivAt_const x (Real.log (trans * kB / planck))).fun_sub
    (((hG.comp x (hasDerivAt_inv hx.ne')).fun_mul (hasDerivAt_id x)).div_const R)
  apply (hd.congr_deriv ?_).congr_of_eventuallyEq
  · filter_upwards [lt_mem_nhds hx] with z hz
    rw [plot_value G hc hz]
    dsimp
    field_simp
  · dsimp
    field_simp
    ring

/-- The intercept of the local tangent, corrected for the known prefactor,
recovers the molar activation entropy at the measurement temperature. -/
theorem activationEntropy_from_intercept {trans kB planck R x S : ℝ} {G : ℝ → ℝ}
    (hc : 0 < trans * kB / planck) (hR : 0 < R) (hx : 0 < x)
    (hG : HasDerivAt G (-S) x⁻¹) :
    let y := plot trans kB planck R G
    let intercept := y x - x * deriv y x
    R * (intercept - Real.log (trans * kB / planck)) = S := by
  dsimp only
  rw [(eyringPlot_hasDerivAt hc hR hx hG).deriv, plot_value G hc hx]
  field_simp
  ring

/-- With all other constants one and H zero, entropy one at transmission exp(-1)
and entropy zero at unit transmission give the same entire positive-temperature plot. -/
theorem transmission_entropy_counterexample :
    0 < Real.exp (-1) ∧ Real.exp (-1) < 1 ∧
      ∀ x : ℝ, 0 < x →
        plot (Real.exp (-1)) 1 1 1 (fun T => 0 - T * 1) x =
          plot 1 1 1 1 (fun T => 0 - T * 0) x := by
  refine ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by norm_num), fun x hx => ?_⟩
  rw [affine_value (by positivity) one_pos hx, affine_value (by norm_num) one_pos hx]
  simp

/-- Even at unit transmission, G(T) = -T^2 (H = T^2 and S = 2*T) yields
a curved Eyring plot. Three positive inverse temperatures exclude any affine fit. -/
theorem variableBarrier_nonaffine :
    ¬ ∃ a b : ℝ, ∀ x : ℝ, 0 < x → plot 1 1 1 1 (fun T => -(T ^ 2)) x = a + b * x := by
  rintro ⟨a, b, h⟩
  have eqn (x : ℝ) (hx : 0 < x) := (plot_value (fun T => -(T ^ 2))
    (trans := 1) (kB := 1) (planck := 1) (R := 1) (by norm_num) hx).symm.trans (h x hx)
  have h1 := eqn 1 (by norm_num)
  have h2 := eqn 2 (by norm_num)
  have h4 := eqn 4 (by norm_num)
  norm_num at h1 h2 h4
  linarith

/-- Local Arrhenius activation energy R*T^2*d(log k)/dT for constant H, S and transmission. -/
theorem apparentActivationEnergy_eq {trans kB planck R T H S : ℝ}
    (hc : 0 < trans * kB / planck) (hR : 0 < R) (hT : 0 < T) :
    R * T ^ 2 * deriv (fun t => Real.log (eyringRate trans kB planck R t (H - t * S))) T =
      H + R * T := by
  let A := trans * kB / planck * Real.exp (S / R)
  have hA : 0 < A := mul_pos hc (Real.exp_pos _)
  let k := ArrheniusLaw.arrhenius A H R
  have hk : 0 < k T := ArrheniusLaw.arrhenius_pos hA
  have hd := ((hasDerivAt_id T).fun_mul (ArrheniusLaw.arrhenius_hasDerivAt
    (Ea := H) hA hR hT)).log (mul_pos hT hk).ne'
  have heq : (fun t => Real.log (eyringRate trans kB planck R t (H - t * S))) =ᶠ[𝓝 T]
      (fun t => Real.log (t * k t)) := by
    filter_upwards [lt_mem_nhds hT] with t ht
    congr 1
    unfold eyringRate k ArrheniusLaw.arrhenius A
    rw [show -((H - t * S) / (R * t)) = S / R + -(H / (R * t)) by field_simp; ring,
      Real.exp_add]
    ring
  rw [heq.deriv_eq]
  simp only [id_eq] at hd
  dsimp only [k]
  rw [hd.deriv]
  change R * T ^ 2 * ((1 * k T + T * (k T * (H / (R * T ^ 2)))) / (T * k T)) = _
  field_simp [hk.ne', hR.ne', hT.ne']
  ring

/-- At a fixed standard partner density n, a bimolecular collision rate becomes a
per-reactant frequency. With R = N*kB and H = N*E, the common Boltzmann factor
cancels: equality holds precisely when the two attempt frequencies match. -/
theorem collisionRate_eq_iff {trans kB T planck N mass sigma n E S : ℝ}
    (hk : 0 < kB) (hT : 0 < T) (hN : 0 < N) (hm : 0 < mass) (hE : 0 ≤ E) :
    (eyringRate trans kB planck (N * kB) T (N * E - T * S) =
      n * CollisionTheory.thresholdRateCoefficient kB T mass sigma E) ↔
    trans * kB / planck * T * Real.exp (S / (N * kB)) =
      n * (sigma * Real.sqrt (8 * kB * T / (Real.pi * mass))) := by
  rw [eyringRate, CollisionTheory.thresholdRateCoefficient, CollisionTheory.rateCoefficient,
    CollisionTheory.meanRelativeSpeed_eq_closedForm hk hT hm,
    CollisionTheory.reactionProbability_eq hk hT hE,
    show -((N * E - T * S) / (N * kB * T)) = S / (N * kB) + -(E / (kB * T)) by
      field_simp; ring, Real.exp_add, ← mul_assoc, ← mul_assoc n]
  exact mul_left_inj' (Real.exp_ne_zero _)

/-- The shared dividing surface and common positive crossing prefactor cancel
from the forward/reverse rate ratio. -/
theorem microscopicReversibility {trans kB planck R T saddle gA gB : ℝ}
    (hc : 0 < trans * kB / planck) (hT : 0 < T) :
    eyringRate trans kB planck R T (saddle - gA) /
      eyringRate trans kB planck R T (saddle - gB) = Real.exp (-((gB - gA) / (R * T))) := by
  simp only [eyringRate, mul_div_mul_left _ _ (mul_pos hc hT).ne', ← Real.exp_sub]
  congr 1
  ring

/-- Detailed balance holds exactly at the equilibrium activity ratio. -/
theorem detailedBalance_iff {trans kB planck R T saddle gA gB a b : ℝ}
    (hc : 0 < trans * kB / planck) (hT : 0 < T) (ha : 0 < a) :
    (a * eyringRate trans kB planck R T (saddle - gA) =
      b * eyringRate trans kB planck R T (saddle - gB)) ↔
    b / a = Real.exp (-((gB - gA) / (R * T))) := by
  rw [← microscopicReversibility (saddle := saddle) hc hT]
  have hr : 0 < eyringRate trans kB planck R T (saddle - gB) :=
    mul_pos (mul_pos hc hT) (Real.exp_pos _)
  rw [div_eq_div_iff ha.ne' hr.ne']
  constructor <;> intro h <;> linarith

/-- Equal unit populations realize quasi-equilibrium. At half transmission the
uncorrected partition formula gives one while the actual rate is one half. -/
theorem modelAssumptions_nonempty : Nonempty ModelAssumptions ∧
    ∃ M : ModelAssumptions,
      surfaceRate M.trans M.kB M.T M.mass M.planck M.surface M.reactant = 1 / 2 ∧
      M.kB * M.T / M.planck * (M.qSurface / M.qReactant) = 1 := by
  let M : ModelAssumptions := {
    T := 1, T_pos := one_pos, R := 1, R_pos := one_pos, kB := 1, kB_pos := one_pos
    mass := 1, mass_pos := one_pos, planck := 1, planck_pos := one_pos
    trans := 1 / 2, trans_nonneg := by norm_num, trans_le_one := by norm_num
    surface := 1, reactant := 1, reactant_pos := one_pos
    qSurface := 1, qSurface_pos := one_pos, qReactant := 1, qReactant_pos := one_pos
    quasiEquilibrium := rfl }
  refine ⟨⟨M⟩, M, ?_, ?_⟩
  · rw [surfaceRate_eq_partition]
    norm_num [M]
  · norm_num [M]

/-- The population-derived rate has the Gibbs form and lies between zero and the
unit-transmission partition rate. -/
theorem modelAssumptions_bridge (M : ModelAssumptions) :
    let rate := surfaceRate M.trans M.kB M.T M.mass M.planck M.surface M.reactant
    rate = eyringRate M.trans M.kB M.planck M.R M.T
      (activationGibbs M.R M.T M.qSurface M.qReactant) ∧
    0 ≤ rate ∧ rate ≤ M.kB * M.T / M.planck * (M.qSurface / M.qReactant) := by
  refine ⟨surfaceRate_eq_eyring M, ?_⟩
  rw [surfaceRate_eq_partition]
  have hp := (mul_pos (div_pos (mul_pos M.kB_pos M.T_pos) M.planck_pos)
    (div_pos M.qSurface_pos M.qReactant_pos)).le
  exact ⟨mul_nonneg M.trans_nonneg hp, mul_le_of_le_one_left hp M.trans_le_one⟩

end
end ChemPaperLib.Kinetics.TransitionStateTheory
