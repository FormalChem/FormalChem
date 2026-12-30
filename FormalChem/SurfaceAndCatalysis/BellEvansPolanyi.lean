module

public import Chemlib.Kinetics.ActivatedRateInterface
public import Chemlib.Foundations.QuantityBridge
public import Chemlib.Kinetics.ActivatedRateClass
public import FormalChem.SurfaceAndCatalysis.PolanyiWigner
public import Chemlib.Foundations.Premises
public import Chemlib.SurfaceAndCatalysis.ArrheniusLaw
public import FormalChem.SurfaceAndCatalysis.AdsorptionVanHoff

/-!
# Bell-Evans-Polanyi linear free-energy relation

## BellEvansPolanyiModel

Across the reaction family the forward barrier is affine in reaction enthalpy
with fixed slope α and intercept β. Both directions share a transition state.
Temperature, reaction entropy and positive Arrhenius prefactors are fixed.
Their prefactor ratio is exp(ΔS/R), with R and T positive. The barrier interval
requires 0 < α < 1; thermodynamic consistency holds for any real α and β.

Reference: M. G. Evans and M. Polanyi, *Inertia and driving force of chemical
reactions*, Trans. Faraday Soc. 34 (1938), 11–24.

A local BEP law follows from the crossing of two harmonic diabatic potential
energy surfaces with equal positive curvature and displaced minima. The energy
offset plays the role of the reaction enthalpy. The tangent slope lies between
zero and one for offsets strictly within ± the reorganization energy. The
quadratic remainder measures the error away from tangency. This construction
neglects electronic coupling and does not predict nonadiabatic transition rates.

## Physical Scope
- Quantities use the units and types declared by this module.
- Positivity and regularity hypotheses mark its admissible regime.
- Equations follow the stated coordinates and constitutive conventions.
- Results cover the finite or asymptotic regime in their hypotheses.
- Behavior outside those hypotheses is not inferred by these results.
-/

@[expose] public section

namespace FormalChem.SurfaceAndCatalysis.BellEvansPolanyi

open Chemlib.Foundations.Premises (ThermalState)

noncomputable section

open Chemlib.Kinetics.ArrheniusLaw (arrhenius arrhenius_pos log_arrhenius)
open AdsorptionVanHoff (equilibriumConstant equilibriumConstant_eq_exp)

/-- Forward activation barrier. -/
def forwardBarrier (α β H : ℝ) : ℝ := α * H + β

/-- Reverse activation barrier. -/
def reverseBarrier (α β H : ℝ) : ℝ := forwardBarrier α β H - H

/-- Reverse barrier in terms of the forward barrier. -/
theorem reverseBarrier_eq (α β H : ℝ) :
    reverseBarrier α β H = (1 - α) * (-H) + β := by
  unfold reverseBarrier forwardBarrier
  ring

/-- Criterion for a positive reverse barrier. -/
theorem reverseBarrier_pos_iff (α β H : ℝ) :
    0 < reverseBarrier α β H ↔ H < forwardBarrier α β H :=
  sub_pos

/-- Transformation of the barriers under reversal. -/
theorem barriers_under_reversal (α β H : ℝ) :
    forwardBarrier (1 - α) β (-H) = reverseBarrier α β H ∧
      reverseBarrier (1 - α) β (-H) = forwardBarrier α β H := by
  constructor <;> simp only [reverseBarrier, forwardBarrier] <;> ring

/-- The interval equivalence also holds for β ≤ 0, when the interval is empty. -/
theorem barriers_pos_iff {α : ℝ} (hα : 0 < α) (hα' : α < 1) (β H : ℝ) :
    0 < forwardBarrier α β H ∧ 0 < reverseBarrier α β H ↔
      -β / α < H ∧ H < β / (1 - α) := by
  rw [div_lt_iff₀ hα, lt_div_iff₀ (sub_pos.mpr hα'), reverseBarrier_eq]
  unfold forwardBarrier
  constructor <;> rintro ⟨hf, hr⟩ <;> constructor <;> linarith only [hf, hr]

/-- Thermal state and prefactors consistent with reaction entropy. -/
structure BellEvansPolanyiModel extends ThermalState where
  /-- Reaction entropy. -/
  ΔS : ℝ
  /-- Forward prefactor. -/
  Af : ℝ
  /-- Reverse prefactor. -/
  Ar : ℝ
  /-- Positive forward prefactor. -/
  Af_pos : 0 < Af
  /-- Positive reverse prefactor. -/
  Ar_pos : 0 < Ar
  /-- Entropy constraint on the prefactor ratio. -/
  prefactor_ratio : Af / Ar = Real.exp (ΔS / R)

variable (M : BellEvansPolanyiModel)

/-- Forward Arrhenius rate. -/
def forwardRate (α β H : ℝ) : ℝ := arrhenius M.Af (forwardBarrier α β H) M.R M.T

/-- Reverse Arrhenius rate. -/
def reverseRate (α β H : ℝ) : ℝ := arrhenius M.Ar (reverseBarrier α β H) M.R M.T

/-- Logarithm of the equilibrium constant. -/
def logEquilibrium (H : ℝ) : ℝ := Real.log (equilibriumConstant H M.ΔS M.R M.T)

/-- Thermodynamic expression for the log equilibrium constant. -/
theorem logEquilibrium_eq (H : ℝ) :
    logEquilibrium M H = M.ΔS / M.R - H / (M.R * M.T) := by
  rw [logEquilibrium, equilibriumConstant_eq_exp M.R_pos M.T_pos, Real.log_exp]
  ring

/-- Detailed balance for every slope and intercept of the BEP family. -/
theorem rateRatio_eq_equilibriumConstant (α β H : ℝ) :
    forwardRate M α β H / reverseRate M α β H = equilibriumConstant H M.ΔS M.R M.T := by
  have hp := congrArg Real.log M.prefactor_ratio
  rw [Real.log_div M.Af_pos.ne' M.Ar_pos.ne', Real.log_exp] at hp
  have hf : 0 < forwardRate M α β H := arrhenius_pos M.Af_pos
  have hr : 0 < reverseRate M α β H := arrhenius_pos M.Ar_pos
  apply Real.log_injOn_pos (div_pos hf hr) (Real.exp_pos _)
  change Real.log (forwardRate M α β H / reverseRate M α β H) = logEquilibrium M H
  rw [Real.log_div hf.ne' hr.ne', forwardRate, reverseRate]
  rw [log_arrhenius M.Af_pos, log_arrhenius M.Ar_pos, logEquilibrium_eq, ← hp, reverseBarrier]
  ring

/-- Linear relation of log rate to log equilibrium constant. -/
theorem logForwardRate_affine_logEquilibrium (α β H : ℝ) :
    Real.log (forwardRate M α β H) = α * logEquilibrium M H +
      (Real.log M.Af - β / (M.R * M.T) - α * (M.ΔS / M.R)) := by
  rw [forwardRate, log_arrhenius M.Af_pos, forwardBarrier, logEquilibrium_eq]
  ring

/-- Enthalpy derivative of the log forward rate. -/
theorem logForwardRate_hasDerivAt_enthalpy (α β H : ℝ) :
    HasDerivAt (fun h => Real.log (forwardRate M α β h)) (-α / (M.R * M.T)) H := by
  simp only [forwardRate, log_arrhenius M.Af_pos, forwardBarrier]
  simpa [neg_div] using (((((hasDerivAt_id H).const_mul α).add_const β).div_const
    (M.R * M.T)).const_sub (Real.log M.Af))

/-- Enthalpy derivative of the log reverse rate. -/
theorem logReverseRate_hasDerivAt_enthalpy (α β H : ℝ) :
    HasDerivAt (fun h => Real.log (reverseRate M α β h)) ((1 - α) / (M.R * M.T)) H := by
  simp only [reverseRate, log_arrhenius M.Ar_pos, reverseBarrier_eq]
  have hd := ((hasDerivAt_id H).neg.const_mul (1 - α)).add_const β
  apply ((hd.div_const (M.R * M.T)).const_sub (Real.log M.Ar)).congr_deriv
  ring

/-- Enthalpy derivative of the log equilibrium constant. -/
theorem logEquilibrium_hasDerivAt_enthalpy (H : ℝ) :
    HasDerivAt (logEquilibrium M) (-1 / (M.R * M.T)) H := by
  change HasDerivAt (fun h => logEquilibrium M h) _ H
  simp only [logEquilibrium_eq]
  simpa [neg_div] using (((hasDerivAt_id H).div_const (M.R * M.T)).const_sub (M.ΔS / M.R))

/-- Enthalpy at a specified log equilibrium constant x, with T and ΔS fixed. -/
def enthalpyOfLogEquilibrium (x : ℝ) : ℝ := (M.ΔS / M.R - x) * (M.R * M.T)

/-- Recovery of the log equilibrium constant after inversion. -/
theorem logEquilibrium_enthalpyOfLogEquilibrium (x : ℝ) :
    logEquilibrium M (enthalpyOfLogEquilibrium M x) = x := by
  rw [logEquilibrium_eq, enthalpyOfLogEquilibrium, mul_div_cancel_right₀ _
    (mul_pos M.R_pos M.T_pos).ne']
  ring

private theorem enthalpyOfLogEquilibrium_hasDerivAt (x : ℝ) :
    HasDerivAt (enthalpyOfLogEquilibrium M) (-(M.R * M.T)) x := by
  unfold enthalpyOfLogEquilibrium
  simpa using
    (((hasDerivAt_id x).const_sub (M.ΔS / M.R)).mul_const (M.R * M.T))

/-- Forward Brønsted slope. -/
theorem logForwardRate_hasDerivAt_logEquilibrium (α β x : ℝ) :
    HasDerivAt (fun y => Real.log (forwardRate M α β (enthalpyOfLogEquilibrium M y))) α x := by
  apply ((logForwardRate_hasDerivAt_enthalpy M α β _).comp x
    (enthalpyOfLogEquilibrium_hasDerivAt M x)).congr_deriv
  field_simp [M.R_pos.ne', M.T_pos.ne']

/-- Reverse Brønsted slope. -/
theorem logReverseRate_hasDerivAt_logEquilibrium (α β x : ℝ) :
    HasDerivAt (fun y => Real.log (reverseRate M α β (enthalpyOfLogEquilibrium M y)))
      (-(1 - α)) x := by
  apply ((logReverseRate_hasDerivAt_enthalpy M α β _).comp x
    (enthalpyOfLogEquilibrium_hasDerivAt M x)).congr_deriv
  field_simp [M.R_pos.ne', M.T_pos.ne']

/-- Difference of the two Brønsted exponents. -/
theorem bronstedExponent_difference (α β x : ℝ) :
    deriv (fun y => Real.log (forwardRate M α β (enthalpyOfLogEquilibrium M y))) x -
      deriv (fun y => Real.log (reverseRate M α β (enthalpyOfLogEquilibrium M y))) x = 1 := by
  rw [(logForwardRate_hasDerivAt_logEquilibrium M α β x).deriv,
    (logReverseRate_hasDerivAt_logEquilibrium M α β x).deriv]
  ring

/-- Enthalpy at a specified log reverse rate y. This coordinate requires α ≠ 1. -/
def enthalpyOfLogReverseRate (α β y : ℝ) : ℝ :=
  ((y - Real.log M.Ar) * (M.R * M.T) + β) / (1 - α)

/-- Recovery of the log reverse rate after inversion. -/
theorem logReverseRate_enthalpyOfLogReverseRate {α : ℝ} (hα : α ≠ 1) (β y : ℝ) :
    Real.log (reverseRate M α β (enthalpyOfLogReverseRate M α β y)) = y := by
  rw [reverseRate, log_arrhenius M.Ar_pos, reverseBarrier_eq, enthalpyOfLogReverseRate]
  field_simp [sub_ne_zero.mpr hα.symm, M.R_pos.ne', M.T_pos.ne']
  ring

/-- Slope of the log forward rate against the log reverse rate. -/
theorem logForwardRate_hasDerivAt_logReverseRate {α : ℝ} (hα : α ≠ 1) (β y : ℝ) :
    HasDerivAt (fun z => Real.log (forwardRate M α β (enthalpyOfLogReverseRate M α β z)))
      (-α / (1 - α)) y := by
  have hi : HasDerivAt (enthalpyOfLogReverseRate M α β) ((M.R * M.T) / (1 - α)) y := by
    unfold enthalpyOfLogReverseRate
    have hd := ((hasDerivAt_id y).sub_const (Real.log M.Ar)).mul_const (M.R * M.T)
    simpa using (hd.add_const β).div_const (1 - α)
  apply ((logForwardRate_hasDerivAt_enthalpy M α β _).comp y hi).congr_deriv
  field_simp [sub_ne_zero.mpr hα.symm, M.R_pos.ne', M.T_pos.ne']

/-- Reactant potential energy surface. -/
def reactantPES (k q : ℝ) : ℝ := (1 / 2) * k * q ^ 2

/-- Product potential energy surface. -/
def productPES (k d ΔE q : ℝ) : ℝ := (1 / 2) * k * (q - d) ^ 2 + ΔE

/-- Reorganization energy of the displaced surfaces. -/
def reorgEnergy (k d : ℝ) : ℝ := (1 / 2) * k * d ^ 2

/-- Coordinate of the diabatic crossing. -/
def crossingCoord (k d ΔE : ℝ) : ℝ := d / 2 + ΔE / (k * d)

/-- Activation energy at the crossing. -/
def diabaticBarrier (lam ΔE : ℝ) : ℝ := (lam + ΔE) ^ 2 / (4 * lam)

/-- Characterization of the diabatic crossing. -/
theorem diabaticCrossing_iff {k d : ℝ} (hk : k ≠ 0) (hd : d ≠ 0) (ΔE q : ℝ) :
    reactantPES k q = productPES k d ΔE q ↔ q = crossingCoord k d ΔE := by
  rw [crossingCoord, ← sub_eq_iff_eq_add', eq_div_iff (mul_ne_zero hk hd)]
  unfold reactantPES productPES
  constructor <;> intro h <;> linarith only [h]

/-- Barrier as a value of the reactant surface. -/
theorem diabaticBarrier_eq_pes {k d : ℝ} (hk : k ≠ 0) (hd : d ≠ 0) (ΔE : ℝ) :
    reactantPES k (crossingCoord k d ΔE) = diabaticBarrier (reorgEnergy k d) ΔE := by
  unfold reactantPES crossingCoord diabaticBarrier reorgEnergy
  field_simp
  ring

/-- For a positive displacement, raising the product minimum shifts the crossing toward it. -/
theorem hammond_postulate_hasDerivAt {k d : ℝ} (hk : 0 < k) (hd : 0 < d) (ΔE : ℝ) :
    HasDerivAt (crossingCoord k d) (1 / (k * d)) ΔE ∧ 0 < 1 / (k * d) :=
  ⟨((hasDerivAt_id ΔE).div_const (k * d)).const_add (d / 2), by positivity⟩

/-- Enthalpy derivative of the diabatic barrier. -/
theorem diabaticBarrier_hasDerivAt {lam : ℝ} (hlam : lam ≠ 0) (ΔE : ℝ) :
    HasDerivAt (diabaticBarrier lam) (1 / 2 + ΔE / (2 * lam)) ΔE := by
  apply ((((hasDerivAt_id ΔE).const_add lam).pow 2).div_const (4 * lam)).congr_deriv
  simp only [id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  field_simp
  ring

/-- The barrier slope lies strictly between zero and one. -/
theorem diabaticBarrier_slope_mem_Ioo {lam ΔE : ℝ} (hlam : 0 < lam)
    (hlo : -lam < ΔE) (hhi : ΔE < lam) :
    1 / 2 + ΔE / (2 * lam) ∈ Set.Ioo 0 1 := by
  constructor <;> field_simp <;> linarith

/-- Error of the linear tangent approximation. -/
theorem diabaticBarrier_bep_tangent_error {lam : ℝ} (hlam : lam ≠ 0) (ΔE₀ ΔE : ℝ) :
    let α₀ := 1 / 2 + ΔE₀ / (2 * lam)
    let β₀ := diabaticBarrier lam ΔE₀ - α₀ * ΔE₀
    diabaticBarrier lam ΔE - forwardBarrier α₀ β₀ ΔE = (ΔE - ΔE₀) ^ 2 / (4 * lam) ∧
      (0 < lam → 0 ≤ diabaticBarrier lam ΔE - forwardBarrier α₀ β₀ ΔE) := by
  dsimp only
  refine ⟨?_, ?_⟩
  · unfold diabaticBarrier forwardBarrier
    field_simp
    ring
  · intro hp
    unfold diabaticBarrier forwardBarrier
    field_simp
    nlinarith [sq_nonneg (ΔE - ΔE₀)]

/-- Existence of compatible kinetic prefactors. -/
theorem BellEvansPolanyiModel_nonempty : Nonempty BellEvansPolanyiModel :=
  ⟨{ R := 1, R_pos := one_pos, T := 1, T_pos := one_pos, ΔS := 1,
     Af := Real.exp 1, Af_pos := Real.exp_pos _, Ar := 1, Ar_pos := one_pos,
     prefactor_ratio := by simp }⟩

open Chemlib.Kinetics.ActivatedRateClass Chemlib.Foundations.Units

/-- Forward activated step with the linear enthalpy barrier. -/
def forwardStep (α β H : ℝ) : ArrheniusProcess :=
  ⟨M.Af, forwardBarrier α β H, M.Af_pos⟩

/-- Reverse activated step with the thermodynamically paired barrier. -/
def reverseStep (α β H : ℝ) : ArrheniusProcess :=
  ⟨M.Ar, reverseBarrier α β H, M.Ar_pos⟩

/-- The activated interface recovers the forward Bell–Evans–Polanyi rate. -/
@[chemlib_simp] theorem forwardStep_rate (α β H : ℝ) :
    ActivatedRateLaw.rate (forwardStep M α β H) (M.R * M.T) = forwardRate M α β H :=
  rate_eq_arrhenius _ _ _

/-- For the same nonzero coverage, the ratio of the per-site fluxes is the
equilibrium constant, independent of denticity and lattice size. -/
theorem flux_ratio (α β H : ℝ) {N m : ℕ} (hN : 0 < N) (hm : 0 < m)
    (θ : Quantity Dimensionless) (hθ : 0 < θ.value) :
    (PolanyiWigner.activatedFlux (forwardStep M α β H) M.toThermalState N m θ).value /
      (PolanyiWigner.activatedFlux (reverseStep M α β H) M.toThermalState N m θ).value =
      equilibriumConstant H M.ΔS M.R M.T := by
  rw [PolanyiWigner.activatedFlux_eq _ _ hN hm, PolanyiWigner.activatedFlux_eq _ _ hN hm,
    mul_div_mul_right _ _ hθ.ne', rate_eq_arrhenius, rate_eq_arrhenius]
  exact rateRatio_eq_equilibriumConstant M α β H

end
end FormalChem.SurfaceAndCatalysis.BellEvansPolanyi
