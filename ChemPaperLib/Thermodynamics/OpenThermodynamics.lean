/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd

/-!
# Thermodynamics of open systems

## ModelAssumptions

- **Premise structure**: `OpenStoichiometry` (3 local fields — `nuX`, `nuY`, `nuElectron`; no
  parent). `PositiveKinetics` (5 local fields — `domain`, `forward`, `reverse`, `forward_pos`,
  `reverse_pos`; no parent). `LocalDetailedBalance` (4 local fields — `muX`, `muY`, `muElectron`,
  `balance`; no parent). `ActivityKinetics` (7 local fields — `kForward`, `kReverse`,
  `kForward_pos`, `kReverse_pos`, `activity`, `activity_pos`, `ratio`; no parent).
  `FreeEnergyPotential` (2 local fields — `energy`, `gradient`; no parent).
  `EquilibriumReservoirs` (2 local fields — `referencePotential`, `exactAffinity`; no parent).
- **Physical idealizations**: Internal species evolve by net flux while reservoirs and electrons
  supply fixed external potentials.
- **Validity regime**: Positive directional rates on the chosen domain define dimensionless log
  flux ratios. Energy balance additionally uses the potential differential.
- **Failure modes**: A zero reverse flux removes the finite log-ratio interpretation. External
  driving can persist without a reference potential.
- **Regime-independent results**: Rearranging the finite stoichiometric pairing does not require
  detailed balance.
-/

namespace ChemPaperLib.Thermodynamics

open Set
open scoped BigOperators
noncomputable section

/-- Integer reaction coefficients for internal species, reservoirs and electrons. -/
structure OpenStoichiometry (X Y R : Type*) [Fintype X] [Fintype Y] [Fintype R] where
  /-- Net internal species changes per reaction. -/
  nuX : X → R → ℤ
  /-- Net reservoir species changes per reaction. -/
  nuY : Y → R → ℤ
  /-- Net electron change per reaction. -/
  nuElectron : R → ℤ

/-- Forward and reverse reaction rates positive throughout the chosen state domain. -/
structure PositiveKinetics (X R : Type*) where
  /-- Admissible internal states. -/
  domain : Set (X → ℝ)
  /-- Forward reaction flux as a function of state. -/
  forward : R → (X → ℝ) → ℝ
  /-- Reverse reaction flux as a function of state. -/
  reverse : R → (X → ℝ) → ℝ
  forward_pos : ∀ x ∈ domain, ∀ r, 0 < forward r x
  reverse_pos : ∀ x ∈ domain, ∀ r, 0 < reverse r x

variable {X Y R : Type*} [Fintype X] [Fintype Y] [Fintype R]

/-- Forward flux minus reverse flux. -/
def PositiveKinetics.netFlux (K : PositiveKinetics X R) (x : X → ℝ) (r : R) :=
  K.forward r x - K.reverse r x

/-- Species change induced by the reaction fluxes in one stoichiometric block. -/
def blockFlux {I : Type*} (ν : I → R → ℤ) (c : R → ℝ) (i : I) : ℝ := ∑ r, (ν i r : ℝ) * c r

/-- Potential change associated with a reaction column. -/
def stoichPotential {I : Type*} [Fintype I] (ν : I → R → ℤ) (μ : I → ℝ) (r : R) : ℝ :=
  ∑ i, (ν i r : ℝ) * μ i

theorem sum_stoichPotential {I : Type*} [Fintype I] (ν : I → R → ℤ) (μ : I → ℝ) (c : R → ℝ) :
    ∑ r, c r * stoichPotential ν μ r = ∑ i, blockFlux ν c i * μ i := by
  simp only [stoichPotential, blockFlux, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [mul_left_comm, mul_comm]

/-- Internal species velocity obtained from the net reaction fluxes. -/
def OpenStoichiometry.vectorField (N : OpenStoichiometry X Y R) (K : PositiveKinetics X R)
    (x : X → ℝ) := blockFlux N.nuX (K.netFlux x)

/-- Sum of net fluxes weighted by log forward-to-reverse ratios. -/
def PositiveKinetics.entropyProduction (K : PositiveKinetics X R) (x : X → ℝ) :=
  ∑ r, K.netFlux x r * Real.log (K.forward r x / K.reverse r x)

private theorem flux_log_nonneg {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    0 ≤ (a - b) * Real.log (a / b) := by
  rw [Real.log_div ha.ne' hb.ne']
  rcases le_total a b with h | h
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 h)
      (sub_nonpos.2 (Real.strictMonoOn_log.monotoneOn ha hb h))
  · exact mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 (Real.strictMonoOn_log.monotoneOn hb ha h))

omit [Fintype X] in
theorem entropyProduction_nonneg (K : PositiveKinetics X R) {x} (hx : x ∈ K.domain) :
    0 ≤ K.entropyProduction x := Finset.sum_nonneg fun r _ =>
  flux_log_nonneg (K.forward_pos x hx r) (K.reverse_pos x hx r)

omit [Fintype X] in
theorem entropyProduction_eq_zero_iff (K : PositiveKinetics X R) {x} (hx : x ∈ K.domain) :
    K.entropyProduction x = 0 ↔ ∀ r, K.forward r x = K.reverse r x := by
  constructor
  · intro h r
    have ha := K.forward_pos x hx r
    have hb := K.reverse_pos x hx r
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ =>
      flux_log_nonneg (K.forward_pos x hx j) (K.reverse_pos x hx j))).1 h r (Finset.mem_univ r)
    rw [Real.log_div ha.ne' hb.ne', mul_eq_zero] at hzero
    exact hzero.elim sub_eq_zero.mp (fun hlog => Real.log_injOn_pos ha hb (sub_eq_zero.mp hlog))
  · intro h
    simp [PositiveKinetics.entropyProduction, PositiveKinetics.netFlux, h]

/-- Affinity contribution of reservoir species and electrons. -/
def OpenStoichiometry.externalAffinity (N : OpenStoichiometry X Y R) (muY : Y → ℝ)
    (muElectron : ℝ) (r : R) := -stoichPotential N.nuY muY r - (N.nuElectron r : ℝ) * muElectron

/-- Potential representation of the log flux ratios on the kinetic domain. -/
structure LocalDetailedBalance (N : OpenStoichiometry X Y R) (K : PositiveKinetics X R) where
  /-- Internal species potentials at each state. -/
  muX : (X → ℝ) → X → ℝ
  /-- Fixed reservoir species potentials. -/
  muY : Y → ℝ
  /-- Electron potential. -/
  muElectron : ℝ
  balance : ∀ x ∈ K.domain, ∀ r, Real.log (K.forward r x / K.reverse r x) =
    -stoichPotential N.nuX (muX x) r + N.externalAffinity muY muElectron r

variable {N : OpenStoichiometry X Y R} {K : PositiveKinetics X R}

theorem cycle_affinity_eq_external (L : LocalDetailedBalance N K) {x} (hx : x ∈ K.domain)
    (c : R → ℝ) (hc : blockFlux N.nuX c = 0) :
    ∑ r, c r * Real.log (K.forward r x / K.reverse r x) =
      ∑ r, c r * N.externalAffinity L.muY L.muElectron r := by
  simp only [L.balance x hx, mul_add, mul_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib,
    sum_stoichPotential, hc, Pi.zero_apply, zero_mul, Finset.sum_const_zero, neg_zero, zero_add]

/-- At fixed reservoirs, the effective rate constants include the fixed external activities.
The internal activities may be arbitrary positive functions of the state. -/
structure ActivityKinetics (N : OpenStoichiometry X Y R) (K : PositiveKinetics X R) where
  /-- Forward rate constant of each reaction. -/
  kForward : R → ℝ
  /-- Reverse rate constant of each reaction. -/
  kReverse : R → ℝ
  kForward_pos : ∀ r, 0 < kForward r
  kReverse_pos : ∀ r, 0 < kReverse r
  /-- Activity of each internal species at a state. -/
  activity : (X → ℝ) → X → ℝ
  activity_pos : ∀ x ∈ K.domain, ∀ i, 0 < activity x i
  ratio : ∀ x ∈ K.domain, ∀ r, K.forward r x / K.reverse r x =
    (kForward r / kReverse r) * ∏ i, activity x i ^ (-N.nuX i r)

theorem ActivityKinetics.logRatio (A : ActivityKinetics N K) {x} (hx : x ∈ K.domain) (r : R) :
    Real.log (K.forward r x / K.reverse r x) = Real.log (A.kForward r / A.kReverse r) -
      stoichPotential N.nuX (fun i => Real.log (A.activity x i)) r := by
  have hp (i : X) : 0 < A.activity x i ^ (-N.nuX i r) := zpow_pos (A.activity_pos x hx i) _
  rw [A.ratio x hx, Real.log_mul (div_pos (A.kForward_pos r) (A.kReverse_pos r)).ne'
    (Finset.prod_pos (fun i _ => hp i)).ne', Real.log_prod (fun i _ => (hp i).ne')]
  simp [Real.log_zpow, stoichPotential, sub_eq_add_neg]

theorem wegscheider_closed_loop (L : LocalDetailedBalance N K) (A : ActivityKinetics N K)
    (hd : K.domain.Nonempty) (c : R → ℝ) (hX : blockFlux N.nuX c = 0)
    (hY : blockFlux N.nuY c = 0) (he : ∑ r, c r * (N.nuElectron r : ℝ) = 0) :
    ∑ r, c r * Real.log (A.kForward r / A.kReverse r) = 0 := by
  obtain ⟨x, hx⟩ := hd
  have h := cycle_affinity_eq_external L hx c hX
  simp only [A.logRatio hx, OpenStoichiometry.externalAffinity, mul_sub, mul_neg,
    Finset.sum_sub_distrib, Finset.sum_neg_distrib, sum_stoichPotential, hX, hY,
    Pi.zero_apply, zero_mul, Finset.sum_const_zero, neg_zero, sub_zero, ← mul_assoc,
    ← Finset.sum_mul, he] at h
  simpa using h

theorem wegscheider_closed_loop_zpow (L : LocalDetailedBalance N K) (A : ActivityKinetics N K)
    (hd : K.domain.Nonempty) (c : R → ℤ)
    (hX : ∀ i, ∑ r, N.nuX i r * c r = 0) (hY : ∀ i, ∑ r, N.nuY i r * c r = 0)
    (he : ∑ r, c r * N.nuElectron r = 0) :
    ∏ r, (A.kForward r / A.kReverse r) ^ c r = 1 := by
  have h := wegscheider_closed_loop L A hd (fun r => (c r : ℝ))
    (by funext i; change ∑ r, (N.nuX i r : ℝ) * (c r : ℝ) = 0; exact_mod_cast hX i)
    (by funext i; change ∑ r, (N.nuY i r : ℝ) * (c r : ℝ) = 0; exact_mod_cast hY i)
    (by exact_mod_cast he)
  have hp r : 0 < (A.kForward r / A.kReverse r) ^ c r :=
    zpow_pos (div_pos (A.kForward_pos r) (A.kReverse_pos r)) _
  apply Real.log_injOn_pos (x₁ := ∏ r, (A.kForward r / A.kReverse r) ^ c r)
    (Finset.prod_pos (fun r _ => hp r)) (show (0 : ℝ) < 1 by norm_num)
  rw [Real.log_prod (fun r _ => (hp r).ne'), Real.log_one]
  simpa only [Real.log_zpow] using h

/-- Linear functional pairing potentials with state increments. -/
def potentialDifferential (μ : X → ℝ) : (X → ℝ) →L[ℝ] ℝ :=
  ∑ i, μ i • ContinuousLinearMap.proj i

@[simp] theorem potentialDifferential_apply (μ v : X → ℝ) :
    potentialDifferential μ v = ∑ i, μ i * v i := by simp [potentialDifferential]

/-- Free energy whose differential is given by the internal potentials. -/
structure FreeEnergyPotential (L : LocalDetailedBalance N K) where
  /-- Free energy of the internal state. -/
  energy : (X → ℝ) → ℝ
  gradient : ∀ x ∈ K.domain, HasFDerivWithinAt energy (potentialDifferential (L.muX x)) K.domain x

/-- Reference potentials representing the external affinities exactly. -/
structure EquilibriumReservoirs (L : LocalDetailedBalance N K) where
  /-- Internal reference potential for each species. -/
  referencePotential : X → ℝ
  exactAffinity : ∀ r, N.externalAffinity L.muY L.muElectron r =
    stoichPotential N.nuX referencePotential r

/-- Net reaction flux paired with external affinity. -/
def externalPower (L : LocalDetailedBalance N K) (x : X → ℝ) :=
  ∑ r, K.netFlux x r * N.externalAffinity L.muY L.muElectron r

theorem entropyProduction_balance (L : LocalDetailedBalance N K) {x} (hx : x ∈ K.domain) :
    K.entropyProduction x = -potentialDifferential (L.muX x) (N.vectorField K x) +
      externalPower L x := by
  simp only [PositiveKinetics.entropyProduction, L.balance x hx, mul_add, mul_neg,
    Finset.sum_add_distrib, Finset.sum_neg_distrib,
        sum_stoichPotential, potentialDifferential_apply,
    OpenStoichiometry.vectorField, externalPower]
  simp only [mul_comm]

/-- Along an ODE solution, dΦ/dt is the external power minus entropy production.
The time set may include a one-sided initial point. -/
theorem free_energy_balance (L : LocalDetailedBalance N K) (F : FreeEnergyPotential L)
    {s : Set ℝ} {u : ℝ → X → ℝ} {t : ℝ} (ht : t ∈ s) (hu : MapsTo u s K.domain)
    (hode : HasDerivWithinAt u (N.vectorField K (u t)) s t) :
    HasDerivWithinAt (F.energy ∘ u) (externalPower L (u t) - K.entropyProduction (u t)) s t := by
  have hd := (F.gradient (u t) (hu ht)).comp_hasDerivWithinAt t hode hu
  convert hd using 1
  rw [entropyProduction_balance L (hu ht)]
  ring

/-- Free energy minus the linear contribution of the reference potentials. -/
def shiftedFreeEnergy {L : LocalDetailedBalance N K} (F : FreeEnergyPotential L)
    (E : EquilibriumReservoirs L) (x : X → ℝ) :=
        F.energy x - potentialDifferential E.referencePotential x

theorem free_energy_balance_equilibrium (L : LocalDetailedBalance N K) (F : FreeEnergyPotential L)
    (E : EquilibriumReservoirs L) {s : Set ℝ} {u : ℝ → X → ℝ} {t : ℝ} (ht : t ∈ s)
    (hu : MapsTo u s K.domain) (hode : HasDerivWithinAt u (N.vectorField K (u t)) s t) :
    HasDerivWithinAt (shiftedFreeEnergy F E ∘ u) (-K.entropyProduction (u t)) s t ∧
      0 ≤ K.entropyProduction (u t) := by
  refine ⟨?_, entropyProduction_nonneg K (hu ht)⟩
  have hp : externalPower L (u t) =
      potentialDifferential E.referencePotential (N.vectorField K (u t)) := by
    simp only [externalPower, E.exactAffinity, sum_stoichPotential, potentialDifferential_apply,
      OpenStoichiometry.vectorField]
    simp only [mul_comm]
  have hd := (free_energy_balance L F ht hu hode).sub
    ((potentialDifferential E.referencePotential).hasFDerivAt.comp_hasDerivWithinAt t hode)
  rw [hp, sub_right_comm, sub_self, zero_sub] at hd
  exact hd

end
end ChemPaperLib.Thermodynamics
