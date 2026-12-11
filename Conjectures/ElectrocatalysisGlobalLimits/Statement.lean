import Conjectures.ElectrocatalysisGlobalLimits.Core
import Conjectures.ElectrocatalysisGlobalLimits.CompatOER
import Conjectures.ElectrocatalysisGlobalLimits.SabatierLSR
import Conjectures.ElectrocatalysisGlobalLimits.TafelNoGo
import Conjectures.ElectrocatalysisGlobalLimits.NonlinearCO2RR

/-!
# Top-Level Theorem Statement Index for Electrocatalysis

This module re-exports the complete suite of main theorems for
*Strict Global Kinetic-Thermodynamic Limits in Nonequilibrium Multi-Step Electrocatalysis*
under `Conjectures.ElectrocatalysisGlobalLimits.Statement`, enabling single-command native
axiom verification via `./scripts/verify_axioms.sh`.
-/

namespace Conjectures.ElectrocatalysisGlobalLimits.Statement

open Conjectures.ElectrocatalysisGlobalLimits
open Papers.ElectrocatalysisHER_OER
open scoped BigOperators Topology

noncomputable section

/-! ## Core Foundations (Theorems C0–C3) -/

theorem c0_exp_weighted_jensen {ι : Type*} [Fintype ι] (p a : ι → ℝ)
    (hp : ∀ x, 0 < p x) (hsum : ∑ x, p x = 1) :
    Real.exp (∑ x, p x * a x) ≤ ∑ x, p x * Real.exp (a x) :=
  exp_weighted_jensen p a hp hsum

theorem c0_exp_weighted_jensen_eq_iff {ι : Type*} [Fintype ι] (p a : ι → ℝ)
    (hp : ∀ x, 0 < p x) (hsum : ∑ x, p x = 1) :
    Real.exp (∑ x, p x * a x) = ∑ x, p x * Real.exp (a x) ↔ ∀ x y, a x = a y :=
  exp_weighted_jensen_eq_iff p a hp hsum

theorem c1_unicyclic_steady_exists_unique {m : ℕ} [NeZero m]
    {kp km : Fin m → ℝ} (hp : ∀ i, 0 < kp i) (hm : ∀ i, 0 < km i) :
    (∀ j, 0 < unicyclicSteady kp km j) ∧
    (∑ j, unicyclicSteady kp km j) = 1 ∧
    (∀ i, kp i * unicyclicSteady kp km i - km i * unicyclicSteady kp km (i + 1) =
      unicyclicNetFlux kp km) ∧
    (∀ (θ : Fin m → ℝ) (J : ℝ), (∑ j, θ j) = 1 →
      (∀ i, kp i * θ i - km i * θ (i + 1) = J) →
      θ = unicyclicSteady kp km ∧ J = unicyclicNetFlux kp km) :=
  unicyclic_steady_exists_unique hp hm

theorem c2_christiansenTerm_eq_exp {m : ℕ} [NeZero m] (p : UnicyclicECatParams m)
    (η : ℝ) (i j : Fin m) :
    christiansenTerm (p.kFwd η) (p.kRev η) i j =
      Real.exp (p.logTerm0 i j - p.slopeX i j * p.f * η) :=
  p.christiansenTerm_eq_exp η i j

theorem c2_flux_eq_exp_ratio {m : ℕ} [NeZero m] (p : UnicyclicECatParams m) (η : ℝ) :
    p.flux η = (1 - Real.exp (-p.nTotal * p.f * η)) /
      (∑ i, ∑ j, Real.exp (p.logTerm0 i j - p.slopeX i j * p.f * η)) := by
  rw [p.flux_eq_exp_ratio, p.denom_eq_sum_exp]

theorem c3_compat_oer_denom {kp km : Fin 4 → ℝ}
    (hp : ∀ i, 0 < kp i) (hm : ∀ i, 0 < km i) :
    christiansenDenom kp km * (∏ i, kp i) = oerDenom kp km :=
  christiansenDenom_mul_prod_eq_oerDenom hp hm

theorem c3_compat_oer_netFlux {kp km : Fin 4 → ℝ}
    (hp : ∀ i, 0 < kp i) (hm : ∀ i, 0 < km i) :
    unicyclicNetFlux kp km = oerNetFlux kp km :=
  unicyclicNetFlux_eq_oerNetFlux hp hm

theorem c3_compat_oer_flux (p : UnicyclicECatParams 4) (hn : ∀ i, p.n i = 1) (η : ℝ) :
    p.flux η = oerNetFluxBV p.toOERBVParams η :=
  p.flux_eq_oerNetFluxBV hn η

/-! ## Theorem Suite 1: General m-Step Sabatier Limits & 4-Step OER LSR Penalty -/

theorem thm1a_sabatier_global_ceiling {m : ℕ} [NeZero m] (p : UnicyclicECatParams m)
    {α η : ℝ} (hn : ∀ i, p.n i = 1) (hα : ∀ i, p.α i = α) (hη : 0 < η) :
    p.flux η ≤ p.sabatierCeiling α η :=
  p.sabatier_global_ceiling hn hα hη

theorem thm1a_sabatier_ceiling_eq_m1 {m : ℕ} [NeZero m] [Subsingleton (Fin m)]
    (p : UnicyclicECatParams m) {α η : ℝ}
    (hn : ∀ i, p.n i = 1) (hα : ∀ i, p.α i = α) (hη : 0 < η) :
    p.flux η = p.sabatierCeiling α η :=
  p.sabatier_global_ceiling_eq_iff_m1 hn hα hη

theorem thm1a_sabatier_ceiling_eq_iff {m : ℕ} [NeZero m] (p : UnicyclicECatParams m)
    {α η : ℝ} (hm : 2 ≤ m) (hn : ∀ i, p.n i = 1) (hα : ∀ i, p.α i = α) (hη : 0 < η) :
    p.flux η = p.sabatierCeiling α η ↔
      (∀ i j : Fin m, p.G0 i = p.G0 j) ∧
      (∀ i j : Fin m, p.ν i * Real.exp (-p.β * p.Ea i) = p.ν j * Real.exp (-p.β * p.Ea j)) :=
  p.sabatier_global_ceiling_eq_iff hm hn hα hη

theorem thm1a_sabatier_single_term_ratio {m : ℕ} [NeZero m] (p : UnicyclicECatParams m)
    {α η : ℝ}
    (hG : ∀ i j : Fin m, p.G0 i = p.G0 j)
    (hk : ∀ i j : Fin m, p.ν i * Real.exp (-p.β * p.Ea i) = p.ν j * Real.exp (-p.β * p.Ea j))
    (hn : ∀ i, p.n i = 1) (hα : ∀ i, p.α i = α) (hη : 0 < η) :
    p.singleTermFlux η / p.flux η =
      (m : ℝ) * (1 - Real.exp (-(m : ℝ) * p.f * η)) / (1 - Real.exp (-p.f * η)) :=
  p.sabatier_single_term_ratio hG hk hn hα hη

theorem thm1a_sabatier_single_term_ratio_bounds {m : ℕ} [NeZero m] (p : UnicyclicECatParams m)
    {α η : ℝ} (hm : 2 ≤ m)
    (hG : ∀ i j : Fin m, p.G0 i = p.G0 j)
    (hk : ∀ i j : Fin m, p.ν i * Real.exp (-p.β * p.Ea i) = p.ν j * Real.exp (-p.β * p.Ea j))
    (hn : ∀ i, p.n i = 1) (hα : ∀ i, p.α i = α) (hη : 0 < η) :
    (m : ℝ) < p.singleTermFlux η / p.flux η ∧
      p.singleTermFlux η / p.flux η < (m : ℝ) ^ 2 :=
  p.sabatier_single_term_ratio_bounds hm hG hk hn hα hη

theorem thm1a_het_denom_lower {m : ℕ} [NeZero m] (p : UnicyclicECatParams m)
    {η : ℝ} (hm : 2 ≤ m) (hn : ∀ i, p.n i = 1)
    (hα : ∀ i, 0 < p.α i ∧ p.α i < 1) :
    p.hetPrefactorFwd * Real.exp (-p.harmonicAlpha * p.f * η) +
      p.hetPrefactorRev * Real.exp (-((m : ℝ) - p.harmonicCompAlpha) * p.f * η) ≤ p.denom η :=
  p.sabatier_het_denom_lower hm hn hα

theorem thm1a_het_global_ceiling {m : ℕ} [NeZero m] (p : UnicyclicECatParams m)
    {η : ℝ} (hm : 2 ≤ m) (hn : ∀ i, p.n i = 1)
    (hα : ∀ i, 0 < p.α i ∧ p.α i < 1) (hη : 0 < η) :
    p.flux η ≤ (1 - Real.exp (-(m : ℝ) * p.f * η)) /
      (p.hetPrefactorFwd * Real.exp (-p.harmonicAlpha * p.f * η) +
        p.hetPrefactorRev * Real.exp (-((m : ℝ) - p.harmonicCompAlpha) * p.f * η)) :=
  p.sabatier_het_global_ceiling hm hn hα hη

theorem thm1a_het_fwd_ceiling_strict {m : ℕ} [NeZero m] (p : UnicyclicECatParams m)
    {η : ℝ} (hm : 2 ≤ m) (hn : ∀ i, p.n i = 1)
    (hα : ∀ i, 0 < p.α i ∧ p.α i < 1) (hη : 0 < η) :
    p.flux η < (1 - Real.exp (-(m : ℝ) * p.f * η)) / p.hetPrefactorFwd *
      Real.exp (p.harmonicAlpha * p.f * η) :=
  p.sabatier_het_fwd_ceiling_strict hm hn hα hη

theorem thm1b_oer_lsr_high_ceiling (p4 : UnicyclicECatParams 4)
    {ν₀ Ea₀ α δ η : ℝ} (hn : ∀ i, p4.n i = 1) (hν : ∀ i, p4.ν i = ν₀)
    (hEa : ∀ i, p4.Ea i = Ea₀) (hα : ∀ i, p4.α i = α) (hLSR : p4.G0 3 - p4.G0 1 = δ)
    (hη : 0 < η) :
    let u := p4.f * η
    p4.flux η < (ν₀ / 2) * Real.exp (-p4.β * Ea₀) * (1 - Real.exp (-4 * u)) *
      Real.exp (-(α / 2) * p4.β * δ + α * u) :=
  p4.oer_lsr_high_ceiling hn hν hEa hα hLSR hη

theorem thm1b_oer_lsr_low_ceiling (p4 : UnicyclicECatParams 4)
    {ν₀ Ea₀ α δ η : ℝ} (hn : ∀ i, p4.n i = 1) (hν : ∀ i, p4.ν i = ν₀)
    (hEa : ∀ i, p4.Ea i = Ea₀) (hα : ∀ i, p4.α i = α) (hα₀ : 0 < α) (hα₁ : α < 1)
    (hLSR : p4.G0 3 - p4.G0 1 = δ) (hη : 0 < η) :
    let u := p4.f * η
    p4.flux η < ν₀ * (α ^ α * (1 - α) ^ (1 - α)) * Real.exp (-p4.β * Ea₀) *
      (1 - Real.exp (-4 * u)) * Real.exp (-α * p4.β * δ + 2 * α * u) :=
  p4.oer_lsr_low_ceiling hn hν hEa hα hα₀ hα₁ hLSR hη

theorem thm1b_oer_lsr_crossover_iff {β δ α u : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    (1 / 2) * Real.exp (-(α / 2) * β * δ + α * u) =
      UnicyclicECatParams.lsrWeightFactor α * Real.exp (-α * β * δ + 2 * α * u) ↔
      u = UnicyclicECatParams.oerLSRCrossover β δ α :=
  UnicyclicECatParams.oer_lsr_crossover_iff hα₀ hα₁

theorem thm1b_oer_lsr_crossover_half_iff {β δ α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    UnicyclicECatParams.oerLSRCrossover β δ α = β * δ / 2 ↔ α = 1 / 2 :=
  UnicyclicECatParams.oer_lsr_crossover_half_iff hα₀ hα₁

theorem thm1b_oer_lsr_half_ceiling (p4 : UnicyclicECatParams 4)
    {ν₀ Ea₀ δ η : ℝ} (hn : ∀ i, p4.n i = 1) (hν : ∀ i, p4.ν i = ν₀)
    (hEa : ∀ i, p4.Ea i = Ea₀) (hα : ∀ i, p4.α i = 1 / 2)
    (hLSR : p4.G0 3 - p4.G0 1 = δ) (hη : 0 < η) :
    let u := p4.f * η
    p4.flux η < (ν₀ / 2) * Real.exp (-p4.β * Ea₀) * (1 - Real.exp (-4 * u)) *
      Real.exp (u / 2 - p4.β * δ / 4) / Real.sqrt (1 + Real.exp (p4.β * δ / 2 - u)) :=
  p4.oer_lsr_half_ceiling hn hν hEa hα hLSR hη

theorem thm1b_oer_lsr_half_ceiling_ratio (p4 : UnicyclicECatParams 4)
    {ν₀ Ea₀ δ η : ℝ} (hn : ∀ i, p4.n i = 1) (hν : ∀ i, p4.ν i = ν₀)
    (hEa : ∀ i, p4.Ea i = Ea₀) (hα : ∀ i, p4.α i = 1 / 2)
    (hLSR : p4.G0 3 - p4.G0 1 = δ) (hη : 0 < η) :
    let u := p4.f * η
    p4.flux η / p4.sabatierCeiling (1 / 2) η <
      ((1 - Real.exp (-4 * u)) / (1 - Real.exp (-u))) *
        (2 * Real.exp (-p4.β * δ / 4) / Real.sqrt (1 + Real.exp (p4.β * δ / 2 - u))) :=
  p4.oer_lsr_half_ceiling_ratio hn hν hEa hα hLSR hη

theorem thm1b_oer_lsr_half_ceiling_ratio_tendsto (β δ : ℝ) :
    Filter.Tendsto
      (fun u : ℝ => ((1 - Real.exp (-4 * u)) / (1 - Real.exp (-u))) *
        (2 * Real.exp (-β * δ / 4) / Real.sqrt (1 + Real.exp (β * δ / 2 - u))))
      Filter.atTop (nhds (2 * Real.exp (-β * δ / 4))) :=
  UnicyclicECatParams.oer_lsr_half_ceiling_ratio_tendsto β δ

theorem thm1b_oer_lsr_three_term_doubling (p4 : UnicyclicECatParams 4)
    {ν₀ Ea₀ δ η : ℝ} (hn : ∀ i, p4.n i = 1) (hν : ∀ i, p4.ν i = ν₀)
    (hEa : ∀ i, p4.Ea i = Ea₀) (hα : ∀ i, p4.α i = 1 / 2)
    (hLSR : p4.G0 3 - p4.G0 1 = δ)
    (hx : p4.G0 2 - p4.G0 1 =
      δ / 2 - Real.log (1 + Real.exp (p4.β * δ / 2 - p4.f * η)) / p4.β) :
    christiansenTerm (p4.kFwd η) (p4.kRev η) 1 1 +
        christiansenTerm (p4.kFwd η) (p4.kRev η) 2 1 =
      christiansenTerm (p4.kFwd η) (p4.kRev η) 2 2 ∧
    christiansenTerm (p4.kFwd η) (p4.kRev η) 1 1 +
        christiansenTerm (p4.kFwd η) (p4.kRev η) 2 2 +
        christiansenTerm (p4.kFwd η) (p4.kRev η) 2 1 =
      2 * christiansenTerm (p4.kFwd η) (p4.kRev η) 2 2 :=
  p4.oer_lsr_three_term_doubling hn hν hEa hα hLSR hx

theorem thm1b_oer_lsr_single_term_gt_two_iff (p4 : UnicyclicECatParams 4)
    {η : ℝ} (hη : 0 < η) :
    let B := christiansenTerm (p4.kFwd η) (p4.kRev η) 2 2
    let M := p4.maxChristiansenTerm η
    let S := p4.denom η - 2 * B
    2 < p4.singleTermFlux η / p4.flux η ↔ S > 2 * (M - B) :=
  p4.oer_lsr_single_term_gt_two_iff hη

theorem thm1b_oer_lsr_centered_single_term_gt_two (p4 : UnicyclicECatParams 4)
    {ν₀ Ea₀ δ η : ℝ} (hn : ∀ i, p4.n i = 1) (hν : ∀ i, p4.ν i = ν₀)
    (hEa : ∀ i, p4.Ea i = Ea₀) (hα : ∀ i, p4.α i = 1 / 2) (hδ : 0 ≤ δ)
    (hG0 : p4.G0 0 = 0) (hG1 : p4.G0 1 = -δ / 2)
    (hG2 : p4.G0 2 = -Real.log (1 + Real.exp (p4.β * δ / 2 - p4.f * η)) / p4.β)
    (hG3 : p4.G0 3 = δ / 2) (hη : 0 < η) :
    2 < p4.singleTermFlux η / p4.flux η :=
  p4.oer_lsr_centered_single_term_gt_two hn hν hEa hα hδ hG0 hG1 hG2 hG3 hη

/-! ## Theorem Suite 2: Global Tafel Envelope, Negative-Variance No-Go & Parallel Witness -/

theorem thm2a_hasDerivAt_neg_log_denom {m : ℕ} [NeZero m] (p : UnicyclicECatParams m)
    (η : ℝ) :
    HasDerivAt (fun t => -Real.log (p.denom t)) (p.f * p.alphaTilde η) η :=
  p.hasDerivAt_neg_log_denom η

theorem thm2a_hasDerivAt_log_flux {m : ℕ} [NeZero m] (p : UnicyclicECatParams m)
    {η : ℝ} (hη : 0 < η) :
    HasDerivAt (fun t => Real.log (p.flux t)) (p.f * p.alphaApp η) η :=
  p.hasDerivAt_log_flux hη

theorem thm2a_alphaTilde_mem_Icc_of_bounds {m : ℕ} [NeZero m] (p : UnicyclicECatParams m)
    {a b : ℝ} (η : ℝ) (h : ∀ i j, a ≤ p.slopeX i j ∧ p.slopeX i j ≤ b) :
    a ≤ p.alphaTilde η ∧ p.alphaTilde η ≤ b :=
  p.alphaTilde_mem_Icc_of_bounds η h

theorem thm2a_alphaTilde_envelope_unit_n {m : ℕ} [NeZero m] (p : UnicyclicECatParams m)
    {αMin αMax : ℝ} (η : ℝ)
    (hn : ∀ i, p.n i = 1) (hα : ∀ i, αMin ≤ p.α i ∧ p.α i ≤ αMax) :
    αMin ≤ p.alphaTilde η ∧ p.alphaTilde η ≤ ((m - 1 : ℕ) : ℝ) + αMax :=
  p.alphaTilde_envelope_unit_n η hn hα

theorem thm2a_log_flux_deriv_pos_of_nonneg {m : ℕ} [NeZero m] (p : UnicyclicECatParams m)
    (hn : ∀ i, 0 ≤ p.n i) (hα : ∀ i, 0 ≤ p.α i) {η : ℝ} (hη : 0 < η) :
    0 < p.f * p.alphaApp η :=
  p.log_flux_deriv_pos_of_nonneg hn hα hη

theorem thm2b_hasDerivAt_alphaTilde {m : ℕ} [NeZero m] (p : UnicyclicECatParams m) (η : ℝ) :
    HasDerivAt p.alphaTilde (-p.f * p.slopeVar η) η :=
  p.hasDerivAt_alphaTilde η

theorem thm2b_slopeVar_eq_zero_iff {m : ℕ} [NeZero m] (p : UnicyclicECatParams m) (η : ℝ) :
    p.slopeVar η = 0 ↔ m = 1 :=
  p.slopeVar_eq_zero_iff η

theorem thm2b_slopeVar_pos_iff {m : ℕ} [NeZero m] (p : UnicyclicECatParams m) (η : ℝ) :
    0 < p.slopeVar η ↔ 2 ≤ m :=
  p.slopeVar_pos_iff η

theorem thm2b_log_flux_second_deriv_eq {m : ℕ} [NeZero m] (p : UnicyclicECatParams m)
    {η : ℝ} (hη : 0 < η) :
    deriv (fun t => deriv (fun s => Real.log (p.flux s)) t) η =
      p.f ^ 2 * (-p.slopeVar η - (p.nTotal ^ 2 * Real.exp (p.nTotal * p.f * η)) /
        (Real.exp (p.nTotal * p.f * η) - 1) ^ 2) :=
  p.log_flux_second_deriv_eq hη

theorem thm2b_log_flux_second_deriv_neg {m : ℕ} [NeZero m] (p : UnicyclicECatParams m)
    {η : ℝ} (hη : 0 < η) :
    deriv (fun t => deriv (fun s => Real.log (p.flux s)) t) η < 0 :=
  p.log_flux_second_deriv_neg hη

theorem thm2b_tafelSlope_lt_of_alphaApp_pos {m : ℕ} [NeZero m] (p : UnicyclicECatParams m)
    {η₁ η₂ : ℝ} (hη₁ : 0 < η₁) (hlt : η₁ < η₂) (hα₂ : 0 < p.alphaApp η₂) :
    p.tafelSlope η₁ < p.tafelSlope η₂ :=
  p.tafelSlope_lt_of_alphaApp_pos hη₁ hlt hα₂

theorem thm2b_tafelSlope_strictMonoOn {m : ℕ} [NeZero m] (p : UnicyclicECatParams m)
    (hn : ∀ i, 0 ≤ p.n i) (hα : ∀ i, 0 ≤ p.α i) :
    StrictMonoOn p.tafelSlope (Set.Ioi 0) :=
  p.tafelSlope_strictMonoOn hn hα

theorem thm2b_alphaTilde_deriv_popoviciu_bounds {m : ℕ} [NeZero m] (p : UnicyclicECatParams m)
    {a b : ℝ} (η : ℝ) (h : ∀ i j, a ≤ p.slopeX i j ∧ p.slopeX i j ≤ b) :
    -((b - a) ^ 2 / 4) ≤ (1 / p.f) * deriv p.alphaTilde η ∧
      (1 / p.f) * deriv p.alphaTilde η ≤ 0 :=
  p.alphaTilde_deriv_popoviciu_bounds η h

theorem thm2b_alphaTilde_deriv_popoviciu_unit_n {m : ℕ} [NeZero m] (p : UnicyclicECatParams m)
    {αMin αMax : ℝ} (η : ℝ)
    (hn : ∀ i, p.n i = 1) (hα : ∀ i, αMin ≤ p.α i ∧ p.α i ≤ αMax) :
    -((((m - 1 : ℕ) : ℝ) + αMax - αMin) ^ 2 / 4) ≤ (1 / p.f) * deriv p.alphaTilde η :=
  p.alphaTilde_deriv_popoviciu_unit_n η hn hα

theorem thm2c_parallel_log_sum_second_deriv_identity
    (J1 J2 : ℝ → ℝ) (f a1 a2 c1 c2 η : ℝ)
    (hdiff1 : ∀ᶠ t in nhds η, DifferentiableAt ℝ J1 t)
    (hdiff2 : ∀ᶠ t in nhds η, DifferentiableAt ℝ J2 t)
    (hJ1 : HasDerivAt J1 (J1 η * (f * a1)) η)
    (hJ2 : HasDerivAt J2 (J2 η * (f * a2)) η)
    (hlog1 : HasDerivAt (fun t => Real.log (J1 t)) (f * a1) η)
    (hlog2 : HasDerivAt (fun t => Real.log (J2 t)) (f * a2) η)
    (hu1 : HasDerivAt (fun t => deriv (fun s => Real.log (J1 s)) t) (f ^ 2 * c1) η)
    (hu2 : HasDerivAt (fun t => deriv (fun s => Real.log (J2 s)) t) (f ^ 2 * c2) η)
    (hp1 : 0 < J1 η) (hp2 : 0 < J2 η) :
    HasDerivAt (fun t => deriv (fun s => Real.log (J1 s + J2 s)) t)
      (f ^ 2 * (J1 η / (J1 η + J2 η) * c1 + J2 η / (J1 η + J2 η) * c2 +
        (J1 η / (J1 η + J2 η)) * (J2 η / (J1 η + J2 η)) * (a1 - a2) ^ 2)) η :=
  UnicyclicECatParams.parallel_log_sum_second_deriv_identity J1 J2 f a1 a2 c1 c2 η
    hdiff1 hdiff2 hJ1 hJ2 hlog1 hlog2 hu1 hu2 hp1 hp2

theorem thm2c_parallel_two_cycle_positive_curvature_witness :
    deriv (fun t => deriv (fun s => Real.log (parallelCycleA.flux s)) t) parallelWitnessEta < 0 ∧
    deriv (fun t => deriv (fun s => Real.log (parallelCycleB.flux s)) t) parallelWitnessEta < 0 ∧
    deriv (fun t => deriv (fun s => Real.log (parallelTotalFlux s)) t) parallelWitnessEta
      = 1 / 16 - 64 / 63 ^ 2 ∧
    0 < deriv (fun t => deriv (fun s => Real.log (parallelTotalFlux s)) t) parallelWitnessEta :=
  parallel_two_cycle_positive_curvature_witness

/-! ## Theorem Suite 3: Nonlinear Bimolecular CO₂RR (C₁/C₂) / HER Selectivity & Response -/

theorem thm3a_co2rrVF_sum_eq_zero (r : CO2RRHERRates) (s h c y z : ℝ) :
    (co2rrVF r s h c y z).1 + (co2rrVF r s h c y z).2.1
        + (co2rrVF r s h c y z).2.2.1 + (co2rrVF r s h c y z).2.2.2.1
        + (co2rrVF r s h c y z).2.2.2.2 = 0 :=
  co2rrVF_sum_eq_zero r s h c y z

theorem thm3a_co2rr_unique_positive_steady_state (r : CO2RRHERRates) :
    (0 < r.steadyVac ∧ 0 < r.steadyH ∧ 0 < r.steadyCO ∧ 0 < r.steadyCHO
        ∧ 0 < r.steadyOCCOH) ∧
      (r.steadyVac + r.steadyH + r.steadyCO + r.steadyCHO + r.steadyOCCOH = 1) ∧
      (r.Q2 * r.steadyCO ^ 2 + r.Q1 * r.steadyCO = 1) ∧
      co2rrVF r r.steadyVac r.steadyH r.steadyCO r.steadyCHO r.steadyOCCOH = (0, 0, 0, 0, 0) ∧
      (∀ s h c y z : ℝ, 0 ≤ s → 0 ≤ h → 0 ≤ c → 0 ≤ y → 0 ≤ z →
        s + h + c + y + z = 1 → co2rrVF r s h c y z = (0, 0, 0, 0, 0) →
        (s, h, c, y, z) =
          (r.steadyVac, r.steadyH, r.steadyCO, r.steadyCHO, r.steadyOCCOH)) :=
  co2rr_unique_positive_steady_state r

theorem thm3b_co2rr_selectivity_upper_bound (r : CO2RRHERRates) :
    r.branchRatio + 2 * r.branchRatio ^ 2 < r.chi ∧
      r.branchRatio < (2 * r.chi) / (1 + Real.sqrt (1 + 8 * r.chi)) ∧
      r.branchRatio < (Real.sqrt (1 + 8 * r.chi) - 1) / 4 ∧
      r.branchRatio < r.k2 / r.k1 :=
  co2rr_selectivity_upper_bound r

theorem thm3b_co2rr_carbon_selectivity_bound (r : CO2RRHERRates) :
    r.carbonSelectivityC2 < 1 - 2 / (1 + Real.sqrt (1 + 8 * r.chi)) :=
  co2rr_carbon_selectivity_bound r

theorem thm3b_co2rr_selectivity_eps_tight (χ₀ : ℝ) (hχ₀ : 0 < χ₀) (ε : ℝ)
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ r : CO2RRHERRates, r.chi = χ₀ ∧
      r.branchRatio > (1 - ε) * ((2 * χ₀) / (1 + Real.sqrt (1 + 8 * χ₀))) :=
  co2rr_selectivity_eps_tight χ₀ hχ₀ ε hε

theorem thm3c_co2rr_gammaNL_mem (p : CO2RRBVParams) (η : ℝ) :
    p.gammaNL η ∈ Set.Ioo (0 : ℝ) 1 :=
  p.gammaNL_mem η

theorem thm3c_co2rr_her_log_deriv_bounds (p : CO2RRBVParams) (η : ℝ) :
    -1 ≤ (1 / p.f) * deriv (fun t => Real.log ((p.ratesAt t).rH)) η ∧
      (1 / p.f) * deriv (fun t => Real.log ((p.ratesAt t).rH)) η ≤ 1 ∧
      -1 ≤ (1 / p.f) * deriv (fun t => Real.log (1 + (p.ratesAt t).rH)) η ∧
      (1 / p.f) * deriv (fun t => Real.log (1 + (p.ratesAt t).rH)) η ≤ 1 :=
  co2rr_her_log_deriv_bounds p η

theorem thm3c_co2rr_elasticity_identity (p : CO2RRBVParams) (η : ℝ) :
    HasDerivAt (fun t => Real.log ((p.ratesAt t).steadyCO))
        (p.f * (-(((1 - p.gammaNL η) * p.q1' η + p.gammaNL η * p.q2' η)
          / (1 + p.gammaNL η)))) η ∧
      HasDerivAt (fun t => Real.log ((p.ratesAt t).branchRatio))
        (p.f * ((p.α2 - p.α1) - (((1 - p.gammaNL η) * p.q1' η + p.gammaNL η * p.q2' η)
          / (1 + p.gammaNL η)))) η :=
  co2rr_elasticity_identity p η

theorem thm3c_co2rr_selectivity_sensitivity_envelope (p : CO2RRBVParams) (η : ℝ) :
    (p.α2 - p.α1) - max p.q1Max (p.q2Max / 2)
        ≤ (1 / p.f) * deriv (fun t => Real.log ((p.ratesAt t).branchRatio)) η ∧
      (1 / p.f) * deriv (fun t => Real.log ((p.ratesAt t).branchRatio)) η
        ≤ (p.α2 - p.α1) - min p.q1Min (p.q2Min / 2) :=
  co2rr_selectivity_sensitivity_envelope p η

end
end Conjectures.ElectrocatalysisGlobalLimits.Statement
