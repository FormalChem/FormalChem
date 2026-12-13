/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
import ChemPaperLib.Thermodynamics.GibbsHelmholtz
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin

/-!
# Chemical equilibrium: reaction Gibbs energy, equilibrium constant, and Gibbs minimization

Reference: Atkins & de Paula, *Physical Chemistry*, 10th ed. (2014), Ch. 6.

This module formalizes catalog entry `CAT-THERMO-009`.

For positive activities, `reactionGibbs_eq` expresses the reaction Gibbs energy in
terms of the activity product. For an ideal mixture, `extent_mass_action` identifies
this energy with the derivative along a stoichiometric reaction and proves the three
sign cases relative to the equilibrium constant. Standard potentials refer to the
chosen fixed temperature and pressure. The temperature derivative of the standard-state
constant follows from the upstream Gibbs–Helmholtz theorem in `vanTHoff`.

## stage2_catalog_fix (CAT-THERMO-009 KT3)

At fixed temperature and pressure, equilibrium **minimizes** the Gibbs energy.
For a finite ideal mixture with both positive and negative stoichiometric coefficients
and a nonempty feasible interval, `gibbs_strictConvexOn` proves strict convexity.
`extent_boundary_limits` gives the one-sided limits of the reaction Gibbs energy,
and `equilibrium_exists_unique` gives the unique stationary extent and strict global
minimum on the full feasible set. The isomerization example has equilibrium extent
one half and curvature `4 R T`.
-/

namespace ChemPaperLib.Thermodynamics.ChemicalEquilibrium

open ChemPaperLib.Thermodynamics.MaxwellRelations
open ChemPaperLib.Thermodynamics.GibbsHelmholtz
open scoped Topology

noncomputable section

variable {ι : Type*} [Fintype ι]

/-! ## Part 1. Reaction Gibbs energy and reaction quotient -/

/-- The reaction quotient `Q = ∏ a_i^{ν_i}` with real exponents. -/
def reactionQuotient (a ν : ι → ℝ) : ℝ := ∏ i, a i ^ ν i

theorem reactionQuotient_pos (a ν : ι → ℝ) (ha : ∀ i, 0 < a i) :
    0 < reactionQuotient a ν :=
  Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (ha i) _

theorem log_reactionQuotient (a ν : ι → ℝ) (ha : ∀ i, 0 < a i) :
    Real.log (reactionQuotient a ν) = ∑ i, ν i * Real.log (a i) := by
  rw [reactionQuotient, Real.log_prod (fun i _ => (Real.rpow_pos_of_pos (ha i) (ν i)).ne')]
  exact Finset.sum_congr rfl fun i _ => Real.log_rpow (ha i) (ν i)

/-- Reaction Gibbs energy `Δ_r G = ∑ ν_i μ_i` with `μ_i = μ°_i + R T ln a_i`. -/
def reactionGibbs (ν μ0 a : ι → ℝ) (R T : ℝ) : ℝ :=
  ∑ i, ν i * (μ0 i + R * T * Real.log (a i))

/-- Standard reaction Gibbs energy `Δ_r G° = ∑ ν_i μ°_i`. -/
def standardReactionGibbs (ν μ0 : ι → ℝ) : ℝ := ∑ i, ν i * μ0 i

/-- `Δ_r G = Δ_r G° + R T ln Q`. -/
theorem reactionGibbs_eq (ν μ0 a : ι → ℝ) (R T : ℝ) (ha : ∀ i, 0 < a i) :
    reactionGibbs ν μ0 a R T
      = standardReactionGibbs ν μ0 + R * T * Real.log (reactionQuotient a ν) := by
  rw [reactionGibbs, standardReactionGibbs, log_reactionQuotient a ν ha, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-! ## Part 2. Equilibrium constant and the sign law -/

/-- The equilibrium constant `K = exp(−Δ_r G°/(R T))`. -/
def equilibriumConstant (ΔG0 R T : ℝ) : ℝ := Real.exp (-ΔG0 / (R * T))

theorem equilibriumConstant_pos (ΔG0 R T : ℝ) : 0 < equilibriumConstant ΔG0 R T :=
  Real.exp_pos _

theorem log_equilibriumConstant (ΔG0 R T : ℝ) :
    Real.log (equilibriumConstant ΔG0 R T) = -ΔG0 / (R * T) := by
  rw [equilibriumConstant, Real.log_exp]

/-- `Δ_r G° = −R T ln K`. -/
theorem standardReactionGibbs_eq_neg_RT_mul_log_K (ν μ0 : ι → ℝ) (R T : ℝ) (hRT : R * T ≠ 0) :
    standardReactionGibbs ν μ0
      = -(R * T) * Real.log (equilibriumConstant (standardReactionGibbs ν μ0) R T) := by
  rw [log_equilibriumConstant, mul_comm, div_mul_eq_mul_div, neg_mul_neg, mul_div_assoc,
    div_self hRT, mul_one]

/-- `Δ_r G = R T (ln Q − ln K)`, the master identity behind the sign law. -/
theorem reactionGibbs_eq_RT_mul_log_ratio (ν μ0 a : ι → ℝ) (R T : ℝ)
    (ha : ∀ i, 0 < a i) (hRT : R * T ≠ 0) :
    reactionGibbs ν μ0 a R T
      = R * T * (Real.log (reactionQuotient a ν)
          - Real.log (equilibriumConstant (standardReactionGibbs ν μ0) R T)) := by
  rw [reactionGibbs_eq ν μ0 a R T ha, log_equilibriumConstant, mul_sub, ← mul_div_assoc,
    mul_comm (R * T) (-standardReactionGibbs ν μ0), mul_div_assoc, div_self hRT, mul_one,
    sub_neg_eq_add, add_comm]

/-- Equilibrium condition: `Δ_r G = 0 ↔ Q = K`. -/
theorem reactionGibbs_eq_zero_iff (ν μ0 a : ι → ℝ) (R T : ℝ)
    (ha : ∀ i, 0 < a i) (hR : 0 < R) (hT : 0 < T) :
    reactionGibbs ν μ0 a R T = 0 ↔
      reactionQuotient a ν = equilibriumConstant (standardReactionGibbs ν μ0) R T := by
  have hRT : R * T ≠ 0 := (mul_pos hR hT).ne'
  rw [reactionGibbs_eq_RT_mul_log_ratio ν μ0 a R T ha hRT, mul_eq_zero]
  constructor
  · rintro (h | h)
    · exact absurd h hRT
    · exact Real.log_injOn_pos (Set.mem_Ioi.2 (reactionQuotient_pos a ν ha))
        (Set.mem_Ioi.2 (equilibriumConstant_pos _ R T)) (sub_eq_zero.1 h)
  · intro h; right; rw [h, sub_self]

/-- Forward spontaneity: `Δ_r G < 0 ↔ Q < K`. -/
theorem reactionGibbs_neg_iff (ν μ0 a : ι → ℝ) (R T : ℝ)
    (ha : ∀ i, 0 < a i) (hR : 0 < R) (hT : 0 < T) :
    reactionGibbs ν μ0 a R T < 0 ↔
      reactionQuotient a ν < equilibriumConstant (standardReactionGibbs ν μ0) R T := by
  have hRTpos : 0 < R * T := mul_pos hR hT
  rw [reactionGibbs_eq_RT_mul_log_ratio ν μ0 a R T ha hRTpos.ne',
    ← Real.log_lt_log_iff (reactionQuotient_pos a ν ha) (equilibriumConstant_pos _ R T)]
  constructor
  · intro h; by_contra hc; rw [not_lt] at hc
    nlinarith [mul_nonneg hRTpos.le (sub_nonneg.2 hc)]
  · intro h; nlinarith [mul_pos hRTpos (sub_pos.2 h)]

/-- Reverse spontaneity: `Δ_r G > 0 ↔ Q > K`. -/
theorem reactionGibbs_pos_iff (ν μ0 a : ι → ℝ) (R T : ℝ)
    (ha : ∀ i, 0 < a i) (hR : 0 < R) (hT : 0 < T) :
    0 < reactionGibbs ν μ0 a R T ↔
      equilibriumConstant (standardReactionGibbs ν μ0) R T < reactionQuotient a ν := by
  have hRTpos : 0 < R * T := mul_pos hR hT
  rw [reactionGibbs_eq_RT_mul_log_ratio ν μ0 a R T ha hRTpos.ne',
    ← Real.log_lt_log_iff (equilibriumConstant_pos _ R T) (reactionQuotient_pos a ν ha)]
  constructor
  · intro h; by_contra hc; rw [not_lt] at hc
    nlinarith [mul_nonneg hRTpos.le (sub_nonneg.2 hc)]
  · intro h; nlinarith [mul_pos hRTpos (sub_pos.2 h)]

/-! ## van 't Hoff equation, reusing `GibbsHelmholtz` -/

/-- The equilibrium constant along a temperature path at fixed pressure `P`,
`K(t) = exp(−(G_products(t) − G_reactants(t))/(R t))`, where `G_•` are the standard-state Gibbs
inventories of the products and reactants. -/
def vanTHoffConstant (Up Ur : Field) (qp qr : State → State) (R P t : ℝ) : ℝ :=
  equilibriumConstant (gibbs Up qp (t, P) - gibbs Ur qr (t, P)) R t

/-- **van 't Hoff equation** `d(ln K)/dT = Δ_r H°/(R T²)`, obtained by genuinely reusing the
Gibbs–Helmholtz law `GibbsHelmholtz.van_t_hoff`. The reaction enthalpy is the difference of the
product and reactant enthalpies `enthalpyTP`. -/
theorem vanTHoff {Up Ur : Field} {qp qr : State → State} {z : State}
    (hp : GibbsAt Up qp z) (hr : GibbsAt Ur qr z) (hT : z.1 ≠ 0) {R : ℝ} (hR : R ≠ 0) :
    HasDerivAt (fun t => Real.log (vanTHoffConstant Up Ur qp qr R z.2 t))
      ((enthalpyTP Up qp z - enthalpyTP Ur qr z) / (R * z.1 ^ 2)) z.1 := by
  have heq : ∀ᶠ t in 𝓝 z.1, gibbs Up qp (t, z.2) - gibbs Ur qr (t, z.2)
      = -R * t * Real.log (vanTHoffConstant Up Ur qp qr R z.2 t) := by
    filter_upwards [eventually_ne_nhds hT] with t ht
    rw [vanTHoffConstant, log_equilibriumConstant]
    field_simp
  exact van_t_hoff hp hr hT hR
    (K := fun t => ⟨vanTHoffConstant Up Ur qp qr R z.2 t, Real.exp_pos _⟩) heq

/-- Sign of van 't Hoff: an endothermic reaction (`Δ_r H° > 0`) has `ln K` increasing in `T`. -/
theorem vanTHoff_pos {Up Ur : Field} {qp qr : State → State} {z : State}
    (hT : z.1 ≠ 0) {R : ℝ} (hR : 0 < R)
    (hendo : 0 < enthalpyTP Up qp z - enthalpyTP Ur qr z) :
    0 < (enthalpyTP Up qp z - enthalpyTP Ur qr z) / (R * z.1 ^ 2) :=
  div_pos hendo (by positivity)

/-! ## Part 3. Gibbs energy minimization in the extent of reaction -/

/-- Mole number of species `i` at extent `ξ`: `n_i(ξ) = n_{i,0} + ν_i ξ`. -/
def moles (n0 ν : ι → ℝ) (i : ι) (ξ : ℝ) : ℝ := n0 i + ν i * ξ

/-- Total mole number `N(ξ) = ∑ n_i(ξ)`. -/
def totalMoles (n0 ν : ι → ℝ) (ξ : ℝ) : ℝ := ∑ i, moles n0 ν i ξ

/-- Ideal-mixture Gibbs energy `G(ξ) = ∑ n_i(ξ)(μ°_i + R T ln(n_i(ξ)/N(ξ)))`. -/
def gibbsExtent (n0 ν μ0 : ι → ℝ) (R T : ℝ) (ξ : ℝ) : ℝ :=
  ∑ i, moles n0 ν i ξ * (μ0 i + R * T * Real.log (moles n0 ν i ξ / totalMoles n0 ν ξ))

/-- The value of `G'(ξ)`: the reaction Gibbs energy at extent `ξ`. -/
def gibbsExtentDeriv (n0 ν μ0 : ι → ℝ) (R T : ℝ) (ξ : ℝ) : ℝ :=
  standardReactionGibbs ν μ0
    + R * T * ((∑ i, ν i * Real.log (moles n0 ν i ξ))
      - (∑ i, ν i) * Real.log (totalMoles n0 ν ξ))

/-- The value of `G''(ξ) = R T (∑ ν_i²/n_i − (∑ ν_i)²/N)`. -/
def gibbsExtentSecondDeriv (n0 ν : ι → ℝ) (R T : ℝ) (ξ : ℝ) : ℝ :=
  R * T * ((∑ i, (ν i) ^ 2 / moles n0 ν i ξ) - (∑ i, ν i) ^ 2 / totalMoles n0 ν ξ)

omit [Fintype ι] in
theorem hasDerivAt_moles (n0 ν : ι → ℝ) (i : ι) (ξ : ℝ) :
    HasDerivAt (moles n0 ν i) (ν i) ξ := by
  exact (hasDerivAt_const_mul (ν i)).const_add (n0 i)

theorem hasDerivAt_totalMoles (n0 ν : ι → ℝ) (ξ : ℝ) :
    HasDerivAt (totalMoles n0 ν) (∑ i, ν i) ξ := by
  unfold totalMoles
  exact HasDerivAt.fun_sum fun i _ => hasDerivAt_moles n0 ν i ξ

/-- Derivative of a single Gibbs term `n_i(ξ)(μ°_i + R T ln(n_i/N))`. -/
theorem hasDerivAt_gibbsTerm (n0 ν μ0 : ι → ℝ) (R T : ℝ) (i : ι) (ξ : ℝ)
    (hm : 0 < moles n0 ν i ξ) (hN : 0 < totalMoles n0 ν ξ) :
    HasDerivAt
      (fun x => moles n0 ν i x * (μ0 i + R * T * Real.log (moles n0 ν i x / totalMoles n0 ν x)))
      (ν i * μ0 i + R * T * (ν i * (Real.log (moles n0 ν i ξ) - Real.log (totalMoles n0 ν ξ))
        + ν i - (∑ j, ν j) * (moles n0 ν i ξ / totalMoles n0 ν ξ))) ξ := by
  have hm' := hasDerivAt_moles n0 ν i ξ
  have hN' := hasDerivAt_totalMoles n0 ν ξ
  have hr := hm'.div hN' hN.ne'
  have hlogr := hr.log (div_ne_zero hm.ne' hN.ne')
  have hinner := (hlogr.const_mul (R * T)).const_add (μ0 i)
  have hterm := hm'.mul hinner
  convert hterm using 1
  simp only [Pi.div_apply]
  rw [Real.log_div hm.ne' hN.ne']
  field_simp
  ring

/-- `G'(ξ) = Δ_r G(ξ) = Δ_r G° + R T ln Q(ξ)`. -/
theorem gibbs_first_deriv (n0 ν μ0 : ι → ℝ) (R T ξ : ℝ)
    (hm : ∀ i, 0 < moles n0 ν i ξ) (hN : 0 < totalMoles n0 ν ξ) :
    HasDerivAt (gibbsExtent n0 ν μ0 R T) (gibbsExtentDeriv n0 ν μ0 R T ξ) ξ := by
  have e1 : (∑ i, moles n0 ν i ξ / totalMoles n0 ν ξ) = 1 := by
    rw [← Finset.sum_div]; exact div_self hN.ne'
  have hsumeq : (∑ i, (ν i * μ0 i + R * T * (ν i * (Real.log (moles n0 ν i ξ)
        - Real.log (totalMoles n0 ν ξ)) + ν i - (∑ j, ν j) * (moles n0 ν i ξ / totalMoles n0 ν ξ))))
      = gibbsExtentDeriv n0 ν μ0 R T ξ := by
    rw [gibbsExtentDeriv, standardReactionGibbs, Finset.sum_add_distrib, ← Finset.mul_sum]
    congr 1
    congr 1
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, e1, mul_one,
      add_sub_cancel_right, Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [← hsumeq]
  unfold gibbsExtent
  exact HasDerivAt.fun_sum fun i _ => hasDerivAt_gibbsTerm n0 ν μ0 R T i ξ (hm i) hN

/-- A mole fraction is the activity in the ideal mixture at the reference pressure. -/
def moleFraction (n0 ν : ι → ℝ) (ξ : ℝ) (i : ι) : ℝ :=
  moles n0 ν i ξ / totalMoles n0 ν ξ

/-- At constant temperature and pressure the mole-weighted log-activity derivatives cancel. -/
theorem gibbs_duhem (n0 ν : ι → ℝ) (ξ : ℝ)
    (hm : ∀ i, 0 < moles n0 ν i ξ) (hN : 0 < totalMoles n0 ν ξ) :
    ∑ i, moles n0 ν i ξ * deriv (fun x => Real.log (moleFraction n0 ν x i)) ξ = 0 := by
  have term (i : ι) : moles n0 ν i ξ * deriv (fun x => Real.log (moleFraction n0 ν x i)) ξ =
      ν i - (∑ j, ν j) * (moles n0 ν i ξ / totalMoles n0 ν ξ) := by
    have hd := ((hasDerivAt_moles n0 ν i ξ).div (hasDerivAt_totalMoles n0 ν ξ) hN.ne').log
      (div_ne_zero (hm i).ne' hN.ne')
    change moles n0 ν i ξ * deriv (fun x => Real.log ((moles n0 ν i / totalMoles n0 ν) x)) ξ = _
    rw [hd.deriv, Pi.div_apply]
    field_simp [(hm i).ne', hN.ne']
  simp_rw [term]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_div]
  change (∑ i, ν i) - (∑ i, ν i) * (totalMoles n0 ν ξ / totalMoles n0 ν ξ) = 0
  rw [div_self hN.ne', mul_one, sub_self]

/-- The actual derivative along the reaction equals the stoichiometric sum of potentials. -/
theorem deriv_eq_reactionGibbs (n0 ν μ0 : ι → ℝ) (R T ξ : ℝ)
    (hm : ∀ i, 0 < moles n0 ν i ξ) (hN : 0 < totalMoles n0 ν ξ) :
    deriv (gibbsExtent n0 ν μ0 R T) ξ = reactionGibbs ν μ0 (moleFraction n0 ν ξ) R T := by
  rw [(gibbs_first_deriv n0 ν μ0 R T ξ hm hN).deriv,
    reactionGibbs_eq ν μ0 (moleFraction n0 ν ξ) R T (fun i => div_pos (hm i) hN),
    log_reactionQuotient (moleFraction n0 ν ξ) ν (fun i => div_pos (hm i) hN),
        gibbsExtentDeriv, Finset.sum_mul,
    ← Finset.sum_sub_distrib]
  congr 2
  apply Finset.sum_congr rfl
  intro i _
  rw [moleFraction, Real.log_div (hm i).ne' hN.ne', mul_sub]

/-- Mass action and both spontaneity directions for the derivative of the mixture energy. -/
theorem extent_mass_action (n0 ν μ0 : ι → ℝ) {R T ξ : ℝ} (hR : 0 < R) (hT : 0 < T)
    (hm : ∀ i, 0 < moles n0 ν i ξ) (hN : 0 < totalMoles n0 ν ξ) :
    let d := deriv (gibbsExtent n0 ν μ0 R T) ξ
    let Q := reactionQuotient (moleFraction n0 ν ξ) ν
    let K := equilibriumConstant (standardReactionGibbs ν μ0) R T
    d = standardReactionGibbs ν μ0 + R * T * Real.log Q ∧
      (d = 0 ↔ Q = K) ∧ (d < 0 ↔ Q < K) ∧ (0 < d ↔ K < Q) := by
  dsimp only
  rw [deriv_eq_reactionGibbs _ _ _ _ _ _ hm hN]
  have ha (i : ι) : 0 < moleFraction n0 ν ξ i := div_pos (hm i) hN
  exact ⟨reactionGibbs_eq _ _ _ _ _ ha, reactionGibbs_eq_zero_iff _ _ _ _ _ ha hR hT,
    reactionGibbs_neg_iff _ _ _ _ _ ha hR hT, reactionGibbs_pos_iff _ _ _ _ _ ha hR hT⟩

/-- `G''(ξ) = R T (∑ ν_i²/n_i − (∑ ν_i)²/N)`. -/
theorem gibbs_second_deriv (n0 ν μ0 : ι → ℝ) (R T ξ : ℝ)
    (hm : ∀ i, 0 < moles n0 ν i ξ) (hN : 0 < totalMoles n0 ν ξ) :
    HasDerivAt (gibbsExtentDeriv n0 ν μ0 R T) (gibbsExtentSecondDeriv n0 ν R T ξ) ξ := by
  have hlogm : ∀ i, HasDerivAt (fun x => Real.log (moles n0 ν i x)) (ν i / moles n0 ν i ξ) ξ := by
    intro i
    exact (hasDerivAt_moles n0 ν i ξ).log (hm i).ne'
  have hsum1 : HasDerivAt (fun x => ∑ i, ν i * Real.log (moles n0 ν i x))
      (∑ i, (ν i) ^ 2 / moles n0 ν i ξ) ξ := by
    apply HasDerivAt.fun_sum
    intro i _
    convert (hlogm i).const_mul (ν i) using 1
    ring
  have hlogN : HasDerivAt (fun x => Real.log (totalMoles n0 ν x))
      ((∑ j, ν j) / totalMoles n0 ν ξ) ξ := by
    exact (hasDerivAt_totalMoles n0 ν ξ).log hN.ne'
  have hN2 : HasDerivAt (fun x => (∑ j, ν j) * Real.log (totalMoles n0 ν x))
      ((∑ j, ν j) ^ 2 / totalMoles n0 ν ξ) ξ := by
    convert hlogN.const_mul (∑ j, ν j) using 1
    ring
  exact ((hsum1.sub hN2).const_mul (R * T)).const_add (standardReactionGibbs ν μ0)

/-- The curvature formula is the second derivative of the Gibbs energy itself. -/
theorem deriv_deriv_gibbsExtent (n0 ν μ0 : ι → ℝ) (R T ξ : ℝ)
    (hm : ∀ i, 0 < moles n0 ν i ξ) (hN : 0 < totalMoles n0 ν ξ) :
    deriv (deriv (gibbsExtent n0 ν μ0 R T)) ξ = gibbsExtentSecondDeriv n0 ν R T ξ := by
  have em : ∀ᶠ x in 𝓝 ξ, ∀ i, 0 < moles n0 ν i x := Filter.eventually_all.mpr
    fun i => (hasDerivAt_moles n0 ν i ξ).continuousAt.tendsto.eventually (Ioi_mem_nhds (hm i))
  have e : deriv (gibbsExtent n0 ν μ0 R T) =ᶠ[𝓝 ξ] gibbsExtentDeriv n0 ν μ0 R T := by
    filter_upwards [em, (hasDerivAt_totalMoles n0 ν ξ).continuousAt.tendsto.eventually
        (Ioi_mem_nhds hN)] with x hx ht
    exact (gibbs_first_deriv _ _ _ _ _ _ hx ht).deriv
  exact e.deriv_eq.trans (gibbs_second_deriv _ _ _ _ _ _ hm hN).deriv

/-- The Gibbs energy is convex in the extent: `G''(ξ) ≥ 0` always (Cauchy–Schwarz / Engel form). -/
theorem gibbs_second_deriv_nonneg (n0 ν : ι → ℝ) (R T ξ : ℝ)
    (hR : 0 < R) (hT : 0 < T) (hm : ∀ i, 0 < moles n0 ν i ξ) :
    0 ≤ gibbsExtentSecondDeriv n0 ν R T ξ := by
  have hb : (∑ i, ν i) ^ 2 / totalMoles n0 ν ξ ≤ ∑ i, (ν i) ^ 2 / moles n0 ν i ξ := by
    rw [totalMoles]
    exact Finset.sq_sum_div_le_sum_sq_div Finset.univ ν (fun i _ => hm i)
  rw [gibbsExtentSecondDeriv]
  exact mul_nonneg (mul_pos hR hT).le (sub_nonneg.2 hb)

/-- Mixed signs give a strict Cauchy–Schwarz bound: replacing the coefficients by their
absolute values strictly increases the squared numerator and preserves every squared term. -/
theorem gibbs_second_deriv_pos (n0 ν : ι → ℝ) (R T ξ : ℝ)
    (hR : 0 < R) (hT : 0 < T) (hm : ∀ i, 0 < moles n0 ν i ξ)
    (hp : ∃ i, 0 < ν i) (hn : ∃ i, ν i < 0) :
    0 < gibbsExtentSecondDeriv n0 ν R T ξ := by
  obtain ⟨p, hp⟩ := hp
  obtain ⟨q, hq⟩ := hn
  have hN : 0 < totalMoles n0 ν ξ :=
    Finset.sum_pos' (fun i _ => (hm i).le) ⟨p, Finset.mem_univ _, hm p⟩
  have hlt : (∑ i, ν i) < ∑ i, |ν i| :=
    Finset.sum_lt_sum (fun i _ => le_abs_self _) ⟨q,
        Finset.mem_univ _, by rw [abs_of_neg hq]; linarith⟩
  have hneg : (∑ i, -ν i) < ∑ i, |ν i| :=
    Finset.sum_lt_sum (fun i _ => neg_le_abs _) ⟨p,
        Finset.mem_univ _, by rw [abs_of_pos hp]; linarith⟩
  rw [Finset.sum_neg_distrib] at hneg
  have hs := sq_lt_sq' (neg_lt.mp hneg) hlt
  have hcs := Finset.sq_sum_div_le_sum_sq_div Finset.univ (fun i => |ν i|) (fun i _ => hm i)
  simp only [sq_abs] at hcs
  exact mul_pos (mul_pos hR hT) (sub_pos.mpr ((div_lt_div_of_pos_right hs hN).trans_le hcs))

/-- With both reactants and products present, the reaction Gibbs energy increases with extent. -/
theorem extent_deriv_strictMonoOn (n0 ν μ0 : ι → ℝ) {R T lo hi : ℝ}
    (hR : 0 < R) (hT : 0 < T) (hp : ∃ i, 0 < ν i) (hn : ∃ i, ν i < 0)
    (hm : ∀ x ∈ Set.Ioo lo hi, ∀ i, 0 < moles n0 ν i x) :
    StrictMonoOn (gibbsExtentDeriv n0 ν μ0 R T) (Set.Ioo lo hi) := by
  have hd (x) (hx : x ∈ Set.Ioo lo hi) := gibbs_second_deriv n0 ν μ0 R T x (hm x hx)
    (Finset.sum_pos' (fun i _ => (hm x hx i).le) ⟨hp.choose, Finset.mem_univ _, hm x hx _⟩)
  apply strictMonoOn_of_deriv_pos (convex_Ioo lo hi)
  · exact fun x hx => (hd x hx).continuousAt.continuousWithinAt
  · rw [interior_Ioo]
    exact fun x hx => (hd x hx).deriv.symm ▸ gibbs_second_deriv_pos _ _ _ _ _ hR hT (hm x hx) hp hn

/-- Strict convexity of the physical Gibbs energy on a feasible extent interval. -/
theorem gibbs_strictConvexOn (n0 ν μ0 : ι → ℝ) {R T lo hi : ℝ}
    (hR : 0 < R) (hT : 0 < T) (hp : ∃ i, 0 < ν i) (hn : ∃ i, ν i < 0)
    (hm : ∀ x ∈ Set.Ioo lo hi, ∀ i, 0 < moles n0 ν i x) :
    StrictConvexOn ℝ (Set.Ioo lo hi) (gibbsExtent n0 ν μ0 R T) := by
  have hd (x) (hx : x ∈ Set.Ioo lo hi) := gibbs_first_deriv n0 ν μ0 R T x (hm x hx)
    (Finset.sum_pos' (fun i _ => (hm x hx i).le) ⟨hp.choose, Finset.mem_univ _, hm x hx _⟩)
  apply StrictMonoOn.strictConvexOn_of_deriv (convex_Ioo lo hi)
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
  rw [interior_Ioo]
  intro x hx y hy hxy
  rw [(hd x hx).deriv, (hd y hy).deriv]
  exact extent_deriv_strictMonoOn _ _ _ hR hT hp hn hm hx hy hxy

/-- A function whose derivative is strictly increasing on an open interval and vanishes at an
interior point attains its unique strict global minimum there. -/
theorem strict_min_of_deriv_strictMonoOn {f f' : ℝ → ℝ} {lo hi c : ℝ}
    (hderiv : ∀ x ∈ Set.Ioo lo hi, HasDerivAt f (f' x) x)
    (hmono : StrictMonoOn f' (Set.Ioo lo hi))
    (hc : c ∈ Set.Ioo lo hi) (hc0 : f' c = 0) :
    ∀ x ∈ Set.Ioo lo hi, x ≠ c → f c < f x := by
  intro x hx hxc
  rcases lt_or_gt_of_ne hxc with hlt | hlt
  · have hsub : Set.Icc x c ⊆ Set.Ioo lo hi := Set.ordConnected_Ioo.out hx hc
    have hanti : StrictAntiOn f (Set.Icc x c) := by
      apply strictAntiOn_of_deriv_neg (convex_Icc x c)
      · exact fun y hy => (hderiv y (hsub hy)).continuousAt.continuousWithinAt
      · intro y hy
        rw [interior_Icc] at hy
        rw [(hderiv y (hsub ⟨hy.1.le, hy.2.le⟩)).deriv]
        have hlt' : f' y < f' c := hmono (hsub ⟨hy.1.le, hy.2.le⟩) hc hy.2
        rwa [hc0] at hlt'
    exact hanti (Set.left_mem_Icc.2 hlt.le) (Set.right_mem_Icc.2 hlt.le) hlt
  · have hsub : Set.Icc c x ⊆ Set.Ioo lo hi := Set.ordConnected_Ioo.out hc hx
    have hmono' : StrictMonoOn f (Set.Icc c x) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc c x)
      · exact fun y hy => (hderiv y (hsub hy)).continuousAt.continuousWithinAt
      · intro y hy
        rw [interior_Icc] at hy
        rw [(hderiv y (hsub ⟨hy.1.le, hy.2.le⟩)).deriv]
        have hlt' : f' c < f' y := hmono hc (hsub ⟨hy.1.le, hy.2.le⟩) hy.1
        rwa [hc0] at hlt'
    exact hmono' (Set.left_mem_Icc.2 hlt.le) (Set.right_mem_Icc.2 hlt.le) hlt

/-- Every interior stationary extent is the unique strict global minimizer on its interval. -/
theorem gibbs_strict_global_min (n0 ν μ0 : ι → ℝ) {R T lo hi star : ℝ}
    (hR : 0 < R) (hT : 0 < T) (hp : ∃ i, 0 < ν i) (hn : ∃ i, ν i < 0)
    (hm : ∀ x ∈ Set.Ioo lo hi, ∀ i, 0 < moles n0 ν i x)
    (hstar : star ∈ Set.Ioo lo hi) (hstat : gibbsExtentDeriv n0 ν μ0 R T star = 0) :
    ∀ y ∈ Set.Ioo lo hi, y ≠ star → gibbsExtent n0 ν μ0 R T star < gibbsExtent n0 ν μ0 R T y :=
  strict_min_of_deriv_strictMonoOn (fun x hx => gibbs_first_deriv n0 ν μ0 R T x (hm x hx)
    (Finset.sum_pos' (fun i _ => (hm x hx i).le) ⟨hp.choose, Finset.mem_univ _, hm x hx _⟩))
    (extent_deriv_strictMonoOn _ _ _ hR hT hp hn hm) hstar hstat

omit [Fintype ι] in
/-- The full feasible set is a bounded open interval. Its endpoints are attained roots
of a product inventory on the left and a reactant inventory on the right. An arbitrary
feasible reference extent suffices, including when the initial inventory lies on a boundary. -/
theorem feasible_extent_interval [Finite ι] (n0 ν : ι → ℝ) {ref : ℝ}
    (href : ∀ i, 0 < moles n0 ν i ref) (hp : ∃ i, 0 < ν i) (hn : ∃ i, ν i < 0) :
    ∃ lo hi : ℝ, ref ∈ Set.Ioo lo hi ∧
      (∀ x, x ∈ Set.Ioo lo hi ↔ ∀ i, 0 < moles n0 ν i x) ∧
      (∃ i, moles n0 ν i lo = 0) ∧ (∃ i, moles n0 ν i hi = 0) := by
  let := Fintype.ofFinite ι
  classical
  let root (i : ι) := -n0 i / ν i
  let pos := Finset.univ.filter (fun i => 0 < ν i)
  let neg := Finset.univ.filter (fun i => ν i < 0)
  have memPos (i) : i ∈ pos ↔ 0 < ν i := by simp [pos]
  have memNeg (i) : i ∈ neg ↔ ν i < 0 := by simp [neg]
  obtain ⟨p, hpp, hmax⟩ := pos.exists_max_image root ⟨hp.choose, (memPos _).2 hp.choose_spec⟩
  obtain ⟨q, hqq, hmin⟩ := neg.exists_min_image root ⟨hn.choose, (memNeg _).2 hn.choose_spec⟩
  have left (i) (h : 0 < ν i) (x : ℝ) : root i < x ↔ 0 < moles n0 ν i x := by
    rw [show root i = -n0 i / ν i from rfl, div_lt_iff₀ h, moles, mul_comm x]
    constructor <;> intro hh <;> linarith
  have right (i) (h : ν i < 0) (x : ℝ) : x < root i ↔ 0 < moles n0 ν i x := by
    rw [show root i = -n0 i / ν i from rfl, lt_div_iff_of_neg h, moles, mul_comm x]
    constructor <;> intro hh <;> linarith
  have hz (i) (h : ν i ≠ 0) : moles n0 ν i (root i) = 0 := by
    unfold moles root
    field_simp
    ring
  refine ⟨root p, root q, ⟨(left _ ((memPos _).1 hpp) _).2 (href _),
    (right _ ((memNeg _).1 hqq) _).2 (href _)⟩, ?_,
    ⟨p, hz _ ((memPos _).1 hpp).ne'⟩, ⟨q, hz _ ((memNeg _).1 hqq).ne⟩⟩
  intro x
  constructor
  · intro hx i
    rcases lt_trichotomy (ν i) 0 with hi | hi | hi
    · exact (right i hi x).1 (hx.2.trans_le (hmin i ((memNeg i).2 hi)))
    · simpa only [moles, hi, zero_mul, add_zero] using href i
    · exact (left i hi x).1 ((hmax i ((memPos i).2 hi)).trans_lt hx.1)
  · intro hx
    exact ⟨(left _ ((memPos _).1 hpp) _).2 (hx _), (right _ ((memNeg _).1 hqq) _).2 (hx _)⟩

open Filter Set

/-- At an endpoint, each exhausted species contributes its stoichiometric coefficient
times the same logarithmic singularity. The remaining terms extend continuously. -/
private theorem boundary_expansion (n0 ν μ0 : ι → ℝ) (R T b : ℝ)
    (hN : totalMoles n0 ν b ≠ 0) (hz : ∀ i, moles n0 ν i b = 0 → ν i ≠ 0) :
    ∃ rem : ℝ → ℝ, ContinuousAt rem b ∧ ∀ x ≠ b,
      gibbsExtentDeriv n0 ν μ0 R T x =
        (R * T * ∑ i, if moles n0 ν i b = 0 then ν i else 0) * Real.log (x - b) + rem x := by
  classical
  let weight (i : ι) : ℝ := if moles n0 ν i b = 0 then ν i else 0
  let regular (i : ι) (x : ℝ) := ν i * (if moles n0 ν i b = 0 then Real.log (ν i)
    else Real.log (moles n0 ν i x))
  let rem (x : ℝ) := standardReactionGibbs ν μ0 + R * T *
    ((∑ i, regular i x) - (∑ i, ν i) * Real.log (totalMoles n0 ν x))
  refine ⟨rem, ?_, ?_⟩
  · have hr (i : ι) : ContinuousAt (regular i) b := by
      by_cases h : moles n0 ν i b = 0
      · simpa only [regular, ite_eq_left h] using
          (continuousAt_const : ContinuousAt (fun _ : ℝ => ν i * Real.log (ν i)) b)
      · simp only [regular, ite_eq_right h]
        exact continuousAt_const.mul ((hasDerivAt_moles n0 ν i b).continuousAt.log h)
    exact continuousAt_const.add (continuousAt_const.mul ((tendsto_finsetSum Finset.univ
        (fun i _ => (hr i).tendsto)).sub
      (continuousAt_const.mul ((hasDerivAt_totalMoles n0 ν b).continuousAt.log hN))))
  · intro x hxb
    have ht (i : ι) : ν i * Real.log (moles n0 ν i x) =
        weight i * Real.log (x - b) + regular i x := by
      by_cases h : moles n0 ν i b = 0
      · have he : moles n0 ν i x = ν i * (x - b) := by dsimp [moles] at h ⊢; linarith
        rw [he, Real.log_mul (hz i h) (sub_ne_zero.mpr hxb)]
        simp only [weight, regular, ite_eq_left h]
        ring
      · simp [weight, regular, h]
    unfold gibbsExtentDeriv
    simp_rw [ht]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul]
    dsimp only [rem, weight]
    ring

private theorem log_distance_tendsto (b : ℝ) :
    Tendsto (fun x => Real.log (x - b)) (𝓝[≠] b) atBot := by
  apply Real.tendsto_log_nhdsNE_zero.comp
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · simpa only [Pi.sub_def, id_eq, sub_self] using
      ((continuousAt_id.sub (continuousAt_const (y := b))).tendsto.mono_left
        (nhdsWithin_le_nhds : 𝓝[≠] b ≤ 𝓝 b))
  · filter_upwards [self_mem_nhdsWithin] with x hx
    exact sub_ne_zero.mpr hx

/-- At the maximal feasible endpoints the reaction Gibbs energy diverges with opposite
signs, even when several species are exhausted at the same endpoint. -/
theorem extent_boundary_limits (n0 ν μ0 : ι → ℝ) {R T lo hi ref : ℝ}
    (hR : 0 < R) (hT : 0 < T) (hp : ∃ i, 0 < ν i) (hn : ∃ i, ν i < 0)
    (href : ref ∈ Ioo lo hi) (hm : ∀ x ∈ Ioo lo hi, ∀ i, 0 < moles n0 ν i x)
    (hl : ∃ i, moles n0 ν i lo = 0) (hu : ∃ i, moles n0 ν i hi = 0) :
    Tendsto (gibbsExtentDeriv n0 ν μ0 R T) (𝓝[>] lo) atBot ∧
    Tendsto (gibbsExtentDeriv n0 ν μ0 R T) (𝓝[<] hi) atTop := by
  classical
  have hab := href.1.trans href.2
  have closedFeas (i : ι) : Icc lo hi ⊆ {x | 0 ≤ moles n0 ν i x} := by
    rw [← closure_Ioo hab.ne]
    apply closure_minimal (fun x hx => (hm x hx i).le)
    exact isClosed_le continuous_const (continuous_iff_continuousAt.mpr fun x =>
      (hasDerivAt_moles n0 ν i x).continuousAt)
  have hlpos (i) (h : moles n0 ν i lo = 0) : 0 < ν i := by
    have hh := hm ref href i
    have hd : 0 < ν i * (ref - lo) := by dsimp [moles] at h hh; linarith
    exact pos_of_mul_pos_left hd (sub_nonneg.mpr href.1.le)
  have huneg (i) (h : moles n0 ν i hi = 0) : ν i < 0 := by
    have hh := hm ref href i
    have hd : ν i * (hi - ref) < 0 := by dsimp [moles] at h hh; linarith
    exact neg_of_mul_neg_left hd (sub_nonneg.mpr href.2.le)
  have hnl (i) : 0 ≤ moles n0 ν i lo := closedFeas i (left_mem_Icc.mpr hab.le)
  have hnu (i) : 0 ≤ moles n0 ν i hi := closedFeas i (right_mem_Icc.mpr hab.le)
  have hNl : 0 < totalMoles n0 ν lo := Finset.sum_pos' (fun i _ => hnl i)
    ⟨hn.choose, Finset.mem_univ _, (hnl _).lt_of_ne (fun h =>
        (hlpos _ h.symm).not_gt hn.choose_spec)⟩
  have hNu : 0 < totalMoles n0 ν hi := Finset.sum_pos' (fun i _ => hnu i)
    ⟨hp.choose, Finset.mem_univ _, (hnu _).lt_of_ne (fun h =>
        (huneg _ h.symm).not_gt hp.choose_spec)⟩
  have coeffLeft : 0 < ∑ i, if moles n0 ν i lo = 0 then ν i else 0 := by
    apply Finset.sum_pos'
    · intro i _
      split_ifs with h
      · exact (hlpos i h).le
      · exact le_rfl
    · exact ⟨hl.choose, Finset.mem_univ _, by simpa [hl.choose_spec] using hlpos _ hl.choose_spec⟩
  have coeffRight : (∑ i, if moles n0 ν i hi = 0 then ν i else 0) < 0 := by
    apply Finset.sum_neg'
    · intro i _
      split_ifs with h
      · exact (huneg i h).le
      · exact le_rfl
    · exact ⟨hu.choose, Finset.mem_univ _, by simpa [hu.choose_spec] using huneg _ hu.choose_spec⟩
  constructor
  · obtain ⟨rem, hr, he⟩ := boundary_expansion n0 ν μ0 R T lo hNl.ne' (fun i h => (hlpos i h).ne')
    have lim := (Tendsto.const_mul_atBot (mul_pos (mul_pos hR hT) coeffLeft)
      (log_distance_tendsto lo)).atBot_add (hr.tendsto.mono_left nhdsWithin_le_nhds)
    apply (lim.mono_left (nhdsWithin_mono lo (fun _ h => ne_of_gt h))).congr'
    filter_upwards [self_mem_nhdsWithin] with x hx using (he x (ne_of_gt hx)).symm
  · obtain ⟨rem, hr, he⟩ := boundary_expansion n0 ν μ0 R T hi hNu.ne' (fun i h => (huneg i h).ne)
    have lim := (Tendsto.const_mul_atBot_of_neg (mul_neg_of_pos_of_neg (mul_pos hR hT) coeffRight)
      (log_distance_tendsto hi)).atTop_add (hr.tendsto.mono_left nhdsWithin_le_nhds)
    apply (lim.mono_left (nhdsWithin_mono hi (fun _ h => ne_of_lt h))).congr'
    filter_upwards [self_mem_nhdsWithin] with x hx using (he x (ne_of_lt hx)).symm

/-- On the entire feasible set there exists exactly one stationary extent. It is the
unique strict global minimum. The reference extent need only have positive inventories. -/
theorem equilibrium_exists_unique (n0 ν μ0 : ι → ℝ) {R T ref : ℝ}
    (hR : 0 < R) (hT : 0 < T) (hp : ∃ i, 0 < ν i) (hn : ∃ i, ν i < 0)
    (href : ∀ i, 0 < moles n0 ν i ref) :
    ∃ star, (∀ i, 0 < moles n0 ν i star) ∧ deriv (gibbsExtent n0 ν μ0 R T) star = 0 ∧
      ∀ x, (∀ i, 0 < moles n0 ν i x) →
        (deriv (gibbsExtent n0 ν μ0 R T) x = 0 ↔ x = star) ∧
        (x ≠ star → gibbsExtent n0 ν μ0 R T star < gibbsExtent n0 ν μ0 R T x) := by
  obtain ⟨lo, hi, hr, hfeas, hl, hu⟩ := feasible_extent_interval n0 ν href hp hn
  have hm (x) (hx : x ∈ Ioo lo hi) := (hfeas x).mp hx
  have hN (x) (hx : x ∈ Ioo lo hi) : 0 < totalMoles n0 ν x :=
    Finset.sum_pos' (fun i _ => (hm x hx i).le) ⟨hp.choose, Finset.mem_univ _, hm x hx _⟩
  obtain ⟨hleft, hright⟩ := extent_boundary_limits _ _ μ0 hR hT hp hn hr hm hl hu
  have hc : ContinuousOn (gibbsExtentDeriv n0 ν μ0 R T) (Ioo lo hi) :=
    fun x hx => (gibbs_second_deriv n0 ν μ0 R T x (hm x hx)
        (hN x hx)).continuousAt.continuousWithinAt
  have hab := hr.1.trans hr.2
  obtain ⟨star, hstar, hs⟩ := isPreconnected_Ioo.intermediate_value_Iii
    (le_principal_iff.mpr (Ioo_mem_nhdsGT hab)) (le_principal_iff.mpr (Ioo_mem_nhdsLT hab))
    hc hleft hright (Set.mem_univ (0 : ℝ))
  have hd (x) (hx : x ∈ Ioo lo hi) := (gibbs_first_deriv n0 ν μ0 R T x (hm x hx) (hN x hx)).deriv
  refine ⟨star, hm star hstar, (hd star hstar).trans hs, ?_⟩
  intro x hx
  have hxi := (hfeas x).mpr hx
  rw [hd x hxi]
  refine ⟨?_, gibbs_strict_global_min _ _ _ hR hT hp hn hm hstar hs x hxi⟩
  rw [← hs]
  exact (extent_deriv_strictMonoOn _ _ _ hR hT hp hn hm).injOn.eq_iff hxi hstar

/-! ## Concrete witness: the isomerization `A ⇌ B` -/

/-- Stoichiometry of `A ⇌ B`: `ν_A = −1`, `ν_B = +1`. -/
def isoStoich : Fin 2 → ℝ := ![-1, 1]

/-- Initial inventory for `A ⇌ B`: one mole of `A`, none of `B`. -/
def ison0 : Fin 2 → ℝ := ![1, 0]

/-- Ideal standard potentials for `A ⇌ B` with `K = 1` (`Δ_r G° = 0`). -/
def isoStandard : Fin 2 → ℝ := ![0, 0]

/-- For `A ⇌ B` the extent `ξ* = 1/2` is an equilibrium (`G'(ξ*) = 0`) with closed-form strictly
positive curvature `G''(ξ*) = 4 R T > 0`: a concrete instance of the minimization theorem. -/
theorem isomerization_equilibrium (R T : ℝ) (hR : 0 < R) (hT : 0 < T) :
    gibbsExtentDeriv ison0 isoStoich isoStandard R T (1 / 2) = 0 ∧
      gibbsExtentSecondDeriv ison0 isoStoich R T (1 / 2) = 4 * (R * T) ∧
      0 < gibbsExtentSecondDeriv ison0 isoStoich R T (1 / 2) := by
  have hm0 : moles ison0 isoStoich 0 (1 / 2) = 1 / 2 := by norm_num [moles, ison0, isoStoich]
  have hm1 : moles ison0 isoStoich 1 (1 / 2) = 1 / 2 := by norm_num [moles, ison0, isoStoich]
  have hNt : totalMoles ison0 isoStoich (1 / 2) = 1 := by
    norm_num [totalMoles, Fin.sum_univ_two, moles, ison0, isoStoich]
  have hsec : gibbsExtentSecondDeriv ison0 isoStoich R T (1 / 2) = 4 * (R * T) := by
    rw [gibbsExtentSecondDeriv, Fin.sum_univ_two, Fin.sum_univ_two, hm0, hm1, hNt]
    norm_num [isoStoich]
    ring
  refine ⟨?_, hsec, ?_⟩
  · rw [gibbsExtentDeriv, standardReactionGibbs, Fin.sum_univ_two, Fin.sum_univ_two,
      Fin.sum_univ_two, hm0, hm1, hNt]
    norm_num [isoStoich, isoStandard]
  · rw [hsec]; exact mul_pos (by norm_num) (mul_pos hR hT)
/-- In the isomerization the equimolar composition strictly minimizes the energy over
all feasible extents, and the mass-action quotient equals one. -/
theorem isomerization_minimum (R T : ℝ) (hR : 0 < R) (hT : 0 < T) :
    reactionQuotient (moleFraction ison0 isoStoich (1 / 2)) isoStoich = 1 ∧
    ∀ x ∈ Ioo (0 : ℝ) 1, x ≠ 1 / 2 →
      gibbsExtent ison0 isoStoich isoStandard R T
          (1 / 2) < gibbsExtent ison0 isoStoich isoStandard R T x := by
  have hm (x) (hx : x ∈ Ioo (0 : ℝ) 1) (i : Fin 2) : 0 < moles ison0 isoStoich i x := by
    fin_cases i <;> simp [moles, ison0, isoStoich] <;> linarith [hx.1, hx.2]
  have hs : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  have hN : 0 < totalMoles ison0 isoStoich (1 / 2) := by
    norm_num [totalMoles, Fin.sum_univ_two, moles, ison0, isoStoich]
  have hd := (isomerization_equilibrium R T hR hT).1
  have eqK := (extent_mass_action ison0 isoStoich isoStandard hR hT (hm _ hs) hN).2.1.mp
    ((gibbs_first_deriv _ _ _ _ _ _ (hm _ hs) hN).deriv.trans hd)
  constructor
  · simpa [equilibriumConstant, standardReactionGibbs, Fin.sum_univ_two, isoStandard] using eqK
  · exact gibbs_strict_global_min _ _ _ hR hT ⟨1, by norm_num [isoStoich]⟩
      ⟨0, by norm_num [isoStoich]⟩ hm hs hd


end

end ChemPaperLib.Thermodynamics.ChemicalEquilibrium
