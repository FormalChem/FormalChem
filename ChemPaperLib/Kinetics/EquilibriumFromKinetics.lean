/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
import ChemPaperLib.Kinetics.ReversibleFirstOrder
import ChemPaperLib.Kinetics.MassAction

/-!
# Equilibrium constants from reversible elementary kinetics

## ModelAssumptions

At fixed temperature, each elementary step has positive forward and reverse
coefficients and obeys mass action. Concentrations are expressed relative to
the standard concentration, with coefficients in the corresponding rate laws,
so the equilibrium constant in the logarithm is dimensionless. Detailed balance
uses a common positive composition. A cycle may repeat a step or traverse it in
reverse: each occurrence is indexed separately and oriented along the cycle.

Reference: K. J. Laidler, *Chemical Kinetics*, 3rd ed. (1987), Ch. 1–2.
-/

namespace ChemPaperLib.Kinetics.EquilibriumFromKinetics

noncomputable section
open Filter Topology
open scoped BigOperators

/-- The upstream first-order model supplies precisely the two positive coefficients. -/
abbrev RatePair := ReversibleFirstOrder.ModelAssumptions

/-- Forward rate coefficient divided by the reverse rate coefficient. -/
def equilibriumConstant (k : RatePair) : ℝ := k.kf / k.kr

private theorem constant_pos (k : RatePair) : 0 < equilibriumConstant k :=
  div_pos k.forward_pos k.reverse_pos

variable {S : Type*} [Fintype S]

/-- Stoichiometric coefficients are natural multiplicities on one common species set. -/
def reactionQuotient (α β : S → ℕ) (c : S → ℝ) : ℝ := monomial β c / monomial α c

private theorem monomial_pos (α : S → ℕ) {c : S → ℝ} (hc : IsPos c) : 0 < monomial α c :=
  Finset.prod_pos fun i _ => pow_pos (hc i) _

/-- The two opposing elementary fluxes agree exactly at the kinetic equilibrium quotient. -/
theorem detailed_balance_iff_quotient (k : RatePair) (α β : S → ℕ) {c : S → ℝ} (hc : IsPos c) :
    k.kf * monomial α c = k.kr * monomial β c ↔ reactionQuotient α β c = equilibriumConstant k := by
  rw [reactionQuotient, equilibriumConstant,
      div_eq_div_iff (monomial_pos α hc).ne' k.reverse_pos.ne']
  constructor <;> intro h <;> linarith only [h]

/-- Standard Gibbs energy inferred from a dimensionless equilibrium constant. -/
def standardGibbs (R T K : ℝ) : ℝ := -(R * T) * Real.log K

/-- At kinetic equilibrium, vanishing reaction Gibbs energy determines its standard value. -/
theorem gibbs_at_detailed_balance (k : RatePair) (α β : S → ℕ) {c : S → ℝ} (hc : IsPos c)
    (h : k.kf * monomial α c = k.kr * monomial β c) (g R T : ℝ) :
    g + R * T * Real.log (reactionQuotient α β c) = 0 ↔ g = -(R * T) * Real.log (k.kf / k.kr) := by
  rw [(detailed_balance_iff_quotient k α β hc).mp h, equilibriumConstant]
  constructor <;> intro he <;> linarith only [he]

/-- With the kinetic standard energy, zero reaction Gibbs energy characterizes balanced fluxes. -/
theorem zero_gibbs_iff_detailed_balance (k : RatePair) (α β : S → ℕ) {c : S → ℝ} (hc : IsPos c)
    {R T : ℝ} (hR : 0 < R) (hT : 0 < T) :
    standardGibbs R T (equilibriumConstant k) + R * T * Real.log (reactionQuotient α β c) = 0 ↔
      k.kf * monomial α c = k.kr * monomial β c := by
  have hQ : 0 < reactionQuotient α β c := div_pos (monomial_pos β hc) (monomial_pos α hc)
  rw [detailed_balance_iff_quotient k α β hc, standardGibbs, neg_mul, neg_add_eq_zero,
    mul_right_inj' (mul_pos hR hT).ne']
  constructor
  · intro h
    simpa [Real.exp_log hQ, Real.exp_log (constant_pos k)] using congrArg Real.exp h.symm
  · intro h
    rw [h]

/-- All three comparisons of the rates, the equilibrium constant, and the Gibbs energy. -/
theorem gibbs_sign_trichotomy (k : RatePair) {R T : ℝ} (hR : 0 < R) (hT : 0 < T) :
    let K := equilibriumConstant k
    let g := standardGibbs R T K
    ((k.kr < k.kf ↔ 1 < K) ∧ (1 < K ↔ g < 0)) ∧
    ((k.kf = k.kr ↔ K = 1) ∧ (K = 1 ↔ g = 0)) ∧
    ((k.kf < k.kr ↔ K < 1) ∧ (K < 1 ↔ 0 < g)) := by
  dsimp only
  have hp := constant_pos k
  have hRT := mul_pos hR hT
  have hz : Real.log (equilibriumConstant k) = 0 ↔ equilibriumConstant k = 1 :=
    ⟨Real.eq_one_of_pos_of_log_eq_zero hp, fun h => by rw [h, Real.log_one]⟩
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · simp [equilibriumConstant, lt_div_iff₀ k.reverse_pos]
  · simp [standardGibbs, neg_mul, mul_pos_iff_of_pos_left hRT, Real.log_pos_iff hp.le]
  · simp [equilibriumConstant, div_eq_iff k.reverse_pos.ne']
  · simp [standardGibbs, hRT.ne', hz]
  · simp [equilibriumConstant, div_lt_iff₀ k.reverse_pos]
  · simp [standardGibbs, neg_mul, mul_neg_iff, hRT, hRT.not_gt, Real.log_neg_iff hp]

/-- Reorient a step by swapping both rate coefficients. -/
def reversed (k : RatePair) : RatePair := ⟨k.kr, k.kf, k.reverse_pos, k.forward_pos⟩

theorem reversal (k : RatePair) (R T : ℝ) :
    equilibriumConstant (reversed k) = (equilibriumConstant k)⁻¹ ∧
    standardGibbs R T (equilibriumConstant (reversed k)) = -standardGibbs R T
        (equilibriumConstant k) := by
  have hk : equilibriumConstant (reversed k) = (equilibriumConstant k)⁻¹ := by
    simp [equilibriumConstant, reversed]
  exact ⟨hk, by rw [hk, standardGibbs, standardGibbs, Real.log_inv]; ring⟩

variable {M : Type*} [Fintype M]

private theorem product_monomials (α : M → S → ℕ) (c : S → ℝ) :
    ∏ m, monomial (α m) c = monomial (fun i => ∑ m, α m i) c := by
  unfold monomial
  rw [Finset.prod_comm]
  simp only [Finset.prod_pow_eq_pow_sum]

/-- The quotient of the summed reaction is the product of its step quotients. -/
theorem composite_quotient (α β : M → S → ℕ) (c : S → ℝ) :
    reactionQuotient (fun i => ∑ m, α m i) (fun i => ∑ m, β m i) c =
      ∏ m, reactionQuotient (α m) (β m) c := by
  simp only [reactionQuotient, Finset.prod_div_distrib, product_monomials]

/-- At common detailed balance the composite constant multiplies and standard energies add. -/
theorem composite_equilibrium (k : M → RatePair) (α β : M → S → ℕ) {c : S → ℝ} (hc : IsPos c)
    (h : ∀ m, (k m).kf * monomial (α m) c = (k m).kr * monomial (β m) c) (R T : ℝ) :
    let K := reactionQuotient (fun i => ∑ m, α m i) (fun i => ∑ m, β m i) c
    K = ∏ m, equilibriumConstant (k m) ∧
      standardGibbs R T K = ∑ m, standardGibbs R T (equilibriumConstant (k m)) := by
  dsimp only
  have hk m := (detailed_balance_iff_quotient (k m) (α m) (β m) hc).mp (h m)
  rw [composite_quotient]
  simp only [hk, true_and, standardGibbs]
  rw [Real.log_prod (fun m _ => (constant_pos (k m)).ne'), Finset.mul_sum]

/-- Stoichiometric closure cancels all concentration factors in the product of balanced fluxes. -/
theorem wegscheider_lewis (k : M → RatePair) (α β : M → S → ℕ) {c : S → ℝ} (hc : IsPos c)
    (h : ∀ m, (k m).kf * monomial (α m) c = (k m).kr * monomial (β m) c)
    (closed : ∀ i, ∑ m, α m i = ∑ m, β m i) :
    (∏ m, (k m).kf) = (∏ m, (k m).kr) ∧ (∏ m, equilibriumConstant (k m)) = 1 := by
  have hk m := (detailed_balance_iff_quotient (k m) (α m) (β m) hc).mp (h m)
  have hp : (∏ m, equilibriumConstant (k m)) = 1 := by
    simp_rw [← hk, ← composite_quotient]
    rw [reactionQuotient, funext closed, div_self (monomial_pos _ hc).ne']
  refine ⟨?_, hp⟩
  simpa only [equilibriumConstant, Finset.prod_div_distrib,
    div_eq_iff (Finset.prod_ne_zero_iff.mpr fun m _ => (k m).reverse_pos.ne'), one_mul] using hp

/-- A positive detailed-balanced triangle exists precisely under the oriented product condition.
The constructive direction chooses the concentration of A as the unit of concentration. -/
theorem triangle_detailed_balance_iff (ab bc ca : RatePair) :
    (∃ a b c : ℝ, 0 < a ∧ 0 < b ∧ 0 < c ∧
      ab.kf * a = ab.kr * b ∧ bc.kf * b = bc.kr * c ∧ ca.kf * c = ca.kr * a) ↔
      ab.kf * bc.kf * ca.kf = ab.kr * bc.kr * ca.kr := by
  constructor
  · rintro ⟨a, b, c, ha, hb, hc, hab, hbc, hca⟩
    apply mul_right_cancel₀ (mul_pos (mul_pos ha hb) hc).ne'
    calc
      _ = (ab.kf * a) * (bc.kf * b) * (ca.kf * c) := by ring
      _ = _ := by rw [hab, hbc, hca]; ring
  · intro h
    refine ⟨1, equilibriumConstant ab, equilibriumConstant ab * equilibriumConstant bc,
      zero_lt_one, constant_pos ab, mul_pos (constant_pos ab) (constant_pos bc), ?_, ?_, ?_⟩ <;>
      unfold equilibriumConstant <;> field_simp [ab.reverse_pos.ne', bc.reverse_pos.ne']
    linarith only [h]

/-- The signed deviation from the line B = K A decays at the upstream relaxation rate. -/
theorem first_order_balance_decay (k : RatePair) {A B : ℝ → ℝ}
    (h : ReversibleFirstOrder.IsSolution k A B) (t : ℝ) :
    B t - equilibriumConstant k * A t =
      (B 0 - equilibriumConstant k * A 0) * Real.exp (-(k.kf + k.kr) * t) := by
  let e := ReversibleFirstOrder.equilibrium k (A 0 + B 0)
  have he : e.2 = equilibriumConstant k * e.1 := by
    dsimp [e, ReversibleFirstOrder.equilibrium, equilibriumConstant]
    field_simp [k.reverse_pos.ne', (add_pos k.forward_pos k.reverse_pos).ne']
  obtain ⟨hA, hB⟩ := ReversibleFirstOrder.deviation_decay h t
  change A t - e.1 = (A 0 - e.1) * _ at hA
  change B t - e.2 = (B 0 - e.2) * _ at hB
  rw [he] at hB
  linear_combination hB - equilibriumConstant k * hA

/-- At positive conserved total, the first-order solution approaches the kinetic rate ratio. -/
theorem first_order_ratio_tendsto (k : RatePair) {A B : ℝ → ℝ}
    (h : ReversibleFirstOrder.IsSolution k A B) (hC : 0 < A 0 + B 0) :
    Tendsto (fun t => B t / A t) atTop (𝓝 (equilibriumConstant k)) := by
  let e := ReversibleFirstOrder.equilibrium k (A 0 + B 0)
  have he : ReversibleFirstOrder.IsEquilibrium k e.1 e.2 ∧ e.1 + e.2 = A 0 + B 0 :=
    ReversibleFirstOrder.equilibrium_iff.mpr rfl
  have heA : 0 < e.1 := div_pos (mul_pos k.reverse_pos hC) (add_pos k.forward_pos k.reverse_pos)
  obtain ⟨hA, hB⟩ := ReversibleFirstOrder.concentrations_tendsto_equilibrium h
  rw [equilibriumConstant, ← ReversibleFirstOrder.equilibrium_ratio he.1 he.2 hC]
  exact hB.div hA heA.ne'

end
end ChemPaperLib.Kinetics.EquilibriumFromKinetics
