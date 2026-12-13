import Chemlib.Thermodynamics.ChemicalEquilibrium
import FormalChem.Thermodynamics.EntropyProduction

/-!
# De Donder affinity and entropy production of chemical reactions

Catalog entry `CAT-THERMO-025`. Reference: Kondepudi and Prigogine,
*Modern Thermodynamics*, 2nd ed. (2014), Ch. 8.

## ModelAssumptions

At fixed temperature and pressure the composition differential of Gibbs energy is
`dG = ∑ μᵢ dnᵢ`. The homogeneous closed system exchanges heat at its own temperature
and performs only pressure–volume work. Subtracting the entropy inflow from heat
leaves the internal entropy production. Species rates follow the stoichiometry.

The activity law uses positive activities. For a reversible elementary channel,
`ModelAssumptions` specifies positive gas constant, temperature and one-way rates,
and local detailed balance in the Marcelin–De Donder form. Positivity and the
equality conditions for entropy production follow from these assumptions.
Coarse reaction coordinates may instead be constrained to move together, as in
the ATP-driven example. There the second law constrains their combined power.
-/

namespace FormalChem.Thermodynamics.DeDonderAffinity

open Chemlib.Thermodynamics.ChemicalEquilibrium Matrix
open scoped BigOperators Matrix

noncomputable section

variable {ι ρ : Type*} [Fintype ι] [Fintype ρ]

/-- Affinity for stoichiometry signed positively for products. -/
def affinity (ν μ : ι → ℝ) : ℝ := -(∑ i, ν i * μ i)

/-- Columns of the stoichiometric matrix index reaction extents. -/
def networkAffinity (N : Matrix ι ρ ℝ) (μ : ι → ℝ) (r : ρ) : ℝ :=
  affinity (fun i => N i r) μ

omit [Fintype ρ] in
theorem networkAffinity_eq_neg_transpose (N : Matrix ι ρ ℝ) (μ : ι → ℝ) :
    networkAffinity N μ = -(Nᵀ *ᵥ μ) := rfl

/-- Pull back the fixed-temperature, fixed-pressure Gibbs differential along the mole path. -/
theorem gibbs_extent_hasDerivAt (G : (ι → ℝ) → ℝ) (n0 ν μ : ι → ℝ) (ξ : ℝ)
    (D : (ι → ℝ) →L[ℝ] ℝ) (hG : HasFDerivAt G D (fun i => moles n0 ν i ξ))
    (fundamental : ∀ dn, D dn = ∑ i, dn i * μ i) :
    HasDerivAt (fun x => G (fun i => moles n0 ν i x)) (-(affinity ν μ)) ξ := by
  have hn : HasDerivAt (fun x i => moles n0 ν i x) ν ξ :=
    hasDerivAt_pi.mpr fun i => hasDerivAt_moles n0 ν i ξ
  rw [affinity, neg_neg, ← fundamental]
  exact hG.comp_hasDerivAt ξ hn

/-- Species potentials evaluated from activities at the specified state. -/
def activityPotential (μ0 a : ι → ℝ) (R T : ℝ) (i : ι) : ℝ :=
  μ0 i + R * T * Real.log (a i)

/-- Two exact forms of the chemical affinity for a positive activity vector. -/
theorem affinity_mass_action (ν μ0 a : ι → ℝ) {R T : ℝ}
    (ha : ∀ i, 0 < a i) (hR : 0 < R) (hT : 0 < T) :
    let A := affinity ν (activityPotential μ0 a R T)
    let Q := reactionQuotient a ν
    let K := equilibriumConstant (standardReactionGibbs ν μ0) R T
    A = -standardReactionGibbs ν μ0 - R * T * Real.log Q ∧
      A = R * T * Real.log (K / Q) := by
  change -reactionGibbs ν μ0 a R T = _ ∧ -reactionGibbs ν μ0 a R T = _
  constructor
  · rw [reactionGibbs_eq _ _ _ _ _ ha]; ring
  · rw [Real.log_div (equilibriumConstant_pos _ R T).ne' (reactionQuotient_pos a ν ha).ne',
      reactionGibbs_eq_RT_mul_log_ratio _ _ _ _ _ ha (mul_pos hR hT).ne']
    ring

/-- The activity quotient characterizes zero affinity, including nonideal activities. -/
theorem affinity_zero_iff_quotient (ν μ0 a : ι → ℝ) {R T : ℝ}
    (ha : ∀ i, 0 < a i) (hR : 0 < R) (hT : 0 < T) :
    affinity ν (activityPotential μ0 a R T) = 0 ↔
      reactionQuotient a ν = equilibriumConstant (standardReactionGibbs ν μ0) R T :=
  neg_eq_zero.trans (reactionGibbs_eq_zero_iff ν μ0 a R T ha hR hT)

/-- At a feasible ideal-mixture extent, the affinity, quotient and Gibbs derivative
give equivalent equilibrium criteria. -/
theorem extent_equilibrium (n0 ν μ0 : ι → ℝ) {R T ξ : ℝ} (hR : 0 < R) (hT : 0 < T)
    (hm : ∀ i, 0 < moles n0 ν i ξ) (hN : 0 < totalMoles n0 ν ξ) :
    let a := moleFraction n0 ν ξ
    let A := affinity ν (activityPotential μ0 a R T)
    let Q := reactionQuotient a ν
    let K := equilibriumConstant (standardReactionGibbs ν μ0) R T
    let d := deriv (gibbsExtent n0 ν μ0 R T) ξ
    A = -d ∧ (A = 0 ↔ Q = K) ∧ (Q = K ↔ d = 0) := by
  dsimp only
  rw [deriv_eq_reactionGibbs _ _ _ _ _ _ hm hN]
  have ha (i : ι) : 0 < moleFraction n0 ν ξ i := div_pos (hm i) hN
  exact ⟨rfl, affinity_zero_iff_quotient _ _ _ ha hR hT,
    (reactionGibbs_eq_zero_iff _ _ _ _ _ ha hR hT).symm⟩

/-- Chemical power per unit temperature for a network of reactions. -/
def networkProduction (A v : ρ → ℝ) (T : ℝ) : ℝ := (A ⬝ᵥ v) / T

private theorem entropy_balance {T P dS dU dV heat work : ℝ} (hT : 0 < T)
    (gibbs : T * dS = dU + P * dV - work) (firstLaw : dU = heat - P * dV) :
    dS - heat / T = -work / T := by
  field_simp [hT.ne']
  linarith

/-- Gibbs and energy balances with species rates `dnᵢ/dt = νᵢ v`. -/
theorem single_entropy_balance (ν μ : ι → ℝ) {v T P dS dU dV heat : ℝ} (hT : 0 < T)
    (gibbs : T * dS = dU + P * dV - ∑ i, (ν i * v) * μ i)
    (firstLaw : dU = heat - P * dV) :
    dS - heat / T = affinity ν μ * v / T := by
  rw [entropy_balance hT gibbs firstLaw, affinity, neg_mul, Finset.sum_mul]
  simp only [mul_right_comm]

/-- Transform the chemical work from species rates `Nv` to reaction coordinates. -/
theorem network_entropy_balance (N : Matrix ι ρ ℝ) (μ : ι → ℝ) (v : ρ → ℝ)
    {T P dS dU dV heat : ℝ} (hT : 0 < T)
    (gibbs : T * dS = dU + P * dV - μ ⬝ᵥ (N *ᵥ v))
    (firstLaw : dU = heat - P * dV) :
    dS - heat / T = networkProduction (networkAffinity N μ) v T := by
  rw [entropy_balance hT gibbs firstLaw, networkProduction, networkAffinity_eq_neg_transpose,
    neg_dotProduct, dotProduct_comm (Nᵀ *ᵥ μ), dotProduct_transpose_mulVec]

/-- For the upstream linear force–flux law the thermodynamic force is `A/T`. -/
theorem networkProduction_onsager {n : ℕ} (S : EntropyProduction.System n)
    (A : Fin n → ℝ) (T : ℝ) :
    let X := fun r => A r / T
    networkProduction A (EntropyProduction.flux S X) T = EntropyProduction.sigma S X := by
  dsimp only
  rw [EntropyProduction.sigma_flux_force, networkProduction, dotProduct, Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- Local detailed balance for a reversible reaction at the state in question. -/
structure ModelAssumptions (A R T f b : ℝ) : Prop where
  gas_pos : 0 < R
  temp_pos : 0 < T
  forward_pos : 0 < f
  backward_pos : 0 < b
  detailed_balance : A = R * T * Real.log (f / b)

/-- The logarithmic factor and the rate difference have the same strict sign. -/
theorem rate_log_dissipation {f b : ℝ} (hf : 0 < f) (hb : 0 < b) :
    0 ≤ (f - b) * Real.log (f / b) ∧ ((f - b) * Real.log (f / b) = 0 ↔ f = b) := by
  rcases lt_trichotomy f b with h | rfl | h
  · have hp := mul_pos_of_neg_of_neg (sub_neg.mpr h)
      (Real.log_neg (div_pos hf hb) ((div_lt_one hb).mpr h))
    exact ⟨hp.le, iff_of_false hp.ne' h.ne⟩
  · simp
  · have hp := mul_pos (sub_pos.mpr h) (Real.log_pos ((one_lt_div hb).mpr h))
    exact ⟨hp.le, iff_of_false hp.ne' h.ne'⟩

/-- Forward, reverse and zero net rate under local detailed balance. -/
theorem spontaneous_direction {A R T f b : ℝ} (h : ModelAssumptions A R T f b) :
    (0 < A ↔ 0 < f - b) ∧ (A < 0 ↔ f - b < 0) ∧ (A = 0 ↔ f - b = 0) := by
  rw [h.detailed_balance]
  have hRT := mul_pos h.gas_pos h.temp_pos
  have hdiv := div_pos h.forward_pos h.backward_pos
  have hp : 0 < R * T * Real.log (f / b) ↔ 0 < f - b := by
    rw [mul_pos_iff_of_pos_left hRT, Real.log_pos_iff hdiv.le, one_lt_div h.backward_pos, sub_pos]
  have hn : R * T * Real.log (f / b) < 0 ↔ f - b < 0 := by
    calc
      _ ↔ Real.log (f / b) < 0 := by simpa using
        (mul_lt_mul_iff_right₀ hRT (b := Real.log (f / b)) (c := 0))
      _ ↔ _ := by rw [Real.log_neg_iff hdiv, div_lt_one h.backward_pos, sub_neg]
  refine ⟨hp, hn, not_iff_not.mp ?_⟩
  simp only [ne_iff_lt_or_gt, hp, hn]

/-- The per-channel production has an explicit nonnegative value, and vanishes
exactly at equal one-way rates, equivalently at zero affinity. -/
theorem mass_action_production {A R T f b : ℝ} (h : ModelAssumptions A R T f b) :
    let σ := A * (f - b) / T
    σ = R * ((f - b) * Real.log (f / b)) ∧ 0 ≤ σ ∧ (σ = 0 ↔ f = b) ∧ (σ = 0 ↔ A = 0) := by
  dsimp only
  have he : A * (f - b) / T = R * ((f - b) * Real.log (f / b)) := by
    rw [h.detailed_balance]
    field_simp [h.temp_pos.ne']
  obtain ⟨hn, hz⟩ := rate_log_dissipation h.forward_pos h.backward_pos
  have heq : A * (f - b) / T = 0 ↔ f = b := by
    simp [he, h.gas_pos.ne', hz]
  exact ⟨he, he ▸ mul_nonneg h.gas_pos.le hn, heq,
    heq.trans (sub_eq_zero.symm.trans (spontaneous_direction h).2.2.symm)⟩

/-- For elementary reaction coordinates satisfying local detailed balance in each channel,
the full network production is nonnegative. -/
theorem mass_action_network_nonneg (A f b : ρ → ℝ) {R T : ℝ}
    (h : ∀ r, ModelAssumptions (A r) R T (f r) (b r)) :
    0 ≤ networkProduction A (fun r => f r - b r) T := by
  rw [networkProduction, dotProduct, Finset.sum_div]
  exact Finset.sum_nonneg fun r _ => (mass_action_production (h r)).2.1

/-- Along the actual extent history, Gibbs energy decreases at the chemical power. -/
theorem gibbs_time_dissipation {g ξ : ℝ → ℝ} {t A R T f b : ℝ}
    (hg : HasDerivAt g (-A) (ξ t)) (hv : HasDerivAt ξ (f - b) t)
    (h : ModelAssumptions A R T f b) :
    deriv (fun s => g (ξ s)) t = -A * (f - b) ∧ deriv (fun s => g (ξ s)) t ≤ 0 := by
  have hd := (hg.comp t hv).deriv
  change deriv (fun s => g (ξ s)) t = _ at hd
  rw [hd]
  have hp := (le_div_iff₀ h.temp_pos).mp (mass_action_production h).2.1
  exact ⟨rfl, by linarith⟩

/-- The other reaction must supply at least the positive power deficit of an uphill step. -/
theorem coupling_criterion (A₁ v₁ A₂ v₂ : ℝ) (h : A₁ * v₁ < 0) :
    0 ≤ A₁ * v₁ + A₂ * v₂ ↔ 0 < -(A₁ * v₁) ∧ -(A₁ * v₁) ≤ A₂ * v₂ := by
  constructor
  · intro hs; constructor <;> linarith
  · rintro ⟨_, hs⟩; linarith

/-- Unit-rate isomerization A ⇌ B at activities (2,1), with R = T = 1 and zero
standard potentials. The one-way rates are 2 and 1. -/
theorem reversible_isomerization :
    let A := affinity isoStoich (activityPotential isoStandard ![2, 1] 1 1)
    ModelAssumptions A 1 1 2 1 ∧ A = Real.log 2 ∧ 0 < A * (2 - 1) / 1 := by
  dsimp only
  have hA : affinity isoStoich (activityPotential isoStandard ![2, 1] 1 1) = Real.log 2 := by
    simp [affinity, isoStoich, isoStandard, activityPotential, Fin.sum_univ_two]
  rw [hA]
  exact ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩, rfl,
    by simpa using Real.log_pos (by norm_num : (1 : ℝ) < 2)⟩

/-- Tight 1:1 coupling of substrate conversion to ATP hydrolysis at unit flux and temperature.
Rows are substrate, product, ATP, ADP and phosphate (solvent activity fixed).
The assigned potentials make the two power contributions −1 and +3. -/
theorem atp_driven_conversion :
    let N : Matrix (Fin 5) (Fin 2) ℝ := ![![-1, 0], ![1, 0], ![0, -1], ![0, 1], ![0, 1]]
    let A := networkAffinity N ![0, 1, 3, 0, 0]
    let v : Fin 2 → ℝ := ![1, 1]
    A 0 * v 0 = -1 ∧ A 1 * v 1 = 3 ∧ networkProduction A v 1 = 2 := by
  norm_num [networkAffinity, affinity, networkProduction, dotProduct, Fin.sum_univ_succ]

end

end FormalChem.Thermodynamics.DeDonderAffinity
