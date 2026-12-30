module

public import Chemlib.Foundations.Premises
public import FormalChem.SurfaceAndCatalysis.BellEvansPolanyi
public import Chemlib.SurfaceAndCatalysis.CatalyticCycle

/-!
# Sabatier optimum for a two-step catalytic cycle

At unit site loading the two irreversible forward steps have fixed positive
Arrhenius prefactors. The descriptor E is the intermediate formation free
energy relative to the reactant. Increasing E weakens binding, raises the first
BEP barrier, and lowers the second. The slopes, R, and T are positive.
The affine barrier model is extrapolated over the whole real descriptor axis
for the tail limits. Coverage interactions and reverse fluxes are excluded.

Scope note: equal slopes and equal prefactors are sufficient for equal barriers at
the optimum (in general, barrier matching at the optimum requires only
`A₁ / A₂ = α₁ / α₂`, and in general the optimum balances `α₁ / k₁` and `α₂ / k₂`).
The first barrier intercept at descriptor zero is `B₁ − α₁ Gref`. Setting `Gref = 0`
gives the usual half-reaction-free-energy formula in terms of `B₁` and `B₂`. With
constant entropies, the optimal free-energy and enthalpy descriptors differ by
`T S_int`, so their temperature slopes differ by `S_int` (coinciding when `S_int = 0`).
Each turnover requires both waiting times: the TOF is strictly below
both step rates and at most half their geometric mean, with equality in the
latter bound precisely when the rates coincide.

Reference: P. Sabatier, *La Catalyse en Chimie Organique* (1913), Ch. I.

## SabatierOptimumModel

1. `SabatierOptimumModel` extends the thermal state with positive barrier slopes and prefactors, two
   barrier offsets and reference and overall free energies.
2. Two irreversible steps share a site and have opposite affine barrier responses to binding.
3. Barrier energies divided by RT are dimensionless. The mathematical optimum allows every real
   descriptor value, while physical use requires both affine laws to hold there.
4. Reverse flux or coverage-dependent barriers can shift the maximum.
5. The private theorem `series_geometric_bound` bounds the series rate by half the geometric
   mean for any two positive rates, with equality precisely when the rates coincide.

## Physical Scope
- Quantities use the units and types declared by this module.
- Positivity and regularity hypotheses mark its admissible regime.
- Equations follow the stated coordinates and constitutive conventions.
- Results cover the finite or asymptotic regime in their hypotheses.
- Behavior outside those hypotheses is not inferred by these results.
-/

@[expose] public section

namespace FormalChem.SurfaceAndCatalysis.SabatierOptimum

open Chemlib.Foundations.Premises

noncomputable section

open Filter Set Topology
open Chemlib.Kinetics.ArrheniusLaw (arrhenius arrhenius_pos log_arrhenius)

/-- Thermal and kinetic data for two sequential reaction steps. -/
structure SabatierOptimumModel extends ThermalState where
  /-- First slope magnitude. -/
  a : ℝ
  /-- Second slope magnitude. -/
  b : ℝ
  /-- First kinetic prefactor. -/
  A₁ : ℝ
  /-- Second kinetic prefactor. -/
  A₂ : ℝ
  /-- First reference barrier. -/
  B₁ : ℝ
  /-- Second reference barrier. -/
  B₂ : ℝ
  /-- Reference free energy. -/
  Gref : ℝ
  /-- Overall free energy. -/
  G : ℝ
  /-- Positive first slope magnitude. -/
  a_pos : 0 < a
  /-- Positive second slope magnitude. -/
  b_pos : 0 < b
  /-- Positive first prefactor. -/
  A₁_pos : 0 < A₁
  /-- Positive second prefactor. -/
  A₂_pos : 0 < A₂

variable (M : SabatierOptimumModel)

/-- First activation barrier. -/
def barrierOne (x : ℝ) := BellEvansPolanyi.forwardBarrier M.a M.B₁ (x - M.Gref)
/-- Second activation barrier. -/
def barrierTwo (x : ℝ) := BellEvansPolanyi.forwardBarrier M.b M.B₂ (M.G - x)
/-- First elementary rate. -/
def rateOne (x : ℝ) := arrhenius M.A₁ (barrierOne M x) M.R M.T
/-- Second elementary rate. -/
def rateTwo (x : ℝ) := arrhenius M.A₂ (barrierTwo M x) M.R M.T
/-- Turnover frequency of the two-step process. -/
def tof (x : ℝ) := Chemlib.SurfaceAndCatalysis.CatalyticCycle.tof (rateOne M x) 0 (rateTwo M x) 0

private theorem posOne (x : ℝ) : 0 < rateOne M x := arrhenius_pos M.A₁_pos
private theorem posTwo (x : ℝ) : 0 < rateTwo M x := arrhenius_pos M.A₂_pos
private theorem thermal_pos : 0 < M.R * M.T := mul_pos M.R_pos M.T_pos
private theorem slopes_pos : 0 < M.a + M.b := add_pos M.a_pos M.b_pos

/-- Turnover frequency in terms of rates in series. -/
theorem tof_eq_series (x : ℝ) :
    tof M x = rateOne M x * rateTwo M x / (rateOne M x + rateTwo M x) := by
  simp [tof, Chemlib.SurfaceAndCatalysis.CatalyticCycle.tof,
    Chemlib.SurfaceAndCatalysis.CatalyticCycle.rateSum]

/-- Total mean waiting time. -/
def waitingTime (x : ℝ) := (rateOne M x)⁻¹ + (rateTwo M x)⁻¹

private theorem wait_pos (x : ℝ) : 0 < waitingTime M x :=
  add_pos (inv_pos.mpr (posOne M x)) (inv_pos.mpr (posTwo M x))

/-- Turnover frequency is the reciprocal waiting time. -/
theorem tof_eq_inv_wait (x : ℝ) : tof M x = (waitingTime M x)⁻¹ := by
  rw [tof_eq_series, waitingTime, inv_add_inv (posOne M x).ne' (posTwo M x).ne']
  simp [inv_div]

/-- Maximizing free-energy descriptor, allowing independent slopes and prefactors. -/
def optimum :=
  (M.B₂ + M.b * M.G - M.B₁ + M.a * M.Gref +
    M.R * M.T * (Real.log M.A₁ - Real.log M.A₂ + Real.log M.b - Real.log M.a)) /
    (M.a + M.b)

private theorem log_balance (x : ℝ) :
    Real.log (M.a / rateOne M x) - Real.log (M.b / rateTwo M x) =
      (M.a + M.b) * (x - optimum M) / (M.R * M.T) := by
  rw [Real.log_div M.a_pos.ne' (posOne M x).ne',
    Real.log_div M.b_pos.ne' (posTwo M x).ne', rateOne, rateTwo,
    log_arrhenius M.A₁_pos, log_arrhenius M.A₂_pos]
  unfold barrierOne barrierTwo BellEvansPolanyi.forwardBarrier optimum
  field_simp [M.R_pos.ne', M.T_pos.ne', (slopes_pos M).ne']
  ring

/-- Balance of the steps characterizes the optimum. -/
theorem balance_iff_optimum (x : ℝ) :
    M.a / rateOne M x = M.b / rateTwo M x ↔ x = optimum M := by
  have hl : Real.log (M.a / rateOne M x) = Real.log (M.b / rateTwo M x) ↔
      M.a / rateOne M x = M.b / rateTwo M x :=
    Real.log_injOn_pos.eq_iff (div_pos M.a_pos (posOne M x)) (div_pos M.b_pos (posTwo M x))
  rw [← hl, ← sub_eq_zero, log_balance]
  simp [(thermal_pos M).ne', (slopes_pos M).ne', sub_eq_zero]

/-- Rate ratio at the optimal descriptor. -/
theorem rate_ratio_iff_optimum (x : ℝ) :
    rateOne M x / rateTwo M x = M.a / M.b ↔ x = optimum M := by
  rw [← balance_iff_optimum, div_eq_div_iff (posTwo M x).ne' M.b_pos.ne',
    div_eq_div_iff (posOne M x).ne' (posTwo M x).ne']
  grind only [mul_comm]

/-- The reciprocal Arrhenius rate of an affine barrier. -/
private def residence (m c A x : ℝ) := Real.exp (m * x + c) / A

private theorem residence_deriv (m c A x : ℝ) :
    HasDerivAt (residence m c A) (m * residence m c A x) x := by
  apply (((((hasDerivAt_id x).const_mul m).add_const c).exp).div_const A).congr_deriv
  simp [residence, mul_div_assoc, mul_comm]

private def slopeOne := M.a / (M.R * M.T)
private def slopeTwo := -(M.b / (M.R * M.T))
private def offsetOne := (M.B₁ - M.a * M.Gref) / (M.R * M.T)
private def offsetTwo := (M.B₂ + M.b * M.G) / (M.R * M.T)

private theorem wait_one (x : ℝ) :
    (rateOne M x)⁻¹ = residence (slopeOne M) (offsetOne M) M.A₁ x := by
  simp only [rateOne, arrhenius, barrierOne, BellEvansPolanyi.forwardBarrier,
    mul_inv_rev, Real.exp_neg, inv_inv, residence, div_eq_mul_inv, slopeOne, offsetOne]
  congr 2
  ring

private theorem wait_two (x : ℝ) :
    (rateTwo M x)⁻¹ = residence (slopeTwo M) (offsetTwo M) M.A₂ x := by
  simp only [rateTwo, arrhenius, barrierTwo, BellEvansPolanyi.forwardBarrier,
    mul_inv_rev, Real.exp_neg, inv_inv, residence, div_eq_mul_inv, slopeTwo, offsetTwo]
  congr 2
  ring

private def waitSlope (x : ℝ) :=
  slopeOne M * (rateOne M x)⁻¹ + slopeTwo M * (rateTwo M x)⁻¹

private theorem wait_deriv (x : ℝ) :
    HasDerivAt (waitingTime M) (waitSlope M x) x := by
  unfold waitingTime waitSlope
  simp only [wait_one, wait_two]
  exact (residence_deriv ..).add (residence_deriv ..)

private theorem slope_increases : StrictMono (waitSlope M) := by
  apply strictMono_of_deriv_pos
  intro x
  have hd := ((residence_deriv (slopeOne M) (offsetOne M) M.A₁ x).const_mul
    (slopeOne M)).add ((residence_deriv (slopeTwo M) (offsetTwo M) M.A₂ x).const_mul
    (slopeTwo M))
  unfold waitSlope
  simp only [wait_one, wait_two]
  simp only [Pi.add_def] at hd
  rw [hd.deriv]
  simp only [← wait_one, ← wait_two, ← mul_assoc, ← sq]
  exact add_pos (mul_pos (sq_pos_of_pos (div_pos M.a_pos (thermal_pos M))) (inv_pos.2 (posOne M x)))
    (mul_pos (sq_pos_of_ne_zero (neg_ne_zero.mpr (div_pos M.b_pos (thermal_pos M)).ne'))
      (inv_pos.2 (posTwo M x)))

/-- Strict convexity of the reciprocal turnover frequency. -/
theorem inverse_tof_strictConvex :
    StrictConvexOn ℝ univ (fun x => (tof M x)⁻¹) := by
  simp only [tof_eq_inv_wait, inv_inv]
  apply StrictMono.strictConvexOn_univ_of_deriv
  · exact continuous_iff_continuousAt.mpr fun x => (wait_deriv M x).continuousAt
  · simpa only [funext (fun x => (wait_deriv M x).deriv)] using slope_increases M

private theorem slope_zero_iff (x : ℝ) : waitSlope M x = 0 ↔ x = optimum M := by
  rw [← balance_iff_optimum, ← sub_eq_zero]
  have h : waitSlope M x = (M.a / rateOne M x - M.b / rateTwo M x) / (M.R * M.T) := by
    unfold waitSlope slopeOne slopeTwo
    ring
  simp [h, (thermal_pos M).ne', sub_eq_zero]

private theorem tof_deriv (x : ℝ) :
    HasDerivAt (tof M) (-(waitSlope M x) / (waitingTime M x) ^ 2) x := by
  rw [funext (tof_eq_inv_wait M)]
  exact (wait_deriv M x).inv (wait_pos M x).ne'

/-- Stationarity is equivalent to kinetic balance. -/
theorem stationary_iff_balance (x : ℝ) :
    deriv (tof M) x = 0 ↔ M.a / rateOne M x = M.b / rateTwo M x := by
  rw [(tof_deriv M x).deriv, balance_iff_optimum, ← slope_zero_iff]
  simp [(wait_pos M x).ne']

/-- Increasing branch of the activity curve. -/
theorem volcano_strictMono : StrictMonoOn (tof M) (Iic (optimum M)) := by
  apply strictMonoOn_of_deriv_pos (convex_Iic _) (fun x _ =>
    (tof_deriv M x).continuousAt.continuousWithinAt)
  intro x hx
  rw [interior_Iic] at hx
  have h := slope_increases M (show x < optimum M from hx)
  rw [(slope_zero_iff M _).mpr rfl] at h
  rw [(tof_deriv M x).deriv]
  exact div_pos (neg_pos.mpr h) (sq_pos_of_pos (wait_pos M x))

/-- Decreasing branch of the activity curve. -/
theorem volcano_strictAnti : StrictAntiOn (tof M) (Ici (optimum M)) := by
  apply strictAntiOn_of_deriv_neg (convex_Ici _) (fun x _ =>
    (tof_deriv M x).continuousAt.continuousWithinAt)
  intro x hx
  rw [interior_Ici] at hx
  have h := slope_increases M (show optimum M < x from hx)
  rw [(slope_zero_iff M _).mpr rfl] at h
  rw [(tof_deriv M x).deriv]
  exact div_neg_of_neg_of_pos (neg_neg_of_pos h) (sq_pos_of_pos (wait_pos M x))

/-- The optimal descriptor gives a strict global maximum. -/
theorem strict_global_maximum {x : ℝ} (hx : x ≠ optimum M) : tof M x < tof M (optimum M) := by
  rcases lt_or_gt_of_ne hx with h | h
  · exact volcano_strictMono M h.le (show optimum M ≤ optimum M from le_rfl) h
  · exact volcano_strictAnti M (show optimum M ≤ optimum M from le_rfl) h.le h

/-- Characterization of global maximizers. -/
theorem global_maximum_iff (x : ℝ) : (∀ y, tof M y ≤ tof M x) ↔ x = optimum M := by
  constructor
  · intro h
    by_contra hn
    exact (strict_global_maximum M hn).not_ge (h _)
  · rintro rfl y
    rcases eq_or_ne y (optimum M) with rfl | h
    · rfl
    · exact (strict_global_maximum M h).le

private theorem residence_tendsto {l : Filter ℝ} {m c A : ℝ} (hA : 0 < A)
    (h : Tendsto (fun x : ℝ => m * x) l atTop) : Tendsto (residence m c A) l atTop := by
  have ht := Real.tendsto_exp_atTop.comp (tendsto_atTop_add_const_right _ c h)
  exact ht.atTop_div_const hA

/-- Vanishing turnover frequency at the extremes. -/
theorem tof_tendsto_zero :
    Tendsto (tof M) atBot (𝓝 0) ∧ Tendsto (tof M) atTop (𝓝 0) := by
  rw [funext (tof_eq_inv_wait M)]
  constructor
  · apply tendsto_inv_atTop_zero.comp
    apply tendsto_atTop_mono (fun x => show residence _ _ _ x ≤ waitingTime M x by
      rw [← wait_two M x, waitingTime]
      exact le_add_of_nonneg_left (inv_pos.mpr (posOne M x)).le)
    exact residence_tendsto M.A₂_pos (tendsto_id.const_mul_atBot_of_neg
      (neg_neg_of_pos (div_pos M.b_pos (thermal_pos M))))
  · apply tendsto_inv_atTop_zero.comp
    apply tendsto_atTop_mono (fun x => show residence _ _ _ x ≤ waitingTime M x by
      rw [← wait_one M x, waitingTime]
      exact le_add_of_nonneg_right (inv_pos.mpr (posTwo M x)).le)
    exact residence_tendsto M.A₁_pos (tendsto_id.const_mul_atTop (div_pos M.a_pos (thermal_pos M)))

/-- Each elementary rate bounds the turnover frequency. -/
theorem tof_lt_min (x : ℝ) : tof M x < min (rateOne M x) (rateTwo M x) := by
  have h₁ := posOne M x
  have h₂ := posTwo M x
  rw [tof_eq_series, lt_min_iff]
  constructor <;> rw [div_lt_iff₀ (add_pos h₁ h₂)] <;>
    nlinarith only [sq_pos_of_pos h₁, sq_pos_of_pos h₂]

private theorem series_geometric_bound {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    u * v / (u + v) ≤ (1 / 2) * Real.sqrt (u * v) ∧
    (u * v / (u + v) = (1 / 2) * Real.sqrt (u * v) ↔ u = v) := by
  let g := Real.sqrt (u * v)
  have hg : 0 < g := Real.sqrt_pos.2 (mul_pos hu hv)
  have hg2 : g ^ 2 = u * v := Real.sq_sqrt (mul_pos hu hv).le
  have ham : 2 * g ≤ u + v := by
    apply (sq_le_sq₀ (by positivity) (add_pos hu hv).le).mp
    nlinarith only [hg2, sq_nonneg (u - v)]
  change u * v / (u + v) ≤ (1 / 2) * g ∧ (u * v / (u + v) = (1 / 2) * g ↔ u = v)
  rw [div_le_iff₀ (add_pos hu hv), div_eq_iff (add_pos hu hv).ne']
  refine ⟨by nlinarith only [mul_le_mul_of_nonneg_left ham hg.le, hg2], ?_⟩
  constructor
  · intro he
    have he' : g * (2 * g) = g * (u + v) := by nlinarith only [hg2, he]
    have hs := mul_left_cancel₀ hg.ne' he'
    have hz : (u - v) ^ 2 = 0 := by nlinarith only [congrArg (fun t : ℝ => t ^ 2) hs, hg2]
    simpa [sub_eq_zero] using hz
  · rintro rfl
    dsimp [g]
    rw [Real.sqrt_mul_self hu.le]
    ring

/-- Geometric mean bound for turnover frequency. -/
theorem tof_geometric_bound (x : ℝ) :
    tof M x ≤ (1 / 2) * Real.sqrt (rateOne M x * rateTwo M x) ∧
    (tof M x = (1 / 2) * Real.sqrt (rateOne M x * rateTwo M x) ↔
      rateOne M x = rateTwo M x) := by
  rw [tof_eq_series]
  exact series_geometric_bound (posOne M x) (posTwo M x)

/-- Evaluate the peak directly from the parameters, eliminating both step rates. -/
theorem optimal_tof :
    tof M (optimum M) = M.b / (M.a + M.b) * M.A₁ *
      Real.exp (-((M.b * (M.B₁ - M.a * M.Gref) + M.a * (M.B₂ + M.b * M.G) +
        M.a * (M.R * M.T) * (Real.log M.A₁ - Real.log M.A₂ + Real.log M.b - Real.log M.a)) /
        (M.a + M.b) / (M.R * M.T))) := by
  let x := optimum M
  have hb := (rate_ratio_iff_optimum M x).2 rfl
  rw [div_eq_div_iff (posTwo M x).ne' M.b_pos.ne'] at hb
  have hr : tof M x = M.b / (M.a + M.b) * rateOne M x := by
    rw [tof_eq_series]
    field_simp [(add_pos (posOne M x) (posTwo M x)).ne', (slopes_pos M).ne']
    nlinarith only [congrArg (fun z : ℝ => z * rateOne M x) hb]
  rw [hr]
  rw [rateOne, arrhenius, ← mul_assoc]
  congr 4
  unfold barrierOne BellEvansPolanyi.forwardBarrier x optimum
  field_simp [(slopes_pos M).ne', M.R_pos.ne', M.T_pos.ne']
  ring

/-- Optimal descriptor for symmetric slopes. -/
theorem symmetric_optimum (hs : M.b = M.a) (hp : M.A₂ = M.A₁) :
    optimum M = M.G / 2 + (M.B₂ - (M.B₁ - M.a * M.Gref)) / (2 * M.a) := by
  unfold optimum
  rw [hs, hp]
  field_simp [M.a_pos.ne', (add_pos M.a_pos M.a_pos).ne']
  ring

/-- Symmetric optimum at zero reference. -/
theorem symmetric_optimum_zero_reference (hs : M.b = M.a) (hp : M.A₂ = M.A₁)
    (href : M.Gref = 0) :
    optimum M = M.G / 2 + (M.B₂ - M.B₁) / (2 * M.a) := by
  simp [symmetric_optimum M hs hp, href]

/-- Matching of the barriers in the symmetric case. -/
theorem symmetric_barrier_matching (hs : M.b = M.a) (hp : M.A₂ = M.A₁) (x : ℝ) :
    (barrierOne M x = barrierTwo M x ↔ x = optimum M) ∧
    (rateOne M x = rateTwo M x ↔ x = optimum M) := by
  have he : rateOne M x = rateTwo M x ↔ x = optimum M := by
    rw [← rate_ratio_iff_optimum, hs, div_self M.a_pos.ne', div_eq_one_iff_eq (posTwo M x).ne']
  refine ⟨?_, he⟩
  rw [← he, rateOne, rateTwo, arrhenius, arrhenius, hp,
    mul_right_inj' M.A₁_pos.ne', Real.exp_eq_exp, neg_inj, div_left_inj₀ (thermal_pos M).ne']

/-- Peak activity in the symmetric case. -/
theorem symmetric_peak (hs : M.b = M.a) (hp : M.A₂ = M.A₁) :
    tof M (optimum M) = rateOne M (optimum M) / 2 ∧
    tof M (optimum M) = rateTwo M (optimum M) / 2 := by
  have he := ((symmetric_barrier_matching M hs hp _).2).2 rfl
  have h := (tof_geometric_bound M (optimum M)).2.mpr he
  rw [← he, Real.sqrt_mul_self (posOne M _).le] at h
  rw [← he, h]
  constructor <;> ring

/-- Fix the material parameters and set the reaction free energy to ΔH − T ΔS. -/
def atTemperature (H S t : ℝ) (ht : 0 < t) : SabatierOptimumModel :=
  { M with G := H - t * S, T := t, T_pos := ht }

/-- The enthalpy descriptor of the intermediate is its free energy plus t S_int. -/
def optimalEnthalpy (H S Sint t : ℝ) :=
  (H - t * S) / 2 + (M.B₂ - (M.B₁ - M.a * M.Gref)) / (2 * M.a) + t * Sint

/-- Optimal enthalpy at a fixed temperature. -/
theorem optimal_enthalpy_at_temperature (hs : M.b = M.a) (hp : M.A₂ = M.A₁)
    (H S Sint t : ℝ) (ht : 0 < t) :
    optimum (atTemperature M H S t ht) + t * Sint = optimalEnthalpy M H S Sint t := by
  rw [symmetric_optimum (atTemperature M H S t ht) hs hp]
  rfl

/-- Finite shifts of the optimizing descriptors between any two positive temperatures. -/
theorem symmetric_temperature_shift (hs : M.b = M.a) (hp : M.A₂ = M.A₁)
    (H S Sint t u : ℝ) (ht : 0 < t) (hu : 0 < u) :
    let Et := optimum (atTemperature M H S t ht)
    let Eu := optimum (atTemperature M H S u hu)
    Eu - Et = (u - t) * (-S / 2) ∧
      (Eu + u * Sint) - (Et + t * Sint) = (u - t) * (Sint - S / 2) := by
  dsimp only
  rw [symmetric_optimum (atTemperature M H S t ht) hs hp,
    symmetric_optimum (atTemperature M H S u hu) hs hp]
  dsimp only [atTemperature]
  constructor <;> ring

/-- Temperature derivative of the optimal enthalpy. -/
theorem optimal_enthalpy_temperature_deriv (H S Sint t : ℝ) :
    HasDerivAt (optimalEnthalpy M H S Sint) (Sint - S / 2) t := by
  apply ((((((hasDerivAt_id t).mul_const S).const_sub H).div_const 2).add_const
    ((M.B₂ - (M.B₁ - M.a * M.Gref)) / (2 * M.a))).add ((hasDerivAt_id t).mul_const
      Sint)).congr_deriv
  ring

/-- Half-slopes, unequal intercepts, unit thermal energy and equal prefactors.
The optimum is displaced from G/2 = 1 to 2, where both barriers equal 2. -/
def exampleCatalyst : SabatierOptimumModel where
  a := 1/2
  b := 1/2
  A₁ := 1
  A₂ := 1
  B₁ := 1
  B₂ := 2
  Gref := 0
  G := 2
  R := 1
  T := 1
  a_pos := by norm_num
  b_pos := by norm_num
  A₁_pos := by norm_num
  A₂_pos := by norm_num
  R_pos := by norm_num
  T_pos := by norm_num

/-- Example of a two-step activity maximum. -/
theorem concrete_volcano :
    optimum exampleCatalyst = 2 ∧ tof exampleCatalyst 2 = Real.exp (-2) / 2 ∧
    (∀ x ≠ 2, tof exampleCatalyst x < tof exampleCatalyst 2) ∧
    StrictMonoOn (tof exampleCatalyst) (Iic 2) ∧ StrictAntiOn (tof exampleCatalyst) (Ici 2) ∧
    Tendsto (tof exampleCatalyst) atBot (𝓝 0) ∧ Tendsto (tof exampleCatalyst) atTop (𝓝 0) := by
  have ho : optimum exampleCatalyst = 2 := by
    rw [symmetric_optimum exampleCatalyst rfl rfl]
    norm_num [exampleCatalyst]
  refine ⟨ho, ?_, ?_, ho ▸ volcano_strictMono exampleCatalyst,
    ho ▸ volcano_strictAnti exampleCatalyst,
    tof_tendsto_zero exampleCatalyst⟩
  · rw [tof_eq_series]
    norm_num [rateOne, rateTwo, barrierOne, barrierTwo, BellEvansPolanyi.forwardBarrier,
      arrhenius, exampleCatalyst]
    field_simp [(Real.exp_pos (-2)).ne']
    ring
  · rw [← ho]
    exact fun _ => strict_global_maximum exampleCatalyst

end
end FormalChem.SurfaceAndCatalysis.SabatierOptimum
