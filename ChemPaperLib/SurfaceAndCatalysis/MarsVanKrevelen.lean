/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
import ChemPaperLib.Dynamics.Flow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Mars–van Krevelen lattice-oxygen kinetics

Write `a = kRed * pR` and `b = kOx * pO`. On a conserved unit population of
sites the oxidized fraction θ gains sites at rate b(1−θ) and loses them at aθ.
One independent coordinate therefore suffices for the forward flow. The coverage
relaxes with exponent a+b, and the common steady flux has reciprocal 1/a + 1/b.

For CAT-SURF-009, uniqueness on the nonnegative quadrant requires a+b > 0.
At the origin every coverage is stationary. With positive rate constants, strict
increase in one partial pressure on [0,∞) requires the other pressure to be positive:
with the other pressure zero even pressures 1 and 2 give the same zero flux.
The pressure elasticities (p/r) dr/dp represent logarithmic orders for positive
pressures and rate; their boundary values below are one-sided limits.

## ModelAssumptions

- **Premise structure**: `ModelAssumptions` (8 local fields — `kRed`, `kOx`, `pR`, `pO`,
  `kRed_pos`, `kOx_pos`, `pR_pos`, `pO_pos`; no parent).
- **Physical idealizations**: One conserved site population alternates between oxidized and
  reduced forms.
- **Validity regime**: Positive effective rates give an interior steady coverage and dimensionless
  time `(a + b) * t` for forward relaxation.
- **Failure modes**: If both effective rates vanish every coverage is stationary and the steady
  state need not be unique.
- **Regime-independent results**: The site field is affine with slope `-(a + b)` at any rates.
-/

namespace ChemPaperLib.SurfaceAndCatalysis.MarsVanKrevelen

noncomputable section

open ChemPaperLib.Dynamics Set Filter
open scoped Topology

/-- The sole independent coordinate is the oxidized fraction. -/
abbrev SiteState := Unit → ℝ

/-- Oxidation gain minus reduction loss of oxidized sites. -/
def siteBalance (a b θ : ℝ) : ℝ := b * (1 - θ) - a * θ

/-- One-coordinate vector field for oxidized coverage. -/
def siteField (a b : ℝ) (z : SiteState) : SiteState := fun i => siteBalance a b (z i)

/-- Coverage states lying in the closed unit interval. -/
def physicalSites : Set SiteState := {z | z () ∈ Icc 0 1}

/-- Steady oxidized fraction for positive total rate. -/
def steadyOx (a b : ℝ) : ℝ := b / (a + b)

/-- Exponential relaxation from the initial oxidized fraction. -/
def trajectory (a b : ℝ) (z : SiteState) (t : ℝ) : SiteState :=
  fun i => steadyOx a b + (z i - steadyOx a b) * Real.exp (-(a + b) * t)

/-- Steady turnover rate for effective reduction and oxidation coefficients. -/
def rate (a b : ℝ) : ℝ := a * b / (a + b)

/-- Steady turnover rate with pressure-dependent effective coefficients. -/
def pressureRate (kRed kOx pR pO : ℝ) : ℝ := rate (kRed * pR) (kOx * pO)

/-- Logarithmic sensitivity to a partial pressure on the positive-rate domain. -/
def apparentOrder (f : ℝ → ℝ) (p : ℝ) : ℝ := p / f p * deriv f p

/-- Positive rate constants and partial pressures for both halves of the redox cycle. -/
structure ModelAssumptions where
  /-- Reduction rate coefficient. -/
  kRed : ℝ
  /-- Oxidation rate coefficient. -/
  kOx : ℝ
  /-- Reductant partial pressure. -/
  pR : ℝ
  /-- Oxidant partial pressure. -/
  pO : ℝ
  kRed_pos : 0 < kRed
  kOx_pos : 0 < kOx
  pR_pos : 0 < pR
  pO_pos : 0 < pO

theorem modelAssumptions_nonempty : Nonempty ModelAssumptions :=
  ⟨⟨1, 1, 1, 1, one_pos, one_pos, one_pos, one_pos⟩⟩

private theorem balance_eq {a b : ℝ} (h : (a + b) * steadyOx a b = b) (θ : ℝ) :
    siteBalance a b θ = -(a + b) * (θ - steadyOx a b) := by
  unfold siteBalance
  linarith only [h]

private theorem steady_identity {a b : ℝ} (h : a + b ≠ 0) :
    (a + b) * steadyOx a b = b := by unfold steadyOx; field_simp

private theorem steady_mem {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : 0 < a + b) :
    steadyOx a b ∈ Icc 0 1 :=
  ⟨div_nonneg hb hs.le, (div_le_one hs).2 (by linarith)⟩

/-- The root of the flux balance belongs to the physical interval and is its unique equilibrium. -/
theorem equilibrium_unique {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : 0 < a + b) :
    steadyOx a b ∈ Icc 0 1 ∧ ∀ θ, siteBalance a b θ = 0 ↔ θ = steadyOx a b := by
  refine ⟨steady_mem ha hb hs, fun θ => ?_⟩
  rw [balance_eq (steady_identity hs.ne'), mul_eq_zero]
  simp only [neg_eq_zero, hs.ne', false_or, sub_eq_zero]

private theorem exp_derivative (c t : ℝ) :
    HasDerivAt (fun s => Real.exp (c * s)) (Real.exp (c * t) * c) t := by
  simpa using ((hasDerivAt_id t).const_mul c).exp

private theorem trajectory_solves {a b : ℝ} (h : (a + b) * steadyOx a b = b) (z : SiteState) :
    IsGlobalForwardSolution (siteField a b) z (trajectory a b z) := by
  apply (isGlobalForwardSolution_iff_ici ..).2
  refine ⟨by funext i; simp [trajectory], fun t _ => ?_⟩
  apply HasDerivAt.hasDerivWithinAt
  apply hasDerivAt_pi.mpr
  intro i
  have hd := ((exp_derivative (-(a + b)) t).const_mul (z i - steadyOx a b)).const_add
    (steadyOx a b)
  convert hd using 1
  · rfl
  unfold siteField
  rw [balance_eq h]
  unfold trajectory
  ring

theorem trajectory_isGlobalForwardSolution {a b : ℝ} (hs : 0 < a + b) (z : SiteState) :
    IsGlobalForwardSolution (siteField a b) z (trajectory a b z) :=
  trajectory_solves (steady_identity hs.ne') z

/-- The integrating factor is constant on any convex time interval containing zero. -/
private theorem solution_eqOn {a b : ℝ} {z : SiteState} {x : ℝ → SiteState} {s : Set ℝ}
    (h : (a + b) * steadyOx a b = b) (hc : Convex ℝ s) (h0 : 0 ∈ s) (hi : x 0 = z)
    (hd : ∀ t ∈ s, HasDerivWithinAt x (siteField a b (x t)) s t) :
    EqOn x (trajectory a b z) s := by
  intro t ht
  funext i
  let g := fun u => (x u i - steadyOx a b) * Real.exp ((a + b) * u)
  have hzero (u : ℝ) (hu : u ∈ s) : HasDerivWithinAt g 0 s u := by
    have hx := (hasDerivWithinAt_pi.mp (hd u hu) i).sub_const (steadyOx a b)
    have hg := hx.mul (exp_derivative (a + b) u).hasDerivWithinAt
    convert hg using 1
    unfold siteField
    rw [balance_eq h]
    ring
  have bound := hc.norm_image_sub_le_of_norm_hasDerivWithin_le hzero
    (C := 0) (fun _ _ => by simp) h0 ht
  have heq : g t = g 0 := sub_eq_zero.mp (norm_le_zero_iff.mp (by simpa using bound))
  simp only [g, hi, mul_zero, Real.exp_zero, mul_one] at heq
  have hcancel : x t i - steadyOx a b =
      (z i - steadyOx a b) * Real.exp (-(a + b) * t) := by
    rw [← heq, neg_mul, Real.exp_neg, mul_assoc, mul_inv_cancel₀ (Real.exp_pos _).ne', mul_one]
  unfold trajectory
  linarith only [hcancel]

/-- Exact signed exponential error of every forward solution, for every initial coverage. -/
theorem forward_exponential_relaxation {a b : ℝ} {z : SiteState} {x : ℝ → SiteState}
    (hs : 0 < a + b) (hx : IsGlobalForwardSolution (siteField a b) z x) {t : ℝ} (ht : 0 ≤ t) :
    x t () - steadyOx a b = (z () - steadyOx a b) * Real.exp (-(a + b) * t) := by
  rw [solution_eqOn (steady_identity hs.ne') (convex_Ici 0) (by simp) hx.1.1 hx.1.2 ht]
  simp [trajectory]

/-- Positive invariance also holds when both steps are stopped. -/
theorem physicalSites_forward_invariant {a b : ℝ} {z : SiteState} {x : ℝ → SiteState}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hz : z ∈ physicalSites)
    (hx : IsGlobalForwardSolution (siteField a b) z x) {t : ℝ} (ht : 0 ≤ t) :
    x t ∈ physicalSites := by
  rcases (add_nonneg ha hb).eq_or_lt with hs | hs
  · have ha0 : a = 0 := by linarith
    have hb0 : b = 0 := by linarith
    subst a; subst b
    rw [solution_eqOn (by simp : (0 + 0) * steadyOx 0 0 = 0) (convex_Ici 0) (by simp)
      hx.1.1 hx.1.2 ht]
    simpa [physicalSites, trajectory] using hz
  have he := forward_exponential_relaxation hs hx ht
  have hw := Real.exp_pos (-(a + b) * t)
  have hw1 : Real.exp (-(a + b) * t) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) ht)
  obtain ⟨hlo, hhi⟩ := steady_mem ha hb hs
  obtain ⟨hz0, hz1⟩ := hz
  constructor
  · nlinarith only [he, mul_nonneg hz0 hw.le, mul_nonneg hlo (sub_nonneg.mpr hw1)]
  · nlinarith only [he, mul_nonneg (sub_nonneg.mpr hz1) hw.le,
      mul_nonneg (sub_nonneg.mpr hhi) (sub_nonneg.mpr hw1)]

/-- Every finite physical trajectory extends, and all global trajectories converge to the
same coverage. Uniqueness is on the nonnegative time half-line. -/
theorem physicalSites_globally_converges {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : 0 < a + b) :
    UniquelyGloballyConvergesTo physicalSites (siteField a b) (fun _ => steadyOx a b) := by
  have hid := steady_identity hs.ne'
  have heq {z : SiteState} {x : ℝ → SiteState} (hx : IsGlobalForwardSolution (siteField a b) z x) :=
    solution_eqOn hid (convex_Ici 0) (by simp) hx.1.1 hx.1.2
  refine ⟨⟨steady_mem ha hb hs, ?_, fun z _ => ⟨⟨⟨_, trajectory_solves hid z⟩, ?_⟩, ?_⟩⟩, ?_⟩
  · funext i
    exact ((equilibrium_unique ha hb hs).2 _).2 rfl
  · intro T hT x hx
    exact ⟨_, trajectory_solves hid z, (solution_eqOn hid (convex_Icc ..) ⟨le_rfl, hT.le⟩
      hx.1 hx.2).symm⟩
  · intro x hx
    have he : Tendsto (fun t : ℝ => Real.exp (-(a + b) * t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hs))
    apply tendsto_pi_nhds.mpr
    intro i
    have hlim := (he.const_mul (z i - steadyOx a b)).const_add (steadyOx a b)
    apply (show Tendsto (fun t => trajectory a b z t i) atTop (𝓝 (steadyOx a b)) by
      simpa [trajectory] using hlim).congr'
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact congrFun (heq hx ht).symm i
  · intro z _ x y hx hy
    exact (heq hx).trans (heq hy).symm

/-- Conservation and equal elementary fluxes determine both the coverage and the turnover. -/
theorem steady_flux_law {a b θox θred : ℝ} (hs : a + b ≠ 0)
    (hsites : θox + θred = 1) (hflux : a * θox = b * θred) :
    θox = steadyOx a b ∧ a * θox = rate a b ∧ b * θred = rate a b := by
  have hθ : θox = steadyOx a b := (eq_div_iff hs).2 (by
    rw [show θred = 1 - θox by linarith] at hflux
    linarith only [hflux])
  rw [← hflux, hθ]
  simp [steadyOx, rate, mul_div_assoc]

theorem rate_resistance_and_bounds {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (rate a b)⁻¹ = a⁻¹ + b⁻¹ ∧ 0 < rate a b ∧ rate a b ≤ a ∧ rate a b ≤ b := by
  have hs := add_pos ha hb
  unfold rate
  refine ⟨by field_simp; ring, by positivity, (div_le_iff₀ hs).2 ?_, (div_le_iff₀ hs).2 ?_⟩
  · nlinarith only [sq_nonneg a]
  · nlinarith only [sq_nonneg b]

private theorem rate_comm (a b : ℝ) : rate a b = rate b a := by simp [rate, mul_comm, add_comm]

private theorem mono_left {k b : ℝ} (hk : 0 < k) (hb : 0 < b) :
    StrictMonoOn (fun p => rate (k * p) b) (Ici 0) := by
  intro p (hp : 0 ≤ p) q (hq : 0 ≤ q) hpq
  apply (div_lt_div_iff₀ (add_pos_of_nonneg_of_pos (mul_nonneg hk.le hp) hb)
    (add_pos_of_nonneg_of_pos (mul_nonneg hk.le hq) hb)).2
  nlinarith only [mul_pos (mul_pos hk (mul_pos hb hb)) (sub_pos.mpr hpq)]

private theorem mono_left_iff {k c q : ℝ} (hk : 0 < k) (hc : 0 < c) (hq : 0 ≤ q) :
    StrictMonoOn (fun p => rate (k * p) (c * q)) (Ici 0) ↔ 0 < q := by
  refine ⟨fun hm => ?_, fun h => mono_left hk (mul_pos hc h)⟩
  apply lt_of_le_of_ne hq
  rintro rfl
  have h := hm (show (1 : ℝ) ∈ Ici 0 by norm_num)
    (show (2 : ℝ) ∈ Ici 0 by norm_num) one_lt_two
  simp [rate] at h

/-- With positive rate constants, the opposite feed being present is necessary and
sufficient for strict increase on the entire nonnegative pressure axis. -/
theorem pressureRate_strictMono {kRed kOx pR pO : ℝ} (hr : 0 < kRed) (ho : 0 < kOx)
    (hpR : 0 ≤ pR) (hpO : 0 ≤ pO) :
    (StrictMonoOn (fun p => pressureRate kRed kOx p pO) (Ici 0) ↔ 0 < pO) ∧
    (StrictMonoOn (pressureRate kRed kOx pR) (Ici 0) ↔ 0 < pR) := by
  refine ⟨mono_left_iff hr ho hpO, ?_⟩
  change StrictMonoOn (fun p => rate (kRed * pR) (kOx * p)) _ ↔ _
  simpa only [rate_comm (kRed * pR)] using mono_left_iff ho hr hpR

private theorem order_left {k p b : ℝ} (hk : 0 < k) (hp : 0 < p) (hb : 0 < b) :
    apparentOrder (fun u => rate (k * u) b) p = b / (k * p + b) := by
  have hs := add_pos (mul_pos hk hp) hb
  have hlin : HasDerivAt (fun u : ℝ => k * u) k p := by
    simpa using (hasDerivAt_id p).const_mul k
  have hd := ((hlin.mul_const b).div (hlin.add_const b) hs.ne').deriv
  unfold apparentOrder rate
  rw [show deriv (fun u : ℝ => k * u * b / (k * u + b)) p = _ from hd]
  dsimp
  field_simp
  ring

/-- Partial-pressure elasticities obtained by differentiating the steady flux. -/
theorem apparentOrders_eq {kRed kOx pR pO : ℝ} (hr : 0 < kRed) (ho : 0 < kOx)
    (hpR : 0 < pR) (hpO : 0 < pO) :
    apparentOrder (fun p => pressureRate kRed kOx p pO) pR = steadyOx (kRed * pR) (kOx * pO) ∧
    apparentOrder (pressureRate kRed kOx pR) pO = steadyOx (kOx * pO) (kRed * pR) := by
  refine ⟨order_left hr hpR (mul_pos ho hpO), ?_⟩
  change apparentOrder (fun p => rate (kRed * pR) (kOx * p)) _ = _
  simpa only [rate_comm (kRed * pR), steadyOx] using order_left ho hpO (mul_pos hr hpR)

theorem apparentOrders_range_sum (M : ModelAssumptions) :
    let nR := apparentOrder (fun p => pressureRate M.kRed M.kOx p M.pO) M.pR
    let nO := apparentOrder (pressureRate M.kRed M.kOx M.pR) M.pO
    nR ∈ Ioo 0 1 ∧ nO ∈ Ioo 0 1 ∧ nR + nO = 1 := by
  dsimp only
  obtain ⟨hr, ho⟩ := apparentOrders_eq M.kRed_pos M.kOx_pos M.pR_pos M.pO_pos
  rw [hr, ho]
  have ha := mul_pos M.kRed_pos M.pR_pos
  have hb := mul_pos M.kOx_pos M.pO_pos
  unfold steadyOx
  rw [add_comm (M.kOx * M.pO) (M.kRed * M.pR)]
  have hs := add_pos ha hb
  exact ⟨⟨div_pos hb hs, (div_lt_one hs).2 (by linarith)⟩,
    ⟨div_pos ha hs, (div_lt_one hs).2 (by linarith)⟩, by rw [← add_div, add_comm, div_self hs.ne']⟩

private theorem strong_step_limit {a : ℝ} (ha : 0 < a) :
    Tendsto (steadyOx a) atTop (𝓝 1) ∧ Tendsto (fun b => steadyOx b a) atTop (𝓝 0) := by
  have hz : Tendsto (fun b : ℝ => a / (b + a)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_id)
  refine ⟨?_, hz⟩
  apply (show Tendsto (fun b : ℝ => 1 - a / (b + a)) atTop (𝓝 1) by
    simpa using hz.const_sub 1).congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with b hb
  unfold steadyOx
  rw [add_comm a b]
  field_simp [(add_pos hb ha).ne']
  ring

/-- Excess oxygen at fixed reduction frequency: the rate approaches a and the orders
in reductant and oxygen approach one and zero, respectively (see `apparentOrders_eq`). -/
theorem reduction_limited {a : ℝ} (ha : 0 < a) :
    Tendsto (rate a) atTop (𝓝 a) ∧ Tendsto (steadyOx a) atTop (𝓝 1) ∧
    Tendsto (fun b => steadyOx b a) atTop (𝓝 0) := by
  have h := strong_step_limit ha
  refine ⟨?_, h⟩
  change Tendsto (fun b => a * b / (a + b)) _ _
  simpa [steadyOx, mul_div_assoc] using h.1.const_mul a

/-- Excess reductant at fixed oxidation frequency: the rate approaches b and the
orders in oxygen and reductant approach one and zero, respectively. -/
theorem oxidation_limited {b : ℝ} (hb : 0 < b) :
    Tendsto (fun a => rate a b) atTop (𝓝 b) ∧ Tendsto (steadyOx b) atTop (𝓝 1) ∧
    Tendsto (fun a => steadyOx a b) atTop (𝓝 0) := by
  obtain ⟨h, horders⟩ := reduction_limited hb
  exact ⟨h.congr (rate_comm b), horders⟩

/-- As oxygen vanishes at fixed positive a, the rate is asymptotic to b. -/
theorem low_oxygen_limit {a : ℝ} (ha : 0 < a) :
    Tendsto (fun b => rate a b / b) (𝓝[>] 0) (𝓝 1) ∧
    Tendsto (steadyOx a) (𝓝[>] 0) (𝓝 0) ∧ Tendsto (fun b => steadyOx b a) (𝓝[>] 0) (𝓝 1) := by
  have hi := tendsto_id (x := 𝓝 (0 : ℝ))
  have hr : Tendsto (steadyOx a) (𝓝[>] 0) (𝓝 0) := by
    have h := hi.div (hi.const_add a) (by simpa using ha.ne')
    change Tendsto (fun b => b / (a + b)) _ _
    simpa [Pi.div_def] using h.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have ho : Tendsto (fun b => steadyOx b a) (𝓝[>] 0) (𝓝 1) := by
    have h := (tendsto_const_nhds (x := a)).div (hi.add_const a) (by simpa using ha.ne')
    simpa [Pi.div_def, steadyOx, ha.ne'] using h.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  refine ⟨ho.congr' ?_, hr, ho⟩
  filter_upwards [self_mem_nhdsWithin] with b (hb : 0 < b)
  simp only [steadyOx, rate, add_comm b a]
  field_simp [hb.ne', (add_pos ha hb).ne']

/-- Two explicit failures at zero feed: a continuum of stationary coverages and equal
turnovers at distinct pressures when either supply is absent. -/
theorem zero_feed_counterexamples (kRed kOx : ℝ) :
    (∀ θ ∈ Icc (0 : ℝ) 1, siteBalance 0 0 θ = 0) ∧
    pressureRate kRed kOx 1 0 = 0 ∧ pressureRate kRed kOx 2 0 = 0 ∧
    pressureRate kRed kOx 0 1 = 0 ∧ pressureRate kRed kOx 0 2 = 0 := by
  simp [siteBalance, pressureRate, rate]

theorem modelAssumptions_bridge (M : ModelAssumptions) :
    let a := M.kRed * M.pR
    let b := M.kOx * M.pO
    UniquelyGloballyConvergesTo physicalSites (siteField a b) (fun _ => steadyOx a b) ∧
    0 < pressureRate M.kRed M.kOx M.pR M.pO ∧
    (pressureRate M.kRed M.kOx M.pR M.pO)⁻¹ = a⁻¹ + b⁻¹ := by
  have ha := mul_pos M.kRed_pos M.pR_pos
  have hb := mul_pos M.kOx_pos M.pO_pos
  have h := rate_resistance_and_bounds ha hb
  exact ⟨physicalSites_globally_converges ha.le hb.le (add_pos ha hb), h.2.1, h.1⟩

end
end ChemPaperLib.SurfaceAndCatalysis.MarsVanKrevelen
