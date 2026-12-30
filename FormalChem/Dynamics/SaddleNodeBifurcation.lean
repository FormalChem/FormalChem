module

public import Chemlib.Dynamics.ScalarFlows
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.Taylor

/-!
# Saddle-node bifurcation of a scalar flow

For the convention `x' = μ - x²` the attracting branch is the upper branch.
At the collision, the pole of the negative orbit is a forward endpoint.
The affine fold reduction uses the Taylor polynomial on the critical
parameter slice and strict differentiability for the parameter increment.

## SaddleNodeModel

The field is C² near the fold. Its value and state derivative vanish there.
Its pure state second derivative is 2a and its parameter derivative is b,
with both coefficients nonzero.

Reference: S. H. Strogatz, *Nonlinear Dynamics and Chaos*, 2nd ed., Ch. 3.

## Physical Scope
- Quantities use the units and types declared by this module.
- Positivity and regularity hypotheses mark its admissible regime.
- Equations follow the stated coordinates and constitutive conventions.
- Results cover the finite or asymptotic regime in their hypotheses.
- Behavior outside those hypotheses is not inferred by these results.
-/

@[expose] public section

namespace FormalChem.Dynamics.SaddleNodeBifurcation

open Chemlib.Dynamics.ScalarFlows Set Filter Asymptotics
open scoped Topology

noncomputable section

/-- Scalar saddle-node field in the decreasing-quadratic convention. -/
def field (μ x : ℝ) : ℝ := μ - x ^ 2

private theorem smooth (μ : ℝ) : ContDiff ℝ 1 (field μ) :=
  contDiff_const.sub (contDiff_id.pow 2)

private theorem linearization (μ x : ℝ) : HasDerivAt (field μ) (-2 * x) x := by
  unfold field
  convert ((hasDerivAt_id x).pow 2).const_sub μ using 1 <;> simp

/-- Reflection of both state and parameter carries solutions to the plus convention. -/
theorem reflected_solution {μ t : ℝ} {x : ℝ → ℝ} (hx : HasDerivAt x (field μ (x t)) t) :
    HasDerivAt (fun u => -x u) (-μ + (-x t) ^ 2) t := by
  convert hx.neg using 1
  dsimp [field]
  ring

/-- Below the collision the field has no zero and every solution decreases strictly. -/
theorem negative_parameter {μ : ℝ} (hμ : μ < 0) :
    (∀ x, field μ x < 0) ∧ ∀ {J : Set ℝ} {x : ℝ → ℝ}, Convex ℝ J →
      SolvesOn (field μ) x J → StrictAntiOn x J := by
  have hn (x : ℝ) : field μ x < 0 := sub_neg.mpr (hμ.trans_le (sq_nonneg x))
  refine ⟨hn, fun hJ hx => strictAntiOn_of_deriv_neg hJ (HasDerivWithinAt.continuousOn hx) ?_⟩
  intro t ht
  rw [((hx t (interior_subset ht)).hasDerivAt (mem_interior_iff_mem_nhds.mp ht)).deriv]
  exact hn _

/-- At the collision the unique zero has first derivative zero and second derivative −2. -/
theorem critical_equilibrium :
    (∀ x, field 0 x = 0 ↔ x = 0) ∧ HasDerivAt (field 0) 0 0 ∧
      HasDerivAt (deriv (field 0)) (-2) 0 := by
  refine ⟨by simp [field], by simpa using linearization 0 0, ?_⟩
  rw [show deriv (field 0) = fun x => -2 * x from funext fun x => (linearization 0 x).deriv]
  simpa using (hasDerivAt_id (0 : ℝ)).const_mul (-2 : ℝ)

/-- The two distinct simple branches and their forward stability classifications. -/
theorem positive_parameter {μ : ℝ} (hμ : 0 < μ) :
    let r := Real.sqrt μ
    (∀ x, field μ x = 0 ↔ x = -r ∨ x = r) ∧ -r < r ∧
      0 < deriv (field μ) (-r) ∧ deriv (field μ) r < 0 ∧
      ¬ LyapunovStable (field μ) (-r) ∧
      Chemlib.Dynamics.LocallyAsymptoticallyStableWithin univ (scalarField (field μ))
          (fun _ => r) := by
  dsimp only
  have hr := Real.sqrt_pos.2 hμ
  have hs := Real.sq_sqrt hμ.le
  have epos : field μ (Real.sqrt μ) = 0 := by simp [field, hs]
  have eneg : field μ (-Real.sqrt μ) = 0 := by simp [field, hs]
  have dp := linearization μ (Real.sqrt μ)
  have dn := linearization μ (-Real.sqrt μ)
  have hp : -2 * Real.sqrt μ < 0 := by linarith
  have hn : 0 < -2 * -Real.sqrt μ := by linarith
  refine ⟨?_, by linarith, dn.deriv ▸ hn, dp.deriv ▸ hp, ?_, ?_⟩
  · intro x
    constructor
    · intro hx
      have h : (x + Real.sqrt μ) * (x - Real.sqrt μ) = 0 := by
        dsimp [field] at hx
        nlinarith
      rcases mul_eq_zero.mp h with h | h
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
    · rintro (rfl | rfl)
      exacts [eneg, epos]
  · exact unstable_of_deriv_pos (D := univ) univ_mem (smooth μ).continuous.continuousOn eneg dn hn
  · exact asymptoticallyStable_of_deriv_neg (D := univ) univ_mem
      (smooth μ).continuous.continuousOn epos dp hp

/-- The two simple branches coalesce at zero as the parameter decreases to zero. -/
theorem branches_collide :
    Tendsto (fun μ : ℝ => (-Real.sqrt μ, Real.sqrt μ)) (𝓝[>] 0) (𝓝 (0, 0)) := by
  have hs : Tendsto Real.sqrt (𝓝[>] 0) (𝓝 0) := by
    simpa using (Real.continuous_sqrt.continuousAt.tendsto (x := 0)).mono_left
      (nhdsWithin_le_nhds (s := Ioi _))
  simpa using hs.neg.prodMk_nhds hs

/-- Closed form at the bifurcation. Its forward domain ends at the first positive pole. -/
def criticalOrbit (z t : ℝ) : ℝ := z / (1 + z * t)

/-- The critical orbit starts at the prescribed point. -/
theorem criticalOrbit_initial (z : ℝ) : criticalOrbit z 0 = z := by simp [criticalOrbit]

/-- The critical orbit solves the saddle-node equation. -/
theorem criticalOrbit_hasDerivAt {z t : ℝ} (h : 1 + z * t ≠ 0) :
    HasDerivAt (criticalOrbit z) (field 0 (criticalOrbit z t)) t := by
  convert (hasDerivAt_const t z).div (((hasDerivAt_id t).const_mul z).const_add 1) h using 1
  · ext u
    simp [criticalOrbit, add_comm]
  · dsimp [criticalOrbit, field]
    field_simp
    ring

/-- The closed form describes every trajectory on its pole-free interval through time zero. -/
theorem criticalOrbit_unique {z : ℝ} {x : ℝ → ℝ} {J : Set ℝ} (hJ : Convex ℝ J)
    (h0 : 0 ∈ J) (hp : ∀ t ∈ J, 1 + z * t ≠ 0) (hx : SolvesOn (field 0) x J)
    (hi : x 0 = z) : EqOn x (criticalOrbit z) J :=
  trajectories_eqOn_of_meet (D := univ) convex_univ (smooth 0).contDiffOn hJ hx
    (mapsTo_univ _ _) (fun t ht => (criticalOrbit_hasDerivAt (hp t ht)).hasDerivWithinAt)
    (mapsTo_univ _ _) h0 (hi.trans (criticalOrbit_initial z).symm)

/-- On the attracting side the solution exists for all forward times and is asymptotic to 1/t. -/
theorem critical_attraction {z : ℝ} (hz : 0 < z) :
    (∀ t ≥ 0, HasDerivAt (criticalOrbit z) (field 0 (criticalOrbit z t)) t ∧
      0 < criticalOrbit z t ∧ criticalOrbit z t ≤ z) ∧
    Tendsto (criticalOrbit z) atTop (𝓝 0) ∧
    Tendsto (fun t => t * criticalOrbit z t) atTop (𝓝 1) := by
  have hd : Tendsto (fun t : ℝ => 1 + z * t) atTop atTop :=
    tendsto_atTop_add_const_left _ _ (tendsto_id.const_mul_atTop hz)
  have hl : Tendsto (criticalOrbit z) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hd
  refine ⟨?_, hl, ?_⟩
  · intro t ht
    have hzt := mul_nonneg hz.le ht
    have hp : 0 < 1 + z * t := by linarith
    exact ⟨criticalOrbit_hasDerivAt hp.ne', div_pos hz hp,
      div_le_self hz.le (by linarith)⟩
  · have he : (fun t => t * criticalOrbit z t) =ᶠ[atTop]
        fun t => 1 - 1 / (1 + z * t) := by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      have _hp : 0 < 1 + z * t := by positivity
      dsimp [criticalOrbit]
      field_simp
      ring
    apply Tendsto.congr' he.symm
    simpa using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hd :
      Tendsto (fun t => 1 / (1 + z * t)) atTop (𝓝 0))

/-- On the escaping side the solution tends to minus infinity at the finite positive time −1/z. -/
theorem critical_escape {z : ℝ} (hz : z < 0) :
    let T := -z⁻¹
    0 < T ∧ (∀ t < T, HasDerivAt (criticalOrbit z) (field 0 (criticalOrbit z t)) t) ∧
      Tendsto (criticalOrbit z) (𝓝[<] T) atBot := by
  dsimp only
  have hzt : ∀ t < -z⁻¹, 0 < 1 + z * t := by
    intro t ht
    have := mul_lt_mul_of_neg_left ht hz
    rw [mul_neg, mul_inv_cancel₀ hz.ne] at this
    linarith
  refine ⟨neg_pos.mpr (inv_lt_zero.mpr hz), fun t ht => criticalOrbit_hasDerivAt (hzt t ht).ne', ?_⟩
  have hs : Tendsto (fun t : ℝ => t + z⁻¹) (𝓝[<] (-z⁻¹)) (𝓝[<] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa [Pi.add_def] using ((continuous_id.add (continuous_const
        (y := z⁻¹))).continuousAt.tendsto
        (x := -z⁻¹)).mono_left (nhdsWithin_le_nhds (s := Iio _))
    · filter_upwards [self_mem_nhdsWithin (s := Iio (-z⁻¹))] with t ht
      change t < -z⁻¹ at ht
      change t + z⁻¹ < 0
      linarith
  apply (tendsto_inv_nhdsLT_zero.comp hs).congr'
  apply Eventually.of_forall
  intro t
  change (t + z⁻¹)⁻¹ = z / (1 + z * t)
  rw [show t + z⁻¹ = (1 + z * t) / z by field_simp [hz.ne]; ring, inv_div]

/-- The escaping side violates two-sided Lyapunov stability at the critical equilibrium. -/
theorem critical_not_lyapunovStable : ¬ LyapunovStable (field 0) 0 := by
  intro hs
  obtain ⟨δ, hδ, hb⟩ := hs 1 zero_lt_one
  let z := -(δ / 2)
  have hz : z < 0 := neg_neg_of_pos (half_pos hδ)
  obtain ⟨hT, hd, hl⟩ := critical_escape hz
  have hpos : ∀ᶠ t in 𝓝[<] (-z⁻¹), 0 < t := mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hT)
  have hbefore : ∀ᶠ t in 𝓝[<] (-z⁻¹), t < -z⁻¹ := self_mem_nhdsWithin
  obtain ⟨t, ht, hlt, hfar⟩ := (hpos.and (hbefore.and (hl.eventually (eventually_le_atBot
      (-1))))).exists
  have hi : |criticalOrbit z 0 - 0| < δ := by
    rw [criticalOrbit_initial, sub_zero, abs_of_neg hz]
    dsimp [z]
    linarith
  have bound := hb (criticalOrbit z) t ht
    (fun u hu => (hd u (hu.2.trans_lt hlt)).hasDerivWithinAt) hi t ⟨ht.le, le_rfl⟩
  rw [sub_zero, abs_lt] at bound
  linarith [bound.1]

/-- Exponential form of the orbit with parameter r². The denominator determines its domain. -/
def branchOrbit (r z t : ℝ) : ℝ :=
  let w := (r - z) * Real.exp (-2 * r * t)
  r * ((r + z) - w) / ((r + z) + w)

/-- The branch orbit solves the saddle-node equation. -/
theorem branchOrbit_hasDerivAt {r z t : ℝ}
    (hd : r + z + (r - z) * Real.exp (-2 * r * t) ≠ 0) :
    HasDerivAt (branchOrbit r z) (field (r ^ 2) (branchOrbit r z t)) t := by
  let w := fun u : ℝ => (r - z) * Real.exp (-2 * r * u)
  have dw : HasDerivAt w ((-2 * r) * w t) t := by
    convert (((hasDerivAt_id t).const_mul (-2 * r)).exp.const_mul (r - z)) using 1
    all_goals dsimp [w, id]
    ring
  have hden : r + z + w t ≠ 0 := hd
  convert ((dw.const_sub (r + z)).const_mul r).div ((hasDerivAt_const t (r + z)).add dw) hden
    using 1
  · ext u
    rfl
  · change r ^ 2 - (r * (r + z - w t) / (r + z + w t)) ^ 2 = _
    dsimp only [Pi.add_apply, id_eq, mul_one]
    field_simp
    ring

/-- Every initial value above the repelling branch admits a forward orbit reaching the upper
branch asymptotically. This includes starting strictly above the upper branch itself. -/
theorem branchOrbit_attraction {r z : ℝ} (hr : 0 < r) (hz : -r < z) :
    branchOrbit r z 0 = z ∧
      (∀ t ≥ 0, HasDerivAt (branchOrbit r z) (field (r ^ 2) (branchOrbit r z t)) t) ∧
      Tendsto (branchOrbit r z) atTop (𝓝 r) := by
  have hA : 0 < r + z := by linarith
  refine ⟨?_, ?_, ?_⟩
  · simp only [branchOrbit, mul_zero, Real.exp_zero, mul_one]
    have h : r + z + (r - z) ≠ 0 := by linarith
    field_simp
    ring
  · intro t ht
    apply branchOrbit_hasDerivAt
    have _he := Real.exp_pos (-2 * r * t)
    have hle : Real.exp (-2 * r * t) ≤ 1 := Real.exp_le_one_iff.mpr (by
        nlinarith [mul_nonneg hr.le ht])
    rcases le_total z r with h | h
    · positivity
    · nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hle)]
  · have he := Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (show -2 * r < 0 by linarith))
    have hw : Tendsto (fun t : ℝ => (r - z) * Real.exp (-2 * r * t)) atTop (𝓝 0) := by
      simpa using he.const_mul (r - z)
    have hd : (r + z) + 0 ≠ 0 := by linarith
    unfold branchOrbit
    simpa [Pi.div_def, hA.ne'] using
      (((tendsto_const_nhds (x := r + z)).sub hw).const_mul r).div
        ((tendsto_const_nhds (x := r + z)).add hw) hd

/-- A generic fold of a C² field. The second coordinate is the parameter.
The coefficients are half the pure state second derivative and the parameter derivative. -/
structure SaddleNodeModel (f : ℝ × ℝ → ℝ) (x₀ μ₀ a b : ℝ) : Prop where
  regularity : ContDiffAt ℝ 2 f (x₀, μ₀)
  equilibrium : f (x₀, μ₀) = 0
  critical : deriv (fun x => f (x, μ₀)) x₀ = 0
  curvature : iteratedDeriv 2 (fun x => f (x, μ₀)) x₀ = 2 * a
  transverse : fderiv ℝ f (x₀, μ₀) (0, 1) = b
  curvature_ne : a ≠ 0
  transverse_ne : b ≠ 0

/-- The decreasing-quadratic family realizes the generic fold with a = −1 and b = 1. -/
theorem SaddleNodeModel_field :
    SaddleNodeModel (fun p => field p.2 p.1) 0 0 (-1) 1 := by
  refine ⟨?_, by norm_num [field], critical_equilibrium.2.1.deriv, ?_, ?_, by norm_num, one_ne_zero⟩
  · unfold field
    fun_prop
  · simpa [iteratedDeriv_succ] using critical_equilibrium.2.2.deriv
  · have hd := (hasFDerivAt_snd (𝕜 := ℝ) (p := (0 : ℝ × ℝ))).sub
        ((hasFDerivAt_fst (𝕜 := ℝ) (p := (0 : ℝ × ℝ))).pow 2)
    change fderiv ℝ (Prod.snd - fun p : ℝ × ℝ => p.1 ^ 2) (0 : ℝ × ℝ) (0, 1) = 1
    rw [hd.fderiv]
    simp

/-- Field in coordinates y = x − x₀, ν = b(μ − μ₀)/|a|, τ = |a|t. -/
def rescaledField (f : ℝ × ℝ → ℝ) (x₀ μ₀ a b : ℝ) (p : ℝ × ℝ) : ℝ :=
  f (x₀ + p.1, μ₀ + (|a| / b) * p.2) / |a|

/-- The affine change of clock and state takes actual solution derivatives to the rescaled ODE. -/
theorem rescaled_solution {f : ℝ × ℝ → ℝ} {x : ℝ → ℝ} {x₀ μ₀ a b μ τ : ℝ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hx : HasDerivAt x (f (x (τ / |a|), μ)) (τ / |a|)) :
    HasDerivAt (fun u => x (u / |a|) - x₀)
      (rescaledField f x₀ μ₀ a b (x (τ / |a|) - x₀, b * (μ - μ₀) / |a|)) τ := by
  have hm : μ₀ + |a| / b * (b * (μ - μ₀) / |a|) = μ := by
    field_simp [abs_ne_zero.mpr ha, hb]
    ring
  unfold rescaledField
  rw [hm]
  simpa [div_eq_mul_inv, Function.comp_def] using
    (hx.comp τ ((hasDerivAt_id τ).div_const |a|)).sub_const x₀

private theorem slice_expansion {f : ℝ × ℝ → ℝ} {x₀ μ₀ a b : ℝ}
    (h : SaddleNodeModel f x₀ μ₀ a b) :
    (fun x => f (x, μ₀) - a * (x - x₀) ^ 2) =o[𝓝 x₀] fun x => (x - x₀) ^ 2 := by
  let g := fun x => f (x, μ₀)
  have hg : ContDiffAt ℝ 2 g x₀ :=
    h.regularity.comp x₀ (contDiffAt_id.prodMk contDiffAt_const)
  obtain ⟨U, hU, hs⟩ := hg.contDiffOn le_rfl (by simp)
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp hU
  have hx : x₀ ∈ Metric.ball x₀ r := Metric.mem_ball_self hr
  have ht := taylor_isLittleO (n := 2) (convex_ball x₀ r) hx (hs.mono hsub)
  rw [nhdsWithin_eq_nhds.mpr (Metric.ball_mem_nhds x₀ hr)] at ht
  apply ht.congr_left
  intro x
  have h0 : g x₀ = 0 := h.equilibrium
  have h1 : deriv g x₀ = 0 := h.critical
  have h2 : iteratedDeriv 2 g x₀ = 2 * a := h.curvature
  rw [taylor_within_apply]
  simp [Finset.sum_range_succ, iteratedDerivWithin_of_isOpen Metric.isOpen_ball hx,
    h0, h1, h2, Nat.factorial]
  dsimp [g]
  ring

/-- The normalized generic fold has quadratic coefficient ±1 and a remainder little-o of
|ν| + y². Strict differentiability controls parameter increments uniformly as the state varies. -/
theorem generic_fold_reduction {f : ℝ × ℝ → ℝ} {x₀ μ₀ a b : ℝ}
    (h : SaddleNodeModel f x₀ μ₀ a b) :
    (a / |a| = -1 ∨ a / |a| = 1) ∧
    (fun p : ℝ × ℝ => rescaledField f x₀ μ₀ a b p - (p.2 + (a / |a|) * p.1 ^ 2))
      =o[𝓝 (0 : ℝ × ℝ)] fun p => |p.2| + p.1 ^ 2 := by
  constructor
  · rcases lt_or_gt_of_ne h.curvature_ne with hn | hp
    · left
      rw [abs_of_neg hn, div_neg, div_self hn.ne]
    · right
      rw [abs_of_pos hp, div_self hp.ne']
  let k := |a| / b
  let P := fun p : ℝ × ℝ => (x₀ + p.1, μ₀ + k * p.2)
  let Q := fun p : ℝ × ℝ => (x₀ + p.1, μ₀)
  let W := fun p : ℝ × ℝ => |p.2| + p.1 ^ 2
  have PC : Continuous P := by dsimp [P]; fun_prop
  have QC : Continuous Q := by dsimp [Q]; fun_prop
  have tp : Tendsto (fun p => (P p, Q p)) (𝓝 0) (𝓝 ((x₀, μ₀), (x₀, μ₀))) := by
    simpa [P, Q] using (PC.prodMk QC).continuousAt.tendsto (x := 0)
  have diff (p : ℝ × ℝ) : P p - Q p = (k * p.2) • ((0, 1) : ℝ × ℝ) := by
    ext <;> simp [P, Q]
  have inc := (h.regularity.hasStrictFDerivAt_fderiv (by decide)).isLittleO.comp_tendsto tp
  have incO : (fun p => P p - Q p) =O[𝓝 (0 : ℝ × ℝ)] W := by
    refine isBigO_iff.mpr ⟨|k|, Eventually.of_forall fun p => ?_⟩
    rw [diff, norm_smul]
    simp only [norm_mul, Real.norm_eq_abs, Prod.norm_def, norm_zero, norm_one,
        zero_le_one, sup_of_le_right, mul_one,
        abs_of_nonneg (add_nonneg (abs_nonneg p.2) (sq_nonneg p.1)), W]
    exact mul_le_mul_of_nonneg_left (by linarith [sq_nonneg p.1]) (abs_nonneg k)
  have param : (fun p => f (P p) - f (Q p) - (k * p.2) * b) =o[𝓝 0] W := by
    apply (inc.trans_isBigO incO).congr_left
    intro p
    change f (P p) - f (Q p) - fderiv ℝ f (x₀, μ₀) (P p - Q p) = _
    rw [diff, map_smul, h.transverse, smul_eq_mul]
  have tx : Tendsto (fun p : ℝ × ℝ => x₀ + p.1) (𝓝 0) (𝓝 x₀) := by
    simpa [Pi.add_def] using ((continuous_const (y := x₀)).add continuous_fst).continuousAt.tendsto
      (x := (0 : ℝ × ℝ))
  have spatial : (fun p => f (Q p) - a * p.1 ^ 2) =o[𝓝 0] W := by
    have hs := (slice_expansion h).comp_tendsto tx
    simp only [Function.comp_def, add_sub_cancel_left] at hs
    apply hs.trans_isBigO
    apply isBigO_of_le
    intro p
    simp [W, Real.norm_eq_abs,
      abs_of_nonneg (add_nonneg (abs_nonneg p.2) (sq_nonneg p.1))]
  apply ((param.add spatial).const_mul_left |a|⁻¹).congr_left
  intro p
  dsimp [rescaledField, P, Q, k]
  field_simp [h.transverse_ne, abs_ne_zero.mpr h.curvature_ne]
  ring

/-- Transversality makes the full nearby equilibrium locus a C² graph of parameter versus state. -/
theorem equilibrium_graph {f : ℝ × ℝ → ℝ} {x₀ μ₀ a b : ℝ}
    (h : SaddleNodeModel f x₀ μ₀ a b) :
    ∃ m : ℝ → ℝ, m x₀ = μ₀ ∧ ContDiffAt ℝ 2 m x₀ ∧
      ∀ᶠ p in 𝓝 (x₀, μ₀), f p = 0 ↔ m p.1 = p.2 := by
  have hi : (fderiv ℝ f (x₀, μ₀) ∘L .inr ℝ ℝ ℝ).IsInvertible := by
    refine ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 b h.transverse_ne), ?_⟩
    apply ContinuousLinearMap.ext_ring
    simpa using h.transverse.symm
  have hn : (2 : WithTop ℕ∞) ≠ 0 := by decide
  exact ⟨_, h.regularity.implicitFunction_apply_self hn hi,
    h.regularity.contDiffAt_implicitFunction hn hi,
    h.equilibrium ▸ h.regularity.eventually_apply_eq_iff_implicitFunction hn hi⟩

end
end FormalChem.Dynamics.SaddleNodeBifurcation
