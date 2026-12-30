module

public import Mathlib.Analysis.ODE.Gronwall
public import Chemlib.Dynamics.LinearSystems
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Order

/-!
# Quantitative Tikhonov reduction on a finite time interval

The fast energy is `‖J (y - h x)‖²`. A coercive factor `J` allows a common
quadratic Lyapunov metric, even when the state norm is different. Inside the
specified tube the model assumes a uniform positive quadratic dissipation
constant `α > 0` (stronger than isolated asymptotic stability alone: for
degenerate roots such as `g(y) = -y³`, the origin is isolated and
asymptotically stable, yet no uniform positive quadratic dissipation rate
`α > 0` holds in any neighborhood of zero), together with uniform drift
and coupling bounds, given full and reduced solution families, and initial fast
data with an interior tube margin. A first-contact comparison keeps solutions
in that tube for sufficiently small positive ε.

Reference: A. N. Tikhonov, *Systems of differential equations containing small
parameters in the derivatives*, Mat. Sbornik 31 (1952), 575–586.

## Physical Scope
- Quantities use the units and types declared by this module.
- Positivity and regularity hypotheses mark its admissible regime.
- Equations follow the stated coordinates and constitutive conventions.
- Results cover the finite or asymptotic regime in their hypotheses.
- Behavior outside those hypotheses is not inferred by these results.
-/

@[expose] public section

noncomputable section

namespace FormalChem.Dynamics.TikhonovReduction

open Set Filter Real
open scoped Topology InnerProductSpace NNReal

variable {E F H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Local data for a normally attracting branch. The radius is in the Lyapunov norm.
The slow comparison bound follows, for example, from separate Lipschitz estimates
for the reduced field and for the dependence on the fast variable. -/
structure Model (E F H : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup H] [InnerProductSpace ℝ H] where
  /-- Slow vector field. -/
  f : E → F → E
  /-- Fast vector field before time rescaling. -/
  g : E → F → F
  /-- Selected equilibrium branch of the fast system. -/
  h : E → F
  /-- Linear map into the space measuring fast deviations. -/
  J : F →L[ℝ] H
  /-- Coercivity constant controlling the original fast norm. -/
  κ : ℝ≥0
  coercive : ∀ z, ‖z‖ ≤ κ * ‖J z‖
  /-- Fast dissipation rate. -/
  α : ℝ
  rate_pos : 0 < α
  /-- Radius of the tube around the equilibrium branch. -/
  radius : ℝ
  radius_pos : 0 < radius
  /-- Upper bound on the branch drift. -/
  M : ℝ≥0
  /-- Slow comparison constant for the slow variables. -/
  L : ℝ≥0
  /-- Coupling bound for the fast deviation. -/
  N : ℝ≥0
  /-- Lipschitz bound for the selected branch. -/
  branchLip : ℝ≥0
  branch_lipschitz : LipschitzWith branchLip h
  branch_diff : Differentiable ℝ h
  root : ∀ x, g x (h x) = 0
  dissipative : ∀ x y, ‖J (y - h x)‖ ≤ radius →
    ⟪J (y - h x), J (g x y)⟫_ℝ ≤ -α * ‖J (y - h x)‖ ^ 2
  drift : ∀ x y, ‖J (y - h x)‖ ≤ radius → ‖J (fderiv ℝ h x (f x y))‖ ≤ M
  coupling : ∀ x y z, ‖J (y - h x)‖ ≤ radius →
    ‖f x y - f z (h z)‖ ≤ L * ‖x - z‖ + N * ‖J (y - h x)‖

namespace Model

variable (m : Model E F H)

/-- The algebraic equation has exactly the selected root in the tube. -/
theorem root_iff {x : E} {y : F} (ht : ‖m.J (y - m.h x)‖ ≤ m.radius) :
    m.g x y = 0 ↔ y = m.h x := by
  refine ⟨fun hg => ?_, fun he => he ▸ m.root x⟩
  have hd := m.dissipative x y ht
  simp only [hg, map_zero, inner_zero_right] at hd
  have hz : ‖m.J (y - m.h x)‖ = 0 := by
    by_contra hn
    have := mul_neg_of_neg_of_pos (neg_lt_zero.mpr m.rate_pos) (sq_pos_of_ne_zero hn)
    linarith
  exact sub_eq_zero.mp (norm_le_zero_iff.mp (by
      simpa only [hz, mul_zero] using m.coercive (y - m.h x)))

/-- Reduced slow vector field. -/
def reduced (x : E) := m.f x (m.h x)

/-- The differential-algebraic limit on the stable branch is equivalent to the reduced ODE. -/
theorem reduced_iff {x : ℝ → E} {y : ℝ → F} {T : ℝ} (xInit : E)
    (ht : ∀ t ∈ Icc 0 T, ‖m.J (y t - m.h (x t))‖ ≤ m.radius) :
    (x 0 = xInit ∧ ∀ t ∈ Icc 0 T, m.g (x t) (y t) = 0 ∧
      HasDerivWithinAt x (m.f (x t) (y t)) (Icc 0 T) t) ↔
    (x 0 = xInit ∧ ∀ t ∈ Icc 0 T, y t = m.h (x t) ∧
      HasDerivWithinAt x (m.reduced (x t)) (Icc 0 T) t) := by
  apply and_congr_right
  intro _
  apply forall_congr'
  intro t
  apply forall_congr'
  intro h
  rw [m.root_iff (ht t h)]
  exact and_congr_right fun he => by rw [he, reduced]

/-- Solution of the full initial-value problem on a closed interval. -/
structure Solution (ε T : ℝ) (xInit : E) (x : ℝ → E) (y : ℝ → F) : Prop where
  initial : x 0 = xInit
  slow : ∀ t ∈ Icc 0 T, HasDerivWithinAt x (m.f (x t) (y t)) (Icc 0 T) t
  fast : ∀ t ∈ Icc 0 T, HasDerivWithinAt y (ε⁻¹ • m.g (x t) (y t)) (Icc 0 T) t

/-- Coefficient of the persistent tracking error in the Lyapunov norm. -/
def trackingCoeff : ℝ := (m.M + 1) / m.α

private theorem tracking_pos : 0 < m.trackingCoeff :=
  div_pos (by positivity) m.rate_pos

private theorem decay_deriv (k t : ℝ) :
    HasDerivAt (fun s => exp (-k * s)) (-k * exp (-k * t)) t := by
  simpa [mul_comm] using (((hasDerivAt_id t).const_mul (-k)).exp)

/-- Every frozen fast trajectory starting in the closed tube stays there and
contracts exponentially to the algebraic root, with the same rate for every slow state. -/
theorem frozen_exponential {x : E} {y : ℝ → F} {T : ℝ}
    (hy : ∀ u ∈ Icc 0 T, HasDerivWithinAt y (m.g x (y u)) (Icc 0 T) u)
    (hi : ‖m.J (y 0 - m.h x)‖ ≤ m.radius) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖m.J (y t - m.h x)‖ ≤ ‖m.J (y 0 - m.h x)‖ * exp (-m.α * t) := by
  let w := fun u => m.J (y u - m.h x)
  let d := fun u => 2 * ⟪w u, m.J (m.g x (y u))⟫_ℝ
  have hd u (hu : u ∈ Icc 0 T) :
      HasDerivWithinAt (fun s => ‖w s‖ ^ 2) (d u) (Icc 0 T) u :=
    (m.J.hasFDerivAt.comp_hasDerivWithinAt u ((hy u hu).sub_const (m.h x))).norm_sq
  have hc : ContinuousOn (fun s => ‖w s‖ ^ 2) (Icc 0 T) :=
    fun u hu => (hd u hu).continuousWithinAt
  have hdr u (hu : u ∈ Ico 0 T) := (hd u (Ico_subset_Icc_self hu)).mono_of_mem_nhdsWithin
    (Icc_mem_nhdsGE_of_mem hu)
  have hin u (hu : u ∈ Icc 0 T) : ‖w u‖ ≤ m.radius := by
    apply (sq_le_sq₀ (norm_nonneg _) m.radius_pos.le).mp
    apply image_le_of_deriv_right_lt_deriv_boundary hc hdr
      ((sq_le_sq₀ (norm_nonneg _) m.radius_pos.le).mpr hi)
      (fun u => hasDerivAt_const u (m.radius ^ 2)) _ hu
    intro s _ he
    have hs := (sq_le_sq₀ (norm_nonneg _) m.radius_pos.le).mp he.le
    have hg := m.dissipative x (y s) hs
    change _ ≤ -m.α * ‖w s‖ ^ 2 at hg
    rw [he] at hg
    exact mul_neg_of_pos_of_neg (by norm_num) (hg.trans_lt
      (mul_neg_of_neg_of_pos (neg_lt_zero.mpr m.rate_pos) (sq_pos_of_pos m.radius_pos)))
  have h := le_gronwallBound_of_liminf_deriv_right_le (K := -2 * m.α) (ε := 0)
    hc (fun u hu _ h => (hdr u hu).liminf_right_slope_le h) le_rfl (fun u hu => ?_) t ht
  · rw [gronwallBound_ε0, sub_zero, show -2 * m.α * t = -m.α * t + -m.α * t by ring,
      exp_add] at h
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (exp_pos _).le)).mp
    convert h using 1
    ring
  · have hg := m.dissipative x (y u) (hin u (Ico_subset_Icc_self hu))
    change 2 * ⟪w u, _⟫_ℝ ≤ -2 * m.α * ‖w u‖ ^ 2 + 0
    change _ ≤ -m.α * ‖w u‖ ^ 2 at hg
    linarith

/-- Moving-manifold estimate in the energy norm, including tube invariance.
The extra unit in the tracking coefficient gives a strict comparison at contact. -/
theorem fast_energy_bound {ε T R : ℝ} {xInit : E} {x : ℝ → E} {y : ℝ → F}
    (s : m.Solution ε T xInit x y) (hε : 0 < ε)
    (hR : ‖m.J (y 0 - m.h xInit)‖ ≤ R) (htube : R + m.trackingCoeff * ε ≤ m.radius)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖m.J (y t - m.h (x t))‖ ≤ R * exp (-(m.α / ε) * t) + m.trackingCoeff * ε := by
  let w := fun u => m.J (y u - m.h (x u))
  let v := fun u => ε⁻¹ • m.J (m.g (x u) (y u)) -
    m.J (fderiv ℝ m.h (x u) (m.f (x u) (y u)))
  let k := m.α / ε
  let b := fun u => R * exp (-k * u) + m.trackingCoeff * ε
  let db := fun u => R * (-k * exp (-k * u))
  have hw u (hu : u ∈ Icc 0 T) : HasDerivWithinAt w (v u) (Icc 0 T) u := by
    have hh := (m.branch_diff (x u)).hasFDerivAt.comp_hasDerivWithinAt u (s.slow u hu)
    simpa [w, v, Function.comp_def] using
      m.J.hasFDerivAt.comp_hasDerivWithinAt u ((s.fast u hu).sub hh)
  have hb u : HasDerivAt b (db u) u :=
    ((decay_deriv k u).const_mul R).add_const _
  have hR0 : 0 ≤ R := (norm_nonneg _).trans hR
  have hq := m.tracking_pos
  have hb0 u : 0 < b u := add_pos_of_nonneg_of_pos
    (mul_nonneg hR0 (exp_pos _).le) (mul_pos hq hε)
  have hi : ‖w 0‖ ≤ b 0 := by
    simpa [w, b, s.initial] using hR.trans (le_add_of_nonneg_right (mul_pos hq hε).le)
  have hsq := image_le_of_deriv_right_lt_deriv_boundary
    (f := fun u => ‖w u‖ ^ 2) (B := fun u => b u ^ 2)
    (fun u hu => (hw u hu).norm_sq.continuousWithinAt)
    (fun u hu => ((hw u (Ico_subset_Icc_self hu)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem hu)).norm_sq)
    (sq_le_sq' (by linarith [norm_nonneg (w 0), hb0 0]) hi)
    (fun u => (hb u).pow 2) (fun u hu heq => ?_) ht
  · exact le_of_not_gt fun hn => (sq_lt_sq' (by linarith [hb0 t]) hn).not_ge hsq
  have he : ‖w u‖ = b u := by nlinarith [norm_nonneg (w u), hb0 u]
  have he1 : exp (-k * u) ≤ 1 := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (div_pos m.rate_pos hε).le) hu.1)
  have hin : ‖w u‖ ≤ m.radius := by
    rw [he]
    exact (add_le_add_left (mul_le_of_le_one_right hR0 he1) _).trans htube
  have hd := mul_le_mul_of_nonneg_left (m.dissipative _ _ hin) (inv_pos.mpr hε).le
  have hm := m.drift _ _ hin
  have hc := (real_inner_le_norm (w u) (-m.J (fderiv ℝ m.h (x u) (m.f (x u) (y u))))).trans
    (show ‖w u‖ * ‖-m.J _‖ ≤ ‖w u‖ * m.M by
        rw [norm_neg]; exact mul_le_mul_of_nonneg_left hm (norm_nonneg _))
  rw [inner_neg_right] at hc
  change 2 * ⟪w u, ε⁻¹ • m.J (m.g (x u) (y u)) -
    m.J (fderiv ℝ m.h (x u) (m.f (x u) (y u)))⟫_ℝ < _
  rw [inner_sub_right, real_inner_smul_right]
  change ε⁻¹ * ⟪w u, _⟫_ℝ ≤ ε⁻¹ * (-m.α * ‖w u‖ ^ 2) at hd
  have hid : db u = -k * b u + (m.M + 1) := by
    dsimp [db, b, k, trackingCoeff]
    field_simp [hε.ne', m.rate_pos.ne']
    ring
  rw [he] at hc hd
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
  rw [hid]
  dsimp [k]
  rw [div_eq_mul_inv]
  nlinarith [hb0 u]

/-- Moving-manifold estimate in the original state norm. -/
theorem fast_bound {ε T : ℝ} {xInit : E} {x : ℝ → E} {y : ℝ → F}
    (s : m.Solution ε T xInit x y) (hε : 0 < ε)
    (htube : ‖m.J (y 0 - m.h xInit)‖ + m.trackingCoeff * ε ≤ m.radius)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖y t - m.h (x t)‖ ≤ m.κ * (‖m.J‖ * ‖y 0 - m.h xInit‖ * exp (-(m.α / ε) * t) +
      m.trackingCoeff * ε) := by
  apply (m.coercive _).trans
  apply mul_le_mul_of_nonneg_left _ m.κ.coe_nonneg
  exact (m.fast_energy_bound s hε le_rfl htube ht).trans
    (add_le_add_left (mul_le_mul_of_nonneg_right (m.J.le_opNorm _) (exp_pos _).le) _)

/-- Uniform slow-error coefficient for a family with initial energy norm at most `R`. -/
def slowCoeff (T R : ℝ) : ℝ :=
  exp (m.L * T) * (m.N * R / m.α + (m.N * m.trackingCoeff + 1) * T)

/-- Integrating the transient forcing contributes only its mass `ε R / α`.
Both slow solutions start at the same point. -/
theorem slow_bound {ε T R : ℝ} {xInit : E} {x x₀ : ℝ → E} {y : ℝ → F}
    (s : m.Solution ε T xInit x y) (hε : 0 < ε)
    (hR : ‖m.J (y 0 - m.h xInit)‖ ≤ R) (htube : R + m.trackingCoeff * ε ≤ m.radius)
    (hi : x₀ 0 = xInit) (hr : ∀ u ∈ Icc 0 T, HasDerivWithinAt x₀ (m.reduced (x₀ u)) (Icc 0 T) u)
    {t : ℝ} (ht : t ∈ Icc 0 T) : ‖x t - x₀ t‖ ≤ m.slowCoeff T R * ε := by
  let k := m.α / ε
  let A := (m.N : ℝ) * R / m.α
  let D := (m.N : ℝ) * m.trackingCoeff + 1
  let B := fun u : ℝ => exp (m.L * u) * (ε * (A + D * u)) - ε * A * exp (-k * u)
  let dB := fun u : ℝ => m.L * exp (m.L * u) * (ε * (A + D * u)) +
    exp (m.L * u) * (ε * D) - ε * A * (-k * exp (-k * u))
  have hb u : HasDerivAt B (dB u) u := by
    have hd := (((hasDerivAt_id u).const_mul D).const_add A).const_mul ε
    have hp := ((((hasDerivAt_id u).const_mul (m.L : ℝ)).exp).mul hd).sub
      ((decay_deriv k u).const_mul (ε * A))
    convert hp using 1
    · rfl
    dsimp [dB]
    ring
  let w := fun u => x u - x₀ u
  have hw u (hu : u ∈ Icc 0 T) := (s.slow u hu).sub (hr u hu)
  have hR0 := (norm_nonneg _).trans hR
  have hA : 0 ≤ A := div_nonneg (mul_nonneg m.N.coe_nonneg hR0) m.rate_pos.le
  have hD : 0 < D := add_pos_of_nonneg_of_pos
    (mul_nonneg m.N.coe_nonneg (m.tracking_pos.le)) zero_lt_one
  have he u (hu : 0 ≤ u) : exp (-k * u) ≤ 1 := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (div_pos m.rate_pos hε).le) hu)
  have hcomp : ‖w t‖ ≤ B t := by
    apply image_norm_le_of_norm_deriv_right_lt_deriv_boundary
      (fun u hu => (hw u hu).continuousWithinAt)
      (fun u hu => (hw u (Ico_subset_Icc_self hu)).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem hu)) (by simp [hi, s.initial, B]) hb _ ht
    intro u hu heq
    have hfast := m.fast_energy_bound s hε hR htube (Ico_subset_Icc_self hu)
    have hin := hfast.trans ((add_le_add_left (mul_le_of_le_one_right hR0
        (he u hu.1)) _).trans htube)
    have hcouple := m.coupling (x u) (y u) (x₀ u) hin
    change ‖w u‖ = B u at heq
    change _ ≤ m.L * ‖w u‖ + _ at hcouple
    rw [heq] at hcouple
    apply hcouple.trans_lt
    have hf := mul_le_mul_of_nonneg_left hfast m.N.coe_nonneg
    have hl := Real.one_le_exp (mul_nonneg m.L.coe_nonneg hu.1)
    have hforcing := le_mul_of_one_le_left (mul_pos hε hD).le hl
    have htail := mul_nonneg m.L.coe_nonneg
      (mul_nonneg (mul_nonneg hε.le hA) (exp_pos (-k * u)).le)
    have hmass : ε * A * k = m.N * R := by
      dsimp [A, k]
      field_simp [m.rate_pos.ne', hε.ne']
    change _ ≤ m.N * (R * exp (-k * u) + _) at hf
    dsimp only [B, dB]
    change _ * _ ≤ _ at hforcing
    dsimp only [D] at hforcing ⊢
    linarith only [hf, hforcing, htail, hε, congrArg (fun c : ℝ => c * exp (-k * u)) hmass]
  apply hcomp.trans
  have htail := mul_nonneg (mul_nonneg hε.le hA) (exp_pos (-k * t)).le
  calc B t ≤ exp (m.L * t) * (ε * (A + D * t)) := sub_le_self _ htail
       _ ≤ exp (m.L * T) * (ε * (A + D * T)) := by
          have ht0 := ht.1
          gcongr <;> exact ht.2
       _ = m.slowCoeff T R * ε := by unfold slowCoeff; dsimp only [A, D]; ring

/-- Supremum form of the finite-interval slow estimate. -/
theorem slow_sup_bound {ε T R : ℝ} {xInit : E} {x x₀ : ℝ → E} {y : ℝ → F}
    (s : m.Solution ε T xInit x y) (hε : 0 < ε) (hT : 0 ≤ T)
    (hR : ‖m.J (y 0 - m.h xInit)‖ ≤ R) (htube : R + m.trackingCoeff * ε ≤ m.radius)
    (hi : x₀ 0 = xInit) (hr : ∀ u ∈ Icc 0 T, HasDerivWithinAt x₀ (m.reduced (x₀ u)) (Icc 0 T) u) :
    sSup ((fun t => ‖x t - x₀ t‖) '' Icc 0 T) ≤ m.slowCoeff T R * ε := by
  apply csSup_le ((nonempty_Icc.mpr hT).image _)
  rintro _ ⟨t, ht, rfl⟩
  exact m.slow_bound s hε hR htube hi hr ht

/-- Error relative to the limiting branch, including motion of the slow coordinate. -/
theorem fast_reduced_bound {ε T R : ℝ} {xInit : E} {x x₀ : ℝ → E} {y : ℝ → F}
    (s : m.Solution ε T xInit x y) (hε : 0 < ε)
    (hR : ‖m.J (y 0 - m.h xInit)‖ ≤ R) (htube : R + m.trackingCoeff * ε ≤ m.radius)
    (hi : x₀ 0 = xInit) (hr : ∀ u ∈ Icc 0 T, HasDerivWithinAt x₀ (m.reduced (x₀ u)) (Icc 0 T) u)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖y t - m.h (x₀ t)‖ ≤ m.κ * (R * exp (-(m.α / ε) * t) + m.trackingCoeff * ε) +
      m.branchLip * (m.slowCoeff T R * ε) := by
  apply (norm_sub_le_norm_sub_add_norm_sub _ (m.h (x t)) _).trans
  apply add_le_add
  · exact (m.coercive _).trans (mul_le_mul_of_nonneg_left
      (m.fast_energy_bound s hε hR htube ht) m.κ.coe_nonneg)
  · exact (m.branch_lipschitz.norm_sub_le _ _).trans (mul_le_mul_of_nonneg_left
      (m.slow_bound s hε hR htube hi hr ht) m.branchLip.coe_nonneg)

private theorem exp_layer_limit {α a : ℝ} (hα : 0 < α) (ha : 0 < a) :
    Tendsto (fun ε : ℝ => exp (-(α / ε) * a)) (𝓝[>] 0) (𝓝 0) := by
  have h := Real.tendsto_exp_atBot.comp
    ((tendsto_inv_nhdsGT_zero (𝕜 := ℝ)).const_mul_atTop_of_neg (neg_lt_zero.mpr (mul_pos hα ha)))
  apply h.congr'
  filter_upwards with ε
  apply congrArg Real.exp
  change -(α * a) * ε⁻¹ = -(α / ε) * a
  ring

/-- For any family with a common initial slow state and a uniform interior margin,
the slow limit is uniform up to time zero, and the fast limit on every positive-time interval. -/
theorem uniform_convergence {T R : ℝ} {xInit : E} {x : ℝ → ℝ → E} {x₀ : ℝ → E} {y : ℝ → ℝ → F}
    (hR : R < m.radius)
    (hs : ∀ᶠ ε in 𝓝[>] (0 : ℝ), m.Solution ε T xInit (x ε) (y ε) ∧ ‖m.J (y ε 0 - m.h xInit)‖ ≤ R)
    (hi : x₀ 0 = xInit) (hr : ∀ u ∈ Icc 0 T, HasDerivWithinAt x₀ (m.reduced (x₀ u)) (Icc 0 T) u) :
    TendstoUniformlyOn x x₀ (𝓝[>] 0) (Icc 0 T) ∧
    ∀ a > 0, TendstoUniformlyOn y (fun t => m.h (x₀ t)) (𝓝[>] 0) (Icc a T) := by
  have hid : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hq : Tendsto (fun ε : ℝ => m.trackingCoeff * ε) (𝓝[>] 0) (𝓝 0) := by
    simpa using hid.const_mul m.trackingCoeff
  have hslow : Tendsto (fun ε : ℝ => m.slowCoeff T R * ε) (𝓝[>] 0) (𝓝 0) := by
    simpa using hid.const_mul (m.slowCoeff T R)
  have htube := ((hq.const_add R).eventually_lt_const (by simpa using hR : R + 0 < m.radius))
  constructor
  · refine Metric.tendstoUniformlyOn_iff.mpr fun δ hδ => ?_
    filter_upwards [hs, self_mem_nhdsWithin, htube,
        hslow.eventually_lt_const hδ] with ε s hε ht hδ' t h
    rw [dist_comm, dist_eq_norm]
    exact (m.slow_bound s.1 hε s.2 ht.le hi hr h).trans_lt hδ'
  intro a ha
  have hfast := ((((exp_layer_limit m.rate_pos ha).const_mul R).add hq).const_mul (m.κ : ℝ)).add
    (hslow.const_mul (m.branchLip : ℝ))
  refine Metric.tendstoUniformlyOn_iff.mpr fun δ hδ => ?_
  have hsmall := hfast.eventually_lt_const (by simpa using hδ)
  filter_upwards [hs, self_mem_nhdsWithin, htube, hsmall] with ε s hε ht hδ' t h
  rw [dist_comm, dist_eq_norm]
  apply (m.fast_reduced_bound s.1 hε s.2 ht.le hi hr ⟨ha.le.trans h.1, h.2⟩).trans_lt
  apply lt_of_le_of_lt _ hδ'
  have hR0 := (norm_nonneg _).trans s.2
  change _ ≤ m.κ * (R * exp (-(m.α / ε) * a) + _) + _
  have he := Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left h.1 (neg_nonpos.mpr
      (div_pos m.rate_pos hε).le))
  gcongr

private theorem sup_error_limit {V : Type*} [NormedAddCommGroup V]
    {z : ℝ → ℝ → V} {z₀ : ℝ → V} {I : Set ℝ} (hI : I.Nonempty)
    (h : TendstoUniformlyOn z z₀ (𝓝[>] 0) I) :
    Tendsto (fun ε => sSup ((fun t => ‖z ε t - z₀ t‖) '' I)) (𝓝[>] 0) (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun δ hδ => ?_
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp h (δ / 2) (half_pos hδ)] with ε hε
  have hn : 0 ≤ sSup ((fun t => ‖z ε t - z₀ t‖) '' I) := by
    apply Real.sSup_nonneg
    rintro _ ⟨t, _, rfl⟩
    exact norm_nonneg _
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hn]
  apply lt_of_le_of_lt _ (half_lt_self hδ)
  apply csSup_le (hI.image _)
  rintro _ ⟨t, ht, rfl⟩
  simpa only [← dist_eq_norm, dist_comm (z ε t)] using (hε t ht).le

/-- Both compact-interval supremum errors tend to zero at the right-hand limit. -/
theorem sup_convergence {T R : ℝ} {xInit : E} {x : ℝ → ℝ → E} {x₀ : ℝ → E} {y : ℝ → ℝ → F}
    (hT : 0 ≤ T) (hR : R < m.radius)
    (hs : ∀ᶠ ε in 𝓝[>] (0 : ℝ), m.Solution ε T xInit (x ε) (y ε) ∧ ‖m.J (y ε 0 - m.h xInit)‖ ≤ R)
    (hi : x₀ 0 = xInit) (hr : ∀ u ∈ Icc 0 T, HasDerivWithinAt x₀ (m.reduced (x₀ u)) (Icc 0 T) u) :
    Tendsto (fun ε => sSup ((fun t => ‖x ε t - x₀ t‖) '' Icc 0 T)) (𝓝[>] 0) (𝓝 0) ∧
    ∀ a ∈ Ioc 0 T, Tendsto (fun ε => sSup ((fun t => ‖y ε t - m.h (x₀ t)‖) '' Icc a T))
      (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨hx, hy⟩ := m.uniform_convergence hR hs hi hr
  exact ⟨sup_error_limit (nonempty_Icc.mpr hT) hx, fun _ ha =>
    sup_error_limit (nonempty_Icc.mpr ha.2) (hy _ ha.1)⟩

private theorem decay_le_of_time {ε α q t : ℝ} (hε : 0 < ε) (hα : 0 < α) (hq : 0 < q)
    (ht : ε / α * log q⁻¹ ≤ t) : exp (-(α / ε) * t) ≤ q := by
  rw [← Real.exp_log hq, Real.exp_le_exp]
  rw [Real.log_inv] at ht
  have := mul_le_mul_of_nonneg_left ht (div_pos hα hε).le
  have hid : α / ε * (ε / α * -log q) = -log q := by field_simp
  linarith

/-- With bounded initial mismatch, the moving-manifold error is order ε after
time `(ε / α) log(1/ε)`. -/
theorem logarithmic_layer {ε T R t : ℝ} {xInit : E} {x : ℝ → E} {y : ℝ → F}
    (s : m.Solution ε T xInit x y) (hε : 0 < ε)
    (hR : ‖m.J (y 0 - m.h xInit)‖ ≤ R) (htube : R + m.trackingCoeff * ε ≤ m.radius)
    (ht : t ∈ Icc 0 T) (hwait : ε / m.α * log ε⁻¹ ≤ t) :
    ‖y t - m.h (x t)‖ ≤ m.κ * ((R + m.trackingCoeff) * ε) := by
  apply (m.coercive _).trans
  apply mul_le_mul_of_nonneg_left _ m.κ.coe_nonneg
  apply (m.fast_energy_bound s hε hR htube ht).trans
  rw [add_mul]
  gcongr
  · exact (norm_nonneg _).trans hR
  · exact decay_le_of_time hε m.rate_pos hε hwait

/-- Prepared initial data have order ε tracking error on the entire closed interval. -/
theorem prepared_bound {ε T B t : ℝ} {xInit : E} {x : ℝ → E} {y : ℝ → F}
    (s : m.Solution ε T xInit x y) (hε : 0 < ε)
    (hR : ‖m.J (y 0 - m.h xInit)‖ ≤ B * ε)
    (htube : B * ε + m.trackingCoeff * ε ≤ m.radius) (ht : t ∈ Icc 0 T) :
    ‖y t - m.h (x t)‖ ≤ m.κ * ((B + m.trackingCoeff) * ε) := by
  apply (m.coercive _).trans
  apply mul_le_mul_of_nonneg_left _ m.κ.coe_nonneg
  apply (m.fast_energy_bound s hε hR htube ht).trans
  rw [add_mul]
  apply add_le_add_left
  exact mul_le_of_le_one_right ((norm_nonneg _).trans hR) (Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (div_pos m.rate_pos hε).le) ht.1))

/-- For a fixed tolerance, a waiting time proportional to ε suffices. -/
theorem fixed_tolerance_layer {T R δ : ℝ} (hR0 : 0 ≤ R) (hmargin : R < m.radius) (hδ : 0 < δ) :
    ∃ c ≥ (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ {xInit : E} {x : ℝ → E} {y : ℝ → F},
      m.Solution ε T xInit x y → ‖m.J (y 0 - m.h xInit)‖ ≤ R →
      ∀ t ∈ Icc 0 T, c * ε ≤ t → ‖y t - m.h (x t)‖ ≤ δ := by
  let q := δ / (2 * ((m.κ : ℝ) * R + 1))
  have hq : 0 < q := by dsimp [q]; positivity
  refine ⟨max 0 (log q⁻¹ / m.α), le_max_left .., ?_⟩
  have hid : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hlim := (hid.const_mul ((m.κ : ℝ) * m.trackingCoeff)).eventually_lt_const
    (show (m.κ : ℝ) * m.trackingCoeff * 0 < δ / 2 by simpa using half_pos hδ)
  have htube := ((hid.const_mul m.trackingCoeff).const_add R).eventually_lt_const
    (show R + m.trackingCoeff * 0 < m.radius by simpa using hmargin)
  filter_upwards [self_mem_nhdsWithin, hlim, htube] with ε hε hsmall hin xInit x y s hR t ht hwait
  have hτ : ε / m.α * log q⁻¹ ≤ t := by
    rw [show ε / m.α * log q⁻¹ = (log q⁻¹ / m.α) * ε by ring]
    exact (mul_le_mul_of_nonneg_right (le_max_right ..) (le_of_lt hε)).trans hwait
  have he := decay_le_of_time hε m.rate_pos hq hτ
  have hbase := (m.coercive _).trans (mul_le_mul_of_nonneg_left
    (m.fast_energy_bound s hε hR hin.le ht) m.κ.coe_nonneg)
  apply hbase.trans
  have hc : 2 * ((m.κ : ℝ) * R + 1) * q = δ := by
    dsimp [q]
    field_simp [show (2 * ((m.κ : ℝ) * R + 1)) ≠ 0 by positivity]
  change (m.κ : ℝ) * m.trackingCoeff * ε < δ / 2 at hsmall
  nlinarith only [mul_le_mul_of_nonneg_left he (mul_nonneg m.κ.coe_nonneg hR0), hc, hsmall, hq]

end Model

open Matrix
open scoped MatrixOrder

set_option linter.unusedDecidableInType false in
/-- The matrix Lyapunov inequality gives the pointwise dissipativity used in
the tracking proof, in the Hilbert norm induced by `P`. -/
@[nolint unusedArguments]
theorem matrix_dissipative {n : Type*} [Fintype n] [DecidableEq n]
    (A P : Matrix n n ℝ) (hP : P.PosDef) (α : ℝ)
    (hA : Aᵀ * P + P * A ≤ (-2 * α) • P) (v : n → ℝ) :
    let metric := P.toSeminormedAddCommGroup hP.posSemidef
    let _ := P.toInnerProductSpace hP.posSemidef
    ⟪v, A *ᵥ v⟫_ℝ ≤ -α * (@norm _ metric.toNorm v) ^ 2 := by
  dsimp only
  rw [← @real_inner_self_eq_norm_sq _ (P.toSeminormedAddCommGroup hP.posSemidef)
    (P.toInnerProductSpace hP.posSemidef) v]
  change (P *ᵥ (A *ᵥ v)) ⬝ᵥ star v ≤ -α * ((P *ᵥ v) ⬝ᵥ star v)
  have h := (Matrix.le_iff.mp hA).dotProduct_mulVec_nonneg v
  simp only [star_trivial, sub_mulVec, add_mulVec, smul_mulVec, ← mulVec_mulVec,
    dotProduct_sub, dotProduct_add, dotProduct_smul, smul_eq_mul, dotProduct_transpose_mulVec] at h
  have hs := hP.isHermitian.isSymm.dotProduct_mulVec_comm (x := v) (y := A *ᵥ v)
  simp only [star_trivial]
  rw [dotProduct_comm (P *ᵥ (A *ᵥ v)), dotProduct_comm (P *ᵥ v)]
  rw [dotProduct_comm (P *ᵥ v) (A *ᵥ v)] at h
  linarith

/-- A scalar fast relaxation to concentration `c`, with slow rate equal to
the excess concentration. The tube radius is arbitrary for this global linear field. -/
def relaxation (c r : ℝ) (hr : 0 < r) : Model ℝ ℝ ℝ where
  f _ y := y - c
  g _ y := c - y
  h _ := c
  J := ContinuousLinearMap.id ℝ ℝ
  κ := 1
  coercive := by simp
  α := 1
  rate_pos := zero_lt_one
  radius := r
  radius_pos := hr
  M := 0
  L := 0
  N := 1
  branchLip := 0
  branch_lipschitz := LipschitzWith.const c
  branch_diff := differentiable_const _
  root := by simp
  dissipative := by
    intro _x y _
    simp only [ContinuousLinearMap.id_apply, Real.inner_apply, Real.norm_eq_abs, sq_abs]
    linarith only [show (c - y) * (y - c) = -1 * (y - c) ^ 2 by ring]
  drift := by simp
  coupling := by simp

/-- The scalar fast generator is the matrix appearing in the frozen fast equation. -/
def generator : Matrix (Fin 1) (Fin 1) ℝ := -1

/-- Centering the frozen scalar equation at its algebraic root gives the matrix generator. -/
theorem generator_action (c r : ℝ) (hr : 0 < r) (x y : ℝ) :
    (generator *ᵥ (fun _ => y - (relaxation c r hr).h x)) 0 = (relaxation c r hr).g x y := by
  simp [generator, relaxation, Matrix.mulVec, dotProduct]

/-- The upstream spectral criterion certifies asymptotic stability of the frozen fast generator. -/
theorem generator_hurwitz :
    (∀ z, Module.End.HasEigenvalue (Chemlib.Dynamics.LinearSystems.complexify generator).toLin' z →
        z.re < 0) ∧
    Chemlib.Dynamics.LocallyAsymptoticallyStableWithin univ generator.mulVec 0 := by
  suffices hs : ∀ z, Module.End.HasEigenvalue (Chemlib.Dynamics.LinearSystems.complexify
      generator).toLin' z →
      z.re < 0 from ⟨hs, (Chemlib.Dynamics.LinearSystems.asymptoticallyStable_iff_spectrum
          _).mpr hs⟩
  intro z hz
  obtain ⟨v, hv⟩ := hz.exists_hasEigenvector
  have hn : v 0 ≠ 0 := by
    intro he
    apply hv.2
    funext i
    simpa [Subsingleton.elim i (0 : Fin 1)] using he
  have he := congrFun hv.apply_eq_smul 0
  change ((Chemlib.Dynamics.LinearSystems.complexify generator) *ᵥ v) 0 = z * v 0 at he
  have he' : -(v 0) = z * v 0 := by
    simpa [Chemlib.Dynamics.LinearSystems.complexify, generator, Matrix.mulVec, dotProduct] using he
  have hz' : z = -1 := mul_right_cancel₀ hn (by simpa using he'.symm : z * v 0 = -1 * v 0)
  simp [hz']

/-- The unit metric solves the matrix Lyapunov equality with decay rate one. -/
theorem generator_lyapunov :
    (1 : Matrix (Fin 1) (Fin 1) ℝ).PosDef ∧
    generatorᵀ * 1 + 1 * generator = (-2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  refine ⟨Matrix.PosDef.one, ?_⟩
  ext i j
  have hi := Subsingleton.elim i (0 : Fin 1)
  have hj := Subsingleton.elim j (0 : Fin 1)
  subst i
  subst j
  norm_num [generator]

/-- Exact full solution for arbitrary initial concentrations. -/
def slowTrajectory (ε c xInit yInit t : ℝ) : ℝ :=
  xInit + ε * (yInit - c) * (1 - exp (-ε⁻¹ * t))

/-- Exact fast concentration. -/
def fastTrajectory (ε c yInit t : ℝ) : ℝ :=
  c + (yInit - c) * exp (-ε⁻¹ * t)

/-- The displayed functions solve both equations, and the reduced trajectory
is constant. In particular the full and reduced initial-value problems have solutions. -/
theorem relaxation_solution (ε c r T xInit yInit : ℝ) (hε : 0 < ε) (hr : 0 < r) :
    (relaxation c r hr).Solution ε T xInit (slowTrajectory ε c xInit yInit)
      (fastTrajectory ε c yInit) ∧ fastTrajectory ε c yInit 0 = yInit ∧
    ∀ t ∈ Icc 0 T, HasDerivWithinAt (fun _ => xInit)
      ((relaxation c r hr).reduced xInit) (Icc 0 T) t := by
  refine ⟨⟨by simp [slowTrajectory], ?_, ?_⟩, by simp [fastTrajectory], ?_⟩
  · intro t _
    have hd := ((((Model.decay_deriv ε⁻¹ t).const_sub 1).const_mul (ε *
        (yInit - c))).const_add xInit)
    apply HasDerivAt.hasDerivWithinAt
    convert hd using 1
    · rfl
    change c + (yInit - c) * exp (-ε⁻¹ * t) - c = _
    field_simp [hε.ne']
    ring
  · intro t _
    have hd := (((Model.decay_deriv ε⁻¹ t).const_mul (yInit - c)).const_add c)
    apply HasDerivAt.hasDerivWithinAt
    convert hd using 1
    · rfl
    change ε⁻¹ * (c - (c + (yInit - c) * exp (-ε⁻¹ * t))) = _
    ring
  · intro t _
    simpa [Model.reduced, relaxation] using (hasDerivWithinAt_const t (Icc 0 T) xInit)

/-- Exact tracking error and sharp uniform slow estimate in the scalar example. -/
theorem relaxation_errors (ε c xInit yInit t : ℝ) (hε : 0 < ε) (ht : 0 ≤ t) :
    ‖fastTrajectory ε c yInit t - c‖ = ‖yInit - c‖ * exp (-ε⁻¹ * t) ∧
    ‖slowTrajectory ε c xInit yInit t - xInit‖ ≤ ‖yInit - c‖ * ε := by
  have hu : exp (-ε⁻¹ * t) ≤ 1 := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (inv_pos.mpr hε).le) ht)
  constructor
  · simp [fastTrajectory, abs_of_pos (exp_pos _)]
  · simp only [slowTrajectory, add_sub_cancel_left, norm_mul, Real.norm_eq_abs,
      abs_of_pos hε, abs_of_nonneg (sub_nonneg.mpr hu)]
    calc ε * |yInit - c| * (1 - exp (-ε⁻¹ * t)) ≤ ε * |yInit - c| :=
           mul_le_of_le_one_right (by positivity) (by linarith [exp_pos (-ε⁻¹ * t)])
         _ = _ := mul_comm ..

/-- Compact-interval convergence of the explicit solutions, for every initial fast value. -/
theorem relaxation_convergence (c T xInit yInit : ℝ) :
    TendstoUniformlyOn (fun ε => slowTrajectory ε c xInit yInit) (fun _ =>
        xInit) (𝓝[>] 0) (Icc 0 T) ∧
    ∀ a > 0, TendstoUniformlyOn (fun ε => fastTrajectory ε c yInit) (fun _ =>
        c) (𝓝[>] 0) (Icc a T) := by
  let r := ‖yInit - c‖ + 1
  have hr : 0 < r := by dsimp [r]; positivity
  let m := relaxation c r hr
  apply m.uniform_convergence (R := ‖yInit - c‖) (xInit := xInit)
  · change ‖yInit - c‖ < ‖yInit - c‖ + 1
    linarith
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    obtain ⟨s, hi, _⟩ := relaxation_solution ε c r T xInit yInit hε hr
    exact ⟨s, by simp [m, relaxation, hi]⟩
  · rfl
  · exact (relaxation_solution 1 c r T xInit yInit zero_lt_one hr).2.2

end FormalChem.Dynamics.TikhonovReduction
