module

public import FormalChem.Dynamics.CenterManifold.Model
public import FormalChem.Dynamics.CenterManifold.InvariantGraph
public import FormalChem.Dynamics.CenterManifold.Planar

/-!
# Center manifolds and finite-order stability

The graph transform acts on the backward time-one map of the cutoff flow.
Its normal block expands in backward time. Bounded backward normal orbits
characterize the selected global graph. For a stable and an unstable block,
the two time orientations give center–unstable and center–stable graphs.
Their transverse intersection defines the local center graph. Agreement of
the vector fields in a ball transfers invariance to original solution segments.
Local invariant graphs can differ.

In energy-neutral center and dissipative normal coordinates, the normal
error decays exponentially. Matching endpoints of increasingly long orbits
and taking a convergent subsequence gives a reduced orbit that tracks the
full one. Carr's estimate follows by maximizing a weighted squared graph
error on a small closed ball where the trial graph has small derivative.
For a scalar center, the first nonzero term determines attraction or escape
on each half-axis. Smooth flat fields of opposite signs have identical jets.

Reference: S. Wiggins, *Introduction to Applied Nonlinear Dynamical Systems
and Chaos* (2nd ed., Springer, 2003), Ch. 18, *Center Manifolds*, pp. 245–269,
DOI 10.1007/0-387-21749-5_19.

## CenterManifoldModel

1. `DominatedModel` describes a complete cutoff flow fixing zero. Its backward time-one
   map splits into linear blocks and a bounded C¹ remainder vanishing to first order.
   The two inequalities in `Gap` control the graph transform and its derivative.
2. `CenterManifoldModel` also requires subexponential growth of the center block and its
   inverse. In particular, every positive real center multiplier equals one.
3. `ODEAssumptions` supplies the linear backward evolution and a Lipschitz bound on the
   forcing. Its smallness condition yields the time-one estimate used by `exists_centerGraph`.
4. `RateAssumptions` requires an energy-neutral center and normal dissipation at rate
   `α` with `4 * L < α` for the forcing Lipschitz bound `L`. These estimates give exponential
   attraction and, for a finite-dimensional center, tracking and stability reduction.
5. The cutoff conclusions apply to original solution segments inside the region of
   agreement. Local graphs can differ, and a flat reduced field can have either stability
   behavior even when all derivatives at zero agree.

## Physical Scope
- Quantities use the units and types declared by this module.
- Positivity and regularity hypotheses mark its admissible regime.
- Equations follow the stated coordinates and constitutive conventions.
- Results cover the finite or asymptotic regime in their hypotheses.
- Behavior outside those hypotheses is not inferred by these results.
-/

@[expose] public section

noncomputable section

open Function Filter Set BoundedContinuousFunction Asymptotics
open scoped Topology NNReal BoundedContinuousFunction RealInnerProductSpace ContDiff

namespace FormalChem.Dynamics.CenterManifold

/-- Smooth scalar velocities with opposite radial signs. -/
def flatVelocity (a x : ℝ) := (a*x) * expNegInvGlue (x^2)

/-- The velocity is smooth and all its derivatives vanish at the origin. -/
theorem flatVelocity_flat (a : ℝ) :
    ContDiff ℝ ∞ (flatVelocity a) ∧ ∀ n, iteratedDeriv n (flatVelocity a) 0 = 0 := by
  have jets (n : ℕ) (p : Polynomial ℝ) :
      iteratedDeriv n (fun x : ℝ => p.eval x⁻¹ * expNegInvGlue x) 0 = 0 := by
    induction n generalizing p with
    | zero => simp
    | succ n ih =>
      rw [iteratedDeriv_succ']
      have eqn := funext fun x => (expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul p x).deriv
      rw [eqn]
      exact ih _
  have flat (n : ℕ) : iteratedDeriv n expNegInvGlue 0 = 0 := by simpa using jets n 1
  let q := fun x : ℝ => x^2
  have comp (n : ℕ) : iteratedDeriv n (expNegInvGlue ∘ q) 0 = 0 := by
    rw [iteratedDeriv_comp_eq_sum_orderedFinpartition (n := n) (by fun_prop) (by fun_prop) le_rfl]
    simp [q,flat]
  refine ⟨by unfold flatVelocity; fun_prop,fun n => ?_⟩
  change iteratedDeriv n ((fun x : ℝ => a*x) * (expNegInvGlue ∘ q)) 0 = 0
  rw [iteratedDeriv_mul (by fun_prop) (by dsimp [q]; fun_prop)]
  simp [comp]
private theorem symmetric_gronwall {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f d : ℝ → V} {t K ε : ℝ}
    (hd : ∀ s, |s| ≤ |t| → HasDerivAt f (d s) s)
    (hb : ∀ s, |s| ≤ |t| → ‖d s‖ ≤ K * ‖f s‖ + ε) :
    ‖f t‖ ≤ gronwallBound ‖f 0‖ K ε |t| := by
  have forward (a : ℝ) (ha : 0 ≤ a) (u v : ℝ → V)
      (hu : ∀ s ∈ Icc 0 a, HasDerivAt u (v s) s)
      (hv : ∀ s ∈ Icc 0 a, ‖v s‖ ≤ K * ‖u s‖ + ε) :
      ‖u a‖ ≤ gronwallBound ‖u 0‖ K ε a := by
    simpa using norm_le_gronwallBound_of_norm_deriv_right_le
      (HasDerivAt.continuousOn hu)
      (fun s hs => (hu s (Ico_subset_Icc_self hs)).hasDerivWithinAt)
      le_rfl (fun s hs => hv s (Ico_subset_Icc_self hs)) a ⟨ha, le_rfl⟩
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg ht]
    have h s (hs : s ∈ Icc 0 t) : |s| ≤ |t| := by
      simpa [abs_of_nonneg hs.1, abs_of_nonneg ht] using hs.2
    exact forward t ht f d (fun s hs => hd s (h s hs)) (fun s hs => hb s (h s hs))
  · have h s (hs : s ∈ Icc 0 (-t)) : |-s| ≤ |t| := by
      simpa [abs_of_nonneg hs.1, abs_of_nonpos ht] using hs.2
    have he := forward (-t) (neg_nonneg.mpr ht) (fun s => f (-s)) (fun s => -d (-s))
      (fun s hs => by simpa [Function.comp_def] using (hd _ (h s hs)).scomp s (hasDerivAt_neg s))
      (fun s hs => by simpa using hb _ (h s hs))
    simpa [abs_of_nonpos ht] using he



private theorem leading_fixed {V : ℝ → ℝ} (m : Chemlib.Dynamics.LaSalle.FlowModel V) {k : ℕ}
    (hk : 2 ≤ k) {c : ℝ} (approx : (fun x => V x - c * x ^ k) =O[𝓝 0] (fun x : ℝ => x ^ (k + 1)))
    (t : ℝ) : m.flow t 0 = 0 := by
  obtain ⟨K,hK,err⟩ := isBigO_iff'.mp approx
  have near : ∀ᶠ x in 𝓝 (0:ℝ), ‖V x‖ ≤ (K+|c|)*‖x‖ := by
    filter_upwards [err,Metric.ball_mem_nhds (0:ℝ) zero_lt_one] with x e h
    have small : |x| ≤ 1 := (mem_ball_zero_iff.mp h).le
    have power (n : ℕ) (hn : 1 ≤ n) : |x|^n ≤ |x| := by
      simpa using pow_le_pow_of_le_one (abs_nonneg x) small hn
    have bd := norm_add_le (V x-c*x^k) (c*x^k)
    rw [sub_add_cancel] at bd
    simp only [Real.norm_eq_abs,abs_mul,abs_pow] at e bd ⊢
    rw [add_mul]
    exact bd.trans (add_le_add (e.trans (mul_le_mul_of_nonneg_left (power _ (by omega)) hK.le))
      (mul_le_mul_of_nonneg_left (power _ (by omega)) (abs_nonneg c)))
  have lim : Tendsto (m.flow · 0) (𝓝 0) (𝓝 0) := by
    simpa using (m.solves 0 0).continuousAt.tendsto
  obtain ⟨r,hr,small⟩ := Metric.eventually_nhds_iff.mp (lim.eventually near)
  have fixed (s : ℝ) (hs : |s| < r) : m.flow s 0 = 0 := by
    have e := symmetric_gronwall (t := s) (K := K+|c|) (ε := 0)
      (fun u _ => m.solves 0 u) (fun u hu => by
        simpa using small (y := u)
          (by simpa [dist_zero_right,Real.norm_eq_abs] using hu.trans_lt hs))
    simpa [gronwallBound_ε0] using e
  obtain ⟨j,hj⟩ := exists_nat_gt (|t|/r)
  have hj' : (0:ℝ) < j := (div_nonneg (abs_nonneg _) hr.le).trans_lt hj
  have hstep : |t/(j:ℝ)| < r := by
    rw [abs_div,abs_of_pos hj',div_lt_iff₀ hj']
    linarith [(div_lt_iff₀ hr).mp hj]
  have allSteps (n : ℕ) : m.flow ((n:ℝ)*(t/j)) 0 = 0 := by
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.cast_succ,add_mul,one_mul,m.flow.map_add,fixed _ hstep,ih]
  simpa only [mul_comm (j:ℝ),div_mul_cancel₀ _ hj'.ne'] using allSteps j

section Scalar

variable {V : ℝ → ℝ} (m : Chemlib.Dynamics.LaSalle.FlowModel V)

private theorem limit_equilibrium {x l : ℝ} (lim : Tendsto (m.flow · x) atTop (𝓝 l)) : V l = 0 := by
  have fix (s : ℝ) : m.flow s l = l := by
    have a := ((m.flow.toHomeomorph s).continuous.tendsto l).comp lim
    have b := lim.comp (tendsto_atTop_add_const_left atTop s tendsto_id)
    apply tendsto_nhds_unique a
    change Tendsto (fun t => m.flow s (m.flow t x)) atTop (𝓝 l)
    simpa only [Function.comp_def, id_eq, m.flow.map_add] using b
  have d := m.solves l 0
  rw [show (m.flow · l) = fun _ => l from funext fix, m.flow.map_zero_apply] at d
  exact d.unique (hasDerivAt_const _ _)

private theorem fence {u d : ℝ → ℝ} (du : ∀ t, HasDerivAt u (d t) t)
    {b T : ℝ} (init : u 0 ≤ b) (bd : ∀ t ∈ Ico 0 T, u t = b → d t < 0) :
    ∀ t ∈ Icc 0 T, u t ≤ b :=
  fun _ ht => image_le_of_deriv_right_lt_deriv_boundary (HasDerivAt.continuousOn fun t _ => du t)
    (fun t _ => (du t).hasDerivWithinAt) init (fun t => hasDerivAt_const t b) bd ht

private theorem phase_limit {σ x : ℝ} (unit : σ * σ = 1) {l : ℝ}
    (lim : Tendsto (fun t => σ * m.flow t x) atTop (𝓝 l)) : V (σ*l) = 0 := by
  apply limit_equilibrium m
  simpa [← mul_assoc,unit] using lim.const_mul σ

private theorem phase_positive (fixed : ∀ t, m.flow t 0 = 0) {σ x : ℝ}
    (hx : 0 < σ * x) (t : ℝ) (ht : 0 ≤ t) : 0 < σ*m.flow t x := by
  by_contra! bad
  let u := fun s => σ*m.flow s x
  have hu : Continuous u := continuous_const.mul (continuous_iff_continuousAt.mpr
    (fun s => (m.solves x s).continuousAt))
  obtain ⟨s,_,hs⟩ := intermediate_value_Icc' ht hu.continuousOn
    (show (0:ℝ) ∈ Icc (u t) (u 0) from ⟨bad,by simpa [u] using hx.le⟩)
  rcases mul_eq_zero.mp hs with h | h
  · simp [h] at hx
  · have zero := (m.flow.toHomeomorph s).injective (h.trans (fixed s).symm)
    simp [zero] at hx

private theorem phase_inward (fixed : ∀ t, m.flow t 0 = 0) {σ R : ℝ} (unit : σ * σ = 1)
    (sign : ∀ y, 0 < σ * y → σ * y ≤ R → σ * V y < 0) (x : ℝ)
    (hx : 0 < σ * x) (hr : σ * x ≤ R) :
    (∀ t ≥ 0, σ*m.flow t x ≤ σ*x) ∧ Tendsto (m.flow · x) atTop (𝓝 0) := by
  let u := fun t => σ*m.flow t x
  have d (t : ℝ) := (m.solves x t).const_mul σ
  have trapped (t : ℝ) (ht : 0 ≤ t) : u t ≤ σ*x := by
    exact fence (T := t) (b := σ*x) d (by simp)
      (fun s _ eqn => sign _ (eqn.symm ▸ hx) (eqn.symm ▸ hr)) t ⟨ht,le_rfl⟩
  have mono : AntitoneOn u (Ici 0) := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
    (fun t _ => (d t).continuousAt.continuousWithinAt) (fun t _ => (d t).hasDerivWithinAt)
    (fun t ht => (sign _ (phase_positive m fixed hx t (interior_subset ht))
      ((trapped t (interior_subset ht)).trans hr)).le)
  let w := fun t : ℝ => u (max t 0)
  have anti : Antitone w := fun {a b} h =>
    mono (a := max a 0) (b := max b 0) (le_max_right a 0) (le_max_right b 0) (max_le_max_right 0 h)
  have nonneg (t : ℝ) : 0 ≤ w t := (phase_positive m fixed hx _ (le_max_right ..)).le
  let l := ⨅ t, w t
  have lim : Tendsto u atTop (𝓝 l) := (tendsto_atTop_ciInf anti
    ⟨0,forall_mem_range.mpr nonneg⟩).congr' ((eventually_ge_atTop (0:ℝ)).mono fun t ht =>
      by simp [w,max_eq_left ht])
  have low : 0 ≤ l := le_ciInf nonneg
  have high : l ≤ R := le_of_tendsto lim
    ((eventually_ge_atTop 0).mono fun t ht => (trapped t ht).trans hr)
  have zero : l = 0 := by
    by_contra h
    have neg := sign (σ*l) (by simpa [← mul_assoc,unit] using lt_of_le_of_ne low (Ne.symm h))
      (by rwa [← mul_assoc,unit,one_mul])
    rw [phase_limit m unit lim, mul_zero] at neg
    exact lt_irrefl _ neg
  refine ⟨trapped,?_⟩
  simpa [u,← mul_assoc,unit,zero] using lim.const_mul σ

private theorem phase_escape {σ R x : ℝ} (unit : σ * σ = 1)
    (sign : ∀ y, 0 < σ * y → σ * y ≤ R → 0 < σ * V y)
    (hx : 0 < σ * x) (hr : σ * x < R) : ∃ t ≥ 0, R ≤ σ*m.flow t x := by
  by_contra! bounded
  let u := fun t => σ*m.flow t x
  have d (t : ℝ) := (m.solves x t).const_mul σ
  have lower (t : ℝ) (ht : 0 ≤ t) : σ*x ≤ u t := by
    apply neg_le_neg_iff.mp
    exact fence (T := t) (b := -(σ*x)) (fun s => (d s).neg) (by simp)
      (fun s _ eqn => by
        have e : σ*m.flow s x = σ*x := neg_inj.mp eqn
        exact neg_lt_zero.mpr (sign _ (e.symm ▸ hx) (e.symm ▸ hr.le)))
      t ⟨ht,le_rfl⟩
  have mono : MonotoneOn u (Ici 0) := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
    (fun t _ => (d t).continuousAt.continuousWithinAt) (fun t _ => (d t).hasDerivWithinAt)
    (fun t ht => (sign _ (hx.trans_le (lower t (interior_subset ht)))
      (bounded t (interior_subset ht)).le).le)
  let w := fun t : ℝ => u (max t 0)
  have inc : Monotone w := fun {a b} h =>
    mono (a := max a 0) (b := max b 0) (le_max_right a 0) (le_max_right b 0) (max_le_max_right 0 h)
  let l := ⨆ t, w t
  have lim : Tendsto u atTop (𝓝 l) := (tendsto_atTop_ciSup inc
    ⟨R,forall_mem_range.mpr (fun t => (bounded _ (le_max_right t 0)).le)⟩).congr'
      ((eventually_ge_atTop (0:ℝ)).mono fun t ht => by simp [w,max_eq_left ht])
  have low : σ*x ≤ l := ge_of_tendsto lim ((eventually_ge_atTop 0).mono lower)
  have high : l ≤ R := le_of_tendsto lim
    ((eventually_ge_atTop 0).mono fun t ht => (bounded t ht).le)
  have pos := sign (σ*l) (by simpa [← mul_assoc,unit] using hx.trans_le low)
    (by simpa [← mul_assoc,unit] using high)
  rw [phase_limit m unit lim, mul_zero] at pos
  exact lt_irrefl _ pos

private theorem inward_stable (fixed : ∀ t, m.flow t 0 = 0) {R : ℝ} (hR : 0 < R)
    (inward : ∀ σ : ℝ, σ * σ = 1 → ∀ x, 0 < σ * x → σ * x ≤ R →
      (∀ t ≥ 0, σ * m.flow t x ≤ σ * x) ∧ Tendsto (m.flow · x) atTop (𝓝 0)) :
    AsymptoticallyStable m.flow := by
  have result (x : ℝ) (small : |x| ≤ R) :
      (∀ t ≥ 0, |m.flow t x| ≤ |x|) ∧ Tendsto (m.flow · x) atTop (𝓝 0) := by
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · have H := inward (-1) (by norm_num) x
        (by simpa) (by simpa [abs_of_neg hx] using small)
      refine ⟨fun t ht => ?_,H.2⟩
      have neg : m.flow t x < 0 := by simpa using phase_positive m fixed (σ := -1) (by simpa) t ht
      simpa [abs_of_neg neg,abs_of_neg hx] using H.1 t ht
    · simp [fixed]
    · have H := inward 1 (by norm_num) x
        (by simpa) (by simpa [abs_of_pos hx] using small)
      refine ⟨fun t ht => ?_,H.2⟩
      have pos : 0 < m.flow t x := by simpa using phase_positive m fixed (σ := 1) (by simpa) t ht
      simpa [abs_of_pos pos,abs_of_pos hx] using H.1 t ht
  constructor
  · intro ε hε
    refine ⟨min ε R,lt_min hε hR,fun x hx t ht => ?_⟩
    simp only [dist_zero_right,Real.norm_eq_abs,lt_min_iff] at hx ⊢
    exact ((result x hx.2.le).1 t ht).trans_lt hx.1
  · exact ⟨R,hR,fun x hx => (result x hx.le).2⟩

private theorem outward_unstable {R σ : ℝ} (hR : 0 < R) (unit : σ * σ = 1)
    (escape : ∀ x, 0 < σ * x → σ * x < R → ∃ t ≥ 0, R ≤ σ * m.flow t x) :
    ¬ Chemlib.Dynamics.LaSalle.StableAt m.flow 0 := by
  intro stable
  obtain ⟨δ,hδ,bd⟩ := stable R hR
  let v := (min δ R)/2
  have hv : 0 < v := half_pos (lt_min hδ hR)
  have sm := half_lt_self (lt_min hδ hR)
  have absσ : |σ| = 1 := by rcases mul_self_eq_one_iff.mp unit with h|h <;> simp [h]
  obtain ⟨t,ht,esc⟩ := escape (σ*v) (by simpa [← mul_assoc,unit])
    (by simpa [← mul_assoc,unit] using sm.trans_le (min_le_right δ R))
  have h := bd (σ*v) (by simpa [dist_zero_right,Real.norm_eq_abs,abs_mul,absσ,abs_of_pos hv]
    using (sm.trans_le (min_le_left δ R))) t ht
  have ab := le_abs_self (σ*m.flow t (σ*v))
  simp only [abs_mul,absσ,one_mul] at ab
  exact (esc.trans ab).not_gt (by simpa [dist_zero_right,Real.norm_eq_abs] using h)

end Scalar

/-- On each half-axis the first nonzero monomial has the same sign as
the true velocity throughout a punctured neighborhood. -/
private theorem leading_sign {V : ℝ → ℝ} {c : ℝ} (hc : c ≠ 0) {k : ℕ}
    (approx : (fun x => V x - c * x ^ k) =O[𝓝 0] (fun x : ℝ => x ^ (k + 1))) :
    ∃ R > (0:ℝ), ∀ x, 0 < |x| → |x| ≤ R → |V x-c*x^k| < |c*x^k| := by
  obtain ⟨K,hK,err⟩ := isBigO_iff'.mp approx
  obtain ⟨δ,hδ,bd⟩ := Metric.eventually_nhds_iff.mp err
  refine ⟨min (δ/2) (|c|/(2*K)),lt_min (half_pos hδ) (div_pos (abs_pos.mpr hc) (by positivity)),?_⟩
  intro x hx h
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp h
  have e := bd (y := x)
    (by simpa [dist_zero_right,Real.norm_eq_abs] using h₁.trans_lt (half_lt_self hδ))
  simp only [Real.norm_eq_abs,abs_pow] at e
  have size := (le_div_iff₀ (by positivity : 0 < 2*K)).mp h₂
  rw [abs_mul,abs_pow]
  apply e.trans_lt
  rw [pow_succ,mul_comm (|x|^k),← mul_assoc]
  apply mul_lt_mul_of_pos_right _ (pow_pos hx _)
  nlinarith [mul_pos hx hK]

/-- For each signed half-axis the leading coefficient determines convergence
to zero or finite escape to the boundary of a fixed neighborhood. -/
theorem leadingOrder_halfAxis {V : ℝ → ℝ} (m : Chemlib.Dynamics.LaSalle.FlowModel V)
    {k : ℕ} (hk : 2 ≤ k) {c : ℝ} (hc : c ≠ 0)
    (approx : (fun x => V x - c * x ^ k) =O[𝓝 0] (fun x : ℝ => x ^ (k + 1))) :
    ∃ R > (0:ℝ), ∀ σ : ℝ, σ*σ = 1 →
      (σ*c*σ^k < 0 → ∀ x, 0 < σ*x → σ*x ≤ R →
        (∀ t ≥ 0, σ*m.flow t x ≤ σ*x) ∧ Tendsto (m.flow · x) atTop (𝓝 0)) ∧
      (0 < σ*c*σ^k → ∀ x, 0 < σ*x → σ*x < R → ∃ t ≥ 0, R ≤ σ*m.flow t x) := by
  have fixed := leading_fixed m hk approx
  obtain ⟨R,hR,err⟩ := leading_sign hc approx
  refine ⟨R,hR,fun σ unit => ?_⟩
  have absσ : |σ| = 1 := by rcases mul_self_eq_one_iff.mp unit with h|h <;> simp [h]
  have est (x : ℝ) (hx : 0 < σ*x) (hr : σ*x ≤ R) :
      |σ*V x-(σ*c*σ^k)*(σ*x)^k| < |(σ*c*σ^k)*(σ*x)^k| := by
    have eq : (σ*c*σ^k)*(σ*x)^k = σ*(c*x^k) := by
      rw [mul_pow]; calc
        _ = σ*(c*x^k)*(σ*σ)^k := by ring
        _ = _ := by simp [unit]
    have ax : |x| = σ*x := by simpa [abs_mul,absσ] using abs_of_pos hx
    rw [eq,← mul_sub,abs_mul,abs_mul σ,absσ,one_mul,one_mul]
    exact err x (ax ▸ hx) (ax ▸ hr)
  constructor
  · intro neg
    apply phase_inward m fixed unit
    intro x hx hr
    have v := est x hx hr
    have p := mul_neg_of_neg_of_pos neg (pow_pos hx k)
    rw [abs_of_neg p] at v
    linarith [(abs_lt.mp v).2]
  · intro pos y hy hr₀
    refine phase_escape m unit ?_ hy hr₀
    intro x hx hr
    have v := est x hx hr
    rw [abs_of_pos (mul_pos pos (pow_pos hx k))] at v
    linarith [(abs_lt.mp v).1]

/-- Classification of scalar equilibria by the first nonzero term. -/
theorem leadingOrder_stability {V : ℝ → ℝ} (m : Chemlib.Dynamics.LaSalle.FlowModel V)
    {k : ℕ} (hk : 2 ≤ k) {c : ℝ} (hc : c ≠ 0)
    (approx : (fun x => V x - c * x ^ k) =O[𝓝 0] (fun x : ℝ => x ^ (k + 1))) :
    (Odd k → c < 0 → AsymptoticallyStable m.flow) ∧
    ((0 < c ∨ Even k) → ¬ Chemlib.Dynamics.LaSalle.StableAt m.flow 0) := by
  have fixed := leading_fixed m hk approx
  obtain ⟨R,hR,H⟩ := leadingOrder_halfAxis m hk hc approx
  constructor
  · intro odd neg
    apply inward_stable m fixed hR
    intro σ unit
    apply (H σ unit).1
    rcases mul_self_eq_one_iff.mp unit with rfl | rfl <;> simpa [odd.neg_one_pow] using neg
  · intro out
    rcases lt_or_gt_of_ne hc with neg | pos
    · have even := out.resolve_left neg.not_gt
      exact outward_unstable m hR (σ := -1) (by norm_num)
        ((H _ (by norm_num)).2 (by simpa [even.neg_one_pow] using neg))
    · exact outward_unstable m hR (σ := 1) (by norm_num)
        ((H _ (by norm_num)).2 (by simpa using pos))

/-- A trial graph determines the stability of the full center–stable system
when its reduced velocity has a nonzero leading term. -/
theorem carr_finiteDeterminacy {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [FiniteDimensional ℝ Y] {M : CenterManifoldModel ℝ Y} (r : RateAssumptions M)
    (φ : ℝ → Y) (reg : ContDiff ℝ 1 φ) (φ0 : φ 0 = 0)
    (flat : HasFDerivAt φ (0 : ℝ →L[ℝ] Y) 0) {k : ℕ} (hk : 2 ≤ k)
    {c : ℝ} (hc : c ≠ 0) (defect : graphResidual M φ =O[𝓝 0] (fun x => ‖x‖ ^ (k + 1)))
    (leading : (fun x => (velocity M (x, φ x)).1 - c * x ^ k) =O[𝓝 0] (fun x : ℝ => x ^ (k + 1))) :
    (Odd k → c < 0 → AsymptoticallyStable M.flow) ∧
    ((0 < c ∨ Even k) → ¬ Chemlib.Dynamics.LaSalle.StableAt M.flow 0) := by
  obtain ⟨h,hl,g⟩ := exists_centerGraph M
  have graph := carr_approximation r g hl φ reg φ0 flat (k+1) (by omega) defect
  have shift : (fun x => (velocity M (x,h x)).1-(velocity M (x,φ x)).1)
      =O[𝓝 0] (fun x => h x-φ x) := by
    apply IsBigO.of_bound (r.L : ℝ)
    apply Eventually.of_forall
    intro x
    have H := r.lip.dist_le_mul (x,h x) (x,φ x)
    have e := (le_max_left _ _).trans H
    simpa [velocity,Prod.dist_eq,dist_eq_norm] using e
  have order : (fun x => h x-φ x) =O[𝓝 0] (fun x : ℝ => x^(k+1)) :=
    (show (fun x => h x-φ x) =O[𝓝 0] (fun x : ℝ => ‖x^(k+1)‖) by
      simpa only [norm_pow] using graph).of_norm_right
  have exactField : (fun x => (velocity M (x,h x)).1-c*x^k) =O[𝓝 0] (fun x : ℝ => x^(k+1)) :=
    ((shift.trans order).add leading).congr_left (fun x => by ring)
  let m : Chemlib.Dynamics.LaSalle.FlowModel (fun x => (velocity M (x,h x)).1) :=
    ⟨reducedFlow M g,reducedFlow_solves M g⟩
  have classif := leadingOrder_stability m hk hc exactField
  exact ⟨fun odd neg => (asymptoticallyStable_reduction r g hl).mpr (classif.1 odd neg),
    fun out stable => classif.2 out ((reduction r g hl).1.mp stable)⟩

/-- The polynomial vector field with quadratic coupling in both components. -/
def quadraticField (z : ℝ × ℝ) : ℝ × ℝ := (z.1*z.2,-z.2+z.1^2)

private theorem time_lower {f d : ℝ → ℝ} {T a : ℝ}
    (hd : ∀ t ∈ Icc 0 T, HasDerivAt f (d t) t) (bd : ∀ t ∈ Icc 0 T, a ≤ d t) :
    ∀ t ∈ Icc 0 T, f 0 + a*t ≤ f t := by
  have diff (t : ℝ) (ht : t ∈ Icc 0 T) := (hd t ht).sub ((hasDerivAt_id t).const_mul a)
  have mono : MonotoneOn (fun t => f t-a*t) (Icc 0 T) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc ..)
      (fun t ht => (diff t ht).continuousAt.continuousWithinAt)
      (fun t ht => (diff t (interior_subset ht)).hasDerivWithinAt)
      (fun t ht => by simpa using sub_nonneg.mpr (bd t (interior_subset ht)))
  intro t ht
  have H := mono (left_mem_Icc.mpr (ht.1.trans ht.2)) ht ht.1
  dsimp at H
  linarith

private theorem quadratic_growth {p : ℝ → ℝ × ℝ} {x T : ℝ} (hx : 0 < x)
    (init : p 0 = (x, x ^ 2)) (sol : ∀ t ∈ Icc 0 T, HasDerivAt p (quadraticField (p t)) t) :
    ∀ t ∈ Icc 0 T, x+(x^3/2)*t ≤ (p t).1 := by
  let X := fun t => (p t).1
  let Y := fun t => (p t).2
  have dx (t : ℝ) (ht : t ∈ Icc 0 T) : HasDerivAt X (X t*Y t) t :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt _ (sol t ht)
  have dy (t : ℝ) (ht : t ∈ Icc 0 T) : HasDerivAt Y (-Y t+X t^2) t :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt _ (sol t ht)
  have d (t : ℝ) (ht : t ∈ Icc 0 T) := (Real.hasDerivAt_exp t).mul (dy t ht)
  have pos (t : ℝ) (ht : t ∈ Icc 0 T) : 0 < Y t := by
    have e := time_lower (a := 0) d (fun s _ => by
      nlinarith only [mul_nonneg (Real.exp_pos s).le (sq_nonneg (X s))]) t ht
    simp only [Pi.mul_apply, Real.exp_zero,one_mul,zero_mul,add_zero] at e
    exact pos_of_mul_pos_right ((by simpa [Y,init] using sq_pos_of_pos hx : 0 < Y 0).trans_le e)
      (Real.exp_pos _).le
  have xb (t : ℝ) (ht : t ∈ Icc 0 T) : x ≤ X t := by
    apply neg_le_neg_iff.mp
    apply image_le_of_deriv_right_lt_deriv_boundary
      (HasDerivAt.continuousOn (fun s hs => (dx s hs).neg))
      (fun s hs => (dx s (Ico_subset_Icc_self hs)).neg.hasDerivWithinAt)
      (by simp [X,init] : -(X 0) ≤ -x) (fun s => hasDerivAt_const s (-x)) _ ht
    intro s hs he
    have eq : X s = x := neg_inj.mp he
    exact neg_lt_zero.mpr (mul_pos (eq.symm ▸ hx) (pos s (Ico_subset_Icc_self hs)))
  have yb (t : ℝ) (ht : t ∈ Icc 0 T) : x^2/2 ≤ Y t := by
    apply neg_le_neg_iff.mp
    apply image_le_of_deriv_right_lt_deriv_boundary
      (HasDerivAt.continuousOn (fun s hs => (dy s hs).neg))
      (fun s hs => (dy s (Ico_subset_Icc_self hs)).neg.hasDerivWithinAt)
      (by simp only [init, neg_le_neg_iff, half_le_self_iff, Y]; positivity : -(Y 0) ≤ -(x^2/2))
        (fun s => hasDerivAt_const s (-(x^2/2))) _ ht
    intro s hs he
    have h := xb s (Ico_subset_Icc_self hs)
    have eq : Y s = x^2/2 := neg_inj.mp he
    nlinarith [sq_le_sq' (by linarith : -X s ≤ x) h,sq_pos_of_pos hx]
  intro t ht
  have e := time_lower (a := x^3/2) dx (fun s hs => by
    have H := mul_le_mul (xb s hs) (yb s hs) (by positivity) (hx.le.trans (xb s hs))
    linarith only [H]) t ht
  simpa [X,init] using e

/-- Any original solution defined through this time has left the open ball
by then. The bound uses y ≥ x₀²/2 and x ≥ x₀. -/
theorem quadratic_solution_escape {p : ℝ → ℝ × ℝ} {x ε : ℝ} (hx : 0 < x) (hε : 0 < ε)
    (init : p 0 = (x, x ^ 2))
    (sol : ∀ t ∈ Icc 0 (2 * ε / x ^ 3), HasDerivAt p (quadraticField (p t)) t) :
    ε < ‖p (2*ε/x^3)‖ := by
  have h := quadratic_growth hx init sol _ (right_mem_Icc.mpr (by positivity))
  have e : x^3/2*(2*ε/x^3) = ε := by field_simp [hx.ne']
  rw [e] at h
  exact (by linarith : ε < (p (2*ε/x^3)).1).trans_le
    ((le_abs_self _).trans (norm_fst_le (p (2*ε/x^3))))

private theorem bounded_segment {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [CompleteSpace P] (v : P → P) {K : ℝ≥0} (lip : LipschitzWith K v) (B : ℝ≥0)
    (bound : ∀ x, ‖v x‖ ≤ B) (x : P) {T : ℝ} (hT : 0 < T) :
    ∃ p : ℝ → P, p 0 = x ∧ ∀ t ∈ Ioo (-T) T, HasDerivAt p (v (p t)) t := by
  let τ : Icc (-T) T := ⟨0,by constructor <;> linarith⟩
  have pic : IsPicardLindelof (fun _ => v) τ x (B*T.toNNReal) 0 B K := by
    refine ⟨fun _ _ => lip.lipschitzOnWith,fun _ _ => continuousOn_const,fun _ _ z _ => bound z,?_⟩
    simp [τ,Real.toNNReal_of_nonneg hT.le]
  obtain ⟨p,init,sol⟩ := pic.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  exact ⟨p,init,fun t ht => (sol t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)⟩

/-- From every indicated initial point there exists an original polynomial
solution up to its first exit, where its norm equals the prescribed radius. -/
theorem quadratic_firstExit {x ε : ℝ} (hx : 0 < x) (small : ‖(x, x ^ 2)‖ < ε) :
    ∃ (p : ℝ → ℝ × ℝ) (T : ℝ), 0 < T ∧ p 0 = (x,x^2) ∧
      (∀ t ∈ Icc 0 T, HasDerivAt p (quadraticField (p t)) t) ∧
      (∀ t ∈ Ico 0 T, ‖p t‖ < ε) ∧ ‖p T‖ = ε := by
  have hε := (norm_nonneg _).trans_lt small
  let S := Metric.closedBall (0:ℝ × ℝ) ε
  let clip := fun u : ℝ => max (-ε) (min ε u)
  have clipLip : LipschitzWith 1 clip := (LipschitzWith.id.const_min ε).const_max (-ε)
  let P := fun z : ℝ × ℝ => (clip z.1,clip z.2)
  have lipP : LipschitzWith 1 P := by simpa [P] using
    (clipLip.comp LipschitzWith.prod_fst).prodMk (clipLip.comp LipschitzWith.prod_snd)
  have inS (z : ℝ × ℝ) : P z ∈ S := by
    rw [Metric.mem_closedBall,dist_zero_right]
    have bd (u : ℝ) : |clip u| ≤ ε := abs_le.mpr ⟨le_max_left ..,
      max_le (by linarith) (min_le_left ..)⟩
    exact max_le (bd _) (bd _)
  have agrees (z : ℝ × ℝ) (hz : ‖z‖ ≤ ε) : P z = z := by
    have idc (v : ℝ) (hv : ‖v‖ ≤ ε) : clip v = v :=
      (by simp [clip,min_eq_right (abs_le.mp hv).2,max_eq_right (abs_le.mp hv).1])
    exact Prod.ext (idc _ ((norm_fst_le z).trans hz)) (idc _ ((norm_snd_le z).trans hz))
  have reg : ContDiff ℝ 1 quadraticField := by unfold quadraticField; fun_prop
  obtain ⟨K,lip⟩ := reg.contDiffOn.exists_lipschitzOnWith one_ne_zero (convex_closedBall ..)
    (isCompact_closedBall (0:ℝ × ℝ) ε)
  obtain ⟨b,bd⟩ :=
    (isCompact_closedBall (0:ℝ × ℝ) ε).exists_bound_of_continuousOn reg.continuous.continuousOn
  have vLip : LipschitzWith (K*1) (quadraticField ∘ P) :=
    LipschitzWith.of_dist_le_mul fun a c => (lip.dist_le_mul _ (inS a) _ (inS c)).trans
      (by simpa using mul_le_mul_of_nonneg_left (lipP.dist_le_mul a c) K.val_nonneg)
  let T := 2*ε/x^3
  have hT : 0 < T := by dsimp [T]; positivity
  obtain ⟨p,init,ode⟩ := bounded_segment _ vLip (Real.toNNReal b)
    (fun z => (bd _ (inS z)).trans (Real.le_coe_toNNReal _)) (x,x^2) (T := T+1) (by linarith)
  have der (s : ℝ) (hs : s ∈ Icc 0 T) := ode s (show s ∈ Ioo (-(T+1)) (T+1) from
    ⟨by linarith [hs.1],by linarith [hs.2]⟩)
  have cont := HasDerivAt.continuousOn der
  have reaches : ∃ t ∈ Icc 0 T, ε ≤ ‖p t‖ := by
    by_contra! inside
    have H := quadratic_solution_escape hx hε init (fun t ht => by
      simpa [Function.comp_def,agrees _ (inside t ht).le] using der t ht)
    exact H.not_ge (inside T (right_mem_Icc.mpr hT.le)).le
  obtain ⟨s,hs,larger⟩ := reaches
  have init' : ‖p 0‖ < ε := by rwa [init]
  have crosses (s : ℝ) (hs : s ∈ Icc 0 T) (h : ε ≤ ‖p s‖) :
      ∃ t ∈ Icc 0 s, ‖p t‖ = ε := intermediate_value_Icc hs.1
        (cont.norm.mono (Icc_subset_Icc_right hs.2)) ⟨init'.le,h⟩
  obtain ⟨t,ht,eq⟩ := crosses s hs larger
  obtain ⟨a,ha⟩ :=
    (isCompact_Icc.of_isClosed_subset
      (cont.norm.preimage_isClosed_of_isClosed
        isClosed_Icc isClosed_singleton) inter_subset_left).exists_isLeast
    (show (Icc 0 T ∩ (fun t => ‖p t‖) ⁻¹' {ε}).Nonempty from ⟨t,⟨ht.1,ht.2.trans hs.2⟩,eq⟩)
  obtain ⟨haT,haε⟩ := ha.1
  change ‖p a‖ = ε at haε
  have before (z : ℝ) (hz : z ∈ Ico 0 a) : ‖p z‖ < ε := by
    by_contra! high
    obtain ⟨w,hw,hit⟩ := crosses z ⟨hz.1,hz.2.le.trans haT.2⟩ high
    have aw := ha.2 (show w ∈ Icc 0 T ∩ (fun t => ‖p t‖) ⁻¹' {ε} from
      ⟨⟨hw.1,hw.2.trans (hz.2.le.trans haT.2)⟩,hit⟩)
    linarith [hw.2,hz.2]
  refine ⟨p,a,lt_of_le_of_ne haT.1 (by rintro rfl; linarith),init,fun z hz => ?_,before,haε⟩
  have bd' : ‖p z‖ ≤ ε := (lt_or_eq_of_le hz.2).elim (fun h => (before z ⟨hz.1,h⟩).le)
    (fun h => h ▸ haε.le)
  simpa [Function.comp_def,agrees _ bd'] using der z ⟨hz.1,hz.2.trans haT.2⟩

/-- Finite escape from every prescribed initial neighborhood witnesses
instability at the origin of the original polynomial ODE. -/
theorem quadratic_instability (δ ε : ℝ) (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ (x T : ℝ) (p : ℝ → ℝ × ℝ), 0 < x ∧ x < min ε (1/2) ∧ ‖(x,x^2)‖ < δ ∧
      0 < T ∧ p 0 = (x,x^2) ∧ (∀ t ∈ Icc 0 T, HasDerivAt p (quadraticField (p t)) t) ∧
      (∀ t ∈ Ico 0 T, ‖p t‖ < ε) ∧ ‖p T‖ = ε := by
  let x := min (min δ ε) (1/2) / 2
  have half : (0:ℝ) < 1/2 := by norm_num
  have pos : 0 < x := half_pos (lt_min (lt_min hδ hε) half)
  have sm := lt_min_iff.mp (half_lt_self (lt_min (lt_min hδ hε) half))
  have norm : ‖(x,x^2)‖ = x := by
    change max |x| |x^2| = x
    rw [abs_of_pos pos,abs_of_nonneg (sq_nonneg _),max_eq_left]
    have hhalf : x < 1/2 := sm.2
    have h : x ≤ 1 := by linarith
    nlinarith [mul_nonneg pos.le (sub_nonneg.mpr h)]
  obtain ⟨p,T,hT,init,sol,stay,exit⟩ := quadratic_firstExit pos
    (by rw [norm]; exact (lt_min_iff.mp sm.1).2)
  exact ⟨x,T,p,pos,lt_min (lt_min_iff.mp sm.1).2 sm.2,by rw [norm]; exact (lt_min_iff.mp sm.1).1,
    hT,init,sol,stay,exit⟩

private theorem quadratic_eqOn {p q : ℝ → ℝ × ℝ} {T : ℝ} (init : p 0 = q 0)
    (dp : ∀ t ∈ Icc 0 T, HasDerivAt p (quadraticField (p t)) t)
    (dq : ∀ t ∈ Icc 0 T, HasDerivAt q (quadraticField (q t)) t) : EqOn p q (Icc 0 T) := by
  have cp := HasDerivAt.continuousOn dp
  have cq := HasDerivAt.continuousOn dq
  obtain ⟨a,ha⟩ := isCompact_Icc.exists_bound_of_continuousOn cp
  obtain ⟨b,hb⟩ := isCompact_Icc.exists_bound_of_continuousOn cq
  let ball := Metric.closedBall (0:ℝ × ℝ) (max a b)
  have reg : ContDiff ℝ 1 quadraticField := by unfold quadraticField; fun_prop
  obtain ⟨K,lip⟩ := reg.contDiffOn.exists_lipschitzOnWith one_ne_zero (convex_closedBall ..)
    (isCompact_closedBall (0:ℝ × ℝ) (max a b))
  apply ODE_solution_unique_of_mem_Icc_right (s := fun _ => ball) (v := fun _ => quadraticField)
    (fun _ _ => lip) cp (fun t ht => (dp t (Ico_subset_Icc_self ht)).hasDerivWithinAt) _ cq
    (fun t ht => (dq t (Ico_subset_Icc_self ht)).hasDerivWithinAt) _ init
  · intro t ht
    exact mem_closedBall_zero_iff.mpr ((ha t (Ico_subset_Icc_self ht)).trans (le_max_left ..))
  · intro t ht
    exact mem_closedBall_zero_iff.mpr ((hb t (Ico_subset_Icc_self ht)).trans (le_max_right ..))

/-- Every solution germ from the indicated initial point agrees with the
escaping solution on their common interval, including the first exit time
whenever its domain reaches that time. -/
theorem quadratic_escape_continuation {x ε : ℝ} (hx : 0 < x) (small : ‖(x, x ^ 2)‖ < ε) :
    ∃ (p : ℝ → ℝ × ℝ) (T : ℝ), 0 < T ∧ p 0 = (x,x^2) ∧
      (∀ t ∈ Icc 0 T, HasDerivAt p (quadraticField (p t)) t) ∧
      (∀ t ∈ Ico 0 T, ‖p t‖ < ε) ∧ ‖p T‖ = ε ∧
      ∀ (q : ℝ → ℝ × ℝ) (A : ℝ), q 0 = (x,x^2) →
        (∀ t ∈ Icc 0 A, HasDerivAt q (quadraticField (q t)) t) →
        EqOn q p (Icc 0 (min A T)) := by
  obtain ⟨p,T,hT,init,dp,stay,exit⟩ := quadratic_firstExit hx small
  exact ⟨p,T,hT,init,dp,stay,exit,fun q A start dq => quadratic_eqOn (start.trans init.symm)
    (fun t ht => dq t ⟨ht.1,ht.2.trans (min_le_left ..)⟩)
    (fun t ht => dp t ⟨ht.1,ht.2.trans (min_le_right ..)⟩)⟩

private theorem scalar_interval (v : ℝ → ℝ) (K : ℝ≥0) (lip : LipschitzWith K v)
    (zero : v 0 = 0) (x T : ℝ) (hT : 0 < T) :
    ∃ y : ℝ → ℝ, y 0 = x ∧ ∀ t ∈ Ioo (-T) T, HasDerivAt y (v (y t)) t := by
  let b := ‖x‖ * Real.exp (K * T) + 1
  have hb : 0 < b := by dsimp [b]; positivity
  let p := fun z : ℝ => max (-b) (min b z)
  have plip : LipschitzWith 1 p := (LipschitzWith.id.const_min b).const_max (-b)
  have hp (z : ℝ) : ‖p z‖ ≤ b := abs_le.mpr ⟨le_max_left ..,max_le (by linarith) (min_le_left ..)⟩
  have near (z : ℝ) (hz : ‖z‖ ≤ b) : p z = z := by
    simp [p,min_eq_right (abs_le.mp hz).2,max_eq_right (abs_le.mp hz).1]
  have vn (z : ℝ) : ‖v z‖ ≤ K * ‖z‖ := by simpa [zero] using lip.dist_le_mul z 0
  have pn (z : ℝ) : ‖p z‖ ≤ ‖z‖ := by
    simpa [near 0 (by simpa using hb.le)] using plip.dist_le_mul z 0
  obtain ⟨y,hy,der⟩ := bounded_segment (v ∘ p) (lip.comp plip) ⟨K*b,mul_nonneg K.val_nonneg hb.le⟩
    (fun z => (vn _).trans (mul_le_mul_of_nonneg_left (hp z) K.val_nonneg)) x hT
  refine ⟨y, hy, fun t ht => ?_⟩
  have habs : |t| < T := abs_lt.mpr ht
  have he := symmetric_gronwall (t := t) (K := K) (ε := 0)
    (fun s hs => der s (abs_lt.mp (hs.trans_lt habs)))
    (fun s _ => by simpa using (vn (p (y s))).trans (mul_le_mul_of_nonneg_left (pn _) K.val_nonneg))
  rw [gronwallBound_ε0, show y 0 = x from hy] at he
  have hbound : ‖y t‖ ≤ b := by
    apply he.trans
    calc ‖x‖ * Real.exp (K * |t|) ≤ ‖x‖ * Real.exp (K * T) := by gcongr
         _ ≤ _ := by dsimp [b]; linarith
  simpa [near _ hbound] using der t ht

private theorem scalar_trajectory (v : ℝ → ℝ) (K : ℝ≥0) (lip : LipschitzWith K v)
    (zero : v 0 = 0) (x : ℝ) :
    ∃ y : ℝ → ℝ, y 0 = x ∧ ∀ t, HasDerivAt y (v (y t)) t := by
  have h (r : ℝ) := scalar_interval v K lip zero x (|r| + 1) (by positivity)
  choose y init der using h
  let I (r : ℝ) := Ioo (-(|r| + 1)) (|r| + 1)
  have mem (r : ℝ) : r ∈ I r := abs_lt.mp (by linarith : |r| < |r| + 1)
  have agree (r s t : ℝ) (hr : t ∈ I r) (hs : t ∈ I s) : y r t = y s t := by
    let a := min (|r| + 1) (|s| + 1)
    have pos : 0 < a := lt_min (by positivity) (by positivity)
    have sub₁ : Ioo (-a) a ⊆ I r := Ioo_subset_Ioo (neg_le_neg (min_le_left ..)) (min_le_left ..)
    have sub₂ : Ioo (-a) a ⊆ I s := Ioo_subset_Ioo (neg_le_neg (min_le_right ..)) (min_le_right ..)
    exact ODE_solution_unique_of_mem_Ioo (s := fun _ => univ)
      (fun _ _ => lip.lipschitzOnWith) (show 0 ∈ Ioo (-a) a from ⟨neg_lt_zero.mpr pos, pos⟩)
      (fun z hz => ⟨der r z (sub₁ hz), trivial⟩) (fun z hz => ⟨der s z (sub₂ hz), trivial⟩)
      ((init r).trans (init s).symm) (abs_lt.mp (lt_min (abs_lt.mpr hr) (abs_lt.mpr hs)))
  refine ⟨fun t => y t t, init 0, fun t => ?_⟩
  apply (der t t (mem t)).congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds (mem t)] with z hz
  exact agree z t z (mem z) hz

private theorem scalar_flow (v : ℝ → ℝ) (K : ℝ≥0) (lip : LipschitzWith K v) (zero : v 0 = 0) :
    ∃ Φ : Flow ℝ ℝ, ∀ x t, HasDerivAt (Φ · x) (v (Φ t x)) t := by
  choose y init der using scalar_trajectory v K lip zero
  have law (a b : ℝ) (x : ℝ) : y x (a + b) = y (y x b) a := by
    have he := ODE_solution_unique_univ (s := fun _ => univ) (v := fun _ => v)
      (t₀ := 0) (f := fun s => y x (s + b)) (g := y (y x b))
      (fun _ => lip.lipschitzOnWith)
      (fun t => ⟨by simpa [Function.comp_def] using
        (der x (t + b)).scomp t ((hasDerivAt_id t).add_const b), trivial⟩)
      (fun t => ⟨der _ t, trivial⟩) (by simp [init])
    exact congrFun he a
  have distLE (x z : ℝ) (t : ℝ) :
      dist (y x t) (y z t) ≤ Real.exp (K * |t|) * dist x z := by
    have he := symmetric_gronwall (f := fun t => y x t - y z t) (K := K) (ε := 0)
      (fun s _ => (der x s).sub (der z s))
      (fun s _ => by simpa [dist_eq_norm] using lip.dist_le_mul (y x s) (y z s)) (t := t)
    simpa [dist_eq_norm, init, gronwallBound_ε0, mul_comm] using he
  refine ⟨⟨fun t x => y x t, ?_, law, init⟩, der⟩
  apply continuous_iff_continuousAt.mpr
  rintro ⟨t, x⟩
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  have hc : Continuous (fun z : ℝ × ℝ => Real.exp (K * |z.1|) * dist z.2 x +
      dist (y x z.1) (y x t)) := by
    have cy : Continuous (y x) := continuous_iff_continuousAt.mpr fun s => (der x s).continuousAt
    fun_prop
  change Tendsto (fun z : ℝ × ℝ => dist (y z.2 z.1) (y x t)) (𝓝 (t, x)) (𝓝 0)
  apply squeeze_zero (fun _ => dist_nonneg) (fun z : ℝ × ℝ =>
    (dist_triangle (y z.2 z.1) (y x z.1) (y x t)).trans
      (add_le_add_left (distLE _ _ _) _))
  simpa using hc.continuousAt (x := (t, x)) |>.tendsto


private theorem flat_plus_lipschitz : LipschitzWith 3 (flatVelocity 1) := by
  apply lipschitzWith_of_nnNorm_deriv_le ((flatVelocity_flat 1).1.differentiable (by simp))
  intro x
  have glue : HasDerivAt expNegInvGlue ((x^2)⁻¹^2*expNegInvGlue (x^2)) (x^2) := by
    simpa using! expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul 1 (x^2)
  have q : HasDerivAt (fun y : ℝ => y^2) (2*x) x := by simpa using! (hasDerivAt_id x).pow 2
  have d := glue.comp (h := fun y : ℝ => y^2) x q
  have dv : HasDerivAt (flatVelocity 1)
      (expNegInvGlue (x^2) + x*((x^2)⁻¹^2*expNegInvGlue (x^2)*(2*x))) x := by
    rw [show flatVelocity 1 = id * (expNegInvGlue ∘ (fun y : ℝ => y^2)) from
      funext fun y => by simp [flatVelocity]]
    simpa [Function.comp_def,add_comm,mul_comm,mul_left_comm,mul_assoc] using!
      (hasDerivAt_id x).mul d
  rw [← NNReal.coe_le_coe,coe_nnNorm,dv.deriv]
  rcases eq_or_ne x 0 with rfl | hx
  · norm_num
  let a := (x^2)⁻¹
  have pos : 0 < a := inv_pos.mpr (sq_pos_of_ne_zero hx)
  have e : expNegInvGlue (x^2) = Real.exp (-a) := by
    simp [expNegInvGlue,a,(sq_pos_of_ne_zero hx).not_ge]
  have mul : x*((x^2)⁻¹^2*expNegInvGlue (x^2)*(2*x)) = 2*(a*Real.exp (-a)) := by
    rw [e]; dsimp [a]; field_simp
  have bd : a*Real.exp (-a) ≤ 1 := by
    rw [Real.exp_neg,← div_eq_mul_inv,div_le_one (Real.exp_pos _)]
    linarith [Real.add_one_le_exp a]
  rw [mul,e,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  norm_num
  linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr pos.le)]

/-- The two smooth flat fields have complete flows with identical jets.
The inward flow is asymptotically stable. Every positive outward orbit
is strictly increasing and tends to positive infinity. -/
theorem flatVelocity_counterexample :
    ∃ (minus : Chemlib.Dynamics.LaSalle.FlowModel (flatVelocity (-1)))
      (plus : Chemlib.Dynamics.LaSalle.FlowModel (flatVelocity 1)),
      (∀ n, iteratedDeriv n (flatVelocity (-1)) 0 = iteratedDeriv n (flatVelocity 1) 0) ∧
      AsymptoticallyStable minus.flow ∧ ¬ Chemlib.Dynamics.LaSalle.StableAt plus.flow 0 ∧
      ∀ x > 0, StrictMonoOn (plus.flow · x) (Ici 0) ∧ Tendsto (plus.flow · x) atTop atTop := by
  obtain ⟨Φ,d⟩ := scalar_flow _ 3 flat_plus_lipschitz (by simp [flatVelocity])
  let plus : Chemlib.Dynamics.LaSalle.FlowModel (flatVelocity 1) := ⟨Φ,d⟩
  let minus : Chemlib.Dynamics.LaSalle.FlowModel (flatVelocity (-1)) :=
    ⟨Φ.reverse,fun z t => by
      simpa [Flow.reverse_apply,flatVelocity,Function.comp_def] using!
        (d z (-t)).scomp t (hasDerivAt_neg t)⟩
  have eq0 := ODE_solution_unique_univ (s := fun _ => univ) (v := fun _ => flatVelocity 1)
    (f := fun t => Φ t 0) (g := fun _ => 0) (t₀ := 0) (fun _ => flat_plus_lipschitz.lipschitzOnWith)
    (fun t => ⟨d 0 t,trivial⟩)
      (fun t => ⟨by simpa [flatVelocity] using hasDerivAt_const t (0:ℝ),trivial⟩)
    (Φ.map_zero_apply 0)
  have fixed (t : ℝ) : Φ t 0 = 0 := congrFun eq0 t
  have pos (x : ℝ) (hx : 0 < x) : 0 < flatVelocity 1 x := by
    simpa [flatVelocity] using mul_pos hx (expNegInvGlue.pos_of_pos (sq_pos_of_pos hx))
  refine ⟨minus,plus,fun n => ((flatVelocity_flat _).2 n).trans ((flatVelocity_flat _).2 n).symm,
    inward_stable minus (fun t => fixed (-t)) zero_lt_one ?_,
    outward_unstable plus (σ := 1) zero_lt_one (by norm_num) ?_,?_⟩
  · intro σ unit
    apply phase_inward minus (fun t => fixed (-t)) unit
    intro y hy _
    have ne : y ≠ 0 := by rintro rfl; simp at hy
    have H := mul_pos hy (expNegInvGlue.pos_of_pos (sq_pos_of_ne_zero ne))
    simpa [flatVelocity,← mul_assoc] using neg_lt_zero.mpr H
  · intro x hx hr
    exact phase_escape plus (by norm_num : (1:ℝ)*1 = 1)
      (fun y h _ => by simpa using pos y (by simpa using h)) hx hr
  · intro x hx
    have ht (t : ℝ) (h : 0 ≤ t) : 0 < Φ t x := by
      simpa [plus] using phase_positive plus fixed (σ := 1) (by simpa using hx) t h
    have inc : StrictMonoOn (Φ · x) (Ici 0) := strictMonoOn_of_deriv_pos (convex_Ici 0)
      (HasDerivAt.continuousOn fun t _ => d x t)
        (fun t h => by rw [(d x t).deriv]; exact pos _ (ht t (interior_subset h)))
    refine ⟨inc,tendsto_atTop.mpr (fun b => ?_)⟩
    let R := max x b + 1
    have hr : x < R := (le_max_left x b).trans_lt (lt_add_one _)
    obtain ⟨t,ht,hit⟩ := phase_escape plus (σ := 1) (by norm_num)
      (fun y hy _ => by simpa using pos y (by simpa using hy))
        (by simpa using hx) (by simpa using hr)
    filter_upwards [eventually_ge_atTop t] with s hs
    have reach : R ≤ Φ t x := by simpa [plus] using hit
    exact ((le_max_right x b).trans (le_add_of_nonneg_right zero_le_one)).trans
      (reach.trans (inc.monotoneOn ht (ht.trans hs) hs))

end FormalChem.Dynamics.CenterManifold
