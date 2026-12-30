module

public import FormalChem.Dynamics.CenterManifold.InvariantGraph

/-!
# Planar center manifolds and stability under reduction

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

/-- Lyapunov stability together with attraction of a neighborhood of zero. -/
@[nolint unusedArguments]
def AsymptoticallyStable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (Φ : Flow ℝ V) : Prop := Chemlib.Dynamics.LaSalle.StableAt Φ 0 ∧ LocallyAttracting Φ

/-- Asymptotic stability is equivalent to stability of the same kind on the center graph. -/
theorem asymptoticallyStable_reduction {X Y : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [FiniteDimensional ℝ X] [NormedAddCommGroup Y]
    [InnerProductSpace ℝ Y] {M : CenterManifoldModel X Y} (r : RateAssumptions M)
    {h : X → Y} (g : CenterGraph M h) (hl : LipschitzWith 1 h) :
    AsymptoticallyStable M.flow ↔ AsymptoticallyStable (reducedFlow M g) :=
  and_congr (reduction r g hl).1 (reduction r g hl).2

/-- An original solution segment inside the cutoff ball follows the cutoff
orbit there. Graph membership at its endpoints is equivalent. -/
theorem local_cutoff_pullback {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (o : ODEAssumptions E F)
    {h : E → F} (g : CenterGraph o.model h) (original : E × F → E × F)
    {ρ : ℝ} (_hρ : 0 < ρ) (agree : ∀ z, ‖z‖ ≤ ρ → original z = velocity o.model z)
    {T : ℝ} (p : ℝ → E × F) (cont : ContinuousOn p (Icc 0 T))
    (sol : ∀ t ∈ Ico 0 T, HasDerivWithinAt p (original (p t)) (Ici t) t)
    (inside : ∀ t ∈ Icc 0 T, ‖p t‖ ≤ ρ) :
    ∀ t ∈ Icc 0 T, p t = o.flow t (p 0) ∧ ((p t).2 = h (p t).1 ↔ (p 0).2 = h (p 0).1) := by
  let A := o.center.prodMap o.stable
  have lip := A.lipschitzWith.add o.lip
  have eqn := ODE_solution_unique (v := fun _ => fun z => A z + o.forcing z)
    (fun _ => lip) cont (fun t ht => by
      have v := sol t ht
      rw [agree _ (inside t (Ico_subset_Icc_self ht))] at v
      exact v)
    (HasDerivAt.continuousOn fun t _ => o.ode (p 0) t)
    (fun t _ => (o.ode (p 0) t).hasDerivWithinAt) (o.flow.map_zero_apply _).symm
  intro t ht
  exact ⟨eqn ht, eqn ht ▸ g.invariant t (p 0)⟩

/-- The linear example admits a Lipschitz center graph. -/
theorem linearExample_centerManifold :
    ∃ h : ℝ →ᵇ ℝ, LipschitzWith 1 h ∧ CenterGraph linearExample.model h := by
  obtain ⟨h,g,hl,_⟩ := ode_centerManifold linearExample linearExampleRates
  exact ⟨h,hl,g⟩

section Planar

/-- The smooth flat graph for the planar ODE with velocities `-x²` and `-y`.
Its nonzero branch lies on the positive half-axis. -/
def flatGraph (c x : ℝ) : ℝ := c * expNegInvGlue x

/-- The zero extension on x ≤ 0 supplied by `expNegInvGlue` makes the graph
globally smooth and tangent to the horizontal axis at zero. -/
theorem flatGraph_smooth (c : ℝ) :
    ContDiff ℝ ∞ (flatGraph c) ∧ flatGraph c 0 = 0 ∧ HasDerivAt (flatGraph c) 0 0 := by
  refine ⟨by unfold flatGraph; fun_prop,by simp [flatGraph],?_⟩
  simpa [flatGraph] using!
    ((expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul 1 0).const_mul c)

/-- Pointwise invariance PDE for the smooth flat family, including the junction. -/
theorem flatGraph_equation (c x : ℝ) : deriv (flatGraph c) x * (-x^2) = -flatGraph c x := by
  have d : HasDerivAt (flatGraph c) (c*(x⁻¹^2*expNegInvGlue x)) x := by
    simpa [flatGraph] using! (expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul 1 x).const_mul c
  rw [d.deriv]
  rcases eq_or_ne x 0 with rfl | hx
  · simp [flatGraph]
  · unfold flatGraph
    field_simp

/-- Exact solution through `(x,y)` on its maximal interval `1+t*x > 0`. -/
def planarOrbit (x y t : ℝ) : ℝ × ℝ := (x / (1+t*x), Real.exp (-t)*y)

/-- The explicit planar orbit solves the decoupled system before its pole. -/
theorem planarOrbit_solves (x y t : ℝ) (ht : 0 < 1 + t * x) :
    HasDerivAt (planarOrbit x y) (-((planarOrbit x y t).1)^2,-(planarOrbit x y t).2) t := by
  have dx := (hasDerivAt_const t x).div (((hasDerivAt_id t).mul_const x).const_add 1) ht.ne'
  have dy := ((hasDerivAt_neg t).exp).mul_const y
  apply HasDerivAt.prodMk
  · convert dx using 1
    · rfl
    change -(x / (1+t*x))^2 = _
    simp [sq, div_mul_div_comm, neg_div]
  · simpa [planarOrbit] using dy

/-- Exact invariance in both time directions throughout the solution interval. -/
theorem flatGraph_invariant (c x y t : ℝ) (ht : 0 < 1 + t * x) :
    (planarOrbit x y t).2 = flatGraph c (planarOrbit x y t).1 ↔ y = flatGraph c x := by
  have eqn : flatGraph c (x / (1+t*x)) = Real.exp (-t) * flatGraph c x := by
    rcases le_or_gt x 0 with hx | hx
    · simp [flatGraph,expNegInvGlue.zero_of_nonpos hx,
        expNegInvGlue.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg hx ht.le)]
    · have he : -(x / (1+t*x))⁻¹ = -t + -x⁻¹ := by field_simp; ring
      simp only [flatGraph, expNegInvGlue, ite_eq_right hx.not_ge,
          ite_eq_right (div_pos hx ht).not_ge, he, Real.exp_add]
      ring
  change Real.exp (-t)*y = flatGraph c (x / (1+t*x)) ↔ _
  rw [eqn,mul_right_inj' (Real.exp_pos _).ne']

/-- Graph membership is preserved and reflected throughout the interval
of the rational solution, including for negative time. -/
theorem flatGraph_two_sided_invariant (c x y t : ℝ) (ht : 0 < 1 + t * x) :
    Real.exp (-t)*y = flatGraph c (x/(1+t*x)) ↔ y = flatGraph c x :=
  flatGraph_invariant c x y t ht

/-- Distinct parameters give distinct graph germs at zero. -/
theorem flatGraph_distinct {a b : ℝ} (hab : a ≠ b) :
    ¬ flatGraph a =ᶠ[𝓝 0] flatGraph b := by
  intro h
  obtain ⟨r,hr,he⟩ := Metric.eventually_nhds_iff.mp h
  have hpos : 0 < r/2 := half_pos hr
  have eq := he (y := r/2) (by simpa [abs_of_pos hr] using half_lt_self hr)
  exact hab (mul_right_cancel₀ (expNegInvGlue.pos_of_pos hpos).ne' eq)

/-- On x < 0 the reflected graph is c exp(1/x). It solves
(−x²)h′ = +h for x′ = +x², y′ = −y. For x′ = −x², y′ = −y only the
zero member of this reflected family is invariant, as evaluation at −1 shows. -/
theorem reflected_graph_fails {c : ℝ} (hc : c ≠ 0) :
    deriv (fun x => flatGraph c (-x)) (-1) * (-(-1:ℝ)^2) ≠ -flatGraph c 1 := by
  have d : HasDerivAt (flatGraph c) (flatGraph c 1) 1 := by
    simpa [flatGraph] using! ((expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul 1 1).const_mul c)
  have d' := (by simpa using d : HasDerivAt (flatGraph c) (flatGraph c 1) (-(-1:ℝ))).scomp
    (-1) (hasDerivAt_neg (-1:ℝ))
  have ne : flatGraph c 1 ≠ 0 := mul_ne_zero hc (expNegInvGlue.pos_of_pos zero_lt_one).ne'
  change deriv ((flatGraph c) ∘ fun x : ℝ => -x) (-1) * _ ≠ _
  rw [d'.deriv]
  simp only [smul_eq_mul,neg_one_mul,even_two.neg_pow,one_pow,neg_mul_neg,mul_one]
  exact fun eq => ne (by linarith)

/-- The invariance residual of the trial graph `x²` for `x'=xy, y'=-y+x²`. -/
theorem quadratic_residual :
    (fun x : ℝ => deriv (fun u : ℝ => u^2) x * (x*x^2) - (-x^2+x^2))
      =O[𝓝 0] (fun x => x^4) := by
  have d (x : ℝ) : deriv (fun u : ℝ => u^2) x = 2*x := by simp
  simpa only [d,show (fun x : ℝ => 2*x*(x*x^2)-(-x^2+x^2)) = fun x => 2*x^4 from
    funext fun x => by ring] using (isBigO_refl (fun x : ℝ => x^4) (𝓝 0)).const_mul_left (2:ℝ)

private theorem cubic_instability (Φ : Flow ℝ ℝ) (V : ℝ → ℝ)
    (ode : ∀ x t, HasDerivAt (Φ · x) (V (Φ t x)) t)
    (cubic : (fun x => V x - x ^ 3) =O[𝓝 0] (fun x : ℝ =>
        x ^ 5)) : ¬ Chemlib.Dynamics.LaSalle.StableAt Φ 0 := by
  obtain ⟨K,_hK,err⟩ := isBigO_iff'.mp cubic
  have cont : Continuous (fun x : ℝ => K*x^2) := by fun_prop
  have small := cont.continuousAt (x := 0) |>.eventually_lt_const (by norm_num : K*(0:ℝ)^2 < 1/2)
  have outward : ∀ᶠ x in 𝓝 (0:ℝ), x^4 ≤ 2*x*V x := by
    filter_upwards [err,small] with x hx hsmall
    have he : |x*(V x-x^3)| ≤ x^4/2 := calc
      _ = |x| *|V x-x^3| := abs_mul ..
      _ ≤ |x| *(K*|x|^5) := mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using hx)
          (abs_nonneg x)
      _ = (K*x^2)*x^4 := by rw [show |x| *(K*|x|^5) = K*|x|^6 by
          ring, ← abs_pow, abs_of_nonneg (by positivity : 0 ≤ x^6)]; ring
      _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_right hsmall.le (show 0 ≤ x^4 by positivity)]
    linarith only [abs_le.mp he |>.1]
  obtain ⟨ε,hε,bd⟩ := Metric.eventually_nhds_iff.mp outward
  intro stable
  obtain ⟨δ,hδ,hs⟩ := stable ε hε
  let v := δ/2
  have hv : 0 < v := half_pos hδ
  have near (t : ℝ) (ht : 0 ≤ t) := hs v (by
    rw [dist_zero_right,Real.norm_eq_abs,abs_of_pos hv]
    exact half_lt_self hδ) t ht
  let u (t : ℝ) := Φ t v
  have der (t : ℝ) : HasDerivAt (fun s => u s^2) (2*u t*V (u t)) t := by
    simpa [u] using! (ode v t).pow 2
  have mono : MonotoneOn (fun s => u s^2) (Ici 0) := monotoneOn_of_hasDerivWithinAt_nonneg
      (convex_Ici 0)
    (fun t _ => (der t).continuousAt.continuousWithinAt) (fun t _ => (der t).hasDerivWithinAt)
    (fun t ht => (show 0 ≤ u t^4 by positivity).trans (bd (near t (interior_subset ht))))
  have growth (t : ℝ) (ht : 0 ≤ t) : v^4 ≤ 2*u t*V (u t) := by
    have H := mono (show (0:ℝ) ∈ Ici 0 by simp) ht ht
    have H' : v^2 ≤ u t^2 := by simpa [u] using H
    exact (by nlinarith only [sq_le_sq' (by nlinarith [sq_nonneg v,sq_nonneg (u t)]) H'] :
      v^4 ≤ u t^4).trans (bd (near t ht))
  have dd (t : ℝ) := (der t).sub ((hasDerivAt_id t).const_mul (v^4))
  have linear : MonotoneOn (fun s => u s^2-v^4*s) (Ici 0) := monotoneOn_of_hasDerivWithinAt_nonneg
      (convex_Ici 0)
    (fun t _ => (dd t).continuousAt.continuousWithinAt) (fun t _ => (dd t).hasDerivWithinAt)
    (fun t ht => by simpa using sub_nonneg.mpr (growth t (interior_subset ht)))
  let T := ε^2/v^4
  have posT : 0 ≤ T := by dsimp [T]; positivity
  have endpt := linear (show (0:ℝ) ∈ Ici 0 by simp) posT posT
  have H : |u T| < ε := by simpa [Real.norm_eq_abs,u] using near T posT
  have cancel : v^4*T = ε^2 := by dsimp [T]; field_simp [hv.ne']
  change u 0^2-v^4*0 ≤ u T^2-v^4*T at endpt
  rw [cancel,show u 0 = v from Φ.map_zero_apply v] at endpt
  nlinarith [sq_lt_sq' (abs_lt.mp H).1 (abs_lt.mp H).2,sq_pos_of_pos hv]

/-- For a cutoff agreeing locally with x′ = xy, y′ = −y+x², the center
graph has quartic error about x² and the reduced cubic has quintic error.
Both the reduced and full equilibria are unstable. -/
theorem quadratic_reduction (M : CenterManifoldModel ℝ ℝ) (r : RateAssumptions M)
    (localField : ∀ᶠ z in 𝓝 (0 : ℝ × ℝ), velocity M z = (z.1 * z.2, -z.2 + z.1 ^ 2)) :
    ∃ (h : ℝ →ᵇ ℝ) (g : CenterGraph M h),
      ((fun x => h x-x^2) =O[𝓝 0] (fun x : ℝ => x^4)) ∧
      ((fun x => (velocity M (x,h x)).1-x^3) =O[𝓝 0] (fun x : ℝ => x^5)) ∧
      ¬ Chemlib.Dynamics.LaSalle.StableAt (reducedFlow M g) 0 ∧
          ¬ Chemlib.Dynamics.LaSalle.StableAt M.flow 0 := by
  obtain ⟨h,hl,g⟩ := exists_centerGraph M
  let φ (x : ℝ) := x^2
  have phi0 : φ 0 = 0 := by norm_num [φ]
  have along {f : ℝ → ℝ} (cf : Continuous f) (f0 : f 0 = 0) :
      ∀ᶠ x in 𝓝 0, velocity M (x,f x) = (x*f x,-f x+x^2) := by
    have H := (continuous_id.prodMk cf).continuousAt (x := 0) |>.tendsto
    rw [show (id (0:ℝ),f 0) = 0 by exact Prod.ext rfl f0] at H
    exact H.eventually localField
  have correct := along (f := φ) (by unfold φ; fun_prop) phi0
  have res : graphResidual M φ =O[𝓝 0] (fun x : ℝ => x^4) := quadratic_residual.congr' (by
    filter_upwards [correct] with x hx
    simp [graphResidual,hx,φ,smul_eq_mul,mul_comm]) .rfl
  have flat : HasDerivAt φ 0 0 := by simpa [φ] using! (hasDerivAt_id (0:ℝ)).pow 2
  have order := carr_approximation r g hl φ (by unfold φ; fun_prop) phi0
    (by simpa using flat.hasFDerivAt) 4 (by decide)
        (by simpa only [← norm_pow] using res.norm_right)
  have approx : (fun x => h x-x^2) =O[𝓝 0] (fun x : ℝ => x^4) := by
    exact (show (fun x => h x-x^2) =O[𝓝 0] (fun x : ℝ =>
        ‖x^4‖) by simpa only [norm_pow] using order).of_norm_right
  have cubic := ((isBigO_refl (fun x : ℝ => x) (𝓝 0)).mul approx).congr'
    (g₂ := fun x : ℝ => x^5) (f₂ := fun x => (velocity M (x,h x)).1-x^3) (by
      filter_upwards [along h.continuous g.zero] with x hx
      rw [hx]; dsimp; ring) (Eventually.of_forall fun x => by dsimp; ring)
  have unstable := cubic_instability _ _ (reducedFlow_solves M g) cubic
  exact ⟨h,g,approx,cubic,unstable,fun stable => unstable ((reduction r g hl).1.mp stable)⟩

/-- An explicit polynomial graph for a second, triangular center–stable
system. The normal displacement from this graph satisfies e′ = −e. -/
def polynomialGraph (x : ℝ) := x^2+x^4

/-- Triangular vector field with an invariant polynomial graph. -/
def triangularField (z : ℝ × ℝ) : ℝ × ℝ :=
  (z.1^3,(2*z.1+4*z.1^3)*z.1^3-(z.2-polynomialGraph z.1))

private theorem polynomialGraph_deriv (x : ℝ) :
    HasDerivAt polynomialGraph (2*x+4*x^3) x := by
  simpa [polynomialGraph] using! ((hasDerivAt_id x).pow 2).add ((hasDerivAt_id x).pow 4)

/-- For the triangular field the error of the quadratic trial graph is
exactly x⁴, its residual is −x⁴−4x⁶, and the exact reduced velocity is x³. -/
theorem triangular_approximation (x : ℝ) :
    HasDerivAt polynomialGraph 0 0 ∧ polynomialGraph 0 = 0 ∧
    polynomialGraph x-x^2 = x^4 ∧
    deriv (fun z : ℝ => z^2) x * (triangularField (x,x^2)).1-(triangularField (x,x^2)).2 =
      -x^4-4*x^6 ∧ (triangularField (x,polynomialGraph x)).1 = x^3 := by
  refine ⟨by simpa using polynomialGraph_deriv 0,by norm_num [polynomialGraph],
    by simp [polynomialGraph],?_,rfl⟩
  simp [triangularField,polynomialGraph]
  ring

/-- The exact local flow of the triangular field on 1−2tx² > 0. -/
def triangularOrbit (x y t : ℝ) : ℝ × ℝ :=
  let u := x / Real.sqrt (1-2*t*x^2)
  (u,polynomialGraph u + Real.exp (-t)*(y-polynomialGraph x))

/-- The triangular orbit solves the system and preserves membership in the graph. -/
theorem triangularOrbit_solves (x y t : ℝ) (ht : 0 < 1 - 2 * t * x ^ 2) :
    HasDerivAt (triangularOrbit x y) (triangularField (triangularOrbit x y t)) t ∧
    ((triangularOrbit x y t).2 = polynomialGraph (triangularOrbit x y t).1 ↔
      y = polynomialGraph x) := by
  let u (s : ℝ) := x / Real.sqrt (1-2*s*x^2)
  have d := ((hasDerivAt_const t (1:ℝ)).sub (((hasDerivAt_id t).const_mul 2).mul_const (x^2)))
  have root := (Real.hasDerivAt_sqrt ht.ne').comp t d
  have dx : HasDerivAt u (u t^3) t := by
    convert (hasDerivAt_const t x).div root (Real.sqrt_pos.mpr ht).ne' using 1
    · rfl
    · dsimp [u]; field_simp; ring
  have dy := ((polynomialGraph_deriv (u t)).comp t dx).add
    (((hasDerivAt_neg t).exp).mul_const (y-polynomialGraph x))
  refine ⟨dx.prodMk ?_,?_⟩
  · convert dy using 1
    · rfl
    change (2*u t+4*(u t)^3)*(u t)^3-((polynomialGraph (u t)+Real.exp
        (-t)*(y-polynomialGraph x))-polynomialGraph (u t)) = _
    ring
  · change polynomialGraph (u t) + Real.exp (-t)*(y-polynomialGraph x) = polynomialGraph (u t) ↔ _
    simp [(Real.exp_pos (-t)).ne',sub_eq_zero]

/-- Arbitrarily small initial graph points reach center coordinate 1 in
finite positive time, while remaining in the exact solution interval. -/
theorem triangular_escape (δ : ℝ) (hδ : 0 < δ) :
    ∃ x T : ℝ, 0 < x ∧ ‖(x,polynomialGraph x)‖ < δ ∧ 0 < T ∧
      (∀ s ∈ Icc 0 T, 0 < 1-2*s*x^2) ∧
      triangularOrbit x (polynomialGraph x) 0 = (x,polynomialGraph x) ∧
      (triangularOrbit x (polynomialGraph x) T).1 = 1 := by
  have near : ∀ᶠ x in 𝓝 (0:ℝ), ‖(x,polynomialGraph x)‖ < δ :=
    (show Continuous (fun x : ℝ => ‖(x, polynomialGraph x)‖) by
        unfold polynomialGraph; fun_prop).continuousAt.eventually_lt_const
      (by simpa [polynomialGraph] using hδ)
  have pos : ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < x := self_mem_nhdsWithin
  obtain ⟨x,hx,small,hx1⟩ := (pos.and
    ((near.and (gt_mem_nhds zero_lt_one)).filter_mono nhdsWithin_le_nhds)).exists
  change 0 < x at hx
  let T := (1-x^2)/(2*x^2)
  have sq : x^2 < 1 := by nlinarith [mul_pos hx (sub_pos.mpr hx1)]
  have eqn : 1-2*T*x^2 = x^2 := by dsimp [T]; field_simp [hx.ne']; ring
  refine ⟨x,T,hx,small,div_pos (sub_pos.mpr sq) (by positivity),fun s hs => ?_,?_,?_⟩
  · nlinarith [mul_le_mul_of_nonneg_right hs.2 (sq_nonneg x),sq_pos_of_pos hx]
  · simp [triangularOrbit]
  · change x / Real.sqrt (1-2*T*x^2) = 1
    rw [eqn,Real.sqrt_sq hx.le,div_self hx.ne']

end Planar

end FormalChem.Dynamics.CenterManifold
