module

public import FormalChem.Dynamics.CenterManifold.Model

/-!
# Center graphs, quantitative reduction and the three-block splitting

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

open StableManifold

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

variable (m : DominatedModel E F)

/-- Center and normal velocities. -/
def DominatedModel.velocity (z : E × F) : E × F := (m.center z.1, m.stable z.2) + m.forcing z

private theorem center_deriv (z : E × F) (t : ℝ) :
    HasDerivAt (fun s => (m.flow s z).1) (m.velocity (m.flow t z)).1 t :=
  (ContinuousLinearMap.fst ℝ E F).hasFDerivAt.comp_hasDerivAt t (m.ode z t)

private theorem normal_deriv (z : E × F) (t : ℝ) :
    HasDerivAt (fun s => (m.flow s z).2) (m.velocity (m.flow t z)).2 t :=
  (ContinuousLinearMap.snd ℝ E F).hasFDerivAt.comp_hasDerivAt t (m.ode z t)

private theorem backward_bounded {h : E →ᵇ F} (hl : LipschitzWith 1 h)
    (hi : ∀ x, (m.flow (-1) (x, h x)).2 = h (m.flow (-1) (x, h x)).1) (z : E × F) :
    z.2 = h z.1 ↔ ∃ M : ℝ, ∀ n, ‖((m.flow (-1))^[n] z).2‖ ≤ M := by
  let T := m.flow (-1)
  let e (w : E × F) := dist w.2 (h w.1)
  have eqT (w : E × F) : T w = (m.baseBlock w.1, m.normalBlock w.2) + m.remainder w := by
    rw [show T = _ from m.backward]; rfl
  constructor
  · intro hz
    refine ⟨‖h‖,fun n => ?_⟩
    have mem (n : ℕ) : (T^[n] z).2 = h (T^[n] z).1 := by
      induction n with
      | zero => exact hz
      | succ n ih =>
        rw [iterate_succ_apply']
        convert hi (T^[n] z).1 using 1 <;> rw [← ih]
    exact (mem n ▸ h.norm_coe_le_norm _)
  · rintro ⟨M,hM⟩
    let q : ℝ := (m.u : ℝ) * (1 + 2*m.k)
    have hq : q < 1 := by exact_mod_cast m.gap.normal
    have hq0 : 0 ≤ q := by dsimp [q]; positivity
    have step (w : E × F) (b : ℝ) (he : e w ≤ b) (ht : e (T w) ≤ b) : e w ≤ q*b := by
      let v : E × F := (w.1,h w.1)
      have hv : dist w v = e w := max_eq_right (by simp [v])
      have dg := (m.lip.dist_le_mul w v).trans
        (mul_le_mul_of_nonneg_left (hv.le.trans he) m.k.val_nonneg)
      have dx : dist (T w).1 (T v).1 ≤ m.k*b := by
        simp only [eqT,Prod.fst_add, v,dist_add_left]
        exact (le_max_left _ _).trans dg
      have dy : dist (T w).2 (T v).2 ≤ b + m.k*b := by
        rw [show (T v).2 = h (T v).1 from hi w.1]
        exact (dist_triangle _ (h (T w).1) _).trans
          (add_le_add ht (hl.dist_le_mul _ _ |>.trans (by simpa using dx)))
      have recover (a : E × F) : m.normalBlock.symm ((T a).2 - (m.remainder a).2) = a.2 := by
        simp [eqT]
      change dist w.2 v.2 ≤ _
      rw [← recover w,← recover v]
      apply (m.normalBlock.symm.toContinuousLinearMap.dist_le_opNorm _ _).trans
      apply (mul_le_mul m.normal_bound ((dist_sub_sub_le _ _ _ _).trans
        (add_le_add dy ((le_max_right _ _).trans dg))) dist_nonneg m.u.val_nonneg).trans
      exact le_of_eq (by dsimp [q]; ring)
    have bd (j n : ℕ) : e (T^[n] z) ≤ q^j*(M+‖h‖) := by
      induction j generalizing n with
      | zero =>
        simpa [e] using (dist_le_norm_add_norm ..).trans (add_le_add (hM n) (h.norm_coe_le_norm _))
      | succ j ih =>
        rw [pow_succ',mul_assoc]
        exact step _ _ (ih n) (by simpa [iterate_succ_apply'] using ih (n+1))
    exact dist_le_zero.mp (le_of_tendsto_of_tendsto' tendsto_const_nhds
      (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq).mul_const (M+‖h‖))
      (fun j => bd j 0))

/-- The dominated cutoff system has a nonexpansive graph. Restricting
the ODE to this graph gives the displayed invariance equation. -/
private theorem exists_dominatedGraph [CompleteSpace E] [CompleteSpace F] :
    ∃ h : E →ᵇ F, LipschitzWith 1 h ∧ h 0 = 0 ∧ ContDiff ℝ 1 h ∧
      HasFDerivAt h (0 : E →L[ℝ] F) 0 ∧
      (∀ t z, (m.flow t z).2 = h (m.flow t z).1 ↔ z.2 = h z.1) ∧
      ∀ x, fderiv ℝ h x (m.velocity (x,h x)).1 = (m.velocity (x,h x)).2 := by
  obtain ⟨h,⟨⟨hl,h0⟩,hi⟩,_⟩ := invariantGraph m.baseBlock m.normalBlock m.remainder
    m.base_bound m.normal_bound m.lip m.remainder_zero m.gap
  obtain ⟨hc,hd⟩ := invariantGraph_regular _ _ _ m.base_bound m.normal_bound m.lip
    m.remainder_zero m.gap m.regular m.flat h hl h0 hi
  rw [← m.backward] at hi
  have graph : TangentGraph (m.flow.reverse 1) h :=
    ⟨h0,hc,hd,hi,backward_bounded m hl hi⟩
  let f : (E × F) →ᵇ F := ofNormedAddCommGroup (fun z => -(m.forcing z).2)
    (by fun_prop) ‖m.forcing‖ (fun z => by
        simpa using (norm_snd_le _).trans (m.forcing.norm_coe_le_norm z))
  have inv := tangentGraph_flow_invariant m.flow.reverse h graph (-m.stable) f
    (fun z t => by
      have d := (normal_deriv m z (-t)).scomp t (hasDerivAt_neg t)
      simpa [Flow.reverse_apply, Function.comp_def, f, DominatedModel.velocity,
          neg_add, add_comm] using d)
  have alltime (t : ℝ) (z : E × F) := inv (-t) z
  simp only [Flow.reverse_apply,neg_neg] at alltime
  refine ⟨h,hl,h0,hc,hd,alltime,fun x => ?_⟩
  let z : E × F := (x,h x)
  have eqn : (fun t => h (m.flow t z).1) = fun t => (m.flow t z).2 :=
    funext fun t => ((alltime t z).mpr rfl).symm
  have d := ((hc.differentiable one_ne_zero (m.flow 0 z).1).hasFDerivAt).comp_hasDerivAt 0
    (center_deriv m z 0)
  simp only [Function.comp_def] at d
  rw [eqn] at d
  simpa [z] using d.unique (normal_deriv m z 0)

variable (m : CenterManifoldModel E F)

/-- Existence for a spectrally neutral center and a stable complement. -/
theorem exists_centerGraph [CompleteSpace E] [CompleteSpace F] :
    ∃ h : E →ᵇ F, LipschitzWith 1 h ∧ CenterGraph m h := by
  obtain ⟨h,hl,h0,reg,flat,inv,eqn⟩ := exists_dominatedGraph m.toDominatedModel
  exact ⟨h,hl,h0,reg,flat,inv,eqn⟩

/-- Two tangent graphs have the same value and derivative at zero, with
little-o difference in the base displacement. -/
theorem firstOrder_agreement {h₁ h₂ : E → F} (z₁ : h₁ 0 = 0) (z₂ : h₂ 0 = 0)
    (d₁ : HasFDerivAt h₁ (0 : E →L[ℝ] F) 0) (d₂ : HasFDerivAt h₂ (0 : E →L[ℝ] F) 0) :
    h₁ 0 = h₂ 0 ∧ fderiv ℝ h₁ 0 = fderiv ℝ h₂ 0 ∧
      (fun x => h₁ x - h₂ x) =o[𝓝 0] (fun x => x) := by
  exact ⟨z₁.trans z₂.symm,d₁.fderiv.trans d₂.fderiv.symm,by
    simpa [z₁,z₂] using (d₁.sub d₂).isLittleO⟩

/-- The flow in center coordinates induced by the invariant graph. -/
def reducedFlow {h : E → F} (g : CenterGraph m h) : Flow ℝ E where
  toFun t x := (m.flow t (x,h x)).1
  cont' := continuous_fst.comp (m.flow.cont'.comp (continuous_fst.prodMk
    (continuous_snd.prodMk (g.regular.continuous.comp continuous_snd))))
  map_zero' x := by simp
  map_add' s t x := by
    rw [m.flow.map_add]
    congr 2
    exact Prod.ext rfl ((g.invariant t (x,h x)).mpr rfl)

/-- The center coordinate evolves by the vector field restricted to the graph. -/
theorem reducedFlow_solves {h : E → F} (g : CenterGraph m h) (x : E) (t : ℝ) :
    HasDerivAt (reducedFlow m g · x)
      (velocity m (reducedFlow m g t x,h (reducedFlow m g t x))).1 t := by
  have eqn : m.flow t (x,h x) = (reducedFlow m g t x,h (reducedFlow m g t x)) :=
    Prod.ext rfl ((g.invariant t (x,h x)).mpr rfl)
  rw [← eqn]
  exact center_deriv m.toDominatedModel _ _

section Estimates

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] {M : CenterManifoldModel X Y}

private theorem weighted_mono {f d : ℝ → ℝ} {a : ℝ} (hd : ∀ t, HasDerivAt f (d t) t)
    (bound : ∀ t, 0 ≤ d t + a * f t) : Monotone (fun t => Real.exp (a*t)*f t) := by
  have de (t : ℝ) := (((hasDerivAt_id t).const_mul a).exp).mul (hd t)
  apply monotone_of_deriv_nonneg (fun t => (de t).differentiableAt)
  intro t
  rw [(de t).deriv]
  simp only [id_eq,mul_one]
  nlinarith [mul_nonneg (Real.exp_pos (a*t)).le (bound t)]

private theorem force_distance (r : RateAssumptions M) (z v : X × Y) :
    ‖(M.forcing z).1 - (M.forcing v).1‖ ≤ r.L * dist z v ∧
    ‖(M.forcing z).2 - (M.forcing v).2‖ ≤ r.L * dist z v := by
  simpa only [← dist_eq_norm] using
    And.intro ((le_max_left _ _).trans (r.lip.dist_le_mul z v))
      ((le_max_right _ _).trans (r.lip.dist_le_mul z v))

/-- Defect in the infinitesimal invariance equation of a trial graph. -/
def graphResidual (M : CenterManifoldModel X Y) (φ : X → Y) (x : X) : Y :=
  fderiv ℝ φ x (velocity M (x,φ x)).1 - (velocity M (x,φ x)).2

private theorem defect_energy (r : RateAssumptions M) (φ : X → Y) (z : X × Y)
    (op : ‖fderiv ℝ φ z.1‖ ≤ 1) :
    ⟪z.2-φ z.1,(velocity M z).2 - fderiv ℝ φ z.1 (velocity M z).1⟫ ≤
      -(r.α-2*r.L)*‖z.2-φ z.1‖^2 + ‖z.2-φ z.1‖*‖graphResidual M φ z.1‖ := by
  let v : X × Y := (z.1,φ z.1)
  let e := z.2-φ z.1
  let D := fderiv ℝ φ z.1
  have distv : dist z v = ‖e‖ := by change max (dist z.1 z.1) _ = _; simp [e,v,dist_eq_norm]
  have df := force_distance r z v
  rw [distv] at df
  let d := (M.forcing z).2 - (M.forcing v).2 - D ((M.forcing z).1 - (M.forcing v).1)
  have nd : ‖d‖ ≤ 2*r.L*‖e‖ := by
    apply (norm_sub_le ..).trans
    have dh := (D.le_opNorm ((M.forcing z).1 - (M.forcing v).1)).trans
      (mul_le_of_le_one_left (norm_nonneg _) op)
    linarith only [dh.trans df.1,df.2]
  have eqn : (velocity M z).2 - D (velocity M z).1 = M.stable e + d - graphResidual M φ z.1 := by
    dsimp [velocity,e,d,graphResidual,v,D]
    simp only [map_sub,map_add]
    abel
  change ⟪e,(velocity M z).2 - D (velocity M z).1⟫ ≤ _
  rw [eqn,inner_sub_right,inner_add_right]
  have hd := (real_inner_le_norm e d).trans (mul_le_mul_of_nonneg_left nd (norm_nonneg _))
  have hr := neg_le_of_abs_le (abs_real_inner_le_norm e (graphResidual M φ z.1))
  change _ ≤ -(r.α-2*r.L)*‖e‖^2 + ‖e‖*‖graphResidual M φ z.1‖
  linarith only [r.dissipative e,hd,hr]

private theorem normal_energy (r : RateAssumptions M) {h : X → Y}
    (g : CenterGraph M h) (hl : LipschitzWith 1 h) (z : X × Y) :
    ⟪z.2-h z.1,(velocity M z).2 - fderiv ℝ h z.1 (velocity M z).1⟫ ≤
      -(r.α-2*r.L)*‖z.2-h z.1‖^2 := by
  simpa [graphResidual,g.equation] using defect_energy r h z
    (by simpa using norm_fderiv_le_of_lipschitz ℝ hl (x₀ := z.1))

/-- All forward orbits approach the graph in the normal coordinate at rate α−2L. -/
theorem exponential_attraction (r : RateAssumptions M) {h : X → Y}
    (g : CenterGraph M h) (hl : LipschitzWith 1 h) (z : X × Y) (t : ℝ) (ht : 0 ≤ t) :
    ‖(M.flow t z).2 - h (M.flow t z).1‖ ≤ Real.exp (-(r.α-2*r.L)*t)*‖z.2-h z.1‖ := by
  let a := r.α-2*r.L
  let e (t : ℝ) := (M.flow t z).2 - h (M.flow t z).1
  let d (t : ℝ) := (velocity M (M.flow t z)).2 -
    fderiv ℝ h (M.flow t z).1 (velocity M (M.flow t z)).1
  have de (s : ℝ) : HasDerivAt e (d s) s := (normal_deriv M z s).sub
    (((g.regular.differentiable one_ne_zero _).hasFDerivAt).comp_hasDerivAt s (center_deriv M z s))
  have mono := weighted_mono (a := 2*a) (fun s => (de s).norm_sq.neg) (fun s => by
    have bd := normal_energy r g hl (M.flow s z)
    change 0 ≤ -(2*⟪e s,d s⟫)+2*a*(-‖e s‖^2)
    change ⟪e s,d s⟫ ≤ -a*‖e s‖^2 at bd
    linarith)
  have b := mono ht
  change Real.exp (2*a*0)*(-‖e 0‖^2) ≤ Real.exp (2*a*t)*(-‖e t‖^2) at b
  have pos := Real.exp_pos (-a*t)
  have cancel : Real.exp (2*a*t)*Real.exp (-a*t)^2 = 1 := by
    rw [sq,← Real.exp_add,← Real.exp_add,show 2*a*t+(-a*t+-a*t) = 0 by ring,Real.exp_zero]
  have bound := mul_le_mul_of_nonneg_right b (sq_nonneg (Real.exp (-a*t)))
  simp only [mul_zero,Real.exp_zero,one_mul] at bound
  have he : ‖e t‖ ≤ Real.exp (-a*t)*‖e 0‖ := by
    have cancel' := congrArg (fun b : ℝ => b*‖e t‖^2) cancel
    change Real.exp (2*a*t)*Real.exp (-a*t)^2*‖e t‖^2 = 1*‖e t‖^2 at cancel'
    nlinarith [mul_nonneg pos.le (norm_nonneg (e 0)),norm_nonneg (e t)]
  simpa [e,a] using he

private theorem center_energy (r : RateAssumptions M) {h : X → Y}
    (hl : LipschitzWith 1 h) (z : X × Y) (a : X) :
    -(r.L : ℝ)*‖z.1-a‖*(‖z.1-a‖+‖z.2-h z.1‖) ≤
      ⟪z.1-a,(velocity M z).1-(velocity M (a,h a)).1⟫ := by
  have dy : dist z.2 (h a) ≤ ‖z.1-a‖+‖z.2-h z.1‖ := by
    have lip : dist (h z.1) (h a) ≤ dist z.1 a := by simpa using hl.dist_le_mul z.1 a
    have H := (dist_triangle z.2 (h z.1) (h a)).trans (add_le_add_right lip (dist z.2 (h z.1)))
    simpa only [dist_eq_norm,add_comm] using H
  have bd : dist z (a,h a) ≤ ‖z.1-a‖+‖z.2-h z.1‖ :=
    max_le (by rw [dist_eq_norm]; exact le_add_of_nonneg_right (norm_nonneg _)) dy
  have df := (force_distance r z (a,h a)).1.trans (mul_le_mul_of_nonneg_left bd r.L.val_nonneg)
  have H := neg_le_of_abs_le ((abs_real_inner_le_norm (z.1-a) _).trans
    (mul_le_mul_of_nonneg_left df (norm_nonneg _)))
  change _ ≤ ⟪_,(M.center z.1 + _) - (M.center a + _)⟫
  rw [add_sub_add_comm,← map_sub,inner_add_right,r.neutral,zero_add]
  linarith only [H]

private theorem terminal_tracking (r : RateAssumptions M) {h : X → Y} (g : CenterGraph M h)
    (hl : LipschitzWith 1 h) (z : X × Y) (a : X) {s T : ℝ} (hs : s ≤ T)
    (endpt : (M.flow T z).1 = reducedFlow M g T a) :
    ‖(M.flow s z).1 - reducedFlow M g s a‖ ≤ ‖(M.flow s z).2-h (M.flow s z).1‖ := by
  let w (t : ℝ) := M.flow t z
  let v (t : ℝ) := reducedFlow M g t a
  let b (t : ℝ) := (w t).1-v t
  let e (t : ℝ) := (w t).2-h (w t).1
  let db (t : ℝ) := (velocity M (w t)).1 - (velocity M (v t,h (v t))).1
  let de (t : ℝ) := (velocity M (w t)).2 - fderiv ℝ h (w t).1 (velocity M (w t)).1
  have hb (t : ℝ) : HasDerivAt b (db t) t :=
    (center_deriv M z t).sub (reducedFlow_solves M g a t)
  have he (t : ℝ) : HasDerivAt e (de t) t := (normal_deriv M z t).sub
    (((g.regular.differentiable one_ne_zero _).hasFDerivAt).comp_hasDerivAt t (center_deriv M z t))
  have bound (t : ℝ) : 0 ≤ (2*⟪b t,db t⟫ - 2*⟪e t,de t⟫) +
      (3*(r.L : ℝ))*(‖b t‖^2-‖e t‖^2) := by
    have cb := center_energy r hl (w t) (v t)
    have eb := normal_energy r g hl (w t)
    change -(r.L : ℝ)*‖b t‖*(‖b t‖+‖e t‖) ≤ ⟪b t,db t⟫ at cb
    change ⟪e t,de t⟫ ≤ -(r.α-2*r.L)*‖e t‖^2 at eb
    have gap : 0 ≤ (r.α-4*(r.L : ℝ))*‖e t‖^2 :=
      mul_nonneg (sub_nonneg.mpr r.small.le) (sq_nonneg _)
    have sqb : 0 ≤ (r.L : ℝ)*(‖b t‖-‖e t‖)^2 := mul_nonneg r.L.val_nonneg (sq_nonneg _)
    linarith only [cb,eb,sqb,gap]
  have H := weighted_mono (fun t => (hb t).norm_sq.sub (he t).norm_sq) bound hs
  change Real.exp _*(‖b s‖^2-‖e s‖^2) ≤ Real.exp _*(‖b T‖^2-‖e T‖^2) at H
  have bz : b T = 0 := sub_eq_zero.mpr endpt
  have nonpos : ‖b s‖^2-‖e s‖^2 ≤ 0 := nonpos_of_mul_nonpos_right
    (H.trans (by
      rw [bz,norm_zero]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by
          nlinarith [sq_nonneg ‖e T‖]))) (Real.exp_pos _)
  change ‖b s‖ ≤ ‖e s‖
  nlinarith [norm_nonneg (b s),norm_nonneg (e s)]

/-- A single reduced orbit tracks the center coordinate at every forward time.
The initial point of this orbit lies within the initial normal error. -/
theorem tracking [FiniteDimensional ℝ X] (r : RateAssumptions M) {h : X → Y}
    (g : CenterGraph M h) (hl : LipschitzWith 1 h) (z : X × Y) :
    ∃ a : X, ∀ t ≥ (0:ℝ), ‖(M.flow t z).1-reducedFlow M g t a‖ ≤
      ‖(M.flow t z).2-h (M.flow t z).1‖ := by
  let R := reducedFlow M g
  let a (n : ℕ) := R (-(n:ℝ)) (M.flow n z).1
  have finite (n : ℕ) {t : ℝ} (ht : t ≤ n) := terminal_tracking r g hl z (a n) ht
    (by simp [a,R,← Flow.map_add])
  have bd (n : ℕ) : a n ∈ Metric.closedBall z.1 ‖z.2-h z.1‖ := by
    simpa [Metric.mem_closedBall,dist_eq_norm,norm_sub_rev] using finite n (Nat.cast_nonneg n)
  obtain ⟨x,_,σ,hs,hx⟩ := (isCompact_closedBall _ _).tendsto_subseq bd
  refine ⟨x,fun t _ => ?_⟩
  have lim : Tendsto (fun j => ‖(M.flow t z).1 - R t (a (σ j))‖) atTop
      (𝓝 ‖(M.flow t z).1-R t x‖) :=
    (tendsto_const_nhds.sub ((R.continuous_toFun t).continuousAt.tendsto.comp hx)).norm
  exact le_of_tendsto lim (((tendsto_natCast_atTop_atTop.comp hs.tendsto_atTop).eventually
    (eventually_ge_atTop t)).mono fun j hj => finite (σ j) hj)

omit [InnerProductSpace ℝ X] [InnerProductSpace ℝ Y] in
private theorem graph_norm {h : X → Y} (hl : LipschitzWith 1 h) (hz : h 0 = 0) (x : X) :
    ‖h x‖ ≤ ‖x‖ := by simpa [hz] using hl.dist_le_mul x 0

private theorem comparison [FiniteDimensional ℝ X] (r : RateAssumptions M) {h : X → Y}
    (g : CenterGraph M h) (hl : LipschitzWith 1 h) (z : X × Y) :
    ∃ a : X, ‖a‖ ≤ 3*‖z‖ ∧ ∀ t ≥ (0:ℝ), ‖M.flow t z‖ ≤
      ‖reducedFlow M g t a‖ + Real.exp (-(r.α-2*r.L)*t)*(4*‖z‖) := by
  obtain ⟨a,ht⟩ := tracking r g hl z
  have ie : ‖z.2-h z.1‖ ≤ 2*‖z‖ := (norm_sub_le ..).trans
    (by linarith [norm_snd_le z,(graph_norm hl g.zero z.1).trans (norm_fst_le z)])
  have init := ht 0 le_rfl
  simp only [Flow.map_zero_apply] at init
  refine ⟨a,?_,fun t t0 => ?_⟩
  · have := norm_sub_le z.1 (z.1-a)
    rw [sub_sub_cancel] at this
    linarith [norm_fst_le z]
  · let w := M.flow t z
    let x := reducedFlow M g t a
    let B := Real.exp (-(r.α-2*r.L)*t)
    have err : ‖w.2-h w.1‖ ≤ B*(2*‖z‖) := (exponential_attraction r g hl z t t0).trans
      (mul_le_mul_of_nonneg_left ie (Real.exp_pos _).le)
    have dx : ‖w.1‖ ≤ ‖x‖ + ‖w.2-h w.1‖ := by
      have H := norm_add_le (w.1-x) x
      rw [sub_add_cancel] at H
      linarith [ht t t0]
    have dy := norm_add_le (w.2-h w.1) (h w.1)
    rw [sub_add_cancel] at dy
    change max ‖w.1‖ ‖w.2‖ ≤ ‖x‖ + B*(4*‖z‖)
    exact max_le (by linarith [norm_nonneg (w.2-h w.1)])
      (by linarith [graph_norm hl g.zero w.1])

/-- A neighborhood of the origin lies in the domain of attraction. -/
def LocallyAttracting {V : Type*} [NormedAddCommGroup V] (Φ : Flow ℝ V) : Prop :=
  ∃ δ > (0:ℝ), ∀ z, ‖z‖ < δ → Tendsto (Φ · z) atTop (𝓝 0)

/-- Lyapunov stability and local attraction are each equivalent for the
full and reduced equilibria. The stability equivalence also gives instability
by negation, and the conjunction gives asymptotic stability. -/
theorem reduction [FiniteDimensional ℝ X] (r : RateAssumptions M) {h : X → Y}
    (g : CenterGraph M h) (hl : LipschitzWith 1 h) :
    (Chemlib.Dynamics.LaSalle.StableAt M.flow 0 ↔ Chemlib.Dynamics.LaSalle.StableAt
        (reducedFlow M g) 0) ∧
    (LocallyAttracting M.flow ↔ LocallyAttracting (reducedFlow M g)) := by
  let _R := reducedFlow M g
  have graph_bd (x : X) : ‖(x,h x)‖ = ‖x‖ := max_eq_left (graph_norm hl g.zero x)
  have gap : 0 < r.α-2*(r.L : ℝ) := by
    linarith only [r.small, show 0 ≤ (r.L : ℝ) from r.L.val_nonneg]
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
  · intro H ε hε
    obtain ⟨δ,hδ,bd⟩ := H ε hε
    refine ⟨δ,hδ,fun x hx t ht => ?_⟩
    simp only [dist_zero_right] at *
    exact (norm_fst_le _).trans_lt (bd (x,h x) (by rwa [graph_bd]) t ht)
  · intro H ε hε
    obtain ⟨δ,hδ,bd⟩ := H (ε/2) (half_pos hε)
    refine ⟨min (δ/3) (ε/8),lt_min (by positivity) (by positivity),fun z hz t ht => ?_⟩
    simp only [dist_zero_right] at *
    obtain ⟨a,ha,cmp⟩ := comparison r g hl z
    have small := lt_min_iff.mp hz
    have red := bd a (by linarith [small.1]) t ht
    have b : Real.exp (-(r.α-2*r.L)*t) ≤ 1 := Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr gap.le) ht)
    linarith [cmp t ht,mul_le_mul_of_nonneg_right b (show 0 ≤ 4*‖z‖ by positivity),small.2]
  · rintro ⟨δ,hδ,H⟩
    exact ⟨δ,hδ,fun x hx => (continuous_fst.tendsto (0 : X × Y)).comp
      (H (x,h x) (by rwa [graph_bd]))⟩
  · rintro ⟨δ,hδ,H⟩
    refine ⟨δ/3,by positivity,fun z hz => ?_⟩
    obtain ⟨a,ha,cmp⟩ := comparison r g hl z
    have red := (H a (by linarith)).norm
    have ex := Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop gap)
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall fun t => norm_nonneg (M.flow t z))
      ((eventually_ge_atTop 0).mono (fun t ht => cmp t ht))
    simpa only [Function.comp_def, neg_mul, id_eq, norm_zero, zero_mul,
        add_zero] using red.add (ex.mul_const (4*‖z‖))

/-- Carr's approximation estimate. A C¹ trial graph with vanishing first
jet and invariance defect of order p differs from the center graph by
order p. Only the germ of the defect enters the estimate. -/
theorem carr_approximation [FiniteDimensional ℝ X] (r : RateAssumptions M) {h : X → Y}
    (g : CenterGraph M h) (hl : LipschitzWith 1 h) (φ : X → Y) (reg : ContDiff ℝ 1 φ)
    (φ0 : φ 0 = 0) (flat : HasFDerivAt φ (0 : X →L[ℝ] Y) 0) (p : ℕ) (hp : 2 ≤ p)
    (res : graphResidual M φ =O[𝓝 0] (fun x => ‖x‖ ^ p)) :
    (fun x => h x-φ x) =O[𝓝 0] (fun x => ‖x‖^p) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show p ≠ 0 by omega)
  let a := r.α-2*(r.L : ℝ)
  have ha : 0 < a := by dsimp [a]; linarith only [r.small,show 0 ≤ (r.L : ℝ) from r.L.val_nonneg]
  let β := a/(2*((n:ℝ)+1))
  have hβ : 0 < β := by dsimp [β]; positivity
  have rate : ((n:ℝ)+1)*β = a/2 := by dsimp [β]; field_simp
  obtain ⟨K,hK,hr⟩ := isBigO_iff'.mp res
  let e (x : X) := h x-φ x
  let V (x : X) := (velocity M (x,h x)).1
  have cn : Continuous (fun x => ‖e x‖) := (g.regular.continuous.sub reg.continuous).norm
  have cf : ContinuousAt (fun x => ‖fderiv ℝ φ x‖) 0 :=
    (reg.continuous_fderiv one_ne_zero).norm.continuousAt
  have op := cf.eventually_lt_const (show ‖fderiv ℝ φ 0‖ < 1 by simp [flat.fderiv])
  have little : M.forcing =o[𝓝 0] (fun z => z) := by
    simpa [M.forcing_zero] using M.forcing_flat.isLittleO
  have lift : Tendsto (fun x => (x,h x)) (𝓝 0) (𝓝 0) := by
    change Tendsto _ _ (𝓝 ((0:X),(0:Y)))
    simpa [g.zero] using (tendsto_id (x := 𝓝 (0:X))).prodMk_nhds
        g.regular.continuous.continuousAt.tendsto
  have loc := (op.and hr).and (lift.eventually (isLittleO_iff.mp little hβ))
  obtain ⟨δ,hδ,bd⟩ := Metric.eventually_nhds_iff.mp loc
  let R := δ/2
  have hR : 0 < R := half_pos hδ
  let S := Metric.closedBall (0:X) R
  have compact : IsCompact S := isCompact_closedBall _ _
  have ne : S.Nonempty := ⟨0,Metric.mem_closedBall_self hR.le⟩
  obtain ⟨y,_,ymax⟩ := compact.exists_isMaxOn ne cn.continuousOn
  let C := max (‖e y‖/R^(n+1)) (2*K/a) + 1
  have _Cpos : 0 < C := by
    exact add_pos_of_nonneg_of_pos ((div_nonneg (norm_nonneg _) (pow_nonneg hR.le _)).trans
      (le_max_left _ _)) zero_lt_one
  have edge : ‖e y‖ ≤ C*R^(n+1) := (div_le_iff₀ (pow_pos hR _)).mp
    ((le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one))
  have absorb : K ≤ a/2*C := by
    have H : 2*K/a ≤ C := (le_max_right _ _).trans (le_add_of_nonneg_right zero_le_one)
    linarith only [(div_le_iff₀ ha).mp H]
  let W (x : X) := ‖e x‖^2 - C^2*(‖x‖^2)^(n+1)
  have cw : Continuous W := by
    unfold W
    fun_prop
  obtain ⟨x,hx,hmax⟩ := compact.exists_isMaxOn ne cw.continuousOn
  have weight (z : X) : C^2*(‖z‖^2)^(n+1) = (C*‖z‖^(n+1))^2 := by ring
  have max_nonpos : W x ≤ 0 := by
    by_contra! positive
    by_cases zero : x = 0
    · simp [zero,W,e,g.zero,φ0] at positive
    have exceeds : C*‖x‖^(n+1) < ‖e x‖ := by
      change 0 < ‖e x‖^2-_ at positive
      rw [weight] at positive
      nlinarith [norm_nonneg (e x),show 0 ≤ C*‖x‖^(n+1) by positivity]
    have hxR : ‖x‖ ≤ R := mem_closedBall_zero_iff.mp hx
    have interior : ‖x‖ < R := lt_of_le_of_ne hxR (by
      intro eqn
      exact (not_lt_of_ge ((ymax hx).trans edge)) (eqn ▸ exceeds))
    have data := bd (y := x) (show dist x 0 < δ by
        rw [dist_zero_right]; exact interior.trans (half_lt_self hδ))
    have smallF : ‖M.forcing (x,h x)‖ ≤ β*‖x‖ := by
      simpa only [Prod.norm_def,max_eq_left (graph_norm hl g.zero x)] using data.2
    have radial : -β*‖x‖^2 ≤ ⟪x,V x⟫ := by
      change _ ≤ ⟪x,M.center x + _⟫
      rw [inner_add_right,r.neutral,zero_add]
      have H := neg_le_of_abs_le ((abs_real_inner_le_norm x (M.forcing (x,h x)).1).trans
        (mul_le_mul_of_nonneg_left ((norm_fst_le _).trans smallF) (norm_nonneg _)))
      linarith only [H]
    let d := (velocity M (x,h x)).2 - fderiv ℝ φ x (V x)
    have energy := defect_energy r φ (x,h x) data.1.1.le
    change ⟪e x,d⟫ ≤ -a*‖e x‖^2 + ‖e x‖*‖graphResidual M φ x‖ at energy
    have residual : ‖graphResidual M φ x‖ ≤ K*‖x‖^(n+1) := by simpa using data.1.2
    have epos : 0 < ‖e x‖ := (show 0 ≤ C*‖x‖^(n+1) by positivity).trans_lt exceeds
    have force : ‖graphResidual M φ x‖ < a/2*‖e x‖ := calc
      _ ≤ K*‖x‖^(n+1) := residual
      _ ≤ (a/2*C)*‖x‖^(n+1) := mul_le_mul_of_nonneg_right absorb (by positivity)
      _ < a/2*‖e x‖ := by rw [mul_assoc]; exact mul_lt_mul_of_pos_left exceeds (half_pos ha)
    have upper : ⟪e x,d⟫ < -(a/2)*‖e x‖^2 := by
      linarith only [energy,mul_lt_mul_of_pos_left force epos]
    let path (t : ℝ) := x+t • V x
    have path0 : path 0 = x := by simp [path]
    have dp : HasDerivAt path (V x) 0 := by
      simpa [path] using ((hasDerivAt_id (0:ℝ)).smul_const (V x)).const_add x
    have de : HasDerivAt (e ∘ path) d 0 := by
      have H := (((g.regular.differentiable one_ne_zero (path 0)).hasFDerivAt).sub
        ((reg.differentiable one_ne_zero _).hasFDerivAt)).comp_hasDerivAt 0 dp
      simpa [e,d,sub_apply,path0,V,g.equation,Function.comp_def] using H
    have dw := de.norm_sq.sub (((dp.norm_sq.pow (n+1)).const_mul (C^2)))
    have maximum : IsLocalMax (W ∘ path) 0 := by
      apply IsLocalMax.comp_continuous _ dp.continuousAt
      rw [path0]
      exact hmax.isLocalMax (Metric.closedBall_mem_nhds_of_mem (mem_ball_zero_iff.mpr interior))
    have eqn := maximum.hasDerivAt_eq_zero dw
    change 2*⟪e (path 0),d⟫ - C^2*((↑(n+1) : ℝ)*(‖path 0‖^2)^((n+1)-1)*(2*⟪path 0,V x⟫)) = 0 at eqn
    simp only [path0,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one] at eqn
    have lower := mul_le_mul_of_nonneg_left radial
      (show 0 ≤ C^2*((n:ℝ)+1)*(‖x‖^2)^n by positivity)
    have idw : C^2*((n:ℝ)+1)*(‖x‖^2)^n*(-β*‖x‖^2) = -(a/2)*(C*‖x‖^(n+1))^2 := by
      rw [← rate,pow_succ]; ring
    rw [idw] at lower
    have lt := mul_lt_mul_of_pos_left (sq_lt_sq' (by
        linarith only [epos, show 0 ≤ C*‖x‖^(n+1) by positivity]) exceeds)
      (half_pos ha)
    linarith only [lower,eqn,lt,upper]
  apply IsBigO.of_bound C
  filter_upwards [Metric.closedBall_mem_nhds (0:X) hR] with z hz
  have le := (hmax hz).trans max_nonpos
  change ‖e z‖^2 - C^2*(‖z‖^2)^(n+1) ≤ 0 at le
  rw [weight] at le
  have res' : ‖e z‖ ≤ C*‖z‖^(n+1) := by
    nlinarith [norm_nonneg (e z),show 0 ≤ C*‖z‖^(n+1) by positivity]
  simpa [e] using res'

/-- Center manifold and reduction directly for the cutoff ODE. The same
graph satisfies the invariance PDE, the forward normal error estimate and
both stability equivalences. -/
theorem ode_centerManifold [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]
    (o : ODEAssumptions X Y) (r : RateAssumptions o.model) :
    ∃ (h : X →ᵇ Y) (g : CenterGraph o.model h), LipschitzWith 1 h ∧
      (∀ z t, 0 ≤ t → ‖(o.flow t z).2 - h (o.flow t z).1‖ ≤
        Real.exp (-(r.α-2*r.L)*t)*‖z.2-h z.1‖) ∧
      (Chemlib.Dynamics.LaSalle.StableAt o.flow 0 ↔ Chemlib.Dynamics.LaSalle.StableAt
          (reducedFlow o.model g) 0) ∧
      (LocallyAttracting o.flow ↔ LocallyAttracting (reducedFlow o.model g)) := by
  obtain ⟨h,hl,g⟩ := exists_centerGraph o.model
  exact ⟨h,g,hl,exponential_attraction r g hl,reduction r g hl⟩

end Estimates

section Intersection

variable {E S U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup S] [NormedSpace ℝ S] [CompleteSpace S]
    [NormedAddCommGroup U] [NormedSpace ℝ U] [CompleteSpace U]

local notation "P" => E × S × U

/-- Transverse intersection of two graphs tangent to the center–unstable
and center–stable planes. Subtracting their graph heights gives a chart
whose derivative at zero is the identity. -/
private theorem graph_intersection {a : E × U → S} {b : E × S → U}
    (ca : ContDiff ℝ 1 a) (cb : ContDiff ℝ 1 b) (a0 : a 0 = 0) (b0 : b 0 = 0)
    (da : HasFDerivAt a (0 : (E × U) →L[ℝ] S) 0) (db : HasFDerivAt b (0 : (E × S) →L[ℝ] U) 0) :
    ∃ h : E → S × U, h 0 = 0 ∧ ContDiffAt ℝ 1 h 0 ∧ HasFDerivAt h (0 : E →L[ℝ] (S × U)) 0 ∧
      ∀ᶠ z : E × S × U in 𝓝 0,
        (z.2 = h z.1 ↔ z.2.1 = a (z.1,z.2.2) ∧ z.2.2 = b (z.1,z.2.1)) := by
  let c := ContinuousLinearMap.fst ℝ E (S × U)
  let n := ContinuousLinearMap.snd ℝ E (S × U)
  let ps := c.prod ((ContinuousLinearMap.fst ℝ S U).comp n)
  let pu := c.prod ((ContinuousLinearMap.snd ℝ S U).comp n)
  let f := fun z : P => ((0:E),a (pu z),b (ps z))
  have df : HasFDerivAt f (0 : P →L[ℝ] P) 0 := by
    have d₁ := (show HasFDerivAt a (0 : (E × U) →L[ℝ] S) (pu 0) by simpa using da).comp
        0 pu.hasFDerivAt
    have d₂ := (show HasFDerivAt b (0 : (E × S) →L[ℝ] U) (ps 0) by simpa using db).comp
        0 ps.hasFDerivAt
    simpa [f, Function.comp_def] using! (hasFDerivAt_const (𝕜 := ℝ) (0:E) (0:P)).prodMk
        (d₁.prodMk d₂)
  let D := fun z : P => z-f z
  let I := ContinuousLinearEquiv.refl ℝ P
  have dD : HasFDerivAt D I.toContinuousLinearMap 0 := by
    simpa [D,I] using! (hasFDerivAt_id (0:P)).sub df
  have reg : ContDiffAt ℝ 1 D 0 := by
    apply contDiffAt_id.sub
    exact contDiffAt_const.prodMk ((ca.comp pu.contDiff).contDiffAt.prodMk
        (cb.comp ps.contDiff).contDiffAt)
  have zD : D 0 = 0 := by simp [D,f,a0,b0]
  let inv := reg.localInverse dD one_ne_zero
  let i := ContinuousLinearMap.inl ℝ E (S × U)
  let h := fun x => n (inv (i x))
  have iz : inv 0 = 0 := by
    simpa only [zD] using reg.localInverse_apply_image dD one_ne_zero
  have ci : ContDiffAt ℝ 1 inv 0 := zD ▸ reg.to_localInverse dD one_ne_zero
  have strict := reg.hasStrictFDerivAt dD one_ne_zero
  have di : HasFDerivAt inv I.symm.toContinuousLinearMap 0 := zD ▸
      strict.to_localInverse.hasFDerivAt
  have hd := (n.hasFDerivAt (x := inv (i 0))).comp (0:E)
    ((show HasFDerivAt inv I.symm.toContinuousLinearMap (i 0) by simpa using di).comp
        (0:E) i.hasFDerivAt)
  have left : ∀ᶠ z in 𝓝 (0:P), inv (D z) = z := strict.eventually_left_inverse
  have right : ∀ᶠ z in 𝓝 (0:P), D (inv z) = z := zD ▸ strict.eventually_right_inverse
  have map : Tendsto (fun z : P => i (c z)) (𝓝 0) (𝓝 0) := by
    simpa only [ContinuousLinearMap.coe_comp, Function.comp_def,
        map_zero] using (i.comp c).continuous.tendsto (0:P)
  refine ⟨h,by simp [h,iz],n.contDiff.contDiffAt.comp 0
    ((show ContDiffAt ℝ 1 inv (i 0) by simpa using ci).comp 0 i.contDiff.contDiffAt),?_,?_⟩
  · have eq : n.comp (I.symm.toContinuousLinearMap.comp i) =
      0 := ContinuousLinearMap.ext fun _ => rfl
    rw [eq] at hd
    exact hd
  · filter_upwards [left,map.eventually right] with z hl hr
    change inv (D z) = z at hl
    change D (inv (i (c z))) = i (c z) at hr
    have Dfst (v : P) : (D v).1 = v.1 := sub_zero _
    have eqn (v : P) : D v = i v.1 ↔ v.2.1 = a (v.1,v.2.2) ∧ v.2.2 = b (v.1,v.2.1) := by
      change ((v.1-0,v.2.1-a (v.1,v.2.2),v.2.2-b (v.1,v.2.1)) = (v.1,(0:S),(0:U))) ↔ _
      simp [Prod.ext_iff,sub_eq_zero]
    constructor
    · intro hz
      have fst := congrArg Prod.fst hr
      rw [Dfst] at fst
      have idz : inv (i (c z)) = z := Prod.ext fst hz.symm
      rw [idz] at hr
      exact (eqn z).mp hr
    · intro hz
      rw [(eqn z).mpr hz] at hl
      exact (congrArg Prod.snd hl).symm

end Intersection

section Trichotomy

variable {E S U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup S] [NormedSpace ℝ S] [NormedAddCommGroup U] [NormedSpace ℝ U]

/-- The stable and unstable normal blocks use opposite time orientations
of one cutoff flow. Each base block contains the center and the other
hyperbolic block. Nonlinearities may couple all three coordinates. -/
structure ThreeBlockCutoff (E S U : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup S] [NormedSpace ℝ S] [NormedAddCommGroup U] [NormedSpace ℝ U] where
  /-- Flow in center, stable and unstable coordinates. -/
  flow : Flow ℝ (E × S × U)
  /-- Forward system with stable normal block. -/
  forward : DominatedODE (E × U) S
  /-- Reversed system with unstable normal block. -/
  reverse : DominatedODE (E × S) U
  stable_coords : ∀ t (z : E × S × U), forward.flow t ((z.1,z.2.2),z.2.1) =
    (((flow t z).1,(flow t z).2.2),(flow t z).2.1)
  unstable_coords : ∀ t (z : E × S × U), reverse.flow (-t) ((z.1,z.2.1),z.2.2) =
    (((flow t z).1,(flow t z).2.1),(flow t z).2.2)
  /-- Linear time-one map on the center block. -/
  centerBlock : E ≃L[ℝ] E
  center_growth : SubexponentialCenter centerBlock.toContinuousLinearMap
  forward_base : forward.baseBlock = centerBlock.symm.toContinuousLinearMap.prodMap
    reverse.normalBlock.symm.toContinuousLinearMap
  reverse_base : reverse.baseBlock = centerBlock.toContinuousLinearMap.prodMap
    forward.normalBlock.symm.toContinuousLinearMap

private theorem normal_rate {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (o : DominatedODE V W) :
    o.u < 1 ∧ ∀ (n : ℕ) (y : W), ‖o.normalBlock.symm^[n] y‖ ≤ (o.u:ℝ)^n*‖y‖ := by
  have hu : o.u < 1 := (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right
      (by positivity))).trans_lt o.gap.normal
  have lip := o.normalBlock.symm.toContinuousLinearMap.lipschitzWith.weaken
    (show ‖o.normalBlock.symm.toContinuousLinearMap‖₊ ≤ o.u from o.normal_bound)
  refine ⟨hu,fun n y => ?_⟩
  have d := (lip.iterate n).dist_le_mul y 0
  simpa [iterate_fixed (f := (o.normalBlock.symm : W → W)) (map_zero _) n] using d

private theorem return_linearization {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (o : DominatedODE V W) :
    HasFDerivAt (o.flow (-1)) (o.baseBlock.prodMap o.normalBlock.toContinuousLinearMap) 0 := by
  let m := o.model
  change HasFDerivAt (m.flow (-1)) (m.baseBlock.prodMap m.normalBlock.toContinuousLinearMap) 0
  rw [m.backward]
  simpa only [add_zero] using!
    ((m.baseBlock.prodMap m.normalBlock.toContinuousLinearMap).hasFDerivAt (x := 0)).add m.flat

/-- In center–stable–unstable coordinates both time-one derivatives are block diagonal. The
stable block decays forward and the
unstable block decays backward at geometric rates. -/
theorem threeBlock_linearization (m : ThreeBlockCutoff E S U) :
    HasFDerivAt (m.reverse.flow (-1))
      ((m.centerBlock.toContinuousLinearMap.prodMap
          m.forward.normalBlock.symm.toContinuousLinearMap).prodMap
        m.reverse.normalBlock.toContinuousLinearMap) 0 ∧
    HasFDerivAt (m.forward.flow (-1))
      ((m.centerBlock.symm.toContinuousLinearMap.prodMap
          m.reverse.normalBlock.symm.toContinuousLinearMap).prodMap
        m.forward.normalBlock.toContinuousLinearMap) 0 ∧
    SubexponentialCenter m.centerBlock.toContinuousLinearMap ∧
    (m.forward.u < 1 ∧ ∀ (n : ℕ) (y : S), ‖m.forward.normalBlock.symm^[n] y‖ ≤
        (m.forward.u:ℝ)^n*‖y‖) ∧
    (m.reverse.u < 1 ∧ ∀ (n : ℕ) (y : U), ‖m.reverse.normalBlock.symm^[n] y‖ ≤
        (m.reverse.u:ℝ)^n*‖y‖) := by
  rw [← m.forward_base,← m.reverse_base]
  exact ⟨return_linearization m.reverse,return_linearization m.forward,
    m.center_growth,normal_rate m.forward,normal_rate m.reverse⟩

/-- A local C¹ center graph in the presence of stable and unstable blocks.
Membership is equivalent at any two orbit points within the chart. -/
theorem threeBlock_centerManifold [CompleteSpace E] [CompleteSpace S] [CompleteSpace U]
    (m : ThreeBlockCutoff E S U) : ∃ (h : E → S × U) (r : ℝ),
      0 < r ∧ h 0 = 0 ∧ ContDiffOn ℝ 1 h (Metric.ball 0 r) ∧ HasFDerivAt h (0 : E →L[ℝ] (S × U)) 0 ∧
      ∀ (t : ℝ) (z : E × S × U), ‖z‖ < r → ‖m.flow t z‖ < r →
        ((m.flow t z).2 = h (m.flow t z).1 ↔ z.2 = h z.1) := by
  obtain ⟨a,_,a0,ca,da,ia,_⟩ := exists_dominatedGraph m.forward.model
  obtain ⟨b,_,b0,cb,db,ib,_⟩ := exists_dominatedGraph m.reverse.model
  obtain ⟨h,h0,reg,dh,graph⟩ := graph_intersection ca cb a0 b0 da db
  obtain ⟨r,hr,eqn⟩ := Metric.eventually_nhds_iff.mp graph
  obtain ⟨N,hN,cN⟩ := reg.contDiffOn le_rfl (by simp)
  obtain ⟨δ,hδ,sub⟩ := Metric.mem_nhds_iff.mp hN
  refine ⟨h, min r δ, lt_min hr hδ, h0, cN.mono ((Metric.ball_subset_ball
      (min_le_right r δ)).trans sub),
    dh,fun t z hz ht => ?_⟩
  replace hz := hz.trans_le (min_le_left r δ)
  replace ht := ht.trans_le (min_le_left r δ)
  have hs := ia t ((z.1,z.2.2),z.2.1)
  have hu := ib (-t) ((z.1,z.2.1),z.2.2)
  change (m.forward.flow t _).2 = a (m.forward.flow t _).1 ↔ _ at hs
  change (m.reverse.flow (-t) _).2 = b (m.reverse.flow (-t) _).1 ↔ _ at hu
  rw [m.stable_coords] at hs
  rw [m.unstable_coords] at hu
  exact (eqn (by simpa using ht : dist (m.flow t z) 0 < r)).trans
    ((and_congr hs hu).trans (eqn (by simpa using hz : dist z 0 < r)).symm)

private def stableCoordinates : (E × S × U) ≃L[ℝ] ((E × U) × S) :=
  ((ContinuousLinearEquiv.refl ℝ E).prodCongr (ContinuousLinearEquiv.prodComm ℝ S U)).trans
    (ContinuousLinearEquiv.prodAssoc ℝ E U S).symm

/-- On a ball of agreement with the cutoff, every original solution segment
in the center chart preserves and reflects graph membership. -/
theorem threeBlock_cutoff_pullback [CompleteSpace E] [CompleteSpace S] [CompleteSpace U]
    (m : ThreeBlockCutoff E S U) (original : E × S × U → E × S × U)
    {ρ : ℝ} (hρ : 0 < ρ)
    (agree : ∀ z, ‖z‖ ≤ ρ → (((original z).1, (original z).2.2), (original z).2.1) =
      m.forward.model.velocity ((z.1, z.2.2), z.2.1)) :
    ∃ (h : E → S × U) (r : ℝ), 0 < r ∧ r ≤ ρ ∧ h 0 = 0 ∧ ContDiffOn ℝ 1 h (Metric.ball 0 r) ∧
      HasFDerivAt h (0 : E →L[ℝ] (S × U)) 0 ∧ ∀ (T : ℝ) (p : ℝ → E × S × U),
        ContinuousOn p (Icc 0 T) →
        (∀ t ∈ Ico 0 T, HasDerivWithinAt p (original (p t)) (Ici t) t) →
        (∀ t ∈ Icc 0 T, ‖p t‖ ≤ r) → ∀ t ∈ Icc 0 T,
        ((p t).2 = h (p t).1 ↔ (p 0).2 = h (p 0).1) := by
  obtain ⟨h,R,hR,h0,reg,dh,inv⟩ := threeBlock_centerManifold m
  refine ⟨h,min ρ (R/2),lt_min hρ (half_pos hR),min_le_left ..,h0,
    reg.mono (Metric.ball_subset_ball ((min_le_right ρ (R/2)).trans (half_le_self hR.le))),
    dh,fun T p cont sol inside t ht => ?_⟩
  let C : (E × S × U) ≃L[ℝ] ((E × U) × S) := stableCoordinates
  let o := m.forward
  let A := o.center.prodMap o.stable
  have v (z : E × S × U) (hz : ‖z‖ ≤ ρ) : C (original z) = A (C z) + o.forcing (C z) := agree z hz
  have same := ODE_solution_unique (v := fun _ z => A z + o.forcing z)
    (fun _ => A.lipschitzWith.add o.lip) (C.continuous.comp_continuousOn cont)
    (fun s hs => by
      dsimp only [Function.comp_apply]
      rw [← v _ ((inside s (Ico_subset_Icc_self hs)).trans (min_le_left ..))]
      exact C.toContinuousLinearMap.hasFDerivAt.hasFDerivWithinAt.comp_hasDerivWithinAt s
        (sol s hs) (mapsTo_univ ..))
    (HasDerivAt.continuousOn fun s _ => o.ode (C (p 0)) s)
    (fun s _ => (o.ode (C (p 0)) s).hasDerivWithinAt) (o.flow.map_zero_apply _).symm
  have eq : p t = m.flow t (p 0) := C.injective ((same ht).trans (m.stable_coords t (p 0)))
  have near (s : ℝ) (hs : s ∈ Icc 0 T) := (inside s hs).trans_lt
    ((min_le_right ρ (R/2)).trans_lt (half_lt_self hR))
  exact eq ▸ inv t (p 0) (near 0 (left_mem_Icc.mpr (ht.1.trans ht.2))) (eq ▸ near t ht)

end Trichotomy

end FormalChem.Dynamics.CenterManifold
