module

public import FormalChem.Dynamics.HopfBifurcation.NormalForm

/-!
# Smooth planar families, complete cutoff flows and radial examples

## HopfBifurcationModel

1. Both structures use the Taylor coefficients of a smooth planar velocity field in
   rotation coordinates. The frequency `w` is positive in the chosen time orientation.
2. The jet limit is taken at `μ = r²ν` and position `r • z` as `r` decreases to zero.
   It retains both the cubic term and the first variation of the linear part.
3. The crossing speed `d` and the resonant radial coefficient `a` are nonzero.
   A vanishing cubic coefficient would leave the direction of the branch undetermined.
4. `HopfBifurcationModel` fixes an equilibrium at the origin for every parameter.
   The radial polynomial family realizes both signs of the cubic coefficient.
5. `FlowAssumptions` supplies a complete flow fixing the origin and depending smoothly on
   the parameter, time and initial state. A compact cutoff provides such a flow locally.

## Physical Scope
- Quantities use the units and types declared by this module.
- Positivity and regularity hypotheses mark its admissible regime.
- Equations follow the stated coordinates and constitutive conventions.
- Results cover the finite or asymptotic regime in their hypotheses.
- Behavior outside those hypotheses is not inferred by these results.
-/

@[expose] public section

noncomputable section

namespace FormalChem.Dynamics.HopfBifurcation

open Chemlib.Dynamics
open Filter Set Function
open scoped Topology ContDiff

/-- A nonzero scalar partial derivative yields a local differentiable solution. -/
protected theorem scalar_implicit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E]
    {D : E × ℝ → ℝ} {x₀ : E} {v k : ℝ}
    (hD : ContDiffAt ℝ 1 D (x₀, v)) (hk : k ≠ 0) (hzero : D (x₀, v) = 0)
    (partial₂ : fderiv ℝ D (x₀, v) (0, 1) = k) :
    ∃ q : E → ℝ, q x₀ = v ∧ ContDiffAt ℝ 1 q x₀ ∧ ∀ᶠ r in 𝓝 x₀, D (r,q r) = 0 := by
  let L := fderiv ℝ D (x₀,v) ∘L (ContinuousLinearMap.inr ℝ E ℝ)
  have elem (x : ℝ) : L x = x*k := by
    calc L x = L (x • (1:ℝ)) := by simp
         _ = x*L 1 := L.map_smul x 1
         _ = x*k := congrArg (x*·) partial₂
  have inv : L.IsInvertible := by
    apply ContinuousLinearMap.IsInvertible.of_inverse (g := k⁻¹ • ContinuousLinearMap.id ℝ ℝ)
    all_goals ext; simp [elem,hk]
  exact ⟨hD.implicitFunction one_ne_zero inv,hD.implicitFunction_apply_self one_ne_zero inv,
    hD.contDiffAt_implicitFunction one_ne_zero inv,by
      simpa only [hzero] using hD.eventually_apply_implicitFunction one_ne_zero inv⟩

/-- A smooth family of flows and the weighted third Taylor jet of its
velocity, evaluated at μ = r²ν and position r z. The spatial quadratic
and cubic forms are unrestricted. The remainder limit is imposed only on
the velocity at the equilibrium. Nondegeneracy excludes generalized Hopf
points and no higher Lyapunov coefficients are used. -/
structure FlowAssumptions (F : ℝ → Plane → Plane) extends PlanarJet where
  smooth : ContDiff ℝ ∞ (fun p : ℝ × Plane => F p.1 p.2)
  positive_frequency : 0 < w
  crossing : d ≠ 0
  nondegenerate : toPlanarJet.a ≠ 0
  /-- Flow of the planar field at each parameter. -/
  flow : ℝ → Flow ℝ Plane
  flow_smooth : ContDiff ℝ ∞ (fun p : (ℝ × ℝ) × Plane => flow p.1.1 p.1.2 p.2)
  fixed : ∀ μ t, flow μ t 0 = 0
  ode : ∀ μ z t, HasDerivAt (flow μ · z) (F μ (flow μ t z)) t
  jet : ∀ ν z, Tendsto (fun r : ℝ => (r^3)⁻¹ • (F (r^2*ν) (r • z) -
    r • rotation w z - r^2 • toPlanarJet.Q z)) (𝓝[>] 0)
    (𝓝 (toPlanarJet.C z + ν • toPlanarJet.linearVariation z))

section SmoothFlow

open scoped NNReal

set_option backward.isDefEq.respectTransparency false

private abbrev Interval := Icc (0:ℝ) 1
private abbrev Path (E : Type*) [TopologicalSpace E] := C(Interval,E)
universe u
variable {E V : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

private def pathApply (A : Path (E →L[ℝ] V)) (h : Path E) : Path V :=
  ⟨fun t => A t (h t),A.continuous.clm_apply h.continuous⟩

private def pathOperator : Path (E →L[ℝ] V) →L[ℝ] Path E →L[ℝ] Path V := by
  let B : Path (E →L[ℝ] V) →ₗ[ℝ] Path E →ₗ[ℝ] Path V :=
    LinearMap.mk₂ ℝ pathApply (fun _ _ _ => rfl) (fun _ _ _ => rfl)
      (fun A h k => ContinuousMap.ext fun t => (A t).map_add (h t) (k t))
      (fun c A h => ContinuousMap.ext fun t => (A t).map_smul c (h t))
  refine LinearMap.mkContinuous₂ (𝕜 := ℝ) (𝕜₂ := ℝ) (𝕜₃ := ℝ) (E := Path (E →L[ℝ] V))
    (F := Path E) (G := Path V) B 1 (fun A h => ?_)
  rw [one_mul]
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro t
  exact ((A t).le_opNorm _).trans (mul_le_mul (A.norm_coe_le_norm t)
    (h.norm_coe_le_norm t) (norm_nonneg (h t)) (norm_nonneg A))

private theorem postcomp_deriv (f : E → V) (hf : ContDiff ℝ ∞ f) (x : Path E) :
    let g : C(E,V) := ⟨f,hf.continuous⟩
    let d : C(E,E →L[ℝ] V) := ⟨fderiv ℝ f,hf.continuous_fderiv (by simp)⟩
    HasFDerivAt (fun y : Path E => g.comp y) (pathOperator (d.comp x)) x := by
  intro g d
  rw [hasFDerivAt_iff_isLittleO_nhds_zero,Asymptotics.isLittleO_iff]
  intro ε hε
  have dc := (Metric.continuousAt_iff (α := Path E) (β := Path (E →L[ℝ] V))).mp
      ((ContinuousMap.continuous_postcomp d).continuousAt (x := x)) ε hε
  obtain ⟨δ,hδ,near⟩ := dc
  filter_upwards [Metric.ball_mem_nhds (0 : Path E) hδ] with h hh
  rw [Metric.mem_ball,dist_zero_right] at hh
  apply (ContinuousMap.norm_le _ (mul_nonneg hε.le (norm_nonneg _))).mpr
  intro i
  let err (t : ℝ) := f (x i+t • h i)-t • (d (x i) (h i))
  let v (t : ℝ) := (d (x i+t • h i)-d (x i)) (h i)
  have der (t : ℝ) : HasDerivAt err (v t) t := by
    have dz := ((hasDerivAt_id t).smul_const (h i)).const_add (x i)
    have D := (hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t dz
    simpa only [one_smul,id_eq,comp_def,sub_apply,err,v,d,ContinuousMap.coe_mk,Pi.sub_def] using
      D.sub ((hasDerivAt_id t).smul_const (d (x i) (h i)))
  have bd (t : ℝ) (ht : t ∈ Ico (0:ℝ) 1) : ‖v t‖ ≤ ε*‖h‖ := by
    have ds : dist (x+t • h) x < δ := by
      rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) ht.2.le).trans_lt hh
    have op := near ds
    rw [dist_eq_norm (d.comp (x+t • h)) (d.comp x)] at op
    exact ((d (x i+t • h i)-d (x i)).le_opNorm _).trans (mul_le_mul
      (((d.comp (x+t • h)-d.comp x).norm_coe_le_norm i).trans op.le)
      (h.norm_coe_le_norm i) (norm_nonneg _) hε.le)
  have b := norm_image_sub_le_of_norm_deriv_le_segment_01' (fun t _ => (der t).hasDerivWithinAt) bd
  change ‖f (x i+h i)-f (x i)-d (x i) (h i)‖ ≤ _
  simpa only [err,one_smul,zero_smul,add_zero,sub_zero,sub_right_comm] using b

private theorem postcomp_smooth (f : E → V) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun x : Path E => (⟨f,hf.continuous⟩ : C(E,V)).comp x) := by
  rw [contDiff_infty]
  intro n
  induction n generalizing V with
  | zero => exact contDiff_zero.mpr (ContinuousMap.continuous_postcomp _)
  | succ n ih =>
    have cd : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
    apply contDiff_succ_iff_hasFDerivAt.mpr
    refine ⟨fun x => pathOperator ((⟨fderiv ℝ f, cd.continuous⟩ : C(E, E →L[ℝ] V)).comp x),
        ?_, postcomp_deriv f hf⟩
    have hOp : ContDiff ℝ n (pathOperator (E := E) (V := V)) := ContinuousLinearMap.contDiff _
    exact hOp.comp (ih _ cd)

variable [CompleteSpace E]

private def primitive (h : Path E) : Path E :=
  ⟨fun t => ∫ s in (0:ℝ)..t.val, IccExtend zero_le_one h s,
    (intervalIntegral.continuous_primitive ((h.continuous.Icc_extend'
        (h := zero_le_one)).intervalIntegrable) 0).comp
      continuous_subtypeVal⟩

private def primitiveOperator : Path E →L[ℝ] Path E := by
  let L : Path E →ₗ[ℝ] Path E := {
    toFun := primitive
    map_add' := fun f g => ContinuousMap.ext fun t =>
      intervalIntegral.integral_add ((f.continuous.Icc_extend'
          (h := zero_le_one)).intervalIntegrable 0 t)
        ((g.continuous.Icc_extend' (h := zero_le_one)).intervalIntegrable 0 t)
    map_smul' := fun c f => ContinuousMap.ext fun t => intervalIntegral.integral_smul c _ }
  refine L.mkContinuous 1 (fun h => ?_)
  rw [one_mul]
  apply (ContinuousMap.norm_le _ (norm_nonneg h)).mpr
  intro t
  apply (intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := (t:ℝ))
    (fun s _ => h.norm_coe_le_norm (projIcc 0 1 zero_le_one s))).trans
  rw [sub_zero,abs_of_nonneg t.property.1]
  exact mul_le_of_le_one_right (norm_nonneg h) t.property.2

/-- Local smooth dependence on elapsed time and initial state via the
integral equation on a fixed unit interval. At zero elapsed time the
partial derivative in the unknown path is the identity. -/
private theorem solution_smooth_at_zero (v : E → E) (cv : ContDiff ℝ ∞ v) (B : ℝ) (hB : 0 ≤ B)
    (bound : ∀ x, ‖v x‖ ≤ B) (φ : ℝ → E → E) (initial : ∀ x, φ 0 x = x)
    (ode : ∀ x t, HasDerivAt (φ · x) (v (φ t x)) t) (x₀ : E) :
    ContDiffAt ℝ ∞ φ.uncurry (0,x₀) := by
  let C := ContinuousLinearMap.const ℝ (M := E) Interval
  let V : C(E,E) := ⟨v,cv.continuous⟩
  let R (p : (ℝ × E) × Path E) := p.2 - C p.1.2 - p.1.1 • primitiveOperator (V.comp p.2)
  let U (p : ℝ × E) : Path E := ⟨fun s => φ (s.val*p.1) p.2,
    ((continuous_iff_continuousAt.mpr fun t => (ode p.2 t).continuousAt).comp
      (continuous_subtypeVal.mul continuous_const))⟩
  let p₀ : ℝ × E := (0,x₀)
  let u₀ := C x₀
  have cC : ContDiff ℝ ∞ C := ContinuousLinearMap.contDiff _
  have cL : ContDiff ℝ ∞ (primitiveOperator (E := E)) := ContinuousLinearMap.contDiff _
  have cR : ContDiff ℝ ∞ R :=
    (contDiff_snd.sub (cC.comp (contDiff_snd.comp contDiff_fst))).sub
      ((contDiff_fst.comp contDiff_fst).smul (cL.comp ((postcomp_smooth v cv).comp contDiff_snd)))
  have init : U p₀ = u₀ := ContinuousMap.ext fun t => by
    change φ (t.val*0) x₀ = x₀; rw [mul_zero,initial]
  have curve (p : ℝ × E) (t : ℝ) :
      HasDerivAt (fun s => φ (s*p.1) p.2) (p.1 • v (φ (t*p.1) p.2)) t := by
    simpa only [comp_def, id_eq, one_mul] using (ode p.2 (t*p.1)).scomp t
        ((hasDerivAt_id t).mul_const p.1)
  have e (p : ℝ × E) (s : Interval) :
      φ (s.val*p.1) p.2 - p.2 = p.1 • primitive (V.comp (U p)) s := by
    have cont : Continuous (fun t => v (φ (t*p.1) p.2)) :=
      cv.continuous.comp (continuous_iff_continuousAt.mpr fun t => (curve p t).continuousAt)
    have eqn := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := s.val)
      (fun t _ => curve p t) ((cont.const_smul p.1).intervalIntegrable _ _)
    rw [zero_mul,initial,intervalIntegral.integral_smul] at eqn
    rw [← eqn]
    apply congrArg (p.1 • ·)
    apply intervalIntegral.integral_congr
    intro t ht
    have hts : t ∈ Icc (0:ℝ) 1 := (uIcc_of_le s.property.1 ▸ ht : t ∈ Icc 0 s.val) |>.imp id
        (·.trans s.property.2)
    rw [IccExtend_of_mem zero_le_one _ hts]
    rfl
  have solves (p : ℝ × E) : R (p,U p) = 0 := by
    apply ContinuousMap.ext
    intro s
    exact sub_eq_zero.mpr (e p s)
  have lim : Tendsto U (𝓝 p₀) (𝓝 u₀) := by
    rw [tendsto_iff_dist_tendsto_zero]
    have bd (p : ℝ × E) : dist (U p) u₀ ≤ |p.1| * B + ‖p.2-x₀‖ := by
      rw [dist_eq_norm]
      apply (ContinuousMap.norm_le _ (by positivity)).mpr
      intro s
      change ‖φ (s.val*p.1) p.2-x₀‖ ≤ _
      have bnd : ‖primitive (V.comp (U p)) s‖ ≤ B := by
        refine (intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := s.val)
          (fun t _ => bound ((U p) (projIcc 0 1 zero_le_one t)))).trans ?_
        rw [sub_zero,abs_of_nonneg s.property.1]
        exact mul_le_of_le_one_right hB s.property.2
      have split : φ (s.val*p.1) p.2-x₀ = (φ (s.val*p.1) p.2-p.2)+(p.2-x₀) := by abel
      rw [split]
      apply (norm_add_le ..).trans
      rw [e,norm_smul,Real.norm_eq_abs]
      gcongr
    apply squeeze_zero (fun _ => dist_nonneg) bd
    have hc : Continuous (fun p : ℝ × E => |p.1| * B + ‖p.2-x₀‖) := by fun_prop
    simpa [p₀] using hc.tendsto p₀
  have partial₂ : (fderiv ℝ R (p₀,u₀) ∘L ContinuousLinearMap.inr ℝ (ℝ × E) (Path E)) =
      ContinuousLinearMap.id ℝ (Path E) := by
    have h := (cR.differentiable (by simp) _).hasFDerivAt.comp u₀ (hasFDerivAt_prodMk_right p₀ u₀)
    have eqn : R ∘ (fun u => (p₀,u)) = fun u => u-u₀ := by funext u; simp [R,p₀,u₀]
    rw [eqn] at h
    exact h.unique ((hasFDerivAt_id u₀).sub_const u₀)
  have inv : (fderiv ℝ R (p₀,u₀) ∘L ContinuousLinearMap.inr ℝ (ℝ × E) (Path E)).IsInvertible := by
    rw [partial₂]; exact ⟨ContinuousLinearEquiv.refl ℝ _,rfl⟩
  have pn : (∞ : ℕ∞ω) ≠ 0 := by simp
  let c := cR.contDiffAt (x := (p₀,u₀))
  have near := (tendsto_id.prodMk_nhds lim).eventually
      (c.eventually_apply_eq_iff_implicitFunction pn inv)
  have eqn : U =ᶠ[𝓝 p₀] c.implicitFunction pn inv := by
    filter_upwards [near] with p hp
    exact (hp.mp (by change R (p,U p) = R (p₀,u₀); rw [solves,← init,solves])).symm
  have cU := (c.contDiffAt_implicitFunction pn inv).congr_of_eventuallyEq eqn
  let ev := ContinuousMap.evalCLM ℝ (M := E) (⟨1,zero_le_one,le_rfl⟩ : Interval)
  have cev : ContDiff ℝ ∞ ev := ContinuousLinearMap.contDiff _
  apply (cev.contDiffAt.comp p₀ cU).congr_of_eventuallyEq
  exact Eventually.of_forall fun p => by change φ p.1 p.2 = φ (1*p.1) p.2; rw [one_mul]

omit [CompleteSpace E] in
private theorem global_smooth (φ : ℝ → E → E) (initial : ∀ x, φ 0 x = x)
    (law : ∀ a b x, φ (a + b) x = φ a (φ b x)) (orbit : ∀ x, Continuous (φ · x))
    (localSmooth : ∀ x, ContDiffAt ℝ ∞ φ.uncurry (0, x)) : ContDiff ℝ ∞ φ.uncurry := by
  rw [contDiff_infty]
  intro n
  apply contDiff_iff_contDiffAt.mpr
  rintro ⟨t,x⟩
  let S := {s : ℝ | ContDiffAt ℝ n (φ s) x}
  have transfer (s t : ℝ) (hl : ContDiffAt ℝ n φ.uncurry (s-t,φ t x)) (ht : t ∈ S) : s ∈ S := by
    have smooth := hl.comp x (contDiffAt_const.prodMk ht)
    apply smooth.congr_of_eventuallyEq
    exact Eventually.of_forall fun z => by simp [uncurry,← law]
  have near (t : ℝ) : ∀ᶠ s in 𝓝 t, s ∈ S ↔ t ∈ S := by
    have loc := ((localSmooth (φ t x)).of_le (by simp : (n : ℕ∞ω) ≤ ∞)).eventually (by simp)
    have l₁ : Tendsto (fun s : ℝ => (s-t,φ t x)) (𝓝 t) (𝓝 (0,φ t x)) := by
      simpa using (continuous_id.sub (continuous_const (y := t)) |>.prodMk
          (continuous_const (y := φ t x))).tendsto t
    have l₂ : Tendsto (fun s : ℝ => (t-s,φ s x)) (𝓝 t) (𝓝 (0,φ t x)) := by
      simpa using ((continuous_const (y := t)).sub continuous_id |>.prodMk (orbit x)).tendsto t
    filter_upwards [l₁.eventually loc,l₂.eventually loc] with s h₁ h₂
    exact ⟨transfer t s h₂,transfer s t h₁⟩
  have openS : IsOpen S := isOpen_iff_mem_nhds.mpr fun t ht => (near t).mono fun _ h => h.mpr ht
  have closedS : IsClosed S := isOpen_compl_iff.mp (isOpen_iff_mem_nhds.mpr fun t ht =>
    (near t).mono fun _ h hs => ht (h.mp hs))
  have allS := (show IsClopen S from ⟨closedS,openS⟩).eq_univ
    ⟨0,show ContDiffAt ℝ n (φ 0) x by rw [show φ 0 = id from funext initial]; exact contDiffAt_id⟩
  have ct : ContDiffAt ℝ n (φ t) x := (allS ▸ (mem_univ t) : t ∈ S)
  have c₀ := (localSmooth (φ t x)).of_le (by simp : (n : ℕ∞ω) ≤ ∞)
  have D : ContDiffAt ℝ n (fun p : ℝ × E => (p.1-t,φ t p.2)) (t,x) :=
    (contDiffAt_fst.sub contDiffAt_const).prodMk (ct.comp (t,x) contDiffAt_snd)
  have outer : ContDiffAt ℝ n φ.uncurry (t-t,φ t x) := by simpa using c₀
  apply (outer.comp (t,x) D).congr_of_eventuallyEq
  exact Eventually.of_forall fun p => by simp [uncurry,← law]

private theorem bounded_global_solution (v : E → E) (K B : ℝ≥0) (lip : LipschitzWith K v)
    (bd : ∀ x, ‖v x‖ ≤ B) (x : E) :
    ∃ y : ℝ → E, y 0 = x ∧ ∀ t, HasDerivAt y (v (y t)) t := by
  have seg (T : ℝ) (hT : 0 < T) :
      ∃ p : ℝ → E, p 0 = x ∧ ∀ t ∈ Ioo (-T) T, HasDerivAt p (v (p t)) t := by
    let τ : Icc (-T) T := ⟨0,by constructor <;> linarith⟩
    have pic : IsPicardLindelof (fun _ => v) τ x (B*T.toNNReal) 0 B K := by
      refine ⟨fun _ _ => lip.lipschitzOnWith,fun _ _ => continuousOn_const,fun _ _ z _ => bd z,?_⟩
      simp [τ,Real.toNNReal_of_nonneg hT.le]
    obtain ⟨p,hp,ds⟩ := pic.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
    exact ⟨p,hp,fun t ht => (ds t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)⟩
  choose y init der using fun r : ℝ => seg (|r|+1) (by positivity)
  let I (r : ℝ) := Ioo (-(|r|+1)) (|r|+1)
  have mem (r : ℝ) : r ∈ I r := abs_lt.mp (by linarith : |r| < |r|+1)
  have agree (r s t : ℝ) (hr : t ∈ I r) (hs : t ∈ I s) : y r t = y s t := by
    let a := min (|r|+1) (|s|+1)
    have pos : 0 < a := lt_min (by positivity) (by positivity)
    have sub₁ : Ioo (-a) a ⊆ I r := Ioo_subset_Ioo (neg_le_neg (min_le_left ..)) (min_le_left ..)
    have sub₂ : Ioo (-a) a ⊆ I s := Ioo_subset_Ioo (neg_le_neg (min_le_right ..)) (min_le_right ..)
    exact ODE_solution_unique_of_mem_Ioo (s := fun _ => univ)
      (fun _ _ => lip.lipschitzOnWith) (show 0 ∈ Ioo (-a) a from ⟨neg_lt_zero.mpr pos,pos⟩)
      (fun z hz => ⟨der r z (sub₁ hz),trivial⟩) (fun z hz => ⟨der s z (sub₂ hz),trivial⟩)
      ((init r).trans (init s).symm) (abs_lt.mp (lt_min (abs_lt.mpr hr) (abs_lt.mpr hs)))
  refine ⟨fun t => y t t,init 0,fun t => (der t t (mem t)).congr_of_eventuallyEq ?_⟩
  filter_upwards [isOpen_Ioo.mem_nhds (mem t)] with z hz
  exact agree z t z (mem z) hz

/-- A smooth compactly supported field generates a smooth global flow. -/
protected theorem compact_field_flow (v : E → E) (cv : ContDiff ℝ ∞ v)
    (support : HasCompactSupport v) :
    ∃ Φ : Flow ℝ E, ContDiff ℝ ∞ Φ.toFun.uncurry ∧ ∀ x t, HasDerivAt (Φ · x) (v (Φ t x)) t := by
  obtain ⟨K,lip⟩ := ContDiff.lipschitzWith_of_hasCompactSupport support cv (by simp)
  obtain ⟨B,bd⟩ := support.exists_bound_of_continuous cv.continuous
  have hB : 0 ≤ B := (norm_nonneg _).trans (bd 0)
  choose y init der using bounded_global_solution v K ⟨B,hB⟩ lip bd
  let φ (t : ℝ) (x : E) := y x t
  have law (a b : ℝ) (x : E) : φ (a+b) x = φ a (φ b x) := by
    have he := ODE_solution_unique_univ (s := fun _ => univ) (v := fun _ => v)
      (t₀ := 0) (f := fun s => y x (s+b)) (g := y (y x b)) (fun _ => lip.lipschitzOnWith)
      (fun t => ⟨by
          simpa [comp_def] using (der x (t+b)).scomp t ((hasDerivAt_id t).add_const b), trivial⟩)
      (fun t => ⟨der _ t,trivial⟩) (by simp [init])
    exact congrFun he a
  have cφ : ContDiff ℝ ∞ φ.uncurry := global_smooth φ init law
    (fun x => continuous_iff_continuousAt.mpr fun t => (der x t).continuousAt)
    (solution_smooth_at_zero v cv B hB bd φ init der)
  exact ⟨⟨φ,cφ.continuous,law,init⟩,cφ,der⟩

end SmoothFlow

/-- A smooth planar velocity family with an equilibrium branch, a simple
imaginary pair in rotation coordinates, nonzero crossing speed and
nonzero first Lyapunov coefficient. The Taylor jet can be supplied by
ordinary derivatives using `velocity_jet_of_derivatives`. No solution
maps are part of the data. Generalized Hopf points and higher Lyapunov
coefficients lie outside these hypotheses. -/
structure HopfBifurcationModel (F : ℝ → Plane → Plane) extends PlanarJet where
  smooth : ContDiff ℝ ∞ (fun p : ℝ × Plane => F p.1 p.2)
  equilibrium : ∀ μ, F μ 0 = 0
  positive_frequency : 0 < w
  crossing : d ≠ 0
  nondegenerate : toPlanarJet.a ≠ 0
  jet : ∀ ν z, Tendsto (fun r : ℝ => (r^3)⁻¹ • (F (r^2*ν) (r • z) -
    r • rotation w z - r^2 • toPlanarJet.Q z)) (𝓝[>] 0)
    (𝓝 (toPlanarJet.C z + ν • toPlanarJet.linearVariation z))

section LocalFamily
variable {F : ℝ → Plane → Plane} (M : HopfBifurcationModel F)

/-- A cutoff preserves the jet and the field on the open unit ball. -/
protected theorem cutoff_model :
    ∃ (G : ℝ → Plane → Plane) (N : FlowAssumptions G), N.toPlanarJet = M.toPlanarJet ∧
      ∀ p : ℝ × Plane, ‖p‖ < 1 → G p.1 p.2 = F p.1 p.2 := by
  let χ : ContDiffBump (0 : ℝ × Plane) := ⟨1,2,zero_lt_one,one_lt_two⟩
  let G (μ : ℝ) (z : Plane) := χ (μ,z) • F μ z
  let v (p : ℝ × Plane) := ((0:ℝ),G p.1 p.2)
  have cG : ContDiff ℝ ∞ (fun p : ℝ × Plane => G p.1 p.2) := χ.contDiff.smul M.smooth
  have cv : ContDiff ℝ ∞ v := contDiff_const.prodMk cG
  have supp : HasCompactSupport v := by
    have eqn : v = (χ : ℝ × Plane → ℝ) • (fun p => ((0:ℝ),F p.1 p.2)) := by
      funext p; exact Prod.ext (by simp [v]) rfl
    rw [eqn]; exact χ.hasCompactSupport.smul_right
  obtain ⟨Φ,cΦ,ode⟩ := HopfBifurcation.compact_field_flow v cv supp
  have frozen (t : ℝ) (p : ℝ × Plane) : (Φ t p).1 = p.1 := by
    have der (s : ℝ) : HasDerivAt (fun t => (Φ t p).1) 0 s :=
      (ContinuousLinearMap.fst ℝ ℝ Plane).hasFDerivAt.comp_hasDerivAt s (ode p s)
    simpa only [Flow.map_zero_apply] using is_const_of_deriv_eq_zero
      (fun s => (der s).differentiableAt) (fun s => (der s).deriv) t 0
  let Ψ (μ : ℝ) : Flow ℝ Plane := {
    toFun t z := (Φ t (μ,z)).2
    cont' := (Φ.cont'.comp (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))).snd
    map_zero' z := by simp
    map_add' a b z := by
      change (Φ (a+b) (μ,z)).2 = _
      rw [Flow.map_add]
      exact congrArg (fun p => (Φ a p).2) (Prod.ext (frozen b (μ,z)) rfl) }
  have cΨ : ContDiff ℝ ∞ (fun p : (ℝ × ℝ) × Plane => Ψ p.1.1 p.1.2 p.2) :=
    (cΦ.comp (show ContDiff ℝ ∞ (fun p : (ℝ × ℝ) × Plane => (p.1.2,(p.1.1,p.2))) by fun_prop)).snd
  have oΨ (μ : ℝ) (z : Plane) (t : ℝ) : HasDerivAt (Ψ μ · z) (G μ (Ψ μ t z)) t := by
    have d := (ContinuousLinearMap.snd ℝ ℝ Plane).hasFDerivAt.comp_hasDerivAt t (ode (μ,z) t)
    change HasDerivAt _ (G (Φ t (μ,z)).1 _) t at d
    change HasDerivAt (fun s => (Φ s (μ,z)).2) (G μ (Φ t (μ,z)).2) t
    rw [frozen] at d
    exact d
  obtain ⟨K,lip⟩ := ContDiff.lipschitzWith_of_hasCompactSupport supp cv (by simp)
  have fixed (μ t : ℝ) : Ψ μ t 0 = 0 := by
    let p : ℝ × Plane := (μ,0)
    have eqn := ODE_solution_unique_univ (s := fun _ => univ) (v := fun _ => v) (t₀ := 0)
      (f := (Φ · p)) (g := fun _ => p) (fun _ => lip.lipschitzOnWith)
      (fun s => ⟨ode p s,trivial⟩) (fun s => ⟨by
        have h : v p = 0 := by change ((0:ℝ),χ p • F μ 0) = 0; rw [M.equilibrium,smul_zero]; rfl
        rw [h]; exact hasDerivAt_const s p,trivial⟩)
      (Φ.map_zero_apply p)
    exact congrArg Prod.snd (congrFun eqn t)
  have agree (p : ℝ × Plane) (hp : ‖p‖ < 1) : G p.1 p.2 = F p.1 p.2 := by
    have eqn := χ.eventuallyEq_one_of_mem_ball (x := p) (by simpa [χ] using hp)
    change χ p • _ = _
    rw [eqn.self_of_nhds]; exact one_smul _ _
  refine ⟨G, ⟨M.toPlanarJet, cG, M.positive_frequency, M.crossing, M.nondegenerate,
      Ψ, cΨ, fixed, oΨ, ?_⟩, rfl, agree⟩
  intro ν z
  apply (M.jet ν z).congr'
  have lim : Tendsto (fun r : ℝ => (r^2*ν,r • z)) (𝓝 0) (𝓝 (0 : ℝ × Plane)) := by
    have hc : Continuous (fun r : ℝ => (r^2*ν,r • z)) := by fun_prop
    simpa only [Prod.zero_eq_mk,zero_pow (by decide : 2 ≠ 0),zero_mul,zero_smul] using hc.tendsto 0
  filter_upwards [(lim.norm.eventually_lt_const (by simp : ‖(0 : ℝ × Plane)‖ < 1)).filter_mono
    nhdsWithin_le_nhds] with r hr
  rw [agree _ hr]

/-- Nearby trajectories remain in the unit ball over a fixed compact time interval. -/
protected theorem compact_time_near {G : ℝ → Plane → Plane} (N : FlowAssumptions G) (b : ℝ) :
    ∀ᶠ p : ℝ × Plane in 𝓝 0, ∀ t ∈ Icc (0:ℝ) b, ‖(p.1,N.flow p.1 t p.2)‖ < 1 := by
  let S := {p : (ℝ × Plane) × ℝ | ‖(p.1.1,N.flow p.1.1 p.2 p.1.2)‖ < 1}
  have c := N.flow_smooth.continuous.comp
    (show Continuous (fun p : (ℝ × Plane) × ℝ => ((p.1.1,p.2),p.1.2)) by fun_prop)
  have hS : IsOpen S := isOpen_lt ((continuous_fst.comp continuous_fst).prodMk c).norm
      continuous_const
  obtain ⟨U,V,hU,_,h0,hK,sub⟩ := generalized_tube_lemma
    (isCompact_singleton (x := (0 : ℝ × Plane))) (isCompact_Icc (a := 0) (b := b)) hS
    (by rintro ⟨p,t⟩ ⟨rfl : p = 0,_⟩; simp [S,N.fixed])
  filter_upwards [hU.mem_nhds (h0 (mem_singleton _))] with p hp
  exact fun t ht => sub (show (p,t) ∈ U ×ˢ V from ⟨hp,hK ht⟩)

/-- A local return section, the periodic solutions of the original vector
field, and the transverse multipliers. The positive radius is measured
at the section (r,0); the parameter along the branch is r² q(r). -/
structure HopfBranch (F : ℝ → Plane → Plane) (J : PlanarJet) where
  /-- Rescaled bifurcation parameter as a function of radius. -/
  q : ℝ → ℝ
  /-- Return time in rescaled coordinates. -/
  time : Plane → ℝ
  /-- Radial return map at fixed parameter. -/
  poincare : ℝ → ℝ → ℝ
  /-- Solution starting on the horizontal section. -/
  trajectory : ℝ → ℝ → ℝ → Plane
  parameter : q 0 = -J.a/J.d
  regular : ContDiffAt ℝ 1 q 0
  initial : ∀ μ r, trajectory μ r 0 = (r,0)
  period_limit : Tendsto (fun r => time (r,q r)) (𝓝 0) (𝓝 (2*Real.pi/J.w))
  section_hit : ∀ᶠ p : Plane in 𝓝 (0,-J.a/J.d), 0 < p.1 →
    let μ := p.1^2*p.2
    0 < time p ∧ (∀ t ∈ Icc 0 (time p), HasDerivAt (trajectory μ p.1) (F μ
        (trajectory μ p.1 t)) t) ∧
    trajectory μ p.1 (time p) = (poincare μ p.1,0)
  cycle : ∀ᶠ r in 𝓝[>] (0:ℝ), poincare (r^2*q r) r = r ∧
    BendixsonDulac.IsPeriodicOrbit (F (r^2*q r)) (trajectory (r^2*q r) r) (time (r,q r))
  multiplier_limit : Tendsto (fun r => (deriv (poincare (r^2*q r)) r-1)/r^2) (𝓝[>] 0)
    (𝓝 (4*Real.pi/J.w*J.a))
  contracting : J.a < 0 → ∀ᶠ r in 𝓝[>] (0:ℝ), |deriv (poincare (r^2*q r)) r| < 1
  expanding : 0 < J.a → ∀ᶠ r in 𝓝[>] (0:ℝ), 1 < deriv (poincare (r^2*q r)) r

/-- Concrete smooth data for arbitrary nonzero cubic coefficient and
crossing speed. The quintic term and angular frequency correction are free. -/
@[nolint defsWithUnderscore]
def radialFamily_model (d a b w c : ℝ) (hd : d ≠ 0) (ha : a ≠ 0) (hw : 0 < w) :
    HopfBifurcationModel (radialFamily d a b w c) := by
  let J : PlanarJet := {
    w := w, d := d, b := 0
    f := ⟨0,0,0⟩, g := ⟨0,0,0⟩
    u := ⟨a,-c,a,-c⟩, v := ⟨c,a,c,a⟩ }
  have coeff : J.a = a := by
    rw [J.coefficient_formula hw.ne']
    simp [J,firstLyapunov]; ring
  refine ⟨J,?_,?_,hw,hd,coeff ▸ ha,?_⟩
  · unfold radialFamily radiusSq; fun_prop
  · intro μ; ext <;> simp [radialFamily,radiusSq]
  · intro ν z
    let A := J.C z+ν • J.linearVariation z
    let rem := (b*(radiusSq z)^2) • z
    have hc : Continuous (fun r : ℝ => A+r^2 • rem) := by fun_prop
    apply (by simpa only [zero_pow (by decide : (2:ℕ) ≠ 0),zero_smul,add_zero] using hc.tendsto 0 :
      Tendsto (fun r : ℝ => A+r^2 • rem) (𝓝 0) (𝓝 A)).mono_left nhdsWithin_le_nhds |>.congr'
    filter_upwards [self_mem_nhdsWithin] with r hr
    have nr := ne_of_gt (show 0 < r from hr)
    apply Prod.ext <;> simp [A,rem,J,radialFamily,radiusSq,rotation,PlanarJet.C,PlanarJet.Q,
      PlanarJet.linearVariation, cubicField, quadraticField, Quadratic.eval,
          Cubic.eval] <;> field_simp <;> ring

/-- A planar family realizes the Hopf model assumptions. -/
theorem HopfBifurcationModel_nonempty : ∃ F, Nonempty (HopfBifurcationModel F) :=
  ⟨_, ⟨radialFamily_model 1 (-1) 1 1 0 one_ne_zero (by norm_num) zero_lt_one⟩⟩

end LocalFamily

/-- A planar family realizes the smooth flow assumptions. -/
theorem flowAssumptions_nonempty : ∃ F, Nonempty (FlowAssumptions F) := by
  obtain ⟨F, N, _⟩ := HopfBifurcation.cutoff_model
    (radialFamily_model 1 (-1) 1 1 0 one_ne_zero (by norm_num) zero_lt_one)
  exact ⟨F, ⟨N⟩⟩

end FormalChem.Dynamics.HopfBifurcation
