module

public import FormalChem.Dynamics.HopfBifurcation.Model

/-!
# Smooth rescaling and the Cartesian return map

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

private def returnRadius (D : Plane → ℝ) (μ r : ℝ) := r+r^3*D (r,μ/r^2)

private theorem return_derivative (D : Plane → ℝ) {r ν : ℝ} (hr : r ≠ 0)
    (reg : DifferentiableAt ℝ D (r, ν)) (root : D (r, ν) = 0) :
    let L := fderiv ℝ D (r,ν)
    HasDerivAt (returnRadius D (r^2*ν))
      (1+r^2*(r*L (1,0)-2*ν*L (0,1))) r := by
  let μ := r^2*ν
  have div0 : μ/r^2 = ν := by dsimp [μ]; field_simp
  have dν : HasDerivAt (fun x : ℝ => μ/x^2) (-2*ν/r) r := by
    convert (hasDerivAt_const r μ).div ((hasDerivAt_id r).pow 2) (pow_ne_zero 2 hr) using 1
    · rfl
    · dsimp [μ]; field_simp; ring
  have h := (hasDerivAt_id r).prodMk dν
  have inner : HasDerivAt (fun x => D (x,μ/x^2))
      (fderiv ℝ D (r,ν) (1,-2*ν/r)) r := by
    have reg' : DifferentiableAt ℝ D (r,μ/r^2) := div0.symm ▸ reg
    simpa only [comp_def,id_eq,div0] using reg'.hasFDerivAt.comp_hasDerivAt r h
  convert (hasDerivAt_id r).add (((hasDerivAt_id r).pow 3).mul inner) using 1
  · rfl
  · dsimp only [id_eq,Pi.pow_apply]
    rw [div0,root,mul_zero,zero_add]
    rw [show ((1,-2*ν/r) : Plane) = (1,0) + (-2*ν/r) • ((0,1) : Plane) by ext <;> simp,
      map_add,map_smul,smul_eq_mul]
    field_simp
    ring

/-- Derivative of the actual radial return at a branch point. Differentiation
holds the physical parameter fixed, so the scaled parameter changes with
the starting radius. This produces the factor two in the radial multiplier. -/
private theorem section_multiplier (D : Plane → ℝ) {a d w : ℝ} (hw : 0 < w) (hd : d ≠ 0)
    (regD : ContDiffAt ℝ 1 D (0, -a / d))
    (partial₂ : fderiv ℝ D (0, -a / d) (0, 1) = (2 * Real.pi / w) * d) {q : ℝ →
        ℝ} (hq : Tendsto q (𝓝 0) (𝓝 (-a / d)))
    (root : ∀ᶠ r in 𝓝 0, D (r, q r) = 0) :
    let multiplier := fun r => deriv (returnRadius D (r^2*q r)) r
    Tendsto (fun r => (multiplier r-1)/r^2) (𝓝[>] 0)
      (𝓝 (4*Real.pi/w*a)) ∧
    (a < 0 → ∀ᶠ r in 𝓝[>] (0:ℝ), |multiplier r| < 1) ∧
    (0 < a → ∀ᶠ r in 𝓝[>] (0:ℝ), 1 < multiplier r) := by
  let L (r : ℝ) := fderiv ℝ D (r,q r)
  let C (r : ℝ) := r*L r (1,0)-2*q r*L r (0,1)
  let C₀ := 4*Real.pi/w*a
  have lim : Tendsto (fun r : ℝ => (r,q r)) (𝓝 0) (𝓝 (0,-a/d)) :=
    tendsto_id.prodMk_nhds hq
  have limL (v : Plane) : Tendsto (fun r => L r v) (𝓝 0)
      (𝓝 (fderiv ℝ D (0,-a/d) v)) :=
    ((regD.continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const).tendsto.comp lim
  have limC : Tendsto C (𝓝[>] 0) (𝓝 C₀) := by
    have H := ((tendsto_id (x := 𝓝 (0:ℝ))).mul (limL (1,0))).sub
      (((hq.const_mul 2)).mul (limL (0,1)))
    rw [partial₂] at H
    convert H.mono_left nhdsWithin_le_nhds using 2
    · rfl
    · change 4*Real.pi/w*a = _
      field_simp [hd,hw.ne']
      ring
  let mult (r : ℝ) := deriv (returnRadius D (r^2*q r)) r
  have near : ∀ᶠ r in 𝓝[>] (0:ℝ), mult r = 1+r^2*C r := by
    have nd := lim.eventually (regD.eventually (by decide : (1:ℕ∞ω) ≠ ∞))
    filter_upwards [(nd.and root).filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with r h hr
    exact (return_derivative D (ne_of_gt (show 0 < r from hr)) (h.1.differentiableAt
        one_ne_zero) h.2).deriv
  have limMult : Tendsto mult (𝓝[>] 0) (𝓝 1) := by
    have h := ((tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto id (𝓝[>] (0:ℝ))
        (𝓝 0)).pow 2).mul limC
    simpa only [zero_pow (by decide : 2 ≠ 0),zero_mul,add_zero] using
      (h.const_add 1).congr' (near.mono fun _ e => e.symm)
  refine ⟨limC.congr' ?_,fun ha => ?_,fun ha => ?_⟩
  · filter_upwards [near,self_mem_nhdsWithin] with r h hr
    change C r = (mult r-1)/r^2
    rw [h]; field_simp [(ne_of_gt (show 0 < r from hr))]
    ring
  · have neg : C₀ < 0 := mul_neg_of_pos_of_neg (div_pos (by positivity) hw) ha
    filter_upwards [near, limC.eventually_lt_const neg, limMult.eventually_const_lt
        (by norm_num : (-1:ℝ)<1),
      self_mem_nhdsWithin] with r h hc hm hr
    change |mult r| < 1
    exact abs_lt.mpr ⟨hm, by
        rw [h]; linarith [mul_neg_of_pos_of_neg (sq_pos_of_pos (show 0 < r from hr)) hc]⟩
  · have pos : 0 < C₀ := mul_pos (div_pos (by positivity) hw) ha
    filter_upwards [near,limC.eventually_const_lt pos,self_mem_nhdsWithin] with r h hc hr
    change 1 < mult r
    rw [h]
    linarith [mul_pos (sq_pos_of_pos (show 0 < r from hr)) hc]

section Scaling

open MeasureTheory
variable {P V : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup V]
  [NormedSpace ℝ V] [CompleteSpace V]

private def average (f : P × ℝ → V) (p : P) := ∫ t in (0:ℝ)..1, f (p,t)

omit [CompleteSpace V] in
private theorem average_smooth (f : P × ℝ → V) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (average f) := by
  unfold average
  simp_rw [intervalIntegral.integral_of_le zero_le_one]
  exact ContDiff.parametric_integral (f := fun x t => f (x,t)) isCompact_Icc Ioc_subset_Icc_self
    (measure_Ioc_lt_top.ne) hf

/-- Smooth division in a scalar coordinate, using the average of the
directional derivative on the interval between zero and the argument. -/
private def smoothSlope (f : P × ℝ → V) : P × ℝ → V :=
  average (fun q => fderiv ℝ f (q.1.1,q.2*q.1.2) (0,1))

omit [CompleteSpace V] in
private theorem smoothSlope_smooth (f : P × ℝ → V) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (smoothSlope f) := by
  apply average_smooth
  have hd : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
  have z : ContDiff ℝ ∞ (fun q : (P × ℝ) × ℝ => (q.1.1,q.2*q.1.2)) := by fun_prop
  exact (hd.comp z).clm_apply (g := fun _ => ((0,1) : P × ℝ)) contDiff_const

private theorem smoothSlope_spec (f : P × ℝ → V) (hf : ContDiff ℝ ∞ f) (p : P) (r : ℝ) :
    f (p,r)-f (p,0) = r • smoothSlope f (p,r) := by
  let D (t : ℝ) := fderiv ℝ f (p,t*r) (0,1)
  have hc : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by simp)
  have cD : Continuous D := (hc.comp (show Continuous (fun t : ℝ => (p,t*r)) by fun_prop)).clm_apply
    (g := fun _ => ((0,1) : P × ℝ)) continuous_const
  have hd (t : ℝ) : HasDerivAt (fun t => f (p,t*r)) (r • D t) t := by
    have dz := (hasDerivAt_const t p).prodMk ((hasDerivAt_id t).mul_const r)
    have d := (hf.differentiable (by simp) (p,t*r)).hasFDerivAt.comp_hasDerivAt t dz
    have scale : ((0,r) : P × ℝ) = r • ((0,1) : P × ℝ) := by simp
    simpa only [comp_def,id_eq,one_mul,scale,map_smul] using d
  have eqn := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1) (fun t _ => hd t)
    ((cD.const_smul r).intervalIntegrable 0 1)
  simpa only [one_mul,zero_mul,smoothSlope,average,intervalIntegral.integral_smul] using eqn.symm

private theorem smoothSlope_zero (f : P × ℝ → V) (p : P) :
    smoothSlope f (p,0) = fderiv ℝ f (p,0) (0,1) := by simp [smoothSlope,average]

private theorem divide_power (n : ℕ) (f : P × ℝ → V) (hf : ContDiff ℝ ∞ f) (v : P → V)
    (jet : ∀ p, Tendsto (fun r : ℝ => (r ^ n)⁻¹ • f (p, r)) (𝓝[>] 0) (𝓝 (v p))) :
    ∃ G : P × ℝ → V, ContDiff ℝ ∞ G ∧ (∀ p r, f (p,r) = r^n • G (p,r)) ∧
      ∀ p, G (p,0) = v p := by
  induction n generalizing f with
  | zero =>
    refine ⟨f,hf,by simp,fun p => ?_⟩
    have cont : Continuous (fun r : ℝ => f (p,r)) :=
      hf.continuous.comp (continuous_const.prodMk continuous_id)
    exact tendsto_nhds_unique (cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (by simpa using jet p)
  | succ n ih =>
    have hr : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    have zero (p : P) : f (p,0) = 0 := by
      have h := (hr.pow (n+1)).smul (jet p)
      have lim : Tendsto (fun r : ℝ => f (p,r)) (𝓝[>] 0) (𝓝 0) := by
        apply (by simpa only [id_eq,zero_pow (Nat.succ_ne_zero n),zero_smul] using h :
          Tendsto (fun r : ℝ => r^(n+1) • (r^(n+1))⁻¹ • f (p,r)) (𝓝[>] 0) (𝓝 0)).congr'
        filter_upwards [self_mem_nhdsWithin] with r hpos
        rw [smul_smul,mul_inv_cancel₀ (pow_ne_zero _ (ne_of_gt (show 0 < r from hpos))),one_smul]
      exact tendsto_nhds_unique (hf.continuous.continuousAt.tendsto.comp
        (tendsto_const_nhds.prodMk_nhds hr)) lim
    have spec (p : P) (r : ℝ) : f (p,r) = r • smoothSlope f (p,r) := by
      simpa only [zero,sub_zero] using smoothSlope_spec f hf p r
    obtain ⟨G,cG,hG,zG⟩ := ih (smoothSlope f) (smoothSlope_smooth f hf) (fun p => by
      apply (jet p).congr'
      filter_upwards [self_mem_nhdsWithin] with r hpos
      rw [spec,smul_smul,pow_succ,mul_inv_rev]
      congr 1
      field_simp [ne_of_gt (show 0 < r from hpos)])
    exact ⟨G,cG,fun p r => by rw [spec,hG,smul_smul,pow_succ'],zG⟩

end Scaling

section Cartesian

variable {F : ℝ → Plane → Plane} (M : FlowAssumptions F)

/-- Planar jet of the supplied flow. -/
abbrev J := M.toPlanarJet

private theorem field_expansion :
    ∃ G : (ℝ × Plane) × ℝ → Plane, ContDiff ℝ ∞ G ∧
      (∀ ν z r, F (r^2*ν) (r • z) = r • rotation M.w z+r^2 • (J M).Q z+r^3 • G ((ν,z),r)) ∧
      ∀ ν z, G ((ν,z),0) = (J M).C z + ν • (J M).linearVariation z := by
  let f (p : (ℝ × Plane) × ℝ) := F (p.2^2*p.1.1) (p.2 • p.1.2) -
    p.2 • rotation M.w p.1.2 - p.2^2 • (J M).Q p.1.2
  have hf : ContDiff ℝ ∞ f := by
    have hF := M.smooth.comp (show ContDiff ℝ ∞
      (fun p : (ℝ × Plane) × ℝ => (p.2^2*p.1.1,p.2 • p.1.2)) by fun_prop)
    have hq := (PlanarJet.q_smooth M.f M.g).comp (contDiff_snd.comp contDiff_fst :
      ContDiff ℝ ∞ (fun p : (ℝ × Plane) × ℝ => p.1.2))
    exact (hF.sub (contDiff_snd.smul (show ContDiff ℝ ∞
      (fun p : (ℝ × Plane) × ℝ => rotation M.w p.1.2) by unfold rotation; fun_prop))).sub
      ((contDiff_snd.pow 2).smul hq)
  obtain ⟨G,cG,H,Z⟩ := divide_power 3 f hf _ (fun p => M.jet p.1 p.2)
  exact ⟨G,cG,fun ν z r => by rw [← H]; dsimp [f]; abel,fun ν z => Z (ν,z)⟩

/-- The rotation generator as a continuous linear map. -/
protected def rotationMap (w : ℝ) : Plane →L[ℝ] Plane :=
  ((-w) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod (w • ContinuousLinearMap.fst ℝ ℝ ℝ)

private def rawOrbit (p : Plane × ℝ) : Plane := M.flow (p.2^2*p.1.1) p.1.2 (p.2,0)

private theorem raw_smooth : ContDiff ℝ ∞ (rawOrbit M) :=
  M.flow_smooth.comp (show ContDiff ℝ ∞
    (fun p : Plane × ℝ => ((p.2^2*p.1.1,p.1.2),(p.2,(0:ℝ)))) by fun_prop)

private def scaledOrbit := smoothSlope (rawOrbit M)

private theorem scaled_smooth : ContDiff ℝ ∞ (scaledOrbit M) :=
  smoothSlope_smooth _ (raw_smooth M)

private theorem orbit_scale (ν t r : ℝ) : M.flow (r^2*ν) t (r,0) = r • scaledOrbit M ((ν,t),r) := by
  have h := smoothSlope_spec _ (raw_smooth M) (ν,t) r
  simpa only [rawOrbit,zero_pow (by decide : 2 ≠ 0),zero_mul,show ((0,0):Plane) = 0 from rfl,
    M.fixed,sub_zero,scaledOrbit] using h

private theorem scaled_initial (ν r : ℝ) : scaledOrbit M ((ν,0),r) = (1,0) := by
  have at_pos (x : ℝ) (hx : x ≠ 0) : scaledOrbit M ((ν,0),x) = (1,0) := by
    apply (smul_right_injective _ hx)
    simpa using (orbit_scale M ν 0 x).symm
  rcases eq_or_ne r 0 with rfl | hr
  · have lim := ((scaled_smooth M).continuous.comp
      (show Continuous (fun x : ℝ => ((ν,(0:ℝ)),x)) by fun_prop)).continuousAt (x := 0)
    exact tendsto_nhds_unique_of_eventuallyEq (lim.tendsto.mono_left (nhdsWithin_le_nhds
        (s := Ioi 0)))
      tendsto_const_nhds (by
          filter_upwards [self_mem_nhdsWithin] with x hx; exact at_pos x (ne_of_gt hx))
  · exact at_pos r hr

private def timeDerivative (Y : Plane × ℝ → Plane) (p : Plane × ℝ) : Plane :=
  fderiv ℝ Y p ((0,1),0)

private theorem time_deriv {Y : Plane × ℝ → Plane} (cY : ContDiff ℝ ∞ Y) (ν t r : ℝ) :
    HasDerivAt (fun s => Y ((ν,s),r)) (timeDerivative Y ((ν,t),r)) t := by
  exact (cY.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
    (((hasDerivAt_const t ν).prodMk (hasDerivAt_id t)).prodMk (hasDerivAt_const t r))

private theorem scaled_ode {G : (ℝ × Plane) × ℝ → Plane} (cG : ContDiff ℝ ∞ G)
    (H : ∀ ν z r, F (r ^ 2 * ν) (r • z) = r • rotation M.w z + r ^ 2 • (J M).Q z +
        r ^ 3 • G ((ν, z), r))
    (ν t r : ℝ) :
    let z := scaledOrbit M ((ν,t),r)
    HasDerivAt (fun s => scaledOrbit M ((ν,s),r))
      (rotation M.w z+r • (J M).Q z+r^2 • G ((ν,z),r)) t := by
  let z (x : ℝ) := scaledOrbit M ((ν,t),x)
  let B (x : ℝ) := rotation M.w (z x)+x • (J M).Q (z x)+x^2 • G ((ν,z x),x)
  let D (x : ℝ) := timeDerivative (scaledOrbit M) ((ν,t),x)
  have eqn (x : ℝ) (hx : x ≠ 0) : D x = B x := by
    have deriv₁ := (time_deriv (scaled_smooth M) ν t x).const_smul x
    have deriv₂ := M.ode (x^2*ν) (x,0) t
    have same : (M.flow (x^2*ν) · (x,0)) = fun s => x • scaledOrbit M ((ν,s),x) :=
      funext fun s => orbit_scale M ν s x
    rw [same] at deriv₂
    have h := deriv₁.unique deriv₂
    rw [orbit_scale M ν t x,H] at h
    apply smul_right_injective _ hx
    calc x • D x = _ := h
         _ = x • B x := by dsimp [B,z]; module
  have full : D r = B r := by
    rcases eq_or_ne r 0 with rfl | hr
    · have cz : Continuous z := (scaled_smooth M).continuous.comp (by fun_prop)
      have cD : Continuous D := (((scaled_smooth M).continuous_fderiv (by simp)).comp
        (show Continuous (fun x : ℝ => ((ν,t),x)) by fun_prop)).clm_apply continuous_const
      have cB : Continuous B := by
        dsimp only [B,rotation]
        have cq := (PlanarJet.q_smooth M.f M.g).continuous.comp cz
        change Continuous (fun x => (_,_) + x • quadraticField M.f M.g (z x) + x^2 • G ((ν,z x),x))
        fun_prop (disch := exact cG.continuous)
      exact tendsto_nhds_unique_of_eventuallyEq
        ((cD.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0)))
            ((cB.tendsto 0).mono_left nhdsWithin_le_nhds)
        (by filter_upwards [self_mem_nhdsWithin] with x hx; exact eqn x (ne_of_gt hx))
    · exact eqn r hr
  change HasDerivAt _ (B r) t
  rw [← full]
  exact time_deriv (scaled_smooth M) ν t r

private theorem linear_orbit (ν t : ℝ) : scaledOrbit M ((ν,t),0) = circle 1 M.w t := by
  obtain ⟨G,cG,H,_⟩ := field_expansion M
  have same := ODE_solution_unique_univ (v := fun _ => HopfBifurcation.rotationMap M.w)
      (s := fun _ => univ)
    (fun _ => (HopfBifurcation.rotationMap M.w).lipschitzWith.lipschitzOnWith)
    (f := fun s => scaledOrbit M ((ν,s),0)) (g := circle 1 M.w)
    (fun s => ⟨by
        simpa [HopfBifurcation.rotationMap, rotation] using scaled_ode M cG H ν s 0, mem_univ _⟩)
    (fun s => ⟨HopfBifurcation.circle_derivative 1 M.w s,mem_univ _⟩)
    (show scaledOrbit M ((ν,0),0) = circle 1 M.w 0 by simp [scaled_initial,circle])
  exact congrFun same t

private def criticalParameter := -(J M).a/M.d
private def linearPeriod := 2*Real.pi/M.w

private def sectionPosition (p : Plane × ℝ) := scaledOrbit M ((p.1.2,p.2),p.1.1)

private theorem section_smooth : ContDiff ℝ ∞ (sectionPosition M) :=
  (scaled_smooth M).comp (show ContDiff ℝ ∞ (fun p : Plane × ℝ => ((p.1.2,p.2),p.1.1)) by fun_prop)

private theorem period_phase : M.w * linearPeriod M = 2*Real.pi := by
  unfold linearPeriod; field_simp [M.positive_frequency.ne']

private theorem linear_return (ν : ℝ) : sectionPosition M ((0,ν),linearPeriod M) = (1,0) := by
  simp only [sectionPosition,linear_orbit,circle,period_phase,Real.cos_two_pi,Real.sin_two_pi,
    one_mul]

private theorem section_time :
    let p₀ : Plane := (0,criticalParameter M)
    ∃ T : Plane → ℝ, T p₀ = linearPeriod M ∧ ContDiffAt ℝ 1 T p₀ ∧
      (∀ᶠ p in 𝓝 p₀, (sectionPosition M (p,T p)).2 = 0) ∧
      ∀ᶠ ν in 𝓝 (criticalParameter M), T (0,ν) = linearPeriod M := by
  let p₀ : Plane := (0,criticalParameter M)
  let t₀ := linearPeriod M
  let D (p : Plane × ℝ) := (sectionPosition M p).2
  have cD : ContDiffAt ℝ 1 D (p₀,t₀) := ((section_smooth M).snd.of_le (by simp)).contDiffAt
  have val : D (p₀,t₀) = 0 := congrArg Prod.snd (linear_return M _)
  have partial₂ : fderiv ℝ D (p₀,t₀) (0,1) = M.w := by
    have h := cD.differentiableAt one_ne_zero |>.hasFDerivAt.comp_hasDerivAt t₀
      ((hasDerivAt_const t₀ p₀).prodMk (hasDerivAt_id t₀))
    have eqn : (fun t => D (p₀,t)) = fun t => Real.sin (M.w*t) := by
      funext t; simp [D,p₀,sectionPosition,linear_orbit,circle]
    change HasDerivAt (fun t => D (p₀,t)) _ t₀ at h
    rw [eqn] at h
    exact h.unique (by simpa only [id_eq,one_mul,mul_one,t₀,period_phase,Real.cos_two_pi] using
      (((hasDerivAt_id t₀).const_mul M.w).sin))
  let L := fderiv ℝ D (p₀,t₀) ∘L ContinuousLinearMap.inr ℝ Plane ℝ
  have elem (x : ℝ) : L x = x*M.w := by
    calc L x = L (x • (1:ℝ)) := by simp
         _ = x*L 1 := L.map_smul x 1
         _ = x*M.w := congrArg (x*·) partial₂
  have inv : L.IsInvertible := by
    apply ContinuousLinearMap.IsInvertible.of_inverse (g := M.w⁻¹ • ContinuousLinearMap.id ℝ ℝ)
    all_goals ext; simp [elem,M.positive_frequency.ne']
  let T := cD.implicitFunction one_ne_zero inv
  refine ⟨T, cD.implicitFunction_apply_self one_ne_zero inv,
      cD.contDiffAt_implicitFunction one_ne_zero inv,
    ?_,?_⟩
  · simpa only [val] using cD.eventually_apply_implicitFunction one_ne_zero inv
  · have lim : Tendsto (fun ν : ℝ => (((0:ℝ),ν),t₀)) (𝓝 (criticalParameter M)) (𝓝 (p₀,t₀)) :=
      (tendsto_const_nhds.prodMk_nhds tendsto_id).prodMk_nhds tendsto_const_nhds
    filter_upwards [lim.eventually (cD.eventually_apply_eq_iff_implicitFunction
        one_ne_zero inv)] with ν eqn
    exact eqn.mp ((congrArg Prod.snd (linear_return M ν)).trans val.symm)

private def normalizedPoint (z : Plane) (r : ℝ) : Plane := z-r • (J M).H₂ z-r^2 • (J M).H₃ z

private def normalRemainder (G : (ℝ × Plane) × ℝ → Plane) (p : (ℝ × Plane) × ℝ) : Plane :=
  let z := p.1.2
  let D₂ := fderiv ℝ (J M).H₂ z
  let D₃ := fderiv ℝ (J M).H₃ z
  let Q := (J M).Q z
  G p - D₂ Q - D₃ (rotation M.w z) + rotation M.w ((J M).H₃ z) -
    p.2 • (D₂ (G p) + D₃ Q) - p.2^2 • D₃ (G p)

private theorem normalRemainder_smooth {G : (ℝ × Plane) × ℝ → Plane} (cG : ContDiff ℝ ∞ G) :
    ContDiff ℝ ∞ (normalRemainder M G) := by
  let z (p : (ℝ × Plane) × ℝ) := p.1.2
  have cz : ContDiff ℝ ∞ z := contDiff_snd.comp contDiff_fst
  have c₂ := ((PlanarJet.H₂_smooth M.toPlanarJet).fderiv_right (m := ∞) (by simp)).comp cz
  have c₃ := ((PlanarJet.H₃_smooth M.toPlanarJet).fderiv_right (m := ∞) (by simp)).comp cz
  have cq := (PlanarJet.q_smooth M.f M.g).comp cz
  have cr := (HopfBifurcation.rotationMap M.w).contDiff (n := (∞ : ℕ∞ω))
  exact ((((cG.sub (c₂.clm_apply cq)).sub (c₃.clm_apply (cr.comp cz))).add
    (cr.comp ((PlanarJet.H₃_smooth M.toPlanarJet).comp cz))).sub
    (contDiff_snd.smul ((c₂.clm_apply cG).add (c₃.clm_apply cq)))).sub
    ((contDiff_snd.pow 2).smul (c₃.clm_apply cG))

private theorem normalRemainder_zero {G : (ℝ × Plane) × ℝ → Plane}
    (Z : ∀ ν z, G ((ν, z), 0) = (J M).C z + ν • (J M).linearVariation z) (ν : ℝ) (z : Plane) :
    normalRemainder M G ((ν,z),0) = resonant (J M).a (J M).c z + ν • (J M).linearVariation z := by
  simp only [normalRemainder,Z,zero_smul,zero_pow (by decide : 2 ≠ 0),sub_zero]
  rw [← (J M).cubic_identity M.positive_frequency.ne' z]
  abel

private theorem transform_velocity {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L A B : E →L[ℝ] E) (z h k Q U : E) (r : ℝ) (hom : A (L z) - L h = Q) :
    let v := L z+r • Q+r^2 • U
    v-r • A v-r^2 • B v = L (z-r • h-r^2 • k)+r^2 •
      (U-A Q-B (L z)+L k-r • (A U+B Q)-r^2 • B U) := by
  subst Q
  dsimp only
  simp only [map_add,map_smul,map_sub]
  module

private theorem normalized_velocity (G : (ℝ × Plane) × ℝ → Plane) (ν r : ℝ) (z : Plane) :
    let B := rotation M.w z + r • (J M).Q z + r^2 • G ((ν,z),r)
    B - r • fderiv ℝ (J M).H₂ z B - r^2 • fderiv ℝ (J M).H₃ z B =
      rotation M.w (normalizedPoint M z r) + r^2 • normalRemainder M G ((ν,z),r) :=
  transform_velocity (HopfBifurcation.rotationMap M.w) (fderiv ℝ (J M).H₂ z) (fderiv ℝ (J M).H₃ z) z
    ((J M).H₂ z) ((J M).H₃ z) ((J M).Q z) (G ((ν,z),r)) r
    (quadratic_homological M.positive_frequency.ne' M.f M.g z)

/-- The smooth remainder after rescaling the velocity and removing the quadratic terms. -/
protected theorem FlowAssumptions.normalizedField :
    ∃ G S : (ℝ × Plane) × ℝ → Plane, ContDiff ℝ ∞ G ∧ ContDiff ℝ ∞ S ∧
      (∀ ν z r, F (r^2*ν) (r • z) = r • rotation M.w z+r^2 • (J M).Q z+r^3 • G ((ν,z),r)) ∧
      (∀ ν z r, let B := rotation M.w z + r • (J M).Q z + r^2 • G ((ν,z),r)
        B - r • fderiv ℝ (J M).H₂ z B - r^2 • fderiv ℝ (J M).H₃ z B =
          rotation M.w (z-r • (J M).H₂ z-r^2 • (J M).H₃ z) + r^2 • S ((ν,z),r)) ∧
      ∀ ν z, S ((ν,z),0) = resonant (J M).a (J M).c z + ν • (J M).linearVariation z := by
  obtain ⟨G,cG,H,Z⟩ := field_expansion M
  exact ⟨G,normalRemainder M G,cG,normalRemainder_smooth M cG,H,
    fun ν z r => normalized_velocity M G ν r z,normalRemainder_zero M Z⟩

private def dot (x y : Plane) := x.1*y.1+x.2*y.2

private theorem dot_rotation (z : Plane) (w : ℝ) : dot z (rotation w z) = 0 := by
  simp [dot,rotation]; ring

private theorem energy_density_zero {G : (ℝ × Plane) × ℝ → Plane}
    (Z : ∀ ν z, G ((ν, z), 0) = (J M).C z + ν • (J M).linearVariation z) (ν t : ℝ) :
    let z := scaledOrbit M ((ν,t),0)
    dot (normalizedPoint M z 0) (normalRemainder M G ((ν,z),0)) = (J M).a+ν*(M.d+
      M.diagonalShear*((circle 1 M.w t).1^2-(circle 1 M.w t).2^2)+
      2*M.offDiagonalShear*(circle 1 M.w t).1*(circle 1 M.w t).2) := by
  dsimp only
  rw [linear_orbit,normalRemainder_zero M Z]
  let v := circle 1 M.w t
  have unit : v.1^2+v.2^2 = 1 := by simpa [radiusSq] using HopfBifurcation.circle_radius 1 M.w t
  change dot (normalizedPoint M v 0) (resonant _ _ v + ν • (J M).linearVariation v) = _
  simp only [normalizedPoint, zero_smul, zero_pow (by decide : (2:ℕ) ≠ 0), sub_zero,
      resonant, unit, one_mul,
    dot, PlanarJet.linearVariation, rotation, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
        Prod.smul_snd, smul_eq_mul]
  change _ = (J M).a+ν*((J M).d+(J M).diagonalShear*(v.1^2-v.2^2)+
    2*(J M).offDiagonalShear*v.1*v.2)
  linear_combination ((J M).a+ν*(J M).d)*unit

private def energyDensity (G : (ℝ × Plane) × ℝ → Plane) (p : Plane × ℝ) : ℝ :=
  let z := sectionPosition M p
  2*dot (normalizedPoint M z p.1.1) (normalRemainder M G ((p.1.2,z),p.1.1))

private theorem density_smooth {G : (ℝ × Plane) × ℝ → Plane} (cG : ContDiff ℝ ∞ G) :
    ContDiff ℝ ∞ (energyDensity M G) := by
  let z := sectionPosition M
  have cz : ContDiff ℝ ∞ z := section_smooth M
  have c₂ := (PlanarJet.H₂_smooth M.toPlanarJet).comp cz
  have c₃ := (PlanarJet.H₃_smooth M.toPlanarJet).comp cz
  have cn := (normalRemainder_smooth M cG).comp
    (show ContDiff ℝ ∞ (fun p : Plane × ℝ => ((p.1.2,z p),p.1.1)) by fun_prop)
  have cw : ContDiff ℝ ∞ (fun p : Plane × ℝ => normalizedPoint M (z p) p.1.1) :=
    (cz.sub ((contDiff_fst.comp contDiff_fst).smul c₂)).sub
      (((contDiff_fst.comp contDiff_fst).pow 2).smul c₃)
  exact (((cw.fst.mul cn.fst).add (cw.snd.mul cn.snd)).const_smul (2:ℝ))

private def energyIntegral (G : (ℝ × Plane) × ℝ → Plane) (p : Plane × ℝ) : ℝ :=
  p.2 * average (fun q : (Plane × ℝ) × ℝ => energyDensity M G (q.1.1,q.2*q.1.2)) p

private theorem energyIntegral_smooth {G : (ℝ × Plane) × ℝ → Plane} (cG : ContDiff ℝ ∞ G) :
    ContDiff ℝ ∞ (energyIntegral M G) :=
  contDiff_snd.mul (average_smooth _ ((density_smooth M cG).comp
    (show ContDiff ℝ ∞ (fun q : (Plane × ℝ) × ℝ => (q.1.1,q.2*q.1.2)) by fun_prop)))

private theorem energyIntegral_zero {G : (ℝ × Plane) × ℝ → Plane}
    (Z : ∀ ν z, G ((ν, z), 0) = (J M).C z + ν • (J M).linearVariation z) (ν : ℝ) :
    energyIntegral M G ((0,ν),linearPeriod M) = linearPeriod M*(2*((J M).a+ν*M.d)) := by
  let T := linearPeriod M
  let x (s : ℝ) := Real.cos (M.w*(s*T))
  let y (s : ℝ) := Real.sin (M.w*(s*T))
  let h (s : ℝ) := 2*(((J M).a+ν*M.d)*T*s+
    ν*(M.diagonalShear*x s*y s+M.offDiagonalShear*y s^2)/M.w)
  have de (s : ℝ) : HasDerivAt h (T*energyDensity M G ((0,ν),s*T)) s := by
    have du := ((hasDerivAt_id s).mul_const T).const_mul M.w
    have dx := du.cos
    have dy := du.sin
    have dh := (((hasDerivAt_id s).const_mul (((J M).a+ν*M.d)*T)).add
      (((((dx.const_mul M.diagonalShear).mul dy).add ((dy.pow 2).const_mul
          M.offDiagonalShear)).const_mul ν).div_const M.w)).const_mul 2
    convert dh using 1
    · rfl
    · dsimp only [energyDensity,sectionPosition]
      rw [energy_density_zero M Z]
      dsimp [circle,id_eq]
      field_simp [M.positive_frequency.ne']
      ring
  have cont : Continuous (fun s => T*energyDensity M G ((0,ν),s*T)) := by
    have _eqn (s : ℝ) := energy_density_zero M Z ν (s*T)
    simp only [energyDensity,sectionPosition,energy_density_zero M Z,circle]
    fun_prop
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1) (fun s _ => de s)
    (cont.intervalIntegrable 0 1)
  rw [intervalIntegral.integral_const_mul] at e
  change T*(∫ s in (0:ℝ)..1,energyDensity M G ((0,ν),s*T)) = _
  rw [e]
  simp [h,x,y,T,period_phase]
  ring

private theorem energy_change {G : (ℝ × Plane) × ℝ → Plane} (cG : ContDiff ℝ ∞ G)
    (H : ∀ ν z r, F (r ^ 2 * ν) (r • z) = r • rotation M.w z + r ^ 2 • (J M).Q z +
        r ^ 3 • G ((ν, z), r))
    (ν r T : ℝ) :
    radiusSq (normalizedPoint M (sectionPosition M ((r,ν),T)) r) -
      radiusSq (normalizedPoint M (1,0) r) = r^2*energyIntegral M G ((r,ν),T) := by
  let z (s : ℝ) := scaledOrbit M ((ν,s),r)
  let W (s : ℝ) := normalizedPoint M (z s) r
  let S (s : ℝ) := normalRemainder M G ((ν,z s),r)
  have hW (s : ℝ) : HasDerivAt W (rotation M.w (W s)+r^2 • S s) s := by
    have dz := scaled_ode M cG H ν s r
    have dh := (dz.sub (((PlanarJet.H₂_smooth M.toPlanarJet).differentiable
        (by simp) _).hasFDerivAt.comp_hasDerivAt s dz
      |>.const_smul r)).sub (((PlanarJet.H₃_smooth M.toPlanarJet).differentiable
          (by simp) _).hasFDerivAt.comp_hasDerivAt s dz
      |>.const_smul (r^2))
    rw [← normalized_velocity M G ν r (z s)]
    exact dh
  have he (s : ℝ) : HasDerivAt (fun t => radiusSq (W t)) (r^2*energyDensity M G ((r,ν),s)) s := by
    have dx := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s (hW s)
    have dy := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s (hW s)
    convert (dx.pow 2).add (dy.pow 2) using 1
    · rfl
    · change r^2*(2*((W s).1*(S s).1+(W s).2*(S s).2)) = _
      simp [rotation]
      ring
  have f (t : ℝ) : HasDerivAt (fun t => radiusSq (W (t*T)))
      ((r^2*T)*energyDensity M G ((r,ν),t*T)) t := by
    convert (he (t*T)).comp t ((hasDerivAt_id t).mul_const T) using 1
    · rfl
    · ring
  have hc := (density_smooth M cG).continuous.comp
    (show Continuous (fun t : ℝ => ((r,ν),t*T)) by fun_prop)
  have eqn := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
    (fun t _ => f t) ((hc.const_mul (r^2*T)).intervalIntegrable 0 1)
  simp only [one_mul,zero_mul,intervalIntegral.integral_const_mul] at eqn
  change radiusSq (W T) - _ = _
  rw [show normalizedPoint M (1,0) r = W 0 by simp [W,z,scaled_initial],← eqn]
  unfold energyIntegral average
  ring

private def axisEnergy (p : Plane) := radiusSq (normalizedPoint M (1+p.2,0) p.1)

private theorem axisEnergy_smooth : ContDiff ℝ ∞ (axisEnergy M) := by
  let z (p : Plane) : Plane := (1+p.2,0)
  have cz : ContDiff ℝ ∞ z := by unfold z; fun_prop
  have h := (cz.sub (contDiff_fst.smul ((PlanarJet.H₂_smooth M.toPlanarJet).comp cz))).sub
    ((contDiff_fst.pow 2).smul ((PlanarJet.H₃_smooth M.toPlanarJet).comp cz))
  exact (h.fst.pow 2).add (h.snd.pow 2)

private theorem axis_slope : smoothSlope (axisEnergy M) (0,0) = 2 := by
  rw [smoothSlope_zero]
  have h := ((axisEnergy_smooth M).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt
    (0:ℝ) ((hasDerivAt_const 0 (0:ℝ)).prodMk (hasDerivAt_id 0))
  change HasDerivAt (fun t => axisEnergy M (0,t)) _ 0 at h
  have eqn : (fun t => axisEnergy M (0,t)) = fun t => (1+t)^2 := by
    funext t; simp [axisEnergy,normalizedPoint,radiusSq]
  rw [eqn] at h
  apply h.unique
  convert (((hasDerivAt_id (0:ℝ)).const_add 1).pow 2) using 1
  · rfl
  · norm_num

/-- Construction of a smooth divided return displacement by integrating the
rate of change of the squared normal-form radius along the original flow. -/
private theorem cartesian_section :
    let p₀ : Plane := (0,criticalParameter M)
    ∃ T D : Plane → ℝ, T p₀ = linearPeriod M ∧ ContDiffAt ℝ 1 T p₀ ∧ ContDiffAt ℝ 1 D p₀ ∧
      (∀ᶠ ν in 𝓝 (criticalParameter M), D (0,ν) = linearPeriod M*((J M).a+ν*M.d)) ∧
      ∀ᶠ p in 𝓝 p₀, M.flow (p.1^2*p.2) (T p) (p.1,0) = (p.1+p.1^3*D p,0) := by
  let p₀ : Plane := (0,criticalParameter M)
  obtain ⟨G,cG,H,Z⟩ := field_expansion M
  obtain ⟨T,t₀,cT,hit,axisT⟩ := section_time M
  let X (p : Plane) := sectionPosition M (p,T p)
  let b (p : Plane) := (X p).1
  let A (p : Plane) := smoothSlope (axisEnergy M) (p.1,b p-1)
  let E (p : Plane) := energyIntegral M G (p,T p)
  let D (p : Plane) := E p / A p
  have xb : X p₀ = (1,0) := by dsimp [X,p₀]; rw [t₀]; exact linear_return M _
  have a₀ : A p₀ = 2 := by dsimp only [A,b]; rw [xb]; simpa [p₀] using axis_slope M
  have cX : ContDiffAt ℝ 1 X p₀ := (((section_smooth M).of_le (by simp : (1:ℕ∞ω) ≤
      ∞)).contDiffAt).comp p₀
    (contDiffAt_id.prodMk cT)
  have cA : ContDiffAt ℝ 1 A p₀ := (((smoothSlope_smooth _ (axisEnergy_smooth M)).of_le
    (by simp : (1:ℕ∞ω) ≤ ∞)).contDiffAt).comp p₀ (contDiffAt_fst.prodMk
        (cX.fst.sub contDiffAt_const))
  have cE : ContDiffAt ℝ 1 E p₀ := (((energyIntegral_smooth M cG).of_le
    (by simp : (1:ℕ∞ω) ≤ ∞)).contDiffAt).comp p₀ (contDiffAt_id.prodMk cT)
  refine ⟨T,D,t₀,cT,cE.div cA (by rw [a₀]; norm_num),?_,?_⟩
  · filter_upwards [axisT] with ν hv
    have xν : X (0,ν) = (1,0) := by dsimp [X]; rw [hv,linear_return]
    dsimp only [D,E,A,b]
    rw [hv,energyIntegral_zero M Z,xν]
    simp only [sub_self,axis_slope]
    ring
  · filter_upwards [hit, cA.continuousAt.eventually_ne (show A p₀ ≠ 0 by
      rw [a₀]; norm_num)] with p hp hn
    have x : X p = (b p,0) := Prod.ext rfl hp
    have changeE := energy_change M cG H p.2 p.1 (T p)
    change radiusSq (normalizedPoint M (X p) p.1) - _ = p.1^2*E p at changeE
    rw [x] at changeE
    have slopeE := smoothSlope_spec _ (axisEnergy_smooth M) p.1 (b p-1)
    change axisEnergy M (p.1,b p-1) - axisEnergy M (p.1,0) = (b p-1)*A p at slopeE
    have e : (b p-1)*A p = p.1^2*E p := by
      rw [← slopeE]; simpa [axisEnergy] using changeE
    have scale : b p-1 = p.1^2*D p := by
      dsimp only [D]; rw [← mul_div_assoc,← e,mul_div_cancel_right₀ _ hn]
    rw [orbit_scale]
    change p.1 • X p = _
    rw [x]
    apply Prod.ext
    · change p.1*b p = _
      linear_combination p.1*scale
    · simp

/-- The true return map and its nonconstant periodic branch. The parameter
is r²q(r), the transverse multiplier is the derivative at fixed parameter,
and the period is measured in the original time variable. -/
protected theorem FlowAssumptions.returnMap :
    ∃ (q : ℝ → ℝ) (T : Plane → ℝ) (P : ℝ → ℝ → ℝ),
      q 0 = -(J M).a/M.d ∧ ContDiffAt ℝ 1 q 0 ∧
      T (0,-(J M).a/M.d) = 2*Real.pi/M.w ∧ ContDiffAt ℝ 1 T (0,-(J M).a/M.d) ∧
      Tendsto (fun r => T (r,q r)) (𝓝 0) (𝓝 (2*Real.pi/M.w)) ∧
      (∀ᶠ p : Plane in 𝓝 (0,-(J M).a/M.d), p.1 ≠ 0 →
        M.flow (p.1^2*p.2) (T p) (p.1,0) = (P (p.1^2*p.2) p.1,0)) ∧
      (∀ᶠ r in 𝓝[>] (0:ℝ), P (r^2*q r) r = r ∧ BendixsonDulac.IsPeriodicOrbit
        (F (r^2*q r)) (M.flow (r^2*q r) · (r,0)) (T (r,q r))) ∧
      Tendsto (fun r => (deriv (P (r^2*q r)) r-1)/r^2) (𝓝[>] 0)
        (𝓝 (4*Real.pi/M.w*(J M).a)) ∧
      ((J M).a < 0 → ∀ᶠ r in 𝓝[>] (0:ℝ), |deriv (P (r^2*q r)) r| < 1) ∧
      (0 < (J M).a → ∀ᶠ r in 𝓝[>] (0:ℝ), 1 < deriv (P (r^2*q r)) r) := by
  let ν₀ := criticalParameter M
  let T₀ := linearPeriod M
  have pos : 0 < T₀ := div_pos (by positivity) M.positive_frequency
  obtain ⟨T,D,hT,cT,cD,slice,hit⟩ := cartesian_section M
  have base : D (0,ν₀) = 0 := by
    rw [slice.self_of_nhds]
    simp [criticalParameter,M.crossing]
  have partial₂ : fderiv ℝ D (0,ν₀) (0,1) = T₀*M.d := by
    have h := cD.differentiableAt one_ne_zero |>.hasFDerivAt.comp_hasDerivAt ν₀
      ((hasDerivAt_const ν₀ (0:ℝ)).prodMk (hasDerivAt_id ν₀))
    change HasDerivAt (fun ν => D (0,ν)) _ ν₀ at h
    have h' := h.congr_of_eventuallyEq (slice.mono fun _ e => e.symm)
    exact h'.unique (by simpa using ((((hasDerivAt_id ν₀).mul_const M.d).const_add
      ((J M).a)).const_mul T₀))
  obtain ⟨q, hq, cq, root⟩ := HopfBifurcation.scalar_implicit cD
      (mul_ne_zero pos.ne' M.crossing) base partial₂
  have qlim : Tendsto q (𝓝 0) (𝓝 ν₀) := by simpa only [hq] using cq.continuousAt.tendsto
  have lim : Tendsto (fun r : ℝ => (r,q r)) (𝓝 0) (𝓝 (0,ν₀)) := tendsto_id.prodMk_nhds qlim
  have tlim : Tendsto (fun r => T (r,q r)) (𝓝 0) (𝓝 T₀) := by
    simpa only [comp_def,hT,T₀] using cT.continuousAt.tendsto.comp lim
  refine ⟨q, T, returnRadius D, hq, cq, hT, cT, tlim, ?_, ?_,
      section_multiplier D M.positive_frequency M.crossing
    cD partial₂ qlim root⟩
  · filter_upwards [hit] with p hp
    intro hr
    simpa only [returnRadius,mul_div_cancel_left₀ _ (pow_ne_zero 2 hr),Prod.mk.eta] using hp
  · let halfT := Real.pi/M.w
    have halfPhase : M.w*halfT = Real.pi := by unfold halfT; field_simp [M.positive_frequency.ne']
    have halfValue : (scaledOrbit M ((ν₀, halfT), 0)).1 = -1 := by
        simp [linear_orbit, circle, halfPhase]
    have turnlim : Tendsto (fun r => (scaledOrbit M ((q r,halfT),r)).1) (𝓝 0) (𝓝 (-1)) := by
      rw [← halfValue]
      exact (scaled_smooth M).continuous.fst.continuousAt.tendsto.comp
        ((qlim.prodMk_nhds tendsto_const_nhds).prodMk_nhds tendsto_id)
    have near := ((lim.eventually hit).and root).and ((tlim.eventually_const_lt pos).and
      (turnlim.eventually_lt_const (by norm_num : (-1:ℝ) < 0)))
    filter_upwards [near.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with r h hr
    have hr' : 0 < r := hr
    have ret : M.flow (r^2*q r) (T (r, q r)) (r, 0) = (r, 0) := by
        simpa only [h.1.2, mul_zero, add_zero] using h.1.1
    refine ⟨by simp [returnRadius,mul_div_cancel_left₀ _ (pow_ne_zero 2 hr'.ne'),h.1.2],
      M.ode _ _,h.2.1,fun t => by rw [Flow.map_add,ret],halfT,0,?_⟩
    rw [Flow.map_zero_apply,orbit_scale]
    intro eqn
    have eq₁ := congrArg Prod.fst eqn
    change r*(scaledOrbit M ((q r,halfT),r)).1 = r at eq₁
    linarith [mul_neg_of_pos_of_neg hr' h.2.2]

end Cartesian

/-- Small cycles have a unique intersection with the positive horizontal section. -/
protected theorem cycle_axis_unique {F : ℝ → Plane → Plane} (M : FlowAssumptions F)
    (B : HopfBranch F M.toPlanarJet) (flow : ∀ μ r t, B.trajectory μ r t = M.flow μ t (r, 0)) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ t, let p := B.trajectory (r^2*B.q r) r t
      0 ≤ p.1 → p.2 = 0 → p = (r,0) := by
  let T₀ := 2*Real.pi/M.w
  have hT₀ : 0 < T₀ := div_pos (by positivity) M.positive_frequency
  let b := (3/4:ℝ)*T₀
  have _hb : 0 < b := mul_pos (by norm_num) hT₀
  let Y (p : Plane × ℝ) := scaledOrbit M ((p.1.1,p.2),p.1.2)
  let D (p : Plane × ℝ) := (Y p).2
  let L := smoothSlope D
  have cY : ContDiff ℝ ∞ Y := (scaled_smooth M).comp
    (show ContDiff ℝ ∞ (fun p : Plane × ℝ => ((p.1.1,p.2),p.1.2)) by fun_prop)
  have cD : ContDiff ℝ ∞ D := cY.snd
  have cL := (smoothSlope_smooth D cD).continuous
  have base : L ((B.q 0,0),0) = M.w := by
    rw [show L ((B.q 0,0),0) = _ from smoothSlope_zero D _]
    have der := (cD.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt (0:ℝ)
      ((hasDerivAt_const (0:ℝ) (B.q 0,(0:ℝ))).prodMk (hasDerivAt_id 0))
    have eqn : D ∘ (fun t : ℝ => ((B.q 0,(0:ℝ)),t)) = fun t => Real.sin (M.w*t) := by
      funext t; simp [D,Y,linear_orbit,circle]
    simp only [id_eq] at der
    rw [eqn] at der
    exact der.unique (by simpa using ((hasDerivAt_id (0:ℝ)).const_mul M.w).sin)
  let U := {p : Plane × ℝ | (Y p).1 < 0 ∨ D p ≠ 0 ∨ L p ≠ 0}
  have op : IsOpen U := (isOpen_lt cY.continuous.fst continuous_const).union
    ((isOpen_ne_fun cD.continuous continuous_const).union (isOpen_ne_fun cL continuous_const))
  have cover : ∀ᶠ p in 𝓝 (B.q 0,(0:ℝ)), ∀ t ∈ Icc (-b) b, (p,t) ∈ U := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro t ht
    apply op.mem_nhds
    change (Y ((B.q 0,0),t)).1 < 0 ∨ D ((B.q 0,0),t) ≠ 0 ∨ L ((B.q 0,0),t) ≠ 0
    simp only [Y,D,linear_orbit,circle,one_mul]
    by_cases hs : Real.sin (M.w*t) = 0
    · rcases Real.sin_eq_zero_iff_cos_eq.mp hs with hc | hc
      · have W : M.w*b = (3/2:ℝ)*Real.pi := by
          dsimp [b, T₀]; field_simp [M.positive_frequency.ne']; ring
        have phase := (Real.cos_eq_one_iff_of_lt_of_lt
          (show -(2*Real.pi) < M.w*t by
            have := mul_le_mul_of_nonneg_left ht.1 M.positive_frequency.le
            rw [mul_neg,W] at this; linarith [Real.pi_pos])
          (show M.w*t < 2*Real.pi by
            have := mul_le_mul_of_nonneg_left ht.2 M.positive_frequency.le
            rw [W] at this; linarith [Real.pi_pos])).mp hc
        have t₀ := (mul_eq_zero.mp phase).resolve_left M.positive_frequency.ne'
        exact Or.inr (Or.inr (by rw [t₀,base]; exact M.positive_frequency.ne'))
      · exact Or.inl (by rw [hc]; norm_num)
    · exact Or.inr (Or.inl hs)
  have qlim := B.regular.continuousAt.tendsto.prodMk_nhds (tendsto_id (α := ℝ) (x := 𝓝 0))
  have half_bound := B.period_limit.eventually_lt_const (show T₀ < 2*b by dsimp [b]; linarith)
  filter_upwards [(qlim.eventually cover).filter_mono nhdsWithin_le_nhds,
      half_bound.filter_mono nhdsWithin_le_nhds,
    B.cycle,self_mem_nhdsWithin] with r hu hT hc hr
  have pos : 0 < r := hr
  let T := B.time (r,B.q r)
  intro t
  let u := toIcoMod hc.2.positive (-T/2) t
  have mem := toIcoMod_mem_Ico hc.2.positive (-T/2) t
  have ubd : u ∈ Icc (-b) b := by
    change -T/2 ≤ u ∧ u < -T/2+T at mem
    change T < 2*b at hT
    constructor <;> linarith [mem.1,mem.2]
  let μ := r^2*B.q r
  have periodic : B.trajectory μ r u = B.trajectory μ r t := hc.2.periodic.sub_zsmul_eq
      (toIcoDiv hc.2.positive (-T/2) t)
  rw [← periodic]
  have scale : B.trajectory μ r u = r • Y ((B.q r,r),u) := (flow ..).trans (orbit_scale M ..)
  dsimp only
  intro x y
  rw [scale] at x y
  change 0 ≤ r*(Y ((B.q r,r),u)).1 at x
  change r*D ((B.q r,r),u) = 0 at y
  have dz := (mul_eq_zero.mp y).resolve_left pos.ne'
  rcases hu u ubd with neg | nz | slope
  · exact ((mul_neg_of_pos_of_neg pos neg).not_ge x).elim
  · exact (nz dz).elim
  · have spec := smoothSlope_spec D cD (B.q r,r) u
    have origin : D ((B.q r,r),0) = 0 := congrArg Prod.snd (scaled_initial M (B.q r) r)
    rw [dz,origin,sub_zero] at spec
    change 0 = u*L ((B.q r,r),u) at spec
    rw [(mul_eq_zero.mp spec.symm).resolve_right slope,B.initial]

variable {F : ℝ → Plane → Plane}

/-- The parameter side and square-root amplitude, including negative
crossing speeds. The sign is expressed as a positive product. -/
theorem branch_direction {J : PlanarJet} (B : HopfBranch F J) (hd : J.d ≠ 0) (ha : J.a ≠ 0) :
    (∀ᶠ r in 𝓝[>] (0:ℝ), 0 < (r^2*B.q r)*(-J.a/J.d)) ∧
      Tendsto (fun r => r/Real.sqrt |r^2*B.q r|) (𝓝[>] 0) (𝓝 (Real.sqrt |J.d/J.a|)) := by
  have lim : Tendsto B.q (𝓝[>] 0) (𝓝 (-J.a/J.d)) := by
    simpa only [B.parameter] using B.regular.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have nz := div_ne_zero (neg_ne_zero.mpr ha) hd
  constructor
  · filter_upwards [(lim.mul_const (-J.a/J.d)).eventually_const_lt (mul_self_pos.mpr nz),
      self_mem_nhdsWithin] with r hr pos
    rw [mul_assoc]; exact mul_pos (sq_pos_of_pos pos) hr
  · have h := (lim.abs.sqrt).inv₀ (Real.sqrt_ne_zero'.mpr (abs_pos.mpr nz))
    rw [← Real.sqrt_inv,← abs_inv,neg_div,inv_neg,abs_neg,inv_div] at h
    apply h.congr'
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hr' : 0 < r := hr
    rw [abs_mul,abs_of_nonneg (sq_nonneg r),Real.sqrt_mul (sq_nonneg r),Real.sqrt_sq hr'.le]
    field_simp

end FormalChem.Dynamics.HopfBifurcation
