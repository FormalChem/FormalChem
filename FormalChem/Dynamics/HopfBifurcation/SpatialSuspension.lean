module

public import FormalChem.Dynamics.HopfBifurcation.ReturnMap

/-!
# A smooth spatial suspension with a frozen parameter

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

section SpatialSuspension

open CenterManifold Real
open scoped NNReal RealInnerProductSpace BoundedContinuousFunction

private abbrev frequency := 2*Real.pi

private def radialGain (p : ℝ × Plane) : ℝ :=
  smoothTransition (2-p.1^2-radiusSq p.2)*(p.1-radiusSq p.2)

private def radialForcing (p : ℝ × Plane) : ℝ × Plane := (0,radialGain p • p.2)

/-- A smooth supercritical velocity with compactly supported radial perturbation. -/
@[no_expose] def spatialReduced (a μ : ℝ) (z : Plane) : Plane :=
  rotation frequency z + a • (radialForcing (μ,z)).2

private theorem gain_smooth : ContDiff ℝ ∞ radialGain := by
  unfold radialGain radiusSq
  have _c : ContDiff ℝ ∞ smoothTransition := smoothTransition.contDiff
  fun_prop

private theorem forcing_smooth : ContDiff ℝ ∞ radialForcing :=
  contDiff_const.prodMk (gain_smooth.smul contDiff_snd)

private theorem forcing_compact : HasCompactSupport radialForcing := by
  apply HasCompactSupport.intro (isCompact_Icc (a := ((-2:ℝ),((-2,-2):Plane)))
    (b := ((2:ℝ),((2,2):Plane))))
  intro p hp
  have bound : 2-p.1^2-radiusSq p.2 ≤ 0 := by
    by_contra! H
    apply hp
    simp only [radiusSq] at H
    constructor <;> constructor
    · nlinarith [sq_nonneg p.2.1,sq_nonneg p.2.2,sq_nonneg (p.1+1)]
    · constructor <;> nlinarith [sq_nonneg p.1,sq_nonneg p.2.1,sq_nonneg p.2.2,
        sq_nonneg (p.2.1+1),sq_nonneg (p.2.2+1)]
    · nlinarith [sq_nonneg p.2.1,sq_nonneg p.2.2,sq_nonneg (p.1-1)]
    · constructor <;> nlinarith [sq_nonneg p.1,sq_nonneg p.2.1,sq_nonneg p.2.2,
        sq_nonneg (p.2.1-1),sq_nonneg (p.2.2-1)]
  simp [radialForcing,radialGain,smoothTransition.zero_of_nonpos bound,Prod.zero_eq_mk]

private theorem forcing_flat : HasFDerivAt radialForcing (0 : (ℝ × Plane) →L[ℝ] (ℝ × Plane)) 0 := by
  have h := (gain_smooth.differentiable (by simp) (0 : ℝ × Plane)).hasFDerivAt.smul
    (hasFDerivAt_snd (𝕜 := ℝ) (p := (0:ℝ × Plane)))
  have h₀ : radialGain 0 = 0 := by simp [radialGain,radiusSq]
  have H := (hasFDerivAt_const (0:ℝ) (0:ℝ × Plane)).prodMk h
  change HasFDerivAt radialForcing _ 0 at H
  convert H using 1
  ext <;> simp [h₀]

private def planarRotation (t : ℝ) : Plane →L[ℝ] Plane :=
  let x := ContinuousLinearMap.fst ℝ ℝ ℝ
  let y := ContinuousLinearMap.snd ℝ ℝ ℝ
  let c := Real.cos (frequency*t)
  let s := Real.sin (frequency*t)
  (c • x-s • y).prod (s • x+c • y)

private def turn (t : ℝ) : (ℝ × Plane) →L[ℝ] (ℝ × Plane) :=
  (ContinuousLinearMap.id ℝ ℝ).prodMap (planarRotation t)

private def angular : (ℝ × Plane) →L[ℝ] (ℝ × Plane) :=
  (0 : ℝ →L[ℝ] ℝ).prodMap (HopfBifurcation.rotationMap frequency)

private theorem turn_zero (p : ℝ × Plane) : turn 0 p = p := by
  ext <;> simp [turn,planarRotation]

private theorem turn_back_one (p : ℝ × Plane) : turn (-1) p = p := by
  ext <;> simp [turn,planarRotation,frequency]

private theorem turn_smooth : ContDiff ℝ ∞ (fun p : ℝ × (ℝ × Plane) => turn p.1 p.2) := by
  change ContDiff ℝ ∞ (fun p : ℝ × (ℝ × Plane) => (p.2.1,
    (Real.cos (frequency*p.1)*p.2.2.1-Real.sin (frequency*p.1)*p.2.2.2,
     Real.sin (frequency*p.1)*p.2.2.1+Real.cos (frequency*p.1)*p.2.2.2)))
  fun_prop

private theorem turn_deriv {p : ℝ → ℝ × Plane} {v : ℝ × Plane} {t : ℝ} (dp : HasDerivAt p v t) :
    HasDerivAt (fun s => turn s (p s)) (angular (turn t (p t))+turn t v) t := by
  have dμ := (ContinuousLinearMap.fst ℝ ℝ Plane).hasFDerivAt.comp_hasDerivAt t dp
  have dz := (ContinuousLinearMap.snd ℝ ℝ Plane).hasFDerivAt.comp_hasDerivAt t dp
  have dx := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t dz
  have dy := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t dz
  have dc := ((hasDerivAt_id t).const_mul frequency).cos
  have ds := ((hasDerivAt_id t).const_mul frequency).sin
  convert dμ.prodMk (((dc.mul dx).sub (ds.mul dy)).prodMk ((ds.mul dx).add (dc.mul dy))) using 1
  all_goals ext <;> simp [turn,planarRotation,angular,HopfBifurcation.rotationMap,comp_def] <;> ring

private theorem turn_forcing (t : ℝ) (p : ℝ × Plane) :
    turn t (radialForcing p) = radialForcing (turn t p) := by
  have hr : radiusSq (planarRotation t p.2) = radiusSq p.2 := by
    simp [radiusSq,planarRotation]
    linear_combination (p.2.1^2+p.2.2^2)*(Real.sin_sq_add_cos_sq (frequency*t))
  have hg : radialGain (turn t p) = radialGain p := by
    change smoothTransition (2-p.1^2-radiusSq (planarRotation t p.2)) *
      (p.1-radiusSq (planarRotation t p.2)) = radialGain p
    rw [hr]; rfl
  refine Prod.ext rfl ?_
  change planarRotation t (radialGain p • p.2) = radialGain (turn t p) • planarRotation t p.2
  rw [hg,map_smul]

private theorem spatial_center_flow (a : ℝ) :
    ∃ Φ : Flow ℝ (ℝ × Plane), ContDiff ℝ ∞ Φ.toFun.uncurry ∧
      ∀ p t, HasDerivAt (Φ · p) (angular (Φ t p)+a • radialForcing (Φ t p)) t := by
  have cs : ContDiff ℝ ∞ (fun p => a • radialForcing p) := forcing_smooth.const_smul a
  have supp : HasCompactSupport (fun p => a • radialForcing p) :=
    forcing_compact.comp_left (g := (a • ·)) (smul_zero a)
  obtain ⟨Q,cQ,ode⟩ := HopfBifurcation.compact_field_flow (fun p => a • radialForcing p)
    cs supp
  let φ (t : ℝ) (p : ℝ × Plane) := turn t (Q t p)
  have init (p) : φ 0 p = p := by simp only [φ,Flow.map_zero_apply,turn_zero]
  have sm : ContDiff ℝ ∞ φ.uncurry := turn_smooth.comp (contDiff_fst.prodMk cQ)
  have der (p t) : HasDerivAt (φ · p) (angular (φ t p)+a • radialForcing (φ t p)) t := by
    simpa only [φ,map_smul,turn_forcing] using turn_deriv (ode p t)
  obtain ⟨L,lip⟩ := ContDiff.lipschitzWith_of_hasCompactSupport supp cs (by simp)
  have law (s t p) : φ (s+t) p = φ s (φ t p) := by
    have eqn := ODE_solution_unique_univ (s := fun _ => univ)
      (v := fun _ x => angular x+a • radialForcing x) (t₀ := 0)
      (f := fun u => φ (u+t) p) (g := (φ · (φ t p)))
      (fun _ => (angular.lipschitzWith.add lip).lipschitzOnWith)
      (fun u => ⟨by simpa [comp_def] using
        (der p (u+t)).scomp u ((hasDerivAt_id u).add_const t),trivial⟩)
      (fun u => ⟨der _ u,trivial⟩) (by simp [init])
    exact congrFun eqn s
  exact ⟨⟨φ,sm.continuous,law,init⟩,sm,der⟩


/-- The reduced spatial family has radial coefficient `-a`. -/
protected theorem spatial_reduced_model {a : ℝ} (ha : 0 < a) :
    ∃ N : HopfBifurcation.HopfBifurcationModel (spatialReduced a), N.toPlanarJet.a = -a := by
  let M := radialFamily_model a (-a) 0 frequency 0 ha.ne' (neg_ne_zero.mpr ha.ne')
    (by dsimp [frequency]; positivity)
  have eqn : ∀ᶠ p : ℝ × Plane in 𝓝 0, spatialReduced a p.1 p.2 =
      radialFamily a (-a) 0 frequency 0 p.1 p.2 := by
    have c : Continuous (fun p : ℝ × Plane => p.1^2+radiusSq p.2) := by unfold radiusSq; fun_prop
    filter_upwards [c.continuousAt.eventually_lt continuousAt_const
      (show (0:ℝ × Plane).1^2+radiusSq (0:Plane) < 1 by norm_num [radiusSq])] with p hp
    have h : 1 ≤ 2-p.1^2-radiusSq p.2 := by linarith
    ext <;> simp [spatialReduced,radialForcing,radialGain,
      smoothTransition.one_of_one_le h,radialFamily,rotation] <;> ring
  refine ⟨{ M with
    smooth := ?_
    equilibrium := ?_
    jet := ?_ },?_⟩
  · change ContDiff ℝ ∞ (fun p : ℝ × Plane => rotation frequency p.2 + a • (radialForcing p).2)
    have c : ContDiff ℝ ∞ (fun p : ℝ × Plane => rotation frequency p.2) := by
      unfold rotation; fun_prop
    exact c.add (forcing_smooth.snd.const_smul a)
  · intro μ; ext <;> simp [spatialReduced,radialForcing,rotation]
  · intro ν z
    apply (M.jet ν z).congr'
    have c : Continuous (fun r : ℝ => (r^2*ν,r • z)) := by fun_prop
    have lim : Tendsto (fun r : ℝ => (r^2*ν,r • z)) (𝓝 0) (𝓝 (0:ℝ × Plane)) := by
      simpa [Prod.zero_eq_mk] using c.tendsto 0
    filter_upwards [(lim.eventually eqn).filter_mono nhdsWithin_le_nhds] with r hr
    rw [hr]
  · change M.toPlanarJet.a = _
    rw [M.toPlanarJet.coefficient_formula M.positive_frequency.ne']
    simp [M,radialFamily_model,firstLyapunov]; ring

/-- The suspended field has normal velocity −y. In the Euclidean center
coordinates its linear generator is a rotation and its radial perturbation
is supported where μ² + x₁² + x₂² ≤ 2. -/
theorem spatial_suspension_data :
    ∀ᶠ a in 𝓝[>] (0:ℝ), ∃ o : ODEAssumptions SpatialCenter ℝ, Nonempty (RateAssumptions o.model) ∧
      (∀ t p, (spatialCoordinates (o.flow t p).1).1 = (spatialCoordinates p.1).1) ∧
      (∀ p, spatialCoordinates (velocity o.model p).1 =
        (0,spatialReduced a (spatialCoordinates p.1).1 (spatialCoordinates p.1).2)) ∧
      (∀ p, (velocity o.model p).2 = -p.2) ∧
      (∀ t p, (o.flow t p).2 = Real.exp (-t)*p.2) := by
  let C := spatialCoordinates
  let A := C.symm.toContinuousLinearMap ∘L angular ∘L C.toContinuousLinearMap
  let I := ContinuousLinearMap.id ℝ ℝ
  let S := -I
  let U := ContinuousLinearMap.fst ℝ SpatialCenter ℝ
  let P := C.toContinuousLinearMap ∘L U
  let J := ContinuousLinearMap.inl ℝ SpatialCenter ℝ ∘L C.symm.toContinuousLinearMap
  obtain ⟨L,lip⟩ :=
    ContDiff.lipschitzWith_of_hasCompactSupport forcing_compact forcing_smooth (by simp)
  let K := ‖J‖₊*(L*‖P‖₊)
  let v (x : SpatialCenter × ℝ) := J (radialForcing (P x))
  have lipv : LipschitzWith K v := J.lipschitzWith.comp (lip.comp P.lipschitzWith)
  obtain ⟨B,bound⟩ := forcing_compact.exists_bound_of_continuous forcing_smooth.continuous
  let V : (SpatialCenter × ℝ) →ᵇ (SpatialCenter × ℝ) :=
    BoundedContinuousFunction.ofNormedAddCommGroup
      v lipv.continuous (‖J‖*B) (fun x => (J.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (bound _) (norm_nonneg _)))
  have base_zero : radialForcing 0 = 0 := by
    change ((0:ℝ),radialGain 0 • (0:Plane)) = 0; rw [smul_zero]; rfl
  have V₀ : V 0 = 0 := by change J (radialForcing (P 0)) = 0; rw [map_zero,base_zero,map_zero]
  have dV : HasFDerivAt V (0 : (SpatialCenter × ℝ) →L[ℝ] (SpatialCenter × ℝ)) 0 := by
    have flat : HasFDerivAt radialForcing (0 : (ℝ × Plane) →L[ℝ] (ℝ × Plane)) (P 0) := by
      rw [map_zero]; exact forcing_flat
    have h := J.hasFDerivAt.comp 0 (flat.comp 0 P.hasFDerivAt)
    change HasFDerivAt V _ 0 at h
    simpa only [ContinuousLinearMap.zero_comp,ContinuousLinearMap.comp_zero] using h
  let b := ‖A.prodMap S‖+1
  let size (a : ℝ) := (Real.exp b-1)/b * (a*K * Real.exp (‖A.prodMap S‖+a*K))
  have csize : Continuous size := by dsimp [size]; fun_prop
  have small := csize.continuousAt.eventually_lt continuousAt_const
    (show size 0 < 1/4 by simp [size])
  have rate : ∀ᶠ a : ℝ in 𝓝 0, 4*(a*K) < 1 :=
    (show Continuous (fun a : ℝ => 4*(a*K)) by fun_prop).continuousAt.eventually_lt
    continuousAt_const (by norm_num)
  filter_upwards [small.filter_mono nhdsWithin_le_nhds,rate.filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with a sz rt ha
  have ha' : 0 < a := ha
  let L' : ℝ≥0 := ⟨a*K,mul_nonneg ha'.le K.val_nonneg⟩
  let V' := a • V
  have lip' : LipschitzWith L' V' := by
    apply LipschitzWith.of_dist_le_mul
    intro p q
    change dist (a • v p) (a • v q) ≤ (a*K)*dist p q
    rw [dist_smul₀,Real.norm_eq_abs,abs_of_pos ha',mul_assoc]
    exact mul_le_mul_of_nonneg_left (lipv.dist_le_mul p q) ha'.le
  obtain ⟨Q,cQ,ode⟩ := spatial_center_flow a
  have fixQ (t : ℝ) : Q t 0 = 0 := by
    have lipQ := angular.lipschitzWith.add ((lipschitzWith_smul (β := ℝ × Plane) a).comp lip)
    have same := ODE_solution_unique_univ (s := fun _ => univ)
      (v := fun _ x => angular x+a • radialForcing x)
      (t₀ := 0) (f := (Q · 0)) (g := fun _ => 0) (fun _ => lipQ.lipschitzOnWith)
      (fun s => ⟨ode _ s,trivial⟩)
      (fun s => ⟨by simpa only [map_zero,base_zero,smul_zero,add_zero] using
          hasDerivAt_const s (0:ℝ × Plane),trivial⟩)
      (Q.map_zero_apply _)
    exact congrFun same t
  let Φ : Flow ℝ (SpatialCenter × ℝ) := {
    toFun t p := (C.symm (Q t (C p.1)),Real.exp (-t)*p.2)
    cont' := (C.symm.continuous.comp (Q.cont'.comp (continuous_fst.prodMk
      (C.continuous.comp (continuous_fst.comp continuous_snd))))).prodMk (by fun_prop)
    map_zero' p := by simp
    map_add' s t p := by simp [Flow.map_add,Real.exp_add]; ring }
  let N : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.unitsEquivAut ℝ
    (Units.mk0 (Real.exp 1) (Real.exp_pos _).ne')
  let back (t : ℝ) :=
    (C.symm.toContinuousLinearMap ∘L turn (-t) ∘L C.toContinuousLinearMap).prodMap (Real.exp t • I)
  let o : ODEAssumptions SpatialCenter ℝ := {
    flow := Φ
    fixed := by
      intro t
      change (C.symm (Q t (C 0)),Real.exp (-t)*0) = 0
      rw [map_zero,fixQ,map_zero,mul_zero]
      rfl
    smooth := by
      change ContDiff ℝ 1
        (fun p : SpatialCenter × ℝ => (C.symm (Q (-1) (C p.1)),Real.exp (-(-1))*p.2))
      exact (C.symm.contDiff.comp
        ((cQ.comp (contDiff_const.prodMk (C.contDiff.comp contDiff_fst))).of_le
        (by simp))).prodMk (by fun_prop)
    center := A
    stable := S
    forcing := V'
    forcing_zero := by change a • V 0 = 0; rw [V₀,smul_zero]
    forcing_flat := by
      have H := dV.const_smul a
      change HasFDerivAt V' _ 0 at H
      change HasFDerivAt V' (a • (0 : (SpatialCenter × ℝ) →L[ℝ] (SpatialCenter × ℝ))) 0 at H
      have hz : a • (0 : (SpatialCenter × ℝ) →L[ℝ] (SpatialCenter × ℝ)) = 0 := by
        apply ContinuousLinearMap.ext
        intro z
        change a • (0 : SpatialCenter × ℝ) = 0
        simp
      rw [hz] at H
      exact H
    L := L'
    lip := lip'
    ode := by
      intro p t
      have h := (C.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (ode (C p.1) t)).prodMk
        (((hasDerivAt_neg t).exp).mul_const p.2)
      change HasDerivAt (Φ · p) _ t at h
      convert h using 1
      change (A (C.symm (Q t (C p.1))),-(Real.exp (-t)*p.2)) +
        a • J (radialForcing (P (C.symm (Q t (C p.1)),Real.exp (-t)*p.2))) = _
      simp [A,J,P,U,map_add,map_smul]
    linearBack := back
    linear_zero := by intro z; apply Prod.ext <;> simp [back,turn_zero,I]
    linear_ode := by
      intro z t
      have d := (turn_deriv (hasDerivAt_const (-t) (C z.1))).scomp t (hasDerivAt_neg t)
      have h := (C.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t d).prodMk
        ((Real.hasDerivAt_exp t).mul_const z.2)
      change HasDerivAt (fun s => back s z) _ t at h
      convert h using 1
      change (-(C.symm (angular (C (C.symm (turn (-t) (C z.1)))))), -(-(Real.exp t*z.2))) = _
      simp
    baseBlock := ContinuousLinearMap.id ℝ SpatialCenter
    normalBlock := N
    endpoint := by
      apply ContinuousLinearMap.ext
      intro z
      apply Prod.ext
      · simp [back,turn_back_one]
      · change Real.exp 1*z.2 = z.2*Real.exp 1; ring
    s := 1
    u := ⟨Real.exp (-1), (Real.exp_pos _).le⟩
    k := 1/4
    base_bound := by simp
    normal_bound := by
      apply ContinuousLinearMap.opNorm_le_bound _ (Real.exp_pos _).le
      intro x
      change ‖x * (Real.exp 1)⁻¹‖ ≤ Real.exp (-1) * ‖x‖
      simp [Real.exp_neg,norm_mul,mul_comm]
    perturbation_size := by change size a ≤ (1:ℝ)/4; exact sz.le
    gap := by
      have he : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1:ℝ)]
      constructor
      · change Real.exp (-1)*(1+2*((1:ℝ)/4)) < 1
        rw [Real.exp_neg]; field_simp; linarith
      · change Real.exp (-1)*(1+3*((1:ℝ)/4)) < 1
        rw [Real.exp_neg]; field_simp; linarith
    center_growth := by
      refine ⟨ContinuousLinearEquiv.refl ℝ _,rfl,fun ε hε => ⟨1,zero_lt_one,fun n x => ?_⟩⟩
      have bd := mul_le_mul_of_nonneg_right
        (Real.one_le_exp (mul_nonneg hε.le (Nat.cast_nonneg n))) (norm_nonneg x)
      simpa using And.intro bd bd }
  have reduced (p : SpatialCenter × ℝ) :
      C (velocity o.model p).1 = (0,spatialReduced a (C p.1).1 (C p.1).2) := by
    change C (C.symm (angular (C p.1)) + a • C.symm (radialForcing (C p.1))) = _
    rw [map_add,map_smul,C.apply_symm_apply,C.apply_symm_apply]
    apply Prod.ext
    · simp [angular,radialForcing]
    · rfl
  have normal (p : SpatialCenter × ℝ) : (velocity o.model p).2 = -p.2 := by
    change -p.2+a*(0:ℝ) = _; ring
  refine ⟨o,⟨{ α := 1, L := L', lip := lip', small := rt, dissipative := ?_, neutral := ?_ }⟩,
    ?_,reduced,normal,fun _ _ => rfl⟩
  · intro x
    change ⟪x,A x⟫ = 0
    simp only [WithLp.prod_inner_apply,Real.inner_apply]
    change x.ofLp.1*0 + (x.ofLp.2.ofLp.1*(-frequency*x.ofLp.2.ofLp.2) +
      x.ofLp.2.ofLp.2*(frequency*x.ofLp.2.ofLp.1)) = 0
    ring
  · intro v; change ⟪v,-v⟫ ≤ -(1:ℝ)*‖v‖^2; simp [sq]
  · intro t p
    have frozen (s : ℝ) : HasDerivAt (fun u => (Q u (C p.1)).1) 0 s := by
      have H := (ContinuousLinearMap.fst ℝ ℝ Plane).hasFDerivAt.comp_hasDerivAt s (ode (C p.1) s)
      simpa [angular,radialForcing,comp_def] using H
    have eqn := is_const_of_deriv_eq_zero (fun s => (frozen s).differentiableAt)
      (fun s => (frozen s).deriv) t 0
    change (C (C.symm (Q t (C p.1)))).1 = _
    simpa using eqn

end SpatialSuspension

end FormalChem.Dynamics.HopfBifurcation
