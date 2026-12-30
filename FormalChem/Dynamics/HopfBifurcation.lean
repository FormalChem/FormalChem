module

public import FormalChem.Dynamics.HopfBifurcation.NormalForm
public import FormalChem.Dynamics.HopfBifurcation.Model
public import FormalChem.Dynamics.HopfBifurcation.ReturnMap
public import FormalChem.Dynamics.HopfBifurcation.OrbitalStability
public import FormalChem.Dynamics.HopfBifurcation.SpatialSuspension

/-!
# Planar Hopf bifurcation

The homological equations below use Cartesian coordinates with linear part
`(−w y, w x)`. The coordinate substitution maps normal coordinates to the
original coordinates. Its resonant radial coefficient uses physical time.

Reference: Guckenheimer and Holmes, *Nonlinear Oscillations, Dynamical
Systems, and Bifurcations of Vector Fields* (1983), Chapter 3, §3.4.

## HopfBifurcationModel

1. `HopfBifurcationModel` describes a smooth planar velocity family with an equilibrium at
   zero for every parameter. At the critical parameter the linear part rotates with
   positive frequency `w` and the real part crosses zero at nonzero speed `d`.
2. The weighted jet evaluates the field at parameter `r²ν` and position `r • z`.
   After subtracting the rotation and quadratic terms, division by `r³` recovers the
   cubic term and the parameter variation as `r` tends to zero from above.
3. The first Lyapunov coefficient `a` is nonzero. The branch has `μ/r² → -a/d`.
   If `a = 0`, the cubic term cannot determine the side or stability of the branch.
4. `FlowAssumptions` supplies a complete flow fixing zero and solving the family,
   smooth jointly in parameter, time and initial point. A compact cutoff constructs
   this flow for the local argument while preserving the field near the origin.
5. The resulting small periodic orbits solve the original equation. For a complete
   flow they attract nearby orbits when `a < 0` and are unstable when `a > 0`.
   In the suspended system these conclusions concern each fixed parameter fiber.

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

section ParametricNormalForm

/-- Pair of quadratic coordinate polynomials. -/
abbrev QuadPair := Quadratic × Quadratic
/-- Pair of cubic coordinate polynomials. -/
abbrev CubicPair := Cubic × Cubic

private def quadRotation (q : QuadPair) : QuadPair :=
  let (f,g) := q
  (⟨f.xy+g.xx,2*f.yy-2*f.xx+g.xy,-f.xy+g.yy⟩,
    ⟨g.xy-f.xx,2*g.yy-2*g.xx-f.xy,-g.xy-f.yy⟩)

private def cubeRotation (q : CubicPair) : CubicPair :=
  let (f,g) := q
  (⟨f.xxy+g.xxx,2*f.xyy-3*f.xxx+g.xxy,3*f.yyy-2*f.xxy+g.xyy,-f.xyy+g.yyy⟩,
    ⟨g.xxy-f.xxx,2*g.xyy-3*g.xxx-f.xxy,3*g.yyy-2*g.xxy-f.xyy,-g.xyy-f.yyy⟩)

/-- Inverting the quadratic homological operator away from zero frequency.
Its rotation frequencies are w and 3w. -/
@[no_expose] def parameterQuadratic (α w : ℝ) (q : QuadPair) : QuadPair :=
  let l := quadRotation
  let coeff (p : QuadPair → ℝ) :=
    ((α^3+10*α*w^2)*p q - (α^2*w+10*w^3)*p (l q) +
      α*w^2*p (l (l q)) - w^3*p (l (l (l q)))) / ((α^2+w^2)*(α^2+9*w^2))
  (⟨coeff (·.1.xx),coeff (·.1.xy),coeff (·.1.yy)⟩,
   ⟨coeff (·.2.xx),coeff (·.2.xy),coeff (·.2.yy)⟩)

/-- Linear field combining radial growth and rotation. -/
def linearPart (α w : ℝ) (z : Plane) := α • z + rotation w z

/-- The parameter-dependent quadratic change solves the homological equation. -/
theorem parameter_quadratic_homological (α w : ℝ) (hw : w ≠ 0) (q : QuadPair) (z : Plane) :
    let h := parameterQuadratic α w q
    let H := quadraticField h.1 h.2
    fderiv ℝ H z (linearPart α w z) - linearPart α w (H z) = quadraticField q.1 q.2 z := by
  have d₁ : 0 < α^2+w^2 := by positivity
  have d₃ : 0 < α^2+9*w^2 := by positivity
  dsimp only
  rw [HopfBifurcation.quadraticField_deriv, HopfBifurcation.quadratic_deriv,
      HopfBifurcation.quadratic_deriv]
  apply Prod.ext <;>
    simp only [parameterQuadratic,quadRotation,quadraticField,Quadratic.eval,rotation,linearPart,
      Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, Prod.fst_sub,
          Prod.snd_sub, smul_eq_mul] <;>
    field_simp [d₁.ne',d₃.ne'] <;> ring

private def nonresonant (p : CubicPair) : CubicPair :=
  let (u,v) := p
  let a := radialCoefficient u v
  let c := angularCoefficient u v
  (⟨u.xxx-a,u.xxy+c,u.xyy-a,u.yyy+c⟩,⟨v.xxx-c,v.xxy-a,v.xyy-c,v.yyy-a⟩)

/-- The nonresonant cubic harmonics have rotation frequencies 2w and 4w.
Their inverse depends smoothly on the real part of the eigenvalue. -/
@[no_expose] def parameterCubic (α w : ℝ) (p : CubicPair) : CubicPair :=
  let q := nonresonant p
  let l := cubeRotation
  let β := 2*α
  let coeff (x : CubicPair → ℝ) :=
    ((β^3+20*β*w^2)*x q-(β^2*w+20*w^3)*x (l q)+
      β*w^2*x (l (l q))-w^3*x (l (l (l q)))) / ((β^2+4*w^2)*(β^2+16*w^2))
  (⟨coeff (·.1.xxx),coeff (·.1.xxy),coeff (·.1.xyy),coeff (·.1.yyy)⟩,
   ⟨coeff (·.2.xxx),coeff (·.2.xxy),coeff (·.2.xyy),coeff (·.2.yyy)⟩)

private theorem cube_characteristic (p : CubicPair) :
    let q := nonresonant p
    let l := cubeRotation
    ∀ z, cubicField (l (l (l (l q)))).1 (l (l (l (l q)))).2 z +
      (20:ℝ) • cubicField (l (l q)).1 (l (l q)).2 z + (64:ℝ) • cubicField q.1 q.2 z = 0 := by
  intro q l z
  ext <;> dsimp [l, q, cubeRotation, nonresonant, cubicField, Cubic.eval,
      radialCoefficient, angularCoefficient] <;> ring

private theorem cubic_action (q : CubicPair) (α w : ℝ) (z : Plane) :
    fderiv ℝ (cubicField q.1 q.2) z (linearPart α w z) - linearPart α w (cubicField q.1 q.2 z) =
      (2*α) • cubicField q.1 q.2 z + w • cubicField (cubeRotation q).1 (cubeRotation q).2 z := by
  rw [HopfBifurcation.cubicField_deriv,HopfBifurcation.cubic_deriv,HopfBifurcation.cubic_deriv]
  ext <;> dsimp [linearPart,rotation,cubicField,Cubic.eval,cubeRotation] <;> ring

/-- The cubic change leaves the parameter-dependent resonant term. -/
theorem parameter_cubic_homological (α w : ℝ) (hw : w ≠ 0) (p : CubicPair) (z : Plane) :
    let h := parameterCubic α w p
    fderiv ℝ (cubicField h.1 h.2) z (linearPart α w z) - linearPart α w (cubicField h.1 h.2 z) +
      resonant (radialCoefficient p.1 p.2) (angularCoefficient p.1 p.2) z =
          cubicField p.1 p.2 z := by
  let q := nonresonant p
  let L := cubeRotation
  let β := 2*α
  let V (q : CubicPair) := cubicField q.1 q.2 z
  let D := (β^2+4*w^2)*(β^2+16*w^2)
  have hD : D ≠ 0 := by dsimp [D]; positivity
  let h := parameterCubic α w p
  let coeff (v₀ v₁ v₂ v₃ : Plane) :=
    D⁻¹ • ((β^3+20*β*w^2) • v₀-(β^2*w+20*w^3) • v₁+ (β*w^2) • v₂-w^3 • v₃)
  have hval : V h = coeff (V q) (V (L q)) (V (L (L q))) (V (L (L (L q)))) := by
    ext <;> dsimp only [h,V,parameterCubic,cubicField,Cubic.eval,coeff,D,β,L,q,Prod.smul_fst,
      Prod.smul_snd,Prod.fst_sub,Prod.snd_sub,Prod.fst_add,Prod.snd_add,smul_eq_mul] <;> ring
  have lval : V (L h) = coeff (V (L q)) (V (L (L q))) (V (L (L (L q)))) (V (L (L (L (L q))))) := by
    ext <;> dsimp only [h, V, parameterCubic, cubicField, Cubic.eval, coeff, D, β,
        L, q, cubeRotation, Prod.smul_fst,
      Prod.smul_snd,Prod.fst_sub,Prod.snd_sub,Prod.fst_add,Prod.snd_add,smul_eq_mul] <;> ring
  have annih := cube_characteristic p z
  change V (L (L (L (L q)))) + (20:ℝ) • V (L (L q)) + (64:ℝ) • V q = 0 at annih
  have four : V (L (L (L (L q)))) = -((20:ℝ) • V (L (L q)) + (64:ℝ) • V q) := by
    rw [eq_neg_iff_add_eq_zero,← add_assoc]; exact annih
  have part : V q + resonant (radialCoefficient p.1 p.2) (angularCoefficient p.1 p.2) z = V p := by
    ext <;> dsimp [V,q,nonresonant,cubicField,Cubic.eval,resonant] <;> ring
  dsimp only
  rw [cubic_action]
  change β • V h + w • V (L h) + _ = V p
  rw [← part,hval,lval,four]
  congr 1
  apply smul_right_injective _ hD
  unfold coeff
  change D • _ = D • V q
  rw [smul_comm β D⁻¹, smul_comm w D⁻¹, ← smul_add, smul_smul D, mul_inv_cancel₀ hD, one_smul]
  dsimp only [D]
  module

end ParametricNormalForm

section Cartesian

variable {F : ℝ → Plane → Plane} (M : FlowAssumptions F)

/-- In the near-identity polynomial chart the complete vector field on
the scale μ = r²ν has an exact smooth cubic correction. Its value at
r = 0 consists only of the resonant cubic and the parameter derivative. -/
theorem weighted_normal_form :
    ∃ S : (ℝ × Plane) × ℝ → Plane, ContDiff ℝ ∞ S ∧
      (∀ ν z r, fderiv ℝ (J M).coordinates (r • z) (F (r^2*ν) (r • z)) =
        rotation M.w ((J M).coordinates (r • z)) + r^3 • S ((ν,z),r)) ∧
      ∀ ν z, S ((ν,z),0) = resonant (J M).a (J M).c z + ν • (J M).linearVariation z := by
  obtain ⟨G,S,_,cS,H,V,Z⟩ := M.normalizedField
  refine ⟨S,cS,fun ν z r => ?_,Z⟩
  let B := rotation M.w z + r • (J M).Q z+r^2 • G ((ν,z),r)
  have vel : F (r^2*ν) (r • z) = r • B := by rw [H]; unfold B; module
  have dc := ((hasFDerivAt_id (𝕜 := ℝ) (r • z)).sub
    (((J M).H₂_smooth.differentiable (by simp) _).hasFDerivAt)).sub
    (((J M).H₃_smooth.differentiable (by simp) _).hasFDerivAt)
  change HasFDerivAt (J M).coordinates _ _ at dc
  have ⟨h₂,h₃,d₂,d₃⟩ := (J M).homogeneity r z B
  rw [vel,map_smul,dc.fderiv]
  simp only [sub_apply,ContinuousLinearMap.id_apply,d₂,d₃]
  have e := V ν z r
  change B - _ - _ = _ at e
  rw [e]
  change r • (HopfBifurcation.rotationMap M.w (z-r • (J M).H₂ z-r^2 • (J M).H₃ z)+_) =
      HopfBifurcation.rotationMap M.w
    (r • z-(J M).H₂ (r • z)-(J M).H₃ (r • z)) + _
  rw [h₂,h₃]
  simp only [map_smul,map_sub]
  module

/-- The true return map and its nonconstant periodic branch. The parameter
is r²q(r), the transverse multiplier is the derivative at fixed parameter,
and the period is measured in the original time variable. -/
theorem planar_hopf :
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
  exact M.returnMap

end Cartesian

section CenterReduction

open scoped BoundedContinuousFunction
open CenterManifold
variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  {M : CenterManifold.CenterManifoldModel X Y}

private def liftGraph (h : X → Y) (x : X) : X × Y := (x,h x)

omit [InnerProductSpace ℝ X] [InnerProductSpace ℝ Y] in
private theorem graph_dist {h : X → Y} (hl : LipschitzWith 1 h) (x y : X) :
    dist (liftGraph h x) (liftGraph h y) = dist x y := by
  change max (dist x y) (dist (h x) (h y)) = dist x y
  exact max_eq_left (by simpa using hl.dist_le_mul x y)

private theorem flow_lift {h : X → Y} (g : CenterGraph M h) (t : ℝ) (x : X) :
    M.flow t (liftGraph h x) = liftGraph h (reducedFlow M g t x) :=
  Prod.ext rfl ((g.invariant t (x,h x)).mpr rfl)

/-- Positive-time returns occur exactly on the center graph at returns of its
reduced flow. This also applies to a suspension with a constant parameter. -/
theorem periodic_reduction [CompleteSpace X] [CompleteSpace Y] (rates : RateAssumptions M) :
    ∃ (h : X →ᵇ Y) (g : CenterGraph M h), LipschitzWith 1 h ∧
      ∀ {T : ℝ}, 0 < T → ∀ z : X × Y, M.flow T z = z ↔
        z.2 = h z.1 ∧ reducedFlow M g T z.1 = z.1 := by
  obtain ⟨h,hl,g⟩ := exists_centerGraph M
  refine ⟨h,g,hl,fun {T} hT z => ⟨fun ret => ?_,fun ⟨eqn,ret⟩ => ?_⟩⟩
  · have gap : 0 < rates.α-2*(rates.L : ℝ) := by
      linarith only [rates.small, show 0 ≤ (rates.L : ℝ) from rates.L.val_nonneg]
    have H := exponential_attraction rates g hl z T hT.le
    rw [ret] at H
    have decay : Real.exp (-(rates.α-2*(rates.L : ℝ))*T) < 1 :=
      Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_lt_zero.mpr gap) hT)
    have hz : z.2 = h z.1 := sub_eq_zero.mp (norm_eq_zero.mp (by
      by_contra! pos
      linarith [mul_lt_mul_of_pos_right decay (lt_of_le_of_ne (norm_nonneg _) (Ne.symm pos))]))
    exact ⟨hz,by simpa [reducedFlow,← hz] using congrArg Prod.fst ret⟩
  · have hz : z = liftGraph h z.1 := Prod.ext rfl eqn
    calc M.flow T z = M.flow T (liftGraph h z.1) := congrArg _ hz
         _ = liftGraph h z.1 := (flow_lift g T _).trans (congrArg _ ret)
         _ = z := hz.symm

private theorem orbit_tracking [FiniteDimensional ℝ X] (rates : RateAssumptions M)
    {h : X → Y} (g : CenterGraph M h) (hl : LipschitzWith 1 h) (z : X × Y) (k : X) :
    ∃ b : X, dist b k ≤ 3*dist z (liftGraph h k) ∧ ∀ t ≥ (0:ℝ),
      dist (M.flow t z) (liftGraph h (reducedFlow M g t b)) ≤
        Real.exp (-(rates.α-2*rates.L)*t) * (4*dist z (liftGraph h k)) := by
  let D := dist z (liftGraph h k)
  have dx : dist z.1 k ≤ D := le_max_left ..
  have dy : dist z.2 (h k) ≤ D := le_max_right ..
  have lip (x y : X) : dist (h x) (h y) ≤ dist x y := by simpa using hl.dist_le_mul x y
  have init : dist z.2 (h z.1) ≤ 2*D := by
    have := dist_triangle z.2 (h k) (h z.1)
    rw [dist_comm (h k)] at this
    linarith [lip z.1 k]
  obtain ⟨b,H⟩ := tracking rates g hl z
  simp only [← dist_eq_norm] at H
  refine ⟨b,?_,fun t ht => ?_⟩
  · have hb := H 0 le_rfl
    simp only [Flow.map_zero_apply] at hb
    linarith [dist_triangle_left b k z.1,dist_comm b z.1]
  · let v := M.flow t z
    let x := reducedFlow M g t b
    let A := Real.exp (-(rates.α-2*(rates.L : ℝ))*t)
    have Hn : dist v.2 (h v.1) ≤ A*(2*D) := by
      exact (by simpa only [← dist_eq_norm] using exponential_attraction rates g hl z t ht :
        dist v.2 (h v.1) ≤ A*dist z.2 (h z.1)).trans
        (mul_le_mul_of_nonneg_left init (Real.exp_pos _).le)
    have Hx : dist v.1 x ≤ dist v.2 (h v.1) := H t ht
    change max (dist v.1 x) (dist v.2 (h x)) ≤ A*(4*D)
    apply max_le <;> linarith [show 0 ≤ dist v.1 x from dist_nonneg,
        dist_triangle v.2 (h v.1) (h x), lip v.1 x]

private theorem tracking_reduction {A B : Type*} [PseudoMetricSpace A] [PseudoMetricSpace B]
    (R : Flow ℝ A) (Φ : Flow ℝ B) (j : A → B) (iso : Isometry j)
    (law : ∀ t x, Φ t (j x) = j (R t x)) {β : ℝ} (gap : 0 < β)
    (tracking : ∀ z k, ∃ b, dist b k ≤ 3 * dist z (j k) ∧ ∀ t ≥ (0 : ℝ),
      dist (Φ t z) (j (R t b)) ≤ Real.exp (-β * t) * (4 * dist z (j k))) (K : Set A) :
    (OrbitallyStable Φ (j '' K) ↔ OrbitallyStable R K) ∧
    (OrbitallyAttracting Φ (j '' K) ↔ OrbitallyAttracting R K) := by
  have near (t : ℝ) (z : A) (ε : ℝ) :
      (∃ y ∈ j '' K, dist (Φ t (j z)) y < ε) ↔
        ∃ y ∈ K, dist (R t z) y < ε := by
    rw [law]
    simp only [exists_mem_image,iso.dist_eq]
  constructor
  · constructor
    · intro S ε hε
      obtain ⟨δ,hδ,H⟩ := S ε hε
      refine ⟨δ,hδ,fun z k hk hz t ht => (near t z ε).mp ?_⟩
      exact H _ _ ⟨k,hk,rfl⟩ ((iso.dist_eq z k).symm ▸ hz) t ht
    · intro S ε hε
      obtain ⟨δ,hδ,H⟩ := S (ε/2) (half_pos hε)
      refine ⟨min (δ/3) (ε/8),lt_min (by positivity) (by positivity),?_⟩
      rintro z _ ⟨k,hk,rfl⟩ hz t ht
      obtain ⟨b,hb,tr⟩ := tracking z k
      obtain ⟨y,hy,bd⟩ := H b k hk (by linarith [lt_of_lt_of_le hz (min_le_left ..)]) t ht
      refine ⟨_,⟨y,hy,rfl⟩,lt_of_le_of_lt (dist_triangle _ (j (R t b)) _) ?_⟩
      rw [iso.dist_eq]
      have ex : Real.exp (-(β)*t) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) ht)
      have := (tr t ht).trans (mul_le_mul_of_nonneg_right ex (by positivity))
      linarith [lt_of_lt_of_le hz (min_le_right ..)]
  · constructor
    · rintro ⟨δ,hδ,H⟩
      refine ⟨δ,hδ,fun z k hk hz ε hε => ?_⟩
      filter_upwards [H _ _ ⟨k,hk,rfl⟩ ((iso.dist_eq z k).symm ▸ hz) ε hε] with t ht
      exact (near t z ε).mp ht
    · rintro ⟨δ,hδ,H⟩
      refine ⟨δ/3,by positivity,?_⟩
      rintro z _ ⟨k,hk,rfl⟩ hz ε hε
      obtain ⟨b,hb,tr⟩ := tracking z k
      have lim : Tendsto (fun t : ℝ => Real.exp (-(β)*t) *
          (4*dist z (j k))) atTop (𝓝 0) := by
        simpa using (Real.tendsto_exp_atBot.comp
          (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr gap))).mul_const
          (4*dist z (j k))
      filter_upwards [H b k hk (by linarith) (ε/2) (half_pos hε),
        lim.eventually_lt_const (half_pos hε),eventually_ge_atTop (0:ℝ)] with t ht he ht0
      obtain ⟨y,hy,bd⟩ := ht
      refine ⟨_,⟨y,hy,rfl⟩,lt_of_le_of_lt (dist_triangle _ (j (R t b)) _) ?_⟩
      rw [iso.dist_eq]
      linarith [tr t ht0]

/-- For a stable normal block, orbital stability and attraction of a lifted
set are separately equivalent to the corresponding reduced properties. -/
theorem orbital_stability_reduction [FiniteDimensional ℝ X] (rates : RateAssumptions M)
    {h : X → Y} (g : CenterGraph M h) (hl : LipschitzWith 1 h) (K : Set X) :
    (OrbitallyStable M.flow ((fun x => (x,h x)) '' K) ↔ OrbitallyStable (reducedFlow M g) K) ∧
    (OrbitallyAttracting M.flow ((fun x => (x, h x)) '' K) ↔
        OrbitallyAttracting (reducedFlow M g) K) := by
  exact tracking_reduction _ _ (liftGraph h) (Isometry.of_dist_eq (graph_dist hl))
    (flow_lift g) (by linarith only [rates.small,show 0 ≤ (rates.L : ℝ) from rates.L.val_nonneg])
    (orbit_tracking rates g hl) K

/-- Restriction of a flow to a level set of a conserved parameter. -/
def levelFlow {V : Type*} [TopologicalSpace V] (Φ : Flow ℝ V) (π : V → ℝ) (μ : ℝ)
    (frozen : ∀ t z, π (Φ t z) = π z) : Flow ℝ {z : V // π z = μ} where
  toFun t z := ⟨Φ t z.val,(frozen t z.val).trans z.property⟩
  cont' := (Φ.cont'.comp (continuous_fst.prodMk (continuous_subtypeVal.comp
      continuous_snd))).subtype_mk _
  map_zero' _ := Subtype.ext (Φ.map_zero_apply _)
  map_add' _ _ _ := Subtype.ext (Φ.map_add ..)

theorem reduced_frozen {h : X → Y} (g : CenterGraph M h) (π : X → ℝ)
    (frozen : ∀ t z, π (M.flow t z).1 = π z.1) (t : ℝ) (x : X) :
    π (reducedFlow M g t x) = π x := frozen t (x,h x)

/-- Stability and attraction within a single parameter fiber. Exponential
tracking forces the tracking point to have the same conserved parameter. -/
theorem fiber_stability_reduction [FiniteDimensional ℝ X] (rates : RateAssumptions M)
    {h : X → Y} (g : CenterGraph M h) (hl : LipschitzWith 1 h) (π : X →L[ℝ] ℝ)
    (frozen : ∀ t z, π (M.flow t z).1 = π z.1) (μ : ℝ) (K : Set {x : X // π x = μ}) :
    let R := levelFlow (reducedFlow M g) π μ (reduced_frozen g π frozen)
    let Φ := levelFlow M.flow (fun z => π z.1) μ frozen
    let j : {x : X // π x = μ} → {z : X × Y // π z.1 = μ} := fun x => ⟨(x.val,h x.val),x.property⟩
    (OrbitallyStable Φ (j '' K) ↔ OrbitallyStable R K) ∧
    (OrbitallyAttracting Φ (j '' K) ↔ OrbitallyAttracting R K) := by
  intro R Φ j
  have gap : 0 < rates.α-2*(rates.L : ℝ) := by
      linarith only [rates.small, show 0 ≤ (rates.L : ℝ) from rates.L.val_nonneg]
  apply tracking_reduction R Φ j (Isometry.of_dist_eq fun x y => graph_dist hl x.val y.val)
    (fun t x => Subtype.ext (flow_lift g t x.val)) gap _ K
  intro z k
  obtain ⟨b,hb,tr⟩ := orbit_tracking rates g hl z.val k.val
  have blevel : π b = μ := by
    let C := ‖π‖*(4*dist z.val (liftGraph h k.val))
    have lim : Tendsto (fun t : ℝ => Real.exp (-(rates.α-2*rates.L)*t)*C) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg
          (neg_lt_zero.mpr gap))).mul_const C
    have bd : dist μ (π b) ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds lim (by
      filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
      have hs : dist (M.flow t z.val).1 (reducedFlow M g t b) ≤
          dist (M.flow t z.val) (liftGraph h (reducedFlow M g t b)) := le_max_left ..
      have H := (π.dist_le_opNorm _ _).trans (mul_le_mul_of_nonneg_left (hs.trans
          (tr t ht)) (norm_nonneg π))
      rw [frozen,reduced_frozen g π frozen,z.property] at H
      exact H.trans_eq (by dsimp [C]; ring))
    exact (dist_le_zero.mp bd).symm
  exact ⟨⟨b,blevel⟩,hb,tr⟩

end CenterReduction

section SuspendedFamily

open scoped BoundedContinuousFunction
open CenterManifold

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace X] [CompleteSpace Y]

/-- For a suspended family the three center coordinates consist of the
frozen parameter and the planar state. A smooth nondegenerate reduced
velocity gives a branch of full trajectories on the center graph. All
positive-period returns lie on that same graph. -/
theorem center_manifold_hopf (M : CenterManifold.CenterManifoldModel X Y) (rates :
  RateAssumptions M)
    (C : X ≃L[ℝ] (ℝ × Plane))
    (reduced : ∀ (h : X →ᵇ Y), CenterGraph M h → LipschitzWith 1 h →
      ∃ F : ℝ → Plane → Plane, Nonempty (HopfBifurcation.HopfBifurcationModel F) ∧
        ∀ x, C (velocity M (x, h x)).1 = (0, F (C x).1 (C x).2)) :
    ∃ (h : X →ᵇ Y) (g : CenterGraph M h) (F : ℝ → Plane → Plane)
      (N : HopfBifurcation.HopfBifurcationModel F) (B : HopfBranch F N.toPlanarJet),
      LipschitzWith 1 h ∧
      (∀ {T : ℝ}, 0 < T → ∀ z : X × Y, M.flow T z = z ↔ z.2 = h z.1 ∧ reducedFlow M g T z.1 = z.1) ∧
      ∀ᶠ r in 𝓝[>] (0:ℝ), let μ := r^2*B.q r
        let p := fun t => C.symm (μ,B.trajectory μ r t)
        let lift := fun t => (p t,h (p t))
        0 < B.time (r,B.q r) ∧ (∀ t, M.flow t (lift 0) = lift t) ∧
        Periodic lift (B.time (r,B.q r)) ∧ ∃ s t, lift s ≠ lift t := by
  obtain ⟨h,g,hl,returns⟩ := periodic_reduction rates
  obtain ⟨F,⟨N⟩,eqn⟩ := reduced h g hl
  obtain ⟨B⟩ := hopf_bifurcation N
  refine ⟨h,g,F,N,B,hl,returns,?_⟩
  filter_upwards [B.cycle] with r hr
  let μ := r^2*B.q r
  let γ := B.trajectory μ r
  let p (t : ℝ) := C.symm (μ,γ t)
  let lift (t : ℝ) := (p t,h (p t))
  have dp (t : ℝ) : HasDerivAt p (velocity M (lift t)).1 t := by
    have hd := C.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_const t μ).prodMk (hr.2.trajectory t))
    have eqv := congrArg C.symm (eqn (p t))
    simp only [ContinuousLinearEquiv.symm_apply_apply, p,
        ContinuousLinearEquiv.apply_symm_apply] at eqv
    exact eqv.symm ▸ hd
  have dl (t : ℝ) : HasDerivAt lift (velocity M (lift t)) t := by
    have dh := ((g.regular.differentiable one_ne_zero _).hasFDerivAt).comp_hasDerivAt t (dp t)
    change HasDerivAt _ (fderiv ℝ h (p t) (velocity M (p t,h (p t))).1) t at dh
    rw [g.equation] at dh
    exact (dp t).prodMk dh
  let A := M.center.prodMap M.stable
  have lip : LipschitzWith (‖A‖₊+rates.L) (velocity M) := A.lipschitzWith.add rates.lip
  have same := ODE_solution_unique_univ (v := fun _ => velocity M) (s := fun _ => univ)
    (f := (M.flow · (lift 0))) (g := lift) (t₀ := 0) (fun _ => lip.lipschitzOnWith)
    (fun t => ⟨M.ode _ t,trivial⟩) (fun t => ⟨dl t,trivial⟩) (M.flow.map_zero_apply _)
  obtain ⟨s,t,ne⟩ := hr.2.nonconstant
  refine ⟨hr.2.positive,congrFun same,fun t => ?_,s,t,fun H => ne ?_⟩
  · exact congrArg (fun z => (C.symm (μ,z),h (C.symm (μ,z)))) (hr.2.periodic t)
  · simpa only [lift,p,ContinuousLinearEquiv.apply_symm_apply] using
      congrArg (fun z : X × Y => (C z.1).2) H

end SuspendedFamily

private theorem stable_conjugate {A D : Type*} [PseudoMetricSpace A] [PseudoMetricSpace D]
    (e : A ≃ᵤ D) (Φ : Flow ℝ A) (Ψ : Flow ℝ D) (law : ∀ t x, Ψ t (e x) = e (Φ t x)) (K : Set A) :
    (OrbitallyStable Φ K → OrbitallyStable Ψ (e '' K)) ∧
    (OrbitallyAttracting Φ K → OrbitallyAttracting Ψ (e '' K)) := by
  constructor
  · intro H ε hε
    obtain ⟨v,hv,V⟩ := Metric.uniformContinuous_iff.mp e.uniformContinuous ε hε
    obtain ⟨u,hu,U⟩ := H v hv
    obtain ⟨δ,hδ,D⟩ := Metric.uniformContinuous_iff.mp e.symm.uniformContinuous u hu
    refine ⟨δ,hδ,?_⟩
    rintro z _ ⟨k,hk,rfl⟩ near t ht
    obtain ⟨y,hy,close⟩ := U (e.symm z) k hk (by simpa using D near) t ht
    exact ⟨e y,⟨y,hy,rfl⟩,by simpa only [← law,e.apply_symm_apply] using V close⟩
  · rintro ⟨u,hu,U⟩
    obtain ⟨δ,hδ,D⟩ := Metric.uniformContinuous_iff.mp e.symm.uniformContinuous u hu
    refine ⟨δ,hδ,?_⟩
    rintro z _ ⟨k,hk,rfl⟩ near ε hε
    obtain ⟨v,hv,V⟩ := Metric.uniformContinuous_iff.mp e.uniformContinuous ε hε
    filter_upwards [U (e.symm z) k hk (by simpa using D near) v hv] with t ht
    obtain ⟨y,hy,close⟩ := ht
    exact ⟨e y,⟨y,hy,rfl⟩,by simpa only [← law,e.apply_symm_apply] using V close⟩

section FiberBranch

open scoped BoundedContinuousFunction
open CenterManifold
variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace X] [CompleteSpace Y]

private def sliceEquiv (C : X ≃L[ℝ] (ℝ × Plane)) (μ : ℝ) :
    Plane ≃ᵤ {x : X // (C x).1 = μ} where
  toFun z := ⟨C.symm (μ,z),by simp⟩
  invFun x := (C x.val).2
  left_inv _ := by simp
  right_inv x := by
    apply Subtype.ext
    change C.symm (μ,(C x.val).2) = x.val
    apply C.injective
    rw [C.apply_symm_apply]
    exact Prod.ext x.property.symm rfl
  uniformContinuous_toFun := (C.symm.toContinuousLinearMap.lipschitzWith.uniformContinuous.comp
    (uniformContinuous_const.prodMk uniformContinuous_id)).subtype_mk (fun z => by simp)
  uniformContinuous_invFun := uniformContinuous_snd.comp
      (C.toContinuousLinearMap.lipschitzWith.uniformContinuous.comp uniformContinuous_subtypeVal)

/-- The phase point in the full parameter fiber above a planar point. -/
def fiberGraphPoint (C : X ≃L[ℝ] (ℝ × Plane)) (h : X → Y) (μ : ℝ) (z : Plane) :
    {p : X × Y // (C p.1).1 = μ} :=
  ⟨(C.symm (μ,z),h (C.symm (μ,z))),by simp⟩

omit [CompleteSpace X] [CompleteSpace Y] in
private theorem graph_branch_stability [FiniteDimensional ℝ X]
    (M : CenterManifold.CenterManifoldModel X Y) (rates : RateAssumptions M) (C : X ≃L[ℝ] (ℝ ×
  Plane))
    (frozen : ∀ t z, (C (M.flow t z).1).1 = (C z.1).1)
    {F : ℝ → Plane → Plane} (N : HopfBifurcation.HopfBifurcationModel F)
    (h : X →ᵇ Y) (g : CenterGraph M h) (hl : LipschitzWith 1 h)
    (reduced : ∀ x, C (velocity M (x, h x)).1 = (0, F (C x).1 (C x).2)) :
    ∃ B : HopfBranch F N.toPlanarJet,
      ∀ᶠ r in 𝓝[>] (0:ℝ), let μ := r^2*B.q r
        let Φ := levelFlow M.flow (fun p => (C p.1).1) μ frozen
        let γ := fun t => fiberGraphPoint C h μ (B.trajectory μ r t)
        (∀ t, Φ t (γ 0) = γ t) ∧ 0 < B.time (r,B.q r) ∧ Periodic γ (B.time (r,B.q r)) ∧
        (∃ s t, γ s ≠ γ t) ∧
        (N.toPlanarJet.a < 0 → OrbitallyStable Φ (range γ) ∧ OrbitallyAttracting Φ (range γ)) ∧
        (0 < N.toPlanarJet.a → ¬ OrbitallyStable Φ (range γ)) := by
  obtain ⟨B,_,_,_,orb⟩ := local_branch_orbital_stability N
  refine ⟨B,?_⟩
  filter_upwards [B.cycle,orb] with r cyc H
  let μ := r^2*B.q r
  let π := ContinuousLinearMap.fst ℝ ℝ Plane ∘L C.toContinuousLinearMap
  let R := levelFlow (reducedFlow M g) (fun x => (C x).1) μ (reduced_frozen g π frozen)
  let Φ := levelFlow M.flow (fun p => (C p.1).1) μ frozen
  let e := sliceEquiv C μ
  let Ψ : Flow ℝ Plane := {
    toFun t x := e.symm (R t (e x))
    cont' := e.symm.continuous.comp (R.cont'.comp (continuous_fst.prodMk
        (e.continuous.comp continuous_snd)))
    map_zero' x := by rw [R.map_zero_apply,e.symm_apply_apply]
    map_add' a b x := by rw [R.map_add,e.apply_symm_apply] }
  have law (t : ℝ) (x : Plane) : R t (e x) = e (Ψ t x) := (e.apply_symm_apply _).symm
  have ode (z : Plane) (t : ℝ) : HasDerivAt (Ψ · z) (F μ (Ψ t z)) t := by
    let x := (e z).val
    let y := reducedFlow M g t x
    have d := (ContinuousLinearMap.snd ℝ ℝ Plane ∘L
        C.toContinuousLinearMap).hasFDerivAt.comp_hasDerivAt t
      (reducedFlow_solves M g x t)
    change HasDerivAt (Ψ · z) (C (velocity M (y,h y)).1).2 t at d
    rw [reduced] at d
    have fixed : (C y).1 = μ := (R t (e z)).property
    rw [fixed] at d
    exact d
  let curve := B.trajectory μ r
  let K := range curve
  let j : {x : X // π x = μ} → {p : X × Y // (C p.1).1 = μ} := fun x => ⟨(x.val,h x.val),x.property⟩
  let γ := fun t => fiberGraphPoint C h μ (curve t)
  have image : j '' (e '' K) = range γ := by
    ext p; constructor
    · rintro ⟨_,⟨_,⟨s,rfl⟩,rfl⟩,rfl⟩; exact ⟨s,rfl⟩
    · rintro ⟨s,rfl⟩; exact ⟨_,⟨_,⟨s,rfl⟩,rfl⟩,rfl⟩
  have transfer := fiber_stability_reduction rates g hl π frozen μ (e '' K)
  change (OrbitallyStable Φ (j '' (e '' K)) ↔ OrbitallyStable R (e '' K)) ∧
    (OrbitallyAttracting Φ (j '' (e '' K)) ↔ OrbitallyAttracting R (e '' K)) at transfer
  rw [image] at transfer
  have positive := stable_conjugate e Ψ R law K
  have inverse := (stable_conjugate e.symm R Ψ (fun t z => by simp [Ψ]) (e '' K)).1
  have pull : e.symm '' (e '' K) = K := by rw [image_image]; simp
  have stable := H Ψ ode
  change (∀ t, Φ t (γ 0) = γ t) ∧ _
  refine ⟨?_,cyc.2.positive,fun t => congrArg (fiberGraphPoint C h μ) (cyc.2.periodic t),?_,?_,?_⟩
  · intro t
    let p (s : ℝ) := C.symm (μ,curve s)
    let lift (s : ℝ) := (p s,h (p s))
    have dp (s : ℝ) : HasDerivAt p (velocity M (lift s)).1 s := by
      have d := C.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s
        ((hasDerivAt_const s μ).prodMk (cyc.2.trajectory s))
      have v := congrArg C.symm (reduced (p s))
      simp only [p, ContinuousLinearEquiv.symm_apply_apply,
          ContinuousLinearEquiv.apply_symm_apply] at v
      exact v.symm ▸ d
    have dl (s : ℝ) : HasDerivAt lift (velocity M (lift s)) s := by
      have dh := (g.regular.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt s (dp s)
      change HasDerivAt _ (fderiv ℝ h (p s) (velocity M (p s,h (p s))).1) s at dh
      rw [g.equation] at dh
      exact (dp s).prodMk dh
    have lip := (M.center.prodMap M.stable).lipschitzWith.add rates.lip
    exact Subtype.ext (congrFun (ODE_solution_unique_univ (s := fun _ =>
        univ) (v := fun _ => velocity M)
      (t₀ := 0) (f := (M.flow · (lift 0))) (g := lift) (fun _ => lip.lipschitzOnWith)
      (fun s => ⟨M.ode _ s,trivial⟩) (fun s => ⟨dl s,trivial⟩) (M.flow.map_zero_apply _)) t)
  · obtain ⟨s,t,ne⟩ := cyc.2.nonconstant
    refine ⟨s,t,fun eqn => ne ?_⟩
    exact (by
        simpa [γ, curve, fiberGraphPoint] using congrArg (fun p : {z : X × Y //
          (C z.1).1 = μ} => (C p.val.1).2) eqn)
  · intro ha
    exact ⟨transfer.1.mpr (positive.1 (stable.1 ha).1),transfer.2.mpr (positive.2 (stable.1 ha).2)⟩
  · intro ha S
    exact stable.2 ha (by change OrbitallyStable Ψ K; rw [← pull]; exact inverse (transfer.1.mp S))

/-- The lifted periodic branch of a suspended system, with continuous-time
orbital stability and attraction measured within the conserved parameter fiber. -/
theorem center_manifold_hopf_stability [FiniteDimensional ℝ X]
    (M : CenterManifold.CenterManifoldModel X Y) (rates : RateAssumptions M) (C : X ≃L[ℝ] (ℝ ×
  Plane))
    (frozen : ∀ t z, (C (M.flow t z).1).1 = (C z.1).1)
    (reduced : ∀ (h : X →ᵇ Y), CenterGraph M h → LipschitzWith 1 h →
      ∃ F : ℝ → Plane → Plane, Nonempty (HopfBifurcation.HopfBifurcationModel F) ∧
        ∀ x, C (velocity M (x, h x)).1 = (0, F (C x).1 (C x).2)) :
    ∃ (h : X →ᵇ Y) (_ : CenterGraph M h) (F : ℝ → Plane → Plane)
      (N : HopfBifurcation.HopfBifurcationModel F) (B : HopfBranch F N.toPlanarJet),
      LipschitzWith 1 h ∧ (∀ x, C (velocity M (x,h x)).1 = (0,F (C x).1 (C x).2)) ∧
      ∀ᶠ r in 𝓝[>] (0:ℝ), let μ := r^2*B.q r
        let Φ := levelFlow M.flow (fun p => (C p.1).1) μ frozen
        let γ := fun t => fiberGraphPoint C h μ (B.trajectory μ r t)
        (∀ t, Φ t (γ 0) = γ t) ∧ 0 < B.time (r,B.q r) ∧ Periodic γ (B.time (r,B.q r)) ∧
        (∃ s t, γ s ≠ γ t) ∧
        (N.toPlanarJet.a < 0 → OrbitallyStable Φ (range γ) ∧ OrbitallyAttracting Φ (range γ)) ∧
        (0 < N.toPlanarJet.a → ¬ OrbitallyStable Φ (range γ)) := by
  obtain ⟨h,g,_,_,_,hl,_,_⟩ := center_manifold_hopf M rates C reduced
  obtain ⟨F,⟨N⟩,field⟩ := reduced h g hl
  obtain ⟨B,branch⟩ := graph_branch_stability M rates C frozen N h g hl field
  exact ⟨h,g,F,N,B,hl,field,branch⟩

end FiberBranch

section SpatialSuspension

open CenterManifold Real
open scoped NNReal RealInnerProductSpace BoundedContinuousFunction

/-- A three-dimensional family with a supercritical attracting periodic orbit
in each sufficiently small positive-radius branch fiber. The stable coordinate
of every point on the selected center graph is zero. -/
theorem spatial_suspension_attracting :
    ∀ᶠ a in 𝓝[>] (0:ℝ), ∃ (o : ODEAssumptions SpatialCenter ℝ)
      (_ : RateAssumptions o.model) (N : HopfBifurcation.HopfBifurcationModel (spatialReduced a))
      (B : HopfBranch (spatialReduced a) N.toPlanarJet)
      (frozen : ∀ t p, (spatialCoordinates (o.flow t p).1).1 = (spatialCoordinates p.1).1),
      N.toPlanarJet.a = -a ∧ CenterGraph o.model (fun _ => (0:ℝ)) ∧
      (∀ p, spatialCoordinates (velocity o.model p).1 =
        (0,spatialReduced a (spatialCoordinates p.1).1 (spatialCoordinates p.1).2)) ∧
      (∀ p, (velocity o.model p).2 = -p.2) ∧
      ∀ᶠ r in 𝓝[>] (0:ℝ), let μ := r^2*B.q r
        let Φ := levelFlow o.flow (fun p => (spatialCoordinates p.1).1) μ frozen
        let γ := fun t => fiberGraphPoint spatialCoordinates (fun _ => (0:ℝ)) μ (B.trajectory μ r t)
        (∀ t, Φ t (γ 0) = γ t) ∧ 0 < B.time (r,B.q r) ∧ Periodic γ (B.time (r,B.q r)) ∧
        (∃ s t, γ s ≠ γ t) ∧ OrbitallyStable Φ (range γ) ∧ OrbitallyAttracting Φ (range γ) := by
  filter_upwards [spatial_suspension_data,self_mem_nhdsWithin] with a data ha
  obtain ⟨o,⟨rates⟩,frozen,field,normal,decay⟩ := data
  obtain ⟨N,coeff⟩ := HopfBifurcation.spatial_reduced_model (show 0 < a from ha)
  obtain ⟨h,g,_,_,_,hl,_,_⟩ := center_manifold_hopf o.model rates spatialCoordinates
    (fun h _ _ => ⟨spatialReduced a,⟨N⟩,fun x => field (x,h x)⟩)
  have zeroH : (h : SpatialCenter → ℝ) = fun _ => 0 := by
    funext x
    by_contra nonzero
    have lim := Real.tendsto_exp_atTop.atTop_mul_const (norm_pos_iff.mpr nonzero)
    obtain ⟨s,hs⟩ := (lim.eventually (eventually_gt_atTop ‖h‖)).exists
    have eqn := (g.invariant (-s) (x,h x)).mpr rfl
    change (o.flow (-s) (x,h x)).2 = _ at eqn
    rw [decay,neg_neg] at eqn
    have bd := h.norm_coe_le_norm (o.model.flow (-s) (x,h x)).1
    rw [← eqn,norm_mul,Real.norm_of_nonneg (Real.exp_pos _).le] at bd
    exact hs.not_ge bd
  obtain ⟨B,stable⟩ := graph_branch_stability o.model rates spatialCoordinates frozen N h g hl
    (fun x => field (x,h x))
  refine ⟨o,rates,N,B,frozen,coeff,zeroH ▸ g,field,normal,?_⟩
  rw [zeroH] at stable
  filter_upwards [stable] with r H
  exact ⟨H.1,H.2.1,H.2.2.1,H.2.2.2.1,H.2.2.2.2.1 (by rw [coeff]; exact neg_lt_zero.mpr ha)⟩

end SpatialSuspension

end FormalChem.Dynamics.HopfBifurcation
