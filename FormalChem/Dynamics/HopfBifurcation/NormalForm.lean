module
public import FormalChem.Dynamics.CenterManifold
public import Chemlib.Dynamics.BendixsonDulac
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Planar jets, homological equations and coupling to stable modes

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

/-- Real plane in rotation coordinates. -/
abbrev Plane := ℝ × ℝ

/-- Homogeneous quadratic in the monomial basis x², xy, y². -/
structure Quadratic where
  /-- Coefficient of x². -/
  xx : ℝ
  /-- Coefficient of xy. -/
  xy : ℝ
  /-- Coefficient of y². -/
  yy : ℝ

/-- Homogeneous cubic in the monomial basis x³, x²y, xy², y³. -/
structure Cubic where
  /-- Coefficient of x³. -/
  xxx : ℝ
  /-- Coefficient of x²y. -/
  xxy : ℝ
  /-- Coefficient of xy². -/
  xyy : ℝ
  /-- Coefficient of y³. -/
  yyy : ℝ

/-- Evaluate a homogeneous quadratic at a point. -/
def Quadratic.eval (q : Quadratic) (p : Plane) : ℝ :=
  q.xx * p.1^2 + q.xy * p.1*p.2 + q.yy * p.2^2

/-- Evaluate a homogeneous cubic at a point. -/
def Cubic.eval (k : Cubic) (p : Plane) : ℝ :=
  k.xxx*p.1^3 + k.xxy*p.1^2*p.2 + k.xyy*p.1*p.2^2 + k.yyy*p.2^3

/-- Infinitesimal rotation with angular velocity `w`. -/
def rotation (w : ℝ) (p : Plane) : Plane := (-w*p.2, w*p.1)

/-- Resonant cubic with radial and angular coefficients `a` and `c`. -/
def resonant (a c : ℝ) (p : Plane) : Plane :=
  ((p.1^2+p.2^2)*(a*p.1-c*p.2), (p.1^2+p.2^2)*(c*p.1+a*p.2))

/-- Planar field with two homogeneous quadratic components. -/
def quadraticField (f g : Quadratic) (p : Plane) : Plane := (f.eval p, g.eval p)

/-- Planar field with two homogeneous cubic components. -/
def cubicField (f g : Cubic) (p : Plane) : Plane := (f.eval p, g.eval p)

/-- Directional derivative of a homogeneous quadratic. -/
protected theorem quadratic_deriv (q : Quadratic) (p v : Plane) :
    fderiv ℝ q.eval p v = (2*q.xx*p.1 + q.xy*p.2)*v.1 +
      (q.xy*p.1 + 2*q.yy*p.2)*v.2 := by
  let x := ContinuousLinearMap.fst ℝ ℝ ℝ
  let y := ContinuousLinearMap.snd ℝ ℝ ℝ
  have dx := x.hasFDerivAt (x := p)
  have dy := y.hasFDerivAt (x := p)
  have h := ((((dx.pow 2).const_mul q.xx).add (((dx.const_mul q.xy).mul dy))).add
    ((dy.pow 2).const_mul q.yy)).fderiv
  change fderiv ℝ q.eval p = _ at h
  rw [h]
  simp [x,y]
  ring

/-- Directional derivative of a homogeneous cubic. -/
protected theorem cubic_deriv (k : Cubic) (p v : Plane) :
    fderiv ℝ k.eval p v =
      (3*k.xxx*p.1^2+2*k.xxy*p.1*p.2+k.xyy*p.2^2)*v.1 +
      (k.xxy*p.1^2+2*k.xyy*p.1*p.2+3*k.yyy*p.2^2)*v.2 := by
  let x := ContinuousLinearMap.fst ℝ ℝ ℝ
  let y := ContinuousLinearMap.snd ℝ ℝ ℝ
  have dx := x.hasFDerivAt (x := p)
  have dy := y.hasFDerivAt (x := p)
  have h := (((((dx.pow 3).const_mul k.xxx).add (((dx.pow 2).const_mul k.xxy).mul dy)).add
    ((dx.const_mul k.xyy).mul (dy.pow 2))).add ((dy.pow 3).const_mul k.yyy)).fderiv
  change fderiv ℝ k.eval p = _ at h
  rw [h]
  simp [x,y]
  ring

/-- Differentiate the quadratic field componentwise. -/
protected theorem quadraticField_deriv (f g : Quadratic) (p v : Plane) :
    fderiv ℝ (quadraticField f g) p v = (fderiv ℝ f.eval p v,fderiv ℝ g.eval p v) := by
  have h (q : Quadratic) : DifferentiableAt ℝ q.eval p := by unfold Quadratic.eval; fun_prop
  exact congrArg (fun (L : Plane →L[ℝ] Plane) => L v)
    (((h f).hasFDerivAt.prodMk (h g).hasFDerivAt).fderiv)

/-- Differentiate the cubic field componentwise. -/
protected theorem cubicField_deriv (f g : Cubic) (p v : Plane) :
    fderiv ℝ (cubicField f g) p v = (fderiv ℝ f.eval p v,fderiv ℝ g.eval p v) := by
  have h (q : Cubic) : DifferentiableAt ℝ q.eval p := by unfold Cubic.eval; fun_prop
  exact congrArg (fun (L : Plane →L[ℝ] Plane) => L v)
    (((h f).hasFDerivAt.prodMk (h g).hasFDerivAt).fderiv)

/-- Quadratic correction solving the nonresonant homological equation. -/
def quadraticChange (w : ℝ) (f g : Quadratic) : Quadratic × Quadratic :=
  (⟨(-f.xy-g.xx-2*g.yy)/(3*w), (2*f.xx-2*f.yy+g.xy)/(3*w),
     (f.xy-2*g.xx-g.yy)/(3*w)⟩,
   ⟨(f.xx+2*f.yy-g.xy)/(3*w), (-f.xy+2*g.xx-2*g.yy)/(3*w),
     (2*f.xx+f.yy+g.xy)/(3*w)⟩)

/-- The quadratic change solves the homological equation for nonzero frequency. -/
theorem quadratic_homological {w : ℝ} (hw : w ≠ 0) (f g : Quadratic) (p : Plane) :
    let H := quadraticChange w f g
    let h := quadraticField H.1 H.2
    fderiv ℝ h p (rotation w p) - rotation w (h p) = quadraticField f g p := by
  dsimp only
  rw [HopfBifurcation.quadraticField_deriv, HopfBifurcation.quadratic_deriv,
      HopfBifurcation.quadratic_deriv]
  ext <;> simp [quadraticChange,quadraticField,Quadratic.eval,rotation] <;> field_simp <;> ring

/-- Cubic coefficients of k + Dq · (h₁,h₂) after eliminating the quadratic field. -/
def correctedCubic (k : Cubic) (q h₁ h₂ : Quadratic) : Cubic :=
  ⟨k.xxx+2*q.xx*h₁.xx+q.xy*h₂.xx,
   k.xxy+2*q.xx*h₁.xy+q.xy*h₁.xx+q.xy*h₂.xy+2*q.yy*h₂.xx,
   k.xyy+2*q.xx*h₁.yy+q.xy*h₁.xy+q.xy*h₂.yy+2*q.yy*h₂.xy,
   k.yyy+q.xy*h₁.yy+2*q.yy*h₂.yy⟩

/-- The cubic correction adds the directional derivative of the quadratic. -/
theorem correctedCubic_eval (k : Cubic) (q h₁ h₂ : Quadratic) (p : Plane) :
    (correctedCubic k q h₁ h₂).eval p =
      k.eval p + fderiv ℝ q.eval p (quadraticField h₁ h₂ p) := by
  rw [HopfBifurcation.quadratic_deriv]
  simp [correctedCubic,Cubic.eval,quadraticField,Quadratic.eval]
  ring

/-- Radial coefficient of the resonant cubic. -/
def radialCoefficient (u v : Cubic) : ℝ := (3*u.xxx+u.xyy+v.xxy+3*v.yyy)/8

/-- Angular coefficient of the resonant cubic. -/
def angularCoefficient (u v : Cubic) : ℝ := (-u.xxy-3*u.yyy+3*v.xxx+v.xyy)/8

/-- Solution of the cubic homological equation with both x³ change coefficients zero. -/
def cubicChange (w : ℝ) (u v : Cubic) : Cubic × Cubic :=
  (⟨0,(5*u.xxx-u.xyy-v.xxy-3*v.yyy)/(8*w),(3*u.xxy-3*u.yyy-v.xxx+v.xyy)/(8*w),
    (u.xxx+u.xyy-v.xxy-v.yyy)/(4*w)⟩,
   ⟨0,(u.xxy+3*u.yyy+5*v.xxx-v.xyy)/(8*w),(u.xxx-u.xyy+3*v.xxy-3*v.yyy)/(8*w),
    (u.xxy+u.yyy+v.xxx+v.xyy)/(4*w)⟩)

/-- The cubic homological equation separates the resonant component. -/
theorem cubic_homological {w : ℝ} (hw : w ≠ 0) (u v : Cubic) (p : Plane) :
    let H := cubicChange w u v
    let h := cubicField H.1 H.2
    fderiv ℝ h p (rotation w p) - rotation w (h p) +
      resonant (radialCoefficient u v) (angularCoefficient u v) p = cubicField u v p := by
  dsimp only
  rw [HopfBifurcation.cubicField_deriv,HopfBifurcation.cubic_deriv,HopfBifurcation.cubic_deriv]
  ext <;> simp [cubicChange,cubicField,Cubic.eval,rotation,resonant,radialCoefficient,
    angularCoefficient] <;> field_simp <;> ring

/-- Physical-time first Lyapunov coefficient in standard rotation coordinates.
Arguments are partial derivatives, without Taylor factorials. -/
def firstLyapunov (w fxx fxy fyy gxx gxy gyy fxxx fxyy gxxy gyyy : ℝ) : ℝ :=
  (fxxx+fxyy+gxxy+gyyy)/16 +
    (fxy*(fxx+fyy)-gxy*(gxx+gyy)-fxx*gxx+fyy*gyy)/(16*w)

/-- The first Lyapunov coefficient equals the resonant radial coefficient. -/
theorem firstLyapunov_eq_resonant {w : ℝ} (hw : w ≠ 0) (f g : Quadratic) (u v : Cubic) :
    let H := quadraticChange w f g
    radialCoefficient (correctedCubic u f H.1 H.2) (correctedCubic v g H.1 H.2) =
      firstLyapunov w (2*f.xx) f.xy (2*f.yy) (2*g.xx) g.xy (2*g.yy)
        (6*u.xxx) (2*u.xyy) (2*v.xxy) (6*v.yyy) := by
  dsimp [quadraticChange,radialCoefficient,correctedCubic,firstLyapunov]
  field_simp
  ring

/-- Taylor data in real rotation coordinates. The real and imaginary
derivatives of the eigenvalue with positive imaginary part are d and b.
Quadratic and cubic coefficients include their Taylor factorials. -/
structure PlanarJet where
  /-- Angular frequency at the crossing. -/
  w : ℝ
  /-- Parameter derivative of the real eigenvalue part. -/
  d : ℝ
  /-- Parameter derivative of the imaginary eigenvalue part. -/
  b : ℝ
  /-- Quadratic part of the first component. -/
  f : Quadratic
  /-- Quadratic part of the second component. -/
  g : Quadratic
  /-- Cubic part of the first component. -/
  u : Cubic
  /-- Cubic part of the second component. -/
  v : Cubic
  /-- Diagonal entry of the traceless symmetric variation. -/
  diagonalShear : ℝ := 0
  /-- Off-diagonal entry of the symmetric variation. -/
  offDiagonalShear : ℝ := 0

namespace PlanarJet

/-- Quadratic part of the planar jet. -/
def Q (J : PlanarJet) := quadraticField J.f J.g
/-- Cubic part of the planar jet. -/
def C (J : PlanarJet) := cubicField J.u J.v
/-- First parameter variation of the linear field. -/
def linearVariation (J : PlanarJet) (z : Plane) := J.d • z + rotation J.b z +
  (J.diagonalShear*z.1+J.offDiagonalShear*z.2,J.offDiagonalShear*z.1-J.diagonalShear*z.2)

/-- The quadratic correction is subtracted when passing from original to
normal coordinates. -/
def H₂ (J : PlanarJet) := let h := quadraticChange J.w J.f J.g; quadraticField h.1 h.2

/-- Negate all coefficients of a quadratic form. -/
def negQuad (q : Quadratic) : Quadratic := ⟨-q.xx,-q.xy,-q.yy⟩

/-- Cubic coefficients after eliminating the quadratic terms. -/
def transformedCubic (J : PlanarJet) : Cubic × Cubic :=
  let H := quadraticChange J.w J.f J.g
  (correctedCubic J.u (negQuad H.1) J.f J.g, correctedCubic J.v (negQuad H.2) J.f J.g)

/-- Radial coefficient in normal coordinates. -/
def a (J : PlanarJet) := radialCoefficient J.transformedCubic.1 J.transformedCubic.2
/-- Angular coefficient in normal coordinates. -/
def c (J : PlanarJet) := angularCoefficient J.transformedCubic.1 J.transformedCubic.2

/-- Cubic correction to the coordinate map. -/
def H₃ (J : PlanarJet) :=
  let B := J.transformedCubic
  let h := cubicChange J.w B.1 B.2
  cubicField h.1 h.2

/-- Normal coordinates through cubic order. -/
def coordinates (J : PlanarJet) (z : Plane) := z-J.H₂ z-J.H₃ z

/-- The radial coefficient agrees with the derivative formula for the Lyapunov coefficient. -/
theorem coefficient_formula (J : PlanarJet) (hw : J.w ≠ 0) :
    J.a = firstLyapunov J.w (2*J.f.xx) J.f.xy (2*J.f.yy) (2*J.g.xx) J.g.xy (2*J.g.yy)
      (6*J.u.xxx) (2*J.u.xyy) (2*J.v.xxy) (6*J.v.yyy) := by
  dsimp [a,transformedCubic,negQuad,quadraticChange,radialCoefficient,correctedCubic,firstLyapunov]
  field_simp
  ring

/-- The transformed cubic consists of the resonant terms. -/
protected theorem cubic_identity (J : PlanarJet) (hw : J.w ≠ 0) (z : Plane) :
    J.C z - fderiv ℝ J.H₂ z (J.Q z) - fderiv ℝ J.H₃ z (rotation J.w z) +
      rotation J.w (J.H₃ z) = resonant J.a J.c z := by
  have eqn : J.C z - fderiv ℝ J.H₂ z (J.Q z) =
      cubicField J.transformedCubic.1 J.transformedCubic.2 z := by
    simp only [C,H₂,HopfBifurcation.quadraticField_deriv,transformedCubic,cubicField,Prod.sub_def,
      correctedCubic_eval,HopfBifurcation.quadratic_deriv,negQuad,Q]
    ext <;> dsimp <;> ring
  rw [eqn]
  have H := cubic_homological hw J.transformedCubic.1 J.transformedCubic.2 z
  change fderiv ℝ J.H₃ z (rotation J.w z) - rotation J.w (J.H₃ z) + resonant J.a J.c z = _ at H
  rw [← H]
  change _ - _ + _ - _ + _ = _
  abel

/-- The quadratic field is smooth. -/
protected theorem q_smooth (f g : Quadratic) : ContDiff ℝ ∞ (quadraticField f g) := by
  unfold quadraticField Quadratic.eval; fun_prop

private theorem c_smooth (u v : Cubic) : ContDiff ℝ ∞ (cubicField u v) := by
  unfold cubicField Cubic.eval; fun_prop

/-- The quadratic coordinate correction is smooth. -/
protected theorem H₂_smooth (J : PlanarJet) : ContDiff ℝ ∞ J.H₂ := PlanarJet.q_smooth ..
/-- The cubic coordinate correction is smooth. -/
protected theorem H₃_smooth (J : PlanarJet) : ContDiff ℝ ∞ J.H₃ := c_smooth ..

/-- The coordinate change is tangent to the identity at zero. -/
theorem coordinates_tangent (J : PlanarJet) :
    HasFDerivAt J.coordinates (ContinuousLinearMap.id ℝ Plane) 0 := by
  have h₂ : fderiv ℝ J.H₂ 0 = 0 := by
    apply ContinuousLinearMap.ext
    intro z
    simp [H₂,HopfBifurcation.quadraticField_deriv,HopfBifurcation.quadratic_deriv]
  have h₃ : fderiv ℝ J.H₃ 0 = 0 := by
    apply ContinuousLinearMap.ext
    intro z
    simp [H₃,HopfBifurcation.cubicField_deriv,HopfBifurcation.cubic_deriv]
  change HasFDerivAt (id - J.H₂ - J.H₃) _ _
  simpa only [h₂,h₃,sub_zero] using ((hasFDerivAt_id (𝕜 := ℝ) (0:Plane)).sub
    ((PlanarJet.H₂_smooth J).differentiable (by simp) 0).hasFDerivAt).sub
    ((PlanarJet.H₃_smooth J).differentiable (by simp) 0).hasFDerivAt

/-- Scaling laws for both coordinate corrections and their derivatives. -/
protected theorem homogeneity (J : PlanarJet) (r : ℝ) (z v : Plane) :
    J.H₂ (r • z) = r^2 • J.H₂ z ∧ J.H₃ (r • z) = r^3 • J.H₃ z ∧
    fderiv ℝ J.H₂ (r • z) v = r • fderiv ℝ J.H₂ z v ∧
    fderiv ℝ J.H₃ (r • z) v = r^2 • fderiv ℝ J.H₃ z v := by
  refine ⟨?_,?_,?_,?_⟩ <;>
    simp only [H₂, H₃, HopfBifurcation.quadraticField_deriv, HopfBifurcation.cubicField_deriv,
        HopfBifurcation.quadratic_deriv, HopfBifurcation.cubic_deriv,
      quadraticField,cubicField,Quadratic.eval,Cubic.eval] <;>
    apply Prod.ext <;> dsimp <;> ring

end PlanarJet

/-- The ordinary Fréchet derivatives imply the weighted jet used for
shooting. The mixed derivative is the derivative of the spatial
linearization along the equilibrium branch. -/
theorem velocity_jet_of_derivatives (J : PlanarJet) (V : ℝ × Plane → Plane)
    (smooth : ContDiff ℝ ∞ V) (zero : V 0 = 0)
    (linear : ∀ h : ℝ × Plane, fderiv ℝ V 0 h = rotation J.w h.2)
    (quadratic : ∀ z, iteratedFDeriv ℝ 2 V 0 (fun _ => (0, z)) = (2 : ℝ) • J.Q z)
    (mixed : ∀ (k : ℝ) (z : Plane),
      iteratedFDeriv ℝ 2 V 0 ![(k, 0), (0, z)] = k • J.linearVariation z ∧
      iteratedFDeriv ℝ 2 V 0 ![(0, z), (k, 0)] = k • J.linearVariation z)
    (cubic : ∀ z, iteratedFDeriv ℝ 3 V 0 (fun _ => (0, z)) = (6 : ℝ) • J.C z) (ν : ℝ) (z : Plane) :
    Tendsto (fun r : ℝ => (r^3)⁻¹ • (V (r^2*ν,r • z)-r • rotation J.w z-r^2 • J.Q z))
      (𝓝[>] 0) (𝓝 (J.C z+ν • J.linearVariation z)) := by
  let p (r : ℝ) : ℝ × Plane := (r^2*ν,r • z)
  let p' (r : ℝ) : ℝ × Plane := (2*r*ν,z)
  let p'' : ℝ × Plane := (2*ν,0)
  have cp : ContDiff ℝ ∞ p := by unfold p; fun_prop
  have d₁ (r : ℝ) : HasDerivAt p (p' r) r := by
    convert ((((hasDerivAt_id r).pow 2).mul_const ν).prodMk ((hasDerivAt_id
        r).smul_const z)) using 1
    · rfl
    · simp [p']
  have d₂ (r : ℝ) : HasDerivAt p' p'' r := by
    simpa only [p',p'',id_eq,mul_one] using
      ((((hasDerivAt_id r).const_mul 2).mul_const ν).prodMk (hasDerivAt_const r z))
  have p2 : iteratedDeriv 2 p = fun _ => p'' := by
    rw [iteratedDeriv_succ,iteratedDeriv_one,show deriv p = p' from funext fun r => (d₁ r).deriv]
    exact funext fun r => (d₂ r).deriv
  have p3 : iteratedDeriv 3 p = 0 := by rw [iteratedDeriv_succ,p2]; funext r; simp
  have at0 : p 0 = 0 := by simp [p]
  have dp : deriv p 0 = (0,z) := by simpa [p'] using (d₁ 0).deriv
  let f := V ∘ p
  have cft : ContDiff ℝ 3 f := (smooth.comp cp).of_le (by simp)
  have df : deriv f 0 = rotation J.w z := by
    rw [show deriv f 0 = fderiv ℝ V (p 0) (p' 0) from
      ((smooth.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt 0 (d₁ 0)).deriv,at0,linear]
  have qf : iteratedDeriv 2 f 0 = (2:ℝ) • J.Q z := by
    rw [iteratedDeriv_vcomp_two (smooth.of_le (by simp)).contDiffAt (cp.of_le (by simp)).contDiffAt,
      at0,dp,p2,quadratic,linear]
    simp [p'',rotation]
  have cf : iteratedDeriv 3 f 0 = (6:ℝ) • (J.C z+ν • J.linearVariation z) := by
    rw [iteratedDeriv_vcomp_three (smooth.of_le (by simp)).contDiffAt (cp.of_le
        (by simp)).contDiffAt,
      at0,dp,p2,p3,cubic,(mixed (2*ν) z).1,(mixed (2*ν) z).2]
    simp only [Pi.zero_apply,map_zero,add_zero,two_smul]
    module
  have rem := (taylor_isLittleO_univ (x₀ := 0) cft).tendsto_inv_smul_nhds_zero
  have expand (r : ℝ) : taylorWithinEval f 3 univ 0 r =
      r • rotation J.w z+r^2 • J.Q z+r^3 • (J.C z+ν • J.linearVariation z) := by
    rw [show (3:ℕ) = 2+1 by decide, taylorWithinEval_succ, taylorWithinEval_succ,
        taylorWithinEval_succ,
      taylor_within_zero_eval]
    simp only [iteratedDerivWithin_univ,qf,cf,
      show f 0 = 0 by change V (p 0) = _; rw [at0,zero],sub_zero]
    norm_num [Nat.factorial,iteratedDeriv_one,df]
    module
  simp only [sub_zero,expand] at rem
  have sum := (rem.mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))).add_const
      (J.C z+ν • J.linearVariation z)
  rw [zero_add] at sum
  apply sum.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  have cancel : (r^3)⁻¹*r^3 = 1 := inv_mul_cancel₀ (pow_ne_zero 3 (ne_of_gt (show 0 < r from hr)))
  change (r^3)⁻¹ • (f r-(_+_+_)) + _ = (r^3)⁻¹ • (f r-_-_)
  simp only [smul_sub,smul_add,smul_smul,cancel,one_smul,← mul_assoc,one_mul]
  abel

/-- Quadratic coefficient of a scalar stable graph, in the basis x², xy, y². -/
def stableGraphQuadratic (γ w : ℝ) (g : Quadratic) : Quadratic :=
  let D := γ*(γ^2+4*w^2)
  ⟨((γ^2+2*w^2)*g.xx-γ*w*g.xy+2*w^2*g.yy)/D,
    (2*w*g.xx+γ*g.xy-2*w*g.yy)/(γ^2+4*w^2),
    (2*w^2*g.xx+γ*w*g.xy+(γ^2+2*w^2)*g.yy)/D⟩

/-- Positive decay determines a unique quadratic stable graph. -/
theorem stableGraphQuadratic_unique {γ w : ℝ} (hγ : 0 < γ) (g h : Quadratic) :
    (∀ z, fderiv ℝ h.eval z (rotation w z) + γ*h.eval z = g.eval z) ↔
      h = stableGraphQuadratic γ w g := by
  have pos : 0 < γ^2+4*w^2 := by positivity
  constructor
  · intro H
    have A := H (1,0)
    have B := H (0,1)
    have C := H (1,1)
    simp [HopfBifurcation.quadratic_deriv,rotation,Quadratic.eval] at A B C
    cases h
    congr 1 <;> simp only at * <;> field_simp [pos.ne',hγ.ne']
    all_goals first
      | linear_combination (γ^2+2*w^2+γ*w)*A + (2*w^2+γ*w)*B - γ*w*C
      | linear_combination (2*w-γ)*A + (-2*w-γ)*B + γ*C
      | linear_combination (2*w^2-γ*w)*A + (γ^2+2*w^2-γ*w)*B + γ*w*C
  · rintro rfl z
    rw [HopfBifurcation.quadratic_deriv]
    dsimp [Quadratic.eval,rotation,stableGraphQuadratic]
    field_simp [pos.ne',hγ.ne']
    ring

section StableBlock

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

private def graphRay (h : Plane → Y) (z : Plane) (r : ℝ) : Plane × Y :=
  (r • z,h (r • z))

private theorem graphRay_derivatives {h : Plane → Y} (ch : ContDiff ℝ 3 h)
    (h0 : h 0 = 0) (flat : fderiv ℝ h 0 = 0) (z : Plane) :
    graphRay h z 0 = 0 ∧ deriv (graphRay h z) 0 = (z,0) ∧
    iteratedDeriv 2 (graphRay h z) 0 = (0,fderiv ℝ (fderiv ℝ h) 0 z z) ∧
    (iteratedDeriv 3 (graphRay h z) 0).1 = 0 := by
  let A (r : ℝ) := fderiv ℝ h (r • z)
  have line (r : ℝ) : HasDerivAt (fun s : ℝ => s • z) z r := by
    simpa using (hasDerivAt_id r).smul_const z
  have DA (r : ℝ) : HasDerivAt A (fderiv ℝ (fderiv ℝ h) (r • z) z) r :=
    ((ch.fderiv_right (m := 2) (by norm_num)).differentiable
        (by norm_num) _).hasFDerivAt.comp_hasDerivAt r (line r)
  have first (r : ℝ) : deriv (graphRay h z) r = (z,A r z) :=
    ((line r).prodMk ((ch.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt r
        (line r))).deriv
  have second (r : ℝ) : iteratedDeriv 2 (graphRay h z) r =
      (0,fderiv ℝ (fderiv ℝ h) (r • z) z z) := by
    rw [iteratedDeriv_succ,iteratedDeriv_one,funext first]
    simpa using ((hasDerivAt_const r z).prodMk ((DA r).clm_apply (hasDerivAt_const r z))).deriv
  refine ⟨by simp only [graphRay,zero_smul,h0]; rfl,by simp [first,A,flat],by simp [second],?_⟩
  rw [iteratedDeriv_succ,funext second]
  have _cd : Differentiable ℝ (fderiv ℝ (fderiv ℝ h)) :=
    (((ch.fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1)
        (by norm_num)).differentiable one_ne_zero)
  have HH : DifferentiableAt ℝ (fun r : ℝ => fderiv ℝ (fderiv ℝ h) (r • z) z z) 0 := by fun_prop
  exact congrArg Prod.fst ((hasDerivAt_const (0:ℝ) (0:Plane)).prodMk HH.hasDerivAt).deriv

private theorem second_pairing {A : ℝ → Plane →L[ℝ] Y} {v : ℝ → Plane}
    (cA : ContDiff ℝ 2 A) (cv : ContDiff ℝ 2 v) (A₀ : A 0 = 0) (v₀ : v 0 = 0) :
    iteratedDeriv 2 (fun r => A r (v r)) 0 = (2:ℝ) • (deriv A 0) (deriv v 0) := by
  have da (r : ℝ) := (cA.differentiable (by norm_num) r).hasDerivAt
  have dv (r : ℝ) := (cv.differentiable (by norm_num) r).hasDerivAt
  have dA := ((cA.deriv' (n := 1)).differentiable one_ne_zero 0).hasDerivAt
  have dV := ((cv.deriv' (n := 1)).differentiable one_ne_zero 0).hasDerivAt
  rw [iteratedDeriv_succ,iteratedDeriv_one,funext (fun r => ((da r).clm_apply (dv r)).deriv)]
  simpa only [Pi.add_def,A₀,v₀,map_zero,zero_apply,zero_add,add_zero,two_smul]
    using ((dA.clm_apply (dv 0)).add ((da 0).clm_apply dV)).deriv

/-- Coefficients of one half of the Hessian of the graph height at the origin. -/
def graphTaylorQuadratic (h : Plane → ℝ) : Quadratic :=
  let H := fderiv ℝ (fderiv ℝ h) 0
  ⟨H (1,0) (1,0)/2,H (1,0) (0,1),H (0,1) (0,1)/2⟩

private theorem graphTaylor_polar {h : Plane → ℝ} (ch : ContDiff ℝ 3 h) (z v : Plane) :
    fderiv ℝ (graphTaylorQuadratic h).eval z v = fderiv ℝ (fderiv ℝ h) 0 z v := by
  let H := fderiv ℝ (fderiv ℝ h) 0
  have sym : H (0,1) (1,0) = H (1,0) (0,1) := ch.contDiffAt.isSymmSndFDerivAt (by norm_num) _ _
  have basis (p : Plane) : p = p.1 • ((1,0):Plane) + p.2 • ((0,1):Plane) := by ext <;> simp
  rw [HopfBifurcation.quadratic_deriv]
  change _ = H z v
  conv_rhs => rw [basis z,basis v]
  simp only [map_add,map_smul,add_apply,smul_apply,
    smul_eq_mul,sym,graphTaylorQuadratic]
  dsimp [H]
  ring

private theorem graphTaylor_diag {h : Plane → ℝ} (ch : ContDiff ℝ 3 h) (z : Plane) :
    fderiv ℝ (fderiv ℝ h) 0 z z = 2*(graphTaylorQuadratic h).eval z := by
  rw [← graphTaylor_polar ch,HopfBifurcation.quadratic_deriv]
  unfold Quadratic.eval
  ring

private theorem projected_hessian (ℓ : Y →L[ℝ] ℝ) {h : Plane → Y} (ch : ContDiff ℝ 3 h)
    (z v : Plane) : fderiv ℝ (fderiv ℝ (ℓ ∘ h)) 0 z v = ℓ (fderiv ℝ (fderiv ℝ h) 0 z v) := by
  have H := congrArg (fun D : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Plane) ℝ => D ![z,v])
    (ℓ.iteratedFDeriv_comp_left (x := 0) ch.contDiffAt (i := 2) (by norm_num))
  change iteratedFDeriv ℝ 2 (ℓ ∘ h) 0 ![z,v] = ℓ (iteratedFDeriv ℝ 2 h 0 ![z,v]) at H
  simpa only [iteratedFDeriv_two_apply,
    Matrix.cons_val_zero,Matrix.cons_val_one] using H

/-- Twice differentiating the graph invariance equation determines the entire
quadratic Taylor term from the normal component of the ambient velocity. -/
theorem centerGraph_quadratic_homological {γ w : ℝ} (hγ : 0 < γ)
    (f : Plane × Y → Plane) (g : Plane × Y → Y) (h : Plane → Y) (gxx gxy gyy : Y)
    (cf : ContDiff ℝ 2 f) (cg : ContDiff ℝ 2 g) (ch : ContDiff ℝ 3 h)
    (h₀ : h 0 = 0) (tangent : fderiv ℝ h 0 = 0) (f₀ : f 0 = 0)
    (df : ∀ z, fderiv ℝ f 0 (z, 0) = rotation w z)
    (dg : ∀ p, fderiv ℝ g 0 p = (-γ) • p.2)
    (forcing : ∀ z, iteratedFDeriv ℝ 2 g 0 (fun _ => (z, 0)) = (2 : ℝ) •
      (z.1 ^ 2 • gxx + (z.1 * z.2) • gxy + z.2 ^ 2 • gyy))
    (inv : ∀ᶠ z in 𝓝 0, fderiv ℝ h z (f (z, h z)) = g (z, h z)) :
    ∀ ℓ : Y →L[ℝ] ℝ, graphTaylorQuadratic (ℓ ∘ h) =
      stableGraphQuadratic γ w ⟨ℓ gxx,ℓ gxy,ℓ gyy⟩ := by
  intro ℓ
  apply (stableGraphQuadratic_unique hγ ..).mp
  intro z
  let p := graphRay h z
  let A (r : ℝ) := fderiv ℝ h (r • z)
  have cp : ContDiff ℝ 3 p := by change ContDiff ℝ 3 (fun r : ℝ => (r • z,h (r • z))); fun_prop
  have line : HasDerivAt (fun r : ℝ => r • z) z 0 := by
      simpa using (hasDerivAt_id (0:ℝ)).smul_const z
  obtain ⟨p₀,p₁,p₂,_⟩ := graphRay_derivatives ch h₀ tangent z
  change p 0 = 0 at p₀
  change deriv p 0 = _ at p₁
  change iteratedDeriv 2 p 0 = _ at p₂
  have cD := ch.fderiv_right (m := 2) (by norm_num)
  have DA : deriv A 0 = fderiv ℝ (fderiv ℝ h) 0 z := by
    simpa only [A,comp_def,zero_smul] using
      ((cD.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt 0 line).deriv
  have DV : deriv (f ∘ p) 0 = rotation w z := by
    rw [((cf.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt 0
      (cp.differentiable (by norm_num) _).hasDerivAt).deriv,p₀,p₁,df]
  have cA : ContDiff ℝ 2 A := cD.comp (by fun_prop : ContDiff ℝ 2 (fun r : ℝ => r • z))
  have eqn : (fun r => A r ((f ∘ p) r)) =ᶠ[𝓝 0] g ∘ p :=
    (show Tendsto (fun r : ℝ =>
        r • z) (𝓝 0) (𝓝 0) by simpa using line.continuousAt.tendsto).eventually inv
  have hh := eqn.iteratedDeriv_eq (n := 2)
  rw [second_pairing cA (cf.comp (cp.of_le (by norm_num))) (by simp [A,tangent])
    (by simp [comp_apply,p₀,f₀]),DA,DV,iteratedDeriv_vcomp_two cg.contDiffAt
    (cp.of_le (by norm_num)).contDiffAt,p₀,p₁,p₂,forcing,dg] at hh
  have chℓ := ℓ.contDiff.comp ch
  have hp := congrArg ℓ hh
  simp only [map_add,map_smul,smul_eq_mul] at hp
  rw [graphTaylor_polar chℓ,projected_hessian ℓ ch]
  rw [← projected_hessian ℓ ch z z,graphTaylor_diag chℓ] at hp
  dsimp only [Quadratic.eval] at hp ⊢
  linear_combination hp/2

/-- The contribution of the tangential mixed derivative to each cubic monomial. -/
def addGraphCoupling (k : Cubic) (b : Plane) (q : Quadratic) : Cubic :=
  ⟨k.xxx+b.1*q.xx,k.xxy+b.1*q.xy+b.2*q.xx,k.xyy+b.1*q.yy+b.2*q.xy,k.yyy+b.2*q.yy⟩

/-- Four normal projections supply the mixed cubic corrections to the two
Cartesian velocity components, one for each center coordinate. -/
def coupledPlanarJet (J : PlanarJet) (ux uy vx vy : Quadratic) : PlanarJet :=
  {J with u := addGraphCoupling (addGraphCoupling J.u (1,0) ux) (0,1) uy,
          v := addGraphCoupling (addGraphCoupling J.v (1,0) vx) (0,1) vy}

/-- For the stable block −γI, the ambient Taylor coefficients determine
the reduced cubic jet in every center direction. The four linear forms give
the x and y components of its two mixed tangential derivatives. -/
theorem highDim_reduced_firstLyapunov (J : PlanarJet) (hw : 0 < J.w)
    {γ : ℝ} (hγ : 0 < γ) (g : Plane × Y → Y) (gxx gxy gyy : Y)
    (ux uy vx vy : Y →L[ℝ] ℝ) (f : Plane × Y → Plane) (h : Plane → Y)
    (cf : ContDiff ℝ 3 f) (ch : ContDiff ℝ 3 h) (h₀ : h 0 = 0)
    (tangent : fderiv ℝ h 0 = 0) (f₀ : f 0 = 0) (cg : ContDiff ℝ 2 g)
    (dg : ∀ p, fderiv ℝ g 0 p = (-γ) • p.2)
    (forcing : ∀ z, iteratedFDeriv ℝ 2 g 0 (fun _ => (z, 0)) = (2 : ℝ) •
      (z.1 ^ 2 • gxx + (z.1 * z.2) • gxy + z.2 ^ 2 • gyy))
    (inv : ∀ᶠ z in 𝓝 0, fderiv ℝ h z (f (z, h z)) = g (z, h z))
    (df : ∀ p, fderiv ℝ f 0 p = rotation J.w p.1)
    (quad : ∀ z, iteratedFDeriv ℝ 2 f 0 (fun _ => (z, 0)) = (2 : ℝ) • J.Q z)
    (mixed : ∀ z s, fderiv ℝ (fderiv ℝ f) 0 (z, 0) (0, s) =
      (z.1 * ux s + z.2 * uy s, z.1 * vx s + z.2 * vy s))
    (cube : ∀ z, iteratedFDeriv ℝ 3 f 0 (fun _ => (z, 0)) = (6 : ℝ) • J.C z) :
    let q := fun ℓ : Y →L[ℝ] ℝ => stableGraphQuadratic γ J.w ⟨ℓ gxx,ℓ gxy,ℓ gyy⟩
    let R := coupledPlanarJet J (q ux) (q uy) (q vx) (q vy)
    (∀ z, let v := fun r : ℝ => f (r • z,h (r • z))
          deriv v 0 = rotation J.w z ∧ iteratedDeriv 2 v 0 = (2:ℝ) • R.Q z ∧
          iteratedDeriv 3 v 0 = (6:ℝ) • R.C z) ∧
    R.a = J.a + (3*(q ux).xx + (q ux).yy + (q uy).xy +
      (q vx).xy + (q vy).xx + 3*(q vy).yy)/8 := by
  intro q R
  have projected (ℓ : Y →L[ℝ] ℝ) (z : Plane) : ℓ (fderiv ℝ (fderiv ℝ h) 0 z z) =
      2*(q ℓ).eval z := by
    rw [← projected_hessian ℓ ch,graphTaylor_diag (ℓ.contDiff.comp ch),
      centerGraph_quadratic_homological hγ f g h gxx gxy gyy (cf.of_le (by norm_num))
          cg ch h₀ tangent f₀
        (fun z => df (z,0)) dg forcing inv]
  constructor
  · intro z
    let p := graphRay h z
    have cp : ContDiff ℝ 3 p := by change ContDiff ℝ 3 (fun r : ℝ => (r • z,h (r • z))); fun_prop
    obtain ⟨p₀,p₁,p₂,p₃⟩ := graphRay_derivatives ch h₀ tangent z
    change p 0 = 0 at p₀
    change deriv p 0 = _ at p₁
    change iteratedDeriv 2 p 0 = _ at p₂
    change (iteratedDeriv 3 p 0).1 = _ at p₃
    change deriv (f ∘ p) 0 = _ ∧ iteratedDeriv 2 (f ∘ p) 0 = _ ∧ iteratedDeriv 3 (f ∘ p) 0 = _
    refine ⟨?_,?_,?_⟩
    · rw [((cf.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt 0
        (cp.differentiable (by norm_num) _).hasDerivAt).deriv,p₀,p₁,df]
    · rw [iteratedDeriv_vcomp_two (cf.of_le (by norm_num)).contDiffAt (cp.of_le
        (by norm_num)).contDiffAt,
        p₀,p₁,p₂,quad,df]
      simp [rotation,R,coupledPlanarJet,PlanarJet.Q]
    · rw [iteratedDeriv_vcomp_three cf.contDiffAt cp.contDiffAt,p₀,p₁,p₂,cube,df,p₃]
      simp only [iteratedFDeriv_two_apply,Matrix.cons_val_zero,Matrix.cons_val_one]
      rw [cf.contDiffAt.isSymmSndFDerivAt (by norm_num) (0,_) (z,0),mixed]
      simp only [projected]
      apply Prod.ext <;> simp [R,coupledPlanarJet,addGraphCoupling,rotation,PlanarJet.C,
        cubicField,Cubic.eval,Quadratic.eval] <;> ring
  · rw [R.coefficient_formula hw.ne',J.coefficient_formula hw.ne']
    dsimp [R,coupledPlanarJet,addGraphCoupling,firstLyapunov]
    ring

end StableBlock

/-- Squared Euclidean radius in Cartesian coordinates. -/
def radiusSq (z : Plane) : ℝ := z.1^2 + z.2^2

/-- Equivariant family with an optional fifth-order radial term. -/
def radialFamily (d a b w c μ : ℝ) (z : Plane) : Plane :=
  let s := radiusSq z
  let R := d*μ+a*s+b*s^2
  let W := w+c*s
  (R*z.1-W*z.2,W*z.1+R*z.2)

/-- Circular path of radius parameter `r` and angular velocity `W`. -/
def circle (r W t : ℝ) : Plane := (r*Real.cos (W*t),r*Real.sin (W*t))

/-- The squared radius is constant on the circular path. -/
protected theorem circle_radius (r W t : ℝ) : radiusSq (circle r W t) = r^2 := by
  unfold radiusSq circle
  dsimp
  rw [mul_pow,mul_pow,← mul_add,Real.cos_sq_add_sin_sq,mul_one]

/-- The circular path follows the rotation field. -/
protected theorem circle_derivative (r W t : ℝ) :
    HasDerivAt (circle r W) (rotation W (circle r W t)) t := by
  have h := (hasDerivAt_id t).const_mul W
  convert ((h.cos.const_mul r).prodMk (h.sin.const_mul r)) using 1
  · rfl
  · apply Prod.ext <;> dsimp [rotation,circle] <;> ring

/-- Parameter at which the radial equation admits the prescribed radius. -/
def branchParameter (d a b r : ℝ) : ℝ := -(a*r^2+b*r^4)/d

/-- A nonconstant periodic solution of the complete quintic field, including
the cubic truncation when b = 0. -/
theorem radialFamily_cycle {d r : ℝ} (hd : d ≠ 0) (hr : 0 < r) (a b w c : ℝ)
    (hW : 0 < w + c * r ^ 2) :
    BendixsonDulac.IsPeriodicOrbit (radialFamily d a b w c (branchParameter d a b r))
      (circle r (w+c*r^2)) (2*Real.pi/(w+c*r^2)) := by
  let W := w+c*r^2
  have hW0 : W ≠ 0 := hW.ne'
  have eqn : d*branchParameter d a b r+a*r^2+b*(r^2)^2 = 0 := by
    unfold branchParameter; field_simp; ring
  refine ⟨fun t => ?_,div_pos (by positivity) hW,fun t => ?_,0,Real.pi/W,?_⟩
  · simp only [radialFamily,HopfBifurcation.circle_radius,eqn,zero_mul,zero_sub,add_zero]
    simpa only [rotation,W,neg_mul] using HopfBifurcation.circle_derivative r W t
  · change circle r W (t+2*Real.pi/W) = circle r W t
    have phase : W*(t+2*Real.pi/W) = W*t+2*Real.pi := by field_simp
    simp [circle,phase]
  · change circle r W 0 ≠ circle r W (Real.pi/W)
    have phase : W*(Real.pi/W) = Real.pi := by field_simp
    intro same
    have H := congrArg Prod.fst same
    simp [circle,phase] at H
    linarith

/-- The branch side, its leading quadratic parameter coefficient, and the
amplitude law for either sign of the crossing. -/
theorem radialFamily_amplitude {d a : ℝ} (hd : d ≠ 0) (ha : a ≠ 0) (b : ℝ) :
    Tendsto (fun r => branchParameter d a b r / r^2) (𝓝[>] 0) (𝓝 (-a/d)) ∧
    (∀ᶠ r in 𝓝[>] (0:ℝ), 0 < branchParameter d a b r * (-a/d)) ∧
    Tendsto (fun r => r / Real.sqrt |branchParameter d a b r|) (𝓝[>] 0)
      (𝓝 (Real.sqrt |d/a|)) := by
  let q (r : ℝ) := -(a+b*r^2)/d
  have hq : Tendsto q (𝓝[>] 0) (𝓝 (-a/d)) := by
    have hc : Continuous q := by unfold q; fun_prop
    simpa [q] using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  have fact (r : ℝ) : branchParameter d a b r = r^2*q r := by unfold branchParameter q; ring
  have nz : -a/d ≠ 0 := div_ne_zero (neg_ne_zero.mpr ha) hd
  have pos : ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < q r * (-a/d) :=
    (hq.mul_const (-a/d)).eventually_const_lt (mul_self_pos.mpr nz)
  refine ⟨hq.congr' ?_,?_,?_⟩
  · filter_upwards [self_mem_nhdsWithin] with r hr
    rw [fact,mul_div_cancel_left₀ _ (pow_ne_zero 2 (ne_of_gt (show 0 < r from hr)))]
  · filter_upwards [pos,self_mem_nhdsWithin] with r hp hr
    rw [fact,mul_assoc]
    exact mul_pos (sq_pos_of_pos hr) hp
  · have hlim := (hq.abs.sqrt).inv₀ (Real.sqrt_ne_zero'.mpr (abs_pos.mpr nz))
    have value : (Real.sqrt |-a/d|)⁻¹ = Real.sqrt |d/a| := by
      rw [← Real.sqrt_inv,← abs_inv,neg_div,inv_neg,abs_neg,inv_div]
    rw [← value]
    apply hlim.congr'
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hr' : 0 < r := hr
    rw [fact,abs_mul,abs_of_nonneg (sq_nonneg r),Real.sqrt_mul (sq_nonneg r),
      Real.sqrt_sq hr'.le]
    field_simp

/-- The scalar transverse variational equation on the cycle, in radial
coordinates. Its time-T solution with initial value one is the multiplier. -/
theorem radialFamily_variation {d : ℝ} (hd : d ≠ 0) (a b r : ℝ) :
    let μ := branchParameter d a b r
    let rate := 2*a*r^2+4*b*r^4
    HasDerivAt (fun x : ℝ => x*(d*μ+a*x^2+b*x^4)) rate r ∧
    Real.exp (rate*0) = 1 ∧ ∀ t, HasDerivAt (fun s => Real.exp (rate*s))
        (rate*Real.exp (rate*t)) t := by
  dsimp only
  constructor
  · have h := hasDerivAt_id r
    convert h.mul (((((h.pow 2).const_mul a).const_add (d*branchParameter d a b r))).add
      ((h.pow 4).const_mul b)) using 1
    · rfl
    · dsimp [branchParameter]
      field_simp
      ring
  · refine ⟨by simp,fun t => ?_⟩
    convert (((hasDerivAt_id t).const_mul (2*a*r^2+4*b*r^4)).exp) using 1
    · rfl
    · dsimp; ring

/-- A positive parameter gives a periodic orbit with contracting radial multiplier. -/
theorem supercritical_example {r : ℝ} (hr : 0 < r) :
    BendixsonDulac.IsPeriodicOrbit (radialFamily 1 (-1) 0 1 0 (r^2)) (circle r 1) (2*Real.pi) ∧
    0 < r^2 ∧ Real.exp ((-2*r^2)*(2*Real.pi)) < 1 := by
  refine ⟨?_, sq_pos_of_pos hr, Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos
      (by nlinarith [sq_pos_of_pos hr]) (by positivity))⟩
  simpa [branchParameter] using radialFamily_cycle one_ne_zero hr (-1) 0 1 0 (by simp)

/-- A negative parameter gives a periodic orbit with expanding radial multiplier. -/
theorem subcritical_example {r : ℝ} (hr : 0 < r) :
    BendixsonDulac.IsPeriodicOrbit (radialFamily 1 1 0 1 0 (-r^2)) (circle r 1) (2*Real.pi) ∧
    -r^2 < 0 ∧ 1 < Real.exp ((2*r^2)*(2*Real.pi)) := by
  refine ⟨?_,neg_lt_zero.mpr (sq_pos_of_pos hr),Real.one_lt_exp_iff.mpr (by positivity)⟩
  simpa [branchParameter] using radialFamily_cycle one_ne_zero hr 1 0 1 0 (by simp)

/-- A stable third coordinate coupled to the radial dynamics. Its center
graph is z = κ(x²+y²), with exact normal error evolution. -/
def spatialFamily (d a b w c μ κ γ : ℝ) (p : Plane × ℝ) : Plane × ℝ :=
  let F := radialFamily d a b w c μ p.1
  (F, 2*κ*(p.1.1*F.1+p.1.2*F.2) - γ*(p.2-κ*radiusSq p.1))

/-- The deviation from the spatial invariant graph evolves exponentially. -/
theorem spatialFamily_normal {d a b w c μ κ γ : ℝ} {p : ℝ → Plane × ℝ}
    (sol : ∀ t, HasDerivAt p (spatialFamily d a b w c μ κ γ (p t)) t) (t : ℝ) :
    (p t).2-κ*radiusSq (p t).1 = Real.exp (-γ*t)*((p 0).2-κ*radiusSq (p 0).1) := by
  let e (s : ℝ) := (p s).2-κ*radiusSq (p s).1
  have de (s : ℝ) : HasDerivAt e (-γ*e s) s := by
    have D := sol s
    let F := spatialFamily d a b w c μ κ γ (p s)
    have du : HasDerivAt (fun t => (p t).1) F.1 s :=
      (ContinuousLinearMap.fst ℝ Plane ℝ).hasFDerivAt.comp_hasDerivAt s D
    have dz : HasDerivAt (fun t => (p t).2) F.2 s :=
      (ContinuousLinearMap.snd ℝ Plane ℝ).hasFDerivAt.comp_hasDerivAt s D
    have dx := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s du
    have dy := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s du
    convert dz.sub (((dx.pow 2).add (dy.pow 2)).const_mul κ) using 1
    · rfl
    · dsimp [F,spatialFamily,e,radiusSq]
      ring
  have constant (s : ℝ) : HasDerivAt (fun x => Real.exp (γ*x)*e x) 0 s := by
    convert ((((hasDerivAt_id s).const_mul γ).exp).mul (de s)) using 1
    · rfl
    · dsimp; ring
  have eqn := is_const_of_deriv_eq_zero (fun s => (constant s).differentiableAt)
    (fun s => (constant s).deriv) t 0
  simp only [mul_zero,Real.exp_zero,one_mul] at eqn
  change e t = _*e 0
  rw [← eqn,← mul_assoc,← Real.exp_add,show -γ*t+γ*t = 0 by ring,Real.exp_zero,one_mul]

/-- Lifting the circular orbit gives a periodic orbit of the spatial family. -/
theorem spatialFamily_cycle {d r : ℝ} (hd : d ≠ 0) (hr : 0 < r) (a b w c κ γ : ℝ)
    (hW : 0 < w + c * r ^ 2) :
    let μ := branchParameter d a b r
    let W := w+c*r^2
    let p := fun t => (circle r W t,κ*r^2)
    (∀ t, HasDerivAt p (spatialFamily d a b w c μ κ γ (p t)) t) ∧
      Function.Periodic p (2*Real.pi/W) ∧ ∃ s t, p s ≠ p t := by
  obtain ⟨sol,_,per,s,t,hst⟩ := radialFamily_cycle hd hr a b w c hW
  refine ⟨fun t => ?_,fun t => Prod.ext (per t) rfl,s,t,fun H => hst (congrArg Prod.fst H)⟩
  have R : d*branchParameter d a b r+a*r^2+b*(r^2)^2 = 0 := by
    unfold branchParameter; field_simp; ring
  convert (sol t).prodMk (hasDerivAt_const t (κ*r^2)) using 1
  simp only [spatialFamily, radialFamily, HopfBifurcation.circle_radius, R, zero_mul,
      zero_sub, add_zero, mul_neg, sub_self, mul_zero, sub_zero, Prod.mk.injEq,
      mul_eq_zero, OfNat.ofNat_ne_zero, false_or, true_and]
  right
  ring

section SpatialSuspension

open CenterManifold Real
open scoped NNReal RealInnerProductSpace BoundedContinuousFunction

/-- Euclidean center coordinates for a frozen parameter and a planar state. -/
abbrev SpatialCenter := WithLp 2 (ℝ × WithLp 2 Plane)

/-- Cartesian coordinates on the suspended center space. -/
def spatialCoordinates : SpatialCenter ≃L[ℝ] (ℝ × Plane) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ (WithLp 2 Plane)).trans
    ((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ))

end SpatialSuspension

end FormalChem.Dynamics.HopfBifurcation
