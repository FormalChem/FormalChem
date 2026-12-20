import FormalChem.Dynamics.CenterManifold
import Chemlib.Dynamics.BendixsonDulac
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Planar Hopf bifurcation

The homological equations below use Cartesian coordinates with linear part
`(−w y, w x)`. The coordinate substitution maps normal coordinates to the
original coordinates. Its resonant radial coefficient uses physical time.

Reference: Guckenheimer and Holmes, *Nonlinear Oscillations, Dynamical
Systems, and Bifurcations of Vector Fields* (1983), Chapter 3, §3.4.
-/

noncomputable section

namespace FormalChem.Dynamics.HopfBifurcation

open Chemlib.Dynamics
open Filter Set Function
open scoped Topology ContDiff

abbrev Plane := ℝ × ℝ

/-- Homogeneous quadratic in the monomial basis x², xy, y². -/
structure Quadratic where
  xx : ℝ
  xy : ℝ
  yy : ℝ

/-- Homogeneous cubic in the monomial basis x³, x²y, xy², y³. -/
structure Cubic where
  xxx : ℝ
  xxy : ℝ
  xyy : ℝ
  yyy : ℝ

def Quadratic.eval (q : Quadratic) (p : Plane) : ℝ :=
  q.xx * p.1^2 + q.xy * p.1*p.2 + q.yy * p.2^2

def Cubic.eval (k : Cubic) (p : Plane) : ℝ :=
  k.xxx*p.1^3 + k.xxy*p.1^2*p.2 + k.xyy*p.1*p.2^2 + k.yyy*p.2^3

def rotation (w : ℝ) (p : Plane) : Plane := (-w*p.2, w*p.1)

def resonant (a c : ℝ) (p : Plane) : Plane :=
  ((p.1^2+p.2^2)*(a*p.1-c*p.2), (p.1^2+p.2^2)*(c*p.1+a*p.2))

def quadraticField (f g : Quadratic) (p : Plane) : Plane := (f.eval p, g.eval p)

def cubicField (f g : Cubic) (p : Plane) : Plane := (f.eval p, g.eval p)

private theorem quadratic_deriv (q : Quadratic) (p v : Plane) :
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

private theorem cubic_deriv (k : Cubic) (p v : Plane) :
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

private theorem quadraticField_deriv (f g : Quadratic) (p v : Plane) :
    fderiv ℝ (quadraticField f g) p v = (fderiv ℝ f.eval p v,fderiv ℝ g.eval p v) := by
  have h (q : Quadratic) : DifferentiableAt ℝ q.eval p := by unfold Quadratic.eval; fun_prop
  exact congrArg (fun (L : Plane →L[ℝ] Plane) => L v)
    (((h f).hasFDerivAt.prodMk (h g).hasFDerivAt).fderiv)

private theorem cubicField_deriv (f g : Cubic) (p v : Plane) :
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

theorem quadratic_homological {w : ℝ} (hw : w ≠ 0) (f g : Quadratic) (p : Plane) :
    let H := quadraticChange w f g
    let h := quadraticField H.1 H.2
    fderiv ℝ h p (rotation w p) - rotation w (h p) = quadraticField f g p := by
  dsimp only
  rw [quadraticField_deriv,quadratic_deriv,quadratic_deriv]
  ext <;> simp [quadraticChange,quadraticField,Quadratic.eval,rotation] <;> field_simp <;> ring

/-- Cubic coefficients of k + Dq · (h₁,h₂) after eliminating the quadratic field. -/
def correctedCubic (k : Cubic) (q h₁ h₂ : Quadratic) : Cubic :=
  ⟨k.xxx+2*q.xx*h₁.xx+q.xy*h₂.xx,
   k.xxy+2*q.xx*h₁.xy+q.xy*h₁.xx+q.xy*h₂.xy+2*q.yy*h₂.xx,
   k.xyy+2*q.xx*h₁.yy+q.xy*h₁.xy+q.xy*h₂.yy+2*q.yy*h₂.xy,
   k.yyy+q.xy*h₁.yy+2*q.yy*h₂.yy⟩

theorem correctedCubic_eval (k : Cubic) (q h₁ h₂ : Quadratic) (p : Plane) :
    (correctedCubic k q h₁ h₂).eval p =
      k.eval p + fderiv ℝ q.eval p (quadraticField h₁ h₂ p) := by
  rw [quadratic_deriv]
  simp [correctedCubic,Cubic.eval,quadraticField,Quadratic.eval]
  ring

def radialCoefficient (u v : Cubic) : ℝ := (3*u.xxx+u.xyy+v.xxy+3*v.yyy)/8

def angularCoefficient (u v : Cubic) : ℝ := (-u.xxy-3*u.yyy+3*v.xxx+v.xyy)/8

/-- Solution of the cubic homological equation with both x³ change coefficients zero. -/
def cubicChange (w : ℝ) (u v : Cubic) : Cubic × Cubic :=
  (⟨0,(5*u.xxx-u.xyy-v.xxy-3*v.yyy)/(8*w),(3*u.xxy-3*u.yyy-v.xxx+v.xyy)/(8*w),
    (u.xxx+u.xyy-v.xxy-v.yyy)/(4*w)⟩,
   ⟨0,(u.xxy+3*u.yyy+5*v.xxx-v.xyy)/(8*w),(u.xxx-u.xyy+3*v.xxy-3*v.yyy)/(8*w),
    (u.xxy+u.yyy+v.xxx+v.xyy)/(4*w)⟩)

theorem cubic_homological {w : ℝ} (hw : w ≠ 0) (u v : Cubic) (p : Plane) :
    let H := cubicChange w u v
    let h := cubicField H.1 H.2
    fderiv ℝ h p (rotation w p) - rotation w (h p) +
      resonant (radialCoefficient u v) (angularCoefficient u v) p = cubicField u v p := by
  dsimp only
  rw [cubicField_deriv,cubic_deriv,cubic_deriv]
  ext <;> simp [cubicChange,cubicField,Cubic.eval,rotation,resonant,radialCoefficient,
    angularCoefficient] <;> field_simp <;> ring

/-- Physical-time first Lyapunov coefficient in standard rotation coordinates.
Arguments are partial derivatives, without Taylor factorials. -/
def firstLyapunov (w fxx fxy fyy gxx gxy gyy fxxx fxyy gxxy gyyy : ℝ) : ℝ :=
  (fxxx+fxyy+gxxy+gyyy)/16 +
    (fxy*(fxx+fyy)-gxy*(gxx+gyy)-fxx*gxx+fyy*gyy)/(16*w)

theorem firstLyapunov_eq_resonant {w : ℝ} (hw : w ≠ 0) (f g : Quadratic) (u v : Cubic) :
    let H := quadraticChange w f g
    radialCoefficient (correctedCubic u f H.1 H.2) (correctedCubic v g H.1 H.2) =
      firstLyapunov w (2*f.xx) f.xy (2*f.yy) (2*g.xx) g.xy (2*g.yy)
        (6*u.xxx) (2*u.xyy) (2*v.xxy) (6*v.yyy) := by
  dsimp [quadraticChange,radialCoefficient,correctedCubic,firstLyapunov]
  field_simp
  ring


section CenterReduction

open scoped BoundedContinuousFunction
open CenterManifold
variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  {M : CenterManifold.ModelAssumptions X Y}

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
  · have gap : 0 < rates.α-2*(rates.L : ℝ) := by linarith only [rates.small,show 0 ≤ (rates.L : ℝ) from rates.L.2]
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

/-- Stability in a tube about a set, allowing the phase on a cycle to vary. -/
def OrbitallyStable {V : Type*} [PseudoMetricSpace V] (Φ : Flow ℝ V) (K : Set V) : Prop :=
  ∀ ε > (0:ℝ), ∃ δ > (0:ℝ), ∀ z k, k ∈ K → dist z k < δ →
    ∀ t ≥ (0:ℝ), ∃ y ∈ K, dist (Φ t z) y < ε

/-- Attraction to a set from a tube of positive radius. -/
def OrbitallyAttracting {V : Type*} [PseudoMetricSpace V] (Φ : Flow ℝ V) (K : Set V) : Prop :=
  ∃ δ > (0:ℝ), ∀ z k, k ∈ K → dist z k < δ →
    ∀ ε > (0:ℝ), ∀ᶠ t in atTop, ∃ y ∈ K, dist (Φ t z) y < ε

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
    apply max_le <;> linarith [show 0 ≤ dist v.1 x from dist_nonneg,dist_triangle v.2 (h v.1) (h x),lip v.1 x]

private theorem tracking_reduction {A B : Type*} [PseudoMetricSpace A] [PseudoMetricSpace B]
    (R : Flow ℝ A) (Φ : Flow ℝ B) (j : A → B) (iso : Isometry j)
    (law : ∀ t x, Φ t (j x) = j (R t x)) {β : ℝ} (gap : 0 < β)
    (tracking : ∀ z k, ∃ b, dist b k ≤ 3*dist z (j k) ∧ ∀ t ≥ (0:ℝ),
      dist (Φ t z) (j (R t b)) ≤ Real.exp (-β*t)*(4*dist z (j k))) (K : Set A) :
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
    (OrbitallyAttracting M.flow ((fun x => (x,h x)) '' K) ↔ OrbitallyAttracting (reducedFlow M g) K) := by
  exact tracking_reduction _ _ (liftGraph h) (Isometry.of_dist_eq (graph_dist hl))
    (flow_lift g) (by linarith only [rates.small,show 0 ≤ (rates.L : ℝ) from rates.L.2])
    (orbit_tracking rates g hl) K

/-- Restriction of a flow to a level set of a conserved parameter. -/
def levelFlow {V : Type*} [TopologicalSpace V] (Φ : Flow ℝ V) (π : V → ℝ) (μ : ℝ)
    (frozen : ∀ t z, π (Φ t z) = π z) : Flow ℝ {z : V // π z = μ} where
  toFun t z := ⟨Φ t z.val,(frozen t z.val).trans z.property⟩
  cont' := (Φ.cont'.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _
  map_zero' _ := Subtype.ext (Φ.map_zero_apply _)
  map_add' _ _ _ := Subtype.ext (Φ.map_add ..)

private theorem reduced_frozen {h : X → Y} (g : CenterGraph M h) (π : X → ℝ)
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
  have gap : 0 < rates.α-2*(rates.L : ℝ) := by linarith only [rates.small,show 0 ≤ (rates.L : ℝ) from rates.L.2]
  apply tracking_reduction R Φ j (Isometry.of_dist_eq fun x y => graph_dist hl x.val y.val)
    (fun t x => Subtype.ext (flow_lift g t x.val)) gap _ K
  intro z k
  obtain ⟨b,hb,tr⟩ := orbit_tracking rates g hl z.val k.val
  have blevel : π b = μ := by
    let C := ‖π‖*(4*dist z.val (liftGraph h k.val))
    have lim : Tendsto (fun t : ℝ => Real.exp (-(rates.α-2*rates.L)*t)*C) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr gap))).mul_const C
    have bd : dist μ (π b) ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds lim (by
      filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
      have hs : dist (M.flow t z.val).1 (reducedFlow M g t b) ≤
          dist (M.flow t z.val) (liftGraph h (reducedFlow M g t b)) := le_max_left ..
      have H := (π.dist_le_opNorm _ _).trans (mul_le_mul_of_nonneg_left (hs.trans (tr t ht)) (norm_nonneg π))
      rw [frozen,reduced_frozen g π frozen,z.property] at H
      exact H.trans_eq (by dsimp [C]; ring))
    exact (dist_le_zero.mp bd).symm
  exact ⟨⟨b,blevel⟩,hb,tr⟩

end CenterReduction


/-- Squared Euclidean radius in Cartesian coordinates. -/
def radiusSq (z : Plane) : ℝ := z.1^2 + z.2^2

/-- Equivariant family with an optional fifth-order radial term. -/
def radialFamily (d a b w c μ : ℝ) (z : Plane) : Plane :=
  let s := radiusSq z
  let R := d*μ+a*s+b*s^2
  let W := w+c*s
  (R*z.1-W*z.2,W*z.1+R*z.2)

def circle (r W t : ℝ) : Plane := (r*Real.cos (W*t),r*Real.sin (W*t))

private theorem circle_radius (r W t : ℝ) : radiusSq (circle r W t) = r^2 := by
  unfold radiusSq circle
  dsimp
  rw [mul_pow,mul_pow,← mul_add,Real.cos_sq_add_sin_sq,mul_one]

private theorem circle_derivative (r W t : ℝ) :
    HasDerivAt (circle r W) (rotation W (circle r W t)) t := by
  have h := (hasDerivAt_id t).const_mul W
  convert ((h.cos.const_mul r).prodMk (h.sin.const_mul r)) using 1
  · rfl
  · apply Prod.ext <;> dsimp [rotation,circle] <;> ring

def branchParameter (d a b r : ℝ) : ℝ := -(a*r^2+b*r^4)/d

/-- A nonconstant periodic solution of the complete quintic field, including
the cubic truncation when b = 0. -/
theorem radialFamily_cycle {d r : ℝ} (hd : d ≠ 0) (hr : 0 < r) (a b w c : ℝ)
    (hW : 0 < w+c*r^2) :
    BendixsonDulac.IsPeriodicOrbit (radialFamily d a b w c (branchParameter d a b r))
      (circle r (w+c*r^2)) (2*Real.pi/(w+c*r^2)) := by
  let W := w+c*r^2
  have hW0 : W ≠ 0 := hW.ne'
  have eqn : d*branchParameter d a b r+a*r^2+b*(r^2)^2 = 0 := by
    unfold branchParameter; field_simp; ring
  refine ⟨fun t => ?_,div_pos (by positivity) hW,fun t => ?_,0,Real.pi/W,?_⟩
  · simp only [radialFamily,circle_radius,eqn,zero_mul,zero_sub,add_zero]
    simpa only [rotation,W,neg_mul] using circle_derivative r W t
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
    Real.exp (rate*0) = 1 ∧ ∀ t, HasDerivAt (fun s => Real.exp (rate*s)) (rate*Real.exp (rate*t)) t := by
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

theorem supercritical_example {r : ℝ} (hr : 0 < r) :
    BendixsonDulac.IsPeriodicOrbit (radialFamily 1 (-1) 0 1 0 (r^2)) (circle r 1) (2*Real.pi) ∧
    0 < r^2 ∧ Real.exp ((-2*r^2)*(2*Real.pi)) < 1 := by
  refine ⟨?_,sq_pos_of_pos hr,Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (by nlinarith [sq_pos_of_pos hr]) (by positivity))⟩
  simpa [branchParameter] using radialFamily_cycle one_ne_zero hr (-1) 0 1 0 (by simp)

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

theorem spatialFamily_cycle {d r : ℝ} (hd : d ≠ 0) (hr : 0 < r) (a b w c κ γ : ℝ)
    (hW : 0 < w+c*r^2) :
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
  simp [spatialFamily,radialFamily,circle_radius,R]
  right
  ring


private theorem scalar_implicit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {D : E × ℝ → ℝ} {x₀ : E} {v k : ℝ}
    (hD : ContDiffAt ℝ 1 D (x₀,v)) (hk : k ≠ 0) (hzero : D (x₀,v) = 0)
    (partial₂ : fderiv ℝ D (x₀,v) (0,1) = k) :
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

private def returnRadius (D : Plane → ℝ) (μ r : ℝ) := r+r^3*D (r,μ/r^2)

private theorem return_derivative (D : Plane → ℝ) {r ν : ℝ} (hr : r ≠ 0)
    (reg : DifferentiableAt ℝ D (r,ν)) (root : D (r,ν) = 0) :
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
    (regD : ContDiffAt ℝ 1 D (0,-a/d))
    (partial₂ : fderiv ℝ D (0,-a/d) (0,1) = (2*Real.pi/w)*d) {q : ℝ → ℝ} (hq : Tendsto q (𝓝 0) (𝓝 (-a/d)))
    (root : ∀ᶠ r in 𝓝 0, D (r,q r) = 0) :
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
    exact (return_derivative D (ne_of_gt (show 0 < r from hr)) (h.1.differentiableAt one_ne_zero) h.2).deriv
  have limMult : Tendsto mult (𝓝[>] 0) (𝓝 1) := by
    have h := ((tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0)).pow 2).mul limC
    simpa only [zero_pow (by decide : 2 ≠ 0),zero_mul,add_zero] using
      (h.const_add 1).congr' (near.mono fun _ e => e.symm)
  refine ⟨limC.congr' ?_,fun ha => ?_,fun ha => ?_⟩
  · filter_upwards [near,self_mem_nhdsWithin] with r h hr
    change C r = (mult r-1)/r^2
    rw [h]; field_simp [(ne_of_gt (show 0 < r from hr))]
    ring
  · have neg : C₀ < 0 := mul_neg_of_pos_of_neg (div_pos (by positivity) hw) ha
    filter_upwards [near,limC.eventually_lt_const neg,limMult.eventually_const_lt (by norm_num : (-1:ℝ)<1),
      self_mem_nhdsWithin] with r h hc hm hr
    change |mult r| < 1
    exact abs_lt.mpr ⟨hm,by rw [h]; linarith [mul_neg_of_pos_of_neg (sq_pos_of_pos (show 0 < r from hr)) hc]⟩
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
    (jet : ∀ p, Tendsto (fun r : ℝ => (r^n)⁻¹ • f (p,r)) (𝓝[>] 0) (𝓝 (v p))) :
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

section ParametricNormalForm

private abbrev QuadPair := Quadratic × Quadratic
private abbrev CubicPair := Cubic × Cubic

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
def parameterQuadratic (α w : ℝ) (q : QuadPair) : QuadPair :=
  let l := quadRotation
  let coeff (p : QuadPair → ℝ) :=
    ((α^3+10*α*w^2)*p q - (α^2*w+10*w^3)*p (l q) +
      α*w^2*p (l (l q)) - w^3*p (l (l (l q)))) / ((α^2+w^2)*(α^2+9*w^2))
  (⟨coeff (·.1.xx),coeff (·.1.xy),coeff (·.1.yy)⟩,
   ⟨coeff (·.2.xx),coeff (·.2.xy),coeff (·.2.yy)⟩)

def linearPart (α w : ℝ) (z : Plane) := α • z + rotation w z

theorem parameter_quadratic_homological (α w : ℝ) (hw : w ≠ 0) (q : QuadPair) (z : Plane) :
    let h := parameterQuadratic α w q
    let H := quadraticField h.1 h.2
    fderiv ℝ H z (linearPart α w z) - linearPart α w (H z) = quadraticField q.1 q.2 z := by
  have d₁ : 0 < α^2+w^2 := by positivity
  have d₃ : 0 < α^2+9*w^2 := by positivity
  dsimp only
  rw [quadraticField_deriv,quadratic_deriv,quadratic_deriv]
  apply Prod.ext <;>
    simp only [parameterQuadratic,quadRotation,quadraticField,Quadratic.eval,rotation,linearPart,
      Prod.smul_fst,Prod.smul_snd,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub,smul_eq_mul] <;>
    field_simp [d₁.ne',d₃.ne'] <;> ring

private def nonresonant (p : CubicPair) : CubicPair :=
  let (u,v) := p
  let a := radialCoefficient u v
  let c := angularCoefficient u v
  (⟨u.xxx-a,u.xxy+c,u.xyy-a,u.yyy+c⟩,⟨v.xxx-c,v.xxy-a,v.xyy-c,v.yyy-a⟩)

/-- The nonresonant cubic harmonics have rotation frequencies 2w and 4w.
Their inverse depends smoothly on the real part of the eigenvalue. -/
def parameterCubic (α w : ℝ) (p : CubicPair) : CubicPair :=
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
  ext <;> dsimp [l,q,cubeRotation,nonresonant,cubicField,Cubic.eval,radialCoefficient,angularCoefficient] <;> ring

private theorem cubic_action (q : CubicPair) (α w : ℝ) (z : Plane) :
    fderiv ℝ (cubicField q.1 q.2) z (linearPart α w z) - linearPart α w (cubicField q.1 q.2 z) =
      (2*α) • cubicField q.1 q.2 z + w • cubicField (cubeRotation q).1 (cubeRotation q).2 z := by
  rw [cubicField_deriv,cubic_deriv,cubic_deriv]
  ext <;> dsimp [linearPart,rotation,cubicField,Cubic.eval,cubeRotation] <;> ring

theorem parameter_cubic_homological (α w : ℝ) (hw : w ≠ 0) (p : CubicPair) (z : Plane) :
    let h := parameterCubic α w p
    fderiv ℝ (cubicField h.1 h.2) z (linearPart α w z) - linearPart α w (cubicField h.1 h.2 z) +
      resonant (radialCoefficient p.1 p.2) (angularCoefficient p.1 p.2) z = cubicField p.1 p.2 z := by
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
    ext <;> dsimp only [h,V,parameterCubic,cubicField,Cubic.eval,coeff,D,β,L,q,cubeRotation,Prod.smul_fst,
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

/-- Taylor data in real rotation coordinates. The real and imaginary
derivatives of the eigenvalue with positive imaginary part are d and b.
Quadratic and cubic coefficients include their Taylor factorials. -/
structure PlanarJet where
  w : ℝ
  d : ℝ
  b : ℝ
  f : Quadratic
  g : Quadratic
  u : Cubic
  v : Cubic
  diagonalShear : ℝ := 0
  offDiagonalShear : ℝ := 0

namespace PlanarJet

def Q (J : PlanarJet) := quadraticField J.f J.g
def C (J : PlanarJet) := cubicField J.u J.v
def linearVariation (J : PlanarJet) (z : Plane) := J.d • z + rotation J.b z +
  (J.diagonalShear*z.1+J.offDiagonalShear*z.2,J.offDiagonalShear*z.1-J.diagonalShear*z.2)

/-- The quadratic correction is subtracted when passing from original to
normal coordinates. -/
def H₂ (J : PlanarJet) := let h := quadraticChange J.w J.f J.g; quadraticField h.1 h.2

private def negQuad (q : Quadratic) : Quadratic := ⟨-q.xx,-q.xy,-q.yy⟩

def transformedCubic (J : PlanarJet) : Cubic × Cubic :=
  let H := quadraticChange J.w J.f J.g
  (correctedCubic J.u (negQuad H.1) J.f J.g, correctedCubic J.v (negQuad H.2) J.f J.g)

def a (J : PlanarJet) := radialCoefficient J.transformedCubic.1 J.transformedCubic.2
def c (J : PlanarJet) := angularCoefficient J.transformedCubic.1 J.transformedCubic.2

def H₃ (J : PlanarJet) :=
  let B := J.transformedCubic
  let h := cubicChange J.w B.1 B.2
  cubicField h.1 h.2

def coordinates (J : PlanarJet) (z : Plane) := z-J.H₂ z-J.H₃ z

theorem coefficient_formula (J : PlanarJet) (hw : J.w ≠ 0) :
    J.a = firstLyapunov J.w (2*J.f.xx) J.f.xy (2*J.f.yy) (2*J.g.xx) J.g.xy (2*J.g.yy)
      (6*J.u.xxx) (2*J.u.xyy) (2*J.v.xxy) (6*J.v.yyy) := by
  dsimp [a,transformedCubic,negQuad,quadraticChange,radialCoefficient,correctedCubic,firstLyapunov]
  field_simp
  ring

private theorem cubic_identity (J : PlanarJet) (hw : J.w ≠ 0) (z : Plane) :
    J.C z - fderiv ℝ J.H₂ z (J.Q z) - fderiv ℝ J.H₃ z (rotation J.w z) +
      rotation J.w (J.H₃ z) = resonant J.a J.c z := by
  have eqn : J.C z - fderiv ℝ J.H₂ z (J.Q z) = cubicField J.transformedCubic.1 J.transformedCubic.2 z := by
    simp only [C,H₂,quadraticField_deriv,transformedCubic,cubicField,Prod.sub_def,
      correctedCubic_eval,quadratic_deriv,negQuad,Q]
    ext <;> dsimp <;> ring
  rw [eqn]
  have H := cubic_homological hw J.transformedCubic.1 J.transformedCubic.2 z
  change fderiv ℝ J.H₃ z (rotation J.w z) - rotation J.w (J.H₃ z) + resonant J.a J.c z = _ at H
  rw [← H]
  change _ - _ + _ - _ + _ = _
  abel

private theorem q_smooth (f g : Quadratic) : ContDiff ℝ ∞ (quadraticField f g) := by
  unfold quadraticField Quadratic.eval; fun_prop

private theorem c_smooth (u v : Cubic) : ContDiff ℝ ∞ (cubicField u v) := by
  unfold cubicField Cubic.eval; fun_prop

private theorem H₂_smooth (J : PlanarJet) : ContDiff ℝ ∞ J.H₂ := q_smooth ..
private theorem H₃_smooth (J : PlanarJet) : ContDiff ℝ ∞ J.H₃ := c_smooth ..

theorem coordinates_tangent (J : PlanarJet) :
    HasFDerivAt J.coordinates (ContinuousLinearMap.id ℝ Plane) 0 := by
  have h₂ : fderiv ℝ J.H₂ 0 = 0 := by
    apply ContinuousLinearMap.ext
    intro z
    simp [H₂,quadraticField_deriv,quadratic_deriv]
  have h₃ : fderiv ℝ J.H₃ 0 = 0 := by
    apply ContinuousLinearMap.ext
    intro z
    simp [H₃,cubicField_deriv,cubic_deriv]
  change HasFDerivAt (id - J.H₂ - J.H₃) _ _
  simpa only [h₂,h₃,sub_zero] using ((hasFDerivAt_id (𝕜 := ℝ) (0:Plane)).sub
    ((H₂_smooth J).differentiable (by simp) 0).hasFDerivAt).sub
    ((H₃_smooth J).differentiable (by simp) 0).hasFDerivAt

private theorem homogeneity (J : PlanarJet) (r : ℝ) (z v : Plane) :
    J.H₂ (r • z) = r^2 • J.H₂ z ∧ J.H₃ (r • z) = r^3 • J.H₃ z ∧
    fderiv ℝ J.H₂ (r • z) v = r • fderiv ℝ J.H₂ z v ∧
    fderiv ℝ J.H₃ (r • z) v = r^2 • fderiv ℝ J.H₃ z v := by
  refine ⟨?_,?_,?_,?_⟩ <;>
    simp only [H₂,H₃,quadraticField_deriv,cubicField_deriv,quadratic_deriv,cubic_deriv,
      quadraticField,cubicField,Quadratic.eval,Cubic.eval] <;>
    apply Prod.ext <;> dsimp <;> ring

end PlanarJet

/-- The ordinary Fréchet derivatives imply the weighted jet used for
shooting. The mixed derivative is the derivative of the spatial
linearization along the equilibrium branch. -/
theorem velocity_jet_of_derivatives (J : PlanarJet) (V : ℝ × Plane → Plane)
    (smooth : ContDiff ℝ ∞ V) (zero : V 0 = 0)
    (linear : ∀ h : ℝ × Plane, fderiv ℝ V 0 h = rotation J.w h.2)
    (quadratic : ∀ z, iteratedFDeriv ℝ 2 V 0 (fun _ => (0,z)) = (2:ℝ) • J.Q z)
    (mixed : ∀ (k : ℝ) (z : Plane),
      iteratedFDeriv ℝ 2 V 0 ![(k,0),(0,z)] = k • J.linearVariation z ∧
      iteratedFDeriv ℝ 2 V 0 ![(0,z),(k,0)] = k • J.linearVariation z)
    (cubic : ∀ z, iteratedFDeriv ℝ 3 V 0 (fun _ => (0,z)) = (6:ℝ) • J.C z) (ν : ℝ) (z : Plane) :
    Tendsto (fun r : ℝ => (r^3)⁻¹ • (V (r^2*ν,r • z)-r • rotation J.w z-r^2 • J.Q z))
      (𝓝[>] 0) (𝓝 (J.C z+ν • J.linearVariation z)) := by
  let p (r : ℝ) : ℝ × Plane := (r^2*ν,r • z)
  let p' (r : ℝ) : ℝ × Plane := (2*r*ν,z)
  let p'' : ℝ × Plane := (2*ν,0)
  have cp : ContDiff ℝ ∞ p := by unfold p; fun_prop
  have d₁ (r : ℝ) : HasDerivAt p (p' r) r := by
    convert ((((hasDerivAt_id r).pow 2).mul_const ν).prodMk ((hasDerivAt_id r).smul_const z)) using 1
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
    rw [iteratedDeriv_vcomp_three (smooth.of_le (by simp)).contDiffAt (cp.of_le (by simp)).contDiffAt,
      at0,dp,p2,p3,cubic,(mixed (2*ν) z).1,(mixed (2*ν) z).2]
    simp only [Pi.zero_apply,map_zero,add_zero,two_smul]
    module
  have rem := (taylor_isLittleO_univ (x₀ := 0) cft).tendsto_inv_smul_nhds_zero
  have expand (r : ℝ) : taylorWithinEval f 3 univ 0 r =
      r • rotation J.w z+r^2 • J.Q z+r^3 • (J.C z+ν • J.linearVariation z) := by
    rw [show (3:ℕ) = 2+1 by decide,taylorWithinEval_succ,taylorWithinEval_succ,taylorWithinEval_succ,
      taylor_within_zero_eval]
    simp only [iteratedDerivWithin_univ,qf,cf,
      show f 0 = 0 by change V (p 0) = _; rw [at0,zero],sub_zero]
    norm_num [Nat.factorial,iteratedDeriv_one,df]
    module
  simp only [sub_zero,expand] at rem
  have sum := (rem.mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))).add_const (J.C z+ν • J.linearVariation z)
  rw [zero_add] at sum
  apply sum.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  have cancel : (r^3)⁻¹*r^3 = 1 := inv_mul_cancel₀ (pow_ne_zero 3 (ne_of_gt (show 0 < r from hr)))
  change (r^3)⁻¹ • (f r-(_+_+_)) + _ = (r^3)⁻¹ • (f r-_-_)
  simp only [smul_sub,smul_add,smul_smul,cancel,one_smul,← mul_assoc,one_mul]
  abel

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
  flow : ℝ → Flow ℝ Plane
  flow_smooth : ContDiff ℝ ∞ (fun p : (ℝ × ℝ) × Plane => flow p.1.1 p.1.2 p.2)
  fixed : ∀ μ t, flow μ t 0 = 0
  ode : ∀ μ z t, HasDerivAt (flow μ · z) (F μ (flow μ t z)) t
  jet : ∀ ν z, Tendsto (fun r : ℝ => (r^3)⁻¹ • (F (r^2*ν) (r • z) -
    r • rotation w z - r^2 • toPlanarJet.Q z)) (𝓝[>] 0)
    (𝓝 (toPlanarJet.C z + ν • toPlanarJet.linearVariation z))

section Cartesian

variable {F : ℝ → Plane → Plane} (M : FlowAssumptions F)

private abbrev J := M.toPlanarJet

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

private def rotationMap (w : ℝ) : Plane →L[ℝ] Plane :=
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
    exact tendsto_nhds_unique_of_eventuallyEq (lim.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0)))
      tendsto_const_nhds (by filter_upwards [self_mem_nhdsWithin] with x hx; exact at_pos x (ne_of_gt hx))
  · exact at_pos r hr

private def timeDerivative (Y : Plane × ℝ → Plane) (p : Plane × ℝ) : Plane :=
  fderiv ℝ Y p ((0,1),0)

private theorem time_deriv {Y : Plane × ℝ → Plane} (cY : ContDiff ℝ ∞ Y) (ν t r : ℝ) :
    HasDerivAt (fun s => Y ((ν,s),r)) (timeDerivative Y ((ν,t),r)) t := by
  exact (cY.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
    (((hasDerivAt_const t ν).prodMk (hasDerivAt_id t)).prodMk (hasDerivAt_const t r))

private theorem scaled_ode {G : (ℝ × Plane) × ℝ → Plane} (cG : ContDiff ℝ ∞ G)
    (H : ∀ ν z r, F (r^2*ν) (r • z) = r • rotation M.w z+r^2 • (J M).Q z+r^3 • G ((ν,z),r))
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
        ((cD.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))) ((cB.tendsto 0).mono_left nhdsWithin_le_nhds)
        (by filter_upwards [self_mem_nhdsWithin] with x hx; exact eqn x (ne_of_gt hx))
    · exact eqn r hr
  change HasDerivAt _ (B r) t
  rw [← full]
  exact time_deriv (scaled_smooth M) ν t r

private theorem linear_orbit (ν t : ℝ) : scaledOrbit M ((ν,t),0) = circle 1 M.w t := by
  obtain ⟨G,cG,H,_⟩ := field_expansion M
  have same := ODE_solution_unique_univ (v := fun _ => rotationMap M.w) (s := fun _ => univ)
    (fun _ => (rotationMap M.w).lipschitzWith.lipschitzOnWith)
    (f := fun s => scaledOrbit M ((ν,s),0)) (g := circle 1 M.w)
    (fun s => ⟨by simpa [rotationMap,rotation] using scaled_ode M cG H ν s 0,mem_univ _⟩)
    (fun s => ⟨circle_derivative 1 M.w s,mem_univ _⟩)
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
  refine ⟨T,cD.implicitFunction_apply_self one_ne_zero inv,cD.contDiffAt_implicitFunction one_ne_zero inv,
    ?_,?_⟩
  · simpa only [val] using cD.eventually_apply_implicitFunction one_ne_zero inv
  · have lim : Tendsto (fun ν : ℝ => (((0:ℝ),ν),t₀)) (𝓝 (criticalParameter M)) (𝓝 (p₀,t₀)) :=
      (tendsto_const_nhds.prodMk_nhds tendsto_id).prodMk_nhds tendsto_const_nhds
    filter_upwards [lim.eventually (cD.eventually_apply_eq_iff_implicitFunction one_ne_zero inv)] with ν eqn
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
  have c₂ := ((PlanarJet.H₂_smooth (J M)).fderiv_right (m := ∞) (by simp)).comp cz
  have c₃ := ((PlanarJet.H₃_smooth (J M)).fderiv_right (m := ∞) (by simp)).comp cz
  have cq := (PlanarJet.q_smooth M.f M.g).comp cz
  have cr := (rotationMap M.w).contDiff (n := (∞ : ℕ∞ω))
  exact ((((cG.sub (c₂.clm_apply cq)).sub (c₃.clm_apply (cr.comp cz))).add
    (cr.comp ((PlanarJet.H₃_smooth (J M)).comp cz))).sub
    (contDiff_snd.smul ((c₂.clm_apply cG).add (c₃.clm_apply cq)))).sub
    ((contDiff_snd.pow 2).smul (c₃.clm_apply cG))

private theorem normalRemainder_zero {G : (ℝ × Plane) × ℝ → Plane}
    (Z : ∀ ν z, G ((ν,z),0) = (J M).C z+ν • (J M).linearVariation z) (ν : ℝ) (z : Plane) :
    normalRemainder M G ((ν,z),0) = resonant (J M).a (J M).c z + ν • (J M).linearVariation z := by
  simp only [normalRemainder,Z,zero_smul,zero_pow (by decide : 2 ≠ 0),sub_zero]
  rw [← (J M).cubic_identity M.positive_frequency.ne' z]
  abel

private theorem transform_velocity {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L A B : E →L[ℝ] E) (z h k Q U : E) (r : ℝ) (hom : A (L z)-L h = Q) :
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
  transform_velocity (rotationMap M.w) (fderiv ℝ (J M).H₂ z) (fderiv ℝ (J M).H₃ z) z
    ((J M).H₂ z) ((J M).H₃ z) ((J M).Q z) (G ((ν,z),r)) r
    (quadratic_homological M.positive_frequency.ne' M.f M.g z)

/-- In the near-identity polynomial chart the complete vector field on
the scale μ = r²ν has an exact smooth cubic correction. Its value at
r = 0 consists only of the resonant cubic and the parameter derivative. -/
theorem weighted_normal_form :
    ∃ S : (ℝ × Plane) × ℝ → Plane, ContDiff ℝ ∞ S ∧
      (∀ ν z r, fderiv ℝ (J M).coordinates (r • z) (F (r^2*ν) (r • z)) =
        rotation M.w ((J M).coordinates (r • z)) + r^3 • S ((ν,z),r)) ∧
      ∀ ν z, S ((ν,z),0) = resonant (J M).a (J M).c z + ν • (J M).linearVariation z := by
  obtain ⟨G,cG,H,Z⟩ := field_expansion M
  refine ⟨normalRemainder M G,normalRemainder_smooth M cG,fun ν z r => ?_,normalRemainder_zero M Z⟩
  let B := rotation M.w z + r • (J M).Q z+r^2 • G ((ν,z),r)
  have vel : F (r^2*ν) (r • z) = r • B := by rw [H]; unfold B; module
  have dc := ((hasFDerivAt_id (𝕜 := ℝ) (r • z)).sub
    (((J M).H₂_smooth.differentiable (by simp) _).hasFDerivAt)).sub
    (((J M).H₃_smooth.differentiable (by simp) _).hasFDerivAt)
  change HasFDerivAt (J M).coordinates _ _ at dc
  have ⟨h₂,h₃,d₂,d₃⟩ := (J M).homogeneity r z B
  rw [vel,map_smul,dc.fderiv]
  simp only [sub_apply,ContinuousLinearMap.id_apply,d₂,d₃]
  have e := normalized_velocity M G ν r z
  change B - _ - _ = _ at e
  rw [e]
  change r • (rotationMap M.w (normalizedPoint M z r)+_) = rotationMap M.w
    (r • z-(J M).H₂ (r • z)-(J M).H₃ (r • z)) + _
  rw [h₂,h₃]
  simp only [normalizedPoint,map_smul,map_sub]
  module

private def dot (x y : Plane) := x.1*y.1+x.2*y.2

private theorem dot_rotation (z : Plane) (w : ℝ) : dot z (rotation w z) = 0 := by
  simp [dot,rotation]; ring

private theorem energy_density_zero {G : (ℝ × Plane) × ℝ → Plane}
    (Z : ∀ ν z, G ((ν,z),0) = (J M).C z+ν • (J M).linearVariation z) (ν t : ℝ) :
    let z := scaledOrbit M ((ν,t),0)
    dot (normalizedPoint M z 0) (normalRemainder M G ((ν,z),0)) = (J M).a+ν*(M.d+
      M.diagonalShear*((circle 1 M.w t).1^2-(circle 1 M.w t).2^2)+
      2*M.offDiagonalShear*(circle 1 M.w t).1*(circle 1 M.w t).2) := by
  dsimp only
  rw [linear_orbit,normalRemainder_zero M Z]
  let v := circle 1 M.w t
  have unit : v.1^2+v.2^2 = 1 := by simpa [radiusSq] using circle_radius 1 M.w t
  change dot (normalizedPoint M v 0) (resonant _ _ v + ν • (J M).linearVariation v) = _
  simp only [normalizedPoint,zero_smul,zero_pow (by decide : (2:ℕ) ≠ 0),sub_zero,resonant,unit,one_mul,
    dot,PlanarJet.linearVariation,rotation,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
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
  have c₂ := (PlanarJet.H₂_smooth (J M)).comp cz
  have c₃ := (PlanarJet.H₃_smooth (J M)).comp cz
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
    (Z : ∀ ν z, G ((ν,z),0) = (J M).C z+ν • (J M).linearVariation z) (ν : ℝ) :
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
      (((((dx.const_mul M.diagonalShear).mul dy).add ((dy.pow 2).const_mul M.offDiagonalShear)).const_mul ν).div_const M.w)).const_mul 2
    convert dh using 1
    · rfl
    · dsimp only [energyDensity,sectionPosition]
      rw [energy_density_zero M Z]
      dsimp [circle,id_eq]
      field_simp [M.positive_frequency.ne']
      ring
  have cont : Continuous (fun s => T*energyDensity M G ((0,ν),s*T)) := by
    have eqn (s : ℝ) := energy_density_zero M Z ν (s*T)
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
    (H : ∀ ν z r, F (r^2*ν) (r • z) = r • rotation M.w z+r^2 • (J M).Q z+r^3 • G ((ν,z),r))
    (ν r T : ℝ) :
    radiusSq (normalizedPoint M (sectionPosition M ((r,ν),T)) r) -
      radiusSq (normalizedPoint M (1,0) r) = r^2*energyIntegral M G ((r,ν),T) := by
  let z (s : ℝ) := scaledOrbit M ((ν,s),r)
  let W (s : ℝ) := normalizedPoint M (z s) r
  let S (s : ℝ) := normalRemainder M G ((ν,z s),r)
  have hW (s : ℝ) : HasDerivAt W (rotation M.w (W s)+r^2 • S s) s := by
    have dz := scaled_ode M cG H ν s r
    have dh := (dz.sub (((PlanarJet.H₂_smooth (J M)).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s dz
      |>.const_smul r)).sub (((PlanarJet.H₃_smooth (J M)).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s dz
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
  have h := (cz.sub (contDiff_fst.smul ((PlanarJet.H₂_smooth (J M)).comp cz))).sub
    ((contDiff_fst.pow 2).smul ((PlanarJet.H₃_smooth (J M)).comp cz))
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
  have cX : ContDiffAt ℝ 1 X p₀ := (((section_smooth M).of_le (by simp : (1:ℕ∞ω) ≤ ∞)).contDiffAt).comp p₀
    (contDiffAt_id.prodMk cT)
  have cA : ContDiffAt ℝ 1 A p₀ := (((smoothSlope_smooth _ (axisEnergy_smooth M)).of_le
    (by simp : (1:ℕ∞ω) ≤ ∞)).contDiffAt).comp p₀ (contDiffAt_fst.prodMk (cX.fst.sub contDiffAt_const))
  have cE : ContDiffAt ℝ 1 E p₀ := (((energyIntegral_smooth M cG).of_le
    (by simp : (1:ℕ∞ω) ≤ ∞)).contDiffAt).comp p₀ (contDiffAt_id.prodMk cT)
  refine ⟨T,D,t₀,cT,cE.div cA (by rw [a₀]; norm_num),?_,?_⟩
  · filter_upwards [axisT] with ν hv
    have xν : X (0,ν) = (1,0) := by dsimp [X]; rw [hv,linear_return]
    dsimp only [D,E,A,b]
    rw [hv,energyIntegral_zero M Z,xν]
    simp only [sub_self,axis_slope]
    ring
  · filter_upwards [hit,cA.continuousAt.eventually_ne (show A p₀ ≠ 0 by rw [a₀]; norm_num)] with p hp hn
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
  obtain ⟨q,hq,cq,root⟩ := scalar_implicit cD (mul_ne_zero pos.ne' M.crossing) base partial₂
  have qlim : Tendsto q (𝓝 0) (𝓝 ν₀) := by simpa only [hq] using cq.continuousAt.tendsto
  have lim : Tendsto (fun r : ℝ => (r,q r)) (𝓝 0) (𝓝 (0,ν₀)) := tendsto_id.prodMk_nhds qlim
  have tlim : Tendsto (fun r => T (r,q r)) (𝓝 0) (𝓝 T₀) := by
    simpa only [comp_def,hT,T₀] using cT.continuousAt.tendsto.comp lim
  refine ⟨q,T,returnRadius D,hq,cq,hT,cT,tlim,?_,?_,section_multiplier D M.positive_frequency M.crossing
    cD partial₂ qlim root⟩
  · filter_upwards [hit] with p hp
    intro hr
    simpa only [returnRadius,mul_div_cancel_left₀ _ (pow_ne_zero 2 hr),Prod.mk.eta] using hp
  · let halfT := Real.pi/M.w
    have halfPhase : M.w*halfT = Real.pi := by unfold halfT; field_simp [M.positive_frequency.ne']
    have halfValue : (scaledOrbit M ((ν₀,halfT),0)).1 = -1 := by simp [linear_orbit,circle,halfPhase]
    have turnlim : Tendsto (fun r => (scaledOrbit M ((q r,halfT),r)).1) (𝓝 0) (𝓝 (-1)) := by
      rw [← halfValue]
      exact (scaled_smooth M).continuous.fst.continuousAt.tendsto.comp
        ((qlim.prodMk_nhds tendsto_const_nhds).prodMk_nhds tendsto_id)
    have near := ((lim.eventually hit).and root).and ((tlim.eventually_const_lt pos).and
      (turnlim.eventually_lt_const (by norm_num : (-1:ℝ) < 0)))
    filter_upwards [near.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with r h hr
    have hr' : 0 < r := hr
    have ret : M.flow (r^2*q r) (T (r,q r)) (r,0) = (r,0) := by simpa only [h.1.2,mul_zero,add_zero] using h.1.1
    refine ⟨by simp [returnRadius,mul_div_cancel_left₀ _ (pow_ne_zero 2 hr'.ne'),h.1.2],
      M.ode _ _,h.2.1,fun t => by rw [Flow.map_add,ret],halfT,0,?_⟩
    rw [Flow.map_zero_apply,orbit_scale]
    intro eqn
    have eq₁ := congrArg Prod.fst eqn
    change r*(scaledOrbit M ((q r,halfT),r)).1 = r at eq₁
    linarith [mul_neg_of_pos_of_neg hr' h.2.2]

end Cartesian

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
  have dc := (Metric.continuousAt_iff (α := Path E) (β := Path (E →L[ℝ] V))).mp ((ContinuousMap.continuous_postcomp d).continuousAt (x := x)) ε hε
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
    refine ⟨fun x => pathOperator ((⟨fderiv ℝ f,cd.continuous⟩ : C(E,E →L[ℝ] V)).comp x),?_,postcomp_deriv f hf⟩
    have hOp : ContDiff ℝ n (pathOperator (E := E) (V := V)) := ContinuousLinearMap.contDiff _
    exact hOp.comp (ih _ cd)

variable [CompleteSpace E]

private def primitive (h : Path E) : Path E :=
  ⟨fun t => ∫ s in (0:ℝ)..t.val, IccExtend zero_le_one h s,
    (intervalIntegral.continuous_primitive ((h.continuous.Icc_extend' (h := zero_le_one)).intervalIntegrable) 0).comp
      continuous_subtype_val⟩

private def primitiveOperator : Path E →L[ℝ] Path E := by
  let L : Path E →ₗ[ℝ] Path E := {
    toFun := primitive
    map_add' := fun f g => ContinuousMap.ext fun t =>
      intervalIntegral.integral_add ((f.continuous.Icc_extend' (h := zero_le_one)).intervalIntegrable 0 t)
        ((g.continuous.Icc_extend' (h := zero_le_one)).intervalIntegrable 0 t)
    map_smul' := fun c f => ContinuousMap.ext fun t => intervalIntegral.integral_smul c _ }
  refine L.mkContinuous 1 (fun h => ?_)
  rw [one_mul]
  apply (ContinuousMap.norm_le _ (norm_nonneg h)).mpr
  intro t
  apply (intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := (t:ℝ))
    (fun s _ => h.norm_coe_le_norm (projIcc 0 1 zero_le_one s))).trans
  rw [sub_zero,abs_of_nonneg t.2.1]
  exact mul_le_of_le_one_right (norm_nonneg h) t.2.2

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
      (continuous_subtype_val.mul continuous_const))⟩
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
    simpa only [comp_def,id_eq,one_mul] using (ode p.2 (t*p.1)).scomp t ((hasDerivAt_id t).mul_const p.1)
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
    have hts : t ∈ Icc (0:ℝ) 1 := (uIcc_of_le s.2.1 ▸ ht : t ∈ Icc 0 s.val) |>.imp id (·.trans s.2.2)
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
        rw [sub_zero,abs_of_nonneg s.2.1]
        exact mul_le_of_le_one_right hB s.2.2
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
  have near := (tendsto_id.prodMk_nhds lim).eventually (c.eventually_apply_eq_iff_implicitFunction pn inv)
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
    (law : ∀ a b x, φ (a+b) x = φ a (φ b x)) (orbit : ∀ x, Continuous (φ · x))
    (localSmooth : ∀ x, ContDiffAt ℝ ∞ φ.uncurry (0,x)) : ContDiff ℝ ∞ φ.uncurry := by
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
      simpa using (continuous_id.sub (continuous_const (y := t)) |>.prodMk (continuous_const (y := φ t x))).tendsto t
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

private theorem compact_field_flow (v : E → E) (cv : ContDiff ℝ ∞ v) (support : HasCompactSupport v) :
    ∃ Φ : Flow ℝ E, ContDiff ℝ ∞ Φ.toFun.uncurry ∧ ∀ x t, HasDerivAt (Φ · x) (v (Φ t x)) t := by
  obtain ⟨K,lip⟩ := ContDiff.lipschitzWith_of_hasCompactSupport support cv (by simp)
  obtain ⟨B,bd⟩ := support.exists_bound_of_continuous cv.continuous
  have hB : 0 ≤ B := (norm_nonneg _).trans (bd 0)
  choose y init der using bounded_global_solution v K ⟨B,hB⟩ lip bd
  let φ (t : ℝ) (x : E) := y x t
  have law (a b : ℝ) (x : E) : φ (a+b) x = φ a (φ b x) := by
    have he := ODE_solution_unique_univ (s := fun _ => univ) (v := fun _ => v)
      (t₀ := 0) (f := fun s => y x (s+b)) (g := y (y x b)) (fun _ => lip.lipschitzOnWith)
      (fun t => ⟨by simpa [comp_def] using (der x (t+b)).scomp t ((hasDerivAt_id t).add_const b),trivial⟩)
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
structure ModelAssumptions (F : ℝ → Plane → Plane) extends PlanarJet where
  smooth : ContDiff ℝ ∞ (fun p : ℝ × Plane => F p.1 p.2)
  equilibrium : ∀ μ, F μ 0 = 0
  positive_frequency : 0 < w
  crossing : d ≠ 0
  nondegenerate : toPlanarJet.a ≠ 0
  jet : ∀ ν z, Tendsto (fun r : ℝ => (r^3)⁻¹ • (F (r^2*ν) (r • z) -
    r • rotation w z - r^2 • toPlanarJet.Q z)) (𝓝[>] 0)
    (𝓝 (toPlanarJet.C z + ν • toPlanarJet.linearVariation z))

section LocalFamily
variable {F : ℝ → Plane → Plane} (M : ModelAssumptions F)

private theorem cutoff_model :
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
  obtain ⟨Φ,cΦ,ode⟩ := compact_field_flow v cv supp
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
  refine ⟨G,⟨M.toPlanarJet,cG,M.positive_frequency,M.crossing,M.nondegenerate,Ψ,cΨ,fixed,oΨ,?_⟩,rfl,agree⟩
  intro ν z
  apply (M.jet ν z).congr'
  have lim : Tendsto (fun r : ℝ => (r^2*ν,r • z)) (𝓝 0) (𝓝 (0 : ℝ × Plane)) := by
    have hc : Continuous (fun r : ℝ => (r^2*ν,r • z)) := by fun_prop
    simpa only [Prod.zero_eq_mk,zero_pow (by decide : 2 ≠ 0),zero_mul,zero_smul] using hc.tendsto 0
  filter_upwards [(lim.norm.eventually_lt_const (by simp : ‖(0 : ℝ × Plane)‖ < 1)).filter_mono
    nhdsWithin_le_nhds] with r hr
  rw [agree _ hr]

private theorem compact_time_near {G : ℝ → Plane → Plane} (N : FlowAssumptions G) (b : ℝ) :
    ∀ᶠ p : ℝ × Plane in 𝓝 0, ∀ t ∈ Icc (0:ℝ) b, ‖(p.1,N.flow p.1 t p.2)‖ < 1 := by
  let S := {p : (ℝ × Plane) × ℝ | ‖(p.1.1,N.flow p.1.1 p.2 p.1.2)‖ < 1}
  have c := N.flow_smooth.continuous.comp
    (show Continuous (fun p : (ℝ × Plane) × ℝ => ((p.1.1,p.2),p.1.2)) by fun_prop)
  have hS : IsOpen S := isOpen_lt ((continuous_fst.comp continuous_fst).prodMk c).norm continuous_const
  obtain ⟨U,V,hU,_,h0,hK,sub⟩ := generalized_tube_lemma
    (isCompact_singleton (x := (0 : ℝ × Plane))) (isCompact_Icc (a := 0) (b := b)) hS
    (by rintro ⟨p,t⟩ ⟨rfl : p = 0,_⟩; simp [S,N.fixed])
  filter_upwards [hU.mem_nhds (h0 (mem_singleton _))] with p hp
  exact fun t ht => sub (show (p,t) ∈ U ×ˢ V from ⟨hp,hK ht⟩)

/-- A local return section, the periodic solutions of the original vector
field, and the transverse multipliers. The positive radius is measured
at the section (r,0); the parameter along the branch is r² q(r). -/
structure HopfBranch (F : ℝ → Plane → Plane) (J : PlanarJet) where
  q : ℝ → ℝ
  time : Plane → ℝ
  poincare : ℝ → ℝ → ℝ
  trajectory : ℝ → ℝ → ℝ → Plane
  parameter : q 0 = -J.a/J.d
  regular : ContDiffAt ℝ 1 q 0
  initial : ∀ μ r, trajectory μ r 0 = (r,0)
  period_limit : Tendsto (fun r => time (r,q r)) (𝓝 0) (𝓝 (2*Real.pi/J.w))
  section_hit : ∀ᶠ p : Plane in 𝓝 (0,-J.a/J.d), 0 < p.1 →
    let μ := p.1^2*p.2
    0 < time p ∧ (∀ t ∈ Icc 0 (time p), HasDerivAt (trajectory μ p.1) (F μ (trajectory μ p.1 t)) t) ∧
    trajectory μ p.1 (time p) = (poincare μ p.1,0)
  cycle : ∀ᶠ r in 𝓝[>] (0:ℝ), poincare (r^2*q r) r = r ∧
    BendixsonDulac.IsPeriodicOrbit (F (r^2*q r)) (trajectory (r^2*q r) r) (time (r,q r))
  multiplier_limit : Tendsto (fun r => (deriv (poincare (r^2*q r)) r-1)/r^2) (𝓝[>] 0)
    (𝓝 (4*Real.pi/J.w*J.a))
  contracting : J.a < 0 → ∀ᶠ r in 𝓝[>] (0:ℝ), |deriv (poincare (r^2*q r)) r| < 1
  expanding : 0 < J.a → ∀ᶠ r in 𝓝[>] (0:ℝ), 1 < deriv (poincare (r^2*q r)) r

/-- Nondegenerate Hopf bifurcation for a smooth planar vector field. The
periodic solutions satisfy the original ODE at all real times. -/
theorem hopf_bifurcation : Nonempty (HopfBranch F M.toPlanarJet) := by
  obtain ⟨G,N,equal,agree⟩ := cutoff_model M
  rw [← equal]
  obtain ⟨q,T,P,q₀,cq,t₀,cT,tlim,hit,cycle,mult,contract,expand⟩ := planar_hopf N
  let ν₀ := -N.toPlanarJet.a/N.d
  let T₀ := 2*Real.pi/N.w
  have pos : 0 < T₀ := div_pos (by positivity) N.positive_frequency
  have limT : Tendsto T (𝓝 (0,ν₀)) (𝓝 T₀) := by simpa only [t₀,T₀] using cT.continuousAt.tendsto
  have input : Tendsto (fun p : Plane => (p.1^2*p.2,(p.1,(0:ℝ)))) (𝓝 (0,ν₀)) (𝓝 (0:ℝ × Plane)) := by
    have hc : Continuous (fun p : Plane => (p.1^2*p.2,(p.1,(0:ℝ)))) := by fun_prop
    simpa [Prod.zero_eq_mk] using hc.tendsto (0,ν₀)
  have window := input.eventually (compact_time_near N (T₀+1))
  have period := (limT.eventually_const_lt pos).and (limT.eventually_lt_const (by linarith : T₀ < T₀+1))
  let γ (μ r t : ℝ) := N.flow μ t (r,0)
  refine ⟨⟨q,T,P,γ,q₀,cq,fun _ _ => Flow.map_zero_apply ..,tlim,?_,?_,mult,contract,expand⟩⟩
  · filter_upwards [window,period,hit] with p h ht hh
    intro hp
    refine ⟨ht.1,fun t h₁ => ?_,hh hp.ne'⟩
    have eqn := agree _ (h t ⟨h₁.1,h₁.2.trans ht.2.le⟩)
    rw [← eqn]
    exact N.ode _ _ _
  · have limq : Tendsto (fun r : ℝ => (r,q r)) (𝓝 0) (𝓝 (0,ν₀)) :=
      tendsto_id.prodMk_nhds (by simpa only [q₀,ν₀] using cq.continuousAt.tendsto)
    filter_upwards [cycle,(limq.eventually (window.and period)).filter_mono nhdsWithin_le_nhds] with r hc h
    let μ := r^2*q r
    let τ := T (r,q r)
    let curve := γ μ r
    refine ⟨hc.1,fun t => ?_,hc.2.positive,hc.2.periodic,hc.2.nonconstant⟩
    have hm := toIcoMod_mem_Ico' hc.2.positive t
    have place : curve (toIcoMod hc.2.positive 0 t) = curve t :=
      hc.2.periodic.sub_zsmul_eq (toIcoDiv hc.2.positive 0 t)
    have bd := h.1 _ ⟨hm.1,hm.2.le.trans h.2.2.le⟩
    change ‖(μ,curve _)‖ < 1 at bd
    rw [place] at bd
    have eqn := agree _ bd
    change HasDerivAt curve (F μ (curve t)) t
    rw [← eqn]
    exact N.ode _ _ _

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

private theorem return_stable {P : ℝ → ℝ} {r m : ℝ} (fix : P r = r)
    (der : HasDerivAt P m r) (hm : |m| < 1) :
    ∃ δ > (0:ℝ), ∃ k ∈ Ico (0:ℝ) 1, ∀ x, |x-r| < δ →
      ∀ n : ℕ, |P^[n] x-r| ≤ k^n*|x-r| := by
  let k := (1+|m|)/2
  have hk : |m| < k := by dsimp [k]; linarith
  have hk' : k < 1 := by dsimp [k]; linarith
  have hk₀ := (abs_nonneg m).trans hk.le
  have b := der.tendsto_slope.abs.eventually_lt_const hk
  rw [eventually_nhdsWithin_iff] at b
  obtain ⟨δ,hδ,H⟩ := Metric.eventually_nhds_iff.mp b
  have step (x : ℝ) (hx : |x-r| < δ) : |P x-r| ≤ k*|x-r| := by
    rcases eq_or_ne x r with rfl | ne
    · simp [fix]
    · have e := H (show dist x r < δ from hx) (show x ∈ ({r}ᶜ : Set ℝ) from ne)
      simpa [slope,fix,smul_eq_mul,← div_eq_inv_mul,abs_div,div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr ne))]
        using e.le
  refine ⟨δ,hδ,k,⟨hk₀,hk'⟩,fun x hx n => ?_⟩
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply',pow_succ',mul_assoc]
    apply (step _ _).trans (mul_le_mul_of_nonneg_left ih hk₀)
    exact (ih.trans (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hk₀ hk'.le))).trans_lt hx

private theorem return_unstable {P : ℝ → ℝ} {r m : ℝ} (fix : P r = r)
    (der : HasDerivAt P m r) (hm : 1 < m) :
    ∃ δ > (0:ℝ), ∀ x ≠ r, ∃ n : ℕ, δ ≤ |P^[n] x-r| := by
  let k := (1+m)/2
  have hk : k < |m| := by dsimp [k]; linarith [le_abs_self m]
  have hk' : 1 < k := by dsimp [k]; linarith
  have b := der.tendsto_slope.abs.eventually_const_lt hk
  rw [eventually_nhdsWithin_iff] at b
  obtain ⟨δ,hδ,H⟩ := Metric.eventually_nhds_iff.mp b
  refine ⟨δ,hδ,fun x ne => ?_⟩
  by_contra! stay
  have growth (n : ℕ) : k^n*|x-r| ≤ |P^[n] x-r| := by
    induction n with
    | zero => simp
    | succ n ih =>
      have pos : 0 < k^n*|x-r| := mul_pos (pow_pos (by linarith) _) (abs_pos.mpr (sub_ne_zero.mpr ne))
      have nz := abs_pos.mp (pos.trans_le ih)
      have e := H (show dist (P^[n] x) r < δ from stay n) (show P^[n] x ∈ ({r}ᶜ : Set ℝ) from sub_ne_zero.mp nz)
      rw [slope,smul_eq_mul,← div_eq_inv_mul,abs_div,fix,lt_div_iff₀ (abs_pos.mpr nz)] at e
      rw [iterate_succ_apply',pow_succ',mul_assoc]
      exact (mul_le_mul_of_nonneg_left ih (by linarith)).trans e.le
  have lim := (tendsto_pow_atTop_atTop_of_one_lt hk').atTop_mul_const (abs_pos.mpr (sub_ne_zero.mpr ne))
  obtain ⟨n,hn⟩ := (lim.eventually (eventually_ge_atTop δ)).exists
  exact (stay n).not_ge (hn.trans (growth n))

/-- Nearby intersections on the attracting side converge at a geometric
rate. On the repelling side every distinct starting point exits a fixed
section interval after finitely many returns. -/
theorem branch_return_stability {J : PlanarJet} (B : HopfBranch F J) :
    (J.a < 0 → ∀ᶠ r in 𝓝[>] (0:ℝ), ∃ δ > (0:ℝ), ∃ k ∈ Ico (0:ℝ) 1, ∀ x, |x-r| < δ →
      ∀ n : ℕ, |(B.poincare (r^2*B.q r))^[n] x-r| ≤ k^n*|x-r|) ∧
    (0 < J.a → ∀ᶠ r in 𝓝[>] (0:ℝ), ∃ δ > (0:ℝ), ∀ x ≠ r, ∃ n : ℕ,
      δ ≤ |(B.poincare (r^2*B.q r))^[n] x-r|) := by
  let m (r : ℝ) := deriv (B.poincare (r^2*B.q r)) r
  have hlim : Tendsto m (𝓝[>] 0) (𝓝 1) := by
    have hr : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    have lim := ((hr.pow 2).mul B.multiplier_limit).const_add 1
    simp only [zero_pow (by decide : 2 ≠ 0),zero_mul,add_zero] at lim
    apply lim.congr'
    filter_upwards [self_mem_nhdsWithin] with r hr'
    change 1+r^2*((m r-1)/r^2) = m r
    field_simp [(ne_of_gt (show 0 < r from hr'))]
    ring
  have near := (hlim.eventually_const_lt zero_lt_one).and B.cycle
  constructor
  · intro ha
    filter_upwards [near,B.contracting ha] with r h hm
    exact return_stable h.2.1 ((differentiableAt_of_deriv_ne_zero h.1.ne').hasDerivAt) hm
  · intro ha
    filter_upwards [near,B.expanding ha] with r h hm
    exact return_unstable h.2.1 ((differentiableAt_of_deriv_ne_zero h.1.ne').hasDerivAt) hm

/-- Concrete smooth data for arbitrary nonzero cubic coefficient and
crossing speed. The quintic term and angular frequency correction are free. -/
def radialFamily_model (d a b w c : ℝ) (hd : d ≠ 0) (ha : a ≠ 0) (hw : 0 < w) :
    ModelAssumptions (radialFamily d a b w c) := by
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
      PlanarJet.linearVariation,cubicField,quadraticField,Quadratic.eval,Cubic.eval] <;> field_simp <;> ring

theorem modelAssumptions_nonempty : ∃ F, Nonempty (ModelAssumptions F) :=
  ⟨_, ⟨radialFamily_model 1 (-1) 1 1 0 one_ne_zero (by norm_num) zero_lt_one⟩⟩

theorem supercritical_quintic : Nonempty (HopfBranch (radialFamily 1 (-1) 1 1 0)
    (radialFamily_model 1 (-1) 1 1 0 one_ne_zero (by norm_num) zero_lt_one).toPlanarJet) :=
  hopf_bifurcation _

theorem subcritical_quintic : Nonempty (HopfBranch (radialFamily 1 1 (-1) 1 0)
    (radialFamily_model 1 1 (-1) 1 0 one_ne_zero one_ne_zero zero_lt_one).toPlanarJet) :=
  hopf_bifurcation _

end LocalFamily

section SuspendedFamily

open scoped BoundedContinuousFunction
open CenterManifold

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace X] [CompleteSpace Y]

/-- For a suspended family the three center coordinates consist of the
frozen parameter and the planar state. A smooth nondegenerate reduced
velocity gives a branch of full trajectories on the center graph. All
positive-period returns lie on that same graph. -/
theorem center_manifold_hopf (M : CenterManifold.ModelAssumptions X Y) (rates : RateAssumptions M)
    (C : X ≃L[ℝ] (ℝ × Plane))
    (reduced : ∀ (h : X →ᵇ Y), CenterGraph M h → LipschitzWith 1 h →
      ∃ F : ℝ → Plane → Plane, Nonempty (HopfBifurcation.ModelAssumptions F) ∧
        ∀ x, C (velocity M (x,h x)).1 = (0,F (C x).1 (C x).2)) :
    ∃ (h : X →ᵇ Y) (g : CenterGraph M h) (F : ℝ → Plane → Plane)
      (N : HopfBifurcation.ModelAssumptions F) (B : HopfBranch F N.toPlanarJet),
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
    simp only [ContinuousLinearEquiv.symm_apply_apply,p,ContinuousLinearEquiv.apply_symm_apply] at eqv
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

/-- Quadratic coefficient of a scalar stable graph, in the basis x², xy, y². -/
def stableGraphQuadratic (γ w : ℝ) (g : Quadratic) : Quadratic :=
  let D := γ*(γ^2+4*w^2)
  ⟨((γ^2+2*w^2)*g.xx-γ*w*g.xy+2*w^2*g.yy)/D,
    (2*w*g.xx+γ*g.xy-2*w*g.yy)/(γ^2+4*w^2),
    (2*w^2*g.xx+γ*w*g.xy+(γ^2+2*w^2)*g.yy)/D⟩

theorem stableGraphQuadratic_unique {γ w : ℝ} (hγ : 0 < γ) (g h : Quadratic) :
    (∀ z, fderiv ℝ h.eval z (rotation w z) + γ*h.eval z = g.eval z) ↔
      h = stableGraphQuadratic γ w g := by
  have pos : 0 < γ^2+4*w^2 := by positivity
  constructor
  · intro H
    have A := H (1,0)
    have B := H (0,1)
    have C := H (1,1)
    simp [quadratic_deriv,rotation,Quadratic.eval] at A B C
    cases h
    congr 1 <;> simp only at * <;> field_simp [pos.ne',hγ.ne']
    all_goals first
      | linear_combination (γ^2+2*w^2+γ*w)*A + (2*w^2+γ*w)*B - γ*w*C
      | linear_combination (2*w-γ)*A + (-2*w-γ)*B + γ*C
      | linear_combination (2*w^2-γ*w)*A + (γ^2+2*w^2-γ*w)*B + γ*w*C
  · rintro rfl z
    rw [quadratic_deriv]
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
    ((ch.fderiv_right (m := 2) (by norm_num)).differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt r (line r)
  have first (r : ℝ) : deriv (graphRay h z) r = (z,A r z) :=
    ((line r).prodMk ((ch.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt r (line r))).deriv
  have second (r : ℝ) : iteratedDeriv 2 (graphRay h z) r =
      (0,fderiv ℝ (fderiv ℝ h) (r • z) z z) := by
    rw [iteratedDeriv_succ,iteratedDeriv_one,funext first]
    simpa using ((hasDerivAt_const r z).prodMk ((DA r).clm_apply (hasDerivAt_const r z))).deriv
  refine ⟨by simp only [graphRay,zero_smul,h0]; rfl,by simp [first,A,flat],by simp [second],?_⟩
  rw [iteratedDeriv_succ,funext second]
  have cd : Differentiable ℝ (fderiv ℝ (fderiv ℝ h)) :=
    (((ch.fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero)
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
  rw [quadratic_deriv]
  change _ = H z v
  conv_rhs => rw [basis z,basis v]
  simp only [map_add,map_smul,add_apply,smul_apply,
    smul_eq_mul,sym,graphTaylorQuadratic]
  dsimp [H]
  ring

private theorem graphTaylor_diag {h : Plane → ℝ} (ch : ContDiff ℝ 3 h) (z : Plane) :
    fderiv ℝ (fderiv ℝ h) 0 z z = 2*(graphTaylorQuadratic h).eval z := by
  rw [← graphTaylor_polar ch,quadratic_deriv]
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
    (df : ∀ z, fderiv ℝ f 0 (z,0) = rotation w z)
    (dg : ∀ p, fderiv ℝ g 0 p = (-γ) • p.2)
    (forcing : ∀ z, iteratedFDeriv ℝ 2 g 0 (fun _ => (z,0)) = (2:ℝ) •
      (z.1^2 • gxx + (z.1*z.2) • gxy + z.2^2 • gyy))
    (inv : ∀ᶠ z in 𝓝 0, fderiv ℝ h z (f (z,h z)) = g (z,h z)) :
    ∀ ℓ : Y →L[ℝ] ℝ, graphTaylorQuadratic (ℓ ∘ h) =
      stableGraphQuadratic γ w ⟨ℓ gxx,ℓ gxy,ℓ gyy⟩ := by
  intro ℓ
  apply (stableGraphQuadratic_unique hγ ..).mp
  intro z
  let p := graphRay h z
  let A (r : ℝ) := fderiv ℝ h (r • z)
  have cp : ContDiff ℝ 3 p := by change ContDiff ℝ 3 (fun r : ℝ => (r • z,h (r • z))); fun_prop
  have line : HasDerivAt (fun r : ℝ => r • z) z 0 := by simpa using (hasDerivAt_id (0:ℝ)).smul_const z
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
    (show Tendsto (fun r : ℝ => r • z) (𝓝 0) (𝓝 0) by simpa using line.continuousAt.tendsto).eventually inv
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
    (forcing : ∀ z, iteratedFDeriv ℝ 2 g 0 (fun _ => (z,0)) = (2:ℝ) •
      (z.1^2 • gxx + (z.1*z.2) • gxy + z.2^2 • gyy))
    (inv : ∀ᶠ z in 𝓝 0, fderiv ℝ h z (f (z,h z)) = g (z,h z))
    (df : ∀ p, fderiv ℝ f 0 p = rotation J.w p.1)
    (quad : ∀ z, iteratedFDeriv ℝ 2 f 0 (fun _ => (z,0)) = (2:ℝ) • J.Q z)
    (mixed : ∀ z s, fderiv ℝ (fderiv ℝ f) 0 (z,0) (0,s) =
      (z.1*ux s+z.2*uy s,z.1*vx s+z.2*vy s))
    (cube : ∀ z, iteratedFDeriv ℝ 3 f 0 (fun _ => (z,0)) = (6:ℝ) • J.C z) :
    let q := fun ℓ : Y →L[ℝ] ℝ => stableGraphQuadratic γ J.w ⟨ℓ gxx,ℓ gxy,ℓ gyy⟩
    let R := coupledPlanarJet J (q ux) (q uy) (q vx) (q vy)
    (∀ z, let v := fun r : ℝ => f (r • z,h (r • z))
          deriv v 0 = rotation J.w z ∧ iteratedDeriv 2 v 0 = (2:ℝ) • R.Q z ∧
          iteratedDeriv 3 v 0 = (6:ℝ) • R.C z) ∧
    R.a = J.a + (3*(q ux).xx + (q ux).yy + (q uy).xy +
      (q vx).xy + (q vy).xx + 3*(q vy).yy)/8 := by
  intro q R
  have projected (ℓ : Y →L[ℝ] ℝ) (z : Plane) : ℓ (fderiv ℝ (fderiv ℝ h) 0 z z) = 2*(q ℓ).eval z := by
    rw [← projected_hessian ℓ ch,graphTaylor_diag (ℓ.contDiff.comp ch),
      centerGraph_quadratic_homological hγ f g h gxx gxy gyy (cf.of_le (by norm_num)) cg ch h₀ tangent f₀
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
    · rw [iteratedDeriv_vcomp_two (cf.of_le (by norm_num)).contDiffAt (cp.of_le (by norm_num)).contDiffAt,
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

private theorem periodic_range_compact {γ : ℝ → Plane} (cγ : Continuous γ) {T : ℝ}
    (hT : 0 < T) (per : Periodic γ T) : IsCompact (range γ) := by
  have image : range γ = γ '' Icc 0 T := by
    apply Subset.antisymm _ (image_subset_range ..)
    rintro _ ⟨t,rfl⟩
    have ht := toIcoMod_mem_Ico' hT t
    exact ⟨_,⟨ht.1,ht.2.le⟩,per.sub_zsmul_eq (toIcoDiv hT 0 t)⟩
  rw [image]
  exact isCompact_Icc.image cγ

private theorem section_capture (Φ : Flow ℝ Plane) {r T w : ℝ} (hT : 0 < T)
    (per : Periodic (Φ · (r,0)) T) (hw : w ≠ 0)
    (smooth : ContDiff ℝ 1 (fun p : Plane × ℝ => Φ p.2 p.1))
    (trans : ∀ z t, Φ t z = (r,0) → HasDerivAt (fun s => (Φ s z).2) w t)
    {η ε : ℝ} (hη : 0 < η) (hε : 0 < ε) :
    let K := range (Φ · (r,0))
    ∃ δ > (0:ℝ), ∀ z k, k ∈ K → dist z k < δ →
      ∃ u ∈ Icc (0:ℝ) (2*T), ∃ x, |x-r| < η ∧ Φ u z = (x,0) ∧
        ∀ t ∈ Icc (0:ℝ) u, ∃ y ∈ K, dist (Φ t z) y < ε := by
  intro K
  let S := {z : Plane | ∃ u ∈ Icc (0:ℝ) (2*T), ∃ x, |x-r| < η ∧ Φ u z = (x,0) ∧
    ∀ t ∈ Icc (0:ℝ) u, ∃ y ∈ K, dist (Φ t z) y < ε}
  have sub : K ⊆ interior S := by
    rintro _ ⟨a,rfl⟩
    let k := Φ a (r,0)
    let u := toIcoMod hT (T/2) (-a)
    have um := toIcoMod_mem_Ico hT (T/2) (-a)
    have hu : u ∈ Ioo (0:ℝ) (2*T) := ⟨by dsimp [u]; linarith [um.1],by dsimp [u]; linarith [um.2]⟩
    have ret : Φ u k = (r,0) := by
      have eqn : Φ u (r,0) = Φ (-a) (r,0) := per.sub_zsmul_eq (toIcoDiv hT (T/2) (-a))
      change Φ u (Φ a (r,0)) = _
      rw [← Flow.map_add,add_comm,Flow.map_add,eqn,← Flow.map_add,add_neg_cancel,Flow.map_zero_apply]
    let D (p : Plane × ℝ) := (Φ p.2 p.1).2
    have cD : ContDiffAt ℝ 1 D (k,u) := smooth.snd.contDiffAt
    have part : fderiv ℝ D (k,u) (0,1) = w :=
      ((cD.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt u
        ((hasDerivAt_const u k).prodMk (hasDerivAt_id u))).unique (trans k u ret)
    obtain ⟨τ,hτ,cτ,root⟩ := scalar_implicit cD hw (congrArg Prod.snd ret) part
    have lim : Tendsto τ (𝓝 k) (𝓝 u) := hτ ▸ cτ.continuousAt.tendsto
    have place : Tendsto (fun z => Φ (τ z) z) (𝓝 k) (𝓝 (r,0)) := by
      rw [← ret]; exact Φ.cont'.continuousAt.tendsto.comp (lim.prodMk_nhds tendsto_id)
    have path : ∀ᶠ z in 𝓝 k, ∀ t ∈ Icc (0:ℝ) (2*T), dist (Φ t z) (Φ t k) < ε := by
      apply isCompact_Icc.eventually_forall_of_forall_eventually
      intro t _
      have c : Continuous (fun p : Plane × ℝ => dist (Φ p.2 p.1) (Φ p.2 k)) :=
        smooth.continuous.dist (Φ.cont'.comp (continuous_snd.prodMk continuous_const))
      exact c.continuousAt.eventually_lt continuousAt_const (by simpa)
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [lim.eventually (Ioo_mem_nhds hu.1 hu.2),(continuous_fst.continuousAt.tendsto.comp place).eventually
      (Metric.ball_mem_nhds r hη),root,path] with z ht hx he hp
    exact ⟨τ z,⟨ht.1.le,ht.2.le⟩,_,hx,Prod.ext rfl he,fun t h =>
      ⟨Φ t k,⟨t+a,Φ.map_add ..⟩,hp t ⟨h.1,h.2.trans ht.2.le⟩⟩⟩
  have compact := periodic_range_compact (Φ.cont'.comp (continuous_id.prodMk continuous_const)) hT per
  obtain ⟨δ,hδ,H⟩ := compact.exists_thickening_subset_open isOpen_interior sub
  exact ⟨δ,hδ,fun z k hk hz => interior_subset (H (Metric.mem_thickening_iff.mpr ⟨k,hk,hz⟩))⟩

private theorem section_flow_window (Φ : Flow ℝ Plane) (r b ε : ℝ) (hε : 0 < ε) :
    ∃ η > (0:ℝ), ∀ x, |x-r| < η → ∀ t ∈ Icc (0:ℝ) b,
      dist (Φ t (x,0)) (Φ t (r,0)) < ε := by
  apply Metric.eventually_nhds_iff.mp
  apply isCompact_Icc.eventually_forall_of_forall_eventually
  intro t _
  have c : Continuous (fun p : ℝ × ℝ => dist (Φ p.2 (p.1,0)) (Φ p.2 (r,0))) :=
    (Φ.cont'.comp (continuous_snd.prodMk (continuous_fst.prodMk continuous_const))).dist
      (Φ.cont'.comp (continuous_snd.prodMk continuous_const))
  exact c.continuousAt.eventually_lt continuousAt_const (by simpa)

private theorem section_clock (Φ : Flow ℝ Plane) (P τ : ℝ → ℝ) (x l b : ℝ) (hl : 0 < l)
    (steps : ∀ n : ℕ, let s := P^[n] x
      τ s ∈ Icc l b ∧ Φ (τ s) (s,0) = (P s,0)) :
    ∃ S : ℕ → ℝ, S 0 = 0 ∧ Tendsto S atTop atTop ∧ ∀ n,
      Φ (S n) (x,0) = (P^[n] x,0) ∧ S (n+1) ≤ S n+b := by
  let S (n : ℕ) := ∑ i ∈ Finset.range n, τ (P^[i] x)
  have succ (n : ℕ) : S (n+1) = S n+τ (P^[n] x) := Finset.sum_range_succ ..
  have lb (n : ℕ) : n*l ≤ S n := by
    induction n with
    | zero => simp [S]
    | succ n ih => rw [succ,Nat.cast_succ,add_mul,one_mul]; exact add_le_add ih (steps n).1.1
  refine ⟨S,by simp [S],tendsto_atTop_mono lb (tendsto_natCast_atTop_atTop.atTop_mul_const hl),fun n => ⟨?_,?_⟩⟩
  · induction n with
    | zero => simp [S]
    | succ n ih => rw [succ,add_comm,Flow.map_add,ih,iterate_succ_apply']; exact (steps n).2
  · rw [succ]; exact add_le_add_right (steps n).1.2 _

/-- Geometric contraction at a transverse periodic return implies stability
and attraction for the continuous flow from all initial phases. -/
theorem attracting_periodic_section (Φ : Flow ℝ Plane) {r T w l b : ℝ} (hT : 0 < T)
    (per : Periodic (Φ · (r,0)) T) (hw : w ≠ 0)
    (smooth : ContDiff ℝ 1 (fun p : Plane × ℝ => Φ p.2 p.1))
    (trans : ∀ z t, Φ t z = (r,0) → HasDerivAt (fun s => (Φ s z).2) w t)
    (P τ : ℝ → ℝ) (hl : 0 < l)
    (hit : ∀ᶠ x in 𝓝 r, τ x ∈ Icc l b ∧ Φ (τ x) (x,0) = (P x,0))
    {d k : ℝ} (hd : 0 < d) (hk : k ∈ Ico (0:ℝ) 1)
    (contract : ∀ x, |x-r| < d → ∀ n : ℕ, |P^[n] x-r| ≤ k^n*|x-r|) :
    OrbitallyStable Φ (range (Φ · (r,0))) ∧ OrbitallyAttracting Φ (range (Φ · (r,0))) := by
  obtain ⟨e,he,E⟩ := Metric.eventually_nhds_iff.mp hit
  have bound {x : ℝ} (hx : |x-r| < d) (n : ℕ) : |P^[n] x-r| ≤ |x-r| :=
    (contract x hx n).trans (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hk.1 hk.2.le))
  have clock {x : ℝ} (hx : |x-r| < min d e) := section_clock Φ P τ x l b hl
    (fun n => E ((bound (hx.trans_le (min_le_left ..)) n).trans_lt (hx.trans_le (min_le_right ..))))
  constructor
  · intro ε hε
    obtain ⟨η,hη,W⟩ := section_flow_window Φ r b ε hε
    obtain ⟨δ,hδ,H⟩ := section_capture Φ hT per hw smooth trans (lt_min (lt_min hd he) hη) hε
    refine ⟨δ,hδ,fun z y hy hz t ht => ?_⟩
    obtain ⟨u,hu,x,hx,hitx,start⟩ := H z y hy hz
    by_cases before : t ≤ u
    · exact start t ⟨ht,before⟩
    have small := hx.trans_le (min_le_left ..)
    obtain ⟨S,S₀,lim,step⟩ := clock small
    obtain ⟨n,_,hn,hn'⟩ := lim.exists_le_lt_succ (a := 0) (x := t-u) (by rw [S₀]; linarith)
    let s := t-u-S n
    have hs : s ∈ Icc (0:ℝ) b := ⟨sub_nonneg.mpr hn,by dsimp [s]; linarith [(step n).2]⟩
    have eqn : Φ t z = Φ s (P^[n] x,0) := by
      rw [show t = s+S n+u by dsimp [s]; ring,Flow.map_add,hitx,Flow.map_add,(step n).1]
    rw [eqn]
    exact ⟨_,⟨s,rfl⟩,W _ ((bound (small.trans_le (min_le_left ..)) n).trans_lt
      (hx.trans_le (min_le_right ..))) s hs⟩
  · obtain ⟨δ,hδ,H⟩ := section_capture Φ hT per hw smooth trans (lt_min hd he) zero_lt_one
    refine ⟨δ,hδ,fun z y hy hz ε hε => ?_⟩
    obtain ⟨u,_,x,hx,hitx,_⟩ := H z y hy hz
    obtain ⟨S,_,lim,step⟩ := clock hx
    obtain ⟨η,hη,W⟩ := section_flow_window Φ r b ε hε
    have decay := (tendsto_pow_atTop_nhds_zero_of_lt_one hk.1 hk.2).mul_const |x-r|
    obtain ⟨N,hN⟩ := eventually_atTop.mp (decay.eventually_lt_const (by simpa using hη))
    filter_upwards [eventually_ge_atTop (S N+u)] with t ht
    obtain ⟨n,hn,lo,hi⟩ := lim.exists_le_lt_succ (a := N) (x := t-u) (by linarith)
    let s := t-u-S n
    have hs : s ∈ Icc (0:ℝ) b := ⟨sub_nonneg.mpr lo,by dsimp [s]; linarith [(step n).2]⟩
    rw [show t = s+S n+u by dsimp [s]; ring,Flow.map_add,hitx,Flow.map_add,(step n).1]
    exact ⟨_,⟨s,rfl⟩,W _ ((contract x (hx.trans_le (min_le_left ..)) n).trans_lt (hN n hn)) s hs⟩

private theorem isolated_section (Φ : Flow ℝ Plane) {r T w : ℝ} (hT : 0 < T)
    (per : Periodic (Φ · (r,0)) T) (hw : w ≠ 0)
    (trans : ∀ z t, Φ t z = (r,0) → HasDerivAt (fun s => (Φ s z).2) w t) :
    ∀ᶠ x in 𝓝 r, (x,0) ∈ range (Φ · (r,0)) → x = r := by
  let γ := (Φ · (r,0))
  have cγ : Continuous γ := Φ.cont'.comp (continuous_id.prodMk continuous_const)
  have cond : ∀ᶠ x in 𝓝 r, ∀ t ∈ Icc (0:ℝ) T, γ t = (x,0) → x = r := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro t _
    by_cases hit : γ t = (r,0)
    · have ne := (trans (r,0) t hit).eventually_ne (c := 0) hw
      rw [eventually_nhdsWithin_iff] at ne
      filter_upwards [(continuous_snd.tendsto (r,t)).eventually ne] with p hp he
      by_cases same : p.2 = t
      · exact (congrArg Prod.fst (he.symm.trans (same ▸ hit)))
      · exact (hp same (by change (γ p.2).2 = 0; rw [he])).elim
    · have ne := (isOpen_ne_fun (cγ.comp continuous_snd : Continuous (fun p : ℝ × ℝ => γ p.2))
        (continuous_fst.prodMk (continuous_const (y := (0:ℝ))))).mem_nhds (x := (r,t)) hit
      exact Filter.Eventually.mono ne fun _ hh he => (hh he).elim
  filter_upwards [cond] with x hx
  rintro ⟨a,ha⟩
  have hm := toIcoMod_mem_Ico' hT a
  exact hx _ ⟨hm.1,hm.2.le⟩ ((per.sub_zsmul_eq (toIcoDiv hT 0 a)).trans ha)

/-- Finite escape on the section contradicts stability of the entire cycle.
Compactness separates the intervening closed section annulus from the orbit. -/
theorem repelling_periodic_section (Φ : Flow ℝ Plane) {r T w : ℝ} (hT : 0 < T)
    (per : Periodic (Φ · (r,0)) T) (hw : w ≠ 0)
    (trans : ∀ z t, Φ t z = (r,0) → HasDerivAt (fun s => (Φ s z).2) w t)
    (P τ : ℝ → ℝ) (cP : ContinuousAt P r) (fixP : P r = r)
    (hit : ∀ᶠ x in 𝓝 r, 0 ≤ τ x ∧ Φ (τ x) (x,0) = (P x,0))
    {d : ℝ} (hd : 0 < d) (escape : ∀ x ≠ r, ∃ n : ℕ, d ≤ |P^[n] x-r|) :
    ¬ OrbitallyStable Φ (range (Φ · (r,0))) := by
  let K := range (Φ · (r,0))
  have compact : IsCompact K := periodic_range_compact
    (Φ.cont'.comp (continuous_id.prodMk continuous_const)) hT per
  obtain ⟨e,he,iso⟩ := Metric.eventually_nhds_iff.mp (isolated_section Φ hT per hw trans)
  have near : ∀ᶠ x in 𝓝 r, dist (P x) r < e/2 := by
    simpa only [fixP] using cP.tendsto.eventually (Metric.ball_mem_nhds _ (half_pos he))
  obtain ⟨v,hv,V⟩ := Metric.eventually_nhds_iff.mp (near.and hit)
  let a := min v d
  have ha : 0 < a := lt_min hv hd
  let W := {z : Plane | z.2 ≠ 0 ∨ |z.1-r| < a ∨ e/2 < |z.1-r|}
  have c : Continuous (fun z : Plane => |z.1-r|) := (continuous_fst.sub continuous_const).abs
  have op : IsOpen W := (isOpen_ne_fun continuous_snd continuous_const).union
    ((isOpen_lt c continuous_const).union (isOpen_lt continuous_const c))
  have sub : K ⊆ W := by
    intro z hz
    by_cases z₂ : z.2 = 0
    · by_cases far : e/2 < |z.1-r|
      · exact Or.inr (Or.inr far)
      · have eqn := iso (y := z.1) (show dist z.1 r < e by rw [Real.dist_eq]; linarith) (by rw [show (z.1,0) = z from Prod.ext rfl z₂.symm]; exact hz)
        exact Or.inr (Or.inl (by simpa [eqn] using ha))
    · exact Or.inl z₂
  obtain ⟨ε,hε,A⟩ := compact.exists_thickening_subset_open op sub
  intro stable
  obtain ⟨δ,hδ,B⟩ := stable ε hε
  let x := r + min δ a / 2
  have hmin : 0 < min δ a := lt_min hδ ha
  have distance : |x-r| = min δ a/2 := by dsimp [x]; rw [add_sub_cancel_left,abs_of_pos (by positivity)]
  have xs : |x-r| < a := by rw [distance]; linarith [min_le_right δ a]
  have xd : dist ((x,0):Plane) (r,0) < δ := by
    simp only [Prod.dist_eq,dist_self,Real.dist_eq,distance,max_eq_left (by positivity : (0:ℝ) ≤ min δ a/2)]
    linarith [min_le_left δ a]
  have stay (t : ℝ) (ht : 0 ≤ t) : Φ t (x,0) ∈ W :=
    A (Metric.mem_thickening_iff.mpr (B _ _ ⟨0,Φ.map_zero_apply _⟩ xd t ht))
  have induct (n : ℕ) : |P^[n] x-r| < a ∧ ∃ t ≥ (0:ℝ), Φ t (x,0) = (P^[n] x,0) := by
    induction n with
    | zero => exact ⟨xs,0,le_rfl,Φ.map_zero_apply _⟩
    | succ n ih =>
      obtain ⟨small,t,ht,eqn⟩ := ih
      obtain ⟨near',htau,ret⟩ := V (small.trans_le (min_le_left ..))
      have htime := add_nonneg htau ht
      have val : Φ (τ (P^[n] x)+t) (x,0) = (P (P^[n] x),0) := by rw [Flow.map_add,eqn,ret]
      have inside := stay _ htime
      rw [val] at inside
      rw [iterate_succ_apply']
      exact ⟨inside.elim (fun h => (h rfl).elim) (fun h => h.resolve_right near'.le.not_gt),_,htime,val⟩
  obtain ⟨n,hn⟩ := escape x (by dsimp [x]; linarith)
  exact (induct n).1.not_ge ((min_le_right ..).trans hn)

private theorem axis_transverse {F : ℝ → Plane → Plane} (M : FlowAssumptions F)
    {q : ℝ → ℝ} (cq : ContinuousAt q 0) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < (F (r^2*q r) (r,0)).2 := by
  obtain ⟨G,cG,H,_⟩ := field_expansion M
  let e : Plane := (1,0)
  let f (r : ℝ) := M.w+r*(M.toPlanarJet.Q e).2+r^2*(G ((q r,e),r)).2
  have c := cG.continuous
  have cf : ContinuousAt f 0 := by dsimp [f]; fun_prop
  have lim : Tendsto f (𝓝 0) (𝓝 M.w) := by simpa [f] using cf.tendsto
  filter_upwards [(lim.eventually_const_lt M.positive_frequency).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with r hv hr
  have eqn := congrArg Prod.snd (H (q r) e r)
  simp [e,rotation] at eqn
  rw [eqn]
  convert mul_pos (show 0 < r from hr) hv using 1
  dsimp [f,e]; ring

private theorem cycle_axis_unique {F : ℝ → Plane → Plane} (M : FlowAssumptions F)
    (B : HopfBranch F M.toPlanarJet) (flow : ∀ μ r t, B.trajectory μ r t = M.flow μ t (r,0)) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ t, let p := B.trajectory (r^2*B.q r) r t
      0 ≤ p.1 → p.2 = 0 → p = (r,0) := by
  let T₀ := 2*Real.pi/M.w
  have hT₀ : 0 < T₀ := div_pos (by positivity) M.positive_frequency
  let b := (3/4:ℝ)*T₀
  have hb : 0 < b := mul_pos (by norm_num) hT₀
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
      · have W : M.w*b = (3/2:ℝ)*Real.pi := by dsimp [b,T₀]; field_simp [M.positive_frequency.ne']; ring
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
  filter_upwards [(qlim.eventually cover).filter_mono nhdsWithin_le_nhds,half_bound.filter_mono nhdsWithin_le_nhds,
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
  have periodic : B.trajectory μ r u = B.trajectory μ r t := hc.2.periodic.sub_zsmul_eq (toIcoDiv hc.2.positive (-T/2) t)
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

private theorem flow_window_gronwall {F : ℝ → Plane → Plane} (M : FlowAssumptions F) (μ b : ℝ)
    {K : Set Plane} (cK : IsCompact K) :
    ∃ A > (0:ℝ), ∀ z k, k ∈ K → dist z k < 1 → ∀ t ∈ Icc (0:ℝ) b,
      dist (M.flow μ t z) (M.flow μ t k) ≤ dist z k*A := by
  let Φ := M.flow μ
  let U := Metric.cthickening 1 K
  have cU : IsCompact U := cK.cthickening
  let S := Φ.toFun.uncurry '' (Icc 0 b ×ˢ U)
  have cS : IsCompact S := (isCompact_Icc.prod cU).image Φ.cont'
  have sm : ContDiff ℝ 1 (F μ) := (M.smooth.comp (contDiff_const.prodMk contDiff_id)).of_le (by simp)
  obtain ⟨L,lip⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact cS sm.locallyLipschitz.locallyLipschitzOn
  refine ⟨Real.exp (L*b),Real.exp_pos _,fun z k hk hz t ht => ?_⟩
  have uk : k ∈ U := Metric.self_subset_cthickening K hk
  have uz : z ∈ U := Metric.thickening_subset_cthickening 1 K (Metric.mem_thickening_iff.mpr ⟨k,hk,hz⟩)
  have bound := dist_le_of_trajectories_ODE_of_mem (v := fun _ => F μ) (s := fun _ => S)
    (fun _ _ => lip) (HasDerivAt.continuousOn fun s _ => M.ode μ z s)
    (fun s _ => (M.ode μ z s).hasDerivWithinAt) (fun s hs => ⟨(s,z),⟨Ico_subset_Icc_self hs,uz⟩,rfl⟩)
    (HasDerivAt.continuousOn fun s _ => M.ode μ k s) (fun s _ => (M.ode μ k s).hasDerivWithinAt)
    (fun s hs => ⟨(s,k),⟨Ico_subset_Icc_self hs,uk⟩,rfl⟩)
    (by simp : dist (Φ 0 z) (Φ 0 k) ≤ dist z k) t ht
  rw [sub_zero] at bound
  exact bound.trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 L.2)) dist_nonneg)

/-- Arbitrary phases near a periodic orbit first meet the positive ray within
two periods, at a section radius that approaches the cycle radius. -/
def FirstSectionHit (Φ : Flow ℝ Plane) (K : Set Plane) (r T : ℝ) : Prop :=
  ∀ η > (0:ℝ), ∃ δ > (0:ℝ), ∀ z k, k ∈ K → dist z k < δ →
    ∃ t ∈ Icc (0:ℝ) (2*T), ∃ x > (0:ℝ), |x-r| < η ∧ Φ t z = (x,0) ∧
      ∀ v ∈ Ico (0:ℝ) t, ∀ s > (0:ℝ), Φ v z ≠ (s,0)

/-- Before twice the branch period, every sufficiently close initial point
has a first intersection with the positive ray. Its radius can be confined
to any prescribed interval about the branch radius. -/
theorem branch_first_section_hit {F : ℝ → Plane → Plane} (M : FlowAssumptions F)
    (B : HopfBranch F M.toPlanarJet) (flow : ∀ μ r t, B.trajectory μ r t = M.flow μ t (r,0)) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), let μ := r^2*B.q r
      FirstSectionHit (M.flow μ) (range (B.trajectory μ r)) r (B.time (r,B.q r)) := by
  filter_upwards [cycle_axis_unique M B flow,B.cycle,axis_transverse M B.regular.continuousAt,
    self_mem_nhdsWithin] with r unique cyc transverse hr
  let μ := r^2*B.q r
  let Φ := M.flow μ
  let T := B.time (r,B.q r)
  let K := range (B.trajectory μ r)
  have eqn : B.trajectory μ r = (Φ · (r,0)) := funext (flow μ r)
  have per : Periodic (Φ · (r,0)) T := eqn ▸ cyc.2.periodic
  have compact : IsCompact K := periodic_range_compact
    (continuous_iff_continuousAt.mpr fun t => (cyc.2.trajectory t).continuousAt) cyc.2.positive cyc.2.periodic
  have sm : ContDiff ℝ 1 (fun p : Plane × ℝ => Φ p.2 p.1) :=
    (M.flow_smooth.comp (show ContDiff ℝ ∞ (fun p : Plane × ℝ => ((μ,p.2),p.1)) by fun_prop)).of_le (by simp)
  have pos : 0 < r := hr
  obtain ⟨d,hd,cap⟩ := section_capture Φ cyc.2.positive per transverse.ne' sm (fun z t h => by
    rw [← h]; exact (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (M.ode μ z t))
    (half_pos pos) zero_lt_one
  dsimp only
  intro η hη
  let U := {p : Plane | p.2 ≠ 0 ∨ p.1 < 0 ∨ (0 < p.1 ∧ |p.1-r| < η)}
  have abscont : Continuous (fun p : Plane => |p.1-r|) := (continuous_fst.sub continuous_const).abs
  have op : IsOpen U := by
    change IsOpen ({p : Plane | p.2 ≠ 0} ∪ ({p : Plane | p.1 < 0} ∪
      ({p : Plane | 0 < p.1} ∩ {p : Plane | |p.1-r| < η})))
    exact (isOpen_ne_fun continuous_snd continuous_const).union
      ((isOpen_lt continuous_fst continuous_const).union ((isOpen_lt continuous_const continuous_fst).inter
      (isOpen_lt abscont continuous_const)))
  have sub : K ⊆ U := by
    rintro _ ⟨a,rfl⟩
    by_cases hy : (B.trajectory μ r a).2 = 0
    · by_cases hx : 0 ≤ (B.trajectory μ r a).1
      · have point := unique a hx hy
        exact Or.inr (Or.inr (by rw [point]; simpa using And.intro pos hη))
      · exact Or.inr (Or.inl (lt_of_not_ge hx))
    · exact Or.inl hy
  obtain ⟨ε,hε,tube⟩ := compact.exists_thickening_subset_open op sub
  obtain ⟨A,hA,gr⟩ := flow_window_gronwall M μ (2*T) compact
  refine ⟨min d (min 1 (ε/A)),lt_min hd (lt_min zero_lt_one (div_pos hε hA)),?_⟩
  intro z k hk hz
  have hk' : k ∈ range (Φ · (r,0)) := eqn ▸ hk
  obtain ⟨u,hu,x,hx,hit,_⟩ := cap z k hk' (hz.trans_le (min_le_left ..))
  have xpos : 0 < x := by linarith [(abs_lt.mp hx).1]
  let S := {s : ℝ | s ∈ Icc (0:ℝ) u ∧ 0 ≤ (Φ s z).1 ∧ (Φ s z).2 = 0}
  have c : Continuous (Φ · z) := Φ.cont'.comp (continuous_id.prodMk continuous_const)
  have cS : IsCompact S := isCompact_Icc.inter_right
    ((isClosed_le continuous_const c.fst).inter (isClosed_eq c.snd continuous_const))
  have uS : u ∈ S := ⟨⟨hu.1,le_rfl⟩,by rw [hit]; exact xpos.le,by rw [hit]⟩
  obtain ⟨t,ht,first⟩ := cS.exists_isLeast ⟨u,uS⟩
  have ht' : t ∈ Icc (0:ℝ) (2*T) := ⟨ht.1.1,ht.1.2.trans hu.2⟩
  have near := hz.trans_le (min_le_right ..)
  have dk := gr z k hk (near.trans_le (min_le_left ..)) t ht'
  have place : Φ t z ∈ U := by
    apply tube (Metric.mem_thickening_iff.mpr ⟨Φ t k,?_,dk.trans_lt ((lt_div_iff₀ hA).mp
      (near.trans_le (min_le_right ..)))⟩)
    obtain ⟨a,rfl⟩ := hk'
    exact ⟨t+a,(eqn ▸ Φ.map_add t a (r,0) : B.trajectory μ r (t+a) = Φ t (Φ a (r,0)))⟩
  have good := (place.resolve_left (not_not.mpr ht.2.2)).resolve_left (not_lt.mpr ht.2.1)
  refine ⟨t,ht',(Φ t z).1,good.1,good.2,Prod.ext rfl ht.2.2,?_⟩
  intro v hv s hs h
  exact hv.2.not_ge (first (show v ∈ S from ⟨⟨hv.1,hv.2.le.trans ht.1.2⟩,
    by rw [h]; exact hs.le,by rw [h]⟩))

/-- The return-map branch of a complete smooth planar flow, with stability
and attraction in continuous time on the supercritical side and instability
on the subcritical side. -/
theorem branch_orbital_stability {F : ℝ → Plane → Plane} (M : FlowAssumptions F) :
    ∃ B : HopfBranch F M.toPlanarJet,
      (∀ μ r t, B.trajectory μ r t = M.flow μ t (r,0)) ∧
      ContinuousAt B.time (0,-M.toPlanarJet.a/M.d) ∧
      B.time (0,-M.toPlanarJet.a/M.d) = 2*Real.pi/M.w ∧
      ∀ᶠ r in 𝓝[>] (0:ℝ), let μ := r^2*B.q r
        let K := range (B.trajectory μ r)
        FirstSectionHit (M.flow μ) K r (B.time (r,B.q r)) ∧
        (M.toPlanarJet.a < 0 → OrbitallyStable (M.flow μ) K ∧ OrbitallyAttracting (M.flow μ) K) ∧
        (0 < M.toPlanarJet.a → ¬ OrbitallyStable (M.flow μ) K) := by
  obtain ⟨q,T,P,q₀,cq,t₀,cT,tlim,hit,cycle,mult,contract,expand⟩ := planar_hopf M
  let ν := -M.toPlanarJet.a/M.d
  let T₀ := 2*Real.pi/M.w
  have pos : 0 < T₀ := div_pos (by positivity) M.positive_frequency
  have limT : Tendsto T (𝓝 (0,ν)) (𝓝 T₀) := by simpa only [t₀,ν,T₀] using cT.continuousAt.tendsto
  have bounds := (limT.eventually_const_lt (show T₀/2 < T₀ by linarith)).and
    (limT.eventually_lt_const (show T₀ < 2*T₀ by linarith))
  let γ (μ r t : ℝ) := M.flow μ t (r,0)
  let B : HopfBranch F M.toPlanarJet :=
    ⟨q,T,P,γ,q₀,cq,fun _ _ => Flow.map_zero_apply ..,tlim,by
      filter_upwards [bounds,hit] with p hp hh
      exact fun hr => ⟨(half_pos pos).trans hp.1,fun t _ => M.ode _ _ _,hh hr.ne'⟩,
      cycle,mult,contract,expand⟩
  refine ⟨B,fun _ _ _ => rfl,cT.continuousAt,t₀,?_⟩
  have limq : Tendsto (fun r : ℝ => (r,q r)) (𝓝 0) (𝓝 (0,ν)) :=
    tendsto_id.prodMk_nhds (by simpa only [q₀,ν] using cq.continuousAt.tendsto)
  have localHit := limq.eventually (eventually_eventually_nhds.mpr (hit.and bounds))
  have contracting := (branch_return_stability B).1
  have expanding := (branch_return_stability B).2
  have localData : ∀ᶠ r in 𝓝[>] (0:ℝ), let μ := r^2*q r
      ∀ᶠ x in 𝓝 r, T (x,μ/x^2) ∈ Icc (T₀/2) (2*T₀) ∧
        M.flow μ (T (x,μ/x^2)) (x,0) = (P μ x,0) := by
    filter_upwards [localHit.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with r H hr
    have nr := (show 0 < r from hr).ne'
    let μ := r^2*q r
    have cp : ContinuousAt (fun x : ℝ => (x,μ/x^2)) r := continuousAt_id.prodMk
      (continuousAt_const.div (continuousAt_id.pow 2) (pow_ne_zero 2 nr))
    have cp' : Tendsto (fun x : ℝ => (x,μ/x^2)) (𝓝 r) (𝓝 (r,q r)) := by
      simpa [μ,mul_div_cancel_left₀ _ (pow_ne_zero 2 nr)] using cp.tendsto
    filter_upwards [cp'.eventually H,continuousAt_id.eventually_ne nr] with x h nx
    change x ≠ 0 at nx
    exact ⟨⟨h.2.1.le,h.2.2.le⟩,by
      have cancel : x^2*(μ/x^2) = μ := by field_simp
      simpa only [cancel] using h.1 nx⟩
  have firstHit := branch_first_section_hit M B (fun _ _ _ => rfl)
  have positive := axis_transverse M cq.continuousAt
  rcases lt_or_gt_of_ne M.nondegenerate with ha | ha
  · filter_upwards [contracting ha,localData,cycle,positive,firstHit] with r H D C V first
    obtain ⟨d,hd,k,hk,H⟩ := H
    let μ := r^2*q r
    have sm : ContDiff ℝ 1 (fun p : Plane × ℝ => M.flow μ p.2 p.1) :=
      (M.flow_smooth.comp (show ContDiff ℝ ∞ (fun p : Plane × ℝ => ((μ,p.2),p.1)) by fun_prop)).of_le (by simp)
    refine ⟨first,fun _ => attracting_periodic_section (M.flow μ) C.2.positive C.2.periodic V.ne' sm
      (fun z t h => ?_) (P μ) _ (half_pos pos) D hd hk H,fun h => (ha.asymm h).elim⟩
    rw [← h]
    exact (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (M.ode μ z t)
  · filter_upwards [expanding ha,expand ha,localData,cycle,positive,firstHit] with r H m D C V first
    obtain ⟨d,hd,H⟩ := H
    let μ := r^2*q r
    refine ⟨first,fun h => (ha.asymm h).elim,fun _ => repelling_periodic_section (M.flow μ) C.2.positive
      C.2.periodic V.ne' (fun z t h => ?_) (P μ) _ (differentiableAt_of_deriv_ne_zero
        ((lt_trans zero_lt_one m).ne')).continuousAt C.1 (D.mono fun _ h => ⟨(half_pos pos).le.trans h.1.1,h.2⟩) hd H⟩
    rw [← h]
    exact (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (M.ode μ z t)

private theorem smooth_trajectory_unique (f : Plane → Plane) (cf : ContDiff ℝ 1 f)
    (p q : ℝ → Plane) (cp : Continuous p) (cq : Continuous q) {T : ℝ} (hT : 0 ≤ T)
    (dp : ∀ t ∈ Icc 0 T, HasDerivAt p (f (p t)) t)
    (dq : ∀ t ∈ Icc 0 T, HasDerivAt q (f (q t)) t) (init : p 0 = q 0) : p T = q T := by
  let S := p '' Icc 0 T ∪ q '' Icc 0 T
  have comp : IsCompact S := (isCompact_Icc.image cp).union (isCompact_Icc.image cq)
  obtain ⟨L,lip⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact comp
    (fun x (_ : x ∈ S) => by
      obtain ⟨C,U,hU,H⟩ := cf.locallyLipschitz x
      exact ⟨C,U,mem_nhdsWithin_of_mem_nhds hU,H⟩)
  exact ODE_solution_unique_of_mem_Icc_right (v := fun _ => f) (s := fun _ => S)
    (fun _ _ => lip) cp.continuousOn (fun s hs => (dp s (Ico_subset_Icc_self hs)).hasDerivWithinAt)
    (fun s hs => Or.inl ⟨s,Ico_subset_Icc_self hs,rfl⟩) cq.continuousOn
    (fun s hs => (dq s (Ico_subset_Icc_self hs)).hasDerivWithinAt)
    (fun s hs => Or.inr ⟨s,Ico_subset_Icc_self hs,rfl⟩) init ⟨hT,le_rfl⟩

private theorem stable_local_transfer (Φ Ψ : Flow ℝ Plane) (K U : Set Plane)
    (comp : IsCompact K) (op : IsOpen U) (sub : K ⊆ U)
    (agree : ∀ z t, 0 ≤ t → (∀ s ∈ Icc 0 t, Φ s z ∈ U) → Φ t z = Ψ t z)
    (S : OrbitallyStable Φ K) :
    OrbitallyStable Ψ K ∧ (OrbitallyAttracting Φ K → OrbitallyAttracting Ψ K) := by
  obtain ⟨η,hη,tube⟩ := comp.exists_thickening_subset_open op sub
  obtain ⟨δ,hδ,stay⟩ := S η hη
  have same {z k} (hk : k ∈ K) (hz : dist z k < δ) (t : ℝ) (ht : 0 ≤ t) : Φ t z = Ψ t z :=
    agree z t ht fun s hs => tube (Metric.mem_thickening_iff.mpr (stay z k hk hz s hs.1))
  constructor
  · intro ε hε
    obtain ⟨v,hv,H⟩ := S ε hε
    exact ⟨min v δ,lt_min hv hδ,fun z k hk hz t ht => by
      rw [← same hk (hz.trans_le (min_le_right ..)) t ht]; exact H z k hk (hz.trans_le (min_le_left ..)) t ht⟩
  · rintro ⟨v,hv,H⟩
    refine ⟨min v δ,lt_min hv hδ,fun z k hk hz ε hε => ?_⟩
    filter_upwards [H z k hk (hz.trans_le (min_le_left ..)) ε hε,eventually_ge_atTop (0:ℝ)] with t h ht
    rwa [← same hk (hz.trans_le (min_le_right ..)) t ht]

/-- A smooth local Hopf family admits a complete cutoff flow. Its branch
solves the original equation inside the cutoff ball. Any complete flow of
the original equation has the same orbital stability on that branch. -/
theorem local_branch_orbital_stability {F : ℝ → Plane → Plane} (M : ModelAssumptions F) :
    ∃ (B : HopfBranch F M.toPlanarJet) (Φ : ℝ → Flow ℝ Plane),
      (∀ μ z t, ‖(μ,Φ μ t z)‖ < 1 → HasDerivAt (Φ μ · z) (F μ (Φ μ t z)) t) ∧
      (∀ᶠ r in 𝓝[>] (0:ℝ), let μ := r^2*B.q r
        let K := range (B.trajectory μ r)
        (∀ t, B.trajectory μ r t = Φ μ t (r,0) ∧ ‖(μ,B.trajectory μ r t)‖ < 1) ∧
        FirstSectionHit (Φ μ) K r (B.time (r,B.q r)) ∧
        (M.toPlanarJet.a < 0 → OrbitallyStable (Φ μ) K ∧ OrbitallyAttracting (Φ μ) K) ∧
        (0 < M.toPlanarJet.a → ¬ OrbitallyStable (Φ μ) K)) ∧
      ∀ᶠ r in 𝓝[>] (0:ℝ),
      let μ := r^2*B.q r
      let K := range (B.trajectory μ r)
      ∀ Ψ : Flow ℝ Plane, (∀ z t, HasDerivAt (Ψ · z) (F μ (Ψ t z)) t) →
        (M.toPlanarJet.a < 0 → OrbitallyStable Ψ K ∧ OrbitallyAttracting Ψ K) ∧
        (0 < M.toPlanarJet.a → ¬ OrbitallyStable Ψ K) := by
  obtain ⟨G,N,equal,agree⟩ := cutoff_model M
  rw [← equal]
  obtain ⟨B,flow,ct,t₀,stable⟩ := branch_orbital_stability N
  let ν := -N.toPlanarJet.a/N.d
  let T₀ := 2*Real.pi/N.w
  have limT : Tendsto B.time (𝓝 (0,ν)) (𝓝 T₀) := by simpa only [t₀,ν,T₀] using ct.tendsto
  have input : Tendsto (fun p : Plane => (p.1^2*p.2,(p.1,(0:ℝ)))) (𝓝 (0,ν)) (𝓝 (0:ℝ × Plane)) := by
    have hc : Continuous (fun p : Plane => (p.1^2*p.2,(p.1,(0:ℝ)))) := by fun_prop
    simpa [Prod.zero_eq_mk] using hc.tendsto (0,ν)
  have window := input.eventually (compact_time_near N (T₀+1))
  have period := limT.eventually_lt_const (by linarith : T₀ < T₀+1)
  have along : ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ t, ‖(r^2*B.q r,B.trajectory (r^2*B.q r) r t)‖ < 1 := by
    have limq : Tendsto (fun r : ℝ => (r,B.q r)) (𝓝 0) (𝓝 (0,ν)) :=
      tendsto_id.prodMk_nhds (by simpa only [B.parameter,ν] using B.regular.continuousAt.tendsto)
    filter_upwards [B.cycle,(limq.eventually (window.and period)).filter_mono nhdsWithin_le_nhds] with r hc h
    intro t
    have hm := toIcoMod_mem_Ico' hc.2.positive t
    have eqn := hc.2.periodic.sub_zsmul_eq (x := t) (toIcoDiv hc.2.positive 0 t)
    rw [← eqn,flow]
    exact h.1 _ ⟨hm.1,hm.2.le.trans h.2.le⟩
  let B' : HopfBranch F N.toPlanarJet :=
    { B with
      section_hit := by
        filter_upwards [B.section_hit,window,period] with p H W T
        intro hp
        obtain ⟨pos,sol,hit⟩ := H hp
        refine ⟨pos,fun t ht => ?_,hit⟩
        have atT := W t ⟨ht.1,ht.2.trans T.le⟩
        rw [← flow] at atT
        rw [← agree _ atT]; exact sol t ht
      cycle := by
        filter_upwards [B.cycle,along] with r hc inside
        exact ⟨hc.1,fun t => by rw [← agree _ (inside t)]; exact hc.2.trajectory t,
          hc.2.positive,hc.2.periodic,hc.2.nonconstant⟩ }
  refine ⟨B',N.flow,fun μ z t inside => ?_,?_,?_⟩
  · rw [← agree _ inside]; exact N.ode μ z t
  · filter_upwards [along,stable] with r inside H
    exact ⟨fun t => ⟨flow _ _ t,inside t⟩,H⟩
  filter_upwards [B.cycle,along,stable] with r hc inside H
  let μ := r^2*B.q r
  let K := range (B.trajectory μ r)
  let U := {z : Plane | ‖(μ,z)‖ < 1}
  have comp : IsCompact K := periodic_range_compact
    (continuous_iff_continuousAt.mpr fun t => (hc.2.trajectory t).continuousAt) hc.2.positive hc.2.periodic
  have op : IsOpen U := isOpen_lt (continuous_const.prodMk continuous_id).norm continuous_const
  have sub : K ⊆ U := by rintro _ ⟨t,rfl⟩; exact inside t
  dsimp only
  intro Ψ ode
  let Φ := N.flow μ
  have cΦ (z : Plane) : Continuous (Φ · z) := Φ.cont'.comp (continuous_id.prodMk continuous_const)
  have cΨ (z : Plane) : Continuous (Ψ · z) := Ψ.cont'.comp (continuous_id.prodMk continuous_const)
  have cF : ContDiff ℝ 1 (F μ) := (M.smooth.comp (contDiff_const.prodMk contDiff_id)).of_le (by simp)
  have cG : ContDiff ℝ 1 (G μ) := (N.smooth.comp (contDiff_const.prodMk contDiff_id)).of_le (by simp)
  constructor
  · intro ha
    obtain ⟨S,A⟩ := H.2.1 ha
    have tr := stable_local_transfer Φ Ψ K U comp op sub (fun z t ht near =>
      smooth_trajectory_unique _ cF _ _ (cΦ z) (cΨ z) ht (fun s hs => by
        rw [← agree _ (near s hs)]; exact N.ode _ _ _) (fun s _ => ode z s)
        ((Φ.map_zero_apply z).trans (Ψ.map_zero_apply z).symm)) S
    exact ⟨tr.1,tr.2 A⟩
  · intro ha S
    apply H.2.2 ha
    exact (stable_local_transfer Ψ Φ K U comp op sub (fun z t ht near =>
      smooth_trajectory_unique _ cG _ _ (cΨ z) (cΦ z) ht (fun s hs => by
        rw [agree _ (near s hs)]; exact ode z s) (fun s _ => N.ode μ z s)
        ((Ψ.map_zero_apply z).trans (Φ.map_zero_apply z).symm)) S).1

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
  uniformContinuous_invFun := uniformContinuous_snd.comp (C.toContinuousLinearMap.lipschitzWith.uniformContinuous.comp uniformContinuous_subtype_val)

/-- The phase point in the full parameter fiber above a planar point. -/
def fiberGraphPoint (C : X ≃L[ℝ] (ℝ × Plane)) (h : X → Y) (μ : ℝ) (z : Plane) :
    {p : X × Y // (C p.1).1 = μ} :=
  ⟨(C.symm (μ,z),h (C.symm (μ,z))),by simp⟩

omit [CompleteSpace X] [CompleteSpace Y] in
private theorem graph_branch_stability [FiniteDimensional ℝ X]
    (M : CenterManifold.ModelAssumptions X Y) (rates : RateAssumptions M) (C : X ≃L[ℝ] (ℝ × Plane))
    (frozen : ∀ t z, (C (M.flow t z).1).1 = (C z.1).1)
    {F : ℝ → Plane → Plane} (N : HopfBifurcation.ModelAssumptions F)
    (h : X →ᵇ Y) (g : CenterGraph M h) (hl : LipschitzWith 1 h)
    (reduced : ∀ x, C (velocity M (x,h x)).1 = (0,F (C x).1 (C x).2)) :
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
    cont' := e.symm.continuous.comp (R.cont'.comp (continuous_fst.prodMk (e.continuous.comp continuous_snd)))
    map_zero' x := by rw [R.map_zero_apply,e.symm_apply_apply]
    map_add' a b x := by rw [R.map_add,e.apply_symm_apply] }
  have law (t : ℝ) (x : Plane) : R t (e x) = e (Ψ t x) := (e.apply_symm_apply _).symm
  have ode (z : Plane) (t : ℝ) : HasDerivAt (Ψ · z) (F μ (Ψ t z)) t := by
    let x := (e z).val
    let y := reducedFlow M g t x
    have d := (ContinuousLinearMap.snd ℝ ℝ Plane ∘L C.toContinuousLinearMap).hasFDerivAt.comp_hasDerivAt t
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
      simp only [p,ContinuousLinearEquiv.symm_apply_apply,ContinuousLinearEquiv.apply_symm_apply] at v
      exact v.symm ▸ d
    have dl (s : ℝ) : HasDerivAt lift (velocity M (lift s)) s := by
      have dh := (g.regular.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt s (dp s)
      change HasDerivAt _ (fderiv ℝ h (p s) (velocity M (p s,h (p s))).1) s at dh
      rw [g.equation] at dh
      exact (dp s).prodMk dh
    have lip := (M.center.prodMap M.stable).lipschitzWith.add rates.lip
    exact Subtype.ext (congrFun (ODE_solution_unique_univ (s := fun _ => univ) (v := fun _ => velocity M)
      (t₀ := 0) (f := (M.flow · (lift 0))) (g := lift) (fun _ => lip.lipschitzOnWith)
      (fun s => ⟨M.ode _ s,trivial⟩) (fun s => ⟨dl s,trivial⟩) (M.flow.map_zero_apply _)) t)
  · obtain ⟨s,t,ne⟩ := cyc.2.nonconstant
    refine ⟨s,t,fun eqn => ne ?_⟩
    exact (by simpa [γ,curve,fiberGraphPoint] using congrArg (fun p : {z : X × Y // (C z.1).1 = μ} => (C p.val.1).2) eqn)
  · intro ha
    exact ⟨transfer.1.mpr (positive.1 (stable.1 ha).1),transfer.2.mpr (positive.2 (stable.1 ha).2)⟩
  · intro ha S
    exact stable.2 ha (by change OrbitallyStable Ψ K; rw [← pull]; exact inverse (transfer.1.mp S))

/-- The lifted periodic branch of a suspended system, with continuous-time
orbital stability and attraction measured within the conserved parameter fiber. -/
theorem center_manifold_hopf_stability [FiniteDimensional ℝ X]
    (M : CenterManifold.ModelAssumptions X Y) (rates : RateAssumptions M) (C : X ≃L[ℝ] (ℝ × Plane))
    (frozen : ∀ t z, (C (M.flow t z).1).1 = (C z.1).1)
    (reduced : ∀ (h : X →ᵇ Y), CenterGraph M h → LipschitzWith 1 h →
      ∃ F : ℝ → Plane → Plane, Nonempty (HopfBifurcation.ModelAssumptions F) ∧
        ∀ x, C (velocity M (x,h x)).1 = (0,F (C x).1 (C x).2)) :
    ∃ (h : X →ᵇ Y) (_ : CenterGraph M h) (F : ℝ → Plane → Plane)
      (N : HopfBifurcation.ModelAssumptions F) (B : HopfBranch F N.toPlanarJet),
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

/-- Euclidean center coordinates for a frozen parameter and a planar state. -/
abbrev SpatialCenter := WithLp 2 (ℝ × WithLp 2 Plane)

/-- Cartesian coordinates on the suspended center space. -/
def spatialCoordinates : SpatialCenter ≃L[ℝ] (ℝ × Plane) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ (WithLp 2 Plane)).trans
    ((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ))

private abbrev frequency := 2*Real.pi

private def radialGain (p : ℝ × Plane) : ℝ :=
  smoothTransition (2-p.1^2-radiusSq p.2)*(p.1-radiusSq p.2)

private def radialForcing (p : ℝ × Plane) : ℝ × Plane := (0,radialGain p • p.2)

/-- A smooth supercritical velocity with compactly supported radial perturbation. -/
def spatialReduced (a μ : ℝ) (z : Plane) : Plane :=
  rotation frequency z + a • (radialForcing (μ,z)).2

private theorem gain_smooth : ContDiff ℝ ∞ radialGain := by
  unfold radialGain radiusSq
  have c : ContDiff ℝ ∞ smoothTransition := smoothTransition.contDiff
  fun_prop

private theorem forcing_smooth : ContDiff ℝ ∞ radialForcing :=
  contDiff_const.prodMk (gain_smooth.smul contDiff_snd)

private theorem forcing_compact : HasCompactSupport radialForcing := by
  apply HasCompactSupport.intro (isCompact_Icc (a := ((-2:ℝ),((-2,-2):Plane))) (b := ((2:ℝ),((2,2):Plane))))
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
  (0 : ℝ →L[ℝ] ℝ).prodMap (rotationMap frequency)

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
  all_goals ext <;> simp [turn,planarRotation,angular,rotationMap,comp_def] <;> ring

private theorem turn_forcing (t : ℝ) (p : ℝ × Plane) :
    turn t (radialForcing p) = radialForcing (turn t p) := by
  have hr : radiusSq (planarRotation t p.2) = radiusSq p.2 := by
    simp [radiusSq,planarRotation]
    linear_combination (p.2.1^2+p.2.2^2)*(Real.sin_sq_add_cos_sq (frequency*t))
  have hg : radialGain (turn t p) = radialGain p := by
    change smoothTransition (2-p.1^2-radiusSq (planarRotation t p.2))*(p.1-radiusSq (planarRotation t p.2)) = radialGain p
    rw [hr]; rfl
  exact Prod.ext rfl (by change planarRotation t (radialGain p • p.2) = radialGain (turn t p) • planarRotation t p.2
                         rw [hg,map_smul])

private theorem spatial_center_flow (a : ℝ) :
    ∃ Φ : Flow ℝ (ℝ × Plane), ContDiff ℝ ∞ Φ.toFun.uncurry ∧
      ∀ p t, HasDerivAt (Φ · p) (angular (Φ t p)+a • radialForcing (Φ t p)) t := by
  have cs : ContDiff ℝ ∞ (fun p => a • radialForcing p) := forcing_smooth.const_smul a
  have supp : HasCompactSupport (fun p => a • radialForcing p) :=
    forcing_compact.comp_left (g := (a • ·)) (smul_zero a)
  obtain ⟨Q,cQ,ode⟩ := compact_field_flow (fun p => a • radialForcing p)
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
      (f := fun u => φ (u+t) p) (g := (φ · (φ t p))) (fun _ => (angular.lipschitzWith.add lip).lipschitzOnWith)
      (fun u => ⟨by simpa [comp_def] using (der p (u+t)).scomp u ((hasDerivAt_id u).add_const t),trivial⟩)
      (fun u => ⟨der _ u,trivial⟩) (by simp [init])
    exact congrFun eqn s
  exact ⟨⟨φ,sm.continuous,law,init⟩,sm,der⟩


private theorem spatial_reduced_model {a : ℝ} (ha : 0 < a) :
    ∃ N : HopfBifurcation.ModelAssumptions (spatialReduced a), N.toPlanarJet.a = -a := by
  let M := radialFamily_model a (-a) 0 frequency 0 ha.ne' (neg_ne_zero.mpr ha.ne') (by dsimp [frequency]; positivity)
  have eqn : ∀ᶠ p : ℝ × Plane in 𝓝 0, spatialReduced a p.1 p.2 = radialFamily a (-a) 0 frequency 0 p.1 p.2 := by
    have c : Continuous (fun p : ℝ × Plane => p.1^2+radiusSq p.2) := by unfold radiusSq; fun_prop
    filter_upwards [c.continuousAt.eventually_lt continuousAt_const
      (show (0:ℝ × Plane).1^2+radiusSq (0:Plane) < 1 by norm_num [radiusSq])] with p hp
    have h : 1 ≤ 2-p.1^2-radiusSq p.2 := by linarith
    ext <;> simp [spatialReduced,radialForcing,radialGain,smoothTransition.one_of_one_le h,radialFamily,rotation] <;> ring
  refine ⟨{ M with
    smooth := ?_
    equilibrium := ?_
    jet := ?_ },?_⟩
  · change ContDiff ℝ ∞ (fun p : ℝ × Plane => rotation frequency p.2 + a • (radialForcing p).2)
    have c : ContDiff ℝ ∞ (fun p : ℝ × Plane => rotation frequency p.2) := by unfold rotation; fun_prop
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

set_option maxHeartbeats 1600000 in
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
  obtain ⟨L,lip⟩ := ContDiff.lipschitzWith_of_hasCompactSupport forcing_compact forcing_smooth (by simp)
  let K := ‖J‖₊*(L*‖P‖₊)
  let v (x : SpatialCenter × ℝ) := J (radialForcing (P x))
  have lipv : LipschitzWith K v := J.lipschitzWith.comp (lip.comp P.lipschitzWith)
  obtain ⟨B,bound⟩ := forcing_compact.exists_bound_of_continuous forcing_smooth.continuous
  let V : (SpatialCenter × ℝ) →ᵇ (SpatialCenter × ℝ) := BoundedContinuousFunction.ofNormedAddCommGroup
    v lipv.continuous (‖J‖*B) (fun x => (J.le_opNorm _).trans (mul_le_mul_of_nonneg_left (bound _) (norm_nonneg _)))
  have base_zero : radialForcing 0 = 0 := by change ((0:ℝ),radialGain 0 • (0:Plane)) = 0; rw [smul_zero]; rfl
  have V₀ : V 0 = 0 := by change J (radialForcing (P 0)) = 0; rw [map_zero,base_zero,map_zero]
  have dV : HasFDerivAt V (0 : (SpatialCenter × ℝ) →L[ℝ] (SpatialCenter × ℝ)) 0 := by
    have flat : HasFDerivAt radialForcing (0 : (ℝ × Plane) →L[ℝ] (ℝ × Plane)) (P 0) := by rw [map_zero]; exact forcing_flat
    have h := J.hasFDerivAt.comp 0 (flat.comp 0 P.hasFDerivAt)
    change HasFDerivAt V _ 0 at h
    simpa only [ContinuousLinearMap.zero_comp,ContinuousLinearMap.comp_zero] using h
  let b := ‖A.prodMap S‖+1
  let size (a : ℝ) := (Real.exp b-1)/b * (a*K * Real.exp (‖A.prodMap S‖+a*K))
  have csize : Continuous size := by dsimp [size]; fun_prop
  have small := csize.continuousAt.eventually_lt continuousAt_const (show size 0 < 1/4 by simp [size])
  have rate : ∀ᶠ a : ℝ in 𝓝 0, 4*(a*K) < 1 := (show Continuous (fun a : ℝ => 4*(a*K)) by fun_prop).continuousAt.eventually_lt
    continuousAt_const (by norm_num)
  filter_upwards [small.filter_mono nhdsWithin_le_nhds,rate.filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with a sz rt ha
  have ha' : 0 < a := ha
  let L' : ℝ≥0 := ⟨a*K,mul_nonneg ha'.le K.2⟩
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
    have same := ODE_solution_unique_univ (s := fun _ => univ) (v := fun _ x => angular x+a • radialForcing x)
      (t₀ := 0) (f := (Q · 0)) (g := fun _ => 0) (fun _ => lipQ.lipschitzOnWith)
      (fun s => ⟨ode _ s,trivial⟩) (fun s => ⟨by simpa only [map_zero,base_zero,smul_zero,add_zero] using hasDerivAt_const s (0:ℝ × Plane),trivial⟩)
      (Q.map_zero_apply _)
    exact congrFun same t
  let Φ : Flow ℝ (SpatialCenter × ℝ) := {
    toFun t p := (C.symm (Q t (C p.1)),Real.exp (-t)*p.2)
    cont' := (C.symm.continuous.comp (Q.cont'.comp (continuous_fst.prodMk
      (C.continuous.comp (continuous_fst.comp continuous_snd))))).prodMk (by fun_prop)
    map_zero' p := by simp
    map_add' s t p := by simp [Flow.map_add,Real.exp_add]; ring }
  let N : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (Real.exp 1) (Real.exp_pos _).ne')
  let back (t : ℝ) := (C.symm.toContinuousLinearMap ∘L turn (-t) ∘L C.toContinuousLinearMap).prodMap (Real.exp t • I)
  let o : ODEAssumptions SpatialCenter ℝ := {
    flow := Φ
    fixed := by intro t; change (C.symm (Q t (C 0)),Real.exp (-t)*0) = 0; rw [map_zero,fixQ,map_zero,mul_zero]; rfl
    smooth := by
      change ContDiff ℝ 1 (fun p : SpatialCenter × ℝ => (C.symm (Q (-1) (C p.1)),Real.exp (-(-1))*p.2))
      exact (C.symm.contDiff.comp ((cQ.comp (contDiff_const.prodMk (C.contDiff.comp contDiff_fst))).of_le
        (by simp))).prodMk (by fun_prop)
    center := A
    stable := S
    forcing := V'
    forcing_zero := by change a • V 0 = 0; rw [V₀,smul_zero]
    forcing_flat := by
      have H := dV.const_smul a
      change HasFDerivAt V' _ 0 at H
      simpa only [smul_zero] using H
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
      have bd := mul_le_mul_of_nonneg_right (Real.one_le_exp (mul_nonneg hε.le (Nat.cast_nonneg n))) (norm_nonneg x)
      simpa using And.intro bd bd }
  have reduced (p : SpatialCenter × ℝ) : C (velocity o.model p).1 = (0,spatialReduced a (C p.1).1 (C p.1).2) := by
    change C (C.symm (angular (C p.1)) + a • C.symm (radialForcing (C p.1))) = _
    rw [map_add,map_smul,C.apply_symm_apply,C.apply_symm_apply]
    apply Prod.ext
    · simp [angular,radialForcing]
    · rfl
  have normal (p : SpatialCenter × ℝ) : (velocity o.model p).2 = -p.2 := by
    change -p.2+a*(0:ℝ) = _; ring
  refine ⟨o,⟨{ α := 1, L := L', lip := lip', small := rt, dissipative := ?_, neutral := ?_ }⟩,?_,reduced,normal,fun _ _ => rfl⟩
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
    have eqn := is_const_of_deriv_eq_zero (fun s => (frozen s).differentiableAt) (fun s => (frozen s).deriv) t 0
    change (C (C.symm (Q t (C p.1)))).1 = _
    simpa using eqn

/-- A three-dimensional family with a supercritical attracting periodic orbit
in each sufficiently small positive-radius branch fiber. The stable coordinate
of every point on the selected center graph is zero. -/
theorem spatial_suspension_attracting :
    ∀ᶠ a in 𝓝[>] (0:ℝ), ∃ (o : ODEAssumptions SpatialCenter ℝ)
      (_ : RateAssumptions o.model) (N : HopfBifurcation.ModelAssumptions (spatialReduced a))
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
  obtain ⟨N,coeff⟩ := spatial_reduced_model (show 0 < a from ha)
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

theorem flowAssumptions_nonempty : ∃ F, Nonempty (FlowAssumptions F) := by
  obtain ⟨F, N, _⟩ := cutoff_model
    (radialFamily_model 1 (-1) 1 1 0 one_ne_zero (by norm_num) zero_lt_one)
  exact ⟨F, ⟨N⟩⟩

end FormalChem.Dynamics.HopfBifurcation
