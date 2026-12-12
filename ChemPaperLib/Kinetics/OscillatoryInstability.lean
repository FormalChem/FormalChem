import ChemPaperLib.Kinetics.Autocatalysis
import ChemPaperLib.Dynamics.Brusselator
import ChemPaperLib.Dynamics.PoincareBendixson
import ChemPaperLib.Dynamics.LogisticGrowth
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Oscillatory instability of the homogeneous Brusselator

## ModelAssumptions

The step 2X + Y → 3X contributes x²y to X and −x²y to Y.
The feeds and rate constants are positive and constant. Both species share a
well-mixed compartment. The steady-state Jacobian has trace zero at
`B = 1 + A²`. The squared sum `(1 + A)²` is the upper boundary of the
complex-eigenvalue interval. The diffusion-mode expression
`(1 + A √(Dₓ/Dᵧ))²` has this squared-sum form at equal diffusivities, where diffusion shifts both eigenvalues
to the left and cannot destabilize a stable homogeneous state.

In the real rotation coordinates used below the first Lyapunov coefficient is
the cubic radial coefficient in the original dimensionless time. The exact
square-root radius and global radial attraction refer to the cubic normal form.
The true mass-action system has a periodic orbit above onset, obtained from
a fixed point of its two-crossing return map. Near onset the full kinetic
orbit has a transverse multiplier in (0,1). In the fixed linear rotation
coordinates its radius divided by √(B − Bc) lies uniformly in every open
bracket about 1/√(−2ℓ₁) for sufficiently small positive excess.
-/

noncomputable section

namespace ChemPaperLib.Kinetics.OscillatoryInstability

open ChemPaperLib.Dynamics Brusselator Set Filter Topology
open scoped NNReal

abbrev ModelAssumptions := Brusselator.ModelAssumptions

/-- The positive steady state is the unique zero, and its concentration
Jacobian is the derivative of the original polynomial field. -/
theorem positive_equilibrium_jacobian (m : ModelAssumptions) :
    (∀ z, field m.A m.B z = 0 ↔ z = steadyState m.A m.B) ∧
    (∀ i, 0 < steadyState m.A m.B i) ∧
    HasFDerivAt (field m.A m.B) (jacobian m.A m.B).mulVecLin.toContinuousLinearMap
      (steadyState m.A m.B) :=
  ⟨steadyState_iff m.A_pos m.B, steadyState_pos m.A_pos m.B_pos, field_hasFDerivAt m.A_pos m.B⟩

/-- Dimensional mass-action field in concentration and laboratory time. -/
def dimensional (k₁ k₂ k₃ k₄ A B x y : ℝ) : ℝ × ℝ :=
  (k₁*A - (k₂*B + k₄)*x + k₃*x^2*y, k₂*B*x - k₃*x^2*y)

theorem dimensional_equilibrium {k₁ k₂ k₃ k₄ A B : ℝ}
    (h₁ : 0 < k₁) (h₂ : 0 < k₂) (h₃ : 0 < k₃) (h₄ : 0 < k₄)
    (hA : 0 < A) (hB : 0 < B) (x y : ℝ) :
    (dimensional k₁ k₂ k₃ k₄ A B x y = 0 ↔
      x = k₁ / k₄ * A ∧ y = k₂*k₄*B / (k₁*k₃*A)) ∧
    0 < k₁ / k₄ * A ∧ 0 < k₂*k₄*B / (k₁*k₃*A) := by
  refine ⟨⟨fun h => ?_, ?_⟩, by positivity, by positivity⟩
  · obtain ⟨f,g⟩ := Prod.mk.inj h
    change k₁*A - (k₂*B+k₄)*x + k₃*x^2*y = 0 at f
    change k₂*B*x - k₃*x^2*y = 0 at g
    have hx : x = k₁ / k₄ * A := by field_simp; linarith
    refine ⟨hx, ?_⟩
    rw [hx] at g
    field_simp at g ⊢
    simpa [h₁.ne', hA.ne', sub_eq_zero, eq_comm] using g
  · rintro ⟨rfl,rfl⟩
    apply Prod.ext <;> dsimp [dimensional] <;> field_simp <;> ring

/-- Scale both concentrations by s and time by k₄. The unique positive
concentration multiplier is the square root of k₃/k₄. -/
theorem nondimensionalization {k₄ k₃ : ℝ} (h₄ : 0 < k₄) (h₃ : 0 < k₃)
    (k₁ k₂ A B x y : ℝ) :
    let s := Real.sqrt (k₃ / k₄)
    let v := dimensional k₁ k₂ k₃ k₄ A B x y
    0 < s ∧ field (s*k₁*A/k₄) (k₂*B/k₄) ![s*x,s*y] = ![s*v.1/k₄,s*v.2/k₄] := by
  dsimp only
  let s := Real.sqrt (k₃/k₄)
  have hs : s^2*k₄ = k₃ := (eq_div_iff h₄.ne').mp (Real.sq_sqrt (div_pos h₃ h₄).le)
  refine ⟨Real.sqrt_pos.mpr (div_pos h₃ h₄), ?_⟩
  ext i
  fin_cases i <;> simp [field, dimensional] <;> field_simp <;>
    first | linear_combination x^2*y*hs | linear_combination -x^2*y*hs

theorem dimensional_threshold {k₂ k₃ k₄ : ℝ} (h₂ : 0 < k₂) (h₃ : 0 < k₃)
    (h₄ : 0 < k₄) (k₁ A B : ℝ) :
    k₂*B/k₄ - (1 + (Real.sqrt (k₃/k₄)*k₁*A/k₄)^2) =
      (k₂/k₄)*(B - (k₄/k₂ + k₃*k₁^2/(k₂*k₄^2)*A^2)) := by
  simp only [div_pow, mul_pow, Real.sq_sqrt (div_pos h₃ h₄).le]
  field_simp

/-- Along a line of constant total concentration the first component is
exactly the autocatalytic cubic feed curve, including its two fold slopes. -/
theorem autocatalytic_slice (m : Autocatalysis.ModelAssumptions) (A x : ℝ) :
    HasDerivAt (fun z => field A (m.loss - 1) ![z, m.gain - z] 0)
      (-(3*(x - Autocatalysis.lowerFold m)*(x - Autocatalysis.upperFold m))) x := by
  convert Autocatalysis.field_hasDerivAt m A x using 1
  ext z
  simp [field, Autocatalysis.field, Autocatalysis.feed]
  ring

theorem homogeneous_threshold {A : ℝ} (hA : 0 < A) (B : ℝ) :
    (jacobian A B).trace = B - (1 + A^2) ∧ (jacobian A B).det = A^2 ∧
    0 < (jacobian A B).det ∧ 1 + A^2 < (1 + A)^2 ∧
    (LocallyAsymptoticallyStableWithin univ (jacobian A B).mulVec 0 ↔ B < 1 + A^2) ∧
    (1 + A^2 < B → ¬ LinearSystems.LyapunovStable (jacobian A B)) :=
  ⟨jacobian_trace .., jacobian_det .., by rw [jacobian_det]; positivity, by nlinarith,
    linearized_asymptoticallyStable_iff hA B, linearized_unstable hA⟩

theorem critical_spectrum {A : ℝ} (hA : 0 < A) :
    (∀ z : ℂ, Module.End.HasEigenvalue
      (LinearSystems.complexify (jacobian A (1+A^2))).toLin' z ↔
      z = A * Complex.I ∨ z = -(A * Complex.I)) ∧
    HasDerivAt (fun B => (eigenPlus A B).re) (1/2) (1+A^2) ∧
    HasDerivAt (fun B => (eigenMinus A B).re) (1/2) (1+A^2) :=
  ⟨(onset_spectrum hA).2.2, (onset_transversality hA).2⟩

theorem focus_interval {A B : ℝ} (hA : 0 < A)
    (hl : (A-1)^2 < B) (hr : B < (A+1)^2) :
    (B-1-A^2)^2 - 4*A^2 < 0 ∧
    eigenPlus A B = (halfTrace A B : ℂ) + Real.sqrt (-discriminant A B) * Complex.I ∧
    eigenMinus A B = (halfTrace A B : ℂ) - Real.sqrt (-discriminant A B) * Complex.I ∧
    0 < Real.sqrt (-discriminant A B) := by
  have h := (discriminant_neg_iff hA B).2 ⟨hl,hr⟩
  refine ⟨?_, focus_spectrum h⟩
  unfold discriminant halfTrace at h
  linarith

/-- Exact Taylor polynomial in concentration displacements at onset. -/
theorem translated_field {A : ℝ} (hA : 0 < A) (u v : ℝ) :
    let B := 1 + A^2
    let N := B/A*u^2 + 2*A*u*v + u^2*v
    field A B ![A+u,B/A+v] = ![A^2*u+A^2*v+N, -B*u-A^2*v-N] := by
  ext i
  fin_cases i <;> simp [field] <;> field_simp <;> ring

/-- Nonlinear first component in p = u, q = -A(u+v). -/
def correction (A p q : ℝ) : ℝ :=
  (1/A - A)*p^2 - 2*p*q - p^3 - (1/A)*p^2*q

theorem rotation_coordinates {A : ℝ} (hA : 0 < A) (p q : ℝ) :
    let B := 1+A^2
    let w := field A B ![A+p,B/A+(-p-q/A)]
    (w 0, -A*(w 0+w 1)) = (-A*q + correction A p q, A*p) := by
  apply Prod.ext <;> simp [field, correction] <;> field_simp <;> ring

def dx (f : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ := deriv (fun u => f u y) x
def dy (f : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ := deriv (fun v => f x v) y

/-- Real planar cubic radial coefficient for nonlinear components f,g
and linear rotation with angular frequency w, in the original time. -/
def planarCoefficient (w : ℝ) (f g : ℝ → ℝ → ℝ) : ℝ :=
  (dx (dx (dx f)) 0 0 + dx (dy (dy f)) 0 0 +
    dy (dx (dx g)) 0 0 + dy (dy (dy g)) 0 0)/16 +
  (dx (dy f) 0 0 * (dx (dx f) 0 0 + dy (dy f) 0 0) -
   dx (dy g) 0 0 * (dx (dx g) 0 0 + dy (dy g) 0 0) -
   dx (dx f) 0 0 * dx (dx g) 0 0 + dy (dy f) 0 0 * dy (dy g) 0 0)/(16*w)

def firstLyapunov (A : ℝ) : ℝ := planarCoefficient A (correction A) (fun _ _ => 0)

private theorem correction_dx (A : ℝ) : dx (correction A) =
    fun p q => (1/A-A)*2*p - 2*q - 3*p^2 - (1/A)*2*p*q := by
  funext p q
  simp (disch := fun_prop) [dx, correction, deriv_fun_sub, deriv_fun_mul]
  ring

private theorem correction_dxx (A : ℝ) : dx (dx (correction A)) =
    fun p q => (1/A-A)*2 - 6*p - (1/A)*2*q := by
  rw [correction_dx]
  funext p q
  simp (disch := fun_prop) [dx, deriv_fun_sub, deriv_fun_mul]
  ring

private theorem correction_dy (A : ℝ) : dy (correction A) =
    fun p _ => -(2*p) - (1/A)*p^2 := by
  funext p q
  simp (disch := fun_prop) [dy, correction, deriv_fun_sub, deriv_fun_mul]

theorem firstLyapunov_value {A : ℝ} (hA : 0 < A) :
    firstLyapunov A = -(2+A^2)/(8*A^2) := by
  simp only [firstLyapunov, planarCoefficient, correction_dxx, correction_dy]
  simp (disch := fun_prop) [dx, dy, deriv_fun_sub, deriv_fun_mul]
  field_simp
  ring

/-- Conversion from the complex normalization to the real radial coefficient. -/
theorem coefficient_normalization {A : ℝ} (hA : 0 < A) :
    0 < (1+A^2)/(4*A) ∧ firstLyapunov A =
      (1+A^2)/(4*A) * (-(2+A^2)/(2*A*(1+A^2))) := by
  refine ⟨by positivity, ?_⟩
  rw [firstLyapunov_value hA]
  field_simp
  norm_num

theorem supercritical_crossing {A : ℝ} (hA : 0 < A) :
    HasDerivAt (fun B => (eigenPlus A B).re) (1/2) (1+A^2) ∧ firstLyapunov A < 0 := by
  refine ⟨(onset_transversality hA).2.1, ?_⟩
  rw [firstLyapunov_value hA]
  exact div_neg_of_neg_of_pos (neg_neg_of_pos (by positivity)) (by positivity)

/-- Product-plane representation for trajectories and planar limit sets. -/
def velocity (A B : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (field A B ![z.1,z.2] 0, field A B ![z.1,z.2] 1)

theorem velocity_zero_iff {A : ℝ} (hA : 0 < A) (B : ℝ) (z : ℝ × ℝ) :
    velocity A B z = 0 ↔ z = (A,B/A) := by
  have h := steadyState_iff hA B ![z.1,z.2]
  constructor
  · intro hz
    have e := h.mp (show field A B ![z.1,z.2] = 0 by
      ext i; fin_cases i
      exacts [congrArg Prod.fst hz, congrArg Prod.snd hz])
    exact Prod.ext (congrFun e 0) (congrFun e 1)
  · rintro rfl
    have e := h.mpr rfl
    exact Prod.ext (congrFun e 0) (congrFun e 1)

/-- Left, bottom, top, and diagonal faces of a trapping polygon. -/
structure Polygon (A B : ℝ) where
  left : ℝ
  bottom : ℝ
  top : ℝ
  cap : ℝ
  left_pos : 0 < left
  bottom_pos : 0 < bottom
  feed_in : (B+1)*left < A
  bottom_in : cap*bottom < B
  top_in : B < left*top
  cap_in : A + top < cap
  top_pos : 0 < top

def trappingPolygon {A B : ℝ} (P : Polygon A B) : Set (ℝ × ℝ) :=
  {z | P.left ≤ z.1 ∧ P.bottom ≤ z.2 ∧ z.2 ≤ P.top ∧ z.1 + z.2 ≤ P.cap}

def positiveTrap {A B : ℝ} (hA : 0 < A) (hB : 0 < B) : Polygon A B := by
  let l := A/(2*(B+1))
  let H := (B+1)/l
  let D := A+H+1
  have hl : 0 < l := by dsimp [l]; positivity
  have hH : 0 < H := by dsimp [H]; positivity
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨l, B/(2*D), H, D, hl, by positivity, ?_, ?_, ?_, by dsimp [D]; linarith, hH⟩
  · dsimp [l]
    field_simp
    nlinarith
  · rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith [mul_pos hD hB]
  · dsimp [H]
    field_simp
    nlinarith

variable {A B : ℝ}

private theorem closed_polygon (P : Polygon A B) : IsClosed (trappingPolygon P) := by
  exact (isClosed_le continuous_const continuous_fst).inter
    ((isClosed_le continuous_const continuous_snd).inter
    ((isClosed_le continuous_snd continuous_const).inter
    (isClosed_le (continuous_fst.add continuous_snd) continuous_const)))

theorem compact_polygon (P : Polygon A B) : IsCompact (trappingPolygon P) := by
  apply (isCompact_Icc (α := ℝ) (a := P.left) (b := P.cap)).prod isCompact_Icc
    |>.of_isClosed_subset (closed_polygon P)
  intro z ⟨hl,hb,ht,hc⟩
  exact ⟨⟨hl, by linarith [P.bottom_pos]⟩, hb, ht⟩

theorem steadyState_interior (hA : 0 < A) (hB : 0 < B) (P : Polygon A B) :
    (A,B/A) ∈ interior (trappingPolygon P) := by
  have hl : P.left < A := by nlinarith [P.feed_in, mul_pos hB P.left_pos]
  have hD : A < P.cap := by linarith [P.cap_in, P.top_pos]
  have hb : P.bottom < B/A := (lt_div_iff₀ hA).mpr (by
    nlinarith [P.bottom_in, mul_pos (sub_pos.mpr hD) P.bottom_pos])
  have ht : B/A < P.top := (div_lt_iff₀ hA).mpr (by
    nlinarith [P.top_in, mul_pos (sub_pos.mpr hl) P.top_pos])
  apply mem_interior_iff_mem_nhds.mpr
  have ho : IsOpen {z : ℝ × ℝ | P.left < z.1 ∧ P.bottom < z.2 ∧ z.2 < P.top ∧ z.1+z.2 < P.cap} :=
    (isOpen_lt continuous_const continuous_fst).inter ((isOpen_lt continuous_const continuous_snd).inter
    ((isOpen_lt continuous_snd continuous_const).inter (isOpen_lt (continuous_fst.add continuous_snd)
      continuous_const)))
  exact mem_of_superset (ho.mem_nhds (show (A,B/A) ∈ _ from ⟨hl,hb,ht,by dsimp; linarith [P.cap_in]⟩))
    (fun _ ⟨a,b,c,d⟩ => ⟨a.le,b.le,c.le,d.le⟩)

theorem inward_velocity (P : Polygon A B) {z : ℝ × ℝ} (hz : z ∈ trappingPolygon P) :
    let v := velocity A B z
    (z.1 = P.left → 0 < v.1) ∧ (z.2 = P.bottom → 0 < v.2) ∧
    (z.2 = P.top → v.2 < 0) ∧ (z.1+z.2 = P.cap → v.1+v.2 < 0) := by
  obtain ⟨hl,hb,ht,hc⟩ := hz
  have hx := P.left_pos.trans_le hl
  have hy := P.bottom_pos.trans_le hb
  simp only [velocity, field, Matrix.cons_val_zero, Matrix.cons_val_one]
  refine ⟨fun e => ?_, fun e => ?_, fun e => ?_, fun e => ?_⟩
  · rw [e]
    nlinarith [P.feed_in, mul_nonneg (sq_nonneg P.left) hy.le]
  · have h : z.1*P.bottom < B := (mul_le_mul_of_nonneg_right (by linarith : z.1 ≤ P.cap)
      P.bottom_pos.le).trans_lt P.bottom_in
    nlinarith [mul_pos hx (sub_pos.mpr h), e ▸ le_refl z.2]
  · have h := P.top_in.trans_le (mul_le_mul_of_nonneg_right hl P.top_pos.le)
    rw [e]
    nlinarith [mul_pos hx (sub_pos.mpr h)]
  · linarith [P.cap_in]

private theorem stays_above {f : ℝ → ℝ} {v l t : ℝ} (h : HasDerivWithinAt f v (Ioi t) t)
    (hs : l ≤ f t) (hb : l = f t → 0 < v) : ∀ᶠ s in 𝓝[>] t, l ≤ f s := by
  rcases hs.lt_or_eq with hl | he
  · exact (h.continuousWithinAt.tendsto.eventually (Ioi_mem_nhds hl)).mono fun _ hh => le_of_lt hh
  · have lim := (hasDerivWithinAt_iff_tendsto_slope' (by simp : t ∉ Ioi t)).mp h
    filter_upwards [lim.eventually (Ioi_mem_nhds (hb he)), self_mem_nhdsWithin] with s hv (ht : t < s)
    rw [slope_def_field] at hv
    change 0 < (f s - f t)/(s-t) at hv
    have := (div_pos_iff_of_pos_right (sub_pos.mpr ht)).mp hv
    linarith

/-- Every forward solution segment, including one starting at a vertex, stays
inside the compact polygon. -/
private theorem polygon_invariant_along (P : Polygon A B) {z : ℝ → ℝ × ℝ} {T : ℝ}
    (cc : ContinuousOn z (Icc 0 T))
    (hz : ∀ t ∈ Icc 0 T, z t ∈ trappingPolygon P → HasDerivWithinAt z (velocity A B (z t)) (Icc 0 T) t)
    (hi : z 0 ∈ trappingPolygon P) : MapsTo z (Icc 0 T) (trappingPolygon P) := by
  have closed : IsClosed ((z ⁻¹' trappingPolygon P) ∩ Icc 0 T) := by
    rw [inter_comm]
    exact cc.preimage_isClosed_of_isClosed isClosed_Icc (closed_polygon P)
  apply closed.Icc_subset_of_forall_mem_nhdsWithin hi
  rintro t ⟨ht,hs⟩
  have d := (hz t (Ico_subset_Icc_self hs) ht).mono_of_mem_nhdsWithin (Icc_mem_nhdsGT_of_mem hs)
  have dx := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t d
  have dy := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t d
  obtain ⟨hl,hb,hu,hc⟩ := inward_velocity P ht
  obtain ⟨a,b,c,e⟩ := ht
  have l := stays_above dx a (fun eq => hl eq.symm)
  have b' := stays_above dy b (fun eq => hb eq.symm)
  have u := stays_above dy.neg (neg_le_neg c) (fun eq => neg_pos.mpr (hu (by simpa using eq.symm)))
  have cap := stays_above (dx.add dy).neg (neg_le_neg e)
    (fun eq => neg_pos.mpr (hc (neg_injective eq.symm)))
  filter_upwards [l,b',u,cap] with s h₁ h₂ h₃ h₄
  exact ⟨h₁,h₂,neg_le_neg_iff.mp h₃,neg_le_neg_iff.mp h₄⟩

theorem polygon_invariant (P : Polygon A B) {z : ℝ → ℝ × ℝ} {T : ℝ}
    (hz : ∀ t ∈ Icc 0 T, HasDerivWithinAt z (velocity A B (z t)) (Icc 0 T) t)
    (hi : z 0 ∈ trappingPolygon P) : MapsTo z (Icc 0 T) (trappingPolygon P) :=
  polygon_invariant_along P (fun t ht => (hz t ht).continuousWithinAt) (fun t ht _ => hz t ht) hi

/-- Radius dynamics and angular velocity A specify the polar cubic truncation. -/
def radial (A B r : ℝ) : ℝ := r*(halfTrace A B + firstLyapunov A*r^2)

def cycleRadius (A B : ℝ) : ℝ := Real.sqrt ((B-(1+A^2))/(2*(-firstLyapunov A)))

theorem cycleRadius_scaling (hA : 0 < A) (hB : 1+A^2 < B) :
    0 < cycleRadius A B ∧
    cycleRadius A B = (Real.sqrt (2*(-firstLyapunov A)))⁻¹ * Real.sqrt (B-(1+A^2)) ∧
    ∀ r > (0 : ℝ), radial A B r = 0 ↔ r = cycleRadius A B := by
  have hc := neg_pos.mpr (supercritical_crossing hA).2
  have hd := sub_pos.mpr hB
  have hK : 0 < (B-(1+A^2))/(2*(-firstLyapunov A)) := by positivity
  have hs := Real.sq_sqrt hK.le
  have hr := Real.sqrt_pos.mpr hK
  refine ⟨hr, ?_, fun r h => ?_⟩
  · rw [cycleRadius, Real.sqrt_div hd.le, div_eq_inv_mul]
  · simp only [radial, mul_eq_zero, or_iff_right h.ne', halfTrace, cycleRadius]
    have eq := (eq_div_iff (by positivity : 2*(-firstLyapunov A) ≠ 0)).mp hs
    constructor
    · intro e
      have he : (2*(-firstLyapunov A))*r^2 = (2*(-firstLyapunov A))*
          (Real.sqrt ((B-(1+A^2))/(2*(-firstLyapunov A))))^2 := by linear_combination -2*e - eq
      nlinarith [mul_left_cancel₀ (by positivity : 2*(-firstLyapunov A) ≠ 0) he]
    · rintro rfl
      linarith

open LogisticGrowth

/-- The squared radius obeys a logistic equation. -/
def radialSolution (A B r₀ t : ℝ) : ℝ :=
  Real.sqrt (logistic (cycleRadius A B ^ 2) (B-(1+A^2)) (r₀^2) t)

theorem radialSolution_solves (hA : 0 < A) (hB : 1+A^2 < B) {r₀ : ℝ} (hi : 0 < r₀) :
    radialSolution A B r₀ 0 = r₀ ∧ ∀ t ≥ 0,
    HasDerivAt (radialSolution A B r₀) (radial A B (radialSolution A B r₀ t)) t := by
  let R := cycleRadius A B
  let d := B-(1+A^2)
  have hr : 0 < R := (cycleRadius_scaling hA hB).1
  have hd : 0 < d := sub_pos.mpr hB
  have hK := sq_pos_of_pos hr
  have root := ((cycleRadius_scaling hA hB).2.2 R hr).2 rfl
  have rel := (mul_eq_zero.mp root).resolve_left hr.ne'
  change d/2 + firstLyapunov A*R^2 = 0 at rel
  refine ⟨by simp [radialSolution, logistic_zero hK.ne', Real.sqrt_sq hi.le, R] at *, ?_⟩
  intro t ht
  let L := logistic (R^2) d (r₀^2) t
  have hp : 0 < L := logistic_pos hK hd (sq_pos_of_pos hi) ht
  have hh := (logistic_hasDerivAt hK (sq_nonneg r₀) hd ht).sqrt hp.ne'
  apply hh.congr_deriv
  change rhs d (R^2) L / (2*Real.sqrt L) = Real.sqrt L * (d/2 + firstLyapunov A*(Real.sqrt L)^2)
  rw [Real.sq_sqrt hp.le]
  unfold rhs
  field_simp [hr.ne', (Real.sqrt_pos.mpr hp).ne']
  linear_combination -2*L^2*rel - (2*R^2*(d/2 + firstLyapunov A*L)) * (Real.sq_sqrt hp.le)

private theorem radial_smooth (A B : ℝ) : ContDiffOn ℝ 1 (radial A B) univ := by
  unfold radial
  fun_prop

/-- Every positive solution has an exponential error bound, with an initial-data
dependent prefactor and decay exponent B minus its critical value. -/
theorem radial_exponential_attraction (hA : 0 < A) (hB : 1+A^2 < B)
    {r : ℝ → ℝ} (hi : 0 < r 0) (sol : ScalarFlows.SolvesOn (radial A B) r (Ici 0)) :
    ∃ C ≥ (0 : ℝ), ∀ t ≥ 0, |r t - cycleRadius A B| ≤ C*Real.exp (-(B-(1+A^2))*t) := by
  let R := cycleRadius A B
  let d := B-(1+A^2)
  let K := R^2
  let u := (r 0)^2
  have hR : 0 < R := (cycleRadius_scaling hA hB).1
  have hK : 0 < K := sq_pos_of_pos hR
  have hu : 0 < u := sq_pos_of_pos hi
  have hd : 0 < d := sub_pos.mpr hB
  have spec := radialSolution_solves hA hB hi
  have eq := ScalarFlows.trajectories_eqOn_of_meet convex_univ (radial_smooth A B)
    (convex_Ici 0) sol (mapsTo_univ ..)
    (fun t ht => (spec.2 t ht).hasDerivWithinAt) (mapsTo_univ ..) self_mem_Ici spec.1.symm
  let m := min K u
  have hm : 0 < m := lt_min hK hu
  refine ⟨|K*(u-K)|/(m*R), by positivity, fun t ht => ?_⟩
  rw [eq ht]
  let E := Real.exp (d*t)
  let D := K+u*(E-1)
  let L := logistic K d u t
  have he : 1 ≤ E := Real.one_le_exp (mul_nonneg hd.le ht)
  have he' : 0 < E := Real.exp_pos _
  have hD : 0 < D := logistic_denominator_pos hK hd hu ht
  have hp : 0 < L := logistic_pos hK hd hu ht
  have lb : m*E ≤ D := by
    dsimp [D]
    nlinarith [mul_le_mul_of_nonneg_right (min_le_right K u) (sub_nonneg.mpr he), min_le_left K u]
  have identity : (Real.sqrt L - R)*(Real.sqrt L + R)*D = K*(u-K) := by
    have e : L*D = K*u*E := div_mul_cancel₀ _ hD.ne'
    change _ = R^2*(u-R^2)
    dsimp [D,K] at e ⊢
    linear_combination e + (R^2+u*(E-1))*Real.sq_sqrt hp.le
  have ha := congrArg abs identity
  rw [abs_mul, abs_mul, abs_of_pos (add_pos (Real.sqrt_pos.mpr hp) hR), abs_of_pos hD] at ha
  change |Real.sqrt L - R| ≤ _ * Real.exp (-d*t)
  rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ he', le_div_iff₀ (mul_pos hm hR)]
  calc
    _ = |Real.sqrt L-R| *(R*(m*E)) := by ring
    _ ≤ |Real.sqrt L-R| *((Real.sqrt L+R)*D) := by
      gcongr
      exact le_add_of_nonneg_left (Real.sqrt_nonneg L)
    _ = _ := by linarith only [ha]

theorem periodic_radius_unique (hA : 0 < A) (hB : 1+A^2 < B) {r : ℝ → ℝ} {T : ℝ}
    (hi : 0 < r 0) (sol : ∀ t, HasDerivAt r (radial A B (r t)) t)
    (hp : 0 < T) (per : Function.Periodic r T) : ∀ t, r t = cycleRadius A B := by
  have h := ScalarFlows.periodic_trajectory_constant convex_univ (radial_smooth A B)
    sol (fun _ => trivial) hp per
  have he : r = fun _ => r 0 := funext h
  have hz := (sol 0).unique (show HasDerivAt r 0 0 from he.symm ▸ hasDerivAt_const (0 : ℝ) (r 0))
  exact fun t => (h t).trans (((cycleRadius_scaling hA hB).2.2 _ hi).mp hz)

theorem unit_feed_example :
    (jacobian 1 2).trace = 0 ∧ (jacobian 1 2).det = 1 ∧
    eigenPlus 1 2 = Complex.I ∧ HasDerivAt (fun B => (eigenPlus 1 B).re) (1/2) 2 ∧
    firstLyapunov 1 = -(3/8) := by
  refine ⟨by norm_num [jacobian_trace], by norm_num [jacobian_det],
    by norm_num [eigenPlus, rootOffset, halfTrace, discriminant], ?_, ?_⟩
  · convert (onset_transversality (A := 1) zero_lt_one).2.1 using 1; norm_num
  · norm_num [firstLyapunov_value zero_lt_one]

/-- A positive definite quadratic energy in concentration displacement and
total-concentration displacement. -/
def energyForm (A τ u v : ℝ) : ℝ :=
  u^2 + τ*u*v + (A^2+τ^2/2)*v^2

def localEnergy (A B : ℝ) (z : ℝ × ℝ) : ℝ :=
  energyForm A (B-(1+A^2)) (z.1-A) (z.1+z.2-(A+B/A))

private theorem energy_lower (A τ u v : ℝ) :
    u^2/2 + A^2*v^2 ≤ energyForm A τ u v := by
  unfold energyForm
  nlinarith [sq_nonneg (u+τ*v)]

theorem energy_zero_iff (hA : 0 < A) (B : ℝ) (z : ℝ × ℝ) :
    localEnergy A B z = 0 ↔ z = (A,B/A) := by
  constructor
  · intro h
    obtain ⟨x,y⟩ := z
    have lb := energy_lower A (B-(1+A^2)) (x-A) (x+y-(A+B/A))
    change energyForm _ _ _ _ = 0 at h
    rw [h] at lb
    have := mul_nonneg (sq_nonneg A) (sq_nonneg (x+y-(A+B/A)))
    have hx : x = A := by nlinarith [sq_nonneg (x-A)]
    subst x
    simp only [sub_self, zero_pow (by decide : 2 ≠ 0), zero_div, zero_add, add_sub_add_left_eq_sub] at lb
    have := nonpos_of_mul_nonpos_right lb (sq_pos_of_pos hA)
    exact Prod.ext rfl (by dsimp; nlinarith [sq_nonneg (y-B/A)])
  · rintro rfl
    simp [localEnergy, energyForm]

private def damping (A B x : ℝ) := B*x/A - 1 - x^2

/-- Exact velocity in the displacements u=x-A and v=x+y-(A+B/A). -/
theorem displacement_velocity (hA : 0 < A) (B : ℝ) (z : ℝ × ℝ) :
    let w := velocity A B z
    (w.1, w.1+w.2) = (damping A B z.1 * (z.1-A) + z.1^2*(z.1+z.2-(A+B/A)), -(z.1-A)) := by
  apply Prod.ext <;> simp [velocity, field, damping] <;> field_simp <;> ring

def energyRate (A B x u v : ℝ) : ℝ :=
  let τ := B-(1+A^2)
  (2*damping A B x-τ)*u^2 + (2*x^2+τ*damping A B x-2*A^2-τ^2)*u*v + τ*x^2*v^2

private theorem energy_derivative (hA : 0 < A) {z : ℝ → ℝ × ℝ} {t : ℝ} {J : Set ℝ}
    (hd : HasDerivWithinAt z (velocity A B (z t)) J t) :
    HasDerivWithinAt (fun s => localEnergy A B (z s))
      (energyRate A B (z t).1 ((z t).1-A) ((z t).1+(z t).2-(A+B/A))) J t := by
  have fx := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t hd
  have fy := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t hd
  have e := displacement_velocity hA B (z t)
  have e₁ := congrArg Prod.fst e
  have e₂ := congrArg Prod.snd e
  have du := (fx.sub_const A).congr_deriv e₁
  have dv := ((fx.add fy).sub_const (A+B/A)).congr_deriv e₂
  let τ := B-(1+A^2)
  apply (((du.pow 2).add ((du.const_mul τ).mul dv)).add
    ((dv.pow 2).const_mul (A^2+τ^2/2))).congr_deriv
  dsimp [energyRate, τ]
  ring

private theorem quadratic_nonneg {a b d : ℝ} (ha : 0 < a) (h : 0 ≤ 4*a*d-b^2) (u v : ℝ) :
    0 ≤ a*u^2+b*u*v+d*v^2 := by
  apply nonneg_of_mul_nonneg_right (a := 4*a) _ (by positivity)
  linarith only [sq_nonneg (2*a*u+b*v), mul_nonneg h (sq_nonneg v)]

/-- On a small energy sublevel the nonlinear source (sign +1) has exponential
energy growth, and the nonlinear sink (sign -1) has exponential decay. -/
theorem nonlinear_energy_estimate (hA : 0 < A) {σ : ℝ} (hσ : 0 < σ*(B-(1+A^2))) :
    ∃ c > (0 : ℝ), ∃ k > (0 : ℝ), ∀ z : ℝ × ℝ, localEnergy A B z ≤ c →
      k * localEnergy A B z ≤ σ * energyRate A B z.1 (z.1-A) (z.1+z.2-(A+B/A)) := by
  let τ := B-(1+A^2)
  let a := fun p : ℝ × ℝ => σ*(2*damping A B p.1-τ)-p.2
  let b := fun p : ℝ × ℝ => σ*(2*p.1^2+τ*damping A B p.1-2*A^2-τ^2)-p.2*τ
  let d := fun p : ℝ × ℝ => σ*τ*p.1^2-p.2*(A^2+τ^2/2)
  have damp : damping A B A = τ := by dsimp [damping,τ]; field_simp; ring
  have ha : 0 < a (A,0) := by dsimp [a]; rw [damp]; linarith only [hσ, show τ = B-(1+A^2) from rfl]
  have hb : b (A,0) = 0 := by dsimp [b]; rw [damp]; ring
  have hd : 0 < d (A,0) := by simpa [d] using mul_pos hσ (sq_pos_of_pos hA)
  have ac : Continuous a := by unfold a damping; fun_prop
  have bc : Continuous b := by unfold b damping; fun_prop
  have dc : Continuous d := by unfold d; fun_prop
  have disc : 0 < 4*a (A,0)*d (A,0)-b (A,0)^2 := by
    rw [hb]
    simpa using mul_pos (mul_pos (by norm_num : (0:ℝ)<4) ha) hd
  have qcont : Continuous (fun p => 4*a p*d p-b p^2) := by fun_prop
  have ev := (ac.continuousAt.tendsto.eventually (Ioi_mem_nhds ha)).and
    (qcont.continuousAt.tendsto.eventually (Ioi_mem_nhds disc))
  obtain ⟨ε,he,ball⟩ := Metric.mem_nhds_iff.mp ev
  refine ⟨ε^2/8, by positivity, ε/2, by positivity, fun z hz => ?_⟩
  let u := z.1-A
  let v := z.1+z.2-(A+B/A)
  have lb := energy_lower A τ u v
  change energyForm A τ u v ≤ ε^2/8 at hz
  have bound : |u| < ε := by
    nlinarith [mul_nonneg (sq_nonneg A) (sq_nonneg v), sq_abs u, abs_nonneg u]
  have mem : (z.1, ε/2) ∈ Metric.ball (A,0) ε := by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨bound, by rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]; linarith⟩
  obtain ⟨a₀,q₀⟩ := ball mem
  let p := (z.1, ε/2)
  change 0 < a p at a₀
  change 0 < 4*a p*d p-b p^2 at q₀
  have quad := quadratic_nonneg a₀ q₀.le u v
  change ε/2*energyForm A τ u v ≤ σ*energyRate A B z.1 u v
  dsimp [a,b,d,p,energyForm,energyRate,τ] at quad ⊢
  linarith only [quad]

private theorem continuous_energy (A B : ℝ) : Continuous (localEnergy A B) := by
  unfold localEnergy energyForm
  fun_prop

private theorem level_barrier {f : ℝ → ℝ} {c T : ℝ} (hc : ContinuousOn f (Icc 0 T))
    (hi : c ≤ f 0) (hd : ∀ t ∈ Ico 0 T, c = f t →
      ∃ v > (0 : ℝ), HasDerivWithinAt f v (Ioi t) t) : ∀ t ∈ Icc 0 T, c ≤ f t := by
  have hclosed := hc.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Ici (a := c))
  rw [inter_comm] at hclosed
  apply hclosed.Icc_subset_of_forall_mem_nhdsWithin hi
  rintro t ⟨ht,ht'⟩
  change c ≤ f t at ht
  rcases ht.lt_or_eq with h | h
  · have ct := (hc t (Ico_subset_Icc_self ht')).mono_of_mem_nhdsWithin (Icc_mem_nhdsGT_of_mem ht')
    exact (ct.tendsto.eventually (Ioi_mem_nhds h)).mono fun _ hh => le_of_lt hh
  · obtain ⟨v,hv,d⟩ := hd t ht' h
    exact stays_above d ht (fun _ => hv)

/-- Subcritical equilibria attract nearby trajectories of the full mass-action
system exponentially in a positive definite quadratic energy. -/
theorem nonlinear_sink (hA : 0 < A) (hB : B < 1+A^2) :
    ∃ c > (0 : ℝ), ∃ k > (0 : ℝ), ∀ {T : ℝ} {z : ℝ → ℝ × ℝ},
    FirstIntegrals.IsTrajectoryOn (velocity A B) z (Icc 0 T) → localEnergy A B (z 0) ≤ c →
    ∀ t ∈ Icc 0 T, localEnergy A B (z t) ≤ localEnergy A B (z 0)*Real.exp (-k*t) := by
  obtain ⟨c,hc,k,hk,est⟩ := nonlinear_energy_estimate hA (σ := -1) (by linarith)
  refine ⟨c,hc,k,hk, fun {T} {z} sol hi => ?_⟩
  let E := fun t => localEnergy A B (z t)
  have ce : ContinuousOn E (Icc 0 T) := (continuous_energy A B).comp_continuousOn
    (fun t ht => (sol t ht).continuousWithinAt)
  have stay := level_barrier ce.neg (neg_le_neg hi) (fun t ht h => by
    have dd := energy_derivative hA (sol t (Ico_subset_Icc_self ht))
    have et : E t = c := neg_injective h.symm
    have bound := est (z t) et.le
    refine ⟨_, ?_, dd.neg.mono_of_mem_nhdsWithin (Icc_mem_nhdsGT_of_mem ht)⟩
    change localEnergy A B (z t) = c at et
    linarith only [bound, mul_pos hk (et.symm ▸ hc)])
  let f := fun t => E t * Real.exp (k*t)
  have de (t : ℝ) (ht : t ∈ Icc 0 T) := (energy_derivative hA (sol t ht)).mul
    (((hasDerivAt_id t).const_mul k).exp.hasDerivWithinAt)
  have cf : ContinuousOn f (Icc 0 T) := ce.mul (by fun_prop)
  have anti : AntitoneOn f (Icc 0 T) := antitoneOn_of_deriv_nonpos (convex_Icc ..) cf
    (fun t ht => (de t (interior_subset ht)).differentiableWithinAt.mono interior_subset) (by
    intro t ht
    rw [interior_Icc] at ht
    apply le_trans (le_of_eq ((de t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)).deriv)
    dsimp
    have e := est (z t) (neg_le_neg_iff.mp (stay t (Ioo_subset_Icc_self ht)))
    have bound := mul_nonpos_of_nonpos_of_nonneg (show energyRate A B (z t).1 ((z t).1-A)
      ((z t).1+(z t).2-(A+B/A)) + k*localEnergy A B (z t) ≤ 0 by linarith) (Real.exp_pos (k*t)).le
    linarith only [bound])
  intro t ht
  have e := anti (left_mem_Icc.mpr (ht.1.trans ht.2)) ht ht.1
  change E t * Real.exp (k*t) ≤ E 0 * Real.exp (k*0) at e
  rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
  simpa using e

open PoincareBendixson LaSalle BendixsonDulac

/-- A compact polygon with a small open energy ellipse removed confines every
supercritical trajectory starting in it. The enclosed source is excluded. -/
theorem source_trapping_annulus (hA : 0 < A) (hB : 1+A^2 < B) (P : Polygon A B)
    {z₀ : ℝ × ℝ} (hz₀ : z₀ ∈ trappingPolygon P) (hne : z₀ ≠ (A,B/A)) :
    ∃ K : Set (ℝ × ℝ), (∃ j > (0:ℝ), K = trappingPolygon P ∩ (localEnergy A B ⁻¹' Ici j)) ∧
    IsCompact K ∧ z₀ ∈ K ∧ K ⊆ trappingPolygon P ∧
    (∀ p ∈ K, velocity A B p ≠ 0) ∧ ∀ {T : ℝ} {z : ℝ → ℝ × ℝ},
    z 0 ∈ K → FirstIntegrals.IsTrajectoryOn (velocity A B) z (Icc 0 T) → MapsTo z (Icc 0 T) K := by
  obtain ⟨c,hc,k,hk,est⟩ := nonlinear_energy_estimate hA (σ := 1) (by linarith)
  have lb := energy_lower A (B-(1+A^2)) (z₀.1-A) (z₀.1+z₀.2-(A+B/A))
  have pos : 0 < localEnergy A B z₀ := lt_of_le_of_ne (le_trans (by positivity) lb)
    (fun e => hne ((energy_zero_iff hA B z₀).mp e.symm))
  let j := min c (localEnergy A B z₀)
  have hj : 0 < j := lt_min hc pos
  let K := trappingPolygon P ∩ (localEnergy A B ⁻¹' Ici j)
  refine ⟨K,⟨j,hj,rfl⟩,(compact_polygon P).inter_right (isClosed_Ici.preimage (continuous_energy A B)),
    ⟨hz₀,show j ≤ localEnergy A B z₀ from min_le_right ..⟩,inter_subset_left,fun p hp hz => ?_, fun {T} {z} hi sol => ?_⟩
  · have eq := (energy_zero_iff hA B p).mpr ((velocity_zero_iff hA B p).mp hz)
    exact hj.not_ge (hp.2.trans_eq eq)
  · have outer := polygon_invariant P sol hi.1
    have ce := (continuous_energy A B).comp_continuousOn
      (show ContinuousOn z (Icc 0 T) from fun t ht => (sol t ht).continuousWithinAt)
    have inner := level_barrier ce hi.2 (fun t ht he => by
      have eq : j = localEnergy A B (z t) := he
      have b := est (z t) (eq ▸ (min_le_left c (localEnergy A B z₀)))
      refine ⟨_, ?_, (energy_derivative hA (sol t (Ico_subset_Icc_self ht))).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGT_of_mem ht)⟩
      have hpos : 0 < localEnergy A B (z t) := eq ▸ hj
      linarith [mul_pos hk hpos])
    exact fun t ht => ⟨outer ht,inner t ht⟩

/-- Cubic normal form on the Cartesian plane, with constant angular speed A. -/
def normalField (A B : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  let g := halfTrace A B + firstLyapunov A*(z.1^2+z.2^2)
  (g*z.1-A*z.2, A*z.1+g*z.2)

def cycle (A B t : ℝ) : ℝ × ℝ :=
  (cycleRadius A B * Real.cos (A*t), cycleRadius A B * Real.sin (A*t))

theorem normal_cycle (hA : 0 < A) (hB : 1+A^2 < B) :
    IsPeriodicOrbit (normalField A B) (cycle A B) (2*Real.pi/A) := by
  let R := cycleRadius A B
  have hr : 0 < R := (cycleRadius_scaling hA hB).1
  have zero := (mul_eq_zero.mp (((cycleRadius_scaling hA hB).2.2 R hr).2 rfl)).resolve_left hr.ne'
  refine ⟨fun t => ?_, by positivity, fun t => ?_, ⟨0, Real.pi/A, fun eq => ?_⟩⟩
  · have dr := (hasDerivAt_id t).const_mul A
    have dc := (dr.cos.const_mul R).prodMk (dr.sin.const_mul R)
    apply dc.congr_deriv
    have e : (R*Real.cos (A*t))^2+(R*Real.sin (A*t))^2 = R^2 := by
      rw [mul_pow, mul_pow, ← mul_add, Real.cos_sq_add_sin_sq, mul_one]
    change (_,_) = ((halfTrace A B + firstLyapunov A*(_+_))*(R*Real.cos (A*t))-_,
      _+(halfTrace A B + firstLyapunov A*(_+_))*(R*Real.sin (A*t)))
    dsimp only [cycle]
    rw [e,zero]
    apply Prod.ext <;> dsimp <;> ring
  · unfold cycle
    rw [show A*(t+2*Real.pi/A) = A*t+2*Real.pi by field_simp,
      Real.cos_periodic, Real.sin_periodic]
  · have e := congrArg Prod.fst eq
    simp [cycle, show A*(Real.pi/A) = Real.pi by field_simp] at e
    linarith

/-- A bounded Lipschitz extension agrees with the polynomial kinetics on the
entire trapping polygon. -/
private theorem bounded_extension {S : Set (ℝ × ℝ)} (compact : IsCompact S) (A B : ℝ) :
    ∃ (F : (ℝ × ℝ) → ℝ × ℝ) (K L : ℝ≥0), EqOn F (velocity A B) S ∧
      LipschitzWith K F ∧ ∀ x, ‖F x‖ ≤ L := by
  obtain ⟨R,hR,hs⟩ := compact.isBounded.subset_closedBall_lt 0 (0 : ℝ × ℝ)
  let b : ContDiffBump (0 : ℝ × ℝ) := ⟨R,R+1,hR,by linarith⟩
  let F := fun z => b z • velocity A B z
  have hv : ContDiff ℝ 1 (velocity A B) := by
    change ContDiff ℝ 1 (fun z : ℝ × ℝ => (A-(B+1)*z.1+z.1^2*z.2,B*z.1-z.1^2*z.2))
    fun_prop
  have hf : ContDiff ℝ 1 F := b.contDiff.smul hv
  have hsupp : HasCompactSupport F := b.hasCompactSupport.smul_right
  obtain ⟨K,hK⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hsupp hf one_ne_zero
  obtain ⟨L,hL⟩ := hsupp.exists_bound_of_continuous hf.continuous
  exact ⟨F,K,L.toNNReal,fun z hz => by simp [F,b.one_of_mem_closedBall (hs hz)],hK,
    fun z => (hL z).trans (Real.le_coe_toNNReal L)⟩

/-- Glue finite Picard solutions on increasing time and initial-state boxes. -/
private theorem complete_model {F : (ℝ × ℝ) → ℝ × ℝ} {K L : ℝ≥0} (lip : LipschitzWith K F)
    (bounded : ∀ x, ‖F x‖ ≤ L) : Nonempty (LaSalle.ModelAssumptions F) := by
  let box (n : ℝ≥0) := Metric.closedBall (0 : ℝ × ℝ) n ×ˢ Icc (-(n:ℝ)) n
  have segment (n : ℝ≥0) : ∃ γ : (ℝ × ℝ) × ℝ → ℝ × ℝ, ContinuousOn γ (box n) ∧
      ∀ x ∈ Metric.closedBall (0 : ℝ × ℝ) n, γ (x,0) = x ∧
      ∀ t ∈ Icc (-(n:ℝ)) n, HasDerivWithinAt (fun s => γ (x,s)) (F (γ (x,t))) (Icc (-(n:ℝ)) n) t := by
    let t₀ : Icc (-(n:ℝ)) n := ⟨0,neg_nonpos.mpr n.coe_nonneg,n.coe_nonneg⟩
    have pic : IsPicardLindelof (fun _ => F) t₀ 0 (L*n+n) n L K :=
      ⟨fun _ _ => lip.lipschitzOnWith,fun _ _ => continuousOn_const,fun _ _ x _ => bounded x,
        by simp [t₀]⟩
    obtain ⟨γ,h,hc⟩ := pic.exists_forall_mem_closedBall_eq_hasDerivWithinAt_continuousOn
    exact ⟨γ,hc,h⟩
  choose γ cont sol using segment
  have deriv' {n : ℝ≥0} {x : ℝ × ℝ} (hx : ‖x‖ ≤ n) {t : ℝ} (ht : |t| < n) :
      HasDerivAt (fun s => γ n (x,s)) (F (γ n (x,t))) t := by
    obtain ⟨hl,hu⟩ := abs_lt.mp ht
    exact ((sol n x (by simpa using hx)).2 t ⟨hl.le,hu.le⟩).hasDerivAt (Icc_mem_nhds hl hu)
  have overlap {n m : ℝ≥0} {x : ℝ × ℝ} (hn : ‖x‖ ≤ n) (hm : ‖x‖ ≤ m) {t : ℝ}
      (ht : |t| < n) (hs : |t| < m) : γ n (x,t) = γ m (x,t) := by
    let a : ℝ := min (n:ℝ) m
    have hpos : 0 < a := (abs_nonneg t).trans_lt (lt_min ht hs)
    have ineq {s : ℝ} (h : s ∈ Ioo (-a) a) := abs_lt.mpr h
    apply ODE_solution_unique_of_mem_Ioo (v := fun _ => F) (s := fun _ => univ)
      (fun _ _ => lip.lipschitzOnWith) (t₀ := 0) (show 0 ∈ Ioo (-a) a from ⟨neg_lt_zero.mpr hpos,hpos⟩)
      (fun _ h => ⟨deriv' hn ((ineq h).trans_le (min_le_left ..)), trivial⟩)
      (fun _ h => ⟨deriv' hm ((ineq h).trans_le (min_le_right ..)), trivial⟩)
      (((sol n x (by simpa using hn)).1).trans ((sol m x (by simpa using hm)).1).symm)
      (abs_lt.mp (lt_min ht hs))
  let size := fun x : (ℝ × ℝ) × ℝ => ‖x.1‖₊ + ‖x.2‖₊ + 1
  let ψ := fun x : (ℝ × ℝ) × ℝ => γ (size x) x
  have local_eq {x : (ℝ × ℝ) × ℝ} {n : ℝ≥0} (h₁ : ‖x.1‖ < n) (h₂ : |x.2| < n) :
      ψ =ᶠ[𝓝 x] γ n := by
    filter_upwards [(continuous_fst.norm.continuousAt.eventually_lt_const h₁),
      (continuous_snd.abs.continuousAt.eventually_lt_const h₂)] with p h₁' h₂'
    apply overlap _ h₁'.le _ h₂' <;> dsimp [size] <;>
      linarith [norm_nonneg p.1, abs_nonneg p.2, Real.norm_eq_abs p.2]
  have large (x : (ℝ × ℝ) × ℝ) : ‖x.1‖ < size x ∧ |x.2| < size x := by
    dsimp [size]; constructor <;> linarith [norm_nonneg x.1, abs_nonneg x.2]
  have cp : Continuous ψ := continuous_iff_continuousAt.mpr fun x => by
    obtain ⟨hx,ht⟩ := large x
    apply ContinuousAt.congr_of_eventuallyEq _ (local_eq hx ht)
    apply (cont _).continuousAt
    exact prod_mem_nhds (Metric.closedBall_mem_nhds_of_mem (by simpa using hx))
      (Icc_mem_nhds (abs_lt.mp ht).1 (abs_lt.mp ht).2)
  have dψ (x : ℝ × ℝ) (t : ℝ) : HasDerivAt (fun s => ψ (x,s)) (F (ψ (x,t))) t := by
    obtain ⟨hx,ht⟩ := large (x,t)
    apply (deriv' hx.le ht).congr_of_eventuallyEq
    exact (local_eq hx ht).comp_tendsto (continuous_const.prodMk continuous_id).continuousAt.tendsto
  have zero (x : ℝ × ℝ) : ψ (x,0) = x := (sol _ x (by simpa using (large (x,0)).1.le)).1
  refine ⟨⟨⟨fun t x => ψ (x,t),cp.comp continuous_swap,fun t s x => ?_,zero⟩, dψ⟩⟩
  have d (u : ℝ) : HasDerivAt (fun v => ψ (x,v+s)) (F (ψ (x,u+s))) u := by
    exact (dψ x (u+s)).comp_add_const u s
  exact congrFun (ODE_solution_unique_univ (v := fun _ => F) (s := fun _ => univ)
    (fun _ => lip.lipschitzOnWith) (fun u => ⟨d u,trivial⟩)
    (fun u => ⟨dψ (ψ (x,s)) u,trivial⟩) (t₀ := 0) (by simp [zero])) t

/-- Each initial state in the polygon has a forward trajectory of the
unmodified mass-action field. -/
theorem forward_existence (P : Polygon A B) {x : ℝ × ℝ} (hx : x ∈ trappingPolygon P) :
    ∃ z : ℝ → ℝ × ℝ, z 0 = x ∧ MapsTo z (Ici 0) (trappingPolygon P) ∧
      ∀ t ≥ 0, HasDerivAt z (velocity A B (z t)) t := by
  obtain ⟨F,K,L,eq,hk,hl⟩ := bounded_extension (compact_polygon P) A B
  obtain ⟨m⟩ := complete_model hk hl
  have stay {t : ℝ} (ht : 0 ≤ t) : m.flow t x ∈ trappingPolygon P :=
    polygon_invariant_along P (fun u _ => (m.solves x u).continuousAt.continuousWithinAt)
      (fun u _ hu => (m.solves x u).hasDerivWithinAt.congr_deriv (eq hu))
      (by simpa using hx) (right_mem_Icc.mpr ht)
  exact ⟨_,m.flow.map_zero_apply x,fun _ ht => stay ht,
    fun t ht => (m.solves x t).congr_deriv (eq (stay ht))⟩

private theorem compact_orbit_crosses {F : (ℝ × ℝ) → ℝ × ℝ}
    (m : LaSalle.ModelAssumptions F) {K : Set (ℝ × ℝ)} (hK : IsCompact K)
    (inv : IsForwardInvariant m.flow K) (reg : ∀ x ∈ K, F x ≠ 0)
    (eq : EqOn F (velocity A B) K) {x : ℝ × ℝ} (hx : x ∈ K) {σ : ℝ} (hs : σ ≠ 0) :
    ∃ t ≥ (0 : ℝ), σ * ((m.flow t x).1-A) < 0 := by
  by_contra! hn
  let S := omega m.flow x
  obtain ⟨ne,compact,_,invar⟩ := omega_properties hK (fun _ ht => inv ht hx)
  have sub : S ⊆ K := fun p hp => hK.isClosed.mem_of_mapClusterPt
    ((mem_omegaLimit_singleton_iff_mapClusterPt atTop m.flow x p).mp hp)
    ((eventually_ge_atTop 0).mono fun _ ht => inv ht hx)
  have sign (p : ℝ × ℝ) (hp : p ∈ S) : 0 ≤ σ*(p.1-A) := by
    have cl : IsClosed {z : ℝ × ℝ | 0 ≤ σ*(z.1-A)} := isClosed_le continuous_const (by fun_prop)
    exact cl.mem_of_mapClusterPt ((mem_omegaLimit_singleton_iff_mapClusterPt atTop m.flow x p).mp hp)
      ((eventually_ge_atTop 0).mono hn)
  let total := fun p : ℝ × ℝ => σ*(p.1+p.2)
  obtain ⟨p,hp,lo⟩ := compact.exists_isMinOn ne (show Continuous total by unfold total; fun_prop).continuousOn
  let z := fun t => m.flow t p
  have valid (t : ℝ) := sub (invar t hp)
  have sol (t : ℝ) := (m.solves p t).congr_deriv (eq (valid t))
  have ds (t : ℝ) : HasDerivAt (fun s => total (z s)) (-(σ*((z t).1-A))) t := by
    have d₁ := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (sol t)
    have d₂ := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (sol t)
    apply ((d₁.add d₂).const_mul σ).congr_deriv
    simp [velocity,field,z]
    ring
  have anti := antitone_of_hasDerivAt_nonpos ds (fun t => neg_nonpos.mpr (sign _ (invar t hp)))
  have eql (t : ℝ) (ht : 0 ≤ t) : total (z t) = total p :=
    le_antisymm (by simpa [z] using anti ht) (lo (invar t hp))
  have fst (t : ℝ) (ht : 0 < t) : (z t).1 = A := by
    have ev : (fun s => total (z s)) =ᶠ[𝓝 t] fun _ => total p :=
      Filter.mem_of_superset (Ioi_mem_nhds ht) fun s h => eql s (le_of_lt h)
    have zero := ((ds t).congr_of_eventuallyEq ev.symm).unique (hasDerivAt_const t (total p))
    exact sub_eq_zero.mp ((mul_eq_zero.mp (neg_eq_zero.mp zero)).resolve_left hs)
  have constant : z =ᶠ[𝓝 (1:ℝ)] fun _ => z 1 := by
    filter_upwards [Ioi_mem_nhds (zero_lt_one : (0:ℝ)<1)] with t (ht : 0<t)
    have he := mul_left_cancel₀ hs (show σ*((z t).1+(z t).2) = σ*((z 1).1+(z 1).2) from
      (eql t ht.le).trans (eql 1 zero_le_one).symm)
    exact Prod.ext ((fst t ht).trans (fst 1 zero_lt_one).symm) (by linarith [fst t ht,fst 1 zero_lt_one])
  exact reg _ (valid 1) ((m.solves p 1).unique ((hasDerivAt_const 1 (z 1)).congr_of_eventuallyEq constant))

/-- A downward zero between opposite signs, allowing a horizontal tangent. -/
private theorem downward_zero {f g : ℝ → ℝ} (h : ∀ t, HasDerivAt f (g t) t)
    {a b : ℝ} (hab : a < b) (ha : 0 < f a) (hb : f b < 0) :
    ∃ t ∈ Ioo a b, f t = 0 ∧ g t ≤ 0 := by
  let Z := Icc a b ∩ f ⁻¹' {0}
  have cf := continuous_iff_continuousAt.mpr (fun t => (h t).continuousAt)
  have comp : IsCompact Z := isCompact_Icc.inter_right (isClosed_singleton.preimage cf)
  obtain ⟨u,hu,he⟩ := intermediate_value_Icc' hab.le cf.continuousOn (show 0 ∈ Icc (f b) (f a) from ⟨hb.le,ha.le⟩)
  obtain ⟨t,ht,least⟩ := comp.exists_isLeast (show Z.Nonempty from ⟨u,hu,he⟩)
  have zero : f t = 0 := ht.2
  have at' : a < t := lt_of_le_of_ne ht.1.1 (fun e => ha.ne' (e ▸ zero))
  have tb : t < b := lt_of_le_of_ne ht.1.2 (fun e => hb.ne (e ▸ zero))
  refine ⟨t,⟨at',tb⟩,zero,le_of_not_gt fun pos => ?_⟩
  have lim := (hasDerivWithinAt_iff_tendsto_slope' (by simp : t ∉ Iio t)).mp (h t).hasDerivWithinAt
  obtain ⟨s,hv,hs⟩ := ((lim.eventually (Ioi_mem_nhds pos)).and (Ioo_mem_nhdsLT at')).exists
  rw [slope_def_field,zero,sub_zero] at hv
  have neg : f s < 0 := (div_pos_iff.mp hv).resolve_left (fun hh => (sub_neg.mpr hs.2).not_gt hh.2)
    |>.1
  obtain ⟨w,hw,hw'⟩ := intermediate_value_Icc' hs.1.le cf.continuousOn
    (show 0 ∈ Icc (f s) (f a) from ⟨neg.le,ha.le⟩)
  exact (least (show w ∈ Z from ⟨⟨hw.1,hw.2.trans (hs.2.le.trans tb.le)⟩,hw'⟩)).not_gt (hw.2.trans_lt hs.2)

private def downHits {X : Type*} (f g : X × ℝ → ℝ) (x : X) : Set ℝ :=
  {t | 0 ≤ t ∧ f (x,t) = 0 ∧ g (x,t) ≤ 0}

private def downTime {X : Type*} (f g : X × ℝ → ℝ) (x : X) : ℝ := sInf (downHits f g x)

private theorem downTime_least {X : Type*} [TopologicalSpace X] {f g : X × ℝ → ℝ}
    (cf : Continuous f) (cg : Continuous g) {x : X} (ne : (downHits f g x).Nonempty) :
    IsLeast (downHits f g x) (downTime f g x) := by
  have cl : IsClosed (downHits f g x) := isClosed_Ici.inter
    ((isClosed_eq (cf.comp (continuous_const.prodMk continuous_id)) continuous_const).inter
    (isClosed_le (cg.comp (continuous_const.prodMk continuous_id)) continuous_const))
  have bd : BddBelow (downHits f g x) := ⟨0,fun _ ht => ht.1⟩
  exact ⟨cl.csInf_mem ne bd, fun _ ht => csInf_le bd ht⟩

/-- Continuity of a first downward hit. Compactness excludes earlier hits
under perturbation. Transversality gives bracketing signs at the hit. -/
private theorem continuous_downTime {X : Type*} [TopologicalSpace X] {f g : X × ℝ → ℝ}
    (cf : Continuous f) (cg : Continuous g) (der : ∀ x t, HasDerivAt (fun s => f (x,s)) (g (x,t)) t)
    {x : X} (ne : (downHits f g x).Nonempty)
    (ht : 0 < downTime f g x) (neg : g (x,downTime f g x) < 0) :
    ContinuousAt (downTime f g) x := by
  let T := downTime f g x
  have least := downTime_least cf cg ne
  have zero : f (x,T) = 0 := least.1.2.1
  have early (u : ℝ) (hu : T < u) : ∀ᶠ y in 𝓝 x, ∃ s ∈ downHits f g y, s < u := by
    have d := (der x T).tendsto_slope
    have ev := d.eventually (Iio_mem_nhds neg)
    obtain ⟨a,ha,ha'⟩ := ((ev.filter_mono (nhdsLT_le_nhdsNE _)).and (Ioo_mem_nhdsLT ht)).exists
    obtain ⟨b,hb,hb'⟩ := ((ev.filter_mono (nhdsGT_le_nhdsNE _)).and (Ioo_mem_nhdsGT hu)).exists
    rw [slope_def_field,zero,sub_zero] at ha hb
    have pos : 0 < f (x,a) := ((div_neg_iff.mp ha).resolve_right (fun h => ha'.2.not_gt (sub_pos.mp h.2))).1
    have neg' : f (x,b) < 0 := ((div_neg_iff.mp hb).resolve_left (fun h => hb'.1.not_gt (sub_neg.mp h.2))).1
    filter_upwards [((cf.comp (continuous_id.prodMk continuous_const)).continuousAt.tendsto.eventually
      (Ioi_mem_nhds pos)), ((cf.comp (continuous_id.prodMk continuous_const)).continuousAt.tendsto.eventually
      (Iio_mem_nhds neg'))] with y h₁ h₂
    obtain ⟨s,hs,e,g'⟩ := downward_zero (der y) (ha'.2.trans hb'.1) h₁ h₂
    have mem : s ∈ downHits f g y := ⟨(ha'.1.trans hs.1).le,e,g'⟩
    exact ⟨s,mem,hs.2.trans hb'.2⟩

  apply tendsto_order.mpr
  constructor
  · intro l hl
    have avoid : ∀ᶠ y in 𝓝 x, ∀ t ∈ Icc 0 l, f (y,t) ≠ 0 ∨ 0 < g (y,t) := by
      apply isCompact_Icc.eventually_forall_of_forall_eventually
      intro t ht'
      have ho : IsOpen {w | f w ≠ 0 ∨ 0 < g w} :=
        (isOpen_ne_fun cf (continuous_const (y := (0:ℝ)))).union (isOpen_lt (continuous_const (y := (0:ℝ))) cg)
      apply ho.mem_nhds
      change f (x,t) ≠ 0 ∨ 0 < g (x,t)
      by_contra! h
      exact (least.2 (show t ∈ downHits f g x from ⟨ht'.1,h⟩)).not_gt (ht'.2.trans_lt hl)
    filter_upwards [avoid,early (T+1) (by linarith)] with y hy ⟨s,hits,_⟩
    have mem := (downTime_least cf cg ⟨s,hits⟩).1
    exact lt_of_not_ge fun h => (hy _ ⟨mem.1,h⟩).elim (fun hn => hn mem.2.1) (fun hp => hp.not_ge mem.2.2)
  · intro u hu
    filter_upwards [early u hu] with y ⟨s,mem,hs⟩
    exact ((downTime_least cf cg ⟨s,mem⟩).2 mem).trans_lt hs

private theorem section_velocity (hA : 0 < A) (B y : ℝ) :
    (velocity A B (A,y)).1 = A^2*(y-B/A) := by
  simp [velocity,field]
  field_simp
  ring

/-! The total concentration increases on the left of x=A and decreases on
the right. A compact equilibrium-free orbit therefore crosses the line in both
directions. Every hit is transverse since its x-speed is A²(y−B/A). -/

private def sectionHeight (A σ : ℝ) {F : (ℝ × ℝ) → ℝ × ℝ} (m : LaSalle.ModelAssumptions F)
    (p : (ℝ × ℝ) × ℝ) : ℝ := σ*((m.flow p.2 p.1).1-A)

private def sectionSpeed (σ : ℝ) {F : (ℝ × ℝ) → ℝ × ℝ} (m : LaSalle.ModelAssumptions F)
    (p : (ℝ × ℝ) × ℝ) : ℝ := σ*(F (m.flow p.2 p.1)).1

private def nextTime (A σ : ℝ) {F : (ℝ × ℝ) → ℝ × ℝ} (m : LaSalle.ModelAssumptions F) :=
  downTime (sectionHeight A σ m) (sectionSpeed σ m)

private def nextPoint (A σ : ℝ) {F : (ℝ × ℝ) → ℝ × ℝ} (m : LaSalle.ModelAssumptions F)
    (x : ℝ × ℝ) := m.flow (nextTime A σ m x) x

private theorem opposite_section {F : (ℝ × ℝ) → ℝ × ℝ} (hA : 0 < A) (m : LaSalle.ModelAssumptions F)
    (cF : Continuous F) {K : Set (ℝ × ℝ)} (hK : IsCompact K) (inv : IsForwardInvariant m.flow K)
    (reg : ∀ x ∈ K, F x ≠ 0) (eq : EqOn F (velocity A B) K)
    {x : ℝ × ℝ} (hx : x ∈ K) (xa : x.1 = A) {σ : ℝ} (up : 0 < σ*(x.2-B/A)) :
    let T := nextTime A σ m x
    let y := nextPoint A σ m x
    0 < T ∧ y ∈ K ∧ y.1 = A ∧ σ*(y.2-B/A) < 0 ∧ ContinuousAt (nextPoint A σ m) x := by
  let f := sectionHeight A σ m
  let g := sectionSpeed σ m
  let T := nextTime A σ m x
  let y := nextPoint A σ m x
  have cf : Continuous f := by unfold f sectionHeight; fun_prop
  have cg : Continuous g := by unfold g sectionSpeed; fun_prop
  have d (w : ℝ × ℝ) (t : ℝ) : HasDerivAt (fun s => f (w,s)) (g (w,t)) t :=
    (((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (m.solves w t)).sub_const A).const_mul σ
  have sign {v : ℝ × ℝ} (hv : v ∈ K) (h : v.1 = A) :
      σ*(F v).1 = A^2*(σ*(v.2-B/A)) := by
    rw [eq hv, show v = (A,v.2) by exact Prod.ext h rfl, section_velocity hA]
    ring
  have hs : σ ≠ 0 := left_ne_zero_of_mul (ne_of_gt up)
  have zero : f (x,0) = 0 := by simp [f, sectionHeight,xa]
  have sp : 0 < g (x,0) := by simpa [g,sectionSpeed,sign hx xa] using mul_pos (sq_pos_of_pos hA) up
  obtain ⟨b,hb,bneg⟩ := compact_orbit_crosses m hK inv reg eq hx hs
  change f (x,b) < 0 at bneg
  have hb' := lt_of_le_of_ne hb (fun e => bneg.ne (e ▸ zero))
  have lim := (d x 0).tendsto_slope
  obtain ⟨a,ha,ha'⟩ := (((lim.eventually (Ioi_mem_nhds sp)).filter_mono
    (nhdsGT_le_nhdsNE _)).and (Ioo_mem_nhdsGT hb')).exists
  rw [slope_def_field,zero,sub_zero,sub_zero] at ha
  have ha'pos := (div_pos_iff_of_pos_right ha'.1).mp ha
  obtain ⟨v,hv,hit,sgn⟩ := downward_zero (d x) ha'.2 ha'pos bneg
  have ne : (downHits f g x).Nonempty := ⟨v,(ha'.1.trans hv.1).le,hit,sgn⟩
  have mem := (downTime_least cf cg ne).1
  have hT : 0 < T := lt_of_le_of_ne mem.1 (fun e => sp.not_ge (e ▸ mem.2.2))
  have hy : y ∈ K := inv hT.le hx
  have ya : y.1 = A := sub_eq_zero.mp ((mul_eq_zero.mp mem.2.1).resolve_left hs)
  have nz : y.2 ≠ B/A := fun hy' => reg y hy ((eq hy).trans ((velocity_zero_iff hA B y).2 (Prod.ext ya hy')))
  have neg : σ*(y.2-B/A) < 0 := by
    have bound : σ*(F y).1 ≤ 0 := mem.2.2
    rw [sign hy ya] at bound
    exact lt_of_le_of_ne (nonpos_of_mul_nonpos_right bound (sq_pos_of_pos hA)) (mul_ne_zero hs (sub_ne_zero.mpr nz))
  have gone : g (x,T) < 0 := (sign hy ya).trans_lt (mul_neg_of_pos_of_neg (sq_pos_of_pos hA) neg)
  have cont := continuous_downTime cf cg d ne hT gone
  exact ⟨hT,hy,ya,neg,m.flow.cont'.continuousAt.comp (cont.prodMk continuousAt_id)⟩

private theorem invariant_for_extension {F : (ℝ × ℝ) → ℝ × ℝ} (m : LaSalle.ModelAssumptions F)
    (P : Polygon A B) {K : Set (ℝ × ℝ)} (sub : K ⊆ trappingPolygon P)
    (agree : EqOn F (velocity A B) (trappingPolygon P))
    (inv : ∀ {T : ℝ} {z : ℝ → ℝ × ℝ}, z 0 ∈ K →
      FirstIntegrals.IsTrajectoryOn (velocity A B) z (Icc 0 T) → MapsTo z (Icc 0 T) K) :
    IsForwardInvariant m.flow K := by
  intro t ht z hz
  have sol (s : ℝ) := m.solves z s
  have init : m.flow 0 z ∈ K := by simpa using hz
  have outer := polygon_invariant_along (T := t) P
    (fun s _ => (sol s).continuousAt.continuousWithinAt)
    (fun s _ hs => (sol s).hasDerivWithinAt.congr_deriv (agree hs)) (sub init)
  exact inv init (fun s hs => (sol s).hasDerivWithinAt.congr_deriv (agree (outer hs))) (right_mem_Icc.mpr ht)

/-- An ascending section interval in a compact regular invariant set gives
a periodic orbit by the intermediate value theorem for its return map. -/
private theorem cycle_of_section (hA : 0 < A) {F : (ℝ × ℝ) → ℝ × ℝ} (m : LaSalle.ModelAssumptions F)
    (cF : Continuous F) {K : Set (ℝ × ℝ)} (hK : IsCompact K) (inv : IsForwardInvariant m.flow K)
    (reg : ∀ x ∈ K, F x ≠ 0) (eq : EqOn F (velocity A B) K)
    {l h : ℝ} (lh : l ≤ h)
    (section_iff : ∀ y, y ∈ Icc l h ↔ (A,y) ∈ K ∧ B/A < y) :
    ∃ γ T, IsPeriodicOrbit (velocity A B) γ T ∧ range γ ⊆ K := by
  let down := nextPoint A 1 m
  let up := nextPoint A (-1) m
  let both := fun y : ℝ => up (down (A,y))
  have returns (y : ℝ) (hy : y ∈ Icc l h) :
      both y ∈ K ∧ (both y).1 = A ∧ (both y).2 ∈ Icc l h ∧ ContinuousAt both y ∧
      ∃ t > (0 : ℝ), m.flow t (A,y) = both y := by
    obtain ⟨mem,pos⟩ := (section_iff y).1 hy
    obtain ⟨ht,hd,ha,hs,dc⟩ := opposite_section hA m cF hK inv reg eq mem rfl
      (σ := 1) (by simpa using sub_pos.mpr pos)
    change 1*((down (A,y)).2-B/A) < 0 at hs
    obtain ⟨hu,hmem,ha',hs',uc⟩ := opposite_section hA m cF hK inv reg eq hd ha
      (σ := -1) (by linarith)
    change -1*((both y).2-B/A) < 0 at hs'
    have inI := (section_iff (both y).2).2 ⟨(Prod.ext ha' rfl : both y = (A,(both y).2)) ▸ hmem,
      by linarith⟩
    exact ⟨hmem,ha',inI,(uc.comp dc).comp (continuousAt_const.prodMk continuousAt_id),
      _,add_pos hu ht,m.flow.map_add ..⟩
  obtain ⟨y,hy,fix⟩ := exists_mem_Icc_isFixedPt_of_mapsTo (f := fun y => (both y).2)
    (fun s hs => (returns s hs).2.2.2.1.snd.continuousWithinAt) lh (fun s hs => (returns s hs).2.2.1)
  obtain ⟨_,ha,_,_,T,hT,he⟩ := returns y hy
  have p : m.flow T (A,y) = (A,y) := he.trans (Prod.ext ha fix)
  have per : Function.Periodic (fun s => m.flow s (A,y)) T := fun s => by dsimp only; rw [m.flow.map_add,p]
  have contained (t : ℝ) : m.flow t (A,y) ∈ K := by
    obtain ⟨n,hn⟩ := exists_nat_gt (-t/T)
    have ht : 0 ≤ t+n*T := by have := (div_lt_iff₀ hT).mp hn; linarith
    have hh := inv ht ((section_iff y).1 hy).1
    have e := per.nat_mul n t
    change m.flow (t+n*T) (A,y) = m.flow t (A,y) at e
    rwa [e] at hh
  refine ⟨_,T,⟨fun t => (m.solves _ t).congr_deriv (eq (contained t)),hT,per,?_⟩,
    by rintro _ ⟨t,rfl⟩; exact contained t⟩
  by_contra! same
  have heq : (fun t => m.flow t (A,y)) = fun _ => (A,y) := by
    funext t; simpa using same t 0
  have hd := m.solves (A,y) 0
  rw [heq,m.flow.map_zero_apply] at hd
  exact reg _ ((section_iff y).1 hy).1 (hd.unique (hasDerivAt_const 0 (A,y)))

/-- For every supercritical pair of feeds the original two kinetic equations
have a nonconstant positive periodic solution. The proof uses the two
successive crossings of x=A and a fixed point of the scalar return map. -/
theorem supercritical_periodic_orbit (hA : 0 < A) (hB : 1+A^2 < B) :
    ∃ γ T, IsPeriodicOrbit (velocity A B) γ T ∧
      ∀ t, 0 < (γ t).1 ∧ 0 < (γ t).2 := by
  have bp : 0 < B := by linarith [sq_nonneg A]
  let P := positiveTrap hA bp
  have sl : P.left < A := by nlinarith [P.feed_in, mul_pos bp P.left_pos]
  have su : B/A < P.top := (div_lt_iff₀ hA).2 (by nlinarith [P.top_in, mul_pos (sub_pos.mpr sl) P.top_pos])
  have mid := interior_subset (steadyState_interior hA bp P)
  have high : (A,P.top) ∈ trappingPolygon P := ⟨sl.le,mid.2.1.trans su.le,le_rfl,P.cap_in.le⟩
  have ne : (A,P.top) ≠ (A,B/A) := fun h => su.ne' (congrArg Prod.snd h)
  obtain ⟨K,⟨j,hj,shape⟩,hK,htop,sub,reg,inv⟩ := source_trapping_annulus hA hB P high ne
  obtain ⟨F,k,L,eq,lip,bound⟩ := bounded_extension (compact_polygon P) A B
  obtain ⟨m⟩ := complete_model lip bound
  let S := A^2+(B-(1+A^2))^2/2
  have hS : 0 < S := by dsimp [S]; positivity
  let d := Real.sqrt (j/S)
  have hd : 0 < d := Real.sqrt_pos.mpr (div_pos hj hS)
  have sqd : d^2*S = j := (eq_div_iff hS.ne').mp (Real.sq_sqrt (div_pos hj hS).le)
  have en (y : ℝ) : localEnergy A B (A,y) = S*(y-B/A)^2 := by simp [S,localEnergy,energyForm]
  have sec (y : ℝ) : (A,y) ∈ K ∧ B/A < y ↔ y ∈ Icc (B/A+d) P.top := by
    rw [shape]
    constructor
    · rintro ⟨⟨hp,he⟩,pos⟩
      change j ≤ localEnergy A B (A,y) at he
      rw [en, ← sqd,mul_comm (d^2),mul_le_mul_iff_right₀ hS] at he
      exact ⟨by nlinarith [sq_nonneg (y-B/A-d)],hp.2.2.1⟩
    · rintro ⟨lo,hi⟩
      have p : d ≤ y-B/A := by linarith
      refine ⟨⟨⟨sl.le,mid.2.1.trans (by dsimp; linarith),hi,by dsimp; linarith [P.cap_in]⟩,?_⟩,by linarith⟩
      change j ≤ localEnergy A B (A,y)
      rw [en,← sqd,mul_comm (d^2)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd.le p 2) hS.le
  have lh := ((sec P.top).1 ⟨htop,su⟩).1
  obtain ⟨γ,T,per,rng⟩ := cycle_of_section hA m lip.continuous hK (invariant_for_extension m P sub eq inv)
    (fun z hz => eq (sub hz) ▸ reg z hz) (eq.mono sub) lh (fun y => (sec y).symm)
  refine ⟨γ,T,per,fun t => ?_⟩
  have h := sub (rng ⟨t,rfl⟩)
  exact ⟨P.left_pos.trans_le h.1,P.bottom_pos.trans_le h.2.1⟩

/-- Scaled rotation coordinates for B = 1 + A² + e². -/
def scaled (A e : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  ((z.1-A)/e, -A*((z.1-A)+(z.2-(1+A^2+e^2)/A))/e)

private def physical (A e : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (A+e*p.1,(1+A^2+e^2)/A-e*p.1-e*p.2/A)

private theorem scaled_physical (hA : 0 < A) {e : ℝ} (he : 0 < e) (p : ℝ × ℝ) :
    scaled A e (physical A e p) = p := by
  apply Prod.ext <;> dsimp [scaled,physical] <;> field_simp <;> ring

private theorem physical_scaled (hA : 0 < A) {e : ℝ} (he : 0 < e) (p : ℝ × ℝ) :
    physical A e (scaled A e p) = p := by
  apply Prod.ext <;> dsimp [scaled,physical] <;> field_simp <;> ring

private def quadraticTerm (A x y : ℝ) := (1/A-A)*x^2-2*x*y
private def cubicTerm (A x y : ℝ) := x-x^3-x^2*y/A

private def scaledVelocity (A e : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (-A*z.2+e*quadraticTerm A z.1 z.2+e^2*cubicTerm A z.1 z.2+e^3*z.1^2/A,A*z.1)

private theorem scaled_derivative {e : ℝ} (hA : 0 < A) (he : 0 < e)
    {z : ℝ → ℝ × ℝ} {t : ℝ} {J : Set ℝ}
    (hd : HasDerivWithinAt z (velocity A (1+A^2+e^2) (z t)) J t) :
    HasDerivWithinAt (fun s => scaled A e (z s)) (scaledVelocity A e (scaled A e (z t))) J t := by
  have dx := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t hd
  have dy := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t hd
  apply (((dx.sub_const A).div_const e).prodMk
    ((((dx.sub_const A).add (dy.sub_const ((1+A^2+e^2)/A))).const_mul (-A)).div_const e)).congr_deriv
  apply Prod.ext <;> dsimp [scaled,scaledVelocity,velocity,field,quadraticTerm,cubicTerm] <;> field_simp <;> ring

/-! Write B−Bc=e² and divide both rotation coordinates by e. In these
coordinates the leading field is pure rotation. Adding homogeneous cubic
and quartic corrections to the squared radius cancels angle-dependent
terms through order e² in its time derivative. -/

/-- Correct the Euclidean squared radius through weight four. The cubic
and quartic corrections remove the angular variation of its derivative. -/
private def third (A x y : ℝ) :=
  -4/(3*A)*x^3 - 2*(1/A-A)/A*x^2*y - 4*(1/A-A)/(3*A)*y^3

private def fourth (A x y : ℝ) :=
  let h := 1/A-A
  let m := (-6-4*h/A)/8
  let c := -(6-4*h^2)/(2*A^2)
  (-x*y/A) + ((m+2+4*h/A)/A)*x^3*y + c*x^2*y^2 - m/A*x*y^3 + c/2*y^4

def correctedRadiusSq (A e : ℝ) (z : ℝ × ℝ) :=
  radiusSq z + e*third A z.1 z.2 + e^2*fourth A z.1 z.2

private def thirdX (A x y : ℝ) := -4/A*x^2-4*(1/A-A)/A*x*y
private def thirdY (A x y : ℝ) := -2*(1/A-A)/A*x^2-4*(1/A-A)/A*y^2

private def fourthX (A x y : ℝ) :=
  let h := 1/A-A
  let m := (-6-4*h/A)/8
  let c := -(6-4*h^2)/(2*A^2)
  (-y/A) + 3*((m+2+4*h/A)/A)*x^2*y + 2*c*x*y^2 - m/A*y^3

private def fourthY (A x y : ℝ) :=
  let h := 1/A-A
  let m := (-6-4*h/A)/8
  let c := -(6-4*h^2)/(2*A^2)
  (-x/A) + ((m+2+4*h/A)/A)*x^3 + 2*c*x^2*y - 3*m/A*x*y^2 + 2*c*y^3

def normalizedRate (A e : ℝ) (z : ℝ × ℝ) :=
  let x := z.1
  let y := z.2
  let q := quadraticTerm A x y
  let c := cubicTerm A x y
  radiusSq z + 2*firstLyapunov A*(radiusSq z)^2 +
    e*(2*x*(x^2/A)+thirdX A x y*c+fourthX A x y*q) +
    e^2*(thirdX A x y*(x^2/A)+fourthX A x y*c) + e^3*fourthX A x y*(x^2/A)

private theorem corrected_rate_identity (hA : 0 < A) (e : ℝ) (z : ℝ × ℝ) :
    let w := scaledVelocity A e z
    (2*z.1+e*thirdX A z.1 z.2+e^2*fourthX A z.1 z.2)*w.1 +
    (2*z.2+e*thirdY A z.1 z.2+e^2*fourthY A z.1 z.2)*w.2 = e^2*normalizedRate A e z := by
  dsimp [scaledVelocity,normalizedRate,radiusSq,thirdX,thirdY,fourthX,fourthY,
    quadraticTerm,cubicTerm]
  rw [firstLyapunov_value hA]
  field_simp
  ring

private theorem directional_corrected (A e : ℝ) (z w : ℝ × ℝ) :
    HasDerivAt (fun t : ℝ => correctedRadiusSq A e (z+t • w))
      ((2*z.1+e*thirdX A z.1 z.2+e^2*fourthX A z.1 z.2)*w.1 +
       (2*z.2+e*thirdY A z.1 z.2+e^2*fourthY A z.1 z.2)*w.2) 0 := by
  have diff : DifferentiableAt ℝ (fun t : ℝ => correctedRadiusSq A e (z+t • w)) 0 := by
    unfold correctedRadiusSq radiusSq third fourth
    fun_prop
  apply diff.hasDerivAt.congr_deriv
  dsimp [correctedRadiusSq,radiusSq,third,fourth,thirdX,thirdY,fourthX,fourthY]
  simp (disch := fun_prop) [deriv_fun_add,deriv_fun_sub,deriv_fun_mul,deriv_div_const]
  ring

private theorem corrected_derivative (hA : 0 < A) (e : ℝ)
    {z : ℝ → ℝ × ℝ} {t : ℝ} {J : Set ℝ} (hd : HasDerivWithinAt z (scaledVelocity A e (z t)) J t) :
    HasDerivWithinAt (fun s => correctedRadiusSq A e (z s)) (e^2*normalizedRate A e (z t)) J t := by
  have diff : Differentiable ℝ (correctedRadiusSq A e) := by
    unfold correctedRadiusSq radiusSq third fourth
    fun_prop
  let w := scaledVelocity A e (z t)
  have d := (diff (z t)).hasFDerivAt
  have line := ((hasDerivAt_id (0:ℝ)).smul_const w).const_add (z t)
  have line' : HasDerivAt (fun u : ℝ => z t + u • w) w 0 := by simpa using line
  have along : HasDerivAt (fun u : ℝ => correctedRadiusSq A e (z t+u • w))
      (fderiv ℝ (correctedRadiusSq A e) (z t) w) 0 :=
    d.comp_hasDerivAt_of_eq (f := fun u : ℝ => z t+u • w) 0 line' (by simp)
  exact (d.comp_hasDerivWithinAt t hd).congr_deriv ((along.unique
    (directional_corrected A e (z t) w)).trans (corrected_rate_identity hA e (z t)))

theorem local_amplitude_equation (hA : 0 < A) {e : ℝ} (he : 0 < e) {z : ℝ → ℝ × ℝ} {t : ℝ}
    (hd : HasDerivAt z (velocity A (1+A^2+e^2) (z t)) t) :
    HasDerivAt (fun s => correctedRadiusSq A e (scaled A e (z s)))
      (e^2*normalizedRate A e (scaled A e (z t))) t :=
  hasDerivWithinAt_univ.mp (corrected_derivative hA e (scaled_derivative hA he hd.hasDerivWithinAt))

private theorem radius_controls_norm (z : ℝ × ℝ) : ‖z‖^2 ≤ radiusSq z := by
  rw [Prod.norm_def]
  rcases max_cases ‖z.1‖ ‖z.2‖ with ⟨e,_⟩ | ⟨e,_⟩ <;>
    rw [e, Real.norm_eq_abs, sq_abs] <;> unfold radiusSq <;> nlinarith [sq_nonneg z.1,sq_nonneg z.2]

private def sectionEnergy (A e r : ℝ) := correctedRadiusSq A e (0,-r)

private theorem section_order (A H c : ℝ) (hc : 0 < c) :
    ∀ᶠ e in 𝓝 (0:ℝ), ∀ r ∈ Icc 0 H,
      (sectionEnergy A e c ≤ sectionEnergy A e r ↔ c ≤ r) ∧
      (sectionEnergy A e r ≤ sectionEnergy A e c ↔ r ≤ c) := by
  let v := 4*(1/A-A)/(3*A)
  let w := -(6-4*(1/A-A)^2)/(4*A^2)
  let coef := fun p : ℝ × ℝ => p.2+c + p.1*v*(p.2^2+p.2*c+c^2) +
    p.1^2*w*(p.2+c)*(p.2^2+c^2)
  have cont : Continuous coef := by unfold coef; fun_prop
  have pos : ∀ᶠ e in 𝓝 (0:ℝ), ∀ r ∈ Icc 0 H, 0 < coef (e,r) :=
    isCompact_Icc.eventually_forall_of_forall_eventually (fun r hr =>
      cont.continuousAt.tendsto.eventually (Ioi_mem_nhds (show 0 < coef (0,r) by
        simpa [coef] using add_pos_of_nonneg_of_pos hr.1 hc)))
  filter_upwards [pos] with e he
  intro r hr
  have fac : sectionEnergy A e r-sectionEnergy A e c = (r-c)*coef (e,r) := by
    dsimp [sectionEnergy,correctedRadiusSq,radiusSq,third,fourth,coef,v,w]
    ring
  constructor
  · rw [← sub_nonneg (a := sectionEnergy A e r),fac,mul_nonneg_iff_of_pos_right (he r hr),sub_nonneg]
  · rw [← sub_nonpos (a := sectionEnergy A e r),fac]
    exact ⟨fun v => sub_nonpos.mp (nonpos_of_mul_nonpos_left v (he r hr)),
      fun v => mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr v) (he r hr).le⟩

private def amplitudeBand (A e l h H : ℝ) : Set (ℝ × ℝ) :=
  {z | ‖z‖ ≤ H ∧ sectionEnergy A e l ≤ correctedRadiusSq A e z ∧
    correctedRadiusSq A e z ≤ sectionEnergy A e h}

private theorem band_compact (A e l h H : ℝ) : IsCompact (amplitudeBand A e l h H) := by
  have cc : Continuous (correctedRadiusSq A e) := by unfold correctedRadiusSq radiusSq third fourth; fun_prop
  exact (isCompact_closedBall (0 : ℝ × ℝ) H).of_isClosed_subset
    ((isClosed_le continuous_norm continuous_const).inter
      ((isClosed_le continuous_const cc).inter (isClosed_le cc continuous_const)))
    (fun z hz => by simpa using hz.1)

private theorem band_estimates (A a l h b : ℝ) (ha : 0 < a) (hal : a < l) (hlh : l < h) (hhb : h < b)
    (growth : 0 < l^2 + 2*firstLyapunov A*(l^2)^2)
    (decay : h^2 + 2*firstLyapunov A*(h^2)^2 < 0) :
    ∀ᶠ e in 𝓝 (0:ℝ), ∀ z ∈ amplitudeBand A e l h (b+1),
      (correctedRadiusSq A e z = sectionEnergy A e l → 0 < normalizedRate A e z) ∧
      (correctedRadiusSq A e z = sectionEnergy A e h → normalizedRate A e z < 0) ∧
      (a^2 < radiusSq z ∧ radiusSq z < b^2 ∧ ‖z‖ < b+1) := by
  let W := fun p : ℝ × (ℝ × ℝ) => correctedRadiusSq A p.1 p.2
  let L := fun p : ℝ × (ℝ × ℝ) => sectionEnergy A p.1 l
  let U := fun p : ℝ × (ℝ × ℝ) => sectionEnergy A p.1 h
  let G := fun p : ℝ × (ℝ × ℝ) => normalizedRate A p.1 p.2
  let R := fun p : ℝ × (ℝ × ℝ) => radiusSq p.2
  have cw : Continuous W := by unfold W correctedRadiusSq radiusSq third fourth; fun_prop
  have cl : Continuous L := by unfold L sectionEnergy correctedRadiusSq radiusSq third fourth; fun_prop
  have cu : Continuous U := by unfold U sectionEnergy correctedRadiusSq radiusSq third fourth; fun_prop
  have cg : Continuous G := by
    unfold G normalizedRate radiusSq thirdX fourthX quadraticTerm cubicTerm
    fun_prop
  have cr : Continuous R := by unfold R radiusSq; fun_prop
  let Good := {p : ℝ × (ℝ × ℝ) | (W p ≠ L p ∨ 0 < G p) ∧ (W p ≠ U p ∨ G p < 0) ∧
    (W p < L p ∨ U p < W p ∨ (a^2 < R p ∧ R p < b^2 ∧ ‖p.2‖ < b+1))}
  have op : IsOpen Good := by
    unfold Good
    exact ((isOpen_ne_fun cw cl).union (isOpen_lt (continuous_const (y := (0:ℝ))) cg)).inter
      (((isOpen_ne_fun cw cu).union (isOpen_lt cg (continuous_const (y := (0:ℝ))))).inter
      ((isOpen_lt cw cl).union ((isOpen_lt cu cw).union ((isOpen_lt (continuous_const (y := a^2)) cr).inter
      ((isOpen_lt cr (continuous_const (y := b^2))).inter (isOpen_lt (continuous_snd (X := ℝ) (Y := ℝ × ℝ)).norm (continuous_const (y := b+1))))))))
  have base (z : ℝ × ℝ) : ((0:ℝ),z) ∈ Good := by
    change (_ ∨ _) ∧ (_ ∨ _) ∧ (_ ∨ _ ∨ _)
    simp only [W,L,U,G,R,correctedRadiusSq,sectionEnergy,normalizedRate,zero_mul,
      zero_pow (by decide : 2 ≠ 0),zero_pow (by decide : 3 ≠ 0),add_zero]
    have sq (r : ℝ) : radiusSq (0,-r) = r^2 := by simp [radiusSq]
    rw [sq,sq]
    refine ⟨or_iff_not_imp_left.mpr (fun e => by rw [not_not] at e; rwa [e]),
      or_iff_not_imp_left.mpr (fun e => by rw [not_not] at e; rwa [e]), ?_⟩
    by_cases lo : radiusSq z < l^2
    · exact Or.inl lo
    by_cases hi : h^2 < radiusSq z
    · exact Or.inr (Or.inl hi)
    have low := lt_of_lt_of_le (pow_lt_pow_left₀ hal ha.le (by decide : 2 ≠ 0)) (le_of_not_gt lo)
    have high := lt_of_le_of_lt (le_of_not_gt hi) (pow_lt_pow_left₀ hhb ((ha.trans hal).trans hlh).le (by decide : 2 ≠ 0))
    exact Or.inr (Or.inr ⟨low,high,by nlinarith [radius_controls_norm z, norm_nonneg z]⟩)
  have ev : ∀ᶠ e in 𝓝 (0:ℝ), ∀ z ∈ Metric.closedBall (0 : ℝ × ℝ) (b+1), (e,z) ∈ Good :=
    (isCompact_closedBall ..).eventually_forall_of_forall_eventually (fun z _ => op.mem_nhds (base z))
  filter_upwards [ev] with e hev
  intro z hz
  obtain ⟨hn,lo,hi⟩ := hz
  obtain ⟨g,d,s⟩ := hev z (by simpa using hn)
  exact ⟨fun eq => g.resolve_left (not_not.mpr eq),fun eq => d.resolve_left (not_not.mpr eq),
    (s.resolve_left lo.not_gt).resolve_left hi.not_gt⟩

private theorem local_periodic_band (hA : 0 < A) {a l h b : ℝ} (ha : 0 < a) (hal : a < l)
    (hlh : l < h) (hhb : h < b) (growth : 0 < l^2+2*firstLyapunov A*(l^2)^2)
    (decay : h^2+2*firstLyapunov A*(h^2)^2 < 0) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), ∃ γ T, IsPeriodicOrbit (velocity A (1+A^2+e^2)) γ T ∧
      ∀ t, a^2 < radiusSq (scaled A e (γ t)) ∧ radiusSq (scaled A e (γ t)) < b^2 := by
  have lp := ha.trans hal
  have hp := lp.trans hlh
  filter_upwards [(band_estimates A a l h b ha hal hlh hhb growth decay).filter_mono nhdsWithin_le_nhds,
    (section_order A (b+1) l lp).filter_mono nhdsWithin_le_nhds,
    (section_order A (b+1) h hp).filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin]
    with e est lower upper (he : 0 < e)
  let B := 1+A^2+e^2
  let D := amplitudeBand A e l h (b+1)
  let K := physical A e '' D
  have iffK (x : ℝ × ℝ) : x ∈ K ↔ scaled A e x ∈ D := by
    constructor
    · rintro ⟨p,hp,rfl⟩
      rwa [scaled_physical hA he]
    · intro hx
      exact ⟨_,hx,physical_scaled hA he x⟩
  have hK : IsCompact K := (band_compact ..).image (by unfold physical; fun_prop)
  obtain ⟨F,k,L,eq,lip,bound⟩ := bounded_extension hK A B
  obtain ⟨m⟩ := complete_model lip bound
  have inv : IsForwardInvariant m.flow K := by
    intro T hT x hx
    let z := fun t => m.flow t x
    let u := fun t => scaled A e (z t)
    have cz : Continuous z := m.flow.continuous continuous_id continuous_const
    have cu : Continuous u := by unfold u scaled; fun_prop
    have cc : IsClosed ((z ⁻¹' K) ∩ Icc 0 T) := (hK.isClosed.preimage cz).inter isClosed_Icc
    apply cc.Icc_subset_of_forall_mem_nhdsWithin (by simpa [z] using hx) _ (right_mem_Icc.mpr hT)
    rintro t ⟨ht,_⟩
    have mem := (iffK (z t)).1 ht
    have ⟨ins,out,_,_,hn⟩ := est (u t) mem
    have d := local_amplitude_equation hA he ((m.solves x t).congr_deriv (eq ht))
    have dir : HasDerivWithinAt (fun s => correctedRadiusSq A e (u s))
        (e^2*normalizedRate A e (u t)) (Ioi t) t := d.hasDerivWithinAt
    have el := stays_above dir mem.2.1 (fun et => mul_pos (sq_pos_of_pos he) (ins et.symm))
    have eu := stays_above dir.neg (neg_le_neg mem.2.2) (fun et =>
      neg_pos.mpr (mul_neg_of_pos_of_neg (sq_pos_of_pos he) (out (neg_injective et.symm))))
    have en : ∀ᶠ s in 𝓝[>] t, ‖u s‖ < b+1 := (cu.norm.continuousAt.eventually_lt_const hn).filter_mono nhdsWithin_le_nhds
    filter_upwards [en,el,eu] with s n' l' u'
    exact (iffK _).2 ⟨n'.le,l',neg_le_neg_iff.mp u'⟩
  have reg (p : ℝ × ℝ) (mem : p ∈ K) : F p ≠ 0 := by
    intro zero
    have p₀ := (velocity_zero_iff hA B p).mp ((eq mem).symm.trans zero)
    have z := (est _ ((iffK p).mp mem)).2.2.1
    rw [p₀] at z
    simp [B,scaled,radiusSq,not_lt_of_ge (sq_nonneg a)] at z
  have sec (y : ℝ) : y ∈ Icc (B/A+e*l/A) (B/A+e*h/A) ↔ (A,y) ∈ K ∧ B/A < y := by
    let r := A*(y-B/A)/e
    have sc : scaled A e (A,y) = (0,-r) := by simp [scaled,r,B,neg_mul,neg_div]
    have yr : y = B/A+e*r/A := by dsimp [r]; field_simp; ring
    have scale (c : ℝ) : y-(B/A+e*c/A) = e/A*(r-c) := by rw [yr]; ring
    have norm' (pos : 0 ≤ r) : ‖((0:ℝ),-r)‖ = r := by simp [Prod.norm_def,Real.norm_eq_abs,abs_of_nonneg pos,pos]
    have mul := div_pos he hA
    rw [iffK,sc]
    constructor
    · rintro ⟨low,high⟩
      have ll : l ≤ r := by have := (scale l).symm ▸ (sub_nonneg.mpr low); nlinarith [nonneg_of_mul_nonneg_right this mul]
      have uu : r ≤ h := by have := (scale h).symm ▸ (sub_nonpos.mpr high); nlinarith [nonpos_of_mul_nonpos_right this mul]
      have range' : r ∈ Icc 0 (b+1) := ⟨lp.le.trans ll,by linarith⟩
      exact ⟨⟨(norm' range'.1).trans_le range'.2,((lower r range').1).2 ll,
        ((upper r range').2).2 uu⟩,by linarith [div_pos (mul_pos he lp) hA]⟩
    · rintro ⟨⟨hn,lo,hi⟩,above⟩
      have rp : 0 < r := div_pos (mul_pos hA (sub_pos.mpr above)) he
      have hr : r ∈ Icc 0 (b+1) := ⟨rp.le,(norm' rp.le) ▸ hn⟩
      have ll := ((lower r hr).1).1 lo
      have uu := ((upper r hr).2).1 hi
      exact ⟨sub_nonneg.mp ((scale l) ▸ mul_nonneg mul.le (sub_nonneg.mpr ll)),
        sub_nonpos.mp ((scale h) ▸ mul_nonpos_of_nonneg_of_nonpos mul.le (sub_nonpos.mpr uu))⟩
  obtain ⟨γ,T,per,inside⟩ := cycle_of_section hA m lip.continuous hK inv reg eq
    (l := B/A+e*l/A) (h := B/A+e*h/A) (by gcongr) sec
  exact ⟨γ,T,per,fun t => ⟨(est _ ((iffK _).1 (inside ⟨t,rfl⟩))).2.2.1,
    (est _ ((iffK _).1 (inside ⟨t,rfl⟩))).2.2.2.1⟩⟩

/-- Radius in the fixed linear rotation coordinates centered at the moving steady state. -/
def amplitude (A B : ℝ) (z : ℝ × ℝ) :=
  Real.sqrt ((z.1-A)^2+(-A*((z.1-A)+(z.2-B/A)))^2)

def amplitudeFactor (A : ℝ) := (Real.sqrt (2*(-firstLyapunov A)))⁻¹

/-- For every bracket around the predicted leading amplitude and every
sufficiently small positive excess, a periodic orbit of the original field
lies in that bracket throughout its period, in units of the square root of
the excess. -/
theorem local_cycle_amplitude (hA : 0 < A) {a b : ℝ} (ha : 0 < a)
    (hl : a < amplitudeFactor A) (hu : amplitudeFactor A < b) :
    ∀ᶠ B in 𝓝[>] (1+A^2), ∃ γ T, IsPeriodicOrbit (velocity A B) γ T ∧
      ∀ t, a * Real.sqrt (B-(1+A^2)) < amplitude A B (γ t) ∧
        amplitude A B (γ t) < b * Real.sqrt (B-(1+A^2)) := by
  have hc := neg_pos.mpr (supercritical_crossing hA).2
  let s := 2*(-firstLyapunov A)
  have hs : 0 < s := by dsimp [s]; positivity
  have rpos : 0 < amplitudeFactor A := inv_pos.mpr (Real.sqrt_pos.mpr hs)
  have root : s*(amplitudeFactor A)^2 = 1 := by
    unfold amplitudeFactor
    rw [inv_pow,Real.sq_sqrt hs.le,mul_inv_cancel₀ hs.ne']
  obtain ⟨l,al,lr⟩ := exists_between hl
  obtain ⟨h,rh,hb⟩ := exists_between hu
  have lpos := ha.trans al
  have hpos := rpos.trans rh
  have growth : 0 < l^2+2*firstLyapunov A*(l^2)^2 := by
    have h := mul_lt_mul_of_pos_left (pow_lt_pow_left₀ lr lpos.le (by decide : 2 ≠ 0)) hs
    rw [root] at h
    dsimp [s] at h
    linarith only [mul_pos (sq_pos_of_pos lpos) (sub_pos.mpr h)]
  have decay : h^2+2*firstLyapunov A*(h^2)^2 < 0 := by
    have he := mul_lt_mul_of_pos_left (pow_lt_pow_left₀ rh rpos.le (by decide : 2 ≠ 0)) hs
    rw [root] at he
    dsimp [s] at he
    linarith only [mul_pos (sq_pos_of_pos hpos) (sub_pos.mpr he)]
  have sqrtLim : Tendsto (fun B : ℝ => Real.sqrt (B-(1+A^2))) (𝓝[>] (1+A^2)) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,Filter.mem_of_superset self_mem_nhdsWithin (fun _ h => Real.sqrt_pos.mpr (sub_pos.mpr h))⟩
    have h := (continuous_id.sub (continuous_const (y := 1+A^2))).sqrt.continuousAt (x := 1+A^2)
    simpa using h.tendsto.mono_left nhdsWithin_le_nhds
  filter_upwards [sqrtLim.eventually (local_periodic_band hA ha al (lr.trans rh) hb growth decay),
    self_mem_nhdsWithin] with B ⟨γ,T,per,band⟩ (hB : 1+A^2 < B)
  let e := Real.sqrt (B-(1+A^2))
  have he : 0 < e := Real.sqrt_pos.mpr (sub_pos.mpr hB)
  have be : 1+A^2+e^2 = B := by dsimp [e]; rw [Real.sq_sqrt (sub_pos.mpr hB).le]; ring
  refine ⟨γ,T,be ▸ per,fun t => ?_⟩
  have eq : amplitude A B (γ t) = e*Real.sqrt (radiusSq (scaled A e (γ t))) := by
    unfold amplitude scaled radiusSq
    rw [be,div_pow,div_pow,← add_div,Real.sqrt_div (by positivity),Real.sqrt_sq he.le,
      ← mul_div_assoc, mul_div_cancel_left₀ _ he.ne']
  rw [eq]
  have ht := band t
  have l' := (Real.lt_sqrt ha.le).2 ht.1
  have u' := (Real.sqrt_lt' (hpos.trans hb)).2 ht.2
  exact ⟨by change a*e < _; linarith only [mul_lt_mul_of_pos_left l' he],
    by change _ < b*e; linarith only [mul_lt_mul_of_pos_left u' he]⟩

private def squareRadial (A B s : ℝ) := 2*s*(halfTrace A B+firstLyapunov A*s)

private theorem square_radial_ode {γ : ℝ → ℝ × ℝ} {t : ℝ}
    (h : HasDerivAt γ (normalField A B (γ t)) t) :
    HasDerivAt (fun s => radiusSq (γ s)) (squareRadial A B (radiusSq (γ t))) t := by
  have x := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t h
  have y := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t h
  apply ((x.pow 2).add (y.pow 2)).congr_deriv
  dsimp [squareRadial,normalField,radiusSq]
  ring

theorem normal_cycle_unique (hA : 0 < A) (hB : 1+A^2 < B) {γ : ℝ → ℝ × ℝ} {T : ℝ}
    (per : IsPeriodicOrbit (normalField A B) γ T) :
    range γ = {z | radiusSq z = cycleRadius A B ^ 2} := by
  let s := fun t => radiusSq (γ t)
  have d (t : ℝ) := square_radial_ode (per.trajectory t)
  have const := ScalarFlows.periodic_trajectory_constant (f := squareRadial A B) convex_univ
    (by unfold squareRadial; fun_prop) d (fun _ => trivial) per.positive (per.periodic.comp radiusSq)
  have sz : s 0 ≠ 0 := by
    intro hz
    have vanish (t : ℝ) : γ t = 0 := by
      have e := (const t).trans hz
      unfold radiusSq at e
      apply Prod.ext <;> dsimp <;> nlinarith [sq_nonneg (γ t).1,sq_nonneg (γ t).2]
    obtain ⟨u,v,ne⟩ := per.nonconstant
    exact ne ((vanish u).trans (vanish v).symm)
  have flat : s = fun _ => s 0 := funext const
  have dz : squareRadial A B (s 0) = 0 := (d 0).unique
    (show HasDerivAt s 0 0 from flat.symm ▸ hasDerivAt_const (0:ℝ) (s 0))
  have rate := (mul_eq_zero.mp dz).resolve_left (mul_ne_zero two_ne_zero sz)
  have hr := (cycleRadius_scaling hA hB).1
  have other := (mul_eq_zero.mp (((cycleRadius_scaling hA hB).2.2 _ hr).2 rfl)).resolve_left hr.ne'
  have eqR : s 0 = cycleRadius A B^2 := by
    apply mul_left_cancel₀ (supercritical_crossing hA).2.ne
    linarith only [rate,other]
  let η := fun t : ℝ => γ (-t/A)
  have osc : FirstIntegrals.IsTrajectory FirstIntegrals.oscillatorField η := by
    intro t
    have dt : HasDerivAt (fun t : ℝ => -t/A) (-1/A) t := (hasDerivAt_id t).neg.div_const A
    apply ((per.trajectory (-t/A)).scomp t dt).congr_deriv
    have zero : halfTrace A B + firstLyapunov A * radiusSq (γ (-t/A)) = 0 := (const _) ▸ rate
    change (-1/A) • ( (halfTrace A B + firstLyapunov A * radiusSq (γ (-t/A))) * _ - _,
      _ + (halfTrace A B + firstLyapunov A * radiusSq (γ (-t/A))) * _ ) = _
    rw [zero]
    apply Prod.ext <;> dsimp [FirstIntegrals.oscillatorField,η] <;> field_simp <;> ring
  have re : range η = range γ := by
    apply Subset.antisymm (by rintro _ ⟨t,rfl⟩; exact ⟨_,rfl⟩)
    rintro _ ⟨t,rfl⟩
    exact ⟨-t*A,by simp [η,hA.ne']⟩
  rw [← re, FirstIntegrals.oscillator_orbit_eq_level osc]
  ext z
  change radiusSq z / 2 = radiusSq (η 0) / 2 ↔ _
  have ini : radiusSq (η 0) = cycleRadius A B^2 := by simpa [η,s] using eqR
  rw [ini]
  simp

/-- The autocatalytic contribution to the direct x-slope at fixed y is 2B
at equilibrium, opposing first-order removal at slope -(B+1). -/
theorem autocatalytic_gain (hA : 0 < A) (B : ℝ) :
    HasDerivAt (fun x : ℝ => x^2*(B/A)) (2*B) A ∧
    HasDerivAt (fun x => field A B ![x,B/A] 0) (B-1) A := by
  have d := ((hasDerivAt_id A).pow 2).mul_const (B/A)
  have r : HasDerivAt (fun x : ℝ => x^2*(B/A)) (2*B) A := d.congr_deriv (by dsimp; field_simp)
  refine ⟨r,?_⟩
  apply (((hasDerivAt_const A A).sub ((hasDerivAt_id A).const_mul (B+1))).add r).congr_deriv
  ring

/-- Trace of the concentration Jacobian at an arbitrary point. -/
def divergenceAt (B : ℝ) (z : ℝ × ℝ) := -(B+1)+2*z.1*z.2-z.1^2

private def logDensity (A e : ℝ) (z : ℝ × ℝ) :=
  let h := 1/A-A
  let m := (-3-2*h/A)/2
  e*(-2/A*z.1-2*h/A*z.2) + e^2*(z.1^2/A^2 - m/A*z.1*z.2)

private def weightedDivergence (A e : ℝ) (z : ℝ × ℝ) :=
  let m := (-3-2*(1/A-A)/A)/2
  let d := 2*z.1/A^2-m/A*z.2
  let q := quadraticTerm A z.1 z.2
  let c := cubicTerm A z.1 z.2
  1+4*firstLyapunov A*radiusSq z +
    e*(2*z.1/A - 2/A*c + d*q) + e^2*(-2/A*(z.1^2/A)+d*c) + e^3*d*(z.1^2/A)

private theorem density_derivative (hA : 0 < A) {e : ℝ} (he : 0 < e) {γ : ℝ → ℝ × ℝ} {t : ℝ}
    (sol : HasDerivAt γ (velocity A (1+A^2+e^2) (γ t)) t) :
    HasDerivAt (fun s => logDensity A e (scaled A e (γ s)))
      (e^2*weightedDivergence A e (scaled A e (γ t))-divergenceAt (1+A^2+e^2) (γ t)) t := by
  let z := scaled A e (γ t)
  have hd := hasDerivWithinAt_univ.mp (scaled_derivative hA he sol.hasDerivWithinAt)
  have dx := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hd
  have dy := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hd
  let m := (-3-2*(1/A-A)/A)/2
  apply ((((dx.const_mul (-2/A)).sub (dy.const_mul (2*(1/A-A)/A))).const_mul e).add
    ((((dx.pow 2).div_const (A^2)).sub ((dx.const_mul (m/A)).mul dy)).const_mul (e^2))).congr_deriv
  let w := scaledVelocity A e z
  change e*((-2/A)*w.1 - (2*(1/A-A)/A)*w.2) +
    e^2*((2*z.1^(2-1)*w.1)/A^2 - ((m/A)*w.1*z.2+(m/A)*z.1*w.2)) =
    e^2*weightedDivergence A e z-divergenceAt (1+A^2+e^2) (γ t)
  have back := physical_scaled hA he (γ t)
  change physical A e z = γ t at back
  -- Express the physical trace in the same affine coordinates as the density.
  have trace : divergenceAt (1+A^2+e^2) (γ t) = divergenceAt (1+A^2+e^2) (physical A e z) :=
    congrArg _ back.symm
  rw [trace]
  dsimp only [w,scaledVelocity, weightedDivergence, divergenceAt, physical, radiusSq, quadraticTerm,
    cubicTerm, m]
  rw [firstLyapunov_value hA]
  field_simp
  ring

private theorem negative_weighted_divergence (hA : 0 < A) :
    ∀ᶠ e in 𝓝 (0:ℝ), ∀ z : ℝ × ℝ,
      (3*amplitudeFactor A/4)^2 ≤ radiusSq z → radiusSq z ≤ (2*amplitudeFactor A)^2 →
      weightedDivergence A e z < -(1/16) := by
  let R := amplitudeFactor A
  have hc := neg_pos.mpr (supercritical_crossing hA).2
  have hR : 0 < R := inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))
  have root : 2*(-firstLyapunov A)*R^2 = 1 := by
    dsimp [R,amplitudeFactor]; rw [inv_pow,Real.sq_sqrt (by positivity), mul_inv_cancel₀ (by positivity)]
  let K := {z : ℝ × ℝ | (3*R/4)^2 ≤ radiusSq z ∧ radiusSq z ≤ (2*R)^2}
  have cr : Continuous radiusSq := by unfold radiusSq; fun_prop
  have compact : IsCompact K := (isCompact_closedBall (0 : ℝ × ℝ) (2*R)).of_isClosed_subset
    ((isClosed_le continuous_const cr).inter (isClosed_le cr continuous_const)) (fun z hz => by
      rw [Metric.mem_closedBall,dist_zero_right]
      have hi : radiusSq z ≤ (2*R)^2 := hz.2
      nlinarith [radius_controls_norm z,norm_nonneg z])
  have cc : Continuous (fun p : ℝ × (ℝ × ℝ) => weightedDivergence A p.1 p.2) := by
    unfold weightedDivergence radiusSq quadraticTerm cubicTerm
    fun_prop
  have eq (z : ℝ × ℝ) : weightedDivergence A 0 z = 1+4*firstLyapunov A*radiusSq z := by
    simp [weightedDivergence]
  have h := compact.eventually_forall_of_forall_eventually (P := fun e z => weightedDivergence A e z < -(1/16))
    (fun z hz => cc.continuousAt.eventually_lt_const (show weightedDivergence A 0 z < -(1/16) by
      rw [eq]
      have lo : (3*R/4)^2 ≤ radiusSq z := hz.1
      linarith only [mul_le_mul_of_nonpos_left lo (supercritical_crossing hA).2.le,root]))
  exact h.mono fun _ hw z lo hi => hw z ⟨lo,hi⟩

private theorem amplitude_scaled (A : ℝ) {e : ℝ} (he : 0 < e) (z : ℝ × ℝ) :
    amplitude A (1+A^2+e^2) z = e*Real.sqrt (radiusSq (scaled A e z)) := by
  unfold amplitude scaled radiusSq
  rw [div_pow,div_pow,← add_div,Real.sqrt_div (by positivity),Real.sqrt_sq he.le,
    ← mul_div_assoc,mul_div_cancel_left₀ _ he.ne']

/-- The planar transverse Floquet multiplier, expressed as the exponential
of the integrated divergence over a full turn. -/
def transverseMultiplier (B : ℝ) (γ : ℝ → ℝ × ℝ) (T : ℝ) :=
  Real.exp (∫ t in (0:ℝ)..T, divergenceAt B (γ t))

/-- The branch born at onset has strictly contracting transverse multiplier
as well as the physical square-root amplitude, uniformly in the phase. -/
theorem attracting_hopf_branch (hA : 0 < A) {a b : ℝ} (ha : 0 < a)
    (hl : a < amplitudeFactor A) (hu : amplitudeFactor A < b) :
    ∀ᶠ B in 𝓝[>] (1+A^2), ∃ γ T, IsPeriodicOrbit (velocity A B) γ T ∧
      0 < transverseMultiplier B γ T ∧ transverseMultiplier B γ T < 1 ∧
      ∀ t, a*Real.sqrt (B-(1+A^2)) < amplitude A B (γ t) ∧
        amplitude A B (γ t) < b*Real.sqrt (B-(1+A^2)) := by
  let R := amplitudeFactor A
  have hneg := neg_pos.mpr (supercritical_crossing hA).2
  have hR : 0 < R := inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))
  let l := max a (3*R/4)
  let u := min b (2*R)
  have lh : l < R := max_lt hl (by linarith)
  have uh : R < u := lt_min hu (by linarith)
  have lim : Tendsto (fun B : ℝ => Real.sqrt (B-(1+A^2))) (𝓝[>] (1+A^2)) (𝓝 0) := by
    have cc := (continuous_id.sub (continuous_const (y := 1+A^2))).sqrt.continuousAt (x := 1+A^2)
    simpa using cc.tendsto.mono_left nhdsWithin_le_nhds
  filter_upwards [local_cycle_amplitude hA (ha.trans_le (le_max_left ..)) lh uh,
    lim.eventually (negative_weighted_divergence hA),self_mem_nhdsWithin] with B ⟨γ,T,per,band⟩ neg (hB : 1+A^2 < B)
  let e := Real.sqrt (B-(1+A^2))
  have he : 0 < e := Real.sqrt_pos.mpr (sub_pos.mpr hB)
  have be : 1+A^2+e^2 = B := by dsimp [e]; rw [Real.sq_sqrt (sub_pos.mpr hB).le]; ring
  have inband (t : ℝ) := band t
  have wd (t : ℝ) : weightedDivergence A e (scaled A e (γ t)) < -(1/16) := by
    have amp := amplitude_scaled A he (γ t)
    rw [be] at amp
    obtain ⟨lb,ub⟩ := band t
    change l*e < _ at lb
    change _ < u*e at ub
    rw [amp,mul_comm e] at lb ub
    have low := (le_max_right a (3*R/4)).trans_lt ((mul_lt_mul_iff_left₀ he).mp lb)
    have high := ((mul_lt_mul_iff_left₀ he).mp ub).trans_le (min_le_right b (2*R))
    exact neg _ ((Real.lt_sqrt (by positivity)).1 low).le ((Real.sqrt_lt' (by positivity)).1 high).le
  let H := fun t => logDensity A e (scaled A e (γ t))
  let V := fun t => divergenceAt B (γ t)
  let G := fun t => e^2*weightedDivergence A e (scaled A e (γ t))
  have cg : Continuous γ := continuous_iff_continuousAt.mpr (fun t => (per.trajectory t).continuousAt)
  have cV : Continuous V := by unfold V divergenceAt; fun_prop
  have cG : Continuous G := by
    unfold G weightedDivergence radiusSq quadraticTerm cubicTerm scaled
    fun_prop
  have deriv (t : ℝ) : HasDerivAt H (G t - V t) t := by
    have d := density_derivative hA he (show HasDerivAt γ (velocity A (1+A^2+e^2) (γ t)) t by
      rw [be]; exact per.trajectory t)
    rwa [be] at d
  have same := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0:ℝ)) (b := T)
    (fun t _ => deriv t) ((cG.sub cV).intervalIntegrable ..)
  have finish : H T = H 0 := by unfold H; rw [show γ T = γ 0 by simpa using per.periodic 0]
  rw [intervalIntegral.integral_sub (cG.intervalIntegrable ..) (cV.intervalIntegrable ..),finish,sub_self,
    sub_eq_zero] at same
  have bound := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) per.positive.le
    (cG.intervalIntegrable 0 T) (intervalIntegrable_const (c := e^2*(-(1/16)))) (fun t _ =>
      mul_le_mul_of_nonneg_left (wd t).le (sq_nonneg e))
  have exponent : (∫ t in (0:ℝ)..T, V t) < 0 := by
    rw [← same]
    apply bound.trans_lt
    simp only [intervalIntegral.integral_const,sub_zero,smul_eq_mul]
    exact mul_neg_of_pos_of_neg per.positive (mul_neg_of_pos_of_neg (sq_pos_of_pos he) (by norm_num))
  refine ⟨γ,T,per,Real.exp_pos _,Real.exp_lt_one_iff.mpr exponent,fun t => ?_⟩
  exact ⟨(mul_le_mul_of_nonneg_right (le_max_left ..) he.le).trans_lt (inband t).1,
    (inband t).2.trans_le (mul_le_mul_of_nonneg_right (min_le_left ..) he.le)⟩

private def tangentVelocity (B : ℝ) (z w : ℝ × ℝ) : ℝ × ℝ :=
  ((-(B+1)+2*z.1*z.2)*w.1+z.1^2*w.2,(B-2*z.1*z.2)*w.1-z.1^2*w.2)

private theorem velocity_along {z : ℝ → ℝ × ℝ} {w : ℝ × ℝ} {t : ℝ} (hd : HasDerivAt z w t) (A B : ℝ) :
    HasDerivAt (fun s => velocity A B (z s)) (tangentVelocity B (z t) w) t := by
  have x := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hd
  have y := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hd
  have q := (x.pow 2).mul y
  apply ((((hasDerivAt_const t A).sub (x.const_mul (B+1))).add q).prodMk ((x.const_mul B).sub q)).congr_deriv
  apply Prod.ext <;> dsimp [tangentVelocity] <;> ring

private theorem tangent_is_derivative (A B : ℝ) (z w : ℝ × ℝ) :
    fderiv ℝ (velocity A B) z w = tangentVelocity B z w := by
  have diff : Differentiable ℝ (velocity A B) := by
    change Differentiable ℝ (fun z : ℝ × ℝ => (A-(B+1)*z.1+z.1^2*z.2,B*z.1-z.1^2*z.2))
    fun_prop
  have line : HasDerivAt (fun u : ℝ => z+u • w) w 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const w).const_add z
  have d := (diff z).hasFDerivAt.comp_hasDerivAt_of_eq (f := fun u : ℝ => z+u • w) 0 line (by simp)
  simpa using d.unique (velocity_along line A B)

private def orientedArea (v w : ℝ × ℝ) := v.1*w.2-v.2*w.1

/-- Signed transverse displacement of a genuine variational solution is
multiplied by the stated Floquet multiplier after one circuit. The
tangential velocity returns to its initial value. -/
theorem transverse_variation_after_period {γ η : ℝ → ℝ × ℝ} {T : ℝ}
    (per : IsPeriodicOrbit (velocity A B) γ T)
    (variation : ∀ t, HasDerivAt η (fderiv ℝ (velocity A B) (γ t) (η t)) t) :
    orientedArea (velocity A B (γ 0)) (η T) =
      transverseMultiplier B γ T * orientedArea (velocity A B (γ 0)) (η 0) := by
  let W := fun t => orientedArea (velocity A B (γ t)) (η t)
  let D := fun t => divergenceAt B (γ t)
  have dW (t : ℝ) : HasDerivAt W (D t*W t) t := by
    have v := velocity_along (per.trajectory t) A B
    have w := (variation t).congr_deriv (tangent_is_derivative ..)
    have x (p : ℝ × ℝ) := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := p)
    have y (p : ℝ × ℝ) := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := p)
    apply ((((x _).comp_hasDerivAt t v).mul ((y _).comp_hasDerivAt t w)).sub
      (((y _).comp_hasDerivAt t v).mul ((x _).comp_hasDerivAt t w))).congr_deriv
    dsimp [W,D,orientedArea,divergenceAt,tangentVelocity]
    ring
  have cont : Continuous γ := continuous_iff_continuousAt.mpr (fun t => (per.trajectory t).continuousAt)
  have cd : Continuous D := by unfold D divergenceAt; fun_prop
  let I := fun t => ∫ s in (0:ℝ)..t, D s
  have dI (t : ℝ) : HasDerivAt I (D t) t := intervalIntegral.integral_hasDerivAt_right
    (cd.intervalIntegrable ..) cd.aestronglyMeasurable.stronglyMeasurableAtFilter cd.continuousAt
  let ratio := fun t => W t / Real.exp (I t)
  have dr (t : ℝ) : HasDerivAt ratio 0 t :=
    ((dW t).div (dI t).exp (Real.exp_pos _).ne').congr_deriv (by ring)
  have eq := is_const_of_deriv_eq_zero (fun t => (dr t).differentiableAt) (fun t => (dr t).deriv) T 0
  change W T / Real.exp (I T) = W 0 / Real.exp (I 0) at eq
  rw [show I 0 = 0 by simp [I],Real.exp_zero,div_one,div_eq_iff (Real.exp_pos _).ne'] at eq
  rw [mul_comm]
  simpa only [W,I,D,transverseMultiplier,show γ T = γ 0 by simpa using per.periodic 0] using eq

private theorem energy_controls_distance (hA : 0 < A) (B : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ d > (0 : ℝ), ∀ z : ℝ × ℝ, localEnergy A B z < d → dist z (A,B/A) < ε := by
  refine ⟨min (ε^2/32) (A^2*ε^2/16),lt_min (by positivity) (by positivity),fun z hz => ?_⟩
  let u := z.1-A
  let v := z.1+z.2-(A+B/A)
  have lb := energy_lower A (B-(1+A^2)) u v
  change u^2/2+A^2*v^2 ≤ localEnergy A B z at lb
  obtain ⟨lo,hi⟩ := lt_min_iff.mp hz
  have hu : |u| < ε/2 := by
    nlinarith only [lb,lo,sq_abs u,abs_nonneg u,hε,mul_nonneg (sq_nonneg A) (sq_nonneg v)]
  have vv : v^2 < ε^2/16 := by
    apply lt_of_mul_lt_mul_left (a := A^2) _ (sq_nonneg A)
    linarith only [lb,hi,sq_nonneg u]
  have hv : |v| < ε/2 := by nlinarith only [vv,sq_abs v,abs_nonneg v,hε]
  rw [Prod.dist_eq,max_lt_iff]
  refine ⟨show |u| < ε by linarith, ?_⟩
  change |z.2-B/A| < ε
  rw [show z.2-B/A = v-u by dsimp [u,v]; ring]
  linarith only [abs_sub v u,hu,hv]

/-- Lyapunov stability for every finite nonlinear solution and attraction
for every forward solution starting in a common neighborhood. Existence of
a global forward solution holds throughout that neighborhood. -/
theorem nonlinear_asymptotic_stability (hA : 0 < A) (hB : 0 < B) (below : B < 1+A^2) :
    let p := (A,B/A)
    (∀ ε > (0 : ℝ), ∃ U ∈ 𝓝 p, ∀ {T : ℝ} {z : ℝ → ℝ × ℝ}, z 0 ∈ U →
      FirstIntegrals.IsTrajectoryOn (velocity A B) z (Icc 0 T) →
      ∀ t ∈ Icc 0 T, dist (z t) p < ε) ∧
    ∃ U ∈ 𝓝 p, ∀ x ∈ U, (∃ z : ℝ → ℝ × ℝ, z 0 = x ∧
      ∀ t ≥ 0, HasDerivAt z (velocity A B (z t)) t) ∧
      ∀ z : ℝ → ℝ × ℝ, z 0 = x → FirstIntegrals.IsTrajectoryOn (velocity A B) z (Ici 0) →
        Tendsto z atTop (𝓝 p) := by
  obtain ⟨c,hc,k,hk,est⟩ := nonlinear_sink hA below
  have zero := (energy_zero_iff hA B (A,B/A)).2 rfl
  have near {v : ℝ} (hv : 0 < v) : localEnergy A B ⁻¹' Iio v ∈ 𝓝 (A,B/A) :=
    (continuous_energy A B).continuousAt.preimage_mem_nhds (Iio_mem_nhds (zero ▸ hv))
  dsimp only
  constructor
  · intro ε hε
    obtain ⟨d,hd,small⟩ := energy_controls_distance hA B hε
    refine ⟨_,near (lt_min hc hd),fun {T} {z} hi sol t ht => small _ ?_⟩
    change localEnergy A B (z 0) < min c d at hi
    have lp := energy_lower A (B-(1+A^2)) ((z 0).1-A) ((z 0).1+(z 0).2-(A+B/A))
    have hn : 0 ≤ localEnergy A B (z 0) := le_trans (by positivity) lp
    have exp := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hk.le) ht.1)
    exact (est sol (lt_min_iff.mp hi).1.le t ht).trans_lt
      ((mul_le_of_le_one_right hn exp).trans_lt (lt_min_iff.mp hi).2)
  · let P := positiveTrap hA hB
    refine ⟨_,inter_mem (mem_interior_iff_mem_nhds.mp (steadyState_interior hA hB P)) (near hc),?_⟩
    rintro x ⟨hx,hE⟩
    obtain ⟨z,hi,_,sol⟩ := forward_existence P hx
    refine ⟨⟨z,hi,sol⟩,fun z hz sol => Metric.tendsto_nhds.mpr fun ε hε => ?_⟩
    obtain ⟨d,hd,small⟩ := energy_controls_distance hA B hε
    have lim : Tendsto (fun t : ℝ => localEnergy A B x*Real.exp (-(k*t))) atTop (𝓝 0) := by
      simpa [Function.comp_def] using (Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_id.const_mul_atTop hk)).const_mul (localEnergy A B x)
    filter_upwards [eventually_ge_atTop (0:ℝ), lim.eventually (Iio_mem_nhds hd)] with t ht h
    apply small
    have bound := est (T := t) (z := z) (fun u hu => (sol u hu.1).mono Icc_subset_Ici_self)
      (hz ▸ (show localEnergy A B x < c from hE).le) t (right_mem_Icc.mpr ht)
    rw [hz,neg_mul] at bound
    exact bound.trans_lt h

/-- A fixed neighborhood is left by every forward trajectory other than
the steady state, even for initial concentrations arbitrarily close to it. -/
theorem nonlinear_source_escape (hA : 0 < A) (above : 1+A^2 < B) :
    ∃ U ∈ 𝓝 (A,B/A), ∀ {z : ℝ → ℝ × ℝ}, z 0 ≠ (A,B/A) →
      FirstIntegrals.IsTrajectoryOn (velocity A B) z (Ici 0) → ∃ t ≥ (0 : ℝ), z t ∉ U := by
  obtain ⟨c,hc,k,hk,est⟩ := nonlinear_energy_estimate hA (σ := 1) (by linarith)
  have zero := (energy_zero_iff hA B (A,B/A)).2 rfl
  refine ⟨_,(continuous_energy A B).continuousAt.preimage_mem_nhds (Iio_mem_nhds (zero ▸ hc)),?_⟩
  intro z hne sol
  by_contra! hall
  let E := fun t => localEnergy A B (z t)
  have deriv (t : ℝ) (ht : 0 ≤ t) := energy_derivative hA (sol t ht)
  have lb (t : ℝ) : 0 ≤ E t := le_trans (by positivity)
    (energy_lower A (B-(1+A^2)) ((z t).1-A) ((z t).1+(z t).2-(A+B/A)))
  have epos : 0 < E 0 := lt_of_le_of_ne (lb 0) (fun eq => hne ((energy_zero_iff hA B _).1 eq.symm))
  have rate (t : ℝ) (ht : 0 ≤ t) : k*E t ≤ energyRate A B (z t).1 ((z t).1-A) ((z t).1+(z t).2-(A+B/A)) := by
    simpa using est (z t) (show E t < c from hall t ht).le
  have ce : ContinuousOn E (Ici 0) := fun t ht => (deriv t ht).continuousWithinAt
  have mono : MonotoneOn E (Ici 0) := monotoneOn_of_deriv_nonneg (convex_Ici _) ce
    (fun t ht => (deriv t (interior_subset ht)).differentiableWithinAt.mono interior_subset) (by
      intro t ht
      rw [interior_Ici] at ht
      exact (mul_nonneg hk.le (lb t)).trans ((rate t ht.le).trans_eq
        ((deriv t ht.le).hasDerivAt (Ici_mem_nhds ht)).deriv.symm))
  let g := fun t => E t-t*(k*E 0)
  have dg (t : ℝ) (ht : 0 ≤ t) := (deriv t ht).sub (((hasDerivAt_id t).mul_const (k*E 0)).hasDerivWithinAt)
  have mg : MonotoneOn g (Ici 0) := monotoneOn_of_deriv_nonneg (convex_Ici _) (ce.sub (by fun_prop))
    (fun t ht => (dg t (interior_subset ht)).differentiableWithinAt.mono interior_subset) (by
      intro t ht
      rw [interior_Ici] at ht
      apply le_trans _ (le_of_eq ((dg t ht.le).hasDerivAt (Ici_mem_nhds ht)).deriv.symm)
      linarith only [rate t ht.le,mul_le_mul_of_nonneg_left (mono (a := 0) (b := t) self_mem_Ici (show 0 ≤ t from ht.le) ht.le) hk.le])
  let t := c/(k*E 0)
  have ht : 0 ≤ t := (div_pos hc (mul_pos hk epos)).le
  have h := mg self_mem_Ici ht ht
  change E 0-0*_ ≤ E t-t*(k*E 0) at h
  rw [div_mul_cancel₀ c (mul_pos hk epos).ne'] at h
  linarith only [h,show E t < c from hall t ht,epos]

/-- Both characteristic exponents have the same strict real-part sign on
either side of onset, including outside the complex-pair interval. -/
theorem spectrum_sides (hA : 0 < A) {z : ℂ}
    (hz : Module.End.HasEigenvalue (LinearSystems.complexify (jacobian A B)).toLin' z) :
    (B < 1+A^2 → z.re < 0) ∧ (1+A^2 < B → 0 < z.re) :=
  ⟨fun h => (LinearSystems.asymptoticallyStable_iff_spectrum _).1
    ((linearized_asymptoticallyStable_iff hA B).2 h) z hz, fun h => eigenvalue_re_pos hA h hz⟩

theorem normal_radial_stability (hA : 0 < A) (hB : 1+A^2 < B) :
    LocallyAsymptoticallyStableWithin univ (ScalarFlows.scalarField (radial A B))
      (fun _ => cycleRadius A B) := by
  let R := cycleRadius A B
  have hr : 0 < R := (cycleRadius_scaling hA hB).1
  have root := ((cycleRadius_scaling hA hB).2.2 R hr).2 rfl
  have cond := (mul_eq_zero.mp root).resolve_left hr.ne'
  have d : HasDerivAt (radial A B) (-(B-(1+A^2))) R := by
    have x := hasDerivAt_id R
    apply (x.mul (((x.pow 2).const_mul (firstLyapunov A)).const_add (halfTrace A B))).congr_deriv
    dsimp
    unfold halfTrace at cond ⊢
    linarith only [cond]
  exact ScalarFlows.asymptoticallyStable_of_deriv_neg (D := univ) univ_mem
    (radial_smooth A B).continuousOn root d (neg_lt_zero.mpr (sub_pos.mpr hB))

end ChemPaperLib.Kinetics.OscillatoryInstability
