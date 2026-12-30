module

public import Chemlib.Kinetics.Autocatalysis
public import Chemlib.Dynamics.Brusselator
public import FormalChem.Dynamics.PoincareBendixson
public import Chemlib.Dynamics.LogisticGrowth

/-!
# Brusselator equilibrium, onset and the cubic normal form

## Physical Scope
- Quantities use the units and types declared by this module.
- Positivity and regularity hypotheses mark its admissible regime.
- Equations follow the stated coordinates and constitutive conventions.
- Results cover the finite or asymptotic regime in their hypotheses.
- Behavior outside those hypotheses is not inferred by these results.
-/

@[expose] public section

noncomputable section

namespace FormalChem.Kinetics.OscillatoryInstability

open Chemlib.Dynamics FormalChem.Dynamics Brusselator Set Filter Topology
open Chemlib.Kinetics
open scoped NNReal

/-- Parameter assumptions for the Brusselator. -/
abbrev BrusselatorNormalFormModel := Brusselator.BrusselatorParameters

/-- The positive steady state is the unique zero, and its concentration
Jacobian is the derivative of the original polynomial field. -/
theorem positive_equilibrium_jacobian (m : BrusselatorNormalFormModel) :
    (∀ z, field m.A m.B z = 0 ↔ z = steadyState m.A m.B) ∧
    (∀ i, 0 < steadyState m.A m.B i) ∧
    HasFDerivAt (field m.A m.B) (jacobian m.A m.B).mulVecLin.toContinuousLinearMap
      (steadyState m.A m.B) :=
  ⟨steadyState_iff m.A_pos m.B, steadyState_pos m.A_pos m.B_pos, field_hasFDerivAt m.A_pos m.B⟩

/-- Dimensional mass-action field in concentration and laboratory time. -/
def dimensional (k₁ k₂ k₃ k₄ A B x y : ℝ) : ℝ × ℝ :=
  (k₁*A - (k₂*B + k₄)*x + k₃*x^2*y, k₂*B*x - k₃*x^2*y)

/-- Positive equilibrium concentrations in dimensional variables. -/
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

/-- Dimensional form of the instability threshold. -/
theorem dimensional_threshold {k₂ k₃ k₄ : ℝ} (h₂ : 0 < k₂) (h₃ : 0 < k₃)
    (h₄ : 0 < k₄) (k₁ A B : ℝ) :
    k₂*B/k₄ - (1 + (Real.sqrt (k₃/k₄)*k₁*A/k₄)^2) =
      (k₂/k₄)*(B - (k₄/k₂ + k₃*k₁^2/(k₂*k₄^2)*A^2)) := by
  simp only [div_pow, mul_pow, Real.sq_sqrt (div_pos h₃ h₄).le]
  field_simp

/-- Along a line of constant total concentration the first component is
exactly the autocatalytic cubic feed curve, including its two fold slopes. -/
theorem autocatalytic_slice (m : Autocatalysis.AutocatalysisModel) (A x : ℝ) :
    HasDerivAt (fun z => field A (m.loss - 1) ![z, m.gain - z] 0)
      (-(3*(x - Autocatalysis.lowerFold m)*(x - Autocatalysis.upperFold m))) x := by
  convert Autocatalysis.field_hasDerivAt m A x using 1
  ext z
  simp [field, Autocatalysis.field, Autocatalysis.feed]
  ring

/-- Linear stability changes across the homogeneous threshold. -/
theorem homogeneous_threshold {A : ℝ} (hA : 0 < A) (B : ℝ) :
    (jacobian A B).trace = B - (1 + A^2) ∧ (jacobian A B).det = A^2 ∧
    0 < (jacobian A B).det ∧ 1 + A^2 < (1 + A)^2 ∧
    (LocallyAsymptoticallyStableWithin univ (jacobian A B).mulVec 0 ↔ B < 1 + A^2) ∧
    (1 + A^2 < B → ¬ LinearSystems.LyapunovStable (jacobian A B)) :=
  ⟨jacobian_trace .., jacobian_det .., by rw [jacobian_det]; positivity, by nlinarith,
    linearized_asymptoticallyStable_iff hA B, linearized_unstable hA⟩

/-- Critical eigenvalues and their real crossing speeds. -/
theorem critical_spectrum {A : ℝ} (hA : 0 < A) :
    (∀ z : ℂ, Module.End.HasEigenvalue
      (LinearSystems.complexify (jacobian A (1+A^2))).toLin' z ↔
      z = A * Complex.I ∨ z = -(A * Complex.I)) ∧
    HasDerivAt (fun B => (eigenPlus A B).re) (1/2) (1+A^2) ∧
    HasDerivAt (fun B => (eigenMinus A B).re) (1/2) (1+A^2) :=
  ⟨(onset_spectrum hA).2.2, (onset_transversality hA).2⟩

/-- The eigenvalues form a complex conjugate pair in the focus interval. -/
theorem focus_interval {A B : ℝ} (hA : 0 < A)
    (hl : (A - 1) ^ 2 < B) (hr : B < (A + 1) ^ 2) :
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

/-- Rotation coordinates at the critical parameter. -/
theorem rotation_coordinates {A : ℝ} (hA : 0 < A) (p q : ℝ) :
    let B := 1+A^2
    let w := field A B ![A+p,B/A+(-p-q/A)]
    (w 0, -A*(w 0+w 1)) = (-A*q + correction A p q, A*p) := by
  apply Prod.ext <;> simp [field, correction] <;> field_simp <;> ring

/-- Partial derivative in the first coordinate. -/
def dx (f : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ := deriv (fun u => f u y) x
/-- Partial derivative in the second coordinate. -/
def dy (f : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ := deriv (fun v => f x v) y

/-- Real planar cubic radial coefficient for nonlinear components f,g
and linear rotation with angular frequency w, in the original time. -/
def planarCoefficient (w : ℝ) (f g : ℝ → ℝ → ℝ) : ℝ :=
  (dx (dx (dx f)) 0 0 + dx (dy (dy f)) 0 0 +
    dy (dx (dx g)) 0 0 + dy (dy (dy g)) 0 0)/16 +
  (dx (dy f) 0 0 * (dx (dx f) 0 0 + dy (dy f) 0 0) -
   dx (dy g) 0 0 * (dx (dx g) 0 0 + dy (dy g) 0 0) -
   dx (dx f) 0 0 * dx (dx g) 0 0 + dy (dy f) 0 0 * dy (dy g) 0 0)/(16*w)

/-- First Lyapunov coefficient of the planar Brusselator. -/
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

/-- Explicit formula for the first Lyapunov coefficient. -/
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

/-- The eigenvalue crossing is transverse and the Lyapunov coefficient negative. -/
theorem supercritical_crossing {A : ℝ} (hA : 0 < A) :
    HasDerivAt (fun B => (eigenPlus A B).re) (1/2) (1+A^2) ∧ firstLyapunov A < 0 := by
  refine ⟨(onset_transversality hA).2.1, ?_⟩
  rw [firstLyapunov_value hA]
  exact div_neg_of_neg_of_pos (neg_neg_of_pos (by positivity)) (by positivity)

/-- Product-plane representation for trajectories and planar limit sets. -/
def velocity (A B : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (field A B ![z.1,z.2] 0, field A B ![z.1,z.2] 1)

/-- The homogeneous equilibrium is the unique zero of the velocity. -/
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

variable {A B : ℝ}

/-- Radius dynamics and angular velocity A specify the polar cubic truncation. -/
def radial (A B r : ℝ) : ℝ := r*(halfTrace A B + firstLyapunov A*r^2)

/-- Radius of the periodic orbit in the cubic normal form. -/
def cycleRadius (A B : ℝ) : ℝ := Real.sqrt ((B-(1+A^2))/(2*(-firstLyapunov A)))

/-- Square root scaling and uniqueness of the positive stationary radius. -/
theorem cycleRadius_scaling (hA : 0 < A) (hB : 1 + A ^ 2 < B) :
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

/-- The explicit radial solution satisfies the normal form equation. -/
theorem radialSolution_solves (hA : 0 < A) (hB : 1 + A ^ 2 < B) {r₀ : ℝ} (hi : 0 < r₀) :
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
theorem radial_exponential_attraction (hA : 0 < A) (hB : 1 + A ^ 2 < B)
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

/-- A positive periodic radius must equal the cycle radius. -/
theorem periodic_radius_unique (hA : 0 < A) (hB : 1 + A ^ 2 < B) {r : ℝ → ℝ} {T : ℝ}
    (hi : 0 < r 0) (sol : ∀ t, HasDerivAt r (radial A B (r t)) t)
    (hp : 0 < T) (per : Function.Periodic r T) : ∀ t, r t = cycleRadius A B := by
  have h := ScalarFlows.periodic_trajectory_constant convex_univ (radial_smooth A B)
    sol (fun _ => trivial) hp per
  have he : r = fun _ => r 0 := funext h
  have hz := (sol 0).unique (show HasDerivAt r 0 0 from he.symm ▸ hasDerivAt_const (0 : ℝ) (r 0))
  exact fun t => (h t).trans (((cycleRadius_scaling hA hB).2.2 _ hi).mp hz)

/-- Critical data for unit feed concentration. -/
theorem unit_feed_example :
    (jacobian 1 2).trace = 0 ∧ (jacobian 1 2).det = 1 ∧
    eigenPlus 1 2 = Complex.I ∧ HasDerivAt (fun B => (eigenPlus 1 B).re) (1/2) 2 ∧
    firstLyapunov 1 = -(3/8) := by
  refine ⟨by norm_num [jacobian_trace], by norm_num [jacobian_det],
    by norm_num [eigenPlus, rootOffset, halfTrace, discriminant], ?_, ?_⟩
  · convert (onset_transversality (A := 1) zero_lt_one).2.1 using 1; norm_num
  · norm_num [firstLyapunov_value zero_lt_one]

open PoincareBendixson LaSalle BendixsonDulac

/-- Cubic normal form on the Cartesian plane, with constant angular speed A. -/
def normalField (A B : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  let g := halfTrace A B + firstLyapunov A*(z.1^2+z.2^2)
  (g*z.1-A*z.2, A*z.1+g*z.2)

/-- Circular solution of the normal form. -/
def cycle (A B t : ℝ) : ℝ × ℝ :=
  (cycleRadius A B * Real.cos (A*t), cycleRadius A B * Real.sin (A*t))

/-- The circular trajectory is a periodic orbit of the normal form. -/
theorem normal_cycle (hA : 0 < A) (hB : 1 + A ^ 2 < B) :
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

private def squareRadial (A B s : ℝ) := 2*s*(halfTrace A B+firstLyapunov A*s)

private theorem square_radial_ode {γ : ℝ → ℝ × ℝ} {t : ℝ}
    (h : HasDerivAt γ (normalField A B (γ t)) t) :
    HasDerivAt (fun s => radiusSq (γ s)) (squareRadial A B (radiusSq (γ t))) t := by
  have x := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t h
  have y := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t h
  apply ((x.pow 2).add (y.pow 2)).congr_deriv
  dsimp [squareRadial,normalField,radiusSq]
  ring

/-- Every normal form cycle traces the same circle. -/
theorem normal_cycle_unique (hA : 0 < A) (hB : 1 + A ^ 2 < B) {γ : ℝ → ℝ × ℝ} {T : ℝ}
    (per : IsPeriodicOrbit (normalField A B) γ T) :
    range γ = {z | radiusSq z = cycleRadius A B ^ 2} := by
  let s := fun t => radiusSq (γ t)
  have d (t : ℝ) := square_radial_ode (per.trajectory t)
  have const := ScalarFlows.periodic_trajectory_constant (f := squareRadial A B) convex_univ
    (by unfold squareRadial; fun_prop) d (fun _ => trivial) per.positive
        (per.periodic.comp radiusSq)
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

/-- Both characteristic exponents have the same strict real-part sign on
either side of onset, including outside the complex-pair interval. -/
theorem spectrum_sides (hA : 0 < A) {z : ℂ}
    (hz : Module.End.HasEigenvalue (LinearSystems.complexify (jacobian A B)).toLin' z) :
    (B < 1+A^2 → z.re < 0) ∧ (1+A^2 < B → 0 < z.re) :=
  ⟨fun h => (LinearSystems.asymptoticallyStable_iff_spectrum _).1
    ((linearized_asymptoticallyStable_iff hA B).2 h) z hz, fun h => eigenvalue_re_pos hA h hz⟩

/-- The positive stationary radius is asymptotically stable. -/
theorem normal_radial_stability (hA : 0 < A) (hB : 1 + A ^ 2 < B) :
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

end FormalChem.Kinetics.OscillatoryInstability

end
