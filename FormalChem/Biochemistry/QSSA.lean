module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! # Michaelis–Menten quasi-steady-state approximation

The mass-action equations imply a linear equation for the deviation of the complex
from its nullcline at the full substrate concentration. Comparison bounds separate
the exponentially decaying initial layer from the drift of the nullcline.

For given full and reduced Michaelis–Menten trajectories on `[0, T]`, a Grönwall
estimate propagates both contributions to the substrate error. The Lipschitz bound
for the nullcline then controls the difference between the two complex concentrations.
The estimates allow different initial substrate concentrations. They assume a
nonnegative full trajectory and a nonnegative initial reduced substrate concentration.
The Segel–Slemrod estimate also requires a positive substrate floor along the full
trajectory.

## Physical Scope
- Quantities use the units and types declared by this module.
- Positivity and regularity hypotheses mark its admissible regime.
- Equations follow the stated coordinates and constitutive conventions.
- Results cover the finite or asymptotic regime in their hypotheses.
- Behavior outside those hypotheses is not inferred by these results.
-/

@[expose] public section

namespace FormalChem.Biochemistry.QSSA

open Set
noncomputable section

/-- Michaelis–Menten rates and initial concentrations. -/
structure MMParams where
  /-- Substrate association rate. -/
  k1 : ℝ
  /-- Complex dissociation rate. -/
  km1 : ℝ
  /-- Catalytic turnover rate. -/
  k2 : ℝ
  /-- Initial enzyme concentration. -/
  e0 : ℝ
  /-- Initial substrate concentration. -/
  s0 : ℝ
  hk1 : 0 < k1
  hkm1 : 0 ≤ km1
  hk2 : 0 < k2
  he0 : 0 < e0
  hs0 : 0 < s0

namespace MMParams

variable (P : MMParams)

/-- Michaelis constant. -/
@[nolint defsWithUnderscore]
def K_M := (P.km1 + P.k2) / P.k1
/-- Complex relaxation time at a given substrate level. -/
@[nolint defsWithUnderscore]
def t_C_at (s : ℝ) := (P.k1 * (s + P.K_M))⁻¹
/-- Substrate depletion time at a given substrate level. -/
@[nolint defsWithUnderscore]
def t_S_at (s : ℝ) := (P.K_M + s) / (P.k2 * P.e0)
/-- Initial complex relaxation time. -/
@[nolint defsWithUnderscore]
def t_C := P.t_C_at P.s0
/-- Initial substrate depletion time. -/
@[nolint defsWithUnderscore]
def t_S := P.t_S_at P.s0
/-- Initial substrate level in Michaelis units. -/
def sigma := P.s0 / P.K_M
/-- Ratio of dissociation to catalytic rates. -/
def kappa := P.km1 / P.k2
/-- Enzyme abundance in Michaelis units. -/
def eta := P.e0 / P.K_M
/-- Segel–Slemrod small parameter. -/
def epsSS := P.e0 / (P.K_M + P.s0)

/-- The Michaelis constant is positive. -/
theorem K_M_pos : 0 < P.K_M := div_pos (add_pos_of_nonneg_of_pos P.hkm1 P.hk2) P.hk1

end MMParams

variable (P : MMParams)

private theorem rate_identity : P.k1 * P.K_M = P.km1 + P.k2 := by
  unfold MMParams.K_M
  field_simp [P.hk1.ne']

private theorem one_add_kappa : 1 + P.kappa = P.k1 * P.K_M / P.k2 := by
  rw [rate_identity, MMParams.kappa]
  field_simp [P.hk2.ne']
  ring

private theorem one_add_sigma : 1 + P.sigma = (P.K_M + P.s0) / P.K_M := by
  rw [MMParams.sigma, add_div, div_self P.K_M_pos.ne']

/-- Dimensionless expression for the small parameter. -/
theorem epsSS_eq_eta_div : P.epsSS = P.eta / (1 + P.sigma) := by
  rw [one_add_sigma, MMParams.epsSS, MMParams.eta]
  field_simp [P.K_M_pos.ne']

private theorem local_time_ratio {s : ℝ} (hs : 0 ≤ s) :
    P.t_C_at s / P.t_S_at s = P.k2 * P.e0 / (P.k1 * (P.K_M + s) ^ 2) := by
  rw [MMParams.t_C_at, MMParams.t_S_at, add_comm s]
  field_simp [P.hk1.ne', (add_pos_of_pos_of_nonneg P.K_M_pos hs).ne', P.hk2.ne', P.he0.ne']

/-- Ratio of the initial fast and slow time scales. -/
theorem tC_div_tS_eq : P.t_C / P.t_S = P.epsSS / ((1 + P.kappa) * (1 + P.sigma)) := by
  rw [MMParams.t_C, MMParams.t_S, local_time_ratio P P.hs0.le, one_add_kappa, one_add_sigma,
    MMParams.epsSS]
  field_simp [P.hk1.ne', P.hk2.ne', P.K_M_pos.ne', (add_pos P.K_M_pos P.hs0).ne']

private theorem parameter_factor_ge_one : 1 ≤ (1 + P.kappa) * (1 + P.sigma) := by
  have hk := div_nonneg P.hkm1 P.hk2.le
  have hs := div_nonneg P.hs0.le P.K_M_pos.le
  change 0 ≤ P.kappa at hk
  change 0 ≤ P.sigma at hs
  exact one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)

/-- The small parameter bounds the time-scale ratio. -/
theorem tC_div_tS_le_epsSS : P.t_C / P.t_S ≤ P.epsSS := by
  rw [tC_div_tS_eq]
  exact div_le_self (div_nonneg P.he0.le (add_pos P.K_M_pos P.hs0).le)
    (parameter_factor_ge_one P)

/-- Quasi-steady complex concentration. -/
def cQSS (s : ℝ) := P.e0 * s / (P.K_M + s)
/-- Slope of the quasi-steady complex curve. -/
def cQSSDeriv (s : ℝ) := P.e0 * P.K_M / (P.K_M + s) ^ 2

/-- Michaelis–Menten trajectory equations. -/
structure IsMMTrajectory (T : ℝ) (e s c : ℝ → ℝ) : Prop where
  initial : e 0 + c 0 = P.e0
  enzyme : ∀ t ∈ Icc 0 T, HasDerivWithinAt e
    (-P.k1 * e t * s t + (P.km1 + P.k2) * c t) (Icc 0 T) t
  substrate : ∀ t ∈ Icc 0 T, HasDerivWithinAt s
    (-P.k1 * e t * s t + P.km1 * c t) (Icc 0 T) t
  complex : ∀ t ∈ Icc 0 T, HasDerivWithinAt c
    (P.k1 * e t * s t - (P.km1 + P.k2) * c t) (Icc 0 T) t

/-- Nonnegativity along a trajectory. -/
def IsNonnegTrajectory (T : ℝ) (e s c : ℝ → ℝ) :=
  ∀ t ∈ Icc 0 T, 0 ≤ e t ∧ 0 ≤ s t ∧ 0 ≤ c t

variable {P} {T t : ℝ} {e s c : ℝ → ℝ}

/-- Total enzyme is conserved. -/
theorem enzyme_conservation (h : IsMMTrajectory P T e s c) (ht : t ∈ Icc 0 T) :
    e t + c t = P.e0 := by
  have hd (x) (hx : x ∈ Icc 0 T) :
      HasDerivWithinAt (fun y => e y + c y) 0 (Icc 0 T) x := by
    convert (h.enzyme x hx).add (h.complex x hx) using 1
    ring
  rw [← h.initial]
  simpa [sub_eq_zero] using (convex_Icc (0 : ℝ) T).norm_image_sub_le_of_norm_hasDerivWithin_le
    hd (C := 0) (by simp) (left_mem_Icc.mpr (ht.1.trans ht.2)) ht

/-- Free and bound substrate together decrease monotonically. -/
theorem substrate_plus_complex_antitone (h : IsMMTrajectory P T e s c)
    (hn : IsNonnegTrajectory T e s c) : AntitoneOn (fun x => s x + c x) (Icc 0 T) := by
  have hd (x) (hx : x ∈ Icc 0 T) :
      HasDerivWithinAt (fun y => s y + c y) (-P.k2 * c x) (Icc 0 T) x := by
    convert (h.substrate x hx).add (h.complex x hx) using 1
    ring
  exact antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T)
    (fun x hx => (hd x hx).continuousWithinAt)
    (fun x hx => (hd x (interior_subset hx)).mono interior_subset)
    (fun x hx => mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr P.hk2.le)
      (hn x (interior_subset hx)).2.2)

/-- Total remaining substrate is bounded by its initial amount. -/
theorem substrate_plus_complex_le_initial (h : IsMMTrajectory P T e s c)
    (hn : IsNonnegTrajectory T e s c) (ht : t ∈ Icc 0 T) : s t + c t ≤ s 0 + c 0 :=
  substrate_plus_complex_antitone h hn (left_mem_Icc.mpr (ht.1.trans ht.2)) ht ht.1

/-- Concentration bounds in the invariant region. -/
theorem invariant_box_bounds (h : IsMMTrajectory P T e s c) (hn : IsNonnegTrajectory T e s c)
    (hs : s 0 = P.s0) (hc : c 0 = 0) (ht : t ∈ Icc 0 T) :
    s t ∈ Icc 0 P.s0 ∧ c t ∈ Icc 0 P.e0 := by
  obtain ⟨he, hst, hct⟩ := hn t ht
  have hmass := substrate_plus_complex_le_initial h hn ht
  rw [hs, hc, add_zero] at hmass
  exact ⟨⟨hst, by linarith⟩, hct, by linarith [enzyme_conservation h ht]⟩

variable (P) {x : ℝ}

/-- Quasi-steady complex concentration is nonnegative. -/
theorem cQSS_nonneg (hx : 0 ≤ x) : 0 ≤ cQSS P x :=
  div_nonneg (mul_nonneg P.he0.le hx) (add_nonneg P.K_M_pos.le hx)

/-- Complex concentration stays below total enzyme on the nullcline. -/
theorem cQSS_lt_e0 (hx : 0 ≤ x) : cQSS P x < P.e0 := by
  apply (div_lt_iff₀ (add_pos_of_pos_of_nonneg P.K_M_pos hx)).mpr
  nlinarith [mul_pos P.he0 P.K_M_pos]

/-- The nullcline rises strictly with substrate. -/
theorem cQSS_strictMonoOn : StrictMonoOn (cQSS P) (Ici 0) := by
  intro x hx y hy hxy
  apply (div_lt_div_iff₀ (add_pos_of_pos_of_nonneg P.K_M_pos hx)
    (add_pos_of_pos_of_nonneg P.K_M_pos hy)).mpr
  nlinarith [mul_pos (mul_pos P.he0 P.K_M_pos) (sub_pos.mpr hxy)]

/-- Derivative of the quasi-steady complex concentration. -/
theorem hasDerivAt_cQSS (hx : 0 ≤ x) : HasDerivAt (cQSS P) (cQSSDeriv P x) x := by
  have hK := (add_pos_of_pos_of_nonneg P.K_M_pos hx).ne'
  apply (((hasDerivAt_id x).const_mul P.e0).fun_div
    ((hasDerivAt_id x).const_add P.K_M) hK).congr_deriv
  simp only [id_eq, mul_one, cQSSDeriv]
  ring

/-- Bounds on the slope of the complex nullcline. -/
theorem cQSS_deriv_le (hx : 0 ≤ x) : 0 < cQSSDeriv P x ∧ cQSSDeriv P x ≤ P.e0 / P.K_M := by
  have hK := add_pos_of_pos_of_nonneg P.K_M_pos hx
  refine ⟨div_pos (mul_pos P.he0 P.K_M_pos) (sq_pos_of_pos hK), ?_⟩
  apply (div_le_div_iff₀ (sq_pos_of_pos hK) P.K_M_pos).mpr
  calc
    _ = P.e0 * P.K_M ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by gcongr <;> linarith [P.K_M_pos]) P.he0.le

/-- The quasi-steady curve nullifies the complex rate. -/
theorem cQSS_nullcline (hx : 0 ≤ x) :
    P.k1 * (P.e0 - cQSS P x) * x - (P.km1 + P.k2) * cQSS P x = 0 := by
  rw [← rate_identity, cQSS]
  field_simp [(add_pos_of_pos_of_nonneg P.K_M_pos hx).ne']
  ring

/-- Coefficient of the linear relaxation of the complex residual. -/
def mu (x : ℝ) := P.k1 * (x + P.K_M) + cQSSDeriv P x * (P.k1 * x + P.km1)

/-- Forcing of the complex residual along the moving nullcline. -/
def drift (x : ℝ) := P.k2 * cQSSDeriv P x * cQSS P x

/-- Lower bound on the residual damping coefficient. -/
theorem relaxation_rate_le_mu (hx : 0 ≤ x) : P.k1 * (x + P.K_M) ≤ mu P x :=
  le_add_of_nonneg_right (mul_nonneg (cQSS_deriv_le P hx).1.le
    (add_nonneg (mul_nonneg P.hk1.le hx) P.hkm1))

/-- The drift term is nonnegative. -/
theorem drift_nonneg (hx : 0 ≤ x) : 0 ≤ drift P x :=
  mul_nonneg (mul_nonneg P.hk2.le (cQSS_deriv_le P hx).1.le) (cQSS_nonneg P hx)

/-- Evolution equation for the quasi-steady residual. -/
theorem hasDerivWithinAt_qssaResidual (h : IsMMTrajectory P T e s c) (ht : t ∈ Icc 0 T)
    (hs : 0 ≤ s t) : HasDerivWithinAt (fun y => c y - cQSS P (s y))
      (-(mu P (s t)) * (c t - cQSS P (s t)) + drift P (s t)) (Icc 0 T) t := by
  have he : e t = P.e0 - c t := by linarith [enzyme_conservation h ht]
  apply ((h.complex t ht).sub ((hasDerivAt_cQSS P hs).comp_hasDerivWithinAt t
    (h.substrate t ht))).congr_deriv
  rw [he, mu, drift]
  have hn := cQSS_nullcline P hs
  rw [← rate_identity P] at hn ⊢
  linear_combination (cQSSDeriv P (s t) + 1) * hn +
    (cQSSDeriv P (s t) * cQSS P (s t)) * (rate_identity P)

/-- Comparison with an exponentially decaying barrier. Only the part of the trajectory
above the barrier needs a sign on its weighted derivative. -/
theorem exp_decay_of_deriv_le_neg_mul {u du μ : ℝ → ℝ} {L : ℝ}
    (hd : ∀ x ∈ Icc 0 T, HasDerivWithinAt u (du x) (Icc 0 T) x)
    (hine : ∀ x ∈ Icc 0 T, du x ≤ -(μ x) * u x)
    (hL : ∀ x ∈ Icc 0 T, L ≤ μ x) (ht : t ∈ Icc 0 T) :
    u t ≤ max (u 0) 0 * Real.exp (-L * t) := by
  let w (x : ℝ) := Real.exp (L * x) * u x
  let B := max (u 0) 0
  have hw (x) (hx : x ∈ Icc 0 T) : HasDerivWithinAt w
      (Real.exp (L * x) * (L * u x + du x)) (Icc 0 T) x := by
    apply ((((hasDerivAt_id x).const_mul L).exp.hasDerivWithinAt).mul (hd x hx)).congr_deriv
    simp only [id_eq, mul_one]
    ring
  have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  have hwle : w t ≤ B := by
    let S := Icc 0 t ∩ w ⁻¹' Iic B
    have hclosed : IsClosed S :=
      (show ContinuousOn w (Icc 0 t) from fun x hx =>
        ((hw x (hsub hx)).mono hsub).continuousWithinAt).preimage_isClosed_of_isClosed
          isClosed_Icc isClosed_Iic
    have hzero : 0 ∈ S := ⟨left_mem_Icc.mpr ht.1, by simp [w, B]⟩
    have hbdd : BddAbove S := ⟨t, fun _ hx => hx.1.2⟩
    obtain ⟨hr, hrB⟩ := hclosed.csSup_mem ⟨0, hzero⟩ hbdd
    have hsegment : Icc (sSup S) t ⊆ Icc 0 T := Icc_subset_Icc hr.1 ht.2
    have hinner (x) (hx : x ∈ Ioo (sSup S) t) : HasDerivAt w
        (Real.exp (L * x) * (L * u x + du x)) x :=
      ((hw x (hsegment (Ioo_subset_Icc_self hx))).mono hsegment).hasDerivAt
        (Icc_mem_nhds hx.1 hx.2)
    have hanti : AntitoneOn w (Icc (sSup S) t) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
        (fun x hx => ((hw x (hsegment hx)).mono hsegment).continuousWithinAt)
      · rw [interior_Icc]
        exact fun x hx => (hinner x hx).differentiableAt.differentiableWithinAt
      · rw [interior_Icc]
        intro x hx
        have hxT := hsegment (Ioo_subset_Icc_self hx)
        have hwpos : B < w x := by
          by_contra! hxB
          exact hx.1.not_ge (le_csSup hbdd (show x ∈ S from ⟨⟨hxT.1, hx.2.le⟩, hxB⟩))
        have hu : 0 ≤ u x := by
          by_contra! hneg
          exact hwpos.not_ge ((mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hneg.le).trans
            (le_max_right (u 0) 0))
        rw [(hinner x hx).deriv]
        apply mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
        linarith [hine x hxT, mul_le_mul_of_nonneg_right (hL x hxT) hu]
    exact (hanti (left_mem_Icc.mpr hr.2) (right_mem_Icc.mpr hr.2) hr.2).trans hrB
  rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _), mul_comm]
  exact hwle

/-- Error contributed by the motion of the nullcline at a given substrate floor. -/
def driftBound (sMin : ℝ) := P.e0 / 4 * (P.t_C_at sMin / P.t_S_at sMin)

/-- Explicit expression for the drift bound. -/
theorem driftBound_eq {a : ℝ} (ha : 0 ≤ a) :
    driftBound P a = P.k2 * P.e0 ^ 2 / (4 * P.k1 * (P.K_M + a) ^ 2) := by
  rw [driftBound, local_time_ratio P ha]
  field_simp [P.hk1.ne', (add_pos_of_pos_of_nonneg P.K_M_pos ha).ne']

private theorem driftBound_nonneg {a : ℝ} (ha : 0 ≤ a) : 0 ≤ driftBound P a := by
  rw [driftBound_eq P ha]
  exact div_nonneg (mul_nonneg P.hk2.le (sq_nonneg _))
    (mul_nonneg (by linarith [P.hk1]) (sq_nonneg _))

private theorem driftBound_antitone {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    driftBound P b ≤ driftBound P a := by
  rw [driftBound_eq P ha, driftBound_eq P (ha.trans hab)]
  apply div_le_div_of_nonneg_left (mul_nonneg P.hk2.le (sq_nonneg _))
    (mul_pos (by linarith [P.hk1]) (sq_pos_of_pos (add_pos_of_pos_of_nonneg P.K_M_pos ha)))
  gcongr <;> linarith [P.hk1, P.K_M_pos]

/-- Uniform control of the drift term. -/
theorem drift_domination {a x : ℝ} (ha : 0 ≤ a) (hax : a ≤ x) :
    drift P x ≤ P.k1 * (P.K_M + x) * driftBound P a ∧
      P.k1 * (P.K_M + x) * driftBound P a ≤ mu P x * driftBound P a := by
  have hx := ha.trans hax
  have hK := add_pos_of_pos_of_nonneg P.K_M_pos hx
  have hquad : 4 * P.K_M * x ≤ (P.K_M + x) ^ 2 := by nlinarith [sq_nonneg (P.K_M - x)]
  constructor
  · calc
      drift P x ≤ P.k1 * (P.K_M + x) * driftBound P x := by
        rw [drift, cQSSDeriv, cQSS, driftBound_eq P hx]
        field_simp [P.hk1.ne', hK.ne', hK, P.hk1]
        nlinarith only [mul_le_mul_of_nonneg_left hquad (mul_nonneg P.hk2.le (sq_nonneg P.e0))]
      _ ≤ _ := mul_le_mul_of_nonneg_left (driftBound_antitone P ha hax) (mul_pos P.hk1 hK).le
  · rw [add_comm P.K_M x]
    exact mul_le_mul_of_nonneg_right (relaxation_rate_le_mu P hx) (driftBound_nonneg P ha)

/-- Two one-sided bounds retain the sign of the initial error. Their common absolute
envelope uses the local fast-to-slow time-scale ratio at the substrate floor. -/
theorem qssa_error_bound_of_substrate_floor (h : IsMMTrajectory P T e s c) {a : ℝ}
    (ha : 0 ≤ a) (hfloor : ∀ y ∈ Icc 0 T, a ≤ s y) (ht : t ∈ Icc 0 T) :
    let z := fun y => c y - cQSS P (s y)
    let E := Real.exp (-(P.k1 * (P.K_M + a)) * t);
    -(max (-(z 0)) 0) * E ≤ z t ∧
      z t ≤ driftBound P a + max (z 0 - driftBound P a) 0 * E ∧
      |z t| ≤ |z 0| * E + driftBound P a := by
  let z := fun y => c y - cQSS P (s y)
  let L := P.k1 * (P.K_M + a)
  let M := driftBound P a
  let E := Real.exp (-L * t)
  let μ := fun y => mu P (s y)
  let g := fun y => drift P (s y)
  let dz := fun y => -(μ y) * z y + g y
  have hd (y) (hy : y ∈ Icc 0 T) : HasDerivWithinAt z (dz y) (Icc 0 T) y :=
    hasDerivWithinAt_qssaResidual P h hy (ha.trans (hfloor y hy))
  have hL (y) (hy : y ∈ Icc 0 T) : L ≤ μ y := calc
    L ≤ P.k1 * (P.K_M + s y) := mul_le_mul_of_nonneg_left
      (add_le_add_right (hfloor y hy) _) P.hk1.le
    _ ≤ μ y := by rw [add_comm P.K_M]; exact relaxation_rate_le_mu P (ha.trans (hfloor y hy))
  have hlow : -z t ≤ max (-z 0) 0 * E :=
    exp_decay_of_deriv_le_neg_mul (u := fun y => -z y) (du := fun y => -dz y) (μ := μ) (L := L)
      (fun y hy => (hd y hy).neg)
      (fun y hy => by dsimp only [dz, g]; linarith only [drift_nonneg P (ha.trans
        (hfloor y hy))]) hL ht
  have hupp : z t - M ≤ max (z 0 - M) 0 * E :=
    exp_decay_of_deriv_le_neg_mul (u := fun y => z y - M) (du := dz) (μ := μ) (L := L)
      (fun y hy => (hd y hy).sub_const M)
      (fun y hy => by
        obtain ⟨h₁, h₂⟩ := drift_domination P ha (hfloor y hy)
        change -(μ y) * z y + g y ≤ -(μ y) * (z y - M)
        have hg : g y ≤ μ y * M := h₁.trans h₂
        linarith only [hg]) hL ht
  have hM : 0 ≤ M := driftBound_nonneg P ha
  have hE : 0 ≤ E := (Real.exp_pos _).le
  change -(max (-z 0) 0) * E ≤ z t ∧ z t ≤ M + max (z 0 - M) 0 * E ∧
    |z t| ≤ |z 0| * E + M
  refine ⟨by linarith only [hlow], by linarith only [hupp], abs_le.mpr ⟨?_, ?_⟩⟩
  · have hm : max (-z 0) 0 ≤ |z 0| := max_le (neg_le_abs _) (abs_nonneg _)
    linarith only [hlow, hM, mul_le_mul_of_nonneg_right hm hE]
  · have hm : max (z 0 - M) 0 ≤ |z 0| := max_le (by linarith only [hM, le_abs_self (z 0)])
      (abs_nonneg _)
    linarith only [hupp, mul_le_mul_of_nonneg_right hm hE]

/-- Global bound on the quasi-steady approximation error. -/
theorem qssa_error_bound_global (h : IsMMTrajectory P T e s c)
    (hs : ∀ y ∈ Icc 0 T, 0 ≤ s y) (ht : t ∈ Icc 0 T) :
    |c t - cQSS P (s t)| ≤ |c 0 - cQSS P (s 0)| * Real.exp (-(P.km1 + P.k2) * t) +
      P.e0 / (4 * (1 + P.kappa)) * P.eta := by
  have hM : driftBound P 0 = P.e0 / (4 * (1 + P.kappa)) * P.eta := by
    rw [driftBound_eq P le_rfl, add_zero, one_add_kappa, MMParams.eta]
    field_simp [P.hk1.ne', P.hk2.ne', P.K_M_pos.ne']
  simpa only [add_zero, rate_identity, hM] using
    (qssa_error_bound_of_substrate_floor P h le_rfl hs ht).2.2

private theorem segel_slemrod_drift {α : ℝ} (hα : 0 < α) (hα₁ : α ≤ 1) :
    driftBound P (α * P.s0) ≤
      P.e0 / (4 * α ^ 2 * (1 + P.kappa) * (1 + P.sigma)) * P.epsSS := by
  have hK := add_pos P.K_M_pos P.hs0
  have hf : α * (P.K_M + P.s0) ≤ P.K_M + α * P.s0 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hα₁) P.K_M_pos.le]
  rw [driftBound_eq P (mul_pos hα P.hs0).le]
  calc
    _ ≤ P.k2 * P.e0 ^ 2 / (4 * P.k1 * (α * (P.K_M + P.s0)) ^ 2) := by
      apply div_le_div_of_nonneg_left (mul_nonneg P.hk2.le (sq_nonneg _))
        (mul_pos (by linarith [P.hk1]) (sq_pos_of_pos (mul_pos hα hK)))
      gcongr
      linarith [P.hk1]
    _ = _ := by
      rw [one_add_kappa, one_add_sigma, MMParams.epsSS]
      field_simp [P.hk1.ne', P.hk2.ne', P.K_M_pos.ne', hα.ne', hK.ne']

/-- Segel–Slemrod form of the global error bound. -/
theorem qssa_error_bound_segel_slemrod (h : IsMMTrajectory P T e s c) {α : ℝ}
    (hα : 0 < α) (hα₁ : α ≤ 1) (hs : ∀ y ∈ Icc 0 T, α * P.s0 ≤ s y) (ht : t ∈ Icc 0 T) :
    |c t - cQSS P (s t)| ≤ |c 0 - cQSS P (s 0)| * Real.exp (-(P.k1 * (P.K_M + α * P.s0)) * t) +
      P.e0 / (4 * α ^ 2 * (1 + P.kappa) * (1 + P.sigma)) * P.epsSS :=
  (qssa_error_bound_of_substrate_floor P h (mul_pos hα P.hs0).le hs ht).2.2.trans
    (add_le_add_right (segel_slemrod_drift P hα hα₁) _)

/-- Control of the Segel–Slemrod drift contribution. -/
theorem segel_slemrod_drift_term_le {α : ℝ} (hα : 0 < α) :
    P.e0 / (4 * α ^ 2 * (1 + P.kappa) * (1 + P.sigma)) * P.epsSS ≤
      P.e0 / (4 * α ^ 2) * P.epsSS := by
  have hd : 0 < 4 * α ^ 2 := mul_pos (by norm_num) (sq_pos_of_pos hα)
  apply mul_le_mul_of_nonneg_right _ (div_nonneg P.he0.le (add_pos P.K_M_pos P.hs0).le)
  apply div_le_div_of_nonneg_left P.he0.le hd
  rw [mul_assoc (4 * α ^ 2)]
  exact le_mul_of_one_le_right hd.le (parameter_factor_ge_one P)

/-! ## Comparison with the reduced Michaelis–Menten system -/

/-- The reduced substrate follows the Michaelis–Menten rate law, and the complex
lies on the nullcline evaluated at that substrate concentration. -/
structure IsReducedQSSATrajectory (T : ℝ) (s c : ℝ → ℝ) : Prop where
  substrate : ∀ t ∈ Icc 0 T, HasDerivWithinAt s (-P.k2 * cQSS P (s t)) (Icc 0 T) t
  complex : ∀ t ∈ Icc 0 T, c t = cQSS P (s t)

variable {sRed cRed : ℝ → ℝ}

/-- At every level strictly between `-K_M` and zero the reduced rate is positive.
Comparison with these levels preserves nonnegativity from the initial time. -/
theorem IsReducedQSSATrajectory.substrate_nonneg {P : MMParams}
    (h : IsReducedQSSATrajectory P T sRed cRed) (h₀ : 0 ≤ sRed 0) (ht : t ∈ Icc 0 T) :
    0 ≤ sRed t := by
  have hd (y) (hy : y ∈ Icc 0 T) :
      HasDerivWithinAt (fun x => -sRed x) (P.k2 * cQSS P (sRed y)) (Icc 0 T) y := by
    simpa only [neg_mul, neg_neg] using (h.substrate y hy).fun_neg
  apply neg_nonpos.mp
  apply le_of_forall_gt_imp_ge_of_dense
  intro ε hε
  obtain ⟨a, ha, ha'⟩ := exists_between (lt_min hε P.K_M_pos)
  obtain ⟨haε, haK⟩ := lt_min_iff.mp ha'
  refine le_trans ?_ haε.le
  refine image_le_of_deriv_right_lt_deriv_boundary
    (f := fun x => -sRed x) (f' := fun x => P.k2 * cQSS P (sRed x))
    (B := fun _ => a) (B' := fun _ => 0) (fun y hy => (hd y hy).continuousWithinAt)
    (fun y hy => (hd y (Ico_subset_Icc_self hy)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem hy)) ((neg_nonpos.mpr h₀).trans ha.le)
    (fun y => hasDerivAt_const y a) ?_ ht
  intro y _ heq
  exact mul_neg_of_pos_of_neg P.hk2 (div_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg P.he0 (by linarith)) (by linarith))

/-- The nullcline has Lipschitz constant `η = e₀ / K_M` on the nonnegative half-line. -/
theorem cQSS_lipschitz {y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |cQSS P x - cQSS P y| ≤ P.eta * |x - y| := by
  have hb (u) (hu : u ∈ Ici (0 : ℝ)) : ‖cQSSDeriv P u‖ ≤ P.eta := by
    rw [Real.norm_eq_abs, abs_of_pos (cQSS_deriv_le P hu).1]
    exact (cQSS_deriv_le P hu).2
  simpa only [Real.norm_eq_abs] using
    (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun u hu => (hasDerivAt_cQSS P hu).hasDerivWithinAt) hb hy hx

/-- Multiplication by the turnover rate gives the reduced field's Lipschitz constant. -/
theorem reduced_substrate_lipschitz {y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |-P.k2 * cQSS P x - (-P.k2 * cQSS P y)| ≤ P.k2 * P.eta * |x - y| := by
  rw [← mul_sub, abs_mul, abs_neg, abs_of_pos P.hk2, mul_assoc]
  exact mul_le_mul_of_nonneg_left (cQSS_lipschitz P hx hy) P.hk2.le

/-- The full substrate rate differs from the reduced field by a multiple of the
complex residual, with coefficient `k₁ s + k₋₁`. -/
theorem hasDerivWithinAt_substrate_with_residual (h : IsMMTrajectory P T e s c)
    (ht : t ∈ Icc 0 T) (hs : 0 ≤ s t) :
    HasDerivWithinAt s (-P.k2 * cQSS P (s t) +
      (P.k1 * s t + P.km1) * (c t - cQSS P (s t))) (Icc 0 T) t := by
  apply (h.substrate t ht).congr_deriv
  rw [show e t = P.e0 - c t by linarith [enzyme_conservation h ht]]
  linear_combination -(cQSS_nullcline P hs)

/-- Grönwall comparison with a constant source and an exponentially decaying source.
Subtracting a multiple of the decaying exponential from the affine comparison
solution accounts for the entire initial layer. -/
private theorem gronwall_with_transient {u du : ℝ → ℝ} {L r A B : ℝ}
    (hL : 0 < L) (hr : 0 < r)
    (hd : ∀ x ∈ Icc 0 T, HasDerivWithinAt u (du x) (Icc 0 T) x)
    (hb : ∀ x ∈ Icc 0 T, |du x| ≤ L * |u x| + (A * Real.exp (-r * x) + B))
    (ht : t ∈ Icc 0 T) :
    |u t| ≤ |u 0| * Real.exp (L * t) +
      A / (L + r) * (Real.exp (L * t) - Real.exp (-r * t)) +
      B / L * (Real.exp (L * t) - 1) := by
  let p := A / (L + r)
  let b (ε x : ℝ) := gronwallBound (|u 0| + p) L ε x - p * Real.exp (-r * x)
  have hp : p * (L + r) = A := div_mul_cancel₀ A (add_pos hL hr).ne'
  have db (ε x : ℝ) :
      HasDerivAt (b ε) (L * b ε x + (A * Real.exp (-r * x) + ε)) x := by
    apply ((hasDerivAt_gronwallBound (|u 0| + p) L ε x).fun_sub
      (((hasDerivAt_id x).const_mul (-r)).exp.const_mul p)).congr_deriv
    dsimp only [b, id_eq]
    linear_combination Real.exp (-r * x) * hp
  have hstrict (ε : ℝ) (hε : ε ∈ Ioi B) : ‖u t‖ ≤ b ε t := by
    refine image_norm_le_of_norm_deriv_right_lt_deriv_boundary
      (a := 0) (b := T) (f := u) (f' := du) (B := b ε)
      (B' := fun x => L * b ε x + (A * Real.exp (-r * x) + ε))
      (fun x hx => (hd x hx).continuousWithinAt)
      (fun x hx => (hd x (Ico_subset_Icc_self hx)).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem hx)) ?_ (db ε) ?_ ht
    · simp [b, gronwallBound_x0, Real.norm_eq_abs]
    · intro x hx heq
      rw [← heq, Real.norm_eq_abs, Real.norm_eq_abs]
      exact (hb x (Ico_subset_Icc_self hx)).trans_lt
        (add_lt_add_right (add_lt_add_right hε _) _)
  have hc : Continuous (fun ε => b ε t) :=
    (gronwallBound_continuous_ε (|u 0| + p) L t).sub continuous_const
  have h := ContinuousWithinAt.closure_le (s := Ioi B) (x := B)
    (f := fun _ => ‖u t‖) (g := fun ε => b ε t)
    (by simp [closure_Ioi]) continuousWithinAt_const hc.continuousWithinAt hstrict
  rw [Real.norm_eq_abs] at h
  refine h.trans_eq ?_
  dsimp only [b, p]
  rw [gronwallBound_of_K_ne_0 hL.ne']
  ring

/-- Substrate error for a residual bounded by `|z₀| exp(-r t) + D`. The three terms
propagate the initial substrate discrepancy, the initial layer, and the persistent
drift. The coefficient bound `C` uses the initial sum of free and bound substrate. -/
def substrateErrorBound (s c sRed : ℝ → ℝ) (r D t : ℝ) : ℝ :=
  let L := P.k2 * P.eta
  let C := P.k1 * (s 0 + c 0) + P.km1
  let z₀ := c 0 - cQSS P (s 0)
  |s 0 - sRed 0| * Real.exp (L * t) +
    C * |z₀| / (L + r) * (Real.exp (L * t) - Real.exp (-r * t)) +
    C * D / L * (Real.exp (L * t) - 1)

private theorem trajectory_error_bound_of_residual (h : IsMMTrajectory P T e s c)
    (hn : IsNonnegTrajectory T e s c) (hred : IsReducedQSSATrajectory P T sRed cRed)
    (hsRed : 0 ≤ sRed 0) {r D : ℝ} (hr : 0 < r)
    (hz : ∀ y ∈ Icc 0 T, |c y - cQSS P (s y)| ≤
      |c 0 - cQSS P (s 0)| * Real.exp (-r * y) + D) (ht : t ∈ Icc 0 T) :
    let S := substrateErrorBound P s c sRed r D t
    |s t - sRed t| ≤ S ∧
      |c t - cRed t| ≤ |c 0 - cQSS P (s 0)| * Real.exp (-r * t) + D + P.eta * S := by
  let F (x : ℝ) := -P.k2 * cQSS P x
  let z (y : ℝ) := c y - cQSS P (s y)
  let k (y : ℝ) := P.k1 * s y + P.km1
  let C := P.k1 * (s 0 + c 0) + P.km1
  let du (y : ℝ) := F (s y) + k y * z y - F (sRed y)
  have hd (y) (hy : y ∈ Icc 0 T) :
      HasDerivWithinAt (fun x => s x - sRed x) (du y) (Icc 0 T) y :=
    (hasDerivWithinAt_substrate_with_residual P h hy (hn y hy).2.1).fun_sub (hred.substrate y hy)
  have hb (y) (hy : y ∈ Icc 0 T) :
      |du y| ≤ P.k2 * P.eta * |s y - sRed y| +
        (C * |z 0| * Real.exp (-r * y) + C * D) := by
    obtain ⟨_, hs, hc⟩ := hn y hy
    have hk : 0 ≤ k y := add_nonneg (mul_nonneg P.hk1.le hs) P.hkm1
    have htotal := (le_add_of_nonneg_right hc).trans (substrate_plus_complex_le_initial h hn hy)
    have hkC : k y ≤ C := add_le_add_left (mul_le_mul_of_nonneg_left htotal P.hk1.le) _
    dsimp only [du]
    rw [add_sub_right_comm]
    refine (abs_add_le _ _).trans
      (add_le_add (reduced_substrate_lipschitz P hs (hred.substrate_nonneg hsRed hy)) ?_)
    rw [abs_mul, abs_of_nonneg hk, mul_assoc C, ← mul_add]
    exact mul_le_mul hkC (hz y hy) (abs_nonneg _) (hk.trans hkC)
  have hη : 0 < P.eta := div_pos P.he0 P.K_M_pos
  have hsub : |s t - sRed t| ≤ substrateErrorBound P s c sRed r D t :=
    gronwall_with_transient (u := fun y => s y - sRed y) (t := t) (A := C * |z 0|) (B := C * D)
      (mul_pos P.hk2 hη) hr hd hb ht
  refine ⟨hsub, ?_⟩
  rw [hred.complex t ht]
  have hq := cQSS_lipschitz P (hn t ht).2.1 (hred.substrate_nonneg hsRed ht)
  exact (abs_sub_le _ (cQSS P (s t)) _).trans
    (add_le_add (hz t ht) (hq.trans (mul_le_mul_of_nonneg_left hsub hη.le)))

/-- Trajectory errors under a nonnegative lower bound on the full substrate.
Only the residual estimate uses the floor, so the reduced substrate may fall below it. -/
theorem qssa_trajectory_error_bound_of_substrate_floor (h : IsMMTrajectory P T e s c)
    (hn : IsNonnegTrajectory T e s c) (hred : IsReducedQSSATrajectory P T sRed cRed)
    (hsRed : 0 ≤ sRed 0) {a : ℝ} (ha : 0 ≤ a)
    (hfloor : ∀ y ∈ Icc 0 T, a ≤ s y) (ht : t ∈ Icc 0 T) :
    let r := P.k1 * (P.K_M + a)
    let D := driftBound P a
    let S := substrateErrorBound P s c sRed r D t
    |s t - sRed t| ≤ S ∧
      |c t - cRed t| ≤ |c 0 - cQSS P (s 0)| * Real.exp (-r * t) + D + P.eta * S :=
  trajectory_error_bound_of_residual P h hn hred hsRed
    (mul_pos P.hk1 (add_pos_of_pos_of_nonneg P.K_M_pos ha))
    (fun _ hy => (qssa_error_bound_of_substrate_floor P h ha hfloor hy).2.2) ht

/-- Trajectory errors throughout the nonnegative domain, with relaxation rate
`k₋₁ + k₂` and drift controlled by `η`. -/
theorem qssa_trajectory_error_bound_global (h : IsMMTrajectory P T e s c)
    (hn : IsNonnegTrajectory T e s c) (hred : IsReducedQSSATrajectory P T sRed cRed)
    (hsRed : 0 ≤ sRed 0) (ht : t ∈ Icc 0 T) :
    let r := P.km1 + P.k2
    let D := P.e0 / (4 * (1 + P.kappa)) * P.eta
    let S := substrateErrorBound P s c sRed r D t
    |s t - sRed t| ≤ S ∧
      |c t - cRed t| ≤ |c 0 - cQSS P (s 0)| * Real.exp (-r * t) + D + P.eta * S :=
  trajectory_error_bound_of_residual P h hn hred hsRed
    (add_pos_of_nonneg_of_pos P.hkm1 P.hk2)
    (fun _ hy => qssa_error_bound_global P h (fun y hyt => (hn y hyt).2.1) hy) ht

/-- Segel–Slemrod trajectory errors while the full substrate stays above `α s₀`.
The drift contribution is explicit in the small parameter `epsSS`. -/
theorem qssa_trajectory_error_bound_segel_slemrod (h : IsMMTrajectory P T e s c)
    (hn : IsNonnegTrajectory T e s c) (hred : IsReducedQSSATrajectory P T sRed cRed)
    (hsRed : 0 ≤ sRed 0) {α : ℝ} (hα : 0 < α) (hα₁ : α ≤ 1)
    (hfloor : ∀ y ∈ Icc 0 T, α * P.s0 ≤ s y) (ht : t ∈ Icc 0 T) :
    let r := P.k1 * (P.K_M + α * P.s0)
    let D := P.e0 / (4 * α ^ 2 * (1 + P.kappa) * (1 + P.sigma)) * P.epsSS
    let S := substrateErrorBound P s c sRed r D t
    |s t - sRed t| ≤ S ∧
      |c t - cRed t| ≤ |c 0 - cQSS P (s 0)| * Real.exp (-r * t) + D + P.eta * S :=
  trajectory_error_bound_of_residual P h hn hred hsRed
    (mul_pos P.hk1 (add_pos P.K_M_pos (mul_pos hα P.hs0)))
    (fun _ hy => qssa_error_bound_segel_slemrod P h hα hα₁ hfloor hy) ht

end
end FormalChem.Biochemistry.QSSA
