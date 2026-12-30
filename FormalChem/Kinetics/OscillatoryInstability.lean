module

public import FormalChem.Kinetics.OscillatoryInstability.NormalForm
public import FormalChem.Kinetics.OscillatoryInstability.ReturnMap
public import FormalChem.Kinetics.OscillatoryInstability.Amplitude

/-!
# Oscillatory instability of the homogeneous Brusselator

## Physical Scope

The step 2X + Y → 3X contributes x²y to X and −x²y to Y.
The feeds and rate constants are positive and constant. Both species share a
well-mixed compartment. The steady-state Jacobian has trace zero at
`B = 1 + A²`. The squared sum `(1 + A)²` is the upper boundary of the
complex-eigenvalue interval. The diffusion-mode expression
`(1 + A √(Dₓ/Dᵧ))²` has this squared-sum form at equal diffusivities, where diffusion shifts
both eigenvalues to the left and cannot destabilize a stable homogeneous state.

In the real rotation coordinates used below the first Lyapunov coefficient is
the cubic radial coefficient in the original dimensionless time. The exact
square-root radius and global radial attraction refer to the cubic normal form.
The true mass-action system has a periodic orbit above onset, obtained from
a fixed point of its two-crossing return map. Near onset the full kinetic
orbit has a transverse multiplier in (0,1). In the fixed linear rotation
coordinates its radius divided by √(B − Bc) lies uniformly in every open
bracket about 1/√(−2ℓ₁) for sufficiently small positive excess.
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
open scoped NNReal

variable {A B : ℝ}

/-- A positive definite quadratic energy in concentration displacement and
total-concentration displacement. -/
def energyForm (A τ u v : ℝ) : ℝ :=
  u^2 + τ*u*v + (A^2+τ^2/2)*v^2

/-- Local energy in coordinates centered at the homogeneous equilibrium. -/
def localEnergy (A B : ℝ) (z : ℝ × ℝ) : ℝ :=
  energyForm A (B-(1+A^2)) (z.1-A) (z.1+z.2-(A+B/A))

private theorem energy_lower (A τ u v : ℝ) :
    u^2/2 + A^2*v^2 ≤ energyForm A τ u v := by
  unfold energyForm
  nlinarith [sq_nonneg (u+τ*v)]

/-- Local energy vanishes exactly at the equilibrium. -/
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
    simp only [sub_self, zero_pow (by decide : 2 ≠ 0), zero_div, zero_add,
        add_sub_add_left_eq_sub] at lb
    have := nonpos_of_mul_nonpos_right lb (sq_pos_of_pos hA)
    exact Prod.ext rfl (by dsimp; nlinarith [sq_nonneg (y-B/A)])
  · rintro rfl
    simp [localEnergy, energyForm]

/-- Coefficient of the first displacement in the transformed velocity. -/
def damping (A B x : ℝ) := B*x/A - 1 - x^2

/-- Exact velocity in the displacements u=x-A and v=x+y-(A+B/A). -/
theorem displacement_velocity (hA : 0 < A) (B : ℝ) (z : ℝ × ℝ) :
    let w := velocity A B z
    (w.1, w.1+w.2) = (damping A B z.1 * (z.1-A) + z.1^2*(z.1+z.2-(A+B/A)), -(z.1-A)) := by
  apply Prod.ext <;> simp [velocity, field, damping] <;> field_simp <;> ring

/-- Polynomial giving the time derivative of the local energy. -/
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

private theorem quadratic_nonneg {a b d : ℝ} (ha : 0 < a) (h : 0 ≤ 4 * a * d - b ^ 2) (u v : ℝ) :
    0 ≤ a*u^2+b*u*v+d*v^2 := by
  apply nonneg_of_mul_nonneg_right (a := 4*a) _ (by positivity)
  linarith only [sq_nonneg (2*a*u+b*v), mul_nonneg h (sq_nonneg v)]

/-- On a small energy sublevel the nonlinear source (sign +1) has exponential
energy growth, and the nonlinear sink (sign -1) has exponential decay. -/
theorem nonlinear_energy_estimate (hA : 0 < A) {σ : ℝ} (hσ : 0 < σ * (B - (1 + A ^ 2))) :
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
theorem nonlinear_sink (hA : 0 < A) (hB : B < 1 + A ^ 2) :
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
    apply le_trans (le_of_eq ((de t (Ioo_subset_Icc_self ht)).hasDerivAt
        (Icc_mem_nhds ht.1 ht.2)).deriv)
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
theorem source_trapping_annulus (hA : 0 < A) (hB : 1 + A ^ 2 < B) (P : Polygon A B)
    {z₀ : ℝ × ℝ} (hz₀ : z₀ ∈ trappingPolygon P) (hne : z₀ ≠ (A, B / A)) :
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
  refine ⟨K, ⟨j, hj, rfl⟩, (compact_polygon P).inter_right (isClosed_Ici.preimage
      (continuous_energy A B)),
    ⟨hz₀, show j ≤ localEnergy A B z₀ from min_le_right ..⟩, inter_subset_left,
        fun p hp hz => ?_, fun {T} {z} hi sol => ?_⟩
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

/-- For every supercritical pair of feeds the original two kinetic equations
have a nonconstant positive periodic solution. The proof uses the two
successive crossings of x=A and a fixed point of the scalar return map. -/
theorem supercritical_periodic_orbit (hA : 0 < A) (hB : 1 + A ^ 2 < B) :
    ∃ γ T, IsPeriodicOrbit (velocity A B) γ T ∧
      ∀ t, 0 < (γ t).1 ∧ 0 < (γ t).2 := by
  have bp : 0 < B := by linarith [sq_nonneg A]
  let P := positiveTrap hA bp
  have sl : P.left < A := by nlinarith [P.feed_in, mul_pos bp P.left_pos]
  have su : B/A < P.top := (div_lt_iff₀ hA).2 (by
      nlinarith [P.top_in, mul_pos (sub_pos.mpr sl) P.top_pos])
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
      refine ⟨⟨⟨sl.le, mid.2.1.trans (by dsimp; linarith), hi, by dsimp; linarith [P.cap_in]⟩,
          ?_⟩, by linarith⟩
      change j ≤ localEnergy A B (A,y)
      rw [en,← sqd,mul_comm (d^2)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd.le p 2) hS.le
  have lh := ((sec P.top).1 ⟨htop,su⟩).1
  obtain ⟨γ, T, per, rng⟩ := cycle_of_section hA m lip.continuous hK
      (invariant_for_extension m P sub eq inv)
    (fun z hz => eq (sub hz) ▸ reg z hz) (eq.mono sub) lh (fun y => (sec y).symm)
  refine ⟨γ,T,per,fun t => ?_⟩
  have h := sub (rng ⟨t,rfl⟩)
  exact ⟨P.left_pos.trans_le h.1,P.bottom_pos.trans_le h.2.1⟩

private def tangentVelocity (B : ℝ) (z w : ℝ × ℝ) : ℝ × ℝ :=
  ((-(B+1)+2*z.1*z.2)*w.1+z.1^2*w.2,(B-2*z.1*z.2)*w.1-z.1^2*w.2)

private theorem velocity_along {z : ℝ → ℝ × ℝ} {w : ℝ × ℝ} {t : ℝ} (hd : HasDerivAt z w t)
    (A B : ℝ) :
    HasDerivAt (fun s => velocity A B (z s)) (tangentVelocity B (z t) w) t := by
  have x := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hd
  have y := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hd
  have q := (x.pow 2).mul y
  apply ((((hasDerivAt_const t A).sub (x.const_mul (B+1))).add q).prodMk
      ((x.const_mul B).sub q)).congr_deriv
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

/-- Signed area of the parallelogram spanned by two displacements. -/
def orientedArea (v w : ℝ × ℝ) := v.1*w.2-v.2*w.1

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
  have cont : Continuous γ := continuous_iff_continuousAt.mpr (fun t =>
      (per.trajectory t).continuousAt)
  have cd : Continuous D := by unfold D divergenceAt; fun_prop
  let I := fun t => ∫ s in (0:ℝ)..t, D s
  have dI (t : ℝ) : HasDerivAt I (D t) t := intervalIntegral.integral_hasDerivAt_right
    (cd.intervalIntegrable ..) cd.aestronglyMeasurable.stronglyMeasurableAtFilter cd.continuousAt
  let ratio := fun t => W t / Real.exp (I t)
  have dr (t : ℝ) : HasDerivAt ratio 0 t :=
    ((dW t).div (dI t).exp (Real.exp_pos _).ne').congr_deriv (by ring)
  have eq := is_const_of_deriv_eq_zero (fun t => (dr t).differentiableAt) (fun t =>
      (dr t).deriv) T 0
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
theorem nonlinear_asymptotic_stability (hA : 0 < A) (hB : 0 < B) (below : B < 1 + A ^ 2) :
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
theorem nonlinear_source_escape (hA : 0 < A) (above : 1 + A ^ 2 < B) :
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
  have rate (t : ℝ) (ht : 0 ≤ t) : k*E t ≤ energyRate A B (z t).1 ((z t).1-A)
      ((z t).1+(z t).2-(A+B/A)) := by
    simpa using est (z t) (show E t < c from hall t ht).le
  have ce : ContinuousOn E (Ici 0) := fun t ht => (deriv t ht).continuousWithinAt
  have mono : MonotoneOn E (Ici 0) := monotoneOn_of_deriv_nonneg (convex_Ici _) ce
    (fun t ht => (deriv t (interior_subset ht)).differentiableWithinAt.mono interior_subset) (by
      intro t ht
      rw [interior_Ici] at ht
      exact (mul_nonneg hk.le (lb t)).trans ((rate t ht.le).trans_eq
        ((deriv t ht.le).hasDerivAt (Ici_mem_nhds ht)).deriv.symm))
  let g := fun t => E t-t*(k*E 0)
  have dg (t : ℝ) (ht : 0 ≤ t) := (deriv t ht).sub (((hasDerivAt_id t).mul_const
      (k*E 0)).hasDerivWithinAt)
  have mg : MonotoneOn g (Ici 0) := monotoneOn_of_deriv_nonneg (convex_Ici _) (ce.sub (by fun_prop))
    (fun t ht => (dg t (interior_subset ht)).differentiableWithinAt.mono interior_subset) (by
      intro t ht
      rw [interior_Ici] at ht
      apply le_trans _ (le_of_eq ((dg t ht.le).hasDerivAt (Ici_mem_nhds ht)).deriv.symm)
      linarith only [rate t ht.le, mul_le_mul_of_nonneg_left (mono (a := 0)
          (b := t) self_mem_Ici (show 0 ≤ t from ht.le) ht.le) hk.le])
  let t := c/(k*E 0)
  have ht : 0 ≤ t := (div_pos hc (mul_pos hk epos)).le
  have h := mg self_mem_Ici ht ht
  change E 0-0*_ ≤ E t-t*(k*E 0) at h
  rw [div_mul_cancel₀ c (mul_pos hk epos).ne'] at h
  linarith only [h,show E t < c from hall t ht,epos]

end FormalChem.Kinetics.OscillatoryInstability

end
