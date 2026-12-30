module

public import Chemlib.Kinetics.ActivatedRateInterface
public import Chemlib.Foundations.Premises
public import Chemlib.Foundations.QuantityBridge
public import Chemlib.Kinetics.DiffusionControlled
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Kramers barrier crossing

For a parabolic barrier the unstable Langevin mode solves
`λ² + γλ - ωb² = 0`. Its ratio to the barrier frequency gives the
spatial-diffusion transmission factor. Energy diffusion uses the barrier
action (one closed orbit integral of momentum against displacement).
We take addition of the two resistances as an interpolation assumption and
prove turnover for both the full spatial factor and its overdamped replacement.

## Physical Scope

The physical setting is classical thermal escape over a high barrier in one
dimension, with harmonic well and inverted parabolic barrier approximations.
The parameter record supplies positive frequencies, thermal energy and action;
the results are algebraic in the barrier height. Friction is per unit mass.
The series law specifies the interpolation between the limiting regimes.

Reference: H. A. Kramers, Physica 7 (1940), 284–304.
- Quantities use the units and types declared by this module.
- Positivity and regularity hypotheses mark its admissible regime.
- Equations follow the stated coordinates and constitutive conventions.
- Results cover the finite or asymptotic regime in their hypotheses.
- Behavior outside those hypotheses is not inferred by these results.
-/

@[expose] public section

namespace FormalChem.Kinetics.KramersEscape

open Filter Set
open scoped Topology
noncomputable section

/-- Frequencies at the well and barrier, barrier height, thermal energy
`kT = k_B T`, and action at the barrier energy. -/
structure Parameters where
  /-- Well frequency. -/
  ω₀ : ℝ
  /-- Barrier frequency magnitude. -/
  ωb : ℝ
  /-- Barrier height. -/
  ΔU : ℝ
  /-- Thermal energy. -/
  kT : ℝ
  /-- Action at the barrier. -/
  action : ℝ
  well_pos : 0 < ω₀
  barrier_pos : 0 < ωb
  thermal_pos : 0 < kT
  action_pos : 0 < action

variable (p : Parameters)

/-- Harmonic-well transition-state rate. -/
def tst : ℝ := p.ω₀ / (2 * Real.pi) * Real.exp (-p.ΔU / p.kT)

private lemma tst_pos : 0 < tst p :=
  mul_pos (div_pos p.well_pos (by positivity)) (Real.exp_pos _)

/-- Growing mode of the linearized barrier dynamics. -/
def unstableMode (γ : ℝ) : ℝ := Real.sqrt (γ ^ 2 / 4 + p.ωb ^ 2) - γ / 2

/-- Eliminating the velocity from the two linearized Langevin equations
for a nonzero exponential mode yields the characteristic polynomial. -/
theorem langevin_mode_iff (γ z : ℝ) :
    (∃ x v : ℝ, (x ≠ 0 ∨ v ≠ 0) ∧ v = z * x ∧ p.ωb ^ 2 * x - γ * v = z * v) ↔
      z ^ 2 + γ * z - p.ωb ^ 2 = 0 := by
  constructor
  · rintro ⟨x, v, nonzero, rfl, eqn⟩
    have hx : x ≠ 0 := by
      rintro rfl
      simp at nonzero
    apply (mul_eq_zero.mp (show (z ^ 2 + γ * z - p.ωb ^ 2) * x = 0 by
      nlinarith only [eqn])).resolve_right hx
  · intro h
    exact ⟨1, z, Or.inl one_ne_zero, by ring, by nlinarith only [h]⟩

/-- The barrier mode is the unique positive root of the characteristic equation. -/
theorem unstableMode_unique (γ : ℝ) :
    (0 < unstableMode p γ ∧ (unstableMode p γ) ^ 2 + γ * unstableMode p γ - p.ωb ^ 2 = 0) ∧
    ∀ z > 0, z ^ 2 + γ * z - p.ωb ^ 2 = 0 → z = unstableMode p γ := by
  have hb := sq_pos_of_pos p.barrier_pos
  have hs := Real.sq_sqrt (by positivity : 0 ≤ γ ^ 2 / 4 + p.ωb ^ 2)
  have hn := Real.sqrt_nonneg (γ ^ 2 / 4 + p.ωb ^ 2)
  have bound : |γ / 2| < Real.sqrt (γ ^ 2 / 4 + p.ωb ^ 2) := by
    apply (sq_lt_sq₀ (abs_nonneg _) hn).mp
    rw [sq_abs]
    linarith only [hs, hb]
  have hp : 0 < unstableMode p γ := by
    unfold unstableMode
    linarith [le_abs_self (γ / 2)]
  have eqn : (unstableMode p γ) ^ 2 + γ * unstableMode p γ - p.ωb ^ 2 = 0 := by
    unfold unstableMode
    nlinarith only [hs]
  refine ⟨⟨hp, eqn⟩, fun x hx he => ?_⟩
  have hprod : (x - unstableMode p γ) * (x + unstableMode p γ + γ) = 0 := by
    nlinarith only [eqn, he]
  rcases mul_eq_zero.mp hprod with h | h
  · linarith
  · nlinarith only [h, he, hb, mul_pos hx hp, congrArg (x * ·) h]

/-- Transmission coefficient relative to the barrier frequency. -/
def transmission (γ : ℝ) : ℝ := unstableMode p γ / p.ωb

/-- Explicit friction dependence of the transmission coefficient. -/
theorem transmission_formula (γ : ℝ) :
    transmission p γ = Real.sqrt ((γ / (2 * p.ωb)) ^ 2 + 1) - γ / (2 * p.ωb) := by
  have h : (γ / (2 * p.ωb)) ^ 2 + 1 = (γ ^ 2 / 4 + p.ωb ^ 2) / p.ωb ^ 2 := by
    field_simp [p.barrier_pos.ne']
    ring
  rw [h, Real.sqrt_div (by positivity), Real.sqrt_sq p.barrier_pos.le]
  unfold transmission unstableMode
  ring

private def radius (b γ : ℝ) := Real.sqrt (γ ^ 2 + b ^ 2)

private lemma radius_pos {b : ℝ} (hb : 0 < b) (x : ℝ) : 0 < radius b x :=
  Real.sqrt_pos.2 (add_pos_of_nonneg_of_pos (sq_nonneg x) (sq_pos_of_pos hb))

private lemma radius_sq (b x : ℝ) : (radius b x) ^ 2 = x ^ 2 + b ^ 2 :=
  Real.sq_sqrt (by positivity)

private lemma radius_deriv {b : ℝ} (hb : 0 < b) (x : ℝ) :
    HasDerivAt (radius b) (x / radius b x) x := by
  have d := (((hasDerivAt_id x).pow 2).add_const (b ^ 2)).sqrt
    (by dsimp; positivity)
  apply d.congr_deriv
  simp [radius]
  ring

/-- The conjugate expression avoids cancellation at large friction. -/
private lemma transmission_conjugate (γ : ℝ) (hg : 0 ≤ γ) :
    transmission p γ = (2 * p.ωb) / (radius (2 * p.ωb) γ + γ) := by
  have h := (unstableMode_unique p γ).1
  have hr := radius_pos (b := 2 * p.ωb) (by have := p.barrier_pos; positivity) γ
  have he : 2 * unstableMode p γ + γ = radius (2 * p.ωb) γ := by
    apply (sq_eq_sq₀ (by linarith [h.1]) hr.le).mp
    rw [radius_sq]
    nlinarith only [h.2]
  unfold transmission
  apply (div_eq_div_iff p.barrier_pos.ne' (add_pos_of_pos_of_nonneg hr hg).ne').2
  rw [← he]
  nlinarith only [h.2]

private lemma transmission_zero : transmission p 0 = 1 := by
  simp [transmission_formula]

/-- Transmission decreases strictly with nonnegative friction. -/
theorem transmission_strictAnti : StrictAntiOn (transmission p) (Ici 0) := by
  intro x hx y hy hxy
  rw [transmission_conjugate p x hx, transmission_conjugate p y hy]
  have hb : 0 < 2 * p.ωb := by linarith [p.barrier_pos]
  apply div_lt_div_of_pos_left hb (add_pos_of_pos_of_nonneg (radius_pos hb x) hx)
  apply add_lt_add_of_le_of_lt _ hxy
  exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (y - x), mul_nonneg hx (sub_nonneg.mpr hxy.le)])

/-- Positive friction gives transmission strictly between zero and one. -/
theorem transmission_bounds {γ : ℝ} (hg : 0 < γ) :
    0 < transmission p γ ∧ transmission p γ < 1 :=
  ⟨div_pos (unstableMode_unique p γ).1.1 p.barrier_pos,
   transmission_zero p ▸ transmission_strictAnti p
       (show (0:ℝ) ∈ Ici 0 from Set.mem_Ici.mpr le_rfl) hg.le hg⟩

/-- Escape rate in the spatial diffusion regime. -/
def spatialRate (γ : ℝ) : ℝ := transmission p γ * tst p

private lemma spatial_pos {γ : ℝ} (hg : 0 < γ) : 0 < spatialRate p γ :=
  mul_pos (transmission_bounds p hg).1 (tst_pos p)

/-- The spatial rate tends to the transition state rate at weak friction. -/
theorem spatialRate_weak_limit : Tendsto (spatialRate p) (𝓝[>] 0) (𝓝 (tst p)) := by
  have hc : Continuous (spatialRate p) := by
    unfold spatialRate transmission unstableMode
    fun_prop
  simpa [spatialRate, transmission_zero] using
    (hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds :
      Tendsto (spatialRate p) (𝓝[>] 0) (𝓝 (spatialRate p 0)))

private lemma transmission_vanishes : Tendsto (transmission p) atTop (𝓝 0) := by
  have inf : Tendsto (fun γ => radius (2 * p.ωb) γ + γ) atTop atTop :=
    tendsto_atTop_mono (fun γ => le_add_of_nonneg_left (Real.sqrt_nonneg _)) tendsto_id
  apply (inf.const_div_atTop (2 * p.ωb)).congr'
  filter_upwards [eventually_ge_atTop (0:ℝ)] with γ hg using (transmission_conjugate p γ hg).symm

/-- Leading inverse friction coefficient of the spatial rate. -/
theorem spatialRate_strong_limit :
    Tendsto (fun γ => γ * spatialRate p γ) atTop (𝓝 (p.ωb * tst p)) := by
  have lim := (((transmission_vanishes p).pow 2).const_sub 1).const_mul p.ωb
  apply (by simpa using lim.mul_const (tst p) :
    Tendsto (fun γ => p.ωb * (1 - transmission p γ ^ 2) * tst p) atTop _).congr
  intro γ
  have eqn := (unstableMode_unique p γ).1.2
  unfold spatialRate transmission
  field_simp [p.barrier_pos.ne']
  linear_combination -tst p * eqn

/-- The spatial rate is asymptotic to the overdamped expression. -/
theorem spatialRate_overdamped_ratio :
    Tendsto (fun γ => spatialRate p γ / (p.ωb * tst p / γ)) atTop (𝓝 1) := by
  have h := (spatialRate_strong_limit p).div_const (p.ωb * tst p)
  apply (by simpa [(mul_pos p.barrier_pos (tst_pos p)).ne'] using h :
    Tendsto (fun γ => γ * spatialRate p γ / (p.ωb * tst p)) atTop (𝓝 1)).congr
  intro γ
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  ring

/-- Under unit-mass Einstein scaling D(γ) = kT / γ, the limiting ratio to
Smoluchowski uptake at an absorbing sphere is finite and explicit. -/
theorem spatialRate_to_smoluchowski {R bulk : ℝ} {c g : ℝ → ℝ}
    (steady : Chemlib.Kinetics.DiffusionControlled.SteadyExterior R bulk c g)
    (hR : 0 < R) (hb : 0 < bulk) (absorb : c R = 0) :
    Tendsto (fun γ => spatialRate p γ /
      Chemlib.Kinetics.DiffusionControlled.uptakeRate R (p.kT / γ) bulk g) atTop
      (𝓝 (p.ωb * tst p / (4 * Real.pi * R * p.kT))) := by
  apply ((spatialRate_strong_limit p).div_const _).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with γ _hg
  rw [Chemlib.Kinetics.DiffusionControlled.smoluchowski_rate steady hR hb absorb]
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  ring

/-- Energy loss per unit friction in thermal units, times the TST rate. -/
def energySlope : ℝ := p.action / p.kT * tst p

/-- Energy diffusion rate linear in friction. -/
def energyRate (γ : ℝ) : ℝ := γ * energySlope p

private lemma slope_pos : 0 < energySlope p :=
  mul_pos (div_pos p.action_pos p.thermal_pos) (tst_pos p)

/-- Scaling friction scales the energy rate by the same factor. -/
theorem energyRate_linear (a γ : ℝ) : energyRate p (a * γ) = a * energyRate p γ := by
  simp [energyRate, mul_assoc]

/-- The energy rate has constant friction derivative. -/
theorem energyRate_hasDerivAt (γ : ℝ) : HasDerivAt (energyRate p) (energySlope p) γ := by
  have h : HasDerivAt (energyRate p) (1 * energySlope p) γ :=
    (hasDerivAt_id γ).mul_const (energySlope p)
  simpa using h

/-- The energy rate increases strictly with friction. -/
theorem energyRate_strictMono : StrictMono (energyRate p) :=
  fun _ _ h => mul_lt_mul_of_pos_right h (slope_pos p)

/-- The energy rate vanishes at weak friction. -/
theorem energyRate_weak_limit : Tendsto (energyRate p) (𝓝[>] 0) (𝓝 0) := by
  unfold energyRate
  simpa using
    (tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0)).mul_const
      (energySlope p)

/-- If the energy rate is `aγ` and the spatial resistance is `r γ`,
clearing the singular energy resistance gives a formula regular at zero. -/
private def series (a : ℝ) (r : ℝ → ℝ) (γ : ℝ) := a * γ / (1 + a * γ * r γ)

private def spatialResistance (γ : ℝ) :=
  (radius (2 * p.ωb) γ + γ) / (2 * p.ωb * tst p)

/-- Escape rate combining energy and spatial diffusion in series. -/
@[no_expose] def escapeRate := series (energySlope p) (spatialResistance p)

private lemma resistance_eq {γ : ℝ} (hg : 0 ≤ γ) :
    spatialResistance p γ = 1 / spatialRate p γ := by
  rw [spatialRate, transmission_conjugate p γ hg]
  unfold spatialResistance
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv, one_mul]
  ring

private lemma series_product {a γ s : ℝ} {r : ℝ → ℝ} (hs : 0 < s)
    (hr : r γ = 1 / s) : series a r γ = (a * γ) * s / (a * γ + s) := by
  unfold series
  rw [hr]
  rw [show 1 + a * γ * (1 / s) = (a * γ + s) / s by field_simp [hs.ne']; ring]
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  ring

private lemma harmonic_bounds {e s : ℝ} (he : 0 < e) (hs : 0 < s) :
    0 < e * s / (e+s) ∧ e * s / (e+s) < min e s := by
  refine ⟨by positivity, lt_min ((div_lt_iff₀ (add_pos he hs)).2 ?_)
    ((div_lt_iff₀ (add_pos he hs)).2 ?_)⟩
  · nlinarith [sq_pos_of_pos he]
  · nlinarith [sq_pos_of_pos hs]

/-- The combined rate equals the product of the rates divided by their sum. -/
theorem escapeRate_product {γ : ℝ} (hg : 0 < γ) :
    escapeRate p γ = energyRate p γ * spatialRate p γ / (energyRate p γ + spatialRate p γ) := by
  simpa [escapeRate, energyRate, mul_comm (energySlope p) γ] using
    series_product (a := energySlope p) (spatial_pos p hg) (resistance_eq p hg.le)

/-- The reciprocal escape rate is the sum of the two resistances. -/
theorem escapeRate_resistances {γ : ℝ} (hg : 0 < γ) :
    1 / escapeRate p γ = 1 / energyRate p γ + 1 / spatialRate p γ := by
  have he : 0 < energyRate p γ := mul_pos hg (slope_pos p)
  have hs := spatial_pos p hg
  rw [escapeRate_product p hg]
  field_simp [he.ne', hs.ne', (add_pos he hs).ne']
  ring

/-- The combined rate is bounded by both rates and the transition state rate. -/
theorem escapeRate_bounds {γ : ℝ} (hg : 0 < γ) :
    0 < escapeRate p γ ∧ escapeRate p γ < min (energyRate p γ) (spatialRate p γ) ∧
      min (energyRate p γ) (spatialRate p γ) < tst p := by
  have h := harmonic_bounds (show 0 < energyRate p γ from mul_pos hg (slope_pos p))
      (spatial_pos p hg)
  rw [escapeRate_product p hg]
  exact ⟨h.1, h.2, (min_le_right ..).trans_lt
    (by
      simpa only [spatialRate, one_mul] using
        mul_lt_mul_of_pos_right (transmission_bounds p hg).2 (tst_pos p))⟩

private lemma series_weak {a : ℝ} {r : ℝ → ℝ} (ha : 0 < a) (hc : ContinuousAt r 0) :
    Tendsto (fun γ => series a r γ / (a * γ)) (𝓝[>] 0) (𝓝 1) ∧
    Tendsto (series a r) (𝓝[>] 0) (𝓝 0) := by
  have h : ContinuousAt (fun γ => 1 / (1 + a * γ * r γ)) 0 := by fun_prop (disch := simp)
  have l : Tendsto (fun γ => 1 / (1 + a * γ * r γ)) (𝓝[>] 0) (𝓝 1) := by
    simpa using h.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  constructor
  · apply l.congr'
    filter_upwards [self_mem_nhdsWithin] with γ hγ
    change 0 < γ at hγ
    unfold series
    field_simp [ha.ne', hγ.ne']
  · have e : Tendsto (fun γ : ℝ => a * γ) (𝓝[>] 0) (𝓝 0) := by
      simpa using (tendsto_id.mono_left nhdsWithin_le_nhds :
        Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0)).const_mul a
    unfold series
    simpa [div_eq_mul_inv] using e.mul l

private lemma series_strong {a : ℝ} {r s : ℝ → ℝ} (ha : 0 < a)
    (hs : ∀ x > 0, 0 < s x) (hr : ∀ x > 0, r x = 1 / s x)
    (hl : Tendsto s atTop (𝓝 0)) :
    Tendsto (fun γ => series a r γ / s γ) atTop (𝓝 1) ∧
    Tendsto (series a r) atTop (𝓝 0) := by
  have e : Tendsto (fun γ : ℝ => a * γ) atTop atTop := tendsto_id.const_mul_atTop ha
  have q : Tendsto (fun γ => s γ / (a * γ)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using hl.mul (e.const_div_atTop 1)
  have rat : Tendsto (fun γ => series a r γ / s γ) atTop (𝓝 1) := by
    apply (by simpa [one_div] using (q.const_add 1).inv₀ (by norm_num) :
      Tendsto (fun γ => (1:ℝ) / (1 + s γ / (a * γ))) atTop (𝓝 1)).congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with γ hg
    rw [series_product (hs γ hg) (hr γ hg)]
    have he := mul_pos ha hg
    field_simp [(hs γ hg).ne', he.ne', (add_pos he (hs γ hg)).ne']
  refine ⟨rat, ?_⟩
  apply (by simpa using rat.mul hl :
    Tendsto (fun γ => series a r γ / s γ * s γ) atTop (𝓝 0)).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with γ hg using div_mul_cancel₀ _ (hs γ hg).ne'

/-- At weak friction the escape rate vanishes like the energy rate. -/
theorem escapeRate_weak_limits :
    Tendsto (fun γ => escapeRate p γ / energyRate p γ) (𝓝[>] 0) (𝓝 1) ∧
    Tendsto (escapeRate p) (𝓝[>] 0) (𝓝 0) := by
  have hc : ContinuousAt (spatialResistance p) 0 := by unfold spatialResistance radius; fun_prop
  simpa [escapeRate, energyRate, mul_comm _ (energySlope p)] using series_weak (slope_pos p) hc

/-- At strong friction the escape rate vanishes like the spatial rate. -/
theorem escapeRate_strong_limits :
    Tendsto (fun γ => escapeRate p γ / spatialRate p γ) atTop (𝓝 1) ∧
    Tendsto (escapeRate p) atTop (𝓝 0) := by
  apply series_strong (slope_pos p) (fun _ => spatial_pos p) (fun _ h => resistance_eq p h.le)
  unfold spatialRate
  simpa using (transmission_vanishes p).mul_const (tst p)

/-- Series interpolation with the spatial rate replaced by its asymptote c₂ / γ. -/
@[no_expose] def overdampedBridge (c₁ c₂ : ℝ) := series c₁ (fun γ => γ / c₂)

/-- Reciprocal rates add in the overdamped interpolation. -/
theorem overdampedBridge_resistances {a b γ : ℝ} (ha : 0 < a) (hb : 0 < b) (hg : 0 < γ) :
    1 / overdampedBridge a b γ = 1 / (a * γ) + γ / b := by
  unfold overdampedBridge series
  field_simp [ha.ne', hb.ne', hg.ne', (by positivity : 1 + a * γ * (γ / b) ≠ 0)]

/-- The overdamped interpolation lies below both component rates. -/
theorem overdampedBridge_product_bounds {a b γ : ℝ} (ha : 0 < a) (hb : 0 < b) (hg : 0 < γ) :
    overdampedBridge a b γ = (a * γ) * (b / γ) / (a * γ + b / γ) ∧
    0 < overdampedBridge a b γ ∧ overdampedBridge a b γ < min (a * γ) (b / γ) := by
  have h : overdampedBridge a b γ = (a * γ) * (b / γ) / (a * γ + b / γ) :=
    series_product (div_pos hb hg) (by simp)
  exact ⟨h, h ▸ harmonic_bounds (mul_pos ha hg) (div_pos hb hg)⟩

/-- Weak and strong friction limits of the overdamped interpolation. -/
theorem overdampedBridge_limits {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (Tendsto (fun γ => overdampedBridge a b γ / (a * γ)) (𝓝[>] 0) (𝓝 1) ∧
      Tendsto (overdampedBridge a b) (𝓝[>] 0) (𝓝 0)) ∧
    (Tendsto (fun γ => overdampedBridge a b γ / (b / γ)) atTop (𝓝 1) ∧
      Tendsto (overdampedBridge a b) atTop (𝓝 0)) :=
  ⟨series_weak ha (by fun_prop), series_strong ha (fun _ hg => div_pos hb hg)
    (fun _ _ => by simp) (tendsto_id.const_div_atTop b)⟩

/-- A stationary strict global maximum on positive frictions, including
the direction of variation on both sides. -/
structure TurnoverAt (f : ℝ → ℝ) (m : ℝ) : Prop where
  interior_pos : 0 < m
  stationary : HasDerivAt f 0 m
  rising : StrictMonoOn f (Ioc 0 m)
  falling : StrictAntiOn f (Ici m)
  strict_max : ∀ x > 0, x ≠ m → f x < f m

private lemma series_deriv {a x d : ℝ} {r : ℝ → ℝ} (h : HasDerivAt r d x)
    (hn : 1 + a * x * r x ≠ 0) :
    HasDerivAt (series a r) (a * (1 - a * x ^ 2 * d) / (1 + a * x * r x) ^ 2) x := by
  have lin := (hasDerivAt_id x).const_mul a
  apply (lin.fun_div ((lin.mul h).const_add 1) hn).congr_deriv
  dsimp
  ring

/-- At a crossing of aγ²r'(γ) = 1, the quotient rule and the
mean value theorem give strict turnover. -/
private lemma turnover_of_crossing {a m : ℝ} {r d : ℝ → ℝ}
    (ha : 0 < a) (hm : 0 < m) (hr : ∀ x > 0, 0 ≤ r x)
    (hd : ∀ x > 0, HasDerivAt r (d x) x)
    (mono : StrictMonoOn (fun x => a * x ^ 2 * d x) (Ici 0)) (cross : a * m ^ 2 * d m = 1) :
    TurnoverAt (series a r) m := by
  have D (x : ℝ) (hx : 0 < x) := series_deriv (hd x hx)
    (by have := hr x hx; positivity : 1 + a * x * r x ≠ 0)
  have rise : StrictMonoOn (series a r) (Ioc 0 m) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioc ..) (fun x hx =>
        (D x hx.1).continuousAt.continuousWithinAt)
    intro x hx
    rw [interior_Ioc] at hx
    rw [(D x hx.1).deriv]
    have h := mono (mem_Ici.mpr hx.1.le) (mem_Ici.mpr hm.le) hx.2
    change a * x ^ 2 * d x < a * m ^ 2 * d m at h
    rw [cross] at h
    have := hr x hx.1
    have : 0 < x := hx.1
    exact div_pos (mul_pos ha (sub_pos.mpr h)) (by positivity)
  have fall : StrictAntiOn (series a r) (Ici m) := by
    apply strictAntiOn_of_deriv_neg (convex_Ici ..)
      (fun x hx => (D x (hm.trans_le hx)).continuousAt.continuousWithinAt)
    intro x hx
    rw [interior_Ici, mem_Ioi] at hx
    rw [(D x (hm.trans hx)).deriv]
    have h := mono (mem_Ici.mpr hm.le) (mem_Ici.mpr (hm.trans hx).le) hx
    change a * m ^ 2 * d m < a * x ^ 2 * d x at h
    rw [cross] at h
    have := hr x (hm.trans hx)
    have := hm.trans hx
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg ha (sub_neg.mpr h)) (by positivity)
  refine ⟨hm, by simpa [cross] using D m hm, rise, fall, ?_⟩
  intro x hx ne
  rcases lt_or_gt_of_ne ne with lt | gt
  · exact rise ⟨hx, lt.le⟩ ⟨hm, le_rfl⟩ lt
  · exact fall (mem_Ici.mpr le_rfl) (mem_Ici.mpr gt.le) gt

/-- A turnover point is unique. -/
theorem turnoverAt_unique {f : ℝ → ℝ} {m n : ℝ} (hm : TurnoverAt f m) (hn : TurnoverAt f n) :
    m = n := by
  by_contra h
  exact (hm.strict_max n hn.interior_pos (Ne.symm h)).asymm (hn.strict_max m hm.interior_pos h)

/-- The overdamped interpolation peaks where its two resistances agree. -/
theorem overdampedBridge_turnover {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    TurnoverAt (overdampedBridge a b) (Real.sqrt (b / a)) := by
  apply turnover_of_crossing (d := fun _ => 1 / b) ha (Real.sqrt_pos.2 (div_pos hb ha))
    (fun _ hx => (div_pos hx hb).le) (fun x _ => (hasDerivAt_id x).div_const b)
  · intro x hx y hy hxy
    exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left ((sq_lt_sq₀ hx hy).2 hxy) ha)
      (one_div_pos.mpr hb)
  · rw [Real.sq_sqrt (div_pos hb ha).le]
    field_simp

private lemma normalizedFriction_mono {b : ℝ} (hb : 0 < b) :
    StrictMono (fun x => x / radius b x) := by
  apply strictMono_of_deriv_pos
  intro x
  have hr := radius_pos hb x
  change 0 < deriv (fun y => id y / radius b y) x
  rw [((hasDerivAt_id x).fun_div (radius_deriv hb x) hr.ne').deriv]
  apply div_pos _ (sq_pos_of_pos hr)
  simp only [one_mul, id_eq]
  rw [← mul_div_assoc, sub_pos, div_lt_iff₀ hr]
  nlinarith only [radius_sq b x, sq_pos_of_pos hb]

/-- The exact spatial resistance has slope (1 + γ/√(γ²+b²)) / (b k_TST)
where b = 2ωb. The scaled slope rises from zero through one. -/
theorem escapeRate_turnover : ∃! m, TurnoverAt (escapeRate p) m := by
  let b := 2 * p.ωb
  let B := b * tst p
  let a := energySlope p
  let d := fun x => (x / radius b x + 1) / B
  let F := fun x : ℝ => a * x ^ 2 * d x
  have hb : 0 < b := by dsimp [b]; linarith [p.barrier_pos]
  have hB : 0 < B := mul_pos hb (tst_pos p)
  have ha : 0 < a := slope_pos p
  have hd (x : ℝ) : HasDerivAt (spatialResistance p) (d x) x :=
    ((radius_deriv hb x).add (hasDerivAt_id x)).div_const B
  have hmono : StrictMonoOn F (Ici 0) := by
    intro x hx y hy hxy
    have dx : 0 < d x := div_pos (add_pos_of_nonneg_of_pos
      (div_nonneg hx (radius_pos hb x).le) zero_lt_one) hB
    have dxy : d x ≤ d y := by
      exact div_le_div_of_nonneg_right
        (add_le_add_left ((normalizedFriction_mono hb hxy).le) 1) hB.le
    exact (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left ((sq_lt_sq₀ hx hy).2
        hxy) ha) dx).trans_le
      (mul_le_mul_of_nonneg_left dxy (mul_nonneg ha.le (sq_nonneg y)))
  have hc : Continuous F := by
    dsimp [F, d]
    exact (continuous_const.mul (continuous_id.pow 2)).mul
      (((continuous_id.div (by unfold radius; fun_prop) (fun x => (radius_pos hb x).ne')).add
        continuous_const).div_const B)
  let u := Real.sqrt (B / a)
  have hu : 0 < u := Real.sqrt_pos.2 (div_pos hB ha)
  have hu2 : u ^ 2 = B / a := Real.sq_sqrt (div_pos hB ha).le
  have hFu : 1 ≤ F u := by
    dsimp only [F, d]
    rw [hu2, show a * (B / a) = B by field_simp, ← mul_div_assoc, mul_div_cancel_left₀ _ hB.ne']
    have h := div_nonneg hu.le (radius_pos hb u).le
    linarith
  have hF0 : F 0 = 0 := by simp [F]
  obtain ⟨m, hmem, hcross⟩ := intermediate_value_Icc hu.le hc.continuousOn
    (show 1 ∈ Icc (F 0) (F u) from ⟨by rw [hF0]; norm_num, hFu⟩)
  have hm : 0 < m := lt_of_le_of_ne hmem.1 (by intro e; rw [← e, hF0] at hcross; norm_num at hcross)
  have peak : TurnoverAt (escapeRate p) m := turnover_of_crossing ha hm
    (fun x hx => div_nonneg (add_pos (radius_pos hb x) hx).le hB.le)
    (fun x _ => hd x) hmono hcross
  exact ⟨m, peak, fun _ other => turnoverAt_unique other peak⟩

/-- The overdamped peak location for the full escape problem: replacing the
spatial rate with its Smoluchowski asymptote `ωb · k_TST / γ` puts the turnover
at `√(ωb · k_TST / energySlope)`, matching `overdampedBridge_turnover`. -/
def overdampedPeak : ℝ := Real.sqrt (p.ωb * tst p / energySlope p)

/-- Explicit friction at the peak of the overdamped interpolation. -/
theorem overdampedPeak_eq :
    overdampedPeak p =
      Real.sqrt (p.ωb * tst p / energySlope p) := rfl

/-- Including the full spatial factor in the series-resistance interpolation shifts the
Kramers turnover to stronger friction than the overdamped (Smoluchowski) interpolation: every
stationary maximum of the full-spatial-factor interpolated escape rate lies strictly above the
overdamped peak, so the two peak locations are distinct. -/
theorem escapeRate_peak_gt_overdamped {m : ℝ} (hm : TurnoverAt (escapeRate p) m) :
    overdampedPeak p < m := by
  have hb : (0 : ℝ) < 2 * p.ωb := by linarith [p.barrier_pos]
  have hB : (0 : ℝ) < 2 * p.ωb * tst p := mul_pos hb (tst_pos p)
  have ha : 0 < energySlope p := slope_pos p
  have hm0 : 0 < m := hm.interior_pos
  let d : ℝ → ℝ := fun x => (x / radius (2 * p.ωb) x + 1) / (2 * p.ωb * tst p)
  have hd : ∀ x, HasDerivAt (spatialResistance p) (d x) x := fun x =>
    ((radius_deriv hb x).add (hasDerivAt_id x)).div_const _
  have hresm : 0 < spatialResistance p m := by
    rw [resistance_eq p hm0.le]; exact one_div_pos.mpr (spatial_pos p hm0)
  have hden : (1 : ℝ) + energySlope p * m * spatialResistance p m ≠ 0 := by
    have h1 : 0 < energySlope p * m * spatialResistance p m := mul_pos (mul_pos ha hm0) hresm
    intro h; linarith
  have hder : HasDerivAt (escapeRate p)
      (energySlope p * (1 - energySlope p * m ^ 2 * d m) /
        (1 + energySlope p * m * spatialResistance p m) ^ 2) m :=
    series_deriv (hd m) hden
  have hzero := hder.unique hm.stationary
  have hnum : energySlope p * (1 - energySlope p * m ^ 2 * d m) = 0 :=
    (div_eq_zero_iff.mp hzero).resolve_right (pow_ne_zero 2 hden)
  have hcross : energySlope p * m ^ 2 * d m = 1 := by
    have h := (mul_eq_zero.mp hnum).resolve_left ha.ne'
    linarith
  let F : ℝ → ℝ := fun x => energySlope p * x ^ 2 * d x
  have hmono : StrictMonoOn F (Ici 0) := by
    intro x hx y hy hxy
    have dx : 0 < d x := div_pos (add_pos_of_nonneg_of_pos
      (div_nonneg hx (radius_pos hb x).le) zero_lt_one) hB
    have dxy : d x ≤ d y := by
      have hmon := (normalizedFriction_mono hb hxy).le
      exact div_le_div_of_nonneg_right (by linarith) hB.le
    exact (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left ((sq_lt_sq₀ hx hy).2
        hxy) ha) dx).trans_le
      (mul_le_mul_of_nonneg_left dxy (mul_nonneg ha.le (sq_nonneg y)))
  have hXnn : 0 ≤ p.ωb * tst p / energySlope p :=
    div_nonneg (mul_nonneg p.barrier_pos.le (tst_pos p).le) ha.le
  have hs0 : 0 < overdampedPeak p :=
    Real.sqrt_pos.2 (div_pos (mul_pos p.barrier_pos (tst_pos p)) ha)
  have hs2 : overdampedPeak p ^ 2 = p.ωb * tst p / energySlope p := Real.sq_sqrt hXnn
  have hrs : 0 < radius (2 * p.ωb) (overdampedPeak p) := radius_pos hb _
  have hlt : overdampedPeak p / radius (2 * p.ωb) (overdampedPeak p) < 1 := by
    rw [div_lt_one hrs]
    nlinarith [radius_sq (2 * p.ωb) (overdampedPeak p), sq_pos_of_pos hb, hrs, hs0]
  have haB : energySlope p * overdampedPeak p ^ 2 = p.ωb * tst p := by
    rw [hs2]; field_simp
  have cancel : ∀ k X : ℝ, k ≠ 0 → k * (X / (2 * k)) = X / 2 := by
    intro k X hk; field_simp
  have hFs : F (overdampedPeak p) < 1 := by
    have hval : F (overdampedPeak p)
        = (overdampedPeak p / radius (2 * p.ωb) (overdampedPeak p) + 1) / 2 := by
      change energySlope p * overdampedPeak p ^ 2 *
          ((overdampedPeak p / radius (2 * p.ωb) (overdampedPeak p) + 1) /
            (2 * p.ωb * tst p)) = _
      rw [haB, show (2 * p.ωb * tst p) = 2 * (p.ωb * tst p) from by ring]
      exact cancel (p.ωb * tst p) _ (mul_pos p.barrier_pos (tst_pos p)).ne'
    rw [hval]; linarith [hlt]
  have hFm : F m = 1 := hcross
  have hsm : F (overdampedPeak p) < F m := by rw [hFm]; exact hFs
  exact (hmono.lt_iff_lt (mem_Ici.mpr hs0.le) (mem_Ici.mpr hm0.le)).mp hsm

/-- The unique turnover of the full-spatial-factor series interpolation lies at strictly
stronger friction than the overdamped interpolation peak: the two characteristic friction scales
never coincide. -/
theorem escapeRate_turnover_gt_overdamped :
    ∃! m, TurnoverAt (escapeRate p) m ∧ overdampedPeak p < m := by
  obtain ⟨m, peak, huniq⟩ := escapeRate_turnover p
  refine ⟨m, ⟨peak, escapeRate_peak_gt_overdamped p peak⟩, ?_⟩
  rintro n ⟨hn, _⟩
  exact huniq n hn

open Chemlib.Kinetics.ActivatedRateClass
open Chemlib.Foundations.Premises Chemlib.Foundations.Units

/-- The frictionless transition-state channel has a fixed well frequency.
Both the barrier and the variable thermal energy are per particle. -/
instance : ActivatedRateLaw Parameters where
  prefactor m := m.ω₀ / (2 * Real.pi)
  barrier m := m.ΔU
  prefactor_pos m := div_pos m.well_pos (by positivity)
  rate m e := m.ω₀ / (2 * Real.pi) * Real.exp (-m.ΔU / e)
  rate_eq _ _ _ := rfl

/-- At the specified thermal energy the activated rate is the TST limit. -/
@[chemlib_simp] theorem activatedRate_eq_tst : ActivatedRateLaw.rate p p.kT = tst p := rfl

/-- At positive friction the spatial rate is strictly below the activated frequency. -/
theorem spatialRate_lt_activated (k : BoltzmannConstant) (t : PositiveTemperature)
    (h : p.kT = k.kB * t.T) {γ : ℝ} (hg : 0 < γ) :
    (⟨spatialRate p γ⟩ : Quantity Frequency) <
      ⟨ActivatedRateLaw.rate p (k.kB * t.T)⟩ := by
  rw [← h, activatedRate_eq_tst]
  exact mul_lt_of_lt_one_left (tst_pos p) (transmission_bounds p hg).2

end
end FormalChem.Kinetics.KramersEscape
