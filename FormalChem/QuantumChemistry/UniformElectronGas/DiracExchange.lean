module

public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import FormalChem.QuantumChemistry.ThomasFermi
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.Calculus.LHopital

/-!
# Dirac exchange from the occupied Fermi sphere

## Physical Scope
- Quantities use the units and types declared by this module.
- Positivity and regularity hypotheses mark its admissible regime.
- Equations follow the stated coordinates and constitutive conventions.
- Results cover the finite or asymptotic regime in their hypotheses.
- Behavior outside those hypotheses is not inferred by these results.
-/

@[expose] public section

namespace FormalChem.QuantumChemistry.UniformElectronGas

noncomputable section

open MeasureTheory Set Filter CoordinateScaling
open VirialTheorem (Space)
open ThomasFermi (fermiMomentum gaussian kinetic potential)
open scoped Topology

/-- Dirac exchange coefficient for an unpolarized gas. -/
def exchangeCoefficient : ℝ := 3 / 4 * (3 / Real.pi) ^ (1 / 3 : ℝ)

/-- Local exchange energy per unit volume. -/
def energyDensity (r : ℝ) := -exchangeCoefficient * r ^ (4 / 3 : ℝ)

/-- Local exchange potential. -/
def exchangePotential (r : ℝ) := -((3 / Real.pi) ^ (1 / 3 : ℝ)) * r ^ (1 / 3 : ℝ)

/-- Density derivative of the exchange potential. -/
def curvature (r : ℝ) := -(1 / 3 : ℝ) * (3 / Real.pi) ^ (1 / 3 : ℝ) * r ^ (-2 / 3 : ℝ)

/-- Integrated Dirac exchange energy. -/
def exchange (r : Space → ℝ) := diracExchange exchangeCoefficient r

/-- The exchange coefficient is positive. -/
theorem exchangeCoefficient_pos : 0 < exchangeCoefficient := by
  unfold exchangeCoefficient
  positivity

/-- Differentiating exchange energy density gives the exchange potential. -/
theorem energyDensity_derivative (r : ℝ) : HasDerivAt energyDensity (exchangePotential r) r := by
  convert! ((Real.hasDerivAt_rpow_const (x := r) (p := (4/3:ℝ)) (Or.inr (by norm_num))).const_mul
    (-exchangeCoefficient)) using 1
  unfold exchangePotential exchangeCoefficient
  norm_num
  ring

/-- Differentiating the exchange potential gives the curvature. -/
theorem exchangePotential_derivative {r : ℝ} (hr : 0 < r) :
    HasDerivAt exchangePotential (curvature r) r := by
  convert! ((Real.hasDerivAt_rpow_const (p := (1/3:ℝ)) (Or.inl hr.ne')).const_mul
    (-((3 / Real.pi) ^ (1 / 3 : ℝ)))) using 1
  unfold curvature
  norm_num
  ring

/-- The curvature is negative at positive density. -/
theorem curvature_neg {r : ℝ} (hr : 0 < r) : curvature r < 0 := by
  unfold curvature
  exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) (by positivity))
    (Real.rpow_pos_of_pos hr _)

/-- The exchange potential is negative at positive density. -/
theorem exchangePotential_neg {r : ℝ} (hr : 0 < r) : exchangePotential r < 0 := by
  unfold exchangePotential
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos (by positivity)) (Real.rpow_pos_of_pos hr _)

/-- Energy density is three quarters of density times potential. -/
theorem energyDensity_three_quarters {r : ℝ} (hr : 0 ≤ r) :
    energyDensity r = 3 / 4 * r * exchangePotential r := by
  rcases hr.eq_or_lt with he | hp
  · subst r
    norm_num [energyDensity, exchangePotential, Real.zero_rpow]
  unfold energyDensity exchangePotential exchangeCoefficient
  rw [show (4/3 : ℝ) = 1/3 + 1 by norm_num, Real.rpow_add_one hp.ne']
  ring

/-- Exchange per electron is three quarters of the potential. -/
theorem perElectron_three_quarters {r : ℝ} (hr : 0 < r) :
    energyDensity r / r = 3 / 4 * exchangePotential r := by
  rw [energyDensity_three_quarters hr.le]
  field_simp

/-- Slater's exchange-hole potential counts the interaction without the pair factor. -/
def slaterPotential (r : ℝ) := 2 * (energyDensity r / r)

/-- Slater potential in terms of the Dirac exchange potential. -/
theorem slaterPotential_eq {r : ℝ} (hr : 0 < r) :
    slaterPotential r = 3 / 2 * exchangePotential r := by
  rw [slaterPotential, perElectron_three_quarters hr]
  ring

/-- Exchange is the integral of the local energy density. -/
theorem exchange_integral (r : Space → ℝ) : exchange r = ∫ x, energyDensity (r x) := by
  simp only [exchange, diracExchange, energyDensity, integral_const_mul]

/-- Integrated three-quarters identity for exchange. -/
theorem exchange_three_quarters {r : Space → ℝ} (hr : 0 ≤ r) :
    exchange r = 3 / 4 * ∫ x, r x * exchangePotential (r x) := by
  rw [exchange_integral]
  simp_rw [energyDensity_three_quarters (hr _), mul_assoc, integral_const_mul]

/-- Finite-exchange densities, modulo equality almost everywhere. -/
abbrev DensitySpace := Lp ℝ (ENNReal.ofReal (4/3)) (volume : Measure Space)

/-- Cone of almost everywhere nonnegative densities. -/
def densityCone : Set DensitySpace := {r | ∀ᵐ x ∂volume, 0 ≤ r x}

/-- Exchange functional on the density space. -/
def exchangeOnDensitySpace (r : DensitySpace) := exchange r

/-- Quadratic variation of exchange along a density direction. -/
def secondVariation (r d : Space → ℝ) := ∫ x, curvature (r x) * d x ^ 2

/-- Thomas–Fermi energy with Dirac exchange. -/
def tfdEnergy (Z : ℝ) (r : Space → ℝ) := kinetic r + (potential Z r + exchange r)

private theorem fermi_cube {r : ℝ} (hr : 0 ≤ r) :
    fermiMomentum r ^ 3 = 3 * Real.pi ^ 2 * r := by
  unfold fermiMomentum
  rw [← Real.rpow_mul_natCast (by positivity : 0 ≤ 3 * Real.pi ^ 2 * r)]
  norm_num

private theorem cube_root_cube {a : ℝ} (ha : 0 ≤ a) : (a ^ (1/3:ℝ)) ^ 3 = a := by
  rw [← Real.rpow_mul_natCast ha]
  norm_num

/-- Density and kinetic energy from the filled Fermi sphere. -/
theorem fermi_density_kinetic {r : ℝ} (hr : 0 < r) :
    (∫ k in 0..fermiMomentum r, k ^ 2 / Real.pi ^ 2) = r ∧
    (∫ k in 0..fermiMomentum r, k ^ 2 / 2 * (k ^ 2 / Real.pi ^ 2)) / r =
      3 / 10 * fermiMomentum r ^ 2 := by
  refine ⟨ThomasFermi.fermiSphere_density hr.le, ?_⟩
  rw [ThomasFermi.fermiSphere_kinetic hr.le, ThomasFermi.kineticCoefficient,
    show (5/3:ℝ) = 2/3 + 1 by norm_num, Real.rpow_add_one hr.ne', fermiMomentum,
    ← Real.rpow_mul_natCast (by positivity : 0 ≤ 3 * Real.pi ^ 2 * r)]
  norm_num
  rw [Real.mul_rpow (by positivity) hr.le]
  field_simp

/-- Exchange potential in terms of Fermi momentum. -/
theorem exchangePotential_fermiMomentum {r : ℝ} (hr : 0 ≤ r) :
    exchangePotential r = -fermiMomentum r / Real.pi := by
  have h : (((3 / Real.pi) ^ (1/3:ℝ)) * r ^ (1/3:ℝ) * Real.pi) ^ 3 =
      fermiMomentum r ^ 3 := by
    rw [mul_pow, mul_pow, cube_root_cube (by positivity), cube_root_cube hr, fermi_cube hr]
    field_simp
  have he := (pow_left_inj₀ (by positivity) (by unfold fermiMomentum; positivity)
    (by norm_num : (3:ℕ) ≠ 0)).mp h
  unfold exchangePotential
  field_simp
  linarith

/-- Exchange per electron in terms of Fermi momentum. -/
theorem exchange_perElectron_fermiMomentum {r : ℝ} (hr : 0 < r) :
    energyDensity r / r = -(3 / (4 * Real.pi)) * fermiMomentum r := by
  rw [perElectron_three_quarters hr, exchangePotential_fermiMomentum hr.le]
  ring

/-- Radius enclosing one electron at uniform density. -/
def wignerSeitzRadius (r : ℝ) := (3 / (4 * Real.pi * r)) ^ (1/3:ℝ)

/-- Product of Wigner–Seitz radius and Fermi momentum. -/
def radiusMomentum : ℝ := (9 * Real.pi / 4) ^ (1/3:ℝ)

/-- Fermi momentum varies inversely with the density radius. -/
theorem radius_momentum {r : ℝ} (hr : 0 < r) :
    fermiMomentum r = radiusMomentum / wignerSeitzRadius r := by
  have hs : 0 < wignerSeitzRadius r := by unfold wignerSeitzRadius; positivity
  apply (eq_div_iff hs.ne').mpr
  apply (pow_left_inj₀ (by unfold fermiMomentum; positivity) (by unfold radiusMomentum; positivity)
    (by norm_num : (3:ℕ) ≠ 0)).mp
  rw [mul_pow, fermi_cube hr.le, wignerSeitzRadius, cube_root_cube (by positivity),
    radiusMomentum, cube_root_cube (by positivity)]
  field_simp
  ring

/-- Coefficient of the inverse-square kinetic term. -/
def hfKineticCoefficient : ℝ := 3 / 10 * radiusMomentum ^ 2

/-- Coefficient of the inverse-radius exchange term. -/
def hfExchangeCoefficient : ℝ := 3 / (4 * Real.pi) * radiusMomentum

/-- Exchange per electron in density and radius coordinates. -/
theorem exchange_perElectron_density_radius {r : ℝ} (hr : 0 < r) :
    energyDensity r / r = -exchangeCoefficient * r ^ (1/3:ℝ) ∧
    energyDensity r / r = -hfExchangeCoefficient / wignerSeitzRadius r := by
  constructor
  · rw [perElectron_three_quarters hr, exchangePotential, exchangeCoefficient]
    ring
  · rw [exchange_perElectron_fermiMomentum hr, radius_momentum hr, hfExchangeCoefficient]
    ring

/-- Hartree–Fock energy per electron at a given radius. -/
def hfEnergy (s : ℝ) := hfKineticCoefficient / s ^ 2 - hfExchangeCoefficient / s

/-- Radius formula derived from the uniform density energy. -/
theorem hfEnergy_of_density {r : ℝ} (hr : 0 < r) :
    ((∫ k in 0..fermiMomentum r, k ^ 2 / 2 * (k ^ 2 / Real.pi ^ 2)) + energyDensity r) / r =
      hfEnergy (wignerSeitzRadius r) := by
  rw [add_div, (fermi_density_kinetic hr).2, exchange_perElectron_fermiMomentum hr,
    radius_momentum hr]
  unfold hfEnergy hfKineticCoefficient hfExchangeCoefficient
  ring

/-- Equilibrium radius and minimum Hartree–Fock energy. -/
theorem hf_equilibrium :
    let A := hfKineticCoefficient
    let B := hfExchangeCoefficient
    let s := 2 * A / B
    0 < s ∧ hfEnergy s = -(B ^ 2) / (4 * A) ∧ hfEnergy s < 0 ∧
      ∀ t > 0, t ≠ s → hfEnergy s < hfEnergy t := by
  dsimp only
  let A := hfKineticCoefficient
  let B := hfExchangeCoefficient
  have ha : 0 < A := by dsimp [A, hfKineticCoefficient, radiusMomentum]; positivity
  have hb : 0 < B := by dsimp [B, hfExchangeCoefficient, radiusMomentum]; positivity
  have he : hfEnergy (2 * A / B) = -(B ^ 2) / (4 * A) := by
    change A / (2*A/B)^2 - B / (2*A/B) = _
    field_simp
    ring
  refine ⟨by change 0 < 2*A/B; positivity, he, he.trans_lt (div_neg_of_neg_of_pos
    (neg_neg_of_pos (sq_pos_of_pos hb)) (by positivity)), ?_⟩
  intro t ht hn
  have hn' : B * t - 2 * A ≠ 0 := fun h => hn ((eq_div_iff hb.ne').mpr (by linarith))
  rw [he]
  change _ < A / t^2 - B / t
  field_simp
  nlinarith [sq_pos_of_ne_zero hn']

/-- Work to assemble the unit ball shell by shell: enclosed charge is (u/s)^3. -/
def sphereSelfEnergy (s : ℝ) := ∫ u in 0..s, (u / s) ^ 3 / u * (3 * u ^ 2 / s ^ 3)

/-- Self-energy of a uniformly charged unit sphere of radius s. -/
theorem sphereSelfEnergy_eq {s : ℝ} (hs : 0 < s) : sphereSelfEnergy s = 3 / (5 * s) := by
  have eqn (u : ℝ) : (u / s) ^ 3 / u * (3 * u ^ 2 / s ^ 3) = 3 * u ^ 4 / s ^ 6 := by
    by_cases hu : u = 0
    · simp [hu]
    · field_simp
  simp only [sphereSelfEnergy, eqn, intervalIntegral.integral_div,
    intervalIntegral.integral_const_mul,
    integral_pow]
  norm_num
  field_simp

/-- Exchange compared with electrostatic sphere self-energy. -/
theorem sphereSelfEnergy_comparison {s : ℝ} (hs : 0 < s) :
    -hfExchangeCoefficient / s < -(3 / 4) * sphereSelfEnergy s ∧
    -(3 / 4) * sphereSelfEnergy s = -(9 / 20) / s := by
  have h : (3 * Real.pi / 5) ^ 3 < radiusMomentum ^ 3 := by
    rw [radiusMomentum, cube_root_cube (by positivity)]
    have hp : Real.pi ^ 2 < (3.15:ℝ)^2 := by
      gcongr
      exact Real.pi_lt_d2
    nlinarith [Real.pi_pos, mul_lt_mul_of_pos_right hp Real.pi_pos]
  have hm : 3 * Real.pi / 5 < radiusMomentum := by
    by_contra! hn
    exact h.not_ge (pow_le_pow_left₀ (by unfold radiusMomentum; positivity) hn 3)
  rw [sphereSelfEnergy_eq hs]
  unfold hfExchangeCoefficient
  constructor
  · field_simp
    linarith
  · ring

private def numerator (u : ℝ) := Real.sin u - u * Real.cos u

private theorem numerator_deriv (u : ℝ) : HasDerivAt numerator (u * Real.sin u) u := by
  convert! (Real.hasDerivAt_sin u).sub ((hasDerivAt_id u).mul (Real.hasDerivAt_cos u)) using 1
  simp

/-- Normalized radial one-spin density matrix of the occupied Fermi ball. -/
@[no_expose] def formFactor (u : ℝ) := if u = 0 then 1 else 3 * numerator u / u ^ 3

private theorem formFactor_off {u : ℝ} (hu : u ≠ 0) :
    formFactor u = 3 * numerator u / u ^ 3 := by simp [formFactor, hu]

/-- Continuity of the Fermi sphere form factor. -/
theorem formFactor_continuous : Continuous formFactor := by
  apply continuous_iff_continuousAt.mpr
  intro u
  by_cases hu : u = 0
  · subst u
    rw [continuousAt_iff_punctured_nhds]
    have hs : Tendsto Real.sinc (𝓝[≠] (0:ℝ)) (𝓝 1) := by
      simpa using (Real.continuous_sinc.continuousAt (x :=
        0)).tendsto.mono_left (nhdsWithin_le_nhds (s := {(0:ℝ)}ᶜ))
    have h := HasDerivAt.lhopital_zero_nhdsNE (Eventually.of_forall numerator_deriv)
      (Eventually.of_forall (fun x : ℝ => (hasDerivAt_id x).pow 3))
      (by filter_upwards [self_mem_nhdsWithin] with x hx; simp at hx; simp [hx])
      (by simpa [numerator] using ((numerator_deriv 0).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds))
      (by simpa using ((continuous_id.pow 3).continuousAt (x :=
        (0:ℝ))).tendsto.mono_left nhdsWithin_le_nhds)
      (show Tendsto _ _ (𝓝 (1 / 3 : ℝ)) from (hs.div_const 3).congr' (by
        filter_upwards [self_mem_nhdsWithin] with x hx
        have hn : x ≠ 0 := hx
        simp [Real.sinc_of_ne_zero hn]
        field_simp))
    convert! (h.const_mul 3).congr' (f₂ := formFactor) (by
      filter_upwards [self_mem_nhdsWithin] with x hx
      rw [formFactor_off (show x ≠ 0 from hx)]
      change 3 * (numerator x / x ^ 3) = _
      ring) using 1
    norm_num [formFactor]
  · apply ContinuousAt.congr_of_eventuallyEq (f := fun x => 3 * numerator x / x^3) ?_
      ((eventually_ne_nhds hu).mono fun x hx => formFactor_off hx)
    unfold numerator
    fun_prop (disch := positivity)

/-- Radial exchange hole of the uniform electron gas. -/
def exchangeHole (r t : ℝ) := -(r / 2) * formFactor (fermiMomentum r * t) ^ 2

/-- The exchange hole is nonpositive. -/
theorem exchangeHole_nonpos {r : ℝ} (hr : 0 ≤ r) (t : ℝ) : exchangeHole r t ≤ 0 :=
  mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (sq_nonneg _)

/-- The contact hole equals minus half the electron density. -/
theorem exchangeHole_contact (r : ℝ) : exchangeHole r 0 = -r / 2 := by
  simp [exchangeHole, formFactor]
  ring

private def bessel (u : ℝ) := u * formFactor u / 3

private theorem bessel_off {u : ℝ} (hu : u ≠ 0) : bessel u = numerator u / u ^ 2 := by
  rw [bessel, formFactor_off hu]
  field_simp

private theorem bessel_cont : Continuous bessel :=
  (continuous_id.mul formFactor_continuous).div_const _

private theorem sinc_top : Tendsto Real.sinc atTop (𝓝 0) :=
  (tendsto_bdd_div_atTop_nhds_zero (.of_forall Real.neg_one_le_sin)
    (.of_forall Real.sin_le_one) tendsto_id).congr'
      ((eventually_gt_atTop (0:ℝ)).mono fun _ hx => (Real.sinc_of_ne_zero hx.ne').symm)

private theorem bessel_top : Tendsto bessel atTop (𝓝 0) := by
  have hn := tendsto_bdd_div_atTop_nhds_zero
    (f := fun u : ℝ => Real.sinc u - Real.cos u)
    (.of_forall fun u => show -2 ≤ _ by linarith [Real.neg_one_le_sinc u, Real.cos_le_one u])
    (.of_forall fun u => show _ ≤ 2 by linarith [Real.sinc_le_one u, Real.neg_one_le_cos u])
    tendsto_id
  apply hn.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with u hu
  rw [bessel_off hu.ne', Real.sinc_of_ne_zero hu.ne', numerator]
  simp only [id_eq]
  field_simp

private theorem sinc_deriv {u : ℝ} (hu : u ≠ 0) :
    HasDerivAt Real.sinc (-bessel u) u := by
  have h := (Real.hasDerivAt_sin u).div (hasDerivAt_id u) hu
  apply (h.congr_of_eventuallyEq ((eventually_ne_nhds hu).mono
    fun x hx => Real.sinc_of_ne_zero hx)).congr_deriv
  rw [bessel_off hu, numerator]
  simp
  ring

private theorem bessel_deriv {u : ℝ} (hu : u ≠ 0) :
    HasDerivAt bessel (Real.sinc u - 2 * bessel u / u) u := by
  apply (((numerator_deriv u).div ((hasDerivAt_id u).pow 2)
    (pow_ne_zero _ hu)).congr_of_eventuallyEq
    ((eventually_ne_nhds hu).mono fun x hx => bessel_off hx)).congr_deriv
  rw [Real.sinc_of_ne_zero hu, bessel_off hu]
  simp
  field_simp

/-- The Coulomb moment is a boundary term in the squared spherical Bessel functions. -/
theorem hole_coulomb_moment :
    (∫ u in Ioi (0:ℝ), (Real.sin u - u * Real.cos u)^2 / u^5) = 1/4 := by
  let P := fun u => -(Real.sinc u ^ 2 + bessel u ^ 2) / 4
  have hc : Continuous P := ((Real.continuous_sinc.pow 2).add (bessel_cont.pow 2)).neg.div_const _
  have h := integral_Ioi_of_hasDerivAt_of_nonneg (a := (0:ℝ)) hc.continuousWithinAt
    (g' := fun u => numerator u ^ 2 / u ^ 5) (fun u hu => by
      apply (((((sinc_deriv hu.out.ne').pow 2).add ((bessel_deriv hu.out.ne').pow 2)).neg).div_const
        4).congr_deriv
      rw [bessel_off hu.out.ne']
      field_simp
      ring) (fun u hu => div_nonneg (sq_nonneg _) (pow_nonneg hu.out.le _))
    (((sinc_top.pow 2).add (bessel_top.pow 2)).neg.div_const 4)
  norm_num [P, bessel] at h
  exact h

/-- A positive Laplace kernel evaluates the square of the sinc function without
interchanging conditionally convergent oscillatory integrals. -/
private theorem sinc_sq_integral : (∫ u in Ioi (0:ℝ), Real.sinc u ^ 2) = Real.pi / 2 := by
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  let F := fun (t u : ℝ) => 4*t * (Real.exp (-(2*t*u)) * Real.sin u ^ 2)
  have cosInt {t : ℝ} (ht : 0 < t) : (∫ u in Ioi (0:ℝ),
      Real.exp (-(2*t*u)) * Real.cos (2*u)) = t / (2*(t^2+1)) := by
    let z : ℂ := -(2*(t:ℂ)) + 2*Complex.I
    have hz : z.re < 0 := by simp [z]; linarith
    have hi := integral_re (integrableOn_exp_mul_complex_Ioi hz 0)
    have point (u : ℝ) : (Complex.exp (z * u)).re = Real.exp (-(2*t*u)) * Real.cos (2*u) := by
      simp [Complex.exp_re, z, mul_assoc]
    simp only [RCLike.re_to_complex, point, integral_exp_mul_complex_Ioi hz,
      Complex.ofReal_zero, mul_zero, Complex.exp_zero] at hi
    rw [hi]
    simp [Complex.div_re, z, Complex.normSq_apply]
    field_simp
  have eval {t : ℝ} (ht : 0 < t) : (∫ u, F t u ∂μ) = (1+t^2)⁻¹ := by
    let e := fun u : ℝ => Real.exp (-(2*t*u))
    have hie : Integrable e μ := by
      change IntegrableOn (fun u : ℝ => Real.exp (-(2*t*u))) (Ioi 0)
      simpa only [neg_mul] using integrableOn_exp_mul_Ioi (a := -(2*t)) (by linarith) 0
    have hic : Integrable (fun u => e u * Real.cos (2*u)) μ := by
      apply hie.mono' (by dsimp [e]; fun_prop)
      filter_upwards with u
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)
    have eqn (u : ℝ) : F t u = (2*t) * (e u - e u * Real.cos (2*u)) := by
      rw [Real.cos_two_mul]; dsimp [F,e]
      linear_combination 4*t*Real.exp (-(2*t*u))*(Real.sin_sq_add_cos_sq u)
    simp_rw [eqn]
    rw [integral_const_mul, integral_sub hie hic]
    change 2*t * ((∫ u in Ioi (0:ℝ), Real.exp (-(2*t*u))) - _) = _
    have he := integral_exp_mul_Ioi (a := -(2*t)) (by linarith) 0
    simp only [neg_mul] at he
    rw [he]
    change 2*t * (_ - ∫ u in Ioi (0:ℝ), Real.exp (-(2*t*u)) * Real.cos (2*u)) = _
    rw [cosInt ht]
    simp
    field_simp
    ring
  have rev {u : ℝ} (hu : 0 < u) : (∫ t, F t u ∂μ) = Real.sinc u ^ 2 := by
    have eqn (t : ℝ) : F t u = (4 * Real.sin u ^ 2) * (t ^ 1 * Real.exp (-(2*u*t))) := by
      simp only [F, pow_one, mul_right_comm (2:ℝ) t u]; ring
    simp_rw [eqn]
    rw [integral_const_mul, Real.sinc_of_ne_zero hu.ne']
    change _ * (∫ t in Ioi (0:ℝ), _) = _
    rw [VirialTheorem.radial_moment 1 hu]
    norm_num
    ring
  have pos : ∀ᵐ t ∂μ, 0 < t := ae_restrict_mem measurableSet_Ioi
  have hi : Integrable (Function.uncurry F) (μ.prod μ) := by
    refine (integrable_prod_iff (by dsimp [Function.uncurry,F]; fun_prop)).mpr ⟨?_, ?_⟩
    · filter_upwards [pos] with t ht
      exact .of_integral_ne_zero ((eval ht).trans_ne (by positivity))
    · apply (integrable_inv_one_add_sq.integrableOn (s := Ioi 0)).congr
      filter_upwards [pos] with t ht
      change _ = ∫ u, ‖F t u‖ ∂μ
      rw [← eval ht]
      apply integral_congr_ae
      filter_upwards with u
      exact (Real.norm_of_nonneg (by dsimp [F]; positivity)).symm
  calc
    _ = ∫ u, ∫ t, F t u ∂μ ∂μ := integral_congr_ae (pos.mono fun _ hu => (rev hu).symm)
    _ = ∫ t, ∫ u, F t u ∂μ ∂μ := (integral_integral_swap hi).symm
    _ = ∫ t in Ioi (0:ℝ), (1+t^2)⁻¹ := integral_congr_ae (pos.mono fun _ ht => eval ht)
    _ = _ := by simp

/-- Radial moment used to normalize the exchange hole. -/
theorem hole_number_moment :
    (∫ u in Ioi (0:ℝ), (Real.sin u - u * Real.cos u)^2 / u^4) = Real.pi / 6 := by
  let J := fun u : ℝ => ∫ t in 0..u, Real.sinc t ^ 2
  have hc := Real.continuous_sinc.pow 2
  have hd (u : ℝ) : HasDerivAt J (Real.sinc u ^ 2) u :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
      hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have htop : Tendsto J atTop (𝓝 (Real.pi / 2)) := by
    rw [← sinc_sq_integral]
    exact intervalIntegral_tendsto_integral_Ioi 0 (.of_integral_ne_zero
      (sinc_sq_integral.trans_ne (by positivity))) tendsto_id
  let P := fun u => (J u - u * bessel u ^ 2 - Real.sin u * Real.sinc u) / 3
  have pc : Continuous P := by
    have hJ : Continuous J := continuous_iff_continuousAt.mpr (fun u => (hd u).continuousAt)
    exact ((hJ.sub (continuous_id.mul (bessel_cont.pow 2))).sub
      (Real.continuous_sin.mul Real.continuous_sinc)).div_const _
  have bt : Tendsto (fun u => u * bessel u ^ 2) atTop (𝓝 0) := by
    have h := bdd_le_mul_tendsto_zero (f := fun u : ℝ => Real.sinc u - Real.cos u)
      (.of_forall fun u => show -2 ≤ _ by linarith [Real.neg_one_le_sinc u, Real.cos_le_one u])
      (.of_forall fun u => show _ ≤ 2 by linarith [Real.sinc_le_one u, Real.neg_one_le_cos u])
      bessel_top
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with u hu
    rw [bessel_off hu.ne', Real.sinc_of_ne_zero hu.ne', numerator]
    field_simp
  have st := bdd_le_mul_tendsto_zero (.of_forall Real.neg_one_le_sin)
    (.of_forall Real.sin_le_one) sinc_top
  have hi := integral_Ioi_of_hasDerivAt_of_nonneg (a := (0:ℝ)) pc.continuousWithinAt
    (g' := fun u => numerator u ^ 2 / u ^ 4) (fun u hu => by
      apply ((((hd u).sub ((hasDerivAt_id u).mul ((bessel_deriv hu.out.ne').pow 2))).sub
        ((Real.hasDerivAt_sin u).mul (sinc_deriv hu.out.ne'))).div_const 3).congr_deriv
      simp only [Pi.pow_apply, id_eq, bessel_off hu.out.ne',
        Real.sinc_of_ne_zero hu.out.ne', numerator]
      field_simp [hu.out.ne']
      ring_nf
      field_simp [hu.out.ne']
      ring) (fun u hu => div_nonneg (sq_nonneg _) (pow_nonneg hu.out.le _))
    (((htop.sub bt).sub st).div_const 3)
  norm_num [P,J, div_div] at hi
  exact hi

private theorem radial (f : ℝ → ℝ) :
    (∫ x : Space, f ‖x‖) = 4 * Real.pi * ∫ t in Ioi (0:ℝ), t ^ 2 * f t := by
  rw [integral_fun_norm_addHaar volume f]
  norm_num [Measure.real, EuclideanSpace.volume_ball_fin_three, smul_eq_mul, nsmul_eq_mul,
    ENNReal.toReal_ofReal (show 0 ≤ Real.pi * 4 / 3 by positivity)]
  ring

/-- The exchange hole removes exactly one electron. -/
theorem exchangeHole_sum_rule {r : ℝ} (hr : 0 < r) :
    (∫ x : Space, exchangeHole r ‖x‖) = -1 := by
  let k := fermiMomentum r
  have hk : 0 < k := by dsimp [k, fermiMomentum]; positivity
  let f := fun u => numerator u ^ 2 / u ^ 4
  have eqn {t : ℝ} (ht : 0 < t) :
      t ^ 2 * exchangeHole r t = (-(9*r)/(2*k^2)) * f (k*t) := by
    change t^2 * (-(r/2) * formFactor (k*t)^2) = _
    rw [formFactor_off (mul_pos hk ht).ne']
    dsimp [f]
    field_simp
    ring
  rw [radial]
  rw [setIntegral_congr_fun measurableSet_Ioi (fun t ht => eqn ht), integral_const_mul,
    integral_comp_mul_left_Ioi f 0 hk]
  simp only [mul_zero, smul_eq_mul]
  change 4 * Real.pi * (_ * (_ * ∫ u in Ioi (0:ℝ), numerator u ^ 2 / u ^ 4)) = _
  rw [show (∫ u in Ioi (0:ℝ), numerator u ^ 2 / u ^ 4) = Real.pi / 6 from hole_number_moment]
  have hc : k ^ 3 = 3 * Real.pi ^ 2 * r := fermi_cube hr.le
  field_simp
  linarith

/-- Exchange-hole electrostatics with the pair-counting factor one half. -/
theorem exchangeHole_coulomb {r : ℝ} (hr : 0 < r) :
    (1/2:ℝ) * (∫ x : Space, exchangeHole r ‖x‖ / ‖x‖) = energyDensity r / r := by
  let k := fermiMomentum r
  have hk : 0 < k := by dsimp [k, fermiMomentum]; positivity
  let f := fun u => numerator u ^ 2 / u ^ 5
  have eqn {t : ℝ} (ht : 0 < t) :
      t ^ 2 * (exchangeHole r t / t) = (-(9*r)/(2*k)) * f (k*t) := by
    change t^2 * ((-(r/2) * formFactor (k*t)^2) / t) = _
    rw [formFactor_off (mul_pos hk ht).ne']
    dsimp [f]
    field_simp
    ring
  rw [radial (fun t => exchangeHole r t / t)]
  rw [setIntegral_congr_fun measurableSet_Ioi (fun t ht => eqn ht), integral_const_mul,
    integral_comp_mul_left_Ioi f 0 hk]
  simp only [mul_zero, smul_eq_mul]
  rw [show (∫ u in Ioi (0:ℝ), f u) = 1/4 from hole_coulomb_moment,
    exchange_perElectron_fermiMomentum hr]
  change _ = -(3/(4*Real.pi))*k
  have hc : k ^ 3 = 3 * Real.pi ^ 2 * r := fermi_cube hr.le
  field_simp
  linarith

/-- The angular integral of a plane wave yields sinc; integrating the occupied
radial states gives the normalized one-body density matrix. -/
theorem formFactor_fermi_sphere (u : ℝ) :
    3 * (∫ t in (0:ℝ)..1, t ^ 2 * Real.sinc (u*t)) = formFactor u := by
  by_cases hu : u = 0
  · subst u; norm_num [formFactor, integral_pow]
  have d (t : ℝ) : HasDerivAt (fun s => numerator (u*s) / u^3) (t^2 * Real.sinc (u*t)) t := by
    apply (((numerator_deriv _).comp t ((hasDerivAt_id t).const_mul u)).div_const _).congr_deriv
    by_cases ht : t = 0
    · simp [ht]
    rw [Real.sinc_of_ne_zero (mul_ne_zero hu ht)]
    simp only [id_eq]
    field_simp
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => d x)
    ((continuous_id.pow 2 |>.mul (Real.continuous_sinc.comp
      (continuous_const.mul continuous_id))).intervalIntegrable 0 1)
  rw [h, formFactor_off hu]
  simp [numerator]
  ring

private def radialKernel (k p : ℝ) := k * p * Real.log ((k+p)/|k-p|)

private theorem kernel_symm (k p : ℝ) : radialKernel k p = radialKernel p k := by
  unfold radialKernel
  rw [add_comm p k, abs_sub_comm p k, mul_comm p k]

private theorem kernel_nonneg {k p : ℝ} (hk : 0 < k) (hp : 0 < p) (hle : p ≤ k) :
    0 ≤ radialKernel k p := by
  rcases hle.eq_or_lt with h | h
  · simp [radialKernel, h]
  apply mul_nonneg (by positivity) (Real.log_nonneg _)
  rw [abs_of_pos (sub_pos.mpr h)]
  exact (one_le_div (sub_pos.mpr h)).mpr (by linarith)

/-- The endpoint logarithm is integrable. Its primitive is continuous there
because the singular term carries a factor (k-p) log(k-p). -/
private theorem kernel_triangle {k : ℝ} (hk : 0 < k) :
    (∫ p in 0..k, radialKernel k p) = k^3 := by
  let P := fun p : ℝ => k * (k*p + (p^2-k^2)/2 * (Real.log (k+p) - Real.log (k-p)))
  have pc : Continuous P := by
    have eqn : P = fun p : ℝ => k * (k*p - (k-p)*((k+p)*Real.log (k+p))/2 +
        (k+p)*((k-p)*Real.log (k-p))/2) := by funext p; dsimp [P]; ring
    rw [eqn]
    have _h₁ : Continuous (fun p : ℝ => (k+p)*Real.log (k+p)) :=
      Real.continuous_mul_log.comp (continuous_const.add continuous_id)
    have _h₂ : Continuous (fun p : ℝ => (k-p)*Real.log (k-p)) :=
      Real.continuous_mul_log.comp (continuous_const.sub continuous_id)
    fun_prop
  have pd (p : ℝ) (hp : p ∈ Ioo 0 k) : HasDerivAt P (radialKernel k p) p := by
    have hp₁ : k + p ≠ 0 := (add_pos hk hp.1).ne'
    have hp₂ : k - p ≠ 0 := (sub_pos.mpr hp.2).ne'
    have h := ((((hasDerivAt_id p).const_mul k).add
      (((((hasDerivAt_id p).pow 2).sub_const (k^2)).div_const 2).mul
        ((((hasDerivAt_id p).const_add k).log hp₁).sub
        (((hasDerivAt_id p).const_sub k).log hp₂))))).const_mul k
    apply h.congr_deriv
    rw [radialKernel, abs_of_pos (sub_pos.mpr hp.2), Real.log_div hp₁ hp₂]
    simp only [id_eq, Pi.pow_apply, Pi.sub_apply]
    field_simp
    ring
  have hi := intervalIntegral.intervalIntegrable_deriv_of_nonneg
    (a := 0) (b := k) pc.continuousOn
    (by simpa [min_eq_left hk.le, max_eq_right hk.le] using pd)
    (by simpa [min_eq_left hk.le, max_eq_right hk.le] using
      (fun p (hp : p ∈ Ioo 0 k) => kernel_nonneg hk hp.1 hp.2.le))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hk.le pc.continuousOn pd hi]
  simp [P]
  ring

/-- Radial exchange integral over the occupied square. The diagonal has measure zero. -/
theorem fock_radial_integral {K : ℝ} (hK : 0 < K) :
    (∫ k in (0:ℝ)..K, ∫ p in (0:ℝ)..K,
      k*p*Real.log ((k+p)/|k-p|)) = K^4/2 := by
  let μ : Measure ℝ := volume.restrict (Ioc 0 K)
  let T := fun k : ℝ => (Ioc 0 k).indicator (radialKernel k)
  have mem : ∀ᵐ k ∂μ, k ∈ Ioc 0 K := ae_restrict_mem measurableSet_Ioc
  have eval (k : ℝ) (hk : k ∈ Ioc 0 K) : (∫ p, T k p ∂μ) = k^3 := by
    rw [show (∫ p, T k p ∂μ) = ∫ p in Ioc 0 k, radialKernel k p ∂μ from
      integral_indicator measurableSet_Ioc]
    simp only [μ, Measure.restrict_restrict_of_subset (Ioc_subset_Ioc_right hk.2)]
    rw [← intervalIntegral.integral_of_le hk.1.le, kernel_triangle hk.1]
  have hi : Integrable (Function.uncurry T) (μ.prod μ) := by
    have hm : Measurable (Function.uncurry T) := by
      have hs : MeasurableSet {z : ℝ × ℝ | z.2 ∈ Ioc 0 z.1} :=
        (measurableSet_lt (measurable_const (a := (0:ℝ))) measurable_snd).inter
          (measurableSet_le measurable_snd measurable_fst)
      have hg : Measurable (fun z : ℝ × ℝ => radialKernel z.1 z.2) := by
        unfold radialKernel
        fun_prop
      exact Measurable.ite hs hg measurable_const
    refine (integrable_prod_iff hm.aestronglyMeasurable).mpr ⟨?_, ?_⟩
    · filter_upwards [mem] with k hk
      exact .of_integral_ne_zero ((eval k hk).trans_ne (pow_pos hk.1 3).ne')
    · apply ((continuous_id.pow 3).integrableOn_Icc.mono_set Ioc_subset_Icc_self).congr
      filter_upwards [mem] with k hk
      change k^3 = ∫ p, ‖T k p‖ ∂μ
      rw [← eval k hk]
      apply integral_congr_ae
      filter_upwards [mem] with p _hp
      apply (Real.norm_of_nonneg _).symm
      exact Set.indicator_nonneg (fun p (h : p ∈ Ioc 0 k) => kernel_nonneg hk.1 h.1 h.2) _
  have split (k p : ℝ) (hk : 0 < k) (hp : 0 < p) :
      radialKernel k p = T k p + T p k := by
    rcases lt_trichotomy k p with h | rfl | h
    · have h₁ : p ∉ Ioc 0 k := fun h' => h.not_ge h'.2
      have h₂ : k ∈ Ioc 0 p := ⟨hk, h.le⟩
      simpa only [T, indicator_of_notMem h₁, indicator_of_mem h₂, zero_add] using kernel_symm k p
    · simp only [T, indicator_of_mem (show k ∈ Ioc 0 k from ⟨hk, le_rfl⟩)]
      simp [radialKernel]
    · have h₁ : k ∉ Ioc 0 p := fun h' => h.not_ge h'.2
      have h₂ : p ∈ Ioc 0 k := ⟨hp, h.le⟩
      simp only [T, indicator_of_notMem h₁, indicator_of_mem h₂, add_zero]
  simp_rw [intervalIntegral.integral_of_le hK.le]
  change (∫ k, ∫ p, radialKernel k p ∂μ ∂μ) = _
  have part : (∫ k, ∫ p, radialKernel k p ∂μ ∂μ) = ∫ k, ∫ p, T k p + T p k ∂μ ∂μ := by
    apply integral_congr_ae
    filter_upwards [mem] with k hk
    apply integral_congr_ae
    filter_upwards [mem] with p hp
    exact split k p hk.1 hp.1
  have addParts := integral_integral_add (f := Function.uncurry T)
    (g := (Function.uncurry T) ∘ Prod.swap) hi hi.swap
  have swapParts := integral_integral_swap (f := T) hi
  have moment : (∫ k, ∫ p, T k p ∂μ ∂μ) = K^4/4 := by
    calc
      _ = ∫ k, k^3 ∂μ := integral_congr_ae (mem.mono eval)
      _ = _ := by
        change (∫ k in Ioc 0 K, k^3) = _
        rw [← intervalIntegral.integral_of_le hK.le, integral_pow]
        norm_num
  change (∫ k, ∫ p, T k p + T p k ∂μ ∂μ) =
    (∫ k, ∫ p, T k p ∂μ ∂μ) + ∫ p, ∫ k, T k p ∂μ ∂μ at addParts
  rw [part, addParts, ← swapParts, moment]
  ring

/-- Polar cosine integral. The equal-radius diagonal is excluded and has
two-dimensional radial measure zero. The normalized angular average divides this by two. -/
theorem angular_coulomb_integral {k p : ℝ} (hk : 0 < k) (hp : 0 < p) (hne : k ≠ p) :
    (∫ v in (-1:ℝ)..1, 1 / (k^2+p^2-2*k*p*v)) = Real.log ((k+p)/|k-p|) / (k*p) := by
  let q := fun v : ℝ => k^2+p^2-2*k*p*v
  have hn (v : ℝ) (hv : v ∈ Icc (-1:ℝ) 1) : 0 < q v := by
    dsimp [q]
    nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hne),
      mul_nonneg (mul_nonneg hk.le hp.le) (sub_nonneg.mpr hv.2)]
  have hd (v : ℝ) (hv : v ∈ Set.uIcc (-1:ℝ) 1) :
      HasDerivAt (fun w => -Real.log (q w) / (2*k*p)) (1 / q v) v := by
    rw [uIcc_of_le (by norm_num)] at hv
    apply (((((hasDerivAt_id v).const_mul (2*k*p)).const_sub (k^2+p^2)).log
      (hn v hv).ne').neg.div_const _).congr_deriv
    dsimp [q]
    field_simp
  have hc : ContinuousOn (fun v => 1 / q v) (uIcc (-1:ℝ) 1) := by
    rw [uIcc_of_le (by norm_num)]
    have hq : Continuous q := continuous_const.sub (continuous_const.mul continuous_id)
    exact continuousOn_const.div hq.continuousOn (fun v hv => (hn v hv).ne')
  change (∫ v in (-1:ℝ)..1, 1 / q v) = _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable]
  have h₁ : q 1 = |k-p|^2 := by rw [sq_abs]; dsimp [q]; ring
  have h₂ : q (-1) = (k+p)^2 := by dsimp [q]; ring
  rw [h₁,h₂, Real.log_pow, Real.log_pow,
    Real.log_div (add_pos hk hp).ne' (abs_ne_zero.mpr (sub_ne_zero.mpr hne))]
  ring

/-- Fock integral per unit volume in spherical momentum coordinates. For the
second momentum the polar axis points along the first. Each solid-angle element
is azimuth times polar cosine. The spin multiplicity cancels the pair factor. -/
def fockEnergyDensity (K : ℝ) :=
  -(1 / (2 * Real.pi)^6) * 2 * (1/2:ℝ) *
    ∫ k in (0:ℝ)..K, ∫ _w in (-1:ℝ)..1, ∫ _φ in (0:ℝ)..(2*Real.pi),
      ∫ p in (0:ℝ)..K, ∫ v in (-1:ℝ)..1, ∫ _ψ in (0:ℝ)..(2*Real.pi),
        (4*Real.pi*k^2*p^2) * (1 / (k^2+p^2-2*k*p*v))

/-- Fock energy density as a fourth power of momentum. -/
theorem fockEnergyDensity_eq {K : ℝ} (hK : 0 < K) :
    fockEnergyDensity K = -K^4 / (4*Real.pi^3) := by
  have inner {k : ℝ} (hk : 0 < k) :
      (∫ p in (0:ℝ)..K, ∫ v in (-1:ℝ)..1, ∫ _ψ in (0:ℝ)..(2*Real.pi),
        (4*Real.pi*k^2*p^2) * (1 / (k^2+p^2-2*k*p*v))) =
        (8*Real.pi^2) * ∫ p in (0:ℝ)..K, radialKernel k p := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr_ae
    filter_upwards [volume.ae_ne k] with p hpk hp
    rw [uIoc_of_le hK.le] at hp
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul,
      intervalIntegral.integral_const_mul, angular_coulomb_integral hk hp.1 hpk.symm]
    unfold radialKernel
    field_simp [hk.ne', hp.1.ne']
    ring
  let g := fun k : ℝ => ∫ p in (0:ℝ)..K, radialKernel k p
  have reduce : (∫ k in (0:ℝ)..K, ∫ _w in (-1:ℝ)..1, ∫ _φ in (0:ℝ)..(2*Real.pi),
      ∫ p in (0:ℝ)..K, ∫ v in (-1:ℝ)..1, ∫ _ψ in (0:ℝ)..(2*Real.pi),
        (4*Real.pi*k^2*p^2) * (1 / (k^2+p^2-2*k*p*v))) =
      (32*Real.pi^3) * ∫ k in (0:ℝ)..K, g k := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro k hk
    rw [uIcc_of_le hK.le] at hk
    rcases hk.1.eq_or_lt with he | hp
    · subst k
      simp [g, radialKernel]
    · dsimp only
      rw [inner hp]
      simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      dsimp [g]; ring
  rw [fockEnergyDensity, reduce, show (∫ k in (0:ℝ)..K, g k) = K^4/2 from fock_radial_integral hK]
  field_simp
  ring

/-- The uniform Fock integral gives the Dirac exchange density. -/
theorem fock_dirac {r : ℝ} (hr : 0 < r) :
    fockEnergyDensity (fermiMomentum r) = energyDensity r := by
  have hk : 0 < fermiMomentum r := by unfold fermiMomentum; positivity
  rw [fockEnergyDensity_eq hk, energyDensity_three_quarters hr.le,
    exchangePotential_fermiMomentum hr.le]
  field_simp
  nlinarith [congrArg (fun t => t * fermiMomentum r) (fermi_cube hr.le)]

end
end FormalChem.QuantumChemistry.UniformElectronGas
