module

public import Chemlib.Electrochemistry.DebyeHuckelActivity
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Extended Debye–Hückel activities for a common distance of closest approach

Outside the ion-exclusion sphere the linearized Poisson–Boltzmann potential has
radial dependence `exp (-κ (r - a)) / r`. Matching its electric field at the
surface to the interior Coulomb field determines its amplitude. Subtracting
the bare potential there gives the constant interior atmosphere potential.
Integrating this potential over the test charge gives the finite-size work.

The two ions share the same distance of closest approach. The limit at infinite
ionic strength is a mathematical property of the formula. Its physical regime
is a dilute electrolyte in a continuous dielectric.

Reference: Robinson and Stokes, *Electrolyte Solutions*, 2nd ed. (1959), Ch. 3.

## Physical Scope
- Quantities use the units and types declared by this module.
- Positivity and regularity hypotheses mark its admissible regime.
- Equations follow the stated coordinates and constitutive conventions.
- Results cover the finite or asymptotic regime in their hypotheses.
- Behavior outside those hypotheses is not inferred by these results.
-/

@[expose] public section

namespace FormalChem.AnalyticalChemistry.ActivityCoefficientsDebyeHuckel

open Chemlib.Electrochemistry.DebyeHuckelActivity
open Filter Set Real
open scoped Topology

noncomputable section

/-- The decaying exterior potential, with amplitude normalized at contact. -/
def exteriorPotential (amplitude κ a r : ℝ) : ℝ :=
  amplitude * exp (-κ * (r - a)) / r

/-- The reduced potential u(r) = r φ(r) solves the exterior radial equation u″ = κ²u. -/
theorem exterior_poissonBoltzmann (amplitude κ a : ℝ) {r : ℝ} (hr : 0 < r) :
    let u := fun x => x * exteriorPotential amplitude κ a x
    deriv (deriv u) r = κ ^ 2 * u r := by
  let v := fun x : ℝ => amplitude * exp (-κ * (x - a))
  have hv (x : ℝ) : HasDerivAt v (-κ * v x) x := by
    have h := ((((hasDerivAt_id x).sub_const a).const_mul (-κ)).exp.const_mul amplitude)
    convert h using 1
    · rfl
    · dsimp [v]
      ring
  have hred {x : ℝ} (hx : 0 < x) : x * exteriorPotential amplitude κ a x = v x := by
    unfold exteriorPotential v
    field_simp
  have hloc {x : ℝ} (hx : 0 < x) :
      (fun t => t * exteriorPotential amplitude κ a t) =ᶠ[𝓝 x] v :=
    (lt_mem_nhds hx).mono fun _ ht => hred ht
  have hd : deriv (fun t => t * exteriorPotential amplitude κ a t) =ᶠ[𝓝 r]
      (fun t => -κ * v t) :=
    (lt_mem_nhds hr).mono fun _ ht => (hloc ht).deriv_eq.trans (hv _).deriv
  dsimp only
  rw [hd.deriv_eq, ((hv r).const_mul (-κ)).deriv, hred hr]
  ring

private theorem exterior_derivative (amplitude κ : ℝ) {a : ℝ} (ha : 0 < a) :
    HasDerivAt (exteriorPotential amplitude κ a) (-(amplitude * (1 + κ * a)) / a ^ 2) a := by
  have h := (((((hasDerivAt_id a).sub_const a).const_mul (-κ)).exp.const_mul amplitude).div
    (hasDerivAt_id a) ha.ne')
  convert h using 1
  · rfl
  · simp
    ring

/-- Gauss's law fixes the exterior amplitude by matching the Coulomb slope at contact. -/
theorem exterior_field_matching {a κ : ℝ} (ha : 0 < a) (hκ : 0 ≤ κ)
    (amplitude eps q : ℝ) :
    HasDerivAt (exteriorPotential amplitude κ a) (-(q / (4 * π * eps)) / a ^ 2) a ↔
      amplitude = q / (4 * π * eps) / (1 + κ * a) := by
  have hd := exterior_derivative amplitude κ ha
  have hden : 0 < 1 + κ * a := by positivity
  constructor
  · intro h
    have he := (div_left_inj₀ (pow_ne_zero 2 ha.ne')).mp (hd.unique h)
    exact (eq_div_iff hden.ne').mpr (neg_inj.mp he)
  · rintro rfl
    simpa [div_mul_cancel₀ _ hden.ne'] using hd

/-- Charging integral of the regular atmosphere potential at the exclusion surface. -/
def finiteChargingEnergy (eps κ a q : ℝ) : ℝ :=
  ∫ u in 0..q, exteriorPotential (u / (4 * π * eps) / (1 + κ * a)) κ a a -
    coulombPotential eps u a

/-- Closed form of the finite-radius charging integral. -/
theorem finiteChargingEnergy_eq {eps κ a : ℝ} (heps : 0 < eps) (hκ : 0 ≤ κ)
    (ha : 0 < a) (q : ℝ) :
    finiteChargingEnergy eps κ a q = chargingEnergy eps κ q / (1 + κ * a) := by
  have hden : 0 < 1 + κ * a := by positivity
  unfold finiteChargingEnergy
  calc
    _ = ∫ u in 0..q, u * (-κ / (4 * π * eps * (1 + κ * a))) := by
      apply intervalIntegral.integral_congr
      intro u _
      simp only [exteriorPotential, sub_self, mul_zero, exp_zero, mul_one, coulombPotential]
      field_simp [ha.ne', heps.ne', Real.pi_ne_zero, hden.ne']
      ring
    _ = _ := by
      rw [intervalIntegral.integral_mul_const, integral_id, chargingEnergy_eq]
      field_simp [heps.ne', Real.pi_ne_zero, hden.ne']
      ring

/-- Charging yields the screening factor κ/(1 + κa) multiplying the bare prefactor. -/
theorem finiteChargingEnergy_screening_factor {eps κ a : ℝ} (heps : 0 < eps) (hκ : 0 ≤ κ)
    (ha : 0 < a) (q : ℝ) :
    finiteChargingEnergy eps κ a q = -(q ^ 2) / (8 * π * eps) * (κ / (1 + κ * a)) := by
  rw [finiteChargingEnergy_eq heps hκ ha, chargingEnergy_eq]
  ring

/-- Shape shared by the natural and decimal extended laws, with the corresponding slope. -/
def extendedLogMean (A B a zp zm I : ℝ) : ℝ :=
  -A * |zp * zm| * sqrt I / (1 + B * a * sqrt I)

/-- Decimal limiting law in the same ionic-strength convention. -/
def limitingLogMean (A₁₀ zp zm I : ℝ) : ℝ := -A₁₀ * |zp * zm| * sqrt I

/-- Mean coefficient parametrized by the base-ten limiting slope. -/
def extendedMeanActivity (A₁₀ B a zp zm I : ℝ) : ℝ :=
  exp (log 10 * extendedLogMean A₁₀ B a zp zm I)

private theorem log_ten_pos : 0 < log 10 := Real.log_pos (by norm_num)

/-- The base-ten logarithm recovers the extended law. -/
theorem log10_extendedMeanActivity (A₁₀ B a zp zm I : ℝ) :
    logb 10 (extendedMeanActivity A₁₀ B a zp zm I) = extendedLogMean A₁₀ B a zp zm I := by
  rw [Real.logb, extendedMeanActivity, Real.log_exp, mul_div_cancel_left₀ _ log_ten_pos.ne']

/-- Divide the charging work for charge `e*z` by the thermal energy, with κ = B√I. -/
theorem singleIon_charging_law {eps thermal a : ℝ} (heps : 0 < eps) (ha : 0 < a)
    (e z I : ℝ) :
    let B := screeningScale eps thermal e
    finiteChargingEnergy eps (B * sqrt I) a (e * z) / thermal =
      -limitingCoefficient eps thermal e * z ^ 2 * sqrt I / (1 + B * a * sqrt I) := by
  dsimp only
  have hκ : 0 ≤ screeningScale eps thermal e * sqrt I := by unfold screeningScale; positivity
  rw [finiteChargingEnergy_eq heps hκ ha, chargingEnergy_eq, limitingCoefficient]
  ring

/-- The natural logarithm of the actual stoichiometric mean of the two charging activities. -/
theorem log_mean_from_charging {eps thermal a np nm zp zm : ℝ} (heps : 0 < eps)
    (ha : 0 < a) (hp : 0 < np) (hm : 0 < nm) (hzp : 0 < zp) (hzm : zm < 0)
    (hn : np * zp + nm * zm = 0) (e I : ℝ) :
    let B := screeningScale eps thermal e
    let g := fun z => exp (finiteChargingEnergy eps (B * sqrt I) a (e * z) / thermal)
    log (meanActivity np nm (g zp) (g zm)) =
      extendedLogMean (limitingCoefficient eps thermal e) B a zp zm I := by
  let B := screeningScale eps thermal e
  let A := limitingCoefficient eps thermal e / (1 + B * a * sqrt I)
  have hs (z : ℝ) : log (exp (finiteChargingEnergy eps (B * sqrt I) a (e * z) / thermal)) =
      -A * z ^ 2 * sqrt I := by
    rw [Real.log_exp, singleIon_charging_law heps ha]
    dsimp [A, B]
    ring
  dsimp only
  rw [log_meanActivity hp hm hzp hzm hn (exp_pos _) (exp_pos _) (hs zp) (hs zm)]
  dsimp [A, B, extendedLogMean]
  ring

/-- With the decimal slope A₁₀ = A / ln(10), the extended coefficient equals
the geometric mean of the two activities obtained by reversible charging. -/
theorem meanActivity_from_charging {eps thermal a np nm zp zm : ℝ} (heps : 0 < eps)
    (ha : 0 < a) (hp : 0 < np) (hm : 0 < nm) (hzp : 0 < zp) (hzm : zm < 0)
    (hn : np * zp + nm * zm = 0) (e I : ℝ) :
    let B := screeningScale eps thermal e
    let g := fun z => exp (finiteChargingEnergy eps (B * sqrt I) a (e * z) / thermal)
    meanActivity np nm (g zp) (g zm) =
      extendedMeanActivity (limitingCoefficient eps thermal e / log 10) B a zp zm I := by
  dsimp only
  have h := log_mean_from_charging (thermal := thermal) heps ha hp hm hzp hzm hn e I
  dsimp only at h
  rw [← Real.exp_log (x := meanActivity np nm _ _) (by unfold meanActivity; positivity), h]
  unfold extendedMeanActivity extendedLogMean
  congr 1
  field_simp [log_ten_pos.ne']

/-- Mean squared charge under electroneutrality. -/
theorem neutral_mean_squared_charge {np nm zp zm : ℝ} (hp : 0 < np) (hm : 0 < nm)
    (hzp : 0 < zp) (hzm : zm < 0) (hn : np * zp + nm * zm = 0) :
    (np * zp ^ 2 + nm * zm ^ 2) / (np + nm) = |zp * zm| := by
  rw [abs_of_neg (mul_neg_of_pos_of_neg hzp hzm), div_eq_iff (add_pos hp hm).ne']
  linear_combination (zp + zm) * hn

/-- Combining independently supplied base-ten single-ion laws for a neutral salt. -/
theorem log10_mean_of_singleIon_laws {np nm zp zm gp gm A₁₀ B a I : ℝ}
    (hp : 0 < np) (hm : 0 < nm) (hzp : 0 < zp) (hzm : zm < 0)
    (hn : np * zp + nm * zm = 0) (hgp : 0 < gp) (hgm : 0 < gm)
    (hlp : logb 10 gp = -A₁₀ * zp ^ 2 * sqrt I / (1 + B * a * sqrt I))
    (hlm : logb 10 gm = -A₁₀ * zm ^ 2 * sqrt I / (1 + B * a * sqrt I)) :
    logb 10 (meanActivity np nm gp gm) = extendedLogMean A₁₀ B a zp zm I := by
  calc
    _ = (np * logb 10 gp + nm * logb 10 gm) / (np + nm) := by
      rw [meanActivity, Real.logb, Real.log_rpow (by positivity),
        Real.log_mul (by positivity) (by positivity), Real.log_rpow hgp, Real.log_rpow hgm]
      unfold Real.logb
      ring
    _ = _ := by
      rw [hlp, hlm, extendedLogMean, ← neutral_mean_squared_charge hp hm hzp hzm hn]
      ring

/-- Any additive electric reference shift in the log activities cancels by neutrality. -/
theorem meanActivity_gauge_invariant {np nm zp zm gp gm : ℝ} (hgp : 0 < gp)
    (hgm : 0 < gm) (hn : np * zp + nm * zm = 0) (shift : ℝ) :
    meanActivity np nm (gp * exp (shift * zp)) (gm * exp (shift * zm)) =
      meanActivity np nm gp gm := by
  unfold meanActivity
  rw [Real.mul_rpow hgp.le (exp_pos _).le, Real.mul_rpow hgm.le (exp_pos _).le,
    ← Real.exp_mul, ← Real.exp_mul]
  have he : shift * zp * np + shift * zm * nm = 0 := by linear_combination shift * hn
  congr 1
  calc
    _ = gp ^ np * gm ^ nm * (exp (shift * zp * np) * exp (shift * zm * nm)) := by ring
    _ = _ := by rw [← Real.exp_add, he, exp_zero, mul_one]

private theorem denominator_pos {B a : ℝ} (hB : 0 < B) (ha : 0 < a) (I : ℝ) :
    0 < 1 + B * a * sqrt I := by positivity

section Strength

variable {A B a zp zm I : ℝ}

/-- Ionic-strength derivative of the logarithmic law. -/
theorem extendedLogMean_hasDerivAt (hB : 0 < B) (ha : 0 < a) (hI : 0 < I) :
    HasDerivAt (extendedLogMean A B a zp zm)
      (-A * |zp * zm| / (2 * sqrt I * (1 + B * a * sqrt I) ^ 2)) I := by
  have hs := Real.hasDerivAt_sqrt hI.ne'
  have hd := (hs.const_mul (-A * |zp * zm|)).div
    ((hs.const_mul (B * a)).const_add 1) (denominator_pos hB ha I).ne'
  convert hd using 1
  · rfl
  · field_simp [(sqrt_pos.mpr hI).ne', (denominator_pos hB ha I).ne']
    ring

/-- The logarithmic slope is negative. -/
theorem extendedLogMean_deriv_neg (hA : 0 < A) (hB : 0 < B) (ha : 0 < a)
    (hp : zp ≠ 0) (hm : zm ≠ 0) (hI : 0 < I) :
    deriv (extendedLogMean A B a zp zm) I < 0 := by
  rw [(extendedLogMean_hasDerivAt hB ha hI).deriv]
  exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hA)
    (abs_pos.mpr (mul_ne_zero hp hm))) (by positivity)

/-- Log activity decreases strictly with ionic strength. -/
theorem extendedLogMean_strictAntiOn (hA : 0 < A) (hB : 0 < B) (ha : 0 < a)
    (hp : zp ≠ 0) (hm : zm ≠ 0) :
    StrictAntiOn (extendedLogMean A B a zp zm) (Ioi 0) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioi _)
  · exact fun x hx => (extendedLogMean_hasDerivAt hB ha hx).continuousAt.continuousWithinAt
  · intro x hx
    exact extendedLogMean_deriv_neg hA hB ha hp hm (interior_subset hx)

/-- Ionic-strength derivative of the mean activity coefficient. -/
theorem extendedMeanActivity_hasDerivAt (hB : 0 < B) (ha : 0 < a) (hI : 0 < I) :
    HasDerivAt (extendedMeanActivity A B a zp zm)
      (extendedMeanActivity A B a zp zm I * (log 10 *
        (-A * |zp * zm| / (2 * sqrt I * (1 + B * a * sqrt I) ^ 2)))) I :=
  ((extendedLogMean_hasDerivAt hB ha hI).const_mul (log 10)).exp

/-- The activity coefficient has negative slope. -/
theorem extendedMeanActivity_deriv_neg (hA : 0 < A) (hB : 0 < B) (ha : 0 < a)
    (hp : zp ≠ 0) (hm : zm ≠ 0) (hI : 0 < I) :
    deriv (extendedMeanActivity A B a zp zm) I < 0 := by
  rw [(extendedMeanActivity_hasDerivAt hB ha hI).deriv,
    ← (extendedLogMean_hasDerivAt hB ha hI).deriv]
  exact mul_neg_of_pos_of_neg (exp_pos _) (mul_neg_of_pos_of_neg log_ten_pos
    (extendedLogMean_deriv_neg hA hB ha hp hm hI))

/-- The mean coefficient decreases strictly on positive strengths. -/
theorem extendedMeanActivity_strictAntiOn (hA : 0 < A) (hB : 0 < B) (ha : 0 < a)
    (hp : zp ≠ 0) (hm : zm ≠ 0) :
    StrictAntiOn (extendedMeanActivity A B a zp zm) (Ioi 0) := by
  intro x hx y hy hxy
  exact Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left
    (extendedLogMean_strictAntiOn hA hB ha hp hm hx hy hxy) log_ten_pos)

/-- The mean coefficient lies strictly between zero and one. -/
theorem extendedMeanActivity_bounds (hA : 0 < A) (hB : 0 < B) (ha : 0 < a)
    (hp : zp ≠ 0) (hm : zm ≠ 0) (hI : 0 < I) :
    0 < extendedMeanActivity A B a zp zm I ∧ extendedMeanActivity A B a zp zm I < 1 := by
  refine ⟨exp_pos _, Real.exp_lt_one_iff.mpr (mul_neg_of_pos_of_neg log_ten_pos ?_)⟩
  exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos
    (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hA) (abs_pos.mpr (mul_ne_zero hp hm)))
    (sqrt_pos.mpr hI)) (denominator_pos hB ha I)

end Strength

private theorem denominator_tendsto_one (B a : ℝ) :
    Tendsto (fun I => 1 + B * a * sqrt I) (𝓝[>] 0) (𝓝 1) := by
  simpa using (((Real.continuous_sqrt.tendsto (0 : ℝ)).const_mul (B * a)).const_add 1).mono_left
    nhdsWithin_le_nhds

/-- Infinite dilution gives unit activity coefficient. -/
theorem extendedMeanActivity_tendsto_one (A B a zp zm : ℝ) :
    Tendsto (extendedMeanActivity A B a zp zm) (𝓝[>] 0) (𝓝 1) := by
  have hnum := ((Real.continuous_sqrt.tendsto (0 : ℝ)).const_mul (-A * |zp * zm|)).mono_left
    (nhdsWithin_le_nhds (s := Ioi 0))
  have h := hnum.div (denominator_tendsto_one B a) one_ne_zero
  change Tendsto (fun I => exp (log 10 * extendedLogMean A B a zp zm I)) _ _
  simpa [extendedLogMean] using (h.const_mul (log 10)).rexp

/-- High-strength limit of the extended logarithmic law. -/
theorem extendedLogMean_tendsto_atTop (A zp zm : ℝ) {B a : ℝ} (hB : 0 < B) (ha : 0 < a) :
    Tendsto (extendedLogMean A B a zp zm) atTop (𝓝 (-A * |zp * zm| / (B * a))) := by
  have hi : Tendsto (fun I : ℝ => (sqrt I)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop
  have hden : Tendsto (fun I : ℝ => (sqrt I)⁻¹ + B * a) atTop (𝓝 (B * a)) := by
    simpa using hi.add_const (B * a)
  apply (tendsto_const_nhds.div hden (mul_pos hB ha).ne').congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with I hI
  dsimp [extendedLogMean]
  rw [div_eq_div_iff (by positivity) (denominator_pos hB ha I).ne']
  field_simp [(sqrt_pos.mpr hI).ne']

/-- The logarithmic laws agree to leading order at dilution. -/
theorem log_ratio_tendsto_one {A zp zm : ℝ} (hA : A ≠ 0) (hp : zp ≠ 0) (hm : zm ≠ 0)
    (B a : ℝ) :
    Tendsto (fun I => extendedLogMean A B a zp zm I / limitingLogMean A zp zm I)
      (𝓝[>] 0) (𝓝 1) := by
  have h := (denominator_tendsto_one B a).inv₀ one_ne_zero
  rw [inv_one] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with I (hI : 0 < I)
  have hn : -A * |zp * zm| * sqrt I ≠ 0 :=
    mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hA) (abs_ne_zero.mpr (mul_ne_zero hp hm)))
      (sqrt_pos.mpr hI).ne'
  unfold extendedLogMean limitingLogMean
  rw [div_right_comm, div_self hn, one_div]

/-- Difference between the extended and limiting laws. -/
theorem finiteSizeCorrection_eq (A zp zm : ℝ) {B a I : ℝ} (hB : 0 < B) (ha : 0 < a)
    (hI : 0 ≤ I) :
    extendedLogMean A B a zp zm I - limitingLogMean A zp zm I =
      A * |zp * zm| * B * a * I / (1 + B * a * sqrt I) := by
  unfold extendedLogMean limitingLogMean
  field_simp [(denominator_pos hB ha I).ne']
  linear_combination A * |zp * zm| * B * a * Real.sq_sqrt hI

/-- Finite ion size raises the logarithmic prediction. -/
theorem finiteSizeCorrection_pos {A B a zp zm I : ℝ} (hA : 0 < A) (hB : 0 < B) (ha : 0 < a)
    (hp : zp ≠ 0) (hm : zm ≠ 0) (hI : 0 < I) :
    0 < extendedLogMean A B a zp zm I - limitingLogMean A zp zm I := by
  rw [finiteSizeCorrection_eq A zp zm hB ha hI.le]
  have _hz := abs_pos.mpr (mul_ne_zero hp hm)
  positivity

/-- The extended coefficient exceeds the limiting prediction. -/
theorem limitingActivity_lt_extended {A B a zp zm I : ℝ} (hA : 0 < A) (hB : 0 < B)
    (ha : 0 < a) (hp : zp ≠ 0) (hm : zm ≠ 0) (hI : 0 < I) :
    exp (log 10 * limitingLogMean A zp zm I) < extendedMeanActivity A B a zp zm I :=
  Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left
    (sub_pos.mp (finiteSizeCorrection_pos hA hB ha hp hm hI)) log_ten_pos)

/-- Leading finite-size correction per unit ionic strength. -/
theorem finiteSizeCorrection_div_strength_tendsto (A zp zm : ℝ) {B a : ℝ}
    (hB : 0 < B) (ha : 0 < a) :
    Tendsto (fun I => (extendedLogMean A B a zp zm I - limitingLogMean A zp zm I) / I)
      (𝓝[>] 0) (𝓝 (A * |zp * zm| * B * a)) := by
  have h := (tendsto_const_nhds (x := A * |zp * zm| * B * a)).div
    (denominator_tendsto_one B a) one_ne_zero
  rw [div_one] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with I (hI : 0 < I)
  rw [finiteSizeCorrection_eq A zp zm hB ha hI.le, div_right_comm, mul_div_cancel_right₀ _ hI.ne']
  rfl

/-- The correction grows strictly with ion size. -/
theorem finiteSizeCorrection_strictMonoOn_size {A B zp zm I : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hp : zp ≠ 0) (hm : zm ≠ 0) (hI : 0 < I) :
    StrictMonoOn (fun a => extendedLogMean A B a zp zm I - limitingLogMean A zp zm I) (Ioi 0) := by
  intro a ha b hb hab
  apply sub_lt_sub_right
  unfold extendedLogMean
  apply (div_lt_div_iff₀ (denominator_pos hB ha I) (denominator_pos hB hb I)).mpr
  have hz := abs_pos.mpr (mul_ne_zero hp hm)
  have hnum : -A * |zp * zm| * sqrt I < 0 :=
    mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hA) hz) (sqrt_pos.mpr hI)
  exact mul_lt_mul_of_neg_left (add_lt_add_right
    (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hab hB) (sqrt_pos.mpr hI)) _) hnum

end

end FormalChem.AnalyticalChemistry.ActivityCoefficientsDebyeHuckel
