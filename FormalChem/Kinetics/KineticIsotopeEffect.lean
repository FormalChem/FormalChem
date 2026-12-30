module

public import Chemlib.Kinetics.ActivatedRateInterface
public import Chemlib.Foundations.Premises
public import Chemlib.Foundations.QuantityBridge
public import Chemlib.Kinetics.TransitionStateTheory
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Semiclassical kinetic isotope effect

Bigeleisen, J. Chem. Phys. 17 (1949), 675–678. Both isotopologues use the same
Born–Oppenheimer electronic barrier, temperature, and unit transmission. Frequencies
are cyclic frequencies. The surface contains only stable modes; the magnitude of
its imaginary frequency enters the Teller–Redlich product rule separately.
The external partition factors contain translation and rotation, with common
standard states and isotope-independent symmetry numbers.

The reduced partition ratio is oriented heavy/light (2/1) when used as
reactant over surface. Its reciprocal, oriented 1/2, enters as surface over
reactant. The classical limit of the excitation correction uses the excitation
weight divided by its classical value. The unnormalized excitation ratio
retains a frequency-product factor.

## Physical Scope
- Quantities use the units and types declared by this module.
- Positivity and regularity hypotheses mark its admissible regime.
- Equations follow the stated coordinates and constitutive conventions.
- Results cover the finite or asymptotic regime in their hypotheses.
- Behavior outside those hypotheses is not inferred by these results.
-/

@[expose] public section

namespace FormalChem.Kinetics.KineticIsotopeEffect

noncomputable section

open Filter Topology Chemlib.Kinetics.TransitionStateTheory

/-- Harmonic oscillator partition function including its zero-point energy. -/
def qVib (u : ℝ) : ℝ := Real.exp (-(u / 2)) / (1 - Real.exp (-u))

/-- Classical-normalized oscillator partition function. -/
def oscillator (u : ℝ) : ℝ := u / (2 * Real.sinh (u / 2))

private theorem excDen_pos {u : ℝ} (hu : 0 < u) : 0 < 1 - Real.exp (-u) :=
  sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hu))

/-- Hyperbolic sine form of the vibrational partition function. -/
theorem qVib_eq_inv_sinh {u : ℝ} (hu : 0 < u) :
    qVib u = 1 / (2 * Real.sinh (u / 2)) := by
  have hs := Real.sinh_pos_iff.mpr (half_pos hu)
  rw [qVib, div_eq_div_iff (excDen_pos hu).ne' (mul_pos two_pos hs).ne', Real.sinh_eq]
  rw [show -u = -(u / 2) + -(u / 2) by ring, Real.exp_add]
  have h := Real.exp_add (-(u / 2)) (u / 2)
  rw [neg_add_cancel, Real.exp_zero] at h
  nlinarith

private theorem oscillator_eq (u : ℝ) (hu : 0 < u) : oscillator u = u * qVib u := by
  rw [oscillator, qVib_eq_inv_sinh hu]
  ring

/-- The real modes and translational/rotational partition weight at one geometry.
Common temperature-dependent powers in external isotope ratios can be suppressed. -/
structure State (n : ℕ) where
  /-- Real vibrational frequencies. -/
  freq : Fin n → ℝ
  freq_pos : ∀ i, 0 < freq i
  /-- External partition factor. -/
  external : ℝ
  external_pos : 0 < external

/-- Reactant and transition states with the unstable mode of an isotopologue. -/
structure Isotopologue (r s : ℕ) where
  /-- Reactant state. -/
  reactant : State r
  /-- Transition state on the dividing surface. -/
  surface : State s
  /-- Magnitude of the imaginary frequency. -/
  imaginary : ℝ
  imaginary_pos : 0 < imaginary

/-- Shared physical constants and electronic barrier per molecule. -/
structure Conditions where
  /-- Boltzmann constant. -/
  kB : ℝ
  /-- Planck constant. -/
  planck : ℝ
  /-- Molar gas constant. -/
  gasConstant : ℝ
  /-- Activation barrier. -/
  barrier : ℝ
  kB_pos : 0 < kB
  planck_pos : 0 < planck
  gasConstant_pos : 0 < gasConstant

variable {n r s : ℕ}

/-- Planck constant divided by thermal energy. -/
def scale (C : Conditions) (T : ℝ) := C.planck / (C.kB * T)

/-- State partition function including external and vibrational factors. -/
def partition (S : State n) (b : ℝ) := S.external * ∏ i, qVib (b * S.freq i)

/-- Product of the vibrational frequencies. -/
def frequencies (S : State n) := ∏ i, S.freq i

/-- Product of reduced oscillator factors. -/
def reduced (S : State n) (b : ℝ) := ∏ i, oscillator (b * S.freq i)

/-- Zero-point energy in units of Planck's constant. -/
def zeroPoint (S : State n) := (∑ i, S.freq i) / 2

/-- Thermal excitation relative to the classical oscillator, with the ZPE omitted. -/
def excitation (S : State n) (b : ℝ) :=
  ∏ i, (b * S.freq i) / (1 - Real.exp (-(b * S.freq i)))

/-- Unnormalized thermal excitation partition function. -/
def population (S : State n) (b : ℝ) :=
  ∏ i, (1 - Real.exp (-(b * S.freq i)))⁻¹

/-- Heavy/light Bigeleisen–Mayer reduced partition-function ratio. -/
def rpfr (light heavy : State n) (b : ℝ) := reduced heavy b / reduced light b

/-- Transition state rate for an isotopologue. -/
def rate (C : Conditions) (T : ℝ) (A : Isotopologue r s) :=
  let b := scale C T
  let surface := Real.exp (-C.barrier / (C.kB * T)) * partition A.surface b
  eyringRate 1 C.kB C.planck C.gasConstant T
    (activationGibbs C.gasConstant T surface (partition A.reactant b))

private theorem scale_pos (C : Conditions) {T : ℝ} (hT : 0 < T) :
    0 < scale C T := div_pos C.planck_pos (mul_pos C.kB_pos hT)

private theorem partition_pos (S : State n) {b : ℝ} (hb : 0 < b) :
    0 < partition S b := mul_pos S.external_pos (Finset.prod_pos fun i _ =>
      div_pos (Real.exp_pos _) (excDen_pos (mul_pos hb (S.freq_pos i))))

private theorem frequencies_pos (S : State n) : 0 < frequencies S :=
  Finset.prod_pos fun i _ => S.freq_pos i

private theorem reduced_pos (S : State n) {b : ℝ} (hb : 0 < b) : 0 < reduced S b := by
  apply Finset.prod_pos
  intro i _
  rw [oscillator_eq _ (mul_pos hb (S.freq_pos i))]
  exact mul_pos (mul_pos hb (S.freq_pos i))
    (div_pos (Real.exp_pos _) (excDen_pos (mul_pos hb (S.freq_pos i))))

private theorem rate_partition (C : Conditions) {T : ℝ} (hT : 0 < T) (A : Isotopologue r s) :
    rate C T A = (C.kB / C.planck * T * Real.exp (-C.barrier / (C.kB * T))) *
      (partition A.surface (scale C T) / partition A.reactant (scale C T)) := by
  have h := partition_pos A.reactant (scale_pos C hT)
  have hs := partition_pos A.surface (scale_pos C hT)
  simp only [rate, eyringRate, activationGibbs, one_mul]
  rw [show ∀ x : ℝ, -(-(C.gasConstant * T) * x / (C.gasConstant * T)) = x from
    fun x => by field_simp [C.gasConstant_pos.ne', hT.ne']]
  rw [Real.exp_log (div_pos (mul_pos (Real.exp_pos _) hs) h)]
  ring

/-- The electronic Boltzmann weight and Eyring prefactor cancel before the product rule. -/
theorem rateRatio_partition (C : Conditions) {T : ℝ} (hT : 0 < T) (A B : Isotopologue r s) :
    rate C T A / rate C T B =
      (partition A.surface (scale C T) / partition B.surface (scale C T)) /
      (partition A.reactant (scale C T) / partition B.reactant (scale C T)) := by
  rw [rate_partition C hT, rate_partition C hT, mul_div_mul_left _ _
    (mul_pos (mul_pos (div_pos C.kB_pos C.planck_pos) hT) (Real.exp_pos _)).ne']
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  ring

/-- The external isotope ratios have the same atomic mass product at both geometries.
The full surface frequency product includes the unstable coordinate's magnitude. -/
def TellerRedlich (A B : Isotopologue r s) : Prop :=
  ∃ c : ℝ, 0 < c ∧
    A.reactant.external / B.reactant.external =
      c * (frequencies A.reactant / frequencies B.reactant) ∧
    A.surface.external / B.surface.external =
      c * (A.imaginary / B.imaginary) * (frequencies A.surface / frequencies B.surface)

private theorem partition_scaled (S : State n) {b : ℝ} (hb : 0 < b) :
    partition S b = S.external * reduced S b / (b ^ n * frequencies S) := by
  rw [eq_div_iff (mul_pos (pow_pos hb _) (frequencies_pos S)).ne']
  simp only [reduced, fun i => oscillator_eq _ (mul_pos hb (S.freq_pos i)),
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    partition, frequencies]
  ring

private theorem partition_ratio (A B : State n) {b : ℝ} (hb : 0 < b) :
    partition A b / partition B b = (A.external / B.external) *
      (frequencies B / frequencies A) * (reduced A b / reduced B b) := by
  rw [partition_scaled A hb, partition_scaled B hb]
  field_simp [(frequencies_pos A).ne', (frequencies_pos B).ne', (reduced_pos B hb).ne',
    B.external_pos.ne', hb.ne']

/-- Bigeleisen equation for the Eyring rates, with reactant over surface heavy/light RPFRs. -/
theorem bigeleisen (C : Conditions) {T : ℝ} (hT : 0 < T) {A B : Isotopologue r s}
    (rule : TellerRedlich A B) :
    rate C T A / rate C T B = (A.imaginary / B.imaginary) *
      (rpfr A.reactant B.reactant (scale C T) / rpfr A.surface B.surface (scale C T)) := by
  obtain ⟨c, hc, hr, hs⟩ := rule
  have hb := scale_pos C hT
  rw [rateRatio_partition C hT, partition_ratio _ _ hb, partition_ratio _ _ hb, hr, hs]
  simp only [rpfr]
  field_simp [hc.ne', (frequencies_pos A.reactant).ne', (frequencies_pos B.reactant).ne',
    (frequencies_pos A.surface).ne', (frequencies_pos B.surface).ne',
    (reduced_pos A.reactant hb).ne', (reduced_pos B.reactant hb).ne',
    (reduced_pos A.surface hb).ne', (reduced_pos B.surface hb).ne', B.imaginary_pos.ne']

/-- Explicit product in dimensionless frequencies. Swapping A and B reciprocates it. -/
theorem rpfr_eq_prod (A B : State n) (b : ℝ) :
    rpfr A B b = ∏ i, ((b * B.freq i) / (b * A.freq i)) *
      (Real.sinh (b * A.freq i / 2) / Real.sinh (b * B.freq i / 2)) := by
  rw [rpfr, reduced, reduced, ← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro i _
  simp only [oscillator, div_eq_mul_inv, mul_inv_rev, inv_inv]
  ring_nf

/-- With single-mode factors oriented 1/2, the stable surface product is in
the numerator. All translational and rotational weights have canceled. -/
theorem tellerRedlich_cancellation (C : Conditions) {T : ℝ} (hT : 0 < T)
    {A B : Isotopologue r s} (rule : TellerRedlich A B) :
    let u := fun ν => scale C T * ν
    let factor := fun x y => (u x / u y) * (Real.sinh (u y / 2) / Real.sinh (u x / 2))
    rate C T A / rate C T B = (A.imaginary / B.imaginary) *
      ((∏ i, factor (A.surface.freq i) (B.surface.freq i)) /
        (∏ i, factor (A.reactant.freq i) (B.reactant.freq i))) := by
  dsimp only
  rw [bigeleisen C hT rule]
  congr 1
  have hs {m : ℕ} (X Y : State m) (b : ℝ) : rpfr X Y b = (rpfr Y X b)⁻¹ := by
    simp only [rpfr, inv_div]
  rw [hs A.reactant B.reactant, hs A.surface B.surface, inv_div_inv]
  rw [rpfr_eq_prod, rpfr_eq_prod]

private theorem rate_pos (C : Conditions) {T : ℝ} (hT : 0 < T) (A : Isotopologue r s) :
    0 < rate C T A := by
  rw [rate_partition C hT]
  exact mul_pos (mul_pos (mul_pos (div_pos C.kB_pos C.planck_pos) hT) (Real.exp_pos _))
    (div_pos (partition_pos _ (scale_pos C hT)) (partition_pos _ (scale_pos C hT)))

/-- Exchanging the isotopologues gives the reciprocal rate ratio. -/
theorem rateRatio_swap (C : Conditions) {T : ℝ} (hT : 0 < T) (A B : Isotopologue r s) :
    (rate C T A / rate C T B) * (rate C T B / rate C T A) = 1 := by
  field_simp [(rate_pos C hT A).ne', (rate_pos C hT B).ne']

/-- The isotope rate ratio of a species with itself is one. -/
theorem rateRatio_self (C : Conditions) {T : ℝ} (hT : 0 < T) (A : Isotopologue r s) :
    rate C T A / rate C T A = 1 := div_self (rate_pos C hT A).ne'

/-- The translational/rotational mass and moment-of-inertia part of the raw rate ratio. -/
def massInertia (A B : Isotopologue r s) :=
  (A.surface.external / B.surface.external) / (A.reactant.external / B.reactant.external)

/-- Difference between the reactant and surface light-minus-heavy ZPE gaps, in frequency units. -/
def gap (A B : Isotopologue r s) :=
  (zeroPoint A.reactant - zeroPoint B.reactant) - (zeroPoint A.surface - zeroPoint B.surface)

/-- Ratio of thermal population corrections between isotopologues. -/
def thermalRatio (A B : Isotopologue r s) (b : ℝ) :=
  (population A.surface b / population B.surface b) /
    (population A.reactant b / population B.reactant b)

private theorem exp_zeroPoint (S : State n) (b : ℝ) :
    (∏ i, Real.exp (-(b * S.freq i / 2))) = Real.exp (-b * zeroPoint S) := by
  rw [← Real.exp_sum]
  congr 1
  simp only [zeroPoint, Finset.sum_neg_distrib, ← Finset.sum_div, ← Finset.mul_sum]
  ring

private theorem partition_split (S : State n) (b : ℝ) :
    partition S b = S.external * (Real.exp (-b * zeroPoint S) * population S b) := by
  simp only [partition, qVib, div_eq_mul_inv, Finset.prod_mul_distrib, population,
    ← exp_zeroPoint, div_eq_mul_inv]

private theorem exp_gap_difference (b x y z w : ℝ) :
    Real.exp (b * ((x - y) - (z - w))) =
      Real.exp (-(-b * x)) * Real.exp (-b * y) * Real.exp (-b * z) * Real.exp (-(-b * w)) := by
  simp only [← Real.exp_add]
  congr 1
  ring

/-- MMI × EXC × ZPE before the Teller–Redlich substitution. -/
theorem rateRatio_split (C : Conditions) {T : ℝ} (hT : 0 < T) (A B : Isotopologue r s) :
    rate C T A / rate C T B = massInertia A B * thermalRatio A B (scale C T) *
      Real.exp (scale C T * gap A B) := by
  rw [rateRatio_partition C hT]
  simp only [partition_split, massInertia, thermalRatio, gap, div_eq_mul_inv, mul_inv_rev,
    inv_inv, ← Real.exp_neg]
  rw [exp_gap_difference]
  ring_nf

/-- Reduced excitation and zero-point factors at a single geometry. -/
theorem reduced_split (S : State n) {b : ℝ} (hb : 0 < b) :
    reduced S b = Real.exp (-b * zeroPoint S) * excitation S b := by
  rw [← exp_zeroPoint, excitation, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [oscillator_eq _ (mul_pos hb (S.freq_pos i)), qVib]
  ring

private theorem mul_right_zero {a : ℝ} (ha : 0 < a) :
    Tendsto (fun x : ℝ => x * a) (𝓝[>] 0) (𝓝[>] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have h : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa using h.mul_const a
  · filter_upwards [self_mem_nhdsWithin] with x hx
    exact mul_pos hx ha

/-- The removable singularity is handled by the derivative of sinh at the origin. -/
theorem oscillator_tendsto_one : Tendsto oscillator (𝓝[>] 0) (𝓝 1) := by
  have h : Tendsto (fun x : ℝ => x⁻¹ * Real.sinh x) (𝓝[>] 0) (𝓝 1) := by
    simpa using (Real.hasDerivAt_sinh 0).tendsto_slope_zero_right
  have hi := (h.inv₀ one_ne_zero).comp (mul_right_zero (by norm_num : (0 : ℝ) < 2⁻¹))
  change Tendsto (fun u => oscillator u) _ _
  simpa [oscillator, Function.comp_def, div_eq_mul_inv, mul_left_comm, mul_comm,
    mul_assoc] using hi

private theorem reduced_limit (S : State n) : Tendsto (reduced S) (𝓝[>] 0) (𝓝 1) := by
  change Tendsto (fun b => reduced S b) _ _
  simpa [reduced, Function.comp_def] using
    tendsto_finsetProd Finset.univ (fun i _ => oscillator_tendsto_one.comp
        (mul_right_zero (S.freq_pos i)))

/-- The zero-point factor tends to one at high temperature. -/
theorem zpe_tendsto_one (A B : Isotopologue r s) :
    Tendsto (fun b => Real.exp (b * gap A B)) (𝓝[>] 0) (𝓝 1) := by
  simpa using ((tendsto_id.mono_left (nhdsWithin_le_nhds (a := (0 : ℝ)) (s := Set.Ioi 0))).mul_const
    (gap A B)).rexp

/-- Each classical-normalized excitation product tends to one. -/
theorem excitation_tendsto_one (S : State n) : Tendsto (excitation S) (𝓝[>] 0) (𝓝 1) := by
  have hz : Tendsto (fun b : ℝ => Real.exp (-b * zeroPoint S)) (𝓝[>] 0) (𝓝 1) := by
    simpa using ((tendsto_id.mono_left (nhdsWithin_le_nhds (a := (0 : ℝ))
        (s := Set.Ioi 0))).neg.mul_const
      (zeroPoint S)).rexp
  have h := (reduced_limit S).div hz one_ne_zero
  rw [div_one] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with b hb
  change reduced S b / _ = _
  rw [reduced_split S hb, mul_div_cancel_left₀ _ (Real.exp_ne_zero _)]

private theorem rpfr_limit (A B : State n) :
    Tendsto (rpfr A B) (𝓝[>] 0) (𝓝 1) := by
  change Tendsto (reduced B / reduced A) _ _
  simpa only [div_one] using (reduced_limit B).div (reduced_limit A) one_ne_zero

private theorem scale_inv (C : Conditions) (T : ℝ) :
    scale C T = T⁻¹ * (C.planck / C.kB) := by
  simp only [scale, div_eq_mul_inv, mul_inv_rev]
  ring

/-- Actual Eyring rate ratio at increasing positive absolute temperature. -/
theorem rateRatio_highTemperature (C : Conditions) {A B : Isotopologue r s}
    (rule : TellerRedlich A B) :
    Tendsto (fun T => rate C T A / rate C T B) atTop (𝓝 (A.imaginary / B.imaginary)) := by
  have hb : Tendsto (scale C) atTop (𝓝[>] 0) := by
    change Tendsto (fun T => scale C T) _ _
    simpa [Function.comp_def, scale_inv] using
      (mul_right_zero (div_pos C.planck_pos C.kB_pos)).comp tendsto_inv_atTop_nhdsGT_zero
  have h := (((rpfr_limit A.reactant B.reactant).div (rpfr_limit A.surface B.surface)
    one_ne_zero).comp hb).const_mul (A.imaginary / B.imaginary)
  simp only [div_one, mul_one] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  exact (bigeleisen C hT rule).symm

/-- At fixed temperature a positive gap and a non-suppressing MMI × EXC suffice. -/
theorem normal_of_gap (C : Conditions) {T : ℝ} (hT : 0 < T) (A B : Isotopologue r s)
    (hg : 0 < gap A B) (hp : 1 ≤ massInertia A B * thermalRatio A B (scale C T)) :
    1 < rate C T A / rate C T B := by
  rw [rateRatio_split C hT]
  have hz := Real.one_lt_exp_iff.mpr (mul_pos (scale_pos C hT) hg)
  exact lt_of_lt_of_le hz (le_mul_of_one_le_left (Real.exp_pos _).le hp)

private theorem population_limit (S : State n) : Tendsto (population S) atTop (𝓝 1) := by
  have h (i : Fin n) : Tendsto (fun b : ℝ => Real.exp (-(b * S.freq i))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_mul_const
        (S.freq_pos i)))
  have hh (i : Fin n) := ((h i).const_sub 1).inv₀ (by norm_num)
  change Tendsto (fun b => population S b) _ _
  simpa [population] using tendsto_finsetProd Finset.univ (fun i _ => hh i)

/-- In the low-temperature regime a positive ZPE gap alone eventually gives a normal KIE. -/
theorem normal_at_lowTemperature (C : Conditions) (A B : Isotopologue r s) (hg : 0 < gap A B) :
    ∀ᶠ T in 𝓝[>] 0, 1 < rate C T A / rate C T B := by
  have hm : 0 < massInertia A B := div_pos
    (div_pos A.surface.external_pos B.surface.external_pos)
    (div_pos A.reactant.external_pos B.reactant.external_pos)
  have hb : Tendsto (scale C) (𝓝[>] 0) atTop := by
    change Tendsto (fun T => scale C T) _ _
    simpa [scale_inv] using tendsto_inv_nhdsGT_zero.atTop_mul_const (div_pos C.planck_pos C.kB_pos)
  have ht : Tendsto (thermalRatio A B) atTop (𝓝 1) := by
    change Tendsto ((population A.surface / population B.surface) /
      (population A.reactant / population B.reactant)) _ _
    simpa only [div_one] using ((population_limit A.surface).div (population_limit B.surface)
      one_ne_zero).div ((population_limit A.reactant).div (population_limit B.reactant)
        one_ne_zero) (by norm_num)
  have hp := (ht.comp hb).const_mul (massInertia A B)
  rw [mul_one] at hp
  have hz := Real.tendsto_exp_atTop.comp (hb.atTop_mul_const hg)
  have h := hp.pos_mul_atTop hm hz
  filter_upwards [h.eventually_gt_atTop 1, self_mem_nhdsWithin] with T h hT
  rwa [rateRatio_split C hT]

/-- The normalized EXC part after Teller–Redlich cancellation. -/
def reducedExcitationRatio (A B : Isotopologue r s) (b : ℝ) :=
  (excitation A.surface b / excitation B.surface b) /
    (excitation A.reactant b / excitation B.reactant b)

/-- The reduced excitation ratio tends to one at high temperature. -/
theorem reducedExcitationRatio_tendsto_one (A B : Isotopologue r s) :
    Tendsto (reducedExcitationRatio A B) (𝓝[>] 0) (𝓝 1) := by
  change Tendsto ((excitation A.surface / excitation B.surface) /
    (excitation A.reactant / excitation B.reactant)) _ _
  simpa only [div_one] using
    ((excitation_tendsto_one A.surface).div (excitation_tendsto_one B.surface) one_ne_zero).div
      ((excitation_tendsto_one A.reactant).div (excitation_tendsto_one B.reactant) one_ne_zero)
      (by norm_num)

/-- The two temperature-dependent factors in this form both have classical limit one. -/
theorem bigeleisen_split (C : Conditions) {T : ℝ} (hT : 0 < T) {A B : Isotopologue r s}
    (rule : TellerRedlich A B) :
    rate C T A / rate C T B = (A.imaginary / B.imaginary) *
      (reducedExcitationRatio A B (scale C T) * Real.exp (scale C T * gap A B)) := by
  rw [bigeleisen C hT rule]
  congr 1
  simp only [rpfr, reduced_split _ (scale_pos C hT), reducedExcitationRatio, gap,
    div_eq_mul_inv, mul_inv_rev, inv_inv, ← Real.exp_neg]
  rw [exp_gap_difference]
  ring_nf

private theorem oscillator_anti : StrictAntiOn oscillator (Set.Ioi 0) := by
  have hc : StrictConvexOn ℝ (Set.Ici 0) Real.sinh := by
    apply strictConvexOn_of_deriv2_pos (convex_Ici _) Real.continuous_sinh.continuousOn
    intro x hx
    rw [interior_Ici] at hx
    simpa [Function.iterate_succ_apply'] using Real.sinh_pos_iff.mpr hx
  intro x hx y hy hxy
  change 0 < x at hx
  change 0 < y at hy
  have h := hc.secant_strict_mono_aux1 (x := 0) (y := x / 2) (z := y / 2)
    (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr (half_pos hy).le) (half_pos hx) (by linarith)
  simp only [sub_zero, Real.sinh_zero, mul_zero, zero_add] at h
  apply (div_lt_div_iff₀ (mul_pos two_pos (Real.sinh_pos_iff.mpr (half_pos hy)))
    (mul_pos two_pos (Real.sinh_pos_iff.mpr (half_pos hx)))).2
  linarith

/-- Primary-effect case at every positive temperature: stable surface modes are
unchanged, while at least one reactant frequency rises and none falls for isotope A. -/
theorem normal_of_reactant_shift (C : Conditions) {T : ℝ} (hT : 0 < T)
    {A B : Isotopologue r s} (rule : TellerRedlich A B) (him : B.imaginary ≤ A.imaginary)
    (hs : A.surface.freq = B.surface.freq) (hr : ∀ i, B.reactant.freq i ≤ A.reactant.freq i)
    (hstrict : ∃ i, B.reactant.freq i < A.reactant.freq i) :
    1 < rate C T A / rate C T B := by
  let b := scale C T
  have hb : 0 < b := scale_pos C hT
  have hsurf : reduced A.surface b = reduced B.surface b := by simp only [reduced, hs]
  have hreact : reduced A.reactant b < reduced B.reactant b := by
    apply Finset.prod_lt_prod₀
    · intro i _
      have hu := mul_pos hb (A.reactant.freq_pos i)
      exact div_pos hu (mul_pos two_pos (Real.sinh_pos_iff.mpr (half_pos hu)))
    · intro i _
      exact oscillator_anti.antitoneOn (mul_pos hb (B.reactant.freq_pos i))
        (mul_pos hb (A.reactant.freq_pos i)) (mul_le_mul_of_nonneg_left (hr i) hb.le)
    · obtain ⟨i, hi⟩ := hstrict
      exact ⟨i, Finset.mem_univ i, oscillator_anti (mul_pos hb (B.reactant.freq_pos i))
        (mul_pos hb (A.reactant.freq_pos i)) (mul_lt_mul_of_pos_left hi hb)⟩
  rw [bigeleisen C hT rule]
  change 1 < A.imaginary / B.imaginary * ((reduced B.reactant b / reduced A.reactant b) /
    (reduced B.surface b / reduced A.surface b))
  rw [hsurf, div_self (reduced_pos _ hb).ne', div_one]
  have hrp := (one_lt_div (reduced_pos _ hb)).2 hreact
  exact hrp.trans_le (le_mul_of_one_le_left (zero_lt_one.trans hrp).le
    ((one_le_div B.imaginary_pos).2 him))

/-- At finite temperature the ZPE-gap test alone can fail, even with equal
imaginary frequencies and the product rule. The reactant frequency pairs are
(3,1) and (1,1), and the single stable surface frequencies are 8 and 7. -/
theorem gap_alone_counterexample :
    ∃ (C : Conditions) (A B : Isotopologue 2 1), TellerRedlich A B ∧
      A.imaginary = B.imaginary ∧ 0 < gap A B ∧ rate C 1 A / rate C 1 B < 1 := by
  let L := Real.log 2
  have hL : 0 < L := Real.log_pos (by norm_num)
  let C : Conditions := ⟨1, 2 * L, 1, 0, one_pos, mul_pos two_pos hL, one_pos⟩
  let A : Isotopologue 2 1 :=
    ⟨⟨![3, 1], by intro i; fin_cases i <;> norm_num, 3, by norm_num⟩,
     ⟨fun _ => 8, fun _ => by norm_num, 8, by norm_num⟩, 1, one_pos⟩
  let B : Isotopologue 2 1 :=
    ⟨⟨fun _ => 1, fun _ => one_pos, 1, one_pos⟩,
     ⟨fun _ => 7, fun _ => by norm_num, 7, by norm_num⟩, 1, one_pos⟩
  have htr : TellerRedlich A B := by
    refine ⟨1, one_pos, ?_, ?_⟩ <;> norm_num [A, B, frequencies, Fin.prod_univ_two]
  refine ⟨C, A, B, htr, rfl, ?_, ?_⟩
  · norm_num [gap, zeroPoint, A, B, Fin.sum_univ_two]
  · have hs (m : ℕ) : Real.sinh (m * L) = ((2 : ℝ)^m - ((2 : ℝ)^m)⁻¹) / 2 := by
      rw [Real.sinh_eq, Real.exp_neg, Real.exp_natCast_mul,
        Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    have h1 := hs 1
    have h3 := hs 3
    have h7 := hs 7
    have h8 := hs 8
    norm_num at h1 h3 h7 h8
    rw [bigeleisen C one_pos htr, rpfr_eq_prod, rpfr_eq_prod]
    norm_num [A, B, C, scale, Fin.prod_univ_two, hL.ne']
    ring_nf at h3 h7 h8 ⊢
    norm_num [h1, h3, h7, h8, hL.ne', mul_inv_rev]
    field_simp
    nlinarith [sq_pos_of_pos hL]

open Chemlib.Kinetics.ActivatedRateClass
open Chemlib.Foundations.Premises Chemlib.Foundations.Units

/-- Convert the isotope frequency gap to a per-particle zero-point energy. -/
def gapEnergy (C : Conditions) (A B : Isotopologue r s) : Quantity Energy :=
  Quantity.cast (by dim_eq) ((⟨C.planck⟩ : Quantity Action) * (⟨gap A B⟩ : Quantity Frequency))

/-- For activated channels matching the mass and zero-point factors, the remaining
correction to selectivity is exactly the ratio of thermal populations. -/
theorem rateRatio_selectivity {X Y : Type*} [ActivatedRateLaw X] [ActivatedRateLaw Y]
    (x : X) (y : Y) (C : Conditions) (T : PositiveTemperature) (A B : Isotopologue r s)
    (hp : ActivatedRateLaw.prefactor x / ActivatedRateLaw.prefactor y = massInertia A B)
    (he : ActivatedRateLaw.barrier y - ActivatedRateLaw.barrier x = (gapEnergy C A B).value) :
    rate C T.T A / rate C T.T B =
      selectivityRatio x y (C.kB * T.T) * thermalRatio A B (scale C T.T) := by
  rw [rateRatio_split C T.T_pos, selectivityRatio_eq_exp x y (mul_pos C.kB_pos T.T_pos),
    hp, neg_sub, he]
  have h : (gapEnergy C A B).value / (C.kB * T.T) = scale C T.T * gap A B := by
    change C.planck * gap A B / _ = C.planck / _ * gap A B
    ring
  rw [h, mul_right_comm]

end
end FormalChem.Kinetics.KineticIsotopeEffect
