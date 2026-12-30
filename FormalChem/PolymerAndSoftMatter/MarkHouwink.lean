module

public import Chemlib.PolymerAndSoftMatter.RadiusOfGyration
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Mark–Houwink intrinsic viscosity of flexible linear chains

Rubinstein and Colby, *Polymer Physics* (2003), Ch. 9. In a fixed solvent and
molecular-weight window, the Flory–Fox relation converts a coil size law into
an intrinsic viscosity law. At the theta point the Gaussian radius of gyration
supplies the size law and its prefactor.

Scope note: With mass-fraction weights, the
number average occurs at exponent −1. The continuous extension at zero is
the mass-weighted geometric mean. For a polydisperse sample it lies strictly
between the number and weight averages. At exponent 1 every sample attains
the upper bound. Negative exponents here describe mathematical means.

## Physical Scope
- Quantities use the units and types declared by this module.
- Positivity and regularity hypotheses mark its admissible regime.
- Equations follow the stated coordinates and constitutive conventions.
- Results cover the finite or asymptotic regime in their hypotheses.
- Behavior outside those hypotheses is not inferred by these results.
-/

@[expose] public section

namespace FormalChem.PolymerAndSoftMatter.MarkHouwink

open Finset Filter Real
open scoped Topology
noncomputable section

/-- Mark–Houwink exponent associated with a size exponent. -/
def viscosityExponent (nu : ℝ) : ℝ := 3 * nu - 1

/-- Flory–Fox viscosity estimate. -/
def floryFox (phi radius mass : ℝ) : ℝ := phi * radius ^ 3 / mass

/-- Intrinsic viscosity as a power of molar mass. -/
def viscosity (K a mass : ℝ) : ℝ := K * mass ^ a

/-- Substitution of the size law into the hydrodynamic volume per unit mass. -/
theorem floryFox_scaling {mass refMass : ℝ} (hm : 0 < mass) (hr : 0 < refMass)
    (phi b nu : ℝ) :
    floryFox phi (b * (mass / refMass) ^ nu) mass =
      viscosity (phi * b ^ 3 / refMass ^ (3 * nu)) (viscosityExponent nu) mass := by
  have cube : ((mass / refMass) ^ nu) ^ 3 = (mass / refMass) ^ (3 * nu) := by
    simpa [mul_comm] using (Real.rpow_mul_natCast (div_nonneg hm.le hr.le) nu 3).symm
  rw [floryFox, mul_pow, cube, Real.div_rpow hm.le hr.le, viscosity, viscosityExponent,
    Real.rpow_sub_one hm.ne']
  ring

/-- Theta-solvent viscosity exponent. -/
theorem theta_exponent : viscosityExponent (1 / 2) = 1 / 2 := by norm_num [viscosityExponent]

/-- In the Gaussian contour model the size prefactor is the bond length divided by √6. -/
theorem gaussian_theta_viscosity {mass refMass b : ℝ} (hm : 0 < mass)
    (hr : 0 < refMass) (hb : 0 ≤ b) (phi : ℝ) :
    floryFox phi (Chemlib.PolymerAndSoftMatter.RadiusOfGyration.gaussianRadius
      (mass / refMass) b) mass =
      viscosity (phi * (b / √6) ^ 3 / refMass ^ (3 * (1 / 2 : ℝ))) (1 / 2) mass := by
  have hN := div_pos hm hr
  have size := (div_eq_iff (Real.sqrt_pos.2 hN).ne').mp
    (Chemlib.PolymerAndSoftMatter.RadiusOfGyration.gaussianRadius_div_sqrt hN hb)
  rw [size, Real.sqrt_eq_rpow (mass / refMass), floryFox_scaling hm hr, theta_exponent]

/-- Good-solvent viscosity exponent. -/
theorem good_solvent_exponent : viscosityExponent (3 / 5) = 4 / 5 := by
  norm_num [viscosityExponent]

/-- Correspondence between size and viscosity exponent ranges. -/
theorem exponent_range_iff (nu : ℝ) :
    viscosityExponent nu ∈ Set.Icc (1 / 2) (4 / 5) ↔ nu ∈ Set.Icc (1 / 2) (3 / 5) := by
  simp only [Set.mem_Icc, viscosityExponent]
  constructor <;> rintro ⟨_, _⟩ <;> constructor <;> linarith

/-- The viscosity exponent increases with the size exponent. -/
theorem exponent_strictMono : StrictMono viscosityExponent := by
  intro x y h
  dsimp [viscosityExponent]
  linarith

/-- Viscosity increases with positive mass. -/
theorem viscosity_strictMonoOn {K a : ℝ} (hK : 0 < K) (ha : 0 < a) :
    StrictMonoOn (viscosity K a) (Set.Ioi 0) := by
  intro x hx y _ hxy
  exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow (le_of_lt hx) hxy ha) hK

/-- Logarithmic form of the viscosity power law. -/
theorem log_viscosity {K mass : ℝ} (hK : 0 < K) (hm : 0 < mass) (a : ℝ) :
    log (viscosity K a mass) = log K + a * log mass := by
  rw [viscosity, Real.log_mul hK.ne' (Real.rpow_pos_of_pos hm a).ne', Real.log_rpow hm]

/-- Only occupied mass classes are indexed. Counts may be relative abundances. -/
structure Sample (ι : Type*) where
  /-- Multiplicity of each species. -/
  count : ι → ℝ
  /-- Molar mass of each species. -/
  mass : ι → ℝ
  /-- Each species is present. -/
  count_pos : ∀ i, 0 < count i
  /-- Every molar mass is positive. -/
  mass_pos : ∀ i, 0 < mass i

namespace Sample

variable {ι : Type*} [Fintype ι] [Nonempty ι] (s : Sample ι)

/-- Total mass of the sample. -/
def totalMass := ∑ i, s.count i * s.mass i

/-- Mass fraction of a component. -/
def weight (i : ι) := s.count i * s.mass i / s.totalMass

private theorem total_pos : 0 < s.totalMass :=
  sum_pos (fun i _ => mul_pos (s.count_pos i) (s.mass_pos i)) univ_nonempty

private theorem weight_pos (i : ι) : 0 < s.weight i :=
  div_pos (mul_pos (s.count_pos i) (s.mass_pos i)) s.total_pos

/-- Component mass fractions sum to one. -/
theorem sum_weight : ∑ i, s.weight i = 1 := by
  simp only [weight, ← sum_div]
  exact div_self s.total_pos.ne'

/-- Number-average molar mass. -/
def numberAverage := s.totalMass / ∑ i, s.count i

/-- Weight-average molar mass. -/
def weightAverage := ∑ i, s.weight i * s.mass i

/-- Mass-weighted power moment. -/
def moment (a : ℝ) := ∑ i, s.weight i * s.mass i ^ a

private theorem moment_pos (a : ℝ) : 0 < s.moment a :=
  sum_pos (fun i _ => mul_pos (s.weight_pos i) (Real.rpow_pos_of_pos (s.mass_pos i) a))
    univ_nonempty

/-- Mass-weighted geometric mean. -/
def geometricMean := exp (∑ i, s.weight i * log (s.mass i))

/-- Power mean with its removable singularity at zero filled by continuity. -/
def viscosityAverage (a : ℝ) :=
  if a = 0 then s.geometricMean else s.moment a ^ a⁻¹

/-- All populated species have the same molar mass. -/
def Monodisperse : Prop := ∀ i j, s.mass i = s.mass j

private theorem average_pos (a : ℝ) : 0 < s.viscosityAverage a := by
  unfold viscosityAverage
  split
  · exact exp_pos _
  · exact Real.rpow_pos_of_pos (s.moment_pos _) _

private theorem average_pow {a : ℝ} (ha : a ≠ 0) : s.viscosityAverage a ^ a = s.moment a := by
  simp [viscosityAverage, ha, Real.rpow_inv_rpow (s.moment_pos _).le ha]

/-- The mass-fraction mixture law determines a unique positive effective mass
when both the prefactor and the exponent are nonzero. -/
theorem mixture_eq_iff {K a m : ℝ} (hK : K ≠ 0) (ha : a ≠ 0) (hm : 0 < m) :
    (∑ i, s.weight i * viscosity K a (s.mass i)) = viscosity K a m ↔
      m = s.viscosityAverage a := by
  have mix : (∑ i, s.weight i * viscosity K a (s.mass i)) = K * s.moment a := by
    simp only [viscosity, moment, mul_sum]
    exact sum_congr rfl fun i _ => by ring
  rw [mix, viscosity, mul_right_inj' hK, ← s.average_pow ha,
    Real.rpow_left_inj (s.average_pos a).le hm.le ha, eq_comm]

omit [Nonempty ι] in
/-- Counts give a moment of order 1+a divided by total mass. -/
theorem moment_from_counts (a : ℝ) :
    s.moment a = (∑ i, s.count i * s.mass i ^ (1 + a)) / s.totalMass := by
  rw [moment, sum_div]
  apply sum_congr rfl
  intro i _
  rw [weight, Real.rpow_add (s.mass_pos i), Real.rpow_one]
  ring

omit [Nonempty ι] in
/-- Exponent one gives the weight average. -/
theorem average_one : s.viscosityAverage 1 = s.weightAverage := by
  simp [viscosityAverage, weightAverage, moment]

omit [Nonempty ι] in
/-- Exponent minus one gives the number average. -/
theorem average_neg_one : s.viscosityAverage (-1) = s.numberAverage := by
  simp [viscosityAverage, s.moment_from_counts, Real.rpow_neg_one, numberAverage]

omit [Nonempty ι] in
/-- Exponent zero gives the geometric mean. -/
theorem average_zero : s.viscosityAverage 0 = s.geometricMean := by simp [viscosityAverage]

/-- Differentiating log of the normalized moment gives the two-sided limit of
the original, unextended power-mean formula. -/
theorem tendsto_average_zero :
    Tendsto (fun a : ℝ => s.moment a ^ a⁻¹) (𝓝[≠] 0) (𝓝 s.geometricMean) := by
  have h0 : s.moment 0 = 1 := by simpa [moment] using s.sum_weight
  have deriv : HasDerivAt s.moment (∑ i, s.weight i * log (s.mass i)) 0 := by
    apply HasDerivAt.fun_sum
    intro i _
    simpa using (((hasDerivAt_id (0 : ℝ)).const_rpow (s.mass_pos i)).const_mul (s.weight i))
  have hd := deriv.log (h0.trans_ne one_ne_zero)
  rw [h0, div_one] at hd
  simpa [slope_def_field, h0, geometricMean, Real.rpow_def_of_pos (s.moment_pos _),
    div_eq_mul_inv, Function.comp_def] using (Real.continuous_exp.tendsto _).comp hd.tendsto_slope

/-- For a single occupied mass value every order recovers that mass. -/
theorem average_of_monodisperse (h : s.Monodisperse) (i : ι) (a : ℝ) :
    s.viscosityAverage a = s.mass i := by
  have avg (f : ℝ → ℝ) : (∑ j, s.weight j * f (s.mass j)) = f (s.mass i) := by
    calc
      _ = ∑ j, s.weight j * f (s.mass i) := sum_congr rfl fun j _ => by rw [h j i]
      _ = _ := by rw [← sum_mul, s.sum_weight, one_mul]
  by_cases ha : a = 0
  · subst a
    rw [s.average_zero, geometricMean, avg log, exp_log (s.mass_pos i)]
  · simp only [viscosityAverage, ha, ↓reduceIte]
    rw [moment, avg (fun x => x ^ a),
      Real.rpow_rpow_inv (s.mass_pos i).le ha]

/-- Strict log-Jensen for the transformed masses, for either sign of the order. -/
private theorem geometric_pow_lt {a : ℝ} (ha : a ≠ 0) (h : ¬ s.Monodisperse) :
    s.geometricMean ^ a < s.moment a := by
  obtain ⟨i, j, hij⟩ : ∃ i j, s.mass i ≠ s.mass j := by simpa [Monodisperse] using h
  have jensen := strictConcaveOn_log_Ioi.lt_map_sum (w := s.weight)
    (p := fun i => s.mass i ^ a) (fun i _ => s.weight_pos i) s.sum_weight
    (fun i _ => Real.rpow_pos_of_pos (s.mass_pos i) a)
    ⟨i, mem_univ _, j, mem_univ _, fun he =>
      hij ((Real.rpow_left_inj (s.mass_pos i).le (s.mass_pos j).le ha).mp he)⟩
  apply (Real.log_lt_log_iff (Real.rpow_pos_of_pos (exp_pos _) a) (s.moment_pos a)).mp
  rw [Real.log_rpow (exp_pos _), Real.log_exp, mul_sum]
  simpa only [smul_eq_mul, Real.log_rpow (s.mass_pos _), moment, mul_left_comm] using jensen

/-- Strict power Jensen comparing a moment of order u with one of order u*r. -/
private theorem moment_pow_lt {u r : ℝ} (hu : u ≠ 0) (hr : 1 < r) (h : ¬ s.Monodisperse) :
    s.moment u ^ r < s.moment (u * r) := by
  obtain ⟨i, j, hij⟩ : ∃ i j, s.mass i ≠ s.mass j := by simpa [Monodisperse] using h
  have jensen := (strictConvexOn_rpow hr).map_sum_lt (w := s.weight)
    (p := fun i => s.mass i ^ u) (fun i _ => s.weight_pos i) s.sum_weight
    (fun i _ => (Real.rpow_pos_of_pos (s.mass_pos i) u).le)
    ⟨i, mem_univ _, j, mem_univ _, fun he =>
      hij ((Real.rpow_left_inj (s.mass_pos i).le (s.mass_pos j).le hu).mp he)⟩
  simpa only [moment, smul_eq_mul, Real.rpow_mul (s.mass_pos _).le] using jensen

private theorem average_pow_lt {u v : ℝ} (hu : u ≠ 0) (hv : v ≠ 0) (hr : 1 < v / u)
    (h : ¬ s.Monodisperse) : s.viscosityAverage u ^ v < s.viscosityAverage v ^ v := by
  have huv : u * (v / u) = v := by field_simp
  calc
    _ = (s.viscosityAverage u ^ u) ^ (v / u) := by
      rw [← Real.rpow_mul (s.average_pos u).le, huv]
    _ < s.moment (u * (v / u)) := by rw [s.average_pow hu]; exact s.moment_pow_lt hu hr h
    _ = _ := by rw [huv, s.average_pow hv]

/-- All real orders, including the geometric mean at zero. -/
theorem strictMono_average (h : ¬ s.Monodisperse) : StrictMono s.viscosityAverage := by
  have neg {x : ℝ} (hx : x < 0) : s.viscosityAverage x < s.viscosityAverage 0 := by
    apply (Real.rpow_lt_rpow_iff_of_neg (s.average_pos 0) (s.average_pos x) hx).mp
    rw [s.average_zero, s.average_pow hx.ne]
    exact s.geometric_pow_lt hx.ne h
  have pos {y : ℝ} (hy : 0 < y) : s.viscosityAverage 0 < s.viscosityAverage y := by
    apply (Real.rpow_lt_rpow_iff (s.average_pos 0).le (s.average_pos y).le hy).mp
    rw [s.average_zero, s.average_pow hy.ne']
    exact s.geometric_pow_lt hy.ne' h
  intro x y hxy
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rcases lt_trichotomy y 0 with hy | rfl | hy
    · exact (Real.rpow_lt_rpow_iff_of_neg (s.average_pos y) (s.average_pos x) hx).mp
        (s.average_pow_lt hy.ne hx.ne ((lt_div_iff_of_neg hy).2 (by linarith)) h)
    · exact neg hx
    · exact (neg hx).trans (pos hy)
  · exact pos hxy
  · exact (Real.rpow_lt_rpow_iff (s.average_pos x).le (s.average_pos y).le
      (hx.trans hxy)).mp (s.average_pow_lt hx.ne' (hx.trans hxy).ne'
        ((lt_div_iff₀ hx).2 (by linarith)) h)

/-- The viscosity average is nondecreasing in its exponent. -/
theorem monotone_average : Monotone s.viscosityAverage := by
  by_cases h : s.Monodisperse
  · intro x y _
    obtain ⟨i⟩ := ‹Nonempty ι›
    rw [s.average_of_monodisperse h i, s.average_of_monodisperse h i]
  · exact (s.strictMono_average h).monotone

/-- Equality between distinct orders detects monodispersity. -/
theorem average_eq_iff_monodisperse {x y : ℝ} (hxy : x < y) :
    s.viscosityAverage x = s.viscosityAverage y ↔ s.Monodisperse := by
  constructor
  · intro he
    by_contra h
    exact (s.strictMono_average h hxy).ne he
  · intro h
    obtain ⟨i⟩ := ‹Nonempty ι›
    rw [s.average_of_monodisperse h i, s.average_of_monodisperse h i]

/-- Ordering of number, geometric, viscosity and weight averages. -/
theorem average_hierarchy {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) :
    s.numberAverage ≤ s.geometricMean ∧ s.geometricMean ≤ s.viscosityAverage a ∧
      s.viscosityAverage a ≤ s.weightAverage := by
  rw [← s.average_neg_one, ← s.average_zero, ← s.average_one]
  exact ⟨s.monotone_average (by norm_num), s.monotone_average ha.le, s.monotone_average ha1⟩

/-- The upper endpoint is attained by every distribution at a = 1. -/
theorem endpoint_equalities {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) :
    (s.numberAverage = s.viscosityAverage a ↔ s.Monodisperse) ∧
    (s.viscosityAverage a = s.weightAverage ↔ a = 1 ∨ s.Monodisperse) := by
  rw [← s.average_neg_one, ← s.average_one]
  refine ⟨s.average_eq_iff_monodisperse (by linarith), ?_⟩
  rcases ha1.eq_or_lt with rfl | hlt
  · simp
  · simp [hlt.ne, s.average_eq_iff_monodisperse hlt]

end Sample

/-- Four chains of mass 1 and one of mass 4 contribute equal total masses. -/
def binarySample : Sample Bool where
  count i := if i then 1 else 4
  mass i := if i then 4 else 1
  count_pos i := by cases i <;> norm_num
  mass_pos i := by cases i <;> norm_num

/-- The geometric mean is exactly 2 for this mixture, strictly between 8/5 and 5/2. -/
theorem binary_counterexample :
    binarySample.numberAverage = 8 / 5 ∧ binarySample.geometricMean = 2 ∧
    binarySample.weightAverage = 5 / 2 ∧
    binarySample.numberAverage < binarySample.geometricMean ∧
    binarySample.geometricMean < binarySample.weightAverage := by
  have hg : binarySample.geometricMean = 2 := by
    have hlog : log 4 = 2 * log 2 := by
      convert Real.log_pow (2 : ℝ) 2 using 1
      norm_num
    norm_num [Sample.geometricMean, Sample.weight, Sample.totalMass, Fintype.sum_bool,
      binarySample, hlog]
    convert Real.exp_log (show (0 : ℝ) < 2 by norm_num) using 2
    ring
  rw [hg]
  norm_num [Sample.numberAverage, Sample.weightAverage, Sample.weight, Sample.totalMass,
    Fintype.sum_bool, binarySample]

/-- The right-hand limit of the defining formula exceeds the number average. -/
theorem binary_right_limit :
    ∃ L, Tendsto (fun a : ℝ => binarySample.moment a ^ a⁻¹) (𝓝[>] 0) (𝓝 L) ∧
      binarySample.numberAverage < L ∧ L < binarySample.weightAverage :=
  ⟨_, binarySample.tendsto_average_zero.mono_left (nhdsGT_le_nhdsNE 0),
    binary_counterexample.2.2.2⟩

end
end FormalChem.PolymerAndSoftMatter.MarkHouwink
