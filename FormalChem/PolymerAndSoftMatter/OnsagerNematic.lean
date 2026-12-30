module

public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import FormalChem.PolymerAndSoftMatter.MaierSaupeNematic
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Onsager theory of the isotropic-nematic transition

Hard rods of length `L > 0` and diameter `D > 0` interact only through their
excluded volume `v_excl(γ) = 2 L² D |sin γ|`, where `γ` is the angle between two
rods. In the second-virial (Onsager) approximation the excess free energy per
rod, relative to the isotropic state and in units of `k_B T`, is

  `Δf[f] = σ[f] + c · ρ_excl[f]`,

with `σ[f] ≥ 0` the orientational entropy loss (`= 0` iff isotropic, Gibbs/Jensen),
`c = (π/4) L² D ρ = B₂ ρ` the dimensionless concentration, and the packing term
carried by the second virial of the excluded volume.

The isotropic average of `|sin γ|`, weighted by the `(1/2) sin γ` angle density,
is `π/4`, so `B₂ = (π/4) L² D`. Expanding `|sin γ|` in Legendre polynomials of
`cos γ`, the `P₂` coefficient is `-5π/32`; together with `∫₋₁¹ P₂² = 2/5` this
fixes the isotropic spinodal at `c* = 4`.

Everything is worked out inside the single-mode `P₂` trial family
`f ∝ 1 + λ P₂(cos θ)`, reusing the Maier-Saupe half-axis measure and moments
(`∫ P₂ = 0`, `∫ P₂² = 1/5`, `∫ P₂³ = 2/35` on `(0,1]`). The orientational entropy
reduces to `σ(λ) = ∫ (1 + λ P₂) log(1 + λ P₂)`, with Landau expansion
`σ(λ) = λ²/10 − λ³/105 + o(λ³)`. The nonzero cubic invariant `∫₋₁¹ P₂³ = 4/35 > 0`
(twice the Maier-Saupe `2/35`) makes the cubic coefficient nonzero, forcing the
transition to be first order: a nematic state with order parameter `S = λ/5 > 0`
lies strictly below the isotropic state already below the spinodal `c* = 4`, and a
coexistence amplitude with a strictly positive order-parameter jump exists.

## Scope

Single-mode `P₂` trial family only. The spinodal `c* = 4` is exact; the numerical
coexistence concentration and order-parameter jump are those of this trial family
over its full admissible amplitude interval. Higher
Legendre modes, higher virial corrections, polydispersity, attractions, biaxial and
twist-bend phases, and the full two-phase (density-partitioning) common tangent are
out of scope.

Reference: L. Onsager, *The effects of shape on the interaction of colloidal
particles*, Ann. N.Y. Acad. Sci. 51 (1949) 627-659.

## Physical Scope
- Quantities use the units and types declared by this module.
- Positivity and regularity hypotheses mark its admissible regime.
- Equations follow the stated coordinates and constitutive conventions.
- Results cover the finite or asymptotic regime in their hypotheses.
- Behavior outside those hypotheses is not inferred by these results.
-/

@[expose] public section

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped Topology
open FormalChem.PolymerAndSoftMatter.MaierSaupeNematic (p2 axisMeasure isotropic_moments)

namespace FormalChem.PolymerAndSoftMatter.OnsagerNematic

/-- Excluded volume of two hard rods of length `L`, diameter `D`, at relative
angle `γ`: `2 L² D |sin γ|`. -/
def excludedVolume (L D γ : ℝ) : ℝ := 2 * L ^ 2 * D * |Real.sin γ|

/-- Isotropic average of `|sin γ|` over the angle between two randomly oriented
rods, whose relative-angle density on `[0,π]` is `(1/2) sin γ`. -/
def isoSinAverage : ℝ := (1 / 2) * ∫ θ in (0:ℝ)..Real.pi, Real.sin θ ^ 2

/-- Isotropic second virial coefficient of the hard-rod fluid, `B₂ = (π/4) L² D`. -/
def secondVirial (L D : ℝ) : ℝ := Real.pi / 4 * L ^ 2 * D

/-- Dimensionless Onsager concentration `c = B₂ ρ`. -/
def concentration (L D ρ : ℝ) : ℝ := secondVirial L D * ρ

/-! ### Isotropic average and the second virial coefficient -/

/-- The isotropic mean relative sine is π divided by four. -/
theorem isoSinAverage_eq : isoSinAverage = Real.pi / 4 := by
  unfold isoSinAverage
  rw [integral_sin_sq]
  simp [Real.sin_pi, Real.cos_pi, Real.sin_zero, Real.cos_zero]
  ring

/-- The excluded-volume second virial coefficient and the dimensionless
concentration. `B₂ = (1/2)⟨v_excl⟩_iso = (π/4) L² D` and `c = B₂ ρ`. -/
theorem onsager_second_virial (L D ρ : ℝ) :
    isoSinAverage = Real.pi / 4 ∧
    secondVirial L D = (1 / 2) * (2 * L ^ 2 * D) * isoSinAverage ∧
    secondVirial L D = Real.pi / 4 * L ^ 2 * D ∧
    concentration L D ρ = secondVirial L D * ρ := by
  refine ⟨isoSinAverage_eq, ?_, rfl, rfl⟩
  rw [isoSinAverage_eq]; unfold secondVirial; ring

/-! ### Legendre `P₂` projection of the excluded-volume kernel -/

/-- The second Legendre coefficient of the excluded-volume kernel `|sin γ|`,
`a₂ = (5/2) ∫₋₁¹ √(1-x²) P₂(x) dx = (5/2) ∫₀^π sin²γ P₂(cos γ) dγ = -5π/32`.
Written in the angle variable `γ` (where `x = cos γ`, `√(1-x²) = sin γ`), this is
the `P₂` channel of the double orientational average that drives the nematic
instability. -/
theorem kernel_P2_coefficient :
    (5 / 2) * ∫ γ in (0:ℝ)..Real.pi, Real.sin γ ^ 2 * p2 (Real.cos γ) = -(5 * Real.pi / 32) := by
  have hcongr : ∀ γ : ℝ, Real.sin γ ^ 2 * p2 (Real.cos γ)
      = (3 / 2) * (Real.sin γ ^ 2 * Real.cos γ ^ 2) - (1 / 2) * Real.sin γ ^ 2 := by
    intro γ; unfold p2; ring
  have h1 : IntervalIntegrable (fun γ : ℝ => (3 / 2) * (Real.sin γ ^ 2 * Real.cos γ ^ 2))
      volume 0 Real.pi := by apply Continuous.intervalIntegrable; fun_prop
  have h2 : IntervalIntegrable (fun γ : ℝ => (1 / 2) * Real.sin γ ^ 2) volume 0 Real.pi := by
    apply Continuous.intervalIntegrable; fun_prop
  have hs4 : Real.sin (4 * Real.pi) = 0 := by
    rw [show (4 : ℝ) * Real.pi = ((4 : ℕ) : ℝ) * Real.pi by norm_num]
    exact Real.sin_nat_mul_pi 4
  rw [intervalIntegral.integral_congr (fun x _ => hcongr x),
    intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_sin_sq_mul_cos_sq, integral_sin_sq]
  simp only [Real.sin_zero, Real.cos_zero, Real.sin_pi, Real.cos_pi, mul_zero, mul_one, hs4]
  ring

/-! ### Cubic `P₂` invariant, reused from Maier-Saupe -/

/-- The cubic `P₂` orientational invariant on `[-1,1]` is `∫₋₁¹ P₂(x)³ dx = 4/35`,
obtained from the Maier-Saupe half-axis moment `∫₍₀,₁₎ P₂³ = 2/35` by evenness of
`P₂`. Its positivity is what forces the Onsager transition to be first order. -/
theorem cubic_invariant : ∫ x in (-1:ℝ)..1, (p2 x) ^ 3 = 4 / 35 := by
  have heven : ∀ x : ℝ, (p2 (-x)) ^ 3 = (p2 x) ^ 3 := by intro x; unfold p2; ring
  have hcont : Continuous fun x : ℝ => (p2 x) ^ 3 := by unfold p2; fun_prop
  have hhalf : ∫ x in (0:ℝ)..1, (p2 x) ^ 3 = 2 / 35 := by
    rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
    simpa [axisMeasure] using isotropic_moments.2.2
  have hneg : ∫ x in (-1:ℝ)..0, (p2 x) ^ 3 = ∫ x in (0:ℝ)..1, (p2 x) ^ 3 := by
    have h := intervalIntegral.integral_comp_neg (a := (0:ℝ)) (b :=
      (1:ℝ)) (f := fun x => (p2 x) ^ 3)
    rw [neg_zero] at h
    rw [← h]
    exact intervalIntegral.integral_congr (fun x _ => heven x)
  rw [← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (-1) 0) (hcont.intervalIntegrable 0 1), hneg, hhalf]
  norm_num

/-- Positivity of the cubic invariant: `∫₋₁¹ P₂³ = 4/35 > 0`. -/
theorem cubic_invariant_pos : 0 < ∫ x in (-1:ℝ)..1, (p2 x) ^ 3 := by
  rw [cubic_invariant]; norm_num

/-! ### The orientational entropy functional -/

private lemma axis_int {f : ℝ → ℝ} (hf : Continuous f) : Integrable f axisMeasure :=
  (hf.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self

private lemma p2_range {u : ℝ} (hu : u ∈ Ioc (0 : ℝ) 1) : -1 / 2 ≤ p2 u ∧ p2 u ≤ 1 := by
  obtain ⟨hl, hr⟩ := hu
  unfold p2
  refine ⟨by nlinarith [sq_nonneg u], ?_⟩
  nlinarith [mul_nonneg (sub_nonneg.mpr hr) (by linarith : (0:ℝ) ≤ 1 + u)]

private lemma g_pos {lam u : ℝ} (hlam : lam ∈ Ioo (-1 : ℝ) 2) (hu : u ∈ Ioc (0 : ℝ) 1) :
    0 < 1 + lam * p2 u := by
  obtain ⟨hr1, hr2⟩ := p2_range hu
  obtain ⟨hl1, hl2⟩ := hlam
  rcases le_total 0 lam with h | h
  · nlinarith [mul_nonneg h (by linarith : (0:ℝ) ≤ p2 u + 1/2)]
  · nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ -lam) (by linarith : (0:ℝ) ≤ 1 - p2 u)]

/-- Orientational entropy loss per rod in the `P₂` trial family `f ∝ 1 + λ P₂(cos θ)`,
relative to the isotropic state and in units of `k_B T`:
`σ(λ) = ∫₍₀,₁₎ (1 + λ P₂) log(1 + λ P₂)`, on the Maier-Saupe half-axis measure. -/
def entropy (lam : ℝ) : ℝ :=
  ∫ u, (1 + lam * p2 u) * Real.log (1 + lam * p2 u) ∂axisMeasure

/-- Onsager excess free energy per rod relative to isotropic, in the `P₂` trial
family, as a function of the trial amplitude `lam` and dimensionless concentration
`c`. The excluded-volume packing term is `-(c/40) λ²` (the `P₂` channel of the
second virial, see `packing_from_kernel`). -/
def excess (c lam : ℝ) : ℝ := entropy lam - c / 40 * lam ^ 2

private lemma entropy_integrand_cont (lam : ℝ) :
    Continuous fun u => (1 + lam * p2 u) * Real.log (1 + lam * p2 u) :=
  Real.continuous_mul_log.comp (by unfold p2; fun_prop)

private lemma integral_lam_p2 (lam : ℝ) : ∫ u, lam * p2 u ∂axisMeasure = 0 := by
  rw [integral_const_mul, isotropic_moments.1, mul_zero]

/-- Entropy at the isotropic reference state. -/
theorem entropy_zero : entropy 0 = 0 := by
  unfold entropy; simp

/-- Gibbs/Jensen inequality: the orientational entropy loss is nonnegative for every
admissible amplitude `λ ∈ (-1, 2)` (where the trial density stays positive). -/
theorem entropy_nonneg {lam : ℝ} (hlam : lam ∈ Ioo (-1 : ℝ) 2) : 0 ≤ entropy lam := by
  have hge : ∀ᵐ u ∂axisMeasure,
      lam * p2 u ≤ (1 + lam * p2 u) * Real.log (1 + lam * p2 u) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    have := Real.self_sub_one_le_mul_log (g_pos hlam hu).le
    linarith
  have hint1 : Integrable (fun u => lam * p2 u) axisMeasure := axis_int (by unfold p2; fun_prop)
  have hint2 : Integrable (fun u => (1 + lam * p2 u) * Real.log (1 + lam * p2 u)) axisMeasure :=
    axis_int (entropy_integrand_cont lam)
  calc (0:ℝ) = ∫ u, lam * p2 u ∂axisMeasure := (integral_lam_p2 lam).symm
    _ ≤ _ := integral_mono_ae hint1 hint2 hge

/-- Strict Gibbs inequality: the entropy loss is strictly positive for every nonzero
admissible amplitude, so `σ[f] = 0` exactly at the isotropic state. -/
theorem entropy_pos {lam : ℝ} (hlam : lam ∈ Ioo (-1 : ℝ) 2) (hne : lam ≠ 0) : 0 < entropy lam := by
  have hint1 : Integrable (fun u => lam * p2 u) axisMeasure := axis_int (by unfold p2; fun_prop)
  have hint2 : Integrable (fun u => (1 + lam * p2 u) * Real.log (1 + lam * p2 u)) axisMeasure :=
    axis_int (entropy_integrand_cont lam)
  have hd : entropy lam
      = ∫ u, ((1 + lam * p2 u) * Real.log (1 + lam * p2 u) - lam * p2 u) ∂axisMeasure := by
    unfold entropy
    rw [integral_sub hint2 hint1, integral_lam_p2, sub_zero]
  rw [hd]
  have hnn : 0 ≤ᵐ[axisMeasure]
      fun u => (1 + lam * p2 u) * Real.log (1 + lam * p2 u) - lam * p2 u := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    have := Real.self_sub_one_le_mul_log (g_pos hlam hu).le
    simp only [Pi.zero_apply]; linarith
  have hintd : Integrable
      (fun u => (1 + lam * p2 u) * Real.log (1 + lam * p2 u) - lam * p2 u) axisMeasure :=
    hint2.sub hint1
  refine (setIntegral_pos_iff_support_of_nonneg_ae (s := Ioc 0 1) (μ := volume) hnn hintd).mpr ?_
  have hsub : Ioc (0:ℝ) (1/2) ⊆
      Function.support (fun u => (1 + lam * p2 u) * Real.log (1 + lam * p2 u) - lam * p2 u)
        ∩ Ioc 0 1 := by
    intro u hu
    obtain ⟨hu0, hu1⟩ := hu
    have huIoc : u ∈ Ioc (0:ℝ) 1 := ⟨hu0, by linarith⟩
    refine ⟨?_, huIoc⟩
    have hp2neg : p2 u < 0 := by
      unfold p2
      nlinarith [mul_nonneg hu0.le (by linarith : (0:ℝ) ≤ 1/2 - u)]
    have hgne : 1 + lam * p2 u ≠ 1 := by
      intro h
      have : lam * p2 u = 0 := by linarith
      rcases mul_eq_zero.mp this with h' | h'
      · exact hne h'
      · exact absurd h' (ne_of_lt hp2neg)
    have hpos := Real.self_sub_one_lt_mul_log (g_pos hlam huIoc).le hgne
    rw [Function.mem_support]
    exact ne_of_gt (by linarith)
  have hle := measure_mono (μ := volume) hsub
  have hvol : (0:ENNReal) < volume (Ioc (0:ℝ) (1/2)) := by
    rw [Real.volume_Ioc, ENNReal.ofReal_pos]; norm_num
  exact lt_of_lt_of_le hvol hle

/-- The entropy loss vanishes exactly at the isotropic state. -/
theorem entropy_eq_zero_iff {lam : ℝ} (hlam : lam ∈ Ioo (-1 : ℝ) 2) :
    entropy lam = 0 ↔ lam = 0 := by
  constructor
  · intro h
    by_contra hne
    exact absurd h (ne_of_gt (entropy_pos hlam hne))
  · rintro rfl; exact entropy_zero

/-! ### Landau expansion of the entropy -/

/-- Fourth-order control on the cubic Taylor remainder of `(1+y) log(1+y)`, obtained
from the Mathlib Taylor bound for `log`. For `|y| ≤ 1/2`,
`|(1+y) log(1+y) − (y + y²/2 − y³/6)| ≤ (10/3) y⁴`. -/
private lemma rem_bound {y : ℝ} (hy : |y| ≤ 1 / 2) :
    |(1 + y) * Real.log (1 + y) - (y + y ^ 2 / 2 - y ^ 3 / 6)| ≤ (10 / 3) * y ^ 4 := by
  have hy1 : |(-y)| < 1 := by rw [abs_neg]; linarith
  have hlog := Real.abs_log_sub_add_sum_range_le hy1 3
  have hsum : (∑ i ∈ Finset.range 3, (-y) ^ (i + 1) / ((i : ℝ) + 1))
      = -y + y ^ 2 / 2 - y ^ 3 / 3 := by
    simp [Finset.sum_range_succ]; ring
  rw [hsum, sub_neg_eq_add, abs_neg] at hlog
  have hyy : |y| ^ (3 + 1) = y ^ 4 := by
    have h4 : |y| ^ 4 = y ^ 4 := by rw [← abs_pow]; exact abs_of_nonneg (by positivity)
    exact h4
  have h1y : (0:ℝ) < 1 - |y| := by linarith
  have hr : |Real.log (1 + y) - (y - y ^ 2 / 2 + y ^ 3 / 3)| ≤ 2 * y ^ 4 := by
    have e : Real.log (1 + y) - (y - y ^ 2 / 2 + y ^ 3 / 3)
        = (-y + y ^ 2 / 2 - y ^ 3 / 3) + Real.log (1 + y) := by ring
    rw [e]
    refine hlog.trans ?_
    rw [hyy, div_le_iff₀ h1y]
    nlinarith [mul_nonneg (show (0:ℝ) ≤ y ^ 4 by positivity)
      (show (0:ℝ) ≤ 1 - 2 * |y| by linarith)]
  set r := Real.log (1 + y) - (y - y ^ 2 / 2 + y ^ 3 / 3) with hrdef
  have key : (1 + y) * Real.log (1 + y) - (y + y ^ 2 / 2 - y ^ 3 / 6) =
    y ^ 4 / 3 + (1 + y) * r := by
    rw [hrdef]; ring
  have h1pos : |1 + y| ≤ 3 / 2 := by
    rw [abs_le]; constructor <;> [linarith [neg_le_of_abs_le hy]; linarith [le_of_abs_le hy]]
  rw [key]
  calc |y ^ 4 / 3 + (1 + y) * r| ≤ |y ^ 4 / 3| + |(1 + y) * r| := abs_add_le _ _
    _ ≤ y ^ 4 / 3 + 3 / 2 * (2 * y ^ 4) :=
        add_le_add (le_of_eq (abs_of_nonneg (by positivity)))
          (by rw [abs_mul]; exact mul_le_mul h1pos hr (abs_nonneg r) (by norm_num))
    _ = (10 / 3) * y ^ 4 := by ring

private lemma p2_abs_le {u : ℝ} (hu : u ∈ Ioc (0 : ℝ) 1) : |p2 u| ≤ 1 := by
  obtain ⟨h1, h2⟩ := p2_range hu
  rw [abs_le]; constructor <;> linarith

private lemma entropy_poly_rem (lam : ℝ) :
    entropy lam = (lam ^ 2 / 10 - lam ^ 3 / 105)
      + ∫ u, ((1 + lam * p2 u) * Real.log (1 + lam * p2 u)
          - (lam * p2 u + (lam * p2 u) ^ 2 / 2 - (lam * p2 u) ^ 3 / 6)) ∂axisMeasure := by
  have i1 : Integrable (fun u => lam * p2 u) axisMeasure := axis_int (by unfold p2; fun_prop)
  have i2 : Integrable (fun u => lam ^ 2 / 2 * (p2 u) ^ 2) axisMeasure :=
    axis_int (by unfold p2; fun_prop)
  have i3 : Integrable (fun u => lam ^ 3 / 6 * (p2 u) ^ 3) axisMeasure :=
    axis_int (by unfold p2; fun_prop)
  have hpoly_int : Integrable
      (fun u => lam * p2 u + (lam * p2 u) ^ 2 / 2 - (lam * p2 u) ^ 3 / 6) axisMeasure :=
    axis_int (by unfold p2; fun_prop)
  have hent_int : Integrable (fun u => (1 + lam * p2 u) * Real.log (1 + lam * p2 u)) axisMeasure :=
    axis_int (entropy_integrand_cont lam)
  have hrem_int : Integrable (fun u => (1 + lam * p2 u) * Real.log (1 + lam * p2 u)
      - (lam * p2 u + (lam * p2 u) ^ 2 / 2 - (lam * p2 u) ^ 3 / 6)) axisMeasure :=
    hent_int.sub hpoly_int
  have i12 : Integrable (fun u => lam * p2 u + lam ^ 2 / 2 * (p2 u) ^ 2) axisMeasure :=
    axis_int (by unfold p2; fun_prop)
  have hpoly : ∫ u, (lam * p2 u + (lam * p2 u) ^ 2 / 2 - (lam * p2 u) ^ 3 / 6) ∂axisMeasure
      = lam ^ 2 / 10 - lam ^ 3 / 105 := by
    have e : (fun u => lam * p2 u + (lam * p2 u) ^ 2 / 2 - (lam * p2 u) ^ 3 / 6)
        = (fun u => lam * p2 u + lam ^ 2 / 2 * (p2 u) ^ 2 - lam ^ 3 / 6 * (p2 u) ^ 3) := by
      funext u; ring
    rw [e, integral_sub i12 i3, integral_add i1 i2, integral_const_mul,
      integral_const_mul, integral_const_mul, isotropic_moments.1, isotropic_moments.2.1,
      isotropic_moments.2.2]
    ring
  unfold entropy
  rw [show (fun u => (1 + lam * p2 u) * Real.log (1 + lam * p2 u))
      = (fun u => (lam * p2 u + (lam * p2 u) ^ 2 / 2 - (lam * p2 u) ^ 3 / 6)
          + ((1 + lam * p2 u) * Real.log (1 + lam * p2 u)
            - (lam * p2 u + (lam * p2 u) ^ 2 / 2 - (lam * p2 u) ^ 3 / 6))) from by funext u; ring,
    integral_add hpoly_int hrem_int, hpoly]

/-- Fourth-order control on the entropy minus its quadratic+cubic Landau polynomial.
`|σ(λ) − (λ²/10 − λ³/105)| ≤ (10/3)(∫P₂⁴) λ⁴` for `|λ| ≤ 1/2`. -/
private lemma landau_rem_bound {lam : ℝ} (hlam : |lam| ≤ 1 / 2) :
    |entropy lam - (lam ^ 2 / 10 - lam ^ 3 / 105)|
      ≤ (10 / 3) * (∫ u, (p2 u) ^ 4 ∂axisMeasure) * lam ^ 4 := by
  rw [entropy_poly_rem lam, add_sub_cancel_left]
  have hrem_int : Integrable (fun u => (1 + lam * p2 u) * Real.log (1 + lam * p2 u)
      - (lam * p2 u + (lam * p2 u) ^ 2 / 2 - (lam * p2 u) ^ 3 / 6)) axisMeasure :=
    (axis_int (entropy_integrand_cont lam)).sub (axis_int (by unfold p2; fun_prop))
  have hbound_int : Integrable (fun u => (10 / 3) * (lam * p2 u) ^ 4) axisMeasure :=
    axis_int (by unfold p2; fun_prop)
  have hae : ∀ᵐ u ∂axisMeasure,
      ‖(1 + lam * p2 u) * Real.log (1 + lam * p2 u)
        - (lam * p2 u + (lam * p2 u) ^ 2 / 2 - (lam * p2 u) ^ 3 / 6)‖
        ≤ (10 / 3) * (lam * p2 u) ^ 4 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    have hy : |lam * p2 u| ≤ 1/2 := by
      rw [abs_mul]
      calc |lam| * |p2 u| ≤ (1/2) * 1 :=
            mul_le_mul hlam (p2_abs_le hu) (abs_nonneg _) (by norm_num)
        _ = 1/2 := by norm_num
    simpa [Real.norm_eq_abs] using rem_bound hy
  calc |∫ u, ((1 + lam * p2 u) * Real.log (1 + lam * p2 u)
          - (lam * p2 u + (lam * p2 u) ^ 2 / 2 - (lam * p2 u) ^ 3 / 6)) ∂axisMeasure|
      = ‖∫ u, ((1 + lam * p2 u) * Real.log (1 + lam * p2 u)
          - (lam * p2 u + (lam * p2 u) ^ 2 / 2 - (lam * p2 u) ^ 3 / 6)) ∂axisMeasure‖ :=
        (Real.norm_eq_abs _).symm
    _ ≤ ∫ u, ‖(1 + lam * p2 u) * Real.log (1 + lam * p2 u)
          - (lam * p2 u + (lam * p2 u) ^ 2 / 2 - (lam * p2 u) ^ 3 / 6)‖ ∂axisMeasure :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ u, (10 / 3) * (lam * p2 u) ^ 4 ∂axisMeasure :=
        integral_mono_ae hrem_int.norm hbound_int hae
    _ = (10 / 3) * (∫ u, (p2 u) ^ 4 ∂axisMeasure) * lam ^ 4 := by
        rw [show (fun u => (10 / 3) * (lam * p2 u) ^ 4)
            = (fun u => (10 / 3 * lam ^ 4) * (p2 u) ^ 4) from by funext u; ring,
          integral_const_mul]
        ring

/-- Landau expansion of the orientational entropy: `σ(λ) = λ²/10 − λ³/105 + o(λ³)`. -/
theorem landau_entropy :
    (fun lam => entropy lam - (lam ^ 2 / 10 - lam ^ 3 / 105)) =o[𝓝 0] fun lam : ℝ => lam ^ 3 := by
  set C := (10 / 3) * (∫ u, (p2 u) ^ 4 ∂axisMeasure) with hC
  have hCnn : 0 ≤ C := by rw [hC]; positivity
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  have hr : 0 < c / (C + 1) := by positivity
  filter_upwards [Metric.ball_mem_nhds (0:ℝ) (by norm_num : (0:ℝ) < 1/2),
    Metric.ball_mem_nhds (0:ℝ) hr] with lam hb1 hb2
  have hl1 : |lam| ≤ 1/2 := by
    have := Metric.mem_ball.mp hb1; rw [Real.dist_eq, sub_zero] at this; linarith
  have hl2 : |lam| < c / (C + 1) := by
    have := Metric.mem_ball.mp hb2; rwa [Real.dist_eq, sub_zero] at this
  have hClam : C * |lam| ≤ c := by
    have h1 : C * |lam| ≤ C * (c / (C + 1)) := mul_le_mul_of_nonneg_left hl2.le hCnn
    have h2 : C * (c / (C + 1)) ≤ c := by
      rw [show C * (c / (C + 1)) = c * (C / (C + 1)) by ring]
      calc c * (C / (C + 1)) ≤ c * 1 :=
            mul_le_mul_of_nonneg_left ((div_le_one (by positivity)).mpr (by linarith)) hc.le
        _ = c := mul_one c
    linarith
  have hlam4 : lam ^ 4 = |lam| ^ 4 := by rw [← abs_pow, abs_of_nonneg (by positivity)]
  have hlam3 : ‖lam ^ 3‖ = |lam| ^ 3 := by rw [Real.norm_eq_abs, abs_pow]
  calc ‖entropy lam - (lam ^ 2 / 10 - lam ^ 3 / 105)‖
      = |entropy lam - (lam ^ 2 / 10 - lam ^ 3 / 105)| := Real.norm_eq_abs _
    _ ≤ C * lam ^ 4 := landau_rem_bound hl1
    _ = (C * |lam|) * |lam| ^ 3 := by rw [hlam4]; ring
    _ ≤ c * ‖lam ^ 3‖ := by
        rw [hlam3]; exact mul_le_mul_of_nonneg_right hClam (by positivity)

/-- Landau expansion of the Onsager excess free energy in the `P₂` trial family:
`Δf(λ) = (4−c)/40 · λ² − λ³/105 + o(λ³)`. The quadratic coefficient `(4−c)/40`
changes sign at the spinodal `c* = 4`; the nonzero cubic coefficient `−1/105`
(carried by the cubic invariant) makes the transition first order. -/
theorem landau_expansion (c : ℝ) :
    (fun lam => excess c lam - ((4 - c) / 40 * lam ^ 2 - lam ^ 3 / 105))
      =o[𝓝 0] fun lam : ℝ => lam ^ 3 := by
  have he : (fun lam => excess c lam - ((4 - c) / 40 * lam ^ 2 - lam ^ 3 / 105))
      = (fun lam => entropy lam - (lam ^ 2 / 10 - lam ^ 3 / 105)) := by
    funext lam; unfold excess; ring
  rw [he]; exact landau_entropy

/-- The excluded-volume packing coefficient `−c/40` of `λ²` comes exactly from the
Legendre `P₂` kernel coefficient `a₂ = −5π/32` through the double average
`(4c/π) a₂ S₂²` with order parameter `S₂ = λ/5` (`= (1/2)∫P₂² · λ`). -/
theorem packing_from_kernel (c lam : ℝ) :
    excess c lam = entropy lam + (4 * c / Real.pi) * (-(5 * Real.pi / 32)) * (lam / 5) ^ 2 := by
  unfold excess
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp
  ring

/-! ### Isotropic spinodal and instability -/

/-- The Landau quadratic coefficient `(4−c)/40` vanishes exactly at the dimensionless
spinodal concentration `c* = 4`. -/
theorem spinodal_coefficient_zero_iff (c : ℝ) : (4 - c) / 40 = 0 ↔ c = 4 := by
  rw [div_eq_zero_iff]
  constructor
  · rintro (h | h)
    · linarith
    · norm_num at h
  · intro h; left; linarith

/-- At the spinodal `c* = 4` the number density is `ρ* = 16/(π L² D)`: the isotropic
phase there has `c = (π/4) L² D ρ* = 4`. -/
theorem spinodal_critical_density {L D : ℝ} (hL : 0 < L) (hD : 0 < D) :
    concentration L D (16 / (Real.pi * L ^ 2 * D)) = 4 := by
  unfold concentration secondVirial
  have _hne : Real.pi * L ^ 2 * D ≠ 0 := by positivity
  field_simp
  ring

/-- Above the spinodal (`c ≥ 4`) the isotropic state is unstable: a nematic trial
state with arbitrarily small positive amplitude has strictly lower free energy.
Both the vanishing/negative quadratic term and the negative cubic term contribute. -/
theorem isotropic_unstable {c : ℝ} (hc : 4 ≤ c) :
    ∀ᶠ lam in 𝓝[>] (0:ℝ), excess c lam < 0 := by
  have hlo := Asymptotics.isLittleO_iff.mp (landau_expansion c) (show (0:ℝ) < 1/210 by norm_num)
  rw [eventually_nhdsWithin_iff]
  filter_upwards [hlo] with lam hb hlampos
  simp only [mem_Ioi] at hlampos
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity : (0:ℝ) ≤ lam ^ 3)] at hb
  have habs := abs_le.mp hb
  nlinarith [habs.2, hlampos, pow_pos hlampos 3,
    mul_nonneg (show (0:ℝ) ≤ c - 4 by linarith) (show (0:ℝ) ≤ lam ^ 2 by positivity)]

/-- Below the spinodal (`c < 4`) the isotropic state is a strict local minimum of the
trial free energy: every sufficiently small nonzero amplitude raises it. Hence the
transition cannot be continuous. -/
theorem isotropic_locally_stable {c : ℝ} (hc : c < 4) :
    ∀ᶠ lam in 𝓝[≠] (0:ℝ), 0 < excess c lam := by
  set a := (4 - c) / 40 with ha
  have _hapos : 0 < a := by rw [ha]; linarith
  have hr : 0 < 105 * a / 2 := by positivity
  have hlo := Asymptotics.isLittleO_iff.mp (landau_expansion c) (show (0:ℝ) < 1/105 by norm_num)
  have hev : ∀ᶠ lam in 𝓝 (0:ℝ),
      ‖excess c lam - (a * lam ^ 2 - lam ^ 3 / 105)‖ ≤ 1 / 105 * ‖lam ^ 3‖ ∧ |lam| < 105 * a / 2 :=
    hlo.and (Filter.eventually_of_mem (Metric.ball_mem_nhds 0 hr) fun lam hlam => by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hlam; exact hlam)
  rw [eventually_nhdsWithin_iff]
  filter_upwards [hev] with lam hlamand hne
  obtain ⟨hb, hball⟩ := hlamand
  simp only [mem_compl_iff, mem_singleton_iff] at hne
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow] at hb
  have habs := abs_le.mp hb
  set t := |lam| with ht
  have htsq : t ^ 2 = lam ^ 2 := sq_abs lam
  have hlam3_le : lam ^ 3 ≤ t ^ 3 := by rw [ht, ← abs_pow]; exact le_abs_self _
  have hlam2pos : 0 < lam ^ 2 := by positivity
  have hprod : 0 < lam ^ 2 * (a - 2 / 105 * t) :=
    mul_pos hlam2pos (by linarith)
  nlinarith [habs.1, hlam3_le, htsq, hprod]

/-! ### First-order transition and coexistence -/

private lemma entropy_eq_interval (lam : ℝ) :
    entropy lam = ∫ u in (0:ℝ)..1, (1 + lam * p2 u) * Real.log (1 + lam * p2 u) := by
  rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]; rfl

private lemma entropy_continuous : Continuous entropy := by
  simp_rw [funext entropy_eq_interval]
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  exact Real.continuous_mul_log.comp (by unfold p2; fun_prop)

private lemma excess_differentiableAt (c : ℝ) {lam : ℝ} (hl : lam ∈ Ioo (-1 : ℝ) 2) :
    DifferentiableAt ℝ (excess c) lam := by
  have hd : DifferentiableAt ℝ entropy lam := by
    rw [funext entropy_eq_interval]
    apply HasFDerivAt.differentiableAt
    apply intervalIntegral.hasFDerivAt_integral_of_contDiffOn (isOpen_Ioo.mem_nhds hl)
    let g (p : ℝ × ℝ) := 1 + p.1 * p2 p.2
    have hg : ContDiffOn ℝ 1 g (Ioo (-1:ℝ) 2 ×ˢ uIcc (0:ℝ) 1) := by
      unfold g p2
      fun_prop
    apply hg.mul (hg.log ?_)
    intro p hp
    obtain ⟨hlam, hu⟩ := hp
    rw [uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)] at hu
    rcases hu.1.eq_or_lt with he | hu0
    · dsimp [g, p2]
      rw [← he]
      nlinarith [hlam.2]
    · exact (g_pos hlam ⟨hu0, hu.2⟩).ne'
  exact hd.sub (by fun_prop : DifferentiableAt ℝ (fun x : ℝ => c / 40 * x ^ 2) lam)

/-- The cubic Taylor polynomial is a global lower bound for the entropy integrand. -/
private lemma cubic_lower {y : ℝ} (hy : -1 < y) :
    y + y ^ 2 / 2 - y ^ 3 / 6 ≤ (1 + y) * Real.log (1 + y) := by
  let g (x : ℝ) := Real.log (1 + x) - x + x ^ 2 / 2
  let f (x : ℝ) := (1 + x) * Real.log (1 + x) - (x + x ^ 2 / 2 - x ^ 3 / 6)
  have dg (x : ℝ) (hx : -1 < x) : HasDerivAt g (x ^ 2 / (1 + x)) x := by
    have hn : 1 + x ≠ 0 := by linarith
    apply (((((hasDerivAt_id x).const_add 1).log hn).sub (hasDerivAt_id x)).add
      (((hasDerivAt_id x).pow 2).div_const 2)).congr_deriv
    dsimp
    field_simp
    ring
  have gm : MonotoneOn g (Ioi (-1)) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioi (-1:ℝ))
      (fun x hx => (dg x hx).continuousAt.continuousWithinAt)
      (fun x hx => (dg x (interior_subset hx)).hasDerivWithinAt)
    intro x hx
    exact div_nonneg (sq_nonneg x) (by have h : -1 < x := interior_subset hx; linarith)
  have df (x : ℝ) (hx : -1 < x) : HasDerivAt f (g x) x := by
    have hn : 1 + x ≠ 0 := by linarith
    have h := (hasDerivAt_id x).const_add 1
    apply ((h.mul (h.log hn)).sub (((hasDerivAt_id x).add
      (((hasDerivAt_id x).pow 2).div_const 2)).sub
      (((hasDerivAt_id x).pow 3).div_const 6))).congr_deriv
    dsimp [g]
    field_simp
    ring
  have gz : g 0 = 0 := by norm_num [g]
  have fz : f 0 = 0 := by norm_num [f]
  apply sub_nonneg.mp
  change 0 ≤ f y
  rcases le_total 0 y with hp | hn
  · have hm : MonotoneOn f (Ici 0) := by
      have mem {x : ℝ} (hx : x ∈ Ici 0) : -1 < x := by have : 0 ≤ x := hx; linarith
      apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _)
        (fun x hx => (df x (mem hx)).continuousAt.continuousWithinAt)
        (fun x hx => (df x (mem (interior_subset hx))).hasDerivWithinAt)
      intro x hx
      rw [← gz]
      exact gm (by norm_num) (mem (interior_subset hx)) (interior_subset hx : x ∈ Ici 0)
    exact fz ▸ hm (show (0:ℝ) ∈ Ici 0 by norm_num) hp hp
  · have hm : AntitoneOn f (Icc y 0) := by
      apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc ..)
        (fun x hx => (df x (hy.trans_le hx.1)).continuousAt.continuousWithinAt)
        (fun x hx => (df x (hy.trans_le (interior_subset hx).1)).hasDerivWithinAt)
      intro x hx
      have hmem : x ∈ Icc y 0 := interior_subset hx
      rw [← gz]
      exact gm (hy.trans_le hmem.1) (by norm_num) hmem.2
    exact fz ▸ hm (left_mem_Icc.mpr hn) (right_mem_Icc.mpr hn) hn

private lemma entropy_negative_branch {lam : ℝ} (hl : lam ∈ Ioo (-1 : ℝ) 0) :
    lam ^ 2 / 10 ≤ entropy lam := by
  rw [entropy_poly_rem]
  have hnn : 0 ≤ ∫ u, ((1 + lam * p2 u) * Real.log (1 + lam * p2 u)
      - (lam * p2 u + (lam * p2 u) ^ 2 / 2 - (lam * p2 u) ^ 3 / 6)) ∂axisMeasure := by
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    exact sub_nonneg.mpr (cubic_lower (by
      linarith [g_pos (lam := lam) ⟨hl.1, hl.2.trans (by norm_num)⟩ hu]))
  nlinarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg lam) hl.2.le]

/-- At the endpoint λ = 2 the density is 3u². Its entropy is log 3 − 2/3. -/
private lemma entropy_two : entropy 2 = Real.log 3 - 2 / 3 := by
  let F (u : ℝ) := u ^ 3 * (Real.log 3 - 2 / 3) + 2 * u ^ 2 * (u * Real.log u)
  have hc : Continuous F := by
    unfold F
    exact (by fun_prop : Continuous fun u : ℝ => u ^ 3 * (Real.log 3 - 2 / 3)).add
      ((by fun_prop : Continuous fun u : ℝ => 2 * u ^ 2).mul Real.continuous_mul_log)
  rw [entropy_eq_interval, intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (f := F) (by norm_num) hc.continuousOn _ ((entropy_integrand_cont 2).intervalIntegrable ..)]
  · norm_num [F]
  · intro u hu
    have du := hasDerivAt_id u
    have hu0 := hu.1.ne'
    apply (((du.pow 3).mul_const _).add (((du.pow 2).const_mul 2).mul
      (du.mul (du.log hu0)))).congr_deriv
    dsimp
    rw [show 1 + 2 * p2 u = 3 * u ^ 2 by unfold p2; ring,
      Real.log_mul (by norm_num) (pow_ne_zero 2 hu0), Real.log_pow]
    field_simp
    ring

private def crossing (lam : ℝ) : ℝ := if lam = 0 then 4 else 40 * entropy lam / lam ^ 2

private lemma crossing_continuous : Continuous crossing :=
    continuous_iff_continuousAt.mpr fun x => by
  by_cases hx : x = 0
  · subst x
    suffices hs : HasDerivAt crossing (-40/105) 0 from hs.continuousAt
    rw [hasDerivAt_iff_tendsto_slope, slope_fun_def_field]
    have h := landau_entropy.tendsto_div_nhds_zero.mono_left
      (nhdsWithin_le_nhds : 𝓝[≠] (0 : ℝ) ≤ 𝓝 0)
    have h' := (h.const_mul 40).add_const (-40/105)
    convert h'.congr' ?_ using 1
    · norm_num
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hn : x ≠ 0 := hx
    simp [crossing, hn]
    field_simp
    ring
  · apply ContinuousAt.congr_of_eventuallyEq _ (f := fun y : ℝ => 40 * entropy y / y ^ 2)
    · filter_upwards [eventually_ne_nhds hx] with y hy
      simp [crossing, hy]
    · exact (continuousAt_const.mul entropy_continuous.continuousAt).div
        (by fun_prop) (pow_ne_zero _ hx)

/-- Below the spinodal the entropy dips below its quadratic value: there is an
arbitrarily small positive amplitude with `σ(λ) < λ²/10`, i.e. `40 σ(λ)/λ² < 4`.
This is driven by the negative cubic coefficient and is what pulls the coexistence
concentration below `c* = 4`. -/
private lemma exists_dip : ∃ lam : ℝ, 0 < lam ∧ lam < 1/2 ∧ entropy lam < lam ^ 2 / 10 := by
  have hlo := Asymptotics.isLittleO_iff.mp landau_entropy (show (0:ℝ) < 1/210 by norm_num)
  have hev : ∀ᶠ lam in 𝓝[>] (0:ℝ), 0 < lam ∧ lam < 1/2 ∧ entropy lam < lam ^ 2 / 10 := by
    rw [eventually_nhdsWithin_iff]
    filter_upwards [hlo, Metric.ball_mem_nhds (0:ℝ) (show (0:ℝ) < 1/2 by norm_num)]
      with lam hb hball hpos
    simp only [mem_Ioi] at hpos
    refine ⟨hpos, ?_, ?_⟩
    · rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hball; rwa [abs_of_pos hpos] at hball
    · rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity : (0:ℝ) ≤ lam ^ 3)] at hb
      have := (abs_le.mp hb).2
      nlinarith [pow_pos hpos 3]
  exact hev.exists

/-- Coexistence below the spinodal in the full admissible trial family. Both the
isotropic state and an interior nematic state minimise the excess free energy. -/
theorem coexistence :
    ∃ cIN : ℝ, 0 < cIN ∧ cIN < 4 ∧ ∃ lamStar ∈ Ioo (0:ℝ) 2,
      excess cIN 0 = 0 ∧ excess cIN lamStar = 0 ∧ IsLocalMin (excess cIN) lamStar ∧
      HasDerivAt (excess cIN) 0 lamStar ∧ ∀ lam ∈ Ioo (-1:ℝ) 2, 0 ≤ excess cIN lam := by
  obtain ⟨l, hl, hlhalf, hdip⟩ := exists_dip
  obtain ⟨s, hs, hmin⟩ := isCompact_Icc.exists_isMinOn
    (s := Icc (0:ℝ) 2) ⟨0, by norm_num⟩ crossing_continuous.continuousOn
  have hc4 : crossing s < 4 := by
    apply lt_of_le_of_lt (hmin (show l ∈ Icc (0:ℝ) 2 from ⟨hl.le, by linarith⟩))
    rw [show crossing l = 40 * entropy l / l ^ 2 by simp [crossing, hl.ne']]
    rw [div_lt_iff₀ (sq_pos_of_pos hl)]
    linarith
  have hs0 : 0 < s := lt_of_le_of_ne hs.1 (by rintro rfl; norm_num [crossing] at hc4)
  have hs2 : s < 2 := lt_of_le_of_ne hs.2 (by
    rintro rfl
    norm_num [crossing, entropy_two] at hc4
    linarith [Real.log_three_gt_d9])
  have hratio : crossing s = 40 * entropy s / s ^ 2 := by simp [crossing, hs0.ne']
  have hc : 0 < crossing s := by
    rw [hratio]
    have := entropy_pos (lam := s) ⟨by linarith, hs2⟩ hs0.ne'
    positivity
  have hz (c : ℝ) : excess c 0 = 0 := by simp [excess, entropy_zero]
  have he : excess (crossing s) s = 0 := by rw [excess, hratio]; field_simp; ring
  have hglobal : ∀ x ∈ Ioo (-1:ℝ) 2, 0 ≤ excess (crossing s) x := by
    intro x hx
    rcases lt_trichotomy x 0 with hn | rfl | hp
    · have h := entropy_negative_branch ⟨hx.1, hn⟩
      unfold excess
      nlinarith [mul_nonneg (sub_nonneg.mpr hc4.le) (sq_nonneg x)]
    · exact (hz _).ge
    · have h := hmin (show x ∈ Icc (0:ℝ) 2 from ⟨hp.le, hx.2.le⟩)
      change crossing s ≤ crossing x at h
      rw [show crossing x = 40 * entropy x / x ^ 2 by simp [crossing,
        hp.ne'], le_div_iff₀ (sq_pos_of_pos hp)] at h
      unfold excess
      linarith
  have hm : IsMinOn (excess (crossing s)) (Ioo (-1:ℝ) 2) s :=
    fun x hx => he ▸ hglobal x hx
  have hlocal := hm.isLocalMin (Ioo_mem_nhds (by linarith) hs2)
  have hd := (excess_differentiableAt (crossing s) ⟨by linarith, hs2⟩).hasDerivAt
  exact ⟨crossing s, hc, hc4, s, ⟨hs0, hs2⟩, hz _, he, hlocal, hlocal.deriv_eq_zero ▸ hd, hglobal⟩

/-- Nematic order parameter `S = ⟨P₂⟩ = λ/5` of the `P₂` trial state of amplitude `λ`. -/
def orderParameter (lam : ℝ) : ℝ := lam / 5

/-- A nematic trial state strictly below the isotropic state, at a concentration
strictly below the spinodal `c* = 4`. This is incompatible with a continuous
(second-order) transition, so the transition is first order. -/
theorem first_order_below_spinodal :
    ∃ c lam : ℝ, c < 4 ∧ 0 < lam ∧ excess c lam < excess c 0 := by
  obtain ⟨cIN, _, hcIN4, lamStar, ⟨hSpos, _⟩, hexc0, hexcS, _⟩ := coexistence
  refine ⟨(cIN + 4) / 2, lamStar, by linarith, hSpos, ?_⟩
  have e1 : excess ((cIN + 4) / 2) lamStar
      = excess cIN lamStar - ((cIN + 4) / 2 - cIN) / 40 * lamStar ^ 2 := by unfold excess; ring
  have e2 : excess ((cIN + 4) / 2) 0 = excess cIN 0 := by unfold excess; ring
  rw [e1, e2, hexcS, hexc0]
  have hpos : 0 < ((cIN + 4) / 2 - cIN) / 40 * lamStar ^ 2 :=
    mul_pos (div_pos (by linarith) (by norm_num)) (by positivity)
  linarith

/-- Discontinuous order-parameter jump at coexistence: the nematic state degenerate
with the isotropic state has strictly positive order parameter `S* = λ*/5 > 0`. -/
theorem order_parameter_jump :
    ∃ cIN lamStar : ℝ, 0 < cIN ∧ cIN < 4 ∧ lamStar ∈ Ioo (0:ℝ) 2 ∧
      excess cIN 0 = 0 ∧ excess cIN lamStar = 0 ∧ 0 < orderParameter lamStar ∧
      ∀ lam ∈ Ioo (-1:ℝ) 2, 0 ≤ excess cIN lam := by
  obtain ⟨c, hc, hc4, s, hs, hz, he, _, _, hglobal⟩ := coexistence
  exact ⟨c, s, hc, hc4, hs, hz, he, div_pos hs.1 (by norm_num), hglobal⟩

/-! ### Aspect-ratio and rod-dimension scaling of the transition -/

/-- The concentration at which the isotropic and ordered states are global minima. -/
def transitionConcentration : ℝ := Classical.choose coexistence

/-- The transition concentration is positive. -/
theorem transitionConcentration_pos : 0 < transitionConcentration :=
  (Classical.choose_spec coexistence).1

/-- The transition occurs below the isotropic spinodal. -/
theorem transitionConcentration_lt_spinodal : transitionConcentration < 4 :=
  (Classical.choose_spec coexistence).2.1

/-- Transition number density `ρ_IN = 4 c_IN / (π L² D)`. -/
def transitionDensity (L D : ℝ) : ℝ := 4 * transitionConcentration / (Real.pi * L ^ 2 * D)

/-- Transition volume fraction `φ_IN = (π/4) D² L ρ_IN = c_IN (D/L)`. -/
def transitionVolumeFraction (L D : ℝ) : ℝ := transitionConcentration * (D / L)

/-- The transition number density reproduces the transition concentration. -/
theorem transition_density_gives_concentration {L D : ℝ} (hL : 0 < L) (hD : 0 < D) :
    concentration L D (transitionDensity L D) = transitionConcentration := by
  unfold concentration secondVirial transitionDensity
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp

/-- Volume fraction identities: `φ_IN = (π/4) D² L ρ_IN = c_IN (D/L)`. -/
theorem transition_volume_fraction_eq {L D : ℝ} (hL : 0 < L) (hD : 0 < D) :
    transitionVolumeFraction L D = Real.pi / 4 * D ^ 2 * L * transitionDensity L D ∧
    transitionVolumeFraction L D = transitionConcentration * (D / L) := by
  refine ⟨?_, rfl⟩
  unfold transitionVolumeFraction transitionDensity
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp

/-- The transition volume fraction `φ_IN = c_IN (D/L) = c_IN / (L/D)` is strictly
decreasing in the aspect ratio `α = L/D`, i.e. `φ_IN ∝ (L/D)⁻¹`. -/
theorem transition_volume_fraction_strictAnti :
    StrictAntiOn (fun α : ℝ => transitionConcentration / α) (Ioi 0) := by
  intro α₁ h₁ α₂ h₂ hlt
  exact (div_lt_div_iff_of_pos_left transitionConcentration_pos h₂ h₁).mpr hlt

/-- The transition number density scales strictly as `L⁻² D⁻¹`:
`ρ_IN = (4 c_IN / π) · (L² D)⁻¹`. -/
theorem transition_density_scaling {L D : ℝ} (hL : 0 < L) (hD : 0 < D) :
    transitionDensity L D = (4 * transitionConcentration / Real.pi) * (L ^ 2 * D)⁻¹ := by
  unfold transitionDensity
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp

/-- `ρ_IN` is strictly decreasing in the rod length `L` (at fixed diameter): the
`L⁻²` dependence. -/
theorem transition_density_strictAnti_length {D : ℝ} (hD : 0 < D) :
    StrictAntiOn (fun L => transitionDensity L D) (Ioi 0) := by
  intro L₁ h₁ L₂ h₂ hlt
  have hL1 : 0 < L₁ := h₁
  have hL2 : 0 < L₂ := h₂
  simp only [transitionDensity]
  refine (div_lt_div_iff_of_pos_left (by have := transitionConcentration_pos; positivity)
    (by positivity) (by positivity)).mpr ?_
  have hsq : (0:ℝ) < L₂ ^ 2 - L₁ ^ 2 := by nlinarith [hlt, hL1]
  have hpiD : (0:ℝ) < Real.pi * D := mul_pos Real.pi_pos hD
  nlinarith [mul_pos hsq hpiD]

/-- `ρ_IN` is strictly decreasing in the rod diameter `D` (at fixed length): the
`D⁻¹` dependence. -/
theorem transition_density_strictAnti_diameter {L : ℝ} (hL : 0 < L) :
    StrictAntiOn (fun D => transitionDensity L D) (Ioi 0) := by
  intro D₁ h₁ D₂ h₂ hlt
  have hD1 : 0 < D₁ := h₁
  have hD2 : 0 < D₂ := h₂
  simp only [transitionDensity]
  refine (div_lt_div_iff_of_pos_left (by have := transitionConcentration_pos; positivity)
    (by positivity) (by positivity)).mpr ?_
  have hpiL : (0:ℝ) < Real.pi * L ^ 2 := by positivity
  nlinarith [mul_pos hpiL (sub_pos.mpr hlt)]

end FormalChem.PolymerAndSoftMatter.OnsagerNematic
