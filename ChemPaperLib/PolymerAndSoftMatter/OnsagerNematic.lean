import ChemPaperLib.PolymerAndSoftMatter.MaierSaupeNematic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence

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
and a chosen compact amplitude window, not of the full variational problem. Higher
Legendre modes, higher virial corrections, polydispersity, attractions, biaxial and
twist-bend phases, and the full two-phase (density-partitioning) common tangent are
out of scope.

Reference: L. Onsager, *The effects of shape on the interaction of colloidal
particles*, Ann. N.Y. Acad. Sci. 51 (1949) 627-659.
-/

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped Topology
open ChemPaperLib.PolymerAndSoftMatter.MaierSaupeNematic (p2 axisMeasure isotropic_moments)

namespace ChemPaperLib.PolymerAndSoftMatter.OnsagerNematic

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
    have h := intervalIntegral.integral_comp_neg (a := (0:ℝ)) (b := (1:ℝ)) (f := fun x => (p2 x) ^ 3)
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

private lemma p2_range {u : ℝ} (hu : u ∈ Ioc (0:ℝ) 1) : -1/2 ≤ p2 u ∧ p2 u ≤ 1 := by
  obtain ⟨hl, hr⟩ := hu
  unfold p2
  refine ⟨by nlinarith [sq_nonneg u], ?_⟩
  nlinarith [mul_nonneg (sub_nonneg.mpr hr) (by linarith : (0:ℝ) ≤ 1 + u)]

private lemma g_pos {lam u : ℝ} (hlam : lam ∈ Ioo (-1:ℝ) 2) (hu : u ∈ Ioc (0:ℝ) 1) :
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

theorem entropy_zero : entropy 0 = 0 := by
  unfold entropy; simp

/-- Gibbs/Jensen inequality: the orientational entropy loss is nonnegative for every
admissible amplitude `λ ∈ (-1, 2)` (where the trial density stays positive). -/
theorem entropy_nonneg {lam : ℝ} (hlam : lam ∈ Ioo (-1:ℝ) 2) : 0 ≤ entropy lam := by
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
theorem entropy_pos {lam : ℝ} (hlam : lam ∈ Ioo (-1:ℝ) 2) (hne : lam ≠ 0) : 0 < entropy lam := by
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
theorem entropy_eq_zero_iff {lam : ℝ} (hlam : lam ∈ Ioo (-1:ℝ) 2) :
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
private lemma rem_bound {y : ℝ} (hy : |y| ≤ 1/2) :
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
  have key : (1 + y) * Real.log (1 + y) - (y + y ^ 2 / 2 - y ^ 3 / 6) = y ^ 4 / 3 + (1 + y) * r := by
    rw [hrdef]; ring
  have h1pos : |1 + y| ≤ 3 / 2 := by
    rw [abs_le]; constructor <;> [linarith [neg_le_of_abs_le hy]; linarith [le_of_abs_le hy]]
  rw [key]
  calc |y ^ 4 / 3 + (1 + y) * r| ≤ |y ^ 4 / 3| + |(1 + y) * r| := abs_add_le _ _
    _ ≤ y ^ 4 / 3 + 3 / 2 * (2 * y ^ 4) :=
        add_le_add (le_of_eq (abs_of_nonneg (by positivity)))
          (by rw [abs_mul]; exact mul_le_mul h1pos hr (abs_nonneg r) (by norm_num))
    _ = (10 / 3) * y ^ 4 := by ring

private lemma p2_abs_le {u : ℝ} (hu : u ∈ Ioc (0:ℝ) 1) : |p2 u| ≤ 1 := by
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
private lemma landau_rem_bound {lam : ℝ} (hlam : |lam| ≤ 1/2) :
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
  have hne : Real.pi * L ^ 2 * D ≠ 0 := by positivity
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
  have hapos : 0 < a := by rw [ha]; linarith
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

private lemma entropy_integrand_bound {lam u : ℝ} (hlam : lam ∈ Ioo (0:ℝ) 1)
    (hu : u ∈ Ioc (0:ℝ) 1) : |(1 + lam * p2 u) * Real.log (1 + lam * p2 u)| ≤ 2 := by
  obtain ⟨hla, hlb⟩ := hlam
  obtain ⟨hr1, hr2⟩ := p2_range hu
  set g := 1 + lam * p2 u with hg
  have hg2 : g < 2 := by
    rw [hg]; nlinarith [mul_nonneg hla.le (by linarith : (0:ℝ) ≤ 1 - p2 u)]
  have hg1 : (1:ℝ) / 2 < g := by
    rw [hg]; nlinarith [mul_nonneg hla.le (by linarith : (0:ℝ) ≤ p2 u + 1/2)]
  have hgpos : 0 < g := by linarith
  have hlog2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2); linarith
  have hub : Real.log g ≤ 1 := le_trans (Real.log_le_log hgpos hg2.le) hlog2
  have hlbnd : -1 ≤ Real.log g := by
    have h1 : Real.log (1/2) ≤ Real.log g := Real.log_le_log (by norm_num) hg1.le
    have h2 : Real.log (1/2) = -Real.log 2 := by
      rw [show (1/2:ℝ) = 2⁻¹ by norm_num, Real.log_inv]
    linarith
  have hlogabs : |Real.log g| ≤ 1 := abs_le.mpr ⟨hlbnd, hub⟩
  rw [abs_mul, abs_of_pos hgpos]
  calc g * |Real.log g| ≤ 2 * 1 := mul_le_mul hg2.le hlogabs (abs_nonneg _) (by norm_num)
    _ = 2 := by norm_num

private lemma entropy_eq_interval (lam : ℝ) :
    entropy lam = ∫ u in (0:ℝ)..1, (1 + lam * p2 u) * Real.log (1 + lam * p2 u) := by
  rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]; rfl

private lemma entropy_continuousOn {a b : ℝ} (ha : 0 < a) (hb : b < 1) :
    ContinuousOn entropy (Icc a b) := by
  have heq : entropy = fun lam => ∫ u in (0:ℝ)..1, (1 + lam * p2 u) * Real.log (1 + lam * p2 u) :=
    funext entropy_eq_interval
  rw [heq]
  intro x₀ hx₀
  apply intervalIntegral.continuousWithinAt_of_dominated_interval (bound := fun _ => 2)
  · exact Filter.eventually_of_mem self_mem_nhdsWithin
      (fun lam _ => (entropy_integrand_cont lam).aestronglyMeasurable)
  · refine Filter.eventually_of_mem self_mem_nhdsWithin (fun lam hlam => ?_)
    obtain ⟨hla, hlb⟩ := hlam
    refine ae_of_all _ (fun u hu => ?_)
    rw [Set.uIoc_of_le (by norm_num : (0:ℝ) ≤ 1)] at hu
    rw [Real.norm_eq_abs]
    exact entropy_integrand_bound ⟨by linarith, by linarith⟩ hu
  · exact intervalIntegrable_const
  · refine ae_of_all _ (fun u _ => ?_)
    exact (Real.continuous_mul_log.comp
      (by fun_prop : Continuous fun lam => 1 + lam * p2 u)).continuousWithinAt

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

/-- First-order coexistence in the `P₂` trial family. There is a concentration
`c_IN` with `0 < c_IN < 4` (strictly below the spinodal) and a nematic amplitude
`λ* > 0` such that the nematic state is degenerate with the isotropic state,
`Δf(λ*) = Δf(0) = 0`, while no trial amplitude in the window lies below. The
strictly positive `λ*` is a discontinuous order-parameter jump `S* = λ*/5 > 0`,
so the transition is first order. -/
theorem coexistence :
    ∃ cIN lamStar lo hi : ℝ,
      0 < lo ∧ lo ≤ lamStar ∧ lamStar ≤ hi ∧ hi < 1 ∧
      0 < cIN ∧ cIN < 4 ∧ 0 < lamStar ∧
      excess cIN 0 = 0 ∧ excess cIN lamStar = 0 ∧
      ∀ lam ∈ Icc lo hi, 0 ≤ excess cIN lam := by
  obtain ⟨l0, hl0pos, hl0half, hl0dip⟩ := exists_dip
  set lo := l0 / 2 with hlo
  set hi := (l0 + 1) / 2 with hhi
  have hlopos : 0 < lo := by rw [hlo]; linarith
  have hhi1 : hi < 1 := by rw [hhi]; linarith
  have hl0mem : l0 ∈ Icc lo hi := ⟨by rw [hlo]; linarith, by rw [hhi]; linarith⟩
  have hcont : ContinuousOn (fun lam => 40 * entropy lam / lam ^ 2) (Icc lo hi) := by
    apply ContinuousOn.div (continuousOn_const.mul (entropy_continuousOn hlopos hhi1))
      (continuous_pow 2).continuousOn
    intro lam hlam
    exact pow_ne_zero 2 (ne_of_gt (lt_of_lt_of_le hlopos hlam.1))
  obtain ⟨lamStar, hmem, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨l0, hl0mem⟩ hcont
  have hSpos : 0 < lamStar := lt_of_lt_of_le hlopos hmem.1
  have hSlt1 : lamStar < 1 := lt_of_le_of_lt hmem.2 hhi1
  have hSsq : (0:ℝ) < lamStar ^ 2 := by positivity
  set cIN := 40 * entropy lamStar / lamStar ^ 2 with hcIN
  have hentS : 0 < entropy lamStar :=
    entropy_pos ⟨by linarith, by linarith⟩ (ne_of_gt hSpos)
  have hcINpos : 0 < cIN := by rw [hcIN]; positivity
  have hcross_l0 : 40 * entropy l0 / l0 ^ 2 < 4 := by
    rw [div_lt_iff₀ (by positivity : (0:ℝ) < l0 ^ 2)]; nlinarith [hl0dip]
  have hcIN4 : cIN < 4 := lt_of_le_of_lt (hmin hl0mem) hcross_l0
  have hexc0 : excess cIN 0 = 0 := by unfold excess; rw [entropy_zero]; ring
  have hexcS : excess cIN lamStar = 0 := by
    unfold excess; rw [hcIN]; field_simp; ring
  have hge : ∀ lam ∈ Icc lo hi, 0 ≤ excess cIN lam := by
    intro lam hlam
    have hlampos : 0 < lam := lt_of_lt_of_le hlopos hlam.1
    have hfge : cIN ≤ 40 * entropy lam / lam ^ 2 := hmin hlam
    rw [le_div_iff₀ (by positivity : (0:ℝ) < lam ^ 2)] at hfge
    unfold excess; nlinarith [hfge]
  exact ⟨cIN, lamStar, lo, hi, hlopos, hmem.1, hmem.2, hhi1, hcINpos, hcIN4, hSpos,
    hexc0, hexcS, hge⟩

/-- Nematic order parameter `S = ⟨P₂⟩ = λ/5` of the `P₂` trial state of amplitude `λ`. -/
def orderParameter (lam : ℝ) : ℝ := lam / 5

/-- A nematic trial state strictly below the isotropic state, at a concentration
strictly below the spinodal `c* = 4`. This is incompatible with a continuous
(second-order) transition, so the transition is first order. -/
theorem first_order_below_spinodal :
    ∃ c lam : ℝ, c < 4 ∧ 0 < lam ∧ excess c lam < excess c 0 := by
  obtain ⟨cIN, lamStar, _, _, _, _, _, _, _, hcIN4, hSpos, hexc0, hexcS, _⟩ := coexistence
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
    ∃ cIN lamStar : ℝ, 0 < cIN ∧ cIN < 4 ∧
      excess cIN 0 = 0 ∧ excess cIN lamStar = 0 ∧ 0 < orderParameter lamStar := by
  obtain ⟨cIN, lamStar, _, _, _, _, _, _, hcINpos, hcIN4, hSpos, hexc0, hexcS, _⟩ := coexistence
  exact ⟨cIN, lamStar, hcINpos, hcIN4, hexc0, hexcS, by unfold orderParameter; positivity⟩

/-! ### Aspect-ratio and rod-dimension scaling of the transition -/

private theorem transition_exists : ∃ c : ℝ, 0 < c ∧ c < 4 := by
  obtain ⟨cIN, _, _, _, _, _, _, _, hpos, hlt, _, _, _, _⟩ := coexistence
  exact ⟨cIN, hpos, hlt⟩

/-- A trial-family isotropic-nematic transition concentration: strictly positive and
strictly below the spinodal `c* = 4`. -/
def transitionConcentration : ℝ := Classical.choose transition_exists

theorem transitionConcentration_pos : 0 < transitionConcentration :=
  (Classical.choose_spec transition_exists).1

theorem transitionConcentration_lt_spinodal : transitionConcentration < 4 :=
  (Classical.choose_spec transition_exists).2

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

end ChemPaperLib.PolymerAndSoftMatter.OnsagerNematic
