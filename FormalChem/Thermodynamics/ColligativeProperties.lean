module

public import Chemlib.Thermodynamics.ActivityCoefficients
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Colligative properties from equality of solvent chemical potential

Atkins and de Paula, *Physical Chemistry*, 10th ed. (2014), Ch. 5.

The solute is nonvolatile and does not dissociate. The solvent follows the ideal
activity law. The membrane calculation holds the solvent partial molar volume
constant. The phase-transition equilibria assume the integrated Gibbs–Helmholtz
relation with constant transition enthalpy at fixed pressure and a solute mole
fraction in [0, 1). For vaporization this model has
a finite positive boiling point only while the predicted reciprocal temperature
is positive. All three dilute laws are derivatives of the exact equilibria.

## Physical Scope
- Quantities use the units and types declared by this module.
- Positivity and regularity hypotheses mark its admissible regime.
- Equations follow the stated coordinates and constitutive conventions.
- Results cover the finite or asymptotic regime in their hypotheses.
- Behavior outside those hypotheses is not inferred by these results.
-/

@[expose] public section

namespace FormalChem.Thermodynamics.ColligativeProperties

open Set Filter
open scoped Topology
open Chemlib.Thermodynamics.ActivityCoefficients

noncomputable section

/-- Solvent potential when the solute has mole fraction `x`. -/
def solutionPotential (muPure R T x : ℝ) : ℝ := muPure + R * T * Real.log (1 - x)

/-- Solvent chemical potential in an ideal solution. -/
theorem idealSolventPotential {mu : ℝ → ℝ} {R T f fRef x : ℝ}
    (hd : ∀ p : ℝ, 0 < p → HasDerivAt mu (R * T / p) p)
    (hf : 0 < f) (hr : 0 < fRef) (hx : x < 1)
    (hIdeal : activityCoefficient f fRef (1 - x) = 1) :
    mu f = solutionPotential (mu fRef) R T x := by
  rw [chemicalPotential_activity hd hf hr, activity_factorization (sub_pos.mpr hx),
    hIdeal, one_mul, solutionPotential]

/-- Molality from solute mole fraction. -/
def molality (M x : ℝ) : ℝ := x / (M * (1 - x))

/-- Solute mole fraction from molality. -/
def soluteFraction (M m : ℝ) : ℝ := M * m / (1 + M * m)

/-- Recovery of mole fraction after conversion to molality. -/
theorem soluteFraction_molality {M x : ℝ} (hM : 0 < M) (hx : x < 1) :
    soluteFraction M (molality M x) = x := by
  unfold soluteFraction molality
  field_simp [hM.ne', (sub_pos.mpr hx).ne']
  ring

/-- Recovery of molality after conversion to mole fraction. -/
theorem molality_soluteFraction {M m : ℝ} (hM : 0 < M) (hm : 0 ≤ m) :
    soluteFraction M m ∈ Ico 0 1 ∧ molality M (soluteFraction M m) = m := by
  have hp : 0 < 1 + M * m := by positivity
  refine ⟨⟨div_nonneg (mul_nonneg hM.le hm) hp.le, (div_lt_one hp).mpr (by linarith)⟩, ?_⟩
  unfold molality soluteFraction
  field_simp [hM.ne', hp.ne']
  ring

/-- Ideal-solution osmotic pressure. -/
def osmoticPressure (R T V x : ℝ) : ℝ := -(R * T / V) * Real.log (1 - x)

/-- Solute concentration per unit volume. -/
def concentration (V x : ℝ) : ℝ := x / V

/-- Equating potentials across the membrane determines the pressure increment uniquely. -/
theorem membraneEquilibrium_iff {muPure R T V x p : ℝ} (hV : 0 < V)
    (_hx : x ∈ Ico 0 1) :
    muPure = solutionPotential (muPure + V * p) R T x ↔ p = osmoticPressure R T V x := by
  unfold solutionPotential osmoticPressure
  constructor <;> intro h <;> field_simp [hV.ne'] at * <;> linarith

private lemma log_solvent_neg {x : ℝ} (hx : x ∈ Ioo 0 1) : Real.log (1 - x) < 0 :=
  Real.log_neg (sub_pos.mpr hx.2) (sub_lt_self _ hx.1)

variable {R T V : ℝ}

/-- Positive osmotic pressure. -/
theorem osmoticPressure_pos (hR : 0 < R) (hT : 0 < T) (hV : 0 < V)
    {x : ℝ} (hx : x ∈ Ioo 0 1) : 0 < osmoticPressure R T V x :=
  mul_pos_of_neg_of_neg (neg_neg_of_pos (div_pos (mul_pos hR hT) hV)) (log_solvent_neg hx)

/-- Osmotic pressure increases with solute fraction. -/
theorem osmoticPressure_strictMonoOn (hR : 0 < R) (hT : 0 < T) (hV : 0 < V) :
    StrictMonoOn (osmoticPressure R T V) (Ico 0 1) := by
  intro x _ y hy hxy
  apply mul_lt_mul_of_neg_left _ (neg_neg_of_pos (div_pos (mul_pos hR hT) hV))
  exact Real.log_lt_log (sub_pos.mpr hy.2) (by linarith)

/-- Strict convexity of the osmotic pressure. -/
theorem osmoticPressure_strictConvexOn (hR : 0 < R) (hT : 0 < T) (hV : 0 < V) :
    StrictConvexOn ℝ (Ico 0 1) (osmoticPressure R T V) := by
  refine ⟨convex_Ico _ _, ?_⟩
  intro x hx y hy hxy a b ha hb hab
  have h := strictConcaveOn_log_Ioi.2 (sub_pos.mpr hx.2) (sub_pos.mpr hy.2)
    (show (1 : ℝ) - x ≠ 1 - y from fun e => hxy (by linarith)) ha hb hab
  simp only [smul_eq_mul] at *
  change a * Real.log (1 - x) + b * Real.log (1 - y) <
    Real.log (a * (1 - x) + b * (1 - y)) at h
  have he : a * (1 - x) + b * (1 - y) = 1 - (a * x + b * y) := by linarith
  rw [he] at h
  unfold osmoticPressure
  convert mul_lt_mul_of_neg_left h (neg_neg_of_pos (div_pos (mul_pos hR hT) hV)) using 1
  ring

/-- Lower bound from the dilute osmotic law. -/
theorem osmoticPressure_lowerBound (hR : 0 < R) (hT : 0 < T) (hV : 0 < V)
    {x : ℝ} (hx : x < 1) : (R * T / V) * x ≤ osmoticPressure R T V x := by
  rw [osmoticPressure, neg_mul, ← mul_neg]
  apply mul_le_mul_of_nonneg_left _ (div_pos (mul_pos hR hT) hV).le
  linarith [Real.log_le_sub_one_of_pos (sub_pos.mpr hx)]

private lemma pressure_deriv_zero (R T V : ℝ) :
    HasDerivAt (osmoticPressure R T V) (R * T / V) 0 := by
  have h := (((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (hasDerivAt_id 0)).log
    (by simp)).const_mul (-(R * T / V))
  unfold osmoticPressure
  simpa using h

/-- Initial slope of the osmotic pressure. -/
theorem vanTHoff_hasDerivAt (R T : ℝ) (hV : 0 < V) :
    HasDerivAt (fun c => osmoticPressure R T V (V * c)) (R * T) 0 := by
  have hc := (hasDerivAt_id (0 : ℝ)).const_mul V
  have h := (pressure_deriv_zero R T V).comp_of_eq 0 hc (by simp)
  simpa [div_mul_cancel₀ _ hV.ne', Function.comp_def] using h

private lemma normalizedLimit {f : ℝ → ℝ} {k : ℝ} (h : HasDerivAt f k 0)
    (hf : f 0 = 0) (hk : k ≠ 0) :
    Tendsto (fun x => f x / (k * x)) (𝓝[>] 0) (𝓝 1) := by
  have hs := (hasDerivAt_iff_tendsto_slope_left_right.mp h).2.div_const k
  simpa [slope_def_field, hf, div_div, mul_comm, hk] using hs

/-- Dilute van ’t Hoff limit. -/
theorem vanTHoff_tendsto (hR : 0 < R) (hT : 0 < T) (hV : 0 < V) :
    Tendsto (fun x => osmoticPressure R T V x / (concentration V x * R * T))
      (𝓝[>] 0) (𝓝 1) := by
  apply (normalizedLimit (pressure_deriv_zero R T V) (by simp [osmoticPressure])
    (div_pos (mul_pos hR hT) hV).ne').congr
  intro x
  unfold concentration
  ring

/-- The signed enthalpy is positive for vaporization and negative for solidification. -/
private def transitionPoint (R T₀ H x : ℝ) : ℝ := (T₀⁻¹ + R / H * Real.log (1 - x))⁻¹

/-- Boiling temperature of the solution. -/
@[no_expose] def boilingPoint (R T₀ Hv x : ℝ) : ℝ := transitionPoint R T₀ Hv x

/-- Freezing temperature of the solution. -/
@[no_expose] def freezingPoint (R T₀ Hf x : ℝ) : ℝ := transitionPoint R T₀ (-Hf) x

private lemma phaseEquilibrium {muLiquid muPhase R T T₀ H x : ℝ}
    (hR : 0 < R) (hT : 0 < T) (hH : H ≠ 0)
    (hGH : (muPhase - muLiquid) / (R * T) = H / R * (T⁻¹ - T₀⁻¹)) :
    solutionPotential muLiquid R T x = muPhase ↔ T = transitionPoint R T₀ H x := by
  have hRT := (mul_pos hR hT).ne'
  have he : solutionPotential muLiquid R T x = muPhase ↔
      Real.log (1 - x) = (muPhase - muLiquid) / (R * T) := by
    rw [eq_div_iff hRT, solutionPotential]
    constructor <;> intro h <;> linarith
  rw [he, hGH, transitionPoint, ← inv_eq_iff_eq_inv]
  generalize T⁻¹ = u
  generalize T₀⁻¹ = v
  constructor <;> intro h <;> field_simp [hH, hR.ne'] at h ⊢ <;> linarith

/-- Characterization of boiling equilibrium. -/
theorem boilingEquilibrium_iff {muLiquid muVap R T T₀ Hv x : ℝ}
    (hR : 0 < R) (hT : 0 < T) (_h₀ : 0 < T₀) (hHv : 0 < Hv) (_hx : x ∈ Ico 0 1)
    (hGH : (muVap - muLiquid) / (R * T) = Hv / R * (T⁻¹ - T₀⁻¹)) :
    solutionPotential muLiquid R T x = muVap ↔ T = boilingPoint R T₀ Hv x :=
  phaseEquilibrium hR hT hHv.ne' hGH

/-- Characterization of freezing equilibrium. -/
theorem freezingEquilibrium_iff {muLiquid muSolid R T T₀ Hf x : ℝ}
    (hR : 0 < R) (hT : 0 < T) (_h₀ : 0 < T₀) (hHf : 0 < Hf) (_hx : x ∈ Ico 0 1)
    (hGH : (muSolid - muLiquid) / (R * T) = -(Hf / R) * (T⁻¹ - T₀⁻¹)) :
    solutionPotential muLiquid R T x = muSolid ↔ T = freezingPoint R T₀ Hf x :=
  phaseEquilibrium hR hT (neg_ne_zero.mpr hHf.ne') (by simpa only [neg_div] using hGH)

/-- Criterion for a positive boiling temperature. -/
theorem boilingPoint_pos_iff (R T₀ Hv x : ℝ) : 0 < boilingPoint R T₀ Hv x ↔
    0 < T₀⁻¹ + R / Hv * Real.log (1 - x) := inv_pos

/-- For arbitrary pure-phase potentials obeying integrated Gibbs–Helmholtz,
the positive boiling equilibrium exists uniquely precisely on this domain. -/
theorem boilingEquilibrium_existsUnique_iff {liquid vapor : ℝ → ℝ} {R T₀ Hv x : ℝ}
    (hR : 0 < R) (h₀ : 0 < T₀) (hHv : 0 < Hv) (hx : x ∈ Ico 0 1)
    (hGH : ∀ t : ℝ, 0 < t → (vapor t - liquid t) / (R * t) = Hv / R * (t⁻¹ - T₀⁻¹)) :
    (∃! t : ℝ, 0 < t ∧ solutionPotential (liquid t) R t x = vapor t) ↔
      0 < T₀⁻¹ + R / Hv * Real.log (1 - x) := by
  rw [← boilingPoint_pos_iff]
  constructor
  · rintro ⟨t, ⟨ht, he⟩, _⟩
    rwa [← (boilingEquilibrium_iff hR ht h₀ hHv hx (hGH t ht)).mp he]
  · intro hp
    exact ⟨_, ⟨hp, (boilingEquilibrium_iff hR hp h₀ hHv hx (hGH _ hp)).mpr rfl⟩,
      fun t ht => (boilingEquilibrium_iff hR ht.1 h₀ hHv hx (hGH t ht.1)).mp ht.2⟩

/-- Exact boiling temperature from equilibrium. -/
theorem boilingPoint_exact {R T₀ Hv x : ℝ} (hR : 0 < R) (h₀ : 0 < T₀) (hHv : 0 < Hv)
    (hx : x ∈ Ioo 0 1) (hd : 0 < T₀⁻¹ + R / Hv * Real.log (1 - x)) :
    T₀⁻¹ - (boilingPoint R T₀ Hv x)⁻¹ = -(R / Hv) * Real.log (1 - x) ∧
    0 < T₀⁻¹ - (boilingPoint R T₀ Hv x)⁻¹ ∧ T₀ < boilingPoint R T₀ Hv x := by
  have hn := mul_neg_of_pos_of_neg (div_pos hR hHv) (log_solvent_neg hx)
  simp only [boilingPoint, transitionPoint, inv_inv]
  refine ⟨by ring, by linarith, ?_⟩
  exact (lt_inv_comm₀ h₀ hd).mpr (by linarith)

/-- Exact freezing temperature from equilibrium. -/
theorem freezingPoint_exact {R T₀ Hf x : ℝ} (hR : 0 < R) (h₀ : 0 < T₀) (hHf : 0 < Hf)
    (hx : x ∈ Ioo 0 1) :
    (freezingPoint R T₀ Hf x)⁻¹ - T₀⁻¹ = -(R / Hf) * Real.log (1 - x) ∧
    0 < (freezingPoint R T₀ Hf x)⁻¹ - T₀⁻¹ ∧
    freezingPoint R T₀ Hf x ∈ Ioo 0 T₀ := by
  have hp := mul_pos_of_neg_of_neg (neg_neg_of_pos (div_pos hR hHf)) (log_solvent_neg hx)
  simp only [freezingPoint, transitionPoint, div_neg, inv_inv]
  have hd := add_pos (inv_pos.mpr h₀) hp
  exact ⟨by ring, by linarith, inv_pos.mpr hd, (inv_lt_comm₀ hd h₀).mpr (by linarith)⟩

/-- Existence and uniqueness of freezing equilibrium. -/
theorem freezingEquilibrium_existsUnique {liquid solid : ℝ → ℝ} {R T₀ Hf x : ℝ}
    (hR : 0 < R) (h₀ : 0 < T₀) (hHf : 0 < Hf) (hx : x ∈ Ico 0 1)
    (hGH : ∀ t : ℝ, 0 < t → (solid t - liquid t) / (R * t) = -(Hf / R) * (t⁻¹ - T₀⁻¹)) :
    ∃! t : ℝ, 0 < t ∧ solutionPotential (liquid t) R t x = solid t := by
  have hp : 0 < freezingPoint R T₀ Hf x := by
    rcases hx.1.eq_or_lt with he | hpos
    · simpa [← he, freezingPoint, transitionPoint] using h₀
    · exact (freezingPoint_exact hR h₀ hHf ⟨hpos, hx.2⟩).2.2.1
  exact ⟨_, ⟨hp, (freezingEquilibrium_iff hR hp h₀ hHf hx (hGH _ hp)).mpr rfl⟩,
    fun t ht => (freezingEquilibrium_iff hR ht.1 h₀ hHf hx (hGH t ht.1)).mp ht.2⟩

/-- Molal boiling point elevation constant. -/
def ebullioscopicConstant (R T₀ M Hv : ℝ) : ℝ := R * T₀ ^ 2 * M / Hv

/-- Molal freezing point depression constant. -/
def cryoscopicConstant (R T₀ M Hf : ℝ) : ℝ := R * T₀ ^ 2 * M / Hf

/-- Positive ebullioscopic constant. -/
theorem ebullioscopicConstant_pos {R T₀ M Hv : ℝ}
    (hR : 0 < R) (h₀ : 0 < T₀) (hM : 0 < M) (hHv : 0 < Hv) :
    0 < ebullioscopicConstant R T₀ M Hv := by unfold ebullioscopicConstant; positivity

/-- Positive cryoscopic constant. -/
theorem cryoscopicConstant_pos {R T₀ M Hf : ℝ}
    (hR : 0 < R) (h₀ : 0 < T₀) (hM : 0 < M) (hHf : 0 < Hf) :
    0 < cryoscopicConstant R T₀ M Hf := by unfold cryoscopicConstant; positivity

private lemma fraction_deriv_zero (M : ℝ) : HasDerivAt (soluteFraction M) M 0 := by
  have hn := (hasDerivAt_id (0 : ℝ)).const_mul M
  unfold soluteFraction
  simpa using hn.fun_div (hn.const_add 1) (by simp)

private lemma transition_deriv_zero (R M H : ℝ) {T₀ : ℝ} (h₀ : 0 < T₀) :
    HasDerivAt (fun m => transitionPoint R T₀ H (soluteFraction M m))
      (R * T₀ ^ 2 * M / H) 0 := by
  have hs := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (fraction_deriv_zero M)
  have hl := hs.log (by simp [soluteFraction])
  have hd := (hl.const_mul (R / H)).const_add T₀⁻¹
  have ht := hd.inv (by simpa [soluteFraction] using h₀.ne')
  convert ht using 1
  · rfl
  · simp [soluteFraction, div_eq_mul_inv, inv_pow]
    ring

/-- Initial slope of the boiling point elevation. -/
theorem boilingElevation_hasDerivAt (R M Hv : ℝ) {T₀ : ℝ} (h₀ : 0 < T₀) :
    HasDerivAt (fun m => boilingPoint R T₀ Hv (soluteFraction M m) - T₀)
      (ebullioscopicConstant R T₀ M Hv) 0 :=
  (transition_deriv_zero R M Hv h₀).sub_const T₀

/-- The positive-temperature boiling branch contains a neighborhood of zero molality. -/
theorem boilingPoint_eventually_pos (R M Hv : ℝ) {T₀ : ℝ} (h₀ : 0 < T₀) :
    ∀ᶠ m in 𝓝 (0 : ℝ), 0 < boilingPoint R T₀ Hv (soluteFraction M m) := by
  apply (transition_deriv_zero R M Hv h₀).continuousAt.tendsto.eventually_const_lt
  simpa [transitionPoint, soluteFraction] using h₀

/-- Dilute limit of boiling point elevation per molality. -/
theorem boilingElevation_tendsto {R M Hv T₀ : ℝ}
    (hR : 0 < R) (h₀ : 0 < T₀) (hM : 0 < M) (hHv : 0 < Hv) :
    Tendsto (fun m => (boilingPoint R T₀ Hv (soluteFraction M m) - T₀) /
      (ebullioscopicConstant R T₀ M Hv * m)) (𝓝[>] 0) (𝓝 1) := by
  exact normalizedLimit (boilingElevation_hasDerivAt R M Hv h₀)
    (by simp [boilingPoint, transitionPoint, soluteFraction]) (ebullioscopicConstant_pos hR h₀ hM
      hHv).ne'

/-- Initial slope of the freezing point depression. -/
theorem freezingDepression_hasDerivAt (R M Hf : ℝ) {T₀ : ℝ} (h₀ : 0 < T₀) :
    HasDerivAt (fun m => T₀ - freezingPoint R T₀ Hf (soluteFraction M m))
      (cryoscopicConstant R T₀ M Hf) 0 := by
  simpa [cryoscopicConstant, freezingPoint, div_neg] using
    (hasDerivAt_const (0 : ℝ) T₀).fun_sub (transition_deriv_zero R M (-Hf) h₀)

/-- Dilute limit of freezing point depression per molality. -/
theorem freezingDepression_tendsto {R M Hf T₀ : ℝ}
    (hR : 0 < R) (h₀ : 0 < T₀) (hM : 0 < M) (hHf : 0 < Hf) :
    Tendsto (fun m => (T₀ - freezingPoint R T₀ Hf (soluteFraction M m)) /
      (cryoscopicConstant R T₀ M Hf * m)) (𝓝[>] 0) (𝓝 1) := by
  exact normalizedLimit (freezingDepression_hasDerivAt R M Hf h₀)
    (by simp [freezingPoint, transitionPoint, soluteFraction]) (cryoscopicConstant_pos hR h₀ hM
      hHf).ne'

/-- Two non-dissociating solutes at equal molality in the same solvent yield
the same membrane pressure, boiling elevation and freezing depression. -/
theorem shifts_eq_of_molality_eq {M x y : ℝ} (hM : 0 < M)
    (hx : x ∈ Ico 0 1) (hy : y ∈ Ico 0 1) (hm : molality M x = molality M y)
    (R T V Tb Tf Hv Hf : ℝ) :
    osmoticPressure R T V x = osmoticPressure R T V y ∧
    boilingPoint R Tb Hv x - Tb = boilingPoint R Tb Hv y - Tb ∧
    Tf - freezingPoint R Tf Hf x = Tf - freezingPoint R Tf Hf y := by
  have hxy : x = y := (soluteFraction_molality hM hx.2).symm.trans
    ((congrArg (soluteFraction M) hm).trans (soluteFraction_molality hM hy.2))
  simp [hxy]

end
end FormalChem.Thermodynamics.ColligativeProperties
