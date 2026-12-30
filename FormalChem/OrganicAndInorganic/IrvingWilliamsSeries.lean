module

public import FormalChem.OrganicAndInorganic.CoordinationChemistry

/-!
# Irving-Williams stability in an octahedral exchange model

The index is the d-electron count. The ligand replaces water at a fixed
temperature. Energy terms are in common log K units, absorbing the positive
free-energy conversion factor. The radius term uses an inverse-radius law.
The model holds the ligand-minus-water splitting difference (gain) constant
across d5-d10.
The d9 term is the *net* Jahn-Teller stabilization relative to the aqua ion.

The two LFSE peaks occur at d3 and d8 across the full shell. Within d5-d10
the pure LFSE contribution has just the d8 peak. Both d5 and d10 lie exactly
on the ionic baseline, so a positive Mn residual cannot follow from this
model. The Cu residual contains an additional distortion term. A strict Zn
drop needs a quantitative margin over the ionic increment; its size has no
universal positive lower bound built into the ordering.

## IrvingWilliamsModel

1. `Parameters` supplies radii, charge factor, water and ligand splittings and distortion.
   `IrvingWilliamsModel` requires positive contracting radii, positive attraction and water
   splitting, a stronger ligand field, positive distortion and margins for the Ni to Cu rise and
   Cu to Zn fall.
2. Octahedral exchange adds an inverse-radius term, a common field gain weighted by occupancy
   and extra stabilization at d9.
3. The series covers d5 through d10 at fixed temperature in dimensionless log K units.
4. A large final ionic increment can cancel the loss of field and distortion stabilization.
5. `lfse_double_hump` compares successive shell weights for indices below ten without exchange
   data.

## Physical Scope
- Quantities use the units and types declared by this module.
- Positivity and regularity hypotheses mark its admissible regime.
- Equations follow the stated coordinates and constitutive conventions.
- Results cover the finite or asymptotic regime in their hypotheses.
- Behavior outside those hypotheses is not inferred by these results.
-/

@[expose] public section

noncomputable section

namespace FormalChem.OrganicAndInorganic.IrvingWilliamsSeries

open FormalChem.OrganicAndInorganic.CoordinationChemistry

/-- Stabilization (positive sign convention) at unit octahedral splitting. -/
def weight (n : ℕ) : ℝ := -cfseO 1 (hsOcc n).1 (hsOcc n).2

/-- Ionic, ligand-field and distortion parameters. -/
structure Parameters where
  /-- Ionic radius by d-electron count. -/
  radius : ℕ → ℝ
  /-- Coefficient of ionic stabilization. -/
  chargeFactor : ℝ
  /-- Water ligand-field splitting. -/
  water : ℝ
  /-- Substituted ligand-field splitting. -/
  ligand : ℝ
  /-- Copper distortion contribution. -/
  distortion : ℝ

/-- Ionic contribution to stability. -/
def ionic (p : Parameters) (n : ℕ) : ℝ := p.chargeFactor / p.radius n

/-- Change in ionic stabilization between neighboring ions. -/
def increment (p : Parameters) (n : ℕ) : ℝ := ionic p (n + 1) - ionic p n

/-- Ligand-field gain relative to water. -/
def gain (p : Parameters) : ℝ := p.ligand - p.water

/-- Modeled log formation constant. -/
def logK (p : Parameters) (n : ℕ) : ℝ :=
  ionic p n + weight n * gain p + (if n = 9 then p.distortion else 0)

/-- Irving–Williams ordering of formation constants. -/
def Series (p : Parameters) : Prop :=
  logK p 5 < logK p 6 ∧ logK p 6 < logK p 7 ∧ logK p 7 < logK p 8 ∧
  logK p 8 < logK p 9 ∧ logK p 10 < logK p 9

/-- All inequalities concern energy inputs or radii at the six modeled ions. -/
structure IrvingWilliamsModel (p : Parameters) : Prop where
  /-- Ionic radii are positive. -/
  positiveRadius : ∀ n, 5 ≤ n → n ≤ 10 → 0 < p.radius n
  /-- The radii decrease along the series. -/
  contraction : ∀ n, 5 ≤ n → n < 10 → p.radius (n + 1) < p.radius n
  /-- The ionic contribution is attractive. -/
  attractive : 0 < p.chargeFactor
  /-- Water gives positive splitting. -/
  aquaField : 0 < p.water
  /-- Ligand substitution increases splitting. -/
  enhanced : p.water < p.ligand
  /-- The distortion stabilizes copper. -/
  jtPositive : 0 < p.distortion
  /-- Margin for the nickel to copper step. -/
  nickelMargin : 3 / 5 * gain p < increment p 8 + p.distortion
  /-- Margin for the copper to zinc step. -/
  zincMargin : increment p 9 < 3 / 5 * gain p + p.distortion

/-- Both half-shell humps, with strict steps on all four flanks. -/
theorem lfse_double_hump (n : ℕ) (hn : n < 10) :
    (weight n < weight (n + 1) ↔ n < 3 ∨ (5 ≤ n ∧ n < 8)) ∧
    (weight (n + 1) < weight n ↔ (3 ≤ n ∧ n < 5) ∨ 8 ≤ n) := by
  interval_cases n <;> norm_num [weight, hsOcc, cfseO]

/-- The exchange residual is affine in unit LFSE after removing the d9 term. -/
theorem corrected_residual (p : Parameters) (n : ℕ) :
    logK p n - ionic p n - (if n = 9 then p.distortion else 0) =
      weight n * gain p := by unfold logK; ring

/-- Residual contributions at the series endpoints. -/
theorem endpoint_residuals (p : Parameters) :
    logK p 5 = ionic p 5 ∧ logK p 10 = ionic p 10 := by
  norm_num [logK, weight, hsOcc, cfseO]

/-- Exclusion of a positive manganese deviation. -/
theorem positive_manganese_deviation_impossible (p : Parameters) :
    ¬ ionic p 5 < logK p 5 := by rw [(endpoint_residuals p).1]; exact lt_irrefl _

/-- Ionic stabilization increases along the series. -/
theorem ionic_step_pos (p : Parameters) (n : ℕ) (hc : 0 < p.chargeFactor)
    (hr : 0 < p.radius (n + 1)) (hs : p.radius (n + 1) < p.radius n) :
    0 < increment p n := by
  exact sub_pos.mpr (div_lt_div_of_pos_left hc hr hs)

/-- The exact signed increment applies even for a weaker incoming ligand. -/
theorem early_step_identity (p : Parameters) (n : ℕ) (hl : 5 ≤ n) (hu : n < 8) :
    logK p (n + 1) - logK p n = increment p n + 2 / 5 * gain p := by
  interval_cases n <;> norm_num [logK, increment, weight, hsOcc, cfseO] <;> ring

/-- Condition for copper to exceed nickel. -/
theorem nickel_copper_iff (p : Parameters) :
    logK p 8 < logK p 9 ↔ 3 / 5 * gain p < increment p 8 + p.distortion := by
  norm_num [logK, increment, weight, hsOcc, cfseO]
  constructor <;> intro h <;> linarith

/-- Condition for copper to exceed zinc. -/
theorem copper_zinc_iff (p : Parameters) :
    logK p 10 < logK p 9 ↔ increment p 9 < 3 / 5 * gain p + p.distortion := by
  norm_num [logK, increment, weight, hsOcc, cfseO]
  constructor <;> intro h <;> linarith

/-- Stepwise inequalities characterizing the series. -/
theorem series_iff (p : Parameters) :
    Series p ↔ (∀ n, 5 ≤ n → n < 8 → -(2 / 5 * gain p) < increment p n) ∧
      3 / 5 * gain p < increment p 8 + p.distortion ∧
      increment p 9 < 3 / 5 * gain p + p.distortion := by
  unfold Series
  rw [nickel_copper_iff, copper_zinc_iff]
  have step (n : ℕ) (hl : 5 ≤ n) (hu : n < 8) :
      logK p n < logK p (n+1) ↔ -(2 / 5 * gain p) < increment p n := by
    have h := early_step_identity p n hl hu
    constructor <;> intro h' <;> linarith
  constructor
  · rintro ⟨a,b,c,d,e⟩
    refine ⟨?_,d,e⟩
    intro n hl hu
    apply (step n hl hu).mp
    interval_cases n <;> assumption
  · rintro ⟨h,d,e⟩
    exact ⟨(step 5 (by decide) (by decide)).mpr (h 5 (by decide) (by decide)),
      (step 6 (by decide) (by decide)).mpr (h 6 (by decide) (by decide)),
      (step 7 (by decide) (by decide)).mpr (h 7 (by decide) (by decide)),d,e⟩

/-- Boundary condition in the weak-field limit. -/
theorem weak_field_boundary (p : Parameters) (n : ℕ) (hl : 5 ≤ n) (hu : n < 8) :
    (logK p (n+1) = logK p n ↔ gain p = -(5/2) * increment p n) ∧
    (logK p (n+1) < logK p n ↔ gain p < -(5/2) * increment p n) := by
  have h := early_step_identity p n hl hu
  constructor <;> constructor <;> intro h' <;> linarith

private def exampleParams (water ligand jt : ℝ) : Parameters :=
  ⟨fun n => 1 / ((n : ℝ) + 1), 1, water, ligand, jt⟩

/-- With strictly contracting radii and positive fields, weakening can reverse Mn/Fe. -/
theorem reversed_field_counterexample :
    ∃ p : Parameters, (∀ n, 0 < p.radius (n+1) ∧ p.radius (n+1) < p.radius n) ∧
      0 < p.chargeFactor ∧ 0 < p.ligand ∧ p.ligand < p.water ∧
      0 < p.distortion ∧ logK p 6 < logK p 5 := by
  refine ⟨exampleParams 4 1 2, ?_, ?_⟩
  · intro n
    change 0 < 1 / ((↑(n+1 : ℕ) : ℝ) + 1) ∧ _ < _
    constructor
    · positivity
    · apply div_lt_div_of_pos_left (by norm_num : (0:ℝ) < 1) (by positivity)
      push_cast
      linarith
  · norm_num [exampleParams, logK, ionic, weight, hsOcc, cfseO, gain]

/-- The Zn step can rise while every model assumption except the Zn margin holds. -/
theorem enhanced_field_counterexample :
    ∃ p : Parameters, (∀ n, 5 ≤ n → n ≤ 10 → 0 < p.radius n) ∧
      (∀ n, 5 ≤ n → n < 10 → p.radius (n + 1) < p.radius n) ∧
      0 < p.chargeFactor ∧ 0 < p.water ∧ p.water < p.ligand ∧
      0 < gain p ∧ 0 < p.distortion ∧ 3 / 5 * gain p < increment p 8 + p.distortion ∧
      0 < increment p 9 ∧ logK p 9 < logK p 10 := by
  refine ⟨exampleParams 1 2 (1/10), ?_, ?_, ?_⟩
  · intro n hl _hu
    change 0 < 1 / ((n : ℝ) + 1)
    positivity
  · intro n hl _hu
    apply div_lt_div_of_pos_left (by norm_num : (0 : ℝ) < 1) (by positivity)
    push_cast
    linarith
  · norm_num [exampleParams, logK, ionic, increment, weight, hsOcc, cfseO, gain]

/-- The parameter assumptions imply the series. -/
theorem series_of_assumptions (p : Parameters) (h : IrvingWilliamsModel p) : Series p := by
  apply (series_iff p).mpr
  refine ⟨?_,h.nickelMargin,h.zincMargin⟩
  intro n hl hu
  have hi := ionic_step_pos p n h.attractive (h.positiveRadius _ (by omega) (by omega))
    (h.contraction _ hl (by omega))
  have hg : 0 < gain p := sub_pos.mpr h.enhanced
  linarith

/-- Existence of parameters satisfying the assumptions. -/
theorem IrvingWilliamsModel_satisfiable : ∃ p, IrvingWilliamsModel p := by
  refine ⟨exampleParams 1 2 2, ?_⟩
  constructor
  · intro n hl _hu
    change 0 < 1 / ((n : ℝ) + 1)
    positivity
  · intro n hl _hu
    apply div_lt_div_of_pos_left (by norm_num : (0:ℝ) < 1) (by positivity)
    push_cast
    linarith
  all_goals norm_num [exampleParams, gain, increment, ionic]

/-- Within d5-d10, an affine function of LFSE cannot absorb the d9 distortion term. -/
theorem distortion_obstructs_affine_residual (p : Parameters) (hj : 0 < p.distortion) :
    ¬ ∃ a b : ℝ, ∀ n, (5 ≤ n ∧ n ≤ 10) → logK p n - ionic p n = a * weight n + b := by
  rintro ⟨a,b,h⟩
  have h5 := h 5 (by decide)
  have h6 := h 6 (by decide)
  have h9 := h 9 (by decide)
  norm_num [logK, weight, hsOcc, cfseO] at h5 h6 h9
  linarith

/-- Stability ordering and copper enhancement under the assumptions. -/
theorem IrvingWilliamsModel_bridge (p : Parameters) (h : IrvingWilliamsModel p) :
    Series p ∧ 0 < p.ligand ∧ weight 9 * gain p < logK p 9 - ionic p 9 := by
  refine ⟨series_of_assumptions p h, lt_trans h.aquaField h.enhanced, ?_⟩
  have hi := corrected_residual p 9
  simp only [ite_true] at hi
  linarith [h.jtPositive]

end FormalChem.OrganicAndInorganic.IrvingWilliamsSeries
