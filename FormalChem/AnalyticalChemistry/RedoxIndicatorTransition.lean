module

public import Chemlib.Foundations.Premises
public import Chemlib.Electrochemistry.ElectrochemicalPotential
public import Chemlib.Electrochemistry.NernstEquation
public import Chemlib.Thermodynamics.ChemicalPotential
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Topology.Order.IntermediateValue

/-!
# Redox indicator transition and titration end points

For Ox + n e = Red the reaction quotient is the reciprocal of the Ox/Red
activity ratio. The two colour thresholds are empirical inputs. The Nernst
equation maps the intervening ratios to potentials at fixed temperature and
medium. The steep volume segment near equivalence is supplied by the titration
model. Overlap includes contact at either colour threshold. Kinetic delay,
indicator consumption, and perceptual variation are outside this model.

Reference: Skoog, West, Holler and Crouch, Fundamentals of Analytical
Chemistry, 9th ed. (2014), Ch. 20.

## RedoxIndicatorTransitionModel

- **Dimensions and positivity:** `R` (J·mol⁻¹·K⁻¹), `T` (K), and `F` (C·mol⁻¹) are positive
  inherited constants. `formalPotential` (V) is real-valued, `n : ℕ+` is dimensionless, and
  RT/(nF) carries units of electric potential (V). Both activities are positive and
  dimensionless. The oxidized fraction has slope in V⁻¹.
- **Model choices:** Ideal reversible Nernstian indicator equilibrium at positive
  oxidized-to-reduced activity ratio, using the modeled empirical visual transition band [1/10,
  10] around ratio 1. Ideal activities identify the normalized oxidized activity with the
  oxidized fraction.
- **Validity window:** The logarithmic potential law applies at every positive activity ratio.
  The two colour thresholds correspond to fractions 1/11 and 10/11. The slope peaks
  at the formal potential, where the oxidized fraction is one half.
- **Failure modes:** When a positive activity ratio lies outside `[1/10, 10]`,
  `potential_in_band_iff` places the indicator potential outside the transition band, while
  `potential_eq_log_ratio` (and `potential_at_equal_activities` at unit ratio) still holds.
  Unequal activity coefficients can separate the activity fraction from the mole fraction.
- **Premise structure:** `RedoxIndicatorTransitionModel` has one local field,
  `formalPotential`, plus six
  inherited fields from `ThermalState` and `FaradayConstant`. The equilibrium derivation
  separately assumes electrochemical balance and the Gibbs energy of the formal couple.

## Physical Scope
- Quantities use the units and types declared by this module.
- Positivity and regularity hypotheses mark its admissible regime.
- Equations follow the stated coordinates and constitutive conventions.
- Results cover the finite or asymptotic regime in their hypotheses.
- Behavior outside those hypotheses is not inferred by these results.
-/

@[expose] public section

namespace FormalChem.AnalyticalChemistry.RedoxIndicatorTransition

open Chemlib.Foundations.Premises (ThermalState FaradayConstant)

open Set Chemlib.Electrochemistry.NernstEquation

noncomputable section

/-- Formal reduction potential and positive thermodynamic parameters. -/
structure RedoxIndicatorTransitionModel extends ThermalState, FaradayConstant where
  /-- Potential at equal oxidized and reduced activities. -/
  formalPotential : ℝ

/-- The indicator assumptions are satisfiable. -/
theorem RedoxIndicatorTransitionModel_nonempty : Nonempty RedoxIndicatorTransitionModel :=
  ⟨{ T := 1, T_pos := zero_lt_one, R := 1, R_pos := zero_lt_one,
     F := 1, F_pos := zero_lt_one, formalPotential := 1 }⟩

variable (M : RedoxIndicatorTransitionModel) (n : ℕ+)

/-- Reversible half-cell potential, with the ratio measured as Ox over Red. -/
def potential (ratio : ℝ) : ℝ :=
  nernst M.formalPotential M.R M.T (n : ℕ) M.F ratio⁻¹

/-- Potential separation of one tenfold step in the activity ratio. -/
def decadeShift : ℝ := M.R * M.T * Real.log 10 / ((n : ℕ) * M.F)

/-- Potential values attained between the two ideal colour thresholds. -/
def transitionRange : Set ℝ := potential M n '' Icc (1 / 10) 10

/-- Potential difference measured between the two colour thresholds. -/
def transitionWidth : ℝ := potential M n 10 - potential M n (1 / 10)

private theorem electron_pos : 0 < ((n : ℕ) : ℝ) := by exact_mod_cast n.property

/-- The reduction quotient gives a positive logarithmic correction in Ox/Red. -/
theorem potential_eq_log_ratio {r : ℝ} (hr : 0 < r) :
    potential M n r = M.formalPotential + (M.R * M.T / ((n : ℕ) * M.F)) * Real.log r := by
  simpa [potential, one_div] using
    (nernst_eq_standard_add_log_inv (E0 := M.formalPotential) (R := M.R) (T := M.T)
    (n := ((n : ℕ) : ℝ)) (F := M.F) M.R_pos M.T_pos (electron_pos n) M.F_pos
      (inv_pos.mpr hr))

open Chemlib.Thermodynamics Chemlib.Electrochemistry in
/-- Reduction consumes one Ox and produces one Red, giving quotient `aRed / aOx`. -/
theorem potential_of_electrochem_balance {M : RedoxIndicatorTransitionModel} {n : ℕ+}
    {muOx muRed aOx aRed muE phiAlpha phiBeta : ℝ} (hOx : 0 < aOx) (hRed : 0 < aRed)
    (hE0 : M.formalPotential = cellPotentialOfGibbs (muRed - muOx) (n : ℕ) M.F)
    (hbal : (ChemicalPotential.chemicalPotential muRed M.R M.T aRed -
      ChemicalPotential.chemicalPotential muOx M.R M.T aOx) + ((n : ℕ) : ℝ) *
        (ElectrochemicalPotential.electrochem muE (-1) M.F phiAlpha -
         ElectrochemicalPotential.electrochem muE (-1) M.F phiBeta) = 0) :
    phiBeta - phiAlpha = potential M n (aOx / aRed) := by
  let ν : Fin 2 → ℤ := ![1, -1]
  let mu0 : Fin 2 → ℝ := ![muRed, muOx]
  let a : Fin 2 → ℝ := ![aRed, aOx]
  have ha : ∀ i, 0 < a i := by
    intro i
    fin_cases i
    · exact hRed
    · exact hOx
  have hb : reactionGibbs ν (fun i => ChemicalPotential.chemicalPotential (mu0 i) M.R M.T (a i)) +
      ((n : ℕ) : ℝ) * (ElectrochemicalPotential.electrochem muE (-1) M.F phiAlpha -
        ElectrochemicalPotential.electrochem muE (-1) M.F phiBeta) = 0 := by
    simpa [reactionGibbs, stoichPotential, Fin.sum_univ_two, ν, mu0, a, sub_eq_add_neg] using hbal
  simpa [potential, hE0, standardReactionGibbs, stoichPotential,
    ChemicalPotential.reactionQuotientInt, Fin.sum_univ_two, Fin.prod_univ_two,
    ν, mu0, a, sub_eq_add_neg, div_eq_mul_inv, mul_comm] using
    (nernst_of_ideal_electrochem_balance M.R_pos M.T_pos (electron_pos n) M.F_pos ha hb)

/-- Higher oxidised-to-reduced ratios give strictly higher potentials. -/
theorem potential_strictMonoOn : StrictMonoOn (potential M n) (Ioi 0) := by
  intro x hx y hy hxy
  rw [potential_eq_log_ratio M n hx, potential_eq_log_ratio M n hy]
  exact add_lt_add_right (mul_lt_mul_of_pos_left (Real.log_lt_log hx hxy)
    (nernst_slope_pos M.R_pos M.T_pos (electron_pos n) M.F_pos)) _

/-- Equal activities give the formal potential. -/
theorem potential_at_equal_activities : potential M n 1 = M.formalPotential := by
  simp [potential, nernst]

/-- Potential at the lower activity threshold. -/
theorem lower_threshold_potential :
    potential M n (1 / 10) = M.formalPotential - decadeShift M n := by
  rw [potential_eq_log_ratio M n (by norm_num), one_div, Real.log_inv]
  unfold decadeShift
  ring

/-- Potential at the upper activity threshold. -/
theorem upper_threshold_potential :
    potential M n 10 = M.formalPotential + decadeShift M n := by
  rw [potential_eq_log_ratio M n (by norm_num)]
  unfold decadeShift
  ring

/-- A positive ratio is visible in transition exactly between the limiting potentials. -/
theorem potential_in_band_iff {r : ℝ} (hr : 0 < r) :
    potential M n r ∈ Icc (M.formalPotential - decadeShift M n)
      (M.formalPotential + decadeShift M n) ↔ r ∈ Icc (1 / 10) 10 := by
  rw [← lower_threshold_potential, ← upper_threshold_potential]
  exact and_congr ((potential_strictMonoOn M n).le_iff_le (by norm_num : (1 / 10 : ℝ) ∈ Ioi 0) hr)
    ((potential_strictMonoOn M n).le_iff_le hr (by norm_num : (10 : ℝ) ∈ Ioi 0))

/-- Every potential between the limiting values is realised by a visible ratio. -/
theorem transitionRange_eq_interval :
    transitionRange M n = Icc (M.formalPotential - decadeShift M n)
      (M.formalPotential + decadeShift M n) := by
  have hpos : Icc (1 / 10 : ℝ) 10 ⊆ Ioi 0 :=
    fun _ hr => lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 10) hr.1
  have hc : ContinuousOn (potential M n) (Icc (1 / 10) 10) := by
    apply (continuousOn_const.add (continuousOn_const.mul
      (Real.continuousOn_log.mono (fun r hr => (hpos hr).ne')))).congr
    exact fun r hr => potential_eq_log_ratio M n (hpos hr)
  rw [← lower_threshold_potential, ← upper_threshold_potential]
  exact hc.image_Icc_of_monotoneOn (by norm_num) ((potential_strictMonoOn M n).monotoneOn.mono hpos)

/-- Equilibrium oxidized fraction as a function of electrode potential. -/
def oxFraction (E : ℝ) : ℝ :=
  1 / (1 + Real.exp (-((n : ℕ) * M.F / (M.R * M.T)) * (E - M.formalPotential)))

private theorem inverseSlope_pos : 0 < (n : ℕ) * M.F / (M.R * M.T) :=
  div_pos (mul_pos (electron_pos n) M.F_pos) (mul_pos M.R_pos M.T_pos)

private theorem oxFraction_strictMono : StrictMono (oxFraction M n) := by
  intro x y hxy
  apply one_div_lt_one_div_of_lt (by positivity)
  exact add_lt_add_right (Real.exp_lt_exp.mpr
    (mul_lt_mul_of_neg_left (sub_lt_sub_right hxy _) (neg_lt_zero.mpr (inverseSlope_pos M n)))) _

/-- Oxidized fraction expressed by the activity ratio. -/
theorem oxFraction_of_ratio {r : ℝ} (hr : 0 < r) :
    oxFraction M n (potential M n r) = r / (1 + r) ∧
      1 - oxFraction M n (potential M n r) = 1 / (1 + r) := by
  have h : -((n : ℕ) * M.F / (M.R * M.T)) * (potential M n r - M.formalPotential) =
      -Real.log r := by
    rw [potential_eq_log_ratio M n hr, add_sub_cancel_left]
    rw [neg_mul, ← mul_assoc, div_mul_div_cancel₀ (mul_pos M.R_pos M.T_pos).ne',
      div_self (mul_pos (electron_pos n) M.F_pos).ne', one_mul]
  rw [oxFraction, h, Real.exp_neg, Real.exp_log hr]
  constructor <;> field_simp <;> ring

/-- Oxidized fraction at the formal potential. -/
theorem oxFraction_at_formalPotential : oxFraction M n M.formalPotential = 1 / 2 := by
  norm_num [oxFraction]

/-- Potential derivative of the oxidized fraction. -/
theorem oxFraction_hasDerivAt (E : ℝ) :
    HasDerivAt (oxFraction M n) (((n : ℕ) * M.F / (M.R * M.T)) *
      oxFraction M n E * (1 - oxFraction M n E)) E := by
  let k := (n : ℕ) * M.F / (M.R * M.T)
  have hd := ((((hasDerivAt_id' E).sub_const M.formalPotential).const_mul (-k)).exp).const_add 1
  unfold oxFraction
  convert (hasDerivAt_const E (1 : ℝ)).div hd (by positivity) using 1
  dsimp [k]
  field_simp
  ring

/-- Criterion for maximal response slope. -/
theorem oxFraction_max_slope_iff (E : ℝ) :
    deriv (oxFraction M n) E ≤ ((n : ℕ) * M.F / (M.R * M.T)) / 4 ∧
      (deriv (oxFraction M n) E = ((n : ℕ) * M.F / (M.R * M.T)) / 4 ↔ E = M.formalPotential) := by
  let k := (n : ℕ) * M.F / (M.R * M.T)
  have hk : 0 < k := inverseSlope_pos M n
  have gap : k / 4 - deriv (oxFraction M n) E = k * (oxFraction M n E - 1 / 2) ^ 2 := by
    rw [(oxFraction_hasDerivAt M n E).deriv]
    dsimp [k]
    ring
  change deriv _ E ≤ k / 4 ∧ (deriv _ E = k / 4 ↔ _)
  rw [← sub_nonneg, gap, eq_comm, ← sub_eq_zero, gap, mul_eq_zero, or_iff_right hk.ne',
    sq_eq_zero_iff, sub_eq_zero, ← oxFraction_at_formalPotential M n,
    (oxFraction_strictMono M n).injective.eq_iff]
  exact ⟨mul_nonneg hk.le (sq_nonneg _), Iff.rfl⟩

/-- Fraction criterion for membership in the transition range. -/
theorem mem_transitionRange_iff_oxFraction (E : ℝ) :
    E ∈ transitionRange M n ↔ oxFraction M n E ∈ Icc (1 / 11 : ℝ) (10 / 11) := by
  have lo := (oxFraction_of_ratio M n (show (0 : ℝ) < 1 / 10 by norm_num)).1
  have hi := (oxFraction_of_ratio M n (show (0 : ℝ) < 10 by norm_num)).1
  norm_num at lo hi
  rw [transitionRange_eq_interval, ← lower_threshold_potential, ← upper_threshold_potential,
    ← lo, ← hi, mem_Icc, mem_Icc, (oxFraction_strictMono M n).le_iff_le,
    (oxFraction_strictMono M n).le_iff_le]

/-- Transition interval for a one-electron indicator. -/
theorem one_electron_transitionRange :
    transitionRange M 1 = Icc (M.formalPotential - M.R * M.T * Real.log 10 / M.F)
      (M.formalPotential + M.R * M.T * Real.log 10 / M.F) := by
  simpa [decadeShift] using transitionRange_eq_interval M 1

/-- The formal potential bisects the threshold interval. -/
theorem threshold_midpoint :
    (potential M n (1 / 10) + potential M n 10) / 2 = M.formalPotential := by
  rw [lower_threshold_potential, upper_threshold_potential]
  ring

/-- Transition width in terms of the decade shift. -/
theorem transitionWidth_eq :
    transitionWidth M n = 2 * M.R * M.T * Real.log 10 / ((n : ℕ) * M.F) := by
  rw [transitionWidth, upper_threshold_potential, lower_threshold_potential]
  unfold decadeShift
  ring

/-- The transition interval has positive width. -/
theorem transitionWidth_pos : 0 < transitionWidth M n := by
  exact sub_pos.mpr (potential_strictMonoOn M n
    (by norm_num : (1 / 10 : ℝ) ∈ Ioi 0) (by norm_num : (10 : ℝ) ∈ Ioi 0) (by norm_num))

/-- Width scales inversely with electron count. -/
theorem transitionWidth_inverse_electron_count :
    transitionWidth M n = transitionWidth M 1 / (n : ℕ) := by
  simp [transitionWidth_eq, div_eq_mul_inv]
  ring

/-- A two-electron transition halves the width. -/
theorem two_electron_half_width : transitionWidth M 2 = transitionWidth M 1 / 2 := by
  simpa using transitionWidth_inverse_electron_count M 2

/-- The potential interval supplied for the steep segment admits a visible end point
exactly when its upper and lower bounds reach the indicator band. -/
theorem endpoint_overlap_iff {lo hi : ℝ} (hseg : lo ≤ hi) :
    (transitionRange M n ∩ Icc lo hi).Nonempty ↔
      M.formalPotential - decadeShift M n ≤ hi ∧ lo ≤ M.formalPotential + decadeShift M n := by
  have hband : M.formalPotential - decadeShift M n ≤ M.formalPotential + decadeShift M n := by
    rw [← lower_threshold_potential, ← upper_threshold_potential]
    exact (sub_pos.mp (transitionWidth_pos M n)).le
  rw [transitionRange_eq_interval, Icc_inter_Icc, nonempty_Icc, sup_le_iff, le_inf_iff, le_inf_iff]
  simp [hband, hseg]

/-- On a continuous increasing titration segment near equivalence, the overlap
criterion is equivalent to the existence of an actual volume exhibiting transition. -/
theorem endpoint_on_monotone_segment_iff {curve : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn curve (Icc a b)) (hm : MonotoneOn curve (Icc a b)) :
    (∃ v ∈ Icc a b, curve v ∈ transitionRange M n) ↔
      M.formalPotential - decadeShift M n ≤ curve b ∧
        curve a ≤ M.formalPotential + decadeShift M n := by
  rw [← endpoint_overlap_iff M n (hm (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab),
    ← hc.image_Icc_of_monotoneOn hab hm]
  constructor
  · rintro ⟨v, hv, hE⟩
    exact ⟨curve v, hE, v, hv, rfl⟩
  · rintro ⟨_, hE, v, hv, rfl⟩
    exact ⟨v, hv, hE⟩

/-- Monotonicity, reference potential and range under the indicator assumptions. -/
theorem RedoxIndicatorTransitionModel_bridge :
    StrictMonoOn (potential M n) (Ioi 0) ∧ potential M n 1 = M.formalPotential ∧
      transitionRange M n = Icc (M.formalPotential - decadeShift M n)
        (M.formalPotential + decadeShift M n) :=
  ⟨potential_strictMonoOn M n, potential_at_equal_activities M n, transitionRange_eq_interval M n⟩

end
end FormalChem.AnalyticalChemistry.RedoxIndicatorTransition
