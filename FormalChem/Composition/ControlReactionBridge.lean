module

public import Chemlib.Kinetics.ArrheniusLaw
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Tactic.NormNum

/-!
# Reaction balances for the exothermic CSTR

A two-state exothermic continuous stirred-tank reactor is described by scalar
parameters: dilution rate, feed concentration and temperature, Arrhenius
pre-exponential factor, activation energy, gas constant, and the heat-generation and
cooling coefficients, each carried together with its positivity proof.
`CSTRRatParams` states them over `ℚ` and `CSTRRatParams.toReal` maps them into the
real-valued `CSTRReactionInterface`, so a worked reactor can be fixed by exact
rational data while every balance is stated over `ℝ`. `cstrField` writes the mass and
energy balances, and endpoint bounds on the Arrhenius constant enclose the rate over
the whole temperature interval, which certifies the direction of the vector field on
each face of a rectangular state box (`cstr_box_faces_inward`). The certificate is
stated for an unconstrained cooling input; actuator saturation, closed-loop control
and trajectory analysis are outside this module.

## Physical Scope
- Quantities use the units and types declared by this module.
- Positivity and regularity hypotheses mark its admissible regime.
- Equations follow the stated coordinates and constitutive conventions.
- Results cover the finite or asymptotic regime in their hypotheses.
- Behavior outside those hypotheses is not inferred by these results.
-/

@[expose] public section

namespace FormalChem.Composition.ControlReactionBridge
open Chemlib.Kinetics.ArrheniusLaw
  (arrhenius arrhenius_pos arrhenius_lt_preExp arrhenius_strictMonoOn_of_pos)
noncomputable section

/-- Exact rational scalar parameters of the exothermic CSTR: dilution rate, feed
concentration and feed temperature, Arrhenius pre-exponential factor, activation
energy, gas constant, and the heat-generation and cooling coefficients. Every field
carries its positivity proof, so any inhabitant fixes a physically admissible
parameter set without further side conditions. Actuator saturation is not modelled:
the cooling coefficient enters the energy balance as an unconstrained linear input. -/
structure CSTRRatParams where
  /-- Dilution rate. -/
  dilution : ℚ
  /-- Inlet concentration. -/
  cIn : ℚ
  /-- Inlet temperature. -/
  tIn : ℚ
  /-- Arrhenius prefactor. -/
  A : ℚ
  /-- Activation energy. -/
  Ea : ℚ
  /-- Gas constant. -/
  R : ℚ
  /-- Reaction heating coefficient. -/
  heatCoeff : ℚ
  /-- Cooling coefficient. -/
  coolCoeff : ℚ
  dilution_pos : 0 < dilution
  cIn_pos : 0 < cIn
  tIn_pos : 0 < tIn
  A_pos : 0 < A
  Ea_pos : 0 < Ea
  R_pos : 0 < R
  heatCoeff_pos : 0 < heatCoeff
  coolCoeff_pos : 0 < coolCoeff

/-- Positive real coefficients for the material and heat balances. -/
structure CSTRReactionInterface where
  /-- Dilution rate. -/
  dilution : ℝ
  /-- Inlet concentration. -/
  cIn : ℝ
  /-- Inlet temperature. -/
  tIn : ℝ
  /-- Arrhenius prefactor. -/
  A : ℝ
  /-- Activation energy. -/
  Ea : ℝ
  /-- Gas constant. -/
  R : ℝ
  /-- Reaction heating coefficient. -/
  heatCoeff : ℝ
  /-- Cooling coefficient. -/
  coolCoeff : ℝ
  dilution_pos : 0 < dilution
  cIn_pos : 0 < cIn
  tIn_pos : 0 < tIn
  A_pos : 0 < A
  Ea_pos : 0 < Ea
  R_pos : 0 < R
  heatCoeff_pos : 0 < heatCoeff
  coolCoeff_pos : 0 < coolCoeff

/-- Explicit `ℚ → ℝ` adapter preserving positivity of every scalar coefficient. -/
def CSTRRatParams.toReal (p : CSTRRatParams) : CSTRReactionInterface where
  dilution := p.dilution
  cIn := p.cIn
  tIn := p.tIn
  A := p.A
  Ea := p.Ea
  R := p.R
  heatCoeff := p.heatCoeff
  coolCoeff := p.coolCoeff
  dilution_pos := by exact_mod_cast p.dilution_pos
  cIn_pos := by exact_mod_cast p.cIn_pos
  tIn_pos := by exact_mod_cast p.tIn_pos
  A_pos := by exact_mod_cast p.A_pos
  Ea_pos := by exact_mod_cast p.Ea_pos
  R_pos := by exact_mod_cast p.R_pos
  heatCoeff_pos := by exact_mod_cast p.heatCoeff_pos
  coolCoeff_pos := by exact_mod_cast p.coolCoeff_pos

/-- Exact two-state exothermic CSTR vector field: the dilution rate multiplies each
feed difference, the Arrhenius rate consumes reactant and releases heat in proportion
to `heatCoeff`, and the cooling term removes heat toward the jacket temperature `Tc`. -/
def cstrField (p : CSTRReactionInterface) (Tc : ℝ) (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  let rate := arrhenius p.A p.Ea p.R (x 1) * x 0
  ![p.dilution * (p.cIn - x 0) - rate,
    p.dilution * (p.tIn - x 1) + p.heatCoeff * rate - p.coolCoeff * (x 1 - Tc)]

/-- Mass-balance component of the stirred-tank vector field. -/
theorem cstrField_mass (p : CSTRReactionInterface) (Tc : ℝ) (x : Fin 2 → ℝ) :
    cstrField p Tc x 0 =
      p.dilution * (p.cIn - x 0) - (p.A * Real.exp (-(p.Ea / (p.R * x 1)))) * x 0 := rfl

/-- Thermal component of the stirred-tank vector field. -/
theorem cstrField_thermal (p : CSTRReactionInterface) (Tc : ℝ) (x : Fin 2 → ℝ) :
    cstrField p Tc x 1 =
      p.dilution * (p.tIn - x 1) +
        p.heatCoeff * ((p.A * Real.exp (-(p.Ea / (p.R * x 1)))) * x 0) -
        p.coolCoeff * (x 1 - Tc) := rfl

/-- Kinetic hypotheses induced by the reactor parameters. -/
theorem cstr_kinetics_hypotheses (p : CSTRReactionInterface) {T : ℝ} (hT : 0 < T) :
    0 < arrhenius p.A p.Ea p.R T ∧
    arrhenius p.A p.Ea p.R T < p.A ∧
    StrictMonoOn (arrhenius p.A p.Ea p.R) (Set.Ioi 0) :=
  ⟨arrhenius_pos p.A_pos, arrhenius_lt_preExp p.A_pos p.Ea_pos p.R_pos hT,
    arrhenius_strictMonoOn_of_pos p.A_pos p.Ea_pos p.R_pos⟩

/-- Endpoint Arrhenius enclosures lift over the whole temperature interval `[TLo, THi]`. -/
theorem cstr_rate_enclosure (p : CSTRReactionInterface) {TLo THi kLo kHi T : ℝ}
    (hTLo : 0 < TLo) (hT : T ∈ Set.Icc TLo THi)
    (hkLo : kLo ≤ arrhenius p.A p.Ea p.R TLo)
    (hkHi : arrhenius p.A p.Ea p.R THi ≤ kHi) :
    kLo ≤ arrhenius p.A p.Ea p.R T ∧ arrhenius p.A p.Ea p.R T ≤ kHi := by
  have mono := (arrhenius_strictMonoOn_of_pos p.A_pos p.Ea_pos p.R_pos).monotoneOn
  have hpos : 0 < T := hTLo.trans_le hT.1
  exact ⟨hkLo.trans (mono hTLo hpos hT.1), (mono hpos (hpos.trans_le hT.2) hT.2).trans hkHi⟩

/-- Full four-face inward-pointing box condition: the field is strictly positive on
both lower faces (`c = cLo`, `T = TLo`) and strictly negative on both upper faces
(`c = cHi`, `T = THi`), so the rectangle `[cLo, cHi] × [TLo, THi]` is forward
invariant for the CSTR flow. -/
theorem cstr_box_faces_inward (p : CSTRReactionInterface)
    {cLo cHi TLo THi kLo kHi Tc : ℝ}
    (hcLo : 0 ≤ cLo) (hTLo : 0 < TLo)
    (hkLo : kLo ≤ arrhenius p.A p.Ea p.R TLo)
    (hkHi : arrhenius p.A p.Ea p.R THi ≤ kHi)
    (hMassLo : 0 < p.dilution * (p.cIn - cLo) - kHi * cLo)
    (hMassHi : p.dilution * (p.cIn - cHi) - kLo * cHi < 0)
    (hThermLo : 0 < p.dilution * (p.tIn - TLo) + p.heatCoeff * (kLo * cLo) - p.coolCoeff *
      (TLo - Tc))
    (hThermHi : p.dilution * (p.tIn - THi) + p.heatCoeff * (kHi * cHi) - p.coolCoeff *
      (THi - Tc) < 0)
    (hkHi_nn : 0 ≤ kHi) :
    ∀ x : Fin 2 → ℝ, x 0 ∈ Set.Icc cLo cHi → x 1 ∈ Set.Icc TLo THi →
      (x 0 = cLo → 0 < cstrField p Tc x 0) ∧
      (x 0 = cHi → cstrField p Tc x 0 < 0) ∧
      (x 1 = TLo → 0 < cstrField p Tc x 1) ∧
      (x 1 = THi → cstrField p Tc x 1 < 0) := by
  intro x hc hT
  let k := arrhenius p.A p.Ea p.R (x 1)
  obtain ⟨hk₁, hk₂⟩ := cstr_rate_enclosure p hTLo hT hkLo hkHi
  have hk : 0 ≤ k := (arrhenius_pos p.A_pos).le
  have hc₀ := hcLo.trans hc.1
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro face
    change 0 < p.dilution * (p.cIn - x 0) - k * x 0
    rw [face]
    exact hMassLo.trans_le (sub_le_sub_left (mul_le_mul_of_nonneg_right hk₂ hcLo) _)
  · intro face
    change p.dilution * (p.cIn - x 0) - k * x 0 < 0
    rw [face]
    exact (sub_le_sub_left (mul_le_mul_of_nonneg_right hk₁ (hc₀.trans hc.2)) _).trans_lt hMassHi
  · intro face
    have hr : kLo * cLo ≤ k * x 0 := mul_le_mul hk₁ hc.1 hcLo hk
    change 0 < p.dilution * (p.tIn - x 1) + p.heatCoeff * (k * x 0) - p.coolCoeff * (x 1 - Tc)
    rw [face]
    exact hThermLo.trans_le (sub_le_sub_right
      (add_le_add_right (mul_le_mul_of_nonneg_left hr p.heatCoeff_pos.le) _) _)
  · intro face
    have hr : k * x 0 ≤ kHi * cHi := mul_le_mul hk₂ hc.2 hc₀ hkHi_nn
    change p.dilution * (p.tIn - x 1) + p.heatCoeff * (k * x 0) - p.coolCoeff * (x 1 - Tc) < 0
    rw [face]
    exact (sub_le_sub_right
      (add_le_add_right (mul_le_mul_of_nonneg_left hr p.heatCoeff_pos.le) _) _).trans_lt hThermHi

/-- Rational coefficients of the worked reactor used by the example certificates. -/
def cstrExample : CSTRRatParams where
  dilution := 1 / 10
  cIn := 4 / 5
  tIn := 330
  A := 1 / 2
  Ea := 8000
  R := 8314 / 1000
  heatCoeff := 24
  coolCoeff := 1 / 5
  dilution_pos := by norm_num
  cIn_pos := by norm_num
  tIn_pos := by norm_num
  A_pos := by norm_num
  Ea_pos := by norm_num
  R_pos := by norm_num
  heatCoeff_pos := by norm_num
  coolCoeff_pos := by norm_num

/-- A realization of the stirred-tank reaction interface. -/
theorem cstrReactionInterface_nonempty : Nonempty CSTRReactionInterface :=
  ⟨cstrExample.toReal⟩

/-- The feed concentration and temperature lie strictly inside the example box. -/
theorem cstr_example_box_nonempty :
    ∃ x : Fin 2 → ℝ, x 0 ∈ Set.Ioo (1 / 10 : ℝ) 1 ∧ x 1 ∈ Set.Ioo (300 : ℝ) 360 := by
  refine ⟨![cstrExample.toReal.cIn, cstrExample.toReal.tIn], ?_⟩
  change (1 / 10 < cstrExample.toReal.cIn ∧ cstrExample.toReal.cIn < 1) ∧
    (300 < cstrExample.toReal.tIn ∧ cstrExample.toReal.tIn < 360)
  norm_num [cstrExample, CSTRRatParams.toReal]

/-- At the nominal jacket temperature, all four faces of the example box point inward. -/
theorem cstr_example_faces_inward :
    ∀ x : Fin 2 → ℝ, x 0 ∈ Set.Icc (1 / 10 : ℝ) 1 → x 1 ∈ Set.Icc (300 : ℝ) 360 →
      (x 0 = 1 / 10 → 0 < cstrField cstrExample.toReal 290 x 0) ∧
      (x 0 = 1 → cstrField cstrExample.toReal 290 x 0 < 0) ∧
      (x 1 = 300 → 0 < cstrField cstrExample.toReal 290 x 1) ∧
      (x 1 = 360 → cstrField cstrExample.toReal 290 x 1 < 0) := by
  apply cstr_box_faces_inward cstrExample.toReal (kLo := 0) (kHi := cstrExample.toReal.A)
  · norm_num
  · norm_num
  · exact (arrhenius_pos cstrExample.toReal.A_pos).le
  · exact (arrhenius_lt_preExp cstrExample.toReal.A_pos cstrExample.toReal.Ea_pos
      cstrExample.toReal.R_pos (by norm_num)).le
  all_goals norm_num [cstrExample, CSTRRatParams.toReal]

end
end FormalChem.Composition.ControlReactionBridge
