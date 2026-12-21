import Mathlib.Basic.Real.Basic
import Mathlib.Order.Bounds.Basic
import Mathlib.Tactic.Linarith

/-!
# Z-scheme stoichiometry and the photon energy budget

Amounts are in moles. Water oxidation and reduction of CO2 to a CH2O unit
are coupled through a common linear electron flux. Each photosystem absorbs
at least one photon per electron passed along that flux. Extra photons
(e.g. for cyclic flow) are counted separately from linear transport.
All photons in the energy budget have the same representative wavelength
at the absorption maximum. Antenna organisation, cyclic transport kinetics
and photorespiration are outside this balance.

Reference: Blankenship, Molecular Mechanisms of Photosynthesis, 2nd ed.
(2014), Ch. 6 (reaction centres) and Ch. 7 (oxygenic electron transfer).
-/

namespace FormalChem.Biochemistry.PhotosyntheticQuantumRequirement

noncomputable section

/-- O atoms, H atoms and charge in H2O -> O2 + H+ + e-, respectively. -/
structure WaterOxidation (oxygen water protons electrons : ℝ) : Prop where
  oxygenBalance : water = 2 * oxygen
  hydrogenBalance : protons = 2 * water
  chargeBalance : protons = electrons

/-- Two disjoint linear absorption counts and a separate extra absorption count. -/
def PhotonBudget (electrons extra absorbed : ℝ) : Prop :=
  ∃ psII psI : ℝ, electrons ≤ psII ∧ electrons ≤ psI ∧ absorbed = psII + psI + extra

/-- Energy in one mole of photons, in J/mol for SI inputs. -/
def molarPhotonEnergy (avogadro planck lightSpeed wavelength : ℝ) : ℝ :=
  avogadro * planck * lightSpeed / wavelength

/-- Energy retained per absorbed photon, divided by its incident energy. -/
def conversionEfficiency (stored absorbed energy : ℝ) : ℝ := stored / (absorbed * energy)

theorem waterOxidation_electrons {o w p e : ℝ} (h : WaterOxidation o w p e) :
    e = 4 * o := by
  linarith only [h.oxygenBalance, h.hydrogenBalance, h.chargeBalance]

/-- The carbon oxidation state falls from +4 in CO2 to 0 in carbohydrate. -/
theorem carbonFixed_eq_oxygen {o w p e carbon : ℝ} (h : WaterOxidation o w p e)
    (hc : e = 4 * carbon) : carbon = o := by
  linarith only [waterOxidation_electrons h, hc]

theorem serialPhotonBudget_iff {e extra q : ℝ} :
    PhotonBudget e extra q ↔ 2 * e + extra ≤ q := by
  constructor
  · rintro ⟨psII, psI, hII, hI, rfl⟩
    linarith
  · intro h
    exact ⟨e, q - e - extra, le_rfl, by linarith, by linarith⟩

/-- In the absence of extra absorption the stoichiometric minimum is attained. -/
theorem oxygenPhotonMinimum {w p e : ℝ} (h : WaterOxidation 1 w p e) :
    IsLeast {q : ℝ | PhotonBudget e 0 q} 8 := by
  have he := waterOxidation_electrons h
  constructor
  · apply serialPhotonBudget_iff.mpr
    linarith
  · intro q hq
    have := serialPhotonBudget_iff.mp hq
    linarith

theorem carbonPhotonRequirement {e carbon extra q : ℝ} (hc : e = 4 * carbon)
    (hb : PhotonBudget e extra q) : 8 * carbon + extra ≤ q := by
  linarith only [hc, serialPhotonBudget_iff.mp hb]

theorem molarPhotonEnergy_pos {a h c wavelength : ℝ}
    (ha : 0 < a) (hh : 0 < h) (hc : 0 < c) (hw : 0 < wavelength) :
    0 < molarPhotonEnergy a h c wavelength := by
  exact div_pos (mul_pos (mul_pos ha hh) hc) hw

/-- Two electron pairs per O2; g is stored energy per mole of pairs. -/
theorem photonRequirement_perPair {g energy q : ℝ} (he : 0 < energy)
    (hb : 2 * g ≤ q * energy) : g / energy ≤ q / 2 := by
  apply (div_le_iff₀ he).2
  linarith

theorem photonRequirement_perOxygen {g energy q : ℝ} (he : 0 < energy)
    (hb : 2 * g ≤ q * energy) : 2 * g / energy ≤ q :=
  (div_le_iff₀ he).2 hb

/-- The least molar absorption compatible with both balances at fixed extra uptake. -/
theorem jointPhotonMinimum {w p e g energy extra : ℝ} (hw : WaterOxidation 1 w p e)
    (he : 0 < energy) :
    IsLeast {q : ℝ | PhotonBudget e extra q ∧ 2 * g ≤ q * energy}
      (max (8 + extra) (2 * g / energy)) := by
  have hel : e = 4 := by simpa using waterOxidation_electrons hw
  subst e
  constructor
  · constructor
    · apply serialPhotonBudget_iff.mpr
      linarith only [le_max_left (8 + extra) (2 * g / energy)]
    · exact (div_le_iff₀ he).1 (le_max_right _ _)
  · rintro q ⟨hq, henergy⟩
    apply max_le _ (photonRequirement_perOxygen he henergy)
    linarith only [serialPhotonBudget_iff.mp hq]

/-- With no extra absorption, four photons per pair suffice precisely up to this energy. -/
theorem eightPhotons_feasible_iff {w p e g energy : ℝ} (hw : WaterOxidation 1 w p e) :
    (PhotonBudget e 0 8 ∧ 2 * g ≤ 8 * energy) ↔ g ≤ 4 * energy := by
  constructor
  · rintro ⟨_, hb⟩
    linarith
  · intro h
    exact ⟨(oxygenPhotonMinimum hw).1, by linarith⟩

theorem conversionEfficiency_nonneg {stored q energy : ℝ} (hs : 0 ≤ stored)
    (hq : 0 < q) (he : 0 < energy) : 0 ≤ conversionEfficiency stored q energy :=
  div_nonneg hs (mul_pos hq he).le

theorem conversionEfficiency_le_one {stored q energy : ℝ} (hq : 0 < q)
    (he : 0 < energy) (hb : stored ≤ q * energy) :
    conversionEfficiency stored q energy ≤ 1 :=
  (div_le_one (mul_pos hq he)).2 hb

/-- With fixed useful output, additional photon uptake can only lower efficiency. -/
theorem conversionEfficiency_antitone {stored energy q r : ℝ} (hs : 0 ≤ stored)
    (he : 0 < energy) (hq : 0 < q) (hqr : q ≤ r) :
    conversionEfficiency stored r energy ≤ conversionEfficiency stored q energy :=
  div_le_div_of_nonneg_left hs (mul_pos hq he) (mul_le_mul_of_nonneg_right hqr he.le)

theorem conversionEfficiency_le_stoichiometricCap {w p e extra q g energy : ℝ}
    (hw : WaterOxidation 1 w p e) (hb : PhotonBudget e extra q)
    (hx : 0 ≤ extra) (hg : 0 ≤ g) (he : 0 < energy) :
    conversionEfficiency (2 * g) q energy ≤ 2 * g / ((8 + extra) * energy) := by
  apply conversionEfficiency_antitone (by linarith) he (by linarith)
  linarith only [waterOxidation_electrons hw, serialPhotonBudget_iff.mp hb]

theorem conversionEfficiency_le_jointCap {w p e extra q g energy : ℝ}
    (hw : WaterOxidation 1 w p e) (hb : PhotonBudget e extra q)
    (hx : 0 ≤ extra) (hg : 0 ≤ g) (he : 0 < energy) (henergy : 2 * g ≤ q * energy) :
    conversionEfficiency (2 * g) q energy ≤ min 1 (2 * g / ((8 + extra) * energy)) := by
  have hq : 0 < q := by
    linarith only [waterOxidation_electrons hw, serialPhotonBudget_iff.mp hb, hx]
  exact le_min (conversionEfficiency_le_one hq he henergy)
    (conversionEfficiency_le_stoichiometricCap hw hb hx hg he)

end

end FormalChem.Biochemistry.PhotosyntheticQuantumRequirement
