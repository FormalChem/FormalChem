module

public import Mathlib.Tactic.Ring
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Bounds.Basic
public import Mathlib.Tactic.Linarith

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

## Physical Scope
- Quantities use the units and types declared by this module.
- Positivity and regularity hypotheses mark its admissible regime.
- Equations follow the stated coordinates and constitutive conventions.
- Results cover the finite or asymptotic regime in their hypotheses.
- Behavior outside those hypotheses is not inferred by these results.
-/

@[expose] public section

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

/-- Electron count for oxidation of water. -/
theorem waterOxidation_electrons {o w p e : ℝ} (h : WaterOxidation o w p e) :
    e = 4 * o := by
  linarith only [h.oxygenBalance, h.hydrogenBalance, h.chargeBalance]

/-- The carbon oxidation state falls from +4 in CO2 to 0 in carbohydrate. -/
theorem carbonFixed_eq_oxygen {o w p e carbon : ℝ} (h : WaterOxidation o w p e)
    (hc : e = 4 * carbon) : carbon = o := by
  linarith only [waterOxidation_electrons h, hc]

/-- Photon budget for photosystems in series. -/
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

/-- Photon requirement for carbon fixation. -/
theorem carbonPhotonRequirement {e carbon extra q : ℝ} (hc : e = 4 * carbon)
    (hb : PhotonBudget e extra q) : 8 * carbon + extra ≤ q := by
  linarith only [hc, serialPhotonBudget_iff.mp hb]

/-- Molar photon energy is positive. -/
theorem molarPhotonEnergy_pos {a h c wavelength : ℝ}
    (ha : 0 < a) (hh : 0 < h) (hc : 0 < c) (hw : 0 < wavelength) :
    0 < molarPhotonEnergy a h c wavelength := by
  exact div_pos (mul_pos (mul_pos ha hh) hc) hw

/-- Two electron pairs per O2; g is stored energy per mole of pairs. -/
theorem photonRequirement_perPair {g energy q : ℝ} (he : 0 < energy)
    (hb : 2 * g ≤ q * energy) : g / energy ≤ q / 2 := by
  apply (div_le_iff₀ he).2
  linarith

/-- Photon requirement per oxygen molecule. -/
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

/-- Conversion efficiency is nonnegative. -/
theorem conversionEfficiency_nonneg {stored q energy : ℝ} (hs : 0 ≤ stored)
    (hq : 0 < q) (he : 0 < energy) : 0 ≤ conversionEfficiency stored q energy :=
  div_nonneg hs (mul_pos hq he).le

/-- Conversion efficiency cannot exceed unity. -/
theorem conversionEfficiency_le_one {stored q energy : ℝ} (hq : 0 < q)
    (he : 0 < energy) (hb : stored ≤ q * energy) :
    conversionEfficiency stored q energy ≤ 1 :=
  (div_le_one (mul_pos hq he)).2 hb

/-- With fixed useful output, additional photon uptake can only lower efficiency. -/
theorem conversionEfficiency_antitone {stored energy q r : ℝ} (hs : 0 ≤ stored)
    (he : 0 < energy) (hq : 0 < q) (hqr : q ≤ r) :
    conversionEfficiency stored r energy ≤ conversionEfficiency stored q energy :=
  div_le_div_of_nonneg_left hs (mul_pos hq he) (mul_le_mul_of_nonneg_right hqr he.le)

/-- Efficiency bound from photon stoichiometry. -/
theorem conversionEfficiency_le_stoichiometricCap {w p e extra q g energy : ℝ}
    (hw : WaterOxidation 1 w p e) (hb : PhotonBudget e extra q)
    (hx : 0 ≤ extra) (hg : 0 ≤ g) (he : 0 < energy) :
    conversionEfficiency (2 * g) q energy ≤ 2 * g / ((8 + extra) * energy) := by
  apply conversionEfficiency_antitone (by linarith) he (by linarith)
  linarith only [waterOxidation_electrons hw, serialPhotonBudget_iff.mp hb]

/-- Joint efficiency bound under both constraints. -/
theorem conversionEfficiency_le_jointCap {w p e extra q g energy : ℝ}
    (hw : WaterOxidation 1 w p e) (hb : PhotonBudget e extra q)
    (hx : 0 ≤ extra) (hg : 0 ≤ g) (he : 0 < energy) (henergy : 2 * g ≤ q * energy) :
    conversionEfficiency (2 * g) q energy ≤ min 1 (2 * g / ((8 + extra) * energy)) := by
  have hq : 0 < q := by
    linarith only [waterOxidation_electrons hw, serialPhotonBudget_iff.mp hb, hx]
  exact le_min (conversionEfficiency_le_one hq he henergy)
    (conversionEfficiency_le_stoichiometricCap hw hb hx hg he)

/-- At fixed absorption the energy balance sets an exact long-wavelength limit. -/
theorem photonEnergy_feasible_iff {a h c q demand wavelength : ℝ}
    (hd : 0 < demand) (hw : 0 < wavelength) :
    demand ≤ q * molarPhotonEnergy a h c wavelength ↔
      wavelength ≤ q * (a * h * c) / demand := by
  rw [molarPhotonEnergy, ← mul_div_assoc, le_div_iff₀ hw, le_div_iff₀ hd, mul_comm demand]

/-- With two excitations per electron and no losses the red limit is attained.
Here g is the free energy required per mole of electron pairs. -/
theorem eightPhoton_redLimit {w p e a h c g : ℝ} (ho : WaterOxidation 1 w p e)
    (ha : 0 < a) (hh : 0 < h) (hc : 0 < c) (hg : 0 < g) :
    IsGreatest {l : ℝ | 0 < l ∧ PhotonBudget e 0 8 ∧
      2 * g ≤ 8 * molarPhotonEnergy a h c l} (4 * (a * h * c) / g) := by
  have hp := div_pos (mul_pos (show (0 : ℝ) < 4 by norm_num)
    (mul_pos (mul_pos ha hh) hc)) hg
  refine ⟨⟨hp, (eightPhotons_feasible_iff ho).2 ?_⟩, ?_⟩
  · exact (photonEnergy_feasible_iff hg hp).2 le_rfl
  · rintro l ⟨hl, hb⟩
    exact (photonEnergy_feasible_iff hg hl).1 ((eightPhotons_feasible_iff ho).1 hb)

/-- Oxygen quantum yield times the free energy per oxygen divided by photon energy. -/
theorem efficiency_of_quantumYield (a h c l oxygen q g : ℝ) :
    conversionEfficiency (oxygen * (2 * g)) q (molarPhotonEnergy a h c l) =
      (oxygen / q) * (2 * g) * l / (a * h * c) := by
  unfold conversionEfficiency molarPhotonEnergy
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  ring

/-- For fixed output and photon count, longer wavelengths increase the energy fraction. -/
theorem efficiency_strictMono_wavelength {a h c q stored l r : ℝ}
    (ha : 0 < a) (hh : 0 < h) (hc : 0 < c) (hq : 0 < q) (hs : 0 < stored)
    (hl : 0 < l) (hlr : l < r) :
    conversionEfficiency stored q (molarPhotonEnergy a h c l) <
      conversionEfficiency stored q (molarPhotonEnergy a h c r) :=
  div_lt_div_of_pos_left hs (mul_pos hq (molarPhotonEnergy_pos ha hh hc (hl.trans hlr)))
    (mul_lt_mul_of_pos_left (div_lt_div_of_pos_left (mul_pos (mul_pos ha hh) hc) hl hlr) hq)

/-- Any excess absorption strictly reduces the efficiency at fixed positive output. -/
theorem efficiency_strictAnti_absorption {stored energy q r : ℝ}
    (hs : 0 < stored) (he : 0 < energy) (hq : 0 < q) (hqr : q < r) :
    conversionEfficiency stored r energy < conversionEfficiency stored q energy :=
  div_lt_div_of_pos_left hs (mul_pos hq he) (mul_lt_mul_of_pos_right hqr he)

/-- At each wavelength the joint minimum absorption attains the best efficiency.
The real-valued photon budget allows fractional molar uptake. -/
theorem optimal_efficiency_at_wavelength {w p e a h c l g extra : ℝ}
    (ho : WaterOxidation 1 w p e) (ha : 0 < a) (hh : 0 < h) (hc : 0 < c)
    (hl : 0 < l) (hg : 0 < g) (hx : 0 ≤ extra) :
    let E := molarPhotonEnergy a h c l
    IsGreatest {η : ℝ | ∃ q, PhotonBudget e extra q ∧ 2 * g ≤ q * E ∧
      η = conversionEfficiency (2 * g) q E}
      (min 1 (2 * g / ((8 + extra) * E))) := by
  intro E
  have he : 0 < E := molarPhotonEnergy_pos ha hh hc hl
  have hm := (jointPhotonMinimum (g := g) (extra := extra) ho he).1
  constructor
  · refine ⟨_, hm.1, hm.2, le_antisymm ?_
      (conversionEfficiency_le_jointCap ho hm.1 hx hg.le he hm.2)⟩
    unfold conversionEfficiency
    rcases le_total (2 * g / E) (8 + extra) with hq | hq
    · rw [max_eq_left hq]
      exact min_le_right _ _
    · rw [max_eq_right hq, div_mul_cancel₀ _ he.ne',
        div_self (mul_pos (by norm_num) hg).ne']
      exact min_le_left _ _
  · rintro η ⟨q, hb, hd, rfl⟩
    exact conversionEfficiency_le_jointCap ho hb hx hg.le he hd

end

end FormalChem.Biochemistry.PhotosyntheticQuantumRequirement
