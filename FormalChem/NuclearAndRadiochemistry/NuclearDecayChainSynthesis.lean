module

public import Chemlib.Foundations.Units
public import FormalChem.NuclearAndRadiochemistry.BetaDecayEnergetics
public import FormalChem.NuclearAndRadiochemistry.BetheWeizsackerMassFormula
public import FormalChem.NuclearAndRadiochemistry.DecayHeat
public import FormalChem.NuclearAndRadiochemistry.FissionProductYields
public import FormalChem.NuclearAndRadiochemistry.IsochronDating
public import FormalChem.NuclearAndRadiochemistry.MossbauerRecoilFreeFraction
public import FormalChem.NuclearAndRadiochemistry.NeutronActivationAnalysis
public import FormalChem.NuclearAndRadiochemistry.NuclearFissionEnergetics
public import FormalChem.NuclearAndRadiochemistry.NuclearShellModel
public import FormalChem.NuclearAndRadiochemistry.PositronAnnihilationPairProduction
public import FormalChem.NuclearAndRadiochemistry.RadiationDoseShielding
public import FormalChem.NuclearAndRadiochemistry.RadioactiveCountingStatistics
public import FormalChem.NuclearAndRadiochemistry.RadiochemicalYield
public import FormalChem.NuclearAndRadiochemistry.ReactionQValueThreshold

/-!
# Nuclear energy balances and decay measurements

## Physical scope

Masses in the beta and shell comparisons are expressed in energy units. The isobar
comparison assumes the neutral-atom convention and annihilation at rest. Shell energies
are measured relative to the free particle continuum. The binary yield calculation
uses a common deposited energy and decay constant for the two fragments at shutdown.
The dating sample is closed. The detector sees a cooled source through constant
chemical recovery and efficiency, with nonextending dead time. Shielding refers to
the unscattered component of a Gaussian elastic line.

## Physical Scope
- Quantities use the units and types declared by this module.
- Positivity and regularity hypotheses mark its admissible regime.
- Equations follow the stated coordinates and constitutive conventions.
- Results cover the finite or asymptotic regime in their hypotheses.
- Behavior outside those hypotheses is not inferred by these results.
-/

@[expose] public section

namespace FormalChem.NuclearAndRadiochemistry.NuclearDecayChainSynthesis

open BetaDecayEnergetics BetheWeizsackerMassFormula PositronAnnihilationPairProduction
open Chemlib.NuclearAndRadiochemistry.IsotopeAndStability

/-- Including both annihilation photons restores the complete isobaric mass difference. -/
theorem positron_energy_balance {c : Coefficients}
    (h : BetheWeizsackerMassFormula.BetheWeizsackerMassModel c) {A : ℕ} (hA : 0 < A)
    (z : ℕ) (mH mn parent daughter m : ℝ) {p q : Momentum} (ha : RestAnnihilation m p q)
    (hp : atom parent m (z + 1) = atomicMass c mH mn A (z + 1))
    (hd : atom daughter m z = atomicMass c mH mn A z) :
    let v := betaStableZ A c.coulomb c.asymmetry mH mn
    release parent (daughter + m) + ‖p‖ + ‖q‖ =
      curvature c A * ((((z + 1 : ℕ) : ℝ) - v) ^ 2 - ((z : ℝ) - v) ^ 2) -
        (pairingTerm c A (z + 1) - pairingTerm c A z) := by
  obtain ⟨h₁, h₂⟩ := rest_photon_energies ha
  rw [betaPlus_atomic parent daughter m z, hp, hd, h₁, h₂,
    atomicMass_valley_difference h mH mn hA]
  ring

open ReactionQValueThreshold

open NuclearFissionEnergetics in
/-- For a symmetric split the sign of the reaction energy is fixed by total binding gain. -/
theorem fission_exothermic_iff (p n Z N parent daughter : ℝ) {c : ℝ} (hc : c ≠ 0) :
    0 < releasedEnergy parent (2 * daughter) c ↔
      binding p n Z N parent < 2 * binding p n (Z / 2) (N / 2) daughter := by
  rw [releasedEnergy_eq_massDifference, release_eq_binding_gain p n Z N,
    mul_pos_iff_of_pos_right (sq_pos_of_ne_zero hc), sub_pos]

open NuclearShellModel in
/-- Two consecutive capture Q values differ by the single-particle shell gap. -/
theorem capture_gap (e : ℕ → ℝ) (i : ℕ) :
    releasedEnergy (groundEnergy e i) (groundEnergy e (i + 1)) 1 -
      releasedEnergy (groundEnergy e (i + 1)) (groundEnergy e (i + 2)) 1 =
        e (i + 1) - e i := by
  simpa only [releasedEnergy_eq_massDifference, one_pow, mul_one, separation]
    using separation_energy_jump e i

open Chemlib.Foundations.Units DecayHeat FissionProductYields

/-- Binary normalized yields give twice the single-fragment thermal power at shutdown. -/
theorem binary_shutdown_power {E : Type*} (events : Finset E) (w : E → ℝ)
    (l r : E → ℕ) (bins : Finset ℕ) (hc : ∀ e ∈ events, l e ∈ bins ∧ r e ∈ bins)
    (hw : ∑ e ∈ events, w e = 1) (energy : Quantity Energy) (rate : Quantity Frequency)
    (N : ↥bins → ℝ → ℝ) (hN : ∀ a, N a 0 = massYield events w l r a) :
    heatPower (fun _ => energy.value) (fun _ => rate.value) N 0 =
      2 * (Quantity.cast (by dim_eq) (energy * rate) : Quantity Power).value := by
  simp only [heatPower, hN, ← Finset.mul_sum, Quantity.cast_value, Quantity.mul_value]
  have hy : (∑ i : ↥bins, massYield events w l r i) = 2 :=
    (Finset.sum_attach bins (massYield events w l r)).trans (sum_massYield events w l r bins hc hw)
  rw [hy]
  ring

open IsochronDating in
/-- Integrated single-parent heating measures the daughter excess in a closed sample. -/
theorem heat_of_ingrowth {rate t : ℝ} (s : Sample rate) (energy : ℝ) (ht : 0 ≤ t) :
    (∫ u in (0 : ℝ)..t, heatPower (fun _ : Unit => energy) (fun _ => rate)
      (fun _ => s.parent) u) = energy * (s.parent t * (Real.exp (rate * t) - 1)) := by
  have h : Decays (fun _ : Unit => rate) (fun _ => s.parent) := by
    intro i u hu
    simpa only [neg_mul] using s.parent_law u hu
  rw [integrated_heat_inventory_loss h _ ht, ← daughter_ingrowth s ht]
  simp only [Fintype.sum_unique]
  congr 1
  linarith [total_inventory_conserved s ht]

open NeutronActivationAnalysis RadiochemicalYield RadioactiveCountingStatistics in
/-- Undoing dead time, detection losses and recovery gives the delayed activation signal. -/
theorem corrected_activation {src lam t d dead obs rec eff : ℝ} {irr cooled : ℝ → ℝ}
    (hi : Balance src lam irr) (hf : irr 0 = 0) (hc : Balance 0 lam cooled)
    (hs : cooled 0 = irr t) (ht : 0 ≤ t) (hd : 0 ≤ d) (hr : 0 < rec) (he : 0 < eff)
    (hdead : 0 < dead) (ho : obs < 1 / dead)
    (hn : 0 ≤ countRate (src * saturationFactor lam t) lam d rec eff)
    (hm : NonextendingReading (countRate (src * saturationFactor lam t) lam d rec eff)
      dead obs) :
    obs / (1 - obs * dead) / eff / rec = NeutronActivationAnalysis.activity lam cooled d := by
  rw [← (nonparalysableCorrection hn hdead ho).mp hm, trueActivity_of_measured hr he,
    delayed_activity hi hf hc hs ht hd, Chemlib.NuclearAndRadiochemistry.RadiocarbonDating.activity,
    neg_mul]

open MossbauerRecoilFreeFraction RadiationDoseShielding in
/-- Neither elastic selection nor primary attenuation increases the incident line rate. -/
theorem elastic_rate_bound {T : ℝ → ℝ} {mu x rate k v : ℝ} (h : HomogeneousRemoval T mu)
    (hm : 0 ≤ mu) (hx : 0 ≤ x) (hr : 0 ≤ rate) (hv : 0 ≤ v) :
    shieldedRate (rate * recoilFreeFraction k v) (T x) 0 ≤ rate := by
  have ht := transmission_bounds h hm hx
  have hf : recoilFreeFraction k v ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (sq_nonneg _) hv))
  rw [shieldedRate, zero_mul, add_zero]
  exact (mul_le_of_le_one_right (mul_nonneg hr (Real.exp_pos _).le) ht.2).trans
    (mul_le_of_le_one_right hr hf)

end FormalChem.NuclearAndRadiochemistry.NuclearDecayChainSynthesis
