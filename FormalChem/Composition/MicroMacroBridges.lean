module

public import Chemlib.ChemicalEngineering.HenryLaw
public import Chemlib.Foundations.Units
public import Chemlib.Kinetics.ArrheniusLaw
public import Chemlib.Kinetics.MassAction
public import Chemlib.PolymerAndSoftMatter.OsmoticVirial
public import Chemlib.SurfaceAndCatalysis.EyringTST
public import Chemlib.SurfaceAndCatalysis.LangmuirIsotherm

/-!
# Microscopic energies, kinetic balance and solution thermodynamics

Arrhenius rates determine single-site occupancy, and a shared transition state gives
channel balance for mass-action fluxes. The Flory–Huggins lattice free energy connects
to the solvent osmotic pressure and the solute infinite-dilution standard-state shift.

## Physical Scope
- Quantities use the units and types declared by this module.
- Positivity and regularity hypotheses mark its admissible regime.
- Equations follow the stated coordinates and constitutive conventions.
- Results cover the finite or asymptotic regime in their hypotheses.
- Behavior outside those hypotheses is not inferred by these results.
-/

@[expose] public section

namespace FormalChem.Composition.MicroMacroBridges

open Filter Set
open scoped Topology BigOperators
open Chemlib.StatisticalMechanics.BoltzmannGibbs (boltz boltz_pos boltz_ratio)

noncomputable section

section Adsorption
open Chemlib.SurfaceAndCatalysis.LangmuirIsotherm
open Chemlib.Kinetics.ArrheniusLaw (arrhenius arrhenius_pos)

/-- Arrhenius adsorption is per unit pressure, with reference pressure `p₀`. -/
def langmuirModelOfArrhenius (ν Ea Ed R T nMax p p₀ : ℝ)
    (hν : 0 < ν) (hn : 0 < nMax) (hp : 0 < p) (hp₀ : 0 < p₀) : LangmuirParameters where
  ka := arrhenius ν Ea R T / p₀
  ka_pos := div_pos (arrhenius_pos hν) hp₀
  kd := arrhenius ν Ed R T
  kd_pos := arrhenius_pos hν
  nMax := nMax
  nMax_pos := hn
  p := p
  p_pos := hp

/-- Specialize both activation factors to the SI molar gas constant at temperature `T`. -/
def langmuirModelOfArrheniusSI (ν Ea Ed T nMax p p₀ : ℝ)
    (hν : 0 < ν) (hT : 0 < T) (hn : 0 < nMax) (hp : 0 < p) (hp₀ : 0 < p₀) :
    LangmuirParameters :=
  let state := Chemlib.Foundations.Units.thermalStateOf T hT
  langmuirModelOfArrhenius ν Ea Ed state.R state.T nMax p p₀ hν hn hp hp₀

/-- Agreement of the kinetic and single-site Boltzmann coverages. -/
theorem langmuir_kinetic_eq_singleSite_boltzmann
    {ν Ea Ed R T p p₀ eps μ μ₀ : ℝ}
    (hν : 0 < ν) (hR : 0 < R) (hT : 0 < T) (hp : 0 < p) (hp₀ : 0 < p₀)
    (hμ : μ = μ₀ + (R * T) * Real.log (p / p₀))
    (hbind : μ₀ - eps = Ed - Ea) :
    let ka := arrhenius ν Ea R T / p₀
    let kd := arrhenius ν Ed R T
    coverage (langmuirK ka kd) p =
      boltz (1 / (R * T)) (singleSiteGrandEnergy eps μ) true := by
  dsimp only
  rw [singleSite_boltzmann_eq_coverage (one_div_pos.mpr (mul_pos hR hT)) hp₀ hp
    (by simpa using hμ), hbind]
  congr 1
  have hexp : 1 / (R * T) * (Ed - Ea) = -(Ea / (R * T)) - -(Ed / (R * T)) := by ring
  rw [langmuirK, arrhenius, arrhenius, hexp, Real.exp_sub]
  field_simp [hν.ne', hp₀.ne', Real.exp_ne_zero]

end Adsorption

section ReactionChannels
open Chemlib.Kinetics
open Chemlib.SurfaceAndCatalysis.EyringTST (gibbsRate detailed_balance)

variable {S C R : Type*} [Fintype S] [Fintype C] [Fintype R]
  [DecidableEq S] [DecidableEq C] [DecidableEq R]

/-- Additive species energy of one complex with its stoichiometric multiplicities. -/
def complexEnergy (N : ReactionNetwork S C R) (E_S : S → ℝ) (c : C) : ℝ :=
  ∑ i : S, (N.complexVec c i : ℝ) * E_S i

/-- Exponential form of a complex monomial. -/
theorem monomial_exp_eq_exp_complexEnergy (N : ReactionNetwork S C R)
    (β : ℝ) (E_S : S → ℝ) (c : C) :
    monomial (N.complexVec c) (fun i => Real.exp (-(β * E_S i))) =
      Real.exp (-(β * complexEnergy N E_S c)) := by
  simp only [monomial, ← Real.exp_natCast_mul, ← Real.exp_sum, complexEnergy,
    Finset.mul_sum, ← Finset.sum_neg_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Stoichiometric energy differences imply detailed balance. -/
theorem detailedBalance_of_stoichiometric_energies (N : ReactionNetwork S C R)
    (β : ℝ) (E_S : S → ℝ) (k : Rates R) (rev : R → R)
    (hinv : Function.Involutive rev)
    (hsrc : ∀ r, N.source (rev r) = N.target r)
    (htgt : ∀ r, N.target (rev r) = N.source r)
    (hrev : ∀ r, k r * Real.exp (-(β * complexEnergy N E_S (N.source r))) =
      k (rev r) * Real.exp (-(β * complexEnergy N E_S (N.target r)))) :
    N.IsChannelDetailedBalanced rev k (fun i => Real.exp (-(β * E_S i))) := by
  refine ⟨fun i => Real.exp_pos _, hinv, fun r => ⟨hsrc r, htgt r, ?_⟩⟩
  simpa only [monomial_exp_eq_exp_complexEnergy] using hrev r

/-- Forward and reverse barriers are measured from their respective source complexes. -/
theorem detailedBalance_of_eyring_saddle (N : ReactionNetwork S C R) {kB h R_gas T : ℝ}
    (hkB : 0 < kB) (hh : 0 < h) (hR : 0 < R_gas) (hT : 0 < T)
    (E_S : S → ℝ) (saddle : R → ℝ) (rev : R → R)
    (hinv : Function.Involutive rev)
    (hsrc : ∀ r, N.source (rev r) = N.target r)
    (htgt : ∀ r, N.target (rev r) = N.source r)
    (hsaddle : ∀ r, saddle (rev r) = saddle r) :
    let k : Rates R := fun r => gibbsRate kB h R_gas T (saddle r - complexEnergy N E_S (N.source r))
    N.IsChannelDetailedBalanced rev k (fun i => Real.exp (-(1 / (R_gas * T) * E_S i))) := by
  apply detailedBalance_of_stoichiometric_energies N _ E_S _ rev hinv hsrc htgt
  intro r
  let a := complexEnergy N E_S (N.source r)
  let b := complexEnergy N E_S (N.target r)
  rw [hsaddle, hsrc]
  have hratio := detailed_balance hkB hh hT hR (saddle r) a b
  have hpos : 0 < gibbsRate kB h R_gas T (saddle r - b) := by unfold gibbsRate; positivity
  have hweight : -(b - a) / (R_gas * T) + -(1 / (R_gas * T) * a) =
      -(1 / (R_gas * T) * b) := by ring
  rw [(div_eq_iff hpos.ne').mp hratio, mul_right_comm, ← Real.exp_add, hweight, mul_comm]

/-- Boltzmann detailed balance for unit complexes. -/
theorem detailedBalance_boltz_of_unitComplexes {S C R : Type*}
    [Fintype S] [Nonempty S] [Fintype C] [Fintype R]
    [DecidableEq S] [DecidableEq C] [DecidableEq R] (N : ReactionNetwork S C R)
    {β : ℝ} (hβ : 0 < β) (E_S : S → ℝ)
    (speciesOf : C → S) (hunit : ∀ c, N.complexVec c = Pi.single (speciesOf c) 1)
    (k : Rates R) (rev : R → R)
    (hinv : Function.Involutive rev)
    (hsrc : ∀ r, N.source (rev r) = N.target r)
    (htgt : ∀ r, N.target (rev r) = N.source r)
    (hrev : ∀ r, k r * Real.exp (-(β * E_S (speciesOf (N.source r)))) =
      k (rev r) * Real.exp (-(β * E_S (speciesOf (N.target r))))) :
    N.IsChannelDetailedBalanced rev k (boltz β E_S) := by
  have hmono (c : C) : monomial (N.complexVec c) (boltz β E_S) = boltz β E_S (speciesOf c) := by
    rw [monomial, hunit, Finset.prod_eq_single (speciesOf c)]
    · simp
    · intro i _ hi
      simp [Pi.single_eq_of_ne hi]
    · simp
  refine ⟨boltz_pos β E_S hβ, hinv, fun r => ⟨hsrc r, htgt r, ?_⟩⟩
  let i := speciesOf (N.source r)
  let j := speciesOf (N.target r)
  rw [hmono, hmono]
  change k r * boltz β E_S i = k (rev r) * boltz β E_S j
  have hratio := boltz_ratio β E_S hβ i j
  rw [show -(β * (E_S i - E_S j)) = -(β * E_S i) - -(β * E_S j) by ring,
    Real.exp_sub] at hratio
  apply (div_left_inj₀ (boltz_pos β E_S hβ j).ne').mp
  rw [mul_div_assoc, hratio, ← mul_div_assoc, hrev r]
  dsimp only [j]
  field_simp [Real.exp_ne_zero, (boltz_pos β E_S hβ _).ne']

end ReactionChannels

section LatticeSolutions
open Chemlib.PolymerAndSoftMatter.FloryHuggins
open Chemlib.PolymerAndSoftMatter.OsmoticVirial
open Chemlib.ChemicalEngineering.HenryLaw (henryConstant)

/-- The finite lattice supplies the free energy; the derivative is the continuum one. -/
theorem finiteLattice_osmoticPressure_tendsto
    (m : Chemlib.PolymerAndSoftMatter.OsmoticVirial.OsmoticVirialModel)
    {N ns0 np0 : ℕ} {cEff : ℝ} (hN : 0 < N) (hns : 0 < ns0) (hnp : 0 < np0) (hcEff : 0 < cEff)
    (hchain : (N : ℝ) = chainSites m) :
    let φ : ℝ := ((N * np0 : ℕ) : ℝ) / ((ns0 + N * np0 : ℕ) : ℝ)
    let c : ℝ := φ / m.vBar
    Tendsto
      (fun k : ℕ => -(m.R * m.T / m.V1) *
        (finiteLatticeFreeEnergy N ns0 np0 cEff m.χ k -
          φ * deriv (mixingFreeEnergy (N : ℝ) m.χ) φ))
      atTop (𝓝 (osmoticPressure m c)) := by
  intro φ c
  have hφ : φ ∈ Ioo 0 1 := by
    dsimp [φ]
    constructor
    · positivity
    · apply (div_lt_one (by positivity)).mpr
      exact_mod_cast Nat.lt_add_of_pos_left hns
  have hconc : m.vBar * c = φ := by dsimp [c]; field_simp [m.vBar_pos.ne']
  rw [osmoticPressure, hconc, ← hchain, solventPotential_eq_freeEnergy_sub (by positivity) hφ]
  exact ((floryHuggins_freeEnergy_thermodynamic_limit (χ := m.χ) hN hns hnp hcEff).sub_const
    (φ * deriv (mixingFreeEnergy (N : ℝ) m.χ) φ)).const_mul _

/-- Curvature at infinite dilution in mass-concentration coordinates. The cubic tail for
positive concentrations is bounded by `OsmoticVirial.osmoticPressure_remainder_bound`. -/
theorem osmoticPressure_secondDeriv_zero
    (m : Chemlib.PolymerAndSoftMatter.OsmoticVirial.OsmoticVirialModel) :
    HasDerivAt (deriv (osmoticPressure m)) (2 * m.R * m.T * secondVirial m) 0 := by
  let slope (x : ℝ) := -(m.R * m.T / m.V1) * (-m.vBar / (1 - m.vBar * x) +
    (1 - 1 / chainSites m) * m.vBar + 2 * m.χ * m.vBar ^ 2 * x)
  have hlocal : deriv (osmoticPressure m) =ᶠ[𝓝 0] slope := by
    have hnear : ∀ᶠ x : ℝ in 𝓝 0, 1 - m.vBar * x ≠ 0 :=
      (show Continuous (fun x : ℝ => 1 - m.vBar * x) by fun_prop).continuousAt.eventually_ne
        (by simp)
    filter_upwards [hnear] with x hx
    have hv := (hasDerivAt_id x).const_mul m.vBar
    have hlog := (hv.const_sub 1).log hx
    apply (((hlog.add (hv.const_mul (1 - 1 / chainSites m))).add
      ((hv.pow 2).const_mul m.χ)).const_mul (-(m.R * m.T / m.V1))).deriv.trans
    dsimp [slope]
    ring
  have hden := ((hasDerivAt_id (0 : ℝ)).const_mul m.vBar).const_sub 1
  have hquot := (hasDerivAt_const (0 : ℝ) (-m.vBar)).fun_div hden
    (by simp : 1 - m.vBar * 0 ≠ 0)
  have hs := (((hquot.add_const ((1 - 1 / chainSites m) * m.vBar)).add
    ((hasDerivAt_id (0 : ℝ)).const_mul (2 * m.χ * m.vBar ^ 2))).const_mul (-(m.R * m.T / m.V1)))
  apply (hs.congr_of_eventuallyEq hlocal).congr_deriv
  simp [secondVirial]
  ring

/-- Taylor remainder bound written directly in terms of the zero-concentration curvature
`deriv (deriv (osmoticPressure m)) 0 = 2 * m.R * m.T * secondVirial m`, consuming
`OsmoticVirial.osmoticPressure_remainder_bound`. -/
theorem osmoticPressure_taylor_remainder_bound
    (m : Chemlib.PolymerAndSoftMatter.OsmoticVirial.OsmoticVirialModel)
    {c : ℝ} (hc : 0 ≤ c) (hφ : m.vBar * c < 1) :
    |osmoticPressure m c - idealPressure m c -
        (deriv (deriv (osmoticPressure m)) 0 / 2) * c ^ 2| ≤
      (m.R * m.T / m.V1) * (m.vBar * c) ^ 3 / (1 - m.vBar * c) := by
  have h2 : deriv (deriv (osmoticPressure m)) 0 / 2 = m.R * m.T * secondVirial m := by
    rw [(osmoticPressure_secondDeriv_zero m).deriv]
    ring
  rw [h2]
  exact osmoticPressure_remainder_bound m hc hφ

/-- Dimensionless solute chemical potential per polymer chain. -/
def solutePotential (N χ φ : ℝ) : ℝ :=
  Real.log φ + (1 - N) * (1 - φ) + N * χ * (1 - φ) ^ 2

/-- Solute chemical potential in terms of free energy. -/
theorem solutePotential_eq_freeEnergy_add {N χ φ : ℝ} (hN : 0 < N) (hφ : φ ∈ Ioo 0 1) :
    solutePotential N χ φ =
      N * mixingFreeEnergy N χ φ + N * (1 - φ) * deriv (mixingFreeEnergy N χ) φ := by
  rw [(hasDerivAt_fhFreeEnergy (χ := χ) hN hφ).deriv]
  unfold solutePotential mixingFreeEnergy fhDeriv1 mixingFreeEnergyDeriv1
  field_simp [hN.ne']
  ring

/-- Excess part of the solute chemical potential. -/
def soluteExcessPotential (R T N χ φ : ℝ) : ℝ :=
  R * T * (solutePotential N χ φ - Real.log φ)

/-- The excess potential vanishes at dilution. -/
theorem soluteExcessPotential_tendsto_zero (R T N χ : ℝ) :
    Tendsto (fun φ => soluteExcessPotential R T N χ φ) (𝓝[>] 0)
      (𝓝 (R * T * (1 - N + N * χ))) := by
  have h : Continuous (fun φ : ℝ => R * T * ((1 - N) * (1 - φ) + N * χ * (1 - φ) ^ 2)) := by
    fun_prop
  simpa [soluteExcessPotential, solutePotential, add_assoc] using
    (h.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto

/-- Henry constant from the lattice excess term. -/
theorem henryConstant_of_lattice_excess {R T pRef gas pureLiq liq N χ : ℝ}
    (hR : 0 < R) (hT : 0 < T)
    (hstd : liq - pureLiq = R * T * (1 - N + N * χ)) :
    henryConstant R T pRef gas liq =
      henryConstant R T pRef gas pureLiq * Real.exp (1 - N + N * χ) := by
  unfold henryConstant Chemlib.Thermodynamics.ChemicalPotential.partitionConstant
  rw [mul_assoc, ← Real.exp_add]
  congr 2
  field_simp [hR.ne', hT.ne']
  linarith only [hstd]

end LatticeSolutions
end
end FormalChem.Composition.MicroMacroBridges
