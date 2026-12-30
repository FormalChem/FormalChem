/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE
Authors: FormalChem Contributors
-/
module
public import FormalChem

/-!
Transport witnesses for the v0.33.0 Chemlib migration.
Each theorem exposes the locked declaration type at both endpoints.
-/
@[expose] public section
universe u v w x

open Lean Elab Term Meta

private meta def legacyNameFromString (s : String) : Name :=
  s.splitOn "." |>.foldl (fun n part => .str n part) .anonymous

private meta def legacyNameMap : List (String × String) := [
  ("FormalChem.QuantumChemistry.MollerPlesset.fluctuation",
    "Legacy.FormalChem.QuantumChemistry.MollerPlesset.fluctuation"),
  ("FormalChem.QuantumChemistry.MollerPlesset.electronic",
    "Legacy.FormalChem.QuantumChemistry.MollerPlesset.electronic"),
  ("FormalChem.QuantumChemistry.MollerPlesset.series",
    "Legacy.FormalChem.QuantumChemistry.MollerPlesset.series"),
  ("FormalChem.QuantumChemistry.MollerPlesset.correlation",
    "Legacy.FormalChem.QuantumChemistry.MollerPlesset.correlation"),
  ("FormalChem.QuantumChemistry.MollerPlesset.integral",
    "Legacy.FormalChem.QuantumChemistry.MollerPlesset.integral"),
  ("FormalChem.QuantumChemistry.MollerPlesset.level",
    "Legacy.FormalChem.QuantumChemistry.MollerPlesset.level"),
  ("FormalChem.QuantumChemistry.MollerPlesset.ket",
    "Legacy.FormalChem.QuantumChemistry.MollerPlesset.ket"),
  ("FormalChem.QuantumChemistry.MollerPlesset.doubleIndex",
    "Legacy.FormalChem.QuantumChemistry.MollerPlesset.doubleIndex"),
  ("FormalChem.QuantumChemistry.MollerPlesset.fockOperator",
    "Legacy.FormalChem.QuantumChemistry.MollerPlesset.fockOperator"),
  ("FormalChem.QuantumChemistry.MollerPlesset.MollerPlessetReferenceModel.toHartreeFockSystem",
    "Legacy.FormalChem.QuantumChemistry.MollerPlesset.ModelAssumptions.toModelAssumptions"),
  ("Chemlib.SpectroscopyAndPhotochemistry.EinsteinCoefficients.Equilibrium",
    "Legacy.Chemlib.SpectroscopyAndPhotochemistry.EinsteinCoefficients.Equilibrium"),
  ("Chemlib.SpectroscopyAndPhotochemistry.EinsteinCoefficients.planckDensity",
    "Legacy.Chemlib.SpectroscopyAndPhotochemistry.EinsteinCoefficients.planckDensity"),
  ("Chemlib.SpectroscopyAndPhotochemistry.EinsteinCoefficients.planckPrefactor",
    "Legacy.Chemlib.SpectroscopyAndPhotochemistry.EinsteinCoefficients.planckPrefactor"),
  ("Chemlib.StatisticalMechanics.BrownianLangevin.variance",
    "Legacy.Chemlib.StatisticalMechanics.BrownianLangevin.variance"),
  ("Chemlib.StatisticalMechanics.BrownianLangevin.covariance",
    "Legacy.Chemlib.StatisticalMechanics.BrownianLangevin.covariance"),
  ("Chemlib.StatisticalMechanics.BrownianLangevin.diffusivity",
    "Legacy.Chemlib.StatisticalMechanics.BrownianLangevin.diffusivity"),
  ("FormalChem.StatisticalMechanics.KuboLinearResponse.mobility",
    "Legacy.FormalChem.StatisticalMechanics.KuboLinearResponse.mobility"),
  ("FormalChem.StatisticalMechanics.KuboLinearResponse.inverseTemperature",
    "Legacy.FormalChem.StatisticalMechanics.KuboLinearResponse.inverseTemperature"),
  ("FormalChem.ChemicalEngineering.TransportAndStoichiometryBridge.gasState",
    "Legacy.FormalChem.ChemicalEngineering.TransportAndStoichiometryBridge.gasState"),
  ("Chemlib.PolymerAndSoftMatter.RouseDynamics.spring",
    "Legacy.Chemlib.PolymerAndSoftMatter.RouseDynamics.spring"),
  ("Chemlib.PolymerAndSoftMatter.OsmoticVirial.chainSites",
    "Legacy.Chemlib.PolymerAndSoftMatter.OsmoticVirial.chainSites"),
  ("Chemlib.PolymerAndSoftMatter.OsmoticVirial.osmoticPressure",
    "Legacy.Chemlib.PolymerAndSoftMatter.OsmoticVirial.osmoticPressure"),
  ("Chemlib.PolymerAndSoftMatter.OsmoticVirial.secondVirial",
    "Legacy.Chemlib.PolymerAndSoftMatter.OsmoticVirial.secondVirial"),
  ("Chemlib.PolymerAndSoftMatter.OsmoticVirial.idealPressure",
    "Legacy.Chemlib.PolymerAndSoftMatter.OsmoticVirial.idealPressure"),
  ("FormalChem.Kinetics.OscillatoryInstability.BrusselatorNormalFormModel",
    "Legacy.Chemlib.Dynamics.Brusselator.ModelAssumptions"),
  ("Chemlib.Kinetics.Autocatalysis.lowerFold",
    "Legacy.Chemlib.Kinetics.Autocatalysis.lowerFold"),
  ("Chemlib.Kinetics.Autocatalysis.upperFold",
    "Legacy.Chemlib.Kinetics.Autocatalysis.upperFold"),
  ("Chemlib.Kinetics.Autocatalysis.radius",
    "Legacy.Chemlib.Kinetics.Autocatalysis.radius"),
  ("Chemlib.PolymerAndSoftMatter.GaussianChainSpring.density",
    "Legacy.Chemlib.PolymerAndSoftMatter.GaussianChainSpring.density"),
  ("Chemlib.PolymerAndSoftMatter.FreelyJointedChain.unitChain",
    "Legacy.Chemlib.PolymerAndSoftMatter.FreelyJointedChain.unitChain"),
  ("Chemlib.PolymerAndSoftMatter.GaussianChainSpring.GaussianChainModel.mk",
    "Legacy.Chemlib.PolymerAndSoftMatter.GaussianChainSpring.ModelAssumptions.mk"),
  ("FormalChem.PolymerAndSoftMatter.ZimmDynamics.ZimmDynamicsModel.mk",
    "Legacy.FormalChem.PolymerAndSoftMatter.ZimmDynamics.ModelAssumptions.mk"),
  ("Chemlib.QuantumChemistry.DegeneratePerturbation.splitModel",
    "Legacy.Chemlib.QuantumChemistry.DegeneratePerturbation.splitModel"),
  ("Chemlib.QuantumChemistry.PerturbationSeries.PerturbationModel.row",
    "Legacy.Chemlib.QuantumChemistry.PerturbationSeries.ModelAssumptions.row"),
  ("FormalChem.PolymerAndSoftMatter.RubberElasticity.strandDensity",
    "Legacy.FormalChem.PolymerAndSoftMatter.RubberElasticity.strandDensity"),
  ("FormalChem.PolymerAndSoftMatter.RubberElasticity.gasConstant",
    "Legacy.FormalChem.PolymerAndSoftMatter.RubberElasticity.gasConstant"),
  ("FormalChem.PolymerAndSoftMatter.RubberElasticity.networkEnergy",
    "Legacy.FormalChem.PolymerAndSoftMatter.RubberElasticity.networkEnergy"),
  ("FormalChem.PolymerAndSoftMatter.DepletionInteraction.pressure",
    "Legacy.FormalChem.PolymerAndSoftMatter.DepletionInteraction.pressure"),
  ("Chemlib.ChemicalEngineering.BubbleDewPoint.BubbleDewSystem",
    "Legacy.Chemlib.ChemicalEngineering.BubbleDewPoint.ModelAssumptions"),
  ("Chemlib.Kinetics.Autocatalysis.AutocatalysisModel",
    "Legacy.Chemlib.Kinetics.Autocatalysis.ModelAssumptions"),
  ("Chemlib.Dynamics.Brusselator.BrusselatorParameters",
    "Legacy.Chemlib.Dynamics.Brusselator.ModelAssumptions"),
  ("Chemlib.PolymerAndSoftMatter.FreelyJointedChain.FreelyJointedChainModel",
    "Legacy.Chemlib.PolymerAndSoftMatter.FreelyJointedChain.ModelAssumptions"),
  ("Chemlib.PolymerAndSoftMatter.OsmoticVirial.OsmoticVirialModel",
    "Legacy.Chemlib.PolymerAndSoftMatter.OsmoticVirial.ModelAssumptions"),
  ("Chemlib.PolymerAndSoftMatter.StokesEinstein.StokesEinsteinModel",
    "Legacy.Chemlib.PolymerAndSoftMatter.StokesEinstein.ModelAssumptions"),
  ("Chemlib.PolymerAndSoftMatter.GaussianChainSpring.GaussianChainModel",
    "Legacy.Chemlib.PolymerAndSoftMatter.GaussianChainSpring.ModelAssumptions"),
  ("Chemlib.QuantumChemistry.PerturbationSeries.PerturbationModel",
    "Legacy.Chemlib.QuantumChemistry.PerturbationSeries.ModelAssumptions"),
  ("Chemlib.QuantumChemistry.BrillouinTheorem.HartreeFockSystem",
    "Legacy.Chemlib.QuantumChemistry.BrillouinTheorem.ModelAssumptions"),
  ("Chemlib.SpectroscopyAndPhotochemistry.EinsteinCoefficients.EinsteinCoefficientSystem",
    "Legacy.Chemlib.SpectroscopyAndPhotochemistry.EinsteinCoefficients.ModelAssumptions"),
  ("Chemlib.StatisticalMechanics.BrownianLangevin.BrownianLangevinSystem",
    "Legacy.Chemlib.StatisticalMechanics.BrownianLangevin.ModelAssumptions"),
  ("Chemlib.Thermodynamics.FirstLawCycle.ProcessData",
    "Legacy.Chemlib.Thermodynamics.FirstLawCycle.ProcessData"),
  ("Chemlib.Thermodynamics.FirstLawCycle.workOn",
    "Legacy.Chemlib.Thermodynamics.FirstLawCycle.workOn"),
  ("FormalChem.Thermodynamics.CarnotTheorems.Cycle",
    "Legacy.FormalChem.Thermodynamics.CarnotTheorems.Cycle"),
  ("FormalChem.Thermodynamics.CarnotTheorems.rejectedHeat",
    "Legacy.FormalChem.Thermodynamics.CarnotTheorems.rejectedHeat"),
  ("FormalChem.Thermodynamics.CarnotTheorems.entropyProduction",
    "Legacy.FormalChem.Thermodynamics.CarnotTheorems.entropyProduction"),
  ("FormalChem.Thermodynamics.CarnotTheorems.efficiency",
    "Legacy.FormalChem.Thermodynamics.CarnotTheorems.efficiency"),
  ("FormalChem.Thermodynamics.CarnotTheorems.carnotEfficiency",
    "Legacy.FormalChem.Thermodynamics.CarnotTheorems.carnotEfficiency"),
  ("FormalChem.Thermodynamics.CarnotTheorems.refrigeratorCOP",
    "Legacy.FormalChem.Thermodynamics.CarnotTheorems.refrigeratorCOP"),
  ("FormalChem.Thermodynamics.CarnotTheorems.heatPumpCOP",
    "Legacy.FormalChem.Thermodynamics.CarnotTheorems.heatPumpCOP"),
  ("Chemlib.Thermodynamics.FirstLawCycle.CyclicProcessLaw",
    "Legacy.Chemlib.Thermodynamics.FirstLawCycle.ModelAssumptions"),
  ("Chemlib.Thermodynamics.VanDerWaals.VanDerWaalsParameters",
    "Legacy.Chemlib.Thermodynamics.VanDerWaals.ModelAssumptions"),
  ("Chemlib.Thermodynamics.EquationOfStateClass.MolarState",
    "Legacy.Chemlib.Thermodynamics.EquationOfStateQuantity.MolarState"),
  ("FormalChem.QuantumChemistry.MollerPlesset.MollerPlessetReferenceModel",
    "Legacy.FormalChem.QuantumChemistry.MollerPlesset.ModelAssumptions"),
  ("FormalChem.PolymerAndSoftMatter.RubberElasticity.RubberElasticityModel",
    "Legacy.FormalChem.PolymerAndSoftMatter.RubberElasticity.ModelAssumptions"),
  ("FormalChem.PolymerAndSoftMatter.FloryRehnerSwelling.FloryRehnerModel",
    "Legacy.FormalChem.PolymerAndSoftMatter.FloryRehnerSwelling.ModelAssumptions"),
  ("FormalChem.PolymerAndSoftMatter.ZimmDynamics.ZimmDynamicsModel",
    "Legacy.FormalChem.PolymerAndSoftMatter.ZimmDynamics.ModelAssumptions"),
  ("FormalChem.PolymerAndSoftMatter.ZimmDynamics.ZimmModeAssumptions",
    "Legacy.FormalChem.PolymerAndSoftMatter.ZimmDynamics.ZimmModeAssumptions")
]

private meta def legacyMapName (n : Name) : Name :=
  let s := n.toString
  match legacyNameMap.find? (fun (old, _) => (s == old) || (s.startsWith (old ++ ".") && (!s.endsWith ".mk" || old.startsWith "Chemlib."))) with
  | some (old, replacement) =>
      let mapped := replacement ++ s.drop old.length
      legacyNameFromString <|
        mapped.replace "ModelAssumptions.toFreelyJointedChainModel" "ModelAssumptions.toModelAssumptions"
          |>.replace "RubberElasticity.ModelAssumptions.toGaussianChainModel"
            "RubberElasticity.ModelAssumptions.toGaussianChain"
          |>.replace "FloryRehnerSwelling.ModelAssumptions.toNetworkModel"
            "FloryRehnerSwelling.ModelAssumptions.toNetwork"
  | none => n

private meta def legacyMapExpr (e : Expr) : Expr :=
  let rec go (e : Expr) : Expr :=
    match e with
    | .const n ls => .const (legacyMapName n) ls
    | .app f a => .app (go f) (go a)
    | .lam n ty body bi => .lam n (go ty) (go body) bi
    | .forallE n ty body bi => .forallE n (go ty) (go body) bi
    | .letE n ty value body nondep => .letE n (go ty) (go value) (go body) nondep
    | .mdata data body => .mdata data (go body)
    | .proj n i body => .proj n i (go body)
    | _ => e
  go e

syntax "legacy_type% " term : term

elab_rules : term
  | `(legacy_type% $term) => do
      let value ← elabTerm term none
      legacyMapExpr <$> inferType value

@[expose] public section
noncomputable section
open Chemlib.Foundations.Premises
open Chemlib.Foundations.Units
open Chemlib.QuantumChemistry.BrillouinTheorem
open Chemlib.QuantumChemistry.PerturbationSeries
open Chemlib.PolymerAndSoftMatter.RouseDynamics
namespace Legacy
structure Chemlib.ChemicalEngineering.BubbleDewPoint.ModelAssumptions (ι : Type*) [Fintype ι] where
  P : ℝ
  x : ι → ℝ
  y : ι → ℝ
  sat : ι → ℝ
  partialP : ι → ℝ
  pressure_pos : 0 < P
  sat_pos : ∀ i, 0 < sat i
  liquid_nonneg : ∀ i, 0 ≤ x i
  vapor_nonneg : ∀ i, 0 ≤ y i
  liquid_sum : ∑ i, x i = 1
  vapor_sum : ∑ i, y i = 1
  raoult : ∀ i, partialP i = x i * sat i
  dalton : ∀ i, partialP i = y i * P
structure Chemlib.Kinetics.Autocatalysis.ModelAssumptions where
  rate : ℝ
  total : ℝ
  gain : ℝ
  loss : ℝ
  rate_pos : 0 < rate
  total_pos : 0 < total
  gain_pos : 0 < gain
  loss_pos : 0 < loss
  bistable : 3 * loss < gain ^ 2
structure Chemlib.Dynamics.Brusselator.ModelAssumptions where
  A : ℝ
  B : ℝ
  A_pos : 0 < A
  B_pos : 0 < B
structure Chemlib.PolymerAndSoftMatter.FreelyJointedChain.ModelAssumptions where
  segments : ℕ
  segments_pos : 0 < segments
  length : ℝ
  length_pos : 0 < length
structure Chemlib.PolymerAndSoftMatter.OsmoticVirial.ModelAssumptions extends _root_.Chemlib.Foundations.Premises.ThermalState where
  Mn : ℝ
  V1 : ℝ
  vBar : ℝ
  χ : ℝ
  Mn_pos : 0 < Mn
  V1_pos : 0 < V1
  vBar_pos : 0 < vBar
structure Chemlib.PolymerAndSoftMatter.StokesEinstein.ModelAssumptions extends _root_.Chemlib.Foundations.Premises.PositiveTemperature where
  k : ℝ
  k_pos : 0 < k
  eta : ℝ
  eta_pos : 0 < eta
  a : ℝ
  a_pos : 0 < a
  kappa : ℝ
  kappa_pos : 0 < kappa
structure Chemlib.PolymerAndSoftMatter.GaussianChainSpring.ModelAssumptions extends
    _root_.Legacy.Chemlib.PolymerAndSoftMatter.FreelyJointedChain.ModelAssumptions,
    _root_.Chemlib.Foundations.Premises.BoltzmannConstant where
  internalEnergy : ℝ
structure Chemlib.Thermodynamics.EquationOfStateQuantity.MolarState {M : Type*}
    [_root_.Chemlib.Thermodynamics.EquationOfStateClass.EquationOfState M] (m : M) where
  t : Quantity (base .temperature)
  v : Quantity MolarVolume
  ht : 0 < t.value
  hv : _root_.Chemlib.Thermodynamics.EquationOfStateClass.EquationOfState.minVolume m < v.value
structure Chemlib.Thermodynamics.FirstLawCycle.ProcessData (State : Type*) where
  Path : State → State → Type*
  append : {a b c : State} → Path a b → Path b c → Path a c
  heat : {a b : State} → Path a b → ℝ
  workBy : {a b : State} → Path a b → ℝ
structure Chemlib.QuantumChemistry.PerturbationSeries.ModelAssumptions (n : ℕ) where
  base : ℝ
  level : Fin n → ℝ
  simple : ∀ i, level i ≠ base
  diagonal : ℝ
  coupling : Fin n → ℂ
  block : Matrix (Fin n) (Fin n) ℂ
  hermitian : block.IsHermitian
structure Chemlib.QuantumChemistry.BrillouinTheorem.ModelAssumptions (n m : ℕ) where
  H : _root_.Chemlib.QuantumChemistry.BrillouinTheorem.Hamiltonian n m
  symmetric : ∀ x y, H x y = H y x
  h : Matrix (_root_.Chemlib.QuantumChemistry.BrillouinTheorem.Orb n m)
      (_root_.Chemlib.QuantumChemistry.BrillouinTheorem.Orb n m) ℝ
  g : _root_.Chemlib.QuantumChemistry.BrillouinTheorem.Orb n m →
      _root_.Chemlib.QuantumChemistry.BrillouinTheorem.Orb n m →
      _root_.Chemlib.QuantumChemistry.BrillouinTheorem.Orb n m →
      _root_.Chemlib.QuantumChemistry.BrillouinTheorem.Orb n m → ℝ
  rule : ∀ a r, _root_.Chemlib.QuantumChemistry.BrillouinTheorem.coupling H a r =
    _root_.Chemlib.QuantumChemistry.BrillouinTheorem.fock h g (.inl a) (.inr r)
  hermitian : Matrix.IsHermitian (_root_.Chemlib.QuantumChemistry.BrillouinTheorem.fock h g)
  stationary : ∀ a r, HasDerivAt (_root_.Chemlib.QuantumChemistry.BrillouinTheorem.energy H a r) 0 0
structure Chemlib.SpectroscopyAndPhotochemistry.EinsteinCoefficients.ModelAssumptions
    extends _root_.Chemlib.Foundations.Premises.PlanckConstant,
      _root_.Chemlib.Foundations.Premises.BoltzmannConstant where
  nu : ℝ
  c : ℝ
  g1 : ℝ
  g2 : ℝ
  nu_pos : 0 < nu
  c_pos : 0 < c
  g1_pos : 0 < g1
  g2_pos : 0 < g2
structure Chemlib.StatisticalMechanics.BrownianLangevin.ModelAssumptions extends
    _root_.Chemlib.Foundations.Premises.PositiveTemperature where
  k : ℝ
  m : ℝ
  γ : ℝ
  Γ : ℝ
  k_pos : 0 < k
  m_pos : 0 < m
  γ_pos : 0 < γ
  moment : ℝ → ℝ
  moment_ode : ∀ t, HasDerivAt moment (-2 * γ * moment t + 2 * Γ) t
  equilibrium : ∀ t, moment t = k * T / m
structure Chemlib.Thermodynamics.FirstLawCycle.ModelAssumptions {State : Type*}
    (P : _root_.Legacy.Chemlib.Thermodynamics.FirstLawCycle.ProcessData State) : Prop where
  accessible : ∀ a b, Nonempty (P.Path a b)
  heat_append : ∀ {a b c} (p : P.Path a b) (q : P.Path b c),
    P.heat (P.append p q) = P.heat p + P.heat q
  workBy_append : ∀ {a b c} (p : P.Path a b) (q : P.Path b c),
    P.workBy (P.append p q) = P.workBy p + P.workBy q
  cycle_balance : ∀ {a} (p : P.Path a a), P.heat p = P.workBy p
structure Chemlib.Thermodynamics.VanDerWaals.ModelAssumptions (a b R : ℝ) : Prop where
  attraction_pos : 0 < a
  excludedVolume_pos : 0 < b
  gasConstant_pos : 0 < R
structure FormalChem.QuantumChemistry.MollerPlesset.ModelAssumptions (n m : ℕ)
    extends toModelAssumptions : _root_.Legacy.Chemlib.QuantumChemistry.BrillouinTheorem.ModelAssumptions n m where
  ε : _root_.Chemlib.QuantumChemistry.BrillouinTheorem.Orb n m → ℝ
  canonical : _root_.Chemlib.QuantumChemistry.BrillouinTheorem.fock h g = Matrix.diagonal ε
  one : Fin n → _root_.FormalChem.QuantumChemistry.MollerPlesset.Excitation n m → ℝ
  two : _root_.FormalChem.QuantumChemistry.MollerPlesset.Pair n →
    _root_.FormalChem.QuantumChemistry.MollerPlesset.Excitation n m → ℝ
  localRow : ∀ x, H (_root_.FormalChem.QuantumChemistry.MollerPlesset.ket none)
      (_root_.FormalChem.QuantumChemistry.MollerPlesset.ket (some x)) =
    (∑ i : Fin n, if _root_.FormalChem.QuantumChemistry.MollerPlesset.holes x ⊆ {i}
      then one i x else 0) +
      ∑ p : _root_.FormalChem.QuantumChemistry.MollerPlesset.Pair n,
        if _root_.FormalChem.QuantumChemistry.MollerPlesset.holes x ⊆ {p.val.1, p.val.2}
        then two p x else 0
  pairEntry : ∀ q : _root_.FormalChem.QuantumChemistry.MollerPlesset.Double n m,
    two q.1 (.inr (.inl q)) =
      g (.inl q.1.val.1) (.inl q.1.val.2) (.inr q.2.val.1) (.inr q.2.val.2)

structure FormalChem.PolymerAndSoftMatter.RubberElasticity.ModelAssumptions extends
    toGaussianChain : _root_.Legacy.Chemlib.PolymerAndSoftMatter.GaussianChainSpring.ModelAssumptions where
  massDensity : ℝ
  strandMolarMass : ℝ
  avogadro : ℝ
  massDensity_pos : 0 < massDensity
  strandMolarMass_pos : 0 < strandMolarMass
  avogadro_pos : 0 < avogadro
structure FormalChem.PolymerAndSoftMatter.FloryRehnerSwelling.ModelAssumptions extends
    toNetwork : _root_.Legacy.FormalChem.PolymerAndSoftMatter.RubberElasticity.ModelAssumptions where
  dryVolume : ℝ
  solventMolarVolume : ℝ
  temperature : ℝ
  dryVolume_pos : 0 < dryVolume
  solventMolarVolume_pos : 0 < solventMolarVolume
  temperature_pos : 0 < temperature
structure FormalChem.PolymerAndSoftMatter.ZimmDynamics.ModelAssumptions extends
    chain : _root_.Legacy.Chemlib.PolymerAndSoftMatter.GaussianChainSpring.ModelAssumptions,
    _root_.Chemlib.Foundations.Premises.PositiveTemperature where
  eta : ℝ
  viscosity_pos : 0 < eta
  dragFactor : ℝ
  dragFactor_pos : 0 < dragFactor
structure FormalChem.PolymerAndSoftMatter.ZimmDynamics.ZimmModeAssumptions (nu : ℝ) where
  mobilityFactor : ℝ
  mobilityFactor_pos : 0 < mobilityFactor
  springFactor : ℝ
  springFactor_pos : 0 < springFactor
  mobility : ℝ → ℝ
  stiffness : ℝ → ℝ
  rate : ℝ → ℝ
  lifetime (n p : ℝ) : ℝ
  drift : {N : ℕ} → (Fin N → ℝ) → Fin N → ℝ
  subchain_mobility : ∀ L, 0 < L → mobility L = mobilityFactor * L^(1-nu)
  collective_spring : ∀ L, 0 < L → stiffness L = springFactor * L^(-(1+2*nu))
  relaxation_rate : ∀ L, 0 < L → rate L = mobility L * stiffness L
  coordinate_lifetime : ∀ n p, 0 < n → 0 < p → lifetime n p = (rate (n/p))⁻¹
  cosine_drift : ∀ {N : ℕ} (x : Fin N → ℝ), drift x =
    ∑ p : Fin N, if p.val = 0 then 0 else
      let v := _root_.Chemlib.PolymerAndSoftMatter.RouseDynamics.mode (N := N) p.val
      (-rate ((N:ℝ) / p.val) * ((v ⬝ᵥ x) / (v ⬝ᵥ v))) • v

def bubbleEquiv {ι : Type*} [Fintype ι] :
    _root_.Legacy.Chemlib.ChemicalEngineering.BubbleDewPoint.ModelAssumptions ι ≃
      _root_.Chemlib.ChemicalEngineering.BubbleDewPoint.BubbleDewSystem ι :=
  { toFun := fun x => ⟨x.P, x.x, x.y, x.sat, x.partialP, x.pressure_pos, x.sat_pos,
      x.liquid_nonneg, x.vapor_nonneg, x.liquid_sum, x.vapor_sum, x.raoult, x.dalton⟩
    invFun := fun x => ⟨x.P, x.x, x.y, x.sat, x.partialP, x.pressure_pos, x.sat_pos,
      x.liquid_nonneg, x.vapor_nonneg, x.liquid_sum, x.vapor_sum, x.raoult, x.dalton⟩
    left_inv := by intro x; cases x; rfl
    right_inv := by intro x; cases x; rfl }

def autocatalysisEquiv :
    _root_.Legacy.Chemlib.Kinetics.Autocatalysis.ModelAssumptions ≃
      _root_.Chemlib.Kinetics.Autocatalysis.AutocatalysisModel :=
  { toFun := fun x => ⟨x.rate, x.total, x.gain, x.loss, x.rate_pos, x.total_pos,
      x.gain_pos, x.loss_pos, x.bistable⟩
    invFun := fun x => ⟨x.rate, x.total, x.gain, x.loss, x.rate_pos, x.total_pos,
      x.gain_pos, x.loss_pos, x.bistable⟩
    left_inv := by intro x; cases x; rfl
    right_inv := by intro x; cases x; rfl }

def brusselatorEquiv :
    _root_.Legacy.Chemlib.Dynamics.Brusselator.ModelAssumptions ≃
      _root_.Chemlib.Dynamics.Brusselator.BrusselatorParameters :=
  { toFun := fun x => ⟨x.A, x.B, x.A_pos, x.B_pos⟩
    invFun := fun x => ⟨x.A, x.B, x.A_pos, x.B_pos⟩
    left_inv := by intro x; cases x; rfl
    right_inv := by intro x; cases x; rfl }

def freelyJointedChainEquiv :
    _root_.Legacy.Chemlib.PolymerAndSoftMatter.FreelyJointedChain.ModelAssumptions ≃
      _root_.Chemlib.PolymerAndSoftMatter.FreelyJointedChain.FreelyJointedChainModel :=
  { toFun := fun x => ⟨x.segments, x.segments_pos, x.length, x.length_pos⟩
    invFun := fun x => ⟨x.segments, x.segments_pos, x.length, x.length_pos⟩
    left_inv := by intro x; cases x; rfl
    right_inv := by intro x; cases x; rfl }

def osmoticEquiv :
    _root_.Legacy.Chemlib.PolymerAndSoftMatter.OsmoticVirial.ModelAssumptions ≃
      _root_.Chemlib.PolymerAndSoftMatter.OsmoticVirial.OsmoticVirialModel :=
  { toFun := fun x => ⟨x.toThermalState, x.Mn, x.V1, x.vBar, x.χ,
      x.Mn_pos, x.V1_pos, x.vBar_pos⟩
    invFun := fun x => ⟨x.toThermalState, x.Mn, x.V1, x.vBar, x.χ,
      x.Mn_pos, x.V1_pos, x.vBar_pos⟩
    left_inv := by intro x; cases x; rfl
    right_inv := by intro x; cases x; rfl }

def stokesEquiv :
    _root_.Legacy.Chemlib.PolymerAndSoftMatter.StokesEinstein.ModelAssumptions ≃
      _root_.Chemlib.PolymerAndSoftMatter.StokesEinstein.StokesEinsteinModel :=
  { toFun := fun x => ⟨⟨x.T, x.T_pos⟩, x.k, x.k_pos, x.eta, x.eta_pos, x.a,
      x.a_pos, x.kappa, x.kappa_pos⟩
    invFun := fun x => ⟨⟨x.T, x.T_pos⟩, x.k, x.k_pos, x.eta, x.eta_pos, x.a,
      x.a_pos, x.kappa, x.kappa_pos⟩
    left_inv := by intro x; cases x; rfl
    right_inv := by intro x; cases x; rfl }

def gaussianEquiv :
    _root_.Legacy.Chemlib.PolymerAndSoftMatter.GaussianChainSpring.ModelAssumptions ≃
      _root_.Chemlib.PolymerAndSoftMatter.GaussianChainSpring.GaussianChainModel :=
  { toFun := fun x =>
      ⟨freelyJointedChainEquiv x.toModelAssumptions, x.toBoltzmannConstant,
        x.internalEnergy⟩
    invFun := fun x =>
      ⟨freelyJointedChainEquiv.symm x.toFreelyJointedChainModel, x.toBoltzmannConstant,
        x.internalEnergy⟩
    left_inv := by intro x; cases x; simp [freelyJointedChainEquiv]
    right_inv := by intro x; cases x; simp [freelyJointedChainEquiv] }

def perturbationEquiv {n : ℕ} :
    _root_.Legacy.Chemlib.QuantumChemistry.PerturbationSeries.ModelAssumptions n ≃
      _root_.Chemlib.QuantumChemistry.PerturbationSeries.PerturbationModel n :=
  { toFun := fun x => ⟨x.base, x.level, x.simple, x.diagonal, x.coupling, x.block, x.hermitian⟩
    invFun := fun x => ⟨x.base, x.level, x.simple, x.diagonal, x.coupling, x.block, x.hermitian⟩
    left_inv := by intro x; cases x; rfl
    right_inv := by intro x; cases x; rfl }

def brillouinEquiv {n m : ℕ} :
    _root_.Legacy.Chemlib.QuantumChemistry.BrillouinTheorem.ModelAssumptions n m ≃
      _root_.Chemlib.QuantumChemistry.BrillouinTheorem.HartreeFockSystem n m :=
  { toFun := fun x => ⟨x.H, x.symmetric, x.h, x.g, x.rule, x.hermitian, x.stationary⟩
    invFun := fun x => ⟨x.H, x.symmetric, x.h, x.g, x.rule, x.hermitian, x.stationary⟩
    left_inv := by intro x; cases x; rfl
    right_inv := by intro x; cases x; rfl }

def einsteinEquiv :
    _root_.Legacy.Chemlib.SpectroscopyAndPhotochemistry.EinsteinCoefficients.ModelAssumptions ≃
      _root_.Chemlib.SpectroscopyAndPhotochemistry.EinsteinCoefficients.EinsteinCoefficientSystem :=
  { toFun := fun x => ⟨⟨x.h, x.h_pos⟩, ⟨x.kB, x.kB_pos⟩, x.nu, x.c, x.g1, x.g2,
      x.nu_pos, x.c_pos, x.g1_pos, x.g2_pos⟩
    invFun := fun x => ⟨⟨x.h, x.h_pos⟩, ⟨x.kB, x.kB_pos⟩, x.nu, x.c, x.g1, x.g2,
      x.nu_pos, x.c_pos, x.g1_pos, x.g2_pos⟩
    left_inv := by intro x; cases x; rfl
    right_inv := by intro x; cases x; rfl }

def brownianEquiv :
    _root_.Legacy.Chemlib.StatisticalMechanics.BrownianLangevin.ModelAssumptions ≃
      _root_.Chemlib.StatisticalMechanics.BrownianLangevin.BrownianLangevinSystem :=
  { toFun := fun x => ⟨⟨x.T, x.T_pos⟩, x.k, x.m, x.γ, x.Γ, x.k_pos, x.m_pos,
      x.γ_pos, x.moment, x.moment_ode, x.equilibrium⟩
    invFun := fun x => ⟨⟨x.T, x.T_pos⟩, x.k, x.m, x.γ, x.Γ, x.k_pos, x.m_pos,
      x.γ_pos, x.moment, x.moment_ode, x.equilibrium⟩
    left_inv := by intro x; cases x; rfl
    right_inv := by intro x; cases x; rfl }

def processDataEquiv {State : Type*} :
    _root_.Legacy.Chemlib.Thermodynamics.FirstLawCycle.ProcessData State ≃
      _root_.Chemlib.Thermodynamics.FirstLawCycle.ProcessData State :=
  { toFun := fun x => ⟨x.Path, x.append, x.heat, x.workBy⟩
    invFun := fun x => ⟨x.Path, x.append, x.heat, x.workBy⟩
    left_inv := by intro x; cases x; rfl
    right_inv := by intro x; cases x; rfl }

def firstLawEquiv {State : Type*}
    (P : _root_.Legacy.Chemlib.Thermodynamics.FirstLawCycle.ProcessData State) :
    _root_.Legacy.Chemlib.Thermodynamics.FirstLawCycle.ModelAssumptions P ≃
      _root_.Chemlib.Thermodynamics.FirstLawCycle.CyclicProcessLaw (processDataEquiv P) :=
  { toFun := fun x => ⟨x.accessible, x.heat_append, x.workBy_append, x.cycle_balance⟩
    invFun := fun x => ⟨x.accessible, x.heat_append, x.workBy_append, x.cycle_balance⟩
    left_inv := by intro x; cases P; cases x; rfl
    right_inv := by intro x; cases P; cases x; rfl }

def vanDerWaalsEquiv {a b R : ℝ} :
    _root_.Legacy.Chemlib.Thermodynamics.VanDerWaals.ModelAssumptions a b R ≃
      _root_.Chemlib.Thermodynamics.VanDerWaals.VanDerWaalsParameters a b R :=
  { toFun := fun x => ⟨x.attraction_pos, x.excludedVolume_pos, x.gasConstant_pos⟩
    invFun := fun x => ⟨x.attraction_pos, x.excludedVolume_pos, x.gasConstant_pos⟩
    left_inv := by intro x; cases x; rfl
    right_inv := by intro x; cases x; rfl }

def molarStateEquiv {M : Type*}
    [Chemlib.Thermodynamics.EquationOfStateClass.EquationOfState M] {m : M} :
    _root_.Legacy.Chemlib.Thermodynamics.EquationOfStateQuantity.MolarState m ≃
      _root_.Chemlib.Thermodynamics.EquationOfStateClass.MolarState m :=
  { toFun := fun x => ⟨x.t, x.v, x.ht, x.hv⟩
    invFun := fun x => ⟨x.t, x.v, x.ht, x.hv⟩
    left_inv := by intro x; cases x; rfl
    right_inv := by intro x; cases x; rfl }

def rubberEquiv :
    _root_.Legacy.FormalChem.PolymerAndSoftMatter.RubberElasticity.ModelAssumptions ≃
      _root_.FormalChem.PolymerAndSoftMatter.RubberElasticity.RubberElasticityModel :=
  { toFun := fun x => ⟨gaussianEquiv x.toGaussianChain, x.massDensity, x.strandMolarMass,
      x.avogadro, x.massDensity_pos, x.strandMolarMass_pos, x.avogadro_pos⟩
    invFun := fun x => ⟨gaussianEquiv.symm x.toGaussianChainModel, x.massDensity,
      x.strandMolarMass, x.avogadro, x.massDensity_pos, x.strandMolarMass_pos,
      x.avogadro_pos⟩
    left_inv := by intro x; cases x; simp [gaussianEquiv]
    right_inv := by intro x; cases x; simp [gaussianEquiv] }

def floryEquiv :
    _root_.Legacy.FormalChem.PolymerAndSoftMatter.FloryRehnerSwelling.ModelAssumptions ≃
      _root_.FormalChem.PolymerAndSoftMatter.FloryRehnerSwelling.FloryRehnerModel :=
  { toFun := fun x => ⟨rubberEquiv x.toNetwork, x.dryVolume, x.solventMolarVolume,
      x.temperature, x.dryVolume_pos, x.solventMolarVolume_pos, x.temperature_pos⟩
    invFun := fun x => ⟨rubberEquiv.symm x.toNetwork, x.dryVolume, x.solventMolarVolume,
      x.temperature, x.dryVolume_pos, x.solventMolarVolume_pos, x.temperature_pos⟩
    left_inv := by intro x; cases x; simp [rubberEquiv]
    right_inv := by intro x; cases x; simp [rubberEquiv] }

def zimmEquiv :
    _root_.Legacy.FormalChem.PolymerAndSoftMatter.ZimmDynamics.ModelAssumptions ≃
      _root_.FormalChem.PolymerAndSoftMatter.ZimmDynamics.ZimmDynamicsModel :=
  { toFun := fun x => ⟨gaussianEquiv x.chain, ⟨x.T, x.T_pos⟩, x.eta, x.viscosity_pos,
      x.dragFactor, x.dragFactor_pos⟩
    invFun := fun x => ⟨gaussianEquiv.symm x.chain, ⟨x.T, x.T_pos⟩, x.eta,
      x.viscosity_pos, x.dragFactor, x.dragFactor_pos⟩
    left_inv := by intro x; cases x; simp [gaussianEquiv]
    right_inv := by intro x; cases x; simp [gaussianEquiv] }

def zimmModeEquiv {nu : ℝ} :
    _root_.Legacy.FormalChem.PolymerAndSoftMatter.ZimmDynamics.ZimmModeAssumptions nu ≃
      _root_.FormalChem.PolymerAndSoftMatter.ZimmDynamics.ZimmModeAssumptions nu :=
  { toFun := fun x => ⟨x.mobilityFactor, x.mobilityFactor_pos, x.springFactor,
      x.springFactor_pos, x.mobility, x.stiffness, x.rate, x.lifetime, x.drift,
      x.subchain_mobility, x.collective_spring, x.relaxation_rate,
      x.coordinate_lifetime, x.cosine_drift⟩
    invFun := fun x => ⟨x.mobilityFactor, x.mobilityFactor_pos, x.springFactor,
      x.springFactor_pos, x.mobility, x.stiffness, x.rate, x.lifetime, x.drift,
      x.subchain_mobility, x.collective_spring, x.relaxation_rate,
      x.coordinate_lifetime, x.cosine_drift⟩
    left_inv := by intro x; cases x; rfl
    right_inv := by intro x; cases x; rfl }

def mollerPlessetEquiv {n m : ℕ} :
    _root_.Legacy.FormalChem.QuantumChemistry.MollerPlesset.ModelAssumptions n m ≃
      _root_.FormalChem.QuantumChemistry.MollerPlesset.MollerPlessetReferenceModel n m :=
  { toFun := fun x => ⟨brillouinEquiv x.toModelAssumptions, x.ε, x.canonical, x.one,
      x.two, x.localRow, x.pairEntry⟩
    invFun := fun x => ⟨brillouinEquiv.symm x.toHartreeFockSystem, x.ε, x.canonical,
      x.one, x.two, x.localRow, x.pairEntry⟩
    left_inv := by intro x; cases x; simp [brillouinEquiv]
    right_inv := by intro x; cases x; simp [brillouinEquiv] }

@[simp] theorem mollerEquiv_symm_H {n m : ℕ}
    (M : _root_.FormalChem.QuantumChemistry.MollerPlesset.MollerPlessetReferenceModel n m) :
    (Legacy.mollerPlessetEquiv.symm M).H = M.H := rfl
@[simp] theorem mollerEquiv_H {n m : ℕ}
    (M : _root_.Legacy.FormalChem.QuantumChemistry.MollerPlesset.ModelAssumptions n m) :
    (Legacy.mollerPlessetEquiv M).H = M.H := rfl
@[simp] theorem mollerEquiv_symm_g {n m : ℕ}
    (M : _root_.FormalChem.QuantumChemistry.MollerPlesset.MollerPlessetReferenceModel n m) :
    (Legacy.mollerPlessetEquiv.symm M).g = M.g := rfl
@[simp] theorem mollerEquiv_g {n m : ℕ}
    (M : _root_.Legacy.FormalChem.QuantumChemistry.MollerPlesset.ModelAssumptions n m) :
    (Legacy.mollerPlessetEquiv M).g = M.g := rfl

namespace FormalChem.QuantumChemistry.MollerPlesset

def level {n m : ℕ} (ε : _root_.Chemlib.QuantumChemistry.BrillouinTheorem.Orb n m → ℝ)
    (x : _root_.FormalChem.QuantumChemistry.MollerPlesset.Det n m) : ℝ := _root_.FormalChem.QuantumChemistry.MollerPlesset.level ε x

def ket {n m : ℕ} (x : _root_.FormalChem.QuantumChemistry.MollerPlesset.Det n m) := _root_.FormalChem.QuantumChemistry.MollerPlesset.ket x

def doubleIndex {n m : ℕ} (q : _root_.FormalChem.QuantumChemistry.MollerPlesset.Double n m) := _root_.FormalChem.QuantumChemistry.MollerPlesset.doubleIndex q

def fockOperator {n m : ℕ} (ε : _root_.Chemlib.QuantumChemistry.BrillouinTheorem.Orb n m → ℝ) :=
  _root_.FormalChem.QuantumChemistry.MollerPlesset.fockOperator ε

def electronic {n m : ℕ} (M : _root_.Legacy.FormalChem.QuantumChemistry.MollerPlesset.ModelAssumptions n m) :=
  _root_.FormalChem.QuantumChemistry.MollerPlesset.electronic (Legacy.mollerPlessetEquiv M)

def fluctuation {n m : ℕ} (M : _root_.Legacy.FormalChem.QuantumChemistry.MollerPlesset.ModelAssumptions n m) :=
  _root_.FormalChem.QuantumChemistry.MollerPlesset.fluctuation (Legacy.mollerPlessetEquiv M)

def integral {n m : ℕ} (M : _root_.Legacy.FormalChem.QuantumChemistry.MollerPlesset.ModelAssumptions n m)
    (q : _root_.FormalChem.QuantumChemistry.MollerPlesset.Double n m) : ℝ :=
  _root_.FormalChem.QuantumChemistry.MollerPlesset.integral (Legacy.mollerPlessetEquiv M) q

def correlation {n m : ℕ} (M : _root_.Legacy.FormalChem.QuantumChemistry.MollerPlesset.ModelAssumptions n m) : ℝ :=
  _root_.FormalChem.QuantumChemistry.MollerPlesset.correlation (Legacy.mollerPlessetEquiv M)

def series {n m : ℕ} (M : _root_.Legacy.FormalChem.QuantumChemistry.MollerPlesset.ModelAssumptions n m)
    (hs : ∀ x : _root_.FormalChem.QuantumChemistry.MollerPlesset.Excitation n m, level M.ε (some x) ≠ level M.ε none) :
    _root_.Legacy.Chemlib.QuantumChemistry.PerturbationSeries.ModelAssumptions (_root_.FormalChem.QuantumChemistry.MollerPlesset.dim n m) := by
  let hs' : ∀ x : _root_.FormalChem.QuantumChemistry.MollerPlesset.Excitation n m,
      _root_.FormalChem.QuantumChemistry.MollerPlesset.level M.ε (some x) ≠
        _root_.FormalChem.QuantumChemistry.MollerPlesset.level M.ε none := by
    simpa [level] using hs
  let S := _root_.FormalChem.QuantumChemistry.MollerPlesset.series (Legacy.mollerPlessetEquiv M) hs'
  exact ⟨S.base, S.level, S.simple, S.diagonal, S.coupling, S.block, S.hermitian⟩

end FormalChem.QuantumChemistry.MollerPlesset

namespace Chemlib.PolymerAndSoftMatter.OsmoticVirial

def chainSites
    (m : _root_.Legacy.Chemlib.PolymerAndSoftMatter.OsmoticVirial.ModelAssumptions) : ℝ :=
  m.vBar * m.Mn / m.V1

def osmoticPressure
    (m : _root_.Legacy.Chemlib.PolymerAndSoftMatter.OsmoticVirial.ModelAssumptions)
    (c : ℝ) : ℝ :=
  -(m.R * m.T / m.V1) * _root_.Chemlib.PolymerAndSoftMatter.OsmoticVirial.solventPotential (chainSites m) m.χ (m.vBar * c)
end Chemlib.PolymerAndSoftMatter.OsmoticVirial

namespace Chemlib.PolymerAndSoftMatter.OsmoticVirial

def secondVirial
    (m : _root_.Legacy.Chemlib.PolymerAndSoftMatter.OsmoticVirial.ModelAssumptions) : ℝ :=
  m.vBar ^ 2 / m.V1 * (1 / 2 - m.χ)

def idealPressure
    (m : _root_.Legacy.Chemlib.PolymerAndSoftMatter.OsmoticVirial.ModelAssumptions)
    (c : ℝ) : ℝ := m.R * m.T * c / m.Mn
end Chemlib.PolymerAndSoftMatter.OsmoticVirial

namespace Chemlib.Kinetics.Autocatalysis

def radius
    (M : _root_.Legacy.Chemlib.Kinetics.Autocatalysis.ModelAssumptions) : ℝ :=
  Real.sqrt (M.gain ^ 2 - 3 * M.loss) / 3
end Chemlib.Kinetics.Autocatalysis

namespace Chemlib.PolymerAndSoftMatter.FreelyJointedChain

def unitChain : _root_.Legacy.Chemlib.PolymerAndSoftMatter.FreelyJointedChain.ModelAssumptions :=
  ⟨1, by decide, 1, zero_lt_one⟩
end Chemlib.PolymerAndSoftMatter.FreelyJointedChain

namespace Chemlib.PolymerAndSoftMatter.GaussianChainSpring

def density
    (M : _root_.Legacy.Chemlib.PolymerAndSoftMatter.GaussianChainSpring.ModelAssumptions)
    (r : ℝ) : ℝ :=
  _root_.Chemlib.PolymerAndSoftMatter.GaussianChainSpring.density (Legacy.gaussianEquiv M) r
end Chemlib.PolymerAndSoftMatter.GaussianChainSpring

namespace FormalChem.PolymerAndSoftMatter.RubberElasticity

def strandDensity
    (M : _root_.Legacy.FormalChem.PolymerAndSoftMatter.RubberElasticity.ModelAssumptions) :=
  M.massDensity * M.avogadro / M.strandMolarMass

def gasConstant
    (M : _root_.Legacy.FormalChem.PolymerAndSoftMatter.RubberElasticity.ModelAssumptions) :=
  M.avogadro * M.kB

def networkEnergy
    (M : _root_.Legacy.FormalChem.PolymerAndSoftMatter.RubberElasticity.ModelAssumptions)
    (T : ℝ) (s : Fin 3 → ℝ) : ℝ :=
  _root_.FormalChem.PolymerAndSoftMatter.RubberElasticity.networkEnergy (Legacy.rubberEquiv M) T s
end FormalChem.PolymerAndSoftMatter.RubberElasticity

namespace Chemlib.Kinetics.Autocatalysis

def lowerFold
    (M : _root_.Legacy.Chemlib.Kinetics.Autocatalysis.ModelAssumptions) : ℝ :=
  M.gain / 3 - radius M

def upperFold
    (M : _root_.Legacy.Chemlib.Kinetics.Autocatalysis.ModelAssumptions) : ℝ :=
  M.gain / 3 + radius M
end Chemlib.Kinetics.Autocatalysis

namespace FormalChem.PolymerAndSoftMatter.DepletionInteraction

def pressure
    (m : _root_.Legacy.Chemlib.PolymerAndSoftMatter.OsmoticVirial.ModelAssumptions)
    (N_A n : ℝ) : ℝ :=
  _root_.Legacy.Chemlib.PolymerAndSoftMatter.OsmoticVirial.idealPressure m
    (n * m.Mn / N_A)
end FormalChem.PolymerAndSoftMatter.DepletionInteraction

namespace Chemlib.PolymerAndSoftMatter.RouseDynamics

def spring
    (M : _root_.Legacy.Chemlib.PolymerAndSoftMatter.GaussianChainSpring.ModelAssumptions)
    (T : ℝ) : ℝ :=
  M.segments * (3 * M.kB * T / (M.segments * M.length ^ 2))
end Chemlib.PolymerAndSoftMatter.RouseDynamics

namespace Chemlib.QuantumChemistry.PerturbationSeries.ModelAssumptions

def row {n : ℕ}
    (M : _root_.Legacy.Chemlib.QuantumChemistry.PerturbationSeries.ModelAssumptions n)
    (w : Fin n → ℂ) : ℂ := M.diagonal + ∑ i, star (M.coupling i) * w i
end Chemlib.QuantumChemistry.PerturbationSeries.ModelAssumptions

namespace Chemlib.QuantumChemistry.PerturbationSeries.ModelAssumptions

def rows {n : ℕ}
    (M : _root_.Legacy.Chemlib.QuantumChemistry.PerturbationSeries.ModelAssumptions n)
    (w : Fin n → ℂ) (i : Fin n) : ℂ := M.coupling i + ∑ j, M.block i j * w j

def Eigenpair {n : ℕ}
    (M : _root_.Legacy.Chemlib.QuantumChemistry.PerturbationSeries.ModelAssumptions n)
    (t e : ℂ) (w : Fin n → ℂ) : Prop :=
  M.base + t * M.row w = e ∧
  ∀ i, M.level i * w i + t * M.rows w i = e * w i

def unperturbedMatrix {n : ℕ}
    (M : _root_.Legacy.Chemlib.QuantumChemistry.PerturbationSeries.ModelAssumptions n) :
    Matrix (Option (Fin n)) (Option (Fin n)) ℂ :=
  Matrix.diagonal (fun i => ((i.elim M.base M.level : ℝ) : ℂ))

def perturbation {n : ℕ}
    (M : _root_.Legacy.Chemlib.QuantumChemistry.PerturbationSeries.ModelAssumptions n) :
    Matrix (Option (Fin n)) (Option (Fin n)) ℂ
  | none, none => M.diagonal
  | none, some j => star (M.coupling j)
  | some i, none => M.coupling i
  | some i, some j => M.block i j
end Chemlib.QuantumChemistry.PerturbationSeries.ModelAssumptions

namespace Chemlib.QuantumChemistry.DegeneratePerturbation

def splitModel {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    {n : ℕ} {D : Submodule ℂ X} (x : D) (b : OrthonormalBasis (Fin n) ℂ Dᗮ)
    (base : ℝ) (level : Fin n → ℝ) (gap : ∀ i, level i ≠ base)
    (V : X →L[ℂ] X) (hV : V.toLinearMap.IsSymmetric) :
    _root_.Legacy.Chemlib.QuantumChemistry.PerturbationSeries.ModelAssumptions n :=
  let M := _root_.Chemlib.QuantumChemistry.DegeneratePerturbation.splitModel x b base level gap V hV
  ⟨M.base, M.level, M.simple, M.diagonal, M.coupling, M.block, M.hermitian⟩
end Chemlib.QuantumChemistry.DegeneratePerturbation

namespace Chemlib.Thermodynamics.EquationOfStateQuantity.MolarState
open _root_.Chemlib.Foundations.Units
open _root_.Chemlib.Foundations.QuantityBridge
open _root_.Chemlib.Thermodynamics.EquationOfStateClass

def pressureQ {M : Type*} [EquationOfState M] {m : M}
    (s : _root_.Legacy.Chemlib.Thermodynamics.EquationOfStateQuantity.MolarState m) :
    Quantity Pressure :=
  ⟨EquationOfState.pressure m s.t.value s.v.value⟩

def gasConstantQ {M : Type*} [EquationOfState M] {m : M}
    (_s : _root_.Legacy.Chemlib.Thermodynamics.EquationOfStateQuantity.MolarState m) :
    Quantity MolarEntropy :=
  ⟨EquationOfState.gasConstant m⟩

def zQ {M : Type*} [EquationOfState M] {m : M}
    (s : _root_.Legacy.Chemlib.Thermodynamics.EquationOfStateQuantity.MolarState m) :
    Quantity Dimensionless :=
  sameDimRatio (Quantity.cast pressure_add_molarVolume (s.pressureQ * s.v))
    (Quantity.cast molarEntropy_add_temperature (s.gasConstantQ * s.t))
end Chemlib.Thermodynamics.EquationOfStateQuantity.MolarState

namespace FormalChem.PolymerAndSoftMatter.FloryRehnerSwelling.ModelAssumptions

def toPositiveTemperature
    (M : _root_.Legacy.FormalChem.PolymerAndSoftMatter.FloryRehnerSwelling.ModelAssumptions) :
    _root_.Chemlib.Foundations.Premises.PositiveTemperature where
  T := M.temperature
  T_pos := M.temperature_pos
end FormalChem.PolymerAndSoftMatter.FloryRehnerSwelling.ModelAssumptions

namespace FormalChem.PolymerAndSoftMatter.ZimmDynamics.ModelAssumptions
open _root_.Chemlib.PolymerAndSoftMatter.RouseDynamics

variable (M : _root_.Legacy.FormalChem.PolymerAndSoftMatter.ZimmDynamics.ModelAssumptions)

def size (nu n : ℝ) := M.length * n^nu

def modeMobility (nu L : ℝ) := L / (M.dragFactor * M.eta * M.size nu L)

def modeSpring (nu L : ℝ) :=
  _root_.Chemlib.PolymerAndSoftMatter.RouseDynamics.spring (Legacy.gaussianEquiv M.chain) M.T / ((L^nu)^2 * L)

def modeTime (nu n p : ℝ) := (M.modeMobility nu (n/p) * M.modeSpring nu (n/p))⁻¹

def timeFactor := M.dragFactor * M.eta * M.length^3 / (3 * M.kB * M.T)

def floryFactor (avogadro nu : ℝ) := avogadro * M.dragFactor * _root_.FormalChem.PolymerAndSoftMatter.ZimmDynamics.zetaSum nu / 6
end FormalChem.PolymerAndSoftMatter.ZimmDynamics.ModelAssumptions

namespace FormalChem.PolymerAndSoftMatter.ZimmDynamics.ZimmModeAssumptions

def timeFactor {nu : ℝ}
    (Z : _root_.Legacy.FormalChem.PolymerAndSoftMatter.ZimmDynamics.ZimmModeAssumptions nu) :=
  (Z.mobilityFactor * Z.springFactor)⁻¹
end FormalChem.PolymerAndSoftMatter.ZimmDynamics.ZimmModeAssumptions

namespace FormalChem.ChemicalEngineering.TransportAndStoichiometryBridge
open _root_.Chemlib.Foundations.Units
open _root_.Chemlib.Thermodynamics.EquationOfStateClass
open _root_.Chemlib.Foundations.QuantityBridge
variable {M : Type*} [EquationOfState M] {m : M}
def gasState (ab frag : _root_.Legacy.Chemlib.Thermodynamics.EquationOfStateQuantity.MolarState m)
    (E₀ : Quantity ElectricPotential)
    (hab : 0 < ab.pressureQ.value)
    (ha : 0 < frag.pressureQ.value) :
    _root_.FormalChem.ChemicalEngineering.TransportAndStoichiometryBridge.OneElectron :=
  ⟨⟨ab.t, E₀, sameDimRatio frag.pressureQ ab.pressureQ, ab.gasConstantQ, faradayConstant, 1,
    ab.ht, div_pos ha hab, EquationOfState.gasConstant_pos m, faradayConstant_pos, one_pos⟩, rfl⟩
@[simp] theorem gaussianEquiv_segments (x : _root_.Legacy.Chemlib.PolymerAndSoftMatter.GaussianChainSpring.ModelAssumptions) :
    (gaussianEquiv x).segments = x.segments := rfl
@[simp] theorem gaussianEquiv_length (x : _root_.Legacy.Chemlib.PolymerAndSoftMatter.GaussianChainSpring.ModelAssumptions) :
    (gaussianEquiv x).length = x.length := rfl
@[simp] theorem gaussianEquiv_kB (x : _root_.Legacy.Chemlib.PolymerAndSoftMatter.GaussianChainSpring.ModelAssumptions) :
    (gaussianEquiv x).kB = x.kB := rfl
@[simp] theorem gaussianEquiv_symm_segments (x : _root_.Chemlib.PolymerAndSoftMatter.GaussianChainSpring.GaussianChainModel) :
    (gaussianEquiv.symm x).segments = x.segments := rfl
@[simp] theorem gaussianEquiv_symm_length (x : _root_.Chemlib.PolymerAndSoftMatter.GaussianChainSpring.GaussianChainModel) :
    (gaussianEquiv.symm x).length = x.length := rfl
@[simp] theorem gaussianEquiv_symm_kB (x : _root_.Chemlib.PolymerAndSoftMatter.GaussianChainSpring.GaussianChainModel) :
    (gaussianEquiv.symm x).kB = x.kB := rfl
@[simp] theorem zimmEquiv_length (x : _root_.Legacy.FormalChem.PolymerAndSoftMatter.ZimmDynamics.ModelAssumptions) :
    (zimmEquiv x).length = x.length := rfl
@[simp] theorem zimmEquiv_kB (x : _root_.Legacy.FormalChem.PolymerAndSoftMatter.ZimmDynamics.ModelAssumptions) :
    (zimmEquiv x).kB = x.kB := rfl
@[simp] theorem zimmEquiv_T (x : _root_.Legacy.FormalChem.PolymerAndSoftMatter.ZimmDynamics.ModelAssumptions) :
    (zimmEquiv x).T = x.T := rfl
@[simp] theorem zimmEquiv_eta (x : _root_.Legacy.FormalChem.PolymerAndSoftMatter.ZimmDynamics.ModelAssumptions) :
    (zimmEquiv x).eta = x.eta := rfl
@[simp] theorem zimmEquiv_dragFactor (x : _root_.Legacy.FormalChem.PolymerAndSoftMatter.ZimmDynamics.ModelAssumptions) :
    (zimmEquiv x).dragFactor = x.dragFactor := rfl
@[simp] theorem zimmEquiv_symm_length (x :
  _root_.FormalChem.PolymerAndSoftMatter.ZimmDynamics.ZimmDynamicsModel) :
    (zimmEquiv.symm x).length = x.length := rfl
@[simp] theorem zimmEquiv_symm_kB (x :
  _root_.FormalChem.PolymerAndSoftMatter.ZimmDynamics.ZimmDynamicsModel) :
    (zimmEquiv.symm x).kB = x.kB := rfl
@[simp] theorem zimmEquiv_symm_T (x :
  _root_.FormalChem.PolymerAndSoftMatter.ZimmDynamics.ZimmDynamicsModel) :
    (zimmEquiv.symm x).T = x.T := rfl
@[simp] theorem rubberEquiv_massDensity (x : _root_.Legacy.FormalChem.PolymerAndSoftMatter.RubberElasticity.ModelAssumptions) :
    (rubberEquiv x).massDensity = x.massDensity := rfl
@[simp] theorem rubberEquiv_strandMolarMass (x : _root_.Legacy.FormalChem.PolymerAndSoftMatter.RubberElasticity.ModelAssumptions) :
    (rubberEquiv x).strandMolarMass = x.strandMolarMass := rfl
@[simp] theorem rubberEquiv_avogadro (x : _root_.Legacy.FormalChem.PolymerAndSoftMatter.RubberElasticity.ModelAssumptions) :
    (rubberEquiv x).avogadro = x.avogadro := rfl
@[simp] theorem rubberEquiv_kB (x : _root_.Legacy.FormalChem.PolymerAndSoftMatter.RubberElasticity.ModelAssumptions) :
    (rubberEquiv x).kB = x.kB := rfl
@[simp] theorem rubberEquiv_symm_massDensity (x :
  _root_.FormalChem.PolymerAndSoftMatter.RubberElasticity.RubberElasticityModel) :
    (rubberEquiv.symm x).massDensity = x.massDensity := rfl
@[simp] theorem rubberEquiv_symm_strandMolarMass (x :
  _root_.FormalChem.PolymerAndSoftMatter.RubberElasticity.RubberElasticityModel) :
    (rubberEquiv.symm x).strandMolarMass = x.strandMolarMass := rfl
@[simp] theorem rubberEquiv_symm_avogadro (x :
  _root_.FormalChem.PolymerAndSoftMatter.RubberElasticity.RubberElasticityModel) :
    (rubberEquiv.symm x).avogadro = x.avogadro := rfl
@[simp] theorem rubberEquiv_symm_kB (x :
  _root_.FormalChem.PolymerAndSoftMatter.RubberElasticity.RubberElasticityModel) :
    (rubberEquiv.symm x).kB = x.kB := rfl

@[simp] theorem freelyJointedChainEquiv_segments (x : _root_.Legacy.Chemlib.PolymerAndSoftMatter.FreelyJointedChain.ModelAssumptions) :
    (freelyJointedChainEquiv x).segments = x.segments := rfl
@[simp] theorem freelyJointedChainEquiv_length (x : _root_.Legacy.Chemlib.PolymerAndSoftMatter.FreelyJointedChain.ModelAssumptions) :
    (freelyJointedChainEquiv x).length = x.length := rfl
@[simp] theorem freelyJointedChainEquiv_symm_segments (x : _root_.Chemlib.PolymerAndSoftMatter.FreelyJointedChain.FreelyJointedChainModel) :
    (freelyJointedChainEquiv.symm x).segments = x.segments := rfl
@[simp] theorem freelyJointedChainEquiv_symm_length (x : _root_.Chemlib.PolymerAndSoftMatter.FreelyJointedChain.FreelyJointedChainModel) :
    (freelyJointedChainEquiv.symm x).length = x.length := rfl

end FormalChem.ChemicalEngineering.TransportAndStoichiometryBridge
namespace Chemlib.SpectroscopyAndPhotochemistry.EinsteinCoefficients

def planckPrefactor
    (m : _root_.Legacy.Chemlib.SpectroscopyAndPhotochemistry.EinsteinCoefficients.ModelAssumptions) : ℝ :=
  _root_.Chemlib.SpectroscopyAndPhotochemistry.EinsteinCoefficients.planckPrefactor (Legacy.einsteinEquiv m)

def planckDensity
    (m : _root_.Legacy.Chemlib.SpectroscopyAndPhotochemistry.EinsteinCoefficients.ModelAssumptions)
    (T : ℝ) : ℝ :=
  _root_.Chemlib.SpectroscopyAndPhotochemistry.EinsteinCoefficients.planckDensity (Legacy.einsteinEquiv m) T

def Equilibrium
    (m : _root_.Legacy.Chemlib.SpectroscopyAndPhotochemistry.EinsteinCoefficients.ModelAssumptions)
    (T N1 N2 A21 B12 B21 u : ℝ) : Prop :=
  _root_.Chemlib.SpectroscopyAndPhotochemistry.EinsteinCoefficients.Equilibrium
    (Legacy.einsteinEquiv m) T N1 N2 A21 B12 B21 u
end Chemlib.SpectroscopyAndPhotochemistry.EinsteinCoefficients

namespace Chemlib.StatisticalMechanics.BrownianLangevin

def variance (p : _root_.Legacy.Chemlib.StatisticalMechanics.BrownianLangevin.ModelAssumptions) : ℝ :=
  _root_.Chemlib.StatisticalMechanics.BrownianLangevin.variance (Legacy.brownianEquiv p)
def covariance (p : _root_.Legacy.Chemlib.StatisticalMechanics.BrownianLangevin.ModelAssumptions) (t : ℝ) : ℝ :=
  _root_.Chemlib.StatisticalMechanics.BrownianLangevin.covariance (Legacy.brownianEquiv p) t
def diffusivity (p : _root_.Legacy.Chemlib.StatisticalMechanics.BrownianLangevin.ModelAssumptions) : ℝ :=
  _root_.Chemlib.StatisticalMechanics.BrownianLangevin.diffusivity (Legacy.brownianEquiv p)
end Chemlib.StatisticalMechanics.BrownianLangevin

namespace FormalChem.StatisticalMechanics.KuboLinearResponse

def inverseTemperature (kB T : ℝ) := _root_.FormalChem.StatisticalMechanics.KuboLinearResponse.inverseTemperature kB T
def mobility (p : _root_.Legacy.Chemlib.StatisticalMechanics.BrownianLangevin.ModelAssumptions) :=
  _root_.FormalChem.StatisticalMechanics.KuboLinearResponse.mobility (Legacy.brownianEquiv p)
end FormalChem.StatisticalMechanics.KuboLinearResponse

namespace Chemlib.Thermodynamics.FirstLawCycle

def workOn {State : Type*} {P : _root_.Legacy.Chemlib.Thermodynamics.FirstLawCycle.ProcessData State}
    {a b : State} (p : P.Path a b) : ℝ := -P.workBy p
end Chemlib.Thermodynamics.FirstLawCycle

namespace FormalChem.Thermodynamics.CarnotTheorems

structure Cycle {State : Type*}
    (P : _root_.Legacy.Chemlib.Thermodynamics.FirstLawCycle.ProcessData State)
    (Th Tc : ℝ) where
  base : State
  path : P.Path base base
  hotHeat : ℝ
  coldHeat : ℝ
  heat_split : P.heat path = hotHeat + coldHeat
  cold_pos : 0 < Tc
  cold_lt_hot : Tc < Th
  clausius : hotHeat / Th + coldHeat / Tc ≤ 0

open _root_.Chemlib.Thermodynamics.FirstLawCycle

def rejectedHeat {State : Type*} {P : _root_.Legacy.Chemlib.Thermodynamics.FirstLawCycle.ProcessData State}
    {Th Tc : ℝ} (C : _root_.Legacy.FormalChem.Thermodynamics.CarnotTheorems.Cycle P Th Tc) : ℝ := -C.coldHeat

def entropyProduction {State : Type*} {P : _root_.Legacy.Chemlib.Thermodynamics.FirstLawCycle.ProcessData State}
    {Th Tc : ℝ} (C : _root_.Legacy.FormalChem.Thermodynamics.CarnotTheorems.Cycle P Th Tc) : ℝ :=
  -(C.hotHeat / Th + C.coldHeat / Tc)
def efficiency {State : Type*} {P : _root_.Legacy.Chemlib.Thermodynamics.FirstLawCycle.ProcessData State}
    {Th Tc : ℝ} (C : _root_.Legacy.FormalChem.Thermodynamics.CarnotTheorems.Cycle P Th Tc) : ℝ :=
  P.workBy C.path / C.hotHeat
def carnotEfficiency (Th Tc : ℝ) : ℝ := 1 - Tc / Th
def refrigeratorCOP {State : Type*} {P : _root_.Legacy.Chemlib.Thermodynamics.FirstLawCycle.ProcessData State}
    {Th Tc : ℝ} (C : _root_.Legacy.FormalChem.Thermodynamics.CarnotTheorems.Cycle P Th Tc) : ℝ :=
  C.coldHeat / _root_.Legacy.Chemlib.Thermodynamics.FirstLawCycle.workOn C.path
def heatPumpCOP {State : Type*} {P : _root_.Legacy.Chemlib.Thermodynamics.FirstLawCycle.ProcessData State}
    {Th Tc : ℝ} (C : _root_.Legacy.FormalChem.Thermodynamics.CarnotTheorems.Cycle P Th Tc) : ℝ :=
  -C.hotHeat / _root_.Legacy.Chemlib.Thermodynamics.FirstLawCycle.workOn C.path

def cycleEquiv {State : Type*}
    (P : _root_.Legacy.Chemlib.Thermodynamics.FirstLawCycle.ProcessData State)
    {Th Tc : ℝ} :
    _root_.FormalChem.Thermodynamics.CarnotTheorems.Cycle (Legacy.processDataEquiv P) Th Tc ≃
      _root_.Legacy.FormalChem.Thermodynamics.CarnotTheorems.Cycle P Th Tc :=
  { toFun := fun C => ⟨C.base, C.path, C.hotHeat, C.coldHeat, C.heat_split, C.cold_pos,
      C.cold_lt_hot, C.clausius⟩
    invFun := fun C => ⟨C.base, C.path, C.hotHeat, C.coldHeat, C.heat_split, C.cold_pos,
      C.cold_lt_hot, C.clausius⟩
    left_inv := by intro C; cases P; cases C; rfl
    right_inv := by intro C; cases P; cases C; rfl }
@[simp] theorem cycleEquiv_to_base {State} (P : _root_.Legacy.Chemlib.Thermodynamics.FirstLawCycle.ProcessData State)
    {Th Tc : ℝ} (C : _root_.FormalChem.Thermodynamics.CarnotTheorems.Cycle (Legacy.processDataEquiv P) Th Tc) :
    (cycleEquiv P C).base = C.base := rfl
@[simp] theorem cycleEquiv_to_path {State} (P : _root_.Legacy.Chemlib.Thermodynamics.FirstLawCycle.ProcessData State)
    {Th Tc : ℝ} (C : _root_.FormalChem.Thermodynamics.CarnotTheorems.Cycle (Legacy.processDataEquiv P) Th Tc) :
    (cycleEquiv P C).path = C.path := rfl
@[simp] theorem cycleEquiv_to_hot {State} (P : _root_.Legacy.Chemlib.Thermodynamics.FirstLawCycle.ProcessData State)
    {Th Tc : ℝ} (C : _root_.FormalChem.Thermodynamics.CarnotTheorems.Cycle (Legacy.processDataEquiv P) Th Tc) :
    (cycleEquiv P C).hotHeat = C.hotHeat := rfl
@[simp] theorem cycleEquiv_to_cold {State} (P : _root_.Legacy.Chemlib.Thermodynamics.FirstLawCycle.ProcessData State)
    {Th Tc : ℝ} (C : _root_.FormalChem.Thermodynamics.CarnotTheorems.Cycle (Legacy.processDataEquiv P) Th Tc) :
    (cycleEquiv P C).coldHeat = C.coldHeat := rfl
@[simp] theorem cycleEquiv_from_base {State} (P : _root_.Legacy.Chemlib.Thermodynamics.FirstLawCycle.ProcessData State)
    {Th Tc : ℝ} (C : _root_.Legacy.FormalChem.Thermodynamics.CarnotTheorems.Cycle P Th Tc) :
    ((cycleEquiv P).symm C).base = C.base := rfl
@[simp] theorem cycleEquiv_from_path {State} (P : _root_.Legacy.Chemlib.Thermodynamics.FirstLawCycle.ProcessData State)
    {Th Tc : ℝ} (C : _root_.Legacy.FormalChem.Thermodynamics.CarnotTheorems.Cycle P Th Tc) :
    ((cycleEquiv P).symm C).path = C.path := rfl
@[simp] theorem cycleEquiv_from_hot {State} (P : _root_.Legacy.Chemlib.Thermodynamics.FirstLawCycle.ProcessData State)
    {Th Tc : ℝ} (C : _root_.Legacy.FormalChem.Thermodynamics.CarnotTheorems.Cycle P Th Tc) :
    ((cycleEquiv P).symm C).hotHeat = C.hotHeat := rfl
@[simp] theorem cycleEquiv_from_cold {State} (P : _root_.Legacy.Chemlib.Thermodynamics.FirstLawCycle.ProcessData State)
    {Th Tc : ℝ} (C : _root_.Legacy.FormalChem.Thermodynamics.CarnotTheorems.Cycle P Th Tc) :
    ((cycleEquiv P).symm C).coldHeat = C.coldHeat := rfl

end FormalChem.Thermodynamics.CarnotTheorems

end Legacy

namespace FormalChemTest.MigrationV100Transport

theorem forall_equiv_iff {α β : Sort*} (e : α ≃ β) (P : β → Prop) :
    (∀ y : β, P y) ↔ ∀ x : α, P (e x) := by
  constructor
  · intro h x
    exact h (e x)
  · intro h y
    simpa only [e.apply_symm_apply] using h (e.symm y)

attribute [local simp] forall_equiv_iff

@[local simp] theorem bubble_forall {ι : Type*} [Fintype ι]
    {P : _root_.Chemlib.ChemicalEngineering.BubbleDewPoint.BubbleDewSystem ι → Prop} :
    (∀ y : _root_.Chemlib.ChemicalEngineering.BubbleDewPoint.BubbleDewSystem ι, P y) ↔
      ∀ x : _root_.Legacy.Chemlib.ChemicalEngineering.BubbleDewPoint.ModelAssumptions ι,
        P (Legacy.bubbleEquiv x) := forall_equiv_iff Legacy.bubbleEquiv P

@[local simp] theorem osmotic_forall {P : _root_.Chemlib.PolymerAndSoftMatter.OsmoticVirial.OsmoticVirialModel → Prop} :
    (∀ y : _root_.Chemlib.PolymerAndSoftMatter.OsmoticVirial.OsmoticVirialModel, P y) ↔
      ∀ x : _root_.Legacy.Chemlib.PolymerAndSoftMatter.OsmoticVirial.ModelAssumptions, P (Legacy.osmoticEquiv x) :=
  forall_equiv_iff Legacy.osmoticEquiv P
@[local simp] theorem stokes_forall {P : _root_.Chemlib.PolymerAndSoftMatter.StokesEinstein.StokesEinsteinModel → Prop} :
    (∀ y : _root_.Chemlib.PolymerAndSoftMatter.StokesEinstein.StokesEinsteinModel, P y) ↔
      ∀ x : _root_.Legacy.Chemlib.PolymerAndSoftMatter.StokesEinstein.ModelAssumptions, P (Legacy.stokesEquiv x) :=
  forall_equiv_iff Legacy.stokesEquiv P
@[local simp] theorem gaussian_forall {P : _root_.Chemlib.PolymerAndSoftMatter.GaussianChainSpring.GaussianChainModel → Prop} :
    (∀ y : _root_.Chemlib.PolymerAndSoftMatter.GaussianChainSpring.GaussianChainModel, P y) ↔
      ∀ x : _root_.Legacy.Chemlib.PolymerAndSoftMatter.GaussianChainSpring.ModelAssumptions, P (Legacy.gaussianEquiv x) :=
  forall_equiv_iff Legacy.gaussianEquiv P
@[local simp] theorem auto_forall {P : _root_.Chemlib.Kinetics.Autocatalysis.AutocatalysisModel → Prop} :
    (∀ y : _root_.Chemlib.Kinetics.Autocatalysis.AutocatalysisModel, P y) ↔
      ∀ x : _root_.Legacy.Chemlib.Kinetics.Autocatalysis.ModelAssumptions, P (Legacy.autocatalysisEquiv x) :=
  forall_equiv_iff Legacy.autocatalysisEquiv P
@[local simp] theorem brusselator_forall {P : _root_.Chemlib.Dynamics.Brusselator.BrusselatorParameters → Prop} :
    (∀ y : _root_.Chemlib.Dynamics.Brusselator.BrusselatorParameters, P y) ↔
      ∀ x : _root_.Legacy.Chemlib.Dynamics.Brusselator.ModelAssumptions, P (Legacy.brusselatorEquiv x) :=
  forall_equiv_iff Legacy.brusselatorEquiv P
@[local simp] theorem perturbation_forall {n : ℕ}
    {P : _root_.Chemlib.QuantumChemistry.PerturbationSeries.PerturbationModel n → Prop} :
    (∀ y : _root_.Chemlib.QuantumChemistry.PerturbationSeries.PerturbationModel n, P y) ↔
      ∀ x : _root_.Legacy.Chemlib.QuantumChemistry.PerturbationSeries.ModelAssumptions n, P (Legacy.perturbationEquiv x) :=
  forall_equiv_iff Legacy.perturbationEquiv P
@[local simp] theorem brillouin_forall {n m : ℕ}
    {P : _root_.Chemlib.QuantumChemistry.BrillouinTheorem.HartreeFockSystem n m → Prop} :
    (∀ y : _root_.Chemlib.QuantumChemistry.BrillouinTheorem.HartreeFockSystem n m, P y) ↔
      ∀ x : _root_.Legacy.Chemlib.QuantumChemistry.BrillouinTheorem.ModelAssumptions n m, P (Legacy.brillouinEquiv x) :=
  forall_equiv_iff Legacy.brillouinEquiv P
@[local simp] theorem einstein_forall {P : _root_.Chemlib.SpectroscopyAndPhotochemistry.EinsteinCoefficients.EinsteinCoefficientSystem → Prop} :
    (∀ y : _root_.Chemlib.SpectroscopyAndPhotochemistry.EinsteinCoefficients.EinsteinCoefficientSystem, P y) ↔
      ∀ x : _root_.Legacy.Chemlib.SpectroscopyAndPhotochemistry.EinsteinCoefficients.ModelAssumptions, P (Legacy.einsteinEquiv x) :=
  forall_equiv_iff Legacy.einsteinEquiv P
@[local simp] theorem brownian_forall {P : _root_.Chemlib.StatisticalMechanics.BrownianLangevin.BrownianLangevinSystem → Prop} :
    (∀ y : _root_.Chemlib.StatisticalMechanics.BrownianLangevin.BrownianLangevinSystem, P y) ↔
      ∀ x : _root_.Legacy.Chemlib.StatisticalMechanics.BrownianLangevin.ModelAssumptions, P (Legacy.brownianEquiv x) :=
  forall_equiv_iff Legacy.brownianEquiv P
@[local simp] theorem firstlaw_forall {State : Type*}
    (Q : _root_.Legacy.Chemlib.Thermodynamics.FirstLawCycle.ProcessData State)
    {P : _root_.Chemlib.Thermodynamics.FirstLawCycle.CyclicProcessLaw (Legacy.processDataEquiv Q) → Prop} :
    (∀ y : _root_.Chemlib.Thermodynamics.FirstLawCycle.CyclicProcessLaw (Legacy.processDataEquiv Q), P y) ↔
      ∀ x : _root_.Legacy.Chemlib.Thermodynamics.FirstLawCycle.ModelAssumptions Q,
        P (Legacy.firstLawEquiv Q x) :=
  forall_equiv_iff (Legacy.firstLawEquiv Q) P
@[local simp] theorem vdw_forall {a b R : ℝ}
    {P : _root_.Chemlib.Thermodynamics.VanDerWaals.VanDerWaalsParameters a b R → Prop} :
    (∀ y : _root_.Chemlib.Thermodynamics.VanDerWaals.VanDerWaalsParameters a b R, P y) ↔
      ∀ x : _root_.Legacy.Chemlib.Thermodynamics.VanDerWaals.ModelAssumptions a b R, P (Legacy.vanDerWaalsEquiv x) :=
  forall_equiv_iff Legacy.vanDerWaalsEquiv P
@[local simp] theorem molar_forall {M : Type*}
    [Chemlib.Thermodynamics.EquationOfStateClass.EquationOfState M] {m : M}
    {P : _root_.Chemlib.Thermodynamics.EquationOfStateClass.MolarState m → Prop} :
    (∀ y : _root_.Chemlib.Thermodynamics.EquationOfStateClass.MolarState m, P y) ↔
      ∀ x : _root_.Legacy.Chemlib.Thermodynamics.EquationOfStateQuantity.MolarState m, P (Legacy.molarStateEquiv x) :=
  forall_equiv_iff Legacy.molarStateEquiv P
@[local simp] theorem rubber_forall {P :
  _root_.FormalChem.PolymerAndSoftMatter.RubberElasticity.RubberElasticityModel → Prop} :
    (∀ y : _root_.FormalChem.PolymerAndSoftMatter.RubberElasticity.RubberElasticityModel, P y) ↔
      ∀ x : _root_.Legacy.FormalChem.PolymerAndSoftMatter.RubberElasticity.ModelAssumptions, P (Legacy.rubberEquiv x) :=
  forall_equiv_iff Legacy.rubberEquiv P
@[local simp] theorem flory_forall {P :
  _root_.FormalChem.PolymerAndSoftMatter.FloryRehnerSwelling.FloryRehnerModel → Prop} :
    (∀ y : _root_.FormalChem.PolymerAndSoftMatter.FloryRehnerSwelling.FloryRehnerModel, P y) ↔
      ∀ x : _root_.Legacy.FormalChem.PolymerAndSoftMatter.FloryRehnerSwelling.ModelAssumptions, P (Legacy.floryEquiv x) :=
  forall_equiv_iff Legacy.floryEquiv P
@[local simp] theorem zimm_forall {P :
  _root_.FormalChem.PolymerAndSoftMatter.ZimmDynamics.ZimmDynamicsModel → Prop} :
    (∀ y : _root_.FormalChem.PolymerAndSoftMatter.ZimmDynamics.ZimmDynamicsModel, P y) ↔
      ∀ x : _root_.Legacy.FormalChem.PolymerAndSoftMatter.ZimmDynamics.ModelAssumptions, P (Legacy.zimmEquiv x) :=
  forall_equiv_iff Legacy.zimmEquiv P
@[local simp] theorem zimm_mode_forall {nu : ℝ}
    {P : _root_.FormalChem.PolymerAndSoftMatter.ZimmDynamics.ZimmModeAssumptions nu → Prop} :
    (∀ y : _root_.FormalChem.PolymerAndSoftMatter.ZimmDynamics.ZimmModeAssumptions nu, P y) ↔
      ∀ x : _root_.Legacy.FormalChem.PolymerAndSoftMatter.ZimmDynamics.ZimmModeAssumptions nu, P (Legacy.zimmModeEquiv x) :=
  forall_equiv_iff Legacy.zimmModeEquiv P

theorem transport_1 :
    (legacy_type% @FormalChem.ChemicalEngineering.McCabeThiele.yStar_eq_relativeVolatility_vapor) ↔ (type_of% @FormalChem.ChemicalEngineering.McCabeThiele.yStar_eq_relativeVolatility_vapor) := by
  constructor <;> intro h <;> simpa [bubble_forall, Legacy.bubbleEquiv] using h

theorem transport_2 :
    (legacy_type% @FormalChem.ChemicalEngineering.TransportAndStoichiometryBridge.no_depletion_iff.{u}) ↔ (type_of% @FormalChem.ChemicalEngineering.TransportAndStoichiometryBridge.no_depletion_iff.{u}) := by
  constructor <;> intro h <;>
    simpa [molar_forall, Legacy.molarStateEquiv,
      Legacy.Chemlib.Thermodynamics.EquationOfStateQuantity.MolarState.pressureQ,
      Legacy.Chemlib.Thermodynamics.EquationOfStateQuantity.MolarState.gasConstantQ,
      Legacy.Chemlib.Thermodynamics.EquationOfStateQuantity.MolarState.zQ,
      Legacy.FormalChem.ChemicalEngineering.TransportAndStoichiometryBridge.gasState,
      _root_.FormalChem.ChemicalEngineering.TransportAndStoichiometryBridge.gasState,
      _root_.Chemlib.Thermodynamics.EquationOfStateClass.MolarState.pressureQ,
      _root_.Chemlib.Thermodynamics.EquationOfStateClass.MolarState.gasConstantQ,
      _root_.Chemlib.Thermodynamics.EquationOfStateClass.MolarState.zQ] using h

theorem transport_3 :
    (legacy_type% @FormalChem.ChemicalEngineering.TransportAndStoichiometryBridge.pressure_ratio.{u}) ↔ (type_of% @FormalChem.ChemicalEngineering.TransportAndStoichiometryBridge.pressure_ratio.{u}) := by
  constructor
  · intro h
    intros
    rename_i M inst m ab frag u ht hz hz'
    cases ab with
    | mk t v htp hvp =>
      cases frag with
      | mk t' v' htp' hvp' =>
        convert h ⟨t, v, htp, hvp⟩ ⟨t', v', htp', hvp'⟩ u ht hz hz' using 1; rfl
  · intro h
    intros
    rename_i M inst m ab frag u ht hz hz'
    cases ab with
    | mk t v htp hvp =>
      cases frag with
      | mk t' v' htp' hvp' =>
        convert h ⟨t, v, htp, hvp⟩ ⟨t', v', htp', hvp'⟩ u ht hz hz' using 1; rfl

theorem transport_4 :
    (legacy_type% @FormalChem.ChemicalEngineering.TransportAndStoichiometryBridge.voltage_from_volumes.{u}) ↔ (type_of% @FormalChem.ChemicalEngineering.TransportAndStoichiometryBridge.voltage_from_volumes.{u}) := by
  constructor
  · intro h
    intros
    rename_i M inst m ab frag u E₀ hab ha ht hz hz'
    simpa [molar_forall, Legacy.molarStateEquiv,
      Legacy.Chemlib.Thermodynamics.EquationOfStateQuantity.MolarState.pressureQ,
      Legacy.Chemlib.Thermodynamics.EquationOfStateQuantity.MolarState.gasConstantQ,
      Legacy.Chemlib.Thermodynamics.EquationOfStateQuantity.MolarState.zQ,
      Legacy.FormalChem.ChemicalEngineering.TransportAndStoichiometryBridge.gasState,
      _root_.FormalChem.ChemicalEngineering.TransportAndStoichiometryBridge.gasState,
      _root_.Chemlib.Thermodynamics.EquationOfStateClass.MolarState.pressureQ,
      _root_.Chemlib.Thermodynamics.EquationOfStateClass.MolarState.gasConstantQ,
      _root_.Chemlib.Thermodynamics.EquationOfStateClass.MolarState.zQ] using
      h (Legacy.molarStateEquiv.symm ab) (Legacy.molarStateEquiv.symm frag) u E₀ hab ha ht hz hz'
  · intro h
    intros
    rename_i M inst m ab frag u E₀ hab ha ht hz hz'
    simpa [molar_forall, Legacy.molarStateEquiv,
      Legacy.Chemlib.Thermodynamics.EquationOfStateQuantity.MolarState.pressureQ,
      Legacy.Chemlib.Thermodynamics.EquationOfStateQuantity.MolarState.gasConstantQ,
      Legacy.Chemlib.Thermodynamics.EquationOfStateQuantity.MolarState.zQ,
      Legacy.FormalChem.ChemicalEngineering.TransportAndStoichiometryBridge.gasState,
      _root_.FormalChem.ChemicalEngineering.TransportAndStoichiometryBridge.gasState,
      _root_.Chemlib.Thermodynamics.EquationOfStateClass.MolarState.pressureQ,
      _root_.Chemlib.Thermodynamics.EquationOfStateClass.MolarState.gasConstantQ,
      _root_.Chemlib.Thermodynamics.EquationOfStateClass.MolarState.zQ] using
      h (Legacy.molarStateEquiv ab) (Legacy.molarStateEquiv frag) u E₀ hab ha ht hz hz'

theorem transport_5 :
    (legacy_type% @FormalChem.Composition.MicroMacroBridges.finiteLattice_osmoticPressure_tendsto) ↔ (type_of% @FormalChem.Composition.MicroMacroBridges.finiteLattice_osmoticPressure_tendsto) := by
  constructor <;> intro h <;> simpa [osmotic_forall, Legacy.osmoticEquiv,
    Legacy.Chemlib.PolymerAndSoftMatter.OsmoticVirial.chainSites,
    Legacy.Chemlib.PolymerAndSoftMatter.OsmoticVirial.osmoticPressure,
    _root_.Chemlib.PolymerAndSoftMatter.OsmoticVirial.chainSites,
    _root_.Chemlib.PolymerAndSoftMatter.OsmoticVirial.osmoticPressure] using h

theorem transport_6 :
    (legacy_type% @FormalChem.Composition.MicroMacroBridges.osmoticPressure_secondDeriv_zero) ↔ (type_of% @FormalChem.Composition.MicroMacroBridges.osmoticPressure_secondDeriv_zero) := by
  constructor
  · intro h m
    exact h (Legacy.osmoticEquiv.symm m)
  · intro h m
    exact h (Legacy.osmoticEquiv m)

theorem transport_7 :
    (legacy_type% @FormalChem.Composition.MicroMacroBridges.osmoticPressure_taylor_remainder_bound) ↔ (type_of% @FormalChem.Composition.MicroMacroBridges.osmoticPressure_taylor_remainder_bound) := by
  constructor
  · intro h m
    exact h (Legacy.osmoticEquiv.symm m)
  · intro h m
    exact h (Legacy.osmoticEquiv m)

theorem transport_8 :
    (legacy_type% @FormalChem.Kinetics.OscillatoryInstability.autocatalytic_slice) ↔ (type_of% @FormalChem.Kinetics.OscillatoryInstability.autocatalytic_slice) := by
  constructor
  · intro h m
    exact h (Legacy.autocatalysisEquiv.symm m)
  · intro h m
    exact h (Legacy.autocatalysisEquiv m)

theorem transport_9 :
    (legacy_type% @FormalChem.Kinetics.OscillatoryInstability.positive_equilibrium_jacobian) ↔ (type_of% @FormalChem.Kinetics.OscillatoryInstability.positive_equilibrium_jacobian) := by
  constructor <;> intro h <;> simpa [brusselator_forall, Legacy.brusselatorEquiv] using h

theorem transport_10 :
    (legacy_type% @FormalChem.PolymerAndSoftMatter.DepletionInteraction.depth_linear_concentration) ↔ (type_of% @FormalChem.PolymerAndSoftMatter.DepletionInteraction.depth_linear_concentration) := by
  constructor
  · intro h m
    exact h (Legacy.osmoticEquiv.symm m)
  · intro h m
    exact h (Legacy.osmoticEquiv m)

theorem transport_11 :
    (legacy_type% @FormalChem.PolymerAndSoftMatter.DepletionInteraction.depth_strictMono_concentration) ↔ (type_of% @FormalChem.PolymerAndSoftMatter.DepletionInteraction.depth_strictMono_concentration) := by
  constructor
  · intro h m
    exact h (Legacy.osmoticEquiv.symm m)
  · intro h m
    exact h (Legacy.osmoticEquiv m)

theorem transport_12 :
    (legacy_type% @FormalChem.PolymerAndSoftMatter.DepletionInteraction.ideal_attraction_range) ↔ (type_of% @FormalChem.PolymerAndSoftMatter.DepletionInteraction.ideal_attraction_range) := by
  constructor
  · intro h m
    exact h (Legacy.osmoticEquiv.symm m)
  · intro h m
    exact h (Legacy.osmoticEquiv m)

theorem transport_13 :
    (legacy_type% @FormalChem.PolymerAndSoftMatter.DepletionInteraction.potential_strictAnti_concentration) ↔ (type_of% @FormalChem.PolymerAndSoftMatter.DepletionInteraction.potential_strictAnti_concentration) := by
  constructor
  · intro h m
    exact h (Legacy.osmoticEquiv.symm m)
  · intro h m
    exact h (Legacy.osmoticEquiv m)

theorem transport_14 :
    (legacy_type% @FormalChem.PolymerAndSoftMatter.DepletionInteraction.pressure_eq_number_density) ↔ (type_of% @FormalChem.PolymerAndSoftMatter.DepletionInteraction.pressure_eq_number_density) := by
  constructor
  · intro h m
    exact h (Legacy.osmoticEquiv.symm m)
  · intro h m
    exact h (Legacy.osmoticEquiv m)

theorem transport_15 :
    (legacy_type% @FormalChem.PolymerAndSoftMatter.DepletionInteraction.range_from_diffusion) ↔ (type_of% @FormalChem.PolymerAndSoftMatter.DepletionInteraction.range_from_diffusion) := by
  constructor
  · intro h x
    exact h (Legacy.stokesEquiv.symm x)
  · intro h x
    exact h (Legacy.stokesEquiv x)

theorem transport_16 :
    (legacy_type%
      @FormalChem.PolymerAndSoftMatter.FloryRehnerSwelling.FloryRehnerModel.kBT_pos) ↔
        (type_of%
          @FormalChem.PolymerAndSoftMatter.FloryRehnerSwelling.FloryRehnerModel.kBT_pos) := by
  constructor
  · intro h x
    exact h (Legacy.floryEquiv.symm x)
  · intro h x
    exact h (Legacy.floryEquiv x)

theorem transport_17 :
    (legacy_type% @FormalChem.PolymerAndSoftMatter.ReptationDynamics.discrete_rouse_limit) ↔ (type_of% @FormalChem.PolymerAndSoftMatter.ReptationDynamics.discrete_rouse_limit) := by
  constructor
  · intro h x T hT friction
    simpa [Legacy.gaussianEquiv, Legacy.Chemlib.PolymerAndSoftMatter.RouseDynamics.spring,
      Legacy.Chemlib.PolymerAndSoftMatter.GaussianChainSpring.density,
      _root_.Chemlib.PolymerAndSoftMatter.RouseDynamics.spring,
      _root_.Chemlib.PolymerAndSoftMatter.RouseDynamics.spring_eq,
      _root_.Chemlib.PolymerAndSoftMatter.GaussianChainSpring.stiffness_eq] using h (Legacy.gaussianEquiv.symm x) hT friction
  · intro h x T hT friction
    simpa [Legacy.gaussianEquiv, Legacy.Chemlib.PolymerAndSoftMatter.RouseDynamics.spring,
      Legacy.Chemlib.PolymerAndSoftMatter.GaussianChainSpring.density,
      _root_.Chemlib.PolymerAndSoftMatter.RouseDynamics.spring,
      _root_.Chemlib.PolymerAndSoftMatter.RouseDynamics.spring_eq,
      _root_.Chemlib.PolymerAndSoftMatter.GaussianChainSpring.stiffness_eq] using h (Legacy.gaussianEquiv x) hT friction

theorem transport_18 :
    (legacy_type% @FormalChem.PolymerAndSoftMatter.ReptationDynamics.discrete_rouse_to_renewal) ↔ (type_of% @FormalChem.PolymerAndSoftMatter.ReptationDynamics.discrete_rouse_to_renewal) := by
  constructor
  · intro h x T Ne a friction hT hNe ha hfric hEq
    simpa [Legacy.gaussianEquiv, Legacy.Chemlib.PolymerAndSoftMatter.RouseDynamics.spring,
      Legacy.Chemlib.PolymerAndSoftMatter.GaussianChainSpring.density,
      _root_.Chemlib.PolymerAndSoftMatter.RouseDynamics.spring,
      _root_.Chemlib.PolymerAndSoftMatter.RouseDynamics.spring_eq,
      _root_.Chemlib.PolymerAndSoftMatter.GaussianChainSpring.stiffness_eq] using h (Legacy.gaussianEquiv.symm x) hT hNe ha hfric hEq
  · intro h x T Ne a friction hT hNe ha hfric hEq
    simpa [Legacy.gaussianEquiv, Legacy.Chemlib.PolymerAndSoftMatter.RouseDynamics.spring,
      Legacy.Chemlib.PolymerAndSoftMatter.GaussianChainSpring.density,
      _root_.Chemlib.PolymerAndSoftMatter.RouseDynamics.spring,
      _root_.Chemlib.PolymerAndSoftMatter.RouseDynamics.spring_eq,
      _root_.Chemlib.PolymerAndSoftMatter.GaussianChainSpring.stiffness_eq] using h (Legacy.gaussianEquiv x) hT hNe ha hfric hEq

theorem transport_19 :
    (legacy_type% @FormalChem.PolymerAndSoftMatter.ReptationDynamics.gaussian_step_diffusion) ↔ (type_of% @FormalChem.PolymerAndSoftMatter.ReptationDynamics.gaussian_step_diffusion) := by
  constructor
  · intro h x time
    simpa [Legacy.gaussianEquiv, Legacy.Chemlib.PolymerAndSoftMatter.RouseDynamics.spring,
      Legacy.Chemlib.PolymerAndSoftMatter.GaussianChainSpring.density,
      _root_.Chemlib.PolymerAndSoftMatter.RouseDynamics.spring,
      _root_.Chemlib.PolymerAndSoftMatter.RouseDynamics.spring_eq,
      _root_.Chemlib.PolymerAndSoftMatter.GaussianChainSpring.stiffness_eq] using h (Legacy.gaussianEquiv.symm x) time
  · intro h x time
    simpa [Legacy.gaussianEquiv, Legacy.Chemlib.PolymerAndSoftMatter.RouseDynamics.spring,
      Legacy.Chemlib.PolymerAndSoftMatter.GaussianChainSpring.density,
      _root_.Chemlib.PolymerAndSoftMatter.RouseDynamics.spring,
      _root_.Chemlib.PolymerAndSoftMatter.RouseDynamics.spring_eq,
      _root_.Chemlib.PolymerAndSoftMatter.GaussianChainSpring.stiffness_eq] using h (Legacy.gaussianEquiv x) time

theorem transport_20 :
    (legacy_type% @FormalChem.PolymerAndSoftMatter.RubberElasticity.networkEnergy_eq_neoHookean) ↔ (type_of% @FormalChem.PolymerAndSoftMatter.RubberElasticity.networkEnergy_eq_neoHookean) := by
  constructor
  · intro h x
    exact h (Legacy.rubberEquiv.symm x)
  · intro h x
    exact h (Legacy.rubberEquiv x)

theorem transport_21 :
    (legacy_type% @FormalChem.PolymerAndSoftMatter.RubberElasticity.shearModulus_eq_molar) ↔ (type_of% @FormalChem.PolymerAndSoftMatter.RubberElasticity.shearModulus_eq_molar) := by
  constructor
  · intro h x
    exact h (Legacy.rubberEquiv.symm x)
  · intro h x
    exact h (Legacy.rubberEquiv x)

theorem transport_22 :
    (legacy_type% @FormalChem.PolymerAndSoftMatter.RubberElasticity.shearModulus_pos) ↔ (type_of% @FormalChem.PolymerAndSoftMatter.RubberElasticity.shearModulus_pos) := by
  constructor
  · intro h x
    exact h (Legacy.rubberEquiv.symm x)
  · intro h x
    exact h (Legacy.rubberEquiv x)

theorem transport_23 :
    (legacy_type% @FormalChem.PolymerAndSoftMatter.SoftMatterBiochemSynthesis.dilute_log_viscosity) ↔ (type_of% @FormalChem.PolymerAndSoftMatter.SoftMatterBiochemSynthesis.dilute_log_viscosity) := by
  constructor
  · intro h M
    exact h (Legacy.zimmEquiv.symm M)
  · intro h M
    exact h (Legacy.zimmEquiv M)

theorem transport_24 :
    (legacy_type% @FormalChem.PolymerAndSoftMatter.ZimmDynamics.ZimmDynamicsModel.flory_fox) ↔
      (type_of% @FormalChem.PolymerAndSoftMatter.ZimmDynamics.ZimmDynamicsModel.flory_fox) := by
  constructor
  · intro h M nu n hnu hn avogadro mass
    simpa [Legacy.zimmEquiv, Legacy.zimmModeEquiv, Legacy.gaussianEquiv,
      Legacy.FormalChem.PolymerAndSoftMatter.ZimmDynamics.ModelAssumptions.size,
      Legacy.FormalChem.PolymerAndSoftMatter.ZimmDynamics.ModelAssumptions.modeMobility,
      Legacy.FormalChem.PolymerAndSoftMatter.ZimmDynamics.ModelAssumptions.modeSpring,
      Legacy.FormalChem.PolymerAndSoftMatter.ZimmDynamics.ModelAssumptions.modeTime,
      Legacy.FormalChem.PolymerAndSoftMatter.ZimmDynamics.ModelAssumptions.timeFactor,
      Legacy.FormalChem.PolymerAndSoftMatter.ZimmDynamics.ModelAssumptions.floryFactor,
      Legacy.FormalChem.PolymerAndSoftMatter.ZimmDynamics.ZimmModeAssumptions.timeFactor,
      _root_.FormalChem.PolymerAndSoftMatter.ZimmDynamics.ZimmDynamicsModel.size,
      _root_.FormalChem.PolymerAndSoftMatter.ZimmDynamics.ZimmDynamicsModel.modeMobility,
      _root_.FormalChem.PolymerAndSoftMatter.ZimmDynamics.ZimmDynamicsModel.modeSpring,
      _root_.FormalChem.PolymerAndSoftMatter.ZimmDynamics.ZimmDynamicsModel.modeTime,
      _root_.FormalChem.PolymerAndSoftMatter.ZimmDynamics.ZimmDynamicsModel.timeFactor,
      _root_.FormalChem.PolymerAndSoftMatter.ZimmDynamics.ZimmDynamicsModel.floryFactor,
      _root_.FormalChem.PolymerAndSoftMatter.ZimmDynamics.ZimmModeAssumptions.timeFactor,
      Legacy.Chemlib.PolymerAndSoftMatter.RouseDynamics.spring,
      _root_.Chemlib.PolymerAndSoftMatter.RouseDynamics.spring,
      _root_.Chemlib.PolymerAndSoftMatter.RouseDynamics.spring_eq,
      _root_.Chemlib.PolymerAndSoftMatter.GaussianChainSpring.stiffness_eq] using h (Legacy.zimmEquiv.symm M) hnu hn avogadro mass
  · intro h M nu n hnu hn avogadro mass
    simpa [Legacy.zimmEquiv, Legacy.zimmModeEquiv, Legacy.gaussianEquiv,
      Legacy.FormalChem.PolymerAndSoftMatter.ZimmDynamics.ModelAssumptions.size,
      Legacy.FormalChem.PolymerAndSoftMatter.ZimmDynamics.ModelAssumptions.modeMobility,
      Legacy.FormalChem.PolymerAndSoftMatter.ZimmDynamics.ModelAssumptions.modeSpring,
      Legacy.FormalChem.PolymerAndSoftMatter.ZimmDynamics.ModelAssumptions.modeTime,
      Legacy.FormalChem.PolymerAndSoftMatter.ZimmDynamics.ModelAssumptions.timeFactor,
      Legacy.FormalChem.PolymerAndSoftMatter.ZimmDynamics.ModelAssumptions.floryFactor,
      Legacy.FormalChem.PolymerAndSoftMatter.ZimmDynamics.ZimmModeAssumptions.timeFactor,
      _root_.FormalChem.PolymerAndSoftMatter.ZimmDynamics.ZimmDynamicsModel.size,
      _root_.FormalChem.PolymerAndSoftMatter.ZimmDynamics.ZimmDynamicsModel.modeMobility,
      _root_.FormalChem.PolymerAndSoftMatter.ZimmDynamics.ZimmDynamicsModel.modeSpring,
      _root_.FormalChem.PolymerAndSoftMatter.ZimmDynamics.ZimmDynamicsModel.modeTime,
      _root_.FormalChem.PolymerAndSoftMatter.ZimmDynamics.ZimmDynamicsModel.timeFactor,
      _root_.FormalChem.PolymerAndSoftMatter.ZimmDynamics.ZimmDynamicsModel.floryFactor,
      _root_.FormalChem.PolymerAndSoftMatter.ZimmDynamics.ZimmModeAssumptions.timeFactor,
      Legacy.Chemlib.PolymerAndSoftMatter.RouseDynamics.spring,
      _root_.Chemlib.PolymerAndSoftMatter.RouseDynamics.spring,
      _root_.Chemlib.PolymerAndSoftMatter.RouseDynamics.spring_eq,
      _root_.Chemlib.PolymerAndSoftMatter.GaussianChainSpring.stiffness_eq] using h (Legacy.zimmEquiv M) hnu hn avogadro mass

theorem transport_25 :
    (legacy_type%
      @FormalChem.PolymerAndSoftMatter.ZimmDynamics.ZimmDynamicsModel.longest_time_size) ↔
        (type_of%
          @FormalChem.PolymerAndSoftMatter.ZimmDynamics.ZimmDynamicsModel.longest_time_size) := by
  constructor
  · intro h M nu n hn
    simpa [Legacy.zimmEquiv, Legacy.zimmModeEquiv, Legacy.gaussianEquiv,
      Legacy.FormalChem.PolymerAndSoftMatter.ZimmDynamics.ModelAssumptions.size,
      Legacy.FormalChem.PolymerAndSoftMatter.ZimmDynamics.ModelAssumptions.modeMobility,
      Legacy.FormalChem.PolymerAndSoftMatter.ZimmDynamics.ModelAssumptions.modeSpring,
      Legacy.FormalChem.PolymerAndSoftMatter.ZimmDynamics.ModelAssumptions.modeTime,
      Legacy.FormalChem.PolymerAndSoftMatter.ZimmDynamics.ModelAssumptions.timeFactor,
      Legacy.FormalChem.PolymerAndSoftMatter.ZimmDynamics.ModelAssumptions.floryFactor,
      Legacy.FormalChem.PolymerAndSoftMatter.ZimmDynamics.ZimmModeAssumptions.timeFactor,
      _root_.FormalChem.PolymerAndSoftMatter.ZimmDynamics.ZimmDynamicsModel.size,
      _root_.FormalChem.PolymerAndSoftMatter.ZimmDynamics.ZimmDynamicsModel.modeMobility,
      _root_.FormalChem.PolymerAndSoftMatter.ZimmDynamics.ZimmDynamicsModel.modeSpring,
      _root_.FormalChem.PolymerAndSoftMatter.ZimmDynamics.ZimmDynamicsModel.modeTime,
      _root_.FormalChem.PolymerAndSoftMatter.ZimmDynamics.ZimmDynamicsModel.timeFactor,
      _root_.FormalChem.PolymerAndSoftMatter.ZimmDynamics.ZimmDynamicsModel.floryFactor,
      _root_.FormalChem.PolymerAndSoftMatter.ZimmDynamics.ZimmModeAssumptions.timeFactor,
      Legacy.Chemlib.PolymerAndSoftMatter.RouseDynamics.spring,
      _root_.Chemlib.PolymerAndSoftMatter.RouseDynamics.spring,
      _root_.Chemlib.PolymerAndSoftMatter.RouseDynamics.spring_eq,
      _root_.Chemlib.PolymerAndSoftMatter.GaussianChainSpring.stiffness_eq] using h (Legacy.zimmEquiv.symm M) hn
  · intro h M nu n hn
    simpa [Legacy.zimmEquiv, Legacy.zimmModeEquiv, Legacy.gaussianEquiv,
      Legacy.FormalChem.PolymerAndSoftMatter.ZimmDynamics.ModelAssumptions.size,
      Legacy.FormalChem.PolymerAndSoftMatter.ZimmDynamics.ModelAssumptions.modeMobility,
      Legacy.FormalChem.PolymerAndSoftMatter.ZimmDynamics.ModelAssumptions.modeSpring,
      Legacy.FormalChem.PolymerAndSoftMatter.ZimmDynamics.ModelAssumptions.modeTime,
      Legacy.FormalChem.PolymerAndSoftMatter.ZimmDynamics.ModelAssumptions.timeFactor,
      Legacy.FormalChem.PolymerAndSoftMatter.ZimmDynamics.ModelAssumptions.floryFactor,
      Legacy.FormalChem.PolymerAndSoftMatter.ZimmDynamics.ZimmModeAssumptions.timeFactor,
      _root_.FormalChem.PolymerAndSoftMatter.ZimmDynamics.ZimmDynamicsModel.size,
      _root_.FormalChem.PolymerAndSoftMatter.ZimmDynamics.ZimmDynamicsModel.modeMobility,
      _root_.FormalChem.PolymerAndSoftMatter.ZimmDynamics.ZimmDynamicsModel.modeSpring,
      _root_.FormalChem.PolymerAndSoftMatter.ZimmDynamics.ZimmDynamicsModel.modeTime,
      _root_.FormalChem.PolymerAndSoftMatter.ZimmDynamics.ZimmDynamicsModel.timeFactor,
      _root_.FormalChem.PolymerAndSoftMatter.ZimmDynamics.ZimmDynamicsModel.floryFactor,
      _root_.FormalChem.PolymerAndSoftMatter.ZimmDynamics.ZimmModeAssumptions.timeFactor,
      Legacy.Chemlib.PolymerAndSoftMatter.RouseDynamics.spring,
      _root_.Chemlib.PolymerAndSoftMatter.RouseDynamics.spring,
      _root_.Chemlib.PolymerAndSoftMatter.RouseDynamics.spring_eq,
      _root_.Chemlib.PolymerAndSoftMatter.GaussianChainSpring.stiffness_eq] using h (Legacy.zimmEquiv M) hn

theorem transport_26 :
    (legacy_type% @FormalChem.PolymerAndSoftMatter.ZimmDynamics.ZimmDynamicsModel.mark_houwink)
      ↔ (type_of% @FormalChem.PolymerAndSoftMatter.ZimmDynamics.ZimmDynamicsModel.mark_houwink)
        := by
  constructor
  · intro h M nu m mass hnu hm hM avogadro
    simpa [Legacy.zimmEquiv, Legacy.zimmModeEquiv, Legacy.gaussianEquiv,
      Legacy.FormalChem.PolymerAndSoftMatter.ZimmDynamics.ModelAssumptions.size,
      Legacy.FormalChem.PolymerAndSoftMatter.ZimmDynamics.ModelAssumptions.modeMobility,
      Legacy.FormalChem.PolymerAndSoftMatter.ZimmDynamics.ModelAssumptions.modeSpring,
      Legacy.FormalChem.PolymerAndSoftMatter.ZimmDynamics.ModelAssumptions.modeTime,
      Legacy.FormalChem.PolymerAndSoftMatter.ZimmDynamics.ModelAssumptions.timeFactor,
      Legacy.FormalChem.PolymerAndSoftMatter.ZimmDynamics.ModelAssumptions.floryFactor,
      Legacy.FormalChem.PolymerAndSoftMatter.ZimmDynamics.ZimmModeAssumptions.timeFactor,
      _root_.FormalChem.PolymerAndSoftMatter.ZimmDynamics.ZimmDynamicsModel.size,
      _root_.FormalChem.PolymerAndSoftMatter.ZimmDynamics.ZimmDynamicsModel.modeMobility,
      _root_.FormalChem.PolymerAndSoftMatter.ZimmDynamics.ZimmDynamicsModel.modeSpring,
      _root_.FormalChem.PolymerAndSoftMatter.ZimmDynamics.ZimmDynamicsModel.modeTime,
      _root_.FormalChem.PolymerAndSoftMatter.ZimmDynamics.ZimmDynamicsModel.timeFactor,
      _root_.FormalChem.PolymerAndSoftMatter.ZimmDynamics.ZimmDynamicsModel.floryFactor,
      _root_.FormalChem.PolymerAndSoftMatter.ZimmDynamics.ZimmModeAssumptions.timeFactor,
      Legacy.Chemlib.PolymerAndSoftMatter.RouseDynamics.spring,
      _root_.Chemlib.PolymerAndSoftMatter.RouseDynamics.spring,
      _root_.Chemlib.PolymerAndSoftMatter.RouseDynamics.spring_eq,
      _root_.Chemlib.PolymerAndSoftMatter.GaussianChainSpring.stiffness_eq] using h (Legacy.zimmEquiv.symm M) hnu hm hM avogadro
  · intro h M nu m mass hnu hm hM avogadro
    simpa [Legacy.zimmEquiv, Legacy.zimmModeEquiv, Legacy.gaussianEquiv,
      Legacy.FormalChem.PolymerAndSoftMatter.ZimmDynamics.ModelAssumptions.size,
      Legacy.FormalChem.PolymerAndSoftMatter.ZimmDynamics.ModelAssumptions.modeMobility,
      Legacy.FormalChem.PolymerAndSoftMatter.ZimmDynamics.ModelAssumptions.modeSpring,
      Legacy.FormalChem.PolymerAndSoftMatter.ZimmDynamics.ModelAssumptions.modeTime,
      Legacy.FormalChem.PolymerAndSoftMatter.ZimmDynamics.ModelAssumptions.timeFactor,
      Legacy.FormalChem.PolymerAndSoftMatter.ZimmDynamics.ModelAssumptions.floryFactor,
      Legacy.FormalChem.PolymerAndSoftMatter.ZimmDynamics.ZimmModeAssumptions.timeFactor,
      _root_.FormalChem.PolymerAndSoftMatter.ZimmDynamics.ZimmDynamicsModel.size,
      _root_.FormalChem.PolymerAndSoftMatter.ZimmDynamics.ZimmDynamicsModel.modeMobility,
      _root_.FormalChem.PolymerAndSoftMatter.ZimmDynamics.ZimmDynamicsModel.modeSpring,
      _root_.FormalChem.PolymerAndSoftMatter.ZimmDynamics.ZimmDynamicsModel.modeTime,
      _root_.FormalChem.PolymerAndSoftMatter.ZimmDynamics.ZimmDynamicsModel.timeFactor,
      _root_.FormalChem.PolymerAndSoftMatter.ZimmDynamics.ZimmDynamicsModel.floryFactor,
      _root_.FormalChem.PolymerAndSoftMatter.ZimmDynamics.ZimmModeAssumptions.timeFactor,
      Legacy.Chemlib.PolymerAndSoftMatter.RouseDynamics.spring,
      _root_.Chemlib.PolymerAndSoftMatter.RouseDynamics.spring,
      _root_.Chemlib.PolymerAndSoftMatter.RouseDynamics.spring_eq,
      _root_.Chemlib.PolymerAndSoftMatter.GaussianChainSpring.stiffness_eq] using h (Legacy.zimmEquiv M) hnu hm hM avogadro

theorem transport_27 :
    (legacy_type%
      @FormalChem.PolymerAndSoftMatter.ZimmDynamics.ZimmDynamicsModel.rouse_ratio_scaling) ↔
        (type_of%
          @FormalChem.PolymerAndSoftMatter.ZimmDynamics.ZimmDynamicsModel.rouse_ratio_scaling) := by
  constructor
  · intro h M nu friction hf
    simpa [Legacy.zimmEquiv, Legacy.zimmModeEquiv, Legacy.gaussianEquiv,
      Legacy.FormalChem.PolymerAndSoftMatter.ZimmDynamics.ModelAssumptions.size,
      Legacy.FormalChem.PolymerAndSoftMatter.ZimmDynamics.ModelAssumptions.modeMobility,
      Legacy.FormalChem.PolymerAndSoftMatter.ZimmDynamics.ModelAssumptions.modeSpring,
      Legacy.FormalChem.PolymerAndSoftMatter.ZimmDynamics.ModelAssumptions.modeTime,
      Legacy.FormalChem.PolymerAndSoftMatter.ZimmDynamics.ModelAssumptions.timeFactor,
      Legacy.FormalChem.PolymerAndSoftMatter.ZimmDynamics.ModelAssumptions.floryFactor,
      Legacy.FormalChem.PolymerAndSoftMatter.ZimmDynamics.ZimmModeAssumptions.timeFactor,
      _root_.FormalChem.PolymerAndSoftMatter.ZimmDynamics.ZimmDynamicsModel.size,
      _root_.FormalChem.PolymerAndSoftMatter.ZimmDynamics.ZimmDynamicsModel.modeMobility,
      _root_.FormalChem.PolymerAndSoftMatter.ZimmDynamics.ZimmDynamicsModel.modeSpring,
      _root_.FormalChem.PolymerAndSoftMatter.ZimmDynamics.ZimmDynamicsModel.modeTime,
      _root_.FormalChem.PolymerAndSoftMatter.ZimmDynamics.ZimmDynamicsModel.timeFactor,
      _root_.FormalChem.PolymerAndSoftMatter.ZimmDynamics.ZimmDynamicsModel.floryFactor,
      _root_.FormalChem.PolymerAndSoftMatter.ZimmDynamics.ZimmModeAssumptions.timeFactor,
      Legacy.Chemlib.PolymerAndSoftMatter.RouseDynamics.spring,
      _root_.Chemlib.PolymerAndSoftMatter.RouseDynamics.spring,
      _root_.Chemlib.PolymerAndSoftMatter.RouseDynamics.spring_eq,
      _root_.Chemlib.PolymerAndSoftMatter.GaussianChainSpring.stiffness_eq] using h (Legacy.zimmEquiv.symm M) nu hf
  · intro h M nu friction hf
    simpa [Legacy.zimmEquiv, Legacy.zimmModeEquiv, Legacy.gaussianEquiv,
      Legacy.FormalChem.PolymerAndSoftMatter.ZimmDynamics.ModelAssumptions.size,
      Legacy.FormalChem.PolymerAndSoftMatter.ZimmDynamics.ModelAssumptions.modeMobility,
      Legacy.FormalChem.PolymerAndSoftMatter.ZimmDynamics.ModelAssumptions.modeSpring,
      Legacy.FormalChem.PolymerAndSoftMatter.ZimmDynamics.ModelAssumptions.modeTime,
      Legacy.FormalChem.PolymerAndSoftMatter.ZimmDynamics.ModelAssumptions.timeFactor,
      Legacy.FormalChem.PolymerAndSoftMatter.ZimmDynamics.ModelAssumptions.floryFactor,
      Legacy.FormalChem.PolymerAndSoftMatter.ZimmDynamics.ZimmModeAssumptions.timeFactor,
      _root_.FormalChem.PolymerAndSoftMatter.ZimmDynamics.ZimmDynamicsModel.size,
      _root_.FormalChem.PolymerAndSoftMatter.ZimmDynamics.ZimmDynamicsModel.modeMobility,
      _root_.FormalChem.PolymerAndSoftMatter.ZimmDynamics.ZimmDynamicsModel.modeSpring,
      _root_.FormalChem.PolymerAndSoftMatter.ZimmDynamics.ZimmDynamicsModel.modeTime,
      _root_.FormalChem.PolymerAndSoftMatter.ZimmDynamics.ZimmDynamicsModel.timeFactor,
      _root_.FormalChem.PolymerAndSoftMatter.ZimmDynamics.ZimmDynamicsModel.floryFactor,
      _root_.FormalChem.PolymerAndSoftMatter.ZimmDynamics.ZimmModeAssumptions.timeFactor,
      Legacy.Chemlib.PolymerAndSoftMatter.RouseDynamics.spring,
      _root_.Chemlib.PolymerAndSoftMatter.RouseDynamics.spring,
      _root_.Chemlib.PolymerAndSoftMatter.RouseDynamics.spring_eq,
      _root_.Chemlib.PolymerAndSoftMatter.GaussianChainSpring.stiffness_eq] using h (Legacy.zimmEquiv M) nu hf

theorem transport_28 :
    (legacy_type% @FormalChem.PolymerAndSoftMatter.ZimmDynamics.ZimmModeAssumptions.rouse_ratio_scaling) ↔ (type_of% @FormalChem.PolymerAndSoftMatter.ZimmDynamics.ZimmModeAssumptions.rouse_ratio_scaling) := by
  constructor
  · intro h nu Z M friction hf
    simpa [Legacy.zimmEquiv, Legacy.zimmModeEquiv, Legacy.gaussianEquiv,
      Legacy.FormalChem.PolymerAndSoftMatter.ZimmDynamics.ModelAssumptions.size,
      Legacy.FormalChem.PolymerAndSoftMatter.ZimmDynamics.ModelAssumptions.modeMobility,
      Legacy.FormalChem.PolymerAndSoftMatter.ZimmDynamics.ModelAssumptions.modeSpring,
      Legacy.FormalChem.PolymerAndSoftMatter.ZimmDynamics.ModelAssumptions.modeTime,
      Legacy.FormalChem.PolymerAndSoftMatter.ZimmDynamics.ModelAssumptions.timeFactor,
      Legacy.FormalChem.PolymerAndSoftMatter.ZimmDynamics.ModelAssumptions.floryFactor,
      Legacy.FormalChem.PolymerAndSoftMatter.ZimmDynamics.ZimmModeAssumptions.timeFactor,
      _root_.FormalChem.PolymerAndSoftMatter.ZimmDynamics.ZimmDynamicsModel.size,
      _root_.FormalChem.PolymerAndSoftMatter.ZimmDynamics.ZimmDynamicsModel.modeMobility,
      _root_.FormalChem.PolymerAndSoftMatter.ZimmDynamics.ZimmDynamicsModel.modeSpring,
      _root_.FormalChem.PolymerAndSoftMatter.ZimmDynamics.ZimmDynamicsModel.modeTime,
      _root_.FormalChem.PolymerAndSoftMatter.ZimmDynamics.ZimmDynamicsModel.timeFactor,
      _root_.FormalChem.PolymerAndSoftMatter.ZimmDynamics.ZimmDynamicsModel.floryFactor,
      _root_.FormalChem.PolymerAndSoftMatter.ZimmDynamics.ZimmModeAssumptions.timeFactor,
      Legacy.Chemlib.PolymerAndSoftMatter.RouseDynamics.spring,
      _root_.Chemlib.PolymerAndSoftMatter.RouseDynamics.spring,
      _root_.Chemlib.PolymerAndSoftMatter.RouseDynamics.spring_eq,
      _root_.Chemlib.PolymerAndSoftMatter.GaussianChainSpring.stiffness_eq] using h (Legacy.zimmModeEquiv.symm Z) (Legacy.zimmEquiv.symm M) hf
  · intro h nu Z M friction hf
    simpa [Legacy.zimmEquiv, Legacy.zimmModeEquiv, Legacy.gaussianEquiv,
      Legacy.FormalChem.PolymerAndSoftMatter.ZimmDynamics.ModelAssumptions.size,
      Legacy.FormalChem.PolymerAndSoftMatter.ZimmDynamics.ModelAssumptions.modeMobility,
      Legacy.FormalChem.PolymerAndSoftMatter.ZimmDynamics.ModelAssumptions.modeSpring,
      Legacy.FormalChem.PolymerAndSoftMatter.ZimmDynamics.ModelAssumptions.modeTime,
      Legacy.FormalChem.PolymerAndSoftMatter.ZimmDynamics.ModelAssumptions.timeFactor,
      Legacy.FormalChem.PolymerAndSoftMatter.ZimmDynamics.ModelAssumptions.floryFactor,
      Legacy.FormalChem.PolymerAndSoftMatter.ZimmDynamics.ZimmModeAssumptions.timeFactor,
      _root_.FormalChem.PolymerAndSoftMatter.ZimmDynamics.ZimmDynamicsModel.size,
      _root_.FormalChem.PolymerAndSoftMatter.ZimmDynamics.ZimmDynamicsModel.modeMobility,
      _root_.FormalChem.PolymerAndSoftMatter.ZimmDynamics.ZimmDynamicsModel.modeSpring,
      _root_.FormalChem.PolymerAndSoftMatter.ZimmDynamics.ZimmDynamicsModel.modeTime,
      _root_.FormalChem.PolymerAndSoftMatter.ZimmDynamics.ZimmDynamicsModel.timeFactor,
      _root_.FormalChem.PolymerAndSoftMatter.ZimmDynamics.ZimmDynamicsModel.floryFactor,
      _root_.FormalChem.PolymerAndSoftMatter.ZimmDynamics.ZimmModeAssumptions.timeFactor,
      Legacy.Chemlib.PolymerAndSoftMatter.RouseDynamics.spring,
      _root_.Chemlib.PolymerAndSoftMatter.RouseDynamics.spring,
      _root_.Chemlib.PolymerAndSoftMatter.RouseDynamics.spring_eq,
      _root_.Chemlib.PolymerAndSoftMatter.GaussianChainSpring.stiffness_eq] using h (Legacy.zimmModeEquiv Z) (Legacy.zimmEquiv M) hf

theorem transport_29 :
    (legacy_type% @FormalChem.PolymerAndSoftMatter.ZimmDynamics.gaussian_inverse_distance) ↔ (type_of% @FormalChem.PolymerAndSoftMatter.ZimmDynamics.gaussian_inverse_distance) := by
  constructor
  · intro h M
    exact h (Legacy.gaussianEquiv.symm M)
  · intro h M
    exact h (Legacy.gaussianEquiv M)

theorem transport_30 :
    (legacy_type% @FormalChem.PolymerAndSoftMatter.ZimmDynamics.worked_example) ↔ (type_of% @FormalChem.PolymerAndSoftMatter.ZimmDynamics.worked_example) := by
  constructor <;> intro _ <;>
    norm_num [Legacy.zimmEquiv, Legacy.zimmModeEquiv, Legacy.gaussianEquiv, Legacy.freelyJointedChainEquiv,
      Legacy.Chemlib.PolymerAndSoftMatter.FreelyJointedChain.unitChain,
      _root_.Chemlib.PolymerAndSoftMatter.FreelyJointedChain.unitChain,
      _root_.FormalChem.PolymerAndSoftMatter.ZimmDynamics.hydrodynamicRadius,
      _root_.FormalChem.PolymerAndSoftMatter.ZimmDynamics.kirkwood,
      _root_.FormalChem.PolymerAndSoftMatter.ZimmDynamics.beadMobility,
      _root_.FormalChem.PolymerAndSoftMatter.ZimmDynamics.pairSum,
      _root_.Chemlib.PolymerAndSoftMatter.FreelyJointedChain.unitChain,
      Legacy.Chemlib.PolymerAndSoftMatter.RouseDynamics.spring,
      Legacy.FormalChem.PolymerAndSoftMatter.ZimmDynamics.ModelAssumptions.modeTime,
      Legacy.FormalChem.PolymerAndSoftMatter.ZimmDynamics.ModelAssumptions.modeMobility,
      Legacy.FormalChem.PolymerAndSoftMatter.ZimmDynamics.ModelAssumptions.modeSpring,
      Legacy.FormalChem.PolymerAndSoftMatter.ZimmDynamics.ModelAssumptions.size,
      _root_.FormalChem.PolymerAndSoftMatter.ZimmDynamics.ZimmDynamicsModel.modeTime,
      _root_.FormalChem.PolymerAndSoftMatter.ZimmDynamics.ZimmDynamicsModel.modeMobility,
      _root_.FormalChem.PolymerAndSoftMatter.ZimmDynamics.ZimmDynamicsModel.modeSpring,
      _root_.FormalChem.PolymerAndSoftMatter.ZimmDynamics.ZimmDynamicsModel.size,
      _root_.Chemlib.PolymerAndSoftMatter.RouseDynamics.spring_eq,
      _root_.Chemlib.PolymerAndSoftMatter.GaussianChainSpring.stiffness_eq] <;>
    field_simp [Real.pi_ne_zero] <;> ring

theorem transport_31 :
    (legacy_type% @FormalChem.QuantumChemistry.FermiGoldenRule.model_transition_probability) ↔ (type_of% @FormalChem.QuantumChemistry.FermiGoldenRule.model_transition_probability) := by
  constructor
  · intro h n M i h₀ t
    exact h (Legacy.perturbationEquiv.symm M) i h₀ t
  · intro h n M i h₀ t
    exact h (Legacy.perturbationEquiv M) i h₀ t

theorem transport_32 :
    (legacy_type% @FormalChem.QuantumChemistry.JahnTeller.adapted_row_slope) ↔ (type_of% @FormalChem.QuantumChemistry.JahnTeller.adapted_row_slope) := by
  constructor <;> intro h <;> exact h

theorem transport_33 :
    (legacy_type% @FormalChem.QuantumChemistry.Koopmans.canonical_ionization_potential) ↔ (type_of% @FormalChem.QuantumChemistry.Koopmans.canonical_ionization_potential) := by
  constructor
  · intro h n m M
    exact h (Legacy.brillouinEquiv.symm M)
  · intro h n m M
    exact h (Legacy.brillouinEquiv M)

theorem transport_34 :
    (legacy_type% @FormalChem.QuantumChemistry.Koopmans.fockMatrix_occupiedSet) ↔ (type_of% @FormalChem.QuantumChemistry.Koopmans.fockMatrix_occupiedSet) := by
  constructor
  · intro h n m M
    exact h (Legacy.brillouinEquiv.symm M)
  · intro h n m M
    exact h (Legacy.brillouinEquiv M)

theorem transport_35 :
    (legacy_type% @FormalChem.QuantumChemistry.Koopmans.fock_occupied_action) ↔ (type_of% @FormalChem.QuantumChemistry.Koopmans.fock_occupied_action) := by
  constructor
  · intro h n m M
    exact h (Legacy.brillouinEquiv.symm M)
  · intro h n m M
    exact h (Legacy.brillouinEquiv M)

theorem transport_36 :
    (legacy_type% @FormalChem.QuantumChemistry.Koopmans.occupied_rayleigh_bounds) ↔ (type_of% @FormalChem.QuantumChemistry.Koopmans.occupied_rayleigh_bounds) := by
  constructor
  · intro h n m M
    exact h (Legacy.brillouinEquiv.symm M)
  · intro h n m M
    exact h (Legacy.brillouinEquiv M)

theorem transport_37 :
    (legacy_type% @FormalChem.QuantumChemistry.Koopmans.single_hole_bracketing) ↔ (type_of% @FormalChem.QuantumChemistry.Koopmans.single_hole_bracketing) := by
  constructor
  · intro h n m M
    exact h (Legacy.brillouinEquiv.symm M)
  · intro h n m M
    exact h (Legacy.brillouinEquiv M)

theorem transport_38 :
    (legacy_type% @FormalChem.QuantumChemistry.MollerPlesset.doubles_coupling) ↔ (type_of% @FormalChem.QuantumChemistry.MollerPlesset.doubles_coupling) := by
  constructor
  · intro h n m M q
    convert (h (Legacy.mollerPlessetEquiv.symm M) q) using 1 <;> rfl
  · intro h n m M q
    convert (h (Legacy.mollerPlessetEquiv M) q) using 1 <;> rfl

theorem transport_39 :
    (legacy_type% @FormalChem.QuantumChemistry.MollerPlesset.first_order_hartree_fock) ↔ (type_of% @FormalChem.QuantumChemistry.MollerPlesset.first_order_hartree_fock) := by
  constructor
  · intro h n m M hs e w hw h0 he
    let hsL : ∀ x : _root_.FormalChem.QuantumChemistry.MollerPlesset.Excitation n m,
        Legacy.FormalChem.QuantumChemistry.MollerPlesset.level
          (Legacy.mollerPlessetEquiv.symm M).ε (some x) ≠
        Legacy.FormalChem.QuantumChemistry.MollerPlesset.level
          (Legacy.mollerPlessetEquiv.symm M).ε none := by
      simpa [Legacy.mollerPlessetEquiv, Legacy.brillouinEquiv, Legacy.FormalChem.QuantumChemistry.MollerPlesset.level,
      Legacy.FormalChem.QuantumChemistry.MollerPlesset.ket,
      Legacy.FormalChem.QuantumChemistry.MollerPlesset.doubleIndex,
      Legacy.FormalChem.QuantumChemistry.MollerPlesset.fockOperator,
      Legacy.FormalChem.QuantumChemistry.MollerPlesset.series,
      Legacy.FormalChem.QuantumChemistry.MollerPlesset.electronic,
      Legacy.FormalChem.QuantumChemistry.MollerPlesset.fluctuation,
      Legacy.FormalChem.QuantumChemistry.MollerPlesset.correlation,
      Legacy.FormalChem.QuantumChemistry.MollerPlesset.integral,
      Legacy.Chemlib.QuantumChemistry.PerturbationSeries.ModelAssumptions.Eigenpair,
      Legacy.Chemlib.QuantumChemistry.PerturbationSeries.ModelAssumptions.row,
      Legacy.Chemlib.QuantumChemistry.PerturbationSeries.ModelAssumptions.rows,
      Legacy.Chemlib.QuantumChemistry.PerturbationSeries.ModelAssumptions.unperturbedMatrix,
      Legacy.Chemlib.QuantumChemistry.PerturbationSeries.ModelAssumptions.perturbation,
      _root_.FormalChem.QuantumChemistry.MollerPlesset.series,
      _root_.FormalChem.QuantumChemistry.MollerPlesset.ket,
      _root_.FormalChem.QuantumChemistry.MollerPlesset.doubleIndex,
      _root_.FormalChem.QuantumChemistry.MollerPlesset.fockOperator,
      _root_.FormalChem.QuantumChemistry.MollerPlesset.electronic,
      _root_.FormalChem.QuantumChemistry.MollerPlesset.fluctuation,
      _root_.FormalChem.QuantumChemistry.MollerPlesset.correlation,
      _root_.FormalChem.QuantumChemistry.MollerPlesset.integral,
      _root_.Chemlib.QuantumChemistry.PerturbationSeries.PerturbationModel.Eigenpair,
      _root_.Chemlib.QuantumChemistry.PerturbationSeries.PerturbationModel.row,
      _root_.Chemlib.QuantumChemistry.PerturbationSeries.PerturbationModel.rows] using hs
    simpa [Legacy.mollerPlessetEquiv, Legacy.brillouinEquiv, Legacy.FormalChem.QuantumChemistry.MollerPlesset.level,
      Legacy.FormalChem.QuantumChemistry.MollerPlesset.ket,
      Legacy.FormalChem.QuantumChemistry.MollerPlesset.doubleIndex,
      Legacy.FormalChem.QuantumChemistry.MollerPlesset.fockOperator,
      Legacy.FormalChem.QuantumChemistry.MollerPlesset.series,
      Legacy.FormalChem.QuantumChemistry.MollerPlesset.electronic,
      Legacy.FormalChem.QuantumChemistry.MollerPlesset.fluctuation,
      Legacy.FormalChem.QuantumChemistry.MollerPlesset.correlation,
      Legacy.FormalChem.QuantumChemistry.MollerPlesset.integral,
      Legacy.Chemlib.QuantumChemistry.PerturbationSeries.ModelAssumptions.Eigenpair,
      Legacy.Chemlib.QuantumChemistry.PerturbationSeries.ModelAssumptions.row,
      Legacy.Chemlib.QuantumChemistry.PerturbationSeries.ModelAssumptions.rows,
      Legacy.Chemlib.QuantumChemistry.PerturbationSeries.ModelAssumptions.unperturbedMatrix,
      Legacy.Chemlib.QuantumChemistry.PerturbationSeries.ModelAssumptions.perturbation,
      _root_.FormalChem.QuantumChemistry.MollerPlesset.series,
      _root_.FormalChem.QuantumChemistry.MollerPlesset.ket,
      _root_.FormalChem.QuantumChemistry.MollerPlesset.doubleIndex,
      _root_.FormalChem.QuantumChemistry.MollerPlesset.fockOperator,
      _root_.FormalChem.QuantumChemistry.MollerPlesset.electronic,
      _root_.FormalChem.QuantumChemistry.MollerPlesset.fluctuation,
      _root_.FormalChem.QuantumChemistry.MollerPlesset.correlation,
      _root_.FormalChem.QuantumChemistry.MollerPlesset.integral,
      _root_.Chemlib.QuantumChemistry.PerturbationSeries.PerturbationModel.Eigenpair,
      _root_.Chemlib.QuantumChemistry.PerturbationSeries.PerturbationModel.row,
      _root_.Chemlib.QuantumChemistry.PerturbationSeries.PerturbationModel.rows] using
      h (M := Legacy.mollerPlessetEquiv.symm M) (hs := hsL) (e := e) (w := w) hw h0 he
  · intro h n m M hs e w hw h0 he
    let hsR : ∀ x : _root_.FormalChem.QuantumChemistry.MollerPlesset.Excitation n m,
        _root_.FormalChem.QuantumChemistry.MollerPlesset.level
          (Legacy.mollerPlessetEquiv M).ε (some x) ≠
        _root_.FormalChem.QuantumChemistry.MollerPlesset.level
          (Legacy.mollerPlessetEquiv M).ε none := by
      simpa [Legacy.mollerPlessetEquiv, Legacy.brillouinEquiv, Legacy.FormalChem.QuantumChemistry.MollerPlesset.level,
      Legacy.FormalChem.QuantumChemistry.MollerPlesset.ket,
      Legacy.FormalChem.QuantumChemistry.MollerPlesset.doubleIndex,
      Legacy.FormalChem.QuantumChemistry.MollerPlesset.fockOperator,
      Legacy.FormalChem.QuantumChemistry.MollerPlesset.series,
      Legacy.FormalChem.QuantumChemistry.MollerPlesset.electronic,
      Legacy.FormalChem.QuantumChemistry.MollerPlesset.fluctuation,
      Legacy.FormalChem.QuantumChemistry.MollerPlesset.correlation,
      Legacy.FormalChem.QuantumChemistry.MollerPlesset.integral,
      Legacy.Chemlib.QuantumChemistry.PerturbationSeries.ModelAssumptions.Eigenpair,
      Legacy.Chemlib.QuantumChemistry.PerturbationSeries.ModelAssumptions.row,
      Legacy.Chemlib.QuantumChemistry.PerturbationSeries.ModelAssumptions.rows,
      Legacy.Chemlib.QuantumChemistry.PerturbationSeries.ModelAssumptions.unperturbedMatrix,
      Legacy.Chemlib.QuantumChemistry.PerturbationSeries.ModelAssumptions.perturbation,
      _root_.FormalChem.QuantumChemistry.MollerPlesset.series,
      _root_.FormalChem.QuantumChemistry.MollerPlesset.ket,
      _root_.FormalChem.QuantumChemistry.MollerPlesset.doubleIndex,
      _root_.FormalChem.QuantumChemistry.MollerPlesset.fockOperator,
      _root_.FormalChem.QuantumChemistry.MollerPlesset.electronic,
      _root_.FormalChem.QuantumChemistry.MollerPlesset.fluctuation,
      _root_.FormalChem.QuantumChemistry.MollerPlesset.correlation,
      _root_.FormalChem.QuantumChemistry.MollerPlesset.integral,
      _root_.Chemlib.QuantumChemistry.PerturbationSeries.PerturbationModel.Eigenpair,
      _root_.Chemlib.QuantumChemistry.PerturbationSeries.PerturbationModel.row,
      _root_.Chemlib.QuantumChemistry.PerturbationSeries.PerturbationModel.rows] using hs
    simpa [Legacy.mollerPlessetEquiv, Legacy.brillouinEquiv, Legacy.FormalChem.QuantumChemistry.MollerPlesset.level,
      Legacy.FormalChem.QuantumChemistry.MollerPlesset.ket,
      Legacy.FormalChem.QuantumChemistry.MollerPlesset.doubleIndex,
      Legacy.FormalChem.QuantumChemistry.MollerPlesset.fockOperator,
      Legacy.FormalChem.QuantumChemistry.MollerPlesset.series,
      Legacy.FormalChem.QuantumChemistry.MollerPlesset.electronic,
      Legacy.FormalChem.QuantumChemistry.MollerPlesset.fluctuation,
      Legacy.FormalChem.QuantumChemistry.MollerPlesset.correlation,
      Legacy.FormalChem.QuantumChemistry.MollerPlesset.integral,
      Legacy.Chemlib.QuantumChemistry.PerturbationSeries.ModelAssumptions.Eigenpair,
      Legacy.Chemlib.QuantumChemistry.PerturbationSeries.ModelAssumptions.row,
      Legacy.Chemlib.QuantumChemistry.PerturbationSeries.ModelAssumptions.rows,
      Legacy.Chemlib.QuantumChemistry.PerturbationSeries.ModelAssumptions.unperturbedMatrix,
      Legacy.Chemlib.QuantumChemistry.PerturbationSeries.ModelAssumptions.perturbation,
      _root_.FormalChem.QuantumChemistry.MollerPlesset.series,
      _root_.FormalChem.QuantumChemistry.MollerPlesset.ket,
      _root_.FormalChem.QuantumChemistry.MollerPlesset.doubleIndex,
      _root_.FormalChem.QuantumChemistry.MollerPlesset.fockOperator,
      _root_.FormalChem.QuantumChemistry.MollerPlesset.electronic,
      _root_.FormalChem.QuantumChemistry.MollerPlesset.fluctuation,
      _root_.FormalChem.QuantumChemistry.MollerPlesset.correlation,
      _root_.FormalChem.QuantumChemistry.MollerPlesset.integral,
      _root_.Chemlib.QuantumChemistry.PerturbationSeries.PerturbationModel.Eigenpair,
      _root_.Chemlib.QuantumChemistry.PerturbationSeries.PerturbationModel.row,
      _root_.Chemlib.QuantumChemistry.PerturbationSeries.PerturbationModel.rows] using
      h (M := Legacy.mollerPlessetEquiv M) (hs := hsR) (e := e) (w := w) hw h0 he

theorem transport_40 :
    (legacy_type% @FormalChem.QuantumChemistry.MollerPlesset.mp_expansion) ↔ (type_of% @FormalChem.QuantumChemistry.MollerPlesset.mp_expansion) := by
  constructor
  · intro h n m M hg
    simpa [Legacy.mollerPlessetEquiv, Legacy.brillouinEquiv, Legacy.FormalChem.QuantumChemistry.MollerPlesset.level,
      Legacy.FormalChem.QuantumChemistry.MollerPlesset.ket,
      Legacy.FormalChem.QuantumChemistry.MollerPlesset.doubleIndex,
      Legacy.FormalChem.QuantumChemistry.MollerPlesset.fockOperator,
      Legacy.FormalChem.QuantumChemistry.MollerPlesset.series,
      Legacy.FormalChem.QuantumChemistry.MollerPlesset.electronic,
      Legacy.FormalChem.QuantumChemistry.MollerPlesset.fluctuation,
      Legacy.FormalChem.QuantumChemistry.MollerPlesset.correlation,
      Legacy.FormalChem.QuantumChemistry.MollerPlesset.integral,
      Legacy.Chemlib.QuantumChemistry.PerturbationSeries.ModelAssumptions.Eigenpair,
      Legacy.Chemlib.QuantumChemistry.PerturbationSeries.ModelAssumptions.row,
      Legacy.Chemlib.QuantumChemistry.PerturbationSeries.ModelAssumptions.rows,
      Legacy.Chemlib.QuantumChemistry.PerturbationSeries.ModelAssumptions.unperturbedMatrix,
      Legacy.Chemlib.QuantumChemistry.PerturbationSeries.ModelAssumptions.perturbation,
      _root_.FormalChem.QuantumChemistry.MollerPlesset.series,
      _root_.FormalChem.QuantumChemistry.MollerPlesset.ket,
      _root_.FormalChem.QuantumChemistry.MollerPlesset.doubleIndex,
      _root_.FormalChem.QuantumChemistry.MollerPlesset.fockOperator,
      _root_.FormalChem.QuantumChemistry.MollerPlesset.electronic,
      _root_.FormalChem.QuantumChemistry.MollerPlesset.fluctuation,
      _root_.FormalChem.QuantumChemistry.MollerPlesset.correlation,
      _root_.FormalChem.QuantumChemistry.MollerPlesset.integral,
      _root_.Chemlib.QuantumChemistry.PerturbationSeries.PerturbationModel.Eigenpair,
      _root_.Chemlib.QuantumChemistry.PerturbationSeries.PerturbationModel.row,
      _root_.Chemlib.QuantumChemistry.PerturbationSeries.PerturbationModel.rows] using h (Legacy.mollerPlessetEquiv.symm M) hg
  · intro h n m M hg
    simpa [Legacy.mollerPlessetEquiv, Legacy.brillouinEquiv, Legacy.FormalChem.QuantumChemistry.MollerPlesset.level,
      Legacy.FormalChem.QuantumChemistry.MollerPlesset.ket,
      Legacy.FormalChem.QuantumChemistry.MollerPlesset.doubleIndex,
      Legacy.FormalChem.QuantumChemistry.MollerPlesset.fockOperator,
      Legacy.FormalChem.QuantumChemistry.MollerPlesset.series,
      Legacy.FormalChem.QuantumChemistry.MollerPlesset.electronic,
      Legacy.FormalChem.QuantumChemistry.MollerPlesset.fluctuation,
      Legacy.FormalChem.QuantumChemistry.MollerPlesset.correlation,
      Legacy.FormalChem.QuantumChemistry.MollerPlesset.integral,
      Legacy.Chemlib.QuantumChemistry.PerturbationSeries.ModelAssumptions.Eigenpair,
      Legacy.Chemlib.QuantumChemistry.PerturbationSeries.ModelAssumptions.row,
      Legacy.Chemlib.QuantumChemistry.PerturbationSeries.ModelAssumptions.rows,
      Legacy.Chemlib.QuantumChemistry.PerturbationSeries.ModelAssumptions.unperturbedMatrix,
      Legacy.Chemlib.QuantumChemistry.PerturbationSeries.ModelAssumptions.perturbation,
      _root_.FormalChem.QuantumChemistry.MollerPlesset.series,
      _root_.FormalChem.QuantumChemistry.MollerPlesset.ket,
      _root_.FormalChem.QuantumChemistry.MollerPlesset.doubleIndex,
      _root_.FormalChem.QuantumChemistry.MollerPlesset.fockOperator,
      _root_.FormalChem.QuantumChemistry.MollerPlesset.electronic,
      _root_.FormalChem.QuantumChemistry.MollerPlesset.fluctuation,
      _root_.FormalChem.QuantumChemistry.MollerPlesset.correlation,
      _root_.FormalChem.QuantumChemistry.MollerPlesset.integral,
      _root_.Chemlib.QuantumChemistry.PerturbationSeries.PerturbationModel.Eigenpair,
      _root_.Chemlib.QuantumChemistry.PerturbationSeries.PerturbationModel.row,
      _root_.Chemlib.QuantumChemistry.PerturbationSeries.PerturbationModel.rows] using h (Legacy.mollerPlessetEquiv M) hg

theorem transport_41 :
    (legacy_type% @FormalChem.QuantumChemistry.MollerPlesset.second_order_mp2) ↔ (type_of% @FormalChem.QuantumChemistry.MollerPlesset.second_order_mp2) := by
  constructor
  · intro h n m M hs e w hw h0 he
    let hsL : ∀ x : _root_.FormalChem.QuantumChemistry.MollerPlesset.Excitation n m,
        Legacy.FormalChem.QuantumChemistry.MollerPlesset.level
          (Legacy.mollerPlessetEquiv.symm M).ε (some x) ≠
        Legacy.FormalChem.QuantumChemistry.MollerPlesset.level
          (Legacy.mollerPlessetEquiv.symm M).ε none := by
      simpa [Legacy.mollerPlessetEquiv, Legacy.brillouinEquiv, Legacy.FormalChem.QuantumChemistry.MollerPlesset.level,
      Legacy.FormalChem.QuantumChemistry.MollerPlesset.ket,
      Legacy.FormalChem.QuantumChemistry.MollerPlesset.doubleIndex,
      Legacy.FormalChem.QuantumChemistry.MollerPlesset.fockOperator,
      Legacy.FormalChem.QuantumChemistry.MollerPlesset.series,
      Legacy.FormalChem.QuantumChemistry.MollerPlesset.electronic,
      Legacy.FormalChem.QuantumChemistry.MollerPlesset.fluctuation,
      Legacy.FormalChem.QuantumChemistry.MollerPlesset.correlation,
      Legacy.FormalChem.QuantumChemistry.MollerPlesset.integral,
      Legacy.Chemlib.QuantumChemistry.PerturbationSeries.ModelAssumptions.Eigenpair,
      Legacy.Chemlib.QuantumChemistry.PerturbationSeries.ModelAssumptions.row,
      Legacy.Chemlib.QuantumChemistry.PerturbationSeries.ModelAssumptions.rows,
      Legacy.Chemlib.QuantumChemistry.PerturbationSeries.ModelAssumptions.unperturbedMatrix,
      Legacy.Chemlib.QuantumChemistry.PerturbationSeries.ModelAssumptions.perturbation,
      _root_.FormalChem.QuantumChemistry.MollerPlesset.series,
      _root_.FormalChem.QuantumChemistry.MollerPlesset.ket,
      _root_.FormalChem.QuantumChemistry.MollerPlesset.doubleIndex,
      _root_.FormalChem.QuantumChemistry.MollerPlesset.fockOperator,
      _root_.FormalChem.QuantumChemistry.MollerPlesset.electronic,
      _root_.FormalChem.QuantumChemistry.MollerPlesset.fluctuation,
      _root_.FormalChem.QuantumChemistry.MollerPlesset.correlation,
      _root_.FormalChem.QuantumChemistry.MollerPlesset.integral,
      _root_.Chemlib.QuantumChemistry.PerturbationSeries.PerturbationModel.Eigenpair,
      _root_.Chemlib.QuantumChemistry.PerturbationSeries.PerturbationModel.row,
      _root_.Chemlib.QuantumChemistry.PerturbationSeries.PerturbationModel.rows] using hs
    simpa [Legacy.mollerPlessetEquiv, Legacy.brillouinEquiv, Legacy.FormalChem.QuantumChemistry.MollerPlesset.level,
      Legacy.FormalChem.QuantumChemistry.MollerPlesset.ket,
      Legacy.FormalChem.QuantumChemistry.MollerPlesset.doubleIndex,
      Legacy.FormalChem.QuantumChemistry.MollerPlesset.fockOperator,
      Legacy.FormalChem.QuantumChemistry.MollerPlesset.series,
      Legacy.FormalChem.QuantumChemistry.MollerPlesset.electronic,
      Legacy.FormalChem.QuantumChemistry.MollerPlesset.fluctuation,
      Legacy.FormalChem.QuantumChemistry.MollerPlesset.correlation,
      Legacy.FormalChem.QuantumChemistry.MollerPlesset.integral,
      Legacy.Chemlib.QuantumChemistry.PerturbationSeries.ModelAssumptions.Eigenpair,
      Legacy.Chemlib.QuantumChemistry.PerturbationSeries.ModelAssumptions.row,
      Legacy.Chemlib.QuantumChemistry.PerturbationSeries.ModelAssumptions.rows,
      Legacy.Chemlib.QuantumChemistry.PerturbationSeries.ModelAssumptions.unperturbedMatrix,
      Legacy.Chemlib.QuantumChemistry.PerturbationSeries.ModelAssumptions.perturbation,
      _root_.FormalChem.QuantumChemistry.MollerPlesset.series,
      _root_.FormalChem.QuantumChemistry.MollerPlesset.ket,
      _root_.FormalChem.QuantumChemistry.MollerPlesset.doubleIndex,
      _root_.FormalChem.QuantumChemistry.MollerPlesset.fockOperator,
      _root_.FormalChem.QuantumChemistry.MollerPlesset.electronic,
      _root_.FormalChem.QuantumChemistry.MollerPlesset.fluctuation,
      _root_.FormalChem.QuantumChemistry.MollerPlesset.correlation,
      _root_.FormalChem.QuantumChemistry.MollerPlesset.integral,
      _root_.Chemlib.QuantumChemistry.PerturbationSeries.PerturbationModel.Eigenpair,
      _root_.Chemlib.QuantumChemistry.PerturbationSeries.PerturbationModel.row,
      _root_.Chemlib.QuantumChemistry.PerturbationSeries.PerturbationModel.rows] using
      h (M := Legacy.mollerPlessetEquiv.symm M) (hs := hsL) (e := e) (w := w) hw h0 he
  · intro h n m M hs e w hw h0 he
    let hsR : ∀ x : _root_.FormalChem.QuantumChemistry.MollerPlesset.Excitation n m,
        _root_.FormalChem.QuantumChemistry.MollerPlesset.level
          (Legacy.mollerPlessetEquiv M).ε (some x) ≠
        _root_.FormalChem.QuantumChemistry.MollerPlesset.level
          (Legacy.mollerPlessetEquiv M).ε none := by
      simpa [Legacy.mollerPlessetEquiv, Legacy.brillouinEquiv, Legacy.FormalChem.QuantumChemistry.MollerPlesset.level,
      Legacy.FormalChem.QuantumChemistry.MollerPlesset.ket,
      Legacy.FormalChem.QuantumChemistry.MollerPlesset.doubleIndex,
      Legacy.FormalChem.QuantumChemistry.MollerPlesset.fockOperator,
      Legacy.FormalChem.QuantumChemistry.MollerPlesset.series,
      Legacy.FormalChem.QuantumChemistry.MollerPlesset.electronic,
      Legacy.FormalChem.QuantumChemistry.MollerPlesset.fluctuation,
      Legacy.FormalChem.QuantumChemistry.MollerPlesset.correlation,
      Legacy.FormalChem.QuantumChemistry.MollerPlesset.integral,
      Legacy.Chemlib.QuantumChemistry.PerturbationSeries.ModelAssumptions.Eigenpair,
      Legacy.Chemlib.QuantumChemistry.PerturbationSeries.ModelAssumptions.row,
      Legacy.Chemlib.QuantumChemistry.PerturbationSeries.ModelAssumptions.rows,
      Legacy.Chemlib.QuantumChemistry.PerturbationSeries.ModelAssumptions.unperturbedMatrix,
      Legacy.Chemlib.QuantumChemistry.PerturbationSeries.ModelAssumptions.perturbation,
      _root_.FormalChem.QuantumChemistry.MollerPlesset.series,
      _root_.FormalChem.QuantumChemistry.MollerPlesset.ket,
      _root_.FormalChem.QuantumChemistry.MollerPlesset.doubleIndex,
      _root_.FormalChem.QuantumChemistry.MollerPlesset.fockOperator,
      _root_.FormalChem.QuantumChemistry.MollerPlesset.electronic,
      _root_.FormalChem.QuantumChemistry.MollerPlesset.fluctuation,
      _root_.FormalChem.QuantumChemistry.MollerPlesset.correlation,
      _root_.FormalChem.QuantumChemistry.MollerPlesset.integral,
      _root_.Chemlib.QuantumChemistry.PerturbationSeries.PerturbationModel.Eigenpair,
      _root_.Chemlib.QuantumChemistry.PerturbationSeries.PerturbationModel.row,
      _root_.Chemlib.QuantumChemistry.PerturbationSeries.PerturbationModel.rows] using hs
    simpa [Legacy.mollerPlessetEquiv, Legacy.brillouinEquiv, Legacy.FormalChem.QuantumChemistry.MollerPlesset.level,
      Legacy.FormalChem.QuantumChemistry.MollerPlesset.ket,
      Legacy.FormalChem.QuantumChemistry.MollerPlesset.doubleIndex,
      Legacy.FormalChem.QuantumChemistry.MollerPlesset.fockOperator,
      Legacy.FormalChem.QuantumChemistry.MollerPlesset.series,
      Legacy.FormalChem.QuantumChemistry.MollerPlesset.electronic,
      Legacy.FormalChem.QuantumChemistry.MollerPlesset.fluctuation,
      Legacy.FormalChem.QuantumChemistry.MollerPlesset.correlation,
      Legacy.FormalChem.QuantumChemistry.MollerPlesset.integral,
      Legacy.Chemlib.QuantumChemistry.PerturbationSeries.ModelAssumptions.Eigenpair,
      Legacy.Chemlib.QuantumChemistry.PerturbationSeries.ModelAssumptions.row,
      Legacy.Chemlib.QuantumChemistry.PerturbationSeries.ModelAssumptions.rows,
      Legacy.Chemlib.QuantumChemistry.PerturbationSeries.ModelAssumptions.unperturbedMatrix,
      Legacy.Chemlib.QuantumChemistry.PerturbationSeries.ModelAssumptions.perturbation,
      _root_.FormalChem.QuantumChemistry.MollerPlesset.series,
      _root_.FormalChem.QuantumChemistry.MollerPlesset.ket,
      _root_.FormalChem.QuantumChemistry.MollerPlesset.doubleIndex,
      _root_.FormalChem.QuantumChemistry.MollerPlesset.fockOperator,
      _root_.FormalChem.QuantumChemistry.MollerPlesset.electronic,
      _root_.FormalChem.QuantumChemistry.MollerPlesset.fluctuation,
      _root_.FormalChem.QuantumChemistry.MollerPlesset.correlation,
      _root_.FormalChem.QuantumChemistry.MollerPlesset.integral,
      _root_.Chemlib.QuantumChemistry.PerturbationSeries.PerturbationModel.Eigenpair,
      _root_.Chemlib.QuantumChemistry.PerturbationSeries.PerturbationModel.row,
      _root_.Chemlib.QuantumChemistry.PerturbationSeries.PerturbationModel.rows] using
      h (M := Legacy.mollerPlessetEquiv M) (hs := hsR) (e := e) (w := w) hw h0 he

set_option linter.unnecessarySimpa false in
theorem transport_42 :
    (legacy_type% @FormalChem.QuantumChemistry.MollerPlesset.series_matrices) ↔ (type_of% @FormalChem.QuantumChemistry.MollerPlesset.series_matrices) := by
  constructor
  · intro h n m M hs i j
    let hsL : ∀ x : _root_.FormalChem.QuantumChemistry.MollerPlesset.Excitation n m,
        Legacy.FormalChem.QuantumChemistry.MollerPlesset.level
          (Legacy.mollerPlessetEquiv.symm M).ε (some x) ≠
        Legacy.FormalChem.QuantumChemistry.MollerPlesset.level
          (Legacy.mollerPlessetEquiv.symm M).ε none := by
      simpa [Legacy.mollerPlessetEquiv, Legacy.brillouinEquiv,
        Legacy.FormalChem.QuantumChemistry.MollerPlesset.level] using hs
    have H := h (M := Legacy.mollerPlessetEquiv.symm M) hsL i j
    refine ⟨?_, ?_⟩
    · simpa [Legacy.mollerPlessetEquiv, Legacy.brillouinEquiv,
      Legacy.FormalChem.QuantumChemistry.MollerPlesset.level,
      Legacy.FormalChem.QuantumChemistry.MollerPlesset.fockOperator,
      Legacy.FormalChem.QuantumChemistry.MollerPlesset.series,
          Legacy.FormalChem.QuantumChemistry.MollerPlesset.fluctuation,
      Legacy.Chemlib.QuantumChemistry.PerturbationSeries.ModelAssumptions.unperturbedMatrix,
      Legacy.Chemlib.QuantumChemistry.PerturbationSeries.ModelAssumptions.perturbation,
      _root_.FormalChem.QuantumChemistry.MollerPlesset.fockOperator,
      _root_.FormalChem.QuantumChemistry.MollerPlesset.series,
          _root_.FormalChem.QuantumChemistry.MollerPlesset.fluctuation,
      _root_.Chemlib.QuantumChemistry.PerturbationSeries.PerturbationModel.unperturbedMatrix,
      _root_.Chemlib.QuantumChemistry.PerturbationSeries.PerturbationModel.perturbation] using H.1
    · cases i <;> cases j <;>
        simpa [Legacy.mollerPlessetEquiv, Legacy.brillouinEquiv,
          Legacy.FormalChem.QuantumChemistry.MollerPlesset.level,
          Legacy.FormalChem.QuantumChemistry.MollerPlesset.series,
          Legacy.FormalChem.QuantumChemistry.MollerPlesset.fluctuation,
          Legacy.Chemlib.QuantumChemistry.PerturbationSeries.ModelAssumptions.perturbation,
          _root_.FormalChem.QuantumChemistry.MollerPlesset.fockOperator,
      _root_.FormalChem.QuantumChemistry.MollerPlesset.series,
          _root_.FormalChem.QuantumChemistry.MollerPlesset.fluctuation,
          _root_.Chemlib.QuantumChemistry.PerturbationSeries.PerturbationModel.perturbation] using H.2
  · intro h n m M hs i j
    let hsR : ∀ x : _root_.FormalChem.QuantumChemistry.MollerPlesset.Excitation n m,
        _root_.FormalChem.QuantumChemistry.MollerPlesset.level
          (Legacy.mollerPlessetEquiv M).ε (some x) ≠
        _root_.FormalChem.QuantumChemistry.MollerPlesset.level
          (Legacy.mollerPlessetEquiv M).ε none := by
      simpa [Legacy.mollerPlessetEquiv, Legacy.brillouinEquiv,
        Legacy.FormalChem.QuantumChemistry.MollerPlesset.level] using hs
    have H := h (M := Legacy.mollerPlessetEquiv M) hsR i j
    refine ⟨?_, ?_⟩
    · simpa [Legacy.mollerPlessetEquiv, Legacy.brillouinEquiv,
      Legacy.FormalChem.QuantumChemistry.MollerPlesset.level,
      Legacy.FormalChem.QuantumChemistry.MollerPlesset.fockOperator,
      Legacy.FormalChem.QuantumChemistry.MollerPlesset.series,
          Legacy.FormalChem.QuantumChemistry.MollerPlesset.fluctuation,
      Legacy.Chemlib.QuantumChemistry.PerturbationSeries.ModelAssumptions.unperturbedMatrix,
      Legacy.Chemlib.QuantumChemistry.PerturbationSeries.ModelAssumptions.perturbation,
      _root_.FormalChem.QuantumChemistry.MollerPlesset.fockOperator,
      _root_.FormalChem.QuantumChemistry.MollerPlesset.series,
          _root_.FormalChem.QuantumChemistry.MollerPlesset.fluctuation,
      _root_.Chemlib.QuantumChemistry.PerturbationSeries.PerturbationModel.unperturbedMatrix,
      _root_.Chemlib.QuantumChemistry.PerturbationSeries.PerturbationModel.perturbation] using H.1
    · cases i <;> cases j <;>
        simpa [Legacy.mollerPlessetEquiv, Legacy.brillouinEquiv,
          Legacy.FormalChem.QuantumChemistry.MollerPlesset.level,
          Legacy.FormalChem.QuantumChemistry.MollerPlesset.series,
          Legacy.FormalChem.QuantumChemistry.MollerPlesset.fluctuation,
          Legacy.Chemlib.QuantumChemistry.PerturbationSeries.ModelAssumptions.perturbation,
          _root_.FormalChem.QuantumChemistry.MollerPlesset.fockOperator,
      _root_.FormalChem.QuantumChemistry.MollerPlesset.series,
          _root_.FormalChem.QuantumChemistry.MollerPlesset.fluctuation,
          _root_.Chemlib.QuantumChemistry.PerturbationSeries.PerturbationModel.perturbation] using H.2

theorem transport_43 :
    (legacy_type% @FormalChem.QuantumChemistry.MollerPlesset.zeroth_order) ↔ (type_of% @FormalChem.QuantumChemistry.MollerPlesset.zeroth_order) := by
  constructor
  · intro h n m M hs e w he
    let hsL : ∀ x : _root_.FormalChem.QuantumChemistry.MollerPlesset.Excitation n m,
        Legacy.FormalChem.QuantumChemistry.MollerPlesset.level
          (Legacy.mollerPlessetEquiv.symm M).ε (some x) ≠
        Legacy.FormalChem.QuantumChemistry.MollerPlesset.level
          (Legacy.mollerPlessetEquiv.symm M).ε none := by
      simpa [Legacy.mollerPlessetEquiv, Legacy.brillouinEquiv,
      Legacy.FormalChem.QuantumChemistry.MollerPlesset.level,
      Legacy.FormalChem.QuantumChemistry.MollerPlesset.series,
      _root_.FormalChem.QuantumChemistry.MollerPlesset.series] using hs
    simpa [Legacy.mollerPlessetEquiv, Legacy.brillouinEquiv,
      Legacy.FormalChem.QuantumChemistry.MollerPlesset.level,
      Legacy.FormalChem.QuantumChemistry.MollerPlesset.series,
      _root_.FormalChem.QuantumChemistry.MollerPlesset.series] using
      h (M := Legacy.mollerPlessetEquiv.symm M) (hs := hsL) (e := e) (w := w) he
  · intro h n m M hs e w he
    let hsR : ∀ x : _root_.FormalChem.QuantumChemistry.MollerPlesset.Excitation n m,
        _root_.FormalChem.QuantumChemistry.MollerPlesset.level
          (Legacy.mollerPlessetEquiv M).ε (some x) ≠
        _root_.FormalChem.QuantumChemistry.MollerPlesset.level
          (Legacy.mollerPlessetEquiv M).ε none := by
      simpa [Legacy.mollerPlessetEquiv, Legacy.brillouinEquiv,
      Legacy.FormalChem.QuantumChemistry.MollerPlesset.level,
      Legacy.FormalChem.QuantumChemistry.MollerPlesset.series,
      _root_.FormalChem.QuantumChemistry.MollerPlesset.series] using hs
    simpa [Legacy.mollerPlessetEquiv, Legacy.brillouinEquiv,
      Legacy.FormalChem.QuantumChemistry.MollerPlesset.level,
      Legacy.FormalChem.QuantumChemistry.MollerPlesset.series,
      _root_.FormalChem.QuantumChemistry.MollerPlesset.series] using
      h (M := Legacy.mollerPlessetEquiv M) (hs := hsR) (e := e) (w := w) he

theorem transport_44 :
    (legacy_type% @FormalChem.QuantumChemistry.RoothaanHall.brillouin_stationarity) ↔ (type_of% @FormalChem.QuantumChemistry.RoothaanHall.brillouin_stationarity) := by
  constructor
  · intro h _ _ _ N M C S hc ss a r basis
    simpa [Legacy.brillouinEquiv] using h (Legacy.brillouinEquiv.symm N) M hc ss a r basis
  · intro h _ _ _ N M C S hc ss a r basis
    simpa [Legacy.brillouinEquiv] using h (Legacy.brillouinEquiv N) M hc ss a r basis

theorem transport_45 :
    (legacy_type% @FormalChem.QuantumChemistry.VirialTheorem.perturbation_commutator_stationary) ↔ (type_of% @FormalChem.QuantumChemistry.VirialTheorem.perturbation_commutator_stationary) := by
  constructor
  · intro h n M D hD
    simpa [Legacy.perturbationEquiv,
      _root_.Chemlib.QuantumChemistry.PerturbationSeries.PerturbationModel.Eigenpair,
      _root_.Chemlib.QuantumChemistry.PerturbationSeries.PerturbationModel.row,
      _root_.Chemlib.QuantumChemistry.PerturbationSeries.PerturbationModel.rows,
      _root_.Chemlib.QuantumChemistry.PerturbationSeries.PerturbationModel.perturbation,
      _root_.Chemlib.QuantumChemistry.PerturbationSeries.PerturbationModel.unperturbedMatrix,
      Legacy.Chemlib.QuantumChemistry.PerturbationSeries.ModelAssumptions.Eigenpair,
      Legacy.Chemlib.QuantumChemistry.PerturbationSeries.ModelAssumptions.row,
      Legacy.Chemlib.QuantumChemistry.PerturbationSeries.ModelAssumptions.rows,
      Legacy.Chemlib.QuantumChemistry.PerturbationSeries.ModelAssumptions.perturbation,
      Legacy.Chemlib.QuantumChemistry.PerturbationSeries.ModelAssumptions.unperturbedMatrix] using
      h (Legacy.perturbationEquiv.symm M) D hD
  · intro h n M D hD
    simpa [Legacy.perturbationEquiv,
      _root_.Chemlib.QuantumChemistry.PerturbationSeries.PerturbationModel.Eigenpair,
      _root_.Chemlib.QuantumChemistry.PerturbationSeries.PerturbationModel.row,
      _root_.Chemlib.QuantumChemistry.PerturbationSeries.PerturbationModel.rows,
      _root_.Chemlib.QuantumChemistry.PerturbationSeries.PerturbationModel.perturbation,
      _root_.Chemlib.QuantumChemistry.PerturbationSeries.PerturbationModel.unperturbedMatrix,
      Legacy.Chemlib.QuantumChemistry.PerturbationSeries.ModelAssumptions.Eigenpair,
      Legacy.Chemlib.QuantumChemistry.PerturbationSeries.ModelAssumptions.row,
      Legacy.Chemlib.QuantumChemistry.PerturbationSeries.ModelAssumptions.rows,
      Legacy.Chemlib.QuantumChemistry.PerturbationSeries.ModelAssumptions.perturbation,
      Legacy.Chemlib.QuantumChemistry.PerturbationSeries.ModelAssumptions.unperturbedMatrix] using
      h (Legacy.perturbationEquiv M) D hD

theorem transport_46 :
    (legacy_type% @FormalChem.SpectroscopyAndPhotochemistry.CircularDichroism.einstein_absorption_balance.{u}) ↔ (type_of% @FormalChem.SpectroscopyAndPhotochemistry.CircularDichroism.einstein_absorption_balance.{u}) := by
  constructor
  · intro h H _ _ model _ _ _ _ _ _ _ _ _ _ _ _ _ _ line eqm hB
    simpa [Legacy.einsteinEquiv,
      Legacy.Chemlib.SpectroscopyAndPhotochemistry.EinsteinCoefficients.Equilibrium,
      Legacy.Chemlib.SpectroscopyAndPhotochemistry.EinsteinCoefficients.planckDensity,
      Legacy.Chemlib.SpectroscopyAndPhotochemistry.EinsteinCoefficients.planckPrefactor,
      _root_.Chemlib.SpectroscopyAndPhotochemistry.EinsteinCoefficients.Equilibrium,
      _root_.Chemlib.SpectroscopyAndPhotochemistry.EinsteinCoefficients.planckDensity,
      _root_.Chemlib.SpectroscopyAndPhotochemistry.EinsteinCoefficients.planckPrefactor] using h (Legacy.einsteinEquiv.symm model) line eqm hB
  · intro h H _ _ model _ _ _ _ _ _ _ _ _ _ _ _ _ _ line eqm hB
    simpa [Legacy.einsteinEquiv,
      Legacy.Chemlib.SpectroscopyAndPhotochemistry.EinsteinCoefficients.Equilibrium,
      Legacy.Chemlib.SpectroscopyAndPhotochemistry.EinsteinCoefficients.planckDensity,
      Legacy.Chemlib.SpectroscopyAndPhotochemistry.EinsteinCoefficients.planckPrefactor,
      _root_.Chemlib.SpectroscopyAndPhotochemistry.EinsteinCoefficients.Equilibrium,
      _root_.Chemlib.SpectroscopyAndPhotochemistry.EinsteinCoefficients.planckDensity,
      _root_.Chemlib.SpectroscopyAndPhotochemistry.EinsteinCoefficients.planckPrefactor] using h (Legacy.einsteinEquiv model) line eqm hB

theorem transport_47 :
    (legacy_type% @FormalChem.SpectroscopyAndPhotochemistry.MoessbauerEffect.naturalLinewidth_eq) ↔ (type_of% @FormalChem.SpectroscopyAndPhotochemistry.MoessbauerEffect.naturalLinewidth_eq) := by
  constructor
  · intro h model ħ A21 B12 B21 T1 T2 L1 U1 L2 U2 hT1 hT2 hne hB eq1 eq2
    simpa [Legacy.einsteinEquiv,
      Legacy.Chemlib.SpectroscopyAndPhotochemistry.EinsteinCoefficients.Equilibrium,
      Legacy.Chemlib.SpectroscopyAndPhotochemistry.EinsteinCoefficients.planckDensity,
      Legacy.Chemlib.SpectroscopyAndPhotochemistry.EinsteinCoefficients.planckPrefactor,
      _root_.Chemlib.SpectroscopyAndPhotochemistry.EinsteinCoefficients.Equilibrium,
      _root_.Chemlib.SpectroscopyAndPhotochemistry.EinsteinCoefficients.planckDensity,
      _root_.Chemlib.SpectroscopyAndPhotochemistry.EinsteinCoefficients.planckPrefactor] using h (Legacy.einsteinEquiv.symm model) hT1 hT2 hne hB eq1 eq2
  · intro h model ħ A21 B12 B21 T1 T2 L1 U1 L2 U2 hT1 hT2 hne hB eq1 eq2
    simpa [Legacy.einsteinEquiv,
      Legacy.Chemlib.SpectroscopyAndPhotochemistry.EinsteinCoefficients.Equilibrium,
      Legacy.Chemlib.SpectroscopyAndPhotochemistry.EinsteinCoefficients.planckDensity,
      Legacy.Chemlib.SpectroscopyAndPhotochemistry.EinsteinCoefficients.planckPrefactor,
      _root_.Chemlib.SpectroscopyAndPhotochemistry.EinsteinCoefficients.Equilibrium,
      _root_.Chemlib.SpectroscopyAndPhotochemistry.EinsteinCoefficients.planckDensity,
      _root_.Chemlib.SpectroscopyAndPhotochemistry.EinsteinCoefficients.planckPrefactor] using h (Legacy.einsteinEquiv model) hT1 hT2 hne hB eq1 eq2

theorem transport_48 :
    (legacy_type% @FormalChem.StatisticalMechanics.KuboLinearResponse.einstein_kubo) ↔ (type_of% @FormalChem.StatisticalMechanics.KuboLinearResponse.einstein_kubo) := by
  constructor
  · intro h p
    simpa [Legacy.brownianEquiv,
      Legacy.Chemlib.StatisticalMechanics.BrownianLangevin.variance,
      Legacy.Chemlib.StatisticalMechanics.BrownianLangevin.covariance,
      Legacy.Chemlib.StatisticalMechanics.BrownianLangevin.diffusivity,
      Legacy.FormalChem.StatisticalMechanics.KuboLinearResponse.mobility,
      Legacy.FormalChem.StatisticalMechanics.KuboLinearResponse.inverseTemperature,
      _root_.Chemlib.StatisticalMechanics.BrownianLangevin.variance,
      _root_.Chemlib.StatisticalMechanics.BrownianLangevin.covariance,
      _root_.Chemlib.StatisticalMechanics.BrownianLangevin.diffusivity,
      _root_.FormalChem.StatisticalMechanics.KuboLinearResponse.mobility,
      _root_.FormalChem.StatisticalMechanics.KuboLinearResponse.inverseTemperature] using h (Legacy.brownianEquiv.symm p)
  · intro h p
    simpa [Legacy.brownianEquiv,
      Legacy.Chemlib.StatisticalMechanics.BrownianLangevin.variance,
      Legacy.Chemlib.StatisticalMechanics.BrownianLangevin.covariance,
      Legacy.Chemlib.StatisticalMechanics.BrownianLangevin.diffusivity,
      Legacy.FormalChem.StatisticalMechanics.KuboLinearResponse.mobility,
      Legacy.FormalChem.StatisticalMechanics.KuboLinearResponse.inverseTemperature,
      _root_.Chemlib.StatisticalMechanics.BrownianLangevin.variance,
      _root_.Chemlib.StatisticalMechanics.BrownianLangevin.covariance,
      _root_.Chemlib.StatisticalMechanics.BrownianLangevin.diffusivity,
      _root_.FormalChem.StatisticalMechanics.KuboLinearResponse.mobility,
      _root_.FormalChem.StatisticalMechanics.KuboLinearResponse.inverseTemperature] using h (Legacy.brownianEquiv p)

theorem transport_49 :
    (legacy_type% @FormalChem.StatisticalMechanics.KuboLinearResponse.ou_mobility) ↔ (type_of% @FormalChem.StatisticalMechanics.KuboLinearResponse.ou_mobility) := by
  constructor
  · intro h p w
    simpa [Legacy.brownianEquiv,
      Legacy.Chemlib.StatisticalMechanics.BrownianLangevin.variance,
      Legacy.Chemlib.StatisticalMechanics.BrownianLangevin.covariance,
      Legacy.Chemlib.StatisticalMechanics.BrownianLangevin.diffusivity,
      Legacy.FormalChem.StatisticalMechanics.KuboLinearResponse.mobility,
      Legacy.FormalChem.StatisticalMechanics.KuboLinearResponse.inverseTemperature,
      _root_.Chemlib.StatisticalMechanics.BrownianLangevin.variance,
      _root_.Chemlib.StatisticalMechanics.BrownianLangevin.covariance,
      _root_.Chemlib.StatisticalMechanics.BrownianLangevin.diffusivity,
      _root_.FormalChem.StatisticalMechanics.KuboLinearResponse.mobility,
      _root_.FormalChem.StatisticalMechanics.KuboLinearResponse.inverseTemperature] using h (Legacy.brownianEquiv.symm p) w
  · intro h p w
    simpa [Legacy.brownianEquiv,
      Legacy.Chemlib.StatisticalMechanics.BrownianLangevin.variance,
      Legacy.Chemlib.StatisticalMechanics.BrownianLangevin.covariance,
      Legacy.Chemlib.StatisticalMechanics.BrownianLangevin.diffusivity,
      Legacy.FormalChem.StatisticalMechanics.KuboLinearResponse.mobility,
      Legacy.FormalChem.StatisticalMechanics.KuboLinearResponse.inverseTemperature,
      _root_.Chemlib.StatisticalMechanics.BrownianLangevin.variance,
      _root_.Chemlib.StatisticalMechanics.BrownianLangevin.covariance,
      _root_.Chemlib.StatisticalMechanics.BrownianLangevin.diffusivity,
      _root_.FormalChem.StatisticalMechanics.KuboLinearResponse.mobility,
      _root_.FormalChem.StatisticalMechanics.KuboLinearResponse.inverseTemperature] using h (Legacy.brownianEquiv p) w

theorem transport_50 :
    (legacy_type% @FormalChem.Thermodynamics.CarnotTheorems.efficiency_decomposition.{u,v}) ↔ (type_of% @FormalChem.Thermodynamics.CarnotTheorems.efficiency_decomposition.{u,v}) := by
  constructor
  · intro h State P Th Tc C M hq
    let PL := Legacy.processDataEquiv.symm P
    have hP : Legacy.processDataEquiv PL = P := Equiv.apply_symm_apply _ _
    cases hP
    convert (      h (C := Legacy.FormalChem.Thermodynamics.CarnotTheorems.cycleEquiv PL C)
      (M := (Legacy.firstLawEquiv PL).symm M) hq) using 1 <;> rfl

  · intro h State P Th Tc C M hq
    convert (      h (C := (Legacy.FormalChem.Thermodynamics.CarnotTheorems.cycleEquiv P).symm C)
      (M := Legacy.firstLawEquiv P M) hq) using 1 <;> rfl


theorem transport_51 :
    (legacy_type% @FormalChem.Thermodynamics.CarnotTheorems.efficiency_eq_carnot_iff.{u,v}) ↔ (type_of% @FormalChem.Thermodynamics.CarnotTheorems.efficiency_eq_carnot_iff.{u,v}) := by
  constructor
  · intro h State P Th Tc C M hq
    let PL := Legacy.processDataEquiv.symm P
    have hP : Legacy.processDataEquiv PL = P := Equiv.apply_symm_apply _ _
    cases hP
    convert (h (C := Legacy.FormalChem.Thermodynamics.CarnotTheorems.cycleEquiv PL C)
      (M := (Legacy.firstLawEquiv PL).symm M) hq) using 1 <;> rfl
  · intro h State P Th Tc C M hq
    convert (h (C := (Legacy.FormalChem.Thermodynamics.CarnotTheorems.cycleEquiv P).symm C)
      (M := Legacy.firstLawEquiv P M) hq) using 1 <;> rfl

theorem transport_52 :
    (legacy_type% @FormalChem.Thermodynamics.CarnotTheorems.efficiency_le_carnot.{u,v}) ↔ (type_of% @FormalChem.Thermodynamics.CarnotTheorems.efficiency_le_carnot.{u,v}) := by
  constructor
  · intro h State P Th Tc C M hq
    let PL := Legacy.processDataEquiv.symm P
    have hP : Legacy.processDataEquiv PL = P := Equiv.apply_symm_apply _ _
    cases hP
    convert (h (C := Legacy.FormalChem.Thermodynamics.CarnotTheorems.cycleEquiv PL C)
      (M := (Legacy.firstLawEquiv PL).symm M) hq) using 1 <;> rfl
  · intro h State P Th Tc C M hq
    convert (h (C := (Legacy.FormalChem.Thermodynamics.CarnotTheorems.cycleEquiv P).symm C)
      (M := Legacy.firstLawEquiv P M) hq) using 1 <;> rfl

theorem transport_53 :
    (legacy_type% @FormalChem.Thermodynamics.CarnotTheorems.efficiency_lt_carnot_iff.{u,v}) ↔ (type_of% @FormalChem.Thermodynamics.CarnotTheorems.efficiency_lt_carnot_iff.{u,v}) := by
  constructor
  · intro h State P Th Tc C M hq
    let PL := Legacy.processDataEquiv.symm P
    have hP : Legacy.processDataEquiv PL = P := Equiv.apply_symm_apply _ _
    cases hP
    convert (h (C := Legacy.FormalChem.Thermodynamics.CarnotTheorems.cycleEquiv PL C)
      (M := (Legacy.firstLawEquiv PL).symm M) hq) using 1 <;> rfl
  · intro h State P Th Tc C M hq
    convert (h (C := (Legacy.FormalChem.Thermodynamics.CarnotTheorems.cycleEquiv P).symm C)
      (M := Legacy.firstLawEquiv P M) hq) using 1 <;> rfl

theorem transport_54 :
    (legacy_type% @FormalChem.Thermodynamics.CarnotTheorems.efficiency_lt_one.{u,v}) ↔ (type_of% @FormalChem.Thermodynamics.CarnotTheorems.efficiency_lt_one.{u,v}) := by
  constructor
  · intro h State P Th Tc C M hq
    let PL := Legacy.processDataEquiv.symm P
    have hP : Legacy.processDataEquiv PL = P := Equiv.apply_symm_apply _ _
    cases hP
    convert (h (C := Legacy.FormalChem.Thermodynamics.CarnotTheorems.cycleEquiv PL C)
      (M := (Legacy.firstLawEquiv PL).symm M) hq) using 1; rfl
  · intro h State P Th Tc C M hq
    convert (h (C := (Legacy.FormalChem.Thermodynamics.CarnotTheorems.cycleEquiv P).symm C)
      (M := Legacy.firstLawEquiv P M) hq) using 1; rfl

theorem transport_55 :
    (legacy_type% @FormalChem.Thermodynamics.CarnotTheorems.exists_reversible_carnot_cycle) ↔ (type_of% @FormalChem.Thermodynamics.CarnotTheorems.exists_reversible_carnot_cycle) := by
  constructor
  · intro h
    rcases h with ⟨D, M, E, hhot, hrej, hwork, hprod, heff⟩
    refine ⟨Legacy.processDataEquiv D, Legacy.firstLawEquiv D M,
      (Legacy.FormalChem.Thermodynamics.CarnotTheorems.cycleEquiv D).symm E, ?_⟩
    convert (      And.intro hhot (And.intro hrej (And.intro hwork (And.intro hprod heff)))) using 1 <;> rfl

  · intro h
    rcases h with ⟨D, M, E, hhot, hrej, hwork, hprod, heff⟩
    refine ⟨Legacy.processDataEquiv.symm D, (Legacy.firstLawEquiv (Legacy.processDataEquiv.symm D)).symm M,
      Legacy.FormalChem.Thermodynamics.CarnotTheorems.cycleEquiv (Legacy.processDataEquiv.symm D) E, ?_⟩
    convert (      And.intro hhot (And.intro hrej (And.intro hwork (And.intro hprod heff)))) using 1 <;> rfl


theorem transport_56 :
    (legacy_type% @FormalChem.Thermodynamics.CarnotTheorems.heatPumpCOP_le_carnot.{u,v}) ↔ (type_of% @FormalChem.Thermodynamics.CarnotTheorems.heatPumpCOP_le_carnot.{u,v}) := by
  constructor
  · intro h State P Th Tc C M hq
    let PL := Legacy.processDataEquiv.symm P
    have hP : Legacy.processDataEquiv PL = P := Equiv.apply_symm_apply _ _
    cases hP
    convert (h (C := Legacy.FormalChem.Thermodynamics.CarnotTheorems.cycleEquiv PL C)
      (M := (Legacy.firstLawEquiv PL).symm M) hq) using 1; rfl
  · intro h State P Th Tc C M hq
    convert (h (C := (Legacy.FormalChem.Thermodynamics.CarnotTheorems.cycleEquiv P).symm C)
      (M := Legacy.firstLawEquiv P M) hq) using 1; rfl

theorem transport_57 :
    (legacy_type% @FormalChem.Thermodynamics.CarnotTheorems.refrigeratorCOP_le_carnot.{u,v}) ↔ (type_of% @FormalChem.Thermodynamics.CarnotTheorems.refrigeratorCOP_le_carnot.{u,v}) := by
  constructor
  · intro h State P Th Tc C M hq
    let PL := Legacy.processDataEquiv.symm P
    have hP : Legacy.processDataEquiv PL = P := Equiv.apply_symm_apply _ _
    cases hP
    convert (h (C := Legacy.FormalChem.Thermodynamics.CarnotTheorems.cycleEquiv PL C)
      (M := (Legacy.firstLawEquiv PL).symm M) hq) using 1; rfl
  · intro h State P Th Tc C M hq
    convert (h (C := (Legacy.FormalChem.Thermodynamics.CarnotTheorems.cycleEquiv P).symm C)
      (M := Legacy.firstLawEquiv P M) hq) using 1; rfl

theorem transport_58 :
    (legacy_type% @FormalChem.Thermodynamics.CarnotTheorems.refrigerator_work_pos.{u,v}) ↔ (type_of% @FormalChem.Thermodynamics.CarnotTheorems.refrigerator_work_pos.{u,v}) := by
  constructor
  · intro h State P Th Tc C M hq
    let PL := Legacy.processDataEquiv.symm P
    have hP : Legacy.processDataEquiv PL = P := Equiv.apply_symm_apply _ _
    cases hP
    convert (h (C := Legacy.FormalChem.Thermodynamics.CarnotTheorems.cycleEquiv PL C)
      (M := (Legacy.firstLawEquiv PL).symm M) hq) using 1; rfl
  · intro h State P Th Tc C M hq
    convert (h (C := (Legacy.FormalChem.Thermodynamics.CarnotTheorems.cycleEquiv P).symm C)
      (M := Legacy.firstLawEquiv P M) hq) using 1; rfl

theorem transport_59 :
    (legacy_type% @FormalChem.Thermodynamics.CarnotTheorems.reversible_efficiencies_eq.{u,v,w,x}) ↔ (type_of% @FormalChem.Thermodynamics.CarnotTheorems.reversible_efficiencies_eq.{u,v,w,x}) := by
  constructor
  · intro h State P Th Tc C Other D C' M M' hq hq' hr hr'
    let PL := Legacy.processDataEquiv.symm P
    let DL := Legacy.processDataEquiv.symm D
    have hP : Legacy.processDataEquiv PL = P := Equiv.apply_symm_apply _ _
    have hD : Legacy.processDataEquiv DL = D := Equiv.apply_symm_apply _ _
    cases hP
    cases hD
    convert (h (C := Legacy.FormalChem.Thermodynamics.CarnotTheorems.cycleEquiv PL C)
      (C' := Legacy.FormalChem.Thermodynamics.CarnotTheorems.cycleEquiv DL C')
      (M := (Legacy.firstLawEquiv PL).symm M) (M' := (Legacy.firstLawEquiv DL).symm M') hq hq' hr hr') using 1 <;> rfl
  · intro h State P Th Tc C Other D C' M M' hq hq' hr hr'
    convert (h (C := (Legacy.FormalChem.Thermodynamics.CarnotTheorems.cycleEquiv P).symm C)
      (C' := (Legacy.FormalChem.Thermodynamics.CarnotTheorems.cycleEquiv D).symm C')
      (M := Legacy.firstLawEquiv P M) (M' := Legacy.firstLawEquiv D M') hq hq' hr hr') using 1 <;> rfl

theorem transport_60 :
    (legacy_type% @FormalChem.Thermodynamics.CarnotTheorems.work_eq_net_heat.{u,v}) ↔ (type_of% @FormalChem.Thermodynamics.CarnotTheorems.work_eq_net_heat.{u,v}) := by
  constructor
  · intro h State P Th Tc C M
    let PL := Legacy.processDataEquiv.symm P
    have hP : Legacy.processDataEquiv PL = P := Equiv.apply_symm_apply _ _
    cases hP
    convert (h (C := Legacy.FormalChem.Thermodynamics.CarnotTheorems.cycleEquiv PL C)
      (M := (Legacy.firstLawEquiv PL).symm M)) using 1 <;> rfl
  · intro h State P Th Tc C M
    convert (h (C := (Legacy.FormalChem.Thermodynamics.CarnotTheorems.cycleEquiv P).symm C)
      (M := Legacy.firstLawEquiv P M)) using 1 <;> rfl

theorem transport_61 :
    (legacy_type% @FormalChem.Thermodynamics.CarnotTheorems.work_le_carnot.{u,v}) ↔ (type_of% @FormalChem.Thermodynamics.CarnotTheorems.work_le_carnot.{u,v}) := by
  constructor
  · intro h State P Th Tc C M hq
    let PL := Legacy.processDataEquiv.symm P
    have hP : Legacy.processDataEquiv PL = P := Equiv.apply_symm_apply _ _
    cases hP
    convert (h (C := Legacy.FormalChem.Thermodynamics.CarnotTheorems.cycleEquiv PL C)
      (M := (Legacy.firstLawEquiv PL).symm M) hq) using 1 <;> rfl
  · intro h State P Th Tc C M hq
    convert (h (C := (Legacy.FormalChem.Thermodynamics.CarnotTheorems.cycleEquiv P).symm C)
      (M := Legacy.firstLawEquiv P M) hq) using 1 <;> rfl

theorem transport_62 :
    (legacy_type% @FormalChem.Thermodynamics.JouleThomson.inversionPeak_critical_ratios) ↔ (type_of% @FormalChem.Thermodynamics.JouleThomson.inversionPeak_critical_ratios) := by
  constructor
  · intro h a b R Tc Vc M hc
    simpa [Legacy.vanDerWaalsEquiv] using h (Legacy.vanDerWaalsEquiv.symm M) hc
  · intro h a b R Tc Vc M hc
    simpa [Legacy.vanDerWaalsEquiv] using h (Legacy.vanDerWaalsEquiv M) hc

theorem transport_63 :
    (legacy_type% @FormalChem.Thermodynamics.JouleThomson.inversionPressure_maximum) ↔ (type_of% @FormalChem.Thermodynamics.JouleThomson.inversionPressure_maximum) := by
  constructor
  · intro h a b R V M hV
    simpa [Legacy.vanDerWaalsEquiv] using h (Legacy.vanDerWaalsEquiv.symm M) hV
  · intro h a b R V M hV
    simpa [Legacy.vanDerWaalsEquiv] using h (Legacy.vanDerWaalsEquiv M) hV

theorem transport_64 :
    (legacy_type% @FormalChem.Thermodynamics.JouleThomson.inversionTemperature_lt_dilute_limit) ↔ (type_of% @FormalChem.Thermodynamics.JouleThomson.inversionTemperature_lt_dilute_limit) := by
  constructor
  · intro h a b R V M hV
    simpa [Legacy.vanDerWaalsEquiv] using h (Legacy.vanDerWaalsEquiv.symm M) hV
  · intro h a b R V M hV
    simpa [Legacy.vanDerWaalsEquiv] using h (Legacy.vanDerWaalsEquiv M) hV

theorem transport_65 :
    (legacy_type% @FormalChem.Thermodynamics.JouleThomson.vanDerWaals_inversion) ↔ (type_of% @FormalChem.Thermodynamics.JouleThomson.vanDerWaals_inversion) := by
  constructor
  · intro h G z hG hc a b R M hV heos
    simpa [Legacy.vanDerWaalsEquiv] using h hG hc (Legacy.vanDerWaalsEquiv.symm M) hV heos
  · intro h G z hG hc a b R M hV heos
    simpa [Legacy.vanDerWaalsEquiv] using h hG hc (Legacy.vanDerWaalsEquiv M) hV heos

theorem transport_66 :
    (legacy_type% @FormalChem.Thermodynamics.MaximumWork.carnot_heat_exergy.{u,v}) ↔ (type_of% @FormalChem.Thermodynamics.MaximumWork.carnot_heat_exergy.{u,v}) := by
  constructor
  · intro h e a b X D T M C hq hu hs hv
    let DL := Legacy.processDataEquiv.symm D
    have hD : Legacy.processDataEquiv DL = D := Equiv.apply_symm_apply _ _
    cases hD
    convert (h (M := (Legacy.firstLawEquiv DL).symm M)
      (C := Legacy.FormalChem.Thermodynamics.CarnotTheorems.cycleEquiv DL C) hq hu hs hv) using 1 <;> rfl
  · intro h e a b X D T M C hq hu hs hv
    convert (h (M := Legacy.firstLawEquiv D M)
      (C := (Legacy.FormalChem.Thermodynamics.CarnotTheorems.cycleEquiv D).symm C) hq hu hs hv) using 1 <;> rfl

theorem transport_67 :
    (legacy_type% @FormalChem.Thermodynamics.VirialExpansion.molarState_virial_error) ↔ (type_of% @FormalChem.Thermodynamics.VirialExpansion.molarState_virial_error) := by
  constructor
  · intro h m s
    simpa [Legacy.molarStateEquiv,
      Legacy.Chemlib.Thermodynamics.EquationOfStateQuantity.MolarState.pressureQ,
      Legacy.Chemlib.Thermodynamics.EquationOfStateQuantity.MolarState.gasConstantQ,
      Legacy.Chemlib.Thermodynamics.EquationOfStateQuantity.MolarState.zQ,
      _root_.Chemlib.Thermodynamics.EquationOfStateClass.MolarState.pressureQ,
      _root_.Chemlib.Thermodynamics.EquationOfStateClass.MolarState.gasConstantQ,
      _root_.Chemlib.Thermodynamics.EquationOfStateClass.MolarState.zQ] using h (Legacy.molarStateEquiv.symm s)
  · intro h m s
    simpa [Legacy.molarStateEquiv,
      Legacy.Chemlib.Thermodynamics.EquationOfStateQuantity.MolarState.pressureQ,
      Legacy.Chemlib.Thermodynamics.EquationOfStateQuantity.MolarState.gasConstantQ,
      Legacy.Chemlib.Thermodynamics.EquationOfStateQuantity.MolarState.zQ,
      _root_.Chemlib.Thermodynamics.EquationOfStateClass.MolarState.pressureQ,
      _root_.Chemlib.Thermodynamics.EquationOfStateClass.MolarState.gasConstantQ,
      _root_.Chemlib.Thermodynamics.EquationOfStateClass.MolarState.zQ] using h (Legacy.molarStateEquiv s)

theorem transport_68 :
    (legacy_type% @FormalChem.Thermodynamics.VirialExpansion.vdwSecond_at_boyle) ↔ (type_of% @FormalChem.Thermodynamics.VirialExpansion.vdwSecond_at_boyle) := by
  constructor
  · intro h a b R M
    simpa [Legacy.vanDerWaalsEquiv] using h (Legacy.vanDerWaalsEquiv.symm M)
  · intro h a b R M
    simpa [Legacy.vanDerWaalsEquiv] using h (Legacy.vanDerWaalsEquiv M)

theorem transport_69 :
    (legacy_type% @FormalChem.Thermodynamics.VirialExpansion.vdwSecond_sign) ↔ (type_of% @FormalChem.Thermodynamics.VirialExpansion.vdwSecond_sign) := by
  constructor
  · intro h a b R T M hT
    simpa [Legacy.vanDerWaalsEquiv] using h (Legacy.vanDerWaalsEquiv.symm M) hT
  · intro h a b R T M hT
    simpa [Legacy.vanDerWaalsEquiv] using h (Legacy.vanDerWaalsEquiv M) hT

end FormalChemTest.MigrationV100Transport
