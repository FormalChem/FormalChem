# FormalChem `v0.12.0` Migration Guide

- **Release:** `FormalChem@v0.12.0` (2026-12-30)
- **Base commit (`v0.11.0`):** `a87b61af0511edc93adf8abd148279577d28de5b`
- **Frozen Lean commit (`S_lean_polish`):** `b36d84709699f6a62a673fdb2c2d604211b1f637`
- **Upstream core pin:** [`FormalChem/chemlib@v0.35.0`](https://github.com/FormalChem/chemlib/releases/tag/v0.35.0) (`2ffd31331d6537e9400c9fcba73ebf379c160084`, Lean `v4.37.1`)
- **Machine-readable map:** [`docs/MIGRATION_v0120.json`](MIGRATION_v0120.json)

`FormalChem@v0.12.0` is an explicitly disclosed **Class-3 breaking statement release** under [`docs/DEPRECATION_POLICY.md`](DEPRECATION_POLICY.md) §2 item 3. All **5,835** registered theorems are preserved (**+131 / -131** exact rename pairs in `scripts/statement_fingerprints.json`, **599** statement-fingerprint updates driven by the renamed premise structures, **0** theorems dropped, **0** mathematical statements weakened, **0** `sorry`, `standard_only` axioms throughout).

---

## Summary of Breaking & Structural Changes

1. **Hard rename of all 81 generic `ModelAssumptions` premise structures (+ 1 `abbrev`) to domain-semantic names:**
   - Every generic `ModelAssumptions` (78 structures plus `PairModelAssumptions`, `PerturbationModelAssumptions`, `OrganicModelAssumptions`, and the `OscillatoryInstability.ModelAssumptions` abbrev) has been renamed to a collision-free domain-semantic name registered in [`catalog/premise_structures.yaml`](../catalog/premise_structures.yaml).
   - **131** registered theorem FQNs across **68** catalog entries (plus **1** unregistered abbrev mapping in `OscillatoryInstability`, totaling **132** rows in `registered_fqn_mappings`) and **94** satisfiability witness / bridge declarations (`modelAssumptions_*` → `<DomainModel>_*`) were updated atomically.
   - All **101 / 101** local premise structures remain verified with same-file public zero-binder satisfiability witnesses by `scripts/check_repo.py`.
   - Notable downstream-visible renames include:
     - `FormalChem.ChemicalEngineering.FilmTheory.ModelAssumptions` → `FormalChem.ChemicalEngineering.FilmTheory.TwoFilmModel`
     - `FormalChem.QuantumChemistry.CoupledCluster.ModelAssumptions` → `FormalChem.QuantumChemistry.CoupledCluster.CoupledClusterAmplitudeModel` (avoiding collision with `Chemlib.ComputationalChemistry.CoupledClusterExponential.CoupledClusterModel`)
     - `FormalChem.PolymerAndSoftMatter.FloryRehnerSwelling.ModelAssumptions` → `FormalChem.PolymerAndSoftMatter.FloryRehnerSwelling.FloryRehnerModel`
     - `FormalChem.PolymerAndSoftMatter.ZimmDynamics.ModelAssumptions` → `FormalChem.PolymerAndSoftMatter.ZimmDynamics.ZimmDynamicsModel`

2. **Uniform `## Physical Scope` module-docstring standard (`306 / 306` files):**
   - Every `FormalChem/**/*.lean` library file (**306 / 306**) now carries exactly one `## Physical Scope` section inside its top-level `/-! ... -/` docstring (merging former `## ModelAssumptions` and `## Physical scope` headings).
   - All **101 / 101** premise-bearing structures satisfy the five-point `## Physical Scope` bullet gate enforced by `formalchem.toml` (`require_five_point_physical_scope_for_core = true`) and `scripts/check_repo.py`.

3. **Upstream `chemlib@v0.35.0` pin (`SA-MIGRATION-DEPS-v15`):**
   - Pinned `FormalChem/chemlib` from `v0.34.1` (`3e221aaa`) to `v0.35.0` (`2ffd3133`), adopting additive `canonical_id` metadata across all 419 upstream entries with **0** Lean file changes and **0** fingerprint drift at migration commit `440fd088`.

4. **Retirement of the empty `Megatheorems` namespace (`22 → 21` registered namespaces):**
   - Removed the empty `Megatheorems` domain from `formalization.yaml`, `scripts/check_repo.py`, `scripts/docs_build.py`, `blueprint/`, and `docs/domains/`, leaving **20** active scientific/interface domains plus **1** infrastructure namespace (`Meta`). All core proofs use `standard_only` axioms.

5. **Sharded semantic audit ledger (`docs/audit_archive/`) & dual-blind caveat hygiene:**
   - All **266 / 266** active entries were re-audited dual-blind (`claude_sonnet_5_5` + `minimax_m4`, author family `codex`) at frozen commit `b36d8470`, yielding **45** `verified_faithful`, **221** `verified_with_caveats`, **0** `needs_revision`, **0** `stale`, and **500** cleaned caveats (retiring stale migration-boilerplate caveats).
   - Historical pre-`v0.12.0` records (`1,642` carried, superseded, promoted, and `v1`–`v14` migration records) are relocated byte-for-byte into SHA-256-verified chronological shards `docs/audit_archive/SEMANTIC_AUDIT_001.md`–`005.md` bound by the `## Shard Manifest` table in [`docs/SEMANTIC_AUDIT.md`](SEMANTIC_AUDIT.md).

6. **Cryptographic `v14` replay pin & `v13` git-blob read (`scripts/replay_transport.py`):**
   - Replaced the vacuous structural-shift check in `v14` replay with compact cryptographic delta commitments in [`scripts/v14_instance_deltas.json`](../scripts/v14_instance_deltas.json) covering all **34** structural instance shifts, and fixed `v13` replay to read `MigrationV100Transport.lean` from its pinned git blob so historical replay remains immutable after `v0.12.0` live renames.

---

## Downstream Upgrade Steps

1. Update your `lakefile.toml` / `lake-manifest.json` pin to `FormalChem@v0.12.0` (and `chemlib@v0.35.0`).
2. Replace any references to old `ModelAssumptions` structure names, witness names, or renamed registered FQNs using [`docs/MIGRATION_v0120.json`](MIGRATION_v0120.json) (sections `structure_renames`, `witness_aliases`, and `registered_fqn_mappings`).
3. If your downstream branch touches `FormalChem/ChemicalEngineering/FilmTheory.lean` (for example PRs or drafts referencing `FilmTheory.ModelAssumptions`), rebase onto `v0.12.0` and use `FormalChem.ChemicalEngineering.FilmTheory.TwoFilmModel`.
4. Ensure any new `FormalChem/**/*.lean` module carries a `## Physical Scope` module-docstring section (5 bullets if defining a premise structure) and registers any non-suffix premise structure in `catalog/premise_structures.yaml`.

---

## Complete Premise Structure & Abbrev Rename Table (`81` structures + `1` abbrev)

| Source File | Kind | Old FQN (`v0.11.0`) | New FQN (`v0.12.0`) |
|---|---|---|---|
| `FormalChem/AnalyticalChemistry/ConductometricTitration.lean` | `structure` | `FormalChem.AnalyticalChemistry.ConductometricTitration.ModelAssumptions` | `FormalChem.AnalyticalChemistry.ConductometricTitration.ConductometricTitrationModel` |
| `FormalChem/AnalyticalChemistry/IonSelectiveElectrodeSelectivity.lean` | `structure` | `FormalChem.AnalyticalChemistry.IonSelectiveElectrodeSelectivity.ModelAssumptions` | `FormalChem.AnalyticalChemistry.IonSelectiveElectrodeSelectivity.IonSelectiveElectrodeModel` |
| `FormalChem/AnalyticalChemistry/PhotometricErrorPropagation.lean` | `structure` | `FormalChem.AnalyticalChemistry.PhotometricErrorPropagation.ModelAssumptions` | `FormalChem.AnalyticalChemistry.PhotometricErrorPropagation.PhotometricBeerLambertModel` |
| `FormalChem/AnalyticalChemistry/PolyproticSpeciationAndTitration.lean` | `structure` | `FormalChem.AnalyticalChemistry.PolyproticSpeciationAndTitration.ModelAssumptions` | `FormalChem.AnalyticalChemistry.PolyproticSpeciationAndTitration.PolyproticSpeciationModel` |
| `FormalChem/AnalyticalChemistry/RedoxIndicatorTransition.lean` | `structure` | `FormalChem.AnalyticalChemistry.RedoxIndicatorTransition.ModelAssumptions` | `FormalChem.AnalyticalChemistry.RedoxIndicatorTransition.RedoxIndicatorTransitionModel` |
| `FormalChem/AnalyticalChemistry/SignalAveragingAndFiltering.lean` | `structure` | `FormalChem.AnalyticalChemistry.SignalAveragingAndFiltering.ModelAssumptions` | `FormalChem.AnalyticalChemistry.SignalAveragingAndFiltering.SignalAveragingModel` |
| `FormalChem/Biochemistry/OsmoticVirial.lean` | `structure` | `FormalChem.Biochemistry.OsmoticVirial.ModelAssumptions` | `FormalChem.Biochemistry.OsmoticVirial.OsmoticVirialEquationModel` |
| `FormalChem/ChemicalEngineering/AdiabaticReactor.lean` | `structure` | `FormalChem.ChemicalEngineering.AdiabaticReactor.ModelAssumptions` | `FormalChem.ChemicalEngineering.AdiabaticReactor.AdiabaticReactorModel` |
| `FormalChem/ChemicalEngineering/DryingKinetics.lean` | `structure` | `FormalChem.ChemicalEngineering.DryingKinetics.ModelAssumptions` | `FormalChem.ChemicalEngineering.DryingKinetics.DryingKineticsModel` |
| `FormalChem/ChemicalEngineering/FilmTheory.lean` | `structure` | `FormalChem.ChemicalEngineering.FilmTheory.ModelAssumptions` | `FormalChem.ChemicalEngineering.FilmTheory.TwoFilmModel` |
| `FormalChem/ChemicalEngineering/ReactionEnthalpy.lean` | `structure` | `FormalChem.ChemicalEngineering.ReactionEnthalpy.ModelAssumptions` | `FormalChem.ChemicalEngineering.ReactionEnthalpy.ReactionEnthalpyModel` |
| `FormalChem/ChemicalEngineering/TransportAndStoichiometryBridge.lean` | `structure` | `FormalChem.ChemicalEngineering.TransportAndStoichiometryBridge.ModelAssumptions` | `FormalChem.ChemicalEngineering.TransportAndStoichiometryBridge.TransportStoichiometryModel` |
| `FormalChem/ChemicalEngineering/UnderwoodReflux.lean` | `structure` | `FormalChem.ChemicalEngineering.UnderwoodReflux.ModelAssumptions` | `FormalChem.ChemicalEngineering.UnderwoodReflux.UnderwoodRefluxModel` |
| `FormalChem/Composition/MarkovComposition.lean` | `structure` | `FormalChem.Composition.MarkovComposition.ModelAssumptions` | `FormalChem.Composition.MarkovComposition.MarkovCompositionModel` |
| `FormalChem/ComputationalChemistry/AlchemicalFreeEnergy.lean` | `structure` | `FormalChem.ComputationalChemistry.AlchemicalFreeEnergy.ModelAssumptions` | `FormalChem.ComputationalChemistry.AlchemicalFreeEnergy.AlchemicalFreeEnergyModel` |
| `FormalChem/ComputationalChemistry/BasisSetSuperpositionError.lean` | `structure` | `FormalChem.ComputationalChemistry.BasisSetSuperpositionError.ModelAssumptions` | `FormalChem.ComputationalChemistry.BasisSetSuperpositionError.BasisSetSuperpositionErrorModel` |
| `FormalChem/ComputationalChemistry/GaussianIntegrals.lean` | `structure` | `FormalChem.ComputationalChemistry.GaussianIntegrals.ModelAssumptions` | `FormalChem.ComputationalChemistry.GaussianIntegrals.GaussianIntegralModel` |
| `FormalChem/ComputationalChemistry/GeometryOptimization.lean` | `structure` | `FormalChem.ComputationalChemistry.GeometryOptimization.ModelAssumptions` | `FormalChem.ComputationalChemistry.GeometryOptimization.GeometryOptimizationModel` |
| `FormalChem/ComputationalChemistry/HartreeFockSCF.lean` | `structure` | `FormalChem.ComputationalChemistry.HartreeFockSCF.ModelAssumptions` | `FormalChem.ComputationalChemistry.HartreeFockSCF.HartreeFockSCFModel` |
| `FormalChem/ComputationalChemistry/KernelMachineLearningPotentials.lean` | `structure` | `FormalChem.ComputationalChemistry.KernelMachineLearningPotentials.ModelAssumptions` | `FormalChem.ComputationalChemistry.KernelMachineLearningPotentials.KernelPotentialModel` |
| `FormalChem/ComputationalChemistry/MollerPlessetPerturbation.lean` | `structure` | `FormalChem.ComputationalChemistry.MollerPlessetPerturbation.ModelAssumptions` | `FormalChem.ComputationalChemistry.MollerPlessetPerturbation.MollerPlessetPerturbationModel` |
| `FormalChem/ComputationalChemistry/NormalModesThermochemistry.lean` | `structure` | `FormalChem.ComputationalChemistry.NormalModesThermochemistry.ModelAssumptions` | `FormalChem.ComputationalChemistry.NormalModesThermochemistry.NormalModesThermochemistryModel` |
| `FormalChem/ComputationalChemistry/TensorNetworkDMRG.lean` | `structure` | `FormalChem.ComputationalChemistry.TensorNetworkDMRG.ModelAssumptions` | `FormalChem.ComputationalChemistry.TensorNetworkDMRG.TensorNetworkDMRGModel` |
| `FormalChem/ComputationalChemistry/ThermostatsAndBarostats.lean` | `structure` | `FormalChem.ComputationalChemistry.ThermostatsAndBarostats.ModelAssumptions` | `FormalChem.ComputationalChemistry.ThermostatsAndBarostats.ThermostatBarostatModel` |
| `FormalChem/ComputationalChemistry/UmbrellaSamplingWHAM.lean` | `structure` | `FormalChem.ComputationalChemistry.UmbrellaSamplingWHAM.ModelAssumptions` | `FormalChem.ComputationalChemistry.UmbrellaSamplingWHAM.UmbrellaSamplingModel` |
| `FormalChem/Dynamics/CenterManifold/Model.lean` | `structure` | `FormalChem.Dynamics.CenterManifold.ModelAssumptions` | `FormalChem.Dynamics.CenterManifold.CenterManifoldModel` |
| `FormalChem/Dynamics/HopfBifurcation/Model.lean` | `structure` | `FormalChem.Dynamics.HopfBifurcation.ModelAssumptions` | `FormalChem.Dynamics.HopfBifurcation.HopfBifurcationModel` |
| `FormalChem/Dynamics/SaddleNodeBifurcation.lean` | `structure` | `FormalChem.Dynamics.SaddleNodeBifurcation.ModelAssumptions` | `FormalChem.Dynamics.SaddleNodeBifurcation.SaddleNodeModel` |
| `FormalChem/Electrochemistry/CottrellResponse.lean` | `structure` | `FormalChem.Electrochemistry.CottrellResponse.ModelAssumptions` | `FormalChem.Electrochemistry.CottrellResponse.CottrellResponseModel` |
| `FormalChem/Electrochemistry/DonnanEquilibrium.lean` | `structure` | `FormalChem.Electrochemistry.DonnanEquilibrium.ModelAssumptions` | `FormalChem.Electrochemistry.DonnanEquilibrium.DonnanEquilibriumModel` |
| `FormalChem/Electrochemistry/FaradayLaws.lean` | `structure` | `FormalChem.Electrochemistry.FaradayLaws.ModelAssumptions` | `FormalChem.Electrochemistry.FaradayLaws.FaradayLawsModel` |
| `FormalChem/Electrochemistry/RandlesSevcik.lean` | `structure` | `FormalChem.Electrochemistry.RandlesSevcik.ModelAssumptions` | `FormalChem.Electrochemistry.RandlesSevcik.RandlesSevcikModel` |
| `FormalChem/Electrochemistry/SandEquation.lean` | `structure` | `FormalChem.Electrochemistry.SandEquation.ModelAssumptions` | `FormalChem.Electrochemistry.SandEquation.SandEquationModel` |
| `FormalChem/Electrochemistry/WarburgImpedance.lean` | `structure` | `FormalChem.Electrochemistry.WarburgImpedance.ModelAssumptions` | `FormalChem.Electrochemistry.WarburgImpedance.WarburgImpedanceModel` |
| `FormalChem/EnvironmentalAndGeochemistry/DepositionVelocity.lean` | `structure` | `FormalChem.EnvironmentalAndGeochemistry.DepositionVelocity.ModelAssumptions` | `FormalChem.EnvironmentalAndGeochemistry.DepositionVelocity.DepositionVelocityModel` |
| `FormalChem/EnvironmentalAndGeochemistry/GasParticlePartitioning.lean` | `structure` | `FormalChem.EnvironmentalAndGeochemistry.GasParticlePartitioning.ModelAssumptions` | `FormalChem.EnvironmentalAndGeochemistry.GasParticlePartitioning.GasParticlePartitioningModel` |
| `FormalChem/EnvironmentalAndGeochemistry/GaussianPlume.lean` | `structure` | `FormalChem.EnvironmentalAndGeochemistry.GaussianPlume.ModelAssumptions` | `FormalChem.EnvironmentalAndGeochemistry.GaussianPlume.GaussianPlumeModel` |
| `FormalChem/EnvironmentalAndGeochemistry/KohlerActivation.lean` | `structure` | `FormalChem.EnvironmentalAndGeochemistry.KohlerActivation.ModelAssumptions` | `FormalChem.EnvironmentalAndGeochemistry.KohlerActivation.KohlerActivationModel` |
| `FormalChem/EnvironmentalAndGeochemistry/MineralDissolution.lean` | `structure` | `FormalChem.EnvironmentalAndGeochemistry.MineralDissolution.ModelAssumptions` | `FormalChem.EnvironmentalAndGeochemistry.MineralDissolution.MineralDissolutionModel` |
| `FormalChem/Foundations/KKTDuality.lean` | `structure` | `FormalChem.Foundations.KKTDuality.ModelAssumptions` | `FormalChem.Foundations.KKTDuality.KKTDualityModel` |
| `FormalChem/Kinetics/OscillatoryInstability/NormalForm.lean` | `abbrev` | `FormalChem.Kinetics.OscillatoryInstability.ModelAssumptions` | `FormalChem.Kinetics.OscillatoryInstability.BrusselatorNormalFormModel` |
| `FormalChem/Kinetics/SurfaceCatalysis.lean` | `structure` | `FormalChem.Kinetics.SurfaceCatalysis.ModelAssumptions` | `FormalChem.Kinetics.SurfaceCatalysis.SurfaceCatalysisModel` |
| `FormalChem/MaterialsAndSolidState/VoigtReussBounds.lean` | `structure` | `FormalChem.MaterialsAndSolidState.VoigtReussBounds.ModelAssumptions` | `FormalChem.MaterialsAndSolidState.VoigtReussBounds.VoigtReussBoundsModel` |
| `FormalChem/NuclearAndRadiochemistry/BetaDecayEnergetics.lean` | `structure` | `FormalChem.NuclearAndRadiochemistry.BetaDecayEnergetics.ModelAssumptions` | `FormalChem.NuclearAndRadiochemistry.BetaDecayEnergetics.BetaDecayEnergeticsModel` |
| `FormalChem/NuclearAndRadiochemistry/BetheWeizsackerMassFormula.lean` | `structure` | `FormalChem.NuclearAndRadiochemistry.BetheWeizsackerMassFormula.ModelAssumptions` | `FormalChem.NuclearAndRadiochemistry.BetheWeizsackerMassFormula.BetheWeizsackerMassModel` |
| `FormalChem/NuclearAndRadiochemistry/DecayHeat.lean` | `structure` | `FormalChem.NuclearAndRadiochemistry.DecayHeat.ModelAssumptions` | `FormalChem.NuclearAndRadiochemistry.DecayHeat.DecayHeatModel` |
| `FormalChem/NuclearAndRadiochemistry/NuclearShellModel.lean` | `structure` | `FormalChem.NuclearAndRadiochemistry.NuclearShellModel.ModelAssumptions` | `FormalChem.NuclearAndRadiochemistry.NuclearShellModel.NuclearShellModel` |
| `FormalChem/NuclearAndRadiochemistry/RadiationDoseShielding.lean` | `structure` | `FormalChem.NuclearAndRadiochemistry.RadiationDoseShielding.ModelAssumptions` | `FormalChem.NuclearAndRadiochemistry.RadiationDoseShielding.RadiationDoseModel` |
| `FormalChem/NuclearAndRadiochemistry/RadiochemicalYield.lean` | `structure` | `FormalChem.NuclearAndRadiochemistry.RadiochemicalYield.ModelAssumptions` | `FormalChem.NuclearAndRadiochemistry.RadiochemicalYield.RadiochemicalYieldModel` |
| `FormalChem/OrganicAndInorganic/GrunwaldWinsteinSolventScale.lean` | `structure` | `FormalChem.OrganicAndInorganic.GrunwaldWinsteinSolventScale.ModelAssumptions` | `FormalChem.OrganicAndInorganic.GrunwaldWinsteinSolventScale.GrunwaldWinsteinModel` |
| `FormalChem/OrganicAndInorganic/HundsRulesTermSymbols.lean` | `structure` | `FormalChem.OrganicAndInorganic.HundsRulesTermSymbols.ModelAssumptions` | `FormalChem.OrganicAndInorganic.HundsRulesTermSymbols.HundsRulesModel` |
| `FormalChem/OrganicAndInorganic/IrvingWilliamsSeries.lean` | `structure` | `FormalChem.OrganicAndInorganic.IrvingWilliamsSeries.ModelAssumptions` | `FormalChem.OrganicAndInorganic.IrvingWilliamsSeries.IrvingWilliamsModel` |
| `FormalChem/OrganicAndInorganic/ProchiralityAndStereotopicFaces.lean` | `structure` | `FormalChem.OrganicAndInorganic.ProchiralityAndStereotopicFaces.ModelAssumptions` | `FormalChem.OrganicAndInorganic.ProchiralityAndStereotopicFaces.ProchiralityModel` |
| `FormalChem/OrganicAndInorganic/VSEPRGeometryPrediction.lean` | `structure` | `FormalChem.OrganicAndInorganic.VSEPRGeometryPrediction.ModelAssumptions` | `FormalChem.OrganicAndInorganic.VSEPRGeometryPrediction.VSEPRGeometryModel` |
| `FormalChem/PolymerAndSoftMatter/FloryRehnerSwelling.lean` | `structure` | `FormalChem.PolymerAndSoftMatter.FloryRehnerSwelling.ModelAssumptions` | `FormalChem.PolymerAndSoftMatter.FloryRehnerSwelling.FloryRehnerModel` |
| `FormalChem/PolymerAndSoftMatter/MaierSaupeNematic.lean` | `structure` | `FormalChem.PolymerAndSoftMatter.MaierSaupeNematic.ModelAssumptions` | `FormalChem.PolymerAndSoftMatter.MaierSaupeNematic.MaierSaupeNematicModel` |
| `FormalChem/PolymerAndSoftMatter/PersistenceLength.lean` | `structure` | `FormalChem.PolymerAndSoftMatter.PersistenceLength.ModelAssumptions` | `FormalChem.PolymerAndSoftMatter.PersistenceLength.PersistenceLengthModel` |
| `FormalChem/PolymerAndSoftMatter/RubberElasticity.lean` | `structure` | `FormalChem.PolymerAndSoftMatter.RubberElasticity.ModelAssumptions` | `FormalChem.PolymerAndSoftMatter.RubberElasticity.RubberElasticityModel` |
| `FormalChem/PolymerAndSoftMatter/SedimentationEquilibrium.lean` | `structure` | `FormalChem.PolymerAndSoftMatter.SedimentationEquilibrium.ModelAssumptions` | `FormalChem.PolymerAndSoftMatter.SedimentationEquilibrium.SedimentationEquilibriumModel` |
| `FormalChem/PolymerAndSoftMatter/ZimmDynamics.lean` | `structure` | `FormalChem.PolymerAndSoftMatter.ZimmDynamics.ModelAssumptions` | `FormalChem.PolymerAndSoftMatter.ZimmDynamics.ZimmDynamicsModel` |
| `FormalChem/QuantumChemistry/CoupledCluster.lean` | `structure` | `FormalChem.QuantumChemistry.CoupledCluster.ModelAssumptions` | `FormalChem.QuantumChemistry.CoupledCluster.CoupledClusterAmplitudeModel` |
| `FormalChem/QuantumChemistry/CoupledCluster.lean` | `structure` | `FormalChem.QuantumChemistry.CoupledCluster.PerturbationModelAssumptions` | `FormalChem.QuantumChemistry.CoupledCluster.CoupledClusterPerturbationModel` |
| `FormalChem/QuantumChemistry/CoupledCluster/PairModel.lean` | `structure` | `FormalChem.QuantumChemistry.CoupledCluster.PairModelAssumptions` | `FormalChem.QuantumChemistry.CoupledCluster.CoupledClusterPairModel` |
| `FormalChem/QuantumChemistry/JahnTeller.lean` | `structure` | `FormalChem.QuantumChemistry.JahnTeller.ModelAssumptions` | `FormalChem.QuantumChemistry.JahnTeller.JahnTellerModel` |
| `FormalChem/QuantumChemistry/MollerPlesset.lean` | `structure` | `FormalChem.QuantumChemistry.MollerPlesset.ModelAssumptions` | `FormalChem.QuantumChemistry.MollerPlesset.MollerPlessetReferenceModel` |
| `FormalChem/SpectroscopyAndPhotochemistry/HyperfineStructure.lean` | `structure` | `FormalChem.SpectroscopyAndPhotochemistry.HyperfineStructure.ModelAssumptions` | `FormalChem.SpectroscopyAndPhotochemistry.HyperfineStructure.HyperfineStructureModel` |
| `FormalChem/SpectroscopyAndPhotochemistry/RamanScattering.lean` | `structure` | `FormalChem.SpectroscopyAndPhotochemistry.RamanScattering.ModelAssumptions` | `FormalChem.SpectroscopyAndPhotochemistry.RamanScattering.RamanScatteringModel` |
| `FormalChem/SpectroscopyAndPhotochemistry/TwoPhotonAbsorption.lean` | `structure` | `FormalChem.SpectroscopyAndPhotochemistry.TwoPhotonAbsorption.ModelAssumptions` | `FormalChem.SpectroscopyAndPhotochemistry.TwoPhotonAbsorption.TwoPhotonAbsorptionModel` |
| `FormalChem/StatisticalMechanics/LatticeGas.lean` | `structure` | `FormalChem.StatisticalMechanics.LatticeGas.ModelAssumptions` | `FormalChem.StatisticalMechanics.LatticeGas.LatticeGasModel` |
| `FormalChem/StatisticalMechanics/NonequilibriumWork.lean` | `structure` | `FormalChem.StatisticalMechanics.NonequilibriumWork.FiniteProtocol.ModelAssumptions` | `FormalChem.StatisticalMechanics.NonequilibriumWork.FiniteProtocol.FiniteProtocolModel` |
| `FormalChem/StatisticalMechanics/NonequilibriumWork.lean` | `structure` | `FormalChem.StatisticalMechanics.NonequilibriumWork.ModelAssumptions` | `FormalChem.StatisticalMechanics.NonequilibriumWork.NonequilibriumWorkModel` |
| `FormalChem/StatisticalMechanics/NonequilibriumWork.lean` | `structure` | `FormalChem.StatisticalMechanics.NonequilibriumWork.TranslatingTrap.ModelAssumptions` | `FormalChem.StatisticalMechanics.NonequilibriumWork.TranslatingTrap.TranslatingTrapModel` |
| `FormalChem/StatisticalMechanics/StructureFactor.lean` | `structure` | `FormalChem.StatisticalMechanics.StructureFactor.ModelAssumptions` | `FormalChem.StatisticalMechanics.StructureFactor.StructureFactorModel` |
| `FormalChem/Structure/StereoisomerCounting.lean` | `structure` | `FormalChem.Structure.StereoisomerCounting.ModelAssumptions` | `FormalChem.Structure.StereoisomerCounting.StereoisomerCountingModel` |
| `FormalChem/Structure/TreeIsomorphism.lean` | `structure` | `FormalChem.Structure.TreeIsomorphism.ModelAssumptions` | `FormalChem.Structure.TreeIsomorphism.TreeIsomorphismModel` |
| `FormalChem/Structure/ValenceConstraints.lean` | `structure` | `FormalChem.Structure.ValenceConstraints.ModelAssumptions` | `FormalChem.Structure.ValenceConstraints.ValenceConstraintModel` |
| `FormalChem/Structure/ValenceConstraints.lean` | `structure` | `FormalChem.Structure.ValenceConstraints.OrganicModelAssumptions` | `FormalChem.Structure.ValenceConstraints.OrganicValenceConstraintModel` |
| `FormalChem/SurfaceAndCatalysis/BETIsotherm.lean` | `structure` | `FormalChem.SurfaceAndCatalysis.BETIsotherm.ModelAssumptions` | `FormalChem.SurfaceAndCatalysis.BETIsotherm.BETIsothermModel` |
| `FormalChem/SurfaceAndCatalysis/BellEvansPolanyi.lean` | `structure` | `FormalChem.SurfaceAndCatalysis.BellEvansPolanyi.ModelAssumptions` | `FormalChem.SurfaceAndCatalysis.BellEvansPolanyi.BellEvansPolanyiModel` |
| `FormalChem/SurfaceAndCatalysis/Deactivation.lean` | `structure` | `FormalChem.SurfaceAndCatalysis.Deactivation.ModelAssumptions` | `FormalChem.SurfaceAndCatalysis.Deactivation.DeactivationModel` |
| `FormalChem/SurfaceAndCatalysis/SabatierOptimum.lean` | `structure` | `FormalChem.SurfaceAndCatalysis.SabatierOptimum.ModelAssumptions` | `FormalChem.SurfaceAndCatalysis.SabatierOptimum.SabatierOptimumModel` |
| `FormalChem/Thermodynamics/JouleThomson.lean` | `structure` | `FormalChem.Thermodynamics.JouleThomson.ModelAssumptions` | `FormalChem.Thermodynamics.JouleThomson.JouleThomsonModel` |
