### `SA-M5-W31-FermiGoldenRule-v7`

```yaml
record_id: SA-M5-W31-FermiGoldenRule-v7
audit_kind: catalog_entry
entry_id: M5-W31-FermiGoldenRule
module: FormalChem/SpectroscopyAndPhotochemistry/FermiGoldenRule.lean
watched_files:
- Chemlib/Bridges/StoichiometricSystemInterface.lean
- Chemlib/ChemicalEngineering/ConsecutiveReactions.lean
- Chemlib/ChemicalEngineering/ConversionSelectivity.lean
- Chemlib/Composition/OpenNetworks.lean
- Chemlib/Composition/PetriNet.lean
- Chemlib/Composition/StoichiometricMonoid.lean
- Chemlib/Dynamics/Flow.lean
- Chemlib/Dynamics/FlowClass.lean
- Chemlib/Foundations/ChemicalSystemClass.lean
- Chemlib/Foundations/DimensionalChemistry.lean
- Chemlib/Foundations/LinearTransportClass.lean
- Chemlib/Foundations/Premises.lean
- Chemlib/Foundations/QuantityBridge.lean
- Chemlib/Foundations/StoichiometricSystemClass.lean
- Chemlib/Foundations/Stoichiometry.lean
- Chemlib/Foundations/UnitSystems.lean
- Chemlib/Foundations/Units.lean
- Chemlib/Kinetics/MassAction.lean
- Chemlib/Kinetics/Network.lean
- Chemlib/Kinetics/ReactionNetworkClass.lean
- Chemlib/Kinetics/StoichiometryBridge.lean
- Chemlib/Meta/Attributes.lean
- Chemlib/Meta/Basic.lean
- Chemlib/Meta/DimEq.lean
- Chemlib/Meta/DomainSimpSets.lean
- Chemlib/Meta/MaxwellTactics.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/Meta/StoichTactics.lean
- Chemlib/Meta/ThermoTactics.lean
- Chemlib/QuantumChemistry/HydrogenSpectrum.lean
- Chemlib/QuantumChemistry/KramersDegeneracy.lean
- Chemlib/QuantumChemistry/LaguerrePoly.lean
- Chemlib/QuantumChemistry/Operators/BoundedEvolution.lean
- Chemlib/QuantumChemistry/Operators/HamiltonianClass.lean
- Chemlib/QuantumChemistry/Operators/HamiltonianModels.lean
- Chemlib/QuantumChemistry/Operators/Rayleigh.lean
- Chemlib/QuantumChemistry/Operators/SpectralBridge.lean
- Chemlib/QuantumChemistry/Operators/Symmetric.lean
- Chemlib/QuantumChemistry/Operators/Unbounded.lean
- Chemlib/QuantumChemistry/SpinHalf.lean
- Chemlib/QuantumChemistry/VariationalPrinciple.lean
- Chemlib/SpectroscopyAndPhotochemistry/DimensionalSpectroscopy.lean
- Chemlib/SpectroscopyAndPhotochemistry/EinsteinCoefficients.lean
- Chemlib/SpectroscopyAndPhotochemistry/KoopmansIonization.lean
- Chemlib/SpectroscopyAndPhotochemistry/TermSymbols.lean
- Chemlib/SpectroscopyAndPhotochemistry/TwoLevelRabi.lean
- Chemlib/StatisticalMechanics/BoltzmannGibbs.lean
- Chemlib/StatisticalMechanics/CanonicalInterface.lean
- Chemlib/StatisticalMechanics/CanonicalSystem.lean
- Chemlib/StatisticalMechanics/Ensemble.lean
- Chemlib/StatisticalMechanics/FinsetEnsemble.lean
- Chemlib/StatisticalMechanics/HarmonicOscillatorEnsemble.lean
- Chemlib/StatisticalMechanics/MicrocanonicalEnsemble.lean
- Chemlib/Thermodynamics/ChemicalEquilibrium.lean
- Chemlib/Thermodynamics/ChemicalEquilibrium/Basic.lean
- Chemlib/Thermodynamics/ChemicalPotential.lean
- Chemlib/Thermodynamics/EquationOfStateClass.lean
- Chemlib/Thermodynamics/EquationOfStateInterface.lean
- Chemlib/Thermodynamics/GibbsHelmholtz.lean
- Chemlib/Thermodynamics/MaxwellRelations.lean
- Chemlib/Thermodynamics/OpenThermodynamics.lean
- Chemlib/Thermodynamics/PhaseClass.lean
- Chemlib/Thermodynamics/StoichiometryBridge.lean
- Chemlib/Thermodynamics/VanDerWaals.lean
- FormalChem/SpectroscopyAndPhotochemistry/FermiGoldenRule.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 2744cdb3be51204ff4f75c55949cd2f047e157f0
review_date: '2026-12-29'
scope: independent dual-blind semantic re-audit after the Lean v4.36.0 -> v4.37.1 and chemlib v0.33.1 -> v0.34.1 dependency
  migration at 7a218e6e
derived_status: fresh
supersedes: SA-M5-W31-FermiGoldenRule-v6
auditors:
  claude_sonnet_5_5: verified_with_caveats
  minimax_m4: verified_with_caveats
verdict: verified_with_caveats
caveats:
- First-order perturbation theory in a weak field with a finite-time line profile.
- The rate requires a spectral weight continuous at the initial energy.
- Constant fractional depletion is an additional kinetic assumption valid only on the interval of exponential decay.
provenance:
  generating_model_family: openai
  independent_of_author: true
  review_commit: 2744cdb3be51204ff4f75c55949cd2f047e157f0
notes: Post-migration re-audit at 2744cdb3 of migration commit 7a218e6e (Lean v4.36.0 -> v4.37.1, chemlib v0.33.1 -> v0.34.1).
  Owns 0 of the 72 changed statement fingerprints.
audited_declarations_count: 15
audited_declarations:
- FormalChem.SpectroscopyAndPhotochemistry.FermiGoldenRule.rabi_population_sinc
- FormalChem.SpectroscopyAndPhotochemistry.FermiGoldenRule.rabi_weak_coupling_limit
- FormalChem.SpectroscopyAndPhotochemistry.FermiGoldenRule.first_order_short_time_limit
- FormalChem.SpectroscopyAndPhotochemistry.FermiGoldenRule.rabi_survival_loss_isBigO
- FormalChem.SpectroscopyAndPhotochemistry.FermiGoldenRule.integrable_sinc_sq
- FormalChem.SpectroscopyAndPhotochemistry.FermiGoldenRule.integral_sinc_sq
- FormalChem.SpectroscopyAndPhotochemistry.FermiGoldenRule.continuum_eq_integral
- FormalChem.SpectroscopyAndPhotochemistry.FermiGoldenRule.continuum_rate_limit
- FormalChem.SpectroscopyAndPhotochemistry.FermiGoldenRule.golden_rate_limit
- FormalChem.SpectroscopyAndPhotochemistry.FermiGoldenRule.golden_rate_scaling
- FormalChem.SpectroscopyAndPhotochemistry.FermiGoldenRule.continuum_short_time_limit
- FormalChem.SpectroscopyAndPhotochemistry.FermiGoldenRule.exponential_depletion_solution
- FormalChem.SpectroscopyAndPhotochemistry.FermiGoldenRule.exponential_survival_on
- FormalChem.SpectroscopyAndPhotochemistry.FermiGoldenRule.exponential_loss_linear
- FormalChem.SpectroscopyAndPhotochemistry.FermiGoldenRule.lorentzian_witness
```

### `SA-M5-W31-GaussianPlume-v6`

```yaml
record_id: SA-M5-W31-GaussianPlume-v6
audit_kind: catalog_entry
entry_id: M5-W31-GaussianPlume
module: FormalChem/EnvironmentalAndGeochemistry/GaussianPlume.lean
watched_files:
- Chemlib/Bridges/StoichiometricSystemInterface.lean
- Chemlib/ChemicalEngineering/ConsecutiveReactions.lean
- Chemlib/ChemicalEngineering/ConversionSelectivity.lean
- Chemlib/ChemicalEngineering/DimensionalTransport.lean
- Chemlib/ChemicalEngineering/FickDiffusion.lean
- Chemlib/ChemicalEngineering/Transport.lean
- Chemlib/Composition/OpenNetworks.lean
- Chemlib/Composition/PetriNet.lean
- Chemlib/Composition/StoichiometricMonoid.lean
- Chemlib/Dynamics/Flow.lean
- Chemlib/Dynamics/FlowClass.lean
- Chemlib/Foundations/ChemicalSystemClass.lean
- Chemlib/Foundations/DimensionalChemistry.lean
- Chemlib/Foundations/LinearTransportClass.lean
- Chemlib/Foundations/Premises.lean
- Chemlib/Foundations/QuantityBridge.lean
- Chemlib/Foundations/StoichiometricSystemClass.lean
- Chemlib/Foundations/Stoichiometry.lean
- Chemlib/Foundations/UnitSystems.lean
- Chemlib/Foundations/Units.lean
- Chemlib/Kinetics/MassAction.lean
- Chemlib/Kinetics/Network.lean
- Chemlib/Kinetics/ReactionNetworkClass.lean
- Chemlib/Kinetics/StoichiometryBridge.lean
- Chemlib/Meta/Attributes.lean
- Chemlib/Meta/Basic.lean
- Chemlib/Meta/DimEq.lean
- Chemlib/Meta/DomainSimpSets.lean
- Chemlib/Meta/MaxwellTactics.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/Meta/StoichTactics.lean
- Chemlib/Meta/ThermoTactics.lean
- Chemlib/Thermodynamics/ChemicalEquilibrium.lean
- Chemlib/Thermodynamics/ChemicalEquilibrium/Basic.lean
- Chemlib/Thermodynamics/ChemicalPotential.lean
- Chemlib/Thermodynamics/EquationOfStateClass.lean
- Chemlib/Thermodynamics/EquationOfStateInterface.lean
- Chemlib/Thermodynamics/GibbsHelmholtz.lean
- Chemlib/Thermodynamics/MaxwellRelations.lean
- Chemlib/Thermodynamics/OpenThermodynamics.lean
- Chemlib/Thermodynamics/PhaseClass.lean
- Chemlib/Thermodynamics/StoichiometryBridge.lean
- Chemlib/Thermodynamics/VanDerWaals.lean
- FormalChem/EnvironmentalAndGeochemistry/GaussianPlume.lean
- FormalChem/EnvironmentalAndGeochemistry/TransientDiffusion.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 2744cdb3be51204ff4f75c55949cd2f047e157f0
review_date: '2026-12-29'
scope: independent dual-blind semantic re-audit after the Lean v4.36.0 -> v4.37.1 and chemlib v0.33.1 -> v0.34.1 dependency
  migration at 7a218e6e
derived_status: fresh
supersedes: SA-M5-W31-GaussianPlume-v5
auditors:
  claude_sonnet_5_5: verified_with_caveats
  minimax_m4: verified_with_caveats
verdict: verified_with_caveats
caveats:
- Assumes steady uniform positive wind, constant crosswind and vertical eddy diffusivities with negligible downwind diffusion,
  a flat perfectly reflecting ground, and a point source without deposition or chemistry; constant diffusivities yield spread
  proportional to sqrt(x).
provenance:
  generating_model_family: openai
  independent_of_author: true
  review_commit: 2744cdb3be51204ff4f75c55949cd2f047e157f0
notes: Post-migration re-audit at 2744cdb3 of migration commit 7a218e6e (Lean v4.36.0 -> v4.37.1, chemlib v0.33.1 -> v0.34.1).
  Owns 0 of the 72 changed statement fingerprints.
audited_declarations_count: 14
audited_declarations:
- FormalChem.EnvironmentalAndGeochemistry.GaussianPlume.spread_sqrt_distance
- FormalChem.EnvironmentalAndGeochemistry.GaussianPlume.freePlume_pde
- FormalChem.EnvironmentalAndGeochemistry.GaussianPlume.reflectedPlume_pde
- FormalChem.EnvironmentalAndGeochemistry.GaussianPlume.ground_zero_flux
- FormalChem.EnvironmentalAndGeochemistry.GaussianPlume.kernel_eq_gaussian
- FormalChem.EnvironmentalAndGeochemistry.GaussianPlume.centreline_ground
- FormalChem.EnvironmentalAndGeochemistry.GaussianPlume.centreline_ground_source
- FormalChem.EnvironmentalAndGeochemistry.GaussianPlume.centreline_pos
- FormalChem.EnvironmentalAndGeochemistry.GaussianPlume.crosswind_integral
- FormalChem.EnvironmentalAndGeochemistry.GaussianPlume.plane_flux
- FormalChem.EnvironmentalAndGeochemistry.GaussianPlume.spreads_proportional
- FormalChem.EnvironmentalAndGeochemistry.GaussianPlume.peak_spread_iff
- FormalChem.EnvironmentalAndGeochemistry.GaussianPlume.unique_downwind_maximum
- FormalChem.EnvironmentalAndGeochemistry.GaussianPlume.unit_parameter_witness
```

### `SA-M5-W31-HardSphereFluid-v6`

```yaml
record_id: SA-M5-W31-HardSphereFluid-v6
audit_kind: catalog_entry
entry_id: M5-W31-HardSphereFluid
module: FormalChem/StatisticalMechanics/HardSphereFluid.lean
watched_files:
- Chemlib/Foundations/Premises.lean
- Chemlib/Foundations/QuantityBridge.lean
- Chemlib/Foundations/UnitSystems.lean
- Chemlib/Foundations/Units.lean
- Chemlib/Meta/Attributes.lean
- Chemlib/Meta/Basic.lean
- Chemlib/Meta/DimEq.lean
- Chemlib/Meta/DomainSimpSets.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/Meta/ThermoTactics.lean
- Chemlib/StatisticalMechanics/CanonicalInterface.lean
- Chemlib/StatisticalMechanics/MicrocanonicalEnsemble.lean
- FormalChem/StatisticalMechanics/HardSphereFluid.lean
- FormalChem/StatisticalMechanics/StructureFactor.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 2744cdb3be51204ff4f75c55949cd2f047e157f0
review_date: '2026-12-29'
scope: independent dual-blind semantic re-audit after the Lean v4.36.0 -> v4.37.1 and chemlib v0.33.1 -> v0.34.1 dependency
  migration at 7a218e6e
derived_status: fresh
supersedes: SA-M5-W31-HardSphereFluid-v5
auditors:
  claude_sonnet_5_5: verified_faithful
  minimax_m4: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  generating_model_family: openai
  independent_of_author: true
  review_commit: 2744cdb3be51204ff4f75c55949cd2f047e157f0
notes: Post-migration re-audit at 2744cdb3 of migration commit 7a218e6e (Lean v4.36.0 -> v4.37.1, chemlib v0.33.1 -> v0.34.1).
  Owns 0 of the 72 changed statement fingerprints.
audited_declarations_count: 22
audited_declarations:
- FormalChem.StatisticalMechanics.HardSphereFluid.wertheim_thiele_core_solution
- FormalChem.StatisticalMechanics.HardSphereFluid.core_contact
- FormalChem.StatisticalMechanics.HardSphereFluid.py_contact_limit
- FormalChem.StatisticalMechanics.HardSphereFluid.py_radial_integral
- FormalChem.StatisticalMechanics.HardSphereFluid.spatial_direct_integral
- FormalChem.StatisticalMechanics.HardSphereFluid.py_compressibility_equation
- FormalChem.StatisticalMechanics.HardSphereFluid.inverse_structure_factor
- FormalChem.StatisticalMechanics.HardSphereFluid.py_thermodynamic_compressibility
- FormalChem.StatisticalMechanics.HardSphereFluid.py_virial_eos
- FormalChem.StatisticalMechanics.HardSphereFluid.py_pressure_derivative
- FormalChem.StatisticalMechanics.HardSphereFluid.py_pressure_integral
- FormalChem.StatisticalMechanics.HardSphereFluid.py_compressibility_eos
- FormalChem.StatisticalMechanics.HardSphereFluid.cs_interpolation
- FormalChem.StatisticalMechanics.HardSphereFluid.cs_strict_bracket
- FormalChem.StatisticalMechanics.HardSphereFluid.cs_virial_series
- FormalChem.StatisticalMechanics.HardSphereFluid.cs_contact_relation
- FormalChem.StatisticalMechanics.HardSphereFluid.cs_contact_from_pressure
- FormalChem.StatisticalMechanics.HardSphereFluid.hard_sphere_virial_integrals
- FormalChem.StatisticalMechanics.HardSphereFluid.virial_coefficients
- FormalChem.StatisticalMechanics.HardSphereFluid.cs_excess_free_energy
- FormalChem.StatisticalMechanics.HardSphereFluid.cs_strict_mono
- FormalChem.StatisticalMechanics.HardSphereFluid.cs_mechanical_stability
```

### `SA-M5-W31-MaximumWork-v6`

```yaml
record_id: SA-M5-W31-MaximumWork-v6
audit_kind: catalog_entry
entry_id: M5-W31-MaximumWork
module: FormalChem/Thermodynamics/MaximumWork.lean
watched_files:
- Chemlib/Foundations/ChemicalSystemClass.lean
- Chemlib/Foundations/Premises.lean
- Chemlib/Foundations/QuantityBridge.lean
- Chemlib/Foundations/Stoichiometry.lean
- Chemlib/Foundations/UnitSystems.lean
- Chemlib/Foundations/Units.lean
- Chemlib/Meta/Attributes.lean
- Chemlib/Meta/Basic.lean
- Chemlib/Meta/DimEq.lean
- Chemlib/Meta/DomainSimpSets.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/Meta/ThermoTactics.lean
- Chemlib/Thermodynamics/FirstLawCycle.lean
- Chemlib/Thermodynamics/PhaseClass.lean
- FormalChem/Thermodynamics/CarnotTheorems.lean
- FormalChem/Thermodynamics/MaximumWork.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 2744cdb3be51204ff4f75c55949cd2f047e157f0
review_date: '2026-12-29'
scope: independent dual-blind semantic re-audit after the Lean v4.36.0 -> v4.37.1 and chemlib v0.33.1 -> v0.34.1 dependency
  migration at 7a218e6e
derived_status: fresh
supersedes: SA-M5-W31-MaximumWork-v5
auditors:
  claude_sonnet_5_5: verified_with_caveats
  minimax_m4: verified_with_caveats
verdict: verified_with_caveats
caveats:
- Closed fixed-composition system exchanging heat only at the environment temperature and displacement work at the environment
  pressure.
- The primitive laws are energy balance and the single-bath Clausius inequality, with reversibility identified as zero total
  entropy production.
- The work port measures output in excess of environmental displacement work, so an external useful-work input can raise availability.
- 'Post-migration statement types substitute Chemlib.Thermodynamics.FirstLawCycle.ModelAssumptions -> Chemlib.Thermodynamics.FirstLawCycle.CyclicProcessLaw
  for the retired chemlib@v0.32.0 names. Every substituted structure is a field-for-field rename, and FormalChemTest/MigrationV100Transport.lean
  proves the locked declaration type at both endpoints: scripts/replay_transport.py verifies at both pinned commits that the
  transport left-hand side is byte-identical to the pre-migration declaration type AST and that the right-hand side equals
  the post-migration type, using only propext, Classical.choice and Quot.sound and with no path from the proof term to the
  migrated conclusion. Downstream consumers of these declarations must adopt the new spellings.'
provenance:
  generating_model_family: openai
  independent_of_author: true
  review_commit: 2744cdb3be51204ff4f75c55949cd2f047e157f0
notes: Post-migration re-audit at 2744cdb3 of migration commit 7a218e6e (Lean v4.36.0 -> v4.37.1, chemlib v0.33.1 -> v0.34.1).
  Owns 0 of the 72 changed statement fingerprints.
audited_declarations_count: 21
audited_declarations:
- FormalChem.Thermodynamics.MaximumWork.exergy_eq_differences
- FormalChem.Thermodynamics.MaximumWork.exergy_at_dead_state
- FormalChem.Thermodynamics.MaximumWork.exergy_nonneg_of_support
- FormalChem.Thermodynamics.MaximumWork.entropyGeneration_nonneg
- FormalChem.Thermodynamics.MaximumWork.gouy_stodola
- FormalChem.Thermodynamics.MaximumWork.lostWork_eq
- FormalChem.Thermodynamics.MaximumWork.lostWork_nonneg
- FormalChem.Thermodynamics.MaximumWork.maximum_useful_work
- FormalChem.Thermodynamics.MaximumWork.maximum_work_eq_iff
- FormalChem.Thermodynamics.MaximumWork.work_lt_maximum_iff
- FormalChem.Thermodynamics.MaximumWork.availability_nonincreasing
- FormalChem.Thermodynamics.MaximumWork.availability_strictly_decreases
- FormalChem.Thermodynamics.MaximumWork.restoration_work_bound
- FormalChem.Thermodynamics.MaximumWork.restoration_work_eq_iff
- FormalChem.Thermodynamics.MaximumWork.isochoric_isothermal_maximum
- FormalChem.Thermodynamics.MaximumWork.isobaric_isothermal_maximum
- FormalChem.Thermodynamics.MaximumWork.heat_availability_decrease
- FormalChem.Thermodynamics.MaximumWork.maximum_work_from_heat
- FormalChem.Thermodynamics.MaximumWork.carnot_heat_exergy
- FormalChem.Thermodynamics.MaximumWork.rigid_ideal_gas_exergy_nonneg
- FormalChem.Thermodynamics.MaximumWork.ideal_gas_thermal_relaxation
```

### `SA-M5-W31-OnsagerReciprocity-v8`

```yaml
record_id: SA-M5-W31-OnsagerReciprocity-v8
audit_kind: catalog_entry
entry_id: M5-W31-OnsagerReciprocity
module: FormalChem/Thermodynamics/OnsagerReciprocity.lean
watched_files:
- Chemlib/Foundations/ChemicalSystemClass.lean
- Chemlib/Foundations/LinearTransportClass.lean
- Chemlib/Foundations/Premises.lean
- Chemlib/Foundations/QuantityBridge.lean
- Chemlib/Foundations/Stoichiometry.lean
- Chemlib/Foundations/UnitSystems.lean
- Chemlib/Foundations/Units.lean
- Chemlib/Meta/Attributes.lean
- Chemlib/Meta/Basic.lean
- Chemlib/Meta/DimEq.lean
- Chemlib/Meta/DomainSimpSets.lean
- Chemlib/Meta/MaxwellTactics.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/Meta/ThermoTactics.lean
- Chemlib/Thermodynamics/ClausiusInequality.lean
- Chemlib/Thermodynamics/EntropyProduction.lean
- Chemlib/Thermodynamics/EquationOfStateInterface.lean
- Chemlib/Thermodynamics/MaxwellRelations.lean
- Chemlib/Thermodynamics/PhaseClass.lean
- Chemlib/Thermodynamics/Units.lean
- FormalChem/Thermodynamics/OnsagerReciprocity.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 2744cdb3be51204ff4f75c55949cd2f047e157f0
review_date: '2026-12-29'
scope: independent dual-blind semantic re-audit after the Lean v4.36.0 -> v4.37.1 and chemlib v0.33.1 -> v0.34.1 dependency
  migration at 7a218e6e
derived_status: fresh
supersedes: SA-M5-W31-OnsagerReciprocity-v7
auditors:
  claude_sonnet_5_5: verified_with_caveats
  minimax_m4: verified_with_caveats
verdict: verified_with_caveats
caveats:
- Microscopic reciprocity assumes a finite-state time-homogeneous Markov generator at fixed field B with positive equilibrium
  weights invariant under state reversal, nonnegative off-diagonal rates, centered observables of definite parity, and extended
  detailed balance exchanging endpoints and negating B; reciprocity relates response at B to -B with parity factors rather
  than fixed-field symmetry when B != 0, and a driven 3-state cycle witnesses fixed-field violation when detailed balance
  fails.
- The macroscopic regression bridge assumes static covariance kB * L^{-1} and row-wise linear regression at each field; nonnegative
  entropy production follows from the Dirichlet form while allowing a nontrivial transport kernel, with no quantitative linear-response
  window specified.
provenance:
  generating_model_family: openai
  independent_of_author: true
  review_commit: 2744cdb3be51204ff4f75c55949cd2f047e157f0
notes: Post-migration re-audit at 2744cdb3 of migration commit 7a218e6e (Lean v4.36.0 -> v4.37.1, chemlib v0.33.1 -> v0.34.1).
  Owns 0 of the 72 changed statement fingerprints.
audited_declarations_count: 34
audited_declarations:
- FormalChem.Thermodynamics.OnsagerReciprocity.correlation_reversal
- FormalChem.Thermodynamics.OnsagerReciprocity.correlation_symmetric
- FormalChem.Thermodynamics.OnsagerReciprocity.entropy_differential
- FormalChem.Thermodynamics.OnsagerReciprocity.flux_drift
- FormalChem.Thermodynamics.OnsagerReciprocity.regression_of_force_law
- FormalChem.Thermodynamics.OnsagerReciprocity.reciprocal_relations
- FormalChem.Thermodynamics.OnsagerReciprocity.reciprocal_symmetric
- FormalChem.Thermodynamics.OnsagerReciprocity.production_upstream
- FormalChem.Thermodynamics.OnsagerReciprocity.production_symmetric_part
- FormalChem.Thermodynamics.OnsagerReciprocity.second_law_iff
- FormalChem.Thermodynamics.OnsagerReciprocity.cross_coupling_bounds
- FormalChem.Thermodynamics.OnsagerReciprocity.Coupled.covariance_explicit
- FormalChem.Thermodynamics.OnsagerReciprocity.Coupled.static_covariance
- FormalChem.Thermodynamics.OnsagerReciprocity.Coupled.covariance_matrix_exp
- FormalChem.Thermodynamics.OnsagerReciprocity.Coupled.covariance_evolution
- FormalChem.Thermodynamics.OnsagerReciprocity.Coupled.regression
- FormalChem.Thermodynamics.OnsagerReciprocity.Coupled.second_law
- FormalChem.Thermodynamics.OnsagerReciprocity.Coupled.coupled_reciprocity
- FormalChem.Thermodynamics.OnsagerReciprocity.Microscopic.correlation_hasDerivAt_zero
- FormalChem.Thermodynamics.OnsagerReciprocity.Microscopic.correlation_reversal
- FormalChem.Thermodynamics.OnsagerReciprocity.Microscopic.correlation_zero
- FormalChem.Thermodynamics.OnsagerReciprocity.Microscopic.dissipative_posSemidef
- FormalChem.Thermodynamics.OnsagerReciprocity.Microscopic.driven_cycle
- FormalChem.Thermodynamics.OnsagerReciprocity.Microscopic.entropy_production
- FormalChem.Thermodynamics.OnsagerReciprocity.Microscopic.iterated_correlation_reversal
- FormalChem.Thermodynamics.OnsagerReciprocity.Microscopic.production_dirichlet
- FormalChem.Thermodynamics.OnsagerReciprocity.Microscopic.reciprocity
- FormalChem.Thermodynamics.OnsagerReciprocity.Microscopic.reciprocity_matrix
- FormalChem.Thermodynamics.OnsagerReciprocity.Microscopic.response_of_regression
- FormalChem.Thermodynamics.OnsagerReciprocity.Microscopic.second_law
- FormalChem.Thermodynamics.OnsagerReciprocity.Microscopic.stationary
- FormalChem.Thermodynamics.OnsagerReciprocity.Microscopic.threeState_response
- FormalChem.Thermodynamics.OnsagerReciprocity.Microscopic.transport_of_regression
- FormalChem.Thermodynamics.OnsagerReciprocity.Microscopic.twoState_response
```

### `SA-M5-W31-OsmoticVirial-v6`

```yaml
record_id: SA-M5-W31-OsmoticVirial-v6
audit_kind: catalog_entry
entry_id: M5-W31-OsmoticVirial
module: FormalChem/Thermodynamics/OsmoticVirial.lean
watched_files:
- Chemlib/Bridges/StoichiometricSystemInterface.lean
- Chemlib/ChemicalEngineering/ConsecutiveReactions.lean
- Chemlib/ChemicalEngineering/ConversionSelectivity.lean
- Chemlib/Composition/OpenNetworks.lean
- Chemlib/Composition/PetriNet.lean
- Chemlib/Composition/StoichiometricMonoid.lean
- Chemlib/Dynamics/Flow.lean
- Chemlib/Dynamics/FlowClass.lean
- Chemlib/Foundations/ChemicalSystemClass.lean
- Chemlib/Foundations/DimensionalChemistry.lean
- Chemlib/Foundations/LinearTransportClass.lean
- Chemlib/Foundations/Premises.lean
- Chemlib/Foundations/QuantityBridge.lean
- Chemlib/Foundations/StoichiometricSystemClass.lean
- Chemlib/Foundations/Stoichiometry.lean
- Chemlib/Foundations/UnitSystems.lean
- Chemlib/Foundations/Units.lean
- Chemlib/Kinetics/MassAction.lean
- Chemlib/Kinetics/Network.lean
- Chemlib/Kinetics/ReactionNetworkClass.lean
- Chemlib/Kinetics/StoichiometryBridge.lean
- Chemlib/Meta/Attributes.lean
- Chemlib/Meta/Basic.lean
- Chemlib/Meta/DimEq.lean
- Chemlib/Meta/DomainSimpSets.lean
- Chemlib/Meta/MaxwellTactics.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/Meta/StoichTactics.lean
- Chemlib/Meta/ThermoTactics.lean
- Chemlib/Thermodynamics/ActivityCoefficients.lean
- Chemlib/Thermodynamics/ChemicalEquilibrium.lean
- Chemlib/Thermodynamics/ChemicalEquilibrium/Basic.lean
- Chemlib/Thermodynamics/ChemicalPotential.lean
- Chemlib/Thermodynamics/EquationOfStateClass.lean
- Chemlib/Thermodynamics/EquationOfStateInterface.lean
- Chemlib/Thermodynamics/GibbsDuhem.lean
- Chemlib/Thermodynamics/GibbsHelmholtz.lean
- Chemlib/Thermodynamics/IdealSolutionMixing.lean
- Chemlib/Thermodynamics/MaxwellRelations.lean
- Chemlib/Thermodynamics/OpenThermodynamics.lean
- Chemlib/Thermodynamics/PhaseClass.lean
- Chemlib/Thermodynamics/StoichiometryBridge.lean
- Chemlib/Thermodynamics/VanDerWaals.lean
- FormalChem/Thermodynamics/ColligativeProperties.lean
- FormalChem/Thermodynamics/OsmoticVirial.lean
- FormalChem/Thermodynamics/VirialExpansion.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 2744cdb3be51204ff4f75c55949cd2f047e157f0
review_date: '2026-12-29'
scope: independent dual-blind semantic re-audit after the Lean v4.36.0 -> v4.37.1 and chemlib v0.33.1 -> v0.34.1 dependency
  migration at 7a218e6e
derived_status: fresh
supersedes: SA-M5-W31-OsmoticVirial-v5
auditors:
  claude_sonnet_5_5: verified_with_caveats
  minimax_m4: verified_with_caveats
verdict: verified_with_caveats
caveats:
- Fixed solvent chemical potential with the McMillan-Mayer cluster expansion near the ideal limit.
- The two cluster remainders are controlled on the positive-activity side using a local C-squared extension of the grand pressure.
- Only the second osmotic virial coefficient is identified, with particle coefficients carrying volume units.
provenance:
  generating_model_family: openai
  independent_of_author: true
  review_commit: 2744cdb3be51204ff4f75c55949cd2f047e157f0
notes: Post-migration re-audit at 2744cdb3 of migration commit 7a218e6e (Lean v4.36.0 -> v4.37.1, chemlib v0.33.1 -> v0.34.1).
  Owns 0 of the 72 changed statement fingerprints.
audited_declarations_count: 18
audited_declarations:
- FormalChem.Thermodynamics.OsmoticVirial.activity_local_inverse
- FormalChem.Thermodynamics.OsmoticVirial.activity_inversion
- FormalChem.Thermodynamics.OsmoticVirial.cluster_to_virial
- FormalChem.Thermodynamics.OsmoticVirial.reduced_expansion
- FormalChem.Thermodynamics.OsmoticVirial.pressure_zero
- FormalChem.Thermodynamics.OsmoticVirial.molar_pressure_slope
- FormalChem.Thermodynamics.OsmoticVirial.vanTHoff_limit
- FormalChem.Thermodynamics.OsmoticVirial.mcmillan_mayer
- FormalChem.Thermodynamics.OsmoticVirial.molar_reduced_expansion
- FormalChem.Thermodynamics.OsmoticVirial.mayer_slope
- FormalChem.Thermodynamics.OsmoticVirial.repulsive_sign
- FormalChem.Thermodynamics.OsmoticVirial.attractive_sign
- FormalChem.Thermodynamics.OsmoticVirial.pressure_deviation
- FormalChem.Thermodynamics.OsmoticVirial.hardSphere_coefficient
- FormalChem.Thermodynamics.OsmoticVirial.squareWell_coefficient
- FormalChem.Thermodynamics.OsmoticVirial.squareWell_theta
- FormalChem.Thermodynamics.OsmoticVirial.reduced_eq_compressibility
- FormalChem.Thermodynamics.OsmoticVirial.hardSphere_molar_slope
```

### `SA-M5-W31-RamanDepolarization-v6`

```yaml
record_id: SA-M5-W31-RamanDepolarization-v6
audit_kind: catalog_entry
entry_id: M5-W31-RamanDepolarization
module: FormalChem/SpectroscopyAndPhotochemistry/RamanDepolarization.lean
watched_files:
- Chemlib/Bridges/StoichiometricSystemInterface.lean
- Chemlib/ChemicalEngineering/ConsecutiveReactions.lean
- Chemlib/ChemicalEngineering/ConversionSelectivity.lean
- Chemlib/Composition/OpenNetworks.lean
- Chemlib/Composition/PetriNet.lean
- Chemlib/Composition/StoichiometricMonoid.lean
- Chemlib/ComputationalChemistry/Equivariance.lean
- Chemlib/Dynamics/Flow.lean
- Chemlib/Dynamics/FlowClass.lean
- Chemlib/Foundations/ChemicalSystemClass.lean
- Chemlib/Foundations/DimensionalChemistry.lean
- Chemlib/Foundations/LinearTransportClass.lean
- Chemlib/Foundations/Premises.lean
- Chemlib/Foundations/QuantityBridge.lean
- Chemlib/Foundations/StoichiometricSystemClass.lean
- Chemlib/Foundations/Stoichiometry.lean
- Chemlib/Foundations/UnitSystems.lean
- Chemlib/Foundations/Units.lean
- Chemlib/Kinetics/MassAction.lean
- Chemlib/Kinetics/Network.lean
- Chemlib/Kinetics/ReactionNetworkClass.lean
- Chemlib/Kinetics/StoichiometryBridge.lean
- Chemlib/Meta/Attributes.lean
- Chemlib/Meta/Basic.lean
- Chemlib/Meta/DimEq.lean
- Chemlib/Meta/DomainSimpSets.lean
- Chemlib/Meta/MaxwellTactics.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/Meta/StoichTactics.lean
- Chemlib/Meta/ThermoTactics.lean
- Chemlib/QuantumChemistry/HydrogenSpectrum.lean
- Chemlib/QuantumChemistry/KramersDegeneracy.lean
- Chemlib/QuantumChemistry/LaguerrePoly.lean
- Chemlib/QuantumChemistry/Operators/BoundedEvolution.lean
- Chemlib/QuantumChemistry/Operators/HamiltonianClass.lean
- Chemlib/QuantumChemistry/Operators/HamiltonianModels.lean
- Chemlib/QuantumChemistry/Operators/Rayleigh.lean
- Chemlib/QuantumChemistry/Operators/SpectralBridge.lean
- Chemlib/QuantumChemistry/Operators/Symmetric.lean
- Chemlib/QuantumChemistry/Operators/Unbounded.lean
- Chemlib/QuantumChemistry/SpinHalf.lean
- Chemlib/QuantumChemistry/VariationalPrinciple.lean
- Chemlib/SpectroscopyAndPhotochemistry/DimensionalSpectroscopy.lean
- Chemlib/SpectroscopyAndPhotochemistry/EinsteinCoefficients.lean
- Chemlib/SpectroscopyAndPhotochemistry/FluorescenceAnisotropy.lean
- Chemlib/SpectroscopyAndPhotochemistry/KoopmansIonization.lean
- Chemlib/SpectroscopyAndPhotochemistry/TermSymbols.lean
- Chemlib/SpectroscopyAndPhotochemistry/VibrationalNormalModes.lean
- Chemlib/StatisticalMechanics/BoltzmannGibbs.lean
- Chemlib/StatisticalMechanics/CanonicalInterface.lean
- Chemlib/StatisticalMechanics/CanonicalSystem.lean
- Chemlib/StatisticalMechanics/Ensemble.lean
- Chemlib/StatisticalMechanics/FinsetEnsemble.lean
- Chemlib/StatisticalMechanics/HarmonicOscillatorEnsemble.lean
- Chemlib/StatisticalMechanics/MicrocanonicalEnsemble.lean
- Chemlib/Structure/AutomorphismActions.lean
- Chemlib/Structure/BurnsideOrbits.lean
- Chemlib/Structure/ChemicalGraph.lean
- Chemlib/Structure/DegreeSequences.lean
- Chemlib/Structure/Molecular.lean
- Chemlib/Structure/MolecularGraph.lean
- Chemlib/Structure/PointGroupOperations.lean
- Chemlib/Structure/PointGroupRepresentation.lean
- Chemlib/Structure/StructureClass.lean
- Chemlib/Structure/TetrahedralChirality.lean
- Chemlib/Thermodynamics/ChemicalEquilibrium.lean
- Chemlib/Thermodynamics/ChemicalEquilibrium/Basic.lean
- Chemlib/Thermodynamics/ChemicalPotential.lean
- Chemlib/Thermodynamics/EquationOfStateClass.lean
- Chemlib/Thermodynamics/EquationOfStateInterface.lean
- Chemlib/Thermodynamics/GibbsHelmholtz.lean
- Chemlib/Thermodynamics/MaxwellRelations.lean
- Chemlib/Thermodynamics/OpenThermodynamics.lean
- Chemlib/Thermodynamics/PhaseClass.lean
- Chemlib/Thermodynamics/StoichiometryBridge.lean
- Chemlib/Thermodynamics/VanDerWaals.lean
- FormalChem/SpectroscopyAndPhotochemistry/RamanDepolarization.lean
- FormalChem/SpectroscopyAndPhotochemistry/RamanScattering.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 2744cdb3be51204ff4f75c55949cd2f047e157f0
review_date: '2026-12-29'
scope: independent dual-blind semantic re-audit after the Lean v4.36.0 -> v4.37.1 and chemlib v0.33.1 -> v0.34.1 dependency
  migration at 7a218e6e
derived_status: fresh
supersedes: SA-M5-W31-RamanDepolarization-v5
auditors:
  claude_sonnet_5_5: verified_faithful
  minimax_m4: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  generating_model_family: openai
  independent_of_author: true
  review_commit: 2744cdb3be51204ff4f75c55949cd2f047e157f0
notes: 'Post-migration re-audit at 2744cdb3 of migration commit 7a218e6e (Lean v4.36.0 -> v4.37.1, chemlib v0.33.1 -> v0.34.1).
  Owns 0 of the 72 changed statement fingerprints. Changed local file(s): FormalChem/SpectroscopyAndPhotochemistry/RamanDepolarization.lean,
  FormalChem/SpectroscopyAndPhotochemistry/RamanScattering.lean. Module(s) touched by the migration commit with proof-only
  edits; statement kernel fingerprints unchanged.'
audited_declarations_count: 35
audited_declarations:
- FormalChem.SpectroscopyAndPhotochemistry.RamanDepolarization.placzek_tensor
- FormalChem.SpectroscopyAndPhotochemistry.RamanDepolarization.component_active_iff
- FormalChem.SpectroscopyAndPhotochemistry.RamanDepolarization.mean_rotate
- FormalChem.SpectroscopyAndPhotochemistry.RamanDepolarization.anisotropy_nonneg
- FormalChem.SpectroscopyAndPhotochemistry.RamanDepolarization.anisotropy_centered_trace
- FormalChem.SpectroscopyAndPhotochemistry.RamanDepolarization.anisotropy_rotate
- FormalChem.SpectroscopyAndPhotochemistry.RamanDepolarization.anisotropy_zero_iff_isotropic
- FormalChem.SpectroscopyAndPhotochemistry.RamanDepolarization.skewAnisotropy_nonneg
- FormalChem.SpectroscopyAndPhotochemistry.RamanDepolarization.reflection_average
- FormalChem.SpectroscopyAndPhotochemistry.RamanDepolarization.isotropic_fourth_moments
- FormalChem.SpectroscopyAndPhotochemistry.RamanDepolarization.parallel_invariants
- FormalChem.SpectroscopyAndPhotochemistry.RamanDepolarization.perpendicular_invariants
- FormalChem.SpectroscopyAndPhotochemistry.RamanDepolarization.asymmetric_ratio
- FormalChem.SpectroscopyAndPhotochemistry.RamanDepolarization.linear_ratio_formula
- FormalChem.SpectroscopyAndPhotochemistry.RamanDepolarization.natural_ratio_formula
- FormalChem.SpectroscopyAndPhotochemistry.RamanDepolarization.active_iff_nonzero
- FormalChem.SpectroscopyAndPhotochemistry.RamanDepolarization.active_iff_component_transition
- FormalChem.SpectroscopyAndPhotochemistry.RamanDepolarization.linear_bounds
- FormalChem.SpectroscopyAndPhotochemistry.RamanDepolarization.linear_zero_iff
- FormalChem.SpectroscopyAndPhotochemistry.RamanDepolarization.linear_depolarized_iff
- FormalChem.SpectroscopyAndPhotochemistry.RamanDepolarization.linear_polarized_iff
- FormalChem.SpectroscopyAndPhotochemistry.RamanDepolarization.natural_bounds
- FormalChem.SpectroscopyAndPhotochemistry.RamanDepolarization.natural_linear_conversion
- FormalChem.SpectroscopyAndPhotochemistry.RamanDepolarization.asymmetric_classification
- FormalChem.SpectroscopyAndPhotochemistry.RamanDepolarization.inverse_requires_skew
- FormalChem.SpectroscopyAndPhotochemistry.RamanDepolarization.traceless_skew_inverse
- FormalChem.SpectroscopyAndPhotochemistry.RamanDepolarization.zero_orbit_sum_mean
- FormalChem.SpectroscopyAndPhotochemistry.RamanDepolarization.character_depolarized
- FormalChem.SpectroscopyAndPhotochemistry.RamanDepolarization.polarized_character_trivial
- FormalChem.SpectroscopyAndPhotochemistry.RamanDepolarization.polarized_totallySymmetric
- FormalChem.SpectroscopyAndPhotochemistry.RamanDepolarization.polarized_band_count
- FormalChem.SpectroscopyAndPhotochemistry.RamanDepolarization.ccl4_breathing
- FormalChem.SpectroscopyAndPhotochemistry.RamanDepolarization.ccl4_traceless_components
- FormalChem.SpectroscopyAndPhotochemistry.RamanDepolarization.diagonal_fixed
- FormalChem.SpectroscopyAndPhotochemistry.RamanDepolarization.water_a1_witnesses
```

### `SA-M5-W31-SabatierOptimum-v9`

```yaml
record_id: SA-M5-W31-SabatierOptimum-v9
audit_kind: catalog_entry
entry_id: M5-W31-SabatierOptimum
module: FormalChem/SurfaceAndCatalysis/SabatierOptimum.lean
watched_files:
- Chemlib/Biochemistry/HaldaneRelationReversibleKinetics.lean
- Chemlib/Bridges/StoichiometricSystemInterface.lean
- Chemlib/ChemicalEngineering/ConsecutiveReactions.lean
- Chemlib/ChemicalEngineering/ConversionSelectivity.lean
- Chemlib/Composition/OpenNetworks.lean
- Chemlib/Composition/PetriNet.lean
- Chemlib/Composition/StoichiometricMonoid.lean
- Chemlib/Dynamics/DetailedBalance.lean
- Chemlib/Dynamics/Flow.lean
- Chemlib/Dynamics/FlowClass.lean
- Chemlib/Dynamics/LinearSystems.lean
- Chemlib/Dynamics/LogisticGrowth.lean
- Chemlib/Dynamics/ScalarFlows.lean
- Chemlib/Electrochemistry/ButlerVolmer.lean
- Chemlib/Electrochemistry/ElectrochemicalPotential.lean
- Chemlib/Electrochemistry/InterfaceKinetics.lean
- Chemlib/Electrochemistry/Marcus.lean
- Chemlib/Electrochemistry/NernstEquation.lean
- Chemlib/Foundations/ChemicalSystemClass.lean
- Chemlib/Foundations/ChemicalSystemModels.lean
- Chemlib/Foundations/DimensionalChemistry.lean
- Chemlib/Foundations/DirectedMatrixTree.lean
- Chemlib/Foundations/LinearTransportClass.lean
- Chemlib/Foundations/MatrixTree.lean
- Chemlib/Foundations/PerronFrobenius.lean
- Chemlib/Foundations/Premises.lean
- Chemlib/Foundations/QuantityBridge.lean
- Chemlib/Foundations/StoichiometricSystemClass.lean
- Chemlib/Foundations/Stoichiometry.lean
- Chemlib/Foundations/UnitSystems.lean
- Chemlib/Foundations/Units.lean
- Chemlib/Kinetics/ActivatedRateClass.lean
- Chemlib/Kinetics/ActivatedRateInterface.lean
- Chemlib/Kinetics/ArrheniusLaw.lean
- Chemlib/Kinetics/CollisionTheory.lean
- Chemlib/Kinetics/DetailedBalance.lean
- Chemlib/Kinetics/EquilibriumFromKinetics.lean
- Chemlib/Kinetics/FirstOrderRateLaws.lean
- Chemlib/Kinetics/MassAction.lean
- Chemlib/Kinetics/Network.lean
- Chemlib/Kinetics/ReactionNetworkClass.lean
- Chemlib/Kinetics/ReversibleClass.lean
- Chemlib/Kinetics/ReversibleFirstOrder.lean
- Chemlib/Kinetics/ReversibleInterface.lean
- Chemlib/Kinetics/StoichiometryBridge.lean
- Chemlib/Kinetics/TransitionStateTheory.lean
- Chemlib/Meta/Attributes.lean
- Chemlib/Meta/Basic.lean
- Chemlib/Meta/DimEq.lean
- Chemlib/Meta/DomainSimpSets.lean
- Chemlib/Meta/MaxwellTactics.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/Meta/StoichTactics.lean
- Chemlib/Meta/ThermoTactics.lean
- Chemlib/Meta/UnitConvertTactics.lean
- Chemlib/QuantumChemistry/Operators/BoundedEvolution.lean
- Chemlib/QuantumChemistry/Operators/HamiltonianClass.lean
- Chemlib/QuantumChemistry/Operators/Rayleigh.lean
- Chemlib/QuantumChemistry/Operators/Symmetric.lean
- Chemlib/QuantumChemistry/Operators/Unbounded.lean
- Chemlib/QuantumChemistry/VariationalPrinciple.lean
- Chemlib/StatisticalMechanics/BoltzmannGibbs.lean
- Chemlib/StatisticalMechanics/CanonicalInterface.lean
- Chemlib/StatisticalMechanics/Equipartition.lean
- Chemlib/StatisticalMechanics/HarmonicOscillatorEnsemble.lean
- Chemlib/SurfaceAndCatalysis/ArrheniusLaw.lean
- Chemlib/SurfaceAndCatalysis/CatalyticCycle.lean
- Chemlib/SurfaceAndCatalysis/CompetitiveLangmuir.lean
- Chemlib/SurfaceAndCatalysis/EyringTST.lean
- Chemlib/SurfaceAndCatalysis/IsothermClass.lean
- Chemlib/SurfaceAndCatalysis/IsothermInterface.lean
- Chemlib/SurfaceAndCatalysis/LangmuirIsotherm.lean
- Chemlib/SurfaceAndCatalysis/TemkinIsotherm.lean
- Chemlib/SurfaceAndCatalysis/ThermalDesorption.lean
- Chemlib/Thermodynamics/ActivityCoefficients.lean
- Chemlib/Thermodynamics/CaratheodoryIntegrability.lean
- Chemlib/Thermodynamics/CaratheodoryIntegrability/Basic.lean
- Chemlib/Thermodynamics/ChemicalEquilibrium.lean
- Chemlib/Thermodynamics/ChemicalEquilibrium/Basic.lean
- Chemlib/Thermodynamics/ChemicalPotential.lean
- Chemlib/Thermodynamics/ClapeyronEquation.lean
- Chemlib/Thermodynamics/ClausiusInequality.lean
- Chemlib/Thermodynamics/DeDonderAffinity.lean
- Chemlib/Thermodynamics/EntropyProduction.lean
- Chemlib/Thermodynamics/EquationOfStateClass.lean
- Chemlib/Thermodynamics/EquationOfStateInterface.lean
- Chemlib/Thermodynamics/ExcessGibbsPhaseEq.lean
- Chemlib/Thermodynamics/FirstLawCycle.lean
- Chemlib/Thermodynamics/GibbsConvexHull.lean
- Chemlib/Thermodynamics/GibbsDuhem.lean
- Chemlib/Thermodynamics/GibbsHelmholtz.lean
- Chemlib/Thermodynamics/GibbsPhaseRule.lean
- Chemlib/Thermodynamics/HeatCapacityRelations.lean
- Chemlib/Thermodynamics/IdealSolutionMixing.lean
- Chemlib/Thermodynamics/LeChatelierBraun.lean
- Chemlib/Thermodynamics/LegendreStability.lean
- Chemlib/Thermodynamics/LeverRule.lean
- Chemlib/Thermodynamics/LiebYngvason.lean
- Chemlib/Thermodynamics/MaxwellRelations.lean
- Chemlib/Thermodynamics/NonidealOpenThermodynamics.lean
- Chemlib/Thermodynamics/NonidealSolution.lean
- Chemlib/Thermodynamics/OpenThermodynamics.lean
- Chemlib/Thermodynamics/PhaseClass.lean
- Chemlib/Thermodynamics/PhaseCoexistence.lean
- Chemlib/Thermodynamics/StoichiometryBridge.lean
- Chemlib/Thermodynamics/Thermochemistry.lean
- Chemlib/Thermodynamics/ThermodynamicManifold.lean
- Chemlib/Thermodynamics/ThirdLawNernst.lean
- Chemlib/Thermodynamics/Units.lean
- Chemlib/Thermodynamics/VanDerWaals.lean
- Chemlib/Thermodynamics/VanDerWaalsCounterexample.lean
- Chemlib/Thermodynamics/VanTHoffEquation.lean
- FormalChem/SurfaceAndCatalysis/AdsorptionVanHoff.lean
- FormalChem/SurfaceAndCatalysis/BellEvansPolanyi.lean
- FormalChem/SurfaceAndCatalysis/DissociativeAdsorption.lean
- FormalChem/SurfaceAndCatalysis/PolanyiWigner.lean
- FormalChem/SurfaceAndCatalysis/SabatierOptimum.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 2744cdb3be51204ff4f75c55949cd2f047e157f0
review_date: '2026-12-29'
scope: independent dual-blind semantic re-audit after the Lean v4.36.0 -> v4.37.1 and chemlib v0.33.1 -> v0.34.1 dependency
  migration at 7a218e6e
derived_status: fresh
supersedes: SA-M5-W31-SabatierOptimum-v8
auditors:
  claude_sonnet_5_5: verified_with_caveats
  minimax_m4: verified_with_caveats
verdict: verified_with_caveats
caveats:
- Two-step irreversible cycle at unit site loading with affine BEP barriers extrapolated over the full real descriptor axis
  for tail limits, excluding coverage interactions and reverse flux; symmetric formulas assume equal slopes and prefactors.
provenance:
  generating_model_family: openai
  independent_of_author: true
  review_commit: 2744cdb3be51204ff4f75c55949cd2f047e157f0
notes: Post-migration re-audit at 2744cdb3 of migration commit 7a218e6e (Lean v4.36.0 -> v4.37.1, chemlib v0.33.1 -> v0.34.1).
  Owns 0 of the 72 changed statement fingerprints.
audited_declarations_count: 22
audited_declarations:
- FormalChem.SurfaceAndCatalysis.SabatierOptimum.tof_eq_series
- FormalChem.SurfaceAndCatalysis.SabatierOptimum.tof_eq_inv_wait
- FormalChem.SurfaceAndCatalysis.SabatierOptimum.balance_iff_optimum
- FormalChem.SurfaceAndCatalysis.SabatierOptimum.rate_ratio_iff_optimum
- FormalChem.SurfaceAndCatalysis.SabatierOptimum.inverse_tof_strictConvex
- FormalChem.SurfaceAndCatalysis.SabatierOptimum.stationary_iff_balance
- FormalChem.SurfaceAndCatalysis.SabatierOptimum.volcano_strictMono
- FormalChem.SurfaceAndCatalysis.SabatierOptimum.volcano_strictAnti
- FormalChem.SurfaceAndCatalysis.SabatierOptimum.strict_global_maximum
- FormalChem.SurfaceAndCatalysis.SabatierOptimum.global_maximum_iff
- FormalChem.SurfaceAndCatalysis.SabatierOptimum.tof_tendsto_zero
- FormalChem.SurfaceAndCatalysis.SabatierOptimum.tof_lt_min
- FormalChem.SurfaceAndCatalysis.SabatierOptimum.tof_geometric_bound
- FormalChem.SurfaceAndCatalysis.SabatierOptimum.optimal_tof
- FormalChem.SurfaceAndCatalysis.SabatierOptimum.symmetric_optimum
- FormalChem.SurfaceAndCatalysis.SabatierOptimum.symmetric_optimum_zero_reference
- FormalChem.SurfaceAndCatalysis.SabatierOptimum.symmetric_barrier_matching
- FormalChem.SurfaceAndCatalysis.SabatierOptimum.symmetric_peak
- FormalChem.SurfaceAndCatalysis.SabatierOptimum.optimal_enthalpy_at_temperature
- FormalChem.SurfaceAndCatalysis.SabatierOptimum.symmetric_temperature_shift
- FormalChem.SurfaceAndCatalysis.SabatierOptimum.optimal_enthalpy_temperature_deriv
- FormalChem.SurfaceAndCatalysis.SabatierOptimum.concrete_volcano
```

### `SA-M5-W31-ZeemanEffect-v7`

```yaml
record_id: SA-M5-W31-ZeemanEffect-v7
audit_kind: catalog_entry
entry_id: M5-W31-ZeemanEffect
module: FormalChem/SpectroscopyAndPhotochemistry/ZeemanEffect.lean
watched_files:
- Chemlib/Bridges/StoichiometricSystemInterface.lean
- Chemlib/ChemicalEngineering/ConsecutiveReactions.lean
- Chemlib/ChemicalEngineering/ConversionSelectivity.lean
- Chemlib/Composition/OpenNetworks.lean
- Chemlib/Composition/PetriNet.lean
- Chemlib/Composition/StoichiometricMonoid.lean
- Chemlib/Dynamics/Flow.lean
- Chemlib/Dynamics/FlowClass.lean
- Chemlib/Foundations/ChemicalSystemClass.lean
- Chemlib/Foundations/DimensionalChemistry.lean
- Chemlib/Foundations/LinearTransportClass.lean
- Chemlib/Foundations/Premises.lean
- Chemlib/Foundations/QuantityBridge.lean
- Chemlib/Foundations/StoichiometricSystemClass.lean
- Chemlib/Foundations/Stoichiometry.lean
- Chemlib/Foundations/UnitSystems.lean
- Chemlib/Foundations/Units.lean
- Chemlib/Kinetics/MassAction.lean
- Chemlib/Kinetics/Network.lean
- Chemlib/Kinetics/ReactionNetworkClass.lean
- Chemlib/Kinetics/StoichiometryBridge.lean
- Chemlib/Meta/Attributes.lean
- Chemlib/Meta/Basic.lean
- Chemlib/Meta/DimEq.lean
- Chemlib/Meta/DomainSimpSets.lean
- Chemlib/Meta/MaxwellTactics.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/Meta/StoichTactics.lean
- Chemlib/Meta/ThermoTactics.lean
- Chemlib/QuantumChemistry/KramersDegeneracy.lean
- Chemlib/QuantumChemistry/Operators/BoundedEvolution.lean
- Chemlib/QuantumChemistry/Operators/HamiltonianClass.lean
- Chemlib/QuantumChemistry/Operators/HamiltonianModels.lean
- Chemlib/QuantumChemistry/Operators/Rayleigh.lean
- Chemlib/QuantumChemistry/Operators/SpectralBridge.lean
- Chemlib/QuantumChemistry/Operators/Symmetric.lean
- Chemlib/QuantumChemistry/Operators/Unbounded.lean
- Chemlib/QuantumChemistry/SpinHalf.lean
- Chemlib/QuantumChemistry/VariationalPrinciple.lean
- Chemlib/SpectroscopyAndPhotochemistry/DimensionalSpectroscopy.lean
- Chemlib/SpectroscopyAndPhotochemistry/KoopmansIonization.lean
- Chemlib/SpectroscopyAndPhotochemistry/TermSymbols.lean
- Chemlib/StatisticalMechanics/BoltzmannGibbs.lean
- Chemlib/StatisticalMechanics/CanonicalInterface.lean
- Chemlib/StatisticalMechanics/CanonicalSystem.lean
- Chemlib/StatisticalMechanics/Ensemble.lean
- Chemlib/StatisticalMechanics/FinsetEnsemble.lean
- Chemlib/StatisticalMechanics/HarmonicOscillatorEnsemble.lean
- Chemlib/StatisticalMechanics/MicrocanonicalEnsemble.lean
- Chemlib/Thermodynamics/ChemicalEquilibrium.lean
- Chemlib/Thermodynamics/ChemicalEquilibrium/Basic.lean
- Chemlib/Thermodynamics/ChemicalPotential.lean
- Chemlib/Thermodynamics/EquationOfStateClass.lean
- Chemlib/Thermodynamics/EquationOfStateInterface.lean
- Chemlib/Thermodynamics/GibbsHelmholtz.lean
- Chemlib/Thermodynamics/MaxwellRelations.lean
- Chemlib/Thermodynamics/OpenThermodynamics.lean
- Chemlib/Thermodynamics/PhaseClass.lean
- Chemlib/Thermodynamics/StoichiometryBridge.lean
- Chemlib/Thermodynamics/VanDerWaals.lean
- FormalChem/SpectroscopyAndPhotochemistry/ZeemanEffect.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 2744cdb3be51204ff4f75c55949cd2f047e157f0
review_date: '2026-12-29'
scope: independent dual-blind semantic re-audit after the Lean v4.36.0 -> v4.37.1 and chemlib v0.33.1 -> v0.34.1 dependency
  migration at 7a218e6e
derived_status: fresh
supersedes: SA-M5-W31-ZeemanEffect-v6
auditors:
  claude_sonnet_5_5: verified_with_caveats
  minimax_m4: verified_with_caveats
verdict: verified_with_caveats
caveats:
- Weak-field LS coupling assuming a joint J, L and S Casimir eigenstate; the Lande projection follows from abstract angular-momentum
  commutation relations without constructing the Hilbert space.
- Angular momenta are in units of hbar, nuclear Zeeman terms are omitted, and line sets encode magnetic selection rules without
  intensities.
provenance:
  generating_model_family: openai
  independent_of_author: true
  review_commit: 2744cdb3be51204ff4f75c55949cd2f047e157f0
notes: Post-migration re-audit at 2744cdb3 of migration commit 7a218e6e (Lean v4.36.0 -> v4.37.1, chemlib v0.33.1 -> v0.34.1).
  Owns 0 of the 72 changed statement fingerprints.
audited_declarations_count: 26
audited_declarations:
- FormalChem.SpectroscopyAndPhotochemistry.ZeemanEffect.projection_eigenstate
- FormalChem.SpectroscopyAndPhotochemistry.ZeemanEffect.moment_projection
- FormalChem.SpectroscopyAndPhotochemistry.ZeemanEffect.lande_formula
- FormalChem.SpectroscopyAndPhotochemistry.ZeemanEffect.singlet_twoJ
- FormalChem.SpectroscopyAndPhotochemistry.ZeemanEffect.lande_pure_orbital
- FormalChem.SpectroscopyAndPhotochemistry.ZeemanEffect.lande_pure_spin
- FormalChem.SpectroscopyAndPhotochemistry.ZeemanEffect.lande_equal_orbital_spin
- FormalChem.SpectroscopyAndPhotochemistry.ZeemanEffect.sodium_term_factors
- FormalChem.SpectroscopyAndPhotochemistry.ZeemanEffect.singlet_p_d_factors
- FormalChem.SpectroscopyAndPhotochemistry.ZeemanEffect.mem_magneticTwoM
- FormalChem.SpectroscopyAndPhotochemistry.ZeemanEffect.magneticSublevel_count
- FormalChem.SpectroscopyAndPhotochemistry.ZeemanEffect.adjacent_spacing
- FormalChem.SpectroscopyAndPhotochemistry.ZeemanEffect.field_scaling
- FormalChem.SpectroscopyAndPhotochemistry.ZeemanEffect.distinct_energy_count
- FormalChem.SpectroscopyAndPhotochemistry.ZeemanEffect.endpoint_span
- FormalChem.SpectroscopyAndPhotochemistry.ZeemanEffect.zero_center_shift
- FormalChem.SpectroscopyAndPhotochemistry.ZeemanEffect.weak_field_splitting
- FormalChem.SpectroscopyAndPhotochemistry.ZeemanEffect.transition_frequency
- FormalChem.SpectroscopyAndPhotochemistry.ZeemanEffect.frequency_count
- FormalChem.SpectroscopyAndPhotochemistry.ZeemanEffect.equal_factor_shifts
- FormalChem.SpectroscopyAndPhotochemistry.ZeemanEffect.normal_triplet
- FormalChem.SpectroscopyAndPhotochemistry.ZeemanEffect.singlet_triplet
- FormalChem.SpectroscopyAndPhotochemistry.ZeemanEffect.sodium_D1_shifts
- FormalChem.SpectroscopyAndPhotochemistry.ZeemanEffect.sodium_D2_shifts
- FormalChem.SpectroscopyAndPhotochemistry.ZeemanEffect.sodium_D1_frequencies
- FormalChem.SpectroscopyAndPhotochemistry.ZeemanEffect.sodium_D2_frequencies
```

### `SA-M5-W32-ColourRefinement-v5`

```yaml
record_id: SA-M5-W32-ColourRefinement-v5
audit_kind: catalog_entry
entry_id: M5-W32-ColourRefinement
module: FormalChem/Structure/ColourRefinement.lean
watched_files:
- Chemlib/Foundations/DimensionalChemistry.lean
- Chemlib/Foundations/Premises.lean
- Chemlib/Foundations/QuantityBridge.lean
- Chemlib/Foundations/UnitSystems.lean
- Chemlib/Foundations/Units.lean
- Chemlib/Meta/Attributes.lean
- Chemlib/Meta/Basic.lean
- Chemlib/Meta/DimEq.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/Structure/DegreeSequences.lean
- Chemlib/Structure/MolecularGraph.lean
- Chemlib/Structure/StructureClass.lean
- FormalChem/Structure/CanonicalLabelling.lean
- FormalChem/Structure/ColourRefinement.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 2744cdb3be51204ff4f75c55949cd2f047e157f0
review_date: '2026-12-29'
scope: independent dual-blind semantic re-audit after the Lean v4.36.0 -> v4.37.1 and chemlib v0.33.1 -> v0.34.1 dependency
  migration at 7a218e6e
derived_status: fresh
supersedes: SA-M5-W32-ColourRefinement-v4
auditors:
  claude_sonnet_5_5: verified_faithful
  minimax_m4: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  generating_model_family: openai
  independent_of_author: true
  review_commit: 2744cdb3be51204ff4f75c55949cd2f047e157f0
notes: Post-migration re-audit at 2744cdb3 of migration commit 7a218e6e (Lean v4.36.0 -> v4.37.1, chemlib v0.33.1 -> v0.34.1).
  Owns 0 of the 72 changed statement fingerprints.
audited_declarations_count: 15
audited_declarations:
- FormalChem.Structure.ColourRefinement.refinement_projects
- FormalChem.Structure.ColourRefinement.classes_increase_iff
- FormalChem.Structure.ColourRefinement.stable_by_order_sub_one
- FormalChem.Structure.ColourRefinement.stable_equitable
- FormalChem.Structure.ColourRefinement.stable_neighbour_counts
- FormalChem.Structure.ColourRefinement.colours_iso
- FormalChem.Structure.ColourRefinement.histogram_iso
- FormalChem.Structure.ColourRefinement.stableHistogram_iso
- FormalChem.Structure.ColourRefinement.trees_iso_of_stableHistogram_eq
- FormalChem.Structure.ColourRefinement.cycleSix_regular
- FormalChem.Structure.ColourRefinement.twoTriangles_regular
- FormalChem.Structure.ColourRefinement.cycleSix_twoTriangles_colours
- FormalChem.Structure.ColourRefinement.cycleSix_twoTriangles_stable_zero
- FormalChem.Structure.ColourRefinement.cycleSix_twoTriangles_histogram
- FormalChem.Structure.ColourRefinement.cycleSix_twoTriangles_not_iso
```

### `SA-M5-W32-DegreeBoundedTrees-v8`

```yaml
record_id: SA-M5-W32-DegreeBoundedTrees-v8
audit_kind: catalog_entry
entry_id: M5-W32-DegreeBoundedTrees
module: FormalChem/Structure/DegreeBoundedTrees.lean
watched_files:
- Chemlib/Foundations/DimensionalChemistry.lean
- Chemlib/Foundations/Premises.lean
- Chemlib/Foundations/QuantityBridge.lean
- Chemlib/Foundations/UnitSystems.lean
- Chemlib/Foundations/Units.lean
- Chemlib/Meta/Attributes.lean
- Chemlib/Meta/Basic.lean
- Chemlib/Meta/DimEq.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/Structure/BurnsideOrbits.lean
- Chemlib/Structure/PolyaEnumeration.lean
- Chemlib/Structure/StructureClass.lean
- FormalChem/Structure/AlkaneIsomers.lean
- FormalChem/Structure/DegreeBoundedTrees.lean
- FormalChem/Structure/DegreeBoundedTrees/Inventories.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 2744cdb3be51204ff4f75c55949cd2f047e157f0
review_date: '2026-12-29'
scope: independent dual-blind semantic re-audit after the Lean v4.36.0 -> v4.37.1 and chemlib v0.33.1 -> v0.34.1 dependency
  migration at 7a218e6e
derived_status: fresh
supersedes: SA-M5-W32-DegreeBoundedTrees-v7
auditors:
  claude_sonnet_5_5: verified_faithful
  minimax_m4: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  generating_model_family: openai
  independent_of_author: true
  review_commit: 2744cdb3be51204ff4f75c55949cd2f047e157f0
notes: 'Post-migration re-audit at 2744cdb3 of migration commit 7a218e6e (Lean v4.36.0 -> v4.37.1, chemlib v0.33.1 -> v0.34.1).
  Owns 0 of the 72 changed statement fingerprints. Changed local file(s): FormalChem/Structure/AlkaneIsomers.lean, FormalChem/Structure/DegreeBoundedTrees.lean,
  FormalChem/Structure/DegreeBoundedTrees/Inventories.lean. Module(s) touched by the migration commit with proof-only edits;
  statement kernel fingerprints unchanged.'
audited_declarations_count: 15
audited_declarations:
- FormalChem.Structure.DegreeBoundedTrees.planted_cycle_index
- FormalChem.Structure.DegreeBoundedTrees.vertex_cycle_index
- FormalChem.Structure.DegreeBoundedTrees.otter_dissymmetry
- FormalChem.Structure.DegreeBoundedTrees.butane_dissymmetry
- FormalChem.Structure.DegreeBoundedTrees.free_card_centered
- FormalChem.Structure.DegreeBoundedTrees.otter_count
- FormalChem.Structure.DegreeBoundedTrees.planted_supermultiplicative
- FormalChem.Structure.DegreeBoundedTrees.planted_growth
- FormalChem.Structure.DegreeBoundedTrees.otter_growth
- FormalChem.Structure.DegreeBoundedTrees.finite_tree_iso_class
- FormalChem.Structure.DegreeBoundedTrees.planted_coeff
- FormalChem.Structure.DegreeBoundedTrees.free_coeff
- FormalChem.Structure.DegreeBoundedTrees.planted_first_ten
- FormalChem.Structure.DegreeBoundedTrees.free_first_ten
- FormalChem.Structure.DegreeBoundedTrees.planted_exponential_bound
```

### `SA-M5-W32-MeanFieldLimit-v9`

```yaml
record_id: SA-M5-W32-MeanFieldLimit-v9
audit_kind: catalog_entry
entry_id: M5-W32-MeanFieldLimit
module: FormalChem/Kinetics/MeanFieldLimit.lean
watched_files:
- Chemlib/Foundations/Premises.lean
- Chemlib/Foundations/QuantityBridge.lean
- Chemlib/Foundations/StoichiometricSystemClass.lean
- Chemlib/Foundations/Stoichiometry.lean
- Chemlib/Foundations/UnitSystems.lean
- Chemlib/Foundations/Units.lean
- Chemlib/Kinetics/ActivatedRateInterface.lean
- Chemlib/Kinetics/ArrheniusLaw.lean
- Chemlib/Kinetics/FirstOrderRateLaws.lean
- Chemlib/Kinetics/MassAction.lean
- Chemlib/Kinetics/Network.lean
- Chemlib/Kinetics/ReactionNetworkClass.lean
- Chemlib/Meta/Attributes.lean
- Chemlib/Meta/Basic.lean
- Chemlib/Meta/DimEq.lean
- Chemlib/Meta/DomainSimpSets.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/Meta/ThermoTactics.lean
- Chemlib/StatisticalMechanics/CanonicalInterface.lean
- Chemlib/StatisticalMechanics/Equipartition.lean
- FormalChem/Kinetics/MeanFieldLimit.lean
- FormalChem/Kinetics/MeanFieldLimit/Fluctuations.lean
- FormalChem/Kinetics/StochasticSimulation.lean
- FormalChem/Kinetics/StochasticSimulation/MasterEquation.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 2744cdb3be51204ff4f75c55949cd2f047e157f0
review_date: '2026-12-29'
scope: independent dual-blind semantic re-audit after the Lean v4.36.0 -> v4.37.1 and chemlib v0.33.1 -> v0.34.1 dependency
  migration at 7a218e6e
derived_status: fresh
supersedes: SA-M5-W32-MeanFieldLimit-v8
auditors:
  claude_sonnet_5_5: verified_with_caveats
  minimax_m4: verified_with_caveats
verdict: verified_with_caveats
caveats:
- Volume scaling converts molecular counts into concentrations and each firing contributes the jump vector divided by the
  volume.
- The multi-step limit theorems require finite species and reaction index sets together with the Kurtz moment bounds.
- The diffusion approximation requires positivity and boundedness hypotheses on the rate map, not merely convergence of propensities.
provenance:
  generating_model_family: openai
  independent_of_author: true
  review_commit: 2744cdb3be51204ff4f75c55949cd2f047e157f0
notes: 'Post-migration re-audit at 2744cdb3 of migration commit 7a218e6e (Lean v4.36.0 -> v4.37.1, chemlib v0.33.1 -> v0.34.1).
  Owns 0 of the 72 changed statement fingerprints. Changed local file(s): FormalChem/Kinetics/MeanFieldLimit.lean, FormalChem/Kinetics/MeanFieldLimit/Fluctuations.lean.
  Module(s) touched by the migration commit with proof-only edits; statement kernel fingerprints unchanged.'
audited_declarations_count: 38
audited_declarations:
- FormalChem.Kinetics.MeanFieldLimit.square_tail
- FormalChem.Kinetics.MeanFieldLimit.jump_path_bound
- FormalChem.Kinetics.MeanFieldLimit.uniform_mean_square
- FormalChem.Kinetics.MeanFieldLimit.uniform_mean_square_initial
- FormalChem.Kinetics.MeanFieldLimit.kurtz_probability_bound
- FormalChem.Kinetics.MeanFieldLimit.uniform_rms_rate
- FormalChem.Kinetics.MeanFieldLimit.kurtz_uniform_lln
- FormalChem.Kinetics.MeanFieldLimit.doob_path_square
- FormalChem.Kinetics.MeanFieldLimit.jump_noise_bound
- FormalChem.Kinetics.MeanFieldLimit.kurtz_jump_estimates
- FormalChem.Kinetics.MeanFieldLimit.density_rate_scaling
- FormalChem.Kinetics.MeanFieldLimit.density_rate_limit
- FormalChem.Kinetics.MeanFieldLimit.density_generator_drift
- FormalChem.Kinetics.MeanFieldLimit.mass_action_drift
- FormalChem.Kinetics.MeanFieldLimit.pair_rate_limit
- FormalChem.Kinetics.MeanFieldLimit.pair_gillespie_limit
- FormalChem.Kinetics.MeanFieldLimit.diffusion_psd
- FormalChem.Kinetics.MeanFieldLimit.diffusion_symmetric
- FormalChem.Kinetics.MeanFieldLimit.fluctuation_drift_limit
- FormalChem.Kinetics.MeanFieldLimit.linear_noise_generator_limit
- FormalChem.Kinetics.MeanFieldLimit.lyapunov_derivative
- FormalChem.Kinetics.MeanFieldLimit.lyapunov_integral
- FormalChem.Kinetics.MeanFieldLimit.gaussian_diffusion_covariance
- FormalChem.Kinetics.MeanFieldLimit.propagated_covariance_psd
- FormalChem.Kinetics.MeanFieldLimit.initial_density_limit
- FormalChem.Kinetics.MeanFieldLimit.decay_binomial_law
- FormalChem.Kinetics.MeanFieldLimit.decay_moments
- FormalChem.Kinetics.MeanFieldLimit.poisson_count_moments
- FormalChem.Kinetics.MeanFieldLimit.poisson_reaction_covariance
- FormalChem.Kinetics.MeanFieldLimit.generator_square
- FormalChem.Kinetics.MeanFieldLimit.compensated_jump_variance
- FormalChem.Kinetics.MeanFieldLimit.decay_covariance_ode
- FormalChem.Kinetics.MeanFieldLimit.decay_mean_limit
- FormalChem.Kinetics.MeanFieldLimit.decay_variance_limit
- FormalChem.Kinetics.MeanFieldLimit.decay_variance_bound
- FormalChem.Kinetics.MeanFieldLimit.decay_probability_limit
- FormalChem.Kinetics.MeanFieldLimit.first_order_decay
- FormalChem.Kinetics.MeanFieldLimit.decay_gaussian_limit
```

### `SA-M5-W32-SecondQuantization-v5`

```yaml
record_id: SA-M5-W32-SecondQuantization-v5
audit_kind: catalog_entry
entry_id: M5-W32-SecondQuantization
module: FormalChem/QuantumChemistry/SecondQuantization.lean
watched_files:
- Chemlib/Dynamics/FlowClass.lean
- Chemlib/Foundations/DimensionalChemistry.lean
- Chemlib/Foundations/LinearTransportClass.lean
- Chemlib/Foundations/Premises.lean
- Chemlib/Foundations/QuantityBridge.lean
- Chemlib/Foundations/UnitSystems.lean
- Chemlib/Foundations/Units.lean
- Chemlib/Meta/Attributes.lean
- Chemlib/Meta/Basic.lean
- Chemlib/Meta/DimEq.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/QuantumChemistry/DeterminantExpansion.lean
- Chemlib/QuantumChemistry/HydrogenSpectrum.lean
- Chemlib/QuantumChemistry/LaguerrePoly.lean
- Chemlib/QuantumChemistry/MolecularPointGroupL2.lean
- Chemlib/QuantumChemistry/MolecularSymmetryAction.lean
- Chemlib/QuantumChemistry/Operators/BoundedEvolution.lean
- Chemlib/QuantumChemistry/Operators/CoulombSelfAdjointL2.lean
- Chemlib/QuantumChemistry/Operators/FreeLaplacianL2.lean
- Chemlib/QuantumChemistry/Operators/HamiltonianClass.lean
- Chemlib/QuantumChemistry/Operators/HamiltonianModels.lean
- Chemlib/QuantumChemistry/Operators/KatoRellich.lean
- Chemlib/QuantumChemistry/Operators/Rayleigh.lean
- Chemlib/QuantumChemistry/Operators/SelfAdjoint.lean
- Chemlib/QuantumChemistry/Operators/SpectralBridge.lean
- Chemlib/QuantumChemistry/Operators/Symmetric.lean
- Chemlib/QuantumChemistry/Operators/Unbounded.lean
- Chemlib/QuantumChemistry/Operators/Uncertainty.lean
- Chemlib/QuantumChemistry/SlaterDeterminant.lean
- Chemlib/QuantumChemistry/SpinHalf.lean
- Chemlib/QuantumChemistry/VariationalPrinciple.lean
- Chemlib/Structure/StructureClass.lean
- FormalChem/QuantumChemistry/SecondQuantization.lean
- FormalChem/QuantumChemistry/SlaterCondonRules.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 2744cdb3be51204ff4f75c55949cd2f047e157f0
review_date: '2026-12-29'
scope: independent dual-blind semantic re-audit after the Lean v4.36.0 -> v4.37.1 and chemlib v0.33.1 -> v0.34.1 dependency
  migration at 7a218e6e
derived_status: fresh
supersedes: SA-M5-W32-SecondQuantization-v4
auditors:
  claude_sonnet_5_5: verified_faithful
  minimax_m4: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  generating_model_family: openai
  independent_of_author: true
  review_commit: 2744cdb3be51204ff4f75c55949cd2f047e157f0
notes: 'Post-migration re-audit at 2744cdb3 of migration commit 7a218e6e (Lean v4.36.0 -> v4.37.1, chemlib v0.33.1 -> v0.34.1).
  Owns 0 of the 72 changed statement fingerprints. Changed local file(s): FormalChem/QuantumChemistry/SecondQuantization.lean.
  Module(s) touched by the migration commit with proof-only edits; statement kernel fingerprints unchanged.'
audited_declarations_count: 26
audited_declarations:
- FormalChem.QuantumChemistry.SecondQuantization.ket_orthonormal
- FormalChem.QuantumChemistry.SecondQuantization.create_ket
- FormalChem.QuantumChemistry.SecondQuantization.annihilate_ket
- FormalChem.QuantumChemistry.SecondQuantization.create_adjoint
- FormalChem.QuantumChemistry.SecondQuantization.car_create
- FormalChem.QuantumChemistry.SecondQuantization.car_annihilate
- FormalChem.QuantumChemistry.SecondQuantization.car_mixed
- FormalChem.QuantumChemistry.SecondQuantization.create_square
- FormalChem.QuantumChemistry.SecondQuantization.annihilate_square
- FormalChem.QuantumChemistry.SecondQuantization.number_projection
- FormalChem.QuantumChemistry.SecondQuantization.number_ket
- FormalChem.QuantumChemistry.SecondQuantization.number_self_adjoint
- FormalChem.QuantumChemistry.SecondQuantization.number_eigenvalues
- FormalChem.QuantumChemistry.SecondQuantization.total_number_ket
- FormalChem.QuantumChemistry.SecondQuantization.annihilate_vacuum
- FormalChem.QuantumChemistry.SecondQuantization.vacuum_unique
- FormalChem.QuantumChemistry.SecondQuantization.wick
- FormalChem.QuantumChemistry.SecondQuantization.wick_odd
- FormalChem.QuantumChemistry.SecondQuantization.wick_two
- FormalChem.QuantumChemistry.SecondQuantization.wick_four
- FormalChem.QuantumChemistry.SecondQuantization.ordered_determinant
- FormalChem.QuantumChemistry.SecondQuantization.determinant_overlap
- FormalChem.QuantumChemistry.SecondQuantization.determinant_exterior_sector
- FormalChem.QuantumChemistry.SecondQuantization.determinant_permutation
- FormalChem.QuantumChemistry.SecondQuantization.oneBody_matrix_element
- FormalChem.QuantumChemistry.SecondQuantization.twoBody_matrix_element
```

### `SA-M5-W32-StableManifold-v6`

```yaml
record_id: SA-M5-W32-StableManifold-v6
audit_kind: catalog_entry
entry_id: M5-W32-StableManifold
module: FormalChem/Dynamics/StableManifold.lean
watched_files:
- Chemlib/Dynamics/Flow.lean
- Chemlib/Dynamics/FlowClass.lean
- Chemlib/Dynamics/LinearSystems.lean
- Chemlib/Foundations/DimensionalChemistry.lean
- Chemlib/Foundations/Premises.lean
- Chemlib/Foundations/QuantityBridge.lean
- Chemlib/Foundations/StoichiometricSystemClass.lean
- Chemlib/Foundations/Stoichiometry.lean
- Chemlib/Foundations/UnitSystems.lean
- Chemlib/Foundations/Units.lean
- Chemlib/Kinetics/MassAction.lean
- Chemlib/Kinetics/Network.lean
- Chemlib/Kinetics/ReactionNetworkClass.lean
- Chemlib/Meta/Attributes.lean
- Chemlib/Meta/Basic.lean
- Chemlib/Meta/DimEq.lean
- Chemlib/Meta/SimpSets.lean
- FormalChem/Dynamics/HartmanGrobman.lean
- FormalChem/Dynamics/HartmanGrobman/Conjugacy.lean
- FormalChem/Dynamics/StableManifold.lean
- FormalChem/Dynamics/StableManifold/GraphTransform.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 2744cdb3be51204ff4f75c55949cd2f047e157f0
review_date: '2026-12-29'
scope: independent dual-blind semantic re-audit after the Lean v4.36.0 -> v4.37.1 and chemlib v0.33.1 -> v0.34.1 dependency
  migration at 7a218e6e
derived_status: fresh
supersedes: SA-M5-W32-StableManifold-v5
auditors:
  claude_sonnet_5_5: verified_with_caveats
  minimax_m4: verified_with_caveats
verdict: verified_with_caveats
caveats:
- Sup-norm splitting coordinates with a spectral gap between the base and normal blocks.
- C¹ regularity requires complete spaces and the second contraction on pairs of base points.
- Center directions are admitted only when normal orbits stay bounded; the conclusion is a local graph, not a global manifold.
provenance:
  generating_model_family: openai
  independent_of_author: true
  review_commit: 2744cdb3be51204ff4f75c55949cd2f047e157f0
notes: 'Post-migration re-audit at 2744cdb3 of migration commit 7a218e6e (Lean v4.36.0 -> v4.37.1, chemlib v0.33.1 -> v0.34.1).
  Owns 1 of the 72 changed statement fingerprints (FormalChem.Dynamics.StableManifold.trichotomy_gap); each is covered by
  an instance-path/representation-only transport theorem in FormalChemTest/MigrationV110Transport.lean and by the MigrationV110Transport.manifest.json
  binding. Changed local file(s): FormalChem/Dynamics/HartmanGrobman.lean, FormalChem/Dynamics/HartmanGrobman/Conjugacy.lean,
  FormalChem/Dynamics/StableManifold.lean, FormalChem/Dynamics/StableManifold/GraphTransform.lean. Statement elaboration shifted
  by Lean 4.37.1/Mathlib instance-path changes only (replay v14 + independent type-index/AST review): trichotomy_gap.'
audited_declarations_count: 17
audited_declarations:
- FormalChem.Dynamics.StableManifold.localStableManifold
- FormalChem.Dynamics.StableManifold.stableUnstableManifolds
- FormalChem.Dynamics.StableManifold.FlowPatch.unique_germ
- FormalChem.Dynamics.StableManifold.FlowPatch.backward
- FormalChem.Dynamics.StableManifold.flowStableUnstableManifolds
- FormalChem.Dynamics.StableManifold.hyperbolicFlowManifolds
- FormalChem.Dynamics.StableManifold.odeStableUnstableManifolds
- FormalChem.Dynamics.StableManifold.trichotomy_gap
- FormalChem.Dynamics.StableManifold.tangentGraph_flow_invariant
- FormalChem.Dynamics.StableManifold.saddleFlow_solves
- FormalChem.Dynamics.StableManifold.saddle_exact_manifolds
- FormalChem.Dynamics.StableManifold.saddle_instantiates
- FormalChem.Dynamics.StableManifold.invariantGraph
- FormalChem.Dynamics.StableManifold.stableGraph_set
- FormalChem.Dynamics.StableManifold.invariantGraph_regular
- FormalChem.Dynamics.StableManifold.centerStableUnstableManifolds
- FormalChem.Dynamics.StableManifold.stableGraph_linearization
```

### `SA-M5-W33-BlockSpinRG-v6`

```yaml
record_id: SA-M5-W33-BlockSpinRG-v6
audit_kind: catalog_entry
entry_id: M5-W33-BlockSpinRG
module: FormalChem/StatisticalMechanics/BlockSpinRG.lean
watched_files:
- Chemlib/Bridges/StoichiometricSystemInterface.lean
- Chemlib/ChemicalEngineering/ConsecutiveReactions.lean
- Chemlib/ChemicalEngineering/ConversionSelectivity.lean
- Chemlib/Composition/OpenNetworks.lean
- Chemlib/Composition/PetriNet.lean
- Chemlib/Composition/StoichiometricMonoid.lean
- Chemlib/Dynamics/Flow.lean
- Chemlib/Dynamics/FlowClass.lean
- Chemlib/Foundations/ChemicalSystemClass.lean
- Chemlib/Foundations/DimensionalChemistry.lean
- Chemlib/Foundations/LinearTransportClass.lean
- Chemlib/Foundations/PerronFrobenius.lean
- Chemlib/Foundations/Premises.lean
- Chemlib/Foundations/QuantityBridge.lean
- Chemlib/Foundations/StoichiometricSystemClass.lean
- Chemlib/Foundations/Stoichiometry.lean
- Chemlib/Foundations/UnitSystems.lean
- Chemlib/Foundations/Units.lean
- Chemlib/Kinetics/MassAction.lean
- Chemlib/Kinetics/Network.lean
- Chemlib/Kinetics/ReactionNetworkClass.lean
- Chemlib/Kinetics/StoichiometryBridge.lean
- Chemlib/Meta/Attributes.lean
- Chemlib/Meta/Basic.lean
- Chemlib/Meta/DimEq.lean
- Chemlib/Meta/DomainSimpSets.lean
- Chemlib/Meta/MaxwellTactics.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/Meta/StoichTactics.lean
- Chemlib/Meta/ThermoTactics.lean
- Chemlib/StatisticalMechanics/BoltzmannGibbs.lean
- Chemlib/StatisticalMechanics/CanonicalInterface.lean
- Chemlib/StatisticalMechanics/CanonicalSystem.lean
- Chemlib/StatisticalMechanics/Ensemble.lean
- Chemlib/StatisticalMechanics/FinsetEnsemble.lean
- Chemlib/StatisticalMechanics/HarmonicOscillatorEnsemble.lean
- Chemlib/StatisticalMechanics/IsingChain.lean
- Chemlib/StatisticalMechanics/MicrocanonicalEnsemble.lean
- Chemlib/StatisticalMechanics/TransferMatrix.lean
- Chemlib/Thermodynamics/ChemicalEquilibrium.lean
- Chemlib/Thermodynamics/ChemicalEquilibrium/Basic.lean
- Chemlib/Thermodynamics/ChemicalPotential.lean
- Chemlib/Thermodynamics/EquationOfStateClass.lean
- Chemlib/Thermodynamics/EquationOfStateInterface.lean
- Chemlib/Thermodynamics/GibbsHelmholtz.lean
- Chemlib/Thermodynamics/MaxwellRelations.lean
- Chemlib/Thermodynamics/OpenThermodynamics.lean
- Chemlib/Thermodynamics/PhaseClass.lean
- Chemlib/Thermodynamics/StoichiometryBridge.lean
- Chemlib/Thermodynamics/VanDerWaals.lean
- FormalChem/StatisticalMechanics/BlockSpinRG.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 2744cdb3be51204ff4f75c55949cd2f047e157f0
review_date: '2026-12-29'
scope: independent dual-blind semantic re-audit after the Lean v4.36.0 -> v4.37.1 and chemlib v0.33.1 -> v0.34.1 dependency
  migration at 7a218e6e
derived_status: fresh
supersedes: SA-M5-W33-BlockSpinRG-v5
auditors:
  claude_sonnet_5_5: verified_with_caveats
  minimax_m4: verified_with_caveats
verdict: verified_with_caveats
caveats:
- One-dimensional Ising chain with uniform nearest-neighbour coupling and zero field, where decimation is exact.
- Flow and correlation-length statements use ferromagnetic coupling, with lengths in lattice spacings.
- Zero temperature is represented by the compactified coordinate t = tanh K, and the thermal exponent uses u = exp(-2K).
provenance:
  generating_model_family: openai
  independent_of_author: true
  review_commit: 2744cdb3be51204ff4f75c55949cd2f047e157f0
notes: 'Post-migration re-audit at 2744cdb3 of migration commit 7a218e6e (Lean v4.36.0 -> v4.37.1, chemlib v0.33.1 -> v0.34.1).
  Owns 0 of the 72 changed statement fingerprints. Changed local file(s): FormalChem/StatisticalMechanics/BlockSpinRG.lean.
  Module(s) touched by the migration commit with proof-only edits; statement kernel fingerprints unchanged.'
audited_declarations_count: 26
audited_declarations:
- FormalChem.StatisticalMechanics.BlockSpinRG.tanh_blockCoupling
- FormalChem.StatisticalMechanics.BlockSpinRG.blockCoupling_two
- FormalChem.StatisticalMechanics.BlockSpinRG.transfer_power
- FormalChem.StatisticalMechanics.BlockSpinRG.transfer_square
- FormalChem.StatisticalMechanics.BlockSpinRG.transfer_square_entries
- FormalChem.StatisticalMechanics.BlockSpinRG.sum_middle_spin
- FormalChem.StatisticalMechanics.BlockSpinRG.partition_decimation
- FormalChem.StatisticalMechanics.BlockSpinRG.free_energy_decimation
- FormalChem.StatisticalMechanics.BlockSpinRG.blockCoupling_lt
- FormalChem.StatisticalMechanics.BlockSpinRG.finite_fixed_iff
- FormalChem.StatisticalMechanics.BlockSpinRG.compact_iterate
- FormalChem.StatisticalMechanics.BlockSpinRG.compact_flow
- FormalChem.StatisticalMechanics.BlockSpinRG.iterate_coupling
- FormalChem.StatisticalMechanics.BlockSpinRG.iterate_strictAnti
- FormalChem.StatisticalMechanics.BlockSpinRG.iterate_tendsto_zero
- FormalChem.StatisticalMechanics.BlockSpinRG.xi_eq
- FormalChem.StatisticalMechanics.BlockSpinRG.xi_blockCoupling
- FormalChem.StatisticalMechanics.BlockSpinRG.thermalVariable_tendsto_zero
- FormalChem.StatisticalMechanics.BlockSpinRG.tanh_zero_temperature
- FormalChem.StatisticalMechanics.BlockSpinRG.xi_thermal
- FormalChem.StatisticalMechanics.BlockSpinRG.thermal_length_amplitude
- FormalChem.StatisticalMechanics.BlockSpinRG.xi_tendsto_atTop
- FormalChem.StatisticalMechanics.BlockSpinRG.thermalMap_coupling
- FormalChem.StatisticalMechanics.BlockSpinRG.thermalMap_linearization
- FormalChem.StatisticalMechanics.BlockSpinRG.fixed_point_scaling
- FormalChem.StatisticalMechanics.BlockSpinRG.ising_scaling_exponents
```

### `SA-M5-W33-CoordinateScaling-v7`

```yaml
record_id: SA-M5-W33-CoordinateScaling-v7
audit_kind: catalog_entry
entry_id: M5-W33-CoordinateScaling
module: FormalChem/QuantumChemistry/CoordinateScaling.lean
watched_files:
- Chemlib/Bridges/StoichiometricSystemInterface.lean
- Chemlib/ChemicalEngineering/ConsecutiveReactions.lean
- Chemlib/ChemicalEngineering/ConversionSelectivity.lean
- Chemlib/Composition/OpenNetworks.lean
- Chemlib/Composition/PetriNet.lean
- Chemlib/Composition/StoichiometricMonoid.lean
- Chemlib/ComputationalChemistry/Equivariance.lean
- Chemlib/Dynamics/Flow.lean
- Chemlib/Dynamics/FlowClass.lean
- Chemlib/Foundations/ChemicalSystemClass.lean
- Chemlib/Foundations/DimensionalChemistry.lean
- Chemlib/Foundations/LinearTransportClass.lean
- Chemlib/Foundations/Premises.lean
- Chemlib/Foundations/QuantityBridge.lean
- Chemlib/Foundations/StoichiometricSystemClass.lean
- Chemlib/Foundations/Stoichiometry.lean
- Chemlib/Foundations/UnitSystems.lean
- Chemlib/Foundations/Units.lean
- Chemlib/Kinetics/MassAction.lean
- Chemlib/Kinetics/Network.lean
- Chemlib/Kinetics/ReactionNetworkClass.lean
- Chemlib/Kinetics/StoichiometryBridge.lean
- Chemlib/Meta/Attributes.lean
- Chemlib/Meta/Basic.lean
- Chemlib/Meta/DimEq.lean
- Chemlib/Meta/DomainSimpSets.lean
- Chemlib/Meta/MaxwellTactics.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/Meta/StoichTactics.lean
- Chemlib/Meta/ThermoTactics.lean
- Chemlib/QuantumChemistry/AngularMomentum.lean
- Chemlib/QuantumChemistry/Operators/BoundedEvolution.lean
- Chemlib/QuantumChemistry/Operators/HamiltonianClass.lean
- Chemlib/QuantumChemistry/Operators/HamiltonianModels.lean
- Chemlib/QuantumChemistry/Operators/Rayleigh.lean
- Chemlib/QuantumChemistry/Operators/SpectralBridge.lean
- Chemlib/QuantumChemistry/Operators/Symmetric.lean
- Chemlib/QuantumChemistry/Operators/Unbounded.lean
- Chemlib/QuantumChemistry/PerturbationSeries.lean
- Chemlib/QuantumChemistry/SpinHalf.lean
- Chemlib/QuantumChemistry/VariationalPrinciple.lean
- Chemlib/SpectroscopyAndPhotochemistry/DimensionalSpectroscopy.lean
- Chemlib/SpectroscopyAndPhotochemistry/RepresentationSelection.lean
- Chemlib/SpectroscopyAndPhotochemistry/SelectionRules.lean
- Chemlib/StatisticalMechanics/BoltzmannGibbs.lean
- Chemlib/StatisticalMechanics/CanonicalInterface.lean
- Chemlib/StatisticalMechanics/CanonicalSystem.lean
- Chemlib/StatisticalMechanics/Ensemble.lean
- Chemlib/StatisticalMechanics/FinsetEnsemble.lean
- Chemlib/StatisticalMechanics/HarmonicOscillatorEnsemble.lean
- Chemlib/StatisticalMechanics/MicrocanonicalEnsemble.lean
- Chemlib/Structure/AutomorphismActions.lean
- Chemlib/Structure/BurnsideOrbits.lean
- Chemlib/Structure/ChemicalGraph.lean
- Chemlib/Structure/DegreeSequences.lean
- Chemlib/Structure/Molecular.lean
- Chemlib/Structure/MolecularGraph.lean
- Chemlib/Structure/PointGroupOperations.lean
- Chemlib/Structure/PointGroupRepresentation.lean
- Chemlib/Structure/StructureClass.lean
- Chemlib/Structure/TetrahedralChirality.lean
- Chemlib/Thermodynamics/ChemicalEquilibrium.lean
- Chemlib/Thermodynamics/ChemicalEquilibrium/Basic.lean
- Chemlib/Thermodynamics/ChemicalPotential.lean
- Chemlib/Thermodynamics/EquationOfStateClass.lean
- Chemlib/Thermodynamics/EquationOfStateInterface.lean
- Chemlib/Thermodynamics/GibbsHelmholtz.lean
- Chemlib/Thermodynamics/MaxwellRelations.lean
- Chemlib/Thermodynamics/OpenThermodynamics.lean
- Chemlib/Thermodynamics/PhaseClass.lean
- Chemlib/Thermodynamics/StoichiometryBridge.lean
- Chemlib/Thermodynamics/VanDerWaals.lean
- FormalChem/QuantumChemistry/CoordinateScaling.lean
- FormalChem/QuantumChemistry/CoordinateScaling/Dilation.lean
- FormalChem/QuantumChemistry/VirialTheorem.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 2744cdb3be51204ff4f75c55949cd2f047e157f0
review_date: '2026-12-29'
scope: independent dual-blind semantic re-audit after the Lean v4.36.0 -> v4.37.1 and chemlib v0.33.1 -> v0.34.1 dependency
  migration at 7a218e6e
derived_status: fresh
supersedes: SA-M5-W33-CoordinateScaling-v6
auditors:
  claude_sonnet_5_5: verified_with_caveats
  minimax_m4: verified_with_caveats
verdict: verified_with_caveats
caveats:
- Atomic units with nonnegative densities of fixed finite mass and finite energy.
- Existence, attainment and differentiability of the constrained search are separate hypotheses, and degenerate kinetic minimisers
  need not give strict correlation inequalities.
- The exchange kernel uses a single same-spin block; unrestricted exchange sums such blocks.
provenance:
  generating_model_family: openai
  independent_of_author: true
  review_commit: 2744cdb3be51204ff4f75c55949cd2f047e157f0
notes: Post-migration re-audit at 2744cdb3 of migration commit 7a218e6e (Lean v4.36.0 -> v4.37.1, chemlib v0.33.1 -> v0.34.1).
  Owns 0 of the 72 changed statement fingerprints.
audited_declarations_count: 45
audited_declarations:
- FormalChem.QuantumChemistry.CoordinateScaling.Search.correlation_eq_search
- FormalChem.QuantumChemistry.CoordinateScaling.Search.correlation_ratio_monotone
- FormalChem.QuantumChemistry.CoordinateScaling.Search.correlation_compression
- FormalChem.QuantumChemistry.CoordinateScaling.Search.correlation_expansion
- FormalChem.QuantumChemistry.CoordinateScaling.Search.correlation_ratio_deriv
- FormalChem.QuantumChemistry.CoordinateScaling.Search.correlation_compression_strict
- FormalChem.QuantumChemistry.CoordinateScaling.Search.strict_of_disjoint_minimizers
- FormalChem.QuantumChemistry.CoordinateScaling.Search.correlation_virial
- FormalChem.QuantumChemistry.CoordinateScaling.Search.correlation_not_linear
- FormalChem.QuantumChemistry.CoordinateScaling.Search.xc_derivative
- FormalChem.QuantumChemistry.CoordinateScaling.densitySearch_correlation
- FormalChem.QuantumChemistry.CoordinateScaling.densitySearch_correlation_ks
- FormalChem.QuantumChemistry.CoordinateScaling.scaledCorrelation_scaling
- FormalChem.QuantumChemistry.CoordinateScaling.scaledCorrelation_virial
- FormalChem.QuantumChemistry.CoordinateScaling.density_virial
- FormalChem.QuantumChemistry.CoordinateScaling.xc_virial
- FormalChem.QuantumChemistry.CoordinateScaling.atomic_virial
- FormalChem.QuantumChemistry.CoordinateScaling.levyLieb_stationary_virial
- FormalChem.QuantumChemistry.CoordinateScaling.levyLieb_atomic_virial
- FormalChem.QuantumChemistry.CoordinateScaling.kohnSham_stationary_virial
- FormalChem.QuantumChemistry.CoordinateScaling.hydrogenDensity_formula
- FormalChem.QuantumChemistry.CoordinateScaling.hydrogen_mass
- FormalChem.QuantumChemistry.CoordinateScaling.hydrogen_weizsaecker
- FormalChem.QuantumChemistry.CoordinateScaling.hydrogen_nuclear
- FormalChem.QuantumChemistry.CoordinateScaling.hydrogen_stationary
- FormalChem.QuantumChemistry.CoordinateScaling.scale_one
- FormalChem.QuantumChemistry.CoordinateScaling.scale_mass
- FormalChem.QuantumChemistry.CoordinateScaling.weizsaecker_scale
- FormalChem.QuantumChemistry.CoordinateScaling.thomasFermi_scale
- FormalChem.QuantumChemistry.CoordinateScaling.diracExchange_scale
- FormalChem.QuantumChemistry.CoordinateScaling.external_pullback
- FormalChem.QuantumChemistry.CoordinateScaling.external_homogeneous
- FormalChem.QuantumChemistry.CoordinateScaling.nuclear_scale
- FormalChem.QuantumChemistry.CoordinateScaling.hartree_scale
- FormalChem.QuantumChemistry.CoordinateScaling.fockExchange_scale
- FormalChem.QuantumChemistry.CoordinateScaling.state_mass
- FormalChem.QuantumChemistry.CoordinateScaling.stateKinetic_scale
- FormalChem.QuantumChemistry.CoordinateScaling.statePotential_scale
- FormalChem.QuantumChemistry.CoordinateScaling.electronRepulsion_scale
- FormalChem.QuantumChemistry.CoordinateScaling.HasDensity.compress
- FormalChem.QuantumChemistry.CoordinateScaling.scaled_fiber
- FormalChem.QuantumChemistry.CoordinateScaling.constrainedKinetic_scale
- FormalChem.QuantumChemistry.CoordinateScaling.levyLieb_scale
- FormalChem.QuantumChemistry.CoordinateScaling.external_derivative
- FormalChem.QuantumChemistry.CoordinateScaling.position_smul
```

### `SA-M5-W33-CottrellResponse-v10`

```yaml
record_id: SA-M5-W33-CottrellResponse-v10
audit_kind: catalog_entry
entry_id: M5-W33-CottrellResponse
module: FormalChem/Electrochemistry/CottrellResponse.lean
watched_files:
- Chemlib/Bridges/LinearTransportInterface.lean
- Chemlib/Bridges/StoichiometricSystemInterface.lean
- Chemlib/ChemicalEngineering/ConsecutiveReactions.lean
- Chemlib/ChemicalEngineering/ConversionSelectivity.lean
- Chemlib/ChemicalEngineering/DimensionalTransport.lean
- Chemlib/ChemicalEngineering/FickDiffusion.lean
- Chemlib/ChemicalEngineering/HagenPoiseuille.lean
- Chemlib/ChemicalEngineering/Transport.lean
- Chemlib/Composition/OpenNetworks.lean
- Chemlib/Composition/PetriNet.lean
- Chemlib/Composition/StoichiometricMonoid.lean
- Chemlib/Dynamics/Flow.lean
- Chemlib/Dynamics/FlowClass.lean
- Chemlib/Electrochemistry/ElectrochemicalPotential.lean
- Chemlib/Electrochemistry/LimitingCurrent.lean
- Chemlib/Electrochemistry/NernstPlanck.lean
- Chemlib/EnvironmentalAndGeochemistry/ContaminantTransport.lean
- Chemlib/EnvironmentalAndGeochemistry/DarcyFlow.lean
- Chemlib/EnvironmentalAndGeochemistry/Units.lean
- Chemlib/Foundations/ChemicalSystemClass.lean
- Chemlib/Foundations/DimensionalChemistry.lean
- Chemlib/Foundations/LinearTransportClass.lean
- Chemlib/Foundations/Premises.lean
- Chemlib/Foundations/QuantityBridge.lean
- Chemlib/Foundations/StoichiometricSystemClass.lean
- Chemlib/Foundations/Stoichiometry.lean
- Chemlib/Foundations/UnitSystems.lean
- Chemlib/Foundations/Units.lean
- Chemlib/Kinetics/MassAction.lean
- Chemlib/Kinetics/Network.lean
- Chemlib/Kinetics/ReactionNetworkClass.lean
- Chemlib/Kinetics/StoichiometryBridge.lean
- Chemlib/Meta/Attributes.lean
- Chemlib/Meta/Basic.lean
- Chemlib/Meta/DimEq.lean
- Chemlib/Meta/DomainSimpSets.lean
- Chemlib/Meta/MaxwellTactics.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/Meta/StoichTactics.lean
- Chemlib/Meta/ThermoTactics.lean
- Chemlib/Thermodynamics/ChemicalEquilibrium.lean
- Chemlib/Thermodynamics/ChemicalEquilibrium/Basic.lean
- Chemlib/Thermodynamics/ChemicalPotential.lean
- Chemlib/Thermodynamics/ClausiusInequality.lean
- Chemlib/Thermodynamics/EntropyProduction.lean
- Chemlib/Thermodynamics/EquationOfStateClass.lean
- Chemlib/Thermodynamics/EquationOfStateInterface.lean
- Chemlib/Thermodynamics/GibbsHelmholtz.lean
- Chemlib/Thermodynamics/MaxwellRelations.lean
- Chemlib/Thermodynamics/OpenThermodynamics.lean
- Chemlib/Thermodynamics/PhaseClass.lean
- Chemlib/Thermodynamics/StoichiometryBridge.lean
- Chemlib/Thermodynamics/Units.lean
- Chemlib/Thermodynamics/VanDerWaals.lean
- FormalChem/Electrochemistry/CottrellResponse.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 2744cdb3be51204ff4f75c55949cd2f047e157f0
review_date: '2026-12-29'
scope: independent dual-blind semantic re-audit after the Lean v4.36.0 -> v4.37.1 and chemlib v0.33.1 -> v0.34.1 dependency
  migration at 7a218e6e
derived_status: fresh
supersedes: SA-M5-W33-CottrellResponse-v9
auditors:
  claude_sonnet_5_5: verified_with_caveats
  minimax_m4: verified_with_caveats
verdict: verified_with_caveats
caveats:
- Models an instantaneous diffusion-limited potential step clamping surface concentration to zero on a planar semi-infinite
  electrode with constant diffusivity and one electroactive species; finite kinetics, charging, migration, convection, and
  finite-domain effects are excluded.
- The inverse-square-root current divergence as t -> 0+ is an integrable short-time idealization, and the initial trace applies
  at strictly positive distance with a discontinuity at the space-time corner.
provenance:
  generating_model_family: openai
  independent_of_author: true
  review_commit: 2744cdb3be51204ff4f75c55949cd2f047e157f0
notes: Post-migration re-audit at 2744cdb3 of migration commit 7a218e6e (Lean v4.36.0 -> v4.37.1, chemlib v0.33.1 -> v0.34.1).
  Owns 0 of the 72 changed statement fingerprints.
audited_declarations_count: 25
audited_declarations:
- FormalChem.Electrochemistry.CottrellResponse.erf_eq_integral
- FormalChem.Electrochemistry.CottrellResponse.depletion_eq_erfc
- FormalChem.Electrochemistry.CottrellResponse.concentration_surface
- FormalChem.Electrochemistry.CottrellResponse.concentration_hasDerivAt_space
- FormalChem.Electrochemistry.CottrellResponse.diffusion_equation
- FormalChem.Electrochemistry.CottrellResponse.concentration_bulk
- FormalChem.Electrochemistry.CottrellResponse.concentration_initial
- FormalChem.Electrochemistry.CottrellResponse.surfaceFlux_eq
- FormalChem.Electrochemistry.CottrellResponse.cottrell_current
- FormalChem.Electrochemistry.CottrellResponse.current_scaling
- FormalChem.Electrochemistry.CottrellResponse.current_strictAntiOn
- FormalChem.Electrochemistry.CottrellResponse.current_second_deriv_pos
- FormalChem.Electrochemistry.CottrellResponse.current_strictConvexOn
- FormalChem.Electrochemistry.CottrellResponse.current_tendsto_zero_time
- FormalChem.Electrochemistry.CottrellResponse.current_tendsto_infty
- FormalChem.Electrochemistry.CottrellResponse.current_intervalIntegrable
- FormalChem.Electrochemistry.CottrellResponse.charge_scaling
- FormalChem.Electrochemistry.CottrellResponse.integrated_charge
- FormalChem.Electrochemistry.CottrellResponse.charge_strictMonoOn
- FormalChem.Electrochemistry.CottrellResponse.charge_strictConcaveOn
- FormalChem.Electrochemistry.CottrellResponse.current_eq_faraday_flux
- FormalChem.Electrochemistry.CottrellResponse.current_eq_limitingCurrent
- FormalChem.Electrochemistry.CottrellResponse.worked_example
- FormalChem.Electrochemistry.CottrellResponse.current_eq_film
- FormalChem.Electrochemistry.CottrellResponse.current_at_sand_time
```

### `SA-M5-W33-FloryRehnerSwelling-v8`

```yaml
record_id: SA-M5-W33-FloryRehnerSwelling-v8
audit_kind: catalog_entry
entry_id: M5-W33-FloryRehnerSwelling
module: FormalChem/PolymerAndSoftMatter/FloryRehnerSwelling.lean
watched_files:
- Chemlib/Bridges/StoichiometricSystemInterface.lean
- Chemlib/ChemicalEngineering/ConsecutiveReactions.lean
- Chemlib/ChemicalEngineering/ConversionSelectivity.lean
- Chemlib/Composition/OpenNetworks.lean
- Chemlib/Composition/PetriNet.lean
- Chemlib/Composition/StoichiometricMonoid.lean
- Chemlib/Dynamics/Flow.lean
- Chemlib/Dynamics/FlowClass.lean
- Chemlib/Foundations/ChemicalSystemClass.lean
- Chemlib/Foundations/ChemicalSystemModels.lean
- Chemlib/Foundations/DimensionalChemistry.lean
- Chemlib/Foundations/JensenConvexity.lean
- Chemlib/Foundations/LinearTransportClass.lean
- Chemlib/Foundations/Premises.lean
- Chemlib/Foundations/QuantityBridge.lean
- Chemlib/Foundations/StoichiometricSystemClass.lean
- Chemlib/Foundations/Stoichiometry.lean
- Chemlib/Foundations/UnitSystems.lean
- Chemlib/Foundations/Units.lean
- Chemlib/Kinetics/MassAction.lean
- Chemlib/Kinetics/Network.lean
- Chemlib/Kinetics/ReactionNetworkClass.lean
- Chemlib/Kinetics/StoichiometryBridge.lean
- Chemlib/Meta/Attributes.lean
- Chemlib/Meta/Basic.lean
- Chemlib/Meta/DimEq.lean
- Chemlib/Meta/DomainSimpSets.lean
- Chemlib/Meta/MaxwellTactics.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/Meta/StoichTactics.lean
- Chemlib/Meta/ThermoTactics.lean
- Chemlib/PolymerAndSoftMatter/FloryHuggins.lean
- Chemlib/PolymerAndSoftMatter/FreelyJointedChain.lean
- Chemlib/PolymerAndSoftMatter/GaussianChainSpring.lean
- Chemlib/PolymerAndSoftMatter/RadiusOfGyration.lean
- Chemlib/PolymerAndSoftMatter/StepGrowth.lean
- Chemlib/StatisticalMechanics/BoltzmannGibbs.lean
- Chemlib/StatisticalMechanics/CanonicalInterface.lean
- Chemlib/Thermodynamics/ActivityCoefficients.lean
- Chemlib/Thermodynamics/ChemicalEquilibrium.lean
- Chemlib/Thermodynamics/ChemicalEquilibrium/Basic.lean
- Chemlib/Thermodynamics/ChemicalPotential.lean
- Chemlib/Thermodynamics/EquationOfStateClass.lean
- Chemlib/Thermodynamics/EquationOfStateInterface.lean
- Chemlib/Thermodynamics/FluidPhases.lean
- Chemlib/Thermodynamics/GibbsDuhem.lean
- Chemlib/Thermodynamics/GibbsHelmholtz.lean
- Chemlib/Thermodynamics/IdealSolutionMixing.lean
- Chemlib/Thermodynamics/MaxwellRelations.lean
- Chemlib/Thermodynamics/OpenThermodynamics.lean
- Chemlib/Thermodynamics/PhaseClass.lean
- Chemlib/Thermodynamics/SolutionMixtures.lean
- Chemlib/Thermodynamics/StoichiometryBridge.lean
- Chemlib/Thermodynamics/VanDerWaals.lean
- FormalChem/PolymerAndSoftMatter/FloryRehnerSwelling.lean
- FormalChem/PolymerAndSoftMatter/RubberElasticity.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 2744cdb3be51204ff4f75c55949cd2f047e157f0
review_date: '2026-12-29'
scope: independent dual-blind semantic re-audit after the Lean v4.36.0 -> v4.37.1 and chemlib v0.33.1 -> v0.34.1 dependency
  migration at 7a218e6e
derived_status: fresh
supersedes: SA-M5-W33-FloryRehnerSwelling-v7
auditors:
  claude_sonnet_5_5: verified_with_caveats
  minimax_m4: verified_with_caveats
verdict: verified_with_caveats
caveats:
- Homogeneous neutral network swelling isotropically in pure solvent with additive polymer and solvent volumes, excluding
  ionic/Donnan and polydispersity effects.
- Uniqueness of equilibrium swelling requires an interaction parameter χ ≤ 1/2; the dimensional SwellingAssumptions and EquationOfState
  osmotic layer are included.
- 'Post-migration statement types substitute the renamed chemlib model names for the retired chemlib@v0.32.0 names. Every
  substituted structure is a field-for-field rename, and FormalChemTest/MigrationV100Transport.lean proves the locked declaration
  type at both endpoints: scripts/replay_transport.py verifies at both pinned commits that the transport left-hand side is
  byte-identical to the pre-migration declaration type AST and that the right-hand side equals the post-migration type, using
  only propext, Classical.choice and Quot.sound and with no path from the proof term to the migrated conclusion. Downstream
  consumers of these declarations must adopt the new spellings.'
provenance:
  generating_model_family: openai
  independent_of_author: true
  review_commit: 2744cdb3be51204ff4f75c55949cd2f047e157f0
notes: Post-migration re-audit at 2744cdb3 of migration commit 7a218e6e (Lean v4.36.0 -> v4.37.1, chemlib v0.33.1 -> v0.34.1).
  Owns 0 of the 72 changed statement fingerprints.
audited_declarations_count: 31
audited_declarations:
- FormalChem.PolymerAndSoftMatter.FloryRehnerSwelling.modelAssumptions_nonempty
- FormalChem.PolymerAndSoftMatter.FloryRehnerSwelling.coupling_monomer_count
- FormalChem.PolymerAndSoftMatter.FloryRehnerSwelling.affine_energy_from_network
- FormalChem.PolymerAndSoftMatter.FloryRehnerSwelling.mixingEnergy_hasDerivAt
- FormalChem.PolymerAndSoftMatter.FloryRehnerSwelling.elasticEnergy_hasDerivAt
- FormalChem.PolymerAndSoftMatter.FloryRehnerSwelling.totalEnergy_hasDerivAt
- FormalChem.PolymerAndSoftMatter.FloryRehnerSwelling.stationary_iff
- FormalChem.PolymerAndSoftMatter.FloryRehnerSwelling.molarTotalEnergy_hasDerivAt
- FormalChem.PolymerAndSoftMatter.FloryRehnerSwelling.model_pressure_balance
- FormalChem.PolymerAndSoftMatter.FloryRehnerSwelling.mixingDensity_from_chains
- FormalChem.PolymerAndSoftMatter.FloryRehnerSwelling.normalized_residual_strictAntiOn
- FormalChem.PolymerAndSoftMatter.FloryRehnerSwelling.existsUnique_equilibrium
- FormalChem.PolymerAndSoftMatter.FloryRehnerSwelling.equilibrium_spec
- FormalChem.PolymerAndSoftMatter.FloryRehnerSwelling.stable_equilibrium
- FormalChem.PolymerAndSoftMatter.FloryRehnerSwelling.stable_branch_interaction_derivative
- FormalChem.PolymerAndSoftMatter.FloryRehnerSwelling.equilibrium_strictMonoOn_interaction
- FormalChem.PolymerAndSoftMatter.FloryRehnerSwelling.equilibrium_strictMonoOn_coupling
- FormalChem.PolymerAndSoftMatter.FloryRehnerSwelling.swellingRatio_strictAntiOn_interaction
- FormalChem.PolymerAndSoftMatter.FloryRehnerSwelling.good_solvent_scaling
- FormalChem.PolymerAndSoftMatter.FloryRehnerSwelling.theta_solvent_scaling
- FormalChem.PolymerAndSoftMatter.FloryRehnerSwelling.good_solvent_scaling_monomer_count
- FormalChem.PolymerAndSoftMatter.FloryRehnerSwelling.theta_solvent_scaling_monomer_count
- FormalChem.PolymerAndSoftMatter.FloryRehnerSwelling.good_solvent_swelling_scaling
- FormalChem.PolymerAndSoftMatter.FloryRehnerSwelling.half_fraction_witness
- FormalChem.PolymerAndSoftMatter.FloryRehnerSwelling.unit_coupling_witness
- FormalChem.PolymerAndSoftMatter.FloryRehnerSwelling.ModelAssumptions.toPositiveTemperature_T
- FormalChem.PolymerAndSoftMatter.FloryRehnerSwelling.ModelAssumptions.kBT_pos
- FormalChem.PolymerAndSoftMatter.FloryRehnerSwelling.swellingAssumptions_nonempty
- FormalChem.PolymerAndSoftMatter.FloryRehnerSwelling.osmotic_pressure_eos
- FormalChem.PolymerAndSoftMatter.FloryRehnerSwelling.osmotic_stationary_iff
- FormalChem.PolymerAndSoftMatter.FloryRehnerSwelling.unique_osmotic_equilibrium
```

### `SA-M5-W33-LandauTheory-v7`

```yaml
record_id: SA-M5-W33-LandauTheory-v7
audit_kind: catalog_entry
entry_id: M5-W33-LandauTheory
module: FormalChem/StatisticalMechanics/LandauTheory.lean
watched_files:
- Chemlib/Bridges/StoichiometricSystemInterface.lean
- Chemlib/ChemicalEngineering/ConsecutiveReactions.lean
- Chemlib/ChemicalEngineering/ConversionSelectivity.lean
- Chemlib/Composition/OpenNetworks.lean
- Chemlib/Composition/PetriNet.lean
- Chemlib/Composition/StoichiometricMonoid.lean
- Chemlib/Dynamics/Flow.lean
- Chemlib/Dynamics/FlowClass.lean
- Chemlib/Dynamics/LogisticGrowth.lean
- Chemlib/Dynamics/ScalarFlows.lean
- Chemlib/Foundations/ChemicalSystemClass.lean
- Chemlib/Foundations/DimensionalChemistry.lean
- Chemlib/Foundations/LinearTransportClass.lean
- Chemlib/Foundations/Premises.lean
- Chemlib/Foundations/QuantityBridge.lean
- Chemlib/Foundations/StoichiometricSystemClass.lean
- Chemlib/Foundations/Stoichiometry.lean
- Chemlib/Foundations/UnitSystems.lean
- Chemlib/Foundations/Units.lean
- Chemlib/Kinetics/MassAction.lean
- Chemlib/Kinetics/Network.lean
- Chemlib/Kinetics/ReactionNetworkClass.lean
- Chemlib/Kinetics/StoichiometryBridge.lean
- Chemlib/Meta/Attributes.lean
- Chemlib/Meta/Basic.lean
- Chemlib/Meta/DimEq.lean
- Chemlib/Meta/DomainSimpSets.lean
- Chemlib/Meta/MaxwellTactics.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/Meta/StoichTactics.lean
- Chemlib/Meta/ThermoTactics.lean
- Chemlib/StatisticalMechanics/BoltzmannGibbs.lean
- Chemlib/StatisticalMechanics/CanonicalInterface.lean
- Chemlib/StatisticalMechanics/CanonicalSystem.lean
- Chemlib/StatisticalMechanics/Ensemble.lean
- Chemlib/StatisticalMechanics/FinsetEnsemble.lean
- Chemlib/StatisticalMechanics/HarmonicOscillatorEnsemble.lean
- Chemlib/StatisticalMechanics/IsingChain.lean
- Chemlib/StatisticalMechanics/MeanFieldMagnetization.lean
- Chemlib/StatisticalMechanics/MicrocanonicalEnsemble.lean
- Chemlib/SurfaceAndCatalysis/IsothermInterface.lean
- Chemlib/SurfaceAndCatalysis/LangmuirIsotherm.lean
- Chemlib/Thermodynamics/ChemicalEquilibrium.lean
- Chemlib/Thermodynamics/ChemicalEquilibrium/Basic.lean
- Chemlib/Thermodynamics/ChemicalPotential.lean
- Chemlib/Thermodynamics/EquationOfStateClass.lean
- Chemlib/Thermodynamics/EquationOfStateInterface.lean
- Chemlib/Thermodynamics/GibbsHelmholtz.lean
- Chemlib/Thermodynamics/MaxwellRelations.lean
- Chemlib/Thermodynamics/OpenThermodynamics.lean
- Chemlib/Thermodynamics/PhaseClass.lean
- Chemlib/Thermodynamics/StoichiometryBridge.lean
- Chemlib/Thermodynamics/VanDerWaals.lean
- FormalChem/StatisticalMechanics/LandauTheory.lean
- FormalChem/StatisticalMechanics/LatticeGas.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 2744cdb3be51204ff4f75c55949cd2f047e157f0
review_date: '2026-12-29'
scope: independent dual-blind semantic re-audit after the Lean v4.36.0 -> v4.37.1 and chemlib v0.33.1 -> v0.34.1 dependency
  migration at 7a218e6e
derived_status: fresh
supersedes: SA-M5-W33-LandauTheory-v6
auditors:
  claude_sonnet_5_5: verified_with_caveats
  minimax_m4: verified_with_caveats
verdict: verified_with_caveats
caveats:
- Models continuous second-order phase transitions with a scalar real order parameter and a quartic Landau expansion (constant
  positive quartic term and linear temperature dependence of the quadratic term), excluding sixth-order terms, first-order
  transitions, and spatial fluctuations.
- The reference free energy is constant, so entropy and heat capacity represent only the ordering contribution and the heat-capacity
  jump is formulated via one-sided limits at the transition.
provenance:
  generating_model_family: openai
  independent_of_author: true
  review_commit: 2744cdb3be51204ff4f75c55949cd2f047e157f0
notes: Post-migration re-audit at 2744cdb3 of migration commit 7a218e6e (Lean v4.36.0 -> v4.37.1, chemlib v0.33.1 -> v0.34.1).
  Owns 0 of the 72 changed statement fingerprints.
audited_declarations_count: 29
audited_declarations:
- FormalChem.StatisticalMechanics.LandauTheory.freeEnergy_hasDerivAt
- FormalChem.StatisticalMechanics.LandauTheory.freeEnergy_curvature
- FormalChem.StatisticalMechanics.LandauTheory.equilibrium_iff
- FormalChem.StatisticalMechanics.LandauTheory.zero_unique_iff
- FormalChem.StatisticalMechanics.LandauTheory.nonzero_equilibrium_iff
- FormalChem.StatisticalMechanics.LandauTheory.origin_unstable
- FormalChem.StatisticalMechanics.LandauTheory.origin_stable
- FormalChem.StatisticalMechanics.LandauTheory.ordered_curvature
- FormalChem.StatisticalMechanics.LandauTheory.minimum_attained
- FormalChem.StatisticalMechanics.LandauTheory.equilibrium_magnitude
- FormalChem.StatisticalMechanics.LandauTheory.temperature_phase_iff
- FormalChem.StatisticalMechanics.LandauTheory.order_parameter_scaling
- FormalChem.StatisticalMechanics.LandauTheory.continuous_transition
- FormalChem.StatisticalMechanics.LandauTheory.minimumEnergy_hasDerivAt
- FormalChem.StatisticalMechanics.LandauTheory.entropy_continuous
- FormalChem.StatisticalMechanics.LandauTheory.heatCapacity_off_critical
- FormalChem.StatisticalMechanics.LandauTheory.heatCapacity_jump
- FormalChem.StatisticalMechanics.LandauTheory.heatCapacity_discontinuous
- FormalChem.StatisticalMechanics.LandauTheory.susceptibility_above
- FormalChem.StatisticalMechanics.LandauTheory.susceptibility_below
- FormalChem.StatisticalMechanics.LandauTheory.susceptibility_ratio
- FormalChem.StatisticalMechanics.LandauTheory.critical_isotherm
- FormalChem.StatisticalMechanics.LandauTheory.rushbrooke_scaling
- FormalChem.StatisticalMechanics.LandauTheory.weiss_quartic_expansion
- FormalChem.StatisticalMechanics.LandauTheory.weiss_critical_coefficients
- FormalChem.StatisticalMechanics.LandauTheory.weiss_heatCapacity_jump
- FormalChem.StatisticalMechanics.LandauTheory.weiss_scaling_amplitudes
- FormalChem.StatisticalMechanics.LandauTheory.weiss_equilibrium_heatCapacity_jump
- FormalChem.StatisticalMechanics.LandauTheory.lattice_ordered_minimum
```

### `SA-M5-W33-ReptationDynamics-v9`

```yaml
record_id: SA-M5-W33-ReptationDynamics-v9
audit_kind: catalog_entry
entry_id: M5-W33-ReptationDynamics
module: FormalChem/PolymerAndSoftMatter/ReptationDynamics.lean
watched_files:
- Chemlib/Dynamics/Flow.lean
- Chemlib/Dynamics/FlowClass.lean
- Chemlib/Foundations/DimensionalChemistry.lean
- Chemlib/Foundations/LinearTransportClass.lean
- Chemlib/Foundations/Premises.lean
- Chemlib/Foundations/QuantityBridge.lean
- Chemlib/Foundations/StoichiometricSystemClass.lean
- Chemlib/Foundations/Stoichiometry.lean
- Chemlib/Foundations/UnitSystems.lean
- Chemlib/Foundations/Units.lean
- Chemlib/Kinetics/MassAction.lean
- Chemlib/Kinetics/Network.lean
- Chemlib/Kinetics/ReactionNetworkClass.lean
- Chemlib/Meta/Attributes.lean
- Chemlib/Meta/Basic.lean
- Chemlib/Meta/DimEq.lean
- Chemlib/Meta/DomainSimpSets.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/Meta/ThermoTactics.lean
- Chemlib/PolymerAndSoftMatter/FreelyJointedChain.lean
- Chemlib/PolymerAndSoftMatter/GaussianChainSpring.lean
- Chemlib/PolymerAndSoftMatter/RadiusOfGyration.lean
- Chemlib/PolymerAndSoftMatter/RouseDynamics.lean
- Chemlib/PolymerAndSoftMatter/StepGrowth.lean
- Chemlib/StatisticalMechanics/BoltzmannGibbs.lean
- Chemlib/StatisticalMechanics/CanonicalInterface.lean
- FormalChem/PolymerAndSoftMatter/ReptationDynamics.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 2744cdb3be51204ff4f75c55949cd2f047e157f0
review_date: '2026-12-29'
scope: independent dual-blind semantic re-audit after the Lean v4.36.0 -> v4.37.1 and chemlib v0.33.1 -> v0.34.1 dependency
  migration at 7a218e6e
derived_status: fresh
supersedes: SA-M5-W33-ReptationDynamics-v8
auditors:
  claude_sonnet_5_5: verified_with_caveats
  minimax_m4: verified_with_caveats
verdict: verified_with_caveats
caveats:
- Models a monodisperse Gaussian chain reptating in a fixed tube with additive friction and absorbing ends; constraint release,
  tube dilation, and polydispersity are excluded.
- Center-of-mass diffusivity treats tube renewal as one 3D random-walk step whose prefactor depends on the renewal-time convention
  (first Dirichlet mode versus mean-square crossing time), and the finite-Z contour-length slope applies to the specified
  phenomenological correction with Z > c^2.
- 'Post-migration statement types substitute Chemlib.PolymerAndSoftMatter.GaussianChainSpring.ModelAssumptions -> Chemlib.PolymerAndSoftMatter.GaussianChainSpring.GaussianChainModel
  for the retired chemlib@v0.32.0 names. Every substituted structure is a field-for-field rename, and FormalChemTest/MigrationV100Transport.lean
  proves the locked declaration type at both endpoints: scripts/replay_transport.py verifies at both pinned commits that the
  transport left-hand side is byte-identical to the pre-migration declaration type AST and that the right-hand side equals
  the post-migration type, using only propext, Classical.choice and Quot.sound and with no path from the proof term to the
  migrated conclusion. Downstream consumers of these declarations must adopt the new spellings.'
provenance:
  generating_model_family: openai
  independent_of_author: true
  review_commit: 2744cdb3be51204ff4f75c55949cd2f047e157f0
notes: 'Post-migration re-audit at 2744cdb3 of migration commit 7a218e6e (Lean v4.36.0 -> v4.37.1, chemlib v0.33.1 -> v0.34.1).
  Owns 0 of the 72 changed statement fingerprints. Changed local file(s): FormalChem/PolymerAndSoftMatter/ReptationDynamics.lean.
  Module(s) touched by the migration commit with proof-only edits; statement kernel fingerprints unchanged.'
audited_declarations_count: 37
audited_declarations:
- FormalChem.PolymerAndSoftMatter.ReptationDynamics.strand_mesh
- FormalChem.PolymerAndSoftMatter.ReptationDynamics.primitive_path
- FormalChem.PolymerAndSoftMatter.ReptationDynamics.tube_diffusion_from_rouse
- FormalChem.PolymerAndSoftMatter.ReptationDynamics.renewal_cubic
- FormalChem.PolymerAndSoftMatter.ReptationDynamics.scaling_renewal_cubic
- FormalChem.PolymerAndSoftMatter.ReptationDynamics.discrete_rouse_limit
- FormalChem.PolymerAndSoftMatter.ReptationDynamics.renewal_eq_three_strands_rouse
- FormalChem.PolymerAndSoftMatter.ReptationDynamics.discrete_rouse_to_renewal
- FormalChem.PolymerAndSoftMatter.ReptationDynamics.gaussian_step_diffusion
- FormalChem.PolymerAndSoftMatter.ReptationDynamics.terminal_step_diffusion
- FormalChem.PolymerAndSoftMatter.ReptationDynamics.terminal_step_ratio
- FormalChem.PolymerAndSoftMatter.ReptationDynamics.terminal_step_slower_iff
- FormalChem.PolymerAndSoftMatter.ReptationDynamics.crossing_step_diffusion
- FormalChem.PolymerAndSoftMatter.ReptationDynamics.crossing_step_inverse_square
- FormalChem.PolymerAndSoftMatter.ReptationDynamics.crossing_step_slower
- FormalChem.PolymerAndSoftMatter.ReptationDynamics.odd_inverse_square
- FormalChem.PolymerAndSoftMatter.ReptationDynamics.odd_inverse_fourth
- FormalChem.PolymerAndSoftMatter.ReptationDynamics.survival_series
- FormalChem.PolymerAndSoftMatter.ReptationDynamics.survival_initial
- FormalChem.PolymerAndSoftMatter.ReptationDynamics.survival_strictAnti
- FormalChem.PolymerAndSoftMatter.ReptationDynamics.survival_exp_bound
- FormalChem.PolymerAndSoftMatter.ReptationDynamics.survival_tendsto_zero
- FormalChem.PolymerAndSoftMatter.ReptationDynamics.viscosity_integral
- FormalChem.PolymerAndSoftMatter.ReptationDynamics.viscosity_cubic
- FormalChem.PolymerAndSoftMatter.ReptationDynamics.corrected_viscosity
- FormalChem.PolymerAndSoftMatter.ReptationDynamics.clf_log_slope
- FormalChem.PolymerAndSoftMatter.ReptationDynamics.clf_exponent_gt_three
- FormalChem.PolymerAndSoftMatter.ReptationDynamics.clf_exponent_strictAnti
- FormalChem.PolymerAndSoftMatter.ReptationDynamics.clf_exponent_limit
- FormalChem.PolymerAndSoftMatter.ReptationDynamics.worked_example
- FormalChem.PolymerAndSoftMatter.ReptationDynamics.initial_interior
- FormalChem.PolymerAndSoftMatter.ReptationDynamics.tube_heat_equation
- FormalChem.PolymerAndSoftMatter.ReptationDynamics.absorbing_ends
- FormalChem.PolymerAndSoftMatter.ReptationDynamics.uniform_sine_coefficient
- FormalChem.PolymerAndSoftMatter.ReptationDynamics.amplitude_from_initial_projection
- FormalChem.PolymerAndSoftMatter.ReptationDynamics.survival_is_spatial_average
- FormalChem.PolymerAndSoftMatter.ReptationDynamics.uniform_initial_trace
```

### `SA-M5-W33-SemiconductorCarriers-v10`

```yaml
record_id: SA-M5-W33-SemiconductorCarriers-v10
audit_kind: catalog_entry
entry_id: M5-W33-SemiconductorCarriers
module: FormalChem/MaterialsAndSolidState/SemiconductorCarriers.lean
watched_files:
- Chemlib/Bridges/StoichiometricSystemInterface.lean
- Chemlib/ChemicalEngineering/ConsecutiveReactions.lean
- Chemlib/ChemicalEngineering/ConversionSelectivity.lean
- Chemlib/ChemicalEngineering/DimensionalTransport.lean
- Chemlib/ChemicalEngineering/FickDiffusion.lean
- Chemlib/ChemicalEngineering/Transport.lean
- Chemlib/Composition/OpenNetworks.lean
- Chemlib/Composition/PetriNet.lean
- Chemlib/Composition/StoichiometricMonoid.lean
- Chemlib/Dynamics/Flow.lean
- Chemlib/Dynamics/FlowClass.lean
- Chemlib/Foundations/ChemicalSystemClass.lean
- Chemlib/Foundations/DimensionalChemistry.lean
- Chemlib/Foundations/LinearTransportClass.lean
- Chemlib/Foundations/Premises.lean
- Chemlib/Foundations/QuantityBridge.lean
- Chemlib/Foundations/StoichiometricSystemClass.lean
- Chemlib/Foundations/Stoichiometry.lean
- Chemlib/Foundations/UnitSystems.lean
- Chemlib/Foundations/Units.lean
- Chemlib/Kinetics/ActivatedRateInterface.lean
- Chemlib/Kinetics/ArrheniusLaw.lean
- Chemlib/Kinetics/MassAction.lean
- Chemlib/Kinetics/Network.lean
- Chemlib/Kinetics/ReactionNetworkClass.lean
- Chemlib/Kinetics/StoichiometryBridge.lean
- Chemlib/MaterialsAndSolidState/DulongPetit.lean
- Chemlib/MaterialsAndSolidState/DulongPetit/Basic.lean
- Chemlib/MaterialsAndSolidState/SolidStateDiffusion.lean
- Chemlib/Meta/Attributes.lean
- Chemlib/Meta/Basic.lean
- Chemlib/Meta/DimEq.lean
- Chemlib/Meta/DomainSimpSets.lean
- Chemlib/Meta/MaxwellTactics.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/Meta/StoichTactics.lean
- Chemlib/Meta/ThermoTactics.lean
- Chemlib/StatisticalMechanics/BoltzmannGibbs.lean
- Chemlib/StatisticalMechanics/CanonicalInterface.lean
- Chemlib/StatisticalMechanics/Equipartition.lean
- Chemlib/StatisticalMechanics/MicrocanonicalEnsemble.lean
- Chemlib/Thermodynamics/ChemicalEquilibrium.lean
- Chemlib/Thermodynamics/ChemicalEquilibrium/Basic.lean
- Chemlib/Thermodynamics/ChemicalPotential.lean
- Chemlib/Thermodynamics/EquationOfStateClass.lean
- Chemlib/Thermodynamics/EquationOfStateInterface.lean
- Chemlib/Thermodynamics/GibbsHelmholtz.lean
- Chemlib/Thermodynamics/MaxwellRelations.lean
- Chemlib/Thermodynamics/OpenThermodynamics.lean
- Chemlib/Thermodynamics/PhaseClass.lean
- Chemlib/Thermodynamics/StoichiometryBridge.lean
- Chemlib/Thermodynamics/VanDerWaals.lean
- FormalChem/MaterialsAndSolidState/DrudeConductivity.lean
- FormalChem/MaterialsAndSolidState/SemiconductorCarriers.lean
- FormalChem/StatisticalMechanics/FermiGas.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 2744cdb3be51204ff4f75c55949cd2f047e157f0
review_date: '2026-12-29'
scope: independent dual-blind semantic re-audit after the Lean v4.36.0 -> v4.37.1 and chemlib v0.33.1 -> v0.34.1 dependency
  migration at 7a218e6e
derived_status: fresh
supersedes: SA-M5-W33-SemiconductorCarriers-v9
auditors:
  claude_sonnet_5_5: verified_with_caveats
  minimax_m4: verified_with_caveats
verdict: verified_with_caveats
caveats:
- Three-dimensional parabolic bands with two spin states, fixed effective masses and a positive gap.
- Classical Boltzmann statistics at a common Fermi level, that is the non-degenerate limit.
- Charge neutrality assumes fully ionised donors and acceptors, and transport uses independent Drude channels with fixed mobilities.
provenance:
  generating_model_family: openai
  independent_of_author: true
  review_commit: 2744cdb3be51204ff4f75c55949cd2f047e157f0
notes: 'Post-migration re-audit at 2744cdb3 of migration commit 7a218e6e (Lean v4.36.0 -> v4.37.1, chemlib v0.33.1 -> v0.34.1).
  Owns 0 of the 72 changed statement fingerprints. Changed local file(s): FormalChem/StatisticalMechanics/FermiGas.lean.'
audited_declarations_count: 25
audited_declarations:
- FormalChem.MaterialsAndSolidState.SemiconductorCarriers.bandDOS_eq
- FormalChem.MaterialsAndSolidState.SemiconductorCarriers.relative_boltzmann_weight
- FormalChem.MaterialsAndSolidState.SemiconductorCarriers.sqrt_boltzmann_integral
- FormalChem.MaterialsAndSolidState.SemiconductorCarriers.electronDensity_eq
- FormalChem.MaterialsAndSolidState.SemiconductorCarriers.holeDensity_eq
- FormalChem.MaterialsAndSolidState.SemiconductorCarriers.carrier_integrability
- FormalChem.MaterialsAndSolidState.SemiconductorCarriers.intrinsicDensity_pos
- FormalChem.MaterialsAndSolidState.SemiconductorCarriers.intrinsicDensity_sq
- FormalChem.MaterialsAndSolidState.SemiconductorCarriers.mass_action
- FormalChem.MaterialsAndSolidState.SemiconductorCarriers.intrinsic_level_iff
- FormalChem.MaterialsAndSolidState.SemiconductorCarriers.intrinsic_level_midgap_iff
- FormalChem.MaterialsAndSolidState.SemiconductorCarriers.intrinsic_level_shifts
- FormalChem.MaterialsAndSolidState.SemiconductorCarriers.carriers_at_intrinsic_level
- FormalChem.MaterialsAndSolidState.SemiconductorCarriers.intrinsic_strictMonoOn
- FormalChem.MaterialsAndSolidState.SemiconductorCarriers.intrinsic_activation_limit
- FormalChem.MaterialsAndSolidState.SemiconductorCarriers.intrinsic_zero_temperature
- FormalChem.MaterialsAndSolidState.SemiconductorCarriers.doped_pos
- FormalChem.MaterialsAndSolidState.SemiconductorCarriers.doped_pair
- FormalChem.MaterialsAndSolidState.SemiconductorCarriers.charge_neutrality_iff
- FormalChem.MaterialsAndSolidState.SemiconductorCarriers.doping_order
- FormalChem.MaterialsAndSolidState.SemiconductorCarriers.extrinsic_error
- FormalChem.MaterialsAndSolidState.SemiconductorCarriers.extrinsic_limit
- FormalChem.MaterialsAndSolidState.SemiconductorCarriers.conductivity_from_drude
- FormalChem.MaterialsAndSolidState.SemiconductorCarriers.conductivity_minimum
- FormalChem.MaterialsAndSolidState.SemiconductorCarriers.silicon_like_witness
```

### `SA-M5-W33-UnderwoodReflux-v6`

```yaml
record_id: SA-M5-W33-UnderwoodReflux-v6
audit_kind: catalog_entry
entry_id: M5-W33-UnderwoodReflux
module: FormalChem/ChemicalEngineering/UnderwoodReflux.lean
watched_files:
- Chemlib/Bridges/StoichiometricSystemInterface.lean
- Chemlib/ChemicalEngineering/BubbleDewPoint.lean
- Chemlib/ChemicalEngineering/ConsecutiveReactions.lean
- Chemlib/ChemicalEngineering/ConversionSelectivity.lean
- Chemlib/Composition/OpenNetworks.lean
- Chemlib/Composition/PetriNet.lean
- Chemlib/Composition/StoichiometricMonoid.lean
- Chemlib/Dynamics/Flow.lean
- Chemlib/Dynamics/FlowClass.lean
- Chemlib/Foundations/ChemicalSystemClass.lean
- Chemlib/Foundations/ChemicalSystemModels.lean
- Chemlib/Foundations/DimensionalChemistry.lean
- Chemlib/Foundations/LinearTransportClass.lean
- Chemlib/Foundations/Premises.lean
- Chemlib/Foundations/QuantityBridge.lean
- Chemlib/Foundations/StoichiometricSystemClass.lean
- Chemlib/Foundations/Stoichiometry.lean
- Chemlib/Foundations/UnitSystems.lean
- Chemlib/Foundations/Units.lean
- Chemlib/Kinetics/MassAction.lean
- Chemlib/Kinetics/Network.lean
- Chemlib/Kinetics/ReactionNetworkClass.lean
- Chemlib/Kinetics/StoichiometryBridge.lean
- Chemlib/Meta/Attributes.lean
- Chemlib/Meta/Basic.lean
- Chemlib/Meta/DimEq.lean
- Chemlib/Meta/DomainSimpSets.lean
- Chemlib/Meta/MaxwellTactics.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/Meta/StoichTactics.lean
- Chemlib/Meta/ThermoTactics.lean
- Chemlib/Meta/UnitConvertTactics.lean
- Chemlib/Thermodynamics/ActivityCoefficients.lean
- Chemlib/Thermodynamics/ChemicalEquilibrium.lean
- Chemlib/Thermodynamics/ChemicalEquilibrium/Basic.lean
- Chemlib/Thermodynamics/ChemicalPotential.lean
- Chemlib/Thermodynamics/EquationOfStateClass.lean
- Chemlib/Thermodynamics/EquationOfStateInterface.lean
- Chemlib/Thermodynamics/GibbsDuhem.lean
- Chemlib/Thermodynamics/GibbsHelmholtz.lean
- Chemlib/Thermodynamics/IdealSolutionMixing.lean
- Chemlib/Thermodynamics/MaxwellRelations.lean
- Chemlib/Thermodynamics/OpenThermodynamics.lean
- Chemlib/Thermodynamics/PhaseClass.lean
- Chemlib/Thermodynamics/SolutionMixtures.lean
- Chemlib/Thermodynamics/StoichiometryBridge.lean
- Chemlib/Thermodynamics/VanDerWaals.lean
- FormalChem/ChemicalEngineering/McCabeThiele.lean
- FormalChem/ChemicalEngineering/Separations.lean
- FormalChem/ChemicalEngineering/UnderwoodReflux.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 2744cdb3be51204ff4f75c55949cd2f047e157f0
review_date: '2026-12-29'
scope: independent dual-blind semantic re-audit after the Lean v4.36.0 -> v4.37.1 and chemlib v0.33.1 -> v0.34.1 dependency
  migration at 7a218e6e
derived_status: fresh
supersedes: SA-M5-W33-UnderwoodReflux-v5
auditors:
  claude_sonnet_5_5: verified_with_caveats
  minimax_m4: verified_with_caveats
verdict: verified_with_caveats
caveats:
- A single feed of quality q with constant relative volatilities and constant molar overflow.
- Components with equal volatilities are grouped, and no volatility lies between the heavy and light keys.
- Distillate fractions are nonnegative and sum to one, so the second Underwood equation is evaluated at an active key interval.
provenance:
  generating_model_family: openai
  independent_of_author: true
  review_commit: 2744cdb3be51204ff4f75c55949cd2f047e157f0
notes: Post-migration re-audit at 2744cdb3 of migration commit 7a218e6e (Lean v4.36.0 -> v4.37.1, chemlib v0.33.1 -> v0.34.1).
  Owns 0 of the 72 changed statement fingerprints.
audited_declarations_count: 29
audited_declarations:
- FormalChem.ChemicalEngineering.UnderwoodReflux.sum_strictMonoOn
- FormalChem.ChemicalEngineering.UnderwoodReflux.feed_strictMonoOn
- FormalChem.ChemicalEngineering.UnderwoodReflux.feed_tendsto_atBot
- FormalChem.ChemicalEngineering.UnderwoodReflux.feed_tendsto_atTop
- FormalChem.ChemicalEngineering.UnderwoodReflux.existsUnique_root
- FormalChem.ChemicalEngineering.UnderwoodReflux.root_spec
- FormalChem.ChemicalEngineering.UnderwoodReflux.root_strictAnti
- FormalChem.ChemicalEngineering.UnderwoodReflux.polynomial_eq_zero_iff
- FormalChem.ChemicalEngineering.UnderwoodReflux.reflux_equation
- FormalChem.ChemicalEngineering.UnderwoodReflux.root_of_section_balances
- FormalChem.ChemicalEngineering.UnderwoodReflux.reflux_of_rectifying_mode
- FormalChem.ChemicalEngineering.UnderwoodReflux.physical_reflux_bound_iff
- FormalChem.ChemicalEngineering.UnderwoodReflux.active_root_feasible
- FormalChem.ChemicalEngineering.UnderwoodReflux.stripping_vapor_nonneg_of_liquid_feed
- FormalChem.ChemicalEngineering.UnderwoodReflux.minReflux_nonneg_iff
- FormalChem.ChemicalEngineering.UnderwoodReflux.sharp_split_nonneg
- FormalChem.ChemicalEngineering.UnderwoodReflux.minReflux_strictAnti_quality
- FormalChem.ChemicalEngineering.UnderwoodReflux.minReflux_enrich
- FormalChem.ChemicalEngineering.UnderwoodReflux.minReflux_strictMono_purity
- FormalChem.ChemicalEngineering.UnderwoodReflux.tendsto_minReflux_feed
- FormalChem.ChemicalEngineering.UnderwoodReflux.tendsto_physicalReflux_zero
- FormalChem.ChemicalEngineering.UnderwoodReflux.binary_root_liquid
- FormalChem.ChemicalEngineering.UnderwoodReflux.binary_reflux_liquid
- FormalChem.ChemicalEngineering.UnderwoodReflux.binary_eq_mccabeThiele
- FormalChem.ChemicalEngineering.UnderwoodReflux.binary_pure_reflux
- FormalChem.ChemicalEngineering.UnderwoodReflux.tendsto_binary_pure_reflux
- FormalChem.ChemicalEngineering.UnderwoodReflux.binary_example
- FormalChem.ChemicalEngineering.UnderwoodReflux.ternary_example
- FormalChem.ChemicalEngineering.UnderwoodReflux.modelAssumptions_nonempty
```

### `SA-M5-W33-ZimmDynamics-v9`

```yaml
record_id: SA-M5-W33-ZimmDynamics-v9
audit_kind: catalog_entry
entry_id: M5-W33-ZimmDynamics
module: FormalChem/PolymerAndSoftMatter/ZimmDynamics.lean
watched_files:
- Chemlib/Dynamics/Flow.lean
- Chemlib/Dynamics/FlowClass.lean
- Chemlib/Foundations/DimensionalChemistry.lean
- Chemlib/Foundations/LinearTransportClass.lean
- Chemlib/Foundations/Premises.lean
- Chemlib/Foundations/QuantityBridge.lean
- Chemlib/Foundations/StoichiometricSystemClass.lean
- Chemlib/Foundations/Stoichiometry.lean
- Chemlib/Foundations/UnitSystems.lean
- Chemlib/Foundations/Units.lean
- Chemlib/Kinetics/MassAction.lean
- Chemlib/Kinetics/Network.lean
- Chemlib/Kinetics/ReactionNetworkClass.lean
- Chemlib/Meta/Attributes.lean
- Chemlib/Meta/Basic.lean
- Chemlib/Meta/DimEq.lean
- Chemlib/Meta/DomainSimpSets.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/Meta/ThermoTactics.lean
- Chemlib/PolymerAndSoftMatter/FreelyJointedChain.lean
- Chemlib/PolymerAndSoftMatter/GaussianChainSpring.lean
- Chemlib/PolymerAndSoftMatter/RadiusOfGyration.lean
- Chemlib/PolymerAndSoftMatter/RouseDynamics.lean
- Chemlib/PolymerAndSoftMatter/StepGrowth.lean
- Chemlib/StatisticalMechanics/BoltzmannGibbs.lean
- Chemlib/StatisticalMechanics/CanonicalInterface.lean
- FormalChem/PolymerAndSoftMatter/ZimmDynamics.lean
- FormalChem/PolymerAndSoftMatter/ZimmDynamics/Hydrodynamics.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 2744cdb3be51204ff4f75c55949cd2f047e157f0
review_date: '2026-12-29'
scope: independent dual-blind semantic re-audit after the Lean v4.36.0 -> v4.37.1 and chemlib v0.33.1 -> v0.34.1 dependency
  migration at 7a218e6e
derived_status: fresh
supersedes: SA-M5-W33-ZimmDynamics-v8
auditors:
  claude_sonnet_5_5: verified_with_caveats
  minimax_m4: verified_with_caveats
verdict: verified_with_caveats
caveats:
- Uses preaveraged isotropic Oseen mobility and continuum cosine-mode scaling approximations rather than exact simultaneous
  diagonalization of finite hydrodynamic and connectivity matrices.
- Models a single dilute unentangled chain with independent equally weighted Maxwell stress modes decaying at twice the coordinate
  rate; Kirkwood diffusivity is the short-time coefficient including self friction, and infinite-mode integrated results require
  nu > 1/3.
- 'Post-migration statement types substitute Chemlib.PolymerAndSoftMatter.GaussianChainSpring.ModelAssumptions -> Chemlib.PolymerAndSoftMatter.GaussianChainSpring.GaussianChainModel
  for the retired chemlib@v0.32.0 names. Every substituted structure is a field-for-field rename, and FormalChemTest/MigrationV100Transport.lean
  proves the locked declaration type at both endpoints: scripts/replay_transport.py verifies at both pinned commits that the
  transport left-hand side is byte-identical to the pre-migration declaration type AST and that the right-hand side equals
  the post-migration type, using only propext, Classical.choice and Quot.sound and with no path from the proof term to the
  migrated conclusion. Downstream consumers of these declarations must adopt the new spellings.'
provenance:
  generating_model_family: openai
  independent_of_author: true
  review_commit: 2744cdb3be51204ff4f75c55949cd2f047e157f0
notes: Post-migration re-audit at 2744cdb3 of migration commit 7a218e6e (Lean v4.36.0 -> v4.37.1, chemlib v0.33.1 -> v0.34.1).
  Owns 0 of the 72 changed statement fingerprints.
audited_declarations_count: 46
audited_declarations:
- FormalChem.PolymerAndSoftMatter.ZimmDynamics.center_of_mass_variance
- FormalChem.PolymerAndSoftMatter.ZimmDynamics.kirkwood_formula
- FormalChem.PolymerAndSoftMatter.ZimmDynamics.kirkwood_radius_decomposition
- FormalChem.PolymerAndSoftMatter.ZimmDynamics.kirkwoodDiffusivity_beadMobility
- FormalChem.PolymerAndSoftMatter.ZimmDynamics.contour_radius_scaling
- FormalChem.PolymerAndSoftMatter.ZimmDynamics.gaussian_radius_ratio
- FormalChem.PolymerAndSoftMatter.ZimmDynamics.nondraining_limit
- FormalChem.PolymerAndSoftMatter.ZimmDynamics.stokes_einstein_limit
- FormalChem.PolymerAndSoftMatter.ZimmDynamics.discrete_radius_scaling
- FormalChem.PolymerAndSoftMatter.ZimmDynamics.discrete_diffusion_scaling
- FormalChem.PolymerAndSoftMatter.ZimmDynamics.ZimmModeAssumptions.zimm_spectrum
- FormalChem.PolymerAndSoftMatter.ZimmDynamics.ZimmModeAssumptions.cosine_mode_rate
- FormalChem.PolymerAndSoftMatter.ZimmDynamics.ModelAssumptions.zimm_spectrum
- FormalChem.PolymerAndSoftMatter.ZimmDynamics.ModelAssumptions.cosine_mode_rate
- FormalChem.PolymerAndSoftMatter.ZimmDynamics.ModelAssumptions.longest_time_size
- FormalChem.PolymerAndSoftMatter.ZimmDynamics.ModelAssumptions.longest_mode
- FormalChem.PolymerAndSoftMatter.ZimmDynamics.ZimmModeAssumptions.rouse_ratio_scaling
- FormalChem.PolymerAndSoftMatter.ZimmDynamics.ZimmModeAssumptions.faster_than_rouse
- FormalChem.PolymerAndSoftMatter.ZimmDynamics.ModelAssumptions.rouse_ratio_scaling
- FormalChem.PolymerAndSoftMatter.ZimmDynamics.ModelAssumptions.faster_than_rouse
- FormalChem.PolymerAndSoftMatter.ZimmDynamics.ModelAssumptions.eventually_shorter
- FormalChem.PolymerAndSoftMatter.ZimmDynamics.mode_weights_summable
- FormalChem.PolymerAndSoftMatter.ZimmDynamics.zetaSum_pos
- FormalChem.PolymerAndSoftMatter.ZimmDynamics.integrated_stress
- FormalChem.PolymerAndSoftMatter.ZimmDynamics.intrinsic_viscosity
- FormalChem.PolymerAndSoftMatter.ZimmDynamics.ZimmModeAssumptions.viscosity_mode_sum
- FormalChem.PolymerAndSoftMatter.ZimmDynamics.ZimmViscoelasticAssumptions.viscosity_eq
- FormalChem.PolymerAndSoftMatter.ZimmDynamics.ZimmViscoelasticAssumptions.intrinsic_viscosity_limit
- FormalChem.PolymerAndSoftMatter.ZimmDynamics.ZimmViscoelasticAssumptions.mark_houwink
- FormalChem.PolymerAndSoftMatter.ZimmDynamics.ModelAssumptions.floryFactor_pos
- FormalChem.PolymerAndSoftMatter.ZimmDynamics.ModelAssumptions.flory_fox
- FormalChem.PolymerAndSoftMatter.ZimmDynamics.ModelAssumptions.mark_houwink
- FormalChem.PolymerAndSoftMatter.ZimmDynamics.solvent_exponents
- FormalChem.PolymerAndSoftMatter.ZimmDynamics.worked_example
- FormalChem.PolymerAndSoftMatter.ZimmDynamics.modelAssumptions_nonempty
- FormalChem.PolymerAndSoftMatter.ZimmDynamics.zimmModeAssumptions_nonempty
- FormalChem.PolymerAndSoftMatter.ZimmDynamics.zimmViscoelasticAssumptions_nonempty
- FormalChem.PolymerAndSoftMatter.ZimmDynamics.ModelAssumptions.temperature_pos
- FormalChem.PolymerAndSoftMatter.ZimmDynamics.oseen_preaverage
- FormalChem.PolymerAndSoftMatter.ZimmDynamics.hydrodynamicRadius_pos_of_pairSum_pos
- FormalChem.PolymerAndSoftMatter.ZimmDynamics.fixman_kirkwood_product
- FormalChem.PolymerAndSoftMatter.ZimmDynamics.fixman_kirkwood_inequality
- FormalChem.PolymerAndSoftMatter.ZimmDynamics.fixman_kirkwood_eq_of_uniform_rows
- FormalChem.PolymerAndSoftMatter.ZimmDynamics.fixman_kirkwood_eq_iff_uniform_rows
- FormalChem.PolymerAndSoftMatter.ZimmDynamics.gaussian_inverse_distance
- FormalChem.PolymerAndSoftMatter.ZimmDynamics.pairSum_by_separation
```

### `SA-M5-W34-LatticeGas-v7`

```yaml
record_id: SA-M5-W34-LatticeGas-v7
audit_kind: catalog_entry
entry_id: M5-W34-LatticeGas
module: FormalChem/StatisticalMechanics/LatticeGas.lean
watched_files:
- Chemlib/Bridges/StoichiometricSystemInterface.lean
- Chemlib/ChemicalEngineering/ConsecutiveReactions.lean
- Chemlib/ChemicalEngineering/ConversionSelectivity.lean
- Chemlib/Composition/OpenNetworks.lean
- Chemlib/Composition/PetriNet.lean
- Chemlib/Composition/StoichiometricMonoid.lean
- Chemlib/Dynamics/Flow.lean
- Chemlib/Dynamics/FlowClass.lean
- Chemlib/Dynamics/LogisticGrowth.lean
- Chemlib/Dynamics/ScalarFlows.lean
- Chemlib/Foundations/ChemicalSystemClass.lean
- Chemlib/Foundations/DimensionalChemistry.lean
- Chemlib/Foundations/LinearTransportClass.lean
- Chemlib/Foundations/Premises.lean
- Chemlib/Foundations/QuantityBridge.lean
- Chemlib/Foundations/StoichiometricSystemClass.lean
- Chemlib/Foundations/Stoichiometry.lean
- Chemlib/Foundations/UnitSystems.lean
- Chemlib/Foundations/Units.lean
- Chemlib/Kinetics/MassAction.lean
- Chemlib/Kinetics/Network.lean
- Chemlib/Kinetics/ReactionNetworkClass.lean
- Chemlib/Kinetics/StoichiometryBridge.lean
- Chemlib/Meta/Attributes.lean
- Chemlib/Meta/Basic.lean
- Chemlib/Meta/DimEq.lean
- Chemlib/Meta/DomainSimpSets.lean
- Chemlib/Meta/MaxwellTactics.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/Meta/StoichTactics.lean
- Chemlib/Meta/ThermoTactics.lean
- Chemlib/StatisticalMechanics/BoltzmannGibbs.lean
- Chemlib/StatisticalMechanics/CanonicalInterface.lean
- Chemlib/StatisticalMechanics/CanonicalSystem.lean
- Chemlib/StatisticalMechanics/Ensemble.lean
- Chemlib/StatisticalMechanics/FinsetEnsemble.lean
- Chemlib/StatisticalMechanics/HarmonicOscillatorEnsemble.lean
- Chemlib/StatisticalMechanics/IsingChain.lean
- Chemlib/StatisticalMechanics/MeanFieldMagnetization.lean
- Chemlib/StatisticalMechanics/MicrocanonicalEnsemble.lean
- Chemlib/SurfaceAndCatalysis/IsothermInterface.lean
- Chemlib/SurfaceAndCatalysis/LangmuirIsotherm.lean
- Chemlib/Thermodynamics/ChemicalEquilibrium.lean
- Chemlib/Thermodynamics/ChemicalEquilibrium/Basic.lean
- Chemlib/Thermodynamics/ChemicalPotential.lean
- Chemlib/Thermodynamics/EquationOfStateClass.lean
- Chemlib/Thermodynamics/EquationOfStateInterface.lean
- Chemlib/Thermodynamics/GibbsHelmholtz.lean
- Chemlib/Thermodynamics/MaxwellRelations.lean
- Chemlib/Thermodynamics/OpenThermodynamics.lean
- Chemlib/Thermodynamics/PhaseClass.lean
- Chemlib/Thermodynamics/StoichiometryBridge.lean
- Chemlib/Thermodynamics/VanDerWaals.lean
- FormalChem/StatisticalMechanics/LatticeGas.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 2744cdb3be51204ff4f75c55949cd2f047e157f0
review_date: '2026-12-29'
scope: independent dual-blind semantic re-audit after the Lean v4.36.0 -> v4.37.1 and chemlib v0.33.1 -> v0.34.1 dependency
  migration at 7a218e6e
derived_status: fresh
supersedes: SA-M5-W34-LatticeGas-v6
auditors:
  claude_sonnet_5_5: verified_with_caveats
  minimax_m4: verified_with_caveats
verdict: verified_with_caveats
caveats:
- Finite-graph lattice-gas/Ising partition, coverage, and noninteracting Langmuir identities are exact, whereas the attractive
  coexistence pressure jump and discontinuous isotherm belong to the homogeneous Weiss mean-field variational model rather
  than an exact finite-lattice phase transition.
- Assumes single site occupancy, pairwise nearest-neighbour attraction, and a grand-canonical ideal reservoir; spatial fluctuations,
  inhomogeneity, and longer-range interactions are excluded.
provenance:
  generating_model_family: openai
  independent_of_author: true
  review_commit: 2744cdb3be51204ff4f75c55949cd2f047e157f0
notes: Post-migration re-audit at 2744cdb3 of migration commit 7a218e6e (Lean v4.36.0 -> v4.37.1, chemlib v0.33.1 -> v0.34.1).
  Owns 0 of the 72 changed statement fingerprints.
audited_declarations_count: 29
audited_declarations:
- FormalChem.StatisticalMechanics.LatticeGas.spin_eq
- FormalChem.StatisticalMechanics.LatticeGas.hamiltonian_correspondence
- FormalChem.StatisticalMechanics.LatticeGas.regular_hamiltonian
- FormalChem.StatisticalMechanics.LatticeGas.partition_correspondence
- FormalChem.StatisticalMechanics.LatticeGas.grandPotential_correspondence
- FormalChem.StatisticalMechanics.LatticeGas.coverage_correspondence
- FormalChem.StatisticalMechanics.LatticeGas.independent_partition
- FormalChem.StatisticalMechanics.LatticeGas.independent_coverage
- FormalChem.StatisticalMechanics.LatticeGas.mean_coverage_correspondence
- FormalChem.StatisticalMechanics.LatticeGas.noninteracting_mean
- FormalChem.StatisticalMechanics.LatticeGas.independent_langmuir
- FormalChem.StatisticalMechanics.LatticeGas.langmuir_pressure_law
- FormalChem.StatisticalMechanics.LatticeGas.weiss_iff_frumkin
- FormalChem.StatisticalMechanics.LatticeGas.frumkin_log_odds
- FormalChem.StatisticalMechanics.LatticeGas.frumkin_log_iff
- FormalChem.StatisticalMechanics.LatticeGas.critical_scale
- FormalChem.StatisticalMechanics.LatticeGas.coexistence_field
- FormalChem.StatisticalMechanics.LatticeGas.high_temperature_isotherm
- FormalChem.StatisticalMechanics.LatticeGas.equilibrium_exists
- FormalChem.StatisticalMechanics.LatticeGas.equilibrium_global
- FormalChem.StatisticalMechanics.LatticeGas.equilibrium_selfConsistent
- FormalChem.StatisticalMechanics.LatticeGas.condensation_jump
- FormalChem.StatisticalMechanics.LatticeGas.discontinuous_equilibrium
- FormalChem.StatisticalMechanics.LatticeGas.dimer_partition
- FormalChem.StatisticalMechanics.LatticeGas.dimer_numeric
- FormalChem.StatisticalMechanics.LatticeGas.unit_pressure_jump
- FormalChem.StatisticalMechanics.LatticeGas.modelAssumptions_nonempty
- FormalChem.StatisticalMechanics.LatticeGas.ensemble_independent_partition
- FormalChem.StatisticalMechanics.LatticeGas.independent_grandPotential
```

### `SA-M5-W34-MarkovComposition-v7`

```yaml
record_id: SA-M5-W34-MarkovComposition-v7
audit_kind: catalog_entry
entry_id: M5-W34-MarkovComposition
module: FormalChem/Composition/MarkovComposition.lean
watched_files:
- Chemlib/Composition/OpenNetworks.lean
- Chemlib/Composition/SignalFlowGraphs.lean
- Chemlib/Composition/SignalFlowGraphs/Basic.lean
- Chemlib/Composition/StoichiometricMonoid.lean
- Chemlib/Composition/SymmetricMonoidalNetworks.lean
- Chemlib/Composition/SymmetricMonoidalNetworks/Basic.lean
- Chemlib/Composition/WiringDiagrams.lean
- Chemlib/Dynamics/DetailedBalance.lean
- Chemlib/Dynamics/Flow.lean
- Chemlib/Dynamics/FlowClass.lean
- Chemlib/Dynamics/LinearSystems.lean
- Chemlib/Foundations/DimensionalChemistry.lean
- Chemlib/Foundations/DirectedMatrixTree.lean
- Chemlib/Foundations/LinearTransportClass.lean
- Chemlib/Foundations/MatrixTree.lean
- Chemlib/Foundations/PerronFrobenius.lean
- Chemlib/Foundations/Premises.lean
- Chemlib/Foundations/QuantityBridge.lean
- Chemlib/Foundations/StoichiometricSystemClass.lean
- Chemlib/Foundations/Stoichiometry.lean
- Chemlib/Foundations/UnitSystems.lean
- Chemlib/Foundations/Units.lean
- Chemlib/Kinetics/MassAction.lean
- Chemlib/Kinetics/Network.lean
- Chemlib/Kinetics/ReactionNetworkClass.lean
- Chemlib/Meta/Attributes.lean
- Chemlib/Meta/Basic.lean
- Chemlib/Meta/DimEq.lean
- Chemlib/Meta/DomainSimpSets.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/Meta/StoichTactics.lean
- FormalChem/Composition/HypergraphCategory.lean
- FormalChem/Composition/MarkovComposition.lean
- FormalChem/Composition/MarkovComposition/Processes.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 2744cdb3be51204ff4f75c55949cd2f047e157f0
review_date: '2026-12-29'
scope: independent dual-blind semantic re-audit after the Lean v4.36.0 -> v4.37.1 and chemlib v0.33.1 -> v0.34.1 dependency
  migration at 7a218e6e
derived_status: fresh
supersedes: SA-M5-W34-MarkovComposition-v6
auditors:
  claude_sonnet_5_5: verified_with_caveats
  minimax_m4: verified_with_caveats
verdict: verified_with_caveats
caveats:
- Models finite-state time-independent real continuous-time generators whose open-system semantics records steady-state boundary
  populations and signed currents as a linear relation rather than transient evolution.
- Reversibility and dissipation results require an explicitly supplied strictly positive reference weight satisfying pairwise
  detailed balance; probability normalization, nonnegativity, and irreducibility are not imposed.
provenance:
  generating_model_family: openai
  independent_of_author: true
  review_commit: 2744cdb3be51204ff4f75c55949cd2f047e157f0
notes: 'Post-migration re-audit at 2744cdb3 of migration commit 7a218e6e (Lean v4.36.0 -> v4.37.1, chemlib v0.33.1 -> v0.34.1).
  Owns 0 of the 72 changed statement fingerprints. Changed local file(s): FormalChem/Composition/MarkovComposition/Processes.lean.
  Module(s) touched by the migration commit with proof-only edits; statement kernel fingerprints unchanged.'
audited_declarations_count: 31
audited_declarations:
- FormalChem.Composition.MarkovComposition.serial_detailed_balance
- FormalChem.Composition.MarkovComposition.blackBox_reciprocity
- FormalChem.Composition.MarkovComposition.blackBox_dissipation
- FormalChem.Composition.MarkovComposition.iso_matrix
- FormalChem.Composition.MarkovComposition.iso_wiring
- FormalChem.Composition.MarkovComposition.wiring_serial
- FormalChem.Composition.MarkovComposition.wiring_parallel
- FormalChem.Composition.MarkovComposition.blackBox_iso
- FormalChem.Composition.MarkovComposition.composite_boundary_laws
- FormalChem.Composition.MarkovComposition.Example.edge_reversible
- FormalChem.Composition.MarkovComposition.Example.chain_reversible
- FormalChem.Composition.MarkovComposition.Example.chain_generator
- FormalChem.Composition.MarkovComposition.Example.chain_equilibrium
- FormalChem.Composition.MarkovComposition.Example.normalized_chain_equilibrium
- FormalChem.Composition.MarkovComposition.Example.chain_blackBox
- FormalChem.Composition.MarkovComposition.diagonal_rate
- FormalChem.Composition.MarkovComposition.transport_entry
- FormalChem.Composition.MarkovComposition.identify
- FormalChem.Composition.MarkovComposition.glue_unique
- FormalChem.Composition.MarkovComposition.serial_action
- FormalChem.Composition.MarkovComposition.parallel_action
- FormalChem.Composition.MarkovComposition.parallel_generator
- FormalChem.Composition.MarkovComposition.steady_iff
- FormalChem.Composition.MarkovComposition.serial_steady_iff
- FormalChem.Composition.MarkovComposition.steady_glue_unique
- FormalChem.Composition.MarkovComposition.closed_equilibrium_iff
- FormalChem.Composition.MarkovComposition.mem_blackBox
- FormalChem.Composition.MarkovComposition.blackBox_serial
- FormalChem.Composition.MarkovComposition.blackBox_identity
- FormalChem.Composition.MarkovComposition.parallel_steady_iff
- FormalChem.Composition.MarkovComposition.blackBox_parallel
```

### `SA-M5-W34-PassiveNetworks-v7`

```yaml
record_id: SA-M5-W34-PassiveNetworks-v7
audit_kind: catalog_entry
entry_id: M5-W34-PassiveNetworks
module: FormalChem/Composition/PassiveNetworks.lean
watched_files:
- Chemlib/Composition/SignalFlowGraphs.lean
- Chemlib/Composition/SignalFlowGraphs/Basic.lean
- Chemlib/Composition/WiringDiagrams.lean
- Chemlib/Foundations/LinearTransportClass.lean
- Chemlib/Foundations/Premises.lean
- Chemlib/Foundations/QuantityBridge.lean
- Chemlib/Foundations/Stoichiometry.lean
- Chemlib/Foundations/UnitSystems.lean
- Chemlib/Foundations/Units.lean
- Chemlib/Meta/Attributes.lean
- Chemlib/Meta/Basic.lean
- Chemlib/Meta/DimEq.lean
- Chemlib/Meta/DomainSimpSets.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/Meta/StoichTactics.lean
- FormalChem/Composition/GraphicalLinearAlgebra.lean
- FormalChem/Composition/GraphicalLinearAlgebra/Diagrams.lean
- FormalChem/Composition/PassiveNetworks.lean
- FormalChem/Composition/PassiveNetworks/Circuit.lean
- FormalChem/Composition/PassiveNetworks/Dirichlet.lean
- FormalChem/Composition/PassiveNetworks/RLGraph.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 2744cdb3be51204ff4f75c55949cd2f047e157f0
review_date: '2026-12-29'
scope: independent dual-blind semantic re-audit after the Lean v4.36.0 -> v4.37.1 and chemlib v0.33.1 -> v0.34.1 dependency
  migration at 7a218e6e
derived_status: fresh
supersedes: SA-M5-W34-PassiveNetworks-v6
auditors:
  claude_sonnet_5_5: verified_with_caveats
  minimax_m4: verified_with_caveats
verdict: verified_with_caveats
caveats:
- Models finite linear time-invariant resistive or positive-semidefinite Gram networks and single-frequency sinusoidal steady-state
  series RL networks using RMS phasors; capacitors, nonlinear/time-varying elements, and transient or broadband response are
  outside scope.
- Internal potentials may be nonunique on floating internal components while boundary currents stay unique; the 1-Lipschitz
  Dirichlet contraction holds for real resistive networks and is explicitly shown to fail for feasible single-frequency AC
  states.
provenance:
  generating_model_family: openai
  independent_of_author: true
  review_commit: 2744cdb3be51204ff4f75c55949cd2f047e157f0
notes: 'Post-migration re-audit at 2744cdb3 of migration commit 7a218e6e (Lean v4.36.0 -> v4.37.1, chemlib v0.33.1 -> v0.34.1).
  Owns 0 of the 72 changed statement fingerprints. Changed local file(s): FormalChem/Composition/PassiveNetworks/Dirichlet.lean,
  FormalChem/Composition/PassiveNetworks/RLGraph.lean. Module(s) touched by the migration commit with proof-only edits; statement
  kernel fingerprints unchanged.'
audited_declarations_count: 93
audited_declarations:
- FormalChem.Composition.PassiveNetworks.blackBox_respects
- FormalChem.Composition.PassiveNetworks.CircuitCat.blackBoxQuot_id
- FormalChem.Composition.PassiveNetworks.CircuitCat.blackBoxQuot_comp
- FormalChem.Composition.PassiveNetworks.CircuitCat.blackBoxQuot_tensor
- FormalChem.Composition.PassiveNetworks.CircuitCat.blackBoxQuot_braiding
- FormalChem.Composition.PassiveNetworks.CircuitCat.image_lagrangian_passive
- FormalChem.Composition.PassiveNetworks.CircuitCat.image_passive
- FormalChem.Composition.PassiveNetworks.Examples.parallelDevice_law
- FormalChem.Composition.PassiveNetworks.Examples.parallelDevice_power
- FormalChem.Composition.PassiveNetworks.Examples.resistor_law
- FormalChem.Composition.PassiveNetworks.Examples.series_resistance
- FormalChem.Composition.PassiveNetworks.Examples.parallel_resistance
- FormalChem.Composition.PassiveNetworks.Examples.rl_dirichlet
- FormalChem.Composition.PassiveNetworks.Examples.series_joule
- FormalChem.Composition.PassiveNetworks.Examples.rl_series_witness
- FormalChem.Composition.PassiveNetworks.LagRel.identity_padding
- FormalChem.Composition.PassiveNetworks.LagRel.swap_preserved
- FormalChem.Composition.PassiveNetworks.CircuitCat.faithful
- FormalChem.Composition.PassiveNetworks.CircuitCat.map_compose
- FormalChem.Composition.PassiveNetworks.CircuitCat.map_tensor
- FormalChem.Composition.PassiveNetworks.CircuitCat.swap_preserved
- FormalChem.Composition.PassiveNetworks.Circuit.blackBox_exact
- FormalChem.Composition.PassiveNetworks.Circuit.blackBox_wire
- FormalChem.Composition.PassiveNetworks.Circuit.blackBox_swap
- FormalChem.Composition.PassiveNetworks.Circuit.blackBox_series
- FormalChem.Composition.PassiveNetworks.Circuit.blackBox_tensor
- FormalChem.Composition.PassiveNetworks.Circuit.power_balance
- FormalChem.Composition.PassiveNetworks.Circuit.blackBox_passive
- FormalChem.Composition.PassiveNetworks.Circuit.series_dissipation
- FormalChem.Composition.PassiveNetworks.Circuit.blackBox_selfOrthogonal
- FormalChem.Composition.PassiveNetworks.SelfOrthogonal.finrank_eq
- FormalChem.Composition.PassiveNetworks.Circuit.blackBox_lagrangian
- FormalChem.Composition.PassiveNetworks.Bank.Regroup.reverse
- FormalChem.Composition.PassiveNetworks.Bank.regroupAssoc
- FormalChem.Composition.PassiveNetworks.Bank.regroupLeft
- FormalChem.Composition.PassiveNetworks.Bank.regroupRight
- FormalChem.Composition.PassiveNetworks.series_orthogonal
- FormalChem.Composition.PassiveNetworks.tensor_orthogonal
- FormalChem.Composition.PassiveNetworks.Network.power_nonneg
- FormalChem.Composition.PassiveNetworks.Network.green
- FormalChem.Composition.PassiveNetworks.Network.extension_kcl
- FormalChem.Composition.PassiveNetworks.Network.power_difference
- FormalChem.Composition.PassiveNetworks.Network.kcl_iff_minimizes
- FormalChem.Composition.PassiveNetworks.Network.response_symmetric
- FormalChem.Composition.PassiveNetworks.Network.boundary_current_unique
- FormalChem.Composition.PassiveNetworks.Network.boundary_power
- FormalChem.Composition.PassiveNetworks.Network.response_psd
- FormalChem.Composition.PassiveNetworks.Network.dirichlet_minimum
- FormalChem.Composition.PassiveNetworks.Network.mem_behavior
- FormalChem.Composition.PassiveNetworks.Network.behavior_passive
- FormalChem.Composition.PassiveNetworks.Network.behavior_isotropic
- FormalChem.Composition.PassiveNetworks.Network.behavior_lagrangian
- FormalChem.Composition.PassiveNetworks.Network.response_schur
- FormalChem.Composition.PassiveNetworks.ResistorGraph.weighted_drop
- FormalChem.Composition.PassiveNetworks.ResistorGraph.laplacian_entry
- FormalChem.Composition.PassiveNetworks.ResistorGraph.laplacian_diag
- FormalChem.Composition.PassiveNetworks.ResistorGraph.laplacian_offdiag
- FormalChem.Composition.PassiveNetworks.ResistorGraph.drop_split
- FormalChem.Composition.PassiveNetworks.ResistorGraph.dissipation
- FormalChem.Composition.PassiveNetworks.ResistorGraph.laplacian_power
- FormalChem.Composition.PassiveNetworks.ResistorGraph.laplacian_currents
- FormalChem.Composition.PassiveNetworks.ResistorGraph.response_contraction
- FormalChem.Composition.PassiveNetworks.rl_admittance_real
- FormalChem.Composition.PassiveNetworks.rl_passive
- FormalChem.Composition.PassiveNetworks.rl_phasor_power
- FormalChem.Composition.PassiveNetworks.series_impedance
- FormalChem.Composition.PassiveNetworks.series_active_power
- FormalChem.Composition.PassiveNetworks.mixed_phase_witness
- FormalChem.Composition.PassiveNetworks.RLGraph.green
- FormalChem.Composition.PassiveNetworks.RLGraph.boundary_work
- FormalChem.Composition.PassiveNetworks.RLGraph.active_power
- FormalChem.Composition.PassiveNetworks.RLGraph.joule_dissipation
- FormalChem.Composition.PassiveNetworks.RLGraph.passive
- FormalChem.Composition.PassiveNetworks.RLGraph.stationary
- FormalChem.Composition.PassiveNetworks.RLGraph.shared_port_dissipation
- FormalChem.Composition.PassiveNetworks.RLGraph.existsUnique_extension
- FormalChem.Composition.PassiveNetworks.RLGraph.idealInductor_unit_voltage
- FormalChem.Composition.PassiveNetworks.RLGraph.seriesPair_solution
- FormalChem.Composition.PassiveNetworks.RLGraph.complexSymplectic_apply
- FormalChem.Composition.PassiveNetworks.RLGraph.ComplexSelfOrthogonal.finrank_eq
- FormalChem.Composition.PassiveNetworks.RLGraph.mem_behavior
- FormalChem.Composition.PassiveNetworks.RLGraph.behavior_selfOrthogonal
- FormalChem.Composition.PassiveNetworks.RLGraph.behavior_lagrangian
- FormalChem.Composition.PassiveNetworks.RLGraph.behavior_passive
- FormalChem.Composition.PassiveNetworks.RLGraph.mem_composedBehavior
- FormalChem.Composition.PassiveNetworks.RLGraph.composedBehavior_lagrangian
- FormalChem.Composition.PassiveNetworks.RLGraph.composedBehavior_power
- FormalChem.Composition.PassiveNetworks.RLGraph.composedBehavior_passive
- FormalChem.Composition.PassiveNetworks.RLGraph.kcl_zero_reactance
- FormalChem.Composition.PassiveNetworks.RLGraph.idealInductor_behavior
- FormalChem.Composition.PassiveNetworks.RLGraph.idealInductor_lossless
- FormalChem.Composition.PassiveNetworks.RLGraph.threePortStar_abs_counterexample
- FormalChem.Composition.PassiveNetworks.RLGraph.threePortStar_not_contractive
```

### `SA-M5-W34-RuleSchemes-v6`

```yaml
record_id: SA-M5-W34-RuleSchemes-v6
audit_kind: catalog_entry
entry_id: M5-W34-RuleSchemes
module: FormalChem/Composition/RuleSchemes.lean
watched_files:
- Chemlib/Composition/PetriNet.lean
- Chemlib/Composition/PlaceInvariants.lean
- Chemlib/Composition/TInvariants.lean
- Chemlib/Foundations/Premises.lean
- Chemlib/Foundations/QuantityBridge.lean
- Chemlib/Foundations/StoichiometricSystemClass.lean
- Chemlib/Foundations/Stoichiometry.lean
- Chemlib/Foundations/UnitSystems.lean
- Chemlib/Foundations/Units.lean
- Chemlib/Kinetics/MassAction.lean
- Chemlib/Kinetics/Network.lean
- Chemlib/Kinetics/ReactionNetworkClass.lean
- Chemlib/Meta/Attributes.lean
- Chemlib/Meta/Basic.lean
- Chemlib/Meta/DimEq.lean
- Chemlib/Meta/DomainSimpSets.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/Meta/StoichTactics.lean
- FormalChem/Composition/RuleSchemes.lean
- FormalChem/Composition/RuleSchemes/SiteGraphs.lean
- FormalChem/Composition/StochasticPetri.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 2744cdb3be51204ff4f75c55949cd2f047e157f0
review_date: '2026-12-29'
scope: independent dual-blind semantic re-audit after the Lean v4.36.0 -> v4.37.1 and chemlib v0.33.1 -> v0.34.1 dependency
  migration at 7a218e6e
derived_status: fresh
supersedes: SA-M5-W34-RuleSchemes-v5
auditors:
  claude_sonnet_5_5: verified_with_caveats
  minimax_m4: verified_with_caveats
verdict: verified_with_caveats
caveats:
- Agents have a binary type and two named sites with optional binary states, so alphabet and site count are fixed by the model.
- Bonds must form a matching, and an overlap is admitted only when the union of bond requirements remains a matching.
- Hosts may carry extra agents, sites and bonds; labelled embeddings count events while quotienting by automorphisms forgets
  the occurrence labelling.
provenance:
  generating_model_family: openai
  independent_of_author: true
  review_commit: 2744cdb3be51204ff4f75c55949cd2f047e157f0
notes: 'Post-migration re-audit at 2744cdb3 of migration commit 7a218e6e (Lean v4.36.0 -> v4.37.1, chemlib v0.33.1 -> v0.34.1).
  Owns 2 of the 72 changed statement fingerprints (FormalChem.Composition.RuleSchemes.reachable_eq_finite, FormalChem.Composition.RuleSchemes.reachable_isLeast);
  each is covered by an instance-path/representation-only transport theorem in FormalChemTest/MigrationV110Transport.lean
  and by the MigrationV110Transport.manifest.json binding. Changed local file(s): FormalChem/Composition/RuleSchemes.lean.
  Statement elaboration shifted by Lean 4.37.1/Mathlib instance-path changes only (replay v14 + independent type-index/AST
  review): reachable_eq_finite, reachable_isLeast. Statement depends on definitions whose elaborated body changed only through
  Mathlib representation changes (lp/WithLp/Nonneg/Stieltjes coe/instance paths): FormalChem.Composition.RuleSchemes.expand,
  FormalChem.Composition.RuleSchemes.reachable, FormalChem.Composition.RuleSchemes.seeded.'
audited_declarations_count: 28
audited_declarations:
- FormalChem.Composition.RuleSchemes.product_outside
- FormalChem.Composition.RuleSchemes.rewrite_commutes
- FormalChem.Composition.RuleSchemes.reachable_isLeast
- FormalChem.Composition.RuleSchemes.reachable_eq_finite
- FormalChem.Composition.RuleSchemes.reachable_iff_derivation
- FormalChem.Composition.RuleSchemes.action_coefficient
- FormalChem.Composition.RuleSchemes.step_iff_positive_action
- FormalChem.Composition.RuleSchemes.action_mul
- FormalChem.Composition.RuleSchemes.basis_product
- FormalChem.Composition.RuleSchemes.rule_mul_assoc
- FormalChem.Composition.RuleSchemes.represent_atom
- FormalChem.Composition.RuleSchemes.represent_mul
- FormalChem.Composition.RuleSchemes.instance_count
- FormalChem.Composition.RuleSchemes.embedding_symmetry_factor
- FormalChem.Composition.RuleSchemes.instance_activity
- FormalChem.Composition.RuleSchemes.dimer_first_overlap_not_admissible
- FormalChem.Composition.RuleSchemes.dimer_reachability
- FormalChem.Composition.RuleSchemes.dimer_reachable_count
- FormalChem.Composition.RuleSchemes.dimer_embedding_count
- FormalChem.Composition.RuleSchemes.dimer_matches_proper
- FormalChem.Composition.RuleSchemes.dimer_instance_count
- FormalChem.Composition.RuleSchemes.dimer_activity
- FormalChem.Composition.RuleSchemes.kinase_admissible
- FormalChem.Composition.RuleSchemes.kinase_overlaps
- FormalChem.Composition.RuleSchemes.kinase_square
- FormalChem.Composition.RuleSchemes.dimer_composition
- FormalChem.Composition.RuleSchemes.dimer_symmetry
- FormalChem.Composition.RuleSchemes.dimer_bond
```

### `SA-M5-W35-JahnTeller-v10`

```yaml
record_id: SA-M5-W35-JahnTeller-v10
audit_kind: catalog_entry
entry_id: M5-W35-JahnTeller
module: FormalChem/QuantumChemistry/JahnTeller.lean
watched_files:
- Chemlib/Bridges/StoichiometricSystemInterface.lean
- Chemlib/ChemicalEngineering/ConsecutiveReactions.lean
- Chemlib/ChemicalEngineering/ConversionSelectivity.lean
- Chemlib/Composition/OpenNetworks.lean
- Chemlib/Composition/PetriNet.lean
- Chemlib/Composition/StoichiometricMonoid.lean
- Chemlib/ComputationalChemistry/Equivariance.lean
- Chemlib/Dynamics/Flow.lean
- Chemlib/Dynamics/FlowClass.lean
- Chemlib/Foundations/ChemicalSystemClass.lean
- Chemlib/Foundations/DimensionalChemistry.lean
- Chemlib/Foundations/LinearTransportClass.lean
- Chemlib/Foundations/Premises.lean
- Chemlib/Foundations/QuantityBridge.lean
- Chemlib/Foundations/StoichiometricSystemClass.lean
- Chemlib/Foundations/Stoichiometry.lean
- Chemlib/Foundations/UnitSystems.lean
- Chemlib/Foundations/Units.lean
- Chemlib/Kinetics/MassAction.lean
- Chemlib/Kinetics/Network.lean
- Chemlib/Kinetics/ReactionNetworkClass.lean
- Chemlib/Kinetics/StoichiometryBridge.lean
- Chemlib/Meta/Attributes.lean
- Chemlib/Meta/Basic.lean
- Chemlib/Meta/DimEq.lean
- Chemlib/Meta/DomainSimpSets.lean
- Chemlib/Meta/MaxwellTactics.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/Meta/StoichTactics.lean
- Chemlib/Meta/ThermoTactics.lean
- Chemlib/QuantumChemistry/AngularMomentum.lean
- Chemlib/QuantumChemistry/DegeneratePerturbation.lean
- Chemlib/QuantumChemistry/Operators/BoundedEvolution.lean
- Chemlib/QuantumChemistry/Operators/HamiltonianClass.lean
- Chemlib/QuantumChemistry/Operators/HamiltonianModels.lean
- Chemlib/QuantumChemistry/Operators/Rayleigh.lean
- Chemlib/QuantumChemistry/Operators/SpectralBridge.lean
- Chemlib/QuantumChemistry/Operators/Symmetric.lean
- Chemlib/QuantumChemistry/Operators/Unbounded.lean
- Chemlib/QuantumChemistry/PerturbationSeries.lean
- Chemlib/QuantumChemistry/SpinHalf.lean
- Chemlib/QuantumChemistry/VariationalPrinciple.lean
- Chemlib/SpectroscopyAndPhotochemistry/DimensionalSpectroscopy.lean
- Chemlib/SpectroscopyAndPhotochemistry/RepresentationSelection.lean
- Chemlib/SpectroscopyAndPhotochemistry/SelectionRules.lean
- Chemlib/StatisticalMechanics/BoltzmannGibbs.lean
- Chemlib/StatisticalMechanics/CanonicalInterface.lean
- Chemlib/StatisticalMechanics/CanonicalSystem.lean
- Chemlib/StatisticalMechanics/Ensemble.lean
- Chemlib/StatisticalMechanics/FinsetEnsemble.lean
- Chemlib/StatisticalMechanics/HarmonicOscillatorEnsemble.lean
- Chemlib/StatisticalMechanics/MicrocanonicalEnsemble.lean
- Chemlib/Structure/AutomorphismActions.lean
- Chemlib/Structure/BurnsideOrbits.lean
- Chemlib/Structure/ChemicalGraph.lean
- Chemlib/Structure/DegreeSequences.lean
- Chemlib/Structure/Molecular.lean
- Chemlib/Structure/MolecularGraph.lean
- Chemlib/Structure/PointGroupOperations.lean
- Chemlib/Structure/PointGroupRepresentation.lean
- Chemlib/Structure/StructureClass.lean
- Chemlib/Structure/TetrahedralChirality.lean
- Chemlib/Thermodynamics/ChemicalEquilibrium.lean
- Chemlib/Thermodynamics/ChemicalEquilibrium/Basic.lean
- Chemlib/Thermodynamics/ChemicalPotential.lean
- Chemlib/Thermodynamics/EquationOfStateClass.lean
- Chemlib/Thermodynamics/EquationOfStateInterface.lean
- Chemlib/Thermodynamics/GibbsHelmholtz.lean
- Chemlib/Thermodynamics/MaxwellRelations.lean
- Chemlib/Thermodynamics/OpenThermodynamics.lean
- Chemlib/Thermodynamics/PhaseClass.lean
- Chemlib/Thermodynamics/StoichiometryBridge.lean
- Chemlib/Thermodynamics/VanDerWaals.lean
- FormalChem/OrganicAndInorganic/JahnTellerTheorem.lean
- FormalChem/QuantumChemistry/JahnTeller.lean
- FormalChem/QuantumChemistry/JahnTeller/FreeOrbit.lean
- FormalChem/QuantumChemistry/JahnTeller/Selection.lean
- FormalChem/QuantumChemistry/JahnTeller/Tetrahedral.lean
- FormalChem/QuantumChemistry/JahnTeller/Triangle.lean
- FormalChem/Structure/CharacterTables.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 2744cdb3be51204ff4f75c55949cd2f047e157f0
review_date: '2026-12-29'
scope: independent dual-blind semantic re-audit after the Lean v4.36.0 -> v4.37.1 and chemlib v0.33.1 -> v0.34.1 dependency
  migration at 7a218e6e
derived_status: fresh
supersedes: SA-M5-W35-JahnTeller-v9
auditors:
  claude_sonnet_5_5: verified_with_caveats
  minimax_m4: verified_with_caveats
verdict: verified_with_caveats
caveats:
- Linear harmonic spin-free vibronic model; jahn_teller_instability assumes an active nonzero Hermitian vibronic derivative
  because symmetry guarantees only a nonzero allowed coupling space.
- General free-orbit selection assumes a faithful nonabelian point group, noncollinear geometry, and an absolutely irreducible
  orbital block (AX4 handled separately); linear-molecule Renner-Teller splitting enters quadratically.
- 'Post-migration statement types substitute Chemlib.QuantumChemistry.PerturbationSeries.ModelAssumptions -> Chemlib.QuantumChemistry.PerturbationSeries.PerturbationModel
  for the retired chemlib@v0.32.0 names. Every substituted structure is a field-for-field rename, and FormalChemTest/MigrationV100Transport.lean
  proves the locked declaration type at both endpoints: scripts/replay_transport.py verifies at both pinned commits that the
  transport left-hand side is byte-identical to the pre-migration declaration type AST and that the right-hand side equals
  the post-migration type, using only propext, Classical.choice and Quot.sound and with no path from the proof term to the
  migrated conclusion. Downstream consumers of these declarations must adopt the new spellings.'
provenance:
  generating_model_family: openai
  independent_of_author: true
  review_commit: 2744cdb3be51204ff4f75c55949cd2f047e157f0
notes: 'Post-migration re-audit at 2744cdb3 of migration commit 7a218e6e (Lean v4.36.0 -> v4.37.1, chemlib v0.33.1 -> v0.34.1).
  Owns 24 of the 72 changed statement fingerprints (FormalChem.QuantumChemistry.JahnTeller.FreeOrbit.cartesian_character,
  FormalChem.QuantumChemistry.JahnTeller.FreeOrbit.multiplicities_add, FormalChem.QuantumChemistry.JahnTeller.FreeOrbit.prod_character,
  FormalChem.QuantumChemistry.JahnTeller.FreeOrbit.quotient_character, FormalChem.QuantumChemistry.JahnTeller.FreeOrbit.regular_cartesian_character,
  FormalChem.QuantumChemistry.JahnTeller.FreeOrbit.vibrational_character, FormalChem.QuantumChemistry.JahnTeller.OrbitStabilizer.orbit_induced_character,
  FormalChem.QuantumChemistry.JahnTeller.OrbitStabilizer.permutation_character, FormalChem.QuantumChemistry.JahnTeller.OrbitStabilizer.single_orbit,
  FormalChem.QuantumChemistry.JahnTeller.OrbitStabilizer.vibration_multiplicity, FormalChem.QuantumChemistry.JahnTeller.Tetrahedral.complex_cartesian_trace,
  FormalChem.QuantumChemistry.JahnTeller.Tetrahedral.real_trace_add, FormalChem.QuantumChemistry.JahnTeller.Tetrahedral.real_vibration_decomposition,
  FormalChem.QuantumChemistry.JahnTeller.Tetrahedral.symmetric_square_decomposition, FormalChem.QuantumChemistry.JahnTeller.Tetrahedral.vibration_decomposition,
  FormalChem.QuantumChemistry.JahnTeller.Triangle.active_multiplicities, FormalChem.QuantumChemistry.JahnTeller.Triangle.displacement_characters,
  FormalChem.QuantumChemistry.JahnTeller.Triangle.internal_character, FormalChem.QuantumChemistry.JahnTeller.coupling_multiplicity,
  FormalChem.QuantumChemistry.JahnTeller.symmetric_square_character, FormalChem.QuantumChemistry.JahnTeller.symmetric_square_multiplicity,
  FormalChem.QuantumChemistry.JahnTeller.symmetry_allowed_iff, FormalChem.QuantumChemistry.JahnTeller.tensor_character_split,
  FormalChem.QuantumChemistry.JahnTeller.vibrational_selection); each is covered by an instance-path/representation-only transport
  theorem in FormalChemTest/MigrationV110Transport.lean and by the MigrationV110Transport.manifest.json binding. Changed local
  file(s): FormalChem/QuantumChemistry/JahnTeller.lean, FormalChem/QuantumChemistry/JahnTeller/FreeOrbit.lean, FormalChem/QuantumChemistry/JahnTeller/Selection.lean,
  FormalChem/QuantumChemistry/JahnTeller/Tetrahedral.lean, FormalChem/QuantumChemistry/JahnTeller/Triangle.lean, FormalChem/Structure/CharacterTables.lean.
  Statement elaboration shifted by Lean 4.37.1/Mathlib instance-path changes only (replay v14 + independent type-index/AST
  review): cartesian_character, multiplicities_add, prod_character, quotient_character, regular_cartesian_character, vibrational_character,
  orbit_induced_character, permutation_character, single_orbit, vibration_multiplicity, complex_cartesian_trace, real_trace_add,
  real_vibration_decomposition, symmetric_square_decomposition, vibration_decomposition, active_multiplicities, displacement_characters,
  internal_character, coupling_multiplicity, symmetric_square_character, symmetric_square_multiplicity, symmetry_allowed_iff,
  tensor_character_split, vibrational_selection. Statement depends on definitions whose elaborated body changed only through
  Mathlib representation changes (lp/WithLp/Nonneg/Stieltjes coe/instance paths): FormalChem.QuantumChemistry.JahnTeller.FreeOrbit.realElectronic,
  FormalChem.QuantumChemistry.JahnTeller.OrbitStabilizer.stabilizerAverage, FormalChem.QuantumChemistry.JahnTeller.Triangle.polar,
  FormalChem.QuantumChemistry.JahnTeller.electronicRep.'
audited_declarations_count: 118
audited_declarations:
- FormalChem.QuantumChemistry.JahnTeller.jahn_teller_instability
- FormalChem.QuantumChemistry.JahnTeller.orbital_block_properties
- FormalChem.QuantumChemistry.JahnTeller.real_displacement_ray
- FormalChem.QuantumChemistry.JahnTeller.Triangle.doublet_invariant
- FormalChem.QuantumChemistry.JahnTeller.Triangle.active_multiplicities
- FormalChem.QuantumChemistry.JahnTeller.Triangle.geometry_selection
- FormalChem.QuantumChemistry.JahnTeller.Triangle.real_internal_iff
- FormalChem.QuantumChemistry.JahnTeller.Triangle.nonlinear_instability
- FormalChem.QuantumChemistry.JahnTeller.RealDoublet.cyclic_order
- FormalChem.QuantumChemistry.JahnTeller.RealDoublet.cyclic_real_irreducible
- FormalChem.QuantumChemistry.JahnTeller.RealDoublet.complexification_action
- FormalChem.QuantumChemistry.JahnTeller.RealDoublet.cyclic_complex_decomposition
- FormalChem.QuantumChemistry.JahnTeller.RealDoublet.cyclic_coupling_covariant
- FormalChem.QuantumChemistry.JahnTeller.RealDoublet.cyclic_internal_splitting
- FormalChem.QuantumChemistry.JahnTeller.Tetrahedral.vibration_decomposition
- FormalChem.QuantumChemistry.JahnTeller.Tetrahedral.symmetric_square_decomposition
- FormalChem.QuantumChemistry.JahnTeller.Tetrahedral.doublet_irreducible
- FormalChem.QuantumChemistry.JahnTeller.Tetrahedral.polar_irreducible
- FormalChem.QuantumChemistry.JahnTeller.Tetrahedral.active_embeddings
- FormalChem.QuantumChemistry.JahnTeller.Tetrahedral.real_vibration_decomposition
- FormalChem.QuantumChemistry.JahnTeller.modelAssumptions_nonempty
- FormalChem.QuantumChemistry.JahnTeller.RealDoublet.sqrt_three
- FormalChem.QuantumChemistry.JahnTeller.FreeOrbit.noncommuting_of_degenerate
- FormalChem.QuantumChemistry.JahnTeller.FreeOrbit.rigid_multiplicities
- FormalChem.QuantumChemistry.JahnTeller.FreeOrbit.regular_site_embedding
- FormalChem.QuantumChemistry.JahnTeller.FreeOrbit.regular_cartesian_embedding
- FormalChem.QuantumChemistry.JahnTeller.FreeOrbit.regular_cartesian_character
- FormalChem.QuantumChemistry.JahnTeller.FreeOrbit.cartesian_multiplicity
- FormalChem.QuantumChemistry.JahnTeller.FreeOrbit.vibrational_character
- FormalChem.QuantumChemistry.JahnTeller.FreeOrbit.vibrational_multiplicity
- FormalChem.QuantumChemistry.JahnTeller.FreeOrbit.geometry_selection
- FormalChem.QuantumChemistry.JahnTeller.FreeOrbit.real_geometry_selection
- FormalChem.QuantumChemistry.JahnTeller.FreeOrbit.cross_orthogonal
- FormalChem.QuantumChemistry.JahnTeller.FreeOrbit.rigid_inj
- FormalChem.QuantumChemistry.JahnTeller.FreeOrbit.prod_character
- FormalChem.QuantumChemistry.JahnTeller.FreeOrbit.quotient_character
- FormalChem.QuantumChemistry.JahnTeller.FreeOrbit.multiplicities_add
- FormalChem.QuantumChemistry.JahnTeller.FreeOrbit.cartesian_character
- FormalChem.QuantumChemistry.JahnTeller.tensor_character_split
- FormalChem.QuantumChemistry.JahnTeller.symmetric_square_character
- FormalChem.QuantumChemistry.JahnTeller.symmetric_square_dimension
- FormalChem.QuantumChemistry.JahnTeller.coupling_multiplicity
- FormalChem.QuantumChemistry.JahnTeller.symmetric_square_multiplicity
- FormalChem.QuantumChemistry.JahnTeller.symmetry_allowed_iff
- FormalChem.QuantumChemistry.JahnTeller.nontotal_conjugation_trace
- FormalChem.QuantumChemistry.JahnTeller.nontotal_trace_zero
- FormalChem.QuantumChemistry.JahnTeller.nontotal_displacement_lowers_symmetry
- FormalChem.QuantumChemistry.JahnTeller.invariant_tensor_iff_scalar
- FormalChem.QuantumChemistry.JahnTeller.totally_symmetric_multiplicity
- FormalChem.QuantumChemistry.JahnTeller.c3v_symmetric_square
- FormalChem.QuantumChemistry.JahnTeller.c3v_coupling_multiplicities
- FormalChem.QuantumChemistry.JahnTeller.c3v_planar_coupling
- FormalChem.QuantumChemistry.JahnTeller.branch_derivative
- FormalChem.QuantumChemistry.JahnTeller.projected_branches
- FormalChem.QuantumChemistry.JahnTeller.positive_ray_descent
- FormalChem.QuantumChemistry.JahnTeller.secular_slope
- FormalChem.QuantumChemistry.JahnTeller.adapted_row_slope
- FormalChem.QuantumChemistry.JahnTeller.strict_splitting
- FormalChem.QuantumChemistry.JahnTeller.harmonic_instability
- FormalChem.QuantumChemistry.JahnTeller.traceless_dimension
- FormalChem.QuantumChemistry.JahnTeller.splitting_channel_iff
- FormalChem.QuantumChemistry.JahnTeller.vibrational_selection
- FormalChem.QuantumChemistry.JahnTeller.doublet_covariance
- FormalChem.QuantumChemistry.JahnTeller.doublet_eigenvalues
- FormalChem.QuantumChemistry.JahnTeller.doublet_cone
- FormalChem.QuantumChemistry.JahnTeller.doublet_trough
- FormalChem.QuantumChemistry.JahnTeller.linear_bend_parity
- FormalChem.QuantumChemistry.JahnTeller.RealDoublet.operator_coordinates
- FormalChem.QuantumChemistry.JahnTeller.RealDoublet.split_of_nonzero
- FormalChem.QuantumChemistry.JahnTeller.RealDoublet.equivariant_displacement
- FormalChem.QuantumChemistry.JahnTeller.RealDoublet.conjugate_pair_direction
- FormalChem.QuantumChemistry.JahnTeller.RealDoublet.conjugate_pair_splitting
- FormalChem.QuantumChemistry.JahnTeller.matrix_coords
- FormalChem.QuantumChemistry.JahnTeller.OrbitStabilizer.permutation_character
- FormalChem.QuantumChemistry.JahnTeller.OrbitStabilizer.orbit_induced_character
- FormalChem.QuantumChemistry.JahnTeller.OrbitStabilizer.orbit_reciprocity
- FormalChem.QuantumChemistry.JahnTeller.OrbitStabilizer.single_orbit
- FormalChem.QuantumChemistry.JahnTeller.OrbitStabilizer.vibration_multiplicity
- FormalChem.QuantumChemistry.JahnTeller.Tetrahedral.orthogonal
- FormalChem.QuantumChemistry.JahnTeller.Tetrahedral.position_covariant
- FormalChem.QuantumChemistry.JahnTeller.Tetrahedral.nonlinear
- FormalChem.QuantumChemistry.JahnTeller.Tetrahedral.stabilizer_orders
- FormalChem.QuantumChemistry.JahnTeller.Tetrahedral.no_free_orbit
- FormalChem.QuantumChemistry.JahnTeller.Tetrahedral.faithful
- FormalChem.QuantumChemistry.JahnTeller.Tetrahedral.regular_vertices
- FormalChem.QuantumChemistry.JahnTeller.Tetrahedral.full_vertex_symmetry
- FormalChem.QuantumChemistry.JahnTeller.Tetrahedral.real_dimensions
- FormalChem.QuantumChemistry.JahnTeller.Tetrahedral.internalMode_injective
- FormalChem.QuantumChemistry.JahnTeller.Tetrahedral.strain_covariant
- FormalChem.QuantumChemistry.JahnTeller.Tetrahedral.internalMode_equivariant
- FormalChem.QuantumChemistry.JahnTeller.Tetrahedral.derivative_covariant
- FormalChem.QuantumChemistry.JahnTeller.Tetrahedral.internal_splitting
- FormalChem.QuantumChemistry.JahnTeller.Tetrahedral.real_trace_add
- FormalChem.QuantumChemistry.JahnTeller.Tetrahedral.complex_cartesian_trace
- FormalChem.QuantumChemistry.JahnTeller.Triangle.equilateral_nonlinear
- FormalChem.QuantumChemistry.JahnTeller.Triangle.spatial_permutation
- FormalChem.QuantumChemistry.JahnTeller.Triangle.cartesian_action
- FormalChem.QuantumChemistry.JahnTeller.Triangle.rigid_independent
- FormalChem.QuantumChemistry.JahnTeller.Triangle.internal_dimension
- FormalChem.QuantumChemistry.JahnTeller.Triangle.shape_equivariant
- FormalChem.QuantumChemistry.JahnTeller.Triangle.internal_invariant
- FormalChem.QuantumChemistry.JahnTeller.Triangle.internal_iff_orthogonal
- FormalChem.QuantumChemistry.JahnTeller.Triangle.rigid_actions
- FormalChem.QuantumChemistry.JahnTeller.Triangle.displacement_characters
- FormalChem.QuantumChemistry.JahnTeller.Triangle.internal_character
- FormalChem.QuantumChemistry.JahnTeller.Triangle.mode_dimensions
- FormalChem.QuantumChemistry.JahnTeller.Triangle.internal_normal_coordinates
- FormalChem.QuantumChemistry.JahnTeller.Triangle.breathing_radial
- FormalChem.QuantumChemistry.JahnTeller.Triangle.breathing_fixed
- FormalChem.QuantumChemistry.JahnTeller.Triangle.polar_apply
- FormalChem.QuantumChemistry.JahnTeller.Triangle.shape_apply
- FormalChem.QuantumChemistry.JahnTeller.Triangle.shape_injective
- FormalChem.QuantumChemistry.JahnTeller.Triangle.column_label
- FormalChem.QuantumChemistry.JahnTeller.Triangle.frame_apply
- FormalChem.QuantumChemistry.JahnTeller.Triangle.frame_injective
- FormalChem.QuantumChemistry.JahnTeller.Triangle.frame_covariance
- FormalChem.QuantumChemistry.JahnTeller.Triangle.parameter_ne_zero
- FormalChem.QuantumChemistry.JahnTeller.Triangle.planar_tensor
```

### `SA-M5-W35-NonequilibriumWork-v9`

```yaml
record_id: SA-M5-W35-NonequilibriumWork-v9
audit_kind: catalog_entry
entry_id: M5-W35-NonequilibriumWork
module: FormalChem/StatisticalMechanics/NonequilibriumWork.lean
watched_files:
- Chemlib/Bridges/StoichiometricSystemInterface.lean
- Chemlib/ChemicalEngineering/ConsecutiveReactions.lean
- Chemlib/ChemicalEngineering/ConversionSelectivity.lean
- Chemlib/Composition/OpenNetworks.lean
- Chemlib/Composition/PetriNet.lean
- Chemlib/Composition/StoichiometricMonoid.lean
- Chemlib/Dynamics/Flow.lean
- Chemlib/Dynamics/FlowClass.lean
- Chemlib/Foundations/ChemicalSystemClass.lean
- Chemlib/Foundations/DimensionalChemistry.lean
- Chemlib/Foundations/LinearTransportClass.lean
- Chemlib/Foundations/Premises.lean
- Chemlib/Foundations/QuantityBridge.lean
- Chemlib/Foundations/StoichiometricSystemClass.lean
- Chemlib/Foundations/Stoichiometry.lean
- Chemlib/Foundations/UnitSystems.lean
- Chemlib/Foundations/Units.lean
- Chemlib/Kinetics/MassAction.lean
- Chemlib/Kinetics/Network.lean
- Chemlib/Kinetics/ReactionNetworkClass.lean
- Chemlib/Kinetics/StoichiometryBridge.lean
- Chemlib/Meta/Attributes.lean
- Chemlib/Meta/Basic.lean
- Chemlib/Meta/DimEq.lean
- Chemlib/Meta/DomainSimpSets.lean
- Chemlib/Meta/MaxwellTactics.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/Meta/StoichTactics.lean
- Chemlib/Meta/ThermoTactics.lean
- Chemlib/StatisticalMechanics/BoltzmannGibbs.lean
- Chemlib/StatisticalMechanics/BrownianLangevin.lean
- Chemlib/StatisticalMechanics/CanonicalInterface.lean
- Chemlib/StatisticalMechanics/CanonicalSystem.lean
- Chemlib/StatisticalMechanics/Ensemble.lean
- Chemlib/StatisticalMechanics/Equipartition.lean
- Chemlib/StatisticalMechanics/FinsetEnsemble.lean
- Chemlib/StatisticalMechanics/HarmonicOscillatorEnsemble.lean
- Chemlib/StatisticalMechanics/MicrocanonicalEnsemble.lean
- Chemlib/StatisticalMechanics/RandomWalkDiffusion.lean
- Chemlib/Thermodynamics/ChemicalEquilibrium.lean
- Chemlib/Thermodynamics/ChemicalEquilibrium/Basic.lean
- Chemlib/Thermodynamics/ChemicalPotential.lean
- Chemlib/Thermodynamics/EquationOfStateClass.lean
- Chemlib/Thermodynamics/EquationOfStateInterface.lean
- Chemlib/Thermodynamics/GibbsHelmholtz.lean
- Chemlib/Thermodynamics/MaxwellRelations.lean
- Chemlib/Thermodynamics/OpenThermodynamics.lean
- Chemlib/Thermodynamics/PhaseClass.lean
- Chemlib/Thermodynamics/StoichiometryBridge.lean
- Chemlib/Thermodynamics/VanDerWaals.lean
- FormalChem/StatisticalMechanics/KuboLinearResponse.lean
- FormalChem/StatisticalMechanics/NonequilibriumWork.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 2744cdb3be51204ff4f75c55949cd2f047e157f0
review_date: '2026-12-29'
scope: independent dual-blind semantic re-audit after the Lean v4.36.0 -> v4.37.1 and chemlib v0.33.1 -> v0.34.1 dependency
  migration at 7a218e6e
derived_status: fresh
supersedes: SA-M5-W35-NonequilibriumWork-v8
auditors:
  claude_sonnet_5_5: verified_with_caveats
  minimax_m4: verified_with_caveats
verdict: verified_with_caveats
caveats:
- Isolated classical protocol represented by a measure-preserving Liouville map between endpoint phase spaces with an involutive
  momentum reversal.
- The reverse experiment starts in the final canonical ensemble with reversed momenta at both ends of the inverse flow.
- Work is positive for energy supplied to the system, and the second law follows with an integrability hypothesis on the work.
provenance:
  generating_model_family: openai
  independent_of_author: true
  review_commit: 2744cdb3be51204ff4f75c55949cd2f047e157f0
notes: 'Post-migration re-audit at 2744cdb3 of migration commit 7a218e6e (Lean v4.36.0 -> v4.37.1, chemlib v0.33.1 -> v0.34.1).
  Owns 0 of the 72 changed statement fingerprints. Statement depends on definitions whose elaborated body changed only through
  Mathlib representation changes (lp/WithLp/Nonneg/Stieltjes coe/instance paths): FormalChem.StatisticalMechanics.NonequilibriumWork.TranslatingTrap.momentumVariance,
  FormalChem.StatisticalMechanics.NonequilibriumWork.TranslatingTrap.positionVariance, FormalChem.StatisticalMechanics.NonequilibriumWork.TranslatingTrap.quenchVariance.'
audited_declarations_count: 48
audited_declarations:
- FormalChem.StatisticalMechanics.NonequilibriumWork.Canonical.measurable_density
- FormalChem.StatisticalMechanics.NonequilibriumWork.Canonical.density_pos
- FormalChem.StatisticalMechanics.NonequilibriumWork.Canonical.density_integral
- FormalChem.StatisticalMechanics.NonequilibriumWork.Canonical.integral_law
- FormalChem.StatisticalMechanics.NonequilibriumWork.reverse_liouville
- FormalChem.StatisticalMechanics.NonequilibriumWork.measurable_work
- FormalChem.StatisticalMechanics.NonequilibriumWork.measurable_reverseWork
- FormalChem.StatisticalMechanics.NonequilibriumWork.work_antisymmetry
- FormalChem.StatisticalMechanics.NonequilibriumWork.exp_freeEnergy
- FormalChem.StatisticalMechanics.NonequilibriumWork.jarzynski_partition
- FormalChem.StatisticalMechanics.NonequilibriumWork.jarzynski
- FormalChem.StatisticalMechanics.NonequilibriumWork.crooks
- FormalChem.StatisticalMechanics.NonequilibriumWork.jarzynski_of_crooks
- FormalChem.StatisticalMechanics.NonequilibriumWork.crooks_pushforward
- FormalChem.StatisticalMechanics.NonequilibriumWork.crooks_density_ratio
- FormalChem.StatisticalMechanics.NonequilibriumWork.crooks_work_density
- FormalChem.StatisticalMechanics.NonequilibriumWork.crooks_continuous_density
- FormalChem.StatisticalMechanics.NonequilibriumWork.second_law
- FormalChem.StatisticalMechanics.NonequilibriumWork.dissipated_work_nonneg
- FormalChem.StatisticalMechanics.NonequilibriumWork.second_law_eq_iff
- FormalChem.StatisticalMechanics.NonequilibriumWork.violation_tail
- FormalChem.StatisticalMechanics.NonequilibriumWork.gaussian_freeEnergy
- FormalChem.StatisticalMechanics.NonequilibriumWork.gaussian_dissipation
- FormalChem.StatisticalMechanics.NonequilibriumWork.crooks_atom_ratio
- FormalChem.StatisticalMechanics.NonequilibriumWork.FiniteProtocol.integral_paths
- FormalChem.StatisticalMechanics.NonequilibriumWork.FiniteProtocol.forward_expectation
- FormalChem.StatisticalMechanics.NonequilibriumWork.FiniteProtocol.reverse_expectation
- FormalChem.StatisticalMechanics.NonequilibriumWork.FiniteProtocol.exponential_work
- FormalChem.StatisticalMechanics.NonequilibriumWork.FiniteProtocol.mean_work_bound
- FormalChem.StatisticalMechanics.NonequilibriumWork.FiniteProtocol.histogram_ratio
- FormalChem.StatisticalMechanics.NonequilibriumWork.TranslatingTrap.trap_partition
- FormalChem.StatisticalMechanics.NonequilibriumWork.TranslatingTrap.canonical_law
- FormalChem.StatisticalMechanics.NonequilibriumWork.TranslatingTrap.freeEnergy_difference
- FormalChem.StatisticalMechanics.NonequilibriumWork.TranslatingTrap.quench_work
- FormalChem.StatisticalMechanics.NonequilibriumWork.TranslatingTrap.forward_work_law
- FormalChem.StatisticalMechanics.NonequilibriumWork.TranslatingTrap.reflected_work_law
- FormalChem.StatisticalMechanics.NonequilibriumWork.TranslatingTrap.mean_work
- FormalChem.StatisticalMechanics.NonequilibriumWork.TranslatingTrap.mean_work_pos
- FormalChem.StatisticalMechanics.NonequilibriumWork.TranslatingTrap.work_variance
- FormalChem.StatisticalMechanics.NonequilibriumWork.TranslatingTrap.exponential_work
- FormalChem.StatisticalMechanics.NonequilibriumWork.TranslatingTrap.density_ratio
- FormalChem.StatisticalMechanics.NonequilibriumWork.TranslatingTrap.freeFlight_hamilton_equations
- FormalChem.StatisticalMechanics.NonequilibriumWork.TranslatingTrap.freeFlight_liouville
- FormalChem.StatisticalMechanics.NonequilibriumWork.TranslatingTrap.release_exponential_work
- FormalChem.StatisticalMechanics.NonequilibriumWork.TranslatingTrap.modelAssumptions_nonempty
- FormalChem.StatisticalMechanics.NonequilibriumWork.FiniteProtocol.modelAssumptions_nonempty
- FormalChem.StatisticalMechanics.NonequilibriumWork.modelAssumptions_nonempty
- FormalChem.StatisticalMechanics.NonequilibriumWork.jarzynski_molar_energy
```

### `SA-M5-W35-StereoisomerCounting-v13`

```yaml
record_id: SA-M5-W35-StereoisomerCounting-v13
audit_kind: catalog_entry
entry_id: M5-W35-StereoisomerCounting
module: FormalChem/Structure/StereoisomerCounting.lean
watched_files:
- Chemlib/Foundations/ChemicalSystemClass.lean
- Chemlib/Foundations/DimensionalChemistry.lean
- Chemlib/Foundations/Premises.lean
- Chemlib/Foundations/QuantityBridge.lean
- Chemlib/Foundations/StoichiometricSystemClass.lean
- Chemlib/Foundations/Stoichiometry.lean
- Chemlib/Foundations/UnitSystems.lean
- Chemlib/Foundations/Units.lean
- Chemlib/Kinetics/Network.lean
- Chemlib/Meta/Attributes.lean
- Chemlib/Meta/Basic.lean
- Chemlib/Meta/DimEq.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/Structure/AutomorphismActions.lean
- Chemlib/Structure/BurnsideOrbits.lean
- Chemlib/Structure/ChemicalGraph.lean
- Chemlib/Structure/DegreeSequences.lean
- Chemlib/Structure/Molecular.lean
- Chemlib/Structure/MolecularGraph.lean
- Chemlib/Structure/PointGroupOperations.lean
- Chemlib/Structure/PolyaEnumeration.lean
- Chemlib/Structure/StructureClass.lean
- Chemlib/Structure/TetrahedralChirality.lean
- FormalChem/Structure/ChiralityCriterion.lean
- FormalChem/Structure/Stereochemistry.lean
- FormalChem/Structure/StereoisomerCounting.lean
- FormalChem/Structure/StereoisomerCounting/SiteActions.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 2744cdb3be51204ff4f75c55949cd2f047e157f0
review_date: '2026-12-29'
scope: independent dual-blind semantic re-audit after the Lean v4.36.0 -> v4.37.1 and chemlib v0.33.1 -> v0.34.1 dependency
  migration at 7a218e6e
derived_status: fresh
supersedes: SA-M5-W35-StereoisomerCounting-v12
auditors:
  claude_sonnet_5_5: verified_with_caveats
  minimax_m4: verified_with_caveats
verdict: verified_with_caveats
caveats:
- Ligand sites are rigid vertices of ideal regular tetrahedra or octahedra with interchangeable monodentate ligand types;
  chelation, geometric distortions, and internal ligand structure are not represented.
- Rotation-orbit totals count enantiomers separately while full-symmetry totals count each enantiomeric pair once; fluxional
  rearrangements, energetic stability, and absolute configuration labels are outside the model.
provenance:
  generating_model_family: openai
  independent_of_author: true
  review_commit: 2744cdb3be51204ff4f75c55949cd2f047e157f0
notes: 'Post-migration re-audit at 2744cdb3 of migration commit 7a218e6e (Lean v4.36.0 -> v4.37.1, chemlib v0.33.1 -> v0.34.1).
  Owns 0 of the 72 changed statement fingerprints. Changed local file(s): FormalChem/Structure/StereoisomerCounting.lean,
  FormalChem/Structure/StereoisomerCounting/SiteActions.lean. Module(s) touched by the migration commit with proof-only edits;
  statement kernel fingerprints unchanged.'
audited_declarations_count: 29
audited_declarations:
- FormalChem.Structure.StereoisomerCounting.mirror_fibre
- FormalChem.Structure.StereoisomerCounting.mirror_eq_iff
- FormalChem.Structure.StereoisomerCounting.mirror_multiplicity
- FormalChem.Structure.StereoisomerCounting.orbit_decomposition
- FormalChem.Structure.StereoisomerCounting.stereoisomer_counts
- FormalChem.Structure.StereoisomerCounting.improper_burnside
- FormalChem.Structure.StereoisomerCounting.chiral_stereoisomer_count
- FormalChem.Structure.StereoisomerCounting.spatial_model
- FormalChem.Structure.StereoisomerCounting.tetrahedral_achiral_iff
- FormalChem.Structure.StereoisomerCounting.octahedral_determinant
- FormalChem.Structure.StereoisomerCounting.octahedral_conjugacy
- FormalChem.Structure.StereoisomerCounting.group_orders
- FormalChem.Structure.StereoisomerCounting.octRotationGroup_characterization
- FormalChem.Structure.StereoisomerCounting.octRotationGroup_order
- FormalChem.Structure.StereoisomerCounting.rotation_indices
- FormalChem.Structure.StereoisomerCounting.tetra_rotation_index
- FormalChem.Structure.StereoisomerCounting.tetra_full_index
- FormalChem.Structure.StereoisomerCounting.oct_rotation_index
- FormalChem.Structure.StereoisomerCounting.oct_full_index
- FormalChem.Structure.StereoisomerCounting.tetra_reflection_index
- FormalChem.Structure.StereoisomerCounting.tetrahedral_compositions
- FormalChem.Structure.StereoisomerCounting.octahedral_binary
- FormalChem.Structure.StereoisomerCounting.octahedral_multiligand
- FormalChem.Structure.StereoisomerCounting.tetrahedral_spatial_fibre
- FormalChem.Structure.StereoisomerCounting.octahedral_all_cis_pair
- FormalChem.Structure.StereoisomerCounting.tetrahedral_palette
- FormalChem.Structure.StereoisomerCounting.octahedral_binary_geometry
- FormalChem.Structure.StereoisomerCounting.octahedral_binary_total
- FormalChem.Structure.StereoisomerCounting.composition_coefficient
```

### `SA-M5-W36-CenterManifold-v7`

```yaml
record_id: SA-M5-W36-CenterManifold-v7
audit_kind: catalog_entry
entry_id: M5-W36-CenterManifold
module: FormalChem/Dynamics/CenterManifold.lean
watched_files:
- Chemlib/Dynamics/BendixsonDulac.lean
- Chemlib/Dynamics/FirstIntegrals.lean
- Chemlib/Dynamics/Flow.lean
- Chemlib/Dynamics/FlowClass.lean
- Chemlib/Dynamics/LaSalle.lean
- Chemlib/Dynamics/LinearSystems.lean
- Chemlib/Dynamics/LotkaVolterra.lean
- Chemlib/Foundations/ChemicalSystemClass.lean
- Chemlib/Foundations/DimensionalChemistry.lean
- Chemlib/Foundations/Premises.lean
- Chemlib/Foundations/QuantityBridge.lean
- Chemlib/Foundations/StoichiometricSystemClass.lean
- Chemlib/Foundations/Stoichiometry.lean
- Chemlib/Foundations/UnitSystems.lean
- Chemlib/Foundations/Units.lean
- Chemlib/Kinetics/MassAction.lean
- Chemlib/Kinetics/Network.lean
- Chemlib/Kinetics/ReactionNetworkClass.lean
- Chemlib/Meta/Attributes.lean
- Chemlib/Meta/Basic.lean
- Chemlib/Meta/DimEq.lean
- Chemlib/Meta/SimpSets.lean
- FormalChem/Dynamics/CenterManifold.lean
- FormalChem/Dynamics/CenterManifold/InvariantGraph.lean
- FormalChem/Dynamics/CenterManifold/Model.lean
- FormalChem/Dynamics/CenterManifold/Planar.lean
- FormalChem/Dynamics/HartmanGrobman.lean
- FormalChem/Dynamics/HartmanGrobman/Conjugacy.lean
- FormalChem/Dynamics/StableManifold.lean
- FormalChem/Dynamics/StableManifold/GraphTransform.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 2744cdb3be51204ff4f75c55949cd2f047e157f0
review_date: '2026-12-29'
scope: independent dual-blind semantic re-audit after the Lean v4.36.0 -> v4.37.1 and chemlib v0.33.1 -> v0.34.1 dependency
  migration at 7a218e6e
derived_status: fresh
supersedes: SA-M5-W36-CenterManifold-v6
auditors:
  claude_sonnet_5_5: verified_with_caveats
  minimax_m4: verified_with_caveats
verdict: verified_with_caveats
caveats:
- The graph transform acts on the backward time-one map of a cutoff flow whose normal block expands in backward time.
- Local invariant graphs can differ, so the selected graph is the one with bounded backward normal orbits.
- Carr's estimate holds on a small closed ball where the trial graph has small derivative.
- Post-migration statement types substitute Chemlib.Dynamics.LaSalle.FlowModel for the retired Chemlib.Dynamics.LaSalle.ModelAssumptions;
  the two structures carry identical flow and solves fields, and scripts/replay_transport.py verifies at both pinned commits
  that the transport left-hand side is byte-identical to the pre-migration declaration type AST and that the right-hand side
  equals the post-migration type, using only propext, Classical.choice and Quot.sound and with no path from the proof term
  to the migrated conclusion. Downstream consumers of these declarations must adopt the FlowModel spelling.
provenance:
  generating_model_family: openai
  independent_of_author: true
  review_commit: 2744cdb3be51204ff4f75c55949cd2f047e157f0
notes: 'Post-migration re-audit at 2744cdb3 of migration commit 7a218e6e (Lean v4.36.0 -> v4.37.1, chemlib v0.33.1 -> v0.34.1).
  Owns 0 of the 72 changed statement fingerprints. Changed local file(s): FormalChem/Dynamics/CenterManifold.lean, FormalChem/Dynamics/CenterManifold/InvariantGraph.lean,
  FormalChem/Dynamics/CenterManifold/Model.lean, FormalChem/Dynamics/HartmanGrobman.lean, FormalChem/Dynamics/HartmanGrobman/Conjugacy.lean,
  FormalChem/Dynamics/StableManifold.lean, FormalChem/Dynamics/StableManifold/GraphTransform.lean. Statement depends on definitions
  whose elaborated body changed only through Mathlib representation changes (lp/WithLp/Nonneg/Stieltjes coe/instance paths):
  FormalChem.Dynamics.CenterManifold.linearExample. Module(s) touched by the migration commit with proof-only edits; statement
  kernel fingerprints unchanged.'
audited_declarations_count: 41
audited_declarations:
- FormalChem.Dynamics.CenterManifold.flatVelocity_flat
- FormalChem.Dynamics.CenterManifold.leadingOrder_halfAxis
- FormalChem.Dynamics.CenterManifold.leadingOrder_stability
- FormalChem.Dynamics.CenterManifold.carr_finiteDeterminacy
- FormalChem.Dynamics.CenterManifold.quadratic_solution_escape
- FormalChem.Dynamics.CenterManifold.quadratic_firstExit
- FormalChem.Dynamics.CenterManifold.quadratic_instability
- FormalChem.Dynamics.CenterManifold.quadratic_escape_continuation
- FormalChem.Dynamics.CenterManifold.flatVelocity_counterexample
- FormalChem.Dynamics.CenterManifold.exists_centerGraph
- FormalChem.Dynamics.CenterManifold.firstOrder_agreement
- FormalChem.Dynamics.CenterManifold.reducedFlow_solves
- FormalChem.Dynamics.CenterManifold.exponential_attraction
- FormalChem.Dynamics.CenterManifold.tracking
- FormalChem.Dynamics.CenterManifold.reduction
- FormalChem.Dynamics.CenterManifold.carr_approximation
- FormalChem.Dynamics.CenterManifold.ode_centerManifold
- FormalChem.Dynamics.CenterManifold.threeBlock_linearization
- FormalChem.Dynamics.CenterManifold.threeBlock_centerManifold
- FormalChem.Dynamics.CenterManifold.threeBlock_cutoff_pullback
- FormalChem.Dynamics.CenterManifold.center_positive_multiplier
- FormalChem.Dynamics.CenterManifold.modelAssumptions_nonempty
- FormalChem.Dynamics.CenterManifold.dominatedModel_nonempty
- FormalChem.Dynamics.CenterManifold.DominatedODE.separation
- FormalChem.Dynamics.CenterManifold.DominatedODE.error_bound
- FormalChem.Dynamics.CenterManifold.DominatedODE.error_zero
- FormalChem.Dynamics.CenterManifold.flatGraph_smooth
- FormalChem.Dynamics.CenterManifold.flatGraph_equation
- FormalChem.Dynamics.CenterManifold.planarOrbit_solves
- FormalChem.Dynamics.CenterManifold.flatGraph_invariant
- FormalChem.Dynamics.CenterManifold.flatGraph_two_sided_invariant
- FormalChem.Dynamics.CenterManifold.flatGraph_distinct
- FormalChem.Dynamics.CenterManifold.reflected_graph_fails
- FormalChem.Dynamics.CenterManifold.quadratic_residual
- FormalChem.Dynamics.CenterManifold.quadratic_reduction
- FormalChem.Dynamics.CenterManifold.triangular_approximation
- FormalChem.Dynamics.CenterManifold.triangularOrbit_solves
- FormalChem.Dynamics.CenterManifold.triangular_escape
- FormalChem.Dynamics.CenterManifold.asymptoticallyStable_reduction
- FormalChem.Dynamics.CenterManifold.local_cutoff_pullback
- FormalChem.Dynamics.CenterManifold.linearExample_centerManifold
```

### `SA-M5-W36-CoupledCluster-v8`

```yaml
record_id: SA-M5-W36-CoupledCluster-v8
audit_kind: catalog_entry
entry_id: M5-W36-CoupledCluster
module: FormalChem/QuantumChemistry/CoupledCluster.lean
watched_files:
- Chemlib/Bridges/StoichiometricSystemInterface.lean
- Chemlib/ChemicalEngineering/ConsecutiveReactions.lean
- Chemlib/ChemicalEngineering/ConversionSelectivity.lean
- Chemlib/Composition/OpenNetworks.lean
- Chemlib/Composition/PetriNet.lean
- Chemlib/Composition/StoichiometricMonoid.lean
- Chemlib/ComputationalChemistry/CoupledClusterExponential.lean
- Chemlib/ComputationalChemistry/Equivariance.lean
- Chemlib/Dynamics/Flow.lean
- Chemlib/Dynamics/FlowClass.lean
- Chemlib/Foundations/ChemicalSystemClass.lean
- Chemlib/Foundations/DimensionalChemistry.lean
- Chemlib/Foundations/LinearTransportClass.lean
- Chemlib/Foundations/Premises.lean
- Chemlib/Foundations/QuantityBridge.lean
- Chemlib/Foundations/StoichiometricSystemClass.lean
- Chemlib/Foundations/Stoichiometry.lean
- Chemlib/Foundations/UnitSystems.lean
- Chemlib/Foundations/Units.lean
- Chemlib/Kinetics/MassAction.lean
- Chemlib/Kinetics/Network.lean
- Chemlib/Kinetics/ReactionNetworkClass.lean
- Chemlib/Kinetics/StoichiometryBridge.lean
- Chemlib/Meta/Attributes.lean
- Chemlib/Meta/Basic.lean
- Chemlib/Meta/DimEq.lean
- Chemlib/Meta/DomainSimpSets.lean
- Chemlib/Meta/MaxwellTactics.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/Meta/StoichTactics.lean
- Chemlib/Meta/ThermoTactics.lean
- Chemlib/QuantumChemistry/AngularMomentum.lean
- Chemlib/QuantumChemistry/BrillouinTheorem.lean
- Chemlib/QuantumChemistry/DeterminantExpansion.lean
- Chemlib/QuantumChemistry/HydrogenSpectrum.lean
- Chemlib/QuantumChemistry/LaguerrePoly.lean
- Chemlib/QuantumChemistry/MolecularPointGroupL2.lean
- Chemlib/QuantumChemistry/MolecularSymmetryAction.lean
- Chemlib/QuantumChemistry/Operators/BoundedEvolution.lean
- Chemlib/QuantumChemistry/Operators/CoulombSelfAdjointL2.lean
- Chemlib/QuantumChemistry/Operators/FreeLaplacianL2.lean
- Chemlib/QuantumChemistry/Operators/HamiltonianClass.lean
- Chemlib/QuantumChemistry/Operators/HamiltonianModels.lean
- Chemlib/QuantumChemistry/Operators/KatoRellich.lean
- Chemlib/QuantumChemistry/Operators/Rayleigh.lean
- Chemlib/QuantumChemistry/Operators/SelfAdjoint.lean
- Chemlib/QuantumChemistry/Operators/SpectralBridge.lean
- Chemlib/QuantumChemistry/Operators/Symmetric.lean
- Chemlib/QuantumChemistry/Operators/Unbounded.lean
- Chemlib/QuantumChemistry/Operators/Uncertainty.lean
- Chemlib/QuantumChemistry/PerturbationSeries.lean
- Chemlib/QuantumChemistry/SlaterDeterminant.lean
- Chemlib/QuantumChemistry/SpinHalf.lean
- Chemlib/QuantumChemistry/VariationalPrinciple.lean
- Chemlib/SpectroscopyAndPhotochemistry/DimensionalSpectroscopy.lean
- Chemlib/SpectroscopyAndPhotochemistry/RepresentationSelection.lean
- Chemlib/SpectroscopyAndPhotochemistry/SelectionRules.lean
- Chemlib/StatisticalMechanics/BoltzmannGibbs.lean
- Chemlib/StatisticalMechanics/CanonicalInterface.lean
- Chemlib/StatisticalMechanics/CanonicalSystem.lean
- Chemlib/StatisticalMechanics/Ensemble.lean
- Chemlib/StatisticalMechanics/FinsetEnsemble.lean
- Chemlib/StatisticalMechanics/HarmonicOscillatorEnsemble.lean
- Chemlib/StatisticalMechanics/MicrocanonicalEnsemble.lean
- Chemlib/Structure/AutomorphismActions.lean
- Chemlib/Structure/BurnsideOrbits.lean
- Chemlib/Structure/ChemicalGraph.lean
- Chemlib/Structure/DegreeSequences.lean
- Chemlib/Structure/Molecular.lean
- Chemlib/Structure/MolecularGraph.lean
- Chemlib/Structure/PointGroupOperations.lean
- Chemlib/Structure/PointGroupRepresentation.lean
- Chemlib/Structure/StructureClass.lean
- Chemlib/Structure/TetrahedralChirality.lean
- Chemlib/Thermodynamics/ChemicalEquilibrium.lean
- Chemlib/Thermodynamics/ChemicalEquilibrium/Basic.lean
- Chemlib/Thermodynamics/ChemicalPotential.lean
- Chemlib/Thermodynamics/EquationOfStateClass.lean
- Chemlib/Thermodynamics/EquationOfStateInterface.lean
- Chemlib/Thermodynamics/GibbsHelmholtz.lean
- Chemlib/Thermodynamics/MaxwellRelations.lean
- Chemlib/Thermodynamics/OpenThermodynamics.lean
- Chemlib/Thermodynamics/PhaseClass.lean
- Chemlib/Thermodynamics/StoichiometryBridge.lean
- Chemlib/Thermodynamics/VanDerWaals.lean
- FormalChem/QuantumChemistry/CoupledCluster.lean
- FormalChem/QuantumChemistry/CoupledCluster/PairModel.lean
- FormalChem/QuantumChemistry/MollerPlesset.lean
- FormalChem/QuantumChemistry/SecondQuantization.lean
- FormalChem/QuantumChemistry/SlaterCondonRules.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 2744cdb3be51204ff4f75c55949cd2f047e157f0
review_date: '2026-12-29'
scope: independent dual-blind semantic re-audit after the Lean v4.36.0 -> v4.37.1 and chemlib v0.33.1 -> v0.34.1 dependency
  migration at 7a218e6e
derived_status: fresh
supersedes: SA-M5-W36-CoupledCluster-v7
auditors:
  claude_sonnet_5_5: verified_with_caveats
  minimax_m4: verified_with_caveats
verdict: verified_with_caveats
caveats:
- Single-reference occupation-coordinate algebra truncated by the excitation rank, with intermediate normalisation of the
  reference coefficient.
- The commutator expansion is finite only because the cluster is nilpotent on the reference.
- Size extensivity is established for fragment-separable Hamiltonians, not for general truncated models.
provenance:
  generating_model_family: openai
  independent_of_author: true
  review_commit: 2744cdb3be51204ff4f75c55949cd2f047e157f0
notes: 'Post-migration re-audit at 2744cdb3 of migration commit 7a218e6e (Lean v4.36.0 -> v4.37.1, chemlib v0.33.1 -> v0.34.1).
  Owns 14 of the 72 changed statement fingerprints (FormalChem.QuantumChemistry.CoupledCluster.additive_correlation, FormalChem.QuantumChemistry.CoupledCluster.eigenstate_energy,
  FormalChem.QuantumChemistry.CoupledCluster.eigenstate_iff_projected, FormalChem.QuantumChemistry.CoupledCluster.exact_bch,
  FormalChem.QuantumChemistry.CoupledCluster.exponential_inverse, FormalChem.QuantumChemistry.CoupledCluster.finite_exponential,
  FormalChem.QuantumChemistry.CoupledCluster.fragment_projected_solution, FormalChem.QuantumChemistry.CoupledCluster.fragment_separation,
  FormalChem.QuantumChemistry.CoupledCluster.fragment_truncation, FormalChem.QuantumChemistry.CoupledCluster.nilpotent_cluster,
  FormalChem.QuantumChemistry.CoupledCluster.pair_cluster_restriction, FormalChem.QuantumChemistry.CoupledCluster.product_exponential,
  FormalChem.QuantumChemistry.CoupledCluster.size_extensivity, FormalChem.QuantumChemistry.CoupledCluster.two_body_bch); each
  is covered by an instance-path/representation-only transport theorem in FormalChemTest/MigrationV110Transport.lean and by
  the MigrationV110Transport.manifest.json binding. Changed local file(s): FormalChem/QuantumChemistry/SecondQuantization.lean.
  Statement elaboration shifted by Lean 4.37.1/Mathlib instance-path changes only (replay v14 + independent type-index/AST
  review): additive_correlation, eigenstate_energy, eigenstate_iff_projected, exact_bch, exponential_inverse, finite_exponential,
  fragment_projected_solution, fragment_separation, fragment_truncation, nilpotent_cluster, pair_cluster_restriction, product_exponential,
  size_extensivity, two_body_bch. Statement depends on definitions whose elaborated body changed only through Mathlib representation
  changes (lp/WithLp/Nonneg/Stieltjes coe/instance paths): FormalChem.QuantumChemistry.CoupledCluster.coords, FormalChem.QuantumChemistry.CoupledCluster.wavefunction.'
audited_declarations_count: 35
audited_declarations:
- FormalChem.QuantumChemistry.CoupledCluster.nilpotent_cluster
- FormalChem.QuantumChemistry.CoupledCluster.finite_exponential
- FormalChem.QuantumChemistry.CoupledCluster.exponential_inverse
- FormalChem.QuantumChemistry.CoupledCluster.adjoint_reference
- FormalChem.QuantumChemistry.CoupledCluster.intermediate_normalization
- FormalChem.QuantumChemistry.CoupledCluster.norm_strict
- FormalChem.QuantumChemistry.CoupledCluster.exact_bch
- FormalChem.QuantumChemistry.CoupledCluster.eigenstate_iff_projected
- FormalChem.QuantumChemistry.CoupledCluster.eigenstate_energy
- FormalChem.QuantumChemistry.CoupledCluster.two_body_bch
- FormalChem.QuantumChemistry.CoupledCluster.similarity_linear_coefficient
- FormalChem.QuantumChemistry.CoupledCluster.first_order_amplitudes
- FormalChem.QuantumChemistry.CoupledCluster.second_order_correlation
- FormalChem.QuantumChemistry.CoupledCluster.formal_mp2
- FormalChem.QuantumChemistry.CoupledCluster.disjoint_commute
- FormalChem.QuantumChemistry.CoupledCluster.product_exponential
- FormalChem.QuantumChemistry.CoupledCluster.fragment_separation
- FormalChem.QuantumChemistry.CoupledCluster.fragment_truncation
- FormalChem.QuantumChemistry.CoupledCluster.fragment_projected_solution
- FormalChem.QuantumChemistry.CoupledCluster.additive_correlation
- FormalChem.QuantumChemistry.CoupledCluster.size_extensivity
- FormalChem.QuantumChemistry.CoupledCluster.pair_cluster_restriction
- FormalChem.QuantumChemistry.CoupledCluster.modelAssumptions_nonempty
- FormalChem.QuantumChemistry.CoupledCluster.perturbationModelAssumptions_nonempty
- FormalChem.QuantumChemistry.CoupledCluster.fragmentSolutionAssumptions_nonempty
- FormalChem.QuantumChemistry.CoupledCluster.pair_root_properties
- FormalChem.QuantumChemistry.CoupledCluster.pair_ci_ground
- FormalChem.QuantumChemistry.CoupledCluster.cid_is_compression
- FormalChem.QuantumChemistry.CoupledCluster.pair_ccd_dimer
- FormalChem.QuantumChemistry.CoupledCluster.cid_strictly_above_ccd
- FormalChem.QuantumChemistry.CoupledCluster.pair_dimer_ground
- FormalChem.QuantumChemistry.CoupledCluster.pair_ccd_monomer
- FormalChem.QuantumChemistry.CoupledCluster.cisd_retained_space
- FormalChem.QuantumChemistry.CoupledCluster.cisd_size_failure
- FormalChem.QuantumChemistry.CoupledCluster.pairModelAssumptions_nonempty
```

### `SA-M5-W36-HyperfineStructure-v7`

```yaml
record_id: SA-M5-W36-HyperfineStructure-v7
audit_kind: catalog_entry
entry_id: M5-W36-HyperfineStructure
module: FormalChem/SpectroscopyAndPhotochemistry/HyperfineStructure.lean
watched_files:
- Chemlib/Bridges/StoichiometricSystemInterface.lean
- Chemlib/ChemicalEngineering/ConsecutiveReactions.lean
- Chemlib/ChemicalEngineering/ConversionSelectivity.lean
- Chemlib/Composition/OpenNetworks.lean
- Chemlib/Composition/PetriNet.lean
- Chemlib/Composition/StoichiometricMonoid.lean
- Chemlib/ComputationalChemistry/Equivariance.lean
- Chemlib/Dynamics/Flow.lean
- Chemlib/Dynamics/FlowClass.lean
- Chemlib/Foundations/ChemicalSystemClass.lean
- Chemlib/Foundations/DimensionalChemistry.lean
- Chemlib/Foundations/LinearTransportClass.lean
- Chemlib/Foundations/Premises.lean
- Chemlib/Foundations/QuantityBridge.lean
- Chemlib/Foundations/StoichiometricSystemClass.lean
- Chemlib/Foundations/Stoichiometry.lean
- Chemlib/Foundations/UnitSystems.lean
- Chemlib/Foundations/Units.lean
- Chemlib/Kinetics/MassAction.lean
- Chemlib/Kinetics/Network.lean
- Chemlib/Kinetics/ReactionNetworkClass.lean
- Chemlib/Kinetics/StoichiometryBridge.lean
- Chemlib/Meta/Attributes.lean
- Chemlib/Meta/Basic.lean
- Chemlib/Meta/DimEq.lean
- Chemlib/Meta/DomainSimpSets.lean
- Chemlib/Meta/MaxwellTactics.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/Meta/StoichTactics.lean
- Chemlib/Meta/ThermoTactics.lean
- Chemlib/QuantumChemistry/AngularMomentum.lean
- Chemlib/QuantumChemistry/ClebschGordan.lean
- Chemlib/QuantumChemistry/ClebschGordan/Units.lean
- Chemlib/QuantumChemistry/KramersDegeneracy.lean
- Chemlib/QuantumChemistry/Operators/BoundedEvolution.lean
- Chemlib/QuantumChemistry/Operators/HamiltonianClass.lean
- Chemlib/QuantumChemistry/Operators/HamiltonianModels.lean
- Chemlib/QuantumChemistry/Operators/Rayleigh.lean
- Chemlib/QuantumChemistry/Operators/SpectralBridge.lean
- Chemlib/QuantumChemistry/Operators/Symmetric.lean
- Chemlib/QuantumChemistry/Operators/Unbounded.lean
- Chemlib/QuantumChemistry/SpinHalf.lean
- Chemlib/QuantumChemistry/VariationalPrinciple.lean
- Chemlib/QuantumChemistry/WignerEckart.lean
- Chemlib/SpectroscopyAndPhotochemistry/DimensionalSpectroscopy.lean
- Chemlib/SpectroscopyAndPhotochemistry/KoopmansIonization.lean
- Chemlib/SpectroscopyAndPhotochemistry/RepresentationSelection.lean
- Chemlib/SpectroscopyAndPhotochemistry/SelectionRules.lean
- Chemlib/SpectroscopyAndPhotochemistry/TermSymbols.lean
- Chemlib/StatisticalMechanics/BoltzmannGibbs.lean
- Chemlib/StatisticalMechanics/CanonicalInterface.lean
- Chemlib/StatisticalMechanics/CanonicalSystem.lean
- Chemlib/StatisticalMechanics/Ensemble.lean
- Chemlib/StatisticalMechanics/FinsetEnsemble.lean
- Chemlib/StatisticalMechanics/HarmonicOscillatorEnsemble.lean
- Chemlib/StatisticalMechanics/MicrocanonicalEnsemble.lean
- Chemlib/Structure/AutomorphismActions.lean
- Chemlib/Structure/BurnsideOrbits.lean
- Chemlib/Structure/ChemicalGraph.lean
- Chemlib/Structure/DegreeSequences.lean
- Chemlib/Structure/Molecular.lean
- Chemlib/Structure/MolecularGraph.lean
- Chemlib/Structure/PointGroupOperations.lean
- Chemlib/Structure/PointGroupRepresentation.lean
- Chemlib/Structure/StructureClass.lean
- Chemlib/Structure/TetrahedralChirality.lean
- Chemlib/Thermodynamics/ChemicalEquilibrium.lean
- Chemlib/Thermodynamics/ChemicalEquilibrium/Basic.lean
- Chemlib/Thermodynamics/ChemicalPotential.lean
- Chemlib/Thermodynamics/EquationOfStateClass.lean
- Chemlib/Thermodynamics/EquationOfStateInterface.lean
- Chemlib/Thermodynamics/GibbsHelmholtz.lean
- Chemlib/Thermodynamics/MaxwellRelations.lean
- Chemlib/Thermodynamics/OpenThermodynamics.lean
- Chemlib/Thermodynamics/PhaseClass.lean
- Chemlib/Thermodynamics/StoichiometryBridge.lean
- Chemlib/Thermodynamics/VanDerWaals.lean
- FormalChem/SpectroscopyAndPhotochemistry/HyperfineStructure.lean
- FormalChem/SpectroscopyAndPhotochemistry/ZeemanEffect.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 2744cdb3be51204ff4f75c55949cd2f047e157f0
review_date: '2026-12-29'
scope: independent dual-blind semantic re-audit after the Lean v4.36.0 -> v4.37.1 and chemlib v0.33.1 -> v0.34.1 dependency
  migration at 7a218e6e
derived_status: fresh
supersedes: SA-M5-W36-HyperfineStructure-v6
auditors:
  claude_sonnet_5_5: verified_faithful
  minimax_m4: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  generating_model_family: openai
  independent_of_author: true
  review_commit: 2744cdb3be51204ff4f75c55949cd2f047e157f0
notes: Post-migration re-audit at 2744cdb3 of migration commit 7a218e6e (Lean v4.36.0 -> v4.37.1, chemlib v0.33.1 -> v0.34.1).
  Owns 0 of the 72 changed statement fingerprints.
audited_declarations_count: 27
audited_declarations:
- FormalChem.SpectroscopyAndPhotochemistry.HyperfineStructure.mem_allowedTwoF
- FormalChem.SpectroscopyAndPhotochemistry.HyperfineStructure.card_allowedTwoF
- FormalChem.SpectroscopyAndPhotochemistry.HyperfineStructure.allowed_iff_channel
- FormalChem.SpectroscopyAndPhotochemistry.HyperfineStructure.dimension_sum
- FormalChem.SpectroscopyAndPhotochemistry.HyperfineStructure.coupled_multiplets
- FormalChem.SpectroscopyAndPhotochemistry.HyperfineStructure.lande_interval
- FormalChem.SpectroscopyAndPhotochemistry.HyperfineStructure.lande_interval_ratio
- FormalChem.SpectroscopyAndPhotochemistry.HyperfineStructure.normalized_interval
- FormalChem.SpectroscopyAndPhotochemistry.HyperfineStructure.quadrupole_breaks_interval_rule
- FormalChem.SpectroscopyAndPhotochemistry.HyperfineStructure.dipole_center_of_gravity
- FormalChem.SpectroscopyAndPhotochemistry.HyperfineStructure.quadrupole_center_of_gravity
- FormalChem.SpectroscopyAndPhotochemistry.HyperfineStructure.spins_commute
- FormalChem.SpectroscopyAndPhotochemistry.HyperfineStructure.total_casimir_expansion
- FormalChem.SpectroscopyAndPhotochemistry.HyperfineStructure.spin_dot_from_casimirs
- FormalChem.SpectroscopyAndPhotochemistry.HyperfineStructure.spin_dot_eigenvalue
- FormalChem.SpectroscopyAndPhotochemistry.HyperfineStructure.dipole_hamiltonian_eigenvalue
- FormalChem.SpectroscopyAndPhotochemistry.HyperfineStructure.hyperfine_lande_projection
- FormalChem.SpectroscopyAndPhotochemistry.HyperfineStructure.weak_field_spacing
- FormalChem.SpectroscopyAndPhotochemistry.HyperfineStructure.nuclear_intertwining
- FormalChem.SpectroscopyAndPhotochemistry.HyperfineStructure.uncoupled_fixed_sector
- FormalChem.SpectroscopyAndPhotochemistry.HyperfineStructure.nuclear_selection
- FormalChem.SpectroscopyAndPhotochemistry.HyperfineStructure.electric_dipole_selection
- FormalChem.SpectroscopyAndPhotochemistry.HyperfineStructure.hydrogen_ground
- FormalChem.SpectroscopyAndPhotochemistry.HyperfineStructure.sodium_intervals
- FormalChem.SpectroscopyAndPhotochemistry.HyperfineStructure.sodium_hyperfine_lande
- FormalChem.SpectroscopyAndPhotochemistry.HyperfineStructure.sodium_quadrupole
- FormalChem.SpectroscopyAndPhotochemistry.HyperfineStructure.modelAssumptions_nonempty
```

### `SA-M5-W36-TreeIsomorphism-v7`

```yaml
record_id: SA-M5-W36-TreeIsomorphism-v7
audit_kind: catalog_entry
entry_id: M5-W36-TreeIsomorphism
module: FormalChem/Structure/TreeIsomorphism.lean
watched_files:
- Chemlib/Foundations/DimensionalChemistry.lean
- Chemlib/Foundations/Premises.lean
- Chemlib/Foundations/QuantityBridge.lean
- Chemlib/Foundations/UnitSystems.lean
- Chemlib/Foundations/Units.lean
- Chemlib/Meta/Attributes.lean
- Chemlib/Meta/Basic.lean
- Chemlib/Meta/DimEq.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/Structure/DegreeSequences.lean
- Chemlib/Structure/MolecularGraph.lean
- Chemlib/Structure/StructureClass.lean
- FormalChem/Structure/CanonicalLabelling.lean
- FormalChem/Structure/ColourRefinement.lean
- FormalChem/Structure/TreeIsomorphism.lean
- FormalChem/Structure/TreeIsomorphism/AHU.lean
- FormalChem/Structure/TreeIsomorphism/Radix.lean
- FormalChem/Structure/TreeIsomorphism/RootedTrees.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 2744cdb3be51204ff4f75c55949cd2f047e157f0
review_date: '2026-12-29'
scope: independent dual-blind semantic re-audit after the Lean v4.36.0 -> v4.37.1 and chemlib v0.33.1 -> v0.34.1 dependency
  migration at 7a218e6e
derived_status: fresh
supersedes: SA-M5-W36-TreeIsomorphism-v6
auditors:
  claude_sonnet_5_5: verified_with_caveats
  minimax_m4: verified_with_caveats
verdict: verified_with_caveats
caveats:
- Canonical words apply to finite labelled trees with a fixed label alphabet.
- The ahuSteps linear bound counts unit-cost word-RAM operations for a fixed alphabet with constant-time child access.
- Centroid rooting chooses among one or two centroids, and the graph representation serves only as specification.
provenance:
  generating_model_family: openai
  independent_of_author: true
  review_commit: 2744cdb3be51204ff4f75c55949cd2f047e157f0
notes: 'Post-migration re-audit at 2744cdb3 of migration commit 7a218e6e (Lean v4.36.0 -> v4.37.1, chemlib v0.33.1 -> v0.34.1).
  Owns 0 of the 72 changed statement fingerprints. Changed local file(s): FormalChem/Structure/TreeIsomorphism/AHU.lean. Module(s)
  touched by the migration commit with proof-only edits; statement kernel fingerprints unchanged.'
audited_declarations_count: 30
audited_declarations:
- FormalChem.Structure.TreeIsomorphism.avoid_iff_reachable_induce
- FormalChem.Structure.TreeIsomorphism.isCentroid_iff
- FormalChem.Structure.TreeIsomorphism.centroid_exists
- FormalChem.Structure.TreeIsomorphism.centroids_adjacent
- FormalChem.Structure.TreeIsomorphism.centroid_card
- FormalChem.Structure.TreeIsomorphism.centroid_edge_halves
- FormalChem.Structure.TreeIsomorphism.centroid_edge_components
- FormalChem.Structure.TreeIsomorphism.centroid_iso
- FormalChem.Structure.TreeIsomorphism.centroids_map
- FormalChem.Structure.TreeIsomorphism.Pointed.iso_iff_rootedIso
- FormalChem.Structure.TreeIsomorphism.centroid_iff_minimizes
- FormalChem.Structure.TreeIsomorphism.rootAt_size
- FormalChem.Structure.TreeIsomorphism.rootAt_iso_iff
- FormalChem.Structure.TreeIsomorphism.unrootedCanon_attained
- FormalChem.Structure.TreeIsomorphism.labelledTreeIso_iff_unrootedCanon
- FormalChem.Structure.TreeIsomorphism.refinement_of_equal_words
- FormalChem.Structure.TreeIsomorphism.butane_isobutane_distinguished
- FormalChem.Structure.TreeIsomorphism.butane_reindexing
- FormalChem.Structure.TreeIsomorphism.AHU.levelRanks_spec
- FormalChem.Structure.TreeIsomorphism.AHU.rootIDs_eq_iff
- FormalChem.Structure.TreeIsomorphism.AHU.canonicalWord_eq
- FormalChem.Structure.TreeIsomorphism.AHU.childRankEntries_eq
- FormalChem.Structure.TreeIsomorphism.AHU.canonicalWordWithSteps_correct
- FormalChem.Structure.TreeIsomorphism.AHU.ahuSteps_linear
- FormalChem.Structure.TreeIsomorphism.Radix.sortTuples_spec
- FormalChem.Structure.TreeIsomorphism.Radix.tupleSteps_bound
- FormalChem.Structure.TreeIsomorphism.parse_canonString
- FormalChem.Structure.TreeIsomorphism.canonString_prefix_free
- FormalChem.Structure.TreeIsomorphism.rootedIso_iff_canonString
- FormalChem.Structure.TreeIsomorphism.canonString_length
```

### `SA-M5-W36-TwoPhotonAbsorption-v8`

```yaml
record_id: SA-M5-W36-TwoPhotonAbsorption-v8
audit_kind: catalog_entry
entry_id: M5-W36-TwoPhotonAbsorption
module: FormalChem/SpectroscopyAndPhotochemistry/TwoPhotonAbsorption.lean
watched_files:
- Chemlib/Bridges/StoichiometricSystemInterface.lean
- Chemlib/ChemicalEngineering/ConsecutiveReactions.lean
- Chemlib/ChemicalEngineering/ConversionSelectivity.lean
- Chemlib/Composition/OpenNetworks.lean
- Chemlib/Composition/PetriNet.lean
- Chemlib/Composition/StoichiometricMonoid.lean
- Chemlib/Dynamics/Flow.lean
- Chemlib/Dynamics/FlowClass.lean
- Chemlib/Foundations/ChemicalSystemClass.lean
- Chemlib/Foundations/DimensionalChemistry.lean
- Chemlib/Foundations/LinearTransportClass.lean
- Chemlib/Foundations/Premises.lean
- Chemlib/Foundations/QuantityBridge.lean
- Chemlib/Foundations/StoichiometricSystemClass.lean
- Chemlib/Foundations/Stoichiometry.lean
- Chemlib/Foundations/UnitSystems.lean
- Chemlib/Foundations/Units.lean
- Chemlib/Kinetics/MassAction.lean
- Chemlib/Kinetics/Network.lean
- Chemlib/Kinetics/ReactionNetworkClass.lean
- Chemlib/Kinetics/StoichiometryBridge.lean
- Chemlib/Meta/Attributes.lean
- Chemlib/Meta/Basic.lean
- Chemlib/Meta/DimEq.lean
- Chemlib/Meta/DomainSimpSets.lean
- Chemlib/Meta/MaxwellTactics.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/Meta/StoichTactics.lean
- Chemlib/Meta/ThermoTactics.lean
- Chemlib/QuantumChemistry/HydrogenSpectrum.lean
- Chemlib/QuantumChemistry/KramersDegeneracy.lean
- Chemlib/QuantumChemistry/LaguerrePoly.lean
- Chemlib/QuantumChemistry/Operators/BoundedEvolution.lean
- Chemlib/QuantumChemistry/Operators/HamiltonianClass.lean
- Chemlib/QuantumChemistry/Operators/HamiltonianModels.lean
- Chemlib/QuantumChemistry/Operators/Rayleigh.lean
- Chemlib/QuantumChemistry/Operators/SpectralBridge.lean
- Chemlib/QuantumChemistry/Operators/Symmetric.lean
- Chemlib/QuantumChemistry/Operators/Unbounded.lean
- Chemlib/QuantumChemistry/SpinHalf.lean
- Chemlib/QuantumChemistry/VariationalPrinciple.lean
- Chemlib/SpectroscopyAndPhotochemistry/DimensionalSpectroscopy.lean
- Chemlib/SpectroscopyAndPhotochemistry/EinsteinCoefficients.lean
- Chemlib/SpectroscopyAndPhotochemistry/KoopmansIonization.lean
- Chemlib/SpectroscopyAndPhotochemistry/TermSymbols.lean
- Chemlib/SpectroscopyAndPhotochemistry/TwoLevelRabi.lean
- Chemlib/StatisticalMechanics/BoltzmannGibbs.lean
- Chemlib/StatisticalMechanics/CanonicalInterface.lean
- Chemlib/StatisticalMechanics/CanonicalSystem.lean
- Chemlib/StatisticalMechanics/Ensemble.lean
- Chemlib/StatisticalMechanics/FinsetEnsemble.lean
- Chemlib/StatisticalMechanics/HarmonicOscillatorEnsemble.lean
- Chemlib/StatisticalMechanics/MicrocanonicalEnsemble.lean
- Chemlib/Thermodynamics/ChemicalEquilibrium.lean
- Chemlib/Thermodynamics/ChemicalEquilibrium/Basic.lean
- Chemlib/Thermodynamics/ChemicalPotential.lean
- Chemlib/Thermodynamics/EquationOfStateClass.lean
- Chemlib/Thermodynamics/EquationOfStateInterface.lean
- Chemlib/Thermodynamics/GibbsHelmholtz.lean
- Chemlib/Thermodynamics/MaxwellRelations.lean
- Chemlib/Thermodynamics/OpenThermodynamics.lean
- Chemlib/Thermodynamics/PhaseClass.lean
- Chemlib/Thermodynamics/StoichiometryBridge.lean
- Chemlib/Thermodynamics/VanDerWaals.lean
- FormalChem/SpectroscopyAndPhotochemistry/FermiGoldenRule.lean
- FormalChem/SpectroscopyAndPhotochemistry/TwoPhotonAbsorption.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 2744cdb3be51204ff4f75c55949cd2f047e157f0
review_date: '2026-12-29'
scope: independent dual-blind semantic re-audit after the Lean v4.36.0 -> v4.37.1 and chemlib v0.33.1 -> v0.34.1 dependency
  migration at 7a218e6e
derived_status: fresh
supersedes: SA-M5-W36-TwoPhotonAbsorption-v7
auditors:
  claude_sonnet_5_5: verified_with_caveats
  minimax_m4: verified_with_caveats
verdict: verified_with_caveats
caveats:
- Positive-frequency branch of a weak classical field with a finite intermediate manifold and nonresonant virtual states.
- Across the observation band the projected dipoles are constant, the density may vary, and the outer one-photon resonances
  are excluded.
- The golden-rule coefficient integrates the final energy before the long-time limit.
provenance:
  generating_model_family: openai
  independent_of_author: true
  review_commit: 2744cdb3be51204ff4f75c55949cd2f047e157f0
notes: Post-migration re-audit at 2744cdb3 of migration commit 7a218e6e (Lean v4.36.0 -> v4.37.1, chemlib v0.33.1 -> v0.34.1).
  Owns 0 of the 72 changed statement fingerprints.
audited_declarations_count: 36
audited_declarations:
- FormalChem.SpectroscopyAndPhotochemistry.TwoPhotonAbsorption.kernel_off_resonance
- FormalChem.SpectroscopyAndPhotochemistry.TwoPhotonAbsorption.kernel_resonance
- FormalChem.SpectroscopyAndPhotochemistry.TwoPhotonAbsorption.ordered_integral
- FormalChem.SpectroscopyAndPhotochemistry.TwoPhotonAbsorption.ModelAssumptions.dyson_eq
- FormalChem.SpectroscopyAndPhotochemistry.TwoPhotonAbsorption.ModelAssumptions.transient_div_time_bound
- FormalChem.SpectroscopyAndPhotochemistry.TwoPhotonAbsorption.ModelAssumptions.transient_div_time_limit
- FormalChem.SpectroscopyAndPhotochemistry.TwoPhotonAbsorption.dyson_rate_limit
- FormalChem.SpectroscopyAndPhotochemistry.TwoPhotonAbsorption.two_color_dyson
- FormalChem.SpectroscopyAndPhotochemistry.TwoPhotonAbsorption.two_color_rate_limit
- FormalChem.SpectroscopyAndPhotochemistry.TwoPhotonAbsorption.identical_color_reduction
- FormalChem.SpectroscopyAndPhotochemistry.TwoPhotonAbsorption.BeamAssumptions.field_rate
- FormalChem.SpectroscopyAndPhotochemistry.TwoPhotonAbsorption.BeamAssumptions.quadratic_scaling
- FormalChem.SpectroscopyAndPhotochemistry.TwoPhotonAbsorption.BeamAssumptions.rate_positive
- FormalChem.SpectroscopyAndPhotochemistry.TwoPhotonAbsorption.BeamAssumptions.rate_strictMono
- FormalChem.SpectroscopyAndPhotochemistry.TwoPhotonAbsorption.BeamAssumptions.rate_eq_flux_squared
- FormalChem.SpectroscopyAndPhotochemistry.TwoPhotonAbsorption.BeamAssumptions.one_photon_field_rate
- FormalChem.SpectroscopyAndPhotochemistry.TwoPhotonAbsorption.BeamAssumptions.linear_scaling
- FormalChem.SpectroscopyAndPhotochemistry.TwoPhotonAbsorption.BeamAssumptions.ratio_scaling
- FormalChem.SpectroscopyAndPhotochemistry.TwoPhotonAbsorption.monochromatic_rate_limit
- FormalChem.SpectroscopyAndPhotochemistry.TwoPhotonAbsorption.parity_eigenvector
- FormalChem.SpectroscopyAndPhotochemistry.TwoPhotonAbsorption.parity_involution
- FormalChem.SpectroscopyAndPhotochemistry.TwoPhotonAbsorption.parity_selfadjoint
- FormalChem.SpectroscopyAndPhotochemistry.TwoPhotonAbsorption.parity_unitary
- FormalChem.SpectroscopyAndPhotochemistry.TwoPhotonAbsorption.ParityAssumptions.one_photon_forbidden
- FormalChem.SpectroscopyAndPhotochemistry.TwoPhotonAbsorption.ParityAssumptions.path_selection
- FormalChem.SpectroscopyAndPhotochemistry.TwoPhotonAbsorption.ParityAssumptions.two_photon_forbidden
- FormalChem.SpectroscopyAndPhotochemistry.TwoPhotonAbsorption.ThreeLevelAssumptions.allowed_transition
- FormalChem.SpectroscopyAndPhotochemistry.TwoPhotonAbsorption.ThreeLevelAssumptions.three_level_witness
- FormalChem.SpectroscopyAndPhotochemistry.TwoPhotonAbsorption.modelAssumptions_nonempty
- FormalChem.SpectroscopyAndPhotochemistry.TwoPhotonAbsorption.bandAssumptions_nonempty
- FormalChem.SpectroscopyAndPhotochemistry.TwoPhotonAbsorption.secondColorAssumptions_nonempty
- FormalChem.SpectroscopyAndPhotochemistry.TwoPhotonAbsorption.twoColorBandAssumptions_nonempty
- FormalChem.SpectroscopyAndPhotochemistry.TwoPhotonAbsorption.beamAssumptions_nonempty
- FormalChem.SpectroscopyAndPhotochemistry.TwoPhotonAbsorption.parityAssumptions_nonempty
- FormalChem.SpectroscopyAndPhotochemistry.TwoPhotonAbsorption.nontrivial_bandAssumptions_witness
- FormalChem.SpectroscopyAndPhotochemistry.TwoPhotonAbsorption.nontrivial_twoColorBandAssumptions_witness
```

### `SA-M5-W37-HosoyaIndex-v6`

```yaml
record_id: SA-M5-W37-HosoyaIndex-v6
audit_kind: catalog_entry
entry_id: M5-W37-HosoyaIndex
module: FormalChem/Structure/HosoyaIndex.lean
watched_files:
- Chemlib/Foundations/DimensionalChemistry.lean
- Chemlib/Foundations/LinearTransportClass.lean
- Chemlib/Foundations/PerronFrobenius.lean
- Chemlib/Foundations/Premises.lean
- Chemlib/Foundations/QuantityBridge.lean
- Chemlib/Foundations/UnitSystems.lean
- Chemlib/Foundations/Units.lean
- Chemlib/Meta/Attributes.lean
- Chemlib/Meta/Basic.lean
- Chemlib/Meta/DimEq.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/Structure/AdjacencySpectrum.lean
- Chemlib/Structure/MatchingPolynomial.lean
- Chemlib/Structure/MolecularGraph.lean
- Chemlib/Structure/SachsTheorem.lean
- Chemlib/Structure/SachsTheorem/Basic.lean
- Chemlib/Structure/StructureClass.lean
- FormalChem/Structure/HosoyaIndex.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 2744cdb3be51204ff4f75c55949cd2f047e157f0
review_date: '2026-12-29'
scope: independent dual-blind semantic re-audit after the Lean v4.36.0 -> v4.37.1 and chemlib v0.33.1 -> v0.34.1 dependency
  migration at 7a218e6e
derived_status: fresh
supersedes: SA-M5-W37-HosoyaIndex-v5
auditors:
  claude_sonnet_5_5: verified_faithful
  minimax_m4: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  generating_model_family: openai
  independent_of_author: true
  review_commit: 2744cdb3be51204ff4f75c55949cd2f047e157f0
notes: Post-migration re-audit at 2744cdb3 of migration commit 7a218e6e (Lean v4.36.0 -> v4.37.1, chemlib v0.33.1 -> v0.34.1).
  Owns 0 of the 72 changed statement fingerprints.
audited_declarations_count: 23
audited_declarations:
- FormalChem.Structure.HosoyaIndex.hosoyaIndex_eq_sum_matchingCount
- FormalChem.Structure.HosoyaIndex.matchingCount_halfOrder
- FormalChem.Structure.HosoyaIndex.matchingCoeff
- FormalChem.Structure.HosoyaIndex.matchingGeneratingPoly_eval_one
- FormalChem.Structure.HosoyaIndex.card_edges_add_one_le
- FormalChem.Structure.HosoyaIndex.one_le_hosoyaIndex
- FormalChem.Structure.HosoyaIndex.hosoyaIndex_bot
- FormalChem.Structure.HosoyaIndex.hosoyaIndex_eq_one_iff
- FormalChem.Structure.HosoyaIndex.hosoyaIndex_iso
- FormalChem.Structure.HosoyaIndex.matchingPoly_eval_I
- FormalChem.Structure.HosoyaIndex.hosoyaIndex_delete_edge
- FormalChem.Structure.HosoyaIndex.hosoyaIndex_delete_vertex
- FormalChem.Structure.HosoyaIndex.hosoyaIndex_leaf
- FormalChem.Structure.HosoyaIndex.hosoyaIndex_disjoint_union
- FormalChem.Structure.HosoyaIndex.hosoyaIndex_connectedComponents
- FormalChem.Structure.HosoyaIndex.hosoyaIndex_path
- FormalChem.Structure.HosoyaIndex.hosoyaIndex_cycle
- FormalChem.Structure.HosoyaIndex.hosoyaIndex_star
- FormalChem.Structure.HosoyaIndex.hosoyaIndex_le_fib_of_isAcyclic
- FormalChem.Structure.HosoyaIndex.hosoyaIndex_tree_bounds
- FormalChem.Structure.HosoyaIndex.hosoyaIndex_star_lt_path
- FormalChem.Structure.HosoyaIndex.butane_isomers
- FormalChem.Structure.HosoyaIndex.pentane_isomers
```

### `SA-M5-W37-OscillatoryInstability-v9`

```yaml
record_id: SA-M5-W37-OscillatoryInstability-v9
audit_kind: catalog_entry
entry_id: M5-W37-OscillatoryInstability
module: FormalChem/Kinetics/OscillatoryInstability.lean
watched_files:
- Chemlib/Biochemistry/HaldaneRelationReversibleKinetics.lean
- Chemlib/Bridges/StoichiometricSystemInterface.lean
- Chemlib/ChemicalEngineering/ConsecutiveReactions.lean
- Chemlib/ChemicalEngineering/ConversionSelectivity.lean
- Chemlib/Composition/OpenNetworks.lean
- Chemlib/Composition/PetriNet.lean
- Chemlib/Composition/StoichiometricMonoid.lean
- Chemlib/Dynamics/BendixsonDulac.lean
- Chemlib/Dynamics/Brusselator.lean
- Chemlib/Dynamics/DetailedBalance.lean
- Chemlib/Dynamics/FirstIntegrals.lean
- Chemlib/Dynamics/Flow.lean
- Chemlib/Dynamics/FlowClass.lean
- Chemlib/Dynamics/LaSalle.lean
- Chemlib/Dynamics/LinearSystems.lean
- Chemlib/Dynamics/LogisticGrowth.lean
- Chemlib/Dynamics/LotkaVolterra.lean
- Chemlib/Dynamics/ScalarFlows.lean
- Chemlib/Electrochemistry/ButlerVolmer.lean
- Chemlib/Electrochemistry/ElectrochemicalPotential.lean
- Chemlib/Electrochemistry/InterfaceKinetics.lean
- Chemlib/Electrochemistry/Marcus.lean
- Chemlib/Electrochemistry/NernstEquation.lean
- Chemlib/Foundations/ChemicalSystemClass.lean
- Chemlib/Foundations/DimensionalChemistry.lean
- Chemlib/Foundations/DirectedMatrixTree.lean
- Chemlib/Foundations/LinearTransportClass.lean
- Chemlib/Foundations/MatrixTree.lean
- Chemlib/Foundations/PerronFrobenius.lean
- Chemlib/Foundations/Premises.lean
- Chemlib/Foundations/QuantityBridge.lean
- Chemlib/Foundations/StoichiometricSystemClass.lean
- Chemlib/Foundations/Stoichiometry.lean
- Chemlib/Foundations/UnitSystems.lean
- Chemlib/Foundations/Units.lean
- Chemlib/Kinetics/ActivatedRateClass.lean
- Chemlib/Kinetics/ActivatedRateInterface.lean
- Chemlib/Kinetics/ArrheniusLaw.lean
- Chemlib/Kinetics/Autocatalysis.lean
- Chemlib/Kinetics/CollisionTheory.lean
- Chemlib/Kinetics/DetailedBalance.lean
- Chemlib/Kinetics/EquilibriumFromKinetics.lean
- Chemlib/Kinetics/FirstOrderRateLaws.lean
- Chemlib/Kinetics/MassAction.lean
- Chemlib/Kinetics/Network.lean
- Chemlib/Kinetics/ReactionNetworkClass.lean
- Chemlib/Kinetics/RelaxationStability.lean
- Chemlib/Kinetics/ReversibleClass.lean
- Chemlib/Kinetics/ReversibleFirstOrder.lean
- Chemlib/Kinetics/ReversibleInterface.lean
- Chemlib/Kinetics/StoichiometryBridge.lean
- Chemlib/Kinetics/TransitionStateTheory.lean
- Chemlib/Meta/Attributes.lean
- Chemlib/Meta/Basic.lean
- Chemlib/Meta/DimEq.lean
- Chemlib/Meta/DomainSimpSets.lean
- Chemlib/Meta/MaxwellTactics.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/Meta/StoichTactics.lean
- Chemlib/Meta/ThermoTactics.lean
- Chemlib/Meta/UnitConvertTactics.lean
- Chemlib/StatisticalMechanics/CanonicalInterface.lean
- Chemlib/StatisticalMechanics/Equipartition.lean
- Chemlib/SurfaceAndCatalysis/CatalyticCycle.lean
- Chemlib/Thermodynamics/ChemicalEquilibrium.lean
- Chemlib/Thermodynamics/ChemicalEquilibrium/Basic.lean
- Chemlib/Thermodynamics/ChemicalPotential.lean
- Chemlib/Thermodynamics/EquationOfStateClass.lean
- Chemlib/Thermodynamics/EquationOfStateInterface.lean
- Chemlib/Thermodynamics/GibbsHelmholtz.lean
- Chemlib/Thermodynamics/MaxwellRelations.lean
- Chemlib/Thermodynamics/OpenThermodynamics.lean
- Chemlib/Thermodynamics/PhaseClass.lean
- Chemlib/Thermodynamics/StoichiometryBridge.lean
- Chemlib/Thermodynamics/VanDerWaals.lean
- FormalChem/Dynamics/PoincareBendixson.lean
- FormalChem/Dynamics/PoincareBendixson/FlowBox.lean
- FormalChem/Kinetics/OscillatoryInstability.lean
- FormalChem/Kinetics/OscillatoryInstability/Amplitude.lean
- FormalChem/Kinetics/OscillatoryInstability/NormalForm.lean
- FormalChem/Kinetics/OscillatoryInstability/ReturnMap.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 2744cdb3be51204ff4f75c55949cd2f047e157f0
review_date: '2026-12-29'
scope: independent dual-blind semantic re-audit after the Lean v4.36.0 -> v4.37.1 and chemlib v0.33.1 -> v0.34.1 dependency
  migration at 7a218e6e
derived_status: fresh
supersedes: SA-M5-W37-OscillatoryInstability-v8
auditors:
  claude_sonnet_5_5: verified_with_caveats
  minimax_m4: verified_with_caveats
verdict: verified_with_caveats
caveats:
- Six statement fingerprints changed solely because IsPeriodicOrbit now resolves to Chemlib.Dynamics.BendixsonDulac.IsPeriodicOrbit,
  a 1:1 upstream promotion of the retired local structure; during that upstream promotion the module source blob was unchanged.
- Post-migration statement types substitute Chemlib.Dynamics.LaSalle.FlowModel for the retired Chemlib.Dynamics.LaSalle.ModelAssumptions;
  the two structures carry identical flow and solves fields, and scripts/replay_transport.py verifies at both pinned commits
  that the transport left-hand side is byte-identical to the pre-migration declaration type AST and that the right-hand side
  equals the post-migration type, using only propext, Classical.choice and Quot.sound and with no path from the proof term
  to the migrated conclusion. Downstream consumers of these declarations must adopt the FlowModel spelling.
- 'Post-migration statement types substitute Chemlib.Kinetics.Autocatalysis.ModelAssumptions -> Chemlib.Kinetics.Autocatalysis.AutocatalysisModel,
  Chemlib.Dynamics.Brusselator.ModelAssumptions -> Chemlib.Dynamics.Brusselator.BrusselatorParameters for the retired chemlib@v0.32.0
  names. Every substituted structure is a field-for-field rename, and FormalChemTest/MigrationV100Transport.lean proves the
  locked declaration type at both endpoints: scripts/replay_transport.py verifies at both pinned commits that the transport
  left-hand side is byte-identical to the pre-migration declaration type AST and that the right-hand side equals the post-migration
  type, using only propext, Classical.choice and Quot.sound and with no path from the proof term to the migrated conclusion.
  Downstream consumers of these declarations must adopt the new spellings.'
provenance:
  generating_model_family: openai
  independent_of_author: true
  review_commit: 2744cdb3be51204ff4f75c55949cd2f047e157f0
notes: Post-migration re-audit at 2744cdb3 of migration commit 7a218e6e (Lean v4.36.0 -> v4.37.1, chemlib v0.33.1 -> v0.34.1).
  Owns 0 of the 72 changed statement fingerprints.
audited_declarations_count: 46
audited_declarations:
- FormalChem.Kinetics.OscillatoryInstability.energy_zero_iff
- FormalChem.Kinetics.OscillatoryInstability.displacement_velocity
- FormalChem.Kinetics.OscillatoryInstability.nonlinear_energy_estimate
- FormalChem.Kinetics.OscillatoryInstability.nonlinear_sink
- FormalChem.Kinetics.OscillatoryInstability.source_trapping_annulus
- FormalChem.Kinetics.OscillatoryInstability.supercritical_periodic_orbit
- FormalChem.Kinetics.OscillatoryInstability.transverse_variation_after_period
- FormalChem.Kinetics.OscillatoryInstability.nonlinear_asymptotic_stability
- FormalChem.Kinetics.OscillatoryInstability.nonlinear_source_escape
- FormalChem.Kinetics.OscillatoryInstability.local_amplitude_equation
- FormalChem.Kinetics.OscillatoryInstability.local_cycle_amplitude
- FormalChem.Kinetics.OscillatoryInstability.attracting_hopf_branch
- FormalChem.Kinetics.OscillatoryInstability.positive_equilibrium_jacobian
- FormalChem.Kinetics.OscillatoryInstability.dimensional_equilibrium
- FormalChem.Kinetics.OscillatoryInstability.nondimensionalization
- FormalChem.Kinetics.OscillatoryInstability.dimensional_threshold
- FormalChem.Kinetics.OscillatoryInstability.autocatalytic_slice
- FormalChem.Kinetics.OscillatoryInstability.homogeneous_threshold
- FormalChem.Kinetics.OscillatoryInstability.critical_spectrum
- FormalChem.Kinetics.OscillatoryInstability.focus_interval
- FormalChem.Kinetics.OscillatoryInstability.translated_field
- FormalChem.Kinetics.OscillatoryInstability.rotation_coordinates
- FormalChem.Kinetics.OscillatoryInstability.firstLyapunov_value
- FormalChem.Kinetics.OscillatoryInstability.coefficient_normalization
- FormalChem.Kinetics.OscillatoryInstability.supercritical_crossing
- FormalChem.Kinetics.OscillatoryInstability.velocity_zero_iff
- FormalChem.Kinetics.OscillatoryInstability.cycleRadius_scaling
- FormalChem.Kinetics.OscillatoryInstability.radialSolution_solves
- FormalChem.Kinetics.OscillatoryInstability.radial_exponential_attraction
- FormalChem.Kinetics.OscillatoryInstability.periodic_radius_unique
- FormalChem.Kinetics.OscillatoryInstability.unit_feed_example
- FormalChem.Kinetics.OscillatoryInstability.normal_cycle
- FormalChem.Kinetics.OscillatoryInstability.normal_cycle_unique
- FormalChem.Kinetics.OscillatoryInstability.autocatalytic_gain
- FormalChem.Kinetics.OscillatoryInstability.spectrum_sides
- FormalChem.Kinetics.OscillatoryInstability.normal_radial_stability
- FormalChem.Kinetics.OscillatoryInstability.compact_polygon
- FormalChem.Kinetics.OscillatoryInstability.steadyState_interior
- FormalChem.Kinetics.OscillatoryInstability.inward_velocity
- FormalChem.Kinetics.OscillatoryInstability.polygon_invariant
- FormalChem.Kinetics.OscillatoryInstability.forward_existence
- FormalChem.Kinetics.OscillatoryInstability.stays_above
- FormalChem.Kinetics.OscillatoryInstability.bounded_extension
- FormalChem.Kinetics.OscillatoryInstability.complete_model
- FormalChem.Kinetics.OscillatoryInstability.invariant_for_extension
- FormalChem.Kinetics.OscillatoryInstability.cycle_of_section
```

### `SA-M5-W37-SandEquation-v11`

```yaml
record_id: SA-M5-W37-SandEquation-v11
audit_kind: catalog_entry
entry_id: M5-W37-SandEquation
module: FormalChem/Electrochemistry/SandEquation.lean
watched_files:
- Chemlib/Bridges/LinearTransportInterface.lean
- Chemlib/Bridges/StoichiometricSystemInterface.lean
- Chemlib/ChemicalEngineering/ConsecutiveReactions.lean
- Chemlib/ChemicalEngineering/ConversionSelectivity.lean
- Chemlib/ChemicalEngineering/DimensionalTransport.lean
- Chemlib/ChemicalEngineering/FickDiffusion.lean
- Chemlib/ChemicalEngineering/HagenPoiseuille.lean
- Chemlib/ChemicalEngineering/Transport.lean
- Chemlib/Composition/OpenNetworks.lean
- Chemlib/Composition/PetriNet.lean
- Chemlib/Composition/StoichiometricMonoid.lean
- Chemlib/Dynamics/Flow.lean
- Chemlib/Dynamics/FlowClass.lean
- Chemlib/Electrochemistry/ElectrochemicalPotential.lean
- Chemlib/Electrochemistry/LimitingCurrent.lean
- Chemlib/Electrochemistry/NernstPlanck.lean
- Chemlib/EnvironmentalAndGeochemistry/ContaminantTransport.lean
- Chemlib/EnvironmentalAndGeochemistry/DarcyFlow.lean
- Chemlib/EnvironmentalAndGeochemistry/Units.lean
- Chemlib/Foundations/ChemicalSystemClass.lean
- Chemlib/Foundations/DimensionalChemistry.lean
- Chemlib/Foundations/LinearTransportClass.lean
- Chemlib/Foundations/Premises.lean
- Chemlib/Foundations/QuantityBridge.lean
- Chemlib/Foundations/StoichiometricSystemClass.lean
- Chemlib/Foundations/Stoichiometry.lean
- Chemlib/Foundations/UnitSystems.lean
- Chemlib/Foundations/Units.lean
- Chemlib/Kinetics/MassAction.lean
- Chemlib/Kinetics/Network.lean
- Chemlib/Kinetics/ReactionNetworkClass.lean
- Chemlib/Kinetics/StoichiometryBridge.lean
- Chemlib/Meta/Attributes.lean
- Chemlib/Meta/Basic.lean
- Chemlib/Meta/DimEq.lean
- Chemlib/Meta/DomainSimpSets.lean
- Chemlib/Meta/MaxwellTactics.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/Meta/StoichTactics.lean
- Chemlib/Meta/ThermoTactics.lean
- Chemlib/Thermodynamics/ChemicalEquilibrium.lean
- Chemlib/Thermodynamics/ChemicalEquilibrium/Basic.lean
- Chemlib/Thermodynamics/ChemicalPotential.lean
- Chemlib/Thermodynamics/ClausiusInequality.lean
- Chemlib/Thermodynamics/EntropyProduction.lean
- Chemlib/Thermodynamics/EquationOfStateClass.lean
- Chemlib/Thermodynamics/EquationOfStateInterface.lean
- Chemlib/Thermodynamics/GibbsHelmholtz.lean
- Chemlib/Thermodynamics/MaxwellRelations.lean
- Chemlib/Thermodynamics/OpenThermodynamics.lean
- Chemlib/Thermodynamics/PhaseClass.lean
- Chemlib/Thermodynamics/StoichiometryBridge.lean
- Chemlib/Thermodynamics/Units.lean
- Chemlib/Thermodynamics/VanDerWaals.lean
- FormalChem/Electrochemistry/CottrellResponse.lean
- FormalChem/Electrochemistry/SandEquation.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 2744cdb3be51204ff4f75c55949cd2f047e157f0
review_date: '2026-12-29'
scope: independent dual-blind semantic re-audit after the Lean v4.36.0 -> v4.37.1 and chemlib v0.33.1 -> v0.34.1 dependency
  migration at 7a218e6e
derived_status: fresh
supersedes: SA-M5-W37-SandEquation-v10
auditors:
  claude_sonnet_5_5: verified_with_caveats
  minimax_m4: verified_with_caveats
verdict: verified_with_caveats
caveats:
- Models constant-current chronopotentiometry with semi-infinite one-dimensional planar Fickian diffusion of a single electroactive
  species at constant diffusivity; migration, convection, double-layer charging, homogeneous reactions, finite-domain confinement,
  and secondary processes are excluded.
- Physical single-species validity ends at the Sand transition time where surface concentration vanishes uniquely; negative
  surface concentrations afterward are only the analytical continuation.
provenance:
  generating_model_family: openai
  independent_of_author: true
  review_commit: 2744cdb3be51204ff4f75c55949cd2f047e157f0
notes: Post-migration re-audit at 2744cdb3 of migration commit 7a218e6e (Lean v4.36.0 -> v4.37.1, chemlib v0.33.1 -> v0.34.1).
  Owns 0 of the 72 changed statement fingerprints.
audited_declarations_count: 22
audited_declarations:
- FormalChem.Electrochemistry.SandEquation.concentration_eq
- FormalChem.Electrochemistry.SandEquation.concentration_time_zero
- FormalChem.Electrochemistry.SandEquation.concentration_bulk
- FormalChem.Electrochemistry.SandEquation.concentration_initial
- FormalChem.Electrochemistry.SandEquation.concentration_hasDerivAt_space
- FormalChem.Electrochemistry.SandEquation.gradient_eq_cottrell_depletion
- FormalChem.Electrochemistry.SandEquation.surface_flux
- FormalChem.Electrochemistry.SandEquation.diffusion_equation
- FormalChem.Electrochemistry.SandEquation.concentration_surface
- FormalChem.Electrochemistry.SandEquation.transitionTime_pos
- FormalChem.Electrochemistry.SandEquation.sand_product
- FormalChem.Electrochemistry.SandEquation.sand_total_current
- FormalChem.Electrochemistry.SandEquation.sand_product_independent
- FormalChem.Electrochemistry.SandEquation.identify_concentration_diffusivity
- FormalChem.Electrochemistry.SandEquation.transitionTime_scaling
- FormalChem.Electrochemistry.SandEquation.sand_cottrell_ratio
- FormalChem.Electrochemistry.SandEquation.surface_strictAntiOn
- FormalChem.Electrochemistry.SandEquation.surface_at_transition
- FormalChem.Electrochemistry.SandEquation.surface_pos_before
- FormalChem.Electrochemistry.SandEquation.surface_neg_after
- FormalChem.Electrochemistry.SandEquation.surface_zero_iff
- FormalChem.Electrochemistry.SandEquation.worked_example
```

### `SA-M5-W37-ThomasFermi-v7`

```yaml
record_id: SA-M5-W37-ThomasFermi-v7
audit_kind: catalog_entry
entry_id: M5-W37-ThomasFermi
module: FormalChem/QuantumChemistry/ThomasFermi.lean
watched_files:
- Chemlib/Bridges/StoichiometricSystemInterface.lean
- Chemlib/ChemicalEngineering/ConsecutiveReactions.lean
- Chemlib/ChemicalEngineering/ConversionSelectivity.lean
- Chemlib/Composition/OpenNetworks.lean
- Chemlib/Composition/PetriNet.lean
- Chemlib/Composition/StoichiometricMonoid.lean
- Chemlib/ComputationalChemistry/Equivariance.lean
- Chemlib/Dynamics/Flow.lean
- Chemlib/Dynamics/FlowClass.lean
- Chemlib/Foundations/ChemicalSystemClass.lean
- Chemlib/Foundations/DimensionalChemistry.lean
- Chemlib/Foundations/LinearTransportClass.lean
- Chemlib/Foundations/Premises.lean
- Chemlib/Foundations/QuantityBridge.lean
- Chemlib/Foundations/StoichiometricSystemClass.lean
- Chemlib/Foundations/Stoichiometry.lean
- Chemlib/Foundations/UnitSystems.lean
- Chemlib/Foundations/Units.lean
- Chemlib/Kinetics/MassAction.lean
- Chemlib/Kinetics/Network.lean
- Chemlib/Kinetics/ReactionNetworkClass.lean
- Chemlib/Kinetics/StoichiometryBridge.lean
- Chemlib/Meta/Attributes.lean
- Chemlib/Meta/Basic.lean
- Chemlib/Meta/DimEq.lean
- Chemlib/Meta/DomainSimpSets.lean
- Chemlib/Meta/MaxwellTactics.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/Meta/StoichTactics.lean
- Chemlib/Meta/ThermoTactics.lean
- Chemlib/QuantumChemistry/AngularMomentum.lean
- Chemlib/QuantumChemistry/Operators/BoundedEvolution.lean
- Chemlib/QuantumChemistry/Operators/HamiltonianClass.lean
- Chemlib/QuantumChemistry/Operators/HamiltonianModels.lean
- Chemlib/QuantumChemistry/Operators/Rayleigh.lean
- Chemlib/QuantumChemistry/Operators/SpectralBridge.lean
- Chemlib/QuantumChemistry/Operators/Symmetric.lean
- Chemlib/QuantumChemistry/Operators/Unbounded.lean
- Chemlib/QuantumChemistry/PerturbationSeries.lean
- Chemlib/QuantumChemistry/SpinHalf.lean
- Chemlib/QuantumChemistry/VariationalPrinciple.lean
- Chemlib/SpectroscopyAndPhotochemistry/DimensionalSpectroscopy.lean
- Chemlib/SpectroscopyAndPhotochemistry/RepresentationSelection.lean
- Chemlib/SpectroscopyAndPhotochemistry/SelectionRules.lean
- Chemlib/StatisticalMechanics/BoltzmannGibbs.lean
- Chemlib/StatisticalMechanics/CanonicalInterface.lean
- Chemlib/StatisticalMechanics/CanonicalSystem.lean
- Chemlib/StatisticalMechanics/Ensemble.lean
- Chemlib/StatisticalMechanics/FinsetEnsemble.lean
- Chemlib/StatisticalMechanics/HarmonicOscillatorEnsemble.lean
- Chemlib/StatisticalMechanics/MicrocanonicalEnsemble.lean
- Chemlib/Structure/AutomorphismActions.lean
- Chemlib/Structure/BurnsideOrbits.lean
- Chemlib/Structure/ChemicalGraph.lean
- Chemlib/Structure/DegreeSequences.lean
- Chemlib/Structure/Molecular.lean
- Chemlib/Structure/MolecularGraph.lean
- Chemlib/Structure/PointGroupOperations.lean
- Chemlib/Structure/PointGroupRepresentation.lean
- Chemlib/Structure/StructureClass.lean
- Chemlib/Structure/TetrahedralChirality.lean
- Chemlib/Thermodynamics/ChemicalEquilibrium.lean
- Chemlib/Thermodynamics/ChemicalEquilibrium/Basic.lean
- Chemlib/Thermodynamics/ChemicalPotential.lean
- Chemlib/Thermodynamics/EquationOfStateClass.lean
- Chemlib/Thermodynamics/EquationOfStateInterface.lean
- Chemlib/Thermodynamics/GibbsHelmholtz.lean
- Chemlib/Thermodynamics/MaxwellRelations.lean
- Chemlib/Thermodynamics/OpenThermodynamics.lean
- Chemlib/Thermodynamics/PhaseClass.lean
- Chemlib/Thermodynamics/StoichiometryBridge.lean
- Chemlib/Thermodynamics/VanDerWaals.lean
- FormalChem/QuantumChemistry/CoordinateScaling.lean
- FormalChem/QuantumChemistry/CoordinateScaling/Dilation.lean
- FormalChem/QuantumChemistry/ThomasFermi.lean
- FormalChem/QuantumChemistry/ThomasFermi/Energy.lean
- FormalChem/QuantumChemistry/VirialTheorem.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 2744cdb3be51204ff4f75c55949cd2f047e157f0
review_date: '2026-12-29'
scope: independent dual-blind semantic re-audit after the Lean v4.36.0 -> v4.37.1 and chemlib v0.33.1 -> v0.34.1 dependency
  migration at 7a218e6e
derived_status: fresh
supersedes: SA-M5-W37-ThomasFermi-v6
auditors:
  claude_sonnet_5_5: verified_faithful
  minimax_m4: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  generating_model_family: openai
  independent_of_author: true
  review_commit: 2744cdb3be51204ff4f75c55949cd2f047e157f0
notes: 'Post-migration re-audit at 2744cdb3 of migration commit 7a218e6e (Lean v4.36.0 -> v4.37.1, chemlib v0.33.1 -> v0.34.1).
  Owns 0 of the 72 changed statement fingerprints. Changed local file(s): FormalChem/QuantumChemistry/ThomasFermi.lean. Module(s)
  touched by the migration commit with proof-only edits; statement kernel fingerprints unchanged.'
audited_declarations_count: 35
audited_declarations:
- FormalChem.QuantumChemistry.ThomasFermi.hartree_line
- FormalChem.QuantumChemistry.ThomasFermi.hartree_nonneg
- FormalChem.QuantumChemistry.ThomasFermi.energy_strictConvex
- FormalChem.QuantumChemistry.ThomasFermi.minimizer_unique_on
- FormalChem.QuantumChemistry.ThomasFermi.firstVariation
- FormalChem.QuantumChemistry.ThomasFermi.variational_inequality
- FormalChem.QuantumChemistry.ThomasFermi.eulerLagrange
- FormalChem.QuantumChemistry.ThomasFermi.density_formula_iff
- FormalChem.QuantumChemistry.ThomasFermi.atomic_mem_finiteDensities
- FormalChem.QuantumChemistry.ThomasFermi.atomic_scaling
- FormalChem.QuantumChemistry.ThomasFermi.minimizer_equation
- FormalChem.QuantumChemistry.ThomasFermi.minimizer_unique
- FormalChem.QuantumChemistry.ThomasFermi.minimizer_virial
- FormalChem.QuantumChemistry.ThomasFermi.occupied_variation
- FormalChem.QuantumChemistry.ThomasFermi.kineticCoefficient_pos
- FormalChem.QuantumChemistry.ThomasFermi.fermiSphere_density
- FormalChem.QuantumChemistry.ThomasFermi.fermiSphere_kinetic
- FormalChem.QuantumChemistry.ThomasFermi.kinetic_nonneg
- FormalChem.QuantumChemistry.ThomasFermi.kinetic_scale
- FormalChem.QuantumChemistry.ThomasFermi.potential_scale
- FormalChem.QuantumChemistry.ThomasFermi.energy_scale
- FormalChem.QuantumChemistry.ThomasFermi.stationary_virial
- FormalChem.QuantumChemistry.ThomasFermi.minimizer_stationary
- FormalChem.QuantumChemistry.ThomasFermi.optimal_scale
- FormalChem.QuantumChemistry.ThomasFermi.power_strictConvex
- FormalChem.QuantumChemistry.ThomasFermi.kinetic_strictConvex
- FormalChem.QuantumChemistry.ThomasFermi.gaussian_mass
- FormalChem.QuantumChemistry.ThomasFermi.atomic_mass
- FormalChem.QuantumChemistry.ThomasFermi.atomic_energy
- FormalChem.QuantumChemistry.ThomasFermi.atomic_groundEnergy
- FormalChem.QuantumChemistry.ThomasFermi.gaussian_kinetic
- FormalChem.QuantumChemistry.ThomasFermi.gaussian_nuclear
- FormalChem.QuantumChemistry.ThomasFermi.gaussian_hartree
- FormalChem.QuantumChemistry.ThomasFermi.gaussian_trial
- FormalChem.QuantumChemistry.ThomasFermi.gaussian_mem_finiteDensities
```

### `SA-M5-W38-ControlReactionBridge-v5`

```yaml
record_id: SA-M5-W38-ControlReactionBridge-v5
audit_kind: catalog_entry
entry_id: M5-W38-ControlReactionBridge
module: FormalChem/Composition/ControlReactionBridge.lean
watched_files:
- Chemlib/Foundations/Premises.lean
- Chemlib/Foundations/QuantityBridge.lean
- Chemlib/Foundations/UnitSystems.lean
- Chemlib/Foundations/Units.lean
- Chemlib/Kinetics/ActivatedRateInterface.lean
- Chemlib/Kinetics/ArrheniusLaw.lean
- Chemlib/Meta/Attributes.lean
- Chemlib/Meta/Basic.lean
- Chemlib/Meta/DimEq.lean
- Chemlib/Meta/DomainSimpSets.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/Meta/ThermoTactics.lean
- Chemlib/StatisticalMechanics/CanonicalInterface.lean
- Chemlib/StatisticalMechanics/Equipartition.lean
- FormalChem/Composition/ControlReactionBridge.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 2744cdb3be51204ff4f75c55949cd2f047e157f0
review_date: '2026-12-29'
scope: independent dual-blind semantic re-audit after the Lean v4.36.0 -> v4.37.1 and chemlib v0.33.1 -> v0.34.1 dependency
  migration at 7a218e6e
derived_status: fresh
supersedes: SA-M5-W38-ControlReactionBridge-v4
auditors:
  claude_sonnet_5_5: verified_with_caveats
  minimax_m4: verified_with_caveats
verdict: verified_with_caveats
caveats:
- A two-state reactor with scalar dilution, feed, Arrhenius, heat and cooling parameters, each carrying its positivity proof.
- The inward-face certificate is stated for an unconstrained cooling input; actuated cooling saturating at a bound is not
  covered.
- The enclosure needs Arrhenius endpoint bounds on the whole temperature interval, and a rational-parameter instance is supplied
  only as a worked example.
provenance:
  generating_model_family: openai
  independent_of_author: true
  review_commit: 2744cdb3be51204ff4f75c55949cd2f047e157f0
notes: Post-migration re-audit at 2744cdb3 of migration commit 7a218e6e (Lean v4.36.0 -> v4.37.1, chemlib v0.33.1 -> v0.34.1).
  Owns 0 of the 72 changed statement fingerprints.
audited_declarations_count: 8
audited_declarations:
- FormalChem.Composition.ControlReactionBridge.cstrField_mass
- FormalChem.Composition.ControlReactionBridge.cstrField_thermal
- FormalChem.Composition.ControlReactionBridge.cstr_kinetics_hypotheses
- FormalChem.Composition.ControlReactionBridge.cstr_rate_enclosure
- FormalChem.Composition.ControlReactionBridge.cstr_box_faces_inward
- FormalChem.Composition.ControlReactionBridge.cstrReactionInterface_nonempty
- FormalChem.Composition.ControlReactionBridge.cstr_example_box_nonempty
- FormalChem.Composition.ControlReactionBridge.cstr_example_faces_inward
```

### `SA-M5-W38-ExperimentalFalsification-v9`

```yaml
record_id: SA-M5-W38-ExperimentalFalsification-v9
audit_kind: catalog_entry
entry_id: M5-W38-ExperimentalFalsification
module: FormalChem/Composition/ExperimentalFalsification.lean
watched_files:
- Chemlib/Biochemistry/HaldaneRelationReversibleKinetics.lean
- Chemlib/Bridges/StoichiometricSystemInterface.lean
- Chemlib/ChemicalEngineering/ConsecutiveReactions.lean
- Chemlib/ChemicalEngineering/ConversionSelectivity.lean
- Chemlib/ChemicalEngineering/HenryLaw.lean
- Chemlib/Composition/OpenNetworks.lean
- Chemlib/Composition/PetriNet.lean
- Chemlib/Composition/StoichiometricMonoid.lean
- Chemlib/ComputationalChemistry/ConfigurationInteraction.lean
- Chemlib/ComputationalChemistry/ConformationalAveraging.lean
- Chemlib/ComputationalChemistry/DistanceGeometryEmbedding.lean
- Chemlib/ComputationalChemistry/Equivariance.lean
- Chemlib/ComputationalChemistry/EquivarianceD.lean
- Chemlib/ComputationalChemistry/GraphCanonicalization.lean
- Chemlib/ComputationalChemistry/ImplicitSolvationContinuum.lean
- Chemlib/ComputationalChemistry/MetropolisMonteCarlo.lean
- Chemlib/ComputationalChemistry/NudgedElasticBand.lean
- Chemlib/ComputationalChemistry/QMMMEnergyPartitioning.lean
- Chemlib/ComputationalChemistry/VariationalQuantumMonteCarlo.lean
- Chemlib/Dynamics/DetailedBalance.lean
- Chemlib/Dynamics/Flow.lean
- Chemlib/Dynamics/FlowClass.lean
- Chemlib/Dynamics/LinearSystems.lean
- Chemlib/Dynamics/LogisticGrowth.lean
- Chemlib/Dynamics/ScalarFlows.lean
- Chemlib/Electrochemistry/ButlerVolmer.lean
- Chemlib/Electrochemistry/DebyeHuckelActivity.lean
- Chemlib/Electrochemistry/ElectrochemicalPotential.lean
- Chemlib/Electrochemistry/InterfaceKinetics.lean
- Chemlib/Electrochemistry/Marcus.lean
- Chemlib/Electrochemistry/NernstEquation.lean
- Chemlib/Foundations/ChemicalSystemClass.lean
- Chemlib/Foundations/ChemicalSystemModels.lean
- Chemlib/Foundations/CourantFischer.lean
- Chemlib/Foundations/DimensionalChemistry.lean
- Chemlib/Foundations/DirectedMatrixTree.lean
- Chemlib/Foundations/LinearTransportClass.lean
- Chemlib/Foundations/MatrixTree.lean
- Chemlib/Foundations/PerronFrobenius.lean
- Chemlib/Foundations/Premises.lean
- Chemlib/Foundations/QuantityBridge.lean
- Chemlib/Foundations/StoichiometricSystemClass.lean
- Chemlib/Foundations/Stoichiometry.lean
- Chemlib/Foundations/UnitSystems.lean
- Chemlib/Foundations/Units.lean
- Chemlib/Kinetics/ActivatedRateClass.lean
- Chemlib/Kinetics/ActivatedRateInterface.lean
- Chemlib/Kinetics/ArrheniusLaw.lean
- Chemlib/Kinetics/CollisionTheory.lean
- Chemlib/Kinetics/DetailedBalance.lean
- Chemlib/Kinetics/EquilibriumFromKinetics.lean
- Chemlib/Kinetics/FirstOrderRateLaws.lean
- Chemlib/Kinetics/MassAction.lean
- Chemlib/Kinetics/Network.lean
- Chemlib/Kinetics/ReactionNetworkClass.lean
- Chemlib/Kinetics/ReversibleClass.lean
- Chemlib/Kinetics/ReversibleFirstOrder.lean
- Chemlib/Kinetics/ReversibleInterface.lean
- Chemlib/Kinetics/StoichiometryBridge.lean
- Chemlib/Kinetics/TransitionStateTheory.lean
- Chemlib/Meta/Attributes.lean
- Chemlib/Meta/Basic.lean
- Chemlib/Meta/DimEq.lean
- Chemlib/Meta/DomainSimpSets.lean
- Chemlib/Meta/MaxwellTactics.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/Meta/StoichTactics.lean
- Chemlib/Meta/ThermoTactics.lean
- Chemlib/Meta/UnitConvertTactics.lean
- Chemlib/QuantumChemistry/AngularMomentum.lean
- Chemlib/QuantumChemistry/BrillouinTheorem.lean
- Chemlib/QuantumChemistry/ClebschGordan.lean
- Chemlib/QuantumChemistry/ClebschGordan/Units.lean
- Chemlib/QuantumChemistry/DegeneratePerturbation.lean
- Chemlib/QuantumChemistry/DeterminantExpansion.lean
- Chemlib/QuantumChemistry/ElectronicStructure.lean
- Chemlib/QuantumChemistry/GaussianIntegrals.lean
- Chemlib/QuantumChemistry/HartreeFockExistence.lean
- Chemlib/QuantumChemistry/HydrogenSpectrum.lean
- Chemlib/QuantumChemistry/HylleraasUndheimMacDonald.lean
- Chemlib/QuantumChemistry/KramersDegeneracy.lean
- Chemlib/QuantumChemistry/LaguerrePoly.lean
- Chemlib/QuantumChemistry/LowdinOrthogonalization.lean
- Chemlib/QuantumChemistry/MolecularPointGroupL2.lean
- Chemlib/QuantumChemistry/MolecularSymmetryAction.lean
- Chemlib/QuantumChemistry/Operators/BoundedEvolution.lean
- Chemlib/QuantumChemistry/Operators/CoulombSelfAdjointL2.lean
- Chemlib/QuantumChemistry/Operators/FreeLaplacianL2.lean
- Chemlib/QuantumChemistry/Operators/HamiltonianClass.lean
- Chemlib/QuantumChemistry/Operators/HamiltonianModels.lean
- Chemlib/QuantumChemistry/Operators/KatoRellich.lean
- Chemlib/QuantumChemistry/Operators/Rayleigh.lean
- Chemlib/QuantumChemistry/Operators/SelfAdjoint.lean
- Chemlib/QuantumChemistry/Operators/SpectralBridge.lean
- Chemlib/QuantumChemistry/Operators/Symmetric.lean
- Chemlib/QuantumChemistry/Operators/Unbounded.lean
- Chemlib/QuantumChemistry/Operators/Uncertainty.lean
- Chemlib/QuantumChemistry/PerturbationSeries.lean
- Chemlib/QuantumChemistry/SlaterDeterminant.lean
- Chemlib/QuantumChemistry/SpinHalf.lean
- Chemlib/QuantumChemistry/VariationalPrinciple.lean
- Chemlib/QuantumChemistry/WignerEckart.lean
- Chemlib/SpectroscopyAndPhotochemistry/DimensionalSpectroscopy.lean
- Chemlib/SpectroscopyAndPhotochemistry/DipoleSelection.lean
- Chemlib/SpectroscopyAndPhotochemistry/EinsteinCoefficients.lean
- Chemlib/SpectroscopyAndPhotochemistry/ExcitonCoupling.lean
- Chemlib/SpectroscopyAndPhotochemistry/FluorescenceAnisotropy.lean
- Chemlib/SpectroscopyAndPhotochemistry/FranckCondon.lean
- Chemlib/SpectroscopyAndPhotochemistry/KoopmansIonization.lean
- Chemlib/SpectroscopyAndPhotochemistry/MolecularOrbitalSelection.lean
- Chemlib/SpectroscopyAndPhotochemistry/RepresentationSelection.lean
- Chemlib/SpectroscopyAndPhotochemistry/ResonanceEnergyTransfer.lean
- Chemlib/SpectroscopyAndPhotochemistry/RotationalSpectrum.lean
- Chemlib/SpectroscopyAndPhotochemistry/SelectionRules.lean
- Chemlib/SpectroscopyAndPhotochemistry/StarkEffect.lean
- Chemlib/SpectroscopyAndPhotochemistry/TermSymbols.lean
- Chemlib/SpectroscopyAndPhotochemistry/VibrationalNormalModes.lean
- Chemlib/StatisticalMechanics/BoltzmannGibbs.lean
- Chemlib/StatisticalMechanics/CanonicalInterface.lean
- Chemlib/StatisticalMechanics/CanonicalSystem.lean
- Chemlib/StatisticalMechanics/Ensemble.lean
- Chemlib/StatisticalMechanics/Equipartition.lean
- Chemlib/StatisticalMechanics/FinsetEnsemble.lean
- Chemlib/StatisticalMechanics/HarmonicOscillatorEnsemble.lean
- Chemlib/StatisticalMechanics/MicrocanonicalEnsemble.lean
- Chemlib/Structure/AutomorphismActions.lean
- Chemlib/Structure/BurnsideOrbits.lean
- Chemlib/Structure/ChemicalGraph.lean
- Chemlib/Structure/DegreeSequences.lean
- Chemlib/Structure/Molecular.lean
- Chemlib/Structure/MolecularGraph.lean
- Chemlib/Structure/PointGroupOperations.lean
- Chemlib/Structure/PointGroupRepresentation.lean
- Chemlib/Structure/StructureClass.lean
- Chemlib/Structure/TetrahedralChirality.lean
- Chemlib/SurfaceAndCatalysis/CatalyticCycle.lean
- Chemlib/SurfaceAndCatalysis/CompetitiveLangmuir.lean
- Chemlib/SurfaceAndCatalysis/IsothermClass.lean
- Chemlib/SurfaceAndCatalysis/IsothermInterface.lean
- Chemlib/SurfaceAndCatalysis/LangmuirIsotherm.lean
- Chemlib/SurfaceAndCatalysis/TemkinIsotherm.lean
- Chemlib/Thermodynamics/ActivityCoefficients.lean
- Chemlib/Thermodynamics/CaratheodoryIntegrability.lean
- Chemlib/Thermodynamics/CaratheodoryIntegrability/Basic.lean
- Chemlib/Thermodynamics/ChemicalEquilibrium.lean
- Chemlib/Thermodynamics/ChemicalEquilibrium/Basic.lean
- Chemlib/Thermodynamics/ChemicalPotential.lean
- Chemlib/Thermodynamics/ClapeyronEquation.lean
- Chemlib/Thermodynamics/ClausiusInequality.lean
- Chemlib/Thermodynamics/DeDonderAffinity.lean
- Chemlib/Thermodynamics/EntropyProduction.lean
- Chemlib/Thermodynamics/EquationOfStateClass.lean
- Chemlib/Thermodynamics/EquationOfStateInterface.lean
- Chemlib/Thermodynamics/ExcessGibbsPhaseEq.lean
- Chemlib/Thermodynamics/FirstLawCycle.lean
- Chemlib/Thermodynamics/GibbsConvexHull.lean
- Chemlib/Thermodynamics/GibbsDuhem.lean
- Chemlib/Thermodynamics/GibbsHelmholtz.lean
- Chemlib/Thermodynamics/GibbsPhaseRule.lean
- Chemlib/Thermodynamics/HeatCapacityRelations.lean
- Chemlib/Thermodynamics/IdealSolutionMixing.lean
- Chemlib/Thermodynamics/LeChatelierBraun.lean
- Chemlib/Thermodynamics/LegendreStability.lean
- Chemlib/Thermodynamics/LeverRule.lean
- Chemlib/Thermodynamics/LiebYngvason.lean
- Chemlib/Thermodynamics/MaxwellRelations.lean
- Chemlib/Thermodynamics/NonidealOpenThermodynamics.lean
- Chemlib/Thermodynamics/NonidealSolution.lean
- Chemlib/Thermodynamics/OpenThermodynamics.lean
- Chemlib/Thermodynamics/PhaseClass.lean
- Chemlib/Thermodynamics/PhaseCoexistence.lean
- Chemlib/Thermodynamics/SolutionMixtures.lean
- Chemlib/Thermodynamics/StoichiometryBridge.lean
- Chemlib/Thermodynamics/Thermochemistry.lean
- Chemlib/Thermodynamics/ThermodynamicManifold.lean
- Chemlib/Thermodynamics/ThirdLawNernst.lean
- Chemlib/Thermodynamics/Units.lean
- Chemlib/Thermodynamics/VanDerWaals.lean
- Chemlib/Thermodynamics/VanDerWaalsCounterexample.lean
- Chemlib/Thermodynamics/VanTHoffEquation.lean
- FormalChem/AnalyticalChemistry/ActivityCoefficientsDebyeHuckel.lean
- FormalChem/Biochemistry/QSSA.lean
- FormalChem/Composition/ExperimentalFalsification.lean
- FormalChem/Kinetics/EnzymeInhibition.lean
- FormalChem/SurfaceAndCatalysis/AdsorptionVanHoff.lean
- FormalChem/SurfaceAndCatalysis/BETIsotherm.lean
- FormalChem/SurfaceAndCatalysis/DissociativeAdsorption.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 2744cdb3be51204ff4f75c55949cd2f047e157f0
review_date: '2026-12-29'
scope: independent dual-blind semantic re-audit after the Lean v4.36.0 -> v4.37.1 and chemlib v0.33.1 -> v0.34.1 dependency
  migration at 7a218e6e
derived_status: fresh
supersedes: SA-M5-W38-ExperimentalFalsification-v8
auditors:
  claude_sonnet_5_5: verified_with_caveats
  minimax_m4: verified_with_caveats
verdict: verified_with_caveats
caveats:
- Each forward-envelope and falsification statement is conditional on the specified model law, parameter interval, and absolute
  measurement tolerance; falsification rules out that model on that interval rather than the underlying physical phenomenon.
- Law-specific restrictions include constant enthalpy and entropy for van 't Hoff adsorption, ideal vapour coexistence with
  positive molar enthalpy jump across the interval for Clausius-Clapeyron, uninhibited QSSA rate for Michaelis-Menten, the
  Debye-Huckel limiting law within a caller-supplied dilute cutoff Imax, and relative pressures in (0, 1) with c > 0 for BET.
- The five law-specific sections instantiate forward envelopes and falsification directions; realizability of observations
  inside the enlarged envelope is supplied by the generic window API under continuity of the response on the interval.
provenance:
  generating_model_family: openai
  independent_of_author: true
  review_commit: 2744cdb3be51204ff4f75c55949cd2f047e157f0
notes: Post-migration re-audit at 2744cdb3 of migration commit 7a218e6e (Lean v4.36.0 -> v4.37.1, chemlib v0.33.1 -> v0.34.1).
  Owns 0 of the 72 changed statement fingerprints.
audited_declarations_count: 32
audited_declarations:
- FormalChem.Composition.ExperimentalFalsification.forward_envelope_of_bounds
- FormalChem.Composition.ExperimentalFalsification.falsification_of_outside_bounds
- FormalChem.Composition.ExperimentalFalsification.MonotoneWindow.forward
- FormalChem.Composition.ExperimentalFalsification.MonotoneWindow.falsification
- FormalChem.Composition.ExperimentalFalsification.AntitoneWindow.forward
- FormalChem.Composition.ExperimentalFalsification.AntitoneWindow.falsification
- FormalChem.Composition.ExperimentalFalsification.MonotoneWindow.realizable_of_continuous
- FormalChem.Composition.ExperimentalFalsification.AntitoneWindow.realizable_of_continuous
- FormalChem.Composition.ExperimentalFalsification.arrhenius_energy_forward
- FormalChem.Composition.ExperimentalFalsification.arrhenius_energy_falsification
- FormalChem.Composition.ExperimentalFalsification.arrhenius_temp_forward
- FormalChem.Composition.ExperimentalFalsification.arrhenius_temp_falsification
- FormalChem.Composition.ExperimentalFalsification.nernst_forward
- FormalChem.Composition.ExperimentalFalsification.nernst_falsification
- FormalChem.Composition.ExperimentalFalsification.langmuir_forward
- FormalChem.Composition.ExperimentalFalsification.langmuir_falsification
- FormalChem.Composition.ExperimentalFalsification.henryActivityWindow_assumptions_on_Icc
- FormalChem.Composition.ExperimentalFalsification.henry_equilibrium_forward
- FormalChem.Composition.ExperimentalFalsification.henry_equilibrium_falsification
- FormalChem.Composition.ExperimentalFalsification.langmuir_window_witness
- FormalChem.Composition.ExperimentalFalsification.vanTHoff_nonneg_forward
- FormalChem.Composition.ExperimentalFalsification.vanTHoff_nonneg_falsification
- FormalChem.Composition.ExperimentalFalsification.vanTHoff_exothermic_forward
- FormalChem.Composition.ExperimentalFalsification.vanTHoff_exothermic_falsification
- FormalChem.Composition.ExperimentalFalsification.clausiusClapeyron_forward
- FormalChem.Composition.ExperimentalFalsification.clausiusClapeyron_falsification
- FormalChem.Composition.ExperimentalFalsification.michaelisMenten_forward
- FormalChem.Composition.ExperimentalFalsification.michaelisMenten_falsification
- FormalChem.Composition.ExperimentalFalsification.debyeHuckel_forward
- FormalChem.Composition.ExperimentalFalsification.debyeHuckel_falsification
- FormalChem.Composition.ExperimentalFalsification.bet_forward
- FormalChem.Composition.ExperimentalFalsification.bet_falsification
```

### `SA-M5-W38-GraphGroupAdditivity-v8`

```yaml
record_id: SA-M5-W38-GraphGroupAdditivity-v8
audit_kind: catalog_entry
entry_id: M5-W38-GraphGroupAdditivity
module: FormalChem/OrganicAndInorganic/GraphGroupAdditivity.lean
watched_files:
- Chemlib/Foundations/ChemicalSystemClass.lean
- Chemlib/Foundations/Premises.lean
- Chemlib/Foundations/QuantityBridge.lean
- Chemlib/Foundations/Stoichiometry.lean
- Chemlib/Foundations/UnitSystems.lean
- Chemlib/Foundations/Units.lean
- Chemlib/Meta/Attributes.lean
- Chemlib/Meta/Basic.lean
- Chemlib/Meta/DimEq.lean
- Chemlib/Meta/DomainSimpSets.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/Meta/ThermoTactics.lean
- Chemlib/Thermodynamics/OpenThermodynamics.lean
- Chemlib/Thermodynamics/PhaseClass.lean
- FormalChem/OrganicAndInorganic/BensonGroupAdditivity.lean
- FormalChem/OrganicAndInorganic/GraphGroupAdditivity.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 2744cdb3be51204ff4f75c55949cd2f047e157f0
review_date: '2026-12-29'
scope: independent dual-blind semantic re-audit after the Lean v4.36.0 -> v4.37.1 and chemlib v0.33.1 -> v0.34.1 dependency
  migration at 7a218e6e
derived_status: fresh
supersedes: SA-M5-W38-GraphGroupAdditivity-v7
auditors:
  claude_sonnet_5_5: verified_faithful
  minimax_m4: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  generating_model_family: openai
  independent_of_author: true
  review_commit: 2744cdb3be51204ff4f75c55949cd2f047e157f0
notes: Post-migration re-audit at 2744cdb3 of migration commit 7a218e6e (Lean v4.36.0 -> v4.37.1, chemlib v0.33.1 -> v0.34.1).
  Owns 0 of the 72 changed statement fingerprints.
audited_declarations_count: 7
audited_declarations:
- FormalChem.OrganicAndInorganic.GraphGroupAdditivity.firstShell_map_iso
- FormalChem.OrganicAndInorganic.GraphGroupAdditivity.vertexEnv_map_iso
- FormalChem.OrganicAndInorganic.GraphGroupAdditivity.estimate_eq_vertexSum
- FormalChem.OrganicAndInorganic.GraphGroupAdditivity.composition_eq_vertexSum
- FormalChem.OrganicAndInorganic.GraphGroupAdditivity.occurrences_perm_of_iso
- FormalChem.OrganicAndInorganic.GraphGroupAdditivity.estimate_eq_of_iso
- FormalChem.OrganicAndInorganic.GraphGroupAdditivity.composition_eq_of_iso
```

### `SA-M5-W38-HammettMicroscopic-v7`

```yaml
record_id: SA-M5-W38-HammettMicroscopic-v7
audit_kind: catalog_entry
entry_id: M5-W38-HammettMicroscopic
module: FormalChem/OrganicAndInorganic/HammettMicroscopic.lean
watched_files:
- Chemlib/Bridges/StoichiometricSystemInterface.lean
- Chemlib/ChemicalEngineering/ConsecutiveReactions.lean
- Chemlib/ChemicalEngineering/ConversionSelectivity.lean
- Chemlib/Composition/OpenNetworks.lean
- Chemlib/Composition/PetriNet.lean
- Chemlib/Composition/StoichiometricMonoid.lean
- Chemlib/Dynamics/Flow.lean
- Chemlib/Dynamics/FlowClass.lean
- Chemlib/Electrochemistry/ButlerVolmer.lean
- Chemlib/Electrochemistry/ElectrochemicalPotential.lean
- Chemlib/Electrochemistry/InterfaceKinetics.lean
- Chemlib/Electrochemistry/Marcus.lean
- Chemlib/Electrochemistry/NernstEquation.lean
- Chemlib/Foundations/ChemicalSystemClass.lean
- Chemlib/Foundations/DimensionalChemistry.lean
- Chemlib/Foundations/LinearTransportClass.lean
- Chemlib/Foundations/Premises.lean
- Chemlib/Foundations/QuantityBridge.lean
- Chemlib/Foundations/StoichiometricSystemClass.lean
- Chemlib/Foundations/Stoichiometry.lean
- Chemlib/Foundations/UnitSystems.lean
- Chemlib/Foundations/Units.lean
- Chemlib/Kinetics/ActivatedRateClass.lean
- Chemlib/Kinetics/ActivatedRateInterface.lean
- Chemlib/Kinetics/ArrheniusLaw.lean
- Chemlib/Kinetics/CollisionTheory.lean
- Chemlib/Kinetics/MassAction.lean
- Chemlib/Kinetics/Network.lean
- Chemlib/Kinetics/ReactionNetworkClass.lean
- Chemlib/Kinetics/ReversibleClass.lean
- Chemlib/Kinetics/StoichiometryBridge.lean
- Chemlib/Kinetics/TransitionStateTheory.lean
- Chemlib/Meta/Attributes.lean
- Chemlib/Meta/Basic.lean
- Chemlib/Meta/DimEq.lean
- Chemlib/Meta/DomainSimpSets.lean
- Chemlib/Meta/MaxwellTactics.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/Meta/StoichTactics.lean
- Chemlib/Meta/ThermoTactics.lean
- Chemlib/Meta/UnitConvertTactics.lean
- Chemlib/OrganicAndInorganic/HammettEquation.lean
- Chemlib/StatisticalMechanics/CanonicalInterface.lean
- Chemlib/StatisticalMechanics/Equipartition.lean
- Chemlib/Thermodynamics/ChemicalEquilibrium.lean
- Chemlib/Thermodynamics/ChemicalEquilibrium/Basic.lean
- Chemlib/Thermodynamics/ChemicalPotential.lean
- Chemlib/Thermodynamics/EquationOfStateClass.lean
- Chemlib/Thermodynamics/EquationOfStateInterface.lean
- Chemlib/Thermodynamics/GibbsHelmholtz.lean
- Chemlib/Thermodynamics/MaxwellRelations.lean
- Chemlib/Thermodynamics/OpenThermodynamics.lean
- Chemlib/Thermodynamics/PhaseClass.lean
- Chemlib/Thermodynamics/StoichiometryBridge.lean
- Chemlib/Thermodynamics/VanDerWaals.lean
- FormalChem/OrganicAndInorganic/HammettMicroscopic.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 2744cdb3be51204ff4f75c55949cd2f047e157f0
review_date: '2026-12-29'
scope: independent dual-blind semantic re-audit after the Lean v4.36.0 -> v4.37.1 and chemlib v0.33.1 -> v0.34.1 dependency
  migration at 7a218e6e
derived_status: fresh
supersedes: SA-M5-W38-HammettMicroscopic-v6
auditors:
  claude_sonnet_5_5: verified_with_caveats
  minimax_m4: verified_with_caveats
verdict: verified_with_caveats
caveats:
- hasDerivAt_log10_seriesRate_zero gives only the local first derivative of log10(k/k0) at sigma = 0, with nonlinear phi and
  E_mol entering only through their derivatives at that point.
- The global identities in hammett_of_electrostatic_perturbation and its SI specialization require constant derivatives (affine
  response) of phi and E_mol on all of R.
- 'Entropy and solvation changes are not modeled separately: sigma-independent contributions are folded into the Arrhenius
  prefactor A and reference rate; the SI theorem fixes N_A, R, and k_B to exact 2019 SI constants via Chemlib.Foundations.Units.'
provenance:
  generating_model_family: openai
  independent_of_author: true
  review_commit: 2744cdb3be51204ff4f75c55949cd2f047e157f0
notes: Post-migration re-audit at 2744cdb3 of migration commit 7a218e6e (Lean v4.36.0 -> v4.37.1, chemlib v0.33.1 -> v0.34.1).
  Owns 0 of the 72 changed statement fingerprints.
audited_declarations_count: 4
audited_declarations:
- FormalChem.OrganicAndInorganic.HammettMicroscopic.eq_affine_of_constant_slope
- FormalChem.OrganicAndInorganic.HammettMicroscopic.hasDerivAt_log10_seriesRate_zero
- FormalChem.OrganicAndInorganic.HammettMicroscopic.hammett_of_electrostatic_perturbation
- FormalChem.OrganicAndInorganic.HammettMicroscopic.hammett_of_electrostatic_perturbation_SI
```

### `SA-M5-W38-HopfBifurcation-v10`

```yaml
record_id: SA-M5-W38-HopfBifurcation-v10
audit_kind: catalog_entry
entry_id: M5-W38-HopfBifurcation
module: FormalChem/Dynamics/HopfBifurcation.lean
watched_files:
- Chemlib/Dynamics/BendixsonDulac.lean
- Chemlib/Dynamics/FirstIntegrals.lean
- Chemlib/Dynamics/Flow.lean
- Chemlib/Dynamics/FlowClass.lean
- Chemlib/Dynamics/LaSalle.lean
- Chemlib/Dynamics/LinearSystems.lean
- Chemlib/Dynamics/LotkaVolterra.lean
- Chemlib/Foundations/ChemicalSystemClass.lean
- Chemlib/Foundations/DimensionalChemistry.lean
- Chemlib/Foundations/Premises.lean
- Chemlib/Foundations/QuantityBridge.lean
- Chemlib/Foundations/StoichiometricSystemClass.lean
- Chemlib/Foundations/Stoichiometry.lean
- Chemlib/Foundations/UnitSystems.lean
- Chemlib/Foundations/Units.lean
- Chemlib/Kinetics/MassAction.lean
- Chemlib/Kinetics/Network.lean
- Chemlib/Kinetics/ReactionNetworkClass.lean
- Chemlib/Meta/Attributes.lean
- Chemlib/Meta/Basic.lean
- Chemlib/Meta/DimEq.lean
- Chemlib/Meta/SimpSets.lean
- FormalChem/Dynamics/CenterManifold.lean
- FormalChem/Dynamics/CenterManifold/InvariantGraph.lean
- FormalChem/Dynamics/CenterManifold/Model.lean
- FormalChem/Dynamics/CenterManifold/Planar.lean
- FormalChem/Dynamics/HartmanGrobman.lean
- FormalChem/Dynamics/HartmanGrobman/Conjugacy.lean
- FormalChem/Dynamics/HopfBifurcation.lean
- FormalChem/Dynamics/HopfBifurcation/Model.lean
- FormalChem/Dynamics/HopfBifurcation/NormalForm.lean
- FormalChem/Dynamics/HopfBifurcation/OrbitalStability.lean
- FormalChem/Dynamics/HopfBifurcation/ReturnMap.lean
- FormalChem/Dynamics/HopfBifurcation/SpatialSuspension.lean
- FormalChem/Dynamics/StableManifold.lean
- FormalChem/Dynamics/StableManifold/GraphTransform.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 2744cdb3be51204ff4f75c55949cd2f047e157f0
review_date: '2026-12-29'
scope: independent dual-blind semantic re-audit after the Lean v4.36.0 -> v4.37.1 and chemlib v0.33.1 -> v0.34.1 dependency
  migration at 7a218e6e
derived_status: fresh
supersedes: SA-M5-W38-HopfBifurcation-v9
auditors:
  claude_sonnet_5_5: verified_with_caveats
  minimax_m4: verified_with_caveats
verdict: verified_with_caveats
caveats:
- A smooth family with the equilibrium fixed for every parameter and a nonzero eigenvalue crossing speed.
- The first Lyapunov coefficient is nonzero, so the bifurcation is nondegenerate.
- Normal form computations use Cartesian coordinates with linear part (−ω y, ω x); center-manifold and suspension statements
  inherit the cutoff-flow hypotheses.
provenance:
  generating_model_family: openai
  independent_of_author: true
  review_commit: 2744cdb3be51204ff4f75c55949cd2f047e157f0
notes: 'Post-migration re-audit at 2744cdb3 of migration commit 7a218e6e (Lean v4.36.0 -> v4.37.1, chemlib v0.33.1 -> v0.34.1).
  Owns 0 of the 72 changed statement fingerprints. Changed local file(s): FormalChem/Dynamics/CenterManifold.lean, FormalChem/Dynamics/CenterManifold/InvariantGraph.lean,
  FormalChem/Dynamics/CenterManifold/Model.lean, FormalChem/Dynamics/HartmanGrobman.lean, FormalChem/Dynamics/HartmanGrobman/Conjugacy.lean,
  FormalChem/Dynamics/HopfBifurcation.lean, FormalChem/Dynamics/HopfBifurcation/Model.lean, FormalChem/Dynamics/HopfBifurcation/OrbitalStability.lean,
  FormalChem/Dynamics/HopfBifurcation/SpatialSuspension.lean, FormalChem/Dynamics/StableManifold.lean, FormalChem/Dynamics/StableManifold/GraphTransform.lean.
  Module(s) touched by the migration commit with proof-only edits; statement kernel fingerprints unchanged.'
audited_declarations_count: 60
audited_declarations:
- FormalChem.Dynamics.HopfBifurcation.periodic_reduction
- FormalChem.Dynamics.HopfBifurcation.orbital_stability_reduction
- FormalChem.Dynamics.HopfBifurcation.fiber_stability_reduction
- FormalChem.Dynamics.HopfBifurcation.parameter_quadratic_homological
- FormalChem.Dynamics.HopfBifurcation.parameter_cubic_homological
- FormalChem.Dynamics.HopfBifurcation.weighted_normal_form
- FormalChem.Dynamics.HopfBifurcation.planar_hopf
- FormalChem.Dynamics.HopfBifurcation.center_manifold_hopf
- FormalChem.Dynamics.HopfBifurcation.center_manifold_hopf_stability
- FormalChem.Dynamics.HopfBifurcation.spatial_suspension_attracting
- FormalChem.Dynamics.HopfBifurcation.reduced_frozen
- FormalChem.Dynamics.HopfBifurcation.flowAssumptions_nonempty
- FormalChem.Dynamics.HopfBifurcation.modelAssumptions_nonempty
- FormalChem.Dynamics.HopfBifurcation.scalar_implicit
- FormalChem.Dynamics.HopfBifurcation.compact_field_flow
- FormalChem.Dynamics.HopfBifurcation.cutoff_model
- FormalChem.Dynamics.HopfBifurcation.compact_time_near
- FormalChem.Dynamics.HopfBifurcation.quadratic_homological
- FormalChem.Dynamics.HopfBifurcation.correctedCubic_eval
- FormalChem.Dynamics.HopfBifurcation.cubic_homological
- FormalChem.Dynamics.HopfBifurcation.firstLyapunov_eq_resonant
- FormalChem.Dynamics.HopfBifurcation.radialFamily_cycle
- FormalChem.Dynamics.HopfBifurcation.radialFamily_amplitude
- FormalChem.Dynamics.HopfBifurcation.radialFamily_variation
- FormalChem.Dynamics.HopfBifurcation.supercritical_example
- FormalChem.Dynamics.HopfBifurcation.subcritical_example
- FormalChem.Dynamics.HopfBifurcation.spatialFamily_normal
- FormalChem.Dynamics.HopfBifurcation.spatialFamily_cycle
- FormalChem.Dynamics.HopfBifurcation.PlanarJet.coefficient_formula
- FormalChem.Dynamics.HopfBifurcation.PlanarJet.coordinates_tangent
- FormalChem.Dynamics.HopfBifurcation.velocity_jet_of_derivatives
- FormalChem.Dynamics.HopfBifurcation.stableGraphQuadratic_unique
- FormalChem.Dynamics.HopfBifurcation.centerGraph_quadratic_homological
- FormalChem.Dynamics.HopfBifurcation.highDim_reduced_firstLyapunov
- FormalChem.Dynamics.HopfBifurcation.quadratic_deriv
- FormalChem.Dynamics.HopfBifurcation.cubic_deriv
- FormalChem.Dynamics.HopfBifurcation.quadraticField_deriv
- FormalChem.Dynamics.HopfBifurcation.cubicField_deriv
- FormalChem.Dynamics.HopfBifurcation.PlanarJet.cubic_identity
- FormalChem.Dynamics.HopfBifurcation.PlanarJet.q_smooth
- FormalChem.Dynamics.HopfBifurcation.PlanarJet.H₂_smooth
- FormalChem.Dynamics.HopfBifurcation.PlanarJet.H₃_smooth
- FormalChem.Dynamics.HopfBifurcation.PlanarJet.homogeneity
- FormalChem.Dynamics.HopfBifurcation.circle_radius
- FormalChem.Dynamics.HopfBifurcation.circle_derivative
- FormalChem.Dynamics.HopfBifurcation.hopf_bifurcation
- FormalChem.Dynamics.HopfBifurcation.branch_return_stability
- FormalChem.Dynamics.HopfBifurcation.supercritical_quintic
- FormalChem.Dynamics.HopfBifurcation.subcritical_quintic
- FormalChem.Dynamics.HopfBifurcation.attracting_periodic_section
- FormalChem.Dynamics.HopfBifurcation.repelling_periodic_section
- FormalChem.Dynamics.HopfBifurcation.branch_first_section_hit
- FormalChem.Dynamics.HopfBifurcation.branch_orbital_stability
- FormalChem.Dynamics.HopfBifurcation.local_branch_orbital_stability
- FormalChem.Dynamics.HopfBifurcation.branch_direction
- FormalChem.Dynamics.HopfBifurcation.FlowAssumptions.normalizedField
- FormalChem.Dynamics.HopfBifurcation.FlowAssumptions.returnMap
- FormalChem.Dynamics.HopfBifurcation.cycle_axis_unique
- FormalChem.Dynamics.HopfBifurcation.spatial_suspension_data
- FormalChem.Dynamics.HopfBifurcation.spatial_reduced_model
```

### `SA-M5-W38-MicroMacroBridges-v8`

```yaml
record_id: SA-M5-W38-MicroMacroBridges-v8
audit_kind: catalog_entry
entry_id: M5-W38-MicroMacroBridges
module: FormalChem/Composition/MicroMacroBridges.lean
watched_files:
- Chemlib/Bridges/StoichiometricSystemInterface.lean
- Chemlib/ChemicalEngineering/ConsecutiveReactions.lean
- Chemlib/ChemicalEngineering/ConversionSelectivity.lean
- Chemlib/ChemicalEngineering/HenryLaw.lean
- Chemlib/Composition/OpenNetworks.lean
- Chemlib/Composition/PetriNet.lean
- Chemlib/Composition/StoichiometricMonoid.lean
- Chemlib/Dynamics/Flow.lean
- Chemlib/Dynamics/FlowClass.lean
- Chemlib/Dynamics/LogisticGrowth.lean
- Chemlib/Dynamics/ScalarFlows.lean
- Chemlib/Electrochemistry/ButlerVolmer.lean
- Chemlib/Electrochemistry/ElectrochemicalPotential.lean
- Chemlib/Electrochemistry/InterfaceKinetics.lean
- Chemlib/Electrochemistry/Marcus.lean
- Chemlib/Electrochemistry/NernstEquation.lean
- Chemlib/Foundations/ChemicalSystemClass.lean
- Chemlib/Foundations/ChemicalSystemModels.lean
- Chemlib/Foundations/DimensionalChemistry.lean
- Chemlib/Foundations/JensenConvexity.lean
- Chemlib/Foundations/LinearTransportClass.lean
- Chemlib/Foundations/Premises.lean
- Chemlib/Foundations/QuantityBridge.lean
- Chemlib/Foundations/StoichiometricSystemClass.lean
- Chemlib/Foundations/Stoichiometry.lean
- Chemlib/Foundations/UnitSystems.lean
- Chemlib/Foundations/Units.lean
- Chemlib/Kinetics/ActivatedRateClass.lean
- Chemlib/Kinetics/ActivatedRateInterface.lean
- Chemlib/Kinetics/ArrheniusLaw.lean
- Chemlib/Kinetics/CollisionTheory.lean
- Chemlib/Kinetics/MassAction.lean
- Chemlib/Kinetics/Network.lean
- Chemlib/Kinetics/ReactionNetworkClass.lean
- Chemlib/Kinetics/ReversibleClass.lean
- Chemlib/Kinetics/StoichiometryBridge.lean
- Chemlib/Kinetics/TransitionStateTheory.lean
- Chemlib/Meta/Attributes.lean
- Chemlib/Meta/Basic.lean
- Chemlib/Meta/DimEq.lean
- Chemlib/Meta/DomainSimpSets.lean
- Chemlib/Meta/MaxwellTactics.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/Meta/StoichTactics.lean
- Chemlib/Meta/ThermoTactics.lean
- Chemlib/Meta/UnitConvertTactics.lean
- Chemlib/PolymerAndSoftMatter/FloryHuggins.lean
- Chemlib/PolymerAndSoftMatter/OsmoticVirial.lean
- Chemlib/QuantumChemistry/Operators/BoundedEvolution.lean
- Chemlib/QuantumChemistry/Operators/HamiltonianClass.lean
- Chemlib/QuantumChemistry/Operators/Rayleigh.lean
- Chemlib/QuantumChemistry/Operators/Symmetric.lean
- Chemlib/QuantumChemistry/Operators/Unbounded.lean
- Chemlib/QuantumChemistry/VariationalPrinciple.lean
- Chemlib/StatisticalMechanics/BoltzmannGibbs.lean
- Chemlib/StatisticalMechanics/CanonicalInterface.lean
- Chemlib/StatisticalMechanics/Equipartition.lean
- Chemlib/StatisticalMechanics/HarmonicOscillatorEnsemble.lean
- Chemlib/SurfaceAndCatalysis/CompetitiveLangmuir.lean
- Chemlib/SurfaceAndCatalysis/EyringTST.lean
- Chemlib/SurfaceAndCatalysis/IsothermClass.lean
- Chemlib/SurfaceAndCatalysis/IsothermInterface.lean
- Chemlib/SurfaceAndCatalysis/LangmuirIsotherm.lean
- Chemlib/SurfaceAndCatalysis/TemkinIsotherm.lean
- Chemlib/Thermodynamics/ActivityCoefficients.lean
- Chemlib/Thermodynamics/ChemicalEquilibrium.lean
- Chemlib/Thermodynamics/ChemicalEquilibrium/Basic.lean
- Chemlib/Thermodynamics/ChemicalPotential.lean
- Chemlib/Thermodynamics/EquationOfStateClass.lean
- Chemlib/Thermodynamics/EquationOfStateInterface.lean
- Chemlib/Thermodynamics/FluidPhases.lean
- Chemlib/Thermodynamics/GibbsDuhem.lean
- Chemlib/Thermodynamics/GibbsHelmholtz.lean
- Chemlib/Thermodynamics/IdealSolutionMixing.lean
- Chemlib/Thermodynamics/MaxwellRelations.lean
- Chemlib/Thermodynamics/OpenThermodynamics.lean
- Chemlib/Thermodynamics/PhaseClass.lean
- Chemlib/Thermodynamics/SolutionMixtures.lean
- Chemlib/Thermodynamics/StoichiometryBridge.lean
- Chemlib/Thermodynamics/VanDerWaals.lean
- FormalChem/Composition/MicroMacroBridges.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 2744cdb3be51204ff4f75c55949cd2f047e157f0
review_date: '2026-12-29'
scope: independent dual-blind semantic re-audit after the Lean v4.36.0 -> v4.37.1 and chemlib v0.33.1 -> v0.34.1 dependency
  migration at 7a218e6e
derived_status: fresh
supersedes: SA-M5-W38-MicroMacroBridges-v7
auditors:
  claude_sonnet_5_5: verified_with_caveats
  minimax_m4: verified_with_caveats
verdict: verified_with_caveats
caveats:
- The Arrhenius-to-Boltzmann Langmuir identity assumes first-order Arrhenius adsorption and desorption, the ideal-gas chemical-potential
  relation mu = mu0 + (R*T)*log(p/p0), and the energy bookkeeping mu0 - eps = Ed - Ea.
- 'Channel detailed balance is taken at the complex-energy level: detailedBalance_of_stoichiometric_energies assumes channel
  balance directly, detailedBalance_of_eyring_saddle specializes to Eyring rates with shared saddle energy, and detailedBalance_boltz_of_unitComplexes
  requires single-species unit-multiplicity complexes.'
- The Flory-Huggins osmotic-pressure expansion uses the finite-lattice thermodynamic limit (k -> infinity) with osmoticPressure_taylor_remainder_bound
  restricted to 0 <= c and vBar * c < 1, and the Henry-constant standard-state shift holds in the infinite-dilution limit
  (phi -> 0+).
- 'Post-migration statement types substitute Chemlib.PolymerAndSoftMatter.OsmoticVirial.ModelAssumptions -> Chemlib.PolymerAndSoftMatter.OsmoticVirial.OsmoticVirialModel
  for the retired chemlib@v0.32.0 names. Every substituted structure is a field-for-field rename, and FormalChemTest/MigrationV100Transport.lean
  proves the locked declaration type at both endpoints: scripts/replay_transport.py verifies at both pinned commits that the
  transport left-hand side is byte-identical to the pre-migration declaration type AST and that the right-hand side equals
  the post-migration type, using only propext, Classical.choice and Quot.sound and with no path from the proof term to the
  migrated conclusion. Downstream consumers of these declarations must adopt the new spellings.'
provenance:
  generating_model_family: openai
  independent_of_author: true
  review_commit: 2744cdb3be51204ff4f75c55949cd2f047e157f0
notes: 'Post-migration re-audit at 2744cdb3 of migration commit 7a218e6e (Lean v4.36.0 -> v4.37.1, chemlib v0.33.1 -> v0.34.1).
  Owns 0 of the 72 changed statement fingerprints. Changed local file(s): FormalChem/Composition/MicroMacroBridges.lean. Module(s)
  touched by the migration commit with proof-only edits; statement kernel fingerprints unchanged.'
audited_declarations_count: 11
audited_declarations:
- FormalChem.Composition.MicroMacroBridges.langmuir_kinetic_eq_singleSite_boltzmann
- FormalChem.Composition.MicroMacroBridges.monomial_exp_eq_exp_complexEnergy
- FormalChem.Composition.MicroMacroBridges.detailedBalance_of_stoichiometric_energies
- FormalChem.Composition.MicroMacroBridges.detailedBalance_of_eyring_saddle
- FormalChem.Composition.MicroMacroBridges.detailedBalance_boltz_of_unitComplexes
- FormalChem.Composition.MicroMacroBridges.finiteLattice_osmoticPressure_tendsto
- FormalChem.Composition.MicroMacroBridges.osmoticPressure_secondDeriv_zero
- FormalChem.Composition.MicroMacroBridges.osmoticPressure_taylor_remainder_bound
- FormalChem.Composition.MicroMacroBridges.solutePotential_eq_freeEnergy_add
- FormalChem.Composition.MicroMacroBridges.soluteExcessPotential_tendsto_zero
- FormalChem.Composition.MicroMacroBridges.henryConstant_of_lattice_excess
```

### `SA-M5-W38-PolanyiWigner-v5`

```yaml
record_id: SA-M5-W38-PolanyiWigner-v5
audit_kind: catalog_entry
entry_id: M5-W38-PolanyiWigner
module: FormalChem/SurfaceAndCatalysis/PolanyiWigner.lean
watched_files:
- Chemlib/Bridges/StoichiometricSystemInterface.lean
- Chemlib/ChemicalEngineering/ConsecutiveReactions.lean
- Chemlib/ChemicalEngineering/ConversionSelectivity.lean
- Chemlib/Composition/OpenNetworks.lean
- Chemlib/Composition/PetriNet.lean
- Chemlib/Composition/StoichiometricMonoid.lean
- Chemlib/Dynamics/Flow.lean
- Chemlib/Dynamics/FlowClass.lean
- Chemlib/Dynamics/LogisticGrowth.lean
- Chemlib/Dynamics/ScalarFlows.lean
- Chemlib/Electrochemistry/ButlerVolmer.lean
- Chemlib/Electrochemistry/ElectrochemicalPotential.lean
- Chemlib/Electrochemistry/InterfaceKinetics.lean
- Chemlib/Electrochemistry/Marcus.lean
- Chemlib/Electrochemistry/NernstEquation.lean
- Chemlib/Foundations/ChemicalSystemClass.lean
- Chemlib/Foundations/DimensionalChemistry.lean
- Chemlib/Foundations/LinearTransportClass.lean
- Chemlib/Foundations/Premises.lean
- Chemlib/Foundations/QuantityBridge.lean
- Chemlib/Foundations/StoichiometricSystemClass.lean
- Chemlib/Foundations/Stoichiometry.lean
- Chemlib/Foundations/UnitSystems.lean
- Chemlib/Foundations/Units.lean
- Chemlib/Kinetics/ActivatedRateClass.lean
- Chemlib/Kinetics/ActivatedRateInterface.lean
- Chemlib/Kinetics/ArrheniusLaw.lean
- Chemlib/Kinetics/CollisionTheory.lean
- Chemlib/Kinetics/MassAction.lean
- Chemlib/Kinetics/Network.lean
- Chemlib/Kinetics/ReactionNetworkClass.lean
- Chemlib/Kinetics/ReversibleClass.lean
- Chemlib/Kinetics/StoichiometryBridge.lean
- Chemlib/Kinetics/TransitionStateTheory.lean
- Chemlib/Meta/Attributes.lean
- Chemlib/Meta/Basic.lean
- Chemlib/Meta/DimEq.lean
- Chemlib/Meta/DomainSimpSets.lean
- Chemlib/Meta/MaxwellTactics.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/Meta/StoichTactics.lean
- Chemlib/Meta/ThermoTactics.lean
- Chemlib/Meta/UnitConvertTactics.lean
- Chemlib/QuantumChemistry/Operators/BoundedEvolution.lean
- Chemlib/QuantumChemistry/Operators/HamiltonianClass.lean
- Chemlib/QuantumChemistry/Operators/Rayleigh.lean
- Chemlib/QuantumChemistry/Operators/Symmetric.lean
- Chemlib/QuantumChemistry/Operators/Unbounded.lean
- Chemlib/QuantumChemistry/VariationalPrinciple.lean
- Chemlib/StatisticalMechanics/BoltzmannGibbs.lean
- Chemlib/StatisticalMechanics/CanonicalInterface.lean
- Chemlib/StatisticalMechanics/Equipartition.lean
- Chemlib/StatisticalMechanics/HarmonicOscillatorEnsemble.lean
- Chemlib/SurfaceAndCatalysis/ArrheniusLaw.lean
- Chemlib/SurfaceAndCatalysis/EyringTST.lean
- Chemlib/SurfaceAndCatalysis/IsothermInterface.lean
- Chemlib/SurfaceAndCatalysis/LangmuirIsotherm.lean
- Chemlib/SurfaceAndCatalysis/ThermalDesorption.lean
- Chemlib/Thermodynamics/ChemicalEquilibrium.lean
- Chemlib/Thermodynamics/ChemicalEquilibrium/Basic.lean
- Chemlib/Thermodynamics/ChemicalPotential.lean
- Chemlib/Thermodynamics/EquationOfStateClass.lean
- Chemlib/Thermodynamics/EquationOfStateInterface.lean
- Chemlib/Thermodynamics/GibbsHelmholtz.lean
- Chemlib/Thermodynamics/MaxwellRelations.lean
- Chemlib/Thermodynamics/OpenThermodynamics.lean
- Chemlib/Thermodynamics/PhaseClass.lean
- Chemlib/Thermodynamics/StoichiometryBridge.lean
- Chemlib/Thermodynamics/VanDerWaals.lean
- FormalChem/SurfaceAndCatalysis/PolanyiWigner.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 2744cdb3be51204ff4f75c55949cd2f047e157f0
review_date: '2026-12-29'
scope: independent dual-blind semantic re-audit after the Lean v4.36.0 -> v4.37.1 and chemlib v0.33.1 -> v0.34.1 dependency
  migration at 7a218e6e
derived_status: fresh
supersedes: SA-M5-W38-PolanyiWigner-v4
auditors:
  claude_sonnet_5_5: verified_with_caveats
  minimax_m4: verified_with_caveats
verdict: verified_with_caveats
caveats:
- Coverage is a site fraction with m sites per adsorbed molecule, so molecule counts convert by multiplying by m and dividing
  by the number of sites.
- The recombinative channel takes the mean-field pair occupancy theta squared as an input boundary.
- Correlations beyond the product of single-site occupancies and lateral interactions are not derived.
provenance:
  generating_model_family: openai
  independent_of_author: true
  review_commit: 2744cdb3be51204ff4f75c55949cd2f047e157f0
notes: Post-migration re-audit at 2744cdb3 of migration commit 7a218e6e (Lean v4.36.0 -> v4.37.1, chemlib v0.33.1 -> v0.34.1).
  Owns 0 of the 72 changed statement fingerprints.
audited_declarations_count: 8
audited_declarations:
- FormalChem.SurfaceAndCatalysis.PolanyiWigner.multidentate_desorption_is_first_order
- FormalChem.SurfaceAndCatalysis.PolanyiWigner.discrete_multidentate_desorption_rate
- FormalChem.SurfaceAndCatalysis.PolanyiWigner.twice_card_edges_eq_coordination_mul_card
- FormalChem.SurfaceAndCatalysis.PolanyiWigner.recombinative_desorption_is_second_order
- FormalChem.SurfaceAndCatalysis.PolanyiWigner.eyring_firstOrder_rate_eq_gibbsRate
- FormalChem.SurfaceAndCatalysis.PolanyiWigner.recombinative_tpd_ode
- FormalChem.SurfaceAndCatalysis.PolanyiWigner.desorption_lattice_nonempty
- FormalChem.SurfaceAndCatalysis.PolanyiWigner.activatedFlux_eq
```

### `SA-M5-W38-UniformElectronGas-v8`

```yaml
record_id: SA-M5-W38-UniformElectronGas-v8
audit_kind: catalog_entry
entry_id: M5-W38-UniformElectronGas
module: FormalChem/QuantumChemistry/UniformElectronGas.lean
watched_files:
- Chemlib/Bridges/StoichiometricSystemInterface.lean
- Chemlib/ChemicalEngineering/ConsecutiveReactions.lean
- Chemlib/ChemicalEngineering/ConversionSelectivity.lean
- Chemlib/Composition/OpenNetworks.lean
- Chemlib/Composition/PetriNet.lean
- Chemlib/Composition/StoichiometricMonoid.lean
- Chemlib/ComputationalChemistry/Equivariance.lean
- Chemlib/Dynamics/Flow.lean
- Chemlib/Dynamics/FlowClass.lean
- Chemlib/Foundations/ChemicalSystemClass.lean
- Chemlib/Foundations/DimensionalChemistry.lean
- Chemlib/Foundations/LinearTransportClass.lean
- Chemlib/Foundations/Premises.lean
- Chemlib/Foundations/QuantityBridge.lean
- Chemlib/Foundations/StoichiometricSystemClass.lean
- Chemlib/Foundations/Stoichiometry.lean
- Chemlib/Foundations/UnitSystems.lean
- Chemlib/Foundations/Units.lean
- Chemlib/Kinetics/MassAction.lean
- Chemlib/Kinetics/Network.lean
- Chemlib/Kinetics/ReactionNetworkClass.lean
- Chemlib/Kinetics/StoichiometryBridge.lean
- Chemlib/Meta/Attributes.lean
- Chemlib/Meta/Basic.lean
- Chemlib/Meta/DimEq.lean
- Chemlib/Meta/DomainSimpSets.lean
- Chemlib/Meta/MaxwellTactics.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/Meta/StoichTactics.lean
- Chemlib/Meta/ThermoTactics.lean
- Chemlib/QuantumChemistry/AngularMomentum.lean
- Chemlib/QuantumChemistry/Operators/BoundedEvolution.lean
- Chemlib/QuantumChemistry/Operators/HamiltonianClass.lean
- Chemlib/QuantumChemistry/Operators/HamiltonianModels.lean
- Chemlib/QuantumChemistry/Operators/Rayleigh.lean
- Chemlib/QuantumChemistry/Operators/SpectralBridge.lean
- Chemlib/QuantumChemistry/Operators/Symmetric.lean
- Chemlib/QuantumChemistry/Operators/Unbounded.lean
- Chemlib/QuantumChemistry/PerturbationSeries.lean
- Chemlib/QuantumChemistry/SpinHalf.lean
- Chemlib/QuantumChemistry/VariationalPrinciple.lean
- Chemlib/SpectroscopyAndPhotochemistry/DimensionalSpectroscopy.lean
- Chemlib/SpectroscopyAndPhotochemistry/RepresentationSelection.lean
- Chemlib/SpectroscopyAndPhotochemistry/SelectionRules.lean
- Chemlib/StatisticalMechanics/BoltzmannGibbs.lean
- Chemlib/StatisticalMechanics/CanonicalInterface.lean
- Chemlib/StatisticalMechanics/CanonicalSystem.lean
- Chemlib/StatisticalMechanics/Ensemble.lean
- Chemlib/StatisticalMechanics/FinsetEnsemble.lean
- Chemlib/StatisticalMechanics/HarmonicOscillatorEnsemble.lean
- Chemlib/StatisticalMechanics/MicrocanonicalEnsemble.lean
- Chemlib/Structure/AutomorphismActions.lean
- Chemlib/Structure/BurnsideOrbits.lean
- Chemlib/Structure/ChemicalGraph.lean
- Chemlib/Structure/DegreeSequences.lean
- Chemlib/Structure/Molecular.lean
- Chemlib/Structure/MolecularGraph.lean
- Chemlib/Structure/PointGroupOperations.lean
- Chemlib/Structure/PointGroupRepresentation.lean
- Chemlib/Structure/StructureClass.lean
- Chemlib/Structure/TetrahedralChirality.lean
- Chemlib/Thermodynamics/ChemicalEquilibrium.lean
- Chemlib/Thermodynamics/ChemicalEquilibrium/Basic.lean
- Chemlib/Thermodynamics/ChemicalPotential.lean
- Chemlib/Thermodynamics/EquationOfStateClass.lean
- Chemlib/Thermodynamics/EquationOfStateInterface.lean
- Chemlib/Thermodynamics/GibbsHelmholtz.lean
- Chemlib/Thermodynamics/MaxwellRelations.lean
- Chemlib/Thermodynamics/OpenThermodynamics.lean
- Chemlib/Thermodynamics/PhaseClass.lean
- Chemlib/Thermodynamics/StoichiometryBridge.lean
- Chemlib/Thermodynamics/VanDerWaals.lean
- FormalChem/QuantumChemistry/CoordinateScaling.lean
- FormalChem/QuantumChemistry/CoordinateScaling/Dilation.lean
- FormalChem/QuantumChemistry/ThomasFermi.lean
- FormalChem/QuantumChemistry/ThomasFermi/Energy.lean
- FormalChem/QuantumChemistry/UniformElectronGas.lean
- FormalChem/QuantumChemistry/UniformElectronGas/DiracExchange.lean
- FormalChem/QuantumChemistry/VirialTheorem.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 2744cdb3be51204ff4f75c55949cd2f047e157f0
review_date: '2026-12-29'
scope: independent dual-blind semantic re-audit after the Lean v4.36.0 -> v4.37.1 and chemlib v0.33.1 -> v0.34.1 dependency
  migration at 7a218e6e
derived_status: fresh
supersedes: SA-M5-W38-UniformElectronGas-v7
auditors:
  claude_sonnet_5_5: verified_faithful
  minimax_m4: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  generating_model_family: openai
  independent_of_author: true
  review_commit: 2744cdb3be51204ff4f75c55949cd2f047e157f0
notes: 'Post-migration re-audit at 2744cdb3 of migration commit 7a218e6e (Lean v4.36.0 -> v4.37.1, chemlib v0.33.1 -> v0.34.1).
  Owns 0 of the 72 changed statement fingerprints. Changed local file(s): FormalChem/QuantumChemistry/ThomasFermi.lean.'
audited_declarations_count: 45
audited_declarations:
- FormalChem.QuantumChemistry.UniformElectronGas.energyDensity_strictConcave
- FormalChem.QuantumChemistry.UniformElectronGas.neg_energyDensity_strictConvex
- FormalChem.QuantumChemistry.UniformElectronGas.exchange_strictJensen
- FormalChem.QuantumChemistry.UniformElectronGas.exchange_strictConcaveOn
- FormalChem.QuantumChemistry.UniformElectronGas.secondVariation_neg
- FormalChem.QuantumChemistry.UniformElectronGas.exchange_scale
- FormalChem.QuantumChemistry.UniformElectronGas.tfd_scale
- FormalChem.QuantumChemistry.UniformElectronGas.tfd_virial
- FormalChem.QuantumChemistry.UniformElectronGas.tfd_minimizer_virial
- FormalChem.QuantumChemistry.UniformElectronGas.gaussian_exchange
- FormalChem.QuantumChemistry.UniformElectronGas.gaussian_tfd_minimum
- FormalChem.QuantumChemistry.UniformElectronGas.exchange_second_derivative
- FormalChem.QuantumChemistry.UniformElectronGas.gaussian_secondVariation
- FormalChem.QuantumChemistry.UniformElectronGas.gaussian_exchange_second_derivative
- FormalChem.QuantumChemistry.UniformElectronGas.exchangeCoefficient_pos
- FormalChem.QuantumChemistry.UniformElectronGas.energyDensity_derivative
- FormalChem.QuantumChemistry.UniformElectronGas.exchangePotential_derivative
- FormalChem.QuantumChemistry.UniformElectronGas.curvature_neg
- FormalChem.QuantumChemistry.UniformElectronGas.exchangePotential_neg
- FormalChem.QuantumChemistry.UniformElectronGas.energyDensity_three_quarters
- FormalChem.QuantumChemistry.UniformElectronGas.perElectron_three_quarters
- FormalChem.QuantumChemistry.UniformElectronGas.slaterPotential_eq
- FormalChem.QuantumChemistry.UniformElectronGas.exchange_integral
- FormalChem.QuantumChemistry.UniformElectronGas.exchange_three_quarters
- FormalChem.QuantumChemistry.UniformElectronGas.fermi_density_kinetic
- FormalChem.QuantumChemistry.UniformElectronGas.exchangePotential_fermiMomentum
- FormalChem.QuantumChemistry.UniformElectronGas.exchange_perElectron_fermiMomentum
- FormalChem.QuantumChemistry.UniformElectronGas.radius_momentum
- FormalChem.QuantumChemistry.UniformElectronGas.exchange_perElectron_density_radius
- FormalChem.QuantumChemistry.UniformElectronGas.hfEnergy_of_density
- FormalChem.QuantumChemistry.UniformElectronGas.hf_equilibrium
- FormalChem.QuantumChemistry.UniformElectronGas.sphereSelfEnergy_eq
- FormalChem.QuantumChemistry.UniformElectronGas.sphereSelfEnergy_comparison
- FormalChem.QuantumChemistry.UniformElectronGas.formFactor_continuous
- FormalChem.QuantumChemistry.UniformElectronGas.exchangeHole_nonpos
- FormalChem.QuantumChemistry.UniformElectronGas.exchangeHole_contact
- FormalChem.QuantumChemistry.UniformElectronGas.hole_coulomb_moment
- FormalChem.QuantumChemistry.UniformElectronGas.hole_number_moment
- FormalChem.QuantumChemistry.UniformElectronGas.exchangeHole_sum_rule
- FormalChem.QuantumChemistry.UniformElectronGas.exchangeHole_coulomb
- FormalChem.QuantumChemistry.UniformElectronGas.formFactor_fermi_sphere
- FormalChem.QuantumChemistry.UniformElectronGas.fock_radial_integral
- FormalChem.QuantumChemistry.UniformElectronGas.angular_coulomb_integral
- FormalChem.QuantumChemistry.UniformElectronGas.fockEnergyDensity_eq
- FormalChem.QuantumChemistry.UniformElectronGas.fock_dirac
```

### `SA-M5-W38-VanDeemterDerivation-v5`

```yaml
record_id: SA-M5-W38-VanDeemterDerivation-v5
audit_kind: catalog_entry
entry_id: M5-W38-VanDeemterDerivation
module: FormalChem/AnalyticalChemistry/VanDeemterDerivation.lean
watched_files:
- Chemlib/AnalyticalChemistry/Chromatography.lean
- Chemlib/Dynamics/Flow.lean
- Chemlib/Dynamics/FlowClass.lean
- Chemlib/Dynamics/LogisticGrowth.lean
- Chemlib/Dynamics/ScalarFlows.lean
- Chemlib/Foundations/DimensionalChemistry.lean
- Chemlib/Foundations/Premises.lean
- Chemlib/Foundations/QuantityBridge.lean
- Chemlib/Foundations/StoichiometricSystemClass.lean
- Chemlib/Foundations/Stoichiometry.lean
- Chemlib/Foundations/UnitSystems.lean
- Chemlib/Foundations/Units.lean
- Chemlib/Kinetics/MassAction.lean
- Chemlib/Kinetics/Network.lean
- Chemlib/Kinetics/ReactionNetworkClass.lean
- Chemlib/Meta/Attributes.lean
- Chemlib/Meta/Basic.lean
- Chemlib/Meta/DimEq.lean
- Chemlib/Meta/DomainSimpSets.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/Meta/ThermoTactics.lean
- Chemlib/StatisticalMechanics/BoltzmannGibbs.lean
- Chemlib/StatisticalMechanics/CanonicalInterface.lean
- Chemlib/SurfaceAndCatalysis/CompetitiveLangmuir.lean
- Chemlib/SurfaceAndCatalysis/IsothermClass.lean
- Chemlib/SurfaceAndCatalysis/IsothermInterface.lean
- Chemlib/SurfaceAndCatalysis/LangmuirIsotherm.lean
- Chemlib/SurfaceAndCatalysis/TemkinIsotherm.lean
- FormalChem/AnalyticalChemistry/VanDeemterDerivation.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 2744cdb3be51204ff4f75c55949cd2f047e157f0
review_date: '2026-12-29'
scope: independent dual-blind semantic re-audit after the Lean v4.36.0 -> v4.37.1 and chemlib v0.33.1 -> v0.34.1 dependency
  migration at 7a218e6e
derived_status: fresh
supersedes: SA-M5-W38-VanDeemterDerivation-v4
auditors:
  claude_sonnet_5_5: verified_with_caveats
  minimax_m4: verified_with_caveats
verdict: verified_with_caveats
caveats:
- Dispersion is the sum of path-length variance and a path-conditional variance built from diffusive and film-relaxation spreads
  over the residence time.
- Longitudinal diffusion and mass-transfer coefficients are constant over the velocity range considered.
- Stationary-phase heterogeneity enters only through the path-length variance, not through a resolved bed structure.
provenance:
  generating_model_family: openai
  independent_of_author: true
  review_commit: 2744cdb3be51204ff4f75c55949cd2f047e157f0
notes: Post-migration re-audit at 2744cdb3 of migration commit 7a218e6e (Lean v4.36.0 -> v4.37.1, chemlib v0.33.1 -> v0.34.1).
  Owns 0 of the 72 changed statement fingerprints.
audited_declarations_count: 9
audited_declarations:
- FormalChem.AnalyticalChemistry.VanDeemterDerivation.finite_law_of_total_variance
- FormalChem.AnalyticalChemistry.VanDeemterDerivation.meanLength_pos
- FormalChem.AnalyticalChemistry.VanDeemterDerivation.totalVariance_eq_decomposition
- FormalChem.AnalyticalChemistry.VanDeemterDerivation.plateHeight_eq_vanDeemter
- FormalChem.AnalyticalChemistry.VanDeemterDerivation.derived_plateHeight_min_attainable
- FormalChem.AnalyticalChemistry.VanDeemterDerivation.existsUnique_plateHeight_eq_hMin
- FormalChem.AnalyticalChemistry.VanDeemterDerivation.plateHeight_strictAntiOn_of_zero_massTransfer
- FormalChem.AnalyticalChemistry.VanDeemterDerivation.derived_plateHeight_strictAnti_of_zero_massTransfer
- FormalChem.AnalyticalChemistry.VanDeemterDerivation.dispersionMixture_nonempty
```

### `SA-M5-W39-DimensionalChains-v10`

```yaml
record_id: SA-M5-W39-DimensionalChains-v10
audit_kind: catalog_entry
entry_id: M5-W39-DimensionalChains
module: FormalChem/Foundations/DimensionalChains.lean
watched_files:
- Chemlib/AnalyticalChemistry/Units.lean
- Chemlib/Biochemistry/HaldaneRelationReversibleKinetics.lean
- Chemlib/Biochemistry/Units.lean
- Chemlib/Bridges/DimensionalLaws.lean
- Chemlib/Bridges/LinearTransportInterface.lean
- Chemlib/Bridges/StoichiometricSystemInterface.lean
- Chemlib/ChemicalEngineering/ConsecutiveReactions.lean
- Chemlib/ChemicalEngineering/ConversionSelectivity.lean
- Chemlib/ChemicalEngineering/DimensionalTransport.lean
- Chemlib/ChemicalEngineering/FickDiffusion.lean
- Chemlib/ChemicalEngineering/HagenPoiseuille.lean
- Chemlib/ChemicalEngineering/HenryLaw.lean
- Chemlib/ChemicalEngineering/Transport.lean
- Chemlib/Composition/OpenNetworks.lean
- Chemlib/Composition/PetriNet.lean
- Chemlib/Composition/StoichiometricMonoid.lean
- Chemlib/ComputationalChemistry/Equivariance.lean
- Chemlib/Dynamics/BoxNeumannPoincare.lean
- Chemlib/Dynamics/Brusselator.lean
- Chemlib/Dynamics/DetailedBalance.lean
- Chemlib/Dynamics/Flow.lean
- Chemlib/Dynamics/FlowClass.lean
- Chemlib/Dynamics/LinearSystems.lean
- Chemlib/Dynamics/LogisticGrowth.lean
- Chemlib/Dynamics/NeumannPoincare.lean
- Chemlib/Dynamics/NeumannPoincareRD.lean
- Chemlib/Dynamics/ReactionDiffusionPDE.lean
- Chemlib/Dynamics/ScalarFlows.lean
- Chemlib/Dynamics/TuringInstability.lean
- Chemlib/Electrochemistry/ButlerVolmer.lean
- Chemlib/Electrochemistry/DimensionalElectrochemistry.lean
- Chemlib/Electrochemistry/ElectrochemicalPotential.lean
- Chemlib/Electrochemistry/InterfaceKinetics.lean
- Chemlib/Electrochemistry/LimitingCurrent.lean
- Chemlib/Electrochemistry/Marcus.lean
- Chemlib/Electrochemistry/NernstEquation.lean
- Chemlib/Electrochemistry/NernstPlanck.lean
- Chemlib/EnvironmentalAndGeochemistry/ContaminantTransport.lean
- Chemlib/EnvironmentalAndGeochemistry/DarcyFlow.lean
- Chemlib/EnvironmentalAndGeochemistry/Units.lean
- Chemlib/Foundations/ChemicalSystemClass.lean
- Chemlib/Foundations/ChemicalSystemModels.lean
- Chemlib/Foundations/DimensionalChemistry.lean
- Chemlib/Foundations/DirectedMatrixTree.lean
- Chemlib/Foundations/Farkas.lean
- Chemlib/Foundations/LinearTransportClass.lean
- Chemlib/Foundations/MatrixTree.lean
- Chemlib/Foundations/PerronFrobenius.lean
- Chemlib/Foundations/Premises.lean
- Chemlib/Foundations/QuantityBridge.lean
- Chemlib/Foundations/ReactionBalancing.lean
- Chemlib/Foundations/StoichiometricSystemClass.lean
- Chemlib/Foundations/Stoichiometry.lean
- Chemlib/Foundations/UnitSystems.lean
- Chemlib/Foundations/Units.lean
- Chemlib/Kinetics/ActivatedRateClass.lean
- Chemlib/Kinetics/ActivatedRateInterface.lean
- Chemlib/Kinetics/ActivationVolume.lean
- Chemlib/Kinetics/ArrheniusLaw.lean
- Chemlib/Kinetics/Autocatalysis.lean
- Chemlib/Kinetics/Autocatalysis/Units.lean
- Chemlib/Kinetics/CollisionTheory.lean
- Chemlib/Kinetics/DetailedBalance.lean
- Chemlib/Kinetics/DiffusionControlled.lean
- Chemlib/Kinetics/DimensionalKinetics.lean
- Chemlib/Kinetics/EquilibriumFromKinetics.lean
- Chemlib/Kinetics/FirstOrderRateLaws.lean
- Chemlib/Kinetics/LindemannFalloff.lean
- Chemlib/Kinetics/LindemannTransientBounds.lean
- Chemlib/Kinetics/MassAction.lean
- Chemlib/Kinetics/Network.lean
- Chemlib/Kinetics/ParallelReactions.lean
- Chemlib/Kinetics/RRKMRate.lean
- Chemlib/Kinetics/ReactionDiffusionMeasure.lean
- Chemlib/Kinetics/ReactionNetworkClass.lean
- Chemlib/Kinetics/RelaxationStability.lean
- Chemlib/Kinetics/ReversibleClass.lean
- Chemlib/Kinetics/ReversibleFirstOrder.lean
- Chemlib/Kinetics/ReversibleInterface.lean
- Chemlib/Kinetics/SensitivityControl.lean
- Chemlib/Kinetics/StoichiometryBridge.lean
- Chemlib/Kinetics/TransitionStateTheory.lean
- Chemlib/MaterialsAndSolidState/AvramiKinetics.lean
- Chemlib/MaterialsAndSolidState/BornLandeLattice.lean
- Chemlib/MaterialsAndSolidState/ClassicalNucleation.lean
- Chemlib/MaterialsAndSolidState/DebyeHeatCapacity.lean
- Chemlib/MaterialsAndSolidState/DulongPetit.lean
- Chemlib/MaterialsAndSolidState/DulongPetit/Basic.lean
- Chemlib/MaterialsAndSolidState/GruneisenExpansion.lean
- Chemlib/MaterialsAndSolidState/MadelungLattice.lean
- Chemlib/MaterialsAndSolidState/SolidStateDiffusion.lean
- Chemlib/MaterialsAndSolidState/SommerfeldGas.lean
- Chemlib/MaterialsAndSolidState/SommerfeldGas/Basic.lean
- Chemlib/MaterialsAndSolidState/SommerfeldGas/Units.lean
- Chemlib/MaterialsAndSolidState/Units.lean
- Chemlib/MaterialsAndSolidState/WulffConstruction.lean
- Chemlib/Meta/Attributes.lean
- Chemlib/Meta/Automation.lean
- Chemlib/Meta/Basic.lean
- Chemlib/Meta/CRNTactics.lean
- Chemlib/Meta/ChemTactics.lean
- Chemlib/Meta/DimEq.lean
- Chemlib/Meta/DomainSimpSets.lean
- Chemlib/Meta/FunProp.lean
- Chemlib/Meta/FunPropContinuity.lean
- Chemlib/Meta/FunPropDifferentiability.lean
- Chemlib/Meta/MaxwellTactics.lean
- Chemlib/Meta/Positivity.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/Meta/StoichTactics.lean
- Chemlib/Meta/Tactics.lean
- Chemlib/Meta/ThermoTactics.lean
- Chemlib/Meta/UnitConvertTactics.lean
- Chemlib/NuclearAndRadiochemistry/Units.lean
- Chemlib/PolymerAndSoftMatter/Units.lean
- Chemlib/QuantumChemistry/Operators/BoundedEvolution.lean
- Chemlib/QuantumChemistry/Operators/HamiltonianClass.lean
- Chemlib/QuantumChemistry/Operators/Rayleigh.lean
- Chemlib/QuantumChemistry/Operators/Symmetric.lean
- Chemlib/QuantumChemistry/Operators/Unbounded.lean
- Chemlib/QuantumChemistry/VariationalPrinciple.lean
- Chemlib/SpectroscopyAndPhotochemistry/DimensionalSpectroscopy.lean
- Chemlib/StatisticalMechanics/BoltzmannGibbs.lean
- Chemlib/StatisticalMechanics/CanonicalInterface.lean
- Chemlib/StatisticalMechanics/CanonicalSystem.lean
- Chemlib/StatisticalMechanics/DebyeModel.lean
- Chemlib/StatisticalMechanics/EinsteinSolid.lean
- Chemlib/StatisticalMechanics/Ensemble.lean
- Chemlib/StatisticalMechanics/Equipartition.lean
- Chemlib/StatisticalMechanics/FinsetEnsemble.lean
- Chemlib/StatisticalMechanics/HarmonicOscillatorEnsemble.lean
- Chemlib/StatisticalMechanics/IdealGasAndEnsembles.lean
- Chemlib/StatisticalMechanics/MicrocanonicalEnsemble.lean
- Chemlib/Structure/AutomorphismActions.lean
- Chemlib/Structure/BurnsideOrbits.lean
- Chemlib/Structure/ChemicalGraph.lean
- Chemlib/Structure/DegreeSequences.lean
- Chemlib/Structure/Molecular.lean
- Chemlib/Structure/MolecularGraph.lean
- Chemlib/Structure/PointGroupOperations.lean
- Chemlib/Structure/PointGroupRepresentation.lean
- Chemlib/Structure/StructureClass.lean
- Chemlib/Structure/TetrahedralChirality.lean
- Chemlib/SurfaceAndCatalysis/AdsorptionRelaxation.lean
- Chemlib/SurfaceAndCatalysis/ArrheniusLaw.lean
- Chemlib/SurfaceAndCatalysis/CatalyticCycle.lean
- Chemlib/SurfaceAndCatalysis/CompetitiveLangmuir.lean
- Chemlib/SurfaceAndCatalysis/EleyRideal.lean
- Chemlib/SurfaceAndCatalysis/EyringTST.lean
- Chemlib/SurfaceAndCatalysis/FowlerGuggenheim.lean
- Chemlib/SurfaceAndCatalysis/IsothermClass.lean
- Chemlib/SurfaceAndCatalysis/IsothermInterface.lean
- Chemlib/SurfaceAndCatalysis/LangmuirHinshelwood.lean
- Chemlib/SurfaceAndCatalysis/LangmuirIsotherm.lean
- Chemlib/SurfaceAndCatalysis/MarsVanKrevelen.lean
- Chemlib/SurfaceAndCatalysis/MetalDispersion.lean
- Chemlib/SurfaceAndCatalysis/Occupancy.lean
- Chemlib/SurfaceAndCatalysis/Simplex.lean
- Chemlib/SurfaceAndCatalysis/SiteBlocking.lean
- Chemlib/SurfaceAndCatalysis/SurfaceDiffusion.lean
- Chemlib/SurfaceAndCatalysis/TemkinIsotherm.lean
- Chemlib/SurfaceAndCatalysis/ThermalDesorption.lean
- Chemlib/SurfaceAndCatalysis/ThermalDesorption/Units.lean
- Chemlib/SurfaceAndCatalysis/UnicyclicCatalyticCycle.lean
- Chemlib/SurfaceAndCatalysis/Units.lean
- Chemlib/Thermodynamics/ActivityCoefficients.lean
- Chemlib/Thermodynamics/CaratheodoryIntegrability.lean
- Chemlib/Thermodynamics/CaratheodoryIntegrability/Basic.lean
- Chemlib/Thermodynamics/ChemicalEquilibrium.lean
- Chemlib/Thermodynamics/ChemicalEquilibrium/Basic.lean
- Chemlib/Thermodynamics/ChemicalPotential.lean
- Chemlib/Thermodynamics/ClapeyronEquation.lean
- Chemlib/Thermodynamics/ClausiusInequality.lean
- Chemlib/Thermodynamics/DeDonderAffinity.lean
- Chemlib/Thermodynamics/EntropyProduction.lean
- Chemlib/Thermodynamics/EquationOfStateClass.lean
- Chemlib/Thermodynamics/EquationOfStateInterface.lean
- Chemlib/Thermodynamics/ExcessGibbsPhaseEq.lean
- Chemlib/Thermodynamics/FirstLawCycle.lean
- Chemlib/Thermodynamics/FluidPhases.lean
- Chemlib/Thermodynamics/GibbsConvexHull.lean
- Chemlib/Thermodynamics/GibbsDuhem.lean
- Chemlib/Thermodynamics/GibbsHelmholtz.lean
- Chemlib/Thermodynamics/GibbsPhaseRule.lean
- Chemlib/Thermodynamics/HeatCapacityRelations.lean
- Chemlib/Thermodynamics/IdealSolutionMixing.lean
- Chemlib/Thermodynamics/LeChatelierBraun.lean
- Chemlib/Thermodynamics/LegendreStability.lean
- Chemlib/Thermodynamics/LeverRule.lean
- Chemlib/Thermodynamics/LiebYngvason.lean
- Chemlib/Thermodynamics/MaxwellRelations.lean
- Chemlib/Thermodynamics/NonidealOpenThermodynamics.lean
- Chemlib/Thermodynamics/NonidealSolution.lean
- Chemlib/Thermodynamics/OpenThermodynamics.lean
- Chemlib/Thermodynamics/PhaseClass.lean
- Chemlib/Thermodynamics/PhaseCoexistence.lean
- Chemlib/Thermodynamics/SolutionMixtures.lean
- Chemlib/Thermodynamics/StoichiometryBridge.lean
- Chemlib/Thermodynamics/Thermochemistry.lean
- Chemlib/Thermodynamics/ThermodynamicManifold.lean
- Chemlib/Thermodynamics/ThirdLawNernst.lean
- Chemlib/Thermodynamics/Units.lean
- Chemlib/Thermodynamics/VanDerWaals.lean
- Chemlib/Thermodynamics/VanDerWaalsCounterexample.lean
- Chemlib/Thermodynamics/VanTHoffEquation.lean
- FormalChem/Foundations/DimensionalChains.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 2744cdb3be51204ff4f75c55949cd2f047e157f0
review_date: '2026-12-29'
scope: independent dual-blind semantic re-audit after the Lean v4.36.0 -> v4.37.1 and chemlib v0.33.1 -> v0.34.1 dependency
  migration at 7a218e6e
derived_status: fresh
supersedes: SA-M5-W39-DimensionalChains-v9
auditors:
  claude_sonnet_5_5: verified_with_caveats
  minimax_m4: verified_with_caveats
verdict: verified_with_caveats
caveats:
- Quantity d tracks SI base-dimension exponents rather than unit prefixes, and the quantity wrappers are algebraic identities
  requiring callers to supply coherent SI magnitudes and physical positivity/domain preconditions.
- The six 2019 SI interval bounds are outward-rounded mathematical enclosures rather than experimental measurement uncertainties.
provenance:
  generating_model_family: openai
  independent_of_author: true
  review_commit: 2744cdb3be51204ff4f75c55949cd2f047e157f0
notes: Post-migration re-audit at 2744cdb3 of migration commit 7a218e6e (Lean v4.36.0 -> v4.37.1, chemlib v0.33.1 -> v0.34.1).
  Owns 0 of the 72 changed statement fingerprints.
audited_declarations_count: 18
audited_declarations:
- FormalChem.Foundations.DimensionalChains.molarActivationRatio_eq_particle
- FormalChem.Foundations.DimensionalChains.arrheniusRate_value
- FormalChem.Foundations.DimensionalChains.nernstPotential_value
- FormalChem.Foundations.DimensionalChains.langmuirCoverage_value
- FormalChem.Foundations.DimensionalChains.langmuirAdsorbed_value
- FormalChem.Foundations.DimensionalChains.henryConstantQ_value
- FormalChem.Foundations.DimensionalChains.henryPressure_of_equilibrium
- FormalChem.Foundations.DimensionalChains.idealGasQ_iff
- FormalChem.Foundations.DimensionalChains.idealGasQ_iff_molar
- FormalChem.Foundations.DimensionalChains.gasConstant_si_bounds
- FormalChem.Foundations.DimensionalChains.faradayConstant_si_bounds
- FormalChem.Foundations.DimensionalChains.thermalPotential_298_15K_bounds
- FormalChem.Foundations.DimensionalChains.nernst_decade_drop_298_15K_bounds
- FormalChem.Foundations.DimensionalChains.idealGas_molarVolume_273_15K_101325Pa_bounds
- FormalChem.Foundations.DimensionalChains.arrhenius_ratio_298K_308K_50kJ_bounds
- FormalChem.Foundations.DimensionalChains.idealGasQ_iff_dimensionalLaws
- FormalChem.Foundations.DimensionalChains.nernstPotential_eq_dimensionalLaws
- FormalChem.Foundations.DimensionalChains.toUnits_molarActivationRatio
```

### `SA-M5-W39-MultiPointFalsification-v8`

```yaml
record_id: SA-M5-W39-MultiPointFalsification-v8
audit_kind: catalog_entry
entry_id: M5-W39-MultiPointFalsification
module: FormalChem/Composition/MultiPointFalsification.lean
watched_files:
- Chemlib/Bridges/StoichiometricSystemInterface.lean
- Chemlib/ChemicalEngineering/ConsecutiveReactions.lean
- Chemlib/ChemicalEngineering/ConversionSelectivity.lean
- Chemlib/ChemicalEngineering/HenryLaw.lean
- Chemlib/Composition/OpenNetworks.lean
- Chemlib/Composition/PetriNet.lean
- Chemlib/Composition/StoichiometricMonoid.lean
- Chemlib/Dynamics/Flow.lean
- Chemlib/Dynamics/FlowClass.lean
- Chemlib/Dynamics/LogisticGrowth.lean
- Chemlib/Dynamics/ScalarFlows.lean
- Chemlib/Electrochemistry/ElectrochemicalPotential.lean
- Chemlib/Electrochemistry/NernstEquation.lean
- Chemlib/Foundations/ChemicalSystemClass.lean
- Chemlib/Foundations/ChemicalSystemModels.lean
- Chemlib/Foundations/DimensionalChemistry.lean
- Chemlib/Foundations/LinearTransportClass.lean
- Chemlib/Foundations/Premises.lean
- Chemlib/Foundations/QuantityBridge.lean
- Chemlib/Foundations/StoichiometricSystemClass.lean
- Chemlib/Foundations/Stoichiometry.lean
- Chemlib/Foundations/UnitSystems.lean
- Chemlib/Foundations/Units.lean
- Chemlib/Kinetics/ActivatedRateInterface.lean
- Chemlib/Kinetics/ArrheniusLaw.lean
- Chemlib/Kinetics/MassAction.lean
- Chemlib/Kinetics/Network.lean
- Chemlib/Kinetics/ReactionNetworkClass.lean
- Chemlib/Kinetics/StoichiometryBridge.lean
- Chemlib/Meta/Attributes.lean
- Chemlib/Meta/Basic.lean
- Chemlib/Meta/DimEq.lean
- Chemlib/Meta/DomainSimpSets.lean
- Chemlib/Meta/MaxwellTactics.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/Meta/StoichTactics.lean
- Chemlib/Meta/ThermoTactics.lean
- Chemlib/Meta/UnitConvertTactics.lean
- Chemlib/StatisticalMechanics/BoltzmannGibbs.lean
- Chemlib/StatisticalMechanics/CanonicalInterface.lean
- Chemlib/StatisticalMechanics/Equipartition.lean
- Chemlib/SurfaceAndCatalysis/CompetitiveLangmuir.lean
- Chemlib/SurfaceAndCatalysis/IsothermClass.lean
- Chemlib/SurfaceAndCatalysis/IsothermInterface.lean
- Chemlib/SurfaceAndCatalysis/LangmuirIsotherm.lean
- Chemlib/SurfaceAndCatalysis/TemkinIsotherm.lean
- Chemlib/Thermodynamics/ActivityCoefficients.lean
- Chemlib/Thermodynamics/ChemicalEquilibrium.lean
- Chemlib/Thermodynamics/ChemicalEquilibrium/Basic.lean
- Chemlib/Thermodynamics/ChemicalPotential.lean
- Chemlib/Thermodynamics/EquationOfStateClass.lean
- Chemlib/Thermodynamics/EquationOfStateInterface.lean
- Chemlib/Thermodynamics/GibbsDuhem.lean
- Chemlib/Thermodynamics/GibbsHelmholtz.lean
- Chemlib/Thermodynamics/IdealSolutionMixing.lean
- Chemlib/Thermodynamics/MaxwellRelations.lean
- Chemlib/Thermodynamics/OpenThermodynamics.lean
- Chemlib/Thermodynamics/PhaseClass.lean
- Chemlib/Thermodynamics/SolutionMixtures.lean
- Chemlib/Thermodynamics/StoichiometryBridge.lean
- Chemlib/Thermodynamics/VanDerWaals.lean
- FormalChem/Composition/MultiPointFalsification.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 2744cdb3be51204ff4f75c55949cd2f047e157f0
review_date: '2026-12-29'
scope: independent dual-blind semantic re-audit after the Lean v4.36.0 -> v4.37.1 and chemlib v0.33.1 -> v0.34.1 dependency
  migration at 7a218e6e
derived_status: fresh
supersedes: SA-M5-W39-MultiPointFalsification-v7
auditors:
  claude_sonnet_5_5: verified_with_caveats
  minimax_m4: verified_with_caveats
verdict: verified_with_caveats
caveats:
- Falsification theorems assume deterministic inclusive worst-case error bands on untyped real observations with strictly
  shared parameters; several strengthened algebraic and indexed theorems drop unused physical positivity hypotheses, so physical
  application requires the stated domain assumptions.
- MultiPointRealizable and TwoPointObservationAssumptions are now bridged to Arrhenius, Nernst, Langmuir, and Henry falsification
  theorems (with TwoPointObservationAssumptions wrappers restricting to positive observations), and langmuir_three_pressure_physical_falsification
  works directly in positive pressure coordinates alongside the legacy reciprocal-coordinate theorem.
- Concrete examples are synthetic regime benchmarks with normalized constants outside the 298.15 K SI Nernst cases, strict-monotonicity
  criteria can falsify at touching endpoints, and indexed theorems depend only on the selected observation indices.
provenance:
  generating_model_family: openai
  independent_of_author: true
  review_commit: 2744cdb3be51204ff4f75c55949cd2f047e157f0
notes: Post-migration re-audit at 2744cdb3 of migration commit 7a218e6e (Lean v4.36.0 -> v4.37.1, chemlib v0.33.1 -> v0.34.1).
  Owns 0 of the 72 changed statement fingerprints.
audited_declarations_count: 47
audited_declarations:
- FormalChem.Composition.MultiPointFalsification.twoPointObservationAssumptions_nonempty
- FormalChem.Composition.MultiPointFalsification.falsification_of_disjoint_param_intervals
- FormalChem.Composition.MultiPointFalsification.affine_two_point_slope_bounds
- FormalChem.Composition.MultiPointFalsification.affine_three_point_falsification
- FormalChem.Composition.MultiPointFalsification.affine_three_point_symmetric_falsification
- FormalChem.Composition.MultiPointFalsification.arrhenius_two_temp_Ea_bounds
- FormalChem.Composition.MultiPointFalsification.arrhenius_three_temp_log_falsification
- FormalChem.Composition.MultiPointFalsification.arrhenius_three_temp_linear_falsification
- FormalChem.Composition.MultiPointFalsification.nernst_two_quotient_falsification
- FormalChem.Composition.MultiPointFalsification.nernst_two_quotient_sign_falsification
- FormalChem.Composition.MultiPointFalsification.nernst_three_quotient_falsification
- FormalChem.Composition.MultiPointFalsification.langmuir_coverage_above_one_falsification
- FormalChem.Composition.MultiPointFalsification.langmuir_two_pressure_coverage_falsification
- FormalChem.Composition.MultiPointFalsification.langmuir_three_pressure_adsorbed_falsification
- FormalChem.Composition.MultiPointFalsification.henry_two_activity_falsification
- FormalChem.Composition.MultiPointFalsification.henry_two_equilibrium_falsification
- FormalChem.Composition.MultiPointFalsification.nernst_298K_benchmark_consistent
- FormalChem.Composition.MultiPointFalsification.nernst_298K_benchmark_falsified
- FormalChem.Composition.MultiPointFalsification.arrhenius_three_temp_benchmark_consistent
- FormalChem.Composition.MultiPointFalsification.arrhenius_three_temp_benchmark_falsified
- FormalChem.Composition.MultiPointFalsification.langmuir_two_pressure_benchmark_consistent
- FormalChem.Composition.MultiPointFalsification.langmuir_two_pressure_benchmark_falsified
- FormalChem.Composition.MultiPointFalsification.henry_two_activity_benchmark_consistent
- FormalChem.Composition.MultiPointFalsification.henry_two_activity_benchmark_falsified
- FormalChem.Composition.MultiPointFalsification.arrhenius_two_temp_Ea_bounds_of_log_rates
- FormalChem.Composition.MultiPointFalsification.arrhenius_three_temp_log_falsification_of_log_rates
- FormalChem.Composition.MultiPointFalsification.arrhenius_three_temp_linear_falsification_of_pos_lower_bounds
- FormalChem.Composition.MultiPointFalsification.nernst_two_quotient_falsification_of_ne_zero
- FormalChem.Composition.MultiPointFalsification.nernst_two_quotient_sign_falsification_of_pos_mul
- FormalChem.Composition.MultiPointFalsification.nernst_three_quotient_falsification_of_disjoint_slopes
- FormalChem.Composition.MultiPointFalsification.langmuir_coverage_above_one_falsification_of_lower_bound
- FormalChem.Composition.MultiPointFalsification.langmuir_two_pressure_coverage_falsification_of_upper_bounds
- FormalChem.Composition.MultiPointFalsification.langmuir_three_pressure_adsorbed_falsification_of_pos_lower_bounds
- FormalChem.Composition.MultiPointFalsification.langmuir_three_pressure_physical_falsification
- FormalChem.Composition.MultiPointFalsification.henry_two_activity_falsification_of_disjoint_intervals
- FormalChem.Composition.MultiPointFalsification.henry_two_equilibrium_falsification_of_disjoint_intervals
- FormalChem.Composition.MultiPointFalsification.arrhenius_not_multiPointRealizable
- FormalChem.Composition.MultiPointFalsification.arrhenius_log_not_multiPointRealizable
- FormalChem.Composition.MultiPointFalsification.nernst_fixed_n_not_multiPointRealizable
- FormalChem.Composition.MultiPointFalsification.nernst_not_multiPointRealizable
- FormalChem.Composition.MultiPointFalsification.langmuir_coverage_not_multiPointRealizable
- FormalChem.Composition.MultiPointFalsification.langmuir_adsorbed_not_multiPointRealizable
- FormalChem.Composition.MultiPointFalsification.henry_not_multiPointRealizable
- FormalChem.Composition.MultiPointFalsification.TwoPointObservationAssumptions.arrhenius_not_multiPointRealizable
- FormalChem.Composition.MultiPointFalsification.TwoPointObservationAssumptions.nernst_not_multiPointRealizable
- FormalChem.Composition.MultiPointFalsification.TwoPointObservationAssumptions.coverage_not_multiPointRealizable
- FormalChem.Composition.MultiPointFalsification.TwoPointObservationAssumptions.henry_not_multiPointRealizable
```

### `SA-M6-AnalyticalSpectroscopySynthesis-v4`

```yaml
record_id: SA-M6-AnalyticalSpectroscopySynthesis-v4
audit_kind: catalog_entry
entry_id: M6-AnalyticalSpectroscopySynthesis
module: FormalChem/AnalyticalChemistry/AnalyticalSpectroscopySynthesis.lean
watched_files:
- Chemlib/AnalyticalChemistry/Chromatography.lean
- Chemlib/Bridges/StoichiometricSystemInterface.lean
- Chemlib/ChemicalEngineering/ConsecutiveReactions.lean
- Chemlib/ChemicalEngineering/ConversionSelectivity.lean
- Chemlib/Composition/OpenNetworks.lean
- Chemlib/Composition/PetriNet.lean
- Chemlib/Composition/StoichiometricMonoid.lean
- Chemlib/Dynamics/Flow.lean
- Chemlib/Dynamics/FlowClass.lean
- Chemlib/Dynamics/LogisticGrowth.lean
- Chemlib/Dynamics/ScalarFlows.lean
- Chemlib/Electrochemistry/ElectrochemicalPotential.lean
- Chemlib/Electrochemistry/NernstEquation.lean
- Chemlib/Foundations/ChemicalSystemClass.lean
- Chemlib/Foundations/DimensionalChemistry.lean
- Chemlib/Foundations/LinearTransportClass.lean
- Chemlib/Foundations/Premises.lean
- Chemlib/Foundations/QuantityBridge.lean
- Chemlib/Foundations/StoichiometricSystemClass.lean
- Chemlib/Foundations/Stoichiometry.lean
- Chemlib/Foundations/UnitSystems.lean
- Chemlib/Foundations/Units.lean
- Chemlib/Kinetics/MassAction.lean
- Chemlib/Kinetics/Network.lean
- Chemlib/Kinetics/ReactionNetworkClass.lean
- Chemlib/Kinetics/StoichiometryBridge.lean
- Chemlib/Meta/Attributes.lean
- Chemlib/Meta/Basic.lean
- Chemlib/Meta/DimEq.lean
- Chemlib/Meta/DomainSimpSets.lean
- Chemlib/Meta/MaxwellTactics.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/Meta/StoichTactics.lean
- Chemlib/Meta/ThermoTactics.lean
- Chemlib/Meta/UnitConvertTactics.lean
- Chemlib/QuantumChemistry/HydrogenSpectrum.lean
- Chemlib/QuantumChemistry/KramersDegeneracy.lean
- Chemlib/QuantumChemistry/LaguerrePoly.lean
- Chemlib/QuantumChemistry/Operators/BoundedEvolution.lean
- Chemlib/QuantumChemistry/Operators/HamiltonianClass.lean
- Chemlib/QuantumChemistry/Operators/HamiltonianModels.lean
- Chemlib/QuantumChemistry/Operators/Rayleigh.lean
- Chemlib/QuantumChemistry/Operators/SpectralBridge.lean
- Chemlib/QuantumChemistry/Operators/Symmetric.lean
- Chemlib/QuantumChemistry/Operators/Unbounded.lean
- Chemlib/QuantumChemistry/SpinHalf.lean
- Chemlib/QuantumChemistry/VariationalPrinciple.lean
- Chemlib/SpectroscopyAndPhotochemistry/DimensionalSpectroscopy.lean
- Chemlib/SpectroscopyAndPhotochemistry/EinsteinCoefficients.lean
- Chemlib/SpectroscopyAndPhotochemistry/KoopmansIonization.lean
- Chemlib/SpectroscopyAndPhotochemistry/TermSymbols.lean
- Chemlib/StatisticalMechanics/BoltzmannGibbs.lean
- Chemlib/StatisticalMechanics/CanonicalInterface.lean
- Chemlib/StatisticalMechanics/CanonicalSystem.lean
- Chemlib/StatisticalMechanics/Ensemble.lean
- Chemlib/StatisticalMechanics/FinsetEnsemble.lean
- Chemlib/StatisticalMechanics/HarmonicOscillatorEnsemble.lean
- Chemlib/StatisticalMechanics/MicrocanonicalEnsemble.lean
- Chemlib/SurfaceAndCatalysis/CompetitiveLangmuir.lean
- Chemlib/SurfaceAndCatalysis/IsothermClass.lean
- Chemlib/SurfaceAndCatalysis/IsothermInterface.lean
- Chemlib/SurfaceAndCatalysis/LangmuirIsotherm.lean
- Chemlib/SurfaceAndCatalysis/TemkinIsotherm.lean
- Chemlib/Thermodynamics/ChemicalEquilibrium.lean
- Chemlib/Thermodynamics/ChemicalEquilibrium/Basic.lean
- Chemlib/Thermodynamics/ChemicalPotential.lean
- Chemlib/Thermodynamics/EquationOfStateClass.lean
- Chemlib/Thermodynamics/EquationOfStateInterface.lean
- Chemlib/Thermodynamics/GibbsHelmholtz.lean
- Chemlib/Thermodynamics/MaxwellRelations.lean
- Chemlib/Thermodynamics/OpenThermodynamics.lean
- Chemlib/Thermodynamics/PhaseClass.lean
- Chemlib/Thermodynamics/StoichiometryBridge.lean
- Chemlib/Thermodynamics/VanDerWaals.lean
- FormalChem/AnalyticalChemistry/AnalyticalSpectroscopySynthesis.lean
- FormalChem/AnalyticalChemistry/ConductometricTitration.lean
- FormalChem/AnalyticalChemistry/IonSelectiveElectrodeSelectivity.lean
- FormalChem/AnalyticalChemistry/IsotopePatternMassSpectrometry.lean
- FormalChem/AnalyticalChemistry/PolyproticSpeciationAndTitration.lean
- FormalChem/AnalyticalChemistry/PrincipalComponentCalibration.lean
- FormalChem/AnalyticalChemistry/RedoxIndicatorTransition.lean
- FormalChem/AnalyticalChemistry/SignalAveragingAndFiltering.lean
- FormalChem/AnalyticalChemistry/StandardAdditionAndInternalStandard.lean
- FormalChem/AnalyticalChemistry/VanDeemterDerivation.lean
- FormalChem/SpectroscopyAndPhotochemistry/CircularDichroism.lean
- FormalChem/SpectroscopyAndPhotochemistry/LaserGain.lean
- FormalChem/SpectroscopyAndPhotochemistry/MoessbauerEffect.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 2744cdb3be51204ff4f75c55949cd2f047e157f0
review_date: '2026-12-29'
scope: independent dual-blind semantic re-audit after the Lean v4.36.0 -> v4.37.1 and chemlib v0.33.1 -> v0.34.1 dependency
  migration at 7a218e6e
derived_status: fresh
supersedes: SA-M6-AnalyticalSpectroscopySynthesis-v3
auditors:
  claude_sonnet_5_5: verified_faithful
  minimax_m4: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  generating_model_family: openai
  independent_of_author: true
  review_commit: 2744cdb3be51204ff4f75c55949cd2f047e157f0
notes: Post-migration re-audit at 2744cdb3 of migration commit 7a218e6e (Lean v4.36.0 -> v4.37.1, chemlib v0.33.1 -> v0.34.1).
  Owns 0 of the 72 changed statement fingerprints.
audited_declarations_count: 5
audited_declarations:
- FormalChem.AnalyticalChemistry.AnalyticalSpectroscopySynthesis.endpoint_penalty
- FormalChem.AnalyticalChemistry.AnalyticalSpectroscopySynthesis.matched_nernst_increment
- FormalChem.AnalyticalChemistry.AnalyticalSpectroscopySynthesis.amplified_dichroism
- FormalChem.AnalyticalChemistry.AnalyticalSpectroscopySynthesis.broadened_half_height
- FormalChem.AnalyticalChemistry.AnalyticalSpectroscopySynthesis.separation_loss_bound
```

### `SA-M6-ChemicalEngineeringSynthesis-v4`

```yaml
record_id: SA-M6-ChemicalEngineeringSynthesis-v4
audit_kind: catalog_entry
entry_id: M6-ChemicalEngineeringSynthesis
module: FormalChem/ChemicalEngineering/ChemicalEngineeringSynthesis.lean
watched_files:
- Chemlib/AnalyticalChemistry/Units.lean
- Chemlib/Biochemistry/HaldaneRelationReversibleKinetics.lean
- Chemlib/Biochemistry/Units.lean
- Chemlib/Bridges/DimensionalLaws.lean
- Chemlib/Bridges/LinearTransportInterface.lean
- Chemlib/Bridges/StoichiometricSystemInterface.lean
- Chemlib/ChemicalEngineering/BubbleDewPoint.lean
- Chemlib/ChemicalEngineering/ConsecutiveReactions.lean
- Chemlib/ChemicalEngineering/ConversionSelectivity.lean
- Chemlib/ChemicalEngineering/DimensionalTransport.lean
- Chemlib/ChemicalEngineering/FickDiffusion.lean
- Chemlib/ChemicalEngineering/HagenPoiseuille.lean
- Chemlib/ChemicalEngineering/HeatExchangerLMTD.lean
- Chemlib/ChemicalEngineering/HenryLaw.lean
- Chemlib/ChemicalEngineering/Reactors.lean
- Chemlib/ChemicalEngineering/Transport.lean
- Chemlib/Composition/OpenNetworks.lean
- Chemlib/Composition/PetriNet.lean
- Chemlib/Composition/StoichiometricMonoid.lean
- Chemlib/ComputationalChemistry/Equivariance.lean
- Chemlib/Dynamics/BoxNeumannPoincare.lean
- Chemlib/Dynamics/Brusselator.lean
- Chemlib/Dynamics/DetailedBalance.lean
- Chemlib/Dynamics/Flow.lean
- Chemlib/Dynamics/FlowClass.lean
- Chemlib/Dynamics/LinearSystems.lean
- Chemlib/Dynamics/LogisticGrowth.lean
- Chemlib/Dynamics/NeumannPoincare.lean
- Chemlib/Dynamics/NeumannPoincareRD.lean
- Chemlib/Dynamics/ReactionDiffusionPDE.lean
- Chemlib/Dynamics/ScalarFlows.lean
- Chemlib/Dynamics/TuringInstability.lean
- Chemlib/Electrochemistry/ButlerVolmer.lean
- Chemlib/Electrochemistry/DimensionalElectrochemistry.lean
- Chemlib/Electrochemistry/ElectrochemicalPotential.lean
- Chemlib/Electrochemistry/InterfaceKinetics.lean
- Chemlib/Electrochemistry/LimitingCurrent.lean
- Chemlib/Electrochemistry/Marcus.lean
- Chemlib/Electrochemistry/NernstEquation.lean
- Chemlib/Electrochemistry/NernstPlanck.lean
- Chemlib/EnvironmentalAndGeochemistry/ContaminantTransport.lean
- Chemlib/EnvironmentalAndGeochemistry/DarcyFlow.lean
- Chemlib/EnvironmentalAndGeochemistry/Units.lean
- Chemlib/Foundations/ChemicalSystemClass.lean
- Chemlib/Foundations/ChemicalSystemModels.lean
- Chemlib/Foundations/DimensionalChemistry.lean
- Chemlib/Foundations/DirectedMatrixTree.lean
- Chemlib/Foundations/Farkas.lean
- Chemlib/Foundations/LinearTransportClass.lean
- Chemlib/Foundations/MatrixTree.lean
- Chemlib/Foundations/PerronFrobenius.lean
- Chemlib/Foundations/Premises.lean
- Chemlib/Foundations/QuantityBridge.lean
- Chemlib/Foundations/ReactionBalancing.lean
- Chemlib/Foundations/StoichiometricSystemClass.lean
- Chemlib/Foundations/Stoichiometry.lean
- Chemlib/Foundations/UnitSystems.lean
- Chemlib/Foundations/Units.lean
- Chemlib/Kinetics/ActivatedRateClass.lean
- Chemlib/Kinetics/ActivatedRateInterface.lean
- Chemlib/Kinetics/ActivationVolume.lean
- Chemlib/Kinetics/ArrheniusLaw.lean
- Chemlib/Kinetics/Autocatalysis.lean
- Chemlib/Kinetics/Autocatalysis/Units.lean
- Chemlib/Kinetics/CollisionTheory.lean
- Chemlib/Kinetics/DetailedBalance.lean
- Chemlib/Kinetics/DiffusionControlled.lean
- Chemlib/Kinetics/DimensionalKinetics.lean
- Chemlib/Kinetics/EquilibriumFromKinetics.lean
- Chemlib/Kinetics/FirstOrderRateLaws.lean
- Chemlib/Kinetics/LindemannFalloff.lean
- Chemlib/Kinetics/LindemannTransientBounds.lean
- Chemlib/Kinetics/MassAction.lean
- Chemlib/Kinetics/Network.lean
- Chemlib/Kinetics/ParallelReactions.lean
- Chemlib/Kinetics/RRKMRate.lean
- Chemlib/Kinetics/ReactionDiffusionMeasure.lean
- Chemlib/Kinetics/ReactionNetworkClass.lean
- Chemlib/Kinetics/RelaxationStability.lean
- Chemlib/Kinetics/ReversibleClass.lean
- Chemlib/Kinetics/ReversibleFirstOrder.lean
- Chemlib/Kinetics/ReversibleInterface.lean
- Chemlib/Kinetics/SensitivityControl.lean
- Chemlib/Kinetics/StoichiometryBridge.lean
- Chemlib/Kinetics/TransitionStateTheory.lean
- Chemlib/MaterialsAndSolidState/AvramiKinetics.lean
- Chemlib/MaterialsAndSolidState/BornLandeLattice.lean
- Chemlib/MaterialsAndSolidState/ClassicalNucleation.lean
- Chemlib/MaterialsAndSolidState/DebyeHeatCapacity.lean
- Chemlib/MaterialsAndSolidState/DulongPetit.lean
- Chemlib/MaterialsAndSolidState/DulongPetit/Basic.lean
- Chemlib/MaterialsAndSolidState/GruneisenExpansion.lean
- Chemlib/MaterialsAndSolidState/MadelungLattice.lean
- Chemlib/MaterialsAndSolidState/SolidStateDiffusion.lean
- Chemlib/MaterialsAndSolidState/SommerfeldGas.lean
- Chemlib/MaterialsAndSolidState/SommerfeldGas/Basic.lean
- Chemlib/MaterialsAndSolidState/SommerfeldGas/Units.lean
- Chemlib/MaterialsAndSolidState/Units.lean
- Chemlib/MaterialsAndSolidState/WulffConstruction.lean
- Chemlib/Meta/Attributes.lean
- Chemlib/Meta/Basic.lean
- Chemlib/Meta/CRNTactics.lean
- Chemlib/Meta/ChemTactics.lean
- Chemlib/Meta/DimEq.lean
- Chemlib/Meta/DomainSimpSets.lean
- Chemlib/Meta/MaxwellTactics.lean
- Chemlib/Meta/Positivity.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/Meta/StoichTactics.lean
- Chemlib/Meta/ThermoTactics.lean
- Chemlib/Meta/UnitConvertTactics.lean
- Chemlib/NuclearAndRadiochemistry/Units.lean
- Chemlib/PolymerAndSoftMatter/Units.lean
- Chemlib/QuantumChemistry/Operators/BoundedEvolution.lean
- Chemlib/QuantumChemistry/Operators/HamiltonianClass.lean
- Chemlib/QuantumChemistry/Operators/Rayleigh.lean
- Chemlib/QuantumChemistry/Operators/Symmetric.lean
- Chemlib/QuantumChemistry/Operators/Unbounded.lean
- Chemlib/QuantumChemistry/VariationalPrinciple.lean
- Chemlib/SpectroscopyAndPhotochemistry/DimensionalSpectroscopy.lean
- Chemlib/StatisticalMechanics/BoltzmannGibbs.lean
- Chemlib/StatisticalMechanics/CanonicalInterface.lean
- Chemlib/StatisticalMechanics/CanonicalSystem.lean
- Chemlib/StatisticalMechanics/DebyeModel.lean
- Chemlib/StatisticalMechanics/EinsteinSolid.lean
- Chemlib/StatisticalMechanics/Ensemble.lean
- Chemlib/StatisticalMechanics/Equipartition.lean
- Chemlib/StatisticalMechanics/FinsetEnsemble.lean
- Chemlib/StatisticalMechanics/HarmonicOscillatorEnsemble.lean
- Chemlib/StatisticalMechanics/IdealGasAndEnsembles.lean
- Chemlib/StatisticalMechanics/MicrocanonicalEnsemble.lean
- Chemlib/Structure/AutomorphismActions.lean
- Chemlib/Structure/BurnsideOrbits.lean
- Chemlib/Structure/ChemicalGraph.lean
- Chemlib/Structure/DegreeSequences.lean
- Chemlib/Structure/Molecular.lean
- Chemlib/Structure/MolecularGraph.lean
- Chemlib/Structure/PointGroupOperations.lean
- Chemlib/Structure/PointGroupRepresentation.lean
- Chemlib/Structure/StructureClass.lean
- Chemlib/Structure/TetrahedralChirality.lean
- Chemlib/SurfaceAndCatalysis/AdsorptionRelaxation.lean
- Chemlib/SurfaceAndCatalysis/ArrheniusLaw.lean
- Chemlib/SurfaceAndCatalysis/CatalyticCycle.lean
- Chemlib/SurfaceAndCatalysis/CompetitiveLangmuir.lean
- Chemlib/SurfaceAndCatalysis/EleyRideal.lean
- Chemlib/SurfaceAndCatalysis/EyringTST.lean
- Chemlib/SurfaceAndCatalysis/FowlerGuggenheim.lean
- Chemlib/SurfaceAndCatalysis/IsothermClass.lean
- Chemlib/SurfaceAndCatalysis/IsothermInterface.lean
- Chemlib/SurfaceAndCatalysis/LangmuirHinshelwood.lean
- Chemlib/SurfaceAndCatalysis/LangmuirIsotherm.lean
- Chemlib/SurfaceAndCatalysis/MarsVanKrevelen.lean
- Chemlib/SurfaceAndCatalysis/MetalDispersion.lean
- Chemlib/SurfaceAndCatalysis/Occupancy.lean
- Chemlib/SurfaceAndCatalysis/Simplex.lean
- Chemlib/SurfaceAndCatalysis/SiteBlocking.lean
- Chemlib/SurfaceAndCatalysis/SurfaceDiffusion.lean
- Chemlib/SurfaceAndCatalysis/TemkinIsotherm.lean
- Chemlib/SurfaceAndCatalysis/ThermalDesorption.lean
- Chemlib/SurfaceAndCatalysis/ThermalDesorption/Units.lean
- Chemlib/SurfaceAndCatalysis/UnicyclicCatalyticCycle.lean
- Chemlib/SurfaceAndCatalysis/Units.lean
- Chemlib/Thermodynamics/ActivityCoefficients.lean
- Chemlib/Thermodynamics/CaratheodoryIntegrability.lean
- Chemlib/Thermodynamics/CaratheodoryIntegrability/Basic.lean
- Chemlib/Thermodynamics/ChemicalEquilibrium.lean
- Chemlib/Thermodynamics/ChemicalEquilibrium/Basic.lean
- Chemlib/Thermodynamics/ChemicalPotential.lean
- Chemlib/Thermodynamics/ClapeyronEquation.lean
- Chemlib/Thermodynamics/ClausiusInequality.lean
- Chemlib/Thermodynamics/DeDonderAffinity.lean
- Chemlib/Thermodynamics/EntropyProduction.lean
- Chemlib/Thermodynamics/EquationOfStateClass.lean
- Chemlib/Thermodynamics/EquationOfStateInterface.lean
- Chemlib/Thermodynamics/ExcessGibbsPhaseEq.lean
- Chemlib/Thermodynamics/FirstLawCycle.lean
- Chemlib/Thermodynamics/FluidPhases.lean
- Chemlib/Thermodynamics/GibbsConvexHull.lean
- Chemlib/Thermodynamics/GibbsDuhem.lean
- Chemlib/Thermodynamics/GibbsHelmholtz.lean
- Chemlib/Thermodynamics/GibbsPhaseRule.lean
- Chemlib/Thermodynamics/HeatCapacityRelations.lean
- Chemlib/Thermodynamics/IdealSolutionMixing.lean
- Chemlib/Thermodynamics/LeChatelierBraun.lean
- Chemlib/Thermodynamics/LegendreStability.lean
- Chemlib/Thermodynamics/LeverRule.lean
- Chemlib/Thermodynamics/LiebYngvason.lean
- Chemlib/Thermodynamics/MaxwellRelations.lean
- Chemlib/Thermodynamics/NonidealOpenThermodynamics.lean
- Chemlib/Thermodynamics/NonidealSolution.lean
- Chemlib/Thermodynamics/OpenThermodynamics.lean
- Chemlib/Thermodynamics/PhaseClass.lean
- Chemlib/Thermodynamics/PhaseCoexistence.lean
- Chemlib/Thermodynamics/SolutionMixtures.lean
- Chemlib/Thermodynamics/StoichiometryBridge.lean
- Chemlib/Thermodynamics/Thermochemistry.lean
- Chemlib/Thermodynamics/ThermodynamicManifold.lean
- Chemlib/Thermodynamics/ThirdLawNernst.lean
- Chemlib/Thermodynamics/Units.lean
- Chemlib/Thermodynamics/VanDerWaals.lean
- Chemlib/Thermodynamics/VanDerWaalsCounterexample.lean
- Chemlib/Thermodynamics/VanTHoffEquation.lean
- FormalChem/ChemicalEngineering/AdiabaticReactor.lean
- FormalChem/ChemicalEngineering/ChemicalEngineeringSynthesis.lean
- FormalChem/ChemicalEngineering/ErgunPackedBed.lean
- FormalChem/ChemicalEngineering/McCabeThiele.lean
- FormalChem/ChemicalEngineering/MembraneSeparation.lean
- FormalChem/ChemicalEngineering/PinchAnalysis.lean
- FormalChem/ChemicalEngineering/ReactionEnthalpy.lean
- FormalChem/ChemicalEngineering/Separations.lean
- FormalChem/ChemicalEngineering/UnderwoodReflux.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 2744cdb3be51204ff4f75c55949cd2f047e157f0
review_date: '2026-12-29'
scope: independent dual-blind semantic re-audit after the Lean v4.36.0 -> v4.37.1 and chemlib v0.33.1 -> v0.34.1 dependency
  migration at 7a218e6e
derived_status: fresh
supersedes: SA-M6-ChemicalEngineeringSynthesis-v3
auditors:
  claude_sonnet_5_5: verified_faithful
  minimax_m4: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  generating_model_family: openai
  independent_of_author: true
  review_commit: 2744cdb3be51204ff4f75c55949cd2f047e157f0
notes: 'Post-migration re-audit at 2744cdb3 of migration commit 7a218e6e (Lean v4.36.0 -> v4.37.1, chemlib v0.33.1 -> v0.34.1).
  Owns 0 of the 72 changed statement fingerprints. Changed local file(s): FormalChem/ChemicalEngineering/AdiabaticReactor.lean.'
audited_declarations_count: 6
audited_declarations:
- FormalChem.ChemicalEngineering.ChemicalEngineeringSynthesis.inlet_heat_bound
- FormalChem.ChemicalEngineering.ChemicalEngineeringSynthesis.plug_flow_time
- FormalChem.ChemicalEngineering.ChemicalEngineeringSynthesis.utility_drop_excess
- FormalChem.ChemicalEngineering.ChemicalEngineeringSynthesis.bed_flow_penalty
- FormalChem.ChemicalEngineering.ChemicalEngineeringSynthesis.equivalent_stages_increase
- FormalChem.ChemicalEngineering.ChemicalEngineeringSynthesis.finite_column_bound
```

### `SA-M6-ComplexSylvesterSchur-v3`

```yaml
record_id: SA-M6-ComplexSylvesterSchur-v3
audit_kind: catalog_entry
entry_id: M6-ComplexSylvesterSchur
module: FormalChem/Foundations/ComplexSylvesterSchur.lean
watched_files:
- Chemlib/Foundations/CourantFischer.lean
- FormalChem/Foundations/ComplexSylvesterSchur.lean
- FormalChem/Foundations/WeylInequalities.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 2744cdb3be51204ff4f75c55949cd2f047e157f0
review_date: '2026-12-29'
scope: independent dual-blind semantic re-audit after the Lean v4.36.0 -> v4.37.1 and chemlib v0.33.1 -> v0.34.1 dependency
  migration at 7a218e6e
derived_status: fresh
supersedes: SA-M6-ComplexSylvesterSchur-v2
auditors:
  claude_sonnet_5_5: verified_faithful
  minimax_m4: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  generating_model_family: openai
  independent_of_author: true
  review_commit: 2744cdb3be51204ff4f75c55949cd2f047e157f0
notes: 'Post-migration re-audit at 2744cdb3 of migration commit 7a218e6e (Lean v4.36.0 -> v4.37.1, chemlib v0.33.1 -> v0.34.1).
  Owns 0 of the 72 changed statement fingerprints. Changed local file(s): FormalChem/Foundations/WeylInequalities.lean.'
audited_declarations_count: 12
audited_declarations:
- FormalChem.Foundations.ComplexSylvesterSchur.hermitianForm_eq_dotProduct
- FormalChem.Foundations.ComplexSylvesterSchur.hermitianForm_congruence
- FormalChem.Foundations.ComplexSylvesterSchur.ordered_sign_congruence
- FormalChem.Foundations.ComplexSylvesterSchur.inertia_congruence
- FormalChem.Foundations.ComplexSylvesterSchur.ker_subset_of_range
- FormalChem.Foundations.ComplexSylvesterSchur.schur_independent
- FormalChem.Foundations.ComplexSylvesterSchur.block_congruence
- FormalChem.Foundations.ComplexSylvesterSchur.block_det
- FormalChem.Foundations.ComplexSylvesterSchur.block_posSemidef_iff
- FormalChem.Foundations.ComplexSylvesterSchur.principalMinor_nonneg
- FormalChem.Foundations.ComplexSylvesterSchur.principalMinor_mono
- FormalChem.Foundations.ComplexSylvesterSchur.schur_principalMinor_bounds
```

### `SA-M6-ComputationalElectronicSynthesis-v4`

```yaml
record_id: SA-M6-ComputationalElectronicSynthesis-v4
audit_kind: catalog_entry
entry_id: M6-ComputationalElectronicSynthesis
module: FormalChem/ComputationalChemistry/ComputationalElectronicSynthesis.lean
watched_files:
- Chemlib/ComputationalChemistry/Equivariance.lean
- Chemlib/Dynamics/FlowClass.lean
- Chemlib/Foundations/DimensionalChemistry.lean
- Chemlib/Foundations/JensenConvexity.lean
- Chemlib/Foundations/LinearTransportClass.lean
- Chemlib/Foundations/Premises.lean
- Chemlib/Foundations/QuantityBridge.lean
- Chemlib/Foundations/UnitSystems.lean
- Chemlib/Foundations/Units.lean
- Chemlib/Meta/Attributes.lean
- Chemlib/Meta/Basic.lean
- Chemlib/Meta/DimEq.lean
- Chemlib/Meta/DomainSimpSets.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/Meta/ThermoTactics.lean
- Chemlib/QuantumChemistry/DeterminantExpansion.lean
- Chemlib/QuantumChemistry/GaussianIntegrals.lean
- Chemlib/QuantumChemistry/HydrogenSpectrum.lean
- Chemlib/QuantumChemistry/LaguerrePoly.lean
- Chemlib/QuantumChemistry/MolecularPointGroupL2.lean
- Chemlib/QuantumChemistry/MolecularSymmetryAction.lean
- Chemlib/QuantumChemistry/Operators/BoundedEvolution.lean
- Chemlib/QuantumChemistry/Operators/CoulombSelfAdjointL2.lean
- Chemlib/QuantumChemistry/Operators/FreeLaplacianL2.lean
- Chemlib/QuantumChemistry/Operators/HamiltonianClass.lean
- Chemlib/QuantumChemistry/Operators/HamiltonianModels.lean
- Chemlib/QuantumChemistry/Operators/KatoRellich.lean
- Chemlib/QuantumChemistry/Operators/Rayleigh.lean
- Chemlib/QuantumChemistry/Operators/SelfAdjoint.lean
- Chemlib/QuantumChemistry/Operators/SpectralBridge.lean
- Chemlib/QuantumChemistry/Operators/Symmetric.lean
- Chemlib/QuantumChemistry/Operators/Unbounded.lean
- Chemlib/QuantumChemistry/Operators/Uncertainty.lean
- Chemlib/QuantumChemistry/SlaterDeterminant.lean
- Chemlib/QuantumChemistry/SpinHalf.lean
- Chemlib/QuantumChemistry/VariationalPrinciple.lean
- Chemlib/StatisticalMechanics/BoltzmannGibbs.lean
- Chemlib/StatisticalMechanics/CanonicalInterface.lean
- Chemlib/Structure/MolecularGraph.lean
- Chemlib/Structure/StructureClass.lean
- FormalChem/ComputationalChemistry/AlchemicalFreeEnergy.lean
- FormalChem/ComputationalChemistry/BasisSetSuperpositionError.lean
- FormalChem/ComputationalChemistry/ComputationalElectronicSynthesis.lean
- FormalChem/ComputationalChemistry/GaussianIntegrals.lean
- FormalChem/ComputationalChemistry/GeometryOptimization.lean
- FormalChem/ComputationalChemistry/HartreeFockSCF.lean
- FormalChem/ComputationalChemistry/KernelMachineLearningPotentials.lean
- FormalChem/ComputationalChemistry/KohnShamDensityFunctional.lean
- FormalChem/ComputationalChemistry/MolecularDynamics.lean
- FormalChem/ComputationalChemistry/MolecularMechanicsForceField.lean
- FormalChem/ComputationalChemistry/MollerPlessetPerturbation.lean
- FormalChem/ComputationalChemistry/NormalModesThermochemistry.lean
- FormalChem/ComputationalChemistry/PeriodicBoundaryEwald.lean
- FormalChem/ComputationalChemistry/PopulationAnalysis.lean
- FormalChem/ComputationalChemistry/TensorNetworkDMRG.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 2744cdb3be51204ff4f75c55949cd2f047e157f0
review_date: '2026-12-29'
scope: independent dual-blind semantic re-audit after the Lean v4.36.0 -> v4.37.1 and chemlib v0.33.1 -> v0.34.1 dependency
  migration at 7a218e6e
derived_status: fresh
supersedes: SA-M6-ComputationalElectronicSynthesis-v3
auditors:
  claude_sonnet_5_5: verified_faithful
  minimax_m4: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  generating_model_family: openai
  independent_of_author: true
  review_commit: 2744cdb3be51204ff4f75c55949cd2f047e157f0
notes: 'Post-migration re-audit at 2744cdb3 of migration commit 7a218e6e (Lean v4.36.0 -> v4.37.1, chemlib v0.33.1 -> v0.34.1).
  Owns 0 of the 72 changed statement fingerprints. Changed local file(s): FormalChem/ComputationalChemistry/GeometryOptimization.lean,
  FormalChem/ComputationalChemistry/MolecularDynamics.lean, FormalChem/ComputationalChemistry/NormalModesThermochemistry.lean,
  FormalChem/ComputationalChemistry/PeriodicBoundaryEwald.lean, FormalChem/ComputationalChemistry/TensorNetworkDMRG.lean.'
audited_declarations_count: 7
audited_declarations:
- FormalChem.ComputationalChemistry.ComputationalElectronicSynthesis.closed_shell_zero_mode
- FormalChem.ComputationalChemistry.ComputationalElectronicSynthesis.frozen_removal_error
- FormalChem.ComputationalChemistry.ComputationalElectronicSynthesis.correlation_overcomes_basis_shift
- FormalChem.ComputationalChemistry.ComputationalElectronicSynthesis.rigid_pair_factor
- FormalChem.ComputationalChemistry.ComputationalElectronicSynthesis.minimum_iff_summable_modes
- FormalChem.ComputationalChemistry.ComputationalElectronicSynthesis.bond_drift
- FormalChem.ComputationalChemistry.ComputationalElectronicSynthesis.reweighted_truncation
```

### `SA-M6-CrystallographyD-v3`

```yaml
record_id: SA-M6-CrystallographyD-v3
audit_kind: catalog_entry
entry_id: M6-CrystallographyD
module: FormalChem/MaterialsAndSolidState/CrystallographyD.lean
watched_files:
- FormalChem/MaterialsAndSolidState/Crystallography.lean
- FormalChem/MaterialsAndSolidState/CrystallographyD.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 2744cdb3be51204ff4f75c55949cd2f047e157f0
review_date: '2026-12-29'
scope: independent dual-blind semantic re-audit after the Lean v4.36.0 -> v4.37.1 and chemlib v0.33.1 -> v0.34.1 dependency
  migration at 7a218e6e
derived_status: fresh
supersedes: SA-M6-CrystallographyD-v2
auditors:
  claude_sonnet_5_5: verified_with_caveats
  minimax_m4: verified_with_caveats
verdict: verified_with_caveats
caveats:
- 'The disk-packing validity of a2PackingDensity is not stated as a theorem: the module proves IsLeast a2Lengths 1 (a2_nearest_neighbor,
  CrystallographyD.lean:225), which implies every nonzero lattice displacement has length at least 1 and hence that disks
  of radius (sInf a2Lengths)/2 = 1/2 centred at lattice points have disjoint interiors, but pairwise non-overlap is never
  packaged as a declaration, so the identification of a2PackingDensity_eq (:250) with an ''exact area fraction of the triangular
  disk packing'' rests on the reader combining a2_nearest_neighbor with the definition at :247.'
provenance:
  generating_model_family: openai
  independent_of_author: true
  review_commit: 2744cdb3be51204ff4f75c55949cd2f047e157f0
notes: Post-migration re-audit at 2744cdb3 of migration commit 7a218e6e (Lean v4.36.0 -> v4.37.1, chemlib v0.33.1 -> v0.34.1).
  Owns 0 of the 72 changed statement fingerprints.
audited_declarations_count: 23
audited_declarations:
- FormalChem.MaterialsAndSolidState.CrystallographyD.reciprocalD_biorthogonal
- FormalChem.MaterialsAndSolidState.CrystallographyD.det_reciprocalD
- FormalChem.MaterialsAndSolidState.CrystallographyD.volume_productD
- FormalChem.MaterialsAndSolidState.CrystallographyD.dSpacingD_pos
- FormalChem.MaterialsAndSolidState.CrystallographyD.laue_phaseD
- FormalChem.MaterialsAndSolidState.CrystallographyD.dSpacingD_neg
- FormalChem.MaterialsAndSolidState.CrystallographyD.dSpacingD_scale
- FormalChem.MaterialsAndSolidState.CrystallographyD.reciprocalD_three
- FormalChem.MaterialsAndSolidState.CrystallographyD.cellVolumeD_three
- FormalChem.MaterialsAndSolidState.CrystallographyD.recipVecD_three
- FormalChem.MaterialsAndSolidState.CrystallographyD.dSpacingD_three
- FormalChem.MaterialsAndSolidState.CrystallographyD.packingFractionD_pos
- FormalChem.MaterialsAndSolidState.CrystallographyD.packingFractionD_scale
- FormalChem.MaterialsAndSolidState.CrystallographyD.cellVolumeD_a2Lattice
- FormalChem.MaterialsAndSolidState.CrystallographyD.a2Lattice_det_ne_zero
- FormalChem.MaterialsAndSolidState.CrystallographyD.reciprocalD_a2Lattice
- FormalChem.MaterialsAndSolidState.CrystallographyD.dSpacingD_a2Lattice_10
- FormalChem.MaterialsAndSolidState.CrystallographyD.a2_laue_phase
- FormalChem.MaterialsAndSolidState.CrystallographyD.a2Vec_norm_sq
- FormalChem.MaterialsAndSolidState.CrystallographyD.a2_nearest_neighbor
- FormalChem.MaterialsAndSolidState.CrystallographyD.a2_nearest_neighbor_spacing
- FormalChem.MaterialsAndSolidState.CrystallographyD.a2PackingDensity_eq_packingFractionD
- FormalChem.MaterialsAndSolidState.CrystallographyD.a2PackingDensity_eq
```

### `SA-M6-EnvironmentalProcessSynthesis-v4`

```yaml
record_id: SA-M6-EnvironmentalProcessSynthesis-v4
audit_kind: catalog_entry
entry_id: M6-EnvironmentalProcessSynthesis
module: FormalChem/EnvironmentalAndGeochemistry/EnvironmentalProcessSynthesis.lean
watched_files:
- Chemlib/AnalyticalChemistry/Units.lean
- Chemlib/Biochemistry/HaldaneRelationReversibleKinetics.lean
- Chemlib/Biochemistry/Units.lean
- Chemlib/Bridges/DimensionalLaws.lean
- Chemlib/Bridges/LinearTransportInterface.lean
- Chemlib/Bridges/StoichiometricSystemInterface.lean
- Chemlib/ChemicalEngineering/ConsecutiveReactions.lean
- Chemlib/ChemicalEngineering/ConversionSelectivity.lean
- Chemlib/ChemicalEngineering/DimensionalTransport.lean
- Chemlib/ChemicalEngineering/FickDiffusion.lean
- Chemlib/ChemicalEngineering/HagenPoiseuille.lean
- Chemlib/ChemicalEngineering/HeatExchangerLMTD.lean
- Chemlib/ChemicalEngineering/HenryLaw.lean
- Chemlib/ChemicalEngineering/Transport.lean
- Chemlib/Composition/OpenNetworks.lean
- Chemlib/Composition/PetriNet.lean
- Chemlib/Composition/StoichiometricMonoid.lean
- Chemlib/ComputationalChemistry/Equivariance.lean
- Chemlib/Dynamics/BoxNeumannPoincare.lean
- Chemlib/Dynamics/Brusselator.lean
- Chemlib/Dynamics/DetailedBalance.lean
- Chemlib/Dynamics/Flow.lean
- Chemlib/Dynamics/FlowClass.lean
- Chemlib/Dynamics/LinearSystems.lean
- Chemlib/Dynamics/LogisticGrowth.lean
- Chemlib/Dynamics/NeumannPoincare.lean
- Chemlib/Dynamics/NeumannPoincareRD.lean
- Chemlib/Dynamics/ReactionDiffusionPDE.lean
- Chemlib/Dynamics/ScalarFlows.lean
- Chemlib/Dynamics/TuringInstability.lean
- Chemlib/Electrochemistry/ButlerVolmer.lean
- Chemlib/Electrochemistry/DimensionalElectrochemistry.lean
- Chemlib/Electrochemistry/ElectrochemicalPotential.lean
- Chemlib/Electrochemistry/InterfaceKinetics.lean
- Chemlib/Electrochemistry/LimitingCurrent.lean
- Chemlib/Electrochemistry/Marcus.lean
- Chemlib/Electrochemistry/NernstEquation.lean
- Chemlib/Electrochemistry/NernstPlanck.lean
- Chemlib/Electrochemistry/NernstQuantityBridge.lean
- Chemlib/EnvironmentalAndGeochemistry/ContaminantTransport.lean
- Chemlib/EnvironmentalAndGeochemistry/DarcyFlow.lean
- Chemlib/EnvironmentalAndGeochemistry/Units.lean
- Chemlib/Foundations/ChemicalSystemClass.lean
- Chemlib/Foundations/ChemicalSystemModels.lean
- Chemlib/Foundations/DimensionalChemistry.lean
- Chemlib/Foundations/DirectedMatrixTree.lean
- Chemlib/Foundations/Farkas.lean
- Chemlib/Foundations/LinearTransportClass.lean
- Chemlib/Foundations/MatrixTree.lean
- Chemlib/Foundations/PerronFrobenius.lean
- Chemlib/Foundations/Premises.lean
- Chemlib/Foundations/QuantityBridge.lean
- Chemlib/Foundations/ReactionBalancing.lean
- Chemlib/Foundations/StoichiometricSystemClass.lean
- Chemlib/Foundations/Stoichiometry.lean
- Chemlib/Foundations/UnitSystems.lean
- Chemlib/Foundations/Units.lean
- Chemlib/Kinetics/ActivatedRateClass.lean
- Chemlib/Kinetics/ActivatedRateInterface.lean
- Chemlib/Kinetics/ActivationVolume.lean
- Chemlib/Kinetics/ArrheniusLaw.lean
- Chemlib/Kinetics/Autocatalysis.lean
- Chemlib/Kinetics/Autocatalysis/Units.lean
- Chemlib/Kinetics/CollisionTheory.lean
- Chemlib/Kinetics/DetailedBalance.lean
- Chemlib/Kinetics/DiffusionControlled.lean
- Chemlib/Kinetics/DimensionalKinetics.lean
- Chemlib/Kinetics/EquilibriumFromKinetics.lean
- Chemlib/Kinetics/FirstOrderRateLaws.lean
- Chemlib/Kinetics/LindemannFalloff.lean
- Chemlib/Kinetics/LindemannTransientBounds.lean
- Chemlib/Kinetics/MassAction.lean
- Chemlib/Kinetics/Network.lean
- Chemlib/Kinetics/ParallelReactions.lean
- Chemlib/Kinetics/RRKMRate.lean
- Chemlib/Kinetics/ReactionDiffusionMeasure.lean
- Chemlib/Kinetics/ReactionNetworkClass.lean
- Chemlib/Kinetics/RelaxationStability.lean
- Chemlib/Kinetics/ReversibleClass.lean
- Chemlib/Kinetics/ReversibleFirstOrder.lean
- Chemlib/Kinetics/ReversibleInterface.lean
- Chemlib/Kinetics/SensitivityControl.lean
- Chemlib/Kinetics/StoichiometryBridge.lean
- Chemlib/Kinetics/TransitionStateTheory.lean
- Chemlib/MaterialsAndSolidState/AvramiKinetics.lean
- Chemlib/MaterialsAndSolidState/BornLandeLattice.lean
- Chemlib/MaterialsAndSolidState/ClassicalNucleation.lean
- Chemlib/MaterialsAndSolidState/DebyeHeatCapacity.lean
- Chemlib/MaterialsAndSolidState/DulongPetit.lean
- Chemlib/MaterialsAndSolidState/DulongPetit/Basic.lean
- Chemlib/MaterialsAndSolidState/GruneisenExpansion.lean
- Chemlib/MaterialsAndSolidState/MadelungLattice.lean
- Chemlib/MaterialsAndSolidState/SolidStateDiffusion.lean
- Chemlib/MaterialsAndSolidState/SommerfeldGas.lean
- Chemlib/MaterialsAndSolidState/SommerfeldGas/Basic.lean
- Chemlib/MaterialsAndSolidState/SommerfeldGas/Units.lean
- Chemlib/MaterialsAndSolidState/Units.lean
- Chemlib/MaterialsAndSolidState/WulffConstruction.lean
- Chemlib/Meta/Attributes.lean
- Chemlib/Meta/Basic.lean
- Chemlib/Meta/CRNTactics.lean
- Chemlib/Meta/ChemTactics.lean
- Chemlib/Meta/DimEq.lean
- Chemlib/Meta/DomainSimpSets.lean
- Chemlib/Meta/MaxwellTactics.lean
- Chemlib/Meta/Positivity.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/Meta/StoichTactics.lean
- Chemlib/Meta/ThermoTactics.lean
- Chemlib/Meta/UnitConvertTactics.lean
- Chemlib/NuclearAndRadiochemistry/Units.lean
- Chemlib/PolymerAndSoftMatter/Units.lean
- Chemlib/PolymerAndSoftMatter/WettingCapillarity.lean
- Chemlib/QuantumChemistry/Operators/BoundedEvolution.lean
- Chemlib/QuantumChemistry/Operators/HamiltonianClass.lean
- Chemlib/QuantumChemistry/Operators/Rayleigh.lean
- Chemlib/QuantumChemistry/Operators/Symmetric.lean
- Chemlib/QuantumChemistry/Operators/Unbounded.lean
- Chemlib/QuantumChemistry/VariationalPrinciple.lean
- Chemlib/SpectroscopyAndPhotochemistry/DimensionalSpectroscopy.lean
- Chemlib/StatisticalMechanics/BoltzmannGibbs.lean
- Chemlib/StatisticalMechanics/CanonicalInterface.lean
- Chemlib/StatisticalMechanics/CanonicalSystem.lean
- Chemlib/StatisticalMechanics/DebyeModel.lean
- Chemlib/StatisticalMechanics/EinsteinSolid.lean
- Chemlib/StatisticalMechanics/Ensemble.lean
- Chemlib/StatisticalMechanics/Equipartition.lean
- Chemlib/StatisticalMechanics/FinsetEnsemble.lean
- Chemlib/StatisticalMechanics/HarmonicOscillatorEnsemble.lean
- Chemlib/StatisticalMechanics/IdealGasAndEnsembles.lean
- Chemlib/StatisticalMechanics/MicrocanonicalEnsemble.lean
- Chemlib/Structure/AutomorphismActions.lean
- Chemlib/Structure/BurnsideOrbits.lean
- Chemlib/Structure/ChemicalGraph.lean
- Chemlib/Structure/DegreeSequences.lean
- Chemlib/Structure/Molecular.lean
- Chemlib/Structure/MolecularGraph.lean
- Chemlib/Structure/PointGroupOperations.lean
- Chemlib/Structure/PointGroupRepresentation.lean
- Chemlib/Structure/StructureClass.lean
- Chemlib/Structure/TetrahedralChirality.lean
- Chemlib/SurfaceAndCatalysis/AdsorptionRelaxation.lean
- Chemlib/SurfaceAndCatalysis/ArrheniusLaw.lean
- Chemlib/SurfaceAndCatalysis/CatalyticCycle.lean
- Chemlib/SurfaceAndCatalysis/CompetitiveLangmuir.lean
- Chemlib/SurfaceAndCatalysis/EleyRideal.lean
- Chemlib/SurfaceAndCatalysis/EyringTST.lean
- Chemlib/SurfaceAndCatalysis/FowlerGuggenheim.lean
- Chemlib/SurfaceAndCatalysis/IsothermClass.lean
- Chemlib/SurfaceAndCatalysis/IsothermInterface.lean
- Chemlib/SurfaceAndCatalysis/LangmuirHinshelwood.lean
- Chemlib/SurfaceAndCatalysis/LangmuirIsotherm.lean
- Chemlib/SurfaceAndCatalysis/MarsVanKrevelen.lean
- Chemlib/SurfaceAndCatalysis/MetalDispersion.lean
- Chemlib/SurfaceAndCatalysis/Occupancy.lean
- Chemlib/SurfaceAndCatalysis/Simplex.lean
- Chemlib/SurfaceAndCatalysis/SiteBlocking.lean
- Chemlib/SurfaceAndCatalysis/SurfaceDiffusion.lean
- Chemlib/SurfaceAndCatalysis/TemkinIsotherm.lean
- Chemlib/SurfaceAndCatalysis/ThermalDesorption.lean
- Chemlib/SurfaceAndCatalysis/ThermalDesorption/Units.lean
- Chemlib/SurfaceAndCatalysis/UnicyclicCatalyticCycle.lean
- Chemlib/SurfaceAndCatalysis/Units.lean
- Chemlib/Thermodynamics/ActivityCoefficients.lean
- Chemlib/Thermodynamics/CaratheodoryIntegrability.lean
- Chemlib/Thermodynamics/CaratheodoryIntegrability/Basic.lean
- Chemlib/Thermodynamics/ChemicalEquilibrium.lean
- Chemlib/Thermodynamics/ChemicalEquilibrium/Basic.lean
- Chemlib/Thermodynamics/ChemicalPotential.lean
- Chemlib/Thermodynamics/ClapeyronEquation.lean
- Chemlib/Thermodynamics/ClausiusInequality.lean
- Chemlib/Thermodynamics/DeDonderAffinity.lean
- Chemlib/Thermodynamics/EntropyProduction.lean
- Chemlib/Thermodynamics/EquationOfStateClass.lean
- Chemlib/Thermodynamics/EquationOfStateInterface.lean
- Chemlib/Thermodynamics/ExcessGibbsPhaseEq.lean
- Chemlib/Thermodynamics/FirstLawCycle.lean
- Chemlib/Thermodynamics/FluidPhases.lean
- Chemlib/Thermodynamics/GibbsConvexHull.lean
- Chemlib/Thermodynamics/GibbsDuhem.lean
- Chemlib/Thermodynamics/GibbsHelmholtz.lean
- Chemlib/Thermodynamics/GibbsPhaseRule.lean
- Chemlib/Thermodynamics/HeatCapacityRelations.lean
- Chemlib/Thermodynamics/IdealSolutionMixing.lean
- Chemlib/Thermodynamics/LeChatelierBraun.lean
- Chemlib/Thermodynamics/LegendreStability.lean
- Chemlib/Thermodynamics/LeverRule.lean
- Chemlib/Thermodynamics/LiebYngvason.lean
- Chemlib/Thermodynamics/MaxwellRelations.lean
- Chemlib/Thermodynamics/NonidealOpenThermodynamics.lean
- Chemlib/Thermodynamics/NonidealSolution.lean
- Chemlib/Thermodynamics/OpenThermodynamics.lean
- Chemlib/Thermodynamics/PhaseClass.lean
- Chemlib/Thermodynamics/PhaseCoexistence.lean
- Chemlib/Thermodynamics/SolutionMixtures.lean
- Chemlib/Thermodynamics/StoichiometryBridge.lean
- Chemlib/Thermodynamics/Thermochemistry.lean
- Chemlib/Thermodynamics/ThermodynamicManifold.lean
- Chemlib/Thermodynamics/ThirdLawNernst.lean
- Chemlib/Thermodynamics/Units.lean
- Chemlib/Thermodynamics/VanDerWaals.lean
- Chemlib/Thermodynamics/VanDerWaalsCounterexample.lean
- Chemlib/Thermodynamics/VanTHoffEquation.lean
- FormalChem/ChemicalEngineering/DryingKinetics.lean
- FormalChem/ChemicalEngineering/ErgunPackedBed.lean
- FormalChem/ChemicalEngineering/FilmTheory.lean
- FormalChem/ChemicalEngineering/MembraneSeparation.lean
- FormalChem/ChemicalEngineering/PinchAnalysis.lean
- FormalChem/Electrochemistry/DonnanEquilibrium.lean
- FormalChem/EnvironmentalAndGeochemistry/AquaticAndPourbaix.lean
- FormalChem/EnvironmentalAndGeochemistry/AtmosphericAndBoxModels.lean
- FormalChem/EnvironmentalAndGeochemistry/EnvironmentalProcessSynthesis.lean
- FormalChem/EnvironmentalAndGeochemistry/GasParticlePartitioning.lean
- FormalChem/EnvironmentalAndGeochemistry/GeothermalConduction.lean
- FormalChem/EnvironmentalAndGeochemistry/KohlerActivation.lean
- FormalChem/EnvironmentalAndGeochemistry/LiebigMinimum.lean
- FormalChem/EnvironmentalAndGeochemistry/StreeterPhelps.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 2744cdb3be51204ff4f75c55949cd2f047e157f0
review_date: '2026-12-29'
scope: independent dual-blind semantic re-audit after the Lean v4.36.0 -> v4.37.1 and chemlib v0.33.1 -> v0.34.1 dependency
  migration at 7a218e6e
derived_status: fresh
supersedes: SA-M6-EnvironmentalProcessSynthesis-v3
auditors:
  claude_sonnet_5_5: verified_faithful
  minimax_m4: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  generating_model_family: openai
  independent_of_author: true
  review_commit: 2744cdb3be51204ff4f75c55949cd2f047e157f0
notes: Post-migration re-audit at 2744cdb3 of migration commit 7a218e6e (Lean v4.36.0 -> v4.37.1, chemlib v0.33.1 -> v0.34.1).
  Owns 0 of the 72 changed statement fingerprints.
audited_declarations_count: 6
audited_declarations:
- FormalChem.EnvironmentalAndGeochemistry.EnvironmentalProcessSynthesis.absorption_increases
- FormalChem.EnvironmentalAndGeochemistry.EnvironmentalProcessSynthesis.aerosol_threshold
- FormalChem.EnvironmentalAndGeochemistry.EnvironmentalProcessSynthesis.enrichment_deepens_sag
- FormalChem.EnvironmentalAndGeochemistry.EnvironmentalProcessSynthesis.drying_pressure_tradeoff
- FormalChem.EnvironmentalAndGeochemistry.EnvironmentalProcessSynthesis.supplementary_heat
- FormalChem.EnvironmentalAndGeochemistry.EnvironmentalProcessSynthesis.donnan_selectivity
```

### `SA-M6-GershgorinCertificates-v3`

```yaml
record_id: SA-M6-GershgorinCertificates-v3
audit_kind: catalog_entry
entry_id: M6-GershgorinCertificates
module: FormalChem/Foundations/GershgorinCertificates.lean
watched_files:
- FormalChem/Foundations/Gershgorin.lean
- FormalChem/Foundations/GershgorinCertificates.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 2744cdb3be51204ff4f75c55949cd2f047e157f0
review_date: '2026-12-29'
scope: independent dual-blind semantic re-audit after the Lean v4.36.0 -> v4.37.1 and chemlib v0.33.1 -> v0.34.1 dependency
  migration at 7a218e6e
derived_status: fresh
supersedes: SA-M6-GershgorinCertificates-v2
auditors:
  claude_sonnet_5_5: verified_faithful
  minimax_m4: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  generating_model_family: openai
  independent_of_author: true
  review_commit: 2744cdb3be51204ff4f75c55949cd2f047e157f0
notes: 'Post-migration re-audit at 2744cdb3 of migration commit 7a218e6e (Lean v4.36.0 -> v4.37.1, chemlib v0.33.1 -> v0.34.1).
  Owns 0 of the 72 changed statement fingerprints. Changed local file(s): FormalChem/Foundations/Gershgorin.lean, FormalChem/Foundations/GershgorinCertificates.lean.
  Module(s) touched by the migration commit with proof-only edits; statement kernel fingerprints unchanged.'
audited_declarations_count: 19
audited_declarations:
- FormalChem.Foundations.GershgorinCertificates.scaled_charpoly
- FormalChem.Foundations.GershgorinCertificates.scaled_apply
- FormalChem.Foundations.GershgorinCertificates.scaled_rowRadius
- FormalChem.Foundations.GershgorinCertificates.root_mem_scaled_disc
- FormalChem.Foundations.GershgorinCertificates.eigenvalue_mem_scaled_disc
- FormalChem.Foundations.GershgorinCertificates.root_mem_scaled_interval_disc
- FormalChem.Foundations.GershgorinCertificates.root_mem_interval_disc
- FormalChem.Foundations.GershgorinCertificates.eigenvalue_mem_scaled_interval_disc
- FormalChem.Foundations.GershgorinCertificates.eigenvalue_mem_interval_disc
- FormalChem.Foundations.GershgorinCertificates.isUnit_of_interval_dominance
- FormalChem.Foundations.GershgorinCertificates.posDef_of_interval_dominance
- FormalChem.Foundations.GershgorinCertificates.isUnit_of_scaled_dominance
- FormalChem.Foundations.GershgorinCertificates.posDef_of_scaled_dominance
- FormalChem.Foundations.GershgorinCertificates.eigenvalue_mem_interval_disc_nat
- FormalChem.Foundations.GershgorinCertificates.posDef_of_interval_dominance_nat
- FormalChem.Foundations.GershgorinCertificates.eigenvalue_mem_interval_disc_int
- FormalChem.Foundations.GershgorinCertificates.posDef_of_interval_dominance_int
- FormalChem.Foundations.GershgorinCertificates.eigenvalue_mem_interval_disc_rat
- FormalChem.Foundations.GershgorinCertificates.posDef_of_interval_dominance_rat
```

### `SA-M6-NuclearDecayChainSynthesis-v4`

```yaml
record_id: SA-M6-NuclearDecayChainSynthesis-v4
audit_kind: catalog_entry
entry_id: M6-NuclearDecayChainSynthesis
module: FormalChem/NuclearAndRadiochemistry/NuclearDecayChainSynthesis.lean
watched_files:
- Chemlib/AnalyticalChemistry/Units.lean
- Chemlib/Biochemistry/HaldaneRelationReversibleKinetics.lean
- Chemlib/Biochemistry/Units.lean
- Chemlib/Bridges/DimensionalLaws.lean
- Chemlib/Bridges/LinearTransportInterface.lean
- Chemlib/Bridges/StoichiometricSystemInterface.lean
- Chemlib/ChemicalEngineering/ConsecutiveReactions.lean
- Chemlib/ChemicalEngineering/ConversionSelectivity.lean
- Chemlib/ChemicalEngineering/DimensionalTransport.lean
- Chemlib/ChemicalEngineering/FickDiffusion.lean
- Chemlib/ChemicalEngineering/HagenPoiseuille.lean
- Chemlib/ChemicalEngineering/HenryLaw.lean
- Chemlib/ChemicalEngineering/Transport.lean
- Chemlib/Composition/OpenNetworks.lean
- Chemlib/Composition/PetriNet.lean
- Chemlib/Composition/StoichiometricMonoid.lean
- Chemlib/ComputationalChemistry/Equivariance.lean
- Chemlib/Dynamics/BoxNeumannPoincare.lean
- Chemlib/Dynamics/Brusselator.lean
- Chemlib/Dynamics/DetailedBalance.lean
- Chemlib/Dynamics/Flow.lean
- Chemlib/Dynamics/FlowClass.lean
- Chemlib/Dynamics/LinearSystems.lean
- Chemlib/Dynamics/LogisticGrowth.lean
- Chemlib/Dynamics/NeumannPoincare.lean
- Chemlib/Dynamics/NeumannPoincareRD.lean
- Chemlib/Dynamics/ReactionDiffusionPDE.lean
- Chemlib/Dynamics/ScalarFlows.lean
- Chemlib/Dynamics/TuringInstability.lean
- Chemlib/Electrochemistry/ButlerVolmer.lean
- Chemlib/Electrochemistry/DimensionalElectrochemistry.lean
- Chemlib/Electrochemistry/ElectrochemicalPotential.lean
- Chemlib/Electrochemistry/InterfaceKinetics.lean
- Chemlib/Electrochemistry/LimitingCurrent.lean
- Chemlib/Electrochemistry/Marcus.lean
- Chemlib/Electrochemistry/NernstEquation.lean
- Chemlib/Electrochemistry/NernstPlanck.lean
- Chemlib/EnvironmentalAndGeochemistry/ContaminantTransport.lean
- Chemlib/EnvironmentalAndGeochemistry/DarcyFlow.lean
- Chemlib/EnvironmentalAndGeochemistry/Units.lean
- Chemlib/Foundations/ChemicalSystemClass.lean
- Chemlib/Foundations/ChemicalSystemModels.lean
- Chemlib/Foundations/DimensionalChemistry.lean
- Chemlib/Foundations/DirectedMatrixTree.lean
- Chemlib/Foundations/Farkas.lean
- Chemlib/Foundations/LinearTransportClass.lean
- Chemlib/Foundations/MatrixTree.lean
- Chemlib/Foundations/PerronFrobenius.lean
- Chemlib/Foundations/Premises.lean
- Chemlib/Foundations/QuantityBridge.lean
- Chemlib/Foundations/ReactionBalancing.lean
- Chemlib/Foundations/StoichiometricSystemClass.lean
- Chemlib/Foundations/Stoichiometry.lean
- Chemlib/Foundations/UnitSystems.lean
- Chemlib/Foundations/Units.lean
- Chemlib/Kinetics/ActivatedRateClass.lean
- Chemlib/Kinetics/ActivatedRateInterface.lean
- Chemlib/Kinetics/ActivationVolume.lean
- Chemlib/Kinetics/ArrheniusLaw.lean
- Chemlib/Kinetics/Autocatalysis.lean
- Chemlib/Kinetics/Autocatalysis/Units.lean
- Chemlib/Kinetics/CollisionTheory.lean
- Chemlib/Kinetics/DetailedBalance.lean
- Chemlib/Kinetics/DiffusionControlled.lean
- Chemlib/Kinetics/DimensionalKinetics.lean
- Chemlib/Kinetics/EquilibriumFromKinetics.lean
- Chemlib/Kinetics/FirstOrderRateLaws.lean
- Chemlib/Kinetics/LindemannFalloff.lean
- Chemlib/Kinetics/LindemannTransientBounds.lean
- Chemlib/Kinetics/MassAction.lean
- Chemlib/Kinetics/Network.lean
- Chemlib/Kinetics/ParallelReactions.lean
- Chemlib/Kinetics/RRKMRate.lean
- Chemlib/Kinetics/ReactionDiffusionMeasure.lean
- Chemlib/Kinetics/ReactionNetworkClass.lean
- Chemlib/Kinetics/RelaxationStability.lean
- Chemlib/Kinetics/ReversibleClass.lean
- Chemlib/Kinetics/ReversibleFirstOrder.lean
- Chemlib/Kinetics/ReversibleInterface.lean
- Chemlib/Kinetics/SensitivityControl.lean
- Chemlib/Kinetics/StoichiometryBridge.lean
- Chemlib/Kinetics/TransitionStateTheory.lean
- Chemlib/MaterialsAndSolidState/AvramiKinetics.lean
- Chemlib/MaterialsAndSolidState/BornLandeLattice.lean
- Chemlib/MaterialsAndSolidState/ClassicalNucleation.lean
- Chemlib/MaterialsAndSolidState/DebyeHeatCapacity.lean
- Chemlib/MaterialsAndSolidState/DulongPetit.lean
- Chemlib/MaterialsAndSolidState/DulongPetit/Basic.lean
- Chemlib/MaterialsAndSolidState/GruneisenExpansion.lean
- Chemlib/MaterialsAndSolidState/MadelungLattice.lean
- Chemlib/MaterialsAndSolidState/SolidStateDiffusion.lean
- Chemlib/MaterialsAndSolidState/SommerfeldGas.lean
- Chemlib/MaterialsAndSolidState/SommerfeldGas/Basic.lean
- Chemlib/MaterialsAndSolidState/SommerfeldGas/Units.lean
- Chemlib/MaterialsAndSolidState/Units.lean
- Chemlib/MaterialsAndSolidState/WulffConstruction.lean
- Chemlib/Meta/Attributes.lean
- Chemlib/Meta/Basic.lean
- Chemlib/Meta/CRNTactics.lean
- Chemlib/Meta/ChemTactics.lean
- Chemlib/Meta/DimEq.lean
- Chemlib/Meta/DomainSimpSets.lean
- Chemlib/Meta/MaxwellTactics.lean
- Chemlib/Meta/Positivity.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/Meta/StoichTactics.lean
- Chemlib/Meta/ThermoTactics.lean
- Chemlib/Meta/UnitConvertTactics.lean
- Chemlib/NuclearAndRadiochemistry/AlphaDecayGamowTheory.lean
- Chemlib/NuclearAndRadiochemistry/ComptonScatteringKinematics.lean
- Chemlib/NuclearAndRadiochemistry/DecayChains.lean
- Chemlib/NuclearAndRadiochemistry/DeuteronBoundState.lean
- Chemlib/NuclearAndRadiochemistry/IsotopeAndStability.lean
- Chemlib/NuclearAndRadiochemistry/RadiationAttenuation.lean
- Chemlib/NuclearAndRadiochemistry/RadiocarbonDating.lean
- Chemlib/NuclearAndRadiochemistry/Units.lean
- Chemlib/PolymerAndSoftMatter/Units.lean
- Chemlib/QuantumChemistry/AngularMomentum.lean
- Chemlib/QuantumChemistry/Operators/BoundedEvolution.lean
- Chemlib/QuantumChemistry/Operators/HamiltonianClass.lean
- Chemlib/QuantumChemistry/Operators/HamiltonianModels.lean
- Chemlib/QuantumChemistry/Operators/Rayleigh.lean
- Chemlib/QuantumChemistry/Operators/SpectralBridge.lean
- Chemlib/QuantumChemistry/Operators/Symmetric.lean
- Chemlib/QuantumChemistry/Operators/Unbounded.lean
- Chemlib/QuantumChemistry/SpinHalf.lean
- Chemlib/QuantumChemistry/VariationalPrinciple.lean
- Chemlib/SpectroscopyAndPhotochemistry/DimensionalSpectroscopy.lean
- Chemlib/SpectroscopyAndPhotochemistry/RepresentationSelection.lean
- Chemlib/SpectroscopyAndPhotochemistry/SelectionRules.lean
- Chemlib/StatisticalMechanics/BoltzmannGibbs.lean
- Chemlib/StatisticalMechanics/CanonicalInterface.lean
- Chemlib/StatisticalMechanics/CanonicalSystem.lean
- Chemlib/StatisticalMechanics/DebyeModel.lean
- Chemlib/StatisticalMechanics/EinsteinSolid.lean
- Chemlib/StatisticalMechanics/Ensemble.lean
- Chemlib/StatisticalMechanics/Equipartition.lean
- Chemlib/StatisticalMechanics/FinsetEnsemble.lean
- Chemlib/StatisticalMechanics/HarmonicOscillatorEnsemble.lean
- Chemlib/StatisticalMechanics/IdealGasAndEnsembles.lean
- Chemlib/StatisticalMechanics/MicrocanonicalEnsemble.lean
- Chemlib/Structure/AutomorphismActions.lean
- Chemlib/Structure/BurnsideOrbits.lean
- Chemlib/Structure/ChemicalGraph.lean
- Chemlib/Structure/DegreeSequences.lean
- Chemlib/Structure/Molecular.lean
- Chemlib/Structure/MolecularGraph.lean
- Chemlib/Structure/PointGroupOperations.lean
- Chemlib/Structure/PointGroupRepresentation.lean
- Chemlib/Structure/StructureClass.lean
- Chemlib/Structure/TetrahedralChirality.lean
- Chemlib/SurfaceAndCatalysis/AdsorptionRelaxation.lean
- Chemlib/SurfaceAndCatalysis/ArrheniusLaw.lean
- Chemlib/SurfaceAndCatalysis/CatalyticCycle.lean
- Chemlib/SurfaceAndCatalysis/CompetitiveLangmuir.lean
- Chemlib/SurfaceAndCatalysis/EleyRideal.lean
- Chemlib/SurfaceAndCatalysis/EyringTST.lean
- Chemlib/SurfaceAndCatalysis/FowlerGuggenheim.lean
- Chemlib/SurfaceAndCatalysis/IsothermClass.lean
- Chemlib/SurfaceAndCatalysis/IsothermInterface.lean
- Chemlib/SurfaceAndCatalysis/LangmuirHinshelwood.lean
- Chemlib/SurfaceAndCatalysis/LangmuirIsotherm.lean
- Chemlib/SurfaceAndCatalysis/MarsVanKrevelen.lean
- Chemlib/SurfaceAndCatalysis/MetalDispersion.lean
- Chemlib/SurfaceAndCatalysis/Occupancy.lean
- Chemlib/SurfaceAndCatalysis/Simplex.lean
- Chemlib/SurfaceAndCatalysis/SiteBlocking.lean
- Chemlib/SurfaceAndCatalysis/SurfaceDiffusion.lean
- Chemlib/SurfaceAndCatalysis/TemkinIsotherm.lean
- Chemlib/SurfaceAndCatalysis/ThermalDesorption.lean
- Chemlib/SurfaceAndCatalysis/ThermalDesorption/Units.lean
- Chemlib/SurfaceAndCatalysis/UnicyclicCatalyticCycle.lean
- Chemlib/SurfaceAndCatalysis/Units.lean
- Chemlib/Thermodynamics/ActivityCoefficients.lean
- Chemlib/Thermodynamics/CaratheodoryIntegrability.lean
- Chemlib/Thermodynamics/CaratheodoryIntegrability/Basic.lean
- Chemlib/Thermodynamics/ChemicalEquilibrium.lean
- Chemlib/Thermodynamics/ChemicalEquilibrium/Basic.lean
- Chemlib/Thermodynamics/ChemicalPotential.lean
- Chemlib/Thermodynamics/ClapeyronEquation.lean
- Chemlib/Thermodynamics/ClausiusInequality.lean
- Chemlib/Thermodynamics/DeDonderAffinity.lean
- Chemlib/Thermodynamics/EntropyProduction.lean
- Chemlib/Thermodynamics/EquationOfStateClass.lean
- Chemlib/Thermodynamics/EquationOfStateInterface.lean
- Chemlib/Thermodynamics/ExcessGibbsPhaseEq.lean
- Chemlib/Thermodynamics/FirstLawCycle.lean
- Chemlib/Thermodynamics/FluidPhases.lean
- Chemlib/Thermodynamics/GibbsConvexHull.lean
- Chemlib/Thermodynamics/GibbsDuhem.lean
- Chemlib/Thermodynamics/GibbsHelmholtz.lean
- Chemlib/Thermodynamics/GibbsPhaseRule.lean
- Chemlib/Thermodynamics/HeatCapacityRelations.lean
- Chemlib/Thermodynamics/IdealSolutionMixing.lean
- Chemlib/Thermodynamics/LeChatelierBraun.lean
- Chemlib/Thermodynamics/LegendreStability.lean
- Chemlib/Thermodynamics/LeverRule.lean
- Chemlib/Thermodynamics/LiebYngvason.lean
- Chemlib/Thermodynamics/MaxwellRelations.lean
- Chemlib/Thermodynamics/NonidealOpenThermodynamics.lean
- Chemlib/Thermodynamics/NonidealSolution.lean
- Chemlib/Thermodynamics/OpenThermodynamics.lean
- Chemlib/Thermodynamics/PhaseClass.lean
- Chemlib/Thermodynamics/PhaseCoexistence.lean
- Chemlib/Thermodynamics/SolutionMixtures.lean
- Chemlib/Thermodynamics/StoichiometryBridge.lean
- Chemlib/Thermodynamics/Thermochemistry.lean
- Chemlib/Thermodynamics/ThermodynamicManifold.lean
- Chemlib/Thermodynamics/ThirdLawNernst.lean
- Chemlib/Thermodynamics/Units.lean
- Chemlib/Thermodynamics/VanDerWaals.lean
- Chemlib/Thermodynamics/VanDerWaalsCounterexample.lean
- Chemlib/Thermodynamics/VanTHoffEquation.lean
- FormalChem/NuclearAndRadiochemistry/BetaDecayEnergetics.lean
- FormalChem/NuclearAndRadiochemistry/BetheWeizsackerMassFormula.lean
- FormalChem/NuclearAndRadiochemistry/DecayHeat.lean
- FormalChem/NuclearAndRadiochemistry/FissionProductYields.lean
- FormalChem/NuclearAndRadiochemistry/IsochronDating.lean
- FormalChem/NuclearAndRadiochemistry/MossbauerRecoilFreeFraction.lean
- FormalChem/NuclearAndRadiochemistry/NeutronActivationAnalysis.lean
- FormalChem/NuclearAndRadiochemistry/NuclearDecayChainSynthesis.lean
- FormalChem/NuclearAndRadiochemistry/NuclearFissionEnergetics.lean
- FormalChem/NuclearAndRadiochemistry/NuclearShellModel.lean
- FormalChem/NuclearAndRadiochemistry/PositronAnnihilationPairProduction.lean
- FormalChem/NuclearAndRadiochemistry/RadiationDoseShielding.lean
- FormalChem/NuclearAndRadiochemistry/RadioactiveCountingStatistics.lean
- FormalChem/NuclearAndRadiochemistry/RadiochemicalYield.lean
- FormalChem/NuclearAndRadiochemistry/ReactionQValueThreshold.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 2744cdb3be51204ff4f75c55949cd2f047e157f0
review_date: '2026-12-29'
scope: independent dual-blind semantic re-audit after the Lean v4.36.0 -> v4.37.1 and chemlib v0.33.1 -> v0.34.1 dependency
  migration at 7a218e6e
derived_status: fresh
supersedes: SA-M6-NuclearDecayChainSynthesis-v3
auditors:
  claude_sonnet_5_5: verified_faithful
  minimax_m4: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  generating_model_family: openai
  independent_of_author: true
  review_commit: 2744cdb3be51204ff4f75c55949cd2f047e157f0
notes: 'Post-migration re-audit at 2744cdb3 of migration commit 7a218e6e (Lean v4.36.0 -> v4.37.1, chemlib v0.33.1 -> v0.34.1).
  Owns 0 of the 72 changed statement fingerprints. Changed local file(s): FormalChem/NuclearAndRadiochemistry/MossbauerRecoilFreeFraction.lean,
  FormalChem/NuclearAndRadiochemistry/NeutronActivationAnalysis.lean, FormalChem/NuclearAndRadiochemistry/RadioactiveCountingStatistics.lean.'
audited_declarations_count: 7
audited_declarations:
- FormalChem.NuclearAndRadiochemistry.NuclearDecayChainSynthesis.positron_energy_balance
- FormalChem.NuclearAndRadiochemistry.NuclearDecayChainSynthesis.fission_exothermic_iff
- FormalChem.NuclearAndRadiochemistry.NuclearDecayChainSynthesis.capture_gap
- FormalChem.NuclearAndRadiochemistry.NuclearDecayChainSynthesis.binary_shutdown_power
- FormalChem.NuclearAndRadiochemistry.NuclearDecayChainSynthesis.heat_of_ingrowth
- FormalChem.NuclearAndRadiochemistry.NuclearDecayChainSynthesis.corrected_activation
- FormalChem.NuclearAndRadiochemistry.NuclearDecayChainSynthesis.elastic_rate_bound
```

### `SA-M6-OperatorSymmetryBridge-v5`

```yaml
record_id: SA-M6-OperatorSymmetryBridge-v5
audit_kind: catalog_entry
entry_id: M6-OperatorSymmetryBridge
module: FormalChem/QuantumChemistry/OperatorSymmetryBridge.lean
watched_files:
- Chemlib/Bridges/StoichiometricSystemInterface.lean
- Chemlib/ChemicalEngineering/ConsecutiveReactions.lean
- Chemlib/ChemicalEngineering/ConversionSelectivity.lean
- Chemlib/Composition/OpenNetworks.lean
- Chemlib/Composition/PetriNet.lean
- Chemlib/Composition/StoichiometricMonoid.lean
- Chemlib/ComputationalChemistry/Equivariance.lean
- Chemlib/Dynamics/Flow.lean
- Chemlib/Dynamics/FlowClass.lean
- Chemlib/Foundations/ChemicalSystemClass.lean
- Chemlib/Foundations/DimensionalChemistry.lean
- Chemlib/Foundations/LinearTransportClass.lean
- Chemlib/Foundations/Premises.lean
- Chemlib/Foundations/QuantityBridge.lean
- Chemlib/Foundations/StoichiometricSystemClass.lean
- Chemlib/Foundations/Stoichiometry.lean
- Chemlib/Foundations/UnitSystems.lean
- Chemlib/Foundations/Units.lean
- Chemlib/Kinetics/MassAction.lean
- Chemlib/Kinetics/Network.lean
- Chemlib/Kinetics/ReactionNetworkClass.lean
- Chemlib/Kinetics/StoichiometryBridge.lean
- Chemlib/Meta/Attributes.lean
- Chemlib/Meta/Basic.lean
- Chemlib/Meta/DimEq.lean
- Chemlib/Meta/DomainSimpSets.lean
- Chemlib/Meta/MaxwellTactics.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/Meta/StoichTactics.lean
- Chemlib/Meta/ThermoTactics.lean
- Chemlib/QuantumChemistry/HydrogenSpectrum.lean
- Chemlib/QuantumChemistry/LaguerrePoly.lean
- Chemlib/QuantumChemistry/Operators/BoundedEvolution.lean
- Chemlib/QuantumChemistry/Operators/CoulombSelfAdjointL2.lean
- Chemlib/QuantumChemistry/Operators/FreeLaplacianL2.lean
- Chemlib/QuantumChemistry/Operators/HamiltonianClass.lean
- Chemlib/QuantumChemistry/Operators/HamiltonianModels.lean
- Chemlib/QuantumChemistry/Operators/KatoRellich.lean
- Chemlib/QuantumChemistry/Operators/Rayleigh.lean
- Chemlib/QuantumChemistry/Operators/SelfAdjoint.lean
- Chemlib/QuantumChemistry/Operators/SpectralBridge.lean
- Chemlib/QuantumChemistry/Operators/Symmetric.lean
- Chemlib/QuantumChemistry/Operators/Unbounded.lean
- Chemlib/QuantumChemistry/Operators/Uncertainty.lean
- Chemlib/QuantumChemistry/SpinHalf.lean
- Chemlib/QuantumChemistry/VariationalPrinciple.lean
- Chemlib/SpectroscopyAndPhotochemistry/DimensionalSpectroscopy.lean
- Chemlib/SpectroscopyAndPhotochemistry/RepresentationSelection.lean
- Chemlib/SpectroscopyAndPhotochemistry/SelectionRules.lean
- Chemlib/StatisticalMechanics/BoltzmannGibbs.lean
- Chemlib/StatisticalMechanics/CanonicalInterface.lean
- Chemlib/StatisticalMechanics/CanonicalSystem.lean
- Chemlib/StatisticalMechanics/Ensemble.lean
- Chemlib/StatisticalMechanics/FinsetEnsemble.lean
- Chemlib/StatisticalMechanics/HarmonicOscillatorEnsemble.lean
- Chemlib/StatisticalMechanics/MicrocanonicalEnsemble.lean
- Chemlib/Structure/AutomorphismActions.lean
- Chemlib/Structure/BurnsideOrbits.lean
- Chemlib/Structure/ChemicalGraph.lean
- Chemlib/Structure/DegreeSequences.lean
- Chemlib/Structure/Molecular.lean
- Chemlib/Structure/MolecularGraph.lean
- Chemlib/Structure/PointGroupOperations.lean
- Chemlib/Structure/PointGroupRepresentation.lean
- Chemlib/Structure/StructureClass.lean
- Chemlib/Structure/TetrahedralChirality.lean
- Chemlib/Thermodynamics/ChemicalEquilibrium.lean
- Chemlib/Thermodynamics/ChemicalEquilibrium/Basic.lean
- Chemlib/Thermodynamics/ChemicalPotential.lean
- Chemlib/Thermodynamics/EquationOfStateClass.lean
- Chemlib/Thermodynamics/EquationOfStateInterface.lean
- Chemlib/Thermodynamics/GibbsHelmholtz.lean
- Chemlib/Thermodynamics/MaxwellRelations.lean
- Chemlib/Thermodynamics/OpenThermodynamics.lean
- Chemlib/Thermodynamics/PhaseClass.lean
- Chemlib/Thermodynamics/StoichiometryBridge.lean
- Chemlib/Thermodynamics/VanDerWaals.lean
- FormalChem/QuantumChemistry/OperatorSymmetryBridge.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 2744cdb3be51204ff4f75c55949cd2f047e157f0
review_date: '2026-12-29'
scope: independent dual-blind semantic re-audit after the Lean v4.36.0 -> v4.37.1 and chemlib v0.33.1 -> v0.34.1 dependency
  migration at 7a218e6e
derived_status: fresh
supersedes: SA-M6-OperatorSymmetryBridge-v4
auditors:
  claude_sonnet_5_5: verified_with_caveats
  minimax_m4: verified_with_caveats
verdict: verified_with_caveats
caveats:
- Exponential time-evolution theorems apply to bounded self-adjoint generators in natural units (hbar = 1), excluding unbounded
  molecular Coulomb Hamiltonians.
provenance:
  generating_model_family: openai
  independent_of_author: true
  review_commit: 2744cdb3be51204ff4f75c55949cd2f047e157f0
notes: 'Post-migration re-audit at 2744cdb3 of migration commit 7a218e6e (Lean v4.36.0 -> v4.37.1, chemlib v0.33.1 -> v0.34.1).
  Owns 1 of the 72 changed statement fingerprints (FormalChem.QuantumChemistry.OperatorSymmetryBridge.oscillator_energy);
  each is covered by an instance-path/representation-only transport theorem in FormalChemTest/MigrationV110Transport.lean
  and by the MigrationV110Transport.manifest.json binding. Statement elaboration shifted by Lean 4.37.1/Mathlib instance-path
  changes only (replay v14 + independent type-index/AST review): oscillator_energy. Statement depends on definitions whose
  elaborated body changed only through Mathlib representation changes (lp/WithLp/Nonneg/Stieltjes coe/instance paths): Chemlib.QuantumChemistry.Operators.Diagonal.Space,
  Chemlib.QuantumChemistry.Operators.Diagonal.evolve, Chemlib.QuantumChemistry.Operators.Diagonal.multiplier.'
audited_declarations_count: 9
audited_declarations:
- FormalChem.QuantumChemistry.OperatorSymmetryBridge.rayleigh_conserved
- FormalChem.QuantumChemistry.OperatorSymmetryBridge.evolve_minimizer
- FormalChem.QuantumChemistry.OperatorSymmetryBridge.commutator_bound
- FormalChem.QuantumChemistry.OperatorSymmetryBridge.oscillator_energy
- FormalChem.QuantumChemistry.OperatorSymmetryBridge.transverse_uncertainty
- FormalChem.QuantumChemistry.OperatorSymmetryBridge.dipole_reverses_parity
- FormalChem.QuantumChemistry.OperatorSymmetryBridge.dipole_maps_gerade
- FormalChem.QuantumChemistry.OperatorSymmetryBridge.forbidden_amplitude
- FormalChem.QuantumChemistry.OperatorSymmetryBridge.forbidden_after_evolution
```

### `SA-M6-SoftMatterBiochemSynthesis-v4`

```yaml
record_id: SA-M6-SoftMatterBiochemSynthesis-v4
audit_kind: catalog_entry
entry_id: M6-SoftMatterBiochemSynthesis
module: FormalChem/PolymerAndSoftMatter/SoftMatterBiochemSynthesis.lean
watched_files:
- Chemlib/Biochemistry/HaldaneRelationReversibleKinetics.lean
- Chemlib/Bridges/StoichiometricSystemInterface.lean
- Chemlib/ChemicalEngineering/ConsecutiveReactions.lean
- Chemlib/ChemicalEngineering/ConversionSelectivity.lean
- Chemlib/Composition/OpenNetworks.lean
- Chemlib/Composition/PetriNet.lean
- Chemlib/Composition/StoichiometricMonoid.lean
- Chemlib/ComputationalChemistry/ConfigurationInteraction.lean
- Chemlib/ComputationalChemistry/ConformationalAveraging.lean
- Chemlib/ComputationalChemistry/DistanceGeometryEmbedding.lean
- Chemlib/ComputationalChemistry/Equivariance.lean
- Chemlib/ComputationalChemistry/EquivarianceD.lean
- Chemlib/ComputationalChemistry/GraphCanonicalization.lean
- Chemlib/ComputationalChemistry/ImplicitSolvationContinuum.lean
- Chemlib/ComputationalChemistry/MetropolisMonteCarlo.lean
- Chemlib/ComputationalChemistry/NudgedElasticBand.lean
- Chemlib/ComputationalChemistry/QMMMEnergyPartitioning.lean
- Chemlib/ComputationalChemistry/VariationalQuantumMonteCarlo.lean
- Chemlib/Dynamics/DetailedBalance.lean
- Chemlib/Dynamics/Flow.lean
- Chemlib/Dynamics/FlowClass.lean
- Chemlib/Dynamics/LinearSystems.lean
- Chemlib/Dynamics/LogisticGrowth.lean
- Chemlib/Dynamics/ScalarFlows.lean
- Chemlib/Electrochemistry/ButlerVolmer.lean
- Chemlib/Electrochemistry/DebyeHuckelActivity.lean
- Chemlib/Electrochemistry/ElectrochemicalPotential.lean
- Chemlib/Electrochemistry/InterfaceKinetics.lean
- Chemlib/Electrochemistry/Marcus.lean
- Chemlib/Electrochemistry/NernstEquation.lean
- Chemlib/Foundations/ChemicalSystemClass.lean
- Chemlib/Foundations/ChemicalSystemModels.lean
- Chemlib/Foundations/CourantFischer.lean
- Chemlib/Foundations/DimensionalChemistry.lean
- Chemlib/Foundations/DirectedMatrixTree.lean
- Chemlib/Foundations/JensenConvexity.lean
- Chemlib/Foundations/LinearTransportClass.lean
- Chemlib/Foundations/MatrixTree.lean
- Chemlib/Foundations/PerronFrobenius.lean
- Chemlib/Foundations/Premises.lean
- Chemlib/Foundations/QuantityBridge.lean
- Chemlib/Foundations/StoichiometricSystemClass.lean
- Chemlib/Foundations/Stoichiometry.lean
- Chemlib/Foundations/UnitSystems.lean
- Chemlib/Foundations/Units.lean
- Chemlib/Kinetics/ActivatedRateClass.lean
- Chemlib/Kinetics/ActivatedRateInterface.lean
- Chemlib/Kinetics/ArrheniusLaw.lean
- Chemlib/Kinetics/CollisionTheory.lean
- Chemlib/Kinetics/DetailedBalance.lean
- Chemlib/Kinetics/EquilibriumFromKinetics.lean
- Chemlib/Kinetics/FirstOrderRateLaws.lean
- Chemlib/Kinetics/MassAction.lean
- Chemlib/Kinetics/Network.lean
- Chemlib/Kinetics/ReactionNetworkClass.lean
- Chemlib/Kinetics/ReversibleClass.lean
- Chemlib/Kinetics/ReversibleFirstOrder.lean
- Chemlib/Kinetics/ReversibleInterface.lean
- Chemlib/Kinetics/StoichiometryBridge.lean
- Chemlib/Kinetics/TransitionStateTheory.lean
- Chemlib/Meta/Attributes.lean
- Chemlib/Meta/Basic.lean
- Chemlib/Meta/DimEq.lean
- Chemlib/Meta/DomainSimpSets.lean
- Chemlib/Meta/MaxwellTactics.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/Meta/StoichTactics.lean
- Chemlib/Meta/ThermoTactics.lean
- Chemlib/Meta/UnitConvertTactics.lean
- Chemlib/PolymerAndSoftMatter/FloryExponent.lean
- Chemlib/PolymerAndSoftMatter/FloryHuggins.lean
- Chemlib/PolymerAndSoftMatter/FreelyJointedChain.lean
- Chemlib/PolymerAndSoftMatter/GaussianChainSpring.lean
- Chemlib/PolymerAndSoftMatter/OsmoticVirial.lean
- Chemlib/PolymerAndSoftMatter/RadiusOfGyration.lean
- Chemlib/PolymerAndSoftMatter/RouseDynamics.lean
- Chemlib/PolymerAndSoftMatter/SmoluchowskiCoagulation.lean
- Chemlib/PolymerAndSoftMatter/StepGrowth.lean
- Chemlib/PolymerAndSoftMatter/StokesEinstein.lean
- Chemlib/PolymerAndSoftMatter/Units.lean
- Chemlib/PolymerAndSoftMatter/WettingCapillarity.lean
- Chemlib/QuantumChemistry/AngularMomentum.lean
- Chemlib/QuantumChemistry/BrillouinTheorem.lean
- Chemlib/QuantumChemistry/ClebschGordan.lean
- Chemlib/QuantumChemistry/ClebschGordan/Units.lean
- Chemlib/QuantumChemistry/DegeneratePerturbation.lean
- Chemlib/QuantumChemistry/DeterminantExpansion.lean
- Chemlib/QuantumChemistry/ElectronicStructure.lean
- Chemlib/QuantumChemistry/GaussianIntegrals.lean
- Chemlib/QuantumChemistry/HartreeFockExistence.lean
- Chemlib/QuantumChemistry/HydrogenSpectrum.lean
- Chemlib/QuantumChemistry/HylleraasUndheimMacDonald.lean
- Chemlib/QuantumChemistry/KramersDegeneracy.lean
- Chemlib/QuantumChemistry/LaguerrePoly.lean
- Chemlib/QuantumChemistry/LowdinOrthogonalization.lean
- Chemlib/QuantumChemistry/MolecularPointGroupL2.lean
- Chemlib/QuantumChemistry/MolecularSymmetryAction.lean
- Chemlib/QuantumChemistry/Operators/BoundedEvolution.lean
- Chemlib/QuantumChemistry/Operators/CoulombSelfAdjointL2.lean
- Chemlib/QuantumChemistry/Operators/FreeLaplacianL2.lean
- Chemlib/QuantumChemistry/Operators/HamiltonianClass.lean
- Chemlib/QuantumChemistry/Operators/HamiltonianModels.lean
- Chemlib/QuantumChemistry/Operators/KatoRellich.lean
- Chemlib/QuantumChemistry/Operators/Rayleigh.lean
- Chemlib/QuantumChemistry/Operators/SelfAdjoint.lean
- Chemlib/QuantumChemistry/Operators/SpectralBridge.lean
- Chemlib/QuantumChemistry/Operators/Symmetric.lean
- Chemlib/QuantumChemistry/Operators/Unbounded.lean
- Chemlib/QuantumChemistry/Operators/Uncertainty.lean
- Chemlib/QuantumChemistry/PerturbationSeries.lean
- Chemlib/QuantumChemistry/SlaterDeterminant.lean
- Chemlib/QuantumChemistry/SpinHalf.lean
- Chemlib/QuantumChemistry/VariationalPrinciple.lean
- Chemlib/QuantumChemistry/WignerEckart.lean
- Chemlib/SpectroscopyAndPhotochemistry/DimensionalSpectroscopy.lean
- Chemlib/SpectroscopyAndPhotochemistry/DipoleSelection.lean
- Chemlib/SpectroscopyAndPhotochemistry/EinsteinCoefficients.lean
- Chemlib/SpectroscopyAndPhotochemistry/ExcitonCoupling.lean
- Chemlib/SpectroscopyAndPhotochemistry/FluorescenceAnisotropy.lean
- Chemlib/SpectroscopyAndPhotochemistry/FranckCondon.lean
- Chemlib/SpectroscopyAndPhotochemistry/KoopmansIonization.lean
- Chemlib/SpectroscopyAndPhotochemistry/MolecularOrbitalSelection.lean
- Chemlib/SpectroscopyAndPhotochemistry/RepresentationSelection.lean
- Chemlib/SpectroscopyAndPhotochemistry/ResonanceEnergyTransfer.lean
- Chemlib/SpectroscopyAndPhotochemistry/RotationalSpectrum.lean
- Chemlib/SpectroscopyAndPhotochemistry/SelectionRules.lean
- Chemlib/SpectroscopyAndPhotochemistry/StarkEffect.lean
- Chemlib/SpectroscopyAndPhotochemistry/TermSymbols.lean
- Chemlib/SpectroscopyAndPhotochemistry/VibrationalNormalModes.lean
- Chemlib/StatisticalMechanics/BoltzmannGibbs.lean
- Chemlib/StatisticalMechanics/CanonicalInterface.lean
- Chemlib/StatisticalMechanics/CanonicalSystem.lean
- Chemlib/StatisticalMechanics/Ensemble.lean
- Chemlib/StatisticalMechanics/Equipartition.lean
- Chemlib/StatisticalMechanics/FinsetEnsemble.lean
- Chemlib/StatisticalMechanics/HarmonicOscillatorEnsemble.lean
- Chemlib/StatisticalMechanics/MicrocanonicalEnsemble.lean
- Chemlib/StatisticalMechanics/RandomWalkDiffusion.lean
- Chemlib/Structure/AutomorphismActions.lean
- Chemlib/Structure/BurnsideOrbits.lean
- Chemlib/Structure/ChemicalGraph.lean
- Chemlib/Structure/DegreeSequences.lean
- Chemlib/Structure/Molecular.lean
- Chemlib/Structure/MolecularGraph.lean
- Chemlib/Structure/PointGroupOperations.lean
- Chemlib/Structure/PointGroupRepresentation.lean
- Chemlib/Structure/StructureClass.lean
- Chemlib/Structure/TetrahedralChirality.lean
- Chemlib/SurfaceAndCatalysis/CatalyticCycle.lean
- Chemlib/SurfaceAndCatalysis/IsothermInterface.lean
- Chemlib/SurfaceAndCatalysis/LangmuirIsotherm.lean
- Chemlib/Thermodynamics/ActivityCoefficients.lean
- Chemlib/Thermodynamics/CaratheodoryIntegrability.lean
- Chemlib/Thermodynamics/CaratheodoryIntegrability/Basic.lean
- Chemlib/Thermodynamics/ChemicalEquilibrium.lean
- Chemlib/Thermodynamics/ChemicalEquilibrium/Basic.lean
- Chemlib/Thermodynamics/ChemicalPotential.lean
- Chemlib/Thermodynamics/ClapeyronEquation.lean
- Chemlib/Thermodynamics/ClausiusInequality.lean
- Chemlib/Thermodynamics/DeDonderAffinity.lean
- Chemlib/Thermodynamics/EntropyProduction.lean
- Chemlib/Thermodynamics/EquationOfStateClass.lean
- Chemlib/Thermodynamics/EquationOfStateInterface.lean
- Chemlib/Thermodynamics/ExcessGibbsPhaseEq.lean
- Chemlib/Thermodynamics/FirstLawCycle.lean
- Chemlib/Thermodynamics/FluidPhases.lean
- Chemlib/Thermodynamics/GibbsConvexHull.lean
- Chemlib/Thermodynamics/GibbsDuhem.lean
- Chemlib/Thermodynamics/GibbsHelmholtz.lean
- Chemlib/Thermodynamics/GibbsPhaseRule.lean
- Chemlib/Thermodynamics/HeatCapacityRelations.lean
- Chemlib/Thermodynamics/IdealSolutionMixing.lean
- Chemlib/Thermodynamics/LeChatelierBraun.lean
- Chemlib/Thermodynamics/LegendreStability.lean
- Chemlib/Thermodynamics/LeverRule.lean
- Chemlib/Thermodynamics/LiebYngvason.lean
- Chemlib/Thermodynamics/MaxwellRelations.lean
- Chemlib/Thermodynamics/NonidealOpenThermodynamics.lean
- Chemlib/Thermodynamics/NonidealSolution.lean
- Chemlib/Thermodynamics/OpenThermodynamics.lean
- Chemlib/Thermodynamics/PhaseClass.lean
- Chemlib/Thermodynamics/PhaseCoexistence.lean
- Chemlib/Thermodynamics/SolutionMixtures.lean
- Chemlib/Thermodynamics/StoichiometryBridge.lean
- Chemlib/Thermodynamics/Thermochemistry.lean
- Chemlib/Thermodynamics/ThermodynamicManifold.lean
- Chemlib/Thermodynamics/ThirdLawNernst.lean
- Chemlib/Thermodynamics/Units.lean
- Chemlib/Thermodynamics/VanDerWaals.lean
- Chemlib/Thermodynamics/VanDerWaalsCounterexample.lean
- Chemlib/Thermodynamics/VanTHoffEquation.lean
- FormalChem/Biochemistry/BisubstrateKinetics.lean
- FormalChem/Biochemistry/MembranePotentialGHK.lean
- FormalChem/Biochemistry/PhotosyntheticQuantumRequirement.lean
- FormalChem/Biochemistry/ScatchardAnalysis.lean
- FormalChem/Biochemistry/SequenceAlignmentOptimality.lean
- FormalChem/PolymerAndSoftMatter/DLVOColloids.lean
- FormalChem/PolymerAndSoftMatter/DepletionInteraction.lean
- FormalChem/PolymerAndSoftMatter/ManningCondensation.lean
- FormalChem/PolymerAndSoftMatter/MarkHouwink.lean
- FormalChem/PolymerAndSoftMatter/PersistenceLength.lean
- FormalChem/PolymerAndSoftMatter/ReptationDynamics.lean
- FormalChem/PolymerAndSoftMatter/SedimentationEquilibrium.lean
- FormalChem/PolymerAndSoftMatter/SoftMatterBiochemSynthesis.lean
- FormalChem/PolymerAndSoftMatter/ZimmDynamics.lean
- FormalChem/PolymerAndSoftMatter/ZimmDynamics/Hydrodynamics.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 2744cdb3be51204ff4f75c55949cd2f047e157f0
review_date: '2026-12-29'
scope: independent dual-blind semantic re-audit after the Lean v4.36.0 -> v4.37.1 and chemlib v0.33.1 -> v0.34.1 dependency
  migration at 7a218e6e
derived_status: fresh
supersedes: SA-M6-SoftMatterBiochemSynthesis-v3
auditors:
  claude_sonnet_5_5: verified_with_caveats
  minimax_m4: verified_with_caveats
verdict: verified_with_caveats
caveats:
- 'Post-migration statement types substitute the renamed chemlib model names for the retired chemlib@v0.32.0 names. Every
  substituted structure is a field-for-field rename, and FormalChemTest/MigrationV100Transport.lean proves the locked declaration
  type at both endpoints: scripts/replay_transport.py verifies at both pinned commits that the transport left-hand side is
  byte-identical to the pre-migration declaration type AST and that the right-hand side equals the post-migration type, using
  only propext, Classical.choice and Quot.sound and with no path from the proof term to the migrated conclusion. Downstream
  consumers of these declarations must adopt the new spellings.'
provenance:
  generating_model_family: openai
  independent_of_author: true
  review_commit: 2744cdb3be51204ff4f75c55949cd2f047e157f0
notes: 'Post-migration re-audit at 2744cdb3 of migration commit 7a218e6e (Lean v4.36.0 -> v4.37.1, chemlib v0.33.1 -> v0.34.1).
  Owns 0 of the 72 changed statement fingerprints. Changed local file(s): FormalChem/PolymerAndSoftMatter/DLVOColloids.lean,
  FormalChem/PolymerAndSoftMatter/PersistenceLength.lean, FormalChem/PolymerAndSoftMatter/ReptationDynamics.lean.'
audited_declarations_count: 6
audited_declarations:
- FormalChem.PolymerAndSoftMatter.SoftMatterBiochemSynthesis.stratified_attraction
- FormalChem.PolymerAndSoftMatter.SoftMatterBiochemSynthesis.edited_chain_size
- FormalChem.PolymerAndSoftMatter.SoftMatterBiochemSynthesis.extension_loss
- FormalChem.PolymerAndSoftMatter.SoftMatterBiochemSynthesis.dilute_log_viscosity
- FormalChem.PolymerAndSoftMatter.SoftMatterBiochemSynthesis.condensed_voltage
- FormalChem.PolymerAndSoftMatter.SoftMatterBiochemSynthesis.bound_substrate_photons
```

### `SA-M6-SpectralIndexBridges-v3`

```yaml
record_id: SA-M6-SpectralIndexBridges-v3
audit_kind: catalog_entry
entry_id: M6-SpectralIndexBridges
module: FormalChem/Foundations/SpectralIndexBridges.lean
watched_files:
- Chemlib/Foundations/CourantFischer.lean
- FormalChem/Foundations/SpectralIndexBridges.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 2744cdb3be51204ff4f75c55949cd2f047e157f0
review_date: '2026-12-29'
scope: independent dual-blind semantic re-audit after the Lean v4.36.0 -> v4.37.1 and chemlib v0.33.1 -> v0.34.1 dependency
  migration at 7a218e6e
derived_status: fresh
supersedes: SA-M6-SpectralIndexBridges-v2
auditors:
  claude_sonnet_5_5: verified_faithful
  minimax_m4: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  generating_model_family: openai
  independent_of_author: true
  review_commit: 2744cdb3be51204ff4f75c55949cd2f047e157f0
notes: Post-migration re-audit at 2744cdb3 of migration commit 7a218e6e (Lean v4.36.0 -> v4.37.1, chemlib v0.33.1 -> v0.34.1).
  Owns 0 of the 72 changed statement fingerprints.
audited_declarations_count: 15
audited_declarations:
- FormalChem.Foundations.SpectralIndexBridges.eigenvalues_eq_ordered
- FormalChem.Foundations.SpectralIndexBridges.ordered_eq_eigenvalues
- FormalChem.Foundations.SpectralIndexBridges.ascending_eq_eigenvalues
- FormalChem.Foundations.SpectralIndexBridges.ascending_monotone
- FormalChem.Foundations.SpectralIndexBridges.exists_ordering_perm
- FormalChem.Foundations.SpectralIndexBridges.eigenvalues_bounds
- FormalChem.Foundations.SpectralIndexBridges.minimum_eigenvalue
- FormalChem.Foundations.SpectralIndexBridges.maximum_eigenvalue
- FormalChem.Foundations.SpectralIndexBridges.sum_comp_perm
- FormalChem.Foundations.SpectralIndexBridges.sum_ordered_eq_trace
- FormalChem.Foundations.SpectralIndexBridges.sum_ascending_eq_trace
- FormalChem.Foundations.SpectralIndexBridges.sum_sq_eq_trace_sq
- FormalChem.Foundations.SpectralIndexBridges.sum_sq_orderings
- FormalChem.Foundations.SpectralIndexBridges.sum_sq_sub_perm
- FormalChem.Foundations.SpectralIndexBridges.ascending_cost
```

### `SA-M6-StructureFactor2D-v3`

```yaml
record_id: SA-M6-StructureFactor2D-v3
audit_kind: catalog_entry
entry_id: M6-StructureFactor2D
module: FormalChem/StatisticalMechanics/StructureFactor2D.lean
watched_files:
- FormalChem/MaterialsAndSolidState/Crystallography.lean
- FormalChem/MaterialsAndSolidState/CrystallographyD.lean
- FormalChem/StatisticalMechanics/StructureFactor2D.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 2744cdb3be51204ff4f75c55949cd2f047e157f0
review_date: '2026-12-29'
scope: independent dual-blind semantic re-audit after the Lean v4.36.0 -> v4.37.1 and chemlib v0.33.1 -> v0.34.1 dependency
  migration at 7a218e6e
derived_status: fresh
supersedes: SA-M6-StructureFactor2D-v2
auditors:
  claude_sonnet_5_5: verified_with_caveats
  minimax_m4: verified_with_caveats
verdict: verified_with_caveats
caveats:
- 'structureFactor2D (StructureFactor2D.lean:34) is the single-configuration coherent intensity ‖Σ_j exp(−i k·r_j)‖²/N, not
  the ensemble-averaged static structure factor; it differs in kind from the sibling module FormalChem.StatisticalMechanics.StructureFactor.structureFactor
  = 1 + ρ·correlationTransform(totalCorrelation g) (StructureFactor.lean:56-57), and the module does not state this contrast,
  so a reader importing both could conflate the two objects. The ModelAssumptions do disclose ''No ensemble average, continuum
  approximation or thermodynamic limit is taken'' and ''equal unit weight'', but the peak value N at a reciprocal vector is
  a finite-lattice coherence statement with unit point scatterers only: no atomic form factors, no Debye-Waller factor, no
  absorption and no superlattice or aperiodic structure.'
provenance:
  generating_model_family: openai
  independent_of_author: true
  review_commit: 2744cdb3be51204ff4f75c55949cd2f047e157f0
notes: Post-migration re-audit at 2744cdb3 of migration commit 7a218e6e (Lean v4.36.0 -> v4.37.1, chemlib v0.33.1 -> v0.34.1).
  Owns 0 of the 72 changed statement fingerprints.
audited_declarations_count: 6
audited_declarations:
- FormalChem.StatisticalMechanics.StructureFactor2D.structureFactor2D_nonneg
- FormalChem.StatisticalMechanics.StructureFactor2D.structureFactor2D_le
- FormalChem.StatisticalMechanics.StructureFactor2D.structureFactor2D_zero
- FormalChem.StatisticalMechanics.StructureFactor2D.structureFactor2D_neg
- FormalChem.StatisticalMechanics.StructureFactor2D.structureFactor2D_translate
- FormalChem.StatisticalMechanics.StructureFactor2D.structureFactor2D_a2_bragg
```

### `SA-M6-StructureMaterialsSynthesis-v4`

```yaml
record_id: SA-M6-StructureMaterialsSynthesis-v4
audit_kind: catalog_entry
entry_id: M6-StructureMaterialsSynthesis
module: FormalChem/OrganicAndInorganic/StructureMaterialsSynthesis.lean
watched_files:
- Chemlib/Biochemistry/HaldaneRelationReversibleKinetics.lean
- Chemlib/Bridges/StoichiometricSystemInterface.lean
- Chemlib/ChemicalEngineering/ConsecutiveReactions.lean
- Chemlib/ChemicalEngineering/ConversionSelectivity.lean
- Chemlib/Composition/OpenNetworks.lean
- Chemlib/Composition/PetriNet.lean
- Chemlib/Composition/StoichiometricMonoid.lean
- Chemlib/Dynamics/DetailedBalance.lean
- Chemlib/Dynamics/Flow.lean
- Chemlib/Dynamics/FlowClass.lean
- Chemlib/Dynamics/LinearSystems.lean
- Chemlib/Electrochemistry/ButlerVolmer.lean
- Chemlib/Electrochemistry/ElectrochemicalPotential.lean
- Chemlib/Electrochemistry/InterfaceKinetics.lean
- Chemlib/Electrochemistry/Marcus.lean
- Chemlib/Electrochemistry/NernstEquation.lean
- Chemlib/Foundations/ChemicalSystemClass.lean
- Chemlib/Foundations/ChemicalSystemModels.lean
- Chemlib/Foundations/DimensionalChemistry.lean
- Chemlib/Foundations/DirectedMatrixTree.lean
- Chemlib/Foundations/LinearTransportClass.lean
- Chemlib/Foundations/MatrixTree.lean
- Chemlib/Foundations/PerronFrobenius.lean
- Chemlib/Foundations/Premises.lean
- Chemlib/Foundations/QuantityBridge.lean
- Chemlib/Foundations/StoichiometricSystemClass.lean
- Chemlib/Foundations/Stoichiometry.lean
- Chemlib/Foundations/UnitSystems.lean
- Chemlib/Foundations/Units.lean
- Chemlib/Kinetics/ActivatedRateClass.lean
- Chemlib/Kinetics/ActivatedRateInterface.lean
- Chemlib/Kinetics/ArrheniusLaw.lean
- Chemlib/Kinetics/CollisionTheory.lean
- Chemlib/Kinetics/DetailedBalance.lean
- Chemlib/Kinetics/EquilibriumFromKinetics.lean
- Chemlib/Kinetics/FirstOrderRateLaws.lean
- Chemlib/Kinetics/MassAction.lean
- Chemlib/Kinetics/Network.lean
- Chemlib/Kinetics/ReactionNetworkClass.lean
- Chemlib/Kinetics/ReversibleClass.lean
- Chemlib/Kinetics/ReversibleFirstOrder.lean
- Chemlib/Kinetics/ReversibleInterface.lean
- Chemlib/Kinetics/StoichiometryBridge.lean
- Chemlib/Kinetics/TransitionStateTheory.lean
- Chemlib/MaterialsAndSolidState/DulongPetit.lean
- Chemlib/MaterialsAndSolidState/DulongPetit/Basic.lean
- Chemlib/Meta/Attributes.lean
- Chemlib/Meta/Basic.lean
- Chemlib/Meta/DimEq.lean
- Chemlib/Meta/DomainSimpSets.lean
- Chemlib/Meta/MaxwellTactics.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/Meta/StoichTactics.lean
- Chemlib/Meta/ThermoTactics.lean
- Chemlib/Meta/UnitConvertTactics.lean
- Chemlib/OrganicAndInorganic/HammettEquation.lean
- Chemlib/StatisticalMechanics/BoltzmannGibbs.lean
- Chemlib/StatisticalMechanics/CanonicalInterface.lean
- Chemlib/StatisticalMechanics/CanonicalSystem.lean
- Chemlib/StatisticalMechanics/EinsteinSolid.lean
- Chemlib/StatisticalMechanics/Ensemble.lean
- Chemlib/StatisticalMechanics/Equipartition.lean
- Chemlib/StatisticalMechanics/FinsetEnsemble.lean
- Chemlib/StatisticalMechanics/HarmonicOscillatorEnsemble.lean
- Chemlib/StatisticalMechanics/MicrocanonicalEnsemble.lean
- Chemlib/SurfaceAndCatalysis/CatalyticCycle.lean
- Chemlib/Thermodynamics/ActivityCoefficients.lean
- Chemlib/Thermodynamics/CaratheodoryIntegrability.lean
- Chemlib/Thermodynamics/CaratheodoryIntegrability/Basic.lean
- Chemlib/Thermodynamics/ChemicalEquilibrium.lean
- Chemlib/Thermodynamics/ChemicalEquilibrium/Basic.lean
- Chemlib/Thermodynamics/ChemicalPotential.lean
- Chemlib/Thermodynamics/ClapeyronEquation.lean
- Chemlib/Thermodynamics/ClausiusInequality.lean
- Chemlib/Thermodynamics/DeDonderAffinity.lean
- Chemlib/Thermodynamics/EntropyProduction.lean
- Chemlib/Thermodynamics/EquationOfStateClass.lean
- Chemlib/Thermodynamics/EquationOfStateInterface.lean
- Chemlib/Thermodynamics/ExcessGibbsPhaseEq.lean
- Chemlib/Thermodynamics/FirstLawCycle.lean
- Chemlib/Thermodynamics/GibbsConvexHull.lean
- Chemlib/Thermodynamics/GibbsDuhem.lean
- Chemlib/Thermodynamics/GibbsHelmholtz.lean
- Chemlib/Thermodynamics/GibbsPhaseRule.lean
- Chemlib/Thermodynamics/HeatCapacityRelations.lean
- Chemlib/Thermodynamics/IdealSolutionMixing.lean
- Chemlib/Thermodynamics/LeChatelierBraun.lean
- Chemlib/Thermodynamics/LegendreStability.lean
- Chemlib/Thermodynamics/LeverRule.lean
- Chemlib/Thermodynamics/LiebYngvason.lean
- Chemlib/Thermodynamics/MaxwellRelations.lean
- Chemlib/Thermodynamics/NonidealOpenThermodynamics.lean
- Chemlib/Thermodynamics/NonidealSolution.lean
- Chemlib/Thermodynamics/OpenThermodynamics.lean
- Chemlib/Thermodynamics/PhaseClass.lean
- Chemlib/Thermodynamics/PhaseCoexistence.lean
- Chemlib/Thermodynamics/StoichiometryBridge.lean
- Chemlib/Thermodynamics/Thermochemistry.lean
- Chemlib/Thermodynamics/ThermodynamicManifold.lean
- Chemlib/Thermodynamics/ThirdLawNernst.lean
- Chemlib/Thermodynamics/Units.lean
- Chemlib/Thermodynamics/VanDerWaals.lean
- Chemlib/Thermodynamics/VanDerWaalsCounterexample.lean
- Chemlib/Thermodynamics/VanTHoffEquation.lean
- FormalChem/MaterialsAndSolidState/CrystalPacking.lean
- FormalChem/MaterialsAndSolidState/Crystallography.lean
- FormalChem/MaterialsAndSolidState/CurieWeiss.lean
- FormalChem/MaterialsAndSolidState/GriffithFracture.lean
- FormalChem/MaterialsAndSolidState/PointDefects.lean
- FormalChem/MaterialsAndSolidState/VoigtReussBounds.lean
- FormalChem/OrganicAndInorganic/AlkaneConformationalAnalysis.lean
- FormalChem/OrganicAndInorganic/BellEvansPolanyiRelation.lean
- FormalChem/OrganicAndInorganic/ChelateEffect.lean
- FormalChem/OrganicAndInorganic/CyclohexaneConformersAndAValues.lean
- FormalChem/OrganicAndInorganic/GrunwaldWinsteinSolventScale.lean
- FormalChem/OrganicAndInorganic/HammettMicroscopic.lean
- FormalChem/OrganicAndInorganic/RadicalHalogenationSelectivity.lean
- FormalChem/OrganicAndInorganic/StructureMaterialsSynthesis.lean
- FormalChem/OrganicAndInorganic/VSEPRGeometryPrediction.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 2744cdb3be51204ff4f75c55949cd2f047e157f0
review_date: '2026-12-29'
scope: independent dual-blind semantic re-audit after the Lean v4.36.0 -> v4.37.1 and chemlib v0.33.1 -> v0.34.1 dependency
  migration at 7a218e6e
derived_status: fresh
supersedes: SA-M6-StructureMaterialsSynthesis-v3
auditors:
  claude_sonnet_5_5: verified_faithful
  minimax_m4: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  generating_model_family: openai
  independent_of_author: true
  review_commit: 2744cdb3be51204ff4f75c55949cd2f047e157f0
notes: Post-migration re-audit at 2744cdb3 of migration commit 7a218e6e (Lean v4.36.0 -> v4.37.1, chemlib v0.33.1 -> v0.34.1).
  Owns 0 of the 72 changed statement fingerprints.
audited_declarations_count: 7
audited_declarations:
- FormalChem.OrganicAndInorganic.StructureMaterialsSynthesis.ring_angle
- FormalChem.OrganicAndInorganic.StructureMaterialsSynthesis.degenerate_conformer_ratio
- FormalChem.OrganicAndInorganic.StructureMaterialsSynthesis.vacancy_magnetization
- FormalChem.OrganicAndInorganic.StructureMaterialsSynthesis.macrocycle_selectivity
- FormalChem.OrganicAndInorganic.StructureMaterialsSynthesis.substituent_residual
- FormalChem.OrganicAndInorganic.StructureMaterialsSynthesis.face_centred_spacing
- FormalChem.OrganicAndInorganic.StructureMaterialsSynthesis.composite_fracture_bounds
```

### `SA-M6-TransportAndStoichiometryBridge-v5`

```yaml
record_id: SA-M6-TransportAndStoichiometryBridge-v5
audit_kind: catalog_entry
entry_id: M6-TransportAndStoichiometryBridge
module: FormalChem/ChemicalEngineering/TransportAndStoichiometryBridge.lean
watched_files:
- Chemlib/Biochemistry/HaldaneRelationReversibleKinetics.lean
- Chemlib/Bridges/LinearTransportInterface.lean
- Chemlib/Bridges/StoichiometricSystemInterface.lean
- Chemlib/ChemicalEngineering/ConsecutiveReactions.lean
- Chemlib/ChemicalEngineering/ConversionSelectivity.lean
- Chemlib/ChemicalEngineering/DimensionalTransport.lean
- Chemlib/ChemicalEngineering/FickDiffusion.lean
- Chemlib/ChemicalEngineering/HagenPoiseuille.lean
- Chemlib/ChemicalEngineering/Transport.lean
- Chemlib/Composition/OpenNetworks.lean
- Chemlib/Composition/PetriNet.lean
- Chemlib/Composition/StoichiometricMonoid.lean
- Chemlib/Dynamics/DetailedBalance.lean
- Chemlib/Dynamics/Flow.lean
- Chemlib/Dynamics/FlowClass.lean
- Chemlib/Dynamics/LinearSystems.lean
- Chemlib/Electrochemistry/ButlerVolmer.lean
- Chemlib/Electrochemistry/DimensionalElectrochemistry.lean
- Chemlib/Electrochemistry/ElectrochemicalPotential.lean
- Chemlib/Electrochemistry/InterfaceKinetics.lean
- Chemlib/Electrochemistry/LimitingCurrent.lean
- Chemlib/Electrochemistry/Marcus.lean
- Chemlib/Electrochemistry/NernstEquation.lean
- Chemlib/Electrochemistry/NernstPlanck.lean
- Chemlib/Electrochemistry/NernstQuantityBridge.lean
- Chemlib/EnvironmentalAndGeochemistry/DarcyFlow.lean
- Chemlib/EnvironmentalAndGeochemistry/Units.lean
- Chemlib/Foundations/ChemicalSystemClass.lean
- Chemlib/Foundations/DimensionalChemistry.lean
- Chemlib/Foundations/DirectedMatrixTree.lean
- Chemlib/Foundations/LinearTransportClass.lean
- Chemlib/Foundations/MatrixTree.lean
- Chemlib/Foundations/PerronFrobenius.lean
- Chemlib/Foundations/Premises.lean
- Chemlib/Foundations/QuantityBridge.lean
- Chemlib/Foundations/StoichiometricSystemClass.lean
- Chemlib/Foundations/Stoichiometry.lean
- Chemlib/Foundations/UnitSystems.lean
- Chemlib/Foundations/Units.lean
- Chemlib/Kinetics/ActivatedRateClass.lean
- Chemlib/Kinetics/ActivatedRateInterface.lean
- Chemlib/Kinetics/ArrheniusLaw.lean
- Chemlib/Kinetics/CollisionTheory.lean
- Chemlib/Kinetics/DetailedBalance.lean
- Chemlib/Kinetics/EquilibriumFromKinetics.lean
- Chemlib/Kinetics/FirstOrderRateLaws.lean
- Chemlib/Kinetics/MassAction.lean
- Chemlib/Kinetics/Network.lean
- Chemlib/Kinetics/ReactionNetworkClass.lean
- Chemlib/Kinetics/ReversibleClass.lean
- Chemlib/Kinetics/ReversibleFirstOrder.lean
- Chemlib/Kinetics/ReversibleInterface.lean
- Chemlib/Kinetics/StoichiometryBridge.lean
- Chemlib/Kinetics/TransitionStateTheory.lean
- Chemlib/Meta/Attributes.lean
- Chemlib/Meta/Basic.lean
- Chemlib/Meta/DimEq.lean
- Chemlib/Meta/DomainSimpSets.lean
- Chemlib/Meta/MaxwellTactics.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/Meta/StoichTactics.lean
- Chemlib/Meta/ThermoTactics.lean
- Chemlib/Meta/UnitConvertTactics.lean
- Chemlib/StatisticalMechanics/CanonicalInterface.lean
- Chemlib/StatisticalMechanics/Equipartition.lean
- Chemlib/SurfaceAndCatalysis/CatalyticCycle.lean
- Chemlib/Thermodynamics/ChemicalEquilibrium.lean
- Chemlib/Thermodynamics/ChemicalEquilibrium/Basic.lean
- Chemlib/Thermodynamics/ChemicalPotential.lean
- Chemlib/Thermodynamics/ClausiusInequality.lean
- Chemlib/Thermodynamics/EntropyProduction.lean
- Chemlib/Thermodynamics/EquationOfStateClass.lean
- Chemlib/Thermodynamics/EquationOfStateInterface.lean
- Chemlib/Thermodynamics/GibbsHelmholtz.lean
- Chemlib/Thermodynamics/MaxwellRelations.lean
- Chemlib/Thermodynamics/OpenThermodynamics.lean
- Chemlib/Thermodynamics/PhaseClass.lean
- Chemlib/Thermodynamics/StoichiometryBridge.lean
- Chemlib/Thermodynamics/Units.lean
- Chemlib/Thermodynamics/VanDerWaals.lean
- FormalChem/ChemicalEngineering/TransportAndStoichiometryBridge.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 2744cdb3be51204ff4f75c55949cd2f047e157f0
review_date: '2026-12-29'
scope: independent dual-blind semantic re-audit after the Lean v4.36.0 -> v4.37.1 and chemlib v0.33.1 -> v0.34.1 dependency
  migration at 7a218e6e
derived_status: fresh
supersedes: SA-M6-TransportAndStoichiometryBridge-v4
auditors:
  claude_sonnet_5_5: verified_with_caveats
  minimax_m4: verified_with_caveats
verdict: verified_with_caveats
caveats:
- Coupled single-electron isothermal reduction bridge absorbs buffered anion activity into the formal potential, enters product
  A only through its ideal equation of state without a product-side transport layer, and evaluates all gas-phase activities
  against a shared standard pressure.
- 'Post-migration statement types substitute Chemlib.Thermodynamics.EquationOfStateQuantity -> Chemlib.Thermodynamics.EquationOfStateClass
  for the retired chemlib@v0.32.0 names. Every substituted structure is a field-for-field rename, and FormalChemTest/MigrationV100Transport.lean
  proves the locked declaration type at both endpoints: scripts/replay_transport.py verifies at both pinned commits that the
  transport left-hand side is byte-identical to the pre-migration declaration type AST and that the right-hand side equals
  the post-migration type, using only propext, Classical.choice and Quot.sound and with no path from the proof term to the
  migrated conclusion. Downstream consumers of these declarations must adopt the new spellings.'
provenance:
  generating_model_family: openai
  independent_of_author: true
  review_commit: 2744cdb3be51204ff4f75c55949cd2f047e157f0
notes: Post-migration re-audit at 2744cdb3 of migration commit 7a218e6e (Lean v4.36.0 -> v4.37.1, chemlib v0.33.1 -> v0.34.1).
  Owns 0 of the 72 changed statement fingerprints.
audited_declarations_count: 10
audited_declarations:
- FormalChem.ChemicalEngineering.TransportAndStoichiometryBridge.modelAssumptions_nonempty
- FormalChem.ChemicalEngineering.TransportAndStoichiometryBridge.atoms_and_charge
- FormalChem.ChemicalEngineering.TransportAndStoichiometryBridge.extent_coordinates
- FormalChem.ChemicalEngineering.TransportAndStoichiometryBridge.pressure_ratio
- FormalChem.ChemicalEngineering.TransportAndStoichiometryBridge.voltage_from_volumes
- FormalChem.ChemicalEngineering.TransportAndStoichiometryBridge.forward_iff
- FormalChem.ChemicalEngineering.TransportAndStoichiometryBridge.stationary_iff
- FormalChem.ChemicalEngineering.TransportAndStoichiometryBridge.source_from_diffusion
- FormalChem.ChemicalEngineering.TransportAndStoichiometryBridge.limiting_current
- FormalChem.ChemicalEngineering.TransportAndStoichiometryBridge.no_depletion_iff
```

### `SA-M5-W21-AlkaneIsomers-v9`

```yaml
record_id: SA-M5-W21-AlkaneIsomers-v9
audit_kind: catalog_entry
entry_id: M5-W21-AlkaneIsomers
module: FormalChem/Structure/AlkaneIsomers.lean
watched_files:
- Chemlib/Foundations/DimensionalChemistry.lean
- Chemlib/Foundations/Premises.lean
- Chemlib/Foundations/QuantityBridge.lean
- Chemlib/Foundations/UnitSystems.lean
- Chemlib/Foundations/Units.lean
- Chemlib/Meta/Attributes.lean
- Chemlib/Meta/Basic.lean
- Chemlib/Meta/DimEq.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/Structure/BurnsideOrbits.lean
- Chemlib/Structure/PolyaEnumeration.lean
- Chemlib/Structure/StructureClass.lean
- FormalChem/Structure/AlkaneIsomers.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 10001539064b826c4b0a7ff4e6ffc5c83cee7d31
review_date: '2026-12-29'
scope: independent dual-blind proof-only re-audit after heartbeat optimization commit 10001539
derived_status: fresh
supersedes: SA-M5-W21-AlkaneIsomers-v8
auditors:
  claude_sonnet_5_5: verified_with_caveats
  minimax_m4: verified_with_caveats
verdict: verified_with_caveats
caveats:
- The enumeration counts unlabelled topological carbon skeletons of maximum degree four with implicit hydrogens; stereoisomers,
  conformers, isotopes, heteroatom substitution, and three-dimensional geometry are not modelled.
- The recursive species and Pólya–Otter recurrence are formal combinatorial constructions; a bijection with isomorphism classes
  of unrooted simple-graph carbon trees is outside the proved declarations of this module.
provenance:
  generating_model_family: openai
  independent_of_author: true
  review_commit: 10001539064b826c4b0a7ff4e6ffc5c83cee7d31
notes: 'Proof-only heartbeat optimization at 10001539 (peak 225k -> 150k heartbeats, removed maxHeartbeats 1000000, added
  private per-index helper lemmas). Zero public statement changes, zero fingerprint drift, standard_only verified.'
audited_declarations_count: 18
audited_declarations:
- FormalChem.Structure.AlkaneIsomers.cycle_sum_two
- FormalChem.Structure.AlkaneIsomers.cycle_sum_three
- FormalChem.Structure.AlkaneIsomers.cycle_sum_four
- FormalChem.Structure.AlkaneIsomers.graded_burnside
- FormalChem.Structure.AlkaneIsomers.cycleCoeff_eq_coeff
- FormalChem.Structure.AlkaneIsomers.radical_zero
- FormalChem.Structure.AlkaneIsomers.radical_recurrence
- FormalChem.Structure.AlkaneIsomers.radical_divisibility
- FormalChem.Structure.AlkaneIsomers.radical_initial
- FormalChem.Structure.AlkaneIsomers.card_planted
- FormalChem.Structure.AlkaneIsomers.vertex_recurrence
- FormalChem.Structure.AlkaneIsomers.edge_recurrence
- FormalChem.Structure.AlkaneIsomers.symmetry_recurrence
- FormalChem.Structure.AlkaneIsomers.alkane_initial
- FormalChem.Structure.AlkaneIsomers.center_dissimilarity
- FormalChem.Structure.AlkaneIsomers.height_stabilizes
- FormalChem.Structure.AlkaneIsomers.alkane_eq_center_coeff
- FormalChem.Structure.AlkaneIsomers.alkane_nonneg
```

### `SA-M5-W32-DegreeBoundedTrees-v9`

```yaml
record_id: SA-M5-W32-DegreeBoundedTrees-v9
audit_kind: catalog_entry
entry_id: M5-W32-DegreeBoundedTrees
module: FormalChem/Structure/DegreeBoundedTrees.lean
watched_files:
- Chemlib/Foundations/DimensionalChemistry.lean
- Chemlib/Foundations/Premises.lean
- Chemlib/Foundations/QuantityBridge.lean
- Chemlib/Foundations/UnitSystems.lean
- Chemlib/Foundations/Units.lean
- Chemlib/Meta/Attributes.lean
- Chemlib/Meta/Basic.lean
- Chemlib/Meta/DimEq.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/Structure/BurnsideOrbits.lean
- Chemlib/Structure/PolyaEnumeration.lean
- Chemlib/Structure/StructureClass.lean
- FormalChem/Structure/AlkaneIsomers.lean
- FormalChem/Structure/DegreeBoundedTrees.lean
- FormalChem/Structure/DegreeBoundedTrees/Inventories.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 10001539064b826c4b0a7ff4e6ffc5c83cee7d31
review_date: '2026-12-29'
scope: independent dual-blind proof-only re-audit after heartbeat optimization commit 10001539
derived_status: fresh
supersedes: SA-M5-W32-DegreeBoundedTrees-v8
auditors:
  claude_sonnet_5_5: verified_faithful
  minimax_m4: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  generating_model_family: openai
  independent_of_author: true
  review_commit: 10001539064b826c4b0a7ff4e6ffc5c83cee7d31
notes: 'Proof-only heartbeat optimization at 10001539 (Inventories peak 224k -> 80k heartbeats, AlkaneIsomers peak 225k ->
  150k heartbeats, removed maxHeartbeats 1000000, added private per-index helper lemmas). Zero public statement changes,
  zero fingerprint drift, standard_only verified.'
audited_declarations_count: 15
audited_declarations:
- FormalChem.Structure.DegreeBoundedTrees.planted_cycle_index
- FormalChem.Structure.DegreeBoundedTrees.vertex_cycle_index
- FormalChem.Structure.DegreeBoundedTrees.otter_dissymmetry
- FormalChem.Structure.DegreeBoundedTrees.butane_dissymmetry
- FormalChem.Structure.DegreeBoundedTrees.free_card_centered
- FormalChem.Structure.DegreeBoundedTrees.otter_count
- FormalChem.Structure.DegreeBoundedTrees.planted_supermultiplicative
- FormalChem.Structure.DegreeBoundedTrees.planted_growth
- FormalChem.Structure.DegreeBoundedTrees.otter_growth
- FormalChem.Structure.DegreeBoundedTrees.finite_tree_iso_class
- FormalChem.Structure.DegreeBoundedTrees.planted_coeff
- FormalChem.Structure.DegreeBoundedTrees.free_coeff
- FormalChem.Structure.DegreeBoundedTrees.planted_first_ten
- FormalChem.Structure.DegreeBoundedTrees.free_first_ten
- FormalChem.Structure.DegreeBoundedTrees.planted_exponential_bound
```
