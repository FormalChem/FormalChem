# `NuclearAndRadiochemistry`

> Part of the [domain catalogue](README.md); this page is English-only — the catalogue index is mirrored in [`../zh-CN/domains/README.md`](../zh-CN/domains/README.md).

<!-- generated:domain-summary:NuclearAndRadiochemistry:begin -->
17 proved entries; 283 kernel-verified theorems in the `NuclearAndRadiochemistry` namespace.
<!-- generated:domain-summary:NuclearAndRadiochemistry:end -->

<!-- generated:domain-table:NuclearAndRadiochemistry:begin -->
| Entry | Module | Verified theorems | Audited declarations | Content |
|---|---|---:|---:|---|
| `M4-W7-PositronAnnihilationPairProduction` | `FormalChem/NuclearAndRadiochemistry/PositronAnnihilationPairProduction.lean` | 16 | 0 | Positron annihilation and pair production thresholds |
| `M4-W7-RadiationDoseShielding` | `FormalChem/NuclearAndRadiochemistry/RadiationDoseShielding.lean` | 15 | 0 | Radiation dose quantities and shielding estimators |
| `M4-W7-RadiochemicalYield` | `FormalChem/NuclearAndRadiochemistry/RadiochemicalYield.lean` | 15 | 0 | Radiochemical yield, carrier and specific activity |
| `M4-W13-BetaDecayEnergetics` | `FormalChem/NuclearAndRadiochemistry/BetaDecayEnergetics.lean` | 15 | 0 | Beta-decay energetics and the competition with electron capture |
| `M4-W13-ComptonScatteringKinematics` | `FormalChem/NuclearAndRadiochemistry/ComptonScatteringKinematics.lean` | 16 | 0 | Compton scattering kinematics and energy transfer |
| `M4-W13-NuclearFissionEnergetics` | `FormalChem/NuclearAndRadiochemistry/NuclearFissionEnergetics.lean` | 16 | 0 | Fission energetics and the fissility parameter |
| `M4-W13-RadioactiveCountingStatistics` | `FormalChem/NuclearAndRadiochemistry/RadioactiveCountingStatistics.lean` | 16 | 0 | Counting statistics and dead-time models in radioactivity measurement |
| `M4-W4-ReactionQValueThreshold` | `FormalChem/NuclearAndRadiochemistry/ReactionQValueThreshold.lean` | 17 | 0 | Reaction Q values, thresholds and centre-of-mass energy |
| `M4-W14-NeutronActivationAnalysis` | `FormalChem/NuclearAndRadiochemistry/NeutronActivationAnalysis.lean` | 16 | 0 | Neutron activation analysis and saturation factors |
| `M4-W14-IsochronDating` | `FormalChem/NuclearAndRadiochemistry/IsochronDating.lean` | 16 | 0 | Isochron dating and age extraction from isotope ratios |
| `M4-W14-DecayHeat` | `FormalChem/NuclearAndRadiochemistry/DecayHeat.lean` | 16 | 0 | Decay heat after shutdown and the Way-Wigner approximation |
| `M4-W14-FissionProductYields` | `FormalChem/NuclearAndRadiochemistry/FissionProductYields.lean` | 15 | 0 | Fission product yields: normalisation and mass distribution |
| `M4-W15-BetheWeizsackerMassFormula` | `FormalChem/NuclearAndRadiochemistry/BetheWeizsackerMassFormula.lean` | 26 | 0 | The Bethe-Weizsacker semi-empirical mass formula and beta stability |
| `M4-W18-AlphaDecayGamowTheory` | `FormalChem/NuclearAndRadiochemistry/AlphaDecayGamowTheory.lean` | 15 | 0 | Alpha decay and the Gamow tunnelling theory |
| `M4-W18-DeuteronBoundState` | `FormalChem/NuclearAndRadiochemistry/DeuteronBoundState.lean` | 16 | 0 | The deuteron as a square-well bound state |
| `M4-W18-NuclearShellModel` | `FormalChem/NuclearAndRadiochemistry/NuclearShellModel.lean` | 22 | 0 | Nuclear shell model and the magic numbers |
| `M4-W18-MossbauerRecoilFreeFraction` | `FormalChem/NuclearAndRadiochemistry/MossbauerRecoilFreeFraction.lean` | 15 | 0 | Recoil energy and the Mossbauer recoilless fraction |
<!-- generated:domain-table:NuclearAndRadiochemistry:end -->

*Assumptions.* Each decay is first-order with a constant positive rate and produces exactly one nucleus of the next species; the chain is closed, with no activation or external source. The mass formula is the smooth spherical liquid drop with pairing deliberately omitted. The uniqueness statements quantify over real $Z$, where the minimizer is unique; an accompanying integer result locates the integral minimum at the floor or ceiling of that charge, so adjacent integers may tie. Rayleigh fractionation assumes instantaneous equilibrium and a constant positive fractionation factor. The KIE result uses the full single-mode harmonic partition function including zero-point energy, with spectator modes cancelling.

*Remaining catalog targets.* **None.** The three remaining Version 1 targets in this domain—one-group neutron diffusion and criticality, point kinetics with delayed neutrons and the inhour equation, and isotope separation factors and cascade enrichment—concern nuclear reactor criticality and isotope-cascade enrichment. They are marked **out of scope** for the open chemistry foundation catalog, which is why [`catalog/domains/NuclearAndRadiochemistry.yaml`](../../catalog/domains/NuclearAndRadiochemistry.yaml) carries no active entries. With that the Version 1 catalog is closed across all 20 domains (see [`catalog/README.md`](../../catalog/README.md)).
