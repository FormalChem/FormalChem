# `NuclearAndRadiochemistry`

> Part of the [domain catalogue](README.md); this page is English-only — the catalogue index is mirrored in [`../zh-CN/domains/README.md`](../zh-CN/domains/README.md).

<!-- generated:domain-summary:NuclearAndRadiochemistry:begin -->
21 proved entries; 340 kernel-verified theorems in the `NuclearAndRadiochemistry` namespace.
<!-- generated:domain-summary:NuclearAndRadiochemistry:end -->

<!-- generated:domain-table:NuclearAndRadiochemistry:begin -->
| Entry | Module | Verified theorems | Audited declarations | Content |
|---|---|---:|---:|---|
| `M3-DecayChains` | `ChemPaperLib/NuclearAndRadiochemistry/DecayChains.lean` | 23 | 0 | Explicit Bateman solutions for a parent, one radioactive daughter and the stable terminal daughter (distinct and equal rate cases), non-negativity, total-nuclide conservation for the serial chain, daughter peak and activity-ratio results, transient and secular equilibrium limits |
| `M3-IsotopeAndStability` | `ChemPaperLib/NuclearAndRadiochemistry/IsotopeAndStability.lean` | 18 | 0 | Bethe–Weizsäcker isobaric mass as a strictly convex quadratic in $Z$ with a unique most-stable charge; Rayleigh fractionation $R/R_0 = f^{\alpha-1}$ with sign-governed monotonicity; harmonic zero-point kinetic isotope effect $k_H/k_D > 1$ with high-temperature limit $\omega_H/\omega_D$ |
| `M4-W2-RadiocarbonDating` | `ChemPaperLib/NuclearAndRadiochemistry/RadiocarbonDating.lean` | 16 | 0 | Radiocarbon activity decay, age recovered as the mean life times a log activity-ratio with the half-life special case, the calibration-curve plateau that breaks injectivity, and linear propagation of age uncertainty |
| `M4-W7-PositronAnnihilationPairProduction` | `ChemPaperLib/NuclearAndRadiochemistry/PositronAnnihilationPairProduction.lean` | 16 | 0 | Positron annihilation and pair production thresholds |
| `M4-W7-RadiationAttenuation` | `ChemPaperLib/NuclearAndRadiochemistry/RadiationAttenuation.lean` | 16 | 0 | Exponential attenuation, half-value layers and mean free path |
| `M4-W7-RadiationDoseShielding` | `ChemPaperLib/NuclearAndRadiochemistry/RadiationDoseShielding.lean` | 16 | 0 | Radiation dose quantities and shielding estimators |
| `M4-W7-RadiochemicalYield` | `ChemPaperLib/NuclearAndRadiochemistry/RadiochemicalYield.lean` | 16 | 0 | Radiochemical yield, carrier and specific activity |
| `M4-W13-BetaDecayEnergetics` | `ChemPaperLib/NuclearAndRadiochemistry/BetaDecayEnergetics.lean` | 16 | 0 | Beta-decay energetics and the competition with electron capture |
| `M4-W13-ComptonScatteringKinematics` | `ChemPaperLib/NuclearAndRadiochemistry/ComptonScatteringKinematics.lean` | 16 | 0 | Compton scattering kinematics and energy transfer |
| `M4-W13-NuclearFissionEnergetics` | `ChemPaperLib/NuclearAndRadiochemistry/NuclearFissionEnergetics.lean` | 16 | 0 | Fission energetics and the fissility parameter |
| `M4-W13-RadioactiveCountingStatistics` | `ChemPaperLib/NuclearAndRadiochemistry/RadioactiveCountingStatistics.lean` | 16 | 0 | Counting statistics and dead-time models in radioactivity measurement |
| `M4-W4-ReactionQValueThreshold` | `ChemPaperLib/NuclearAndRadiochemistry/ReactionQValueThreshold.lean` | 16 | 0 | Reaction Q values, thresholds and centre-of-mass energy |
| `M4-W14-NeutronActivationAnalysis` | `ChemPaperLib/NuclearAndRadiochemistry/NeutronActivationAnalysis.lean` | 16 | 0 | Neutron activation analysis and saturation factors |
| `M4-W14-IsochronDating` | `ChemPaperLib/NuclearAndRadiochemistry/IsochronDating.lean` | 16 | 0 | Isochron dating and age extraction from isotope ratios |
| `M4-W14-DecayHeat` | `ChemPaperLib/NuclearAndRadiochemistry/DecayHeat.lean` | 16 | 0 | Decay heat after shutdown and the Way-Wigner approximation |
| `M4-W14-FissionProductYields` | `ChemPaperLib/NuclearAndRadiochemistry/FissionProductYields.lean` | 15 | 0 | Fission product yields: normalisation and mass distribution |
| `M4-W15-BetheWeizsackerMassFormula` | `ChemPaperLib/NuclearAndRadiochemistry/BetheWeizsackerMassFormula.lean` | 15 | 0 | The Bethe-Weizsacker semi-empirical mass formula and beta stability |
| `M4-W18-AlphaDecayGamowTheory` | `ChemPaperLib/NuclearAndRadiochemistry/AlphaDecayGamowTheory.lean` | 15 | 0 | Alpha decay and the Gamow tunnelling theory |
| `M4-W18-DeuteronBoundState` | `ChemPaperLib/NuclearAndRadiochemistry/DeuteronBoundState.lean` | 16 | 0 | The deuteron as a square-well bound state |
| `M4-W18-NuclearShellModel` | `ChemPaperLib/NuclearAndRadiochemistry/NuclearShellModel.lean` | 15 | 0 | Nuclear shell model and the magic numbers |
| `M4-W18-MossbauerRecoilFreeFraction` | `ChemPaperLib/NuclearAndRadiochemistry/MossbauerRecoilFreeFraction.lean` | 15 | 0 | Recoil energy and the Mossbauer recoilless fraction |
<!-- generated:domain-table:NuclearAndRadiochemistry:end -->

*Assumptions.* Each decay is first-order with a constant positive rate and produces exactly one nucleus of the next species; the chain is closed, with no activation or external source. The mass formula is the smooth spherical liquid drop with pairing deliberately omitted. The uniqueness statements quantify over real $Z$, where the minimizer is unique; an accompanying integer result locates the integral minimum at the floor or ceiling of that charge, so adjacent integers may tie. Rayleigh fractionation assumes instantaneous equilibrium and a constant positive fractionation factor. The KIE result uses the full single-mode harmonic partition function including zero-point energy, with spectator modes cancelling.

*Remaining catalog targets.* **None.** The three remaining Version 1 targets in this domain—one-group neutron diffusion and criticality, point kinetics with delayed neutrons and the inhour equation, and isotope separation factors and cascade enrichment—concern nuclear reactor criticality and isotope-cascade enrichment. They are marked **out of scope** for the open chemistry foundation catalog, which is why [`catalog/domains/NuclearAndRadiochemistry.yaml`](../../catalog/domains/NuclearAndRadiochemistry.yaml) carries no active entries. With that the Version 1 catalog is closed across all 20 domains (see [`catalog/README.md`](../../catalog/README.md)).
