# `EnvironmentalAndGeochemistry`

> Part of the [domain catalogue](README.md); this page is English-only — the catalogue index is mirrored in [`../zh-CN/domains/README.md`](../zh-CN/domains/README.md).

<!-- generated:domain-summary:EnvironmentalAndGeochemistry:begin -->
23 proved entries; 454 kernel-verified theorems in the `EnvironmentalAndGeochemistry` namespace.
<!-- generated:domain-summary:EnvironmentalAndGeochemistry:end -->

<!-- generated:domain-table:EnvironmentalAndGeochemistry:begin -->
| Entry | Module | Verified theorems | Audited declarations | Content |
|---|---|---:|---:|---|
| `M3-AquaticAndPourbaix` | `ChemPaperLib/EnvironmentalAndGeochemistry/AquaticAndPourbaix.lean` | 21 | 0 | Pourbaix predominance domains as intersections of affine half-spaces with continuity and overlap structure, water stability window with the shared Nernst slope, carbonate Bjerrum speciation simplex with alkalinity conservation and Revelle buffer factor |
| `M3-AtmosphericAndBoxModels` | `ChemPaperLib/EnvironmentalAndGeochemistry/AtmosphericAndBoxModels.lean` | 23 | 0 | Leighton $\mathrm{NO}_x$–$\mathrm{O}_3$ photostationary state, Chapman ozone balance with exact quadratic and square-root approximation plus a neglect criterion, and open linear Metzler box models with unique steady state and residence-time identity $\tau = \mathbf{1}^\top M^*/F_{\mathrm{in}}$ |
| `M4-W2-IsotopeMixing` | `ChemPaperLib/EnvironmentalAndGeochemistry/IsotopeMixing.lean` | 16 | 0 | Delta-notation isotope ratios as an affine map, two-endmember mass balance conserving total amount, the exact isotopic composition of a mixture, and recovery of the mixing fraction from a measured delta |
| `M4-W5-DarcyFlow` | `ChemPaperLib/EnvironmentalAndGeochemistry/DarcyFlow.lean` | 16 | 0 | Darcy's law and one-dimensional groundwater flow |
| `M4-W7-SolubilityProduct` | `ChemPaperLib/EnvironmentalAndGeochemistry/SolubilityProduct.lean` | 16 | 0 | Solubility product and common-ion precipitation |
| `M4-W10-PhotolysisRate` | `ChemPaperLib/EnvironmentalAndGeochemistry/PhotolysisRate.lean` | 16 | 0 | Photolysis rates from actinic flux and quantum yields |
| `M4-W10-RadiativeForcing` | `ChemPaperLib/EnvironmentalAndGeochemistry/RadiativeForcing.lean` | 16 | 0 | Logarithmic radiative forcing by greenhouse gases |
| `M4-W9-GeothermalConduction` | `ChemPaperLib/EnvironmentalAndGeochemistry/GeothermalConduction.lean` | 15 | 0 | Steady geothermal heat conduction |
| `M4-W13-LiebigMinimum` | `ChemPaperLib/EnvironmentalAndGeochemistry/LiebigMinimum.lean` | 16 | 0 | Liebig's law of the minimum |
| `M4-W9-MetalSpeciation` | `ChemPaperLib/EnvironmentalAndGeochemistry/MetalSpeciation.lean` | 16 | 0 | Metal-ligand speciation and conditional formation constants |
| `M4-W13-PhaseBoundaryClapeyron` | `ChemPaperLib/EnvironmentalAndGeochemistry/PhaseBoundaryClapeyron.lean` | 16 | 0 | Clapeyron equation for phase boundaries |
| `M5-W20-ContaminantTransport` | `ChemPaperLib/EnvironmentalAndGeochemistry/ContaminantTransport.lean` | 23 | 0 | Retardation of contaminants in advective-dispersive transport |
| `M5-W20-MineralDissolution` | `ChemPaperLib/EnvironmentalAndGeochemistry/MineralDissolution.lean` | 25 | 0 | Transition-state theory of mineral dissolution |
| `M5-W20-FugacityModel` | `ChemPaperLib/EnvironmentalAndGeochemistry/FugacityModel.lean` | 17 | 0 | Equilibrium fugacity partitioning among environmental compartments |
| `M5-W21-TransientDiffusion` | `ChemPaperLib/EnvironmentalAndGeochemistry/TransientDiffusion.lean` | 25 | 0 | Transient diffusion from a finite source |
| `M5-W22-DepositionVelocity` | `ChemPaperLib/EnvironmentalAndGeochemistry/DepositionVelocity.lean` | 18 | 0 | Dry deposition velocity and pollutant removal |
| `M5-W22-GasParticlePartitioning` | `ChemPaperLib/EnvironmentalAndGeochemistry/GasParticlePartitioning.lean` | 23 | 0 | Gas-particle partitioning of semivolatile organics |
| `M5-W24-KohlerActivation` | `ChemPaperLib/EnvironmentalAndGeochemistry/KohlerActivation.lean` | 19 | 0 | Kohler theory of cloud droplet activation |
| `M5-W28-Bioaccumulation` | `ChemPaperLib/EnvironmentalAndGeochemistry/Bioaccumulation.lean` | 19 | 0 | Bioaccumulation and biomagnification factors |
| `M5-W29-SurfaceComplexation` | `ChemPaperLib/EnvironmentalAndGeochemistry/SurfaceComplexation.lean` | 28 | 0 | Surface complexation and pH-dependent surface charge |
| `M5-W29-StreeterPhelps` | `ChemPaperLib/EnvironmentalAndGeochemistry/StreeterPhelps.lean` | 29 | 0 | Streeter-Phelps oxygen sag in rivers |
| `M5-W29-SilicateWeathering` | `ChemPaperLib/EnvironmentalAndGeochemistry/SilicateWeathering.lean` | 27 | 0 | Silicate weathering thermostat |
| `M5-W31-GaussianPlume` | `ChemPaperLib/EnvironmentalAndGeochemistry/GaussianPlume.lean` | 14 | 0 | Gaussian plume dispersion from a continuous source |
<!-- generated:domain-table:EnvironmentalAndGeochemistry:end -->

*Assumptions.* Pourbaix coordinates are $(E_h, \mathrm{pH})$; at fixed oxidation and coordination state each species has affine free energy, equilibrium is the global minimum over a finite species family, and kinetic metastability is ignored, so a domain may be empty or unbounded. At unit activities the hydrogen and oxygen boundaries share the slope $-RT\ln 10/F$. The carbonate system is closed and dilute with unit activity coefficients and positive dissociation constants. Atmospheric models use steady photochemical balance, ideal gases, uniform temperature and photolysis rates, negligible transport; the Leighton balance absorbs the $\mathrm{O} + \mathrm{NO}_2 \to \mathrm{NO} + \mathrm{O}_2$ branch. Box models are well mixed with constant nonnegative sources, first-order exchange and outflow, time-independent coefficients, no chemistry, and outflow reachability from every compartment.

*Remaining catalog targets.* **None.** Every Version 1 catalog module in this domain has graduated into `ChemPaperLib/`; the Version 1 foundation catalog is closed across all 20 domains (see [`catalog/README.md`](../../catalog/README.md)). Future depth beyond Version 1 is tracked in [`ROADMAP.md`](../../ROADMAP.md).
