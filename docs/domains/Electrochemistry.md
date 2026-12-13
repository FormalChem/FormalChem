# `Electrochemistry`

> Part of the [domain catalogue](README.md); this page is English-only — the catalogue index is mirrored in [`../zh-CN/domains/README.md`](../zh-CN/domains/README.md).

<!-- generated:domain-summary:Electrochemistry:begin -->
27 proved entries; 772 kernel-verified theorems; 1 statement-audited entries carrying 2 audited declarations in the `Electrochemistry` namespace.
<!-- generated:domain-summary:Electrochemistry:end -->

<!-- generated:domain-table:Electrochemistry:begin -->
| Entry | Module | Verified theorems | Audited declarations | Content |
|---|---|---:|---:|---|
| `M1-A1` | `Papers/ElectrocatalysisHER_OER` | 8 | 0 | Volmer–Heyrovsky–Tafel HER and four-step OER surface networks: 2D-to-1D reduction, unique NESS with exponential convergence, and—for nonzero overpotential and a thermodynamically consistent parameter set—nonzero current with positive entropy production; a zero-current non-Wegscheider counterexample; polarization strict monotonicity for HER; OER monotonicity, or negative differential conductance, depending on whether transfer coefficients lie in $[0,1]$ |
| `M1-ButlerVolmer` | `ChemPaperLib/Electrochemistry/ButlerVolmer.lean` | 4 | 0 | Potential-coupled elementary electron-transfer rates, positivity, thermodynamic ratio identities |
| `M3-Marcus` | `ChemPaperLib/Electrochemistry/Marcus.lean` | 25 | 0 | Diabatic parabolas with equal force constant, reorganization energy $\lambda$, crossing-point barrier $\Delta G^\ddagger = \frac{(\lambda + \Delta G^\circ)^2}{4\lambda}$, inverted-region monotonicity, and the cross relation (Marcus, Rev. Mod. Phys. 65 (1993) 599–610) |
| `M4-A4` | `Papers/ElectrocatalysisScalingWall` | 21 | 0 | Thermodynamic scaling wall for the four-electron OER/ORR cycle: the linear scaling relation plus cycle closure pin two disjoint pairs of step energies, their means bound the limiting step and hence the theoretical overpotential, an explicit family attains the bound, and the wall vanishes exactly at a critical scaling intercept |
| `Conjecture-ElectrocatalysisGlobalLimits` | `Conjectures/ElectrocatalysisGlobalLimits` | 51 | 0 | Strict global kinetic–thermodynamic limits in nonequilibrium multi-step electrocatalysis |
| `CMP-NernstPlanckEquilibrium` | `ComparatorChallenges/NernstPlanckEquilibrium.lean` | 0 | 2 | `statement_audited`. For one species in a one-dimensional cell, the zero-flux ODE implies the Boltzmann profile $c(x) = c(0)\,e^{-\kappa z(\phi(x)-\phi(0))}$; 2 audited declarations, one general target and one witness |
| `M4-W1-NernstEquation` | `ChemPaperLib/Electrochemistry/NernstEquation.lean` | 23 | 0 | Nernst equation, its relation to the equilibrium constant, and Gibbs temperature–pressure coefficients |
| `M4-W3-TafelKinetics` | `ChemPaperLib/Electrochemistry/TafelKinetics.lean` | 16 | 0 | Tafel asymptotics of electrode kinetics: the net anodic current as a forward-scaled current with a negligible reverse branch, an affine Tafel log whose slope is set by the transfer coefficient, and a constant decade shift of the Tafel line |
| `Electrochemistry-TafelIdentifiability` | `ChemPaperLib/Electrochemistry/TafelIdentifiability` | 240 | 0 | Mechanistic non-uniqueness of Tafel slopes: the local Tafel slope as a decade voltage over an apparent transfer coefficient, an explicit assumption ledger across five kinetic model families, identifiability-breaking observables and evidence bounds, with a bilingual survey |
| `M4-W5-ElectrochemicalPotential` | `ChemPaperLib/Electrochemistry/ElectrochemicalPotential.lean` | 16 | 0 | Electrochemical potential and phase equilibria |
| `M4-W6-CellEfficiency` | `ChemPaperLib/Electrochemistry/CellEfficiency.lean` | 16 | 0 | Voltage, faradaic and energy efficiency of electrochemical cells |
| `M4-W6-FaradayLaws` | `ChemPaperLib/Electrochemistry/FaradayLaws.lean` | 16 | 0 | Faraday's laws of electrolysis |
| `M4-W9-DebyeHuckelActivity` | `ChemPaperLib/Electrochemistry/DebyeHuckelActivity.lean` | 16 | 0 | Debye-Huckel activity coefficients and ionic strength |
| `M4-W12-OverpotentialDecomposition` | `ChemPaperLib/Electrochemistry/OverpotentialDecomposition.lean` | 16 | 0 | Decomposition of cell overpotential |
| `M4-W12-BatteryThermodynamics` | `ChemPaperLib/Electrochemistry/BatteryThermodynamics.lean` | 15 | 0 | Open-circuit voltage and entropy of electrochemical cells |
| `M4-W12-CorrosionMixedPotential` | `ChemPaperLib/Electrochemistry/CorrosionMixedPotential.lean` | 16 | 0 | Mixed-potential theory of corrosion |
| `M4-W16-RandlesSevcik` | `ChemPaperLib/Electrochemistry/RandlesSevcik.lean` | 15 | 0 | Randles-Sevcik peak current for reversible voltammetry |
| `M5-W19-NernstPlanck` | `ChemPaperLib/Electrochemistry/NernstPlanck.lean` | 24 | 0 | Nernst-Planck transport and transport numbers |
| `M5-W19-GouyChapman` | `ChemPaperLib/Electrochemistry/GouyChapman.lean` | 23 | 0 | Gouy-Chapman diffuse layer and Grahame equation |
| `M5-W22-DonnanEquilibrium` | `ChemPaperLib/Electrochemistry/DonnanEquilibrium.lean` | 22 | 0 | Donnan membrane equilibrium |
| `M5-W24-KohlrauschConductivity` | `ChemPaperLib/Electrochemistry/KohlrauschConductivity.lean` | 18 | 0 | Kohlrausch law and the Debye-Huckel-Onsager limiting law |
| `M5-W24-WarburgImpedance` | `ChemPaperLib/Electrochemistry/WarburgImpedance.lean` | 21 | 0 | Warburg impedance of semi-infinite diffusion |
| `M5-W26-LimitingCurrent` | `ChemPaperLib/Electrochemistry/LimitingCurrent.lean` | 25 | 0 | Diffusion-limited current and the mass-transfer coefficient |
| `M5-W28-LiquidJunction` | `ChemPaperLib/Electrochemistry/LiquidJunction.lean` | 28 | 0 | Liquid junction potential and the Henderson approximation |
| `M5-W30-PorousElectrodeImpedance` | `ChemPaperLib/Electrochemistry/PorousElectrodeImpedance.lean` | 29 | 0 | de Levie transmission-line impedance of porous electrodes |
| `M5-W33-CottrellResponse` | `ChemPaperLib/Electrochemistry/CottrellResponse.lean` | 23 | 0 | Cottrell current for a potential step |
| `M5-W33-RotatingDisk` | `ChemPaperLib/Electrochemistry/RotatingDisk.lean` | 23 | 0 | Rotating disk electrode and the Levich equation |
| `M5-W37-SandEquation` | `ChemPaperLib/Electrochemistry/SandEquation.lean` | 22 | 0 | Sand equation for chronopotentiometry |
<!-- generated:domain-table:Electrochemistry:end -->

*Assumptions.* Marcus uses the zero-coupling diabatic approximation with a common positive force constant and an arithmetic-mean reorganization energy; the cross relation additionally assumes a geometric-mean prefactor. HER assumes an inward-flux rate condition and site conservation; the nonzero-current result additionally assumes $\eta \ne 0$ and `p.ThermodynamicallyConsistent`. OER assumes positive rate constants on the four-step cycle, with the monotonicity dichotomy controlled by the transfer coefficients $\alpha_i$. The scaling-wall suite assumes the linear relation $\Delta G_{\mathrm{OOH}} = \Delta G_{\mathrm{OH}} + c$ along the four-electron cycle at equilibrium potential $U$; its bounds concern limiting-step energies and theoretical overpotentials, and a parameter family attains them.

*Remaining catalog targets.* **None.** Every Version 1 catalog module in this domain has graduated into `ChemPaperLib/`; the Version 1 foundation catalog is closed across all 20 domains (see [`catalog/README.md`](../../catalog/README.md)). Future depth beyond Version 1 is tracked in [`ROADMAP.md`](../../ROADMAP.md).
