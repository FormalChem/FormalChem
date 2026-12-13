# `ChemicalEngineering`

> Part of the [domain catalogue](README.md); this page is English-only — the catalogue index is mirrored in [`../zh-CN/domains/README.md`](../zh-CN/domains/README.md).

<!-- generated:domain-summary:ChemicalEngineering:begin -->
24 proved entries; 471 kernel-verified theorems in the `ChemicalEngineering` namespace.
<!-- generated:domain-summary:ChemicalEngineering:end -->

<!-- generated:domain-table:ChemicalEngineering:begin -->
| Entry | Module | Verified theorems | Audited declarations | Content |
|---|---|---:|---:|---|
| `M3-Reactors` | `ChemPaperLib/ChemicalEngineering/Reactors.lean` | 14 | 0 | PFR versus CSTR residence-time dominance for strictly increasing positive rate laws, $N$-CSTR cascade monotonicity, first-order tank series; Semenov steady states with the critical Frank-Kamenetskii tangency $\psi_c = 1/e$ |
| `M3-Transport` | `ChemPaperLib/ChemicalEngineering/Transport.lean` | 12 | 0 | Thiele modulus and internal effectiveness factor for slab $(\tanh\phi)/\phi$ and sphere geometries: bounds, strict decrease, small- and large-modulus asymptotics |
| `M3-Separations` | `ChemPaperLib/ChemicalEngineering/Separations.lean` | 21 | 0 | Fenske minimum stages at total reflux, Kremser absorption recovery for a finite stage count, atom economy and E-factor material-efficiency bounds |
| `M4-W1-HeatExchangerLMTD` | `ChemPaperLib/ChemicalEngineering/HeatExchangerLMTD.lean` | 24 | 0 | Logarithmic-mean temperature-difference bounds, monotonicity and exchanger-area identities |
| `M4-W3-HagenPoiseuille` | `ChemPaperLib/ChemicalEngineering/HagenPoiseuille.lean` | 16 | 0 | The parabolic Hagen–Poiseuille velocity profile as the unique radial-ODE solution with no-slip walls, the quartic radius dependence of flow rate, the mean velocity, and wall shear |
| `M4-W5-FickDiffusion` | `ChemPaperLib/ChemicalEngineering/FickDiffusion.lean` | 16 | 0 | Fick's law and steady one-dimensional diffusion |
| `M4-W5-HenryLaw` | `ChemPaperLib/ChemicalEngineering/HenryLaw.lean` | 16 | 0 | Henry's law and phase distribution coefficients |
| `M4-W5-ReactionEnthalpy` | `ChemPaperLib/ChemicalEngineering/ReactionEnthalpy.lean` | 16 | 0 | Kirchhoff law and Hess law for reaction enthalpies |
| `M4-W6-ConversionSelectivity` | `ChemPaperLib/ChemicalEngineering/ConversionSelectivity.lean` | 16 | 0 | Conversion, yield and selectivity relations |
| `M4-W9-ResidenceTimeDistribution` | `ChemPaperLib/ChemicalEngineering/ResidenceTimeDistribution.lean` | 16 | 0 | Residence time distributions of ideal reactors |
| `M4-W11-EffectivenessNTU` | `ChemPaperLib/ChemicalEngineering/EffectivenessNTU.lean` | 16 | 0 | Effectiveness-NTU relations for heat exchangers |
| `M4-W11-ErgunPackedBed` | `ChemPaperLib/ChemicalEngineering/ErgunPackedBed.lean` | 16 | 0 | Ergun equation for flow through packed beds |
| `M4-W12-ConsecutiveReactions` | `ChemPaperLib/ChemicalEngineering/ConsecutiveReactions.lean` | 16 | 0 | Optimal time in consecutive first-order reactions |
| `M4-W12-EquilibriumConversion` | `ChemPaperLib/ChemicalEngineering/EquilibriumConversion.lean` | 16 | 0 | Equilibrium conversion for reversible reactions |
| `M4-W16-PinchAnalysis` | `ChemPaperLib/ChemicalEngineering/PinchAnalysis.lean` | 15 | 0 | Pinch analysis targets for heat exchanger networks |
| `M5-W19-BubbleDewPoint` | `ChemPaperLib/ChemicalEngineering/BubbleDewPoint.lean` | 17 | 0 | Bubble and dew points of ideal mixtures |
| `M5-W22-FilmTheory` | `ChemPaperLib/ChemicalEngineering/FilmTheory.lean` | 18 | 0 | Two-film theory and overall mass-transfer coefficients |
| `M5-W22-DryingKinetics` | `ChemPaperLib/ChemicalEngineering/DryingKinetics.lean` | 24 | 0 | Constant-rate and falling-rate drying periods |
| `M5-W24-AdiabaticReactor` | `ChemPaperLib/ChemicalEngineering/AdiabaticReactor.lean` | 15 | 0 | Adiabatic energy balance and steady-state multiplicity |
| `M5-W24-AxialDispersion` | `ChemPaperLib/ChemicalEngineering/AxialDispersion.lean` | 20 | 0 | Axial dispersion model and its residence time variance |
| `M5-W24-MembraneSeparation` | `ChemPaperLib/ChemicalEngineering/MembraneSeparation.lean` | 24 | 0 | Solution-diffusion model of membrane gas separation |
| `M5-W26-McCabeThiele` | `ChemPaperLib/ChemicalEngineering/McCabeThiele.lean` | 56 | 0 | McCabe-Thiele stage construction |
| `M5-W27-FlashCalculation` | `ChemPaperLib/ChemicalEngineering/FlashCalculation.lean` | 22 | 0 | Rachford-Rice flash equation |
| `M5-W33-UnderwoodReflux` | `ChemPaperLib/ChemicalEngineering/UnderwoodReflux.lean` | 29 | 0 | Underwood equations for minimum reflux |
<!-- generated:domain-table:ChemicalEngineering:end -->

*Assumptions.* Reactors assume constant volumetric flow, no pressure drop or temperature gradient, ideal plug flow or complete mixing, and a positive strictly increasing consumption rate on the operating interval. The Semenov model uses a lumped heat capacity, one zero-order Arrhenius source, linear Newton cooling and the Frank-Kamenetskii linearization in the exponent. Transport assumes isothermal first-order reaction with constant diffusivity, Fickian quasi-steady diffusion, no external mass-transfer resistance, and a strictly positive Thiele modulus. Separations assume ideal stages and constant molar flow. Fenske additionally assumes constant relative volatility $\alpha > 1$ and total reflux; Kremser works at a finite positive absorption factor $A = L/(mV)$ with a dilute solute, a linear equilibrium relation and a solute-free entering solvent, or concentrations measured relative to inlet equilibrium.

*Remaining catalog targets.* **None.** Every Version 1 catalog module in this domain has graduated into `ChemPaperLib/`; the Version 1 foundation catalog is closed across all 20 domains (see [`catalog/README.md`](../../catalog/README.md)). Future depth beyond Version 1 is tracked in [`ROADMAP.md`](../../ROADMAP.md).

---
