# `Thermodynamics`

> Part of the [domain catalogue](README.md); this page is English-only — the catalogue index is mirrored in [`../zh-CN/domains/README.md`](../zh-CN/domains/README.md).

<!-- generated:domain-summary:Thermodynamics:begin -->
34 proved entries; 720 kernel-verified theorems; 1 statement-audited entries carrying 2 audited declarations in the `Thermodynamics` namespace.
<!-- generated:domain-summary:Thermodynamics:end -->

<!-- generated:domain-table:Thermodynamics:begin -->
| Entry | Module | Verified theorems | Audited declarations | Content |
|---|---|---:|---:|---|
| `M1-A3` | `ChemPaperLib/Thermodynamics/OpenThermodynamics.lean` | 8 | 0 | Non-negativity and vanishing characterization of entropy production, cycle affinities, Wegscheider closed-loop identities, entropy and free-energy balances |
| `M2-ThermoBridge` | `ChemPaperLib/Thermodynamics/StoichiometryBridge.lean` | 6 | 0 | Internal, reservoir and electron-exchange blocks connected to `Foundations.Stoichiometry`; block-flux identities, full-system element conservation, closed-system reduction |
| `M2-LiebYngvason` | `ChemPaperLib/Thermodynamics/LiebYngvason.lean` | 18 | 0 | Manifold-free Lieb–Yngvason adiabatic order and scaling for one system and its finite positively scaled products; existence, additivity, extensivity and affine uniqueness of entropy (Lieb–Yngvason §II, Theorem 2.2) |
| `M2-LegendreStability` | `ChemPaperLib/Thermodynamics/LegendreStability.lean` | 10 | 0 | Partial Legendre–Fenchel transforms giving $F$ and $G$, biconjugate recovery, concavity in $(T,p)$, convexity in $(V,n)$, $C_V \ge 0$, strict pressure monotonicity, $\kappa_T > 0$ with local inversion |
| `M2-GibbsDuhem` | `ChemPaperLib/Thermodynamics/GibbsDuhem.lean` | 7 | 0 | Euler homogeneity on open cones, Fréchet derivatives of internal energy, bilinear and differential Gibbs–Duhem relations, open-system free-energy derivative adapter |
| `M2-GibbsPhaseRule` | `ChemPaperLib/Thermodynamics/GibbsPhaseRule.lean` | 17 | 0 | Implicit-function parametrization of the coexistence manifold; reacting phase rule $F + P + r = N + 2$, nonreactive $F = N - P + 2$, triple-point invariance, Gibbs–Duhem phase specialization |
| `CMP-OnsagerReciprocity` | `ComparatorChallenges/OnsagerReciprocity.lean` | 0 | 2 | `statement_audited`. At a detailed-balanced equilibrium the linearised mass-action Jacobian is symmetric up to a positive diagonal weighting, so the Onsager matrix $L = -J\,\mathrm{diag}(c)$ is symmetric |
| `M4-W1-IdealSolutionMixing` | `ChemPaperLib/Thermodynamics/IdealSolutionMixing.lean` | 26 | 0 | Ideal-solution mixing Gibbs energy and entropy, and Raoult-law properties |
| `M4-W3-LeverRule` | `ChemPaperLib/Thermodynamics/LeverRule.lean` | 16 | 0 | Two-phase mass balance: lever fractions that sum to one, lie in the unit interval and recover the phase amounts, with the overall composition inside the phase-composition interval |
| `Conjecture-PhaseEq-NRTL-Wilson` | `Conjectures/PhaseEqThermo` | 106 | 0 | A strict convexity criterion for the general $n$-component NRTL Gibbs energy, with Wilson, Tsuboka–Katayama and regular-solution companions |
| `M4-W5-ClausiusInequality` | `ChemPaperLib/Thermodynamics/ClausiusInequality.lean` | 16 | 0 | Clausius inequality and entropy increase in isolated systems |
| `M4-W5-MaxwellRelations` | `ChemPaperLib/Thermodynamics/MaxwellRelations.lean` | 16 | 0 | Maxwell relations from exactness of thermodynamic differentials |
| `M4-W6-FirstLawCycle` | `ChemPaperLib/Thermodynamics/FirstLawCycle.lean` | 16 | 0 | First law, cyclic processes and path independence of internal energy |
| `M4-W8-Thermochemistry` | `ChemPaperLib/Thermodynamics/Thermochemistry.lean` | 16 | 0 | Hess's law and Kirchhoff's law for reaction enthalpies |
| `M4-W9-ActivityCoefficients` | `ChemPaperLib/Thermodynamics/ActivityCoefficients.lean` | 16 | 0 | Activities, activity coefficients and Henry's law in non-ideal mixtures |
| `M4-W9-VanDerWaals` | `ChemPaperLib/Thermodynamics/VanDerWaals.lean` | 16 | 0 | Van der Waals equation, critical point and corresponding states |
| `M5-W19-HeatCapacityRelations` | `ChemPaperLib/Thermodynamics/HeatCapacityRelations.lean` | 17 | 0 | Heat capacity relations and the isothermal compressibility identity |
| `M5-W20-GibbsHelmholtz` | `ChemPaperLib/Thermodynamics/GibbsHelmholtz.lean` | 12 | 0 | Gibbs-Helmholtz equations for the Helmholtz and Gibbs potentials |
| `M5-W21-CarnotTheorems` | `ChemPaperLib/Thermodynamics/CarnotTheorems.lean` | 23 | 0 | Carnot bound for cyclic heat engines with arbitrary working substance |
| `M5-W21-ColligativeProperties` | `ChemPaperLib/Thermodynamics/ColligativeProperties.lean` | 25 | 0 | Colligative properties from equality of solvent chemical potential |
| `M5-W22-EntropyProduction` | `ChemPaperLib/Thermodynamics/EntropyProduction.lean` | 31 | 0 | Local entropy production and the minimum entropy production principle |
| `M5-W24-MaxwellConstruction` | `ChemPaperLib/Thermodynamics/MaxwellConstruction.lean` | 23 | 0 | Maxwell equal-area construction and coexistence of liquid and vapour |
| `M5-W24-VirialExpansion` | `ChemPaperLib/Thermodynamics/VirialExpansion.lean` | 24 | 0 | Virial equation of state and the second virial coefficient |
| `M5-W24-JouleThomson` | `ChemPaperLib/Thermodynamics/JouleThomson.lean` | 20 | 0 | Joule-Thomson expansion and the inversion curve |
| `M5-W25-CaratheodoryIntegrability` | `ChemPaperLib/Thermodynamics/CaratheodoryIntegrability.lean` | 47 | 0 | Caratheodory integrability and the existence of entropy and absolute temperature |
| `M5-W25-GibbsAdsorption` | `ChemPaperLib/Thermodynamics/GibbsAdsorption.lean` | 18 | 0 | Gibbs adsorption isotherm and surface excess |
| `M5-W26-ChemicalEquilibrium` | `ChemPaperLib/Thermodynamics/ChemicalEquilibrium.lean` | 32 | 0 | Chemical equilibrium, reaction quotient and standard Gibbs energy |
| `M5-W27-LeChatelierBraun` | `ChemPaperLib/Thermodynamics/LeChatelierBraun.lean` | 20 | 0 | Le Chatelier-Braun response of stable equilibria |
| `M5-W29-ThirdLawNernst` | `ChemPaperLib/Thermodynamics/ThirdLawNernst.lean` | 19 | 0 | Nernst heat theorem, third law and unattainability of absolute zero |
| `M5-W31-OsmoticVirial` | `ChemPaperLib/Thermodynamics/OsmoticVirial.lean` | 16 | 0 | Osmotic virial expansion and the McMillan-Mayer second coefficient |
| `M5-W31-OnsagerReciprocity` | `ChemPaperLib/Thermodynamics/OnsagerReciprocity.lean` | 18 | 0 | Onsager reciprocal relations from microscopic reversibility |
| `M5-W31-MaximumWork` | `ChemPaperLib/Thermodynamics/MaximumWork.lean` | 21 | 0 | Maximum work theorem, availability and exergy |
| `M5-W34-VanTHoffEquation` | `ChemPaperLib/Thermodynamics/VanTHoffEquation.lean` | 13 | 0 | Van 't Hoff equation and the temperature response of equilibrium |
| `M5-W34-ClapeyronEquation` | `ChemPaperLib/Thermodynamics/ClapeyronEquation.lean` | 15 | 0 | Clapeyron and Clausius-Clapeyron equations for phase coexistence |
| `M5-W34-DeDonderAffinity` | `ChemPaperLib/Thermodynamics/DeDonderAffinity.lean` | 16 | 0 | De Donder affinity and entropy production of chemical reactions |
<!-- generated:domain-table:Thermodynamics:end -->

*Assumptions.* The Lieb–Yngvason development is axiomatic: comparability and scaling are hypotheses, not consequences of a manifold model. `LegendreStability` needs convexity and lower semicontinuity for biconjugate recovery and smoothness for classical second-order statements. `GibbsPhaseRule` assumes a strictly differentiable residual whose joint derivative is surjective, which is what makes the implicit-function parametrization—and therefore the phase rule—local rather than global. `M1-A3` assumes a finite reaction network with positive rates and an entropy-production functional.

*Remaining catalog targets.* **None.** Every Version 1 catalog module in this domain has graduated into `ChemPaperLib/`; the Version 1 foundation catalog is closed across all 20 domains (see [`catalog/README.md`](../../catalog/README.md)). Future depth beyond Version 1 is tracked in [`ROADMAP.md`](../../ROADMAP.md).
