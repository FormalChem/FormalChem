# `Thermodynamics`

> Part of the [domain catalogue](README.md); this page is English-only — the catalogue index is mirrored in [`../zh-CN/domains/README.md`](../zh-CN/domains/README.md).

<!-- generated:domain-summary:Thermodynamics:begin -->
22 proved entries; 532 kernel-verified theorems; 1 statement-audited entries carrying 2 audited declarations in the `Thermodynamics` namespace.
<!-- generated:domain-summary:Thermodynamics:end -->

<!-- generated:domain-table:Thermodynamics:begin -->
| Entry | Module | Verified theorems | Audited declarations | Content |
|---|---|---:|---:|---|
| `M2-ThermoBridge` | `FormalChem/Thermodynamics/StoichiometryBridge.lean` | 6 | 0 | Internal, reservoir and electron-exchange blocks connected to `Foundations.Stoichiometry`; block-flux identities, full-system element conservation, closed-system reduction |
| `M2-LiebYngvason` | `FormalChem/Thermodynamics/LiebYngvason.lean` | 18 | 0 | Manifold-free Lieb–Yngvason adiabatic order and scaling for one system and its finite positively scaled products; existence, additivity, extensivity and affine uniqueness of entropy (Lieb–Yngvason §II, Theorem 2.2) |
| `CMP-OnsagerReciprocity` | `ComparatorChallenges/OnsagerReciprocity.lean` | 0 | 2 | `statement_audited`. At a detailed-balanced equilibrium the linearised mass-action Jacobian is symmetric up to a positive diagonal weighting, so the Onsager matrix $L = -J\,\mathrm{diag}(c)$ is symmetric |
| `Conjecture-PhaseEq-NRTL-Wilson` | `Conjectures/PhaseEqThermo` | 106 | 0 | A strict convexity criterion for the general $n$-component NRTL Gibbs energy, with Wilson, Tsuboka–Katayama and regular-solution companions |
| `M4-W5-ClausiusInequality` | `FormalChem/Thermodynamics/ClausiusInequality.lean` | 16 | 0 | Clausius inequality and entropy increase in isolated systems |
| `M4-W6-FirstLawCycle` | `FormalChem/Thermodynamics/FirstLawCycle.lean` | 16 | 0 | First law, cyclic processes and path independence of internal energy |
| `M4-W8-Thermochemistry` | `FormalChem/Thermodynamics/Thermochemistry.lean` | 16 | 0 | Hess's law and Kirchhoff's law for reaction enthalpies |
| `M4-W9-VanDerWaals` | `FormalChem/Thermodynamics/VanDerWaals.lean` | 16 | 0 | Van der Waals equation, critical point and corresponding states |
| `M5-W19-HeatCapacityRelations` | `FormalChem/Thermodynamics/HeatCapacityRelations.lean` | 17 | 0 | Heat capacity relations and the isothermal compressibility identity |
| `M5-W21-CarnotTheorems` | `FormalChem/Thermodynamics/CarnotTheorems.lean` | 23 | 0 | Carnot bound for cyclic heat engines with arbitrary working substance |
| `M5-W21-ColligativeProperties` | `FormalChem/Thermodynamics/ColligativeProperties.lean` | 25 | 0 | Colligative properties from equality of solvent chemical potential |
| `M5-W22-EntropyProduction` | `FormalChem/Thermodynamics/EntropyProduction.lean` | 31 | 0 | Local entropy production and the minimum entropy production principle |
| `M5-W24-MaxwellConstruction` | `FormalChem/Thermodynamics/MaxwellConstruction.lean` | 23 | 0 | Maxwell equal-area construction and coexistence of liquid and vapour |
| `M5-W24-VirialExpansion` | `FormalChem/Thermodynamics/VirialExpansion.lean` | 24 | 0 | Virial equation of state and the second virial coefficient |
| `M5-W24-JouleThomson` | `FormalChem/Thermodynamics/JouleThomson.lean` | 20 | 0 | Joule-Thomson expansion and the inversion curve |
| `M5-W25-CaratheodoryIntegrability` | `FormalChem/Thermodynamics/CaratheodoryIntegrability.lean` | 47 | 0 | Caratheodory integrability: 3D Frobenius necessary condition, special-form integrating factors, and composite-system obstruction/uniqueness |
| `M5-W25-GibbsAdsorption` | `FormalChem/Thermodynamics/GibbsAdsorption.lean` | 18 | 0 | Gibbs adsorption isotherm and surface excess |
| `M5-W27-LeChatelierBraun` | `FormalChem/Thermodynamics/LeChatelierBraun.lean` | 20 | 0 | Le Chatelier-Braun response of stable equilibria |
| `M5-W29-ThirdLawNernst` | `FormalChem/Thermodynamics/ThirdLawNernst.lean` | 19 | 0 | Nernst heat theorem, third law and unattainability of absolute zero |
| `M5-W31-OsmoticVirial` | `FormalChem/Thermodynamics/OsmoticVirial.lean` | 16 | 0 | Osmotic virial expansion and the McMillan-Mayer second coefficient |
| `M5-W31-OnsagerReciprocity` | `FormalChem/Thermodynamics/OnsagerReciprocity.lean` | 18 | 0 | Onsager reciprocal relations from microscopic reversibility |
| `M5-W31-MaximumWork` | `FormalChem/Thermodynamics/MaximumWork.lean` | 21 | 0 | Maximum work theorem, availability and exergy |
| `M5-W34-DeDonderAffinity` | `FormalChem/Thermodynamics/DeDonderAffinity.lean` | 16 | 0 | De Donder affinity and entropy production of chemical reactions |
<!-- generated:domain-table:Thermodynamics:end -->

*Assumptions.* The Lieb–Yngvason development is axiomatic: comparability and scaling are hypotheses, not consequences of a manifold model. `LegendreStability` needs convexity and lower semicontinuity for biconjugate recovery and smoothness for classical second-order statements. `GibbsPhaseRule` assumes a strictly differentiable residual whose joint derivative is surjective, which is what makes the implicit-function parametrization—and therefore the phase rule—local rather than global. `M1-A3` assumes a finite reaction network with positive rates and an entropy-production functional.

*Remaining catalog targets.* **None.** Every Version 1 catalog module in this domain has graduated into [`ChemPaperLib/`](https://github.com/FormalChem/FormalChem/tree/v0.4.0/ChemPaperLib); the Version 1 foundation catalog is closed across all 20 domains (see [`catalog/README.md`](../../catalog/README.md)). Future depth beyond Version 1 is tracked in [`ROADMAP.md`](../../roadmap/ROADMAP.md).
