# `Kinetics`

> Part of the [domain catalogue](README.md); this page is English-only — the catalogue index is mirrored in [`../zh-CN/domains/README.md`](../zh-CN/domains/README.md).

<!-- generated:domain-summary:Kinetics:begin -->
18 proved entries; 429 kernel-verified theorems in the `Kinetics` namespace.
<!-- generated:domain-summary:Kinetics:end -->

<!-- generated:domain-table:Kinetics:begin -->
| Entry | Module | Verified theorems | Audited declarations | Content |
|---|---|---:|---:|---|
| `M2-KineticsBridge` | `FormalChem/Kinetics/StoichiometryBridge.lean` | 7 | 0 | Integer net-stoichiometry mapping into `Foundations.Stoichiometry`; stoichiometric-subspace and rank equality, compatibility-class conservation, rank–nullity |
| `M4-W13-AcidBaseCatalysis` | `FormalChem/Kinetics/AcidBaseCatalysis.lean` | 16 | 0 | General acid-base catalysis and the Bronsted relation |
| `M4-W13-RadicalPolymerization` | `FormalChem/Kinetics/RadicalPolymerization.lean` | 16 | 0 | Radical polymerization kinetics and kinetic chain length |
| `M5-W19-LindemannFalloff` | `FormalChem/Kinetics/LindemannFalloff.lean` | 25 | 0 | Lindemann-Hinshelwood falloff of unimolecular reactions |
| `M5-W20-EnzymeInhibition` | `FormalChem/Kinetics/EnzymeInhibition.lean` | 23 | 0 | Competitive and noncompetitive enzyme inhibition |
| `M5-W21-StochasticSimulation` | `FormalChem/Kinetics/StochasticSimulation.lean` | 41 | 0 | Gillespie stochastic simulation algorithm and the chemical master equation |
| `M5-W22-ParallelReactions` | `FormalChem/Kinetics/ParallelReactions.lean` | 15 | 0 | Parallel competing reactions and product branching selectivity |
| `M5-W22-SecondOrderRateLaws` | `FormalChem/Kinetics/SecondOrderRateLaws.lean` | 23 | 0 | Second-order rate laws and inverse-concentration linearity |
| `M5-W23-SurfaceCatalysis` | `FormalChem/Kinetics/SurfaceCatalysis.lean` | 17 | 0 | Campbell degree of rate control and microkinetic sensitivity summation |
| `M5-W23-KineticIsotopeEffect` | `FormalChem/Kinetics/KineticIsotopeEffect.lean` | 19 | 0 | Bigeleisen kinetic isotope effect theory from transition-state partition functions |
| `M5-W23-ActivationVolume` | `FormalChem/Kinetics/ActivationVolume.lean` | 12 | 0 | Activation volume and the pressure dependence of rate constants |
| `M5-W24-KramersEscape` | `FormalChem/Kinetics/KramersEscape.lean` | 27 | 0 | Kramers escape rate and the friction turnover |
| `M5-W29-RRKMRate` | `FormalChem/Kinetics/RRKMRate.lean` | 20 | 0 | RRKM microcanonical rate and its thermal average |
| `M5-W29-ChainBranching` | `FormalChem/Kinetics/ChainBranching.lean` | 27 | 0 | Chain branching, degenerate branching and explosion limits |
| `M5-W32-MeanFieldLimit` | `FormalChem/Kinetics/MeanFieldLimit.lean` | 38 | 0 | Mean-field limit and the law of large numbers for mass-action kinetics |
| `M5-W35-Autocatalysis` | `FormalChem/Kinetics/Autocatalysis.lean` | 38 | 0 | Autocatalysis, bistability and ignition-extinction hysteresis |
| `M5-W35-SensitivityControl` | `FormalChem/Kinetics/SensitivityControl.lean` | 24 | 0 | Metabolic control analysis, control coefficients and summation theorems |
| `M5-W37-OscillatoryInstability` | `FormalChem/Kinetics/OscillatoryInstability.lean` | 41 | 0 | Oscillatory instability and Hopf bifurcation in the Brusselator |
<!-- generated:domain-table:Kinetics:end -->

*Assumptions.* Mass-action kinetics with positive rate constants on a finite network; `HasDistinctComplexes` for the classical reaction-graph convention, because the core permits distinct vertex labels with equal complex vectors. The three GAC statements have different hypothesis sets. The general one assumes only positive rates, a positive complex-balanced witness and a positive initial state, deriving weak reversibility and persistence inside the proof. The Wiuf theorem states siphon and diamond hypotheses explicitly, and the local boundary-exclusion statement assumes a global forward solution with positive states and an eventual limit on the complement of the siphon.

*Remaining catalog targets.* **None.** Every Version 1 catalog module in this domain has graduated into [`ChemPaperLib/`](https://github.com/FormalChem/FormalChem/tree/v0.4.0/ChemPaperLib); the Version 1 foundation catalog is closed across all 20 domains (see [`catalog/README.md`](../../catalog/README.md)). Persistence beyond weakly reversible mass-action networks and general multistationarity and Hopf thresholds remain open research questions, tracked in [`Conjectures/README.md`](../../Conjectures/README.md).
