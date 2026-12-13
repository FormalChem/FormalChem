# `Kinetics`

> Part of the [domain catalogue](README.md); this page is English-only — the catalogue index is mirrored in [`../zh-CN/domains/README.md`](../zh-CN/domains/README.md).

<!-- generated:domain-summary:Kinetics:begin -->
36 proved entries; 748 kernel-verified theorems; 1 statement-audited entries carrying 2 audited declarations in the `Kinetics` namespace.
<!-- generated:domain-summary:Kinetics:end -->

<!-- generated:domain-table:Kinetics:begin -->
| Entry | Module | Verified theorems | Audited declarations | Content |
|---|---|---:|---:|---|
| `M1-B1` | `Papers/DeficiencyTheory` | 8 | 0 | Feinberg deficiency zero and deficiency one theorems: absence of positive equilibria and periodic orbits without weak reversibility, existence and uniqueness per compatibility class, local asymptotic stability, at-most-one and weakly reversible uniqueness statements |
| `M1-B2` | `Papers/ComplexBalancedGAC` | 4 | 0 | Complex-balanced global attractor theorem: single linkage class (Anderson 2011), Wiuf (2026) main theorem and local boundary exclusion, and the general complex-balanced case |
| `M1-Network` | `ChemPaperLib/Kinetics/Network.lean` | 8 | 0 | Finite reaction networks, complexes, linkage classes, deficiency $\delta = n - \ell - s$ |
| `M1-MassAction` | `ChemPaperLib/Kinetics/MassAction.lean` | 4 | 0 | Mass-action vector field, positive rates, complex balance, stoichiometric compatibility classes |
| `M1-GAC-Conjecture` | `Conjectures/ComplexBalancedGAC.lean` | 1 | 0 | Formal statement of the global attractor conjecture for finite mass-action networks, discharged through the adapter. The independent semantic review record for this proved entry is 待核定; see [`AI-POLICY.md`](../../AI-POLICY.md) |
| `M1-GAC-Comparator` | `ComparatorChallenges/ComplexBalancedGAC.lean` | 1 | 0 | Minimal-import self-contained interface for the same claim, generated without `ChemPaperLib` |
| `M2-KineticsBridge` | `ChemPaperLib/Kinetics/StoichiometryBridge.lean` | 7 | 0 | Integer net-stoichiometry mapping into `Foundations.Stoichiometry`; stoichiometric-subspace and rank equality, compatibility-class conservation, rank–nullity |
| `M4-A5` | `Papers/NonIdealCRNT` | 24 | 0 | Non-ideal complex-balanced networks: activities as ideal monomials times a lateral-interaction Boltzmann factor, a generalized Horn–Jackson free energy and dissipation, at most one positive non-ideal complex-balanced state per positive compatibility class for positive rates and symmetric positive semidefinite interactions, a Frumkin-monostability bridge under positive semidefinite interactions, and a non-weakly-reversible network with a positive equilibrium and a positive trajectory in the same class tending to zero |
| `Conjecture-LowerEndotacticPersistence` | `Conjectures/LowerEndotacticPersistence` | 14 | 0 | Uniform persistence of bounded positive trajectories in lower-endotactic reaction networks of arbitrary positive dimension |
| `CMP-GaleNikaidoInjectivity` | `ComparatorChallenges/GaleNikaidoInjectivity.lean` | 0 | 2 | `statement_audited`. With strictly positive rate constants, if the Jacobian of a mass-action velocity field is a P-matrix at every point of the positive orthant, the field is injective there |
| `M4-W1-ArrheniusLaw` | `ChemPaperLib/Kinetics/ArrheniusLaw.lean` | 24 | 0 | Arrhenius rate law: monotonicity, curvature inflection and two-temperature inversion |
| `M4-W3-CollisionTheory` | `ChemPaperLib/Kinetics/CollisionTheory.lean` | 16 | 0 | Reduced mass and mean relative speed of hard-sphere collisions, the collision frequency as a density- and velocity-scaled flux, and the threshold rate coefficient with a steric factor bounded by the cross-section |
| `Conjecture-CatalysisHopf-ERK` | `Conjectures/CatalysisHopfERK` | 102 | 0 | Catalytic reverse-step deletion counterexamples to the Feliu–Kaihnsa Hopf conjecture, and sharp ERK steady-state bounds |
| `M4-W5-FirstOrderRateLaws` | `ChemPaperLib/Kinetics/FirstOrderRateLaws.lean` | 16 | 0 | First-order rate laws, half-life and exponential decay |
| `M4-W10-DiffusionControlled` | `ChemPaperLib/Kinetics/DiffusionControlled.lean` | 16 | 0 | Diffusion-controlled reaction rates and the Smoluchowski encounter rate |
| `M4-W13-AcidBaseCatalysis` | `ChemPaperLib/Kinetics/AcidBaseCatalysis.lean` | 16 | 0 | General acid-base catalysis and the Bronsted relation |
| `M4-W13-RadicalPolymerization` | `ChemPaperLib/Kinetics/RadicalPolymerization.lean` | 16 | 0 | Radical polymerization kinetics and kinetic chain length |
| `M4-W16-TransitionStateTheory` | `ChemPaperLib/Kinetics/TransitionStateTheory.lean` | 15 | 0 | Eyring transition state theory and activation parameters |
| `M5-W19-LindemannFalloff` | `ChemPaperLib/Kinetics/LindemannFalloff.lean` | 25 | 0 | Lindemann-Hinshelwood falloff of unimolecular reactions |
| `M5-W19-ReversibleFirstOrder` | `ChemPaperLib/Kinetics/ReversibleFirstOrder.lean` | 13 | 0 | Reversible first-order reaction and approach to equilibrium |
| `M5-W20-EnzymeInhibition` | `ChemPaperLib/Kinetics/EnzymeInhibition.lean` | 23 | 0 | Competitive and noncompetitive enzyme inhibition |
| `M5-W21-StochasticSimulation` | `ChemPaperLib/Kinetics/StochasticSimulation.lean` | 41 | 0 | Gillespie stochastic simulation algorithm and the chemical master equation |
| `M5-W22-ParallelReactions` | `ChemPaperLib/Kinetics/ParallelReactions.lean` | 15 | 0 | Parallel competing reactions and product branching selectivity |
| `M5-W22-SecondOrderRateLaws` | `ChemPaperLib/Kinetics/SecondOrderRateLaws.lean` | 23 | 0 | Second-order rate laws and inverse-concentration linearity |
| `M5-W23-SurfaceCatalysis` | `ChemPaperLib/Kinetics/SurfaceCatalysis.lean` | 17 | 0 | Campbell degree of rate control and microkinetic sensitivity summation |
| `M5-W23-KineticIsotopeEffect` | `ChemPaperLib/Kinetics/KineticIsotopeEffect.lean` | 19 | 0 | Bigeleisen kinetic isotope effect theory from transition-state partition functions |
| `M5-W23-ActivationVolume` | `ChemPaperLib/Kinetics/ActivationVolume.lean` | 12 | 0 | Activation volume and the pressure dependence of rate constants |
| `M5-W24-KramersEscape` | `ChemPaperLib/Kinetics/KramersEscape.lean` | 27 | 0 | Kramers escape rate and the friction turnover |
| `M5-W27-EquilibriumFromKinetics` | `ChemPaperLib/Kinetics/EquilibriumFromKinetics.lean` | 11 | 0 | Equilibrium constants from forward and reverse rate constants |
| `M5-W28-RelaxationStability` | `ChemPaperLib/Kinetics/RelaxationStability.lean` | 23 | 0 | Linear stability and relaxation of reaction network steady states |
| `M5-W29-RRKMRate` | `ChemPaperLib/Kinetics/RRKMRate.lean` | 20 | 0 | RRKM microcanonical rate and its thermal average |
| `M5-W29-ChainBranching` | `ChemPaperLib/Kinetics/ChainBranching.lean` | 27 | 0 | Chain branching, degenerate branching and explosion limits |
| `M5-W32-MeanFieldLimit` | `ChemPaperLib/Kinetics/MeanFieldLimit.lean` | 38 | 0 | Mean-field limit and the law of large numbers for mass-action kinetics |
| `M5-W33-DetailedBalance` | `ChemPaperLib/Kinetics/DetailedBalance.lean` | 19 | 0 | Detailed balance, Wegscheider conditions and thermodynamic consistency |
| `M5-W35-Autocatalysis` | `ChemPaperLib/Kinetics/Autocatalysis.lean` | 38 | 0 | Autocatalysis, bistability and ignition-extinction hysteresis |
| `M5-W35-SensitivityControl` | `ChemPaperLib/Kinetics/SensitivityControl.lean` | 24 | 0 | Metabolic control analysis, control coefficients and summation theorems |
| `M5-W37-OscillatoryInstability` | `ChemPaperLib/Kinetics/OscillatoryInstability.lean` | 41 | 0 | Oscillatory instability and Hopf bifurcation in the Brusselator |
<!-- generated:domain-table:Kinetics:end -->

*Assumptions.* Mass-action kinetics with positive rate constants on a finite network; `HasDistinctComplexes` for the classical reaction-graph convention, because the core permits distinct vertex labels with equal complex vectors. The three GAC statements have different hypothesis sets. The general one assumes only positive rates, a positive complex-balanced witness and a positive initial state, deriving weak reversibility and persistence inside the proof. The Wiuf theorem states siphon and diamond hypotheses explicitly, and the local boundary-exclusion statement assumes a global forward solution with positive states and an eventual limit on the complement of the siphon.

*Remaining catalog targets.* **None.** Every Version 1 catalog module in this domain has graduated into `ChemPaperLib/`; the Version 1 foundation catalog is closed across all 20 domains (see [`catalog/README.md`](../../catalog/README.md)). Persistence beyond weakly reversible mass-action networks and general multistationarity and Hopf thresholds remain open research questions, tracked in [`Conjectures/README.md`](../../Conjectures/README.md).
