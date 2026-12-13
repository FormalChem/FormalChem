# `SurfaceAndCatalysis`

> Part of the [domain catalogue](README.md); this page is English-only — the catalogue index is mirrored in [`../zh-CN/domains/README.md`](../zh-CN/domains/README.md).

<!-- generated:domain-summary:SurfaceAndCatalysis:begin -->
25 proved entries; 464 kernel-verified theorems in the `SurfaceAndCatalysis` namespace.
<!-- generated:domain-summary:SurfaceAndCatalysis:end -->

<!-- generated:domain-table:SurfaceAndCatalysis:begin -->
| Entry | Module | Verified theorems | Audited declarations | Content |
|---|---|---:|---:|---|
| `M1-A2` | `Papers/FrumkinMultistationarity` | 11 | 0 | Non-mass-action Frumkin/Temkin lateral-interaction networks: monostability characterization, global convergence, two-intermediate Jacobian derivation, cycle affinity $\log 9 + \eta$, monostability threshold $a \le 4$, a certified window of $\eta$ with exactly three steady states for $a > 4$ (two stable nodes around a saddle, with nondegenerate saddle-node bifurcations at the window ends), and an explicit $a = 6, \eta = 0$ witness |
| `M1-Simplex` | `ChemPaperLib/SurfaceAndCatalysis/Simplex.lean` | 5 | 0 | Positive-orthant and closed/open simplex coordinate equivalences; site-conservation identities $\sum_i \theta_i + \theta_* = 1$ |
| `M4-A6` | `Papers/NH3SynthesisMechanisms` | 39 | 0 | Ammonia Synthesis Mechanisms |
| `M4-A7` | `Papers/NH3SynthesisDeepTheory` | 36 | 0 | Ammonia Synthesis Deep Theory |
| `M4-W1-LangmuirIsotherm` | `ChemPaperLib/SurfaceAndCatalysis/LangmuirIsotherm.lean` | 25 | 0 | Langmuir isotherm, its concavity, the Lineweaver–Burk linearization and capacity recovery |
| `M4-W3-CompetitiveLangmuir` | `ChemPaperLib/SurfaceAndCatalysis/CompetitiveLangmuir.lean` | 16 | 0 | Competitive Langmuir adsorption of two species from the site balance, coverages monotone in a species' own pressure and decreasing in its competitor, and separation selectivity expressed through the Henry ratio |
| `M4-W5-ArrheniusLaw` | `ChemPaperLib/SurfaceAndCatalysis/ArrheniusLaw.lean` | 16 | 0 | Apparent catalytic activation energy and temperature sensitivity ratios |
| `M4-W8-AdsorptionRelaxation` | `ChemPaperLib/SurfaceAndCatalysis/AdsorptionRelaxation.lean` | 16 | 0 | Adsorption-desorption relaxation kinetics |
| `M4-W8-AdsorptionVanHoff` | `ChemPaperLib/SurfaceAndCatalysis/AdsorptionVanHoff.lean` | 16 | 0 | van 't Hoff temperature dependence of adsorption equilibrium |
| `M4-W10-CatalyticCycle` | `ChemPaperLib/SurfaceAndCatalysis/CatalyticCycle.lean` | 16 | 0 | Steady-state catalytic cycles and detailed balance |
| `M4-W8-Deactivation` | `ChemPaperLib/SurfaceAndCatalysis/Deactivation.lean` | 16 | 0 | First-order catalyst deactivation and time on stream |
| `M4-W10-EleyRideal` | `ChemPaperLib/SurfaceAndCatalysis/EleyRideal.lean` | 16 | 0 | Eley-Rideal kinetics between adsorbed and gas-phase species |
| `M4-W10-LangmuirHinshelwood` | `ChemPaperLib/SurfaceAndCatalysis/LangmuirHinshelwood.lean` | 16 | 0 | Langmuir-Hinshelwood bimolecular surface kinetics |
| `M4-W8-SiteBlocking` | `ChemPaperLib/SurfaceAndCatalysis/SiteBlocking.lean` | 16 | 0 | Site blocking by poisons and promoters |
| `M4-W15-DissociativeAdsorption` | `ChemPaperLib/SurfaceAndCatalysis/DissociativeAdsorption.lean` | 15 | 0 | Dissociative Langmuir adsorption of diatomic molecules |
| `M4-W15-TemkinIsotherm` | `ChemPaperLib/SurfaceAndCatalysis/TemkinIsotherm.lean` | 15 | 0 | Temkin isotherm for energetically heterogeneous surfaces |
| `M4-W15-MarsVanKrevelen` | `ChemPaperLib/SurfaceAndCatalysis/MarsVanKrevelen.lean` | 15 | 0 | Mars-van Krevelen lattice-oxygen redox kinetics |
| `M4-W15-MetalDispersion` | `ChemPaperLib/SurfaceAndCatalysis/MetalDispersion.lean` | 15 | 0 | Metal dispersion and crystallite size |
| `M4-W16-BETIsotherm` | `ChemPaperLib/SurfaceAndCatalysis/BETIsotherm.lean` | 15 | 0 | BET multilayer adsorption and monolayer capacity |
| `M4-W16-FowlerGuggenheim` | `ChemPaperLib/SurfaceAndCatalysis/FowlerGuggenheim.lean` | 15 | 0 | Fowler-Guggenheim mean-field lattice-gas isotherm |
| `M4-W16-EyringTST` | `ChemPaperLib/SurfaceAndCatalysis/EyringTST.lean` | 16 | 0 | Eyring transition-state theory rate expression |
| `M5-W21-BellEvansPolanyi` | `ChemPaperLib/SurfaceAndCatalysis/BellEvansPolanyi.lean` | 17 | 0 | Bell-Evans-Polanyi linear free-energy relation |
| `M5-W23-SurfaceDiffusion` | `ChemPaperLib/SurfaceAndCatalysis/SurfaceDiffusion.lean` | 19 | 0 | Surface diffusion as a random walk |
| `M5-W25-ThermalDesorption` | `ChemPaperLib/SurfaceAndCatalysis/ThermalDesorption.lean` | 40 | 0 | Thermal desorption peak analysis |
| `M5-W31-SabatierOptimum` | `ChemPaperLib/SurfaceAndCatalysis/SabatierOptimum.lean` | 22 | 0 | Sabatier optimum for a two-step catalytic cycle |
<!-- generated:domain-table:SurfaceAndCatalysis:end -->

*Assumptions.* Mean-field lateral interactions with a symmetric interaction matrix; site conservation holds exactly, so the state space is a simplex rather than the positive orthant. The three-steady-state window is an interval statement about a fold function, with the middle branch a saddle and the outer two stable nodes—bistability, not tristability—and it is not a numeric approximation. The convergence statements concern the steady-state current, not a quantity constant along each trajectory.

*Remaining catalog targets.* **None.** Every Version 1 catalog module in this domain has graduated into `ChemPaperLib/`; the Version 1 foundation catalog is closed across all 20 domains (see [`catalog/README.md`](../../catalog/README.md)). Future depth beyond Version 1 is tracked in [`ROADMAP.md`](../../ROADMAP.md).
