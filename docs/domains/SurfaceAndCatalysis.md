# `SurfaceAndCatalysis`

> Part of the [domain catalogue](README.md); this page is English-only — the catalogue index is mirrored in [`../zh-CN/domains/README.md`](../zh-CN/domains/README.md).

<!-- generated:domain-summary:SurfaceAndCatalysis:begin -->
13 proved entries; 254 kernel-verified theorems in the `SurfaceAndCatalysis` namespace.
<!-- generated:domain-summary:SurfaceAndCatalysis:end -->

<!-- generated:domain-table:SurfaceAndCatalysis:begin -->
| Entry | Module | Verified theorems | Audited declarations | Content |
|---|---|---:|---:|---|
| `M1-A2` | `Papers/FrumkinMultistationarity` | 11 | 0 | Non-mass-action Frumkin/Temkin lateral-interaction networks: monostability characterization, global convergence, two-intermediate Jacobian derivation, cycle affinity $\log 9 + \eta$, monostability threshold $a \le 4$, a certified window of $\eta$ with exactly three steady states for $a > 4$ (two stable nodes around a saddle, with nondegenerate saddle-node bifurcations at the window ends), and an explicit $a = 6, \eta = 0$ witness |
| `M4-A6` | `Papers/NH3SynthesisMechanisms` | 39 | 0 | Ammonia Synthesis Mechanisms |
| `M4-A7` | `Papers/NH3SynthesisDeepTheory` | 36 | 0 | Ammonia Synthesis Deep Theory |
| `M4-W8-AdsorptionRelaxation` | `FormalChem/SurfaceAndCatalysis/AdsorptionRelaxation.lean` | 16 | 0 | Adsorption-desorption relaxation kinetics |
| `M4-W8-AdsorptionVanHoff` | `FormalChem/SurfaceAndCatalysis/AdsorptionVanHoff.lean` | 16 | 0 | van 't Hoff temperature dependence of adsorption equilibrium |
| `M4-W8-Deactivation` | `FormalChem/SurfaceAndCatalysis/Deactivation.lean` | 16 | 0 | First-order catalyst deactivation and time on stream |
| `M4-W10-LangmuirHinshelwood` | `FormalChem/SurfaceAndCatalysis/LangmuirHinshelwood.lean` | 16 | 0 | Langmuir-Hinshelwood bimolecular surface kinetics |
| `M4-W8-SiteBlocking` | `FormalChem/SurfaceAndCatalysis/SiteBlocking.lean` | 16 | 0 | Site blocking by poisons and promoters |
| `M4-W15-DissociativeAdsorption` | `FormalChem/SurfaceAndCatalysis/DissociativeAdsorption.lean` | 15 | 0 | Dissociative Langmuir adsorption of diatomic molecules |
| `M4-W16-BETIsotherm` | `FormalChem/SurfaceAndCatalysis/BETIsotherm.lean` | 15 | 0 | BET multilayer adsorption and monolayer capacity |
| `M5-W21-BellEvansPolanyi` | `FormalChem/SurfaceAndCatalysis/BellEvansPolanyi.lean` | 17 | 0 | Bell-Evans-Polanyi linear free-energy relation |
| `M5-W23-SurfaceDiffusion` | `FormalChem/SurfaceAndCatalysis/SurfaceDiffusion.lean` | 19 | 0 | Surface diffusion as a random walk |
| `M5-W31-SabatierOptimum` | `FormalChem/SurfaceAndCatalysis/SabatierOptimum.lean` | 22 | 0 | Sabatier optimum for a two-step catalytic cycle |
<!-- generated:domain-table:SurfaceAndCatalysis:end -->

*Assumptions.* Mean-field lateral interactions with a symmetric interaction matrix; site conservation holds exactly, so the state space is a simplex rather than the positive orthant. The three-steady-state window is an interval statement about a fold function, with the middle branch a saddle and the outer two stable nodes—bistability, not tristability—and it is not a numeric approximation. The convergence statements concern the steady-state current, not a quantity constant along each trajectory.

*Remaining catalog targets.* **None.** Every Version 1 catalog module in this domain has graduated into [`ChemPaperLib/`](https://github.com/FormalChem/FormalChem/tree/v0.4.0/ChemPaperLib); the Version 1 foundation catalog is closed across all 20 domains (see [`catalog/README.md`](../../catalog/README.md)). Future depth beyond Version 1 is tracked in [`ROADMAP.md`](../../roadmap/ROADMAP.md).
