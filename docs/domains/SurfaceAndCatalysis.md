# `SurfaceAndCatalysis`

> Part of the [domain catalogue](README.md); this page is English-only — the catalogue index is mirrored in [`../zh-CN/domains/README.md`](../zh-CN/domains/README.md).

<!-- generated:domain-summary:SurfaceAndCatalysis:begin -->
11 proved entries; 190 kernel-verified theorems in the `SurfaceAndCatalysis` namespace.
<!-- generated:domain-summary:SurfaceAndCatalysis:end -->

<!-- generated:domain-table:SurfaceAndCatalysis:begin -->
| Entry | Module | Verified theorems | Audited declarations | Content |
|---|---|---:|---:|---|
| `M4-W8-AdsorptionRelaxation` | `FormalChem/SurfaceAndCatalysis/AdsorptionRelaxation.lean` | 17 | 0 | Adsorption-desorption relaxation kinetics |
| `M4-W8-AdsorptionVanHoff` | `FormalChem/SurfaceAndCatalysis/AdsorptionVanHoff.lean` | 18 | 0 | van 't Hoff temperature dependence of adsorption equilibrium |
| `M4-W8-Deactivation` | `FormalChem/SurfaceAndCatalysis/Deactivation.lean` | 17 | 0 | First-order catalyst deactivation and time on stream |
| `M4-W10-LangmuirHinshelwood` | `FormalChem/SurfaceAndCatalysis/LangmuirHinshelwood.lean` | 18 | 0 | Langmuir-Hinshelwood bimolecular surface kinetics |
| `M4-W8-SiteBlocking` | `FormalChem/SurfaceAndCatalysis/SiteBlocking.lean` | 17 | 0 | Site blocking by poisons and promoters |
| `M4-W15-DissociativeAdsorption` | `FormalChem/SurfaceAndCatalysis/DissociativeAdsorption.lean` | 16 | 0 | Dissociative Langmuir adsorption of diatomic molecules |
| `M4-W16-BETIsotherm` | `FormalChem/SurfaceAndCatalysis/BETIsotherm.lean` | 16 | 0 | BET multilayer adsorption and monolayer capacity |
| `M5-W21-BellEvansPolanyi` | `FormalChem/SurfaceAndCatalysis/BellEvansPolanyi.lean` | 23 | 0 | Bell-Evans-Polanyi linear free-energy relation |
| `M5-W23-SurfaceDiffusion` | `FormalChem/SurfaceAndCatalysis/SurfaceDiffusion.lean` | 19 | 0 | Surface diffusion as a random walk |
| `M5-W31-SabatierOptimum` | `FormalChem/SurfaceAndCatalysis/SabatierOptimum.lean` | 22 | 0 | Sabatier optimum for a two-step catalytic cycle |
| `M5-W38-PolanyiWigner` | `FormalChem/SurfaceAndCatalysis/PolanyiWigner.lean` | 7 | 0 | Lattice event-count derivation of Polanyi-Wigner desorption kinetics |
<!-- generated:domain-table:SurfaceAndCatalysis:end -->

*Assumptions.* Mean-field lateral interactions with a symmetric interaction matrix; site conservation holds exactly, so the state space is a simplex rather than the positive orthant. The three-steady-state window is an interval statement about a fold function, with the middle branch a saddle and the outer two stable nodes—bistability, not tristability—and it is not a numeric approximation. The convergence statements concern the steady-state current, not a quantity constant along each trajectory.

*Remaining catalog targets.* **None.** Every Version 1 catalog module in this domain has graduated into [`ChemPaperLib/`](https://github.com/FormalChem/FormalChem/tree/v0.4.0/ChemPaperLib); the Version 1 foundation catalog is closed across all 20 domains (see [`catalog/README.md`](../../catalog/README.md)). Future depth beyond Version 1 is tracked in [`ROADMAP.md`](../../roadmap/ROADMAP.md).
