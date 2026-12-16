# `Dynamics`

> Part of the [domain catalogue](README.md); this page is English-only — the catalogue index is mirrored in [`../zh-CN/domains/README.md`](../zh-CN/domains/README.md).

<!-- generated:domain-summary:Dynamics:begin -->
15 proved entries; 341 kernel-verified theorems in the `Dynamics` namespace.
<!-- generated:domain-summary:Dynamics:end -->

<!-- generated:domain-table:Dynamics:begin -->
| Entry | Module | Verified theorems | Audited declarations | Content |
|---|---|---:|---:|---|
| `M4-W4-Gronwall` | `FormalChem/Dynamics/Gronwall.lean` | 17 | 0 | Integral Gronwall and Bihari-LaSalle comparison bounds for chemical ODEs |
| `M5-W20-LaSalle` | `FormalChem/Dynamics/LaSalle.lean` | 18 | 0 | Lyapunov functions and the LaSalle invariance principle |
| `M5-W20-BendixsonDulac` | `FormalChem/Dynamics/BendixsonDulac.lean` | 16 | 0 | Bendixson-Dulac negative criterion for planar flows |
| `M5-W20-KamkeComparison` | `FormalChem/Dynamics/KamkeComparison.lean` | 14 | 0 | Kamke comparison theorem for cooperative systems |
| `M5-W21-HartmanGrobman` | `FormalChem/Dynamics/HartmanGrobman.lean` | 19 | 0 | Hartman-Grobman linearization theorem |
| `M5-W22-Brusselator` | `FormalChem/Dynamics/Brusselator.lean` | 20 | 0 | Brusselator steady-state stability and Hopf onset |
| `M5-W22-SaddleNodeBifurcation` | `FormalChem/Dynamics/SaddleNodeBifurcation.lean` | 17 | 0 | Saddle-node bifurcation normal form |
| `M5-W22-LotkaVolterra` | `FormalChem/Dynamics/LotkaVolterra.lean` | 21 | 0 | Lotka-Volterra planar system: first integral and center |
| `M5-W24-TikhonovReduction` | `FormalChem/Dynamics/TikhonovReduction.lean` | 20 | 0 | Tikhonov singular perturbation and boundary layers |
| `M5-W30-PoincareBendixson` | `FormalChem/Dynamics/PoincareBendixson.lean` | 41 | 0 | Poincare-Bendixson theorem for planar flows |
| `M5-W30-GlobalAttractor` | `FormalChem/Dynamics/GlobalAttractor.lean` | 16 | 0 | Existence of the global attractor for dissipative semiflows |
| `M5-W30-GenericConvergence` | `FormalChem/Dynamics/GenericConvergence.lean` | 28 | 0 | Hirsch generic convergence for irreducible cooperative systems |
| `M5-W32-StableManifold` | `FormalChem/Dynamics/StableManifold.lean` | 17 | 0 | Stable and unstable manifold theorem |
| `M5-W36-CenterManifold` | `FormalChem/Dynamics/CenterManifold.lean` | 37 | 0 | Center manifold reduction and its approximation |
| `M5-W38-HopfBifurcation` | `FormalChem/Dynamics/HopfBifurcation.lean` | 40 | 0 | Hopf bifurcation theorem for a simple imaginary pair |
<!-- generated:domain-table:Dynamics:end -->

*Assumptions.* The forward-solution predicate is stated for an autonomous vector field with a prescribed initial state; no smoothness is built in, because downstream results supply it as a hypothesis. The Horn–Jackson energy is a finite-dimensional construction on the positive orthant. The logistic results assume a positive intrinsic growth rate and a positive carrying capacity, and hold on that regime.

*Note.* `Dynamics/Flow.lean` is small by design: it holds the shared trajectory vocabulary that kinetics, catalysis and box models reuse, rather than results specific to one domain. `LogisticGrowth` is the first concrete single-species growth model placed here.

*Remaining catalog targets.* **None.** Every Version 1 catalog module in this domain has graduated into [`ChemPaperLib/`](https://github.com/FormalChem/FormalChem/tree/v0.4.0/ChemPaperLib); the Version 1 foundation catalog is closed across all 20 domains (see [`catalog/README.md`](../../catalog/README.md)). Future depth beyond Version 1 is tracked in [`ROADMAP.md`](../../roadmap/ROADMAP.md).
