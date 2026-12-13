# `Dynamics`

> Part of the [domain catalogue](README.md); this page is English-only — the catalogue index is mirrored in [`../zh-CN/domains/README.md`](../zh-CN/domains/README.md).

<!-- generated:domain-summary:Dynamics:begin -->
22 proved entries; 440 kernel-verified theorems in the `Dynamics` namespace.
<!-- generated:domain-summary:Dynamics:end -->

<!-- generated:domain-table:Dynamics:begin -->
| Entry | Module | Verified theorems | Audited declarations | Content |
|---|---|---:|---:|---|
| `M1-Flow` | `ChemPaperLib/Dynamics/Flow.lean` | 2 | 0 | Global forward-solution characterization on `Ici 0`, and non-negativity of the Horn–Jackson pseudo-Helmholtz free energy |
| `M4-W2-LogisticGrowth` | `ChemPaperLib/Dynamics/LogisticGrowth.lean` | 16 | 0 | The logistic equation's closed-form solution with positivity and carrying-capacity bounds, strict monotonicity, convergence to capacity, the zero and capacity equilibria, and uniqueness of the positive forward solution |
| `M4-W5-FirstIntegrals` | `ChemPaperLib/Dynamics/FirstIntegrals.lean` | 16 | 0 | First integrals and conservative planar systems |
| `M4-W5-LinearSystems` | `ChemPaperLib/Dynamics/LinearSystems.lean` | 16 | 0 | Linear systems, matrix exponential and stability trichotomy |
| `M4-W5-ScalarFlows` | `ChemPaperLib/Dynamics/ScalarFlows.lean` | 16 | 0 | Classification of equilibria in scalar autonomous flows |
| `M4-W4-Gronwall` | `ChemPaperLib/Dynamics/Gronwall.lean` | 16 | 0 | Integral Gronwall and Bihari-LaSalle comparison bounds for chemical ODEs |
| `M4-W12-NagumoTangency` | `ChemPaperLib/Dynamics/NagumoTangency.lean` | 16 | 0 | Nagumo tangent condition and positive invariance of regions |
| `M5-W19-DetailedBalance` | `ChemPaperLib/Dynamics/DetailedBalance.lean` | 19 | 0 | Detailed balance and convergence of continuous-time Markov chains |
| `M5-W20-LaSalle` | `ChemPaperLib/Dynamics/LaSalle.lean` | 18 | 0 | Lyapunov functions and the LaSalle invariance principle |
| `M5-W20-BendixsonDulac` | `ChemPaperLib/Dynamics/BendixsonDulac.lean` | 16 | 0 | Bendixson-Dulac negative criterion for planar flows |
| `M5-W20-KamkeComparison` | `ChemPaperLib/Dynamics/KamkeComparison.lean` | 14 | 0 | Kamke comparison theorem for cooperative systems |
| `M5-W21-HartmanGrobman` | `ChemPaperLib/Dynamics/HartmanGrobman.lean` | 19 | 0 | Hartman-Grobman linearization theorem |
| `M5-W22-Brusselator` | `ChemPaperLib/Dynamics/Brusselator.lean` | 20 | 0 | Brusselator steady-state stability and Hopf onset |
| `M5-W22-SaddleNodeBifurcation` | `ChemPaperLib/Dynamics/SaddleNodeBifurcation.lean` | 17 | 0 | Saddle-node bifurcation normal form |
| `M5-W22-LotkaVolterra` | `ChemPaperLib/Dynamics/LotkaVolterra.lean` | 21 | 0 | Lotka-Volterra planar system: first integral and center |
| `M5-W24-TikhonovReduction` | `ChemPaperLib/Dynamics/TikhonovReduction.lean` | 20 | 0 | Tikhonov singular perturbation and boundary layers |
| `M5-W30-PoincareBendixson` | `ChemPaperLib/Dynamics/PoincareBendixson.lean` | 41 | 0 | Poincare-Bendixson theorem for planar flows |
| `M5-W30-GlobalAttractor` | `ChemPaperLib/Dynamics/GlobalAttractor.lean` | 16 | 0 | Existence of the global attractor for dissipative semiflows |
| `M5-W30-GenericConvergence` | `ChemPaperLib/Dynamics/GenericConvergence.lean` | 28 | 0 | Hirsch generic convergence for irreducible cooperative systems |
| `M5-W32-StableManifold` | `ChemPaperLib/Dynamics/StableManifold.lean` | 17 | 0 | Stable and unstable manifold theorem |
| `M5-W36-CenterManifold` | `ChemPaperLib/Dynamics/CenterManifold.lean` | 37 | 0 | Center manifold reduction and its approximation |
| `M5-W38-HopfBifurcation` | `ChemPaperLib/Dynamics/HopfBifurcation.lean` | 39 | 0 | Hopf bifurcation theorem for a simple imaginary pair |
<!-- generated:domain-table:Dynamics:end -->

*Assumptions.* The forward-solution predicate is stated for an autonomous vector field with a prescribed initial state; no smoothness is built in, because downstream results supply it as a hypothesis. The Horn–Jackson energy is a finite-dimensional construction on the positive orthant. The logistic results assume a positive intrinsic growth rate and a positive carrying capacity, and hold on that regime.

*Note.* `Dynamics/Flow.lean` is small by design: it holds the shared trajectory vocabulary that kinetics, catalysis and box models reuse, rather than results specific to one domain. `LogisticGrowth` is the first concrete single-species growth model placed here.

*Remaining catalog targets.* **None.** Every Version 1 catalog module in this domain has graduated into `ChemPaperLib/`; the Version 1 foundation catalog is closed across all 20 domains (see [`catalog/README.md`](../../catalog/README.md)). Future depth beyond Version 1 is tracked in [`ROADMAP.md`](../../ROADMAP.md).
