# `Foundations`

> Part of the [domain catalogue](README.md); this page is English-only — the catalogue index is mirrored in [`../zh-CN/domains/README.md`](../zh-CN/domains/README.md).

<!-- generated:domain-summary:Foundations:begin -->
25 proved entries; 376 kernel-verified theorems in the `Foundations` namespace.
<!-- generated:domain-summary:Foundations:end -->

<!-- generated:domain-table:Foundations:begin -->
| Entry | Module | Verified theorems | Audited declarations | Content |
|---|---|---:|---:|---|
| `CORE-FOUND-01` | `ChemPaperLib/Foundations/Units.lean` | 16 | 0 | Typed dimensions and quantities, derived thermodynamic and electrochemical dimensions, exact 2019 SI defining constants ($N_A$, $k_B$, $e$, $h$) with positivity, and $R = N_A k_B$, $F = N_A e$ defined as products |
| `M2-Stoichiometry` | `ChemPaperLib/Foundations/Stoichiometry.lean` | 15 | 0 | Integer/rational/real stoichiometry matrices, element and charge balance $ES = 0$, conservation subspaces, rank–nullity, compatibility classes, open-system block conservation |
| `M2-Farkas` | `ChemPaperLib/Foundations/Farkas.lean` | 8 | 0 | Finitely generated cone closure, matrix Farkas equality and inequality alternatives, rational and natural positive kernel lifting, integer Gordan and Stiemke alternatives |
| `M2-ReactionBalancing` | `ChemPaperLib/Foundations/ReactionBalancing.lean` | 10 | 0 | Nontrivial and strictly positive natural-number balancing criteria with impossibility certificates; network steady-state flux criteria |
| `M4-W2-JensenConvexity` | `ChemPaperLib/Foundations/JensenConvexity.lean` | 16 | 0 | Jensen's inequality, the second-derivative characterization of convexity, local minima of convex functions are global with strict-convexity uniqueness, closure of convexity under sums, addition of linear terms and pointwise maxima, and convexity of nonnegative quadratic potentials |
| `M4-W5-CauchyBinet` | `ChemPaperLib/Foundations/CauchyBinet.lean` | 16 | 0 | Cauchy-Binet formula and Gram determinant volumes |
| `M4-W5-Gershgorin` | `ChemPaperLib/Foundations/Gershgorin.lean` | 16 | 0 | Gershgorin circle theorem and eigenvalue localization |
| `M4-W7-BirkhoffVonNeumann` | `ChemPaperLib/Foundations/BirkhoffVonNeumann.lean` | 16 | 0 | Birkhoff-von Neumann theorem on doubly stochastic matrices |
| `M4-W7-LatticeClosureIteration` | `ChemPaperLib/Foundations/LatticeClosureIteration.lean` | 16 | 0 | Finite-height lattice fixed-point iteration and chemical closure operators |
| `M4-W7-SylvesterInertia` | `ChemPaperLib/Foundations/SylvesterInertia.lean` | 16 | 0 | Sylvester law of inertia and quadratic form classification |
| `M4-W9-CourantFischer` | `ChemPaperLib/Foundations/CourantFischer.lean` | 16 | 0 | Courant-Fischer min-max principle and eigenvalue interlacing |
| `M4-W13-KKTDuality` | `ChemPaperLib/Foundations/KKTDuality.lean` | 15 | 0 | Karush-Kuhn-Tucker conditions and Lagrangian duality |
| `M4-W13-Majorization` | `ChemPaperLib/Foundations/Majorization.lean` | 16 | 0 | Karamata majorization inequality and Schur convexity |
| `M4-W13-MatrixInversionUpdate` | `ChemPaperLib/Foundations/MatrixInversionUpdate.lean` | 16 | 0 | Sherman-Morrison-Woodbury rank-one update identities |
| `M4-W9-MatrixTree` | `ChemPaperLib/Foundations/MatrixTree.lean` | 16 | 0 | Matrix-tree theorem and spanning-tree enumeration |
| `M4-W9-PerronFrobenius` | `ChemPaperLib/Foundations/PerronFrobenius.lean` | 16 | 0 | Perron-Frobenius theorem for nonnegative matrices |
| `M4-W13-SchurComplement` | `ChemPaperLib/Foundations/SchurComplement.lean` | 16 | 0 | Schur complement criterion for block positive semidefiniteness |
| `M4-W13-SeparationAndTangent` | `ChemPaperLib/Foundations/SeparationAndTangent.lean` | 16 | 0 | Separating hyperplane theorem and Gibbs tangent construction |
| `M4-W4-DimensionalAnalysis` | `ChemPaperLib/Foundations/DimensionalAnalysis.lean` | 16 | 0 | Dimensional analysis and the Buckingham pi theorem |
| `M4-W15-MotzkinTransposition` | `ChemPaperLib/Foundations/MotzkinTransposition.lean` | 15 | 0 | Motzkin transposition theorem and strict polyhedral alternatives |
| `M5-W20-WeylInequalities` | `ChemPaperLib/Foundations/WeylInequalities.lean` | 14 | 0 | Weyl inequalities for Hermitian eigenvalue perturbation |
| `M5-W22-CollatzWielandt` | `ChemPaperLib/Foundations/CollatzWielandt.lean` | 9 | 0 | Collatz-Wielandt formula and spectral radius bounds |
| `M5-W22-AlgebraicConnectivity` | `ChemPaperLib/Foundations/AlgebraicConnectivity.lean` | 22 | 0 | Algebraic connectivity and Fiedler inequality |
| `M5-W24-LogarithmicNorm` | `ChemPaperLib/Foundations/LogarithmicNorm.lean` | 17 | 0 | Logarithmic norm bounds for linear evolution |
| `M5-W29-HoffmanWielandt` | `ChemPaperLib/Foundations/HoffmanWielandt.lean` | 11 | 0 | Hoffman-Wielandt perturbation bound for eigenvalues |
<!-- generated:domain-table:Foundations:end -->

*Assumptions.* Stoichiometry is exact integer arithmetic with no thermodynamic content. The underlying cone and alternative results are stated over a linearly ordered field; the public balancing criteria use integer element matrices with natural-number coefficients and real separating certificates. Nothing here assumes a rate law.

*Remaining catalog targets.* **None.** Every Version 1 catalog module in this domain has graduated into `ChemPaperLib/`; the Version 1 foundation catalog is closed across all 20 domains (see [`catalog/README.md`](../../catalog/README.md)). Future depth beyond Version 1 is tracked in [`ROADMAP.md`](../../ROADMAP.md).
