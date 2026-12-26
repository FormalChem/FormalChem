# `Foundations`

> Part of the [domain catalogue](README.md); this page is English-only — the catalogue index is mirrored in [`../zh-CN/domains/README.md`](../zh-CN/domains/README.md).

<!-- generated:domain-summary:Foundations:begin -->
19 proved entries; 282 kernel-verified theorems in the `Foundations` namespace.
<!-- generated:domain-summary:Foundations:end -->

<!-- generated:domain-table:Foundations:begin -->
| Entry | Module | Verified theorems | Audited declarations | Content |
|---|---|---:|---:|---|
| `M4-W5-CauchyBinet` | `FormalChem/Foundations/CauchyBinet.lean` | 15 | 0 | Cauchy-Binet formula and Gram determinant volumes |
| `M4-W5-Gershgorin` | `FormalChem/Foundations/Gershgorin.lean` | 15 | 0 | Gershgorin circle theorem and eigenvalue localization |
| `M4-W7-BirkhoffVonNeumann` | `FormalChem/Foundations/BirkhoffVonNeumann.lean` | 15 | 0 | Birkhoff-von Neumann theorem on doubly stochastic matrices |
| `M4-W7-SylvesterInertia` | `FormalChem/Foundations/SylvesterInertia.lean` | 15 | 0 | Sylvester law of inertia and quadratic form classification |
| `M4-W13-KKTDuality` | `FormalChem/Foundations/KKTDuality.lean` | 16 | 0 | Karush-Kuhn-Tucker conditions and Lagrangian duality |
| `M4-W13-Majorization` | `FormalChem/Foundations/Majorization.lean` | 15 | 0 | Karamata majorization inequality and Schur convexity |
| `M4-W13-MatrixInversionUpdate` | `FormalChem/Foundations/MatrixInversionUpdate.lean` | 15 | 0 | Sherman-Morrison-Woodbury rank-one update identities |
| `M4-W13-SchurComplement` | `FormalChem/Foundations/SchurComplement.lean` | 15 | 0 | Schur complement criterion for block positive semidefiniteness |
| `M4-W13-SeparationAndTangent` | `FormalChem/Foundations/SeparationAndTangent.lean` | 15 | 0 | Separating hyperplane theorem and Gibbs tangent construction |
| `M4-W4-DimensionalAnalysis` | `FormalChem/Foundations/DimensionalAnalysis.lean` | 15 | 0 | Dimensional analysis and the Buckingham pi theorem |
| `M5-W20-WeylInequalities` | `FormalChem/Foundations/WeylInequalities.lean` | 14 | 0 | Weyl inequalities for Hermitian eigenvalue perturbation |
| `M5-W22-CollatzWielandt` | `FormalChem/Foundations/CollatzWielandt.lean` | 9 | 0 | Collatz-Wielandt formula and spectral radius bounds |
| `M5-W22-AlgebraicConnectivity` | `FormalChem/Foundations/AlgebraicConnectivity.lean` | 22 | 0 | Algebraic connectivity and Fiedler inequality |
| `M5-W24-LogarithmicNorm` | `FormalChem/Foundations/LogarithmicNorm.lean` | 17 | 0 | Logarithmic norm bounds for linear evolution |
| `M5-W29-HoffmanWielandt` | `FormalChem/Foundations/HoffmanWielandt.lean` | 11 | 0 | Hoffman-Wielandt perturbation bound for eigenvalues |
| `M5-W39-DimensionalChains` | `FormalChem/Foundations/DimensionalChains.lean` | 18 | 0 | Dimensioned Quantity wrappers and 2019 SI numerical bounds for five flagship chemical laws |
| `M6-ComplexSylvesterSchur` | `FormalChem/Foundations/ComplexSylvesterSchur.lean` | 12 | 0 | Hermitian inertia and Schur complements with a singular pivot |
| `M6-GershgorinCertificates` | `FormalChem/Foundations/GershgorinCertificates.lean` | 13 | 0 | Weighted and interval Gershgorin certificates |
| `M6-SpectralIndexBridges` | `FormalChem/Foundations/SpectralIndexBridges.lean` | 15 | 0 | Indexing finite Hermitian spectra |
<!-- generated:domain-table:Foundations:end -->

*Assumptions.* Stoichiometry is exact integer arithmetic with no thermodynamic content. The underlying cone and alternative results are stated over a linearly ordered field; the public balancing criteria use integer element matrices with natural-number coefficients and real separating certificates. Nothing here assumes a rate law.

*Remaining catalog targets.* **None.** Every Version 1 catalog module in this domain has graduated into [`ChemPaperLib/`](https://github.com/FormalChem/FormalChem/tree/v0.4.0/ChemPaperLib); the Version 1 foundation catalog is closed across all 20 domains (see [`catalog/README.md`](../../catalog/README.md)). Future depth beyond Version 1 is tracked in [`ROADMAP.md`](../../roadmap/ROADMAP.md).
