# `StatisticalMechanics`

> Part of the [domain catalogue](README.md); this page is English-only — the catalogue index is mirrored in [`../zh-CN/domains/README.md`](../zh-CN/domains/README.md).

<!-- generated:domain-summary:StatisticalMechanics:begin -->
11 proved entries; 284 kernel-verified theorems in the `StatisticalMechanics` namespace.
<!-- generated:domain-summary:StatisticalMechanics:end -->

<!-- generated:domain-table:StatisticalMechanics:begin -->
| Entry | Module | Verified theorems | Audited declarations | Content |
|---|---|---:|---:|---|
| `M4-W8-DensityOfStates` | `FormalChem/StatisticalMechanics/DensityOfStates.lean` | 15 | 0 | Density of states and the Laplace transform relation to the partition function |
| `M4-W8-KineticTheory` | `FormalChem/StatisticalMechanics/KineticTheory.lean` | 15 | 0 | Kinetic theory, Maxwell velocity distribution and collision frequency |
| `M5-W21-StructureFactor` | `FormalChem/StatisticalMechanics/StructureFactor.lean` | 30 | 0 | Pair distribution function, structure factor and the compressibility sum rule |
| `M5-W25-FermiGas` | `FormalChem/StatisticalMechanics/FermiGas.lean` | 31 | 0 | Ideal Fermi gas, Fermi energy and Sommerfeld heat capacity |
| `M5-W28-KuboLinearResponse` | `FormalChem/StatisticalMechanics/KuboLinearResponse.lean` | 33 | 0 | Kubo linear response and equilibrium correlation functions |
| `M5-W31-HardSphereFluid` | `FormalChem/StatisticalMechanics/HardSphereFluid.lean` | 22 | 0 | Hard-sphere fluid, Percus-Yevick contact value and Carnahan-Starling equation |
| `M5-W33-BlockSpinRG` | `FormalChem/StatisticalMechanics/BlockSpinRG.lean` | 26 | 0 | Block-spin renormalization, fixed points and scaling exponents |
| `M5-W33-LandauTheory` | `FormalChem/StatisticalMechanics/LandauTheory.lean` | 29 | 0 | Landau free energy expansion and second-order phase transitions |
| `M5-W34-LatticeGas` | `FormalChem/StatisticalMechanics/LatticeGas.lean` | 29 | 0 | Lattice gas, Langmuir isotherm and Ising correspondence |
| `M5-W35-NonequilibriumWork` | `FormalChem/StatisticalMechanics/NonequilibriumWork.lean` | 48 | 0 | Jarzynski equality, Crooks theorem and nonequilibrium work relations |
| `M6-StructureFactor2D` | `FormalChem/StatisticalMechanics/StructureFactor2D.lean` | 6 | 0 | Static structure factor of a finite planar configuration |
<!-- generated:domain-table:StatisticalMechanics:end -->

*Assumptions.* The canonical ensemble has finitely many microstates with at least one state; energies are fixed real numbers and degeneracy is allowed; temperature is positive and **volume is fixed**, in units where $k_B = 1$ and $\beta = 1/T$. The Gibbs inequality compares a probability distribution, which may vanish on some states, with a strictly positive one. The gas is classical, monatomic, nonrelativistic and noninteracting with at least one particle; the corrected entropy uses the Stirling approximation in the thermodynamic limit, and the algebra holds exactly for that formula at each positive argument. The adiabatic path is quasistatic with a constant heat-capacity ratio greater than one. The Carnot bound is a separate hypothesis set: it assumes the Clausius inequality with positive heat input and ordered positive reservoir temperatures. The grand ensemble has positive inverse temperature, fixed real energies, and one state for each particle count from zero through a finite cutoff.

*Remaining catalog targets.* **None.** Every Version 1 catalog module in this domain has graduated into [`ChemPaperLib/`](https://github.com/FormalChem/FormalChem/tree/v0.4.0/ChemPaperLib); the Version 1 foundation catalog is closed across all 20 domains (see [`catalog/README.md`](../../catalog/README.md)). Future depth beyond Version 1 is tracked in [`ROADMAP.md`](../../roadmap/ROADMAP.md).
