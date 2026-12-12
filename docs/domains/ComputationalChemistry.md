# `ComputationalChemistry`

> Part of the [domain catalogue](README.md); this page is English-only — the catalogue index is mirrored in [`../zh-CN/domains/README.md`](../zh-CN/domains/README.md).

<!-- generated:domain-summary:ComputationalChemistry:begin -->
27 proved entries; 405 kernel-verified theorems in the `ComputationalChemistry` namespace.
<!-- generated:domain-summary:ComputationalChemistry:end -->

<!-- generated:domain-table:ComputationalChemistry:begin -->
| Entry | Module | Verified theorems | Audited declarations | Content |
|---|---|---:|---:|---|
| `M3-Equivariance` | `ChemPaperLib/ComputationalChemistry/Equivariance.lean` | 7 | 0 | For a translation- and $O(3)$-invariant potential energy surface, the conservative force field is $O(3)$-equivariant with zero net force $\sum_i F_i = 0$ and zero net torque $\sum_i r_i \times F_i = 0$ |
| `M3-MolecularDynamics` | `ChemPaperLib/ComputationalChemistry/MolecularDynamics.lean` | 13 | 0 | Velocity Verlet kick–drift–kick factorization: exact time reversal, symplecticity $D\Phi^\top J D\Phi = J$, unit Jacobian (Liouville volume preservation), and—for the harmonic oscillator under the step-size condition $h^2 k < 4m$—a conserved shadow energy with an all-time bounded energy error |
| `M4-W2-ConformationalAveraging` | `ChemPaperLib/ComputationalChemistry/ConformationalAveraging.lean` | 16 | 0 | Boltzmann conformational weights that are positive and normalized, bounds on ensemble averages and the partition function, free-energy bounds and additive behaviour under a uniform energy shift, and decay of high-energy contributions |
| `M4-W6-MolecularMechanicsForceField` | `ChemPaperLib/ComputationalChemistry/MolecularMechanicsForceField.lean` | 16 | 0 | Molecular-mechanics force fields and bonded topology |
| `M4-W9-PopulationAnalysis` | `ChemPaperLib/ComputationalChemistry/PopulationAnalysis.lean` | 15 | 0 | Population analysis and charge partitioning |
| `M4-W12-GeometryOptimization` | `ChemPaperLib/ComputationalChemistry/GeometryOptimization.lean` | 16 | 0 | Potential-energy-surface optimisation and Hessian classification |
| `M4-W12-NormalModesThermochemistry` | `ChemPaperLib/ComputationalChemistry/NormalModesThermochemistry.lean` | 16 | 0 | Normal modes, zero-point energy and harmonic thermochemistry |
| `M4-W12-MetropolisMonteCarlo` | `ChemPaperLib/ComputationalChemistry/MetropolisMonteCarlo.lean` | 16 | 0 | Metropolis Monte Carlo sampling and detailed balance |
| `M4-W12-KernelMachineLearningPotentials` | `ChemPaperLib/ComputationalChemistry/KernelMachineLearningPotentials.lean` | 15 | 0 | Kernel regression and machine-learned potential-energy surfaces |
| `M4-W12-ImplicitSolvationContinuum` | `ChemPaperLib/ComputationalChemistry/ImplicitSolvationContinuum.lean` | 16 | 0 | Continuum implicit solvation: Born and generalised Born models |
| `M4-W12-GraphCanonicalization` | `ChemPaperLib/ComputationalChemistry/GraphCanonicalization.lean` | 16 | 0 | Molecular graph canonicalisation and colour refinement |
| `M4-W12-DistanceGeometryEmbedding` | `ChemPaperLib/ComputationalChemistry/DistanceGeometryEmbedding.lean` | 16 | 0 | Distance geometry and bound smoothing for conformer generation |
| `M4-W12-BasisSetSuperpositionError` | `ChemPaperLib/ComputationalChemistry/BasisSetSuperpositionError.lean` | 15 | 0 | Basis-set superposition error and counterpoise correction |
| `M4-W12-NudgedElasticBand` | `ChemPaperLib/ComputationalChemistry/NudgedElasticBand.lean` | 16 | 0 | Nudged elastic band and climbing-image transition-state search |
| `M4-W12-QMMMEnergyPartitioning` | `ChemPaperLib/ComputationalChemistry/QMMMEnergyPartitioning.lean` | 16 | 0 | Quantum-mechanics/molecular-mechanics energy partitioning |
| `M4-W15-GaussianIntegrals` | `ChemPaperLib/ComputationalChemistry/GaussianIntegrals.lean` | 15 | 0 | Gaussian basis functions and analytic integral evaluation |
| `M4-W17-HartreeFockSCF` | `ChemPaperLib/ComputationalChemistry/HartreeFockSCF.lean` | 15 | 0 | Hartree-Fock theory and the Roothaan-Hall self-consistent field equations |
| `M4-W17-ConfigurationInteraction` | `ChemPaperLib/ComputationalChemistry/ConfigurationInteraction.lean` | 15 | 0 | Configuration interaction and the variational determinant expansion |
| `M4-W17-MollerPlessetPerturbation` | `ChemPaperLib/ComputationalChemistry/MollerPlessetPerturbation.lean` | 15 | 0 | Second-order Moller-Plesset perturbation theory |
| `M4-W17-CoupledClusterExponential` | `ChemPaperLib/ComputationalChemistry/CoupledClusterExponential.lean` | 15 | 0 | Coupled-cluster theory and the exponential ansatz |
| `M4-W17-KohnShamDensityFunctional` | `ChemPaperLib/ComputationalChemistry/KohnShamDensityFunctional.lean` | 15 | 0 | Kohn-Sham density functional theory and Janak's theorem |
| `M4-W17-AlchemicalFreeEnergy` | `ChemPaperLib/ComputationalChemistry/AlchemicalFreeEnergy.lean` | 15 | 0 | Alchemical free-energy estimators: perturbation, integration and Jarzynski |
| `M4-W17-UmbrellaSamplingWHAM` | `ChemPaperLib/ComputationalChemistry/UmbrellaSamplingWHAM.lean` | 15 | 0 | Umbrella sampling, weighted histogram analysis and optimal reweighting |
| `M4-W17-PeriodicBoundaryEwald` | `ChemPaperLib/ComputationalChemistry/PeriodicBoundaryEwald.lean` | 15 | 0 | Periodic boundary conditions and Ewald summation |
| `M4-W17-ThermostatsAndBarostats` | `ChemPaperLib/ComputationalChemistry/ThermostatsAndBarostats.lean` | 15 | 0 | Thermostats, barostats and canonical sampling |
| `M4-W17-VariationalQuantumMonteCarlo` | `ChemPaperLib/ComputationalChemistry/VariationalQuantumMonteCarlo.lean` | 15 | 0 | Variational and diffusion quantum Monte Carlo |
| `M4-W17-TensorNetworkDMRG` | `ChemPaperLib/ComputationalChemistry/TensorNetworkDMRG.lean` | 15 | 0 | Matrix product states and the density matrix renormalisation group |
<!-- generated:domain-table:ComputationalChemistry:end -->

*Assumptions.* Equivariance requires differentiability of the surface and its invariance under the full Euclidean group. Molecular dynamics uses the standard separable Hamiltonian with per-particle masses subject to a positivity structure, and the symplecticity statement is about the map, not a numerical trajectory on a finite grid.

*Remaining catalog targets.* **None.** Every Version 1 catalog module in this domain has graduated into `ChemPaperLib/`; the Version 1 foundation catalog is closed across all 20 domains (see [`catalog/README.md`](../../catalog/README.md)). Future depth beyond Version 1 is tracked in [`ROADMAP.md`](../../ROADMAP.md).

---

## 4. Materials, Interfaces & Applied Chemistry
