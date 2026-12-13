# `QuantumChemistry`

> Part of the [domain catalogue](README.md); this page is English-only — the catalogue index is mirrored in [`../zh-CN/domains/README.md`](../zh-CN/domains/README.md).

<!-- generated:domain-summary:QuantumChemistry:begin -->
25 proved entries; 845 kernel-verified theorems; 1 statement-audited entries carrying 2 audited declarations in the `QuantumChemistry` namespace.
<!-- generated:domain-summary:QuantumChemistry:end -->

<!-- generated:domain-table:QuantumChemistry:begin -->
| Entry | Module | Verified theorems | Audited declarations | Content |
|---|---|---:|---:|---|
| `M3-HohenbergKohnAndHuckel` | `FormalChem/QuantumChemistry/HohenbergKohnAndHuckel.lean` | 16 | 0 | Discrete Hohenberg–Kohn theorems on a finite lattice, and Hückel spectra for cyclic and open chains |
| `Conjecture-PerdewSun-ExactExchangeBound` | `Conjectures/PerdewSunFx` | 61 | 0 | Perdew–Sun exact-exchange conjecture: a kernel-checked $F_x < 1.20$ bound and an exact two-electron radial transfer theorem |
| `Conjecture-Muller-AtomicQ2-PowerThreshold` | `Conjectures/MullerQ2Atomic` | 149 | 0 | Conditional Müller lower-bound counterexample at physical spin $q=2$ (neon-like atom) under explicit continuum-model and interval-endpoint hypotheses, plus conditional two-sided CHF continuum disproofs and conditional power-functional violation thresholds for $\alpha \in (1/2, 1]$ on two-electron helium-like atoms ($\alpha = 1/2$ endpoint lower bound cited from Frank–Lieb–Seiringer–Siedentop 2007) |
| `Conjecture-Be-IonizationBound` | `Conjectures/BeIonization` | 23 | 0 | Beryllium ionization bound $N_c(4) \le 6$, conditional on `AtomicSpectralModel`, via constant-screen quadratic removal, an 11-leaf Bernstein screen certificate and four rational Riccati supersolutions |
| `Conjecture-UniversalIonization` | `Conjectures/UniversalIonization` | 62 | 0 | Cosine sum-of-squares certificates for radial excess charge and conditional non-asymptotic ionization bounds |
| `CMP-BrillouinStationarity` | `ComparatorChallenges/BrillouinStationarity.lean` | 0 | 2 | `statement_audited`. For symmetric $F$ and an orthogonal occupied projector $P$, stationarity under every skew-symmetric rotation generator implies the block $(1-P)FP$ of the Fock matrix vanishes |
| `M4-W16-KramersDegeneracy` | `FormalChem/QuantumChemistry/KramersDegeneracy.lean` | 15 | 0 | Kramers degeneracy from time-reversal symmetry |
| `M5-W20-LowdinOrthogonalization` | `FormalChem/QuantumChemistry/LowdinOrthogonalization.lean` | 24 | 0 | Lowdin symmetric orthogonalization of nonorthogonal orbitals |
| `M5-W21-SlaterCondonRules` | `FormalChem/QuantumChemistry/SlaterCondonRules.lean` | 17 | 0 | Slater-Condon rules for matrix elements between determinants |
| `M5-W22-ClebschGordan` | `FormalChem/QuantumChemistry/ClebschGordan.lean` | 28 | 0 | Clebsch-Gordan series and addition of angular momenta |
| `M5-W23-AdditionTheorem` | `FormalChem/QuantumChemistry/AdditionTheorem.lean` | 20 | 0 | Spherical harmonic addition theorem and Unsold theorem |
| `M5-W27-VirialTheorem` | `FormalChem/QuantumChemistry/VirialTheorem.lean` | 23 | 0 | Virial theorem for Coulombic eigenstates |
| `M5-W27-MollerPlesset` | `FormalChem/QuantumChemistry/MollerPlesset.lean` | 25 | 0 | Moller-Plesset second-order correlation energy |
| `M5-W28-DegeneratePerturbation` | `FormalChem/QuantumChemistry/DegeneratePerturbation.lean` | 14 | 0 | Degenerate perturbation theory and secular equations |
| `M5-W28-HylleraasUndheimMacDonald` | `FormalChem/QuantumChemistry/HylleraasUndheimMacDonald.lean` | 13 | 0 | Hylleraas-Undheim-MacDonald interlacing theorem |
| `M5-W29-Koopmans` | `FormalChem/QuantumChemistry/Koopmans.lean` | 14 | 0 | Koopmans theorem for ionization potentials |
| `M5-W29-PulayForces` | `FormalChem/QuantumChemistry/PulayForces.lean` | 11 | 0 | Pulay forces and analytic gradients in finite basis sets |
| `M5-W29-RoothaanHall` | `FormalChem/QuantumChemistry/RoothaanHall.lean` | 17 | 0 | Roothaan-Hall self-consistent field equations |
| `M5-W29-FermiGoldenRule` | `FormalChem/QuantumChemistry/FermiGoldenRule.lean` | 17 | 0 | Fermi golden rule from time-dependent perturbation theory |
| `M5-W32-SecondQuantization` | `FormalChem/QuantumChemistry/SecondQuantization.lean` | 26 | 0 | Second quantization, anticommutation and Wick theorem |
| `M5-W32-WignerEckart` | `FormalChem/QuantumChemistry/WignerEckart.lean` | 12 | 0 | Wigner-Eckart theorem for spherical tensor operators |
| `M5-W33-CoordinateScaling` | `FormalChem/QuantumChemistry/CoordinateScaling.lean` | 44 | 0 | Coordinate scaling and the virial relation for density functionals |
| `M5-W35-JahnTeller` | `FormalChem/QuantumChemistry/JahnTeller.lean` | 99 | 0 | Jahn-Teller theorem for orbitally degenerate states |
| `M5-W36-CoupledCluster` | `FormalChem/QuantumChemistry/CoupledCluster.lean` | 35 | 0 | Coupled-cluster exponential ansatz and correlation energy |
| `M5-W37-ThomasFermi` | `FormalChem/QuantumChemistry/ThomasFermi.lean` | 35 | 0 | Thomas-Fermi kinetic functional and its virial |
| `M5-W38-UniformElectronGas` | `FormalChem/QuantumChemistry/UniformElectronGas.lean` | 45 | 0 | Uniform electron gas and Dirac exchange energy |
<!-- generated:domain-table:QuantumChemistry:end -->

*Assumptions.* The one-particle Hamiltonian has a real symmetric kinetic matrix and a diagonal external potential on a finite lattice; states have real amplitudes and unit squared norm. The first density theorem assumes a variational ground state whose ground eigenspace for the first potential is one-dimensional, and recovery of the potential difference uses a shared eigenstate with full support. The constrained search ranges over representable densities of total mass one. The Hückel ring (at least three sites) and open chain use orthonormal site orbitals, a common site energy and nearest-neighbour hopping for independent π electrons; the two-site model uses a real hopping amplitude, taken positive in the explicit construction.

*Remaining catalog targets.* **None.** Every Version 1 catalog module in this domain has graduated into [`ChemPaperLib/`](https://github.com/FormalChem/FormalChem/tree/v0.4.0/ChemPaperLib); the Version 1 foundation catalog is closed across all 20 domains (see [`catalog/README.md`](../../catalog/README.md)). Future depth beyond Version 1 is tracked in [`ROADMAP.md`](../../roadmap/ROADMAP.md).
