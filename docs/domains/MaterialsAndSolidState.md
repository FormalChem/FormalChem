# `MaterialsAndSolidState`

> Part of the [domain catalogue](README.md); this page is English-only — the catalogue index is mirrored in [`../zh-CN/domains/README.md`](../zh-CN/domains/README.md).

<!-- generated:domain-summary:MaterialsAndSolidState:begin -->
23 proved entries; 423 kernel-verified theorems in the `MaterialsAndSolidState` namespace.
<!-- generated:domain-summary:MaterialsAndSolidState:end -->

<!-- generated:domain-table:MaterialsAndSolidState:begin -->
| Entry | Module | Verified theorems | Audited declarations | Content |
|---|---|---:|---:|---|
| `M3-Crystallography` | `ChemPaperLib/MaterialsAndSolidState/Crystallography.lean` | 9 | 0 | Reciprocal lattice biorthogonality, the Laue condition and Bragg diffraction geometry |
| `M3-BandTheory` | `ChemPaperLib/MaterialsAndSolidState/BandTheory.lean` | 16 | 0 | One-dimensional tight-binding dispersion, group velocity, effective mass and the SSH Peierls gap |
| `M4-W2-CrystalPacking` | `ChemPaperLib/MaterialsAndSolidState/CrystalPacking.lean` | 16 | 0 | Atomic packing fractions of the simple-cubic, body-centred-cubic and face-centred-cubic structures from their contact conditions, and the strict ordering simple < body-centred < face-centred < 1 |
| `M4-W5-DulongPetit` | `ChemPaperLib/MaterialsAndSolidState/DulongPetit.lean` | 16 | 0 | Dulong-Petit law and its classical limit |
| `M4-W5-LeverRule` | `ChemPaperLib/MaterialsAndSolidState/LeverRule.lean` | 16 | 0 | Binary alloy eutectic and proeutectic microconstituent fractions |
| `M4-W10-AvramiKinetics` | `ChemPaperLib/MaterialsAndSolidState/AvramiKinetics.lean` | 16 | 0 | Johnson-Mehl-Avrami-Kolmogorov transformation kinetics |
| `M4-W10-BornLandeLattice` | `ChemPaperLib/MaterialsAndSolidState/BornLandeLattice.lean` | 16 | 0 | Born-Lande lattice energy and bulk modulus |
| `M4-W13-CurieWeiss` | `ChemPaperLib/MaterialsAndSolidState/CurieWeiss.lean` | 16 | 0 | Curie-Weiss law and mean-field ferromagnetism |
| `M4-W9-EinsteinHeatCapacity` | `ChemPaperLib/MaterialsAndSolidState/EinsteinHeatCapacity.lean` | 16 | 0 | Einstein model of lattice heat capacity |
| `M4-W13-GriffithFracture` | `ChemPaperLib/MaterialsAndSolidState/GriffithFracture.lean` | 16 | 0 | Griffith criterion for brittle fracture |
| `M4-W13-VoigtReussBounds` | `ChemPaperLib/MaterialsAndSolidState/VoigtReussBounds.lean` | 16 | 0 | Voigt and Reuss bounds for elastic composites |
| `M4-W17-WulffConstruction` | `ChemPaperLib/MaterialsAndSolidState/WulffConstruction.lean` | 15 | 0 | Wulff construction for equilibrium crystal shape |
| `M4-W17-SommerfeldGas` | `ChemPaperLib/MaterialsAndSolidState/SommerfeldGas.lean` | 15 | 0 | Sommerfeld free electron gas |
| `M4-W17-BlochTheorem` | `ChemPaperLib/MaterialsAndSolidState/BlochTheorem.lean` | 15 | 0 | Bloch theorem for periodic potentials |
| `M5-W20-SolidStateDiffusion` | `ChemPaperLib/MaterialsAndSolidState/SolidStateDiffusion.lean` | 18 | 0 | Fick's laws and diffusivity in solids |
| `M5-W23-PointDefects` | `ChemPaperLib/MaterialsAndSolidState/PointDefects.lean` | 20 | 0 | Point defect equilibria in crystals |
| `M5-W23-ScheilSolidification` | `ChemPaperLib/MaterialsAndSolidState/ScheilSolidification.lean` | 21 | 0 | Scheil solidification and solute segregation |
| `M5-W24-MadelungLattice` | `ChemPaperLib/MaterialsAndSolidState/MadelungLattice.lean` | 23 | 0 | Madelung sums and ionic lattice stability |
| `M5-W24-ClassicalNucleation` | `ChemPaperLib/MaterialsAndSolidState/ClassicalNucleation.lean` | 26 | 0 | Classical nucleation theory and the critical nucleus |
| `M5-W27-DrudeConductivity` | `ChemPaperLib/MaterialsAndSolidState/DrudeConductivity.lean` | 29 | 0 | Drude model and metallic conduction |
| `M5-W33-SemiconductorCarriers` | `ChemPaperLib/MaterialsAndSolidState/SemiconductorCarriers.lean` | 25 | 0 | Carrier statistics and the mass-action law in semiconductors |
| `M5-W33-DebyeHeatCapacity` | `ChemPaperLib/MaterialsAndSolidState/DebyeHeatCapacity.lean` | 19 | 0 | Debye temperature scaling, monotonicity and sound-velocity bounds in solids |
| `M5-W37-GruneisenExpansion` | `ChemPaperLib/MaterialsAndSolidState/GruneisenExpansion.lean` | 28 | 0 | Gruneisen relation between thermal expansion and heat capacity |
<!-- generated:domain-table:MaterialsAndSolidState:end -->

*Assumptions.* The rows of a real matrix are the three primitive basis vectors of a periodic lattice in Cartesian coordinates; a physical cell has nonzero determinant and its volume is oriented; the reciprocal basis uses the physicists' convention with a factor of $2\pi$; Miller indices and direct lattice coordinates are integers; plane spacing uses the Euclidean norm on $\mathbb{R}^3$. The Bragg relation describes geometric diffraction with positive wavelength, plane spacing and diffraction order, and omits structure factors, atomic form factors, absorption, superlattices, aperiodic structures and space-group chirality. The chain has one orbital per site, real nearest-neighbour hopping and no interactions or spin–orbit coupling; in the monatomic chain the lattice constant and the hopping are positive, and group velocity and effective mass are read as $E'/\hbar$ and $\hbar^2/E''$ wherever the curvature is nonzero. The SSH chain has two sites per unit cell with alternating real hoppings and a dimerization prescribed independently of lattice energetics; its direct gap compares the two branch energies at the same wave vector.

*Remaining catalog targets.* **None.** Every Version 1 catalog module in this domain has graduated into `ChemPaperLib/`; the Version 1 foundation catalog is closed across all 20 domains (see [`catalog/README.md`](../../catalog/README.md)). Future depth beyond Version 1 is tracked in [`ROADMAP.md`](../../ROADMAP.md).

---
