# `Biochemistry`

> Part of the [domain catalogue](README.md); this page is English-only — the catalogue index is mirrored in [`../zh-CN/domains/README.md`](../zh-CN/domains/README.md).

<!-- generated:domain-summary:Biochemistry:begin -->
24 proved entries; 379 kernel-verified theorems in the `Biochemistry` namespace.
<!-- generated:domain-summary:Biochemistry:end -->

<!-- generated:domain-table:Biochemistry:begin -->
| Entry | Module | Verified theorems | Audited declarations | Content |
|---|---|---:|---:|---|
| `M2-FluxCone` | `FormalChem/Biochemistry/FluxCone.lean` | 10 | 0 | Pointed irreversible steady-state flux cones, support-minimal elementary flux modes, uniqueness up to positive scaling, equivalence with extreme rays, conic-span decomposition, reversible splitting |
| `M2-FBA` | `FormalChem/Biochemistry/FBA.lean` | 10 | 0 | Bounded steady-state flux polytope compactness, primal attainment, weak and strong LP duality, complementary slackness, conserved metabolite pool invariants and species upper bounds |
| `M3-QSSA` | `FormalChem/Biochemistry/QSSA.lean` | 31 | 0 | Michaelis–Menten conservation, and Segel–Slemrod non-asymptotic error bounds for the quasi-steady-state approximation: an interval comparison estimate on the deviation from the complex nullcline bounds transient and forced components without taking a singular limit |
| `M4-W1-HaldaneRelationReversibleKinetics` | `FormalChem/Biochemistry/HaldaneRelationReversibleKinetics.lean` | 22 | 0 | Reversible enzyme kinetics, detailed balance and the Haldane relation |
| `M4-W3-TwoStateProteinFolding` | `FormalChem/Biochemistry/TwoStateProteinFolding.lean` | 15 | 0 | Two-state folding: the folded fraction from the equilibrium constant, decreasing in folding free energy and denaturant with a midpoint at zero free energy, and a van 't Hoff slope that equals the calorimetric enthalpy |
| `M4-W6-DegreeOfReductionBalance` | `FormalChem/Biochemistry/DegreeOfReductionBalance.lean` | 15 | 0 | Degree of reduction and theoretical biomass yields |
| `M4-W6-OsmoticVirial` | `FormalChem/Biochemistry/OsmoticVirial.lean` | 16 | 0 | Osmotic virial expansion for protein solutions |
| `M4-W7-ProteinChargeIsoelectricPoint` | `FormalChem/Biochemistry/ProteinChargeIsoelectricPoint.lean` | 18 | 0 | Net protein charge, buffering and the isoelectric point |
| `M4-W6-ScatchardAnalysis` | `FormalChem/Biochemistry/ScatchardAnalysis.lean` | 15 | 0 | Scatchard transformation and its statistical limitations |
| `M4-W11-EnergyChargeCoupling` | `FormalChem/Biochemistry/EnergyChargeCoupling.lean` | 15 | 0 | Adenylate energy charge and thermodynamic coupling |
| `M4-W11-NucleicAcidMelting` | `FormalChem/Biochemistry/NucleicAcidMelting.lean` | 15 | 0 | Nucleic acid melting, nearest-neighbour additivity and hybridisation |
| `M4-W11-ProtonMotiveForce` | `FormalChem/Biochemistry/ProtonMotiveForce.lean` | 15 | 0 | Chemiosmotic coupling and the proton motive force |
| `M4-W11-SequenceAlignmentOptimality` | `FormalChem/Biochemistry/SequenceAlignmentOptimality.lean` | 15 | 0 | Optimality of dynamic programming for sequence alignment |
| `M4-W11-EnzymeTemperatureOptimum` | `FormalChem/Biochemistry/EnzymeTemperatureOptimum.lean` | 15 | 0 | Enzyme temperature optima from Arrhenius activation and thermal inactivation |
| `M4-W11-PhotosyntheticQuantumRequirement` | `FormalChem/Biochemistry/PhotosyntheticQuantumRequirement.lean` | 15 | 0 | Z-scheme stoichiometry and the thermodynamic photon requirement of photosynthesis |
| `M4-W11-PHRateProfile` | `FormalChem/Biochemistry/PHRateProfile.lean` | 15 | 0 | pH-rate profiles and active-site ionisation |
| `M4-W15-AllostericMWCModel` | `FormalChem/Biochemistry/AllostericMWCModel.lean` | 16 | 0 | The Monod-Wyman-Changeux two-state allosteric model |
| `M4-W15-MetabolicControlAnalysis` | `FormalChem/Biochemistry/MetabolicControlAnalysis.lean` | 15 | 0 | Metabolic control analysis: summation and connectivity theorems |
| `M4-W15-MembranePotentialGHK` | `FormalChem/Biochemistry/MembranePotentialGHK.lean` | 14 | 0 | Electrochemical potentials and the Goldman-Hodgkin-Katz equation |
| `M4-W15-ZeroOrderUltrasensitivity` | `FormalChem/Biochemistry/ZeroOrderUltrasensitivity.lean` | 14 | 0 | Zero-order ultrasensitivity in covalent modification cycles |
| `M4-W15-KineticProofreading` | `FormalChem/Biochemistry/KineticProofreading.lean` | 14 | 0 | Kinetic proofreading and the energetic cost of fidelity |
| `M4-W16-BisubstrateKinetics` | `FormalChem/Biochemistry/BisubstrateKinetics.lean` | 14 | 0 | Bisubstrate kinetics and mechanism discrimination |
| `M4-W16-PathwayThermodynamicFeasibility` | `FormalChem/Biochemistry/PathwayThermodynamicFeasibility.lean` | 14 | 0 | Thermodynamic feasibility of steady-state pathway fluxes |
| `M5-W28-EnzymeInhibitionKinetics` | `FormalChem/Biochemistry/EnzymeInhibitionKinetics.lean` | 21 | 0 | Uncompetitive, mixed enzyme inhibition and Dixon-plot diagnostics |
<!-- generated:domain-table:Biochemistry:end -->

*Assumptions.* Steady-state flux analysis assumes a fixed stoichiometric matrix with finite flux bounds; irreversibility is what makes the flux cone pointed (salient), and thermodynamic loop-law filtering remains open. QSSA carries explicit rate and initial-condition positivity with no assumption of a small parameter.

*Remaining catalog targets.* **None.** Every Version 1 catalog module in this domain has graduated into [`ChemPaperLib/`](https://github.com/FormalChem/FormalChem/tree/v0.4.0/ChemPaperLib); the Version 1 foundation catalog is closed across all 20 domains (see [`catalog/README.md`](../../catalog/README.md)). Future depth beyond Version 1 is tracked in [`ROADMAP.md`](../../roadmap/ROADMAP.md).
