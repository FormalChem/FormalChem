# `Biochemistry`

> Part of the [domain catalogue](README.md); this page is English-only — the catalogue index is mirrored in [`../zh-CN/domains/README.md`](../zh-CN/domains/README.md).

<!-- generated:domain-summary:Biochemistry:begin -->
26 proved entries; 417 kernel-verified theorems in the `Biochemistry` namespace.
<!-- generated:domain-summary:Biochemistry:end -->

<!-- generated:domain-table:Biochemistry:begin -->
| Entry | Module | Verified theorems | Audited declarations | Content |
|---|---|---:|---:|---|
| `M2-FluxCone` | `ChemPaperLib/Biochemistry/FluxCone.lean` | 10 | 0 | Pointed irreversible steady-state flux cones, support-minimal elementary flux modes, uniqueness up to positive scaling, equivalence with extreme rays, conic-span decomposition, reversible splitting |
| `M2-FBA` | `ChemPaperLib/Biochemistry/FBA.lean` | 10 | 0 | Bounded steady-state flux polytope compactness, primal attainment, weak and strong LP duality, complementary slackness, conserved metabolite pool invariants and species upper bounds |
| `M3-QSSA` | `ChemPaperLib/Biochemistry/QSSA.lean` | 24 | 0 | Michaelis–Menten conservation, and Segel–Slemrod non-asymptotic error bounds for the quasi-steady-state approximation: an interval comparison estimate on the deviation from the complex nullcline bounds transient and forced components without taking a singular limit |
| `M4-W1-HaldaneRelationReversibleKinetics` | `ChemPaperLib/Biochemistry/HaldaneRelationReversibleKinetics.lean` | 23 | 0 | Reversible enzyme kinetics, detailed balance and the Haldane relation |
| `M4-W3-TwoStateProteinFolding` | `ChemPaperLib/Biochemistry/TwoStateProteinFolding.lean` | 16 | 0 | Two-state folding: the folded fraction from the equilibrium constant, decreasing in folding free energy and denaturant with a midpoint at zero free energy, and a van 't Hoff slope that equals the calorimetric enthalpy |
| `M4-W6-DegreeOfReductionBalance` | `ChemPaperLib/Biochemistry/DegreeOfReductionBalance.lean` | 16 | 0 | Degree of reduction and theoretical biomass yields |
| `M4-W6-OsmoticVirial` | `ChemPaperLib/Biochemistry/OsmoticVirial.lean` | 16 | 0 | Osmotic virial expansion for protein solutions |
| `M4-W7-ProteinChargeIsoelectricPoint` | `ChemPaperLib/Biochemistry/ProteinChargeIsoelectricPoint.lean` | 16 | 0 | Net protein charge, buffering and the isoelectric point |
| `M4-W6-ScatchardAnalysis` | `ChemPaperLib/Biochemistry/ScatchardAnalysis.lean` | 16 | 0 | Scatchard transformation and its statistical limitations |
| `M4-W11-ProteinLigandBindingAdair` | `ChemPaperLib/Biochemistry/ProteinLigandBindingAdair.lean` | 15 | 0 | Binding polynomials, Adair equation and the Hill coefficient |
| `M4-W11-EnergyChargeCoupling` | `ChemPaperLib/Biochemistry/EnergyChargeCoupling.lean` | 16 | 0 | Adenylate energy charge and thermodynamic coupling |
| `M4-W11-NucleicAcidMelting` | `ChemPaperLib/Biochemistry/NucleicAcidMelting.lean` | 16 | 0 | Nucleic acid melting, nearest-neighbour additivity and hybridisation |
| `M4-W11-ProtonMotiveForce` | `ChemPaperLib/Biochemistry/ProtonMotiveForce.lean` | 16 | 0 | Chemiosmotic coupling and the proton motive force |
| `M4-W11-SequenceAlignmentOptimality` | `ChemPaperLib/Biochemistry/SequenceAlignmentOptimality.lean` | 16 | 0 | Optimality of dynamic programming for sequence alignment |
| `M4-W11-EnzymeTemperatureOptimum` | `ChemPaperLib/Biochemistry/EnzymeTemperatureOptimum.lean` | 16 | 0 | Enzyme temperature optima from Arrhenius activation and thermal inactivation |
| `M4-W11-PhotosyntheticQuantumRequirement` | `ChemPaperLib/Biochemistry/PhotosyntheticQuantumRequirement.lean` | 16 | 0 | Z-scheme stoichiometry and the thermodynamic photon requirement of photosynthesis |
| `M4-W11-PHRateProfile` | `ChemPaperLib/Biochemistry/PHRateProfile.lean` | 16 | 0 | pH-rate profiles and active-site ionisation |
| `M4-W15-AllostericMWCModel` | `ChemPaperLib/Biochemistry/AllostericMWCModel.lean` | 15 | 0 | The Monod-Wyman-Changeux two-state allosteric model |
| `M4-W15-MetabolicControlAnalysis` | `ChemPaperLib/Biochemistry/MetabolicControlAnalysis.lean` | 15 | 0 | Metabolic control analysis: summation and connectivity theorems |
| `M4-W15-MembranePotentialGHK` | `ChemPaperLib/Biochemistry/MembranePotentialGHK.lean` | 15 | 0 | Electrochemical potentials and the Goldman-Hodgkin-Katz equation |
| `M4-W15-ZeroOrderUltrasensitivity` | `ChemPaperLib/Biochemistry/ZeroOrderUltrasensitivity.lean` | 15 | 0 | Zero-order ultrasensitivity in covalent modification cycles |
| `M4-W15-WymanLinkage` | `ChemPaperLib/Biochemistry/WymanLinkage.lean` | 15 | 0 | Wyman linkage relations between ligand and effector binding |
| `M4-W15-KineticProofreading` | `ChemPaperLib/Biochemistry/KineticProofreading.lean` | 15 | 0 | Kinetic proofreading and the energetic cost of fidelity |
| `M4-W16-BisubstrateKinetics` | `ChemPaperLib/Biochemistry/BisubstrateKinetics.lean` | 16 | 0 | Bisubstrate kinetics and mechanism discrimination |
| `M4-W16-PathwayThermodynamicFeasibility` | `ChemPaperLib/Biochemistry/PathwayThermodynamicFeasibility.lean` | 16 | 0 | Thermodynamic feasibility of steady-state pathway fluxes |
| `M5-W28-EnzymeInhibitionKinetics` | `ChemPaperLib/Biochemistry/EnzymeInhibitionKinetics.lean` | 21 | 0 | Uncompetitive, mixed enzyme inhibition and Dixon-plot diagnostics |
<!-- generated:domain-table:Biochemistry:end -->

*Assumptions.* Steady-state flux analysis assumes a fixed stoichiometric matrix with finite flux bounds; irreversibility is what makes the flux cone pointed (salient), and thermodynamic loop-law filtering remains open. QSSA carries explicit rate and initial-condition positivity with no assumption of a small parameter.

*Remaining catalog targets.* **None.** Every Version 1 catalog module in this domain has graduated into `ChemPaperLib/`; the Version 1 foundation catalog is closed across all 20 domains (see [`catalog/README.md`](../../catalog/README.md)). Future depth beyond Version 1 is tracked in [`ROADMAP.md`](../../ROADMAP.md).
