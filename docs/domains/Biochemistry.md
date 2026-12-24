# `Biochemistry`

> Part of the [domain catalogue](README.md); this page is English-only — the catalogue index is mirrored in [`../zh-CN/domains/README.md`](../zh-CN/domains/README.md).

<!-- generated:domain-summary:Biochemistry:begin -->
8 proved entries; 149 kernel-verified theorems in the `Biochemistry` namespace.
<!-- generated:domain-summary:Biochemistry:end -->

<!-- generated:domain-table:Biochemistry:begin -->
| Entry | Module | Verified theorems | Audited declarations | Content |
|---|---|---:|---:|---|
| `M3-QSSA` | `FormalChem/Biochemistry/QSSA.lean` | 31 | 0 | Michaelis–Menten conservation, and Segel–Slemrod non-asymptotic error bounds for the quasi-steady-state approximation: an interval comparison estimate on the deviation from the complex nullcline bounds transient and forced components without taking a singular limit |
| `M4-W6-OsmoticVirial` | `FormalChem/Biochemistry/OsmoticVirial.lean` | 18 | 0 | Osmotic virial expansion for protein solutions |
| `M4-W6-ScatchardAnalysis` | `FormalChem/Biochemistry/ScatchardAnalysis.lean` | 15 | 0 | Scatchard transformation and its statistical limitations |
| `M4-W11-SequenceAlignmentOptimality` | `FormalChem/Biochemistry/SequenceAlignmentOptimality.lean` | 15 | 0 | Optimality of dynamic programming for sequence alignment |
| `M4-W11-PhotosyntheticQuantumRequirement` | `FormalChem/Biochemistry/PhotosyntheticQuantumRequirement.lean` | 21 | 0 | Z-scheme stoichiometry and the thermodynamic photon requirement of photosynthesis |
| `M4-W15-MembranePotentialGHK` | `FormalChem/Biochemistry/MembranePotentialGHK.lean` | 14 | 0 | Electrochemical potentials and the Goldman-Hodgkin-Katz equation |
| `M4-W16-BisubstrateKinetics` | `FormalChem/Biochemistry/BisubstrateKinetics.lean` | 14 | 0 | Bisubstrate kinetics and mechanism discrimination |
| `M5-W28-EnzymeInhibitionKinetics` | `FormalChem/Biochemistry/EnzymeInhibitionKinetics.lean` | 21 | 0 | Uncompetitive, mixed enzyme inhibition and Dixon-plot diagnostics |
<!-- generated:domain-table:Biochemistry:end -->

*Assumptions.* Steady-state flux analysis assumes a fixed stoichiometric matrix with finite flux bounds; irreversibility is what makes the flux cone pointed (salient), and thermodynamic loop-law filtering remains open. QSSA carries explicit rate and initial-condition positivity with no assumption of a small parameter.

*Remaining catalog targets.* **None.** Every Version 1 catalog module in this domain has graduated into [`ChemPaperLib/`](https://github.com/FormalChem/FormalChem/tree/v0.4.0/ChemPaperLib); the Version 1 foundation catalog is closed across all 20 domains (see [`catalog/README.md`](../../catalog/README.md)). Future depth beyond Version 1 is tracked in [`ROADMAP.md`](../../roadmap/ROADMAP.md).
