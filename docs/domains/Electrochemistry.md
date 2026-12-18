# `Electrochemistry`

> Part of the [domain catalogue](README.md); this page is English-only — the catalogue index is mirrored in [`../zh-CN/domains/README.md`](../zh-CN/domains/README.md).

<!-- generated:domain-summary:Electrochemistry:begin -->
16 proved entries; 367 kernel-verified theorems in the `Electrochemistry` namespace.
<!-- generated:domain-summary:Electrochemistry:end -->

<!-- generated:domain-table:Electrochemistry:begin -->
| Entry | Module | Verified theorems | Audited declarations | Content |
|---|---|---:|---:|---|
| `M4-W6-CellEfficiency` | `FormalChem/Electrochemistry/CellEfficiency.lean` | 21 | 0 | Voltage, faradaic and energy efficiency of electrochemical cells |
| `M4-W6-FaradayLaws` | `FormalChem/Electrochemistry/FaradayLaws.lean` | 23 | 0 | Faraday's laws of electrolysis |
| `M4-W12-OverpotentialDecomposition` | `FormalChem/Electrochemistry/OverpotentialDecomposition.lean` | 21 | 0 | Decomposition of cell overpotential |
| `M4-W12-CorrosionMixedPotential` | `FormalChem/Electrochemistry/CorrosionMixedPotential.lean` | 21 | 0 | Mixed-potential theory of corrosion |
| `M4-W16-RandlesSevcik` | `FormalChem/Electrochemistry/RandlesSevcik.lean` | 15 | 0 | Randles-Sevcik peak current for reversible voltammetry |
| `M5-W19-NernstPlanck` | `FormalChem/Electrochemistry/NernstPlanck.lean` | 27 | 0 | Nernst-Planck transport and transport numbers |
| `M5-W19-GouyChapman` | `FormalChem/Electrochemistry/GouyChapman.lean` | 23 | 0 | Gouy-Chapman diffuse layer and Grahame equation |
| `M5-W22-DonnanEquilibrium` | `FormalChem/Electrochemistry/DonnanEquilibrium.lean` | 22 | 0 | Donnan membrane equilibrium |
| `M5-W24-KohlrauschConductivity` | `FormalChem/Electrochemistry/KohlrauschConductivity.lean` | 23 | 0 | Kohlrausch law and the Debye-Huckel-Onsager limiting law |
| `M5-W24-WarburgImpedance` | `FormalChem/Electrochemistry/WarburgImpedance.lean` | 21 | 0 | Warburg impedance of semi-infinite diffusion |
| `M5-W26-LimitingCurrent` | `FormalChem/Electrochemistry/LimitingCurrent.lean` | 25 | 0 | Diffusion-limited current and the mass-transfer coefficient |
| `M5-W28-LiquidJunction` | `FormalChem/Electrochemistry/LiquidJunction.lean` | 28 | 0 | Liquid junction potential and the Henderson approximation |
| `M5-W30-PorousElectrodeImpedance` | `FormalChem/Electrochemistry/PorousElectrodeImpedance.lean` | 29 | 0 | de Levie transmission-line impedance of porous electrodes |
| `M5-W33-CottrellResponse` | `FormalChem/Electrochemistry/CottrellResponse.lean` | 23 | 0 | Cottrell current for a potential step |
| `M5-W33-RotatingDisk` | `FormalChem/Electrochemistry/RotatingDisk.lean` | 23 | 0 | Rotating disk electrode and the Levich equation |
| `M5-W37-SandEquation` | `FormalChem/Electrochemistry/SandEquation.lean` | 22 | 0 | Sand equation for chronopotentiometry |
<!-- generated:domain-table:Electrochemistry:end -->

*Assumptions.* Marcus uses the zero-coupling diabatic approximation with a common positive force constant and an arithmetic-mean reorganization energy; the cross relation additionally assumes a geometric-mean prefactor. HER assumes an inward-flux rate condition and site conservation; the nonzero-current result additionally assumes $\eta \ne 0$ and `p.ThermodynamicallyConsistent`, while strict HER polarization monotonicity assumes `VHTBVParams` (positive base rates, $f > 0$, and $\alpha_V, \alpha_H \in [0,1]$). OER assumes positive rate constants on the four-step cycle, with the monotonicity dichotomy controlled by the transfer coefficients $\alpha_i$. The scaling-wall suite assumes the linear relation $\Delta G_{\mathrm{OOH}} = \Delta G_{\mathrm{OH}} + c$ along the four-electron cycle at equilibrium potential $U$; its bounds concern limiting-step energies and theoretical overpotentials, and a parameter family attains them.

*Remaining catalog targets.* **None.** Every Version 1 catalog module in this domain has graduated into [`ChemPaperLib/`](https://github.com/FormalChem/FormalChem/tree/v0.4.0/ChemPaperLib); the Version 1 foundation catalog is closed across all 20 domains (see [`catalog/README.md`](../../catalog/README.md)). Future depth beyond Version 1 is tracked in [`ROADMAP.md`](../../roadmap/ROADMAP.md).
