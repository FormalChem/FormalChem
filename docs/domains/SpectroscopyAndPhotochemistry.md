# `SpectroscopyAndPhotochemistry`

> Part of the [domain catalogue](README.md); this page is English-only — the catalogue index is mirrored in [`../zh-CN/domains/README.md`](../zh-CN/domains/README.md).

<!-- generated:domain-summary:SpectroscopyAndPhotochemistry:begin -->
19 proved entries; 501 kernel-verified theorems in the `SpectroscopyAndPhotochemistry` namespace.
<!-- generated:domain-summary:SpectroscopyAndPhotochemistry:end -->

<!-- generated:domain-table:SpectroscopyAndPhotochemistry:begin -->
| Entry | Module | Verified theorems | Audited declarations | Content |
|---|---|---:|---:|---|
| `M3-SelectionRules` | `FormalChem/SpectroscopyAndPhotochemistry/SelectionRules.lean` | 30 | 0 | Rule of mutual exclusion for groups with a central involution: with the IR operator anticommuting and the Raman operator commuting with inversion, the two transition matrix elements for the *same pair of inversion eigenstates* cannot both be non-zero; Morse oscillator with finitely many bound levels and the Birge–Sponer dissociation sum |
| `M3-Photophysics` | `FormalChem/SpectroscopyAndPhotochemistry/Photophysics.lean` | 21 | 0 | Jablonski quantum-yield conservation and Stern–Volmer quenching; Lorentzian lineshape from a single damped coherence with $\mathrm{FWHM} = 2/T_2$; weak-excitation Bloch steady-state absorption and dispersion |
| `M4-W5-ChemicalShift` | `FormalChem/SpectroscopyAndPhotochemistry/ChemicalShift.lean` | 16 | 0 | Nuclear shielding, chemical shift and field-independent ppm scale |
| `M4-W10-DopplerBroadening` | `FormalChem/SpectroscopyAndPhotochemistry/DopplerBroadening.lean` | 16 | 0 | Doppler broadening, Gaussian line shape and the Voigt profile |
| `M5-W21-RamanScattering` | `FormalChem/SpectroscopyAndPhotochemistry/RamanScattering.lean` | 27 | 0 | Raman scattering, Stokes-anti-Stokes ratio and polarizability selection rule |
| `M5-W21-FranckCondon` | `FormalChem/SpectroscopyAndPhotochemistry/FranckCondon.lean` | 23 | 0 | Franck-Condon factors, vertical transitions and the reflection principle |
| `M5-W21-TwoLevelRabi` | `FormalChem/SpectroscopyAndPhotochemistry/TwoLevelRabi.lean` | 21 | 0 | Two-level Rabi oscillation and the rotating wave approximation |
| `M5-W23-CircularDichroism` | `FormalChem/SpectroscopyAndPhotochemistry/CircularDichroism.lean` | 18 | 0 | Circular dichroism, rotational strength and the Kuhn dissymmetry factor |
| `M5-W25-LaserGain` | `FormalChem/SpectroscopyAndPhotochemistry/LaserGain.lean` | 33 | 0 | Laser gain, population inversion and the threshold condition |
| `M5-W25-SpinEcho` | `FormalChem/SpectroscopyAndPhotochemistry/SpinEcho.lean` | 34 | 0 | Spin echo, refocusing of static dephasing and transverse relaxation |
| `M5-W25-MoessbauerEffect` | `FormalChem/SpectroscopyAndPhotochemistry/MoessbauerEffect.lean` | 42 | 0 | Moessbauer effect, recoilless fraction and isomer shift |
| `M5-W25-LineShapeTheory` | `FormalChem/SpectroscopyAndPhotochemistry/LineShapeTheory.lean` | 24 | 0 | Kubo lineshape theory, correlation functions and motional narrowing |
| `M5-W31-FermiGoldenRule` | `FormalChem/SpectroscopyAndPhotochemistry/FermiGoldenRule.lean` | 15 | 0 | Fermi golden rule and the regime of exponential decay |
| `M5-W31-ZeemanEffect` | `FormalChem/SpectroscopyAndPhotochemistry/ZeemanEffect.lean` | 26 | 0 | Zeeman effect, Lande g-factor and magnetic sublevel splitting |
| `M5-W31-ResonanceEnergyTransfer` | `FormalChem/SpectroscopyAndPhotochemistry/ResonanceEnergyTransfer.lean` | 38 | 0 | Foerster resonance energy transfer and the sixth-power distance law |
| `M5-W31-ExcitonCoupling` | `FormalChem/SpectroscopyAndPhotochemistry/ExcitonCoupling.lean` | 21 | 0 | Kasha exciton coupling, Davydov splitting and dimer selection rules |
| `M5-W31-RamanDepolarization` | `FormalChem/SpectroscopyAndPhotochemistry/RamanDepolarization.lean` | 35 | 0 | Raman depolarization ratios and vibrational symmetry classification |
| `M5-W36-HyperfineStructure` | `FormalChem/SpectroscopyAndPhotochemistry/HyperfineStructure.lean` | 27 | 0 | Hyperfine structure from nuclear spin coupling |
| `M5-W36-TwoPhotonAbsorption` | `FormalChem/SpectroscopyAndPhotochemistry/TwoPhotonAbsorption.lean` | 34 | 0 | Two-photon absorption and its quadratic intensity dependence |
<!-- generated:domain-table:SpectroscopyAndPhotochemistry:end -->

*Assumptions.* The selection-rule development is representation-theoretic and deliberately abstract: a group with a central involution acting linearly over a field of characteristic $\ne 2$, with a group-invariant bilinear form that may be degenerate or nonsymmetric. A state with mixed parity is explicitly excluded—the docstring gives the counterexample—so the theorem is about inversion eigenstates. The Morse model requires positive harmonic frequency and anharmonicity below one for a bound ground state. Photophysics assumes a stationary excited population, first-order radiative decay, nonnegative nonradiative and quenching rates, no excimer formation, a single homogeneous $T_2$ with no Doppler or instrumental broadening, and the rotating-wave approximation for Bloch.

*Remaining catalog targets.* **None.** Every Version 1 catalog module in this domain has graduated into [`ChemPaperLib/`](https://github.com/FormalChem/FormalChem/tree/v0.4.0/ChemPaperLib); the Version 1 foundation catalog is closed across all 20 domains (see [`catalog/README.md`](../../catalog/README.md)). Future depth beyond Version 1 is tracked in [`ROADMAP.md`](../../roadmap/ROADMAP.md).

---

## 3. Chemical Subdisciplines & Computation
