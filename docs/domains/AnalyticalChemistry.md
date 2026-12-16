# `AnalyticalChemistry`

> Part of the [domain catalogue](README.md); this page is English-only — the catalogue index is mirrored in [`../zh-CN/domains/README.md`](../zh-CN/domains/README.md).

<!-- generated:domain-summary:AnalyticalChemistry:begin -->
23 proved entries; 378 kernel-verified theorems in the `AnalyticalChemistry` namespace.
<!-- generated:domain-summary:AnalyticalChemistry:end -->

<!-- generated:domain-table:AnalyticalChemistry:begin -->
| Entry | Module | Verified theorems | Audited declarations | Content |
|---|---|---:|---:|---|
| `M3-BeerLambert` | `FormalChem/AnalyticalChemistry/BeerLambert.lean` | 15 | 0 | Multi-component absorbance additivity, full-rank identifiability of concentration inversion, operator-norm perturbation bounds, Gauss–Markov optimality of least-squares calibration |
| `M4-W1-SolubilityProductPrecipitation` | `FormalChem/AnalyticalChemistry/SolubilityProductPrecipitation.lean` | 23 | 0 | Solubility-product equilibria, common-ion convexity and selective precipitation criteria |
| `M4-W3-UncertaintyPropagation` | `FormalChem/AnalyticalChemistry/UncertaintyPropagation.lean` | 16 | 0 | First-order uncertainty propagation: the derived variance as a sum of squared partial-derivative terms, monotone in the input uncertainties, with product and quotient relative-error forms |
| `M4-W6-ConductometricTitration` | `FormalChem/AnalyticalChemistry/ConductometricTitration.lean` | 16 | 0 | Conductometric titration and breakpoint identification |
| `M4-W6-DetectionLimitsFiguresOfMerit` | `FormalChem/AnalyticalChemistry/DetectionLimitsFiguresOfMerit.lean` | 16 | 0 | Detection limits and figures of merit for a linear calibration |
| `M4-W6-KineticMethodsOfAnalysis` | `FormalChem/AnalyticalChemistry/KineticMethodsOfAnalysis.lean` | 16 | 0 | Kinetic methods of analysis: initial-rate and fixed-time determinations |
| `M4-W7-QualityControlCharts` | `FormalChem/AnalyticalChemistry/QualityControlCharts.lean` | 16 | 0 | Statistical quality control charts for analytical measurement |
| `M4-W7-RedoxIndicatorTransition` | `FormalChem/AnalyticalChemistry/RedoxIndicatorTransition.lean` | 16 | 0 | Redox indicator transition ranges and end-point detection |
| `M4-W10-MethodValidationStatistics` | `FormalChem/AnalyticalChemistry/MethodValidationStatistics.lean` | 16 | 0 | Statistical comparison of analytical methods: bias, precision and outliers |
| `M4-W10-PhotometricErrorPropagation` | `FormalChem/AnalyticalChemistry/PhotometricErrorPropagation.lean` | 18 | 0 | Photometric error propagation and the optimum transmittance |
| `M4-W10-StandardAdditionAndInternalStandard` | `FormalChem/AnalyticalChemistry/StandardAdditionAndInternalStandard.lean` | 16 | 0 | Standard addition and internal standardization |
| `M4-W10-WeightedCalibrationRegression` | `FormalChem/AnalyticalChemistry/WeightedCalibrationRegression.lean` | 16 | 0 | Weighted least squares for heteroscedastic calibration |
| `M4-W11-ComplexometricAndRedoxTitration` | `FormalChem/AnalyticalChemistry/ComplexometricAndRedoxTitration.lean` | 16 | 0 | Complexometric and redox titration feasibility |
| `M4-W11-IonSelectiveElectrodeSelectivity` | `FormalChem/AnalyticalChemistry/IonSelectiveElectrodeSelectivity.lean` | 16 | 0 | Ion-selective electrode response and Nikolsky-Eisenman selectivity |
| `M4-W11-IsotopeDilutionMassSpectrometry` | `FormalChem/AnalyticalChemistry/IsotopeDilutionMassSpectrometry.lean` | 16 | 0 | Isotope dilution mass spectrometry and optimum blend isotope ratio |
| `M4-W11-SignalAveragingAndFiltering` | `FormalChem/AnalyticalChemistry/SignalAveragingAndFiltering.lean` | 16 | 0 | Signal averaging, filtering and the matched filter |
| `M4-W11-CoulometricAnalysis` | `FormalChem/AnalyticalChemistry/CoulometricAnalysis.lean` | 17 | 0 | Coulometric analysis and Faraday's law |
| `M4-W15-PolyproticSpeciationAndTitration` | `FormalChem/AnalyticalChemistry/PolyproticSpeciationAndTitration.lean` | 16 | 0 | Polyprotic acid speciation, charge balance and titration curves |
| `M4-W15-IsotopePatternMassSpectrometry` | `FormalChem/AnalyticalChemistry/IsotopePatternMassSpectrometry.lean` | 16 | 0 | Isotope patterns in mass spectrometry |
| `M4-W16-FourierTransformInstrumentation` | `FormalChem/AnalyticalChemistry/FourierTransformInstrumentation.lean` | 15 | 0 | Fourier-transform instrumentation: sampling, resolution and apodization |
| `M4-W16-PrincipalComponentCalibration` | `FormalChem/AnalyticalChemistry/PrincipalComponentCalibration.lean` | 15 | 0 | Principal-component calibration and low-rank approximation |
| `M5-W24-ActivityCoefficientsDebyeHuckel` | `FormalChem/AnalyticalChemistry/ActivityCoefficientsDebyeHuckel.lean` | 26 | 0 | Extended Debye-Huckel finite-ion-size activity corrections |
| `M5-W38-VanDeemterDerivation` | `FormalChem/AnalyticalChemistry/VanDeemterDerivation.lean` | 9 | 0 | Dispersion-mixture derivation of the van Deemter plate-height law |
<!-- generated:domain-table:AnalyticalChemistry:end -->

*Assumptions.* Concentrations stand for activities in an ideal dilute solution on a fixed standard scale; the analytical acid concentration is held constant as pH varies, so no titrant dilution is modelled, and the charge balance includes free hydrogen. Beer–Lambert assumes no interaction, fluorescence or scattering, with strictly positive path length. Chromatography assumes $A \ge 0$, $B, C > 0$ and $u > 0$.

*Remaining catalog targets.* **None.** Every Version 1 catalog module in this domain has graduated into [`ChemPaperLib/`](https://github.com/FormalChem/FormalChem/tree/v0.4.0/ChemPaperLib); the Version 1 foundation catalog is closed across all 20 domains (see [`catalog/README.md`](../../catalog/README.md)). Future depth beyond Version 1 is tracked in [`ROADMAP.md`](../../roadmap/ROADMAP.md).
