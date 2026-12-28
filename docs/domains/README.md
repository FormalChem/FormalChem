# Domain Catalogue

> Chinese edition: [`../zh-CN/domains/README.md`](../zh-CN/domains/README.md). The English pages are authoritative; this index is maintained in the same commit as the Chinese one.

The registered domains — the scientific domains plus the `Composition` interface domain, `Megatheorems` and `Meta` — fix where chemistry lives in the repository. This index carries the registry totals and the coverage matrix; each domain has its own page recording what is verified there, the premises the results rest on, and where the next depth lies.

Every figure on this page and on the domain pages is generated from [`formalization.yaml`](../../formalization.yaml) by [`scripts/docs_build.py`](../../scripts/docs_build.py), so it cannot drift from the registry. The per-domain pages are English-only; the bilingual scope is defined in [`../README.md`](../README.md). [`../ASSUMPTION_LEDGER.md`](../ASSUMPTION_LEDGER.md) answers the complementary question, structure by structure: under which premises does each result hold, and what fails when a premise is violated. [`PROOFS.md`](../PROOFS.md) remains the authoritative per-theorem index.

## Status summary

<!-- generated:stats:begin -->
- **5,835** kernel-verified theorems
- **266** proved entries of **267** registry entries
- **0** statement-audited entries (**0** hash-locked audited declarations)
- **22** registered namespaces (20 not counting the two infrastructure ones)
<!-- generated:stats:end -->

<!-- generated:bykind:begin -->
By entry kind (verified theorems): `core_library` **5,835** (266 proved + 1 statement-audited).
<!-- generated:bykind:end -->

<!-- generated:bylayer:begin -->
By layer: Layer 1 — 44 proved entries / 1,001 theorems; Layer 2 — 75 proved entries / 1,960 theorems; Layer 3 — 75 proved entries / 1,265 theorems; Layer 4 — 72 proved + 1 audited entries / 1,609 theorems.
<!-- generated:bylayer:end -->

Two facts the counts do not carry. First, the Version 1 foundation catalog is closed: every in-scope module has graduated into [`ChemPaperLib/`](https://github.com/FormalChem/FormalChem/tree/v0.4.0/ChemPaperLib), and the few that did not are marked out of scope, leaving no active module targets. Second, `Megatheorems` holds no registered axiom, so every registered proved theorem uses the `standard_only` profile (`propext`, `Classical.choice`, `Quot.sound`).

## Domain matrix

<!-- generated:matrix:begin -->
| Domain | Layer | Proved entries | Audited entries | Verified theorems | Audited declarations |
|---|:---:|---:|---:|---:|---:|
| `Foundations` | 1 | 19 | 0 | 288 | 0 |
| `Dynamics` | 1 | 11 | 0 | 313 | 0 |
| `Composition` | 1 | 14 | 0 | 400 | 0 |
| `Megatheorems` | 1 | 0 | 0 | 0 | 0 |
| `Meta` | 1 | 0 | 0 | 0 | 0 |
| `Structure` | 2 | 15 | 0 | 308 | 0 |
| `QuantumChemistry` | 2 | 15 | 0 | 484 | 0 |
| `Thermodynamics` | 2 | 9 | 0 | 213 | 0 |
| `StatisticalMechanics` | 2 | 11 | 0 | 284 | 0 |
| `Kinetics` | 2 | 11 | 0 | 300 | 0 |
| `SpectroscopyAndPhotochemistry` | 2 | 14 | 0 | 371 | 0 |
| `OrganicAndInorganic` | 3 | 19 | 0 | 286 | 0 |
| `Biochemistry` | 3 | 8 | 0 | 149 | 0 |
| `AnalyticalChemistry` | 3 | 16 | 0 | 287 | 0 |
| `NuclearAndRadiochemistry` | 3 | 15 | 0 | 266 | 0 |
| `ComputationalChemistry` | 3 | 17 | 0 | 277 | 0 |
| `SurfaceAndCatalysis` | 4 | 7 | 0 | 125 | 0 |
| `Electrochemistry` | 4 | 11 | 0 | 266 | 0 |
| `MaterialsAndSolidState` | 4 | 13 | 0 | 269 | 0 |
| `PolymerAndSoftMatter` | 4 | 13 | 0 | 342 | 0 |
| `ChemicalEngineering` | 4 | 14 | 1 | 310 | 0 |
| `EnvironmentalAndGeochemistry` | 4 | 14 | 0 | 297 | 0 |
| **Total** | | **266** | **1** | **5,835** | **0** |
<!-- generated:matrix:end -->

## Domain pages

### Layer 1 — Mathematical & Systems Foundations

- [`Foundations`](Foundations.md)
- [`Dynamics`](Dynamics.md)
- [`Composition`](Composition.md)
- [`Megatheorems`](Megatheorems.md)
- [`Meta`](Meta.md)

### Layer 2 — Core Physical & Theoretical Chemistry

- [`Structure`](Structure.md)
- [`QuantumChemistry`](QuantumChemistry.md)
- [`Thermodynamics`](Thermodynamics.md)
- [`StatisticalMechanics`](StatisticalMechanics.md)
- [`Kinetics`](Kinetics.md)
- [`SpectroscopyAndPhotochemistry`](SpectroscopyAndPhotochemistry.md)

### Layer 3 — Chemical Subdisciplines & Computation

- [`OrganicAndInorganic`](OrganicAndInorganic.md)
- [`Biochemistry`](Biochemistry.md)
- [`AnalyticalChemistry`](AnalyticalChemistry.md)
- [`NuclearAndRadiochemistry`](NuclearAndRadiochemistry.md)
- [`ComputationalChemistry`](ComputationalChemistry.md)

### Layer 4 — Materials, Interfaces & Applied Chemistry

- [`SurfaceAndCatalysis`](SurfaceAndCatalysis.md)
- [`Electrochemistry`](Electrochemistry.md)
- [`MaterialsAndSolidState`](MaterialsAndSolidState.md)
- [`PolymerAndSoftMatter`](PolymerAndSoftMatter.md)
- [`ChemicalEngineering`](ChemicalEngineering.md)
- [`EnvironmentalAndGeochemistry`](EnvironmentalAndGeochemistry.md)
