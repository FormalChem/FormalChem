# Domain Catalogue

> Chinese edition: [`../zh-CN/domains/README.md`](../zh-CN/domains/README.md). The English pages are authoritative; this index is maintained in the same commit as the Chinese one.

The registered domains — the scientific domains plus the `Composition` interface domain, `Megatheorems` and `Meta` — fix where chemistry lives in the repository. This index carries the registry totals and the coverage matrix; each domain has its own page recording what is verified there, the premises the results rest on, and where the next depth lies.

Every figure on this page and on the domain pages is generated from [`formalization.yaml`](../../formalization.yaml) by [`scripts/docs_build.py`](../../scripts/docs_build.py), so it cannot drift from the registry. The per-domain pages are English-only; the bilingual scope is defined in [`../README.md`](../README.md). [`../ASSUMPTION_LEDGER.md`](../ASSUMPTION_LEDGER.md) answers the complementary question, structure by structure: under which premises does each result hold, and what fails when a premise is violated. [`PROOFS.md`](../../PROOFS.md) remains the authoritative per-theorem index.

## Status summary

<!-- generated:stats:begin -->
- **8,762** kernel-verified theorems
- **400** proved entries of **408** registry entries
- **8** statement-audited entries (**18** hash-locked audited declarations)
- **22** registered namespaces (20 not counting the two infrastructure ones)
<!-- generated:stats:end -->

<!-- generated:bykind:begin -->
By entry kind (verified theorems): `core_library` **7,644** (377 proved); `paper` **151** (8 proved); `conjecture` **966** (14 proved + 1 statement-audited); `comparator` **1** (1 proved + 7 statement-audited).
<!-- generated:bykind:end -->

<!-- generated:bylayer:begin -->
By layer: Layer 1 — 42 proved entries / 910 theorems; Layer 2 — 140 proved + 5 audited entries / 3,806 theorems / 10 audited declarations; Layer 3 — 111 proved entries / 1,808 theorems; Layer 4 — 107 proved + 3 audited entries / 2,238 theorems / 8 audited declarations.
<!-- generated:bylayer:end -->

Two facts the counts do not carry. First, the Version 1 foundation catalog is closed: every in-scope module has graduated into [`ChemPaperLib/`](https://github.com/FormalChem/FormalChem/tree/v0.4.0/ChemPaperLib), and the few that did not are marked out of scope, leaving no active module targets. Second, `Megatheorems` holds no registered axiom, so every registered proved theorem uses the `standard_only` profile (`propext`, `Classical.choice`, `Quot.sound`).

## Domain matrix

<!-- generated:matrix:begin -->
| Domain | Layer | Proved entries | Audited entries | Verified theorems | Audited declarations |
|---|:---:|---:|---:|---:|---:|
| `Foundations` | 1 | 16 | 0 | 242 | 0 |
| `Dynamics` | 1 | 15 | 0 | 339 | 0 |
| `Composition` | 1 | 11 | 0 | 329 | 0 |
| `Megatheorems` | 1 | 0 | 0 | 0 | 0 |
| `Meta` | 1 | 0 | 0 | 0 | 0 |
| `Structure` | 2 | 25 | 1 | 693 | 2 |
| `QuantumChemistry` | 2 | 25 | 1 | 845 | 2 |
| `Thermodynamics` | 2 | 22 | 1 | 532 | 2 |
| `StatisticalMechanics` | 2 | 24 | 1 | 652 | 2 |
| `Kinetics` | 2 | 25 | 1 | 583 | 2 |
| `SpectroscopyAndPhotochemistry` | 2 | 19 | 0 | 501 | 0 |
| `OrganicAndInorganic` | 3 | 24 | 0 | 435 | 0 |
| `Biochemistry` | 3 | 24 | 0 | 387 | 0 |
| `AnalyticalChemistry` | 3 | 22 | 0 | 361 | 0 |
| `NuclearAndRadiochemistry` | 3 | 17 | 0 | 267 | 0 |
| `ComputationalChemistry` | 3 | 24 | 0 | 358 | 0 |
| `SurfaceAndCatalysis` | 4 | 13 | 0 | 254 | 0 |
| `Electrochemistry` | 4 | 19 | 1 | 417 | 2 |
| `MaterialsAndSolidState` | 4 | 19 | 0 | 359 | 0 |
| `PolymerAndSoftMatter` | 4 | 18 | 2 | 436 | 6 |
| `ChemicalEngineering` | 4 | 17 | 0 | 350 | 0 |
| `EnvironmentalAndGeochemistry` | 4 | 21 | 0 | 422 | 0 |
| **Total** | | **400** | **8** | **8,762** | **18** |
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
