# Domain Catalogue

> Chinese edition: [`../zh-CN/domains/README.md`](../zh-CN/domains/README.md). The English pages are authoritative; this index is maintained in the same commit as the Chinese one.

The registered domains — the scientific domains plus the `Composition` interface domain, `Megatheorems` and `Meta` — fix where chemistry lives in the repository. This index carries the registry totals and the coverage matrix; each domain has its own page recording what is verified there, the premises the results rest on, and where the next depth lies.

Every figure on this page and on the domain pages is generated from [`formalization.yaml`](../../formalization.yaml) by [`scripts/docs_build.py`](../../scripts/docs_build.py), so it cannot drift from the registry. The per-domain pages are English-only; the bilingual scope is defined in [`../README.md`](../README.md). [`../ASSUMPTION_LEDGER.md`](../ASSUMPTION_LEDGER.md) answers the complementary question, structure by structure: under which premises does each result hold, and what fails when a premise is violated. [`PROOFS.md`](../PROOFS.md) remains the authoritative per-theorem index.

## Status summary

<!-- generated:stats:begin -->
- **7,934** kernel-verified theorems
- **386** proved entries of **386** registry entries
- **0** statement-audited entries (**0** hash-locked audited declarations)
- **22** registered namespaces (20 not counting the two infrastructure ones)
<!-- generated:stats:end -->

<!-- generated:bykind:begin -->
By entry kind (verified theorems): `core_library` **7,934** (386 proved).
<!-- generated:bykind:end -->

<!-- generated:bylayer:begin -->
By layer: Layer 1 — 48 proved entries / 1,009 theorems; Layer 2 — 124 proved entries / 2,957 theorems; Layer 3 — 113 proved entries / 1,800 theorems; Layer 4 — 101 proved entries / 2,168 theorems.
<!-- generated:bylayer:end -->

Two facts the counts do not carry. First, the Version 1 foundation catalog is closed: every in-scope module has graduated into [`ChemPaperLib/`](https://github.com/FormalChem/FormalChem/tree/v0.4.0/ChemPaperLib), and the few that did not are marked out of scope, leaving no active module targets. Second, `Megatheorems` holds no registered axiom, so every registered proved theorem uses the `standard_only` profile (`propext`, `Classical.choice`, `Quot.sound`).

## Domain matrix

<!-- generated:matrix:begin -->
| Domain | Layer | Proved entries | Audited entries | Verified theorems | Audited declarations |
|---|:---:|---:|---:|---:|---:|
| `Foundations` | 1 | 18 | 0 | 276 | 0 |
| `Dynamics` | 1 | 15 | 0 | 341 | 0 |
| `Composition` | 1 | 15 | 0 | 392 | 0 |
| `Megatheorems` | 1 | 0 | 0 | 0 | 0 |
| `Meta` | 1 | 0 | 0 | 0 | 0 |
| `Structure` | 2 | 22 | 0 | 453 | 0 |
| `QuantumChemistry` | 2 | 21 | 0 | 550 | 0 |
| `Thermodynamics` | 2 | 21 | 0 | 433 | 0 |
| `StatisticalMechanics` | 2 | 23 | 0 | 589 | 0 |
| `Kinetics` | 2 | 18 | 0 | 429 | 0 |
| `SpectroscopyAndPhotochemistry` | 2 | 19 | 0 | 503 | 0 |
| `OrganicAndInorganic` | 3 | 25 | 0 | 380 | 0 |
| `Biochemistry` | 3 | 24 | 0 | 393 | 0 |
| `AnalyticalChemistry` | 3 | 23 | 0 | 395 | 0 |
| `NuclearAndRadiochemistry` | 3 | 17 | 0 | 268 | 0 |
| `ComputationalChemistry` | 3 | 24 | 0 | 364 | 0 |
| `SurfaceAndCatalysis` | 4 | 11 | 0 | 190 | 0 |
| `Electrochemistry` | 4 | 16 | 0 | 367 | 0 |
| `MaterialsAndSolidState` | 4 | 19 | 0 | 366 | 0 |
| `PolymerAndSoftMatter` | 4 | 17 | 0 | 433 | 0 |
| `ChemicalEngineering` | 4 | 17 | 0 | 362 | 0 |
| `EnvironmentalAndGeochemistry` | 4 | 21 | 0 | 450 | 0 |
| **Total** | | **386** | **0** | **7,934** | **0** |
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
