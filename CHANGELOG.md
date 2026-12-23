## [Unreleased]

All notable changes to `FormalChem` are recorded here. The format follows
[Keep a Changelog](https://keepachangelog.com/en/1.1.0/), and the project adheres to
[Semantic Versioning](https://semver.org/spec/v2.0.0.html).

## [0.26.0] - 2026-12-24

Synchronized the pinned core dependency with [`FormalChem/chemlib@v0.26.0`](https://github.com/FormalChem/chemlib/releases/tag/v0.26.0). This release is additive for the watched APIs: **0** fingerprint declarations changed and no local modules require re-audit. Recorded as `SA-MIGRATION-DEPS-v6`.

- Updated the dependency pin and refreshed bilingual documentation with the current upstream and combined-core counts, including the Blueprint portal.


All notable changes to `FormalChem` are recorded here. The format follows
[Keep a Changelog](https://keepachangelog.com/en/1.1.0/), and the project adheres to
[Semantic Versioning](https://semver.org/spec/v2.0.0.html).

## [0.25.0] - 2026-12-23

Synchronized with [`FormalChem/chemlib@v0.25.0`](https://github.com/FormalChem/chemlib/releases/tag/v0.25.0)
(`22bd78e6`) on Lean `v4.36.0` / Mathlib `v4.36.0`.

### Added

- **30 promoted modules retired locally** and transferred to `chemlib@v0.25.0` with 100% declaration
  preservation (599 registered declarations), covering thermodynamics, statistical mechanics, quantum
  chemistry, analytical chemistry, biochemistry, computational chemistry, chemical engineering,
  spectroscopy, surface and catalysis, kinetics, electrochemistry, and structure. Upstream,
  `CaratheodoryIntegrability` is split into `CaratheodoryIntegrabilityCore.lean` and
  `CaratheodoryIntegrability.lean` with full declaration preservation.
- **Bundled witnessed `ModelAssumptions`** for `EnzymeTemperatureOptimum`, `KineticProofreading`,
  `RadiationDoseShielding`, and `RadiochemicalYield`, with public non-vacuity witnesses.
- **Deepened L1 constitutive derivations** for `PhotosyntheticQuantumRequirement`,
  `GrunwaldWinsteinSolventScale`, `MolecularMechanicsForceField`, and `BensonGroupAdditivity`
  (37 newly registered theorems across eight modules).
- **Five-point `## ModelAssumptions` docstring sections** for `CoupledCluster`,
  `NonequilibriumWork`, and `BETIsotherm`.
- **17 fresh dual-blind semantic re-audits** at the post-migration commit: two entries upgraded to
  `verified_faithful` (`EnzymeTemperatureOptimum`, `KineticProofreading`), two conservative
  `verified_with_caveats` verdicts with narrowed caveats (`RadiationDoseShielding`,
  `RadiochemicalYield`), and re-audits of the deepened, documented, and migration-affected modules.
- `SA-MIGRATION-DEPS-v5` recording the `v0.24.0` → `v0.25.0` dependency transition, 34 changed local
  files, 599 removed and 32 changed statement fingerprints, and nine changed watched upstream files.

### Changed

- **Three importers redirected** to upstream promoted modules (`HyperfineStructure`, `BlockSpinRG`,
  `CarnotTheorems`), and `MaximumWork` resolves `FirstLawCycle` from the upstream promoted module.
- Catalog totals: **271** active proved entries (**5,825** registered theorems) across **20** active
  domains (**22** registered namespaces); **91** modules promoted to `chemlib` in total (**31** in
  `v0.21.0`, **30** in `v0.24.0`, **30** in `v0.25.0`).
- Semantic audit coverage: **271 / 271** active entries audited, **61** `verified_faithful`,
  **210** `verified_with_caveats`, **0** `stale`.
- Assumption ledger: **91** witnessed premise structures across **74** modules (**91 / 91** witnessed).
- Combined core stack with `chemlib@v0.25.0`: **565** active entries, **11,754** registered theorems
  (**11,766** audited declarations including 12 `Foundations.Premises` declarations), **287**
  `verified_faithful`, **278** `verified_with_caveats`, **0** `stale`.
- Regenerated proof index, assumption ledgers, domain tables, task guides, and audit coverage blocks;
  rewrote the bilingual READMEs as evergreen library pages.

## [0.24.0] - 2026-12-23

Synchronized with [`FormalChem/chemlib@v0.24.0`](https://github.com/FormalChem/chemlib/releases/tag/v0.24.0)
(`653eb4e8`).

### Added

- **30 promoted modules retired locally** and transferred to `chemlib@v0.24.0` (619 registered
  declarations), with 30 `promoted_entry` audit records.
- `SA-MIGRATION-DEPS-v4` and six post-migration dual-blind re-audits (`DLVOColloids`, `MarkHouwink`,
  `JahnTeller`, `ExcitonCoupling`, `FermiGoldenRule`, `TwoPhotonAbsorption`).

### Changed

- Five importers redirected to upstream promoted modules (`DLVOColloids`, `MarkHouwink`, `JahnTeller`,
  `ExcitonCoupling`, `FermiGoldenRule`); 35 local files changed, 619 statement fingerprints removed,
  and 7 changed.
- Catalog totals: **301** active proved entries (**6,387** registered theorems), **89**
  `verified_faithful`, **212** `verified_with_caveats`, **0** `stale`.
- Assumption ledger: **92** witnessed premise structures across **75** modules.

## [0.23.0] - 2026-12-23

Synchronized with `chemlib@v0.23.0` (`be7e56eb`), which completed the interface architecture:
pure `*Interface` modules for the four core chemistry typeclasses, expanded `Chemlib.Foundations.Premises`,
and domain `Quantity` modules.

### Changed

- Adapted 16 modules to tightened physical positivity guards in `chemlib@v0.23.0`, with 21 changed
  statement fingerprints.
- Recorded `SA-MIGRATION-DEPS-v3` and 19 dual-blind re-audits, and synced bilingual documentation.

## [0.21.0] - 2026-12-23

Synchronized with `chemlib@v0.21.0`.

### Added

- **31 promoted modules retired locally** and transferred to `chemlib@v0.21.0` (521 registered
  theorems), with 31 `promoted_entry` audit records.

### Changed

- Seven importers migrated to upstream promoted modules and 23 instance-elaboration fingerprints
  updated; bilingual documentation and audit records synchronized.

## [0.20.0] - 2026-12-22

Synchronized with `chemlib@v0.20.0`.

### Changed

- Adopted the travel-light v0.20 layout and the compacted audit baseline `SA-BASELINE-COMPACT-v1`
  anchored at commit `588c7f89`, with a streamlined forward audit engine and `SA-MIGRATION-DEPS-v1`.
- Propagated physical-domain hypotheses across affected modules and recorded four re-audits.

## [0.5.0] - 2026-12-14

Two-repository platform release.

### Added

- Split the stable core into `FormalChem/chemlib` (`Chemlib.*`) and kept incubation modules in this
  repository under `FormalChem.*`.
- Added the single-entry contributor guide `start.md`, `scripts/run_review.py`, and the reorganized
  documentation and roadmap layout.

### Changed

- Migrated 385 incubation modules (400 proved entries, 8,762 kernel-verified theorems), with semantic
  audit continuity through `SA-MIGRATION-v05` and zero stale records.

## [0.4.0] - 2026-12-13

Foundation baseline freeze.

### Added

- Dual-blind semantic audit coverage for 160 of 525 proved entries (3,650 declarations) with zero
  stale records, and initial governance, review rubrics, and roadmap documents.

## Earlier baselines

- **v0.6.0 – v0.19.0**: repeated synchronization with `chemlib` releases, retiring promoted modules,
  deduplicating overlapping results, and recording dependency-migration and re-audit records.
- **Research split**: accompanying papers, frontier conjectures, and comparator challenges moved to
  the companion repository `FormalChem/FormalChem-Research`, leaving this repository a pure core
  chemistry theorem library.
- **v0.1 – v0.3**: initial foundation catalog, Lean `v4.36.0` migration, CI verification, and
  bilingual documentation baseline.
