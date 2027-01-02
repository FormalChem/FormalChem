## [0.14.0] - 2027-01-02

Synchronized with [`FormalChem/chemlib@v0.39.0`](https://github.com/FormalChem/chemlib/releases/tag/v0.39.0) (`cab333ce`) on
Lean `v4.37.1` / Mathlib `v4.37.1` (`58f6e1ab`) / `doc-gen4@v4.37.1`; `mathlib` stays pinned at `v4.37.1` (`58f6e1ab`,
`inherited = false`). The dependency-pin migration commit `00d76cce` (parent `4488a7fc`) changes **0** `.lean` files and keeps all **5,865** protected declarations (**0 / 5,865** changed statement fingerprints); the accompanying release audit commit records `SA-MIGRATION-DEPS-v17`.
All **268 / 268** active entries remain audited (`45` `verified_faithful`, `223` `verified_with_caveats`, `0`
`needs_revision`, `0` `stale`) with **309 / 309** native Lean 4.37.1 modules and **102** premise witnesses.

### Added

- **`SA-MIGRATION-DEPS-v17`**: dependency migration record for `chemlib@v0.38.0` → `v0.39.0` (`e9b7882a` → `cab333ce`,
  commit `00d76cce`), binding before/after `lean-toolchain` (unchanged at `v4.37.1`), `lake-manifest.json`,
  `formalization.yaml` and `scripts/statement_fingerprints.json` digests, **0** changed statement fingerprints,
  **0** changed local `FormalChem/*.lean` files, **0** changed watched upstream `Chemlib/*.lean` files, and the upstream
  audit/catalog digests at `cab333ce`; no post-migration re-audits were triggered. `chemlib@v0.39.0` exposes **462**
  active proved entries (**4** retired / **13** historical retired), **9,376** registered theorems (**9,403** audited:
  **272** `verified_faithful`, **190** `verified_with_caveats`, **0** `stale`), **505** compiled modules (**482**
  non-barrel + **22** barrels + root `Chemlib.lean`), **18,110** public API declarations, and **146** public global
  `@[simp]` FQNs.

### Changed

- **Release & CI hardening**: bumped `lakefile.toml` to `0.14.0` and `CITATION.cff` to `0.14.0` (`2027-01-02`); the tag
  release workflow (`.github/workflows/docs-and-cache.yml`) now uses `fetch-depth: 0` and runs full
  `scripts/check_repo.py` before cache upload; `.github/workflows/toolchain-compat.yml` defaults to `v4.37.1`.
- **Review gate hardening**: `.github/workflows/review-gate.yml` runs on `pull_request_target` and
  `issue_comment(created, edited)`, is serialized per PR via `concurrency` (`cancel-in-progress: false`), never executes
  untrusted PR code, and posts an explicit `review-gate` commit status on the PR head SHA; `CI_REVIEW_ENABLED=true` fails
  closed on non-pass, missing, stale, unsigned, untrusted-author, or edited-away scoreboards.
- **Task board & worker hardening**: `roadmap/open_tasks.yaml` quotes `resolved_by` PR references cleanly (**11** open
  claimable tasks, **2** completed: `TASK-42`, `TASK-43a`); `formalchem_worker` filters out `completed` tasks, supports
  letter-suffixed task IDs (e.g. `TASK-43b`), matches exact task IDs and unique bracketed `[TASK-...]` tags without
  fallback hijacking, and validates `acceptance_command` (rejecting empty, quoted-empty, `null`, or malformed commands)
  before claiming.
- **Audit shard & queue hygiene**: `scripts/audit.py` verifies `^record_id:` shard counts against the Shard Manifest;
  `catalog/expert_review_queue.yaml` header updated from stale `v0.24.0` (**0 / 30** reviewed: **19** local, **11**
  upstream); `docs/GETTING_STARTED_TASKS.md` (EN/ZH) and `COORDINATION.md` synchronized.
- **Release docs parity**: refreshed `README.md` and `README.zh-CN.md` (`v0.14.0`, `chemlib@v0.39.0`, **505** chemlib
  modules, **18,110** public API / **146** global `@[simp]`, **11** open claimable tasks, **0 / 30** expert review
  queue), `docs/architecture.md`, `docs/zh-CN/architecture.md`, `docs/README.md`, `docs/zh-CN/README.md`,
  `roadmap/ROADMAP.md`, `docs/zh-CN/ROADMAP.md`, `docs/GETTING_STARTED_TASKS.md`, and
  `docs/zh-CN/GETTING_STARTED_TASKS.md`. Historical `v0.13.0` / `v0.38.0` references in `CHANGELOG.md`,
  `docs/MIGRATION_v0120.*`, and the audit archive are preserved unchanged.

### Verification

- `python3 -B scripts/check_repo.py --skip-axioms` (**268 / 268** active entries, **5,865** declarations, **0** stale
  records), `python3 -B scripts/docs_build.py --check`, `python3 -B scripts/build_blueprint.py --check`,
  `python3 -B scripts/export_corpus.py --check-only`, `python3 -B scripts/check_review_gate.py --self-test`, and
  `PYTHONDONTWRITEBYTECODE=1 python3 -m unittest discover -s tools/worker/tests` all exit `0`.

## [0.13.0] - 2027-01-02

Synchronized with [`FormalChem/chemlib@v0.38.0`](https://github.com/FormalChem/chemlib/releases/tag/v0.38.0) (`e9b7882a`) on
Lean `v4.37.1` / Mathlib `v4.37.1` (`58f6e1ab`) / `doc-gen4@v4.37.1`. The single migration commit `111edbb1` (parent
`0f47d9e3`) updates **3** local `FormalChem/*.lean` files with proof/attribute-only edits, keeps all **5,865** protected
declarations (**0** added, **0** removed, **0** changed statement fingerprints), and binds **16** changed watched upstream
`Chemlib/*.lean` files including new `Chemlib/Meta/PositivityPremises.lean`. All **268 / 268** active entries remain
audited (`45` `verified_faithful`, `223` `verified_with_caveats`, `0` `needs_revision`, `0` `stale`), with **196**
post-migration re-audits refreshed at `111edbb1` preserving each entry's prior verdict and caveats.

### Added

- **`SA-MIGRATION-DEPS-v16`**: dependency migration record for `chemlib@v0.35.0` → `v0.38.0` (`2ffd3133` → `e9b7882a`,
  commit `111edbb1`), binding before/after `lean-toolchain`, `lake-manifest.json`, `formalization.yaml` and
  `scripts/statement_fingerprints.json` digests, **0** changed statement fingerprints, the **3** changed local
  `FormalChem/*.lean` files, the **16** changed watched upstream `Chemlib/*.lean` files, and the upstream audit/catalog
  digests at `e9b7882a`.
- **196 fresh post-migration audits** anchored at `111edbb1` (`2027-01-02`, auditors `claude_sonnet_5_5` and
  `minimax_m4`; author family `codex` or human as before): the **3** entries whose local module changed
  (`M4-W16-RandlesSevcik`, `M5-W21-StructureFactor`, `M5-W33-ZimmDynamics`), the **3** entries whose watched local
  dependency changed (`M5-W24-WarburgImpedance`, `M5-W31-HardSphereFluid`, `M6-SoftMatterBiochemSynthesis`), and the
  **190** entries whose watched upstream `Chemlib` closure changed; all preserve their previous verdict and caveats
  with **0** stale records, and `catalog/semantic_metadata.yaml` tracks the new record IDs.

### Changed

- **`@[deprecated]` compatibility aliases in `StructureFactor`**:
  `StructureFactorModel.temperature_pos` and `StructureFactorModel.boltzmann_pos` now carry
  `@[deprecated PositiveTemperature.T_pos +typeChanged (since := "2027-01-01")]` and
  `@[deprecated BoltzmannConstant.kB_pos +typeChanged (since := "2027-01-01")]`; internal call sites in
  `zeroWave_pos` and `ideal_compressibility` use `M.kB_pos` / `M.T_pos` directly.
- **Proof simplifications from `Chemlib.Meta.PositivityPremises`**: `RandlesSevcik.abel_current_similarity` closes via
  `rw [Real.sq_sqrt ha.le]` and `peak_current_scan_rate_ratio` drops three unused `have` bindings;
  `ZimmDynamics.rouse_ratio_scaling` and `ZimmDynamics.eventually_shorter` drop four unused `kB_pos` /
  `temperature_pos` `have` bindings; `docs/ASSUMPTION_LEDGER.md` and its Chinese mirror regenerate the affected
  structure line count.
- **Release & dependency parity**: bumped `lakefile.toml` to `0.13.0`, synchronized `tools/docgen/lake-manifest.json`
  with the root chemlib pin (`e9b7882a` / `v0.38.0`), updated `CITATION.cff` (`0.13.0`, `2027-01-02`), and refreshed
  `README.md`, `README.zh-CN.md`, `docs/architecture.md`, `docs/zh-CN/architecture.md`, `docs/README.md`,
  `docs/zh-CN/README.md`, `docs/GETTING_STARTED_TASKS.md`, `docs/zh-CN/GETTING_STARTED_TASKS.md`,
  `roadmap/ROADMAP.md`, and `docs/zh-CN/ROADMAP.md` to the `chemlib@v0.38.0` metrics (**462** proved upstream entries,
  **9,376** registered theorems, **505** compiled upstream modules). Historical `v0.12.0` and `v0.35.0` references in
  `CHANGELOG.md`, `docs/MIGRATION_v0120.*`, and the audit archive are preserved unchanged.
- **PR #183 / PR #185 integration relative to `v0.12.0`**: compared with the `v0.12.0` tag (`3f19f873`, **5,835**
  protected declarations), `main` also integrated `FilmInterfacialResistance` and `AxialDispersionOpenMoments`
  (**+30** declarations → **5,865** total).

### Verification

- Commit `111edbb1` passed `lake build`, `lake lint`, `lake exe module-system`, and the kernel statement-fingerprint
  comparison with **0 / 5,865** changed protected declaration fingerprints.
- Full release gates (`python3 -B scripts/check_repo.py` including kernel axioms & fingerprints for all 308 modules /
  5,865 declarations / 102 witnesses, `docs_build.py --check`, `build_blueprint.py --check`,
  `export_corpus.py --check-only`, and `self_test_ci.py --fast`) all exit `0` with **0** stale records.

## [0.12.0] - 2026-12-30

Synchronized with [`FormalChem/chemlib@v0.35.0`](https://github.com/FormalChem/chemlib/releases/tag/v0.35.0) (`2ffd3133`) on
Lean `v4.37.1` / Mathlib `v4.37.1` (`58f6e1ab`) / `doc-gen4@v4.37.1`. This is an explicitly disclosed **Class-3 breaking
release** (documented in [`docs/MIGRATION_v0120.md`](docs/MIGRATION_v0120.md) with machine-readable mapping in
[`docs/MIGRATION_v0120.json`](docs/MIGRATION_v0120.json)): all **81** generic `ModelAssumptions` premise structures (plus
**1** `abbrev`) are renamed to collision-free domain-semantic names, all **306 / 306** library modules are unified under
`## Physical Scope` docstrings, the empty `Megatheorems` namespace is retired (`22 → 21` registered namespaces),
`docs/SEMANTIC_AUDIT.md` is sharded into SHA-256-bound archive shards under `docs/audit_archive/`, `scripts/replay_transport.py`
`v14` replay is hardened with cryptographic delta commitments, and all **266 / 266** active entries carry fresh dual-blind
re-audits with cleaned caveats. All **5,835** protected declarations are preserved (**+131 / -131** exact FQN renames, **0**
dropped, **0** weakened, `standard_only` axioms throughout).

### Added

- **`SA-MIGRATION-DEPS-v15`**: dependency migration record for `chemlib@v0.34.1` → `v0.35.0` (`3e221aaa` → `2ffd3133`,
  commit `440fd088`), binding the upstream audit/catalog digests with **0** changed local `.lean` files and **0** changed
  statement fingerprints at the pin bump.
- **266 fresh `v0.12.0` dual-blind re-audits** anchored at frozen commit `b36d8470` (`2026-12-30`, auditors
  `claude_sonnet_5_5` and `minimax_m4`, author family `codex`): **5,835 / 5,835** active declarations audited with **45**
  `verified_faithful`, **221** `verified_with_caveats`, **0** `needs_revision`, **0** `stale`, and **500** cleaned caveats
  (retiring stale migration-boilerplate caveats).
- **Sharded audit archive (`docs/audit_archive/SEMANTIC_AUDIT_001.md`–`005.md`)**: **1,642** pre-`v0.12.0` carried,
  superseded, promoted, and `v1`–`v14` migration records relocated byte-for-byte into `< 1.8 MB` chronological shards bound
  by SHA-256 in the `## Shard Manifest` table of `docs/SEMANTIC_AUDIT.md` (`1.23 MB`), verified fail-closed by
  `scripts/audit.py`.
- **Machine-readable & human-readable migration map**: [`docs/MIGRATION_v0120.json`](docs/MIGRATION_v0120.json) and
  [`docs/MIGRATION_v0120.md`](docs/MIGRATION_v0120.md) covering all **81** premise structures + **1** abbrev, **131**
  renamed registered FQNs (+ **1** abbrev entry), and **94** witness aliases.
- **Premise structure registry & `## Physical Scope` gate**: [`catalog/premise_structures.yaml`](catalog/premise_structures.yaml)
  registers all **101** local premise structures (**101 / 101** witnessed); `scripts/check_repo.py` enforces exact-1
  `## Physical Scope` on all **306 / 306** `FormalChem/**/*.lean` files and ≥5 bullets on all **101 / 101** premise
  structures (`formalchem.toml` `require_five_point_physical_scope_for_core = true`).
- **Cryptographic `v14` transport delta commitments**: [`scripts/v14_instance_deltas.json`](scripts/v14_instance_deltas.json)
  replaces the vacuous `expected_old = actual_left` branch in `scripts/replay_transport.py` for all **34** structural shifts,
  backed by Lean-free synthetic AST fault tests in `scripts/self_test_ci.py`.

### Changed

- **Premise structures & witnesses (Breaking, Class 3)**: hard-renamed all **81** `ModelAssumptions` structures + **1**
  `abbrev`, **94** witnesses/bridges, **131** registered FQNs across **68** catalog entries, all internal/test/example
  callers, and live equivalence terms in `FormalChemTest/MigrationV100Transport.lean` (`v13` replay updated to read its
  historical manifest source from the pinned git blob).
- **Retired empty `Megatheorems` namespace (`22 → 21` registered namespaces)**: removed `Megatheorems` from
  `formalization.yaml`, `scripts/check_repo.py`, `scripts/docs_build.py`, `blueprint/`, and `docs/domains/`, retaining **20**
  active scientific/interface domains + **1** infrastructure namespace (`Meta`).
- **Combined core stack with `chemlib@v0.35.0`**: **685** active entries, **14,951** registered theorems, **14,978** audited
  declarations, **313** `verified_faithful`, **372** `verified_with_caveats`, **0** `stale`, and **222** witnessed premise
  structures.
- **Policy, governance & templates**: amended `docs/DEPRECATION_POLICY.md` + `docs/zh-CN/DEPRECATION_POLICY.md` §3 to permit
  SHA-256-bound `docs/audit_archive/` shard relocation; added `/docs/audit_archive/` to `.github/CODEOWNERS` and
  `formalchem.toml` `protected_paths`; updated rubrics, templates, `CONTRIBUTING.md`, `GOVERNANCE.md`, `COORDINATION.md`,
  `start.md`, `docs/GETTING_STARTED_TASKS.md`, `lakefile.toml`, `CITATION.cff`, and bilingual READMEs; regenerated
  `catalog/type_index.json.gz` (**15,601** declarations across **306** modules), `docs_build.py`, and `build_blueprint.py`.

### Verification

- `LEAN_NUM_THREADS=1 python3 -B scripts/check_repo.py` (full kernel axiom check over **5,835** declarations, **101 / 101**
  premise witnesses, **306 / 306** `## Physical Scope`, **266 / 266** fresh dual-blind audits, sharded ledger SHA-256),
  `python3 -B scripts/docs_build.py --check`, `python3 -B scripts/build_blueprint.py --check`,
  `python3 -B scripts/export_corpus.py --check-only`, `LEAN_NUM_THREADS=1 python3 -B scripts/self_test_ci.py`, and
  `LEAN_NUM_THREADS=1 python3 -B scripts/replay_transport.py --migration v14` all exit `0` with **0** stale records.

## [0.11.0] - 2026-12-29

Synchronized with [`FormalChem/chemlib@v0.34.1`](https://github.com/FormalChem/chemlib/releases/tag/v0.34.1) (`3e221aaa`) in a
lockstep Lean `v4.36.0` → `v4.37.1` / Mathlib `v4.37.1` (`58f6e1ab`) / `doc-gen4@v4.37.1` upgrade. The single migration
commit `7a218e6e` updates **67** local `FormalChem/*.lean` files, keeps all **5,835** protected declarations (**0** added,
**0** removed, **0** weakened), and accounts for every protected declaration with zero blind fingerprint refresh:
**5,763** declarations retain byte-identical locked ASTs, and the **72** changed statement ASTs (owned by **16** entries)
are Lean `v4.37.1` / Mathlib instance-path and representation-only equivalences, each backed by a distinct Lean
equivalence theorem in `FormalChemTest/MigrationV110Transport.lean` (standard three axioms `propext` /
`Classical.choice` / `Quot.sound`, no proof-term dependency on a protected conclusion beyond constants named in the
statement itself).

### Added

- **`SA-MIGRATION-DEPS-v14`**: dependency migration record for `v0.33.1` → `v0.34.1` (`7bf6c287` → `3e221aaa`) and
  Lean `v4.36.0` → `v4.37.1`, binding the **72** changed declaration fingerprints, **67** changed local
  `FormalChem/*.lean` files, **95** changed watched upstream `Chemlib/*.lean` files, and the upstream audit/catalog
  digests.
- **266 post-migration dual-blind re-audits** anchored at `2744cdb3` (descending from `7a218e6e`) for every active
  entry, covering **5,835 / 5,835** active declarations: **52** `verified_faithful`, **214** `verified_with_caveats`,
  **0** `needs_revision`, **0** `stale`. Both auditors (`claude_sonnet_5_5`, `minimax_m4`) returned identical verdicts
  and caveats for all **266** entries; the **72** changed statements are documented in each owner's record notes.
- **Protected declaration accountability (`5,835 / 5,835`)**: `FormalChemTest/MigrationV110Transport.lean` and
  `FormalChemTest/MigrationV110Transport.manifest.json` bind every changed declaration to its two locked ASTs;
  `scripts/replay_transport.py --migration v14` replays the transport left- and right-hand sides at both pinned
  commits. No `--update-fingerprints` blanket refresh was used.

### Changed

- **Toolchain and dependencies upgraded** to Lean `v4.37.1`, Mathlib `v4.37.1`, `chemlib@v0.34.1`, and
  `doc-gen4@v4.37.1` (`tools/docgen/` stays pinned to the same `chemlib` revision as the root manifest).
- **Combined core stack with `chemlib@v0.34.1`**: **685** active entries, **14,951** registered theorems,
  **14,978** audited declarations, **320** `verified_faithful`, **365** `verified_with_caveats`, **0** `stale`, and
  **222** witnessed premise structures.
- **`scripts/replay_transport.py`**: the transport probe now checks the **proof term** of every equivalence theorem
  for dependencies on protected conclusions, ignoring constants the statement itself names (statements built with
  `decl_type%` legitimately mention a protected conclusion, e.g. `first_orthogonality` in `transport_64`, `_71` and
  `_72`), replacing the hard-coded `v14` per-theorem exemption.
- **`scripts/self_test_ci.py`**: the corpus check (`export_corpus.py --check-only`) is enforced unconditionally; the
  temporary deferral used before the `SA-MIGRATION-DEPS-v14` ledger append is removed.
- **`scripts/docs_build.py`**: audited-declaration totals count only entries with an explicit
  `status == "statement_audited"`; an `in_progress` entry is never counted (covered by a negative fixture in
  `self_test_ci.py`).
- **Docs**: updated bilingual READMEs, task guides, architecture/verification/glossary pages, `lakefile.toml`, and
  `CITATION.cff` to `0.11.0` / Lean `v4.37.1` / `chemlib@v0.34.1`; `docs/domains/Meta.md` now names
  `isDeclaredNonPending`; regenerated derived documentation, indices, blueprint, and corpus.

### Verification

- `python3 -B scripts/check_repo.py` (full kernel axiom check over all **5,835** declarations),
  `python3 -B scripts/docs_build.py --check`, `python3 -B scripts/export_ai_index.py --check`,
  `python3 -B scripts/build_blueprint.py --check`, `python3 -B scripts/export_corpus.py --check-only`,
  `python3 -B scripts/self_test_ci.py`, and `python3 -B scripts/replay_transport.py --migration v14` all exit `0`
  with **0** stale records.

## [0.10.0] - 2026-12-28

Synchronized with [`FormalChem/chemlib@v0.33.1`](https://github.com/FormalChem/chemlib/releases/tag/v0.33.1) (`7bf6c287`) on
Lean `v4.36.0` / Mathlib `v4.36.0` (`fc4f59e5`, byte-identical). This is a lockstep dependency migration: the migration
commit `496b93fa` updates **28** local `FormalChem/*.lean` files (the `ModelAssumptions` → domain-semantic structure
renames, `EquationOfStateQuantity` → `EquationOfStateClass` consolidation, and module relocations for the
`*Core` → `<Module>/Basic` and dimensional-module moves), keeps all **5,835** protected declarations (**0** added,
**0** removed, **0** renamed), and accounts for every protected declaration with zero blind fingerprint refresh:
**5,766** declarations retain byte-identical locked ASTs, and the **69** Group C statement-fingerprint changes (owned
by **23** entries) are each backed by an independent-structure Lean equivalence theorem in
`FormalChemTest/MigrationV100Transport.lean` (**0** `abbrev` aliases, standard three axioms `propext` /
`Classical.choice` / `Quot.sound`, zero conclusion dependencies, **19** frozen legacy definitions).

### Added

- **`SA-MIGRATION-DEPS-v13`**: dependency migration record for `v0.32.0` → `v0.33.1` (`b692c1ae` → `7bf6c287`),
  binding the **69** changed declaration fingerprints (owned by **23** Group C entries), **28** changed local
  `FormalChem/*.lean` files, **320** changed watched upstream `Chemlib/*.lean` files (**271** modified, **24**
  added, **25** removed), and the upstream audit/catalog digests.
- **201 post-migration dual-blind re-audits** anchored at `63898bb2` (descending from `496b93fa`) for every
  affected entry, covering **5,835 / 5,835** active declarations: **36** `verified_faithful`, **165**
  `verified_with_caveats`, **0** `needs_revision`, **0** `stale`. Existing caveats are preserved verbatim; the
  **23** Group C owners add the `MigrationV100Transport` type-transport caveat, the **2** field-type-only entries
  (`M5-W25-LaserGain`, `M5-W29-SilicateWeathering`) add the rename caveat, and `M5-W29-RoothaanHall` replaces
  its stale `BrillouinTheorem.ModelAssumptions` spelling with `BrillouinTheorem.HartreeFockSystem`. Two entries
  (`M5-W29-SilicateWeathering`, `M6-SoftMatterBiochemSynthesis`) move from `verified_faithful` to
  `verified_with_caveats` under the new truthful migration caveat, giving **52** `verified_faithful` and **214**
  `verified_with_caveats` across the **266** active entries.
- **Protected declaration accountability (`5,835 / 5,835`)**: `FormalChemTest/MigrationV100Transport.lean` and
  `FormalChemTest/MigrationV100Transport.manifest.json` bind every changed declaration to its two locked ASTs and
  a distinct Lean equivalence theorem at the migration commit; `scripts/replay_transport.py --migration v13`
  replays the transport left- and right-hand sides at both pinned commits. No `--update-fingerprints` blanket
  refresh was used.
- **Generalized v12 + v13 migration auditing**: `scripts/audit.py` and `scripts/replay_transport.py` generalize
  transport replay and dependency-migration verification across the v12 and v13 ranges, and
  `scripts/check_repo.py` adds `check_docgen_pin_guard` to keep `tools/docgen/lake-manifest.json` pinned to the
  same `chemlib@v0.33.1` revision as the root `lake-manifest.json`.

### Changed

- **Dependency upgraded** to `chemlib@v0.33.1` (`7bf6c287`): **419** proved entries (**9,114** registered
  theorems; **4** retired entries in `v0.33.0`, **13** in total), **9,126** audited declarations, **212**
  `verified_faithful`, **207** `verified_with_caveats`, **0** `needs_revision`, **0** `stale`, **121** witnessed
  premise structures, **11** kernel-admitted core classes, **455** compiled modules (**432** non-barrel + **22**
  barrels + root `Chemlib.lean`), and **22,825** indexed type declarations.
- **Combined core stack with `chemlib@v0.33.1`**: **685** active entries, **14,949** registered theorems,
  **14,961** audited declarations, **264** `verified_faithful`, **421** `verified_with_caveats`, **0** `stale`,
  and **222** witnessed premise structures.
- **Docs**: updated bilingual READMEs, task guides, `lakefile.toml`, and `CITATION.cff` to `0.10.0` /
  `chemlib@v0.33.1`, and refreshed the generated documentation (`docs/ASSUMPTION_LEDGER.md` line counts and
  audit coverage blocks).

### Verification

- `python3 -B scripts/check_repo.py` (full kernel axiom check), `python3 -B scripts/docs_build.py --check`,
  `python3 -B scripts/build_blueprint.py --check`, and `python3 -B scripts/self_test_ci.py --fast` all exit `0`
  with **0** stale records.

## [0.9.0] - 2026-12-27

Synchronized with [`FormalChem/chemlib@v0.32.0`](https://github.com/FormalChem/chemlib/releases/tag/v0.32.0) (`b692c1ae`) on
Lean `v4.36.0` / Mathlib `v4.36.0`. This is a lockstep breaking dependency upgrade: the migration
commit `61eb9555` updates **18** local `FormalChem/*.lean` files (import-path moves
`Foundations -> Bridges`, `EinsteinHeatCapacity -> EinsteinSolid`, restored explicit Mathlib imports
and `LaSalle.ModelAssumptions -> LaSalle.FlowModel`), keeps all **5,835** protected declarations
(**0** added, **0** removed, **0** renamed), and accounts for every protected declaration with zero
blind fingerprint refresh: **1,290** Group A + **4,521** Group B retain byte-identical locked ASTs,
and the **24** Group C statement-fingerprint changes are each backed by a machine-checked Lean
equivalence theorem.

### Added

- **`SA-MIGRATION-DEPS-v12`**: dependency migration record for `v0.31.0` → `v0.32.0` (`9243fb52` →
  `b692c1ae`), binding the **24** changed declaration fingerprints (all Group C, owned by
  `M5-W30-GlobalAttractor`, `M5-W30-PoincareBendixson`, `M5-W36-CenterManifold`, and
  `M5-W37-OscillatoryInstability`), **18** changed local `FormalChem/*.lean` files, **191** changed
  watched upstream `Chemlib/*.lean` files, and the upstream audit/catalog digests.
- **194 post-migration dual-blind re-audits** anchored at `76bedc59` (descending from `61eb9555`) for
  every affected entry, covering **5,835 / 5,835** active declarations: **34**
  `verified_faithful`, **160** `verified_with_caveats`, **0** `needs_revision`, **0** `stale`.
  Existing caveats are preserved verbatim; the four Group C owner entries add the `FlowModel`
  type-transport caveat.
- **Protected declaration accountability (`5,835 / 5,835`)**: `FormalChemTest/MigrationV090Transport.lean`
  and `FormalChemTest/MigrationV090Transport.manifest.json` bind every changed declaration to its two
  locked ASTs and a distinct Lean `Iff` theorem at the migration commit; `scripts/replay_transport.py`
  replays the transport left- and right-hand sides at both pinned commits. No `--update-fingerprints`
  blanket refresh was used.
- **`audit.py` v12+ enforcement**: `validate_deps_migrations` requires the transport manifest to match
  `changed_fingerprint_declarations` exactly with distinct Lean theorems, extends the mandatory
  post-migration audit set to all transport owners and both-side watch closures, and enforces author
  provenance and evidence schema on post-migration records; renamed and inlined upstream model
  declarations are reconciled through `promoted_name`.
- **Closed CI P2s**: `check_type_index` verifies `catalog/type_index.json.gz` against live
  `type_index_bytes()` (and the committed `HEAD` blob in CI); `check_hygiene` scans every `.gz` file
  through a shared magic-validating `gzip_payload`; and `kernel.py` writes gzip headers with OS byte
  `0xff` for deterministic output.

### Changed

- **Dependency upgraded** to `chemlib@v0.32.0` (`b692c1ae`): **420** proved entries (**9,116**
  registered theorems; **4** retired entries in `v0.32.0`, **9** in total), **9,128** audited
  declarations, **212** `verified_faithful`, **208** `verified_with_caveats`, **0**
  `needs_revision`, **0** `stale`, **123** witnessed premise structures, **11** kernel-admitted core
  classes (**3** former interfaces demoted to plain structures), **456** compiled modules (**433**
  non-barrel + **22** barrels + root `Chemlib.lean`), and **22,848** indexed type declarations.
- **Combined core stack with `chemlib@v0.32.0`**: **686** active entries, **14,951** registered
  theorems, **14,963** audited declarations, **266** `verified_faithful`, **420**
  `verified_with_caveats`, **0** `stale`, and **224** witnessed premise structures.
- **Docs**: updated bilingual READMEs, task guides, and `CITATION.cff` to `0.9.0` /
  `chemlib@v0.32.0`, and refreshed the generated documentation (`docs/ASSUMPTION_LEDGER.md` line
  counts for `UmbrellaSamplingWHAM` and `JahnTeller`) and audit coverage blocks.

### Verification

- `python3 -B scripts/check_repo.py` (full kernel axiom check), `python3 -B scripts/docs_build.py
  --check`, `python3 -B scripts/build_blueprint.py --check`, and `python3 -B scripts/self_test_ci.py
  --fast` all exit `0` with **0** stale records.

## [0.8.0] - 2026-12-27

Synchronized with [`FormalChem/chemlib@v0.31.0`](https://github.com/FormalChem/chemlib/releases/tag/v0.31.0) (`9243fb52`) on
Lean `v4.36.0` / Mathlib `v4.36.0`. This is a zero-`.lean`-edit dependency upgrade: **0** files under
`FormalChem/` changed, every `FormalChem/*.lean` source module is byte-identical to `0.7.0`, and all
**307** native modules and **5,835** registered declarations remain source-compatible (**0** added,
**0** removed).

### Added

- **Pure-AST declaration type index**: `python3 -B scripts/kernel.py --type-index` exports
  `catalog/type_index.json.gz` from the elaborated Lean environment, indexing **15,417** unique
  public declarations across **306** library modules (**770,821** bytes gzip) with their module,
  kind, typeclass binders, hypotheses, conclusion head, and referenced constants, enabling
  Loogle-style type-signature search across the FormalChem ecosystem.
- **`SA-MIGRATION-DEPS-v11`**: dependency migration record for `v0.30.0` → `v0.31.0` (`0406a96a` →
  `9243fb52`), with `changed_local_files: {}`, **21** changed declaration fingerprints (**0** added,
  **0** removed), **168** changed watched upstream `Chemlib/*.lean` files (**156** modified and
  **12** new), and **0** stale records. All **21** fingerprint shifts (across
  `PorousElectrodeImpedance`, `JahnTeller`, `MollerPlesset`, and `VirialTheorem`) occur with zero
  `.lean` edits and zero statement changes; they reflect Lean typeclass-synthesis-path differences
  induced by the expanded Mathlib imports under `chemlib@v0.31.0`. Earlier migration blocks are
  reconciled against the expanded watch closure.

### Changed

- **Dependency upgraded** to `chemlib@v0.31.0` (`9243fb52`): **424** proved entries (**9,310**
  registered theorems; **5** retired entries), **9,322** audited declarations, **270**
  `verified_faithful`, **154** `verified_with_caveats`, **0** `needs_revision`, **0** `stale`,
  **143** witnessed premise structures, **14** core classes with **263** instances across **397**
  strict class modules and **687** generic theorems, and **473** compiled modules (**450**
  non-barrel + **22** barrels + root `Chemlib.lean`).
- **Combined core stack with `chemlib@v0.31.0`**: **690** active entries, **15,145** registered
  theorems, **15,157** audited declarations, **324** `verified_faithful`, **366**
  `verified_with_caveats`, **0** `stale`, and **244** witnessed premise structures.
- **Docs**: updated bilingual READMEs and task guides to `chemlib@v0.31.0`, refreshed the generated
  documentation and Blueprint artifacts, and documented the declaration type index.

### Verification

- `python3 -B scripts/check_repo.py` (full kernel axiom check), `python3 -B scripts/docs_build.py
  --check`, `python3 -B scripts/build_blueprint.py --check`, and `python3 -B scripts/self_test_ci.py
  --fast` all exit `0` with **0** stale records.

## [0.7.0] - 2026-12-26

Synchronized with [`FormalChem/chemlib@v0.30.0`](https://github.com/FormalChem/chemlib/releases/tag/v0.30.0) (`0406a96a`) on
Lean `v4.36.0` / Mathlib `v4.36.0`, adding five modules and **82** newly registered theorems, with a
fresh dual-blind semantic audit of every affected entry and **0** changes to pre-existing statements.

### Added

- **Five new proved modules (`66` theorems)**:
  - `FormalChem/Foundations/ComplexSylvesterSchur.lean` (**12** theorems): complex Hermitian inertia
    via Courant–Fischer sign transfer, ordered sign congruence, singular positive-semidefinite
    Schur complements with range witness `B = A * X`, and principal-minor bounds.
  - `FormalChem/Foundations/GershgorinCertificates.lean` (**19** theorems): positive-weight diagonal
    similarity, weighted and interval Gershgorin row discs, strict-dominance certificates for
    invertibility and positive definiteness, and integer/rational similarity certificates for
    `ℕ`/`ℤ`/`ℚ` weights.
  - `FormalChem/Foundations/SpectralIndexBridges.lean` (**15** theorems): coordinate-index to
    decreasing-rank eigenvalue bridge, endpoint extrema, trace and second-moment identities, and a
    single common permutation matching ordered and ascending spectra.
  - `FormalChem/MaterialsAndSolidState/CrystallographyD.lean` (**23** theorems): arbitrary-dimension
    reciprocal geometry with definitional specializations to the 3D convention, the unit
    triangular A₂ lattice with nearest-neighbor distance `1` and packing density `π / (2√3)`, and
    the general-$d$ `packingFractionD` positivity, dilation-scaling, and A₂ density equality.
  - `FormalChem/StatisticalMechanics/StructureFactor2D.lean` (**6** theorems): finite planar static
    structure factor with nonnegativity, the `N` upper bound, inversion and translation invariance,
    the forward peak `N`, and exact A₂ Bragg peak `N`.
- **Post-baseline additive extensions (`5` theorems)**:
  - `FormalChem/QuantumChemistry/CoordinateScaling/Dilation.lean`: visibility promotion of
    `position_smul` to a public theorem with docstring (statement and `rfl` proof unchanged).
  - `FormalChem/QuantumChemistry/HohenbergKohnAndHuckel/HohenbergKohn.lean`:
    `existsUnique_zeroMean_shift` and `hk_first_potential_zeroMean_unique` prove zero-mean gauge
    uniqueness of the external potential from a full-support ground density.
  - `FormalChem/Electrochemistry/OverpotentialDecomposition.lean`: `hasDerivAt_linear_neg_div`
    proves the signed derivative of the affine Ohmic potential.
  - `FormalChem/Dynamics/GlobalAttractor.lean`: `lasalle_forward_positive_domain` composes the
    upstream positive-domain LaSalle lemma with mass-action conservation to keep the forward limit
    set strictly positive with zero dissipation.
- **Wave 5 polish additions (`11` theorems)**:
  - `FormalChem/Foundations/GershgorinCertificates.lean`: integer/rational Gershgorin similarity
    certificates `eigenvalue_mem_interval_disc_{nat,int,rat}` and
    `posDef_of_interval_dominance_{nat,int,rat}` for `ℕ`, `ℤ`, and `ℚ` weights.
  - `FormalChem/MaterialsAndSolidState/CrystallographyD.lean`: general-$d$ `packingFractionD` with
    `packingFractionD_pos`, `packingFractionD_scale`, and `a2PackingDensity_eq_packingFractionD`.
  - `FormalChem/Structure/HosoyaIndex.lean`: public `matchings` and the half-order matching
    coefficient theorems `matchingCount_halfOrder` and `matchingCoeff`.
  - `FormalChem/QuantumChemistry/HohenbergKohnAndHuckel/HohenbergKohn.lean`: docstring-only
    `hk_second` realizability documentation (no theorem or statement change).
- **Complete public umbrella**: `FormalChem.lean` now contains only `module` and the sorted
  `public import` list across all **306** library modules, so `import FormalChem` re-exports every
  local module.
- **`SA-MIGRATION-DEPS-v10`**: dependency migration record for `v0.29.0` → `v0.30.0` (`cffec9b3` →
  `0406a96a`), with `changed_local_files: {}`, `changed_fingerprint_declarations: []` (**0**
  fingerprint changes across **5,753** pre-existing declarations), **56** changed watched upstream
  `Chemlib/*.lean` files (**50** modified and **6** new), and **0** stale records.
- **13 fresh post-baseline dual-blind semantic audit records** anchored at `fc371a96`: **5** new
  entries (**3** `verified_faithful`, **2** `verified_with_caveats`) and **8** re-audited existing
  entries with prior caveats preserved verbatim; one new caveat documents the hypothesis regime of
  the `GlobalAttractor` positive-domain LaSalle bridge. **5** further fresh dual-blind re-audit
  records anchored at `62835c1a` cover the Wave 5 polish additions
  (`SA-M3-HohenbergKohnAndHuckel-v7`, `SA-M5-W37-HosoyaIndex-v3`, `SA-M6-CrystallographyD-v2`,
  `SA-M6-GershgorinCertificates-v2`, `SA-M6-StructureFactor2D-v2`) with prior caveats preserved
  verbatim. Every active entry is now covered: **266 / 266** entries and **5,835 / 5,835**
  declarations (**54** `verified_faithful`, **212** `verified_with_caveats`, **0** `needs_revision`,
  **0** `stale`; **266** active + **111** promoted = **377** ledger entries).

### Changed

- **Dependency upgraded** to `chemlib@v0.30.0` (`0406a96a`): **425** proved entries (**8,825**
  registered theorems; **5** retired entries), **8,837** audited declarations (**8,825** catalog
  theorems plus **12** shared foundation declarations), **275** `verified_faithful`, **150**
  `verified_with_caveats`, **0** `needs_revision`, **0** `stale`, **143** witnessed premise
  structures, **12** core classes with **222** instances across **275** strict class modules and
  **553** generic theorems, and **461** compiled modules (**438** non-barrel + **22** barrels +
  root `Chemlib.lean`).
- **Catalog totals**: **266** active proved entries (**5,835** kernel-verified theorems; **82**
  added since `0.6.3`), **307** native Lean modules (**306** library modules plus root
  `FormalChem.lean`), **101** witnessed premise structures across **81** modules, and **53 / 306**
  library modules import-isolated.
- **Combined core stack with `chemlib@v0.30.0`**: **691** active entries, **14,660** registered
  theorems, **14,672** audited declarations, **329** `verified_faithful`, **362**
  `verified_with_caveats`, **0** `stale`, and **244** witnessed premise structures.
- **Linter target alignment**: `scripts/FormalChem/LintAll.lean` imports the full module set in
  sorted order, and the lakefile disables the Mathlib copyright header linter while module docs are
  checked by `scripts/check_repo.py` so existing attributions are preserved.
- **Docs**: regenerated domain tables, assumption ledgers, proof index, and audit coverage blocks;
  updated bilingual READMEs and task guides to `chemlib@v0.30.0` and current counts.

### Verification

- `python3 -B scripts/check_repo.py` (full kernel axiom check), `python3 -B scripts/docs_build.py
  --check`, and `python3 -B scripts/self_test_ci.py --fast` all exit `0` with **0** stale records.

## [0.6.3] - 2026-12-26

Synchronized with [`FormalChem/chemlib@v0.29.0`](https://github.com/FormalChem/chemlib/releases/tag/v0.29.0) (`cffec9b3`) on
Lean `v4.36.0` / Mathlib `v4.36.0`. This is a dependency-only upgrade: **0** files under `FormalChem/`
changed, every `FormalChem/*.lean` source module is byte-identical to `0.6.2`, and **0** statement
fingerprints changed.

### Added

- **`SA-MIGRATION-DEPS-v9`**: dependency migration record for `v0.28.0` → `v0.29.0` (`0e0b6ed1` →
  `cffec9b3`), with `changed_local_files: {}`, `changed_fingerprint_declarations: []`, **1** changed
  watched upstream `Chemlib/*.lean` file (`Chemlib/Meta/ChemTacticsCore.lean`), and **0** stale
  records.
- **Tag-release workflow gating**: `.github/workflows/docs-and-cache.yml` now restricts the `docs` and
  `deploy` jobs to `main` (`github.ref == 'refs/heads/main'`), so `v*` tag pushes run only the
  `release-cache` job cleanly.

### Changed

- **Dependency upgraded** to `chemlib@v0.29.0` (`cffec9b3`): **11** core classes (**149** instances
  across **169** strict class modules, **447** generic theorems), **401** proved entries (**8,123**
  registered theorems; **5** retired entries), **8,135** audited declarations, **143** witnessed
  premise structures, and **437** compiled modules (**414** non-barrel + **22** barrels + root
  `Chemlib.lean`).
- **Combined core stack with `chemlib@v0.29.0`**: **662** active entries, **13,876** registered
  theorems, **13,888** audited declarations, **329** `verified_faithful`, **333**
  `verified_with_caveats`, **0** `stale`, **244** witnessed premise structures.
- **Verification**: full build, `module-system`, `FormalChemLint`, `lake lint`,
  `FormalChemTest.All`, `check_tests.sh`, and `check_examples.sh` all pass with zero source changes.
- **Docs**: regenerated proof index, assumption ledgers, domain tables, audit coverage blocks, and
  Blueprint artifacts; updated evergreen bilingual READMEs and task-guide upstream links.

## [0.6.2] - 2026-12-26

Synchronized with [`FormalChem/chemlib@v0.28.0`](https://github.com/FormalChem/chemlib/releases/tag/v0.28.0) (`0e0b6ed1`) on
Lean `v4.36.0` / Mathlib `v4.36.0`. This is a dependency-only upgrade: **0** files under `FormalChem/`
changed, and every `FormalChem/*.lean` source module is byte-identical to `0.6.1`.

### Added

- **`SA-MIGRATION-DEPS-v8`**: dependency migration record for `v0.27.1` → `v0.28.0` (`20a461d7` →
  `0e0b6ed1`), with `changed_local_files: {}`, **135** changed watched upstream `Chemlib/*.lean`
  files, and **0** stale records. **11** statement fingerprints changed (calculus and normed-space
  declarations) with **0** added or removed declarations; because the `FormalChem/*.lean` sources are
  byte-identical, these fingerprint updates reflect typeclass instance synthesis paths under
  `chemlib@v0.28.0`.

### Changed

- **Dependency upgraded** to `chemlib@v0.28.0` (`0e0b6ed1`): **11** core classes (**159** strict class
  modules, **385** generic theorems), **386** proved entries (**7,900** registered theorems; **5**
  retired entries), **7,912** audited declarations, **142** witnessed premise structures, and
  **422** compiled modules (**399** non-barrel + **22** barrels + root `Chemlib.lean`).
- **Combined core stack with `chemlib@v0.28.0`**: **647** active entries, **13,653** registered
  theorems, **13,665** audited declarations, **325** `verified_faithful`, **322**
  `verified_with_caveats`, **0** `stale`, **243** witnessed premise structures.
- **Verification**: full build, `module-system`, `FormalChemLint`, `lake lint`,
  `FormalChemTest.All`, `check_tests.sh`, and `check_examples.sh` all pass with zero source changes.
- **Docs**: regenerated proof index, assumption ledgers, domain tables, audit coverage blocks, and
  Blueprint artifacts; updated evergreen bilingual READMEs and task-guide upstream links.

## [0.6.0] - 2026-12-24

Synchronized with [`FormalChem/chemlib@v0.27.1`](https://github.com/FormalChem/chemlib/releases/tag/v0.27.1) (`20a461d7`) on
Lean `v4.36.0` / Mathlib `v4.36.0` (`fc4f59e5`), migrating the whole library to the Lean 4.36 native `module` system.

### Added

- **Seven quantitative synthesis modules** consolidating the registered chemistry entries:
  `AnalyticalSpectroscopySynthesis`, `ChemicalEngineeringSynthesis`, `ComputationalElectronicSynthesis`,
  `EnvironmentalProcessSynthesis`, `NuclearDecayChainSynthesis`, `SoftMatterBiochemSynthesis`, and
  `StructureMaterialsSynthesis`, all audited `verified_faithful`.
- **Two `chemlib` interface consumer modules** (`TransportAndStoichiometryBridge` and
  `OperatorSymmetryBridge`) covering the six new upstream interface groups.
- **Native Lean 4.36 module system**: all **302 / 302** compiled `.olean` files (`301` library modules plus
  the root `FormalChem.lean` facade) carry `module` data verified by `lake exe module-system`; the
  Batteries linter suite (`lake lint`) passes; **0** `maxHeartbeats` overrides remain
  (`module_overrides: {}`), and **52 / 301** library modules (17%) are import-isolated.
- **`FormalChemTest/`** (4 integration test modules) and **`Examples/`** (8 end-to-end workflow examples).
- **Machine-readable Blueprint source and offline dependency portal** under `blueprint/`, generated by
  `scripts/build_blueprint.py` (with a `--check` CI gate) for all **261** entries and **301** modules.
- **GitHub Pages documentation workflow** publishing the Blueprint portal, interactive dependency graph,
  and `doc-gen4` API documentation, plus a tagged `.olean` cache workflow
  (`.github/workflows/docs-and-cache.yml`).
- **PR heartbeat regression monitor** `scripts/profile_heartbeats.py` with per-module budgets in
  `catalog/perf_budgets.json`.
- **Dual-blind semantic audit refresh**: all **261** active entries are directly re-anchored at `3bc871c6`
  against `chemlib@v0.27.1`, with `claude_opus_5_6` and `kimi_k3_1_pro` as auditors. **19** entries (7 new
  synthesis modules and 12 upgraded modules) were audited individually; the other **242** carry forward their
  prior verdict under a migration-level review. Among those 242, **34** records state caveats for the first
  time, **20** have changed statement fingerprints, and **25** register additional declarations. Totals:
  **51** `verified_faithful` (including the first faithful entries
  in `ChemicalEngineering`, `ComputationalChemistry`, `NuclearAndRadiochemistry`, and
  `PolymerAndSoftMatter`), **210** `verified_with_caveats`, **0** `needs_revision`, **0** `stale`.
- **`SA-MIGRATION-DEPS-v7`**: an audit checkpoint at `2b6beae3` recording the 16 lint-fixed local modules
  (`changed_fingerprint_declarations: []`, unchanged `chemlib@v0.27.0` pins), followed by **20 `promoted_entry`**
  records for the modules promoted into `chemlib@v0.27.0` with 100% declaration preservation (343 declarations).

### Changed

- **Dependency upgraded** to `chemlib@v0.27.1` (`20a461d7`); **20** modules retired locally (**111**
  promoted in total across `v0.21.0` 31, `v0.24.0` 30, `v0.25.0` 30, and `v0.27.0` 20).
- **Catalog totals**: **261** active proved entries (+**111** promoted), **5,753** kernel-verified theorems,
  **301** library modules plus root `FormalChem.lean` = **302** native modules, **101** witnessed premise
  structures across **81** modules; all **81 / 81** premise-bearing modules carry the five-point
  `## ModelAssumptions` docstring.
- **Two caveat upgrades to `verified_faithful`** (`RadiationDoseShielding`, `MaierSaupeNematic`) and
  narrowed conservative caveats for `AdiabaticReactor`, `PinchAnalysis`, `ReactionEnthalpy`,
  `GaussianIntegrals`, `GeometryOptimization`, `NormalModesThermochemistry`, `BetaDecayEnergetics`,
  `RadioactiveCountingStatistics`, `FloryRehnerSwelling`, and `SedimentationEquilibrium`.
- **Combined core stack with `chemlib@v0.27.1`**: **604** active entries, **12,489** registered theorems,
  **12,501** audited declarations, **313** `verified_faithful`, **291** `verified_with_caveats`, **0**
  `stale`, **239** witnessed premise structures.
- **Roadmap**: `roadmap/open_tasks.yaml` lists **12** open tasks (`TASK-36`–`TASK-47`); `TASK-39` now
  targets the linear-molecule `NormalModesThermochemistry` extension and `TASK-45` reflects the existing
  `SedimentationEquilibrium` downstream use.
- **Docs**: regenerated proof index, assumption ledgers, domain tables, audit coverage blocks, and
  Blueprint artifacts; updated evergreen bilingual READMEs, task guides, and semantic metadata.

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
