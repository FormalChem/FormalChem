# Review Rubric: Scope

- **Stage**: 1 (Blocking — any `block` verdict short-circuits Stage 2)
- **Angle**: `scope`
- **Rubric version**: `v0.5`
- **Output format**: [`../schema.yaml`](../schema.yaml)

## Purpose

Verify that a pull request stays strictly within its declared scope, respects FormalChem's three-zone ownership boundaries and unidirectional import graph, and never silently alters protected governance files or hash-locked statement targets.

---

## Checklist

- **`SCP-1` — Alignment with claimed topic or PR scope**
  - All modified and added files correspond directly to the stated PR objective, GitHub issue, or claimed `roadmap/<Domain>/<Topic>/` specification.
  - No unrelated drive-by refactors, formatting sweeps across untouched files, or silent changes to unrelated theorem signatures.
- **`SCP-2` — Strict unidirectional import boundaries**
  - In `v0.5` layout:
    - `Chemlib/` must **only** import Mathlib/Batteries/Std and other `Chemlib/` modules — **zero** imports of `ChemlibAlpha/`, `Papers/`, `Conjectures/`, `ComparatorChallenges/`, or vendored persistence packages (`GACPersistence`).
    - `ChemlibAlpha/` may import `Chemlib/` and `ChemlibAlpha/`, and **never** `Papers/`, `Conjectures/`, or `ComparatorChallenges/`.
  - During the `v0.4` transition: `ChemPaperLib/` must **never** import `Papers/`, `Conjectures/`, or `ComparatorChallenges/`.
  - Core library modules must **never** contain bare `import Mathlib`.
- **`SCP-3` — Respect for Zone 1 protected paths and statement hash locks**
  - Verify whether the PR touches any path in `protected_paths` from [`../../formalchem.toml`](../../formalchem.toml) (`GOVERNANCE.md`, `DECISION_MAKING.md`, `formalchem.toml`, `roadmap/**`, `review/**`, `.github/**`, `scripts/**`, `ChemPaperLib/Megatheorems/registry.yaml`, `lakefile.toml`, `lake-manifest.json`, `lean-toolchain`, and hash-locked statement files; plus `Chemlib/Megatheorems/registry.yaml` and `catalog/v05_*_map.json` once the `v0.5` core split introduces them).
  - If a hash-locked statement file (`Conjectures/*.lean`, `Conjectures/*/Statement.lean`, `ComparatorChallenges/*.lean`, `Papers/*/Statement.lean`) is edited, confirm the change is explicitly disclosed as a **statement change** (never hidden inside a proof-repair PR) and updates `scripts/statement_hashes.json` in the same commit.
- **`SCP-4` — Separation of known foundations and open problems**
  - Known textbook or published theorems go to the core library (`Chemlib/` / `ChemlibAlpha/` / `ChemPaperLib/`), `Papers/`, or `ComparatorChallenges/` — never mislabeled as open conjectures in `Conjectures/`.
  - Genuinely open problems in `Conjectures/` are never described as "theorems awaiting routine formalization" and never axiomatized.
  - Non-compiled specification sketches in `roadmap/` are never added to `lakefile.toml` build targets.
- **`SCP-5` — Catalog and index synchronization scope**
  - When a `proved` or `statement_audited` entry is added or modified, `formalization.yaml` and the machine-shaped tables (`PROOFS.md` / `STATEMENTS.md`, migrating to `docs/` in `v0.5`) remain synchronized via `scripts/docs_build.py` rather than hand-edited theorem lists.

---

## Verdict Criteria

- **`block`**: Any unidirectional import violation (`Chemlib` importing `ChemlibAlpha` or any core module importing `Papers`/`Conjectures`/`ComparatorChallenges`); bare `import Mathlib` in core; undisclosed modification of a hash-locked statement file or Zone 1 protected file; bundling unrelated refactors outside PR scope; or placing a `sorry`-bearing specification file inside a compiled `lakefile.toml` target.
- **`pass_with_caveats`**: Scope is clean and compliant, with minor boundary clarifications recommended (e.g., splitting a future extension into a follow-up PR).
- **`pass`**: Tightly scoped, respects all three ownership zones, preserves unidirectional imports, and keeps metadata synchronized.

---

## Chemistry Formalization Examples

### Positive Example (Pass)

A PR claiming `roadmap/Thermodynamics/OnsagerMicroscopicDerivation/` adds one focused module under `ChemlibAlpha/Thermodynamics/`, imports only targeted `Mathlib.*` modules and `Chemlib.Thermodynamics.EntropyProduction`, updates `formalization.yaml` and derived indices cleanly, and leaves `scripts/statement_hashes.json` and `roadmap/` untouched.

### Negative Examples (Block)

1. **Downward-closure violation**: A module proposed for `Chemlib/Electrochemistry/` adds `import ChemlibAlpha.Thermodynamics.ActivityCoefficients`, pulling an unaudited incubation dependency into the stable core.
2. **Silent statement mutation during proof repair**: While proving `ComparatorChallenges/OnsagerReciprocity.lean`, a PR edits the locked `Reciprocity` definition in the challenge file to add an extra hypothesis (`Matrix.IsSymm J`) and silently regenerates `scripts/statement_hashes.json` without disclosing or re-auditing the statement change.
3. **Mixing governance edits into a math PR**: A PR adding a kinetics theorem also relaxes a regex rule in `scripts/check_repo.py` to silence a warning.
