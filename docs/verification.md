# Verification

> 中文版： [`zh-CN/verification.md`](zh-CN/verification.md)。英文页为准；两页在同一次提交内维护。

The build and every machine check described here are reproducible from a clean checkout with the commands below; the independent semantic reviews behind the `proved` entries are a separate layer tracked in [`SEMANTIC_AUDIT.md`](SEMANTIC_AUDIT.md) (all **385 / 385 = 100.0%** core `proved` entries in this repository are currently audited: **172** `verified_faithful`, **213** `verified_with_caveats`, **0** `needs_revision`, **0** unaudited, **0** `stale`; see below). This page explains what the checks establish, what they do not, and how to diagnose a failure.

## Prerequisites

| Requirement | Notes |
|---|---|
| [`elan`](https://github.com/leanprover/elan) | Reads `lean-toolchain` and selects `leanprover/lean4:v4.36.0` |
| Python 3 with `PyYAML` | `pip install pyyaml`, or `python3-yaml` from your package manager |
| Disk and memory | Mathlib oleans dominate; a warm cache keeps a full audit practical |

## The commands

```bash
lake exe cache get          # fetch precompiled Mathlib v4.36.0 oleans
bash scripts/build_all.sh   # build the core library (single target)
python3 -B scripts/check_repo.py
```

`scripts/build_all.sh` builds the single core library target (`FormalChem`). `scripts/check_repo.py` then performs the audits below. Add `--skip-axioms` for a static-only pass while iterating; drop it before submitting anything.

## What `check_repo.py` checks

**1. Public hygiene.** Every tracked and untracked-but-not-ignored file is scanned for private key blocks, access tokens, absolute personal paths, and internal thread identifiers. A filename matching a private-governance pattern fails immediately.

**2. Toolchain and catalog.** `lean-toolchain` must pin a release; `formalization.yaml` must declare `schema_version: 1`, the project name, `FormalChem`, Apache-2.0, the same Lean version and toolchain string as the pin, and the exact 22-domain list. It registers 385 `core_library` entries, all `proved`, and no research-track entries. Every entry must carry non-empty `id`, `title`, `domain`, `kind`, `path`, `status` and `axioms`, with unique IDs, a known domain, kind, status and axiom profile. YAML duplicate keys are rejected.

**3. Declaration ownership.** For a `proved` entry, every module in `verified_declarations` must resolve to a `.lean` file inside that entry's own `path`—or inside `proof_path` when a separate proof file is declared. For a `statement_audited` entry the `audited_declarations` must do the same, and a `semantic_audit_record` must be present. This is what stops an entry from claiming a theorem it does not define.

**4. Megatheorem registry.** `registry.yaml` must declare exactly the three standard axioms. Each registered megatheorem needs a unique fully qualified name under `Chemlib.Megatheorems.`, a matching module, and non-empty `reference`, `justification` and `review_record`, with `discharge_status` in `open` / `in_progress` / `discharged`.

**5. Source policy.** Lean sources under the project, the vendored tree and every file backing a `proved` entry are lexed with comments and string literals removed, then rejected on: `unsafe`, `implemented_by`, `native_decide`, `import all`, `@[csimp]`, `@[extern]`, and any `axiom` outside `Chemlib/Megatheorems/`. This scan is syntactic and location-based: it does not compare each axiom inside the megatheorem namespace against the registry. `sorry` and `admit` are rejected in every core source, every vendored source and every file backing a `proved` entry. The rule is applied per file, by whether that file belongs to those sets; a Lean file outside them—for example a standalone `statement_audited` target—is not covered by this particular rejection. A core-library module importing `Papers`, `Conjectures` or `ComparatorChallenges` is an error. A global automation attribute applied to an axiom is rejected inside `Chemlib/Megatheorems/`, the files for which the scanner resolves axiom targets; the attribute list is fixed in the scanner (`simp`, `grind`, `grind!`, `grind?`, `grind!?`, `aesop`, `instance`, `default_instance`).

**6. Index synchronization.** `STATEMENTS.md` and `PROOFS.md` are parsed as tables. Each must contain exactly one table with its fixed header; every row's ID must exist in the catalog and appear once; domain, path, status and axiom profile must match the catalog; and the theorem set in `PROOFS.md` must equal the declarations recorded in `verified_declarations` exactly—same names, no duplicates, no omissions.

**7. Statement hash lock.** This check runs before the hygiene scan, so a tampered statement is reported even when an unrelated file also violates hygiene. `scripts/statement_hashes.json` maps hash-locked statement files to a whole-file SHA-256, and `scripts/check_repo.py` recomputes each digest. In this core library the lock is empty: the statement-frozen paper, conjecture and comparator files moved to the companion repository `FormalChem/FormalChem-Research`, which carries its own 19-file statement lock, verified by `python3 -B scripts/check_statement_hashes.py` (not the root `lake build`, since the companion sets `defaultTargets = []`; no hosted CI there), and keeps a read-only `docs/AUDIT_ARCHIVE.md` with the 53 historical per-entry audit records (the frozen pre-split hashes are also recorded in the `SA-MIGRATION-RESEARCH-v1` record of [`SEMANTIC_AUDIT.md`](SEMANTIC_AUDIT.md)). `scripts/verify_axioms.sh` and `.github/workflows/ci.yml` here cover only `FormalChem.*`. The checker still fails on a mismatch, on a locked file that is missing, and on a matching file that is not registered, so the mechanism remains active if a future locked statement is added.

What the lock covers is narrower than it may appear. It hashes whole files, so editing a proof *inside* a locked statement file changes the digest, and a file imported by a locked statement (`Defs.lean`, say) is not covered at all. "Change proof bodies only" is therefore a contribution rule enforced by review; the checker only says whether each registered statement file is byte-for-byte what was registered.

**8. Kernel audit.** `scripts/check_repo.py` runs one batched kernel pass over the whole tree, and `scripts/verify_axioms.sh` remains available as a per-module command-line interface for a single declaration group.

- **Whole-tree pass.** A single `lake env lean --stdin` invocation imports all **385** `FormalChem.*` modules and walks `env.constants.map₁` over the constants owned by each module. Every public declaration must carry an allowed axiom footprint (no `sorryAx`, no `Lean.ofReduceBool`, no `Lean.trustCompiler`, no axiom outside the profile), and a local `axiom` declaration in any module is rejected outright. The same pass checks that the set of modules defining owned constants equals the **385** modules on disk, so a module that is present but unregistered—or registered but absent—fails.
- **Witness binding.** In the same pass, each of the **245** premise structures must be witnessed by a same-file public declaration whose type actually constructs, defines or asserts an inhabitant of that structure; the checker resolves the declaration's type against the structure name, so a witness that exists but proves something else is rejected.
- **Per-entry modes.** Under `scripts/verify_axioms.sh`, **proof mode** (`--profile standard_only` or `--profile megatheorems`) is used for `proved` entries: the module is built, then in the Lean environment each name must be a genuine `theorem` whose defining module matches the catalog, and whose transitive axiom set stays inside the allowed set for that profile. **Statement mode** (`--check-statement`) is used for `statement_audited` entries: only existence and defining-module ownership are checked. No theorem-kind or axiom query is performed, because a statement file need not contain a proof.

Only proof mode consults the profile, and it treats it as an allowed superset: a `standard_only` entry may use fewer than all three axioms, and widening a profile is permitted. Statement mode does not look at axioms at all. The batched pass applies the same profile check to every public constant of every core module, not only to the declarations the catalog names.

## Fault-injection self-test

`python3 -B scripts/self_test_ci.py` builds a miniature project in a temporary directory—copying the checking scripts and the toolchain pin, and generating an example statement and proof—then runs the checks against deliberately defective inputs—a tampered statement, a fake proof, an unauthorized axiom—one fault at a time, asserting that each is rejected with the expected diagnostic. Without such a test, "the checker catches X" is an assumption about the code rather than a demonstrated property of it.

The self-test writes only to a temporary directory and does not need the repository to be pre-built; it does not verify the repository's own content.

## What the checks establish

- The named declarations exist, live in the module the catalog says, and compile.
- For `proved` entries, they are theorems and their proofs are complete: no `sorry`, no `admit`, no compiler-trust escape hatch.
- For `proved` entries, their axiom dependencies stay inside the allowed set. This is an upper bound, not an exact footprint.
- The source scan rejects any `axiom` declaration outside the megatheorem namespace, so an unregistered axiom cannot appear elsewhere in the project. Axioms inside that namespace are governed by the registry checks in step 4, not by a declaration-by-declaration match.
- The two prose indexes agree with the machine catalog on the fields the checker compares: ID, domain, path, status, axiom profile, and the declared theorem set. Row order and the `Statement / Target` wording are not compared.

## What they do not establish

Kernel verification checks that a proof inhabits a type. It says nothing about whether the *type* is the intended chemistry. A vacuous definition, an over-strong hypothesis that no physical system satisfies, or a statement that inverts a sign will all pass the kernel happily.

That gap is meant to be closed by semantic audit, not by tooling: every statement, every assumption structure and every reading of the source literature is to be reviewed independently, and the record is a required catalog field for `statement_audited` entries. For `proved` entries, published dual-model independent semantic audit records live in [`SEMANTIC_AUDIT.md`](SEMANTIC_AUDIT.md): in the current post-split core catalog, all **385 / 385 (100.0%)** `core_library` `proved` entries (covering all **7,748** registered declarations) carry current independent dual-model semantic audits with **0 `stale`** (**172** `verified_faithful`, **213** `verified_with_caveats`, **0** `needs_revision`, **0** unaudited), alongside **127** `chemlib`-transferred records and **23** frozen research-transferred records archived in the same ledger (for historical context, an earlier pre-split `0bedb18d` snapshot covered 160 / 525 entries before full-catalog auditing and the repository split). See [`AI-POLICY.md`](AI-POLICY.md). When reading a result, treat the assumption structure as part of the theorem—a theorem in `M3-Marcus` is a theorem about the diabatic zero-coupling model, not about electron transfer in general.

## Diagnosing failures

| Symptom | Cause |
|---|---|
| `[private-key]`, `[token]`, `[local-path]`, `[thread-link]` | A forbidden pattern is in a tracked file; remove it from the file, not from the rule |
| `[private-filename]` | A governance file was committed by name; it does not belong in the public tree |
| `invalid lean_version` / `invalid toolchain` | `formalization.yaml` and `lean-toolchain` disagree |
| `invalid domain` / `invalid status` | A catalog value outside the fixed vocabularies |
| `declaration module outside entry path` | A `verified_declarations` module lives in a file the entry does not own |
| `[sorry]`, `[axiom]`, `[import all]`, `[csimp]`, `[extern]` | Source policy violation, with file and line |
| `[sync] PROOFS.md: theorem set mismatch` | The index lists different theorems than the catalog; regenerate the row from `verified_declarations` |
| `[sync] expected one table with the ... header` | A second table appeared, or the header row no longer matches. Keep both files pipe-free outside the single table |
| `[statement-hash] <file>: expected ..., actual ...` | A hash-locked statement changed; revert it, or update `scripts/statement_hashes.json` in the same reviewed commit |
| `lake build` failure inside `verify_axioms.sh` | The module does not compile, or is not imported by any built target |

Because the checks fail closed, a partial state—half-edited catalog, half-edited index—surfaces as an error rather than a silent pass. That is the intended behaviour: fix the source of truth first, then the view.

## CI

`.github/workflows/ci.yml` runs the same sequence on every push to `main` and on pull requests **targeted at `main`**: `lake exe cache get`, `scripts/build_all.sh`, then `python3 -B scripts/check_repo.py` with axioms enabled. A pull request that changes the workflow file itself is held for maintainer review before merge, because workflow changes are not covered by these guards; that review rule is project policy rather than something the committed workflow file can enforce.

## Reproducing a single result

```bash
scripts/verify_axioms.sh --profile standard_only \
  FormalChem.Thermodynamics.Thermochemistry \
  FormalChem.Thermodynamics.Thermochemistry.hess_sum
```

Pass `--profile megatheorems` for an entry that legitimately depends on a registered axiom, and `--check-statement` to audit a statement file whose proof is elsewhere. Module and declaration names must be valid Lean identifiers; the script validates them before interpolating anything into Lean source, so a malformed name is rejected rather than compiled.

## Build Profiling (`ef2fd1a0` Baseline)

At commit `ef2fd1a0` (`ef2fd1a081ac87f3bba7801ac2e31f05aa973238`, the 10,126-job post-PR-#57 zero-bare-import baseline), all **513 / 513** leaf modules (203,420 lines total) were profiled using a reproducible single-process harness:

- **Methodology**: An isolated source export was compiled sequentially with forced fresh `.olean` elaboration per module, recording single-process wall time and peak resident set size (RSS) for each of the 513 modules. A separate `lean -Dprofiler=true` pass was then run on the 20 slowest modules to collect category-level and event-level elaboration breakdowns.
- **Profiler accounting note**: All `cumulative.elaboration` values and `-Dprofiler=true` category/event timings below come from the separate `-Dprofiler=true` run (not the untimed single-process wall-time run). Because Lean's cumulative profiler counters include instrumentation overhead and concurrent/nested task accounting, a category total can exceed the single-process wall time. Where Lean's profiler emits an event without a declaration name (such as `type checking` or `simp`), only the exact event category reported by Lean is cited.
- **Aggregate metrics (513 modules)**:
  - **Cumulative sequential wall time**: **3,451.50 s** (57.52 min)
  - **Wall time per module**: min **0.83 s** (`FormalChem.Meta.Status`), median **4.83 s**, p90 **12.15 s**, max **80.58 s** (`FormalChem.QuantumChemistry.JahnTeller`)
  - **Peak RSS per module**: min **492.6 MiB** (504,372 KB), median **3,536.5 MiB** (3,621,416 KB), p90 **3,893.6 MiB**, max **5,922.7 MiB** (6,064,888 KB, `FormalChem.Structure.StereoisomerCounting`)

### Top-20 Slowest Modules

| Rank | Module | Lines | Direct Imports | Wall Time (s) | Peak RSS (MiB) | Top Profiler Elaboration Category / Attributed Hotspot |
|---:|---|---:|---:|---:|---:|---|
| 1 | `FormalChem.QuantumChemistry.JahnTeller` | 2,899 | 8 | 80.58 | 5,425.6 | `tactic execution` (63.3s), `cumulative.elaboration` (5.13s); top event: `tactic execution of Lean.Parser.Tactic.decide` (26.7s) |
| 2 | `FormalChem.Structure.StereoisomerCounting` | 801 | 5 | 79.03 | 5,922.7 | `blocked (unaccounted)` (110s), `type checking` (57.9s), `cumulative.elaboration` (988ms); top event: `type checking` (24.2s) |
| 3 | `FormalChem.Dynamics.HopfBifurcation` | 3,404 | 8 | 43.33 | 4,576.3 | `tactic execution` (40.1s), `cumulative.elaboration` (5.34s); top event: `interpretation of Mathlib.Meta.FunProp.funPropTac._boxed` (5.1s) |
| 4 | `FormalChem.Dynamics.CenterManifold` | 2,025 | 6 | 42.19 | 3,656.2 | `tactic execution` (45.3s), `cumulative.elaboration` (3.29s); top event: `tactic execution of Lean.Parser.Tactic.refine` (11s) |
| 5 | `FormalChem.Composition.PassiveNetworks` | 2,174 | 5 | 37.42 | 2,948.9 | `tactic execution` (19.4s), `simp` (15.4s), `cumulative.elaboration` (3.7s); top event: `simp` (9.06s) |
| 6 | `FormalChem.StatisticalMechanics.HardSphereFluid` | 428 | 3 | 37.02 | 3,862.5 | `interpretation` (40.5s), `cumulative.elaboration` (553ms); top event: `interpretation of Mathlib.Meta.FunProp.funPropTac._boxed` (13.9s) |
| 7 | `FormalChem.Structure.DegreeBoundedTrees` | 885 | 6 | 32.38 | 4,814.5 | `tactic execution` (33.7s), `cumulative.elaboration` (859ms); top event: `tactic execution of Lean.Parser.Tactic.exact` (10.5s) |
| 8 | `FormalChem.Dynamics.PoincareBendixson` | 1,334 | 5 | 27.30 | 3,946.0 | `tactic execution` (20.9s), `cumulative.elaboration` (1.5s); top event: `tactic execution of Lean.Parser.Tactic.simpa` (15.7s) |
| 9 | `FormalChem.EnvironmentalAndGeochemistry.StreeterPhelps` | 544 | 4 | 27.29 | 3,854.6 | `tactic execution` (20.5s), `cumulative.elaboration` (396ms); top event: `tactic execution of Lean.Parser.Tactic.exact` (8.87s) |
| 10 | `FormalChem.Electrochemistry.TafelIdentifiability.Main` | 638 | 9 | 27.06 | 3,813.1 | `interpretation` (30.7s), `cumulative.elaboration` (693ms); top event: `interpretation of Mathlib.Meta.FunProp.funPropTac._boxed` (7.13s) |
| 11 | `FormalChem.PolymerAndSoftMatter.ReptationDynamics` | 728 | 3 | 24.07 | 3,951.9 | `tactic execution` (25.2s), `cumulative.elaboration` (590ms); top event: `tactic execution of Lean.Parser.Tactic.refine` (20.3s) |
| 12 | `FormalChem.Foundations.WeylInequalities` | 379 | 3 | 23.59 | 3,254.2 | `tactic execution` (31.2s), `cumulative.elaboration` (807ms); top event: `tactic execution of Lean.Parser.Tactic.rewriteSeq` (27.3s) |
| 13 | `FormalChem.Dynamics.StableManifold` | 1,351 | 5 | 22.01 | 3,511.3 | `tactic execution` (13.9s), `typeclass inference` (13.9s), `cumulative.elaboration` (1.95s); top event: `tactic execution of Lean.Parser.Tactic.refine` (4.55s) |
| 14 | `FormalChem.Foundations.CourantFischer` | 382 | 9 | 21.88 | 3,306.6 | `tactic execution` (27.6s), `cumulative.elaboration` (4.29s); top event: `tactic execution of Lean.Parser.Tactic.refine` (23s) |
| 15 | `FormalChem.OrganicAndInorganic.SN2WaldenInversion` | 281 | 3 | 20.46 | 3,565.4 | `tactic execution` (21.6s), `cumulative.elaboration` (248ms); top event: `tactic execution of Lean.Parser.Tactic.exact` (3.85s) |
| 16 | `FormalChem.Composition.StochasticPetri` | 362 | 8 | 20.35 | 3,421.3 | `tactic execution` (10.4s), `typeclass inference` (9.04s), `cumulative.elaboration` (471ms); top event: `tactic execution of Lean.Parser.Tactic.change` (9.57s) |
| 17 | `FormalChem.OrganicAndInorganic.VSEPRGeometryPrediction` | 486 | 7 | 20.28 | 3,688.0 | `interpretation` (15s), `cumulative.elaboration` (559ms); top non-import event: `simp` (610ms) |
| 18 | `FormalChem.QuantumChemistry.ClebschGordan` | 755 | 7 | 20.19 | 3,972.8 | `interpretation` (12.2s), `cumulative.elaboration` (2.15s); top non-import event: `interpretation of Mathlib.Tactic._aux_Mathlib_Tactic_NormNum_Core___elabRules_Mathlib_Tactic_normNum_1._boxed` (2.35s) |
| 19 | `FormalChem.Biochemistry.ZeroOrderUltrasensitivity` | 590 | 11 | 19.57 | 2,776.3 | `interpretation` (44.7s), `cumulative.elaboration` (467ms); top event: `interpretation of Mathlib.Meta.FunProp.funPropTac._boxed` (16.6s) |
| 20 | `FormalChem.ComputationalChemistry.GaussianIntegrals` | 799 | 14 | 19.54 | 3,338.9 | `tactic execution` (23.3s), `cumulative.elaboration` (671ms); top event: `tactic execution of Lean.Parser.Tactic.congr` (17.4s) |

### Key Takeaways

- **Concentrated long tail**: The Top-20 slowest modules account for **645.54 s** (**18.7%**) of the **3,451.50 s** cumulative sequential build time, whereas the median module finishes in **4.83 s** (p90 **12.15 s**). Peak memory remains near **3,536.5 MiB** at the median and reaches **5,922.7 MiB** in `FormalChem.Structure.StereoisomerCounting`.
- **Tactic and kernel hotspots dominate over imports**: Import loading across the Top-20 stays within **1.76s–3.31s**; dominant costs come from heavy tactic execution (`decide`, `refine`, `rewriteSeq`, `exact`, `simpa`, `congr`, `change`), `Mathlib.Meta.FunProp.funPropTac._boxed` interpretation, `norm_num` interpretation, and kernel `type checking`.
- **Domain aggregate isolation**: Importing the domain aggregate entries for `Foundations + Kinetics + ChemicalEngineering` (**99 modules / 35,813 lines**) excludes the heaviest build hotspots such as `FormalChem.QuantumChemistry.JahnTeller` (80.58 s), `FormalChem.Structure.StereoisomerCounting` (79.03 s), and `FormalChem.Dynamics.HopfBifurcation` (43.33 s)—only `WeylInequalities` (#12, 23.59 s) and `CourantFischer` (#14, 21.88 s) from the Top-20 fall within that aggregate. By contrast, importing the full `FormalChem.Dynamics` aggregate brings in `HopfBifurcation` (#3, 43.33 s) along with `CenterManifold` (#4, 42.19 s), `PoincareBendixson` (#8, 27.30 s), and `StableManifold` (#13, 22.01 s).
