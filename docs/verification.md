# Verification

> 中文版： [`zh-CN/verification.md`](zh-CN/verification.md)。英文页为准；两页在同一次提交内维护。

The build and every machine check described here are reproducible from a clean checkout with the commands below; the semantic reviews behind the `proved` entries are a separate matter, and their public record is 待核定 (see below). This page explains what the checks establish, what they do not, and how to diagnose a failure.

## Prerequisites

| Requirement | Notes |
|---|---|
| [`elan`](https://github.com/leanprover/elan) | Reads `lean-toolchain` and selects `leanprover/lean4:v4.36.0` |
| Python 3 with `PyYAML` | `pip install pyyaml`, or `python3-yaml` from your package manager |
| Disk and memory | Mathlib oleans dominate; a warm cache keeps a full audit practical |

## The commands

```bash
lake exe cache get          # fetch precompiled Mathlib v4.36.0 oleans
bash scripts/build_all.sh   # build ChemPaperLib, Papers, Conjectures,
                            # ComparatorChallenges and GACPersistence
python3 -B scripts/check_repo.py
```

`scripts/build_all.sh` builds every library target declared in `lakefile.toml`, skipping paper/conjecture/comparator targets that contain no Lean files. `scripts/check_repo.py` then performs the audits below. Add `--skip-axioms` for a static-only pass while iterating; drop it before submitting anything.

## What `check_repo.py` checks

**1. Public hygiene.** Every tracked and untracked-but-not-ignored file is scanned for private key blocks, access tokens, absolute personal paths, and internal thread identifiers. A filename matching a private-governance pattern fails immediately.

**2. Toolchain and catalog.** `lean-toolchain` must pin a release; `formalization.yaml` must declare `schema_version: 1`, the project name, `ChemPaperLib`, Apache-2.0, the same Lean version and toolchain string as the pin, and the exact 21-domain list. Every entry must carry non-empty `id`, `title`, `domain`, `kind`, `path`, `status` and `axioms`, with unique IDs, a known domain, kind, status and axiom profile. YAML duplicate keys are rejected.

**3. Declaration ownership.** For a `proved` entry, every module in `verified_declarations` must resolve to a `.lean` file inside that entry's own `path`—or inside `proof_path` when a separate proof file is declared. For a `statement_audited` entry the `audited_declarations` must do the same, and a `semantic_audit_record` must be present. This is what stops an entry from claiming a theorem it does not define.

**4. Megatheorem registry.** `registry.yaml` must declare exactly the three standard axioms. Each registered megatheorem needs a unique fully qualified name under `ChemPaperLib.Megatheorems.`, a matching module, and non-empty `reference`, `justification` and `review_record`, with `discharge_status` in `open` / `in_progress` / `discharged`.

**5. Source policy.** Lean sources under the project, the vendored tree and every file backing a `proved` entry are lexed with comments and string literals removed, then rejected on: `unsafe`, `implemented_by`, `native_decide`, `import all`, `@[csimp]`, `@[extern]`, and any `axiom` outside `ChemPaperLib/Megatheorems/`. This scan is syntactic and location-based: it does not compare each axiom inside the megatheorem namespace against the registry. `sorry` and `admit` are rejected in every core source, every vendored source and every file backing a `proved` entry. The rule is applied per file, by whether that file belongs to those sets; a Lean file outside them—for example a standalone `statement_audited` target—is not covered by this particular rejection. A core-library module importing `Papers`, `Conjectures` or `ComparatorChallenges` is an error. A global automation attribute applied to an axiom is rejected inside `ChemPaperLib/Megatheorems/`, the files for which the scanner resolves axiom targets; the attribute list is fixed in the scanner (`simp`, `grind`, `grind!`, `grind?`, `grind!?`, `aesop`, `instance`, `default_instance`).

**6. Index synchronization.** `STATEMENTS.md` and `PROOFS.md` are parsed as tables. Each must contain exactly one table with its fixed header; every row's ID must exist in the catalog and appear once; domain, path, status and axiom profile must match the catalog; and the theorem set in `PROOFS.md` must equal the declarations recorded in `verified_declarations` exactly—same names, no duplicates, no omissions.

**7. Statement hash lock.** This check runs before the hygiene scan, so a tampered statement is reported even when an unrelated file also violates hygiene. `scripts/statement_hashes.json` maps sixteen files to a whole-file SHA-256, and `scripts/check_repo.py` recomputes each digest. The scope is set by three path patterns—`Conjectures/*.lean`, `ComparatorChallenges/*.lean` and `Papers/*/Statement.lean`—which today match six paper `Statement.lean` files, two top-level conjecture files and the eight comparator challenge files. The patterns are not recursive, so a statement nested below one of those directories, such as anything under `Conjectures/Mohar/`, is outside the lock. It fails on a mismatch, on a locked file that is missing, and on a matching file that is not registered.

What the lock covers is narrower than it may appear. It hashes whole files, so editing a proof *inside* a locked statement file changes the digest, and a file imported by a locked statement (`Defs.lean`, say) is not covered at all. "Change proof bodies only" is therefore a contribution rule enforced by review; the checker only says whether these sixteen files are byte-for-byte what was registered.

**8. Kernel audit.** For every `proved` and `statement_audited` entry, `scripts/verify_axioms.sh` is invoked per declaration group, in one of two modes.

- **Proof mode** (`--profile standard_only` or `--profile megatheorems`), used for `proved` entries: the module is built, then in the Lean environment each name must be a genuine `theorem` whose defining module matches the catalog, and whose transitive axiom set contains no `sorryAx`, no `Lean.ofReduceBool`, no `Lean.trustCompiler`, and no axiom outside the allowed set for that profile.
- **Statement mode** (`--check-statement`), used for `statement_audited` entries: only existence and defining-module ownership are checked. No theorem-kind or axiom query is performed, because a statement file need not contain a proof.

Only proof mode consults the profile, and it treats it as an allowed superset: a `standard_only` entry may use fewer than all three axioms, and widening a profile is permitted. Statement mode does not look at axioms at all. The audit is per entry, over the declarations the catalog names.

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

That gap is meant to be closed by semantic audit, not by tooling: every statement, every assumption structure and every reading of the source literature is to be reviewed independently, and the record is a required catalog field for `statement_audited` entries. For the entries already marked `proved`, the reviews are not recorded in this repository; treat that record as 待核定 rather than as established by this page. See [`AI-POLICY.md`](../AI-POLICY.md). When reading a result, treat the assumption structure as part of the theorem—a theorem in `M3-Marcus` is a theorem about the diabatic zero-coupling model, not about electron transfer in general.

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
  ChemPaperLib.Thermodynamics.GibbsPhaseRule \
  ChemPaperLib.Thermodynamics.GibbsPhaseRule.gibbs_phase_rule_add
```

Pass `--profile megatheorems` for an entry that legitimately depends on a registered axiom, and `--check-statement` to audit a statement file whose proof is elsewhere. Module and declaration names must be valid Lean identifiers; the script validates them before interpolating anything into Lean source, so a malformed name is rejected rather than compiled.
