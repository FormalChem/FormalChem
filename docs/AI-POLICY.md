# AI-Assisted Formalization and Verification Policy

> 中文版： [`docs/zh-CN/AI-POLICY.md`](zh-CN/AI-POLICY.md)。英文页为准；两页在同一次提交内维护。

FormalChem is designed for AI-assisted work and holds it to the same standard as human work. This document states what any contributor—human or model—must satisfy, and is written to be executed rather than interpreted.

## Permitted axioms

Only `propext`, `Classical.choice` and `Quot.sound`. Any other axiom must be registered in [`Chemlib/Megatheorems/`](https://github.com/FormalChem/chemlib/blob/v0.5.0/Chemlib/Megatheorems/README.md) with a reference, a justification, a discharge status and a review record. Novel lemmas of a target paper may never be axiomatized, and no physical approximation may be encoded as an axiom. The registry is currently empty.

## Required properties of a claimed result

1. **Zero `sorry`.** Any entry listed in [`PROOFS.md`](PROOFS.md) or marked `status: proved` in [`formalization.yaml`](../formalization.yaml) must compile with no `sorry` and no `admit`. The source scan and the kernel audit both check this, independently.
2. **Axiom dependencies inside the declared profile.** For a `proved` entry, the transitive axiom dependencies must lie within the allowed set of its `axioms` profile—`standard_only` permits only `propext`, `Classical.choice` and `Quot.sound`, `megatheorems` additionally permits active registry entries. `sorryAx`, `Lean.ofReduceBool` and `Lean.trustCompiler` are rejected under every profile.
3. **Own definition.** Every declaration in `verified_declarations` must exist as a `theorem` and be defined in the module the registry names. That module must live inside the entry's `proof_path` when one is supplied, and inside its `path` otherwise. Naming an upstream theorem is not a contribution.
4. **Statement immutability.** Statements are locked at the type level. The frozen paper, conjecture and comparator suites live in the companion repository `FormalChem/FormalChem-Research`, which pins each statement file by whole-file SHA-256 in its own `statement_hashes.json` and rechecks every digest with `python3 -B scripts/check_statement_hashes.py`. In this core library `scripts/statement_fingerprints.json` pins every registered declaration by a SHA-256 over a canonical serialization of its kernel `Expr` type—every constructor, universe level and binder-info distinction preserved, declaration metadata stripped, metavariables and free variables rejected—and `scripts/check_repo.py` demands exact bidirectional equality against the types the kernel reports, so a change to any coefficient, sign or binder that leaves the file digest intact still fails, while an alpha-renaming of binders does not. [`catalog/semantic_metadata.yaml`](../catalog/semantic_metadata.yaml) records, for each entry, the `derivation_depth` of its proof (under the four-tier `L0`–`L3` rubric defined in its header) and the `caveats` under which its audited statement is faithful. An automated proof-repair pass may change proof bodies only. Changing a registered statement is permitted, but it must update the type lock in the same commit and be reviewed as a statement change, not as a proof change.
5. **Explicit assumptions.** Empirical and regime content belongs in a typed structure passed as a hypothesis, never inside a definition and never as an unstated premise.
6. **Semantic fidelity.** The statement must say what the chemistry says. This is the requirement no kernel can check.

## Semantic audit is mandatory and separate

Type-checking proves a proof inhabits a type. It cannot establish that the type is the intended model: a vacuous definition, an unsatisfiable hypothesis set, or a sign error all type-check perfectly.

Every statement, every `ModelAssumptions` structure and every correspondence with the source literature must therefore pass independent semantic review before an entry reaches `statement_audited`, and before any entry is described as proved. The review is performed by someone who did not produce the statement.

For `statement_audited` entries the catalog records the review in `semantic_audit_record`, and `scripts/check_repo.py` requires that field. For `proved` entries the review is recorded in the public registry [`docs/SEMANTIC_AUDIT.md`](SEMANTIC_AUDIT.md) and its Chinese overview [`docs/zh-CN/SEMANTIC_AUDIT.md`](zh-CN/SEMANTIC_AUDIT.md). The registry is anchored at the compaction baseline `SA-BASELINE-COMPACT-v1` (commit `588c7f89163edf6151b4032ed2d89b0ca8a24887`), which carries one baseline record per active proved entry and cross-checks every carried field against the archived pre-compaction ledger; the full historical ledger remains permanently archived at that commit. Records appended after the baseline are append-only, versioned, and must carry explicit author provenance, two independent verdicts reproduced verbatim from distinct non-author model families, the joint verdict taken as the stricter of the two, `caveats` consistent with that verdict, the audited declaration snapshot, and watched files. `scripts/audit.py`, invoked through `scripts/check_repo.py`, machine-checks that ledger on every CI run—the baseline anchor and carried records are verified against the archived ledger, each record's declaration set agrees with `formalization.yaml` at the current commit, watched files cover local and upstream transitive Lean dependencies, and a record whose watched files or declarations have drifted is rejected as stale. Dependency upgrades are recorded as forward `SA-MIGRATION-DEPS-v{n}` blocks that bind the toolchain, manifest, catalog pin, statement fingerprints, and changed watched upstream files, and require a fresh post-migration audit for any changed local module.

For AI-assisted work this has a direct consequence: **a model that generated a proof is not an auditor of that proof's statement.** Generation and audit must be separated, and the audit must not be waived because the proof compiled or because the result looks plausible.

## Claims about external work

The [upstream policy](../roadmap/ROADMAP.md#upstream-evaluation-and-independent-reproduction-policy) is authoritative: it states the conditions under which an external Lean library, proof or preprint may be described as verified by FormalChem, or used to promote an entry to `proved`. Until those conditions are met, such work may be cited as reported upstream, with no implication of verification.

Never state or imply that an unverified external result has been reproduced here. Never present a planned or configured check as a performed one.

## Agent operating contract

An agent working in this repository must:

1. **Read before writing.** `formalization.yaml` is authoritative; prose documents are views of it. Do not infer counts, statuses or domain membership from prose.
2. **Keep the indexes machine-shaped.** `STATEMENTS.md` and `PROOFS.md` hold exactly one Markdown table with a fixed header. Do not add a second table, do not place a line containing `|` outside a code fence, and do not hand-edit the theorem list—regenerate the row from `verified_declarations` and let the checker confirm it.
3. **Verify with the real checkers.** `bash scripts/build_all.sh` and `python3 -B scripts/check_repo.py` with axioms enabled, plus `scripts/verify_axioms.sh` for the specific declarations touched. `--skip-axioms` is for iteration only.
4. **Respect layer direction.** Core `FormalChem` modules must not import `Papers`, `Conjectures` or `ComparatorChallenges`.
5. **Leave the tree clean of private data.** No absolute personal paths, credentials, tokens, internal governance files, internal thread identifiers or personal names. CI scans every tracked file with fixed patterns—key blocks, token formats, personal absolute paths, internal thread identifiers and a small set of private filenames. Prose such as a person's name is not matched by those patterns, so it remains a review responsibility rather than a machine guarantee.
6. **Report outcomes faithfully.** If a check was not run, say so. If a result is `statement_audited` rather than `proved`, say that. Do not describe a partial or planned state as complete.
7. **Do not upgrade a status you cannot justify.** A status is a claim other people will cite.

An agent must not:

- introduce an axiom, `sorry`, `admit`, `unsafe`, `implemented_by`, `native_decide`, `import all`, `@[csimp]` or `@[extern]` to make a build pass;
- weaken a hypothesis, narrow a conclusion, or change a definition to fit a proof it already has—unless the change is itself re-audited and disclosed;
- add a global automation attribute to an axiom;
- adopt an external library without the upstream policy having been satisfied;
- describe an external project as verified, or a preprint as peer-reviewed.

## Attribution and licensing

Contributions are accepted under Apache-2.0. This core library vendors no third-party code; the vendored persistence base that some companion papers use retains its upstream license and attribution (pinned commit SHAs and a file-by-file source map) in the companion repository `FormalChem/FormalChem-Research`. AI assistance does not change authorship or licensing requirements.

## Review record

The checker requires a nonempty `semantic_audit_record` for each `statement_audited` entry. Records for `proved` entries are appended only to [`docs/SEMANTIC_AUDIT.md`](SEMANTIC_AUDIT.md); the Chinese overview [`docs/zh-CN/SEMANTIC_AUDIT.md`](zh-CN/SEMANTIC_AUDIT.md) carries no YAML records and its coverage summary is refreshed by `scripts/docs_build.py`. Each record states the audit's scope and outcome, names the models of both independent reviews together with the anchored commit (or documented byte-identical pre-cherry-pick review commit per rule 4 of `docs/SEMANTIC_AUDIT.md`), and carries the joint verdict; a re-audit appends a new version and leaves the previous one intact. `scripts/check_repo.py` verifies the ledger's history, the per-record declaration sets and the absence of stale `current` records on every run.
