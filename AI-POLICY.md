# AI-Assisted Formalization and Verification Policy

> 中文版： [`AI-POLICY.zh-CN.md`](AI-POLICY.zh-CN.md)。英文页为准；两页在同一次提交内维护。

FormalChem is designed for AI-assisted work and holds it to the same standard as human work. This document states what any contributor—human or model—must satisfy, and is written to be executed rather than interpreted.

## Permitted axioms

Only `propext`, `Classical.choice` and `Quot.sound`. Any other axiom must be registered in [`ChemPaperLib/Megatheorems/`](ChemPaperLib/Megatheorems/README.md) with a reference, a justification, a discharge status and a review record. Novel lemmas of a target paper may never be axiomatized, and no physical approximation may be encoded as an axiom. The registry is currently empty.

## Required properties of a claimed result

1. **Zero `sorry`.** Any entry listed in [`PROOFS.md`](PROOFS.md) or marked `status: proved` in [`formalization.yaml`](formalization.yaml) must compile with no `sorry` and no `admit`. The source scan and the kernel audit both check this, independently.
2. **Axiom dependencies inside the declared profile.** For a `proved` entry, the transitive axiom dependencies must lie within the allowed set of its `axioms` profile—`standard_only` permits only `propext`, `Classical.choice` and `Quot.sound`, `megatheorems` additionally permits active registry entries. `sorryAx`, `Lean.ofReduceBool` and `Lean.trustCompiler` are rejected under every profile.
3. **Own definition.** Every declaration in `verified_declarations` must exist as a `theorem` and be defined in the module the registry names. That module must live inside the entry's `proof_path` when one is supplied, and inside its `path` otherwise. Naming an upstream theorem is not a contribution.
4. **Statement immutability.** `scripts/statement_hashes.json` pins files matching the four non-recursive patterns in `STATEMENT_GLOBS`—`Conjectures/*.lean`, `Conjectures/*/Statement.lean`, `ComparatorChallenges/*.lean`, `Papers/*/Statement.lean`—and `scripts/check_repo.py` checks each digest. A suite without a top-level `Statement.lean`, such as `Conjectures/Mohar/`, is outside the lock. An automated proof-repair pass may change proof bodies only. Changing a locked statement is permitted, but it must update the lock in the same commit and be reviewed as a statement change, not as a proof change.
5. **Explicit assumptions.** Empirical and regime content belongs in a typed structure passed as a hypothesis, never inside a definition and never as an unstated premise.
6. **Semantic fidelity.** The statement must say what the chemistry says. This is the requirement no kernel can check.

## Semantic audit is mandatory and separate

Type-checking proves a proof inhabits a type. It cannot establish that the type is the intended model: a vacuous definition, an unsatisfiable hypothesis set, or a sign error all type-check perfectly.

Every statement, every `ModelAssumptions` structure and every correspondence with the source literature must therefore pass independent semantic review before an entry reaches `statement_audited`, and before any entry is described as proved. The review is performed by someone who did not produce the statement.

The catalog records such a review in `semantic_audit_record`, and `scripts/check_repo.py` requires that field for `statement_audited` entries. For `proved` entries, the catalog does not require that field; published dual-model independent semantic audit records for Tier-0 `proved` entries live in [`docs/SEMANTIC_AUDIT.md`](docs/SEMANTIC_AUDIT.md) (currently 20 of 39 Tier-0 entries passing, 1 flagged `needs_revision`), while all remaining unaudited `proved` entries remain pending (**待核定**). All eight `statement_audited` entries (seven comparator challenges and `CONJ-SquareLatticeSAW`) do carry `semantic_audit_record`.

For AI-assisted work this has a direct consequence: **a model that generated a proof is not an auditor of that proof's statement.** Generation and audit must be separated, and the audit must not be waived because the proof compiled or because the result looks plausible.

## Claims about external work

The [upstream policy](ROADMAP.md#upstream-evaluation-and-independent-reproduction-policy) is authoritative: it states the conditions under which an external Lean library, proof or preprint may be described as verified by FormalChem, or used to promote an entry to `proved`. Until those conditions are met, such work may be cited as reported upstream, with no implication of verification.

Never state or imply that an unverified external result has been reproduced here. Never present a planned or configured check as a performed one.

## Agent operating contract

An agent working in this repository must:

1. **Read before writing.** `formalization.yaml` is authoritative; prose documents are views of it. Do not infer counts, statuses or domain membership from prose.
2. **Keep the indexes machine-shaped.** `STATEMENTS.md` and `PROOFS.md` hold exactly one Markdown table with a fixed header. Do not add a second table, do not place a line containing `|` outside a code fence, and do not hand-edit the theorem list—regenerate the row from `verified_declarations` and let the checker confirm it.
3. **Verify with the real checkers.** `bash scripts/build_all.sh` and `python3 -B scripts/check_repo.py` with axioms enabled, plus `scripts/verify_axioms.sh` for the specific declarations touched. `--skip-axioms` is for iteration only.
4. **Respect layer direction.** Core `ChemPaperLib` modules must not import `Papers`, `Conjectures` or `ComparatorChallenges`.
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

Contributions are accepted under Apache-2.0. Vendored code retains its upstream license and attribution, with pinned commit SHAs and a file-by-file source map, as in [`vendor/openai-math-persistence/ATTRIBUTION.md`](vendor/openai-math-persistence/ATTRIBUTION.md). AI assistance does not change authorship or licensing requirements.

## Review record

The checker requires a nonempty `semantic_audit_record` for each `statement_audited` entry. The eight current records describe the review's scope and outcome and identify it as independent and cross-model; reviewer identity and date are 待核定 rather than recorded. For `proved` entries, the catalog does not require `semantic_audit_record`; published dual-model independent semantic audit records for Tier-0 `proved` entries live in [`docs/SEMANTIC_AUDIT.md`](docs/SEMANTIC_AUDIT.md) (currently 20 of 39 passing, 1 flagged `needs_revision`), while all remaining unaudited `proved` entries remain pending (**待核定**).
