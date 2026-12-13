# Contributing to FormalChem

> 中文版： [`CONTRIBUTING.zh-CN.md`](CONTRIBUTING.zh-CN.md)。英文页为准；两页在同一次提交内维护。

FormalChem welcomes contributions from chemists, Lean users and tooling authors. The bar is integrity, not credentials: a precise statement with honest assumptions is a contribution even before its proof exists.

Before you start: [`docs/GETTING_STARTED_TASKS.md`](docs/GETTING_STARTED_TASKS.md) for concrete, ready-to-claim tasks across six tracks (from zero-Lean semantic audits to Mathlib upstreaming and build optimization), [`AI-POLICY.md`](AI-POLICY.md) for the integrity rules, [`docs/architecture.md`](docs/architecture.md) for where things go, and [`docs/verification.md`](docs/verification.md) for the commands.

## What you can contribute

| Kind | Location | What is required |
|---|---|---|
| Core library module | `ChemPaperLib/<Domain>/` | Reusable definitions and theorems, zero `sorry`, `standard_only` axioms, explicit `ModelAssumptions` |
| Paper formalization | `Papers/<PaperSlug>/` | Zero-`sorry` proof of one publication **or of one standard model**, a statement file, and a README mapping source theorems—or the model's defining assumptions—to Lean declarations |
| Conjecture statement | `Conjectures/` | Compiles, semantically audited, with explicit hypotheses; may remain open |
| Comparator challenge | `ComparatorChallenges/` | Minimal-import, self-contained statement that an outsider can re-prove without `ChemPaperLib` |
| Semantic audit | review | Independent check that a statement says what the chemistry says—no Lean work needed |
| Documentation | `docs/`, root Markdown | Accurate, sourced, and consistent with `formalization.yaml` |
| Tooling | `scripts/`, `.github/` | Reproducible checks that fail closed; discuss before writing |

A result that exists only in a paper's directory but is needed elsewhere belongs in the core library instead. The core may not import `Papers`, `Conjectures` or `ComparatorChallenges`, and CI enforces that direction.

## Two participation paths: foundation and problem

FormalChem keeps two kinds of work apart, because conflating them misleads readers about what is actually unknown.

| | **Foundation** | **Problem** |
|---|---|---|
| What it is | A theorem that is already known, but not yet formalized here | A question that is genuinely open in the literature |
| Where it lives | [`catalog/domains/<Domain>.yaml`](catalog/README.md) until the proved module is registered; `ChemPaperLib/<Domain>/`, or `ComparatorChallenges/` for a classical theorem stated in minimal form | `Conjectures/` |
| Catalog `kind` | `core_library` or `comparator` | `conjecture` |
| Typical `status` | `planned` (module to build) or `statement_audited` (statement fixed, proof outstanding) | `statement_audited` |
| What finishing means | A zero-`sorry` proof appears, or an outsider re-proves the comparator statement | The conjecture is proved or disproved, and the entry becomes `proved` |

Two boundaries follow from this, and both are enforced by review rather than by tooling:

- **A known theorem is not a conjecture.** Send results with a published proof to the foundation path. `kind: conjecture` identifies the conjecture track; `status` describes the registered formalization, so a conjecture-track entry may itself be `proved`.
- **An open problem is not a "theorem to be formalized".** If no proof exists, do not describe it as awaiting formalization, and never axiomatize it to make a build pass.

The registry in [`formalization.yaml`](formalization.yaml) records which proved entries exist and in what status, and it is the only source of those counts; this page states none, because a forecast here would drift. Foundation work that is not yet in the registry is tracked separately in the [foundation catalog](catalog/README.md), whose Version 1 scope is now closed (**455** of the original **458** modules graduated into `ChemPaperLib/`, **3** marked out of scope, **0** active targets remaining across the 20 catalog domains). When new catalog targets are added, each specifies a target path, prerequisites, three target statements, one primary reference and the assumptions under which the statements hold.

To claim one, pick an entry, open or comment on an issue so the claim is visible, check that every named `ChemPaperLib.*` prerequisite is already proved, and read the `scope_notes` before starting: they state the physical regime, and they are part of the contract rather than commentary. Registration rules are in the catalog's [claim and graduate section](catalog/README.md#how-to-claim-and-graduate-a-foundation-module); the graduation step deletes the catalog entry in the same pull request that registers the proved module, so no module is ever listed in both places.

## Workflow

1. **Open an issue or discussion** describing the target and its domain. For a new core module, state the `ModelAssumptions` boundary here—before proof work. Agreeing a statement first avoids a proof that has to be re-targeted.
2. **Draft the statement.** Definitions first, then the theorem signatures, then the assumption structure. Keep `autoImplicit = false` in mind: every identifier must be bound explicitly.
3. **Write the proof.** Zero `sorry`, no `axiom` outside `ChemPaperLib/Megatheorems/`, `standard_only` axioms. Prefer Mathlib lemmas to local re-derivations.
4. **Register the entry** in [`formalization.yaml`](formalization.yaml) with the declarations that actually back it, and update the matching index: [`PROOFS.md`](PROOFS.md) for a `proved` entry, [`STATEMENTS.md`](STATEMENTS.md) for paper, conjecture and comparator targets.
5. **Run the checks locally.**
   ```bash
   bash scripts/build_all.sh
   python3 -B scripts/check_repo.py
   ```
6. **Open a pull request** with the checklist below completed.

## Statements versus proofs

FormalChem keeps these separable on purpose, because they fail differently. A type-checked proof can inhabit the wrong statement, and a well-stated theorem can be unproved for years. Use the lifecycle to say which situation you are in:

- `planned` — scoped, not drafted.
- `in_progress` — drafting or review underway.
- `statement_audited` — compiles and passed independent semantic review. Register `audited_declarations` and a `semantic_audit_record`.
- `proved` — zero-`sorry` proof, kernel-audited, listed in `PROOFS.md`.

Never mark partial work `proved`. A wrong status is worse than no entry, because readers cite it.

## Conventions

**Assumptions are data.** Encode empirical content in a structure—`ModelAssumptions`, or a domain-specific equivalent—with fields for the regime restrictions and their proof obligations. A physical approximation baked into a definition is invisible to a reader and unauditable.

**Document the assumptions twice.** Once in the structure, once in a `## ModelAssumptions` docstring section stating the same restrictions in words. For any new premise-bearing structure, cover five points in `## ModelAssumptions`: (1) the premise structure name and field summary, (2) the physical idealizations encoded, (3) the validity regime and dimensionless window where applicable, (4) what fails when each key premise is violated, and (5) which algebraic or structural statements in the module remain valid outside that regime. Pair every new premise structure with a same-file public zero-binder satisfiability witness (for example `theorem modelAssumptions_nonempty : Nonempty ModelAssumptions`).

**Reuse shared premises and units bridges.** Do not redeclare positive temperature or defining physical constants (`T`, `R`, `kB`, `F`, `h`) when `ChemPaperLib/Foundations/Premises.lean` already provides them; extend `PositiveTemperature`, `GasConstant`, `BoltzmannConstant`, `FaradayConstant`, `PlanckConstant`, or `ThermalState` instead. When connecting symbolic premise records to exact 2019 SI dimensioned constants in `Foundations/Units.lean`, reuse `ChemPaperLib/Foundations/UnitsBridge.lean`.

**Keep Mathlib imports targeted.** Never write bare `import Mathlib` in `ChemPaperLib/` (all 521 submodules and 21 domain entries maintain zero bare `import Mathlib` statements); import only the specific `Mathlib.*` modules required by the file.

**Maintain domain aggregate entries one way.** When adding a new submodule under `ChemPaperLib/<Domain>/`, add its import to both the domain aggregate entry `ChemPaperLib/<Domain>.lean` and the root `ChemPaperLib.lean`. Never import a domain aggregate entry (`ChemPaperLib.<Domain>`) from inside `ChemPaperLib/` submodules or from `ChemPaperLib.lean`—domain entries exist strictly for downstream consumers.

**Name for reading.** `gibbs_phase_rule_add`, not `thm_3_2_b`. Entry IDs follow the milestone prefix: `CORE-` for foundations, `M1-`, `M2-`, `M3-` for milestones.

**Keep indexes machine-shaped.** `STATEMENTS.md` and `PROOFS.md` hold exactly one Markdown table each, with the prescribed header. No second table, no stray line containing `|` outside a code fence, no reformatting of the theorem list by hand—the checker compares it against the catalog exactly.

**Where an entry is indexed.** `PROOFS.md` carries every entry whose status is `proved`. `STATEMENTS.md` carries every `paper`, `conjecture` and `comparator` entry, plus any entry at `statement_audited` regardless of kind.

**Prefer reuse to duplication.** If a quantity already exists in `Foundations` or `Thermodynamics`, import it. Duplicated definitions are where chemistry silently diverges.

## Paper alignment notes

Every `Papers/<PaperSlug>/` directory must contain a `README.md` with:

- the source, stated as one of two kinds: a publication with a full citation, or a standard model whose defining assumptions are given and located in the code;
- a table mapping each source theorem—or, for a model suite, each named result—to its Lean declaration;
- the assumptions the formalization adds or interprets;
- the exact verification commands for that suite;
- any part of the source that is **not** formalized, stated plainly.

The last item matters most. A suite that quietly covers three of its five theorems should say so, and a model suite that formalizes one regime of a named model should say which regimes it leaves out.

## Pull request checklist

- [ ] `bash scripts/build_all.sh` passes with no warnings or errors.
- [ ] `python3 -B scripts/check_repo.py` passes with axioms enabled (no `--skip-axioms`).
- [ ] Zero `sorry`, zero `admit`, no unauthorized axiom, no `unsafe`, `implemented_by`, `native_decide`, `import all`, `@[csimp]` or `@[extern]`.
- [ ] `formalization.yaml` updated, with `verified_declarations` naming declarations that live in the entry's own `path`—or in its `proof_path` when the statement and proof are separate files.
- [ ] `PROOFS.md` or `STATEMENTS.md` updated by regenerating the row from the catalog, not by hand-editing the theorem list.
- [ ] `ModelAssumptions` explicit, inherits from `Foundations/Premises.lean` where applicable, carries a same-file public zero-binder satisfiability witness, and is documented with the five-point `## ModelAssumptions` docstring section.
- [ ] Targeted `import Mathlib.*` imports only (no bare `import Mathlib` in `ChemPaperLib/`), and any new library submodule is added to both `ChemPaperLib/<Domain>.lean` and `ChemPaperLib.lean` without importing any domain aggregate entry internally.
- [ ] New statements received independent semantic review; the record is registered.
- [ ] If a hash-locked statement changed, `scripts/statement_hashes.json` is updated in the same commit and the change is described as a statement change.
- [ ] No private paths, credentials, internal references or personal data anywhere in the tree.
- [ ] No external Lean library introduced without passing the upstream evaluation and independent reproduction policy in [`ROADMAP.md`](ROADMAP.md).

## If you are an AI agent

Follow [`AI-POLICY.md`](AI-POLICY.md) exactly: it is written to be executed, not interpreted. Two points are most often got wrong. First, generating a proof is not an audit—the statement still needs independent semantic review. Second, never edit the theorem names in `PROOFS.md` to match a claim; edit the catalog and let the index follow.
