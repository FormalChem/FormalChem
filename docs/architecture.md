# Architecture

> 中文版： [`zh-CN/architecture.md`](zh-CN/architecture.md)。英文页为准；两页在同一次提交内维护。

## Layers

FormalChem separates reusable chemistry from per-paper work. The import direction is one-way and enforced.

```text
Mathlib v4.36.0  (pinned, external)
      │
Chemlib/  (FormalChem/chemlib@v0.5.0)   Strictly audited stable upstream core library
      │
FormalChem/                       Domain-oriented core library (this repository, FormalChem.*)
      │   ├── <Domain>/            Verified modules, one directory per scientific domain
      │   ├── Meta/                Typed domain, entry kind, status, axiom profile
      │   └── Megatheorems/        Registered upstream axioms (registry, empty by default)
      │
      └──▶ FormalChem/FormalChem-Research   (downstream companion repository)
           ├── Papers/<PaperSlug>/      Formalizations of one paper or one standard model
           ├── Conjectures/             Conjecture-track suites, companion LaTeX papers & DERIVATION.md guides
           ├── ComparatorChallenges/    Minimal-import statement targets for external re-proving
           └── vendor/openai-math-persistence/   Vendored `GACPersistence`, compiled on its own
```

**The core library is self-contained.** The accompanying papers, conjectures, comparator challenges and the vendored `vendor/openai-math-persistence/` package (compiled as `GACPersistence`) all live in the downstream companion repository `FormalChem/FormalChem-Research`; they depend on this core library, never the reverse. `scripts/check_repo.py` rejects any `import` of `Papers`, `Conjectures` or `ComparatorChallenges` from the core library, so a result a paper needs belongs in the core library and a paper may not become load-bearing for it.

**Layer guarantees.**

| Layer | Guarantee |
|---|---|
| `Chemlib/` (`FormalChem/chemlib@v0.5.0`) | The stable upstream core, split out in v0.5 and consumed as a pinned dependency; reusable definitions and theorems with no `sorry` and `standard_only` axioms |
| `FormalChem/` | Reusable definitions and theorems, zero `sorry`, `standard_only` axioms, no import of the companion research tracks |
| `Chemlib/Megatheorems/` | The only place an `axiom` may appear, registered and audited; the registry lives in the upstream core |
| `FormalChem-Research` (companion repo) | Accompanying papers, conjecture-track suites, comparator challenges and the vendored persistence base, each with its own statement files, alignment notes and audit records |

## The catalog

[`formalization.yaml`](../formalization.yaml) is the authoritative machine-readable description of the repository. `scripts/check_repo.py` validates it and cross-checks it against `STATEMENTS.md` and `PROOFS.md`; those two Markdown files are views, not sources.

An entry records `id`, `title`, `domain`, `kind`, `path`, `status` and `axioms`, plus the declarations that back its status:

```yaml
- id: M2-ReactionBalancing
  title: "Single-reaction balancing and network steady-state flux criteria"
  domain: Foundations
  kind: core_library
  path: FormalChem/Foundations/ReactionBalancing.lean
  status: proved
  axioms: standard_only
  verified_declarations:
    - module: FormalChem.Foundations.ReactionBalancing
      declarations: [...]
```

Every declaration named in `verified_declarations` must resolve to a `.lean` file inside the entry's own `path`—or inside its `proof_path`, when a statement and its proof live in different files, as they do for the two GAC adapter entries. `scripts/check_repo.py` then re-checks the whole tree in the Lean kernel in one batched pass: it imports all 385 core modules, walks every public constant they own for an allowed axiom footprint, and binds each of the 245 premise structures to a same-file public witness of the right type. `scripts/verify_axioms.sh` remains the single-module command-line interface for one declaration group. Naming an upstream theorem from another module is rejected, which prevents an entry from claiming credit for code it does not own.

### Taxonomies

| Field | Values |
|---|---|
| `domain` | the registered domains: the scientific domains plus the `Composition` interface domain, `Megatheorems` and `Meta` |
| `kind` | `core_library`, `paper`, `conjecture`, `comparator` |
| `status` | `planned`, `in_progress`, `statement_audited`, `proved` |
| `axioms` | `standard_only`, `megatheorems`, `pending_proof` |

The domain list is duplicated as a fixed list in `scripts/check_repo.py` and as a Lean enum in [`Chemlib/Meta/Status.lean`](https://github.com/FormalChem/chemlib/blob/v0.5.0/Chemlib/Meta/Status.lean). Both must agree with the catalog, so a domain cannot exist in prose alone.

`Statement / Target` rows in [`STATEMENTS.md`](STATEMENTS.md) cover the `paper`, `conjecture` and `comparator` kinds, plus any entry at `statement_audited` regardless of kind. [`PROOFS.md`](PROOFS.md) covers every `proved` entry. Both files hold exactly one table with a fixed header, because the checker parses them structurally.

## The foundation catalog

[`catalog/`](../catalog/README.md) is a second store, separate from the registry and separate on purpose. It enumerates classical chemistry modules **proposed for formalization at the listed target paths**: originally 458 Version 1 entries across 20 domains. **455 of those modules have graduated** and the remaining three are marked out of scope, so the catalog carries **no active targets**; each original entry recorded a target path, Lean prerequisites, three target statements, one primary reference and scope notes naming the regime in which the statements hold. Historically the graduated modules entered a single `ChemPaperLib/` tree; v0.5 split that tree into the upstream `Chemlib/` and this repository's `FormalChem/`, and the catalog's historical paths are preserved as written at graduation. One file per domain, so two contributors claiming modules in different domains never edit the same file. The format is [`catalog/schema.yaml`](../catalog/schema.yaml), and the 20 catalog domains are the 19 scientific domains plus `Composition`, a Layer 1 interface domain whose library directory exists (`Chemlib/Composition/`).

```yaml
- id: CAT-THERMO-001
  title: "..."
  target_path: ChemPaperLib/Thermodynamics/FirstLawCycle.lean   # historical path as recorded at graduation
  difficulty: Starter            # Starter | Intermediate | Hard
  prerequisites: ["Mathlib", "ChemPaperLib.Thermodynamics.Other"]
  primary_reference: "..."
  key_theorems: ["...", "...", "..."]   # exactly three
  scope_notes: "..."
```

**What it is not.** The catalog makes no claim that anything is proved. The hygiene scan reads it like any other tracked file, but nothing validates it against its own schema automatically, it takes no part in the index synchronization, and it is outside the kernel-verified record; reviewers hold it to [`catalog/schema.yaml`](../catalog/schema.yaml). Nothing in it may duplicate a `formalization.yaml` entry: a module graduates by being proved, registered and **deleted from the catalog file** in the same pull request, so the two stores never list the same module.

**Why the split.** `formalization.yaml` stays small and machine-checkable, while the roadmap can grow to thousands of entries without turning into a registry of unverifiable intentions. The tier targets that the catalog serves—600–800 modules for the textbook core, 1,500–2,500 for research-level foundations—are in [`ROADMAP.md`](../roadmap/ROADMAP.md), with the two different theorem counts kept explicit there.

**`Composition` was a special case until Wave 3.** The first `Composition` module (`StoichiometricMonoid`) also added `Composition` to the `DOMAINS` list in `scripts/check_repo.py`, to the `domains:` list in `formalization.yaml`, and created the `Composition` library directory. Those steps are in place, so further `Composition` modules follow the standard graduation path. The catalog's [graduation section](../catalog/README.md#graduating-a-composition-module) holds the authoritative wording.

## Verification chain

```text
lean-toolchain            → pins Lean 4.36.0
lakefile.toml             → pins Mathlib v4.36.0, autoImplicit = false
scripts/build_all.sh      → lake build of every library target
scripts/check_repo.py     → hygiene, catalog, source scan, index sync
scripts/verify_axioms.sh  → Lean kernel axiom audit of named declarations
.github/workflows/ci.yml  → runs all of the above on pushes to main and PRs targeting main
```

`check_repo.py` and `verify_axioms.sh` fail closed on what they examine: an unparsable registry, an unknown status or an unresolvable module is an error, never a skip. The checker validates registry metadata for every entry, but requires source files and audits the listed declarations only for `proved` and `statement_audited` entries; a `planned` or `in_progress` entry is registered without them. See [`verification.md`](verification.md) for what each guard rejects.

## Assumption discipline

Physical content is encoded as data, not as prose. Modules that rely on an approximation declare a structure or a parameter record—`ModelAssumptions` in several domains, `MMParams`, `VHTRates`, `FrumkinAdsorptionNetwork`, `MassAssumptions`, and so on—whose fields carry the regime restrictions and their proof obligations. Theorems then quantify over that structure, so a result is never silently conditioned on an unstated physical premise.

Almost every proved `core_library` module in `FormalChem/` carries a Lean module docstring (`/-!`), and most explicitly reference or document `ModelAssumptions`; in the remaining files the assumptions are those visible in theorem signatures and parameter records. The domain catalogue in [`domains/README.md`](domains/README.md) collects them per domain. This is the layer where chemistry can be wrong while Lean is right: a type-correct theorem about the wrong model is still wrong chemistry. Prose statements, assumption structures and the source literature are therefore required to pass review independent of the kernel check; the public record of those reviews for the `proved` entries is [`SEMANTIC_AUDIT.md`](SEMANTIC_AUDIT.md), which tracks every core `proved` entry entry by entry—see also [`AI-POLICY.md`](AI-POLICY.md).

## Axiom control

Permitted axioms are exactly `propext`, `Classical.choice` and `Quot.sound`. Anything else must be registered in [`Chemlib/Megatheorems/registry.yaml`](https://github.com/FormalChem/chemlib/blob/v0.5.0/Chemlib/Megatheorems/registry.yaml) with a reference, a justification, a discharge status and a review record; the admission rules are in [its README](https://github.com/FormalChem/chemlib/blob/v0.5.0/Chemlib/Megatheorems/README.md). Two guards apply:

- `scripts/verify_axioms.sh` computes the transitive axiom set of each named theorem in the Lean environment and rejects `sorryAx`, `Lean.ofReduceBool` and `Lean.trustCompiler` under every profile.
- `scripts/check_repo.py` rejects global automation attributes (`simp`, `grind`, `aesop`, `instance`, `default_instance`) on axioms in the megatheorem namespace. The scan is directory- and name-based and does not resolve aliases, so it narrows the risk of implicit use of a registered axiom rather than eliminating it; review still matters.

The registry is currently empty, so every theorem the catalog registers depends only on the three standard axioms. The kernel audit covers the declarations named in the catalog, not every lemma in the tree.
