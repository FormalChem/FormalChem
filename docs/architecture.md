# Architecture

> 中文版： [`zh-CN/architecture.md`](zh-CN/architecture.md)。英文页为准；两页在同一次提交内维护。

## Layers

FormalChem separates reusable chemistry from per-paper work. The import direction is one-way and enforced.

```text
Mathlib v4.36.0  (pinned, external)
      │
      ├── GACPersistence          vendor/openai-math-persistence/  (vendored, independently compiled)
      │
ChemPaperLib/                     Domain-oriented core library (521 submodules)
      │   ├── <Domain>.lean        21 domain aggregate entry modules (downstream entry points only)
      │   ├── <Domain>/            Verified modules, one directory per scientific domain
      │   ├── Meta/                Typed domain, entry kind, status, axiom profile
      │   └── Megatheorems/        Registered upstream axioms (registry, empty by default)
      │
      ├── Papers/<PaperSlug>/      Formalizations of one paper or one standard model
      ├── Conjectures/             Conjecture-track suites, companion LaTeX papers & DERIVATION.md guides
      │                            (review required before statement_audited; proved records 待核定)
      └── ComparatorChallenges/    Minimal-import statement targets for external re-proving
```

**Core must not depend on the leaves.** `scripts/check_repo.py` rejects any `import` of `Papers`, `Conjectures` or `ComparatorChallenges` from `ChemPaperLib/` or `ChemPaperLib.lean`. A result that a paper needs belongs in the core library; a paper may not become load-bearing for the library.

**Layer guarantees.**

| Layer | Guarantee |
|---|---|
| `ChemPaperLib/` | Reusable definitions and theorems, zero `sorry`, `standard_only` axioms, no import of the paper/conjecture/comparator layers |
| `Papers/<Slug>/` | Zero-`sorry` formalization of one paper or one standard model, with a statement file and alignment notes mapping the source theorems or model assumptions |
| `Conjectures/` | Statements and suites that compile and may stay open or be proved/disproved; independent semantic review is required before `statement_audited`, and the public record of reviews for proved entries is 待核定 while audited entries carry `semantic_audit_record` |
| `ComparatorChallenges/` | Self-contained statement with minimal imports, intended to be re-proved independently |
| `ChemPaperLib/Megatheorems/` | The only place an `axiom` may appear, registered and audited |
| `vendor/` | Third-party code at a pinned commit SHA, compiled and scanned but not re-derived here |

## Domain aggregate entries and import boundaries

Each of the **21** non-empty namespaces in `ChemPaperLib/`—the 19 scientific domains, `Composition`, and `Meta` (`Megatheorems` holds no Lean modules)—provides a top-level aggregate entry file `ChemPaperLib/<Domain>.lean` covering all **521** submodules. Every module under `ChemPaperLib/` that directly imports Mathlib uses targeted `import Mathlib.*` submodule imports (`0` bare `import Mathlib` statements).

**One-way import rule.** Domain aggregate entries exist strictly for downstream consumers (for example `import ChemPaperLib.Foundations` or `import ChemPaperLib.Kinetics`). Internal submodules under `ChemPaperLib/` and the root `ChemPaperLib.lean` never import any `ChemPaperLib/<Domain>.lean` entry, preventing circular fan-in across unrelated domains.

Measured transitive closures within `ChemPaperLib/` illustrate the build-footprint difference:

| Downstream import set | Transitive submodules | Lines (submodules) | Including domain entry files |
|---|---:|---:|---:|
| `Foundations` + `Kinetics` + `ChemicalEngineering` | 100 | 35,984 | 103 files / 36,097 lines |
| `+ Dynamics.Flow` + `Dynamics.ScalarFlows` | 100 | 35,984 | 103 files / 36,097 lines |
| `+ full Dynamics` | 112 | 47,946 | 116 files / 48,092 lines |

Adding `Dynamics.Flow` and `Dynamics.ScalarFlows` adds zero extra modules because both are already pulled transitively by kinetics and chemical engineering, whereas importing the full `Dynamics` domain pulls 12 additional modules, including `Dynamics/HopfBifurcation.lean` (3,404 lines).

**Shared foundations and cross-layer bridge modules.** Alongside the domain-specific core modules, `ChemPaperLib/` includes reusable infrastructure and cross-layer bridges:

- `ChemPaperLib/Foundations/Premises.lean`: six shared symbolic premise records (`PositiveTemperature`, `GasConstant`, `BoltzmannConstant`, `FaradayConstant`, `PlanckConstant`, and `ThermalState`), each paired with an unconditional `*_nonempty` witness.
- `ChemPaperLib/Foundations/UnitsBridge.lean`: bridges the exact 2019 SI dimensioned constants in `Foundations/Units.lean` to the symbolic records in `Foundations/Premises.lean` while preserving theorem signatures.
- `ChemPaperLib/Composition/` cross-layer bridges: `ControlReactionBridge.lean` (exothermic CSTR reaction balances and inward-pointing box certificates), `ExperimentalFalsification.lean` (monotone and antitone parameter-window deviation envelopes and falsification theorems for Arrhenius, Nernst, Langmuir, and Henry models), and `MicroMacroBridges.lean` (Arrhenius-to-Boltzmann Langmuir occupancy, Eyring-saddle detailed balance for reaction networks, and Flory–Huggins lattice free-energy bridges to osmotic pressure and infinite-dilution Henry constants).

## The catalog

[`formalization.yaml`](../formalization.yaml) is the authoritative machine-readable description of the repository. `scripts/check_repo.py` validates it and cross-checks it against `STATEMENTS.md` and `PROOFS.md`; those two Markdown files are views, not sources.

An entry records `id`, `title`, `domain`, `kind`, `path`, `status` and `axioms`, plus the declarations that back its status:

```yaml
- id: M2-GibbsPhaseRule
  title: "Reacting Gibbs phase rule and coexistence manifolds"
  domain: Thermodynamics
  kind: core_library
  path: ChemPaperLib/Thermodynamics/GibbsPhaseRule.lean
  status: proved
  axioms: standard_only
  verified_declarations:
    - module: ChemPaperLib.Thermodynamics.GibbsPhaseRule
      declarations: [...]
```

Every declaration named in `verified_declarations` must resolve to a `.lean` file inside the entry's own `path`—or inside its `proof_path`, when a statement and its proof live in different files, as they do for the two GAC adapter entries—and every such declaration is re-checked in the Lean kernel by `scripts/verify_axioms.sh`. Naming an upstream theorem from another module is rejected, which prevents an entry from claiming credit for code it does not own.

### Taxonomies

| Field | Values |
|---|---|
| `domain` | the 22 registered domains: 19 scientific plus the `Composition` interface domain, `Megatheorems` and `Meta` |
| `kind` | `core_library`, `paper`, `conjecture`, `comparator` |
| `status` | `planned`, `in_progress`, `statement_audited`, `proved` |
| `axioms` | `standard_only`, `megatheorems`, `pending_proof` |

The domain list is duplicated as a fixed list in `scripts/check_repo.py` and as a Lean enum in [`ChemPaperLib/Meta/Status.lean`](../ChemPaperLib/Meta/Status.lean). Both must agree with the catalog, so a domain cannot exist in prose alone.

`Statement / Target` rows in [`STATEMENTS.md`](../STATEMENTS.md) cover the `paper`, `conjecture` and `comparator` kinds, plus any entry at `statement_audited` regardless of kind. [`PROOFS.md`](../PROOFS.md) covers every `proved` entry. Both files hold exactly one table with a fixed header, because the checker parses them structurally.

## The foundation catalog

[`catalog/`](../catalog/README.md) is a second store, separate from the registry and separate on purpose. It enumerated classical chemistry modules **proposed for formalization at the listed target paths**: originally 458 Version 1 entries across 20 domains, of which **455 have graduated** into `ChemPaperLib/` and **3** are marked out of scope, leaving **0 active remaining entries** (**0** `key_theorems`). Each catalog entry specifies a target path, Lean prerequisites, three target statements, one primary reference and scope notes naming the regime in which the statements hold. One file per domain, so two contributors claiming modules in different domains never edit the same file. The format is [`catalog/schema.yaml`](../catalog/schema.yaml), and the 20 catalog domains are the 19 scientific domains plus `Composition`, a Layer 1 interface domain whose library directory exists (`ChemPaperLib/Composition/`).

```yaml
- id: CAT-THERMO-001
  title: "..."
  target_path: ChemPaperLib/Thermodynamics/FirstLawCycle.lean
  difficulty: Starter            # Starter | Intermediate | Hard
  prerequisites: ["Mathlib", "ChemPaperLib.Thermodynamics.Other"]
  primary_reference: "..."
  key_theorems: ["...", "...", "..."]   # exactly three
  scope_notes: "..."
```

**What it is not.** The catalog makes no claim that anything is proved. The hygiene scan reads it like any other tracked file, but nothing validates it against its own schema automatically, it takes no part in the index synchronization, and it is outside the kernel-verified record; reviewers hold it to [`catalog/schema.yaml`](../catalog/schema.yaml). Nothing in it may duplicate a `formalization.yaml` entry: a module graduates by being proved, registered and **deleted from the catalog file** in the same pull request, so the two stores never list the same module.

**Why the split.** `formalization.yaml` stays small and machine-checkable, while the roadmap can grow to thousands of entries without turning into a registry of unverifiable intentions. The tier targets that the catalog serves—600–800 modules for the textbook core, 1,500–2,500 for research-level foundations—are in [`ROADMAP.md`](../ROADMAP.md), with the two different theorem counts kept explicit there.

**`Composition` is registered as a Layer 1 interface domain.** Its initial graduation (`StoichiometricMonoid`) added `Composition` to the `DOMAINS` list in `scripts/check_repo.py`, to the `domains:` list in `formalization.yaml`, and created `ChemPaperLib/Composition/`. Those registrations are in place, so all `Composition` modules follow the standard path; see [`catalog/README.md`](../catalog/README.md#graduating-a-composition-module).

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

Across the **503 proved `core_library` entries** (**521 submodules** in `ChemPaperLib/`), **487** proved entries (**496** submodules) carry a Lean module docstring (`/-!`), **403** proved entries (**404** submodules) reference `ModelAssumptions`, and **156** submodules carry a structured `## ModelAssumptions` docstring section—including **100 / 320 (31.3%)** of premise-bearing modules. Every one of the **337** premise-bearing structures across **320** modules carries a same-file public zero-binder satisfiability witness (**337 / 337 = 100%**), and **37** premise structures inherit shared physical parameters from `Foundations/Premises.lean`. The full structure-by-structure audit is in [`ASSUMPTION_LEDGER.md`](ASSUMPTION_LEDGER.md), and the domain catalogue in [`domains.md`](domains.md) collects scope and assumptions per domain. This is the layer where chemistry can be wrong while Lean is right: a type-correct theorem about the wrong model is still wrong chemistry. Prose statements, assumption structures and the source literature are therefore required to pass review independent of the kernel check; the public record of those reviews for the `proved` entries is 待核定—see [`AI-POLICY.md`](../AI-POLICY.md).

## Axiom control

Permitted axioms are exactly `propext`, `Classical.choice` and `Quot.sound`. Anything else must be registered in [`ChemPaperLib/Megatheorems/registry.yaml`](../ChemPaperLib/Megatheorems/registry.yaml) with a reference, a justification, a discharge status and a review record; the admission rules are in [its README](../ChemPaperLib/Megatheorems/README.md). Two guards apply:

- `scripts/verify_axioms.sh` computes the transitive axiom set of each named theorem in the Lean environment and rejects `sorryAx`, `Lean.ofReduceBool` and `Lean.trustCompiler` under every profile.
- `scripts/check_repo.py` rejects global automation attributes (`simp`, `grind`, `aesop`, `instance`, `default_instance`) on axioms in the megatheorem namespace. The scan is directory- and name-based and does not resolve aliases, so it narrows the risk of implicit use of a registered axiom rather than eliminating it; review still matters.

The registry is currently empty, so every theorem the catalog registers depends only on the three standard axioms. The kernel audit covers the declarations named in the catalog, not every lemma in the tree.
