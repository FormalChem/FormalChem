<div align="center">

# FormalChem

**An open library for formalizing chemistry in Lean 4 — for human researchers and AI agents alike.**

<!-- generated:badges:begin -->
<p>
  <a href="https://github.com/FormalChem/FormalChem/actions/workflows/ci.yml"><img alt="Lean CI" src="https://github.com/FormalChem/FormalChem/actions/workflows/ci.yml/badge.svg"></a>
  <img alt="Lean 4.37.1" src="https://img.shields.io/badge/Lean-4.37.1-2f4f4f?style=flat-square">
  <img alt="Mathlib v4.37.1" src="https://img.shields.io/badge/Mathlib-v4.37.1-1f6feb?style=flat-square">
  <img alt="License" src="https://img.shields.io/badge/license-Apache--2.0-blue?style=flat-square">
  <img alt="PRs welcome" src="https://img.shields.io/badge/PRs-welcome-brightgreen?style=flat-square">
</p>
<!-- generated:badges:end -->

**[Start here (`start.md`)](start.md)** &nbsp;·&nbsp; **[Core library `FormalChem/chemlib`](https://github.com/FormalChem/chemlib)** &nbsp;·&nbsp; **[Portal](https://formalchem.github.io/website/)** &nbsp;·&nbsp; **[Proof index (`docs/PROOFS.md`)](docs/PROOFS.md)** &nbsp;·&nbsp; **[Changelog (`CHANGELOG.md`)](CHANGELOG.md)**

<sub>中文版：[`README.zh-CN.md`](README.zh-CN.md) · the English pages are canonical, and both front pages are maintained in the same commit.</sub>

</div>

---

## Overview

**FormalChem** is the Layer 2 domain and application catalog of the FormalChem stack: an open,
machine-checked Lean 4 library of chemistry definitions and theorems (`FormalChem.*`) built on the
audited core library [`chemlib`](https://github.com/FormalChem/chemlib) (`Chemlib.*`). Every active
entry is a `proved` `core_library` module registered in [`formalization.yaml`](formalization.yaml),
kernel-checked, and covered by an independent dual-blind semantic audit.

The library (`v0.14.0`) depends on [`FormalChem/chemlib@v0.39.0`](https://github.com/FormalChem/chemlib/tree/v0.39.0)
with Lean `v4.37.1` and `mathlib` `v4.37.1`; all dependency revisions are locked in
[`lake-manifest.json`](lake-manifest.json).

### Three-layer stack

| Layer | Repository | Namespace | Role |
|---|---|---|---|
| Layer 1 — Audited core | [`FormalChem/chemlib`](https://github.com/FormalChem/chemlib) | `Chemlib.*` | Strictly audited, `mathlib`-grade stable foundation; depends on `mathlib` only |
| Layer 2 — Domain & application catalog | [`FormalChem/FormalChem`](https://github.com/FormalChem/FormalChem) (this repository) | `FormalChem.*` | Open domain and application library built on `chemlib`; incubates results and promotes matured modules upstream |
| Layer 3 — Research & frontier | [`FormalChem/FormalChem-Research`](https://github.com/FormalChem/FormalChem-Research) | `Papers.*`, `Conjectures.*`, `ComparatorChallenges.*` | Companion papers, frontier conjectures, and comparator challenges |

The companion repository [`FormalChem/FormalChem-PDE`](https://github.com/FormalChem/FormalChem-PDE)
is an independent continuum PDE library built on `mathlib` and `TauCeti`; it does not depend on
`chemlib` or `FormalChem`. The documentation and catalog portal lives at
[`formalchem.github.io`](https://formalchem.github.io/), including the [chemlib Blueprint portal](https://formalchem.github.io/chemlib/blueprint/).

Because `chemlib` depends on no downstream repository, reverse dependencies into the core are impossible by construction. Matured modules are promoted upstream once they meet every criterion in [`GOVERNANCE.md`](GOVERNANCE.md); **111** `FormalChem` modules have been promoted to `chemlib` so far (**31** in `v0.21.0`, **30** in `v0.24.0`, **30** in `v0.25.0`, **20** in `v0.27.0`).

---

## At a glance

| Metric | `FormalChem` (`v0.14.0`) | `chemlib` (`v0.39.0`) | Combined core stack |
|---|---:|---:|---:|
| Active catalog entries | **268** (+ **111** promoted) | **462** (+ 4 retired) | **730** |
| Registered theorems | **5,865** | **9,376** | **15,241** |
| Audited declarations | **5,865** | **9,403** | **15,268** |
| `verified_faithful` | **45** | **272** | **317** |
| `verified_with_caveats` | **223** | **190** | **413** |
| `stale` | **0** | **0** | **0** |
| Witnessed premise structures | **102** across 82 modules (**102/102**) | **121** | **223** |
| Core interface groups | — | **11** kernel-admitted core classes (3 former interfaces demoted to plain structures) | — |
| Lean modules | **309** native modules (308 + root `FormalChem.lean`) across 20 active domains (21 registered namespaces: 20 + `Meta`) | **505** (482 non-barrel + 22 barrels + root `Chemlib.lean`) | — |

Every active entry is covered by an independent dual-blind semantic audit, every registered theorem
uses the `standard_only` axiom profile, all **308 / 308** library modules carry a `## Physical Scope`
docstring (five-point format on all **102 / 102** premise-bearing structures registered in
`catalog/premise_structures.yaml`), and the machine-readable board lists **11** open claimable
community tasks (`TASK-36`–`TASK-47`; `TASK-42` and `TASK-43a` are completed) in
[`docs/GETTING_STARTED_TASKS.md`](docs/GETTING_STARTED_TASKS.md) and
[`roadmap/open_tasks.yaml`](roadmap/open_tasks.yaml).

The `chemlib@v0.39.0` core exposes **18,110** public API declarations and **146** public global `@[simp]` FQNs. The
human domain-expert review queue in [`catalog/expert_review_queue.yaml`](catalog/expert_review_queue.yaml) records
**0 / 30** completed reviews (**19** local, **11** upstream).

All **309 / 309** compiled `.olean` files carry Lean 4.37 native module data (`lake exe module-system`),
**0** `maxHeartbeats` overrides are declared (`module_overrides: {}`), and **53 / 308** library modules
(17%) are import-isolated (neither importing nor imported by another local module). The repository also
ships **7** `FormalChemTest/` modules and **8** workflow
examples under [`Examples/`](Examples/).

---

## Quick Start

```bash
git clone https://github.com/FormalChem/FormalChem.git && cd FormalChem
lake exe cache get                 # fetch prebuilt mathlib oleans
lake build FormalChem              # build the core library; resolves chemlib@v0.39.0
python3 -B scripts/kernel.py --type-index  # regenerate catalog/type_index.json.gz after building
python3 -B scripts/check_repo.py   # catalog sync, import closure, axiom profile, public hygiene
python3 -B scripts/docs_build.py --check
python3 -B scripts/build_blueprint.py --check
python3 -B scripts/export_corpus.py --check-only
```

`check_repo.py` requires Python 3 with `PyYAML` and re-checks every declared theorem in the Lean
kernel, so a full run takes a while; pass `--skip-axioms` for static checks only.

A minimal use of the stack from Lean:

```lean
import Chemlib.Foundations.Units
import FormalChem.Foundations.DimensionalChains

open Chemlib.Foundations.Units

-- Dimensioned SI constant with machine-checked positivity.
example : 0 < gasConstant.value := gasConstant_pos
```

---

## Repository Structure & Key Docs

| Path | Contents |
|---|---|
| [`FormalChem/`](FormalChem/) | **308** Lean 4 library modules plus the root `FormalChem.lean` facade (**309** native modules; `FormalChem.*`, **268** active catalog entries; all ≤ 800 lines, zero bare `import Mathlib.Tactic`), alongside **7** `FormalChemTest/` modules and **8** `Examples/` workflows |
| [`formalization.yaml`](formalization.yaml) | Authoritative registry of entries, declarations, and axiom profiles |
| [`catalog/`](catalog/) | Domain catalog, premise registry, semantic metadata, expert review queue, and the pure-AST declaration type index [`catalog/type_index.json.gz`](catalog/type_index.json.gz) (**15,707** declarations across **308** modules, generated by `python3 -B scripts/kernel.py --type-index`) |
| [`docs/`](docs/) | Generated indices and hand-written guides |
| [`blueprint/`](blueprint/) | Lean Blueprint source and offline dependency portal generated by `scripts/build_blueprint.py` |
| [`scripts/`](scripts/) | Verification, audit, documentation, Blueprint, and heartbeat-regression tooling (`scripts/profile_heartbeats.py`) |
| [`roadmap/`](roadmap/) | Open tasks and maintainer-curated research topics |
| [`tools/worker/`](tools/worker/) | Contributor CLI for claiming tasks and running acceptance checks |
| [`review/`](review/) | Two-stage adversarial review rubrics and scoreboard tooling |

Key documents:

- [`docs/PROOFS.md`](docs/PROOFS.md) — kernel-verified proof index.
- [`docs/SEMANTIC_AUDIT.md`](docs/SEMANTIC_AUDIT.md) — dual-blind semantic audit ledger.
- [`docs/ASSUMPTION_LEDGER.md`](docs/ASSUMPTION_LEDGER.md) — premise structures, tiers, and witnesses.
- [`docs/domains/README.md`](docs/domains/README.md) — domain catalogue and coverage matrix.
- [`blueprint/blueprint.json`](blueprint/blueprint.json) and [`blueprint/src/`](blueprint/src/) — machine-readable dependency graph and Lean Blueprint source for the full catalog.
- [`docs/GETTING_STARTED_TASKS.md`](docs/GETTING_STARTED_TASKS.md) — ready-to-claim contributor tasks.
- [`docs/architecture.md`](docs/architecture.md), [`docs/verification.md`](docs/verification.md), [`CHANGELOG.md`](CHANGELOG.md), and [GitHub Releases](https://github.com/FormalChem/FormalChem/releases) — layer boundaries, verification commands, and release history.

---

## Verification & Semantic Audit Standards

- **Kernel checking.** Every registered theorem compiles with zero `sorry`, zero unauthorized
  axioms, and the `standard_only` profile (`propext`, `Classical.choice`, `Quot.sound`).
  `scripts/check_repo.py` checks catalog sync, import closure, axiom profiles, public hygiene,
  the 800-line module ceiling, and zero bare `import Mathlib.Tactic`.
- **Dual-blind semantic audit.** Each active entry is reviewed by two independent auditors from
  distinct model families, with verdicts `verified_faithful`, `verified_with_caveats`, or
  `needs_revision`. The ledger records caveats, provenance, and watched files, and covers
  **268 / 268** active entries (**5,865 / 5,865** declarations) with **0** stale records.
- **Explicit premises.** Every domain-semantic premise structure carries a same-file public zero-binder
  witness (**102 / 102** across **82** modules, registered in `catalog/premise_structures.yaml`),
  every library module carries a `## Physical Scope` docstring (**308 / 308**, 100%, with five-point
  documentation on all premise-bearing modules), and physical hypotheses appear in theorem
  types or typed premise structures rather than hidden inside definitions. See
  [`docs/MIGRATION_v0120.md`](docs/MIGRATION_v0120.md) for the `v0.12.0` rename map.
- **Published docs and cache.** CI publishes the GitHub Pages documentation portal (the Blueprint portal,
  interactive dependency graph, and `doc-gen4` API documentation) and builds a tagged `.olean` cache
  workflow for tagged releases (`.github/workflows/docs-and-cache.yml`).
- **Honest transparency.** [`docs/SEMANTIC_AUDIT.md`](docs/SEMANTIC_AUDIT.md) keeps both passing
  reviews and unresolved findings in public, with caveats preserved rather than hidden.

---

## Contributing & Agent Collaboration

FormalChem is designed for human researchers and AI coding agents to work in parallel on the same
public repository.

- [`CONTRIBUTING.md`](CONTRIBUTING.md) and [`start.md`](start.md) — community health entry point, pull-request checklist, and zero-credential contributor guide.
- [`docs/GETTING_STARTED_TASKS.md`](docs/GETTING_STARTED_TASKS.md) — contribution guide across six
  tracks with **11** open claimable tasks (`TASK-36`–`TASK-47`; `TASK-42` and `TASK-43a` are
  completed); the machine-readable board is
  [`roadmap/open_tasks.yaml`](roadmap/open_tasks.yaml).
- [`COORDINATION.md`](COORDINATION.md) — collaboration contract: `[HARD]` invariants and `[COOP]`
  conventions, including GitHub Issue task claiming and the machine-readable PR target marker
  (`<!--formalchem-target:v1 ...-->`).
- [`docs/AI-POLICY.md`](docs/AI-POLICY.md) — integrity rules for AI-assisted formalization.
- [`GOVERNANCE.md`](GOVERNANCE.md), [`DECISION_MAKING.md`](DECISION_MAKING.md), and [`review/README.md`](review/README.md) — roles, promotion criteria, merge authority, and the adversarial review gate.

---

## Citation & License

Released under the **Apache License 2.0** (see [`LICENSE`](LICENSE)), compatible with Mathlib and
the wider Lean 4 scientific ecosystem. If you build on FormalChem, cite it using the metadata in
[`CITATION.cff`](CITATION.cff).

