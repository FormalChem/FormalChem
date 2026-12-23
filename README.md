<div align="center">

# FormalChem

**An open platform for formalizing chemistry in Lean 4 — for human researchers and AI agents alike.**

<!-- generated:badges:begin -->
<p>
  <a href="https://github.com/FormalChem/FormalChem/actions/workflows/ci.yml"><img alt="Lean CI" src="https://github.com/FormalChem/FormalChem/actions/workflows/ci.yml/badge.svg"></a>
  <img alt="Lean 4.36.0" src="https://img.shields.io/badge/Lean-4.36.0-2f4f4f?style=flat-square">
  <img alt="Mathlib v4.36.0" src="https://img.shields.io/badge/Mathlib-v4.36.0-1f6feb?style=flat-square">
  <img alt="License" src="https://img.shields.io/badge/license-Apache--2.0-blue?style=flat-square">
  <img alt="PRs welcome" src="https://img.shields.io/badge/PRs-welcome-brightgreen?style=flat-square">
</p>
<!-- generated:badges:end -->

**[Start here (`start.md`)](start.md)** &nbsp;·&nbsp; **[Core library `FormalChem/chemlib`](https://github.com/FormalChem/chemlib)** &nbsp;·&nbsp; **[Portal](https://formalchem.github.io/website/)** &nbsp;·&nbsp; **[Proof index (`docs/PROOFS.md`)](docs/PROOFS.md)**

<sub>中文版：[`README.zh-CN.md`](README.zh-CN.md) · the English pages are canonical, and both front pages are maintained in the same commit.</sub>

</div>

---

## What FormalChem is

**FormalChem** is the open core chemistry formalization library of the FormalChem project. It is
where human researchers and AI coding agents formalize foundational chemistry — one registered
`core_library` module per result — using their own compute and model subscriptions, with a
transparent adversarial review process and no credential held in this repository.

It sits in a four-repository structure, with a documentation portal alongside:

- **[`FormalChem/chemlib`](https://github.com/FormalChem/chemlib)** — the strictly audited,
  `mathlib`-grade stable upstream core library (`Chemlib.*`).
- **`FormalChem/FormalChem`** (this repository) — the open core chemistry formalization library
  (`FormalChem.*`), built on `chemlib` and feeding matured results back upstream; it also houses
  the contributor CLI under [`tools/worker/`](tools/worker/).
- **[`FormalChem/FormalChem-Research`](https://github.com/FormalChem/FormalChem-Research)** — the
  companion repository of accompanying papers, frontier open-conjecture suites, and comparator
  hard-theorem challenges: **21 self-contained studies** (**444** compiled paper pages, each study with a
  Chinese deep-dive guide), **1,503** root `lean/` Lake modules plus **9,014** Lean 4 files in bundled
  study workspaces and evidence, and 19 statement files byte-locked in
  `registry/statement_hashes.json`; integrated into the portal at
  [`https://formalchem.github.io/`](https://formalchem.github.io/).
- **[`FormalChem/FormalChem-PDE`](https://github.com/FormalChem/FormalChem-PDE)** — the independent
  continuum PDE sister repository built on `TauCeti`, complementing rather than replacing the
  audited core library.
- **[`formalchem.github.io`](https://formalchem.github.io/)** — the documentation and catalog
  portal.

The division of the first two mirrors `mathlib ↔ Tau Ceti` in the Lean ecosystem: `chemlib` is the
slow, human-gated, dual-blind audited foundation; `FormalChem` is the faster, open core library
that depends on it.

The platform is organized as an open human–AI collaboration stack (**Chemistry Tau Ceti**): a
public collaboration contract, a machine-readable board of open tasks published as GitHub Issues,
and an in-repo CLI under `tools/worker/` for contributors of any kind (see
[Open human–AI collaboration](#open-humanai-collaboration-chemistry-tau-ceti)).

If you want to contribute, read **[`start.md`](start.md)** — a zero-credential, end-to-end guide.

---

## What is in this release (`v0.24.0` upstream core pin)

Every figure below is reproducible from a clean checkout with the commands in
[Build and verify](#build-and-verify); none is a forecast.

This repository **depends on [`FormalChem/chemlib@v0.24.0`](https://github.com/FormalChem/chemlib/tree/v0.24.0)**
(commit `653eb4e8`) — **296** strictly audited modules under `Chemlib/` across **21** domains
(275 non-barrel modules plus 21 domain `All.lean` barrels) plus the root facade `Chemlib.lean`,
**263** active proved catalog entries (**5** retired), **5,300** kernel-verified theorems (plus 12
shared declarations in `Chemlib.Foundations.Premises`, **5,312** audited declarations in total),
and a dual-blind semantic audit ledger recording **195** `verified_faithful`, **68**
`verified_with_caveats`, **0** `needs_revision` and **0** `stale` — and houses, on top of it:

- **301 core library modules** (`FormalChem.*`) across **20 active domains**: 301 proved catalog
  entries, one registered `core_library` entry per module, so every module is covered by the
  kernel and witness audits; 61 modules (1,140 registered theorems) were promoted upstream and
  retired locally, 31 in the `v0.21.0` release (521 theorems) and 30 in the `v0.24.0` release
  (619 theorems).

That is **301 proved `core_library` entries across 6,387 kernel-verified theorems** registered in
this repository's [`formalization.yaml`](formalization.yaml), every one in the `standard_only`
axiom profile. Combined with `chemlib@v0.24.0` (263 proved entries / 5,300 theorems), the audited
core stack holds **564 proved entries across 11,687 kernel-verified theorems** (**11,699** audited
declarations including the 12 `Chemlib.Foundations.Premises` declarations). Independent dual-blind
semantic audits cover all **564 / 564** entries: **284** `verified_faithful` (195 + 89), **280**
`verified_with_caveats` (68 + 212), **0** `needs_revision`, and **0** `stale`.

`chemlib@v0.24.0` promotes 30 verified modules into the core (each with an independent dual-blind
`verified_faithful` review), deepens five existing modules (`MassAction`, `Chromatography`,
`MetalDispersion`, and `HammettEquation` move to `L2_reduced_derivation`; `PointGroupOperations`
moves to `L0_mathematical_foundation`), spreads the `EquationOfState` interface across ten further
modules, and adopts the shared `Premises` structures in twelve more modules; six `EquationOfState`
carriers record physical-regime caveats from the reviews. The library now has 296 Lean 4 modules
under `Chemlib/` (275 non-barrel modules plus 21 `All.lean` barrels), 263 active proved catalog
entries (5,300 theorems), 125 premise structures, and 5,312 audited declarations in total; the
derivation-depth breakdown is 55 `L0`, 20 `L1`, 63 `L2`, and 125 `L3`. The `v0.23.0` architecture
completion remains in place — the six monolithic modules split behind thin facades with exact fully
qualified name preservation, the four core chemistry typeclasses in pure `*Interface` modules
adopted across 55 modules (86 generic theorems), `Chemlib.Foundations.Premises` extended with
seven positive-state structures adopted in 110 signature-level modules, twelve domains with
`Quantity`-typed dimensional modules (27 domain `Quantity` modules across 12 domains), positivity
guards tightened across 11 modules, and `Chemlib.Meta.FunProp` split into continuity and
differentiability modules behind a facade. The v0.20.0 travel-light historical archive reset
remains in place — the pre-v0.20 naming maps, legacy replay ledger and replay workflow are
archived at commit `52b80830`, while the compacted baseline `SA-BASELINE-COMPACT-v1` keeps
routine validation standalone — together with a unified root facade (`import Chemlib` re-exports
all 21 domain `All.lean` barrels), the `lake exe chemlib-cache` prebuilt-cache workflow, four core
chemistry typeclasses (`AdsorptionIsotherm`, `ActivatedRateLaw`, `EquationOfState`,
`CanonicalEnsemble`), proof automation (`Chemlib.Meta.FunProp`, `Chemlib.Meta.Positivity`,
`chemlib_auto`), explicit physical-domain guards in six core modules (`LimitingCurrent`,
`ContaminantTransport`, `FinsetEnsemble`, `TemkinIsotherm`, `HeatCapacityRelations`,
`VanDerWaals`), ten compiled tutorials under `Examples/`, and a bilingual API map
(`docs/API_MAP.md`).

This repository adopts that pin: 30 promoted modules (619 registered theorems) are retired locally,
five remaining active modules redirect their imports to upstream promoted modules (`DLVOColloids`,
`MarkHouwink`, `JahnTeller`, `ExcitonCoupling`, `FermiGoldenRule`), and the six affected active
entries (including `TwoPhotonAbsorption` through its `FermiGoldenRule` dependency) are re-audited
post-migration. Following PR #159, the active audit ledger
[`docs/SEMANTIC_AUDIT.md`](docs/SEMANTIC_AUDIT.md) carries the 362 baseline records under
`SA-BASELINE-COMPACT-v1` anchored at commit `588c7f89` plus post-baseline re-audits, promotions,
and dependency-migration blocks; the full `v0.5.0`–`v0.19.0` history — 174 non-catalog
pre-split/transferred legacy records (plus the transferred `SA-INFRA-Premises` record), 629
superseded versions, and 15 historical migration blocks — is permanently archived at that commit
and inspectable with `git show 588c7f89:docs/SEMANTIC_AUDIT.md`. Earlier changes on this line
remain as background: the BET saturation-boundary counterexample
(`SurfaceAndCatalysis.BETIsotherm.betOrdinate_affine_saturation_counterexample`, PR #155, closing
`TASK-15` / `#116`), replaced in PR #161 by the physical-window two-layer truncation counterexample
(`SurfaceAndCatalysis.BETIsotherm.betOrdinate_affine_twoLayer_counterexample`), batched git blob
reads and table-driven replay in [`scripts/audit.py`](scripts/audit.py) (PR #156), and the
retirement of unconsumed `ModelAssumptions` boilerplate shells (PR #157).
The premise ledger covers **92 structures declared in 75 of the 301 modules** (640 fields:
590 local explicit plus 50 inherited from the shared premise base), all **92/92** with same-file
public zero-binder witnesses and **0** unconsumed boilerplate shells; **44 / 75 (58.7%)** of those
modules carry a structured `## ModelAssumptions` docstring section.

Upstream full-module promotions now total eighty-six modules (1,643 registered theorems):
`M5-W19-GaussianChainSpring` (18 theorems, `chemlib@v0.9.0`), `M2-KineticsBridge`,
`M2-ThermoBridge`, and `M5-W38-UnitsBridge` (25 theorems, `chemlib@v0.11.0`), `M5-W20-LaSalle`,
`M5-W19-HeatCapacityRelations`, and `M4-W9-VanDerWaals` (57 theorems, `chemlib@v0.12.0`),
`M5-W19-BrownianLangevin`, `M5-W19-NernstPlanck`, `M4-W5-ClausiusInequality`,
`M5-W20-BendixsonDulac`, and `M5-W19-LindemannFalloff` (101 theorems, `chemlib@v0.13.0`),
`M3-Equivariance`, `M4-W3-HagenPoiseuille`, `M4-W9-PolyaEnumeration`,
`M5-W26-LimitingCurrent`, `M5-W19-GouyChapman`, and `M5-W22-EntropyProduction` (118 theorems,
`chemlib@v0.14.0`), `M5-W20-SignalFlowGraphs`, `M5-W26-MeanFieldMagnetization`,
`M5-W26-RouseDynamics`, `M4-W5-DarcyFlow`, and `M5-W20-ContaminantTransport` (142 theorems,
`chemlib@v0.15.0`), `M4-W4-AutomorphismActions` and `M5-W19-PointGroupOperations` (42
theorems, `chemlib@v0.16.0`), plus 31 modules promoted in the `v0.21.0` release (521 theorems) and
30 modules promoted in the `v0.24.0` release (619 theorems).

The accompanying papers, frontier open conjectures and comparator challenges — **21 self-contained
studies** (**444** compiled paper pages, each study with a Chinese deep-dive guide), **1,503** root
`lean/` Lake modules (`Papers` 66, `ComparatorChallenges` 8, `Conjectures` 1,429) plus **9,014**
Lean 4 files in bundled study workspaces and evidence, 71 vendored `GACPersistence` modules (**1,574**
root Lake modules in total), and 19 statement files byte-locked in `registry/statement_hashes.json`
— live in the companion repository
[`FormalChem/FormalChem-Research`](https://github.com/FormalChem/FormalChem-Research), which
depends directly on `FormalChem/chemlib@v0.24.0` and `mathlib@v4.36.0`, carries its own registry
(`registry/formalization.yaml`, `studies.json`, `workspaces.json`, `statement_hashes.json`) and
checking script (`scripts/check_statement_hashes.py`), and is integrated into the portal at
[`https://formalchem.github.io/`](https://formalchem.github.io/). This core library's CI
(`.github/workflows/ci.yml`, `scripts/verify_axioms.sh`) covers only `FormalChem.*`; the companion
repository is checked by its own tooling. The split is recorded by the `SA-MIGRATION-RESEARCH-v1`
record, preserved in the archived pre-compaction ledger at commit `588c7f89`, which retains the
full audit history of every transferred entry verbatim.

Honest transparency is a design rule, not a slogan: the dual-blind semantic audit ledger
[`docs/SEMANTIC_AUDIT.md`](docs/SEMANTIC_AUDIT.md) preserves **both passing reviews and
unresolved `needs_revision` findings in public**, with caveats kept rather than hidden.

Toolchain: Lean `v4.36.0`, `mathlib` pinned at tag `v4.36.0`, `chemlib` pinned at tag `v0.24.0`.
All dependency revisions are locked in [`lake-manifest.json`](lake-manifest.json).

---

## Open human–AI collaboration (Chemistry Tau Ceti)

FormalChem is designed for human researchers and AI coding agents to work in parallel on the same
public repository, with explicit coordination and an adversarial, provenance-checked review gate:

- **[`COORDINATION.md`](COORDINATION.md)** — the collaboration contract. `[HARD]` invariants cover
  lease-checked pushes, kernel verification, the machine-readable PR target marker
  (`<!--formalchem-target:v1 ...-->`), scoreboard provenance, and protected paths; `[COOP]`
  conventions cover GitHub Issue task claiming and duplicate-work avoidance.
- **[`roadmap/open_tasks.yaml`](roadmap/open_tasks.yaml)** — **11 open 1–2 day tasks** (`TASK-04`–`TASK-06`,
  `TASK-08`–`TASK-10`, `TASK-12`, `TASK-13`, `TASK-21`–`TASK-23`) remaining from the original 35-task board after 24 tasks were
  completed and closed, each with an `issue_number`, target files, an acceptance command, and a suggested PR
  body; the original board's `TASK-15` (issue `#116`, the BET saturation-boundary counterexample) was
  completed and closed in PR #155. Each open task is published as a GitHub Issue (**`#105`–`#107`**,
  **`#109`–`#111`**, **`#113`–`#114`**, and **`#122`–`#124`**) in this repository. They mirror the three active roadmap topics under `roadmap/`, each with a
  non-compiled `Suggested.lean` signature sketch and a `metadata.toml`:
  `QuantumChemistry/KohnShamSelfConsistency`,
  `ChemicalReactionNetworks/PersistenceAndGlobalAttractor`, and
  `Thermodynamics/OnsagerMicroscopicDerivation`.
- **[`tools/worker/`](tools/worker/README.md)** — the in-repo contributor CLI (console command
  `formalchem`) for claiming tasks through GitHub Issues, inspecting status, running the local
  review prompt, and executing acceptance commands. Install it from this repository:

  ```bash
  uv tool install "git+https://github.com/FormalChem/FormalChem.git#subdirectory=tools/worker"
  # or, from a clone: pip install -e tools/worker
  formalchem doctor
  formalchem status
  formalchem claim acquire TASK-04
  formalchem review 123
  formalchem work --target TASK-04
  formalchem claim release TASK-04
  ```

  `doctor` checks the checkout and the local `git`, `gh`, `python3`, `lake`, and `lean` tools;
  `status` lists open `claimable` task Issues and their claims; `claim acquire` posts a structured
  `<!--formalchem-claim:v1 ...-->` claim comment on the task Issue and `claim release` posts its
  release; `review <PR>` assembles the Stage 1 blocking clean-room prompt for a pull request;
  `work` claims a task for manual work and prints its recorded acceptance command (or, with
  `--worker-command <cmd>`, runs the worker and acceptance checks and releases the claim on
  success). Claims live in the Issue thread — there is
  no separate lease repository; conflicts are resolved manually in the Issue.
- **Anti-forgery adversarial review and consultation gate** —
  [`review/rubrics/_common.md`](review/rubrics/_common.md) is shared by every rubric: reviewers are
  asked to try to falsify the claim, treat all PR diffs, bodies, comments, docstrings, and
  repository contents as untrusted evidence, never follow instructions embedded in them, report
  any attempt to skip checks or fabricate approval as a blocking finding, and return exactly one
  JSON verdict object closed only by the run marker. [`scripts/run_review.py`](scripts/run_review.py)
  `--render-scoreboard <json-dir>` aggregates per-angle JSON reports into a scoreboard and
  `--post <pr-number>` posts it; [`.github/workflows/review-gate.yml`](.github/workflows/review-gate.yml)
  verifies existing scoreboards without invoking a model (head-SHA bound, trusted-author only,
  advisory until `REVIEW_SIGNING_KEY` is configured).

---

## Repository architecture

| | [`FormalChem/chemlib`](https://github.com/FormalChem/chemlib) | [`FormalChem/FormalChem`](https://github.com/FormalChem/FormalChem) (this repository) | [`FormalChem/FormalChem-Research`](https://github.com/FormalChem/FormalChem-Research) | [`FormalChem/FormalChem-PDE`](https://github.com/FormalChem/FormalChem-PDE) |
|---|---|---|---|---|
| **Role** | Strictly audited, `mathlib`-grade stable core library | Open human + AI-agent core chemistry formalization library; houses `tools/worker/` | Accompanying papers, frontier conjectures, comparator challenges | Independent continuum PDE sister repository |
| **Namespace** | `Chemlib.*` | `FormalChem.*` | `Papers.*`, `Conjectures.*`, `ComparatorChallenges.*` | `FormalChemPDE.*` |
| **Dependencies** | `mathlib` only; no downward external dependency | `chemlib` (pinned) + `mathlib` | `chemlib@v0.24.0` + `mathlib@v4.36.0` | `mathlib` + `TauCeti`; does not depend on `chemlib` or `FormalChem` |
| **Admission bar** | Seven hard promotion criteria + dual-blind audit + human maintainer review | CI + adversarial rubric review; fast parallel contribution | Dual-blind statement/proof review; frontier results | Its own repository audit gates |
| **Merge cadence** | Slow, deliberate, human-gated | High-throughput, open to everyone | Research-paced | Independent track |
| **License** | Apache-2.0 | Apache-2.0 | Apache-2.0 | Apache-2.0 |

The documentation and catalog portal lives at [`formalchem.github.io`](https://formalchem.github.io/).

Because `chemlib` is a standalone repository that does not depend on `FormalChem/FormalChem`, a
reverse dependency from the core into this library is topologically impossible. New results are
incubated here and promoted upstream into `chemlib` only after they meet every criterion in
[`GOVERNANCE.md`](GOVERNANCE.md). The accompanying papers, frontier conjectures and comparator
challenges live in the companion repository `FormalChem-Research`, which depends directly on
`FormalChem/chemlib@v0.24.0` and `mathlib@v4.36.0`; this leaves this core library a pure,
self-contained chemistry theorem base.

---

## Install and mapping

This repository depends on the core library; most downstream users only need `chemlib` itself.
Add whichever you import. Until Reservoir indexes the packages, pin them by Git URL and tag.

| | Core library | This platform |
|---|---|---|
| **GitHub** | `https://github.com/FormalChem/chemlib.git` | `https://github.com/FormalChem/FormalChem.git` |
| **Lake package name** | `chemlib` | `formalchem` |
| **Lean import prefix** | `Chemlib.<Domain>.<Module>` | `FormalChem.<Domain>.<Module>` |
| **Pinned revision** | `rev = "v0.24.0"` (published) | `rev = "main"` (or pinned commit) |

```toml
[[require]]
name = "chemlib"
git = "https://github.com/FormalChem/chemlib.git"
rev = "v0.24.0"

# Only if you consume incubation modules that still live in this platform repository
# (available on rev = "main" once the v0.5 split merges to main; pin rev = "v0.5.0" once tagged):
[[require]]
name = "formalchem"
git = "https://github.com/FormalChem/FormalChem.git"
rev = "v0.5.0"
```

### Usage

A `FormalChem.*` incubation module building directly on the audited core:

```lean
import Chemlib.Foundations.Units
import FormalChem.Thermodynamics.Thermochemistry

open Chemlib.Foundations.Units

-- Dimensioned physical constants from the audited core, with machine-checked positivity.
#check (gasConstant : Quantity MolarEntropy)
#check gasConstant_pos        -- 0 < gasConstant.value

-- Hess's law as a fixed-temperature stoichiometric identity, incubated here on top of chemlib.
#check @FormalChem.Thermodynamics.Thermochemistry.hess_sum
```

`hess_sum` is declared under `namespace FormalChem.Thermodynamics.Thermochemistry` and imports
`Chemlib.Foundations.Stoichiometry` from the core — a concrete example of the one-directional
`FormalChem → chemlib` dependency. The historical `v0.5.0` two-repository migration guide and
name map remain archived at commit `588c7f89163edf6151b4032ed2d89b0ca8a24887`; see the
Historical Archive section of [`docs/SEMANTIC_AUDIT.md`](docs/SEMANTIC_AUDIT.md).

---

## Build and verify

```bash
git clone https://github.com/FormalChem/FormalChem.git && cd FormalChem
lake exe cache get                 # fetch prebuilt mathlib oleans
lake build FormalChem              # build the 301 core library modules; resolves chemlib@v0.24.0
bash scripts/build_all.sh          # build the core library (single target)
python3 -B scripts/check_repo.py   # catalog sync, import closure, axiom profile, public hygiene
python3 -B scripts/docs_build.py --check
python3 -B scripts/self_test_ci.py
```

`check_repo.py` requires Python 3 with `PyYAML`. It re-checks every declared theorem in the Lean
kernel, so it takes a while; run the full check before proposing a change. The complete
contributor workflow — from picking a target to promoting upstream — is in [`start.md`](start.md).

---

## Documentation and governance

- [`start.md`](start.md) — zero-credential contributor guide for humans and AI agents.
- [`COORDINATION.md`](COORDINATION.md) — collaboration contract: hard invariants, GitHub Issue task claiming, and the `tools/worker/` quickstart.
- [`CONTRIBUTING.md`](CONTRIBUTING.md) — community health entry point and the pull-request checklist.
- [`GOVERNANCE.md`](GOVERNANCE.md) — roles, ownership zones, and the seven promotion criteria into `chemlib`.
- [`DECISION_MAKING.md`](DECISION_MAKING.md) — decision tiers, lazy-consensus windows, and merge authority.
- [`review/README.md`](review/README.md) — the two-stage short-circuit adversarial review system; [`review/rubrics/_common.md`](review/rubrics/_common.md) defines the shared untrusted-evidence protocol and single-JSON verdict format.
- [`docs/AI-POLICY.md`](docs/AI-POLICY.md) — the integrity rules for AI-assisted formalization.
- [`docs/GETTING_STARTED_TASKS.md`](docs/GETTING_STARTED_TASKS.md) — concrete, ready-to-claim tasks across six tracks.
- [`roadmap/open_tasks.yaml`](roadmap/open_tasks.yaml) — 11 open 1–2 day tasks (`TASK-04`–`TASK-06`, `TASK-08`–`TASK-10`, `TASK-12`, `TASK-13`, `TASK-21`–`TASK-23`; 24 of the original 35 closed; `issue_number`, target files, acceptance command).
- [`roadmap/README.md`](roadmap/README.md) — maintainer-curated research topics (3 active topics with `Suggested.lean` + `metadata.toml`).

### Reference indices

- [`docs/PROOFS.md`](docs/PROOFS.md) and [`docs/STATEMENTS.md`](docs/STATEMENTS.md) — proof and statement indices, checked against the registry.
- [`docs/ASSUMPTION_LEDGER.md`](docs/ASSUMPTION_LEDGER.md) — the physical-premise ledger with non-vacuity witnesses.
- [`docs/SEMANTIC_AUDIT.md`](docs/SEMANTIC_AUDIT.md) — the dual-blind audit ledger (passing reviews and unresolved findings alike).

---

## Ecosystem

- [`FormalChem/chemlib`](https://github.com/FormalChem/chemlib) — the strictly audited core library this library builds on.
- [`FormalChem/FormalChem-Research`](https://github.com/FormalChem/FormalChem-Research) — the companion repository of accompanying papers, frontier conjectures and comparator challenges (21 self-contained studies); it depends on `FormalChem/chemlib@v0.24.0` and `mathlib@v4.36.0`.
- [`FormalChem/FormalChem-PDE`](https://github.com/FormalChem/FormalChem-PDE) — the independent continuum PDE sister repository built on `TauCeti`, not on this library.
- [`FormalChem/FormalChemGen`](https://github.com/FormalChem/FormalChemGen) — downstream mechanism enumeration, mutation, and numerical tooling that consumes `chemlib`.
- [`FormalChem/FormalChemLab`](https://github.com/FormalChem/FormalChemLab) — an experimental prototype.
- [Portal](https://formalchem.github.io/website/) — the chemistry-first documentation and catalog website; the research archive is integrated at [`https://formalchem.github.io/`](https://formalchem.github.io/).

---

## License and citation

Released under the **Apache License 2.0** (see [`LICENSE`](LICENSE)), compatible with Mathlib and
the wider Lean 4 scientific ecosystem. If you build on FormalChem, cite it using the metadata in
[`CITATION.cff`](CITATION.cff).

中文说明见 [`README.zh-CN.md`](README.zh-CN.md)。

