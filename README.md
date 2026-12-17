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

It sits in a three-repository structure:

- **[`FormalChem/chemlib`](https://github.com/FormalChem/chemlib)** — the strictly audited,
  `mathlib`-grade stable upstream core library (`Chemlib.*`).
- **`FormalChem/FormalChem`** (this repository) — the open core chemistry formalization library
  (`FormalChem.*`), built on `chemlib` and feeding matured results back upstream.
- **[`FormalChem/FormalChem-Research`](https://github.com/FormalChem/FormalChem-Research)** — the
  companion repository of accompanying papers, frontier open-conjecture suites, and comparator
  hard-theorem challenges. (Independent companion repository; its public URL is published there.)

The division of the first two mirrors `mathlib ↔ Tau Ceti` in the Lean ecosystem: `chemlib` is the
slow, human-gated, dual-blind audited foundation; `FormalChem` is the faster, open core library
that depends on it.

If you want to contribute, read **[`start.md`](start.md)** — a zero-credential, end-to-end guide.

---

## What is in this release (`v0.7.0` upstream core pin)

Every figure below is reproducible from a clean checkout with the commands in
[Build and verify](#build-and-verify); none is a forecast.

This repository **depends on [`FormalChem/chemlib@v0.7.0`](https://github.com/FormalChem/chemlib/tree/v0.7.0)**
— 146 strictly audited modules, 136 proved catalog entries, 2,540 kernel-verified theorems (plus
12 shared declarations in `Chemlib.Foundations.Premises`) — and houses, on top of it:

- **387 core library modules** (`FormalChem.*`): 387 proved catalog entries, one registered
  `core_library` entry per module, so every module is covered by the kernel and witness audits.

That is **387 proved `core_library` entries across 7,897 kernel-verified theorems** registered in
this repository's [`formalization.yaml`](formalization.yaml), every one in the `standard_only`
axiom profile. Combined with `chemlib@v0.7.0` (136 proved entries / 2,540 theorems), the audited core
stack holds **523 proved entries across 10,437 kernel-verified theorems**.

The accompanying papers, frontier open conjectures and comparator challenges — the 31 transferred
`paper`/`conjecture`/`comparator` catalog entries — now live in the companion repository
[`FormalChem/FormalChem-Research`](https://github.com/FormalChem/FormalChem-Research), which carries
their own `formalization.yaml`, their own 19-file statement lock with a dedicated checking script
(its own `scripts/check_statement_hashes.py`), and a frozen `docs/AUDIT_ARCHIVE.md` archive of the
53 historical per-entry audit records. This core library's CI (`.github/workflows/ci.yml`,
`scripts/verify_axioms.sh`) covers only `FormalChem.*`; the companion repository is checked by its
own tooling. The split is recorded and frozen here by the `SA-MIGRATION-RESEARCH-v1` record in
[`docs/SEMANTIC_AUDIT.md`](docs/SEMANTIC_AUDIT.md), which retains the full audit history of every
transferred entry verbatim.

Honest transparency is a design rule, not a slogan: the dual-blind semantic audit ledger
[`docs/SEMANTIC_AUDIT.md`](docs/SEMANTIC_AUDIT.md) preserves **both passing reviews and
unresolved `needs_revision` findings in public**, with caveats kept rather than hidden.

Toolchain: Lean `v4.36.0`, `mathlib` pinned at tag `v4.36.0`, `chemlib` pinned at tag `v0.7.0`.
All dependency revisions are locked in [`lake-manifest.json`](lake-manifest.json).

---

## Three-repository architecture

| | [`FormalChem/chemlib`](https://github.com/FormalChem/chemlib) | [`FormalChem/FormalChem`](https://github.com/FormalChem/FormalChem) (this repository) | [`FormalChem/FormalChem-Research`](https://github.com/FormalChem/FormalChem-Research) |
|---|---|---|---|
| **Role** | Strictly audited, `mathlib`-grade stable core library | Open human + AI-agent core chemistry formalization library | Accompanying papers, frontier conjectures, comparator challenges |
| **Namespace** | `Chemlib.*` | `FormalChem.*` | `Papers.*`, `Conjectures.*`, `ComparatorChallenges.*` |
| **Dependencies** | `mathlib` only; no downward external dependency | `chemlib` (pinned) + `mathlib` | `chemlib@v0.5.0` + `mathlib@v4.36.0` |
| **Admission bar** | Seven hard promotion criteria + dual-blind audit + human maintainer review | CI + adversarial rubric review; fast parallel contribution | Dual-blind statement/proof review; frontier results |
| **Merge cadence** | Slow, deliberate, human-gated | High-throughput, open to everyone | Research-paced |
| **License** | Apache-2.0 | Apache-2.0 | Apache-2.0 |

Because `chemlib` is a standalone repository that does not depend on `FormalChem/FormalChem`, a
reverse dependency from the core into this library is topologically impossible. New results are
incubated here and promoted upstream into `chemlib` only after they meet every criterion in
[`GOVERNANCE.md`](GOVERNANCE.md). The accompanying papers, frontier conjectures and comparator
challenges live in the companion repository `FormalChem-Research`, which depends directly on
`FormalChem/chemlib@v0.5.0` and `mathlib@v4.36.0`; this leaves this core library a pure,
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
| **Pinned revision** | `rev = "v0.7.0"` (published) | `rev = "main"` (or pinned commit) |

```toml
[[require]]
name = "chemlib"
git = "https://github.com/FormalChem/chemlib.git"
rev = "v0.7.0"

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
`FormalChem → chemlib` dependency. See [`docs/MIGRATION_v05.md`](docs/MIGRATION_v05.md) for the
full name map between the two repositories.

---

## Build and verify

```bash
git clone https://github.com/FormalChem/FormalChem.git && cd FormalChem
lake exe cache get                 # fetch prebuilt mathlib oleans
lake build FormalChem              # build the 387 core library modules; resolves chemlib@v0.7.0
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
- [`CONTRIBUTING.md`](CONTRIBUTING.md) — community health entry point and the pull-request checklist.
- [`GOVERNANCE.md`](GOVERNANCE.md) — roles, ownership zones, and the seven promotion criteria into `chemlib`.
- [`DECISION_MAKING.md`](DECISION_MAKING.md) — decision tiers, lazy-consensus windows, and merge authority.
- [`review/README.md`](review/README.md) — the two-stage short-circuit adversarial review system.
- [`docs/AI-POLICY.md`](docs/AI-POLICY.md) — the integrity rules for AI-assisted formalization.
- [`docs/GETTING_STARTED_TASKS.md`](docs/GETTING_STARTED_TASKS.md) — concrete, ready-to-claim tasks across six tracks.
- [`roadmap/README.md`](roadmap/README.md) — maintainer-curated research topics.

### Reference indices

- [`docs/PROOFS.md`](docs/PROOFS.md) and [`docs/STATEMENTS.md`](docs/STATEMENTS.md) — proof and statement indices, checked against the registry.
- [`docs/ASSUMPTION_LEDGER.md`](docs/ASSUMPTION_LEDGER.md) — the physical-premise ledger with non-vacuity witnesses.
- [`docs/SEMANTIC_AUDIT.md`](docs/SEMANTIC_AUDIT.md) — the dual-blind audit ledger (passing reviews and unresolved findings alike).
- [`docs/MIGRATION_v05.md`](docs/MIGRATION_v05.md) — the two-repository `v0.5.0` migration guide.

---

## Ecosystem

- [`FormalChem/chemlib`](https://github.com/FormalChem/chemlib) — the strictly audited core library this library builds on.
- [`FormalChem/FormalChem-Research`](https://github.com/FormalChem/FormalChem-Research) — the companion repository of accompanying papers, frontier conjectures and comparator challenges; it depends on `FormalChem/chemlib@v0.5.0` and `mathlib@v4.36.0`.
- [`FormalChem/FormalChem-PDE`](https://github.com/FormalChem/FormalChem-PDE) — a PDE-side sister repository that depends on `TauCeti` independently, not on this library.
- [`FormalChem/FormalChemGen`](https://github.com/FormalChem/FormalChemGen) — downstream mechanism enumeration, mutation, and numerical tooling that consumes `chemlib`.
- [`FormalChem/FormalChemLab`](https://github.com/FormalChem/FormalChemLab) — an experimental prototype.
- [Portal](https://formalchem.github.io/website/) — the chemistry-first documentation and catalog website.

---

## License and citation

Released under the **Apache License 2.0** (see [`LICENSE`](LICENSE)), compatible with Mathlib and
the wider Lean 4 scientific ecosystem. If you build on FormalChem, cite it using the metadata in
[`CITATION.cff`](CITATION.cff).

中文说明见 [`README.zh-CN.md`](README.zh-CN.md)。

