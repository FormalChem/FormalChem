# Documentation

> 中文版： [`zh-CN/README.md`](zh-CN/README.md)。英文页为准；两页在同一次提交内维护。

FormalChem's documentation has three layers, and every page belongs to exactly one of them. A page states what it is authoritative for and links to the page that owns everything else; no page restates another's content.

| Layer | Purpose | Pages |
|---|---|---|
| **Front door** | What the project is, the generated figures, how to start | [`../README.md`](../README.md) |
| **Task documents** | One class of question per page | [`architecture.md`](architecture.md), [`verification.md`](verification.md), [`faq.md`](faq.md), [`glossary.md`](glossary.md), [`../CONTRIBUTING.md`](../CONTRIBUTING.md), [`AI-POLICY.md`](AI-POLICY.md), [`../roadmap/ROADMAP.md`](../roadmap/ROADMAP.md), [`../catalog/README.md`](../catalog/README.md) |
| **Reference layer** | Enumeration of what exists | [`domains/`](domains/README.md), [`ASSUMPTION_LEDGER.md`](ASSUMPTION_LEDGER.md), [`PAPERS.md`](PAPERS.md), [`STATEMENTS.md`](STATEMENTS.md), [`PROOFS.md`](PROOFS.md) |

Every count that tracks the registry is generated rather than written. The documentation build computes the marked blocks across this page set from [`formalization.yaml`](../formalization.yaml) and the per-domain catalog files, and rewrites them in place, so such a count cannot drift from the source it describes. Blocks carry those counts and the enumeration rows. The prose around them is maintained by hand: it describes what a result says, and it states no registry count of its own. Three kinds of number stay in prose because the registry cannot change them—the closed Version 1 catalog record (how many of its modules graduated and how many were marked out of scope), the fixed coverage targets of the long-term tiers, and the assumption ledger's own extraction totals over `ChemPaperLib/**/*.lean`, which are stated, derived and reconciled inside that page. A fourth class sits below this page set: each suite under `Conjectures/` and `Papers/` states the figures of that suite alone, recorded when the suite was reviewed, and its own README is the record of it.

## Language policy

English is canonical. The front door and the core pages are mirrored in Simplified Chinese—[`../README.zh-CN.md`](../README.zh-CN.md), this index, the architecture, verification, FAQ and glossary pages, and the per-domain index—and each pair is updated in the same commit, with technical terms kept in English inside the Chinese text. Per-domain pages and the `Conjectures/` suite READMEs are English only, with one exception that predates this policy: `Conjectures/Mohar` keeps its Chinese version. The six `Papers/` suites are bilingual and stay so. [`STATEMENTS.md`](STATEMENTS.md) and [`PROOFS.md`](PROOFS.md) are English only: the checker reads those two by fixed filename, and one authoritative index is easier to keep correct than two that must agree.

## Reading paths

**Chemist or chemical engineer.** The coverage table on the [front page](domains/README.md#domain-matrix) shows which registered namespaces carry verified content. The per-domain pages in [`domains/`](domains/README.md) record, for each domain, the verified modules and the results they establish, together with the assumptions the results are conditioned on; [`ASSUMPTION_LEDGER.md`](ASSUMPTION_LEDGER.md) gives the same premises structure by structure, with the declarations that fail when a premise is violated. For an individual result, [`PROOFS.md`](PROOFS.md) lists the verified declarations by fully qualified name, and [`PAPERS.md`](PAPERS.md) indexes the companion papers with their DOIs. The [foundation catalog](../catalog/README.md) records the state of the Version 1 closure, and [`../roadmap/ROADMAP.md`](../roadmap/ROADMAP.md) describes the longer-term plan.

**Lean or Mathlib user.** [`architecture.md`](architecture.md) describes the layer boundaries, the catalog schema and the import direction the checker enforces. [`verification.md`](verification.md) gives the exact build and audit commands. [`PROOFS.md`](PROOFS.md) lists the verified declarations of `proved` entries; helper lemmas that no entry registers are not indexed.

**Reviewer or sceptic.** [`verification.md`](verification.md) explains what the kernel audit establishes and what it does not. [`AI-POLICY.md`](AI-POLICY.md) states the semantic review required in addition to type-checking, and why a type-correct theorem about the wrong model is still wrong chemistry. The comparator challenges, which restate a headline result from a minimal statement so it can be re-proved independently, live in the companion repository [`FormalChem/FormalChem-Research`](https://github.com/FormalChem/FormalChem-Research).

**Contributor.** [`../CONTRIBUTING.md`](../CONTRIBUTING.md) holds the workflow and the pull-request checklist, [`AI-POLICY.md`](AI-POLICY.md) the integrity rules, and [`domains/`](domains/README.md) tells you where a topic belongs. The [foundation catalog](../catalog/README.md) explains how to add a catalog entry or propose a module; the Version 1 catalog is closed, so the work to claim is the work you record first.

**AI agent.** Read [`AI-POLICY.md`](AI-POLICY.md) and [`verification.md`](verification.md) before changing anything. The registry in `formalization.yaml` is machine-readable and authoritative; prose documents are derived from it. Work claimed from the [foundation catalog](../catalog/README.md) follows the same rules as any other contribution—catalog entries describe intent, and an entry becomes a claim about the repository only when it graduates.

## Page index

**Front door**

| Page | Question it answers |
|---|---|
| [`../README.md`](../README.md) | What is FormalChem, what does it verify, and how do I start? |

**Task documents**

| Page | Question it answers |
|---|---|
| [`architecture.md`](architecture.md) | How is the repository structured, and what does each layer guarantee? |
| [`verification.md`](verification.md) | How do I reproduce every claim locally, and what do the checks reject? |
| [`faq.md`](faq.md) | Scope, rigour, licensing and contribution questions |
| [`glossary.md`](glossary.md) | What do these chemistry and Lean terms mean here? |
| [`../CONTRIBUTING.md`](../CONTRIBUTING.md) | How do I contribute, and what does the pull-request checklist require? |
| [`AI-POLICY.md`](AI-POLICY.md) | What must an AI-assisted formalization satisfy beyond type-checking? |
| [`../roadmap/ROADMAP.md`](../roadmap/ROADMAP.md) | What is planned, what is evaluated upstream, and what does FormalChem not do? |
| [`../catalog/README.md`](../catalog/README.md) | Which foundation modules Version 1 covered, how they graduated, and how the catalog is extended |

**Reference layer**

| Page | Question it answers |
|---|---|
| [`domains/README.md`](domains/README.md) | Which domain pages exist, and what does each of them record? |
| [`domains/<Domain>.md`](domains/README.md) | What is verified in this domain, and under which assumptions? |
| [`ASSUMPTION_LEDGER.md`](ASSUMPTION_LEDGER.md) | Which premises does each result rest on, how strong are they, and what fails when they are violated? |
| [`PAPERS.md`](PAPERS.md) | Where did the companion papers, conjectures and comparator challenges move (the `FormalChem-Research` repository)? |
| [`PROOFS.md`](PROOFS.md) | Which declarations are kernel-verified, under which axiom profile? |
| [`STATEMENTS.md`](STATEMENTS.md) | What exactly is stated for each paper, conjecture and comparator entry? |

## Single source of truth

| Fact | Authority |
|---|---|
| Entries, statuses, axiom profiles, declared theorems | [`formalization.yaml`](../formalization.yaml) |
| Every count and enumeration row quoted in a Markdown page | The `generated:` blocks written by `scripts/docs_build.py` from `formalization.yaml` and `catalog/domains/*.yaml` |
| What is verified in one domain, and the entry list that proves it | [`domains/<Domain>.md`](domains/README.md): the count and the entry table are generated from the registry; the assumption notes below them are hand-written |
| Foundation module targets, their references and difficulty | [`catalog/domains/<Domain>.yaml`](../catalog/README.md), format in [`catalog/schema.yaml`](../catalog/schema.yaml) |
| Theorem-level proof index (registry-checked view) | [`PROOFS.md`](PROOFS.md) |
| Statement targets for papers, conjectures, comparators | [`STATEMENTS.md`](STATEMENTS.md) |
| Premise surface: per-structure assumptions, tiers and witnesses | [`ASSUMPTION_LEDGER.md`](ASSUMPTION_LEDGER.md), extracted from `FormalChem/**/*.lean` via [`catalog/premise_structures.yaml`](../catalog/premise_structures.yaml) and cross-referenced to [`formalization.yaml`](../formalization.yaml) |
| Axiom policy & standard axioms | [`AI-POLICY.md`](AI-POLICY.md) (`standard_only`: `propext`, `Classical.choice`, `Quot.sound`; former `Megatheorems` namespace retired) |
| Domain taxonomy, typed | [`Chemlib/Meta/Status.lean`](https://github.com/FormalChem/chemlib/blob/v0.35.0/Chemlib/Meta/Status.lean) |
| Build and audit behaviour | [`../scripts`](../scripts) |

`scripts/check_repo.py` fails the build if an indexed row disagrees with the registry on ID, domain, path, status, axiom profile or the theorem set, so those fields cannot drift silently. `catalog/` is scanned for public hygiene like any other tracked file, but its schema and its entries are checked by review rather than by CI, and no kernel audit applies to a target that has no proof. Row order is not compared, and the `Statement / Target` text of `STATEMENTS.md` is only checked for being non-empty—so the prose there still needs review.
