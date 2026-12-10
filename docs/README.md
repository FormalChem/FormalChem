# Documentation

> 中文版： [`zh-CN/README.md`](zh-CN/README.md)。英文页为准；两页在同一次提交内维护。

FormalChem's documentation is split by responsibility. Each page answers one kind of question; no page restates another's content, and every quantitative claim traces back to [`formalization.yaml`](../formalization.yaml).

## Reading paths

**Chemist or chemical engineer.** Start with the coverage table in the [README](../README.md) to see which of the 21 domains carry verified content, then read [`domains.md`](domains.md) for the specific theorems in your field and the assumptions under which they hold. A concentration, spectroscopic or reactor result you expected but cannot find is a roadmap gap, not a hidden lemma—[`ROADMAP.md`](../ROADMAP.md) says where it sits.

**Lean or Mathlib user.** [`architecture.md`](architecture.md) describes the layer boundaries and catalog schema. [`verification.md`](verification.md) gives the exact build and audit commands. [`PROOFS.md`](../PROOFS.md) lists every registered theorem by fully qualified name; helper lemmas that no entry registers are not indexed.

**Reviewer or sceptic.** [`verification.md`](verification.md) explains what the kernel audit actually proves and what it does not; [`AI-POLICY.md`](../AI-POLICY.md) states the semantic review required in addition to type-checking. [`ComparatorChallenges/`](../ComparatorChallenges/README.md) exists so a headline result can be re-proved from a minimal statement.

**Contributor.** [`CONTRIBUTING.md`](../CONTRIBUTING.md) for the workflow, [`AI-POLICY.md`](../AI-POLICY.md) for the integrity rules, [`docs/domains.md`](domains.md) for where your topic belongs.

**AI agent.** Read [`AI-POLICY.md`](../AI-POLICY.md) and [`verification.md`](verification.md) before touching anything. The catalog in `formalization.yaml` is machine-readable and authoritative; prose documents are derived from it.

## Page index

| Page | Question it answers |
|---|---|
| [`architecture.md`](architecture.md) | How is the repository structured, and what does each layer guarantee? |
| [`verification.md`](verification.md) | How do I reproduce every claim locally, and what do the checks reject? |
| [`domains.md`](domains.md) | What is actually proved in each of the 21 domains? |
| [`glossary.md`](glossary.md) | What do these chemistry and Lean terms mean here? |
| [`faq.md`](faq.md) | Scope, rigour, licensing and contribution questions |

## Single source of truth

| Fact | Authority |
|---|---|
| Entries, statuses, axiom profiles, declared theorems | [`formalization.yaml`](../formalization.yaml) |
| Theorem-level proof index (generated view) | [`PROOFS.md`](../PROOFS.md) |
| Statement targets for papers, conjectures, comparators | [`STATEMENTS.md`](../STATEMENTS.md) |
| Registered axioms | [`ChemPaperLib/Megatheorems/registry.yaml`](../ChemPaperLib/Megatheorems/registry.yaml) |
| Domain taxonomy, typed | [`ChemPaperLib/Meta/Status.lean`](../ChemPaperLib/Meta/Status.lean) |
| Build and audit behaviour | [`scripts/`](../scripts) |

`scripts/check_repo.py` fails the build if an indexed row disagrees with the catalog on ID, domain, path, status, axiom profile or the theorem set, so those fields cannot drift silently. Row order is not compared, and the `Statement / Target` text of `STATEMENTS.md` is only checked for being non-empty—so the prose there still needs review.
