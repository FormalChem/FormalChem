# FAQ

> 中文版： [`zh-CN/faq.md`](zh-CN/faq.md)。英文页为准；两页在同一次提交内维护。

## Scope and approach

**Is this a chemistry engine?** No. FormalChem is a proof library. It states and proves mathematical results about chemical models; it does not compute spectra, run simulations or predict properties. Numerical and generative work belongs to companion tooling (`FormalChemGen`), described in [`ROADMAP.md`](../roadmap/ROADMAP.md), not to this repository.

**Why Lean 4 and Mathlib?** The kernel provides end-to-end trust: a checked proof is checked from axioms to conclusion. Mathlib supplies the analysis, linear algebra and convexity the chemistry rests on, so effort goes into modelling chemistry rather than rebuilding real analysis.

**Why this many domains rather than a few papers?** Chemistry is not reducible to one formalism. Stoichiometry needs linear algebra over the integers, microkinetics needs ODE stability, selection rules need representation theory, phase stability needs convex analysis. A domain taxonomy makes both the coverage and the gaps legible, and keeps a contribution from being stranded inside one paper's directory.

**Does a verified theorem mean the chemistry is right?** It means the proof fits the statement. Whether the statement fits the chemistry is a separate question answered by semantic audit—see [`verification.md`](verification.md). This is why assumptions are part of the public interface: whether they appear as a typed structure such as `ModelAssumptions`, as fields of a parameter record, or in the module's documented assumptions, a theorem conditioned on ideal-solution behaviour is not a claim about real solutions.

**Why are some fields I care about still empty?** They are no longer empty at the level of domains: every scientific domain and the `Composition` interface domain carry kernel-verified modules. What remains is depth: each domain's page in the [domain catalogue](domains/README.md) states what it covers, and the [foundation catalog](../catalog/README.md) records the Version 1 closure: every in-scope module graduated, the few that did not are marked out of scope, and no active targets remain. The graduated modules were originally written into a single `ChemPaperLib/` tree, which v0.5 split into the upstream `Chemlib/` and this repository's `FormalChem/`; papers, conjectures, comparator challenges and the vendored persistence base now live in the companion repository `FormalChem/FormalChem-Research`. For an individual result, search [`PROOFS.md`](PROOFS.md) and the relevant Lean module.

## Rigour

**How are axioms constrained?** Only `propext`, `Classical.choice` and `Quot.sound` are permitted. Any other axiom must pass the admission criteria in [`Chemlib/Megatheorems/`](https://github.com/FormalChem/chemlib/blob/v0.5.0/Chemlib/Megatheorems/README.md), which is the authoritative statement of the policy, including the checks CI performs. The registry is currently empty.

**Can a contributor add an axiom to get unstuck?** No. Novel lemmas of a target paper may never be axiomatized; an admissible megatheorem must be an established upstream result missing from the pinned Mathlib, and must not encode a physical approximation.

**What stops a `sorry` from slipping in?** Two independent guards: a source scan that rejects `sorry`, `admit`, `unsafe`, `implemented_by`, `native_decide`, `import all`, `@[csimp]` and `@[extern]`, and a kernel audit that rejects `sorryAx` in a theorem's transitive dependencies. `sorry` and `admit` are checked per file ownership—they are rejected in core, vendored and `proved` sources, while a standalone `statement_audited` target is not covered by that rule; `unsafe`, `import all`, `@[extern]` and the rest apply to all project source.

**What stops an entry from claiming a theorem it does not own?** Every declared theorem must live in the entry's own file path—or in its `proof_path`, when the statement and proof are separated—and must be defined in the module the catalog names. A declaration borrowed from Mathlib or another module is rejected.

**Is the prose trustworthy?** The statuses and theorem sets are machine-checked against the catalog through `STATEMENTS.md` and `PROOFS.md`, so a drift there fails CI. Coverage tables and the domain catalogue are maintained by hand and reviewed, and the semantic reviews behind the entries already marked `proved` are published in [`SEMANTIC_AUDIT.md`](SEMANTIC_AUDIT.md)—that ledger records the current audit state of all **385 / 385** core `proved` entries, keeping passing reviews and unresolved findings side by side; the Chinese edition is [`docs/zh-CN/SEMANTIC_AUDIT.md`](zh-CN/SEMANTIC_AUDIT.md). If you find a claim the chemistry does not support, that is a bug of the first kind; please report it.

## Using the repository

**Where can I read the companion papers and human-readable derivations?** [`PAPERS.md`](PAPERS.md) indexes the companion papers, released as PDFs in [`papers-v0.3`](https://github.com/FormalChem/FormalChem/releases/tag/papers-v0.3) with permanent Zenodo DOIs and LaTeX sources (each row carries the page count of the published PDF) and all **GitHub-native `DERIVATION.md` guides** across the frontier conjecture suites. You can also browse chemistry-first on the [community portal](https://formalchem.github.io/website/).

**Which files do I cite for a result?** Cite the catalog entry (`formalization.yaml`), then the Lean module, then the theorem name—and, for a frontier conjecture suite with a companion paper, its permanent Zenodo DOI from [`PAPERS.md`](PAPERS.md). The entry ID is stable across refactoring; the theorem name is what a reader can check.

**Can I use this in my own Lean project?** Yes, under Apache-2.0. Add it as a Lake dependency and import the module you need. Keeping the core library free of paper dependencies is what makes that practical.

**How do I check a single theorem without a full build?** `scripts/verify_axioms.sh --profile standard_only <Module> <Declaration>`; see [`verification.md`](verification.md).

**The build is slow.** Mathlib dominates; run `lake exe cache get` first. `python3 -B scripts/check_repo.py --skip-axioms` gives a fast static pass while iterating, but never submit without the full audit. Invoke it through the interpreter: the script is checked in without an executable bit.

**Why keep `STATEMENTS.md` and `PROOFS.md` to one plain table?** The checker parses those two files structurally: exactly one table with a fixed header, and body rows whose ID, domain, path, status, axiom profile and theorem set must match the catalog. Extra formatting risks a second table or a malformed row, which fails the check. Keep everything else out of those files.

## Contributing

**I am a chemist, not a Lean expert. Can I contribute?** Yes—the most valuable contribution is often a precise statement with its assumptions, plus a semantic audit of an existing one. The workflow in [`CONTRIBUTING.md`](../CONTRIBUTING.md) separates statement work from proof work.

**Can I use an AI assistant?** Yes, under [`AI-POLICY.md`](AI-POLICY.md). Generated proofs must pass the same kernel audit, and generated statements must pass the same semantic audit. AI assistance changes neither bar.

**May I bring in an external Lean library?** Only after the upstream evaluation and independent reproduction policy in [`ROADMAP.md`](../roadmap/ROADMAP.md) is satisfied. That page is the authoritative statement of the conditions; until they are met, a project may be cited as related work but not described as verified here.

**Where do new results go?** Work is split across three repositories. Reusable definitions and theorems belong in `FormalChem/<Domain>/` in this repository, depending only on the pinned upstream core [`FormalChem/chemlib`](https://github.com/FormalChem/chemlib) (`Chemlib/`). A single publication, or a standard model formalized as a suite, goes to `Papers/<Slug>/`; an open problem to `Conjectures/` after semantic audit; a compact re-provable statement to `ComparatorChallenges/`—all of these in the companion repository `FormalChem/FormalChem-Research`. Register the entry in the `formalization.yaml` of the repository that holds it and update the corresponding index.

**Do you accept partial work?** Yes, at the right status: `planned` and `in_progress` entries are legitimate, and `statement_audited` exists so a careful statement can be contributed before its proof. The reviewed, hash-locked entries carry this status today. Each comparator challenge pairs an unproved general target with a proved witness; the square-lattice conjecture pairs its open target with proved walk-count lemmas. None carries a proof of its general statement. What is not accepted is a partial result labelled `proved`.

**How do I start if I have nothing specific in mind?** The Version 1 catalog is closed and carries no target to take, so the entry point is a proposal: read [`catalog/README.md`](../catalog/README.md) for the format, then open an issue naming the module you intend to formalize, its domain, its three target statements and its primary reference. Entries graded `Starter` whose prerequisites are exactly `["Mathlib"]` are the intended first contributions, since they need no in-repository prerequisite and follow directly from definitions. State the `scope_notes` in the issue: they are the assumption boundary, not commentary. Claiming it in the issue keeps two people from building the same module.

**Is the foundation catalog checked?** Not the way the registry is. `scripts/check_repo.py` scans `catalog/` for public hygiene like any other tracked file, but it never validates the entries against [`catalog/schema.yaml`](../catalog/schema.yaml)—that is a review task—and no kernel audit applies to a target that has no proof. The catalog records intent, and a module's status as real begins when it graduates into `formalization.yaml`.

## Licensing and attribution

**Why Apache-2.0?** It is compatible with Mathlib and the wider Lean 4 scientific ecosystem, and it imposes no barrier on academic or commercial reuse.

**How is vendored code attributed?** This core library vendors no third-party code. The vendored persistence base that some companion papers use is attributed (both upstream revisions, the Apache-2.0 license, a file-by-file source map and local changes for the pinned toolchain) in the companion repository `FormalChem/FormalChem-Research`.

**How do I cite FormalChem?** Use [`CITATION.cff`](../CITATION.cff), or cite individual companion papers by their permanent Zenodo DOIs listed in [`PAPERS.md`](PAPERS.md). If a specific result matters to your argument, cite the module and theorem name so the claim can be checked.
