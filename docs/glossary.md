# Glossary

> 中文版： [`zh-CN/glossary.md`](zh-CN/glossary.md)。英文页为准；两页在同一次提交内维护。

Terms used precisely across FormalChem. Where a word has both a chemical and a Lean sense, both are given.

## Repository and catalogue

**Entry.** One registered unit in [`formalization.yaml`](../formalization.yaml): a module, a paper or model suite, a conjecture or a comparator challenge. Entries carry an `id`, a `domain`, a `kind`, a `status` and an axiom profile. The registry's current totals are generated from the registry itself and appear on the front page and in the [domain catalogue](domains/README.md), never copied into prose.

**Kind.** What an entry is: `core_library` (reusable `ChemPaperLib` module), `paper` (formalization of one publication or of one standard model), `conjecture` (conjecture-track statement), `comparator` (self-contained minimal-import target).

**Status.** Lifecycle position: `planned` (scoped, not drafted), `in_progress` (drafting or review underway), `statement_audited` (compiles and passed semantic review), `proved` (zero-`sorry` proof merged and kernel-verified). Only `proved` entries appear in [`PROOFS.md`](PROOFS.md).

**Registry.** [`formalization.yaml`](../formalization.yaml). The single source of truth for proved entries, their statuses and their declared theorems. Prose documents are views of it.

**Foundation catalog.** [`catalog/domains/<Domain>.yaml`](../catalog/README.md), one file per domain. A list of classical chemistry results **proposed for formalization at the listed target paths**, with target path, prerequisites, three target statements, a primary reference and scope notes. It records intent, not evidence: an entry is not a claim that anything is proved, and no check validates it against the schema automatically. Version 1 of the catalog is closed: every in-scope module graduated into the library and the few that did not are marked out of scope, so "the catalog" names this store rather than a live work queue. "The registry" always means `formalization.yaml`; both are colloquially catalogs, hence the distinction.

**Foundation module.** One record in the foundation catalog, e.g. `CAT-THERMO-001`. Its difficulty is `Starter` (consequences of definitions and standard Mathlib), `Intermediate` (a nontrivial construction or multi-step argument) or `Hard` (research-level machinery). A module graduates when it is proved, registered, and deleted from its domain file in the same pull request.

**Key theorem target.** The three statements a foundation module is accepted against, listed under `key_theorems`. They are fixed at exactly three per module, which is why the catalog's tier counts of "key theorems" are three times its module counts; the larger figure quoted alongside is an estimate of `verified_declarations` in the finished library, not a catalog number.

**Declaration.** A named Lean constant—`theorem`, `def`, `structure` and so on. A `verified_declarations` list names the theorems an entry claims, and the checker requires each to live inside the entry's own `path`, or inside its `proof_path` when statement and proof are separate files.

**Entry ID.** The stable public label, e.g. `M2-GibbsPhaseRule`. Milestone prefixes: `CORE-` foundations, `M1-` Milestone 1, `M2-` Milestone 2, `M3-` Milestone 3, `M4-` Milestone 4.

## Verification

**Kernel.** Lean 4's trusted core. A theorem is only accepted if the kernel checks its proof term; everything else is elaboration around that.

**`sorry`.** Lean's placeholder for an omitted proof. The source scan rejects `sorry` and `admit` in core sources, vendored sources and files backing a `proved` entry. Proof-mode auditing also rejects transitive `sorryAx` dependencies.

**`admit`.** Tactic form of `sorry`, rejected identically.

**`standard_only`.** Axiom profile permitting exactly `propext`, `Classical.choice` and `Quot.sound`. Every proved entry uses it; every `statement_audited` entry is declared as `pending_proof`. The current counts are generated and appear on the [front page](../README.md).

**`#print axioms` / axiom audit.** Query of a theorem's transitive axiom dependencies. `scripts/verify_axioms.sh` performs this through `Lean.collectAxioms` and additionally checks that the named declaration is a real `theorem` and lives in the expected module.

**Compiler-trust axioms.** `Lean.ofReduceBool` and `Lean.trustCompiler`. These would let native evaluation stand in for proof; both are rejected under every profile, alongside `sorryAx`.

**Megatheorem (retired).** Historical namespace (`Chemlib/Megatheorems/`) originally reserved for audited upstream axioms; retired in `chemlib@v0.34.0` and `FormalChem@v0.12.0`. All active core theorems verify under `standard_only` axioms (`propext`, `Classical.choice`, `Quot.sound`).

**Contagion firewall.** The CI rule forbidding global automation attributes (`simp`, `grind`, `aesop`, `instance`, `default_instance`) on axioms, so a registered axiom cannot be discharged implicitly inside unrelated proofs.

**Semantic audit.** Independent review that a Lean statement says what the chemistry says. The kernel cannot provide this: type-checking proves a proof inhabits a type, not that the type is the right model.

**Vacuity.** A statement that is true only because its hypotheses are unsatisfiable, or its definitions degenerate. A known risk class and a review focus, not something the kernel detects.

## Assumptions and models

**Premise structure & `## Physical Scope`.** A typed domain-semantic structure (registered in `catalog/premise_structures.yaml`) carrying the empirical content of a result—ideal solution, dilute limit, mean-field interaction, and so on—passed as a hypothesis so that no physical approximation is hidden inside a definition. Each premise structure carries a same-file public non-vacuity witness, every library module carries a `## Physical Scope` docstring section (five-point format for premise-bearing modules), and [`ASSUMPTION_LEDGER.md`](ASSUMPTION_LEDGER.md) and [`domains/README.md`](domains/README.md) collect them per domain.

**Ideal solution.** A model in which activity coefficients are one, so concentrations may stand for activities. Used in `M3-AcidBase` and `M3-BeerLambert`.

**Mean-field.** Lateral adsorbate interactions replaced by their average, giving an interaction matrix rather than a spatial field. Used in `M1-A2`; beyond-mean-field correlation is open.

**QSSA (quasi-steady-state approximation).** Setting the fast intermediate's derivative to zero. `M3-QSSA` instead bounds the error of the approximation without taking the singular limit.

**Diabatic / adiabatic.** Diabatic surfaces keep electronic character fixed and cross at the transition state; adiabatic surfaces diagonalize the coupling and avoid the crossing. `M3-Marcus` is diabatic with zero coupling.

**Reorganization energy ($\lambda$).** Free-energy cost of moving nuclei from reactant to product equilibrium geometry at fixed electronic state.

**NESS (non-equilibrium steady state).** A steady state with nonzero net flux, sustained by boundary conditions or an external drive. Central to `M1-A1`.

**Deficiency ($\delta = n - \ell - s$).** Complexes minus linkage classes minus stoichiometric rank, in chemical reaction network theory. Deficiency zero and one theorems constrain the number of positive steady states.

**Complex balance.** A steady state where, for every complex, total inflow equals total outflow—stronger than stoichiometric balance.

**Global attractor conjecture (GAC).** For mass-action systems with a positive complex-balanced steady state, every positive trajectory converges to the unique complex-balanced steady state in its own stoichiometric compatibility class. The complex-balanced witness used to prove the hypothesis need not lie in the same class as the initial state.

**Elementary flux mode (EFM).** A support-minimal steady-state flux vector of a metabolic network; equivalently an extreme ray of the pointed flux cone.

**Flux balance analysis (FBA).** Linear optimization over steady-state fluxes subject to bounds; the theorems concern duality and conserved pools rather than numerics.

**Thiele modulus ($\phi$).** Dimensionless group $\phi = L\sqrt{k/D_{\mathrm{eff}}}$ for first-order isothermal reaction in a porous pellet of length scale $L$; the square $\phi^2$ is the ratio of reaction to diffusion characteristic rates, and the effectiveness factor $\eta(\phi)$ measures the rate shortfall.

**Semenov number ($\psi$).** Dimensionless heat-release parameter in lumped thermal-runaway analysis; the critical tangency occurs at $\psi_c = 1/e$.

**Birge–Sponer.** Linear relation between adjacent vibrational spacings and vibrational index, giving a finite bound-level count and a dissociation-energy sum.

**Kinetic isotope effect (KIE).** Rate ratio between isotopologues, computed here from the full single-mode harmonic partition function.

**Pourbaix diagram.** Predominance map in the $(E_h, \mathrm{pH})$ plane. FormalChem treats domains as intersections of affine half-spaces, hence convex polygonal regions.

**Residence time.** Mean time a conserved quantity spends in an open well-mixed box system; the identity $\tau = \mathbf{1}^\top M^*/F_{\mathrm{in}}$ relates it to the steady-state inventory.

## Lean and Mathlib

**Mathlib.** The Lean 4 mathematics library that `ChemPaperLib` builds on, pinned to `v4.37.1`.

**Lake.** Lean's build system; `lakefile.toml` declares the libraries built by `scripts/build_all.sh`.

**`autoImplicit = false`.** Unbound identifiers are errors rather than being implicitly generalized. Set project-wide in `lakefile.toml`, so a typo cannot silently become a hypothesis.

**Namespace.** Dotted name scope. `ChemPaperLib.Thermodynamics.GibbsPhaseRule` is both the module name and the namespace of its declarations.

**Import boundary.** The rule that the core library may not import `Papers`, `Conjectures` or `ComparatorChallenges`, keeping dependency direction one-way.

**Defining-module check.** Confirmation that a declaration's module matches the module named in the catalog, which prevents an unrelated upstream theorem from being presented as an entry's own result.
