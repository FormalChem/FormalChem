## Summary

<!-- Concise summary of what this PR adds or changes, and why. -->

Closes #

## Contribution Kind

- [ ] Core library module (`ChemPaperLib/<Domain>/`)
- [ ] Companion derivation / cross-layer bridge
- [ ] Paper formalization (`Papers/<PaperSlug>/`)
- [ ] Conjecture statement (`Conjectures/`)
- [ ] Comparator challenge (`ComparatorChallenges/`)
- [ ] Semantic audit (`docs/SEMANTIC_AUDIT.md`)
- [ ] Documentation (`docs/`, root Markdown)
- [ ] Tooling / CI (`scripts/`, `.github/`)

## Verification & Integrity Checklist

Aligned with [`CONTRIBUTING.md`](CONTRIBUTING.md) and [`AI-POLICY.md`](AI-POLICY.md):

- [ ] `bash scripts/build_all.sh` passes with zero warnings/errors (or note docs-only / `.github/`-only PR).
- [ ] `python3 -B scripts/check_repo.py` passes with axioms enabled (no `--skip-axioms`).
- [ ] Zero `sorry`, `admit`, unauthorized `axiom`, `unsafe`, `implemented_by`, `native_decide`, `import all`, `@[csimp]`, or `@[extern]`.
- [ ] `ModelAssumptions` is explicit, extends `Foundations/Premises.lean` where applicable, is paired with a same-file public zero-binder satisfiability witness, and includes the five-point `## ModelAssumptions` docstring section.
- [ ] Targeted `import Mathlib.*` imports only (`0` bare `import Mathlib` in `ChemPaperLib/`); any new submodule is added to both `ChemPaperLib/<Domain>.lean` and `ChemPaperLib.lean` without importing any domain aggregate entry internally.
- [ ] `formalization.yaml`, `PROOFS.md` / `STATEMENTS.md`, and `scripts/statement_hashes.json` are updated cleanly where applicable (indexes regenerated from the catalog, not hand-edited).
- [ ] Bilingual docs (`EN` + `ZH-CN`) are synced where applicable; no private paths, credentials, internal references, or personal data anywhere in the tree.
