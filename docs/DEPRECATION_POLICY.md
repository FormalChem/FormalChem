# API Stability and Deprecation Policy

> 中文版： [`docs/zh-CN/DEPRECATION_POLICY.md`](zh-CN/DEPRECATION_POLICY.md)。英文页为准；两页在同一次提交内维护。

This document defines stability guarantees, breaking-change rules, and deprecation windows across the FormalChem repository ecosystem so downstream Lean formalizers, AI agents, and benchmark consumers can depend on FormalChem declarations safely.

## 1. Repository stability tiers

| Repository | Stability tier | Machine-enforced lock | Allowed breaking-change cadence |
|---|---|---|---|
| `FormalChem/chemlib` | Strict audited core (SemVer) | `scripts/check_repo.py` + `scripts/kernel.py` + `scripts/audit.py` + `warningAsError = true` | Minor/major release only, after deprecation notice and FQN migration map |
| `FormalChem/FormalChem` | Open core library | `scripts/statement_fingerprints.json` (`lean_expr_ast_v1` SHA-256 on all registered declarations) + `scripts/audit.py` Schema v2 | Explicit statement-revision PR updating fingerprints, catalog, and dual-blind semantic audit in the same change sequence |
| `FormalChem/FormalChem-Research` | Frozen companion suites | Whole-file SHA-256 `statement_hashes.json` on paper, conjecture, and comparator statements | Frozen upon publication; revisions require explicit erratum + fresh independent semantic review |
| `FormalChem/FormalChem-PDE` | Milestone-frozen continuum PDE core | `scripts/AxiomAudit.lean` (`Meta.isDefEq` + outer-Π `BinderInfo` contracts + transitive `import all` axiom audit) | Prior milestone contracts are immutable; strengthening is additive via new modules/theorems |

## 2. Classification of declaration changes

1. **Proof-body refactor (non-breaking)**:
   - Changes only inside proof terms (`by ...`) or `private` helpers that leave the kernel `Expr` type of every registered declaration alpha-equivalent.
   - `scripts/statement_fingerprints.json` remains unchanged (`~0 changed`); standard code review applies.
2. **Conservative extension (non-breaking)**:
   - Adds new modules, `Quantity d` outer wrappers, or new public theorems without modifying any existing registered theorem signature or domain-semantic premise structure field.
   - Updates `formalization.yaml`, `docs/PROOFS.md`, `catalog/semantic_metadata.yaml`, `scripts/statement_fingerprints.json` (`+N added, ~0 changed, -0 removed`), and appends fresh Schema v2 dual-blind records to `docs/SEMANTIC_AUDIT.md` only. The Chinese overview `docs/zh-CN/SEMANTIC_AUDIT.md` carries no YAML records; its coverage summary is refreshed by `python3 -B scripts/docs_build.py`.
3. **Breaking statement change (rename, signature change, or removal)**:
   - Any change that alters a registered declaration's canonical `Expr` AST fingerprint (coefficient, sign, hypothesis, conclusion, universe level, or binder-info distinction) or removes/renames a registered FQN.
   - Permitted **only** when:
     1. The change is explicitly disclosed as a statement revision (never disguised as proof repair);
     2. A machine-readable FQN/module migration map is provided for bulk relocations or renames;
     3. `scripts/statement_fingerprints.json` is updated explicitly outside CI (`--update-fingerprints`);
     4. A fresh Schema v2 independent dual-blind semantic audit record (`v<n+1>`, with `supersedes`, `caveats`, and `provenance`) is appended to `docs/SEMANTIC_AUDIT.md` only; `docs/zh-CN/SEMANTIC_AUDIT.md` contains no YAML blocks and its coverage summary is refreshed by `python3 -B scripts/docs_build.py`.

## 3. Deprecation window and audit immutability

- **Deprecation notice**: In `FormalChem/chemlib` and `FormalChem/FormalChem`, replacing a public declaration in favor of a stronger or dimensionally typed form should keep the original declaration (marked with `@[deprecated new_name (since := "YYYY-MM-DD")]` when appropriate) for at least **one minor release** before removal, unless the original statement contained a confirmed mathematical or physical error (`needs_revision`).
- **Audit ledger immutability**: Published YAML records in `docs/SEMANTIC_AUDIT.md` are append-only and never edited in place or deleted. Superseded historical records may be relocated byte-for-byte into chronological archive shards under `docs/audit_archive/` when bound by SHA-256 digests in the `## Shard Manifest` table of `docs/SEMANTIC_AUDIT.md` and verified fail-closed by `scripts/audit.py`. Removing or relocating a module is recorded via a new versioned record or a pinned forward `SA-MIGRATION-DEPS-v{n}` block; the pre-compaction ledger remains archived at commit `588c7f89163edf6151b4032ed2d89b0ca8a24887`.
- **Documentation parity**: This policy is checked by `scripts/check_repo.py` (`check_policy`) alongside `docs/AI-POLICY.md` and `docs/zh-CN/AI-POLICY.md`; both language pages are maintained in the same commit (and are intentionally outside `scripts/docs_build.py`'s auto-generated table pages).
