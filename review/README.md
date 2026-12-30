# FormalChem Adversarial Review System

FormalChem pairs machine-checked Lean 4 verification with a structured, transparent, two-stage adversarial review system. Because the Lean kernel verifies type inhabitation rather than scientific fidelity, every substantial contribution to `Chemlib/`, `ChemlibAlpha/`, `Papers/`, `Conjectures/`, and `ComparatorChallenges/` (and `ChemPaperLib/` during the `v0.4` transition) is evaluated against the public rubrics in this directory.

Configuration paths, angle lists, and protected boundaries are declared in [`formalchem.toml`](../formalchem.toml). Structured output formats are defined in [`schema.yaml`](schema.yaml).

---

## 1. Two-Stage Short-Circuit Workflow

Review runs in **two distinct stages** to catch fatal soundness, physical-fidelity, or policy defects early without wasting review effort on stylistic polish:

```text
PR / Target Commit + Diff + Direct Dependencies
        │
        ▼
┌──────────────────────────────────────────────────────────┐
│ Stage 1: Blocking Angles (5 parallel independent checks) │
│   1. correctness                                         │
│   2. physical-faithfulness                               │
│   3. reuse                                               │
│   4. scope                                               │
│   5. attribution                                         │
└──────────────────────────┬───────────────────────────────┘
                           │
            Any angle returns `block`?
               ├── YES ──▶ Short-circuit immediately;
               │           return findings to author for fix
               │           (Stage 2 is skipped)
               │
               └── NO  ──▶ All 5 angles `pass` or `pass_with_caveats`
                           │
                           ▼
┌──────────────────────────────────────────────────────────┐
│ Stage 2: Advisory Angles (4 non-blocking checks)         │
│   6. api-design                                          │
│   7. documentation                                       │
│   8. proof-quality                                       │
│   9. quality-pass                                        │
└──────────────────────────────────────────────────────────┘
```

### Stage 1 — Blocking Angles

All five Stage 1 angles run independently against the exact target commit. If **any** Stage 1 angle returns `block`, review short-circuits (`short_circuit_on_block = true` in [`formalchem.toml`](../formalchem.toml)) and returns concrete, line-cited remediation items to the author.

| Angle | Rubric | Primary Focus |
|---|---|---|
| `correctness` | [`rubrics/correctness.md`](rubrics/correctness.md) | Proof completeness, forbidden constructs, theorem-vs-prose fidelity, vacuous premises, Lean totalization edge cases |
| `physical-faithfulness` | [`rubrics/physical-faithfulness.md`](rubrics/physical-faithfulness.md) | Dimensional and unit consistency, non-vacuous premise-structure witnesses, derivation vs hidden postulate, regime windows, falsification honesty |
| `reuse` | [`rubrics/reuse.md`](rubrics/reuse.md) | Reuse of Mathlib and core library abstractions (`Foundations/Premises.lean`, `ReactionNetwork`, `OpenSimplex`, `Units`) instead of duplicating definitions |
| `scope` | [`rubrics/scope.md`](rubrics/scope.md) | Alignment with claimed `roadmap/` topic or PR scope, three-zone ownership boundaries, unidirectional imports, statement hash-lock respect |
| `attribution` | [`rubrics/attribution.md`](rubrics/attribution.md) | Apache-2.0/MIT license compatibility, upstream evaluation and pinned-SHA attribution, honest external-work claims, public hygiene |

### Stage 2 — Advisory Angles

Stage 2 runs only after all five Stage 1 angles pass (`pass` or `pass_with_caveats`). Stage 2 findings do not block exploratory merges by themselves, though specific criteria—such as the `## Physical Scope` docstring (five-point format for premise-bearing modules) and the 800-line file ceiling—are enforced by `check_repo.py` and required on promotion to `Chemlib/` (see [`GOVERNANCE.md`](../GOVERNANCE.md)).

| Angle | Rubric | Primary Focus |
|---|---|---|
| `api-design` | [`rubrics/api-design.md`](rubrics/api-design.md) | Mathlib naming style, explicit/implicit binder ergonomics, `simp`/`ext` hygiene, cross-domain composability |
| `documentation` | [`rubrics/documentation.md`](rubrics/documentation.md) | Module header docstring, `## Physical Scope` section (five points for premise-bearing modules), primary citations, alignment with `formalization.yaml` and `DERIVATION.md` |
| `proof-quality` | [`rubrics/proof-quality.md`](rubrics/proof-quality.md) | File length (≤ 1,000 recommended; 1,500 hard ceiling in `Chemlib`), tactic robustness, avoiding build hotspots, linter readiness |
| `quality-pass` | [`rubrics/quality-pass.md`](rubrics/quality-pass.md) | Holistic synthesis, `ChemlibAlpha → Chemlib` promotion readiness, Mathlib upstreaming candidates |

---

## 2. Integration with `docs/SEMANTIC_AUDIT.md`

FormalChem maintains an append-only public registry of independent dual-blind semantic audits in [`docs/SEMANTIC_AUDIT.md`](../docs/SEMANTIC_AUDIT.md). Starting with rubric version `v0.5`:

1. **Dual-blind independence.** Every proved entry targeting a path listed in `dual_blind_required_for` (`Chemlib`, `Papers`, `Conjectures`) must undergo **two independent clean-room reviews from two distinct model families**, without cross-reading and without access to the author's drafting history (human domain-expert review may supplement, but does not waive, the two-model-family requirement for `Chemlib/` promotion). Open conjecture statements registered as `status: statement_audited` record their statement-audit evidence in the entry's `semantic_audit_record` field in `formalization.yaml` (and are not counted as proved `catalog_entry` rows in `docs/SEMANTIC_AUDIT.md`).
2. **Structured angle summary.** Each appended `SA-<entry_id>-v<n>` record includes `rubric_version: v0.5` and an `angles` summary mapping the five Stage 1 blocking dimensions (`correctness`, `physical_faithfulness`, `reuse`, `scope`, `attribution`) as specified in [`schema.yaml`](schema.yaml).
3. **Conservative joint reconciliation.**
   - Within a single independent review: any Stage 1 `block` maps to `needs_revision`; otherwise any `pass_with_caveats` maps to `verified_with_caveats`; otherwise all `pass` maps to `verified_faithful`.
   - Across two independent reviews: both individual verdicts are recorded verbatim, and the joint `verdict` is the stricter of the two under `needs_revision` > `verified_with_caveats` > `verified_faithful`.
4. **Append-only immutability.** Existing `SA-<entry_id>-v<k>` records are never edited in place. Remediated modules append a new `v<k+1>` record anchored to the updated commit SHA.

---

## 3. Clean-Room Local Reproduction for External Contributors

FormalChem holds **no API keys, tokens, or proprietary reviewer infrastructure** in this repository. External contributors can run identical clean-room reviews locally using their own preferred model CLI, local API client, or human domain peer review:

1. **Read the public manifest.** Parse [`formalchem.toml`](../formalchem.toml) to obtain `rubrics_dir`, `schema_file`, `stage1_blocking_angles`, `stage2_advisory_angles`, and `protected_paths`.
2. **Run machine checks first.** Verify compilation and static/kernel guards locally:
   ```bash
   bash scripts/build_all.sh
   python3 -B scripts/check_repo.py
   ```
3. **Assemble a clean-room context per angle.** For each Stage 1 angle in `review/rubrics/<angle>.md`, provide a fresh, zero-history review session with:
   - the exact rubric Markdown file (`review/rubrics/<angle>.md`),
   - the output format contract (`review/schema.yaml`),
   - the target commit SHA, diff, full target Lean file(s), and their direct internal dependency files, plus the matching `formalization.yaml` entry and relevant README/documentation.
4. **Short-circuit on `block`.** If any Stage 1 angle emits `verdict: block`, fix the cited findings first and re-run Stage 1 before running Stage 2 advisory angles.
5. **For dual-blind admission (`Chemlib`, `Papers`, `Conjectures`).** Repeat the Stage 1 clean-room pass with a second independent reviewer from a distinct model family (or an independent human domain expert) without exposing the first review's output, then reconcile both reports conservatively and include the resulting `SA-<entry_id>-v<n>` record in the pull request.

See [`schema.yaml`](schema.yaml) for the exact YAML structure expected from each angle report.
