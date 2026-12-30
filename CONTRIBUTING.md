# Contributing to FormalChem

> 中文版：[`docs/zh-CN/CONTRIBUTING.md`](docs/zh-CN/CONTRIBUTING.md)。英文页为准；两页在同一次提交内维护。

FormalChem welcomes contributions from chemists, Lean users, tooling authors, and AI coding
agents. The bar is integrity, not credentials: a precise statement with honest assumptions is a
contribution even before its proof exists. Human researchers and AI-assisted contributors are
held to the exact same verification, review, and attribution standards — there are no privileged
shortcuts around CI or independent review.

## Start here

**[`start.md`](start.md)** is the full, zero-credential walkthrough: it takes you from picking a
target through writing Lean, kernel-checking it, running the clean-room self-review, opening a
pull request, and promoting a stable result into the audited core library. Read it first.

The one-line version (`FormalChem/chemlib@v0.5.0` is already published; `FormalChem.*` is available
on `FormalChem/FormalChem:main` once the `v0.5` two-repository split merges to `main`, and
`FormalChem/FormalChem@v0.5.0` takes effect once tagged):

```bash
git clone https://github.com/FormalChem/FormalChem.git && cd FormalChem
lake exe cache get
lake build FormalChem
python3 -B scripts/check_repo.py
```

## Where to go next

- **[`start.md`](start.md)** — the end-to-end contributor guide (task pools, standards, verification, promotion).
- **[`GOVERNANCE.md`](GOVERNANCE.md)** — roles, the three-zone ownership model, and the seven criteria for promotion into [`FormalChem/chemlib`](https://github.com/FormalChem/chemlib).
- **[`DECISION_MAKING.md`](DECISION_MAKING.md)** — decision tiers, lazy-consensus windows, and who can merge what.
- **[`review/README.md`](review/README.md)** — the two-stage short-circuit adversarial review system and how to run it locally.
- **[`docs/AI-POLICY.md`](docs/AI-POLICY.md)** — the integrity rules for AI-assisted formalization; written to be executed, not interpreted.
- **[`docs/GETTING_STARTED_TASKS.md`](docs/GETTING_STARTED_TASKS.md)** — concrete, ready-to-claim tasks across six tracks.

## Two rules that hold everywhere

1. **Zero `sorry`, standard axioms only.** Every proved entry compiles with no `sorry` and no
   axiom beyond `standard_only` (`propext`, `Classical.choice`, `Quot.sound`). None of `admit`,
   `unsafe`, `implemented_by`, `native_decide`, `import all`, `@[csimp]`, or `@[extern]` appears.
2. **Nothing is "verified" until the checks pass.** No result is described as verified until
   `python3 -B scripts/check_repo.py` passes with axiom checking enabled, and generating a proof
   is never a substitute for independent semantic review of its statement.

## Premise structures and `## Physical Scope`

Physical hypotheses must always appear explicitly in theorem types or typed domain-semantic
premise structures (registered in `catalog/premise_structures.yaml`), never hidden inside
definitions. Declare a new domain-semantic premise structure (for example `<Topic>Model` or
`<Topic>Assumptions`) **only when** at least one of the following holds:

1. substantive theorems or core definitions in the module consume it directly (explicitly or via
   `variable`),
2. a downstream module imports, extends, or composes it, or
3. it packages coupled physical equations, balance laws, or regularity predicates defining a
   nontrivial feasible domain.

When theorems only need a few independent scalar positivity or domain conditions (`0 < x`), place
them directly in theorem signatures or reuse `Chemlib.Foundations.Premises` — do not add a
boilerplate premise wrapper paired only with a forwarding bridge. Every premise structure that is
declared must carry a same-file public zero-argument non-vacuity witness, and every library
module must carry a `## Physical Scope` module docstring section (with all five required points
for premise-bearing modules).

If you are an AI agent, follow [`docs/AI-POLICY.md`](docs/AI-POLICY.md) exactly, and remember that
your own self-review summary is a pre-PR self-check — it does not waive the repository's
independent review or a human maintainer's merge authority over protected paths.
