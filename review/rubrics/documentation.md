# Review Rubric: Documentation

- **Stage**: 2 (Advisory — runs only after all Stage 1 blocking angles pass; `## Physical Scope` is mandatory for all library modules and five-point `## Physical Scope` is mandatory for premise-bearing modules)
- **Angle**: `documentation`
- **Rubric version**: `v0.5`
- **Output format**: [`../schema.yaml`](../schema.yaml)

## Purpose

Ensure that chemists, physicists, and Lean developers can read a module's top-level documentation, understand its physical regime and limitations without reverse-engineering proof terms, and trace every formal claim back to primary scientific literature and repository metadata.

---

## Checklist

- **`DOC-1` — Standard module header and copyright/license notice**
  - Modules targeting `Chemlib/` carry a Mathlib-compliant file header (`style.header` compatible, Apache-2.0 attribution) and a clear module docstring (`/-! ... -/`) stating the scientific scope and primary references.
- **`DOC-2` — Complete `## Physical Scope` docstring section**
  - Every library module must include a `## Physical Scope` section in its module docstring (`/-! ... -/`); every module defining a premise-bearing structure (suffix `*Assumptions`, `*Hypotheses`, `*Premise`, `*Regularity`, or listed in `catalog/premise_structures.yaml`) must cover all **five points** (see [`../../docs/ASSUMPTION_LEDGER.md`](../../docs/ASSUMPTION_LEDGER.md) and [`../../docs/GETTING_STARTED_TASKS.md`](../../docs/GETTING_STARTED_TASKS.md)):
    1. **Premise structure name and field summary** (local fields plus any inherited shared-base fields from `Foundations/Premises.lean`);
    2. **Physical idealizations encoded** (e.g., ideal solution, mean-field closure, single-site adsorption, Born–Oppenheimer separation);
    3. **Validity regime and dimensionless window** (explicit dimensionless parameter where one exists, or an explicit note when no independent dimensionless parameter exists);
    4. **Failure modes** (what breaks physically and mathematically when key premises are dropped);
    5. **Regime-independent results** (which algebraic or structural theorems hold outside the physical approximation window).
- **`DOC-3` — Primary references and exact correspondence**
  - Cite authoritative textbooks, IUPAC definitions, or peer-reviewed papers (with author, year, and section/equation numbers where applicable).
  - For `Papers/<Slug>/README.md` suites, verify the alignment table maps every source theorem (or named model result) to its Lean declaration and **states plainly what parts of the source are not formalized**.
- **`DOC-4` — Metadata and bilingual documentation alignment**
  - Check that `formalization.yaml` titles and descriptions match the module docstring without drift.
  - Where canonical English docs are updated (`docs/`, root docs), confirm corresponding `zh-CN` mirror updates are included or tracked as required by [`../../CONTRIBUTING.md`](../../CONTRIBUTING.md).
- **`DOC-5` — Declaration-level docstrings**
  - Public definitions, structures, structure fields, and main theorems carry concise `/-- ... -/` docstrings explaining physical meaning and sign/unit conventions.

---

## Verdict Criteria

- **`advisory`** (or **`pass`** / **`pass_with_caveats`**): Stage 2 advisory report. Mark missing or incomplete five-point `## Physical Scope` sections on premise-bearing modules as `major` because they fail `check_repo.py` and block `FormalChem → Chemlib` promotion under [`../../GOVERNANCE.md`](../../GOVERNANCE.md).

---

## Chemistry Formalization Examples

### Positive Example

A module docstring opens with the physical law and primary citation (e.g., Onsager 1931; Roothaan 1951), gives a structured five-point `## Physical Scope` subsection explicitly distinguishing finite-lattice real-orbital constraints from general continuum behavior, and documents sign conventions right beside the structure fields.

### Negative Example (Advisory Improvement)

A 400-line module defines a domain-semantic premise structure with eight fields, provides a one-line comment `/-! Kinetics module -/` with no `## Physical Scope` section, omits unit conventions ($k_B T$ vs $RT$), and leaves `Papers/<Slug>/README.md` silent about two theorems from the cited paper that were not formalized.
