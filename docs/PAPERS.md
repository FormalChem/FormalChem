# Formalized Papers and Frontier Conjectures

<sub>中文版：[`docs/zh-CN/PAPERS.md`](zh-CN/PAPERS.md) · the English page is canonical, and both pages are maintained in the same commit.</sub>

The companion papers, native derivation guides, frontier open-conjecture suites and comparator hard-theorem challenges have moved out of this core library into the dedicated companion repository:

> **`FormalChem/FormalChem-Research`** — accompanying papers (released PDFs with Zenodo DOIs and in-tree LaTeX), `DERIVATION.md` guides, open frontier conjecture suites, and comparator challenges.

This repository, `FormalChem/FormalChem`, is the open **core** chemistry formalization library: every registered entry is `kind: core_library`, `status: proved`, kernel-audited under the `standard_only` profile, and listed per theorem in [`PROOFS.md`](PROOFS.md).

## Where things are now

- **Core library proofs** (here): per-theorem index in [`PROOFS.md`](PROOFS.md); per-domain scope and assumptions in [`docs/domains/README.md`](domains/README.md).
- **Papers, conjectures, comparator challenges**: the companion repository `FormalChem-Research` (independent companion repository; its public URL is published there — expected at `https://github.com/FormalChem/FormalChem-Research`).
- **Frozen audit trail of the split**: the `SA-MIGRATION-RESEARCH-v1` record in [`SEMANTIC_AUDIT.md`](SEMANTIC_AUDIT.md) lists every transferred entry and record and locks the pre-split state. The full per-entry audit history of the transferred work is retained there verbatim.

## Three-layer structure

1. **`FormalChem/chemlib`** — strictly reviewed, stable upstream core library.
2. **`FormalChem/FormalChem`** (this repository) — open core chemistry formalization library.
3. **`FormalChem/FormalChem-Research`** — companion repository of accompanying papers and frontier public conjecture results.
