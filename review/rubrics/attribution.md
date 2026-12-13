# Review Rubric: Attribution

- **Stage**: 1 (Blocking — any `block` verdict short-circuits Stage 2)
- **Angle**: `attribution`
- **Rubric version**: `v0.5`
- **Output format**: [`../schema.yaml`](../schema.yaml)

## Purpose

Protect FormalChem's legal licensing integrity, academic provenance, honest representation of external research, and public repository hygiene.

---

## Checklist

- **`ATT-1` — License compatibility (Apache-2.0 / MIT only)**
  - All original contributions are compatible with FormalChem's Apache-2.0 license ([`../../LICENSE`](../../LICENSE)).
  - Any vendored, ported, or adapted third-party Lean code or data must come from an explicit **Apache-2.0** or **MIT** upstream repository. Reject code or datasets with unstated licenses, copyleft-incompatible terms, non-commercial restrictions (e.g., CC BY-NC), or AI-training restrictions.
- **`ATT-2` — Upstream provenance and pinned commit SHAs**
  - Any vendored or ported external code must record its upstream repository URL, exact pinned commit SHA, upstream license text, and file-by-file attribution map in an `ATTRIBUTION.md` or `NOTICE` file, and satisfy the upstream evaluation and independent reproduction policy in [`../../roadmap/ROADMAP.md`](../../roadmap/ROADMAP.md) and [`../../docs/AI-POLICY.md`](../../docs/AI-POLICY.md).
- **`ATT-3` — Honest status of external projects and preprints**
  - External Lean libraries, preprints, or reported theorems that have **not** been locally rebuilt and kernel-audited inside FormalChem must be cited strictly as "reported upstream" with zero implication of local verification.
  - Non-peer-reviewed preprints must be labeled as preprints, never described as peer-reviewed journal results.
  - Primary scientific sources (textbooks, journal articles, DOIs, section/equation numbers) must be cited accurately without fabricated references.
- **`ATT-4` — Public hygiene and redaction**
  - Zero private local filesystem paths, credentials, API tokens, private key blocks, internal thread links, unpublished private notes, or personally identifying operational metadata anywhere in the diff or added files.
  - Verify `scripts/check_repo.py` public hygiene checks pass and manually inspect prose for non-regex leaks (personal names, private workspace references, or internal process jargon).

---

## Verdict Criteria

- **`block`**: Any incompatible or unstated-license third-party code/dataset; unattributed copied/ported code missing pinned commit SHA and license notice; claiming an unverified external repository or preprint as locally verified or peer-reviewed; fabricated citations; or any private path, credential, token, or personal operational data leak.
- **`pass_with_caveats`**: Licensing and hygiene are completely clean, with minor citation improvements suggested (e.g., adding a specific section or equation number to an existing valid reference).
- **`pass`**: Clean Apache-2.0 provenance, accurate primary literature citations, honest upstream status framing, and spotless public hygiene.

---

## Chemistry Formalization Examples

### Positive Example (Pass)

A module formalizing the Flory–Huggins free energy cites Flory (*J. Chem. Phys.* 10, 1942) and Huggins (*J. Phys. Chem.* 46, 1942) with exact equation correspondences; a vendored third-party persistence proof library lives in its own `vendor/` directory with full Apache-2.0 license text, pinned upstream commit SHAs, and a file-by-file `ATTRIBUTION.md`.

### Negative Examples (Block)

1. **Unlicensed or restricted code ingestion**: Porting Lean lemmas from a public GitHub repository that has no `LICENSE` file, or incorporating benchmark problems from a CC BY-NC 4.0 dataset.
2. **Overstated upstream verification**: Writing in a module docstring or README that "an external DFT repository has already verified the continuum Hohenberg–Kohn theorem for FormalChem" without completing local reproduction and kernel auditing of a pinned commit.
3. **Public hygiene leak**: Leaving an absolute machine path, an API token, or internal private workflow notes inside a Lean comment or Markdown document.
