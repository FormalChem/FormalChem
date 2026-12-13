# Migration to v0.5.0 (platform repository)

`v0.5.0` splits the former single `ChemPaperLib` library into **two live repositories** with
distinct namespaces and trust models:

| `v0.4.0` | `v0.5.0` | Namespace | Repository |
|---|---|---|---|
| `ChemPaperLib.*` (136 audited core modules) | `Chemlib.*` | `Chemlib.<Domain>.<Module>` | [`FormalChem/chemlib`](https://github.com/FormalChem/chemlib) |
| `ChemPaperLib.*` (385 incubation modules) | `FormalChem.*` | `FormalChem.<Domain>.<Module>` | [`FormalChem/FormalChem`](https://github.com/FormalChem/FormalChem) |

`FormalChem/chemlib@v0.5.0` is published and live. For this platform repository, `FormalChem.*`
becomes available on `rev = "main"` once the `v0.5` two-repository split merges into `main`, and
`FormalChem/FormalChem@v0.5.0` takes effect once the platform release tag is cut. Every former `ChemPaperLib.*` name maps to exactly one of the two repositories. The authoritative,
machine-readable maps are [`catalog/v05_module_map.json`](../catalog/v05_module_map.json) and
[`catalog/v05_fqn_map.json`](../catalog/v05_fqn_map.json); the two repositories ship the exact
same byte-for-byte files. Do not migrate by string-prefix substitution — see
[Why prefix substitution is wrong](#5-why-prefix-substitution-is-wrong).

---

## 1. The `v0.4.0` reproducibility anchor

The `v0.4.0` layout is frozen at the immutable annotated tag `FormalChem/FormalChem@v0.4.0`
(commit `5909cfa1`). Every already-published result that cites `ChemPaperLib.*` stays reproducible
against that tag forever — nothing in `v0.4.0` is rewritten or deleted. If you only need to
reproduce an existing result, pin `v0.4.0` and stop here. Migrate only when you want the lighter
core dependency or the ongoing `v0.5.x` line.

---

## 2. Which repository do you depend on?

Most downstream consumers only need the audited core, [`FormalChem/chemlib`](https://github.com/FormalChem/chemlib),
which depends on `mathlib` alone and pulls in none of the incubation platform:

```toml
[[require]]
name = "chemlib"
git = "https://github.com/FormalChem/chemlib.git"
rev = "v0.5.0"
```

Add this platform repository only if you consume incubation modules (`FormalChem.*`), paper
suites, or conjectures that have not been promoted into the core (available on `rev = "main"`
once the `v0.5` two-repository split merges into `main`; pin `rev = "v0.5.0"` once the platform
release tag is cut):

```toml
[[require]]
name = "chemlib"
git = "https://github.com/FormalChem/chemlib.git"
rev = "v0.5.0"

[[require]]
name = "formalchem"
git = "https://github.com/FormalChem/FormalChem.git"
rev = "v0.5.0"
```

Then refresh the lock file and re-resolve:

```bash
lake update chemlib
lake exe cache get
lake build
```

---

## 3. Rewrite imports and names

### The 21 mixed-domain aggregator files are gone

`v0.4.0` shipped 21 mixed-domain aggregator files (for example a single `ChemPaperLib/Foundations.lean`
re-exporting a domain). All 21 are removed in `v0.5.0`: 20 of them were mixed-domain and none was
imported internally. Both repositories now use an intentionally empty root facade
(`Chemlib.lean` / `FormalChem.lean`) driven by authoritative globs, so you import the specific
module you need directly:

```lean
-- v0.4.0
import ChemPaperLib.Foundations            -- aggregator, removed

-- v0.5.0
import Chemlib.Foundations.Units            -- audited core module
import FormalChem.Thermodynamics.Thermochemistry  -- incubation module, built on the core
```

### Deterministic rewrite rules

Apply these in order, driven by the two JSON maps — never by blanket find-and-replace:

1. **`import`** — `import ChemPaperLib.<D>.<M>` becomes `import Chemlib.<D>.<M>` or
   `import FormalChem.<D>.<M>`, as `v05_module_map.json` dictates for that module.
2. **`namespace` / `end`** — rewrite to the target root (`Chemlib` or `FormalChem`) of the file's
   own module.
3. **`open`** — `open ChemPaperLib.<D>` rewrites to the root of the `<D>` module actually imported;
   if one file opens a domain across both roots, expand to `open Chemlib.<D> FormalChem.<D>`.
4. **Fully qualified identifiers** — rewrite every `ChemPaperLib.*` fully qualified name exactly as
   `v05_fqn_map.json` specifies.
5. **Cross-root relative identifiers** — an identifier that relied on an omitted `ChemPaperLib.`
   prefix to reach a sibling domain must be qualified explicitly. For example, a `FormalChem.*`
   file that referenced `Foundations.Stoichiometry.*` must now write
   `Chemlib.Foundations.Stoichiometry.*`, because that target constant moved to the core while the
   referencing file stayed in the platform.

---

## 4. The name maps

### `catalog/v05_module_map.json` (schema v2)

Schema v2 groups entries under `modules`, `non_lean_files`, and `directories`, and records the
compatibility tag (`v0.4.0`) separately from the exact commit the maps were generated from.

```json
{
  "schema_version": 2,
  "compat_tag": "v0.4.0",
  "compat_commit": "5909cfa1a940b5944c52801f36e5186652f9ab70",
  "repos": {
    "chemlib": "https://github.com/FormalChem/chemlib",
    "formalchem": "https://github.com/FormalChem/FormalChem"
  },
  "modules": {
    "ChemPaperLib/Electrochemistry/ButlerVolmer.lean": {
      "repo": "chemlib",
      "old_module": "ChemPaperLib.Electrochemistry.ButlerVolmer",
      "new_module": "Chemlib.Electrochemistry.ButlerVolmer",
      "new_path": "Chemlib/Electrochemistry/ButlerVolmer.lean"
    },
    "ChemPaperLib/Thermodynamics/Thermochemistry.lean": {
      "repo": "formalchem",
      "old_module": "ChemPaperLib.Thermodynamics.Thermochemistry",
      "new_module": "FormalChem.Thermodynamics.Thermochemistry",
      "new_path": "FormalChem/Thermodynamics/Thermochemistry.lean"
    }
  }
}
```

### `catalog/v05_fqn_map.json`

Keyed by the old fully qualified name, preserving the existing keys `new_fqn`, `old_module`, and
`new_module`, and adding `target_repo`. The two worked examples below are verified against the
published source trees:

```json
{
  "ChemPaperLib.Electrochemistry.bv_ratio": {
    "new_fqn": "Chemlib.Electrochemistry.bv_ratio",
    "old_module": "ChemPaperLib.Electrochemistry.ButlerVolmer",
    "new_module": "Chemlib.Electrochemistry.ButlerVolmer",
    "target_repo": "chemlib"
  },
  "ChemPaperLib.Thermodynamics.Thermochemistry.hess_sum": {
    "new_fqn": "FormalChem.Thermodynamics.Thermochemistry.hess_sum",
    "old_module": "ChemPaperLib.Thermodynamics.Thermochemistry",
    "new_module": "FormalChem.Thermodynamics.Thermochemistry",
    "target_repo": "formalchem"
  }
}
```

The first example promotes to the audited core; the second stays in this incubation platform. The
pair shows why both maps are needed: the module map tells you which repository a file lands in, and
the FQN map tells you the new name of each declaration regardless of which module defines it.

---

## 5. Why prefix substitution is wrong

A declaration's fully qualified name is not always `<its module>.<name>`. Where a `namespace`
omits the file-name segment, the name is shorter than the module path. **43 registered core
declarations across 8 modules** have a fully qualified name that is not prefixed by its defining
module. Two verified cases:

- `ChemPaperLib.Electrochemistry.bv_ratio` is the theorem `bv_ratio`, declared under
  `namespace Chemlib.Electrochemistry` inside the module `Chemlib.Electrochemistry.ButlerVolmer`,
  so its name omits the `ButlerVolmer` segment. It maps to `Chemlib.Electrochemistry.bv_ratio`,
  in the **core** repository.
- `ChemPaperLib.Thermodynamics.Thermochemistry.hess_sum` is the theorem `hess_sum`, declared under
  `namespace FormalChem.Thermodynamics.Thermochemistry` inside the module of the same name, which
  `import`s `Chemlib.Foundations.Stoichiometry` from the core. It maps to
  `FormalChem.Thermodynamics.Thermochemistry.hess_sum`, in **this platform** repository.

A blanket `ChemPaperLib → Chemlib` prefix replacement would both miss the shortened names and
misclassify declarations that move to the platform rather than the core. Always drive the rewrite
from `v05_fqn_map.json`, which was generated by resolving each declaration's real defining module
in the Lean `v4.36.0` environment, then verified against the target environment.

---

## 6. Verify the result

```bash
lake build FormalChem
bash scripts/build_all.sh
python3 -B scripts/check_repo.py
```

A clean build and a `check_repo.py` pass confirm that imports resolve, no cross-layer import was
introduced, the two repositories hold no module at the same relative path, every registered
`proved` declaration (8,762 declarations across 400 entries) verifies with the `standard_only`
axiom profile, and every `statement_audited` declaration (18 declarations across 8 entries,
`axiom_profile: pending_proof`) exists in its declared module. The full migration continuity record
— the preserved audit history and the `SA-MIGRATION-v05` anchor — is in
[`docs/SEMANTIC_AUDIT.md`](SEMANTIC_AUDIT.md).
