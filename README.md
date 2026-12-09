# FormalChem & ChemPaperLib

**FormalChem** is an open-source initiative to formalize the mathematical and theoretical foundations of chemistry—along with landmark papers and open conjectures across the chemical sciences—in **Lean 4** (built on top of Mathlib).

Its core reusable library is **`ChemPaperLib`**.

> **Status (`v0.0` — Architecture & Specification):** This initial release establishes the public repository structure, governance standards, axiom/megatheorem policy, and Milestone 1 formalization roadmap. Lean 4 source files for Milestone 1 are currently undergoing semantic statement auditing and proof development and will land in upcoming releases.

---

## Vision & Design Principles

Chemistry spans an extraordinary spectrum of formal mathematical structures—from stoichiometry, symmetry groups, and quantum mechanics to thermodynamics, statistical mechanics, chemical reaction network theory, electrochemistry, surface catalysis, and solid-state materials. While mathematics, computer science, and theoretical physics have rapidly built large-scale Lean 4 formalization ecosystems, **chemistry still lacks a unified, community-extensible formalization foundation**.

FormalChem synthesizes proven organizational patterns from leading Lean 4 scientific repositories:

- **Domain-modular core library (`ChemPaperLib/`)** — inspired by [PhysLean / Physlib](https://github.com/HEPLean/PhysLean), [Lean4PHYS](https://openreview.net/), and [google-deepmind/formal-papers](https://github.com/google-deepmind/formal-papers) (`PaperLib`).
- **Explicit separation of physical assumptions and mathematical theorems** — empirical approximations (e.g., ideal-solution assumptions, quasi-steady-state approximations, mean-field lateral interactions, Born–Oppenheimer separation) are encoded as explicit typed hypotheses (`ModelAssumptions`) rather than hidden premises.
- **Controlled `Megatheorems` registry** — following `formal-papers`, widely accepted upstream textbook theorems not yet in Mathlib may be isolated in `ChemPaperLib/Megatheorems/` with mandatory citations and systematic discharge tracking; new lemmas of a target paper may never be axiomatized.
- **Statements vs. Proofs separation (`Conjectures/`, `STATEMENTS.md`, `PROOFS.md`)** — inspired by [google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures).
- **Self-contained verification interfaces (`ComparatorChallenges/`)** — inspired by [openai/math](https://github.com/openai/math), enabling independent verification of headline theorems without hidden assumptions.

---

## Repository Architecture

```text
FormalChem/
├── README.md
├── LICENSE                          # Apache-2.0
├── CITATION.cff
├── AI-POLICY.md                     # Standards for AI-assisted formalization & semantic auditing
├── CONTRIBUTING.md
├── formalization.yaml               # Machine-readable catalog of papers, theorems, and status
├── STATEMENTS.md                    # Index of audited formal statements & open conjectures
├── PROOFS.md                        # Index of kernel-verified (zero-sorry) proofs
├── ChemPaperLib/                    # Core reusable Lean 4 chemistry library
│   ├── Foundations/                 # Elements, stoichiometry, conservation laws, chemical units (SI)
│   ├── Structure/                   # Molecular graphs, bonding, stereochemistry, point/space groups
│   ├── QuantumChemistry/            # Born–Oppenheimer, variational principles, HF/DFT theory, orbital symmetry
│   ├── Thermodynamics/              # Axiomatic thermodynamics, state functions, phase rule, dissipation
│   ├── StatisticalMechanics/        # Ensembles, partition functions, transition-state theory (TST)
│   ├── Kinetics/                    # Chemical reaction network theory (CRNT), mass-action & generalized kinetics
│   ├── SurfaceAndCatalysis/         # Adsorption isotherms, microkinetics, lateral interactions
│   ├── Electrochemistry/            # Nernst, Butler–Volmer, Marcus theory, electrocatalytic networks
│   ├── MaterialsAndSolidState/      # Crystal symmetry, band theory, convex hull stability, transport
│   ├── OrganicAndInorganic/         # Coordination/ligand field theory, orbital symmetry, polymer statistics
│   ├── Biochemistry/                # Flux balance analysis (FBA), metabolic & regulatory networks
│   ├── Dynamics/                    # Reusable ODE, Lyapunov, bounded-speed descent & Chetaev tools
│   ├── Megatheorems/                # Audited upstream textbook axioms pending upstream discharge
│   └── Meta/                        # Status tags and metadata annotations
├── Papers/                          # Per-paper zero-sorry Lean 4 formalizations & alignment notes
├── Conjectures/                     # Formalized open conjectures across chemistry
├── ComparatorChallenges/            # Self-contained verification targets for headline results
└── scripts/                         # CI checks: zero-sorry verification & `#print axioms` auditing
```

---

## Milestone 1 Targets (In Progress)

Milestone 1 builds the first verified vertical slice across `Kinetics`, `Thermodynamics`, `SurfaceAndCatalysis`, `Electrochemistry`, and `Dynamics`:

| ID | Track | Scope | Current Status |
|---|---|---|---|
| `M1-B1` | `Papers/DeficiencyTheory` | Feinberg Deficiency Zero & Deficiency One Theorems in Lean 4 | `in_progress` (statement drafting & audit) |
| `M1-B2` | `Papers/ComplexBalancedGAC` | Complex-Balanced Global Attractor Conjecture (multi-linkage Wiuf 2026 formalization + general complex-balanced GAC bridging weakly reversible persistence) | `in_progress` (statement drafting & audit) |
| `M1-A1` | `Papers/ElectrocatalysisHER_OER` | Non-equilibrium steady-state uniqueness, global convergence, and polarization monotonicity for surface-site-conserved HER (Volmer–Heyrovsky–Tafel) & 4-step OER microkinetics | `in_progress` (statement drafting & audit) |
| `M1-A2` | `Papers/FrumkinMultistationarity` | Non-mass-action Frumkin/Temkin lateral-interaction surface networks: sufficient conditions for hysteresis-free global stability & certified saddle-node multistationarity witnesses | `in_progress` (statement drafting & audit) |

---

## License

Released under the **Apache License 2.0** (see [LICENSE](LICENSE)) to ensure broad compatibility with upstream Lean 4 / Mathlib and open scientific formalization ecosystems.
