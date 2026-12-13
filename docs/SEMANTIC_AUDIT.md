# Semantic Audit Registry

> 中文版： [`zh-CN/SEMANTIC_AUDIT.md`](zh-CN/SEMANTIC_AUDIT.md)。英文页为准；两页在同一次提交内维护。

Lean's kernel verifies that a proof inhabits a type; it cannot verify that the type faithfully represents the intended chemistry or physics. This registry is FormalChem's public, append-only record of independent dual-model semantic audits for Tier-0 `proved` entries in [`formalization.yaml`](../formalization.yaml), complementing the kernel audit described in [`verification.md`](verification.md) and the integrity policy in [`AI-POLICY.md`](../AI-POLICY.md).

## Architecture, Versioning, and Staleness Rules

1. **Two distinct record kinds (`audit_kind`)**:
   - `catalog_entry`: audits a registered `status: proved` entry in [`formalization.yaml`](../formalization.yaml). Only `catalog_entry` records count toward the Tier-0 `proved` coverage numerator and denominator.
   - `infrastructure_module`: audits an unregistered foundational dependency module (`entry_id: null`, e.g., `ChemPaperLib/Foundations/Premises.lean`). Infrastructure records live in their own section at the end of this document and are **never** counted in the `proved` coverage numerator or denominator.
2. **Append-only versioning (`record_id`)**:
   - Catalog records use `SA-<entry_id>-v<n>` and infrastructure records use `SA-INFRA-<Module>-v<n>`. Existing records are **never edited in place**.
   - Each record's `derived_status` (`current`, `stale`, or `superseded`) is a derived view defined against a target commit `HEAD` and the append log: any older version `v<k>` (`k < n`) derives `superseded`; the latest version `v<n>` derives `stale` if either staleness condition triggers, and `current` otherwise. The `derived_status` column and Coverage Summary below are **static Markdown snapshots evaluated at `77c4469cf3285981e6071408a87be529886de6ec`** (`scripts/check_repo.py` does not parse this file or recompute these fields in CI); they must be recomputed whenever a PR modifies any path in `watched_files`, changes `verified_declarations` in `formalization.yaml` for an audited entry, or appends a new `v<n>` record.
3. **Dual-condition staleness invalidation rules**:
   - Under these rules, a latest record becomes `stale` (and is removed from the `current` passing numerator upon recomputation) if **either**:
     1. **Watched-file diff**: `git diff --name-only <audited_commit>..HEAD -- <watched_files>` is non-empty; **or**
     2. **Declaration-set drift** (mandatory for `catalog_entry`): the entry's `verified_declarations` fully qualified name (FQN) set in `formalization.yaml` at `HEAD` differs by any addition, deletion, or rename from the record's frozen `audited_declarations` snapshot.
   - **Snapshot non-staleness check (at `77c4469c`)**: Across the 16 remaining `v1` catalog records and `SA-INFRA-Premises-v1` (anchored at `9708f5725fdf3bb79ce22c5a1eb7e00e973fd4da`), `git diff --name-only 9708f5725fdf3bb79ce22c5a1eb7e00e973fd4da..77c4469cf3285981e6071408a87be529886de6ec -- <watched_files>` is empty and every `verified_declarations` set in `formalization.yaml` at `77c4469c` matches `audited_declarations` verbatim. The 5 entries whose `v1` records either flagged `needs_revision` (`M4-W1-SpinHalf`, whose catalog title and bilingual domain summary rows were corrected in PR #66) or became `stale` solely because `docs/domains.md` changed (`M2-GibbsPhaseRule`, `M4-W2-HammettEquation`, `M3-Chromatography`, `M4-W5-HenryLaw`) have appended independent dual-blind `v2` records anchored at `77c4469cf3285981e6071408a87be529886de6ec` (with zero overlap on `watched_files` and zero declaration drift). Therefore all 21 latest catalog records (16 `v1` + 5 `v2`) and `SA-INFRA-Premises-v1` have `derived_status: current` at `77c4469c`, and the 5 preserved historical `v1` records derive `superseded`.
4. **Dual-blind reconciliation and read-only audit boundary**:
   - Every audited object was reviewed independently without cross-reading by two heterogeneous models (**Claude Opus 5.5** and **GPT-6.2-Astra**) at its recorded `audited_commit` (`9708f5725fdf3bb79ce22c5a1eb7e00e973fd4da` for `v1` records; `77c4469cf3285981e6071408a87be529886de6ec` for the appended `v2` records).
   - Each record prints both individual verdicts verbatim (`auditors.claude_opus_5_5`, `auditors.gpt_6_2_astra`) and computes the conservative joint `verdict` as the stricter of the two (`needs_revision` > `verified_with_caveats` > `verified_faithful`).
   - For the 21 registered `catalog_entry` records, the `standard_only` axiom profile is certified by repository CI on `audited_commit` (`scripts/check_repo.py` → `scripts/verify_axioms.sh`). None of the blind semantic review sessions rebuilt the project or re-ran `scripts/verify_axioms.sh`; in addition, during the pilot batch (5 entries + `Foundations/Premises.lean`), the GPT-6.2-Astra session ran read-only `lean --stdin` `#print axioms` queries over each target and a `Lean.collectAxioms` scan across all 108 constants in the `ChemPaperLib.Foundations.Premises` namespace (all 6 invocations exited `0` with axiom union `{propext, Classical.choice, Quot.sound}`).

## Coverage Summary

The Tier-0 priority roster comprises **39 deduplicated `proved` catalog entries**: **14** Group A high-citation hubs, **12** Group B companion-paper conjecture suites (matching [`PAPERS.md`](../PAPERS.md)), and **13** Group C representative physical laws. Only latest records with `scope: full_registered_decls`, `verdict ∈ {verified_faithful, verified_with_caveats}`, and `derived_status: current` count toward the passing numerator.

| Metric | Count | Share of Tier-0 (39) | Notes |
|---|---:|---:|---|
| Tier-0 deduplicated `proved` denominator | **39** | 100.0% | 14 Group A + 12 Group B + 13 Group C |
| `current` passing (`full_registered_decls`, non-stale at `77c4469c`) | **21** | **53.8%** | **6** `verified_faithful` + **15** `verified_with_caveats` |
| `needs_revision` (current, excluded from passing numerator) | **0** | 0.0% | `SA-M4-W1-SpinHalf-v1` resolved by PR #66 & superseded by `SA-M4-W1-SpinHalf-v2` |
| `pending` (Tier-0 remaining) | **18** | 46.2% | Listed in the pending table below |
| `partial_scope` | **0** | 0.0% | None |
| `stale` | **0** | 0.0% | Zero watched-file or declaration-set drift across all 22 current records at `77c4469c` |
| `superseded` | **5** | — | Preserved historical `v1` records (`M4-W1-SpinHalf`, `M2-GibbsPhaseRule`, `M4-W2-HammettEquation`, `M3-Chromatography`, `M4-W5-HenryLaw`) |
| Total registered declarations audited (21 distinct catalog entries) | **467** | — | 100% FQN-matched to `formalization.yaml` at `77c4469c` |
| Infrastructure module records (excluded from `proved` ratio) | **1** | — | `SA-INFRA-Premises-v1` (`verified_faithful`, `current`, 12 top-level declarations) |

> **Resolved finding (`SA-M4-W1-SpinHalf-v1` → [`SA-M4-W1-SpinHalf-v2`](#sa-m4-w1-spinhalf-v2))**: The sole `v1` `needs_revision` finding on `M4-W1-SpinHalf` (where `formalization.yaml` and `docs/domains.md` previously described the Bloch-sphere map as a *bijection* and referenced *directional spectra*) was resolved in PR #66 by aligning the catalog title and bilingual domain summary rows with the proved statements (`coordinate-axis spectra` for `k : Fin 3` and `Bloch-sphere surjection` via `bloch_sphere_surjective`). Both independent auditors re-verified the entry at `77c4469c` as `verified_faithful`, superseding [`SA-M4-W1-SpinHalf-v1`](#sa-m4-w1-spinhalf-v1) and raising `current` Tier-0 passing coverage to **21 / 39 (53.8%)** with **0** current `needs_revision`.

## Master Index of Audited Tier-0 Catalog Entries (21)

| Record ID | Entry ID | Group | Module / Path | Decls | Claude Opus 5.5 | GPT-6.2-Astra | Joint Verdict | Derived Status |
|---|---|---|---|---:|---|---|---|---|
| [`SA-M1-Network-v1`](#sa-m1-network-v1) | `M1-Network` | Group A (Hub) | `ChemPaperLib/Kinetics/Network.lean` | 8 | `verified_faithful` | `verified_with_caveats` | **`verified_with_caveats`** | `current` |
| [`SA-M1-MassAction-v1`](#sa-m1-massaction-v1) | `M1-MassAction` | Group A (Hub) | `ChemPaperLib/Kinetics/MassAction.lean` | 4 | `verified_faithful` | `verified_with_caveats` | **`verified_with_caveats`** | `current` |
| [`SA-M1-Flow-v1`](#sa-m1-flow-v1) | `M1-Flow` | Group A (Hub) | `ChemPaperLib/Dynamics/Flow.lean` | 2 | `verified_with_caveats` | `verified_with_caveats` | **`verified_with_caveats`** | `current` |
| [`SA-M4-W1-Equipartition-v1`](#sa-m4-w1-equipartition-v1) | `M4-W1-Equipartition` | Group A (Hub) | `ChemPaperLib/StatisticalMechanics/Equipartition.lean` | 16 | `verified_faithful` | `verified_faithful` | **`verified_faithful`** | `current` |
| [`SA-M3-BoltzmannGibbs-v1`](#sa-m3-boltzmanngibbs-v1) | `M3-BoltzmannGibbs` | Group A (Hub) | `ChemPaperLib/StatisticalMechanics/BoltzmannGibbs.lean` | 18 | `verified_faithful` | `verified_with_caveats` | **`verified_with_caveats`** | `current` |
| [`SA-M4-W1-ArrheniusLaw-v1`](#sa-m4-w1-arrheniuslaw-v1) | `M4-W1-ArrheniusLaw` | Group A (Hub) | `ChemPaperLib/Kinetics/ArrheniusLaw.lean` | 24 | `verified_with_caveats` | `verified_with_caveats` | **`verified_with_caveats`** | `current` |
| [`SA-M1-A3-v1`](#sa-m1-a3-v1) | `M1-A3` | Group A (Hub) | `ChemPaperLib/Thermodynamics/OpenThermodynamics.lean` | 8 | `verified_faithful` | `verified_faithful` | **`verified_faithful`** | `current` |
| [`SA-M4-W5-ScalarFlows-v1`](#sa-m4-w5-scalarflows-v1) | `M4-W5-ScalarFlows` | Group A (Hub) | `ChemPaperLib/Dynamics/ScalarFlows.lean` | 16 | `verified_faithful` | `verified_with_caveats` | **`verified_with_caveats`** | `current` |
| [`SA-M4-W1-SpinHalf-v2`](#sa-m4-w1-spinhalf-v2) | `M4-W1-SpinHalf` | Group A (Hub) | `ChemPaperLib/QuantumChemistry/SpinHalf.lean` | 16 | `verified_faithful` | `verified_faithful` | **`verified_faithful`** | `current` |
| [`SA-M4-W1-LangmuirIsotherm-v1`](#sa-m4-w1-langmuirisotherm-v1) | `M4-W1-LangmuirIsotherm` | Group A (Hub) | `ChemPaperLib/SurfaceAndCatalysis/LangmuirIsotherm.lean` | 25 | `verified_with_caveats` | `verified_with_caveats` | **`verified_with_caveats`** | `current` |
| [`SA-M3-MolecularGraph-v1`](#sa-m3-moleculargraph-v1) | `M3-MolecularGraph` | Group A (Hub) | `ChemPaperLib/Structure/MolecularGraph.lean` | 11 | `verified_with_caveats` | `verified_with_caveats` | **`verified_with_caveats`** | `current` |
| [`SA-Conjecture-UniversalIonization-v1`](#sa-conjecture-universalionization-v1) | `Conjecture-UniversalIonization` | Group B (Companion Paper) | `Conjectures/UniversalIonization` | 62 | `verified_faithful` | `verified_with_caveats` | **`verified_with_caveats`** | `current` |
| [`SA-Conjecture-ElectrocatalysisGlobalLimits-v1`](#sa-conjecture-electrocatalysisgloballimits-v1) | `Conjecture-ElectrocatalysisGlobalLimits` | Group B (Companion Paper) | `Conjectures/ElectrocatalysisGlobalLimits` | 51 | `verified_faithful` | `verified_with_caveats` | **`verified_with_caveats`** | `current` |
| [`SA-Conjecture-LowerEndotacticPersistence-v1`](#sa-conjecture-lowerendotacticpersistence-v1) | `Conjecture-LowerEndotacticPersistence` | Group B (Companion Paper) | `Conjectures/LowerEndotacticPersistence` | 14 | `verified_faithful` | `verified_faithful` | **`verified_faithful`** | `current` |
| [`SA-Conjecture-PerdewSun-ExactExchangeBound-v1`](#sa-conjecture-perdewsun-exactexchangebound-v1) | `Conjecture-PerdewSun-ExactExchangeBound` | Group B (Companion Paper) | `Conjectures/PerdewSunFx` | 61 | `verified_faithful` | `verified_with_caveats` | **`verified_with_caveats`** | `current` |
| [`SA-M4-W1-NernstEquation-v1`](#sa-m4-w1-nernstequation-v1) | `M4-W1-NernstEquation` | Group C (Physical Law) | `ChemPaperLib/Electrochemistry/NernstEquation.lean` | 23 | `verified_with_caveats` | `verified_with_caveats` | **`verified_with_caveats`** | `current` |
| [`SA-M5-W25-ThermalDesorption-v1`](#sa-m5-w25-thermaldesorption-v1) | `M5-W25-ThermalDesorption` | Group C (Physical Law) | `ChemPaperLib/SurfaceAndCatalysis/ThermalDesorption.lean` | 40 | `verified_with_caveats` | `verified_with_caveats` | **`verified_with_caveats`** | `current` |
| [`SA-M2-GibbsPhaseRule-v2`](#sa-m2-gibbsphaserule-v2) | `M2-GibbsPhaseRule` | Group C (Physical Law) | `ChemPaperLib/Thermodynamics/GibbsPhaseRule.lean` | 17 | `verified_faithful` | `verified_faithful` | **`verified_faithful`** | `current` |
| [`SA-M4-W2-HammettEquation-v2`](#sa-m4-w2-hammettequation-v2) | `M4-W2-HammettEquation` | Group C (Physical Law) | `ChemPaperLib/OrganicAndInorganic/HammettEquation.lean` | 16 | `verified_with_caveats` | `verified_with_caveats` | **`verified_with_caveats`** | `current` |
| [`SA-M3-Chromatography-v2`](#sa-m3-chromatography-v2) | `M3-Chromatography` | Group C (Physical Law) | `ChemPaperLib/AnalyticalChemistry/Chromatography.lean` | 19 | `verified_faithful` | `verified_faithful` | **`verified_faithful`** | `current` |
| [`SA-M4-W5-HenryLaw-v2`](#sa-m4-w5-henrylaw-v2) | `M4-W5-HenryLaw` | Group C (Physical Law) | `ChemPaperLib/ChemicalEngineering/HenryLaw.lean` | 16 | `verified_with_caveats` | `verified_with_caveats` | **`verified_with_caveats`** | `current` |

### Preserved Historical `superseded` Records (5)

Per the append-only invariant, the five `v1` records below remain byte-for-byte intact in the append log (retaining their original `9708f572` snapshot YAML) and derive `superseded` at `77c4469c`:

| Historical Record | Entry ID | `v1` Verdict | Superseded By | Reason |
|---|---|---|---|---|
| [`SA-M4-W1-SpinHalf-v1`](#sa-m4-w1-spinhalf-v1) | `M4-W1-SpinHalf` | `needs_revision` | [`SA-M4-W1-SpinHalf-v2`](#sa-m4-w1-spinhalf-v2) | Catalog title & domain summary fixed in PR #66; re-audited at `77c4469c` |
| [`SA-M2-GibbsPhaseRule-v1`](#sa-m2-gibbsphaserule-v1) | `M2-GibbsPhaseRule` | `verified_faithful` | [`SA-M2-GibbsPhaseRule-v2`](#sa-m2-gibbsphaserule-v2) | `v1` watched global `docs/domains.md`; refreshed at `77c4469c` |
| [`SA-M4-W2-HammettEquation-v1`](#sa-m4-w2-hammettequation-v1) | `M4-W2-HammettEquation` | `verified_with_caveats` | [`SA-M4-W2-HammettEquation-v2`](#sa-m4-w2-hammettequation-v2) | `v1` watched global `docs/domains.md`; refreshed at `77c4469c` |
| [`SA-M3-Chromatography-v1`](#sa-m3-chromatography-v1) | `M3-Chromatography` | `verified_faithful` | [`SA-M3-Chromatography-v2`](#sa-m3-chromatography-v2) | `v1` watched global `docs/domains.md`; refreshed at `77c4469c` |
| [`SA-M4-W5-HenryLaw-v1`](#sa-m4-w5-henrylaw-v1) | `M4-W5-HenryLaw` | `verified_with_caveats` | [`SA-M4-W5-HenryLaw-v2`](#sa-m4-w5-henrylaw-v2) | `v1` watched global `docs/domains.md`; refreshed at `77c4469c` |

## Pending Tier-0 Catalog Entries (18)

The remaining 18 Tier-0 `proved` entries have not yet undergone dual-model blind semantic audit and remain `pending` (`待核定`).

| # | Entry ID | Group | Domain | Path | Decls | Status |
|---:|---|---|---|---|---:|---|
| 1 | `M2-GibbsDuhem` | Group A (Hub) | `Thermodynamics` | `ChemPaperLib/Thermodynamics/GibbsDuhem.lean` | 7 | `pending` |
| 2 | `M2-Stoichiometry` | Group A (Hub) | `Foundations` | `ChemPaperLib/Foundations/Stoichiometry.lean` | 15 | `pending` |
| 3 | `M4-W5-MicrocanonicalEnsemble` | Group A (Hub) | `StatisticalMechanics` | `ChemPaperLib/StatisticalMechanics/MicrocanonicalEnsemble.lean` | 16 | `pending` |
| 4 | `Conjecture-LJ8-GlobalOptimality` | Group B (Companion Paper) | `Structure` | `Conjectures/LJ8GlobalMin` | 78 | `pending` |
| 5 | `Conjecture-Be-IonizationBound` | Group B (Companion Paper) | `QuantumChemistry` | `Conjectures/BeIonization` | 23 | `pending` |
| 6 | `Conjecture-Muller-AtomicQ2-PowerThreshold` | Group B (Companion Paper) | `QuantumChemistry` | `Conjectures/MullerQ2Atomic` | 149 | `pending` |
| 7 | `Conjecture-2DLJ5to7-GlobalOptimality` | Group B (Companion Paper) | `Structure` | `Conjectures/MorseAnd2DLJ` | 106 | `pending` |
| 8 | `Conjecture-CatalysisHopf-ERK` | Group B (Companion Paper) | `Kinetics` | `Conjectures/CatalysisHopfERK` | 102 | `pending` |
| 9 | `Conjecture-PhaseEq-NRTL-Wilson` | Group B (Companion Paper) | `Thermodynamics` | `Conjectures/PhaseEqThermo` | 106 | `pending` |
| 10 | `Conjecture-FancherHorowitz-TUR` | Group B (Companion Paper) | `StatisticalMechanics` | `Conjectures/FancherHorowitz` | 63 | `pending` |
| 11 | `Conjecture-Mohar-MedianEigenvalues` | Group B (Companion Paper) | `Structure` | `Conjectures/Mohar` | 64 | `pending` |
| 12 | `M5-W34-ClapeyronEquation` | Group C (Physical Law) | `Thermodynamics` | `ChemPaperLib/Thermodynamics/ClapeyronEquation.lean` | 15 | `pending` |
| 13 | `M5-W34-VanTHoffEquation` | Group C (Physical Law) | `Thermodynamics` | `ChemPaperLib/Thermodynamics/VanTHoffEquation.lean` | 13 | `pending` |
| 14 | `M4-W5-DulongPetit` | Group C (Physical Law) | `MaterialsAndSolidState` | `ChemPaperLib/MaterialsAndSolidState/DulongPetit.lean` | 16 | `pending` |
| 15 | `M4-W10-OsmoticVirial` | Group C (Physical Law) | `PolymerAndSoftMatter` | `ChemPaperLib/PolymerAndSoftMatter/OsmoticVirial.lean` | 16 | `pending` |
| 16 | `M3-FloryHuggins` | Group C (Physical Law) | `PolymerAndSoftMatter` | `ChemPaperLib/PolymerAndSoftMatter/FloryHuggins.lean` | 24 | `pending` |
| 17 | `M4-W16-TransitionStateTheory` | Group C (Physical Law) | `Kinetics` | `ChemPaperLib/Kinetics/TransitionStateTheory.lean` | 15 | `pending` |
| 18 | `M5-W33-DetailedBalance` | Group C (Physical Law) | `Kinetics` | `ChemPaperLib/Kinetics/DetailedBalance.lean` | 19 | `pending` |

## Catalog Entry Audit Records (`audit_kind: catalog_entry`)

### SA-M1-Network-v1

```yaml
record_id: SA-M1-Network-v1
audit_kind: catalog_entry
entry_id: M1-Network
module: ChemPaperLib/Kinetics/Network.lean
watched_files:
  - ChemPaperLib/Kinetics/Network.lean
audited_commit: 9708f5725fdf3bb79ce22c5a1eb7e00e973fd4da
scope: full_registered_decls
derived_status: current
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_2_astra: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 8
audited_declarations:
  - ChemPaperLib.Kinetics.ReactionNetwork.columnMap_single
  - ChemPaperLib.Kinetics.ReactionNetwork.incidenceMap_single
  - ChemPaperLib.Kinetics.ReactionNetwork.complexMap_incidenceColumn
  - ChemPaperLib.Kinetics.ReactionNetwork.sum_incidenceColumn
  - ChemPaperLib.Kinetics.ReactionNetwork.sum_incidenceMap
  - ChemPaperLib.Kinetics.ReactionNetwork.isSiphon_iff
  - ChemPaperLib.Kinetics.ReactionNetwork.SblindSubspace_le_S0Subspace
  - ChemPaperLib.Kinetics.ReactionNetwork.embeddedNetwork_hasNoIsolatedComplexes
```

- **`checks.symbol`**: Matches standard chemical reaction network linear algebra and siphon definitions: `columnMap_single` and `incidenceMap_single` characterize basis action on columns and incidence vectors `e_target - e_source`; `complexMap_incidenceColumn` gives `Y A_r = y_target - y_source`; `sum_incidenceColumn` and `sum_incidenceMap` establish complex-level incidence cancellation; `isSiphon_iff` gives the contrapositive siphon characterization; `SblindSubspace_le_S0Subspace` establishes inclusion of the `σ`-blind reaction span inside `S ∩ {x : x|_σ = 0}`; `embeddedNetwork_hasNoIsolatedComplexes` verifies every projected complex is incident to a projected reaction.
- **`checks.premises`**: Consumes only finite decidable index types (`S`, `C`, `R`) and natural stoichiometric vectors; all 8 registered statements are unconditional identities or equivalences (no `ModelAssumptions` bundle). `IsSiphon ∅` holds vacuously even on nonempty networks (nonemptiness is restored separately by `RealisableSiphon`); `SblindSubspace_le_S0Subspace` holds for arbitrary `σ` without a siphon premise; a network containing an unused complex demonstrates why `embeddedNetwork_hasNoIsolatedComplexes` applies specifically to the endpoint-induced projection.
- **`checks.strength`**: Exact finite-dimensional scaffolding identities with no kinetic or temperature window. Incidence cancellation is over complexes, not species-sum conservation. Although the module defines deficiency `dim(ker Y ∩ im I)`, linkage classes, and compatibility classes, none of the 8 registered theorems proves `δ = n - ℓ - s`, deficiency theorems, or persistence.
- **`boundaries`**: Permits parallel reactions, projected self-loops, isolated complexes, and distinct labels carrying identical complex vectors; `S0Subspace` is defined as `stoichSubspace ∩ {x : x|_σ = 0}`; `HasNoIsolatedComplexes` is a bookkeeping incidence predicate rather than graph connectivity or weak reversibility; literature conventions requiring nonempty siphons must add `σ.Nonempty`.
- **`evidence`**: Primary references: Horn & Jackson (1972); Feinberg (1979, 1995); Shiu & Sturmfels, *Bull. Math. Biol.* 72 (2010) 1448–1450; Angeli, De Leenheer & Sontag (2011); Müller, *J. Nonlinear Sci.* 33 (2023), §2.1 & Eq. (4). The `standard_only` axiom profile is certified by repository CI on `audited_commit` (`9708f5725fdf3bb79ce22c5a1eb7e00e973fd4da`); the blind semantic review sessions themselves were strictly read-only source inspections without rebuilding. Reproducible axiom-audit command(s):

```bash
scripts/verify_axioms.sh --profile standard_only ChemPaperLib.Kinetics.Network \
  ChemPaperLib.Kinetics.ReactionNetwork.columnMap_single ChemPaperLib.Kinetics.ReactionNetwork.incidenceMap_single ChemPaperLib.Kinetics.ReactionNetwork.complexMap_incidenceColumn \
  ChemPaperLib.Kinetics.ReactionNetwork.sum_incidenceColumn ChemPaperLib.Kinetics.ReactionNetwork.sum_incidenceMap ChemPaperLib.Kinetics.ReactionNetwork.isSiphon_iff \
  ChemPaperLib.Kinetics.ReactionNetwork.SblindSubspace_le_S0Subspace ChemPaperLib.Kinetics.ReactionNetwork.embeddedNetwork_hasNoIsolatedComplexes
```

### SA-M1-MassAction-v1

```yaml
record_id: SA-M1-MassAction-v1
audit_kind: catalog_entry
entry_id: M1-MassAction
module: ChemPaperLib/Kinetics/MassAction.lean
watched_files:
  - ChemPaperLib/Kinetics/MassAction.lean
  - ChemPaperLib/Kinetics/Network.lean
audited_commit: 9708f5725fdf3bb79ce22c5a1eb7e00e973fd4da
scope: full_registered_decls
derived_status: current
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_2_astra: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 4
audited_declarations:
  - ChemPaperLib.Kinetics.ReactionNetwork.sum_laplacian
  - ChemPaperLib.Kinetics.ReactionNetwork.massActionVF_eq_sum
  - ChemPaperLib.Kinetics.ReactionNetwork.massActionVF_apply
  - ChemPaperLib.Kinetics.ReactionNetwork.IsComplexBalanced.isPosEquilibrium
```

- **`checks.symbol`**: Matches the Horn–Jackson / Feinberg mass-action formalism: `sum_laplacian` proves `∑_c (A_k z)_c = 0`; `massActionVF_eq_sum` and `massActionVF_apply` expand `V(x) = ∑_r k_r x^{y_source(r)} (y_target(r) - y_source(r))` in vector and species-coordinate form; `IsComplexBalanced.isPosEquilibrium` shows `x > 0 ∧ A_k x^y = 0 ⟹ x > 0 ∧ Y A_k x^y = 0`.
- **`checks.premises`**: Finite labeled reaction network. The three algebraic identities hold for arbitrary real rates `k` and concentrations `x` (`PosRates` is defined separately and not required in their signatures). Dropping complex balance in `IsComplexBalanced.isPosEquilibrium` fails on `A → B` with `x_A = x_B = k = 1` (nonzero vector field); dropping `PosRates` allows `0 → A` with `k = -1` to produce an outward vector `-1` at `x = 0`. No `ModelAssumptions` bundle.
- **`checks.strength`**: Exact polynomial mass-action identities extending beyond the physical positive-rate orthant. `IsComplexBalanced.isPosEquilibrium` is a one-step unfolding via linearity of `Y`; no compatibility-class invariance, equilibrium existence, detailed-balance theorem, or stability claim is registered here.
- **`boundaries`**: Complex multiplicities are natural numbers (empty-support monomial equals `1`); complex balance implies positive stationarity in one direction only; detailed balance and embedded rates are definitions only; conservation is over complexes, not species.
- **`evidence`**: Primary references: Horn & Jackson (1972); Feinberg (1987, 1995); Müller, *J. Nonlinear Sci.* 33 (2023), §2.1 & Eq. (4). The `standard_only` axiom profile is certified by repository CI on `audited_commit` (`9708f5725fdf3bb79ce22c5a1eb7e00e973fd4da`); the blind semantic review sessions themselves were strictly read-only source inspections without rebuilding. Reproducible axiom-audit command(s):

```bash
scripts/verify_axioms.sh --profile standard_only ChemPaperLib.Kinetics.MassAction ChemPaperLib.Kinetics.ReactionNetwork.sum_laplacian ChemPaperLib.Kinetics.ReactionNetwork.massActionVF_eq_sum ChemPaperLib.Kinetics.ReactionNetwork.massActionVF_apply ChemPaperLib.Kinetics.ReactionNetwork.IsComplexBalanced.isPosEquilibrium
```

### SA-M1-Flow-v1

```yaml
record_id: SA-M1-Flow-v1
audit_kind: catalog_entry
entry_id: M1-Flow
module: ChemPaperLib/Dynamics/Flow.lean
watched_files:
  - ChemPaperLib/Dynamics/Flow.lean
  - ChemPaperLib/Kinetics/Network.lean
  - ChemPaperLib/Kinetics/MassAction.lean
audited_commit: 9708f5725fdf3bb79ce22c5a1eb7e00e973fd4da
scope: full_registered_decls
derived_status: current
auditors:
  claude_opus_5_5: verified_with_caveats
  gpt_6_2_astra: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 2
audited_declarations:
  - ChemPaperLib.Dynamics.isGlobalForwardSolution_iff_ici
  - ChemPaperLib.Dynamics.hornJacksonEnergy_nonneg
```

- **`checks.symbol`**: `isGlobalForwardSolution_iff_ici` equates the half-line ODE predicate on `[0, ∞)` with the same predicate augmented by ordinary differentiability at `t > 0`; `hornJacksonEnergy_nonneg` proves `∑_i [x_i (log(x_i / x*_i) - 1) + x*_i] ≥ 0` for `x* > 0` and `x ≥ 0`, handling boundary coordinates `x_i = 0` explicitly.
- **`checks.premises`**: `isGlobalForwardSolution_iff_ici` is unconditional (at `t = 0` only the right-hand derivative within `[0, ∞)` is required; the zero vector field with a constant trajectory is a trivial witness). `hornJacksonEnergy_nonneg` consumes finite coordinates, `IsPos xStar`, and `∀ i, 0 ≤ x i`. Dropping `IsPos xStar` yields a concrete Lean counterexample: `x = 1, x* = 0` evaluates to `-1` under Lean's totalized division and `Real.log 0 = 0`; dropping `0 ≤ x` leaves the analytic domain of `log`.
- **`checks.strength`**: `isGlobalForwardSolution_iff_ici` is a definitional simplification (`Ici 0 ∈ 𝓝 t` for `t > 0`), and `hornJacksonEnergy_nonneg` proves pointwise nonnegativity of the Horn–Jackson Lyapunov function. **Scope caveat**: the catalog title mentions "convergence", but `GloballyConvergesTo`, `LocallyAsymptoticallyStableWithin`, and `ComplexBalancedGACAt` are definitions only—neither registered theorem proves convergence (e.g., `x(t) = t` solves `x' = 1` globally with no finite limit).
- **`boundaries`**: `IsGlobalForwardSolution` is a predicate on a supplied trajectory and does not establish global existence; `hornJacksonEnergy_nonneg` provides neither an equality characterization (`x = x*`) nor a descent rate along trajectories, and involves no complex-balance or temperature scale.
- **`evidence`**: Primary references: Horn & Jackson (1972); Feinberg (1995); Müller, *J. Nonlinear Sci.* 33 (2023), Eq. (11). The `standard_only` axiom profile is certified by repository CI on `audited_commit` (`9708f5725fdf3bb79ce22c5a1eb7e00e973fd4da`); the blind semantic review sessions themselves were strictly read-only source inspections without rebuilding. Reproducible axiom-audit command(s):

```bash
scripts/verify_axioms.sh --profile standard_only ChemPaperLib.Dynamics.Flow ChemPaperLib.Dynamics.isGlobalForwardSolution_iff_ici ChemPaperLib.Dynamics.hornJacksonEnergy_nonneg
```

### SA-M4-W1-Equipartition-v1

```yaml
record_id: SA-M4-W1-Equipartition-v1
audit_kind: catalog_entry
entry_id: M4-W1-Equipartition
module: ChemPaperLib/StatisticalMechanics/Equipartition.lean
watched_files:
  - ChemPaperLib/StatisticalMechanics/Equipartition.lean
  - ChemPaperLib/Foundations/Premises.lean
audited_commit: 9708f5725fdf3bb79ce22c5a1eb7e00e973fd4da
scope: full_registered_decls
derived_status: current
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_2_astra: verified_faithful
verdict: verified_faithful
audited_declarations_count: 16
audited_declarations:
  - ChemPaperLib.StatisticalMechanics.Equipartition.gaussZ_eq
  - ChemPaperLib.StatisticalMechanics.Equipartition.gaussMoment2_eq
  - ChemPaperLib.StatisticalMechanics.Equipartition.gaussZ_pos
  - ChemPaperLib.StatisticalMechanics.Equipartition.gaussMoment2_pos
  - ChemPaperLib.StatisticalMechanics.Equipartition.equipartition_per_degree
  - ChemPaperLib.StatisticalMechanics.Equipartition.equipartition_dofSum
  - ChemPaperLib.StatisticalMechanics.Equipartition.equipartition_ratio_independent_of_T
  - ChemPaperLib.StatisticalMechanics.Equipartition.equipartition_strictMono_in_T
  - ChemPaperLib.StatisticalMechanics.Equipartition.idealGasMeanEnergy_eq
  - ChemPaperLib.StatisticalMechanics.Equipartition.idealGasHeatCapacity
  - ChemPaperLib.StatisticalMechanics.Equipartition.harmonic_kinetic_eq_potential
  - ChemPaperLib.StatisticalMechanics.Equipartition.harmonicMeanEnergy_eq
  - ChemPaperLib.StatisticalMechanics.Equipartition.harmonicHeatCapacity
  - ChemPaperLib.StatisticalMechanics.Equipartition.dulongPetit
  - ChemPaperLib.StatisticalMechanics.Equipartition.dofSumEnergy_nonneg
  - ChemPaperLib.StatisticalMechanics.Equipartition.modelAssumptions_nonempty
```

- **`checks.symbol`**: Exact match to classical Gaussian equipartition and constant-volume heat capacities: `gaussZ_eq` (`√(π/b)`), `gaussMoment2_eq` (`1/(2b)`), `gaussZ_pos`, `gaussMoment2_pos`; `equipartition_per_degree` (`c⟨x²⟩ = kT/2`), `equipartition_dofSum` (`n kT/2`), `equipartition_ratio_independent_of_T` (`c₂/c₁`), `equipartition_strictMono_in_T`; `idealGasMeanEnergy_eq` (`3NkT/2`) and `idealGasHeatCapacity` (`3Nk/2`); `harmonic_kinetic_eq_potential`, `harmonicMeanEnergy_eq` (`kT`), `harmonicHeatCapacity` (`k`), `dulongPetit` (`3Nk` for `6N` quadratic modes), `dofSumEnergy_nonneg`, and `modelAssumptions_nonempty`.
- **`checks.premises`**: Consumes `0 < b` for Gaussian integrals and `0 < k, 0 < T, 0 < c` (and modewise `0 < c_i`) for equipartition and heat capacities. `modelAssumptions_nonempty` inhabits `ModelAssumptions` (extending `PositiveTemperature`) with `T = k = c = 1`. Counterexample: dropping `0 < c` allows `c = 0, k = T = 1`, where `dofEnergy = 0 ≠ kT/2`; dropping `0 < b` makes the physical integral diverge (masked in Lean by totalized integral `0`).
- **`checks.strength`**: Exact across the entire positive parameter domain; physically applies in the classical high-temperature regime `ℏω/(kT) ≪ 1`. Heat capacities are derivatives of mean energy with respect to `T` at fixed `N` and fixed quadratic coefficients (`C_V`-type).
- **`boundaries`**: Independent quadratic degrees of freedom only (no joint interacting Hamiltonian, no general `⟨x ∂H/∂x⟩` form, no quantum freeze-out, anharmonicity, finite spatial cutoff, or temperature-dependent coefficients); monatomic ideal gas with 3 translational modes per particle; `equipartition_ratio_independent_of_T` compares second-moment variances, not energies.
- **`evidence`**: Primary references: NIST DLMF Eq. 5.9.1; Tong, *Statistical Physics*, §2.2.1 Eq. (2.57); Dulong & Petit (1819); Tolman (1938); Arovas, *Thermodynamics and Statistical Mechanics*, §4.7. The `standard_only` axiom profile is certified by repository CI on `audited_commit` (`9708f5725fdf3bb79ce22c5a1eb7e00e973fd4da`); the blind semantic review sessions themselves were strictly read-only source inspections without rebuilding. Reproducible axiom-audit command(s):

```bash
scripts/verify_axioms.sh --profile standard_only ChemPaperLib.StatisticalMechanics.Equipartition \
  ChemPaperLib.StatisticalMechanics.Equipartition.gaussZ_eq ChemPaperLib.StatisticalMechanics.Equipartition.gaussMoment2_eq ChemPaperLib.StatisticalMechanics.Equipartition.gaussZ_pos \
  ChemPaperLib.StatisticalMechanics.Equipartition.gaussMoment2_pos ChemPaperLib.StatisticalMechanics.Equipartition.equipartition_per_degree ChemPaperLib.StatisticalMechanics.Equipartition.equipartition_dofSum \
  ChemPaperLib.StatisticalMechanics.Equipartition.equipartition_ratio_independent_of_T ChemPaperLib.StatisticalMechanics.Equipartition.equipartition_strictMono_in_T ChemPaperLib.StatisticalMechanics.Equipartition.idealGasMeanEnergy_eq \
  ChemPaperLib.StatisticalMechanics.Equipartition.idealGasHeatCapacity ChemPaperLib.StatisticalMechanics.Equipartition.harmonic_kinetic_eq_potential ChemPaperLib.StatisticalMechanics.Equipartition.harmonicMeanEnergy_eq \
  ChemPaperLib.StatisticalMechanics.Equipartition.harmonicHeatCapacity ChemPaperLib.StatisticalMechanics.Equipartition.dulongPetit ChemPaperLib.StatisticalMechanics.Equipartition.dofSumEnergy_nonneg \
  ChemPaperLib.StatisticalMechanics.Equipartition.modelAssumptions_nonempty
```

### SA-M3-BoltzmannGibbs-v1

```yaml
record_id: SA-M3-BoltzmannGibbs-v1
audit_kind: catalog_entry
entry_id: M3-BoltzmannGibbs
module: ChemPaperLib/StatisticalMechanics/BoltzmannGibbs.lean
watched_files:
  - ChemPaperLib/StatisticalMechanics/BoltzmannGibbs.lean
audited_commit: 9708f5725fdf3bb79ce22c5a1eb7e00e973fd4da
scope: full_registered_decls
derived_status: current
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_2_astra: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 18
audited_declarations:
  - ChemPaperLib.StatisticalMechanics.BoltzmannGibbs.Z_pos
  - ChemPaperLib.StatisticalMechanics.BoltzmannGibbs.boltz_pos
  - ChemPaperLib.StatisticalMechanics.BoltzmannGibbs.boltz_sum_one
  - ChemPaperLib.StatisticalMechanics.BoltzmannGibbs.boltz_ratio
  - ChemPaperLib.StatisticalMechanics.BoltzmannGibbs.boltz_ratio_strictAnti
  - ChemPaperLib.StatisticalMechanics.BoltzmannGibbs.gibbs_inequality
  - ChemPaperLib.StatisticalMechanics.BoltzmannGibbs.gibbs_inequality_eq_iff
  - ChemPaperLib.StatisticalMechanics.BoltzmannGibbs.entropy_eq_beta_energy_sub_logZ
  - ChemPaperLib.StatisticalMechanics.BoltzmannGibbs.entropy_le_boltz
  - ChemPaperLib.StatisticalMechanics.BoltzmannGibbs.meanE_hasDerivAt
  - ChemPaperLib.StatisticalMechanics.BoltzmannGibbs.varE_nonneg
  - ChemPaperLib.StatisticalMechanics.BoltzmannGibbs.varE_eq_zero_iff
  - ChemPaperLib.StatisticalMechanics.BoltzmannGibbs.heatCapacity_nonneg
  - ChemPaperLib.StatisticalMechanics.BoltzmannGibbs.heatCapacity_eq_zero_iff
  - ChemPaperLib.StatisticalMechanics.BoltzmannGibbs.logZ_hasDerivAt
  - ChemPaperLib.StatisticalMechanics.BoltzmannGibbs.logZ_second_deriv
  - ChemPaperLib.StatisticalMechanics.BoltzmannGibbs.freeEnergy_eq_energy_sub_entropy
  - ChemPaperLib.StatisticalMechanics.BoltzmannGibbs.heatCapacity_eq_derivT
```

- **`checks.symbol`**: Exact match to finite-state canonical statistical mechanics: `Z_pos`, `boltz_pos`, `boltz_sum_one`, `boltz_ratio`, `boltz_ratio_strictAnti`; `gibbs_inequality` and `gibbs_inequality_eq_iff` (`D(p‖q) ≥ 0`, `= 0 ↔ p = q`, allowing zero weights in `p`); `entropy_eq_beta_energy_sub_logZ` (`S = β⟨E⟩ + ln Z`), `entropy_le_boltz` (maximum entropy at fixed mean energy); `meanE_hasDerivAt` (`-Var(E)`), `varE_nonneg`, `varE_eq_zero_iff`, `heatCapacity_nonneg`, `heatCapacity_eq_zero_iff`, `logZ_hasDerivAt`, `logZ_second_deriv`, `freeEnergy_eq_energy_sub_entropy`, and `heatCapacity_eq_derivT`.
- **`checks.premises`**: Consumes `[Fintype ι] [Nonempty ι]`, `0 < β` (or `0 < t` in `heatCapacity_eq_derivT`), normalization/positivity hypotheses `hp, hq, hp1, hq1` in Gibbs' inequality, and fixed mean energy `hU` in `entropy_le_boltz`. No separate `ModelAssumptions` structure (`Bool` with energies `0, 1` and `β = 1` exhibits strictly positive weights and variance). Counterexamples: dropping `[Nonempty ι]` gives `Z = 0` and `∑ p_i = 0 ≠ 1`; dropping `hq` allows `p = (1, 0), q = (0, 1)` to totalize `D(p‖q) = 0` despite `p ≠ q`; dropping `hU` lets the uniform distribution exceed Boltzmann entropy; at `β = 0`, `C = 0` even for nonconstant spectra. Note that `0 < β` is physically motivated but algebraically unused in `Z_pos`, and the explicit `_β` argument is unused in `boltz_ratio_strictAnti`.
- **`checks.strength`**: Exact for any finite spectrum and `β > 0`, governed by dimensionless energy gaps `β(E_i - E_j)` with no small-gap restriction. Outside `β > 0`, finite-sum positivity and normalization still hold definitionally, while `C = 0` ceases to characterize a constant spectrum at `β = 0`.
- **`boundaries`**: Units `k_B = 1`, `β = 1/T`, fixed finite spectrum (constant-volume `C_V` only; no continuum limit, thermodynamic limit, or phase transitions); `entropy_le_boltz` requires exact mean-energy equality; **naming caveat**: the identifier `entropy_eq_beta_energy_sub_logZ` says `sub_logZ`, whereas its theorem type and downstream free-energy identity correctly prove `S = β⟨E⟩ + ln Z`.
- **`evidence`**: Primary references: Gibbs (1902); Pathria & Beale, *Statistical Mechanics*, 3e (2011), §3.1–3.3; Cover & Thomas, 2e (2006), Thm. 2.6.3; Chandler (1987), ch. 3; Tong, *Statistical Physics*, §1.3 Eq. (1.30). The `standard_only` axiom profile is certified by repository CI on `audited_commit` (`9708f5725fdf3bb79ce22c5a1eb7e00e973fd4da`); the blind semantic review sessions themselves were strictly read-only source inspections without rebuilding. Reproducible axiom-audit command(s):

```bash
scripts/verify_axioms.sh --profile standard_only ChemPaperLib.StatisticalMechanics.BoltzmannGibbs \
  ChemPaperLib.StatisticalMechanics.BoltzmannGibbs.Z_pos ChemPaperLib.StatisticalMechanics.BoltzmannGibbs.boltz_pos ChemPaperLib.StatisticalMechanics.BoltzmannGibbs.boltz_sum_one \
  ChemPaperLib.StatisticalMechanics.BoltzmannGibbs.boltz_ratio ChemPaperLib.StatisticalMechanics.BoltzmannGibbs.boltz_ratio_strictAnti ChemPaperLib.StatisticalMechanics.BoltzmannGibbs.gibbs_inequality \
  ChemPaperLib.StatisticalMechanics.BoltzmannGibbs.gibbs_inequality_eq_iff ChemPaperLib.StatisticalMechanics.BoltzmannGibbs.entropy_eq_beta_energy_sub_logZ ChemPaperLib.StatisticalMechanics.BoltzmannGibbs.entropy_le_boltz \
  ChemPaperLib.StatisticalMechanics.BoltzmannGibbs.meanE_hasDerivAt ChemPaperLib.StatisticalMechanics.BoltzmannGibbs.varE_nonneg ChemPaperLib.StatisticalMechanics.BoltzmannGibbs.varE_eq_zero_iff \
  ChemPaperLib.StatisticalMechanics.BoltzmannGibbs.heatCapacity_nonneg ChemPaperLib.StatisticalMechanics.BoltzmannGibbs.heatCapacity_eq_zero_iff ChemPaperLib.StatisticalMechanics.BoltzmannGibbs.logZ_hasDerivAt \
  ChemPaperLib.StatisticalMechanics.BoltzmannGibbs.logZ_second_deriv ChemPaperLib.StatisticalMechanics.BoltzmannGibbs.freeEnergy_eq_energy_sub_entropy ChemPaperLib.StatisticalMechanics.BoltzmannGibbs.heatCapacity_eq_derivT
```

### SA-M4-W1-ArrheniusLaw-v1

```yaml
record_id: SA-M4-W1-ArrheniusLaw-v1
audit_kind: catalog_entry
entry_id: M4-W1-ArrheniusLaw
module: ChemPaperLib/Kinetics/ArrheniusLaw.lean
watched_files:
  - ChemPaperLib/Kinetics/ArrheniusLaw.lean
  - ChemPaperLib/Foundations/Premises.lean
  - ChemPaperLib/StatisticalMechanics/Equipartition.lean
audited_commit: 9708f5725fdf3bb79ce22c5a1eb7e00e973fd4da
scope: full_registered_decls
derived_status: current
auditors:
  claude_opus_5_5: verified_with_caveats
  gpt_6_2_astra: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 24
audited_declarations:
  - ChemPaperLib.Kinetics.ArrheniusLaw.arrhenius_pos
  - ChemPaperLib.Kinetics.ArrheniusLaw.arrhenius_eq_preExp_mul_exp
  - ChemPaperLib.Kinetics.ArrheniusLaw.log_arrhenius
  - ChemPaperLib.Kinetics.ArrheniusLaw.arrhenius_hasDerivAt
  - ChemPaperLib.Kinetics.ArrheniusLaw.arrhenius_deriv_hasDerivAt
  - ChemPaperLib.Kinetics.ArrheniusLaw.arrhenius_deriv_pos
  - ChemPaperLib.Kinetics.ArrheniusLaw.arrhenius_strictMonoOn_of_pos
  - ChemPaperLib.Kinetics.ArrheniusLaw.arrhenius_strictAntiOn_of_neg
  - ChemPaperLib.Kinetics.ArrheniusLaw.arrhenius_lt_preExp
  - ChemPaperLib.Kinetics.ArrheniusLaw.arrhenius_two_temperatures
  - ChemPaperLib.Kinetics.ArrheniusLaw.activationEnergy_recovered
  - ChemPaperLib.Kinetics.ArrheniusLaw.arrhenius_strictConvexOn_below_inflection
  - ChemPaperLib.Kinetics.ArrheniusLaw.arrhenius_strictConcaveOn_above_inflection
  - ChemPaperLib.Kinetics.ArrheniusLaw.arrhenius_tendsto_atTop
  - ChemPaperLib.Kinetics.ArrheniusLaw.arrhenius_tendsto_zero
  - ChemPaperLib.Kinetics.ArrheniusLaw.boltzmannEnergyDensity_normalized
  - ChemPaperLib.Kinetics.ArrheniusLaw.arrhenius_of_boltzmann_threshold_integral
  - ChemPaperLib.Kinetics.ArrheniusLaw.arrhenius_unique_of_differential_law
  - ChemPaperLib.Kinetics.ArrheniusLaw.arrhenius_of_differential_law_of_tendsto
  - ChemPaperLib.Kinetics.ArrheniusLaw.kramers_steady_flux_integral
  - ChemPaperLib.Kinetics.ArrheniusLaw.kramers_harmonic_escape_eq_arrhenius
  - ChemPaperLib.Kinetics.ArrheniusLaw.kramers_barrier_activation_energy
  - ChemPaperLib.Kinetics.ArrheniusLaw.firstPrinciples_arrhenius_witness
  - ChemPaperLib.Kinetics.ArrheniusLaw.modelAssumptions_nonempty
```

- **`checks.symbol`**: Exact match to the Arrhenius rate law `k(T) = A exp(-E_a/(RT))`, its log/derivative/two-temperature inversion forms, inflection of `k(T)` at `T = E_a/(2R)`, ODE uniqueness (`arrhenius_unique_of_differential_law`, `arrhenius_of_differential_law_of_tendsto`), exponential Boltzmann threshold-exceedance tail (`boltzmannEnergyDensity_normalized`, `arrhenius_of_boltzmann_threshold_integral`), and overdamped Kramers escape `k = (ω₀ ω_b / (2πγ)) exp(-E_a/(RT))` (`kramers_steady_flux_integral`, `kramers_harmonic_escape_eq_arrhenius`, `kramers_barrier_activation_energy`), plus witnesses.
- **`checks.premises`**: Consumes `0 < A`, `0 < R`, `0 < T`, and `0 < E_a` (where positive-barrier properties apply); the Kramers theorems additionally assume `0 < γ, ω₀, ω_b, C₀`, `HasSmoluchowskiFlux`, and boundary asymptotics of `ρ exp(βU)` (conditional on steady-density existence). Witnesses: `modelAssumptions_nonempty` (`(T, R, A, E_a) = (1, 1, 1, 3)`) and `firstPrinciples_arrhenius_witness` (constructs a nonzero Gaussian-tail Smoluchowski flux yielding `exp(-3)`). Counterexamples: `E_a = 0` or `E_a = -1` breaks `arrhenius_strictMonoOn_of_pos`, `arrhenius_lt_preExp`, and `arrhenius_tendsto_zero`; `A = 0` breaks `arrhenius_pos`; `T = 0` is non-differentiable; `T₁ = T₂` zeroes the inversion denominator.
- **`checks.strength`**: Exact for all `T > 0`. Curvature split is governed by the dimensionless ratio `x = E_a/(RT)`: strictly convex for `x > 2` and strictly concave for `0 < x < 2`. The one-mode threshold tail requires `x ≥ 0` (for `E_a < 0`, true tail probability is `1` while `exp(-x) > 1`). Outside `E_a > 0`, positivity, log form, derivative, two-temperature inversion, and ODE uniqueness survive; at `E_a = 0`, `k(T) = A` is constant for all `T > 0`, and strict monotonicity reverses only for `E_a < 0` (`arrhenius_strictAntiOn_of_neg`).
- **`boundaries`**: Temperature-independent `A` and `E_a` (no tunneling, no `T`-dependent prefactor, no curved Arrhenius plots); molar `R` and `E_a` with fugacity-like `C₀`; the exponential energy density fixes only the Boltzmann factor, not `A` (a general density of states alters the tail); Kramers escape is exact inside the overdamped whole-line harmonic Smoluchowski model (no general-potential approximation bound, no energy-diffusion limit, no Grote–Hynes memory friction); Lean totalization evaluates `k(0) = A` despite right-hand limit `0`; inflection refers to `k(T)`, not `ln k(1/T)`; public theorem `modelAssumptions_bridge` exists in the source file (restating audited results) but is not among the 24 registered declarations.
- **`evidence`**: Primary references: Arrhenius, *Z. Phys. Chem.* 4 (1889) 226–248; IUPAC Gold Book A00446; Kramers, *Physica* 7 (1940) 284–304; Hänggi, Talkner & Borkovec, *Rev. Mod. Phys.* 62 (1990) 251–341, §IV; Risken, 2e (1996), ch. 5; Atkins & de Paula, 11e, ch. 18. The `standard_only` axiom profile is certified by repository CI on `audited_commit` (`9708f5725fdf3bb79ce22c5a1eb7e00e973fd4da`); the blind semantic review sessions themselves were strictly read-only source inspections without rebuilding. Reproducible axiom-audit command(s):

```bash
scripts/verify_axioms.sh --profile standard_only ChemPaperLib.Kinetics.ArrheniusLaw \
  ChemPaperLib.Kinetics.ArrheniusLaw.arrhenius_pos ChemPaperLib.Kinetics.ArrheniusLaw.arrhenius_eq_preExp_mul_exp ChemPaperLib.Kinetics.ArrheniusLaw.log_arrhenius \
  ChemPaperLib.Kinetics.ArrheniusLaw.arrhenius_hasDerivAt ChemPaperLib.Kinetics.ArrheniusLaw.arrhenius_deriv_hasDerivAt ChemPaperLib.Kinetics.ArrheniusLaw.arrhenius_deriv_pos \
  ChemPaperLib.Kinetics.ArrheniusLaw.arrhenius_strictMonoOn_of_pos ChemPaperLib.Kinetics.ArrheniusLaw.arrhenius_strictAntiOn_of_neg ChemPaperLib.Kinetics.ArrheniusLaw.arrhenius_lt_preExp \
  ChemPaperLib.Kinetics.ArrheniusLaw.arrhenius_two_temperatures ChemPaperLib.Kinetics.ArrheniusLaw.activationEnergy_recovered ChemPaperLib.Kinetics.ArrheniusLaw.arrhenius_strictConvexOn_below_inflection \
  ChemPaperLib.Kinetics.ArrheniusLaw.arrhenius_strictConcaveOn_above_inflection ChemPaperLib.Kinetics.ArrheniusLaw.arrhenius_tendsto_atTop ChemPaperLib.Kinetics.ArrheniusLaw.arrhenius_tendsto_zero \
  ChemPaperLib.Kinetics.ArrheniusLaw.boltzmannEnergyDensity_normalized ChemPaperLib.Kinetics.ArrheniusLaw.arrhenius_of_boltzmann_threshold_integral ChemPaperLib.Kinetics.ArrheniusLaw.arrhenius_unique_of_differential_law \
  ChemPaperLib.Kinetics.ArrheniusLaw.arrhenius_of_differential_law_of_tendsto ChemPaperLib.Kinetics.ArrheniusLaw.kramers_steady_flux_integral ChemPaperLib.Kinetics.ArrheniusLaw.kramers_harmonic_escape_eq_arrhenius \
  ChemPaperLib.Kinetics.ArrheniusLaw.kramers_barrier_activation_energy ChemPaperLib.Kinetics.ArrheniusLaw.firstPrinciples_arrhenius_witness ChemPaperLib.Kinetics.ArrheniusLaw.modelAssumptions_nonempty
```

### SA-M1-A3-v1

```yaml
record_id: SA-M1-A3-v1
audit_kind: catalog_entry
entry_id: M1-A3
module: ChemPaperLib/Thermodynamics/OpenThermodynamics.lean
watched_files:
  - ChemPaperLib/Thermodynamics/OpenThermodynamics.lean
audited_commit: 9708f5725fdf3bb79ce22c5a1eb7e00e973fd4da
scope: full_registered_decls
derived_status: current
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_2_astra: verified_faithful
verdict: verified_faithful
audited_declarations_count: 8
audited_declarations:
  - ChemPaperLib.Thermodynamics.entropyProduction_nonneg
  - ChemPaperLib.Thermodynamics.entropyProduction_eq_zero_iff
  - ChemPaperLib.Thermodynamics.cycle_affinity_eq_external
  - ChemPaperLib.Thermodynamics.wegscheider_closed_loop
  - ChemPaperLib.Thermodynamics.wegscheider_closed_loop_zpow
  - ChemPaperLib.Thermodynamics.entropyProduction_balance
  - ChemPaperLib.Thermodynamics.free_energy_balance
  - ChemPaperLib.Thermodynamics.free_energy_balance_equilibrium
```

- **`checks.symbol`**: Exact match to Schnakenberg / Rao–Esposito open chemical network thermodynamics: `entropyProduction_nonneg` (`σ = ∑ (f_r - r_r) log(f_r/r_r) ≥ 0`), `entropyProduction_eq_zero_iff` (`σ = 0 ↔ ∀ r, f_r = r_r`), `cycle_affinity_eq_external`, `wegscheider_closed_loop` (`∑ c_r log(k⁺_r/k⁻_r) = 0`), `wegscheider_closed_loop_zpow` (`∏ (k⁺_r/k⁻_r)^{c_r} = 1`), `entropyProduction_balance` (`σ = -⟨μ_X, V(x)⟩ + P_ext`), `free_energy_balance` (`dΦ/dt = P_ext - σ`), and `free_energy_balance_equilibrium` (`d(Φ - ⟨μ_ref, x⟩)/dt = -σ`, `σ ≥ 0`).
- **`checks.premises`**: Consumes positive forward/reverse rates on `K.domain` with `hx : x ∈ K.domain`, `LocalDetailedBalance.balance`, `ActivityKinetics`, `FreeEnergyPotential.gradient`, `EquilibriumReservoirs.exactAffinity`, and `hd : K.domain.Nonempty` (in both Wegscheider theorems). Constructively inhabited (e.g., constant unit rates and zero stoichiometries/potentials on a nonempty domain; no registered `Nonempty` theorem). Counterexamples: dropping rate positivity allows `f = 1, r = 0` to totalize `σ = 0` at unequal fluxes; dropping `hc` (`blockFlux ν_X c = 0`) leaves a nonzero internal-potential term; dropping `hd` allows an empty domain to satisfy cycle conditions vacuously while `∑ c_r log(k⁺/k⁻) ≠ 0`; dropping `hode` breaks free-energy balance on constant trajectories with nonzero vector field.
- **`checks.strength`**: Exact in scaled dimensionless energy units (no explicit `R, T` prefactors). Positivity alone yields `σ ≥ 0` and the detailed-balance zero criterion; each stronger balance invokes the explicit structure fields named above.
- **`boundaries`**: Local detailed balance is an explicit assumption (`LocalDetailedBalance`), not derived from microscopic reversibility; integer stoichiometries (`ℤ`) with separate electron block and fixed external reservoir potentials; an abstract chemical-potential field does not admit a free energy unless a `FreeEnergyPotential` gradient witness is supplied; free-energy decay along a given trajectory does not establish trajectory existence, steady-state existence, or convergence to equilibrium.
- **`evidence`**: Primary references: Wegscheider (1901); Onsager (1931); Schnakenberg (1976); Rao & Esposito, *Phys. Rev. X* 6 (2016) 041064, Eqs. (17, 19, 28, 50, 59, 78); Rao & Esposito (2018). The `standard_only` axiom profile is certified by repository CI on `audited_commit` (`9708f5725fdf3bb79ce22c5a1eb7e00e973fd4da`); the blind semantic review sessions themselves were strictly read-only source inspections without rebuilding. Reproducible axiom-audit command(s):

```bash
scripts/verify_axioms.sh --profile standard_only ChemPaperLib.Thermodynamics.OpenThermodynamics \
  ChemPaperLib.Thermodynamics.entropyProduction_nonneg ChemPaperLib.Thermodynamics.entropyProduction_eq_zero_iff ChemPaperLib.Thermodynamics.cycle_affinity_eq_external \
  ChemPaperLib.Thermodynamics.wegscheider_closed_loop ChemPaperLib.Thermodynamics.wegscheider_closed_loop_zpow ChemPaperLib.Thermodynamics.entropyProduction_balance \
  ChemPaperLib.Thermodynamics.free_energy_balance ChemPaperLib.Thermodynamics.free_energy_balance_equilibrium
```

### SA-M4-W5-ScalarFlows-v1

```yaml
record_id: SA-M4-W5-ScalarFlows-v1
audit_kind: catalog_entry
entry_id: M4-W5-ScalarFlows
module: ChemPaperLib/Dynamics/ScalarFlows.lean
watched_files:
  - ChemPaperLib/Dynamics/ScalarFlows.lean
  - ChemPaperLib/Dynamics/Flow.lean
audited_commit: 9708f5725fdf3bb79ce22c5a1eb7e00e973fd4da
scope: full_registered_decls
derived_status: current
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_2_astra: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 16
audited_declarations:
  - ChemPaperLib.Dynamics.ScalarFlows.forwardSegment_iff
  - ChemPaperLib.Dynamics.ScalarFlows.trajectories_eqOn_of_meet
  - ChemPaperLib.Dynamics.ScalarFlows.trajectories_preserve_order
  - ChemPaperLib.Dynamics.ScalarFlows.stationary_of_reaches_zero
  - ChemPaperLib.Dynamics.ScalarFlows.orbit_trichotomy
  - ChemPaperLib.Dynamics.ScalarFlows.orbit_monotone_or_antitone
  - ChemPaperLib.Dynamics.ScalarFlows.stationary_of_return
  - ChemPaperLib.Dynamics.ScalarFlows.periodic_trajectory_constant
  - ChemPaperLib.Dynamics.ScalarFlows.simple_zero_isolated
  - ChemPaperLib.Dynamics.ScalarFlows.local_exponential_estimate
  - ChemPaperLib.Dynamics.ScalarFlows.lyapunovStable_of_deriv_neg
  - ChemPaperLib.Dynamics.ScalarFlows.nearby_forward_existence
  - ChemPaperLib.Dynamics.ScalarFlows.asymptoticallyStable_of_deriv_neg
  - ChemPaperLib.Dynamics.ScalarFlows.unstable_of_deriv_pos
  - ChemPaperLib.Dynamics.ScalarFlows.asymptoticallyStable_iff_deriv_neg
  - ChemPaperLib.Dynamics.ScalarFlows.modelAssumptions_nonempty
```

- **`checks.symbol`**: Exact match to classical one-dimensional autonomous ODE phase-line theory and hyperbolic rest-point classification: `forwardSegment_iff`, `trajectories_eqOn_of_meet`, `trajectories_preserve_order`, `stationary_of_reaches_zero`, `orbit_trichotomy`, `orbit_monotone_or_antitone`, `stationary_of_return`, `periodic_trajectory_constant`, `simple_zero_isolated`, `local_exponential_estimate` (`|x(t) - a| ≤ b exp(dt/2)`), `lyapunovStable_of_deriv_neg`, `nearby_forward_existence`, `asymptoticallyStable_of_deriv_neg`, `unstable_of_deriv_pos`, `asymptoticallyStable_iff_deriv_neg`, and `modelAssumptions_nonempty`.
- **`checks.premises`**: Phase-line theorems require convex `D, J` and `ContDiffOn ℝ 1 f D`; derivative-sign stability theorems require weaker local regularity (continuity on a neighborhood `D ∈ 𝓝 a` plus `HasDerivAt f d a` and `d ≠ 0`). `modelAssumptions_nonempty` inhabits `ModelAssumptions` with `D = ℝ, f = id, a = 0, d = 1`. Counterexamples: dropping `C¹` admits non-unique solutions for `f(x) = 2√|x|`; dropping `d ≠ 0` fails on `f(x) = x² sin(1/x)` (non-isolated zeros) and `f(x) = ±x³` (opposite stability at `d = 0`); dropping `d < 0` in `nearby_forward_existence` fails on `f(x) = x²` (finite-time blow-up for `z > 0`).
- **`checks.strength`**: Proves local classification of simple interior equilibria (dimensionless decay exponent `dt/2`) and global-forward continuation near attracting rest points (`nearby_forward_existence`). Solution-order and trichotomy statements also cover non-simple equilibria under `C¹`.
- **`boundaries`**: Purely mathematical one-dimensional autonomous setting; excludes non-hyperbolic equilibria (`d = 0`), boundary equilibria, non-autonomous forcing, and higher-dimensional phase spaces. `LyapunovStable` is quantified over finite forward segments `[0, T]` rather than maximal solutions; `local_exponential_estimate` does not itself prove existence; on a singleton time set `J`, strict monotonicity in `orbit_trichotomy` is vacuous.
- **`evidence`**: Primary references: Hirsch, Smale & Devaney, *Differential Equations, Dynamical Systems, and an Introduction to Chaos*, 3e (2013), Ch. 1; Teschl, *Ordinary Differential Equations and Dynamical Systems*, Eq. (1.61), Lemma 1.1 & Thm. 1.3; Lyapunov (1892). The `standard_only` axiom profile is certified by repository CI on `audited_commit` (`9708f5725fdf3bb79ce22c5a1eb7e00e973fd4da`); the blind semantic review sessions themselves were strictly read-only source inspections without rebuilding. Reproducible axiom-audit command(s):

```bash
scripts/verify_axioms.sh --profile standard_only ChemPaperLib.Dynamics.ScalarFlows \
  ChemPaperLib.Dynamics.ScalarFlows.forwardSegment_iff ChemPaperLib.Dynamics.ScalarFlows.trajectories_eqOn_of_meet ChemPaperLib.Dynamics.ScalarFlows.trajectories_preserve_order \
  ChemPaperLib.Dynamics.ScalarFlows.stationary_of_reaches_zero ChemPaperLib.Dynamics.ScalarFlows.orbit_trichotomy ChemPaperLib.Dynamics.ScalarFlows.orbit_monotone_or_antitone \
  ChemPaperLib.Dynamics.ScalarFlows.stationary_of_return ChemPaperLib.Dynamics.ScalarFlows.periodic_trajectory_constant ChemPaperLib.Dynamics.ScalarFlows.simple_zero_isolated \
  ChemPaperLib.Dynamics.ScalarFlows.local_exponential_estimate ChemPaperLib.Dynamics.ScalarFlows.lyapunovStable_of_deriv_neg ChemPaperLib.Dynamics.ScalarFlows.nearby_forward_existence \
  ChemPaperLib.Dynamics.ScalarFlows.asymptoticallyStable_of_deriv_neg ChemPaperLib.Dynamics.ScalarFlows.unstable_of_deriv_pos ChemPaperLib.Dynamics.ScalarFlows.asymptoticallyStable_iff_deriv_neg \
  ChemPaperLib.Dynamics.ScalarFlows.modelAssumptions_nonempty
```

### SA-M4-W1-SpinHalf-v1

```yaml
record_id: SA-M4-W1-SpinHalf-v1
audit_kind: catalog_entry
entry_id: M4-W1-SpinHalf
module: ChemPaperLib/QuantumChemistry/SpinHalf.lean
watched_files:
  - ChemPaperLib/QuantumChemistry/SpinHalf.lean
audited_commit: 9708f5725fdf3bb79ce22c5a1eb7e00e973fd4da
scope: full_registered_decls
derived_status: current
auditors:
  claude_opus_5_5: verified_with_caveats
  gpt_6_2_astra: needs_revision
verdict: needs_revision
audited_declarations_count: 16
audited_declarations:
  - ChemPaperLib.QuantumChemistry.SpinHalf.pauli_isHermitian
  - ChemPaperLib.QuantumChemistry.SpinHalf.pauli_trace_zero
  - ChemPaperLib.QuantumChemistry.SpinHalf.pauli_sq
  - ChemPaperLib.QuantumChemistry.SpinHalf.pauli_anticommute
  - ChemPaperLib.QuantumChemistry.SpinHalf.pauli_cyclic_commutator
  - ChemPaperLib.QuantumChemistry.SpinHalf.spin_state_dimension
  - ChemPaperLib.QuantumChemistry.SpinHalf.sigma1_eigen_pair
  - ChemPaperLib.QuantumChemistry.SpinHalf.sigma2_eigen_pair
  - ChemPaperLib.QuantumChemistry.SpinHalf.sigma3_eigen_pair
  - ChemPaperLib.QuantumChemistry.SpinHalf.pauli_eigenvalue_sq
  - ChemPaperLib.QuantumChemistry.SpinHalf.spin_half_spectrum
  - ChemPaperLib.QuantumChemistry.SpinHalf.blochVector_dot_self
  - ChemPaperLib.QuantumChemistry.SpinHalf.bloch_sphere_surjective
  - ChemPaperLib.QuantumChemistry.SpinHalf.blochVector_third_eq_population_difference
  - ChemPaperLib.QuantumChemistry.SpinHalf.bloch_orthogonal_iff_antipodal
  - ChemPaperLib.QuantumChemistry.SpinHalf.modelAssumptions_nonempty
```

- **`checks.symbol`**: The 16 Lean theorems faithfully verify the Pauli algebra (`pauli_isHermitian`, `pauli_trace_zero`, `pauli_sq`, `pauli_anticommute`, `pauli_cyclic_commutator`), 2D Hilbert space (`spin_state_dimension`), coordinate-axis eigenpairs and `±1/2` spectra (`sigma1/2/3_eigen_pair`, `pauli_eigenvalue_sq`, `spin_half_spectrum`), unit Bloch norm (`blochVector_dot_self`), Bloch-sphere surjectivity (`bloch_sphere_surjective`), population difference (`blochVector_third_eq_population_difference`), orthogonality iff antipodality (`bloch_orthogonal_iff_antipodal`), and `modelAssumptions_nonempty`. **Catalog mismatch (`needs_revision`)**: `formalization.yaml` describes the Bloch-sphere map as a "bijection" (and refers to "directional spectra"), whereas Lean proves surjectivity onto the unit sphere without quotienting global phase and proves spectra on the three coordinate axes `k : Fin 3`.
- **`checks.premises`**: `IsPureState ψ` requires `∑ |ψ_i|² = 1` on raw normalized spinors `Fin 2 → ℂ` with no `U(1)` phase equivalence relation. `modelAssumptions_nonempty` witnesses `ψ = (1, 0)`. Counterexamples: dropping `k ≠ l` in `pauli_anticommute` gives `2σ_k² = 2 ≠ 0`; dropping purity allows `ψ = (1, 1)` or `ψ = 0` to violate unit Bloch norm and `ψ = (1, 0), φ = (0, 2)` to violate `bloch_orthogonal_iff_antipodal`; dropping `u₀² + u₁² + u₂² = 1` leaves `u = 0` without a pure-state preimage.
- **`checks.strength`**: **Excluded from passing numerator (`needs_revision`).** Both independent auditors identified that the map from normalized spinors to `S²` is not injective because `(1, 0)` and `(-1, 0)` both map to `(0, 0, 1)`; a genuine Bloch-sphere bijection requires quotienting by global phase `U(1)` (or working on rank-one projectors), and arbitrary-direction spectra require parametrizing `n̂ · σ` for general unit vectors `n̂ ∈ S²`. To clear `needs_revision`, either revise the catalog/domain wording to match the proved statements (coordinate-axis spectra + Bloch-sphere surjectivity) or formalize the phase-quotient bijection and arbitrary-direction spectrum, then append a `v2` re-audit.
- **`boundaries`**: Pure normalized two-component spinors only (no mixed density matrices `‖b‖ < 1`, decoherence, or open-system dynamics); `ℏ = 1`; three Cartesian axis operators only (no arbitrary unit direction `n̂`); no global-phase quotient formalized.
- **`evidence`**: Primary references: Pauli (1927); Bloch (1946); Preskill, *Lecture Notes for Ph219*, ch. 2 §§2.2–2.3 Eqs. (2.28)–(2.30), (2.70); Nielsen & Chuang, *Quantum Computation and Quantum Information*. The `standard_only` axiom profile is certified by repository CI on `audited_commit` (`9708f5725fdf3bb79ce22c5a1eb7e00e973fd4da`); the blind semantic review sessions themselves were strictly read-only source inspections without rebuilding. Reproducible axiom-audit command(s):

```bash
scripts/verify_axioms.sh --profile standard_only ChemPaperLib.QuantumChemistry.SpinHalf \
  ChemPaperLib.QuantumChemistry.SpinHalf.pauli_isHermitian ChemPaperLib.QuantumChemistry.SpinHalf.pauli_trace_zero ChemPaperLib.QuantumChemistry.SpinHalf.pauli_sq \
  ChemPaperLib.QuantumChemistry.SpinHalf.pauli_anticommute ChemPaperLib.QuantumChemistry.SpinHalf.pauli_cyclic_commutator ChemPaperLib.QuantumChemistry.SpinHalf.spin_state_dimension \
  ChemPaperLib.QuantumChemistry.SpinHalf.sigma1_eigen_pair ChemPaperLib.QuantumChemistry.SpinHalf.sigma2_eigen_pair ChemPaperLib.QuantumChemistry.SpinHalf.sigma3_eigen_pair \
  ChemPaperLib.QuantumChemistry.SpinHalf.pauli_eigenvalue_sq ChemPaperLib.QuantumChemistry.SpinHalf.spin_half_spectrum ChemPaperLib.QuantumChemistry.SpinHalf.blochVector_dot_self \
  ChemPaperLib.QuantumChemistry.SpinHalf.bloch_sphere_surjective ChemPaperLib.QuantumChemistry.SpinHalf.blochVector_third_eq_population_difference ChemPaperLib.QuantumChemistry.SpinHalf.bloch_orthogonal_iff_antipodal \
  ChemPaperLib.QuantumChemistry.SpinHalf.modelAssumptions_nonempty
```

### SA-M4-W1-LangmuirIsotherm-v1

```yaml
record_id: SA-M4-W1-LangmuirIsotherm-v1
audit_kind: catalog_entry
entry_id: M4-W1-LangmuirIsotherm
module: ChemPaperLib/SurfaceAndCatalysis/LangmuirIsotherm.lean
watched_files:
  - ChemPaperLib/SurfaceAndCatalysis/LangmuirIsotherm.lean
  - ChemPaperLib/StatisticalMechanics/BoltzmannGibbs.lean
  - ChemPaperLib/Dynamics/ScalarFlows.lean
  - ChemPaperLib/Dynamics/Flow.lean
audited_commit: 9708f5725fdf3bb79ce22c5a1eb7e00e973fd4da
scope: full_registered_decls
derived_status: current
auditors:
  claude_opus_5_5: verified_with_caveats
  gpt_6_2_astra: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 25
audited_declarations:
  - ChemPaperLib.SurfaceAndCatalysis.LangmuirIsotherm.coverage_eq_of_site_balance
  - ChemPaperLib.SurfaceAndCatalysis.LangmuirIsotherm.coverage_pos
  - ChemPaperLib.SurfaceAndCatalysis.LangmuirIsotherm.coverage_lt_one
  - ChemPaperLib.SurfaceAndCatalysis.LangmuirIsotherm.coverage_half_saturation_unique
  - ChemPaperLib.SurfaceAndCatalysis.LangmuirIsotherm.coverage_strictMonoOn
  - ChemPaperLib.SurfaceAndCatalysis.LangmuirIsotherm.coverage_tendsto_zero
  - ChemPaperLib.SurfaceAndCatalysis.LangmuirIsotherm.coverage_tendsto_one
  - ChemPaperLib.SurfaceAndCatalysis.LangmuirIsotherm.coverage_strictConcaveOn
  - ChemPaperLib.SurfaceAndCatalysis.LangmuirIsotherm.inv_coverage_eq
  - ChemPaperLib.SurfaceAndCatalysis.LangmuirIsotherm.coverage_over_vacancy
  - ChemPaperLib.SurfaceAndCatalysis.LangmuirIsotherm.adsorbedAmount_lineweaverBurk
  - ChemPaperLib.SurfaceAndCatalysis.LangmuirIsotherm.lineweaverBurk_identifies_capacity
  - ChemPaperLib.SurfaceAndCatalysis.LangmuirIsotherm.competitive_coverage_eq_of_site_balance
  - ChemPaperLib.SurfaceAndCatalysis.LangmuirIsotherm.competitiveCoverage_sum_lt_one
  - ChemPaperLib.SurfaceAndCatalysis.LangmuirIsotherm.tendsto_inv_adsorbedAmount_eq_intercept
  - ChemPaperLib.SurfaceAndCatalysis.LangmuirIsotherm.adsorptionField_eq_zero_iff
  - ChemPaperLib.SurfaceAndCatalysis.LangmuirIsotherm.adsorptionODE_solution_formula
  - ChemPaperLib.SurfaceAndCatalysis.LangmuirIsotherm.adsorptionODE_existsUnique
  - ChemPaperLib.SurfaceAndCatalysis.LangmuirIsotherm.adsorptionODE_tendsto_coverage
  - ChemPaperLib.SurfaceAndCatalysis.LangmuirIsotherm.adsorptionODE_asymptoticallyStable
  - ChemPaperLib.SurfaceAndCatalysis.LangmuirIsotherm.singleSite_boltzmann_eq_coverage
  - ChemPaperLib.SurfaceAndCatalysis.LangmuirIsotherm.grandPotential_hasDerivAt_coverage
  - ChemPaperLib.SurfaceAndCatalysis.LangmuirIsotherm.competitiveCoverage_eq_boltzmann_site
  - ChemPaperLib.SurfaceAndCatalysis.LangmuirIsotherm.firstPrinciples_langmuir_witness
  - ChemPaperLib.SurfaceAndCatalysis.LangmuirIsotherm.modelAssumptions_nonempty
```

- **`checks.symbol`**: Exact consistency across algebraic isotherm, kinetic relaxation ODE, and grand-canonical statistical derivations: single-site and competitive site balances (`coverage_eq_of_site_balance`, `competitive_coverage_eq_of_site_balance`, `competitiveCoverage_sum_lt_one`), bounds/monotonicity/concavity/limits (`coverage_pos`, `coverage_lt_one`, `coverage_half_saturation_unique`, `coverage_strictMonoOn`, `coverage_strictConcaveOn`, `coverage_tendsto_zero/one`), Lineweaver–Burk linearization and capacity recovery (`inv_coverage_eq`, `coverage_over_vacancy`, `adsorbedAmount_lineweaverBurk`, `lineweaverBurk_identifies_capacity`, `tendsto_inv_adsorbedAmount_eq_intercept`), ODE solution and asymptotic stability (`adsorptionField_eq_zero_iff`, `adsorptionODE_*`), grand-canonical single/competitive sites (`singleSite_boltzmann_eq_coverage`, `grandPotential_hasDerivAt_coverage`, `competitiveCoverage_eq_boltzmann_site`), plus witnesses.
- **`checks.premises`**: Consumes `0 < k_a, k_d, n_max, p` (or `0 < K, p`), plus `β > 0, p₀ > 0` and ideal-gas chemical potential `μ = μ₀ + (1/β) ln(p/p₀)` for the grand-canonical theorems. Witnesses: `modelAssumptions_nonempty` (`(1, 1, 1, 1)`) and `firstPrinciples_langmuir_witness` (verifying `θ = 2/3` across kinetic, Boltzmann, and closed-form routes). Counterexamples: dropping `k_d ≠ 0` lets `k_a = p = 1, k_d = 0, θ = 1, θ_V = 0` satisfy site balance while totalized `k_a/k_d = 0` predicts `θ = 0`; `K = -2, p = 1` gives `θ = 2 > 1`; `K = -1, p = 1` hits totalized `(-1)/0 = 0`; `K = 0` or `p = 0` violates `coverage_pos` and strict monotonicity.
- **`checks.strength`**: Controlled by dimensionless loading `x = Kp > 0` (`x ≪ 1` linear Henry regime, `x = 1` half-saturation, `x ≫ 1` saturation) and dimensionless relaxation exponent `(k_a p + k_d) t`. Algebraic reciprocal identities hold for all `K, p > 0`; signed site balance holds whenever `k_d ≠ 0`.
- **`boundaries`**: Ideal homogeneous independent single-occupancy sites (excludes BET multilayer, dissociative adsorption, heterogeneity, lateral interactions); fixed-pressure isothermal ODE allows arbitrary real initial values and proves stability within `Set.univ`; `grandPotential_hasDerivAt_coverage` differentiates `+(ln Z)/β = -Ω` (opposite sign to conventional `Ω`); `lineweaverBurk_identifies_capacity` identifies `n_max` only (not `K`); module commentary slightly overstates logical failure at nonpositive `n_max` (the reciprocal identity persists algebraically/totalized while losing physical meaning); public `modelAssumptions_bridge` exists in source outside the 25 registered declarations.
- **`evidence`**: Primary references: Langmuir, *J. Am. Chem. Soc.* 40 (1918) 1361–1403; Lineweaver & Burk, *J. Am. Chem. Soc.* 56 (1934) 658–666; Fowler & Guggenheim (1939); Pathria & Beale, 3e, §3.4 & §4.4; Atkins & de Paula, 11e, ch. 25. The `standard_only` axiom profile is certified by repository CI on `audited_commit` (`9708f5725fdf3bb79ce22c5a1eb7e00e973fd4da`); the blind semantic review sessions themselves were strictly read-only source inspections without rebuilding. Reproducible axiom-audit command(s):

```bash
scripts/verify_axioms.sh --profile standard_only ChemPaperLib.SurfaceAndCatalysis.LangmuirIsotherm \
  ChemPaperLib.SurfaceAndCatalysis.LangmuirIsotherm.coverage_eq_of_site_balance ChemPaperLib.SurfaceAndCatalysis.LangmuirIsotherm.coverage_pos ChemPaperLib.SurfaceAndCatalysis.LangmuirIsotherm.coverage_lt_one \
  ChemPaperLib.SurfaceAndCatalysis.LangmuirIsotherm.coverage_half_saturation_unique ChemPaperLib.SurfaceAndCatalysis.LangmuirIsotherm.coverage_strictMonoOn ChemPaperLib.SurfaceAndCatalysis.LangmuirIsotherm.coverage_tendsto_zero \
  ChemPaperLib.SurfaceAndCatalysis.LangmuirIsotherm.coverage_tendsto_one ChemPaperLib.SurfaceAndCatalysis.LangmuirIsotherm.coverage_strictConcaveOn ChemPaperLib.SurfaceAndCatalysis.LangmuirIsotherm.inv_coverage_eq \
  ChemPaperLib.SurfaceAndCatalysis.LangmuirIsotherm.coverage_over_vacancy ChemPaperLib.SurfaceAndCatalysis.LangmuirIsotherm.adsorbedAmount_lineweaverBurk ChemPaperLib.SurfaceAndCatalysis.LangmuirIsotherm.lineweaverBurk_identifies_capacity \
  ChemPaperLib.SurfaceAndCatalysis.LangmuirIsotherm.competitive_coverage_eq_of_site_balance ChemPaperLib.SurfaceAndCatalysis.LangmuirIsotherm.competitiveCoverage_sum_lt_one ChemPaperLib.SurfaceAndCatalysis.LangmuirIsotherm.tendsto_inv_adsorbedAmount_eq_intercept \
  ChemPaperLib.SurfaceAndCatalysis.LangmuirIsotherm.adsorptionField_eq_zero_iff ChemPaperLib.SurfaceAndCatalysis.LangmuirIsotherm.adsorptionODE_solution_formula ChemPaperLib.SurfaceAndCatalysis.LangmuirIsotherm.adsorptionODE_existsUnique \
  ChemPaperLib.SurfaceAndCatalysis.LangmuirIsotherm.adsorptionODE_tendsto_coverage ChemPaperLib.SurfaceAndCatalysis.LangmuirIsotherm.adsorptionODE_asymptoticallyStable ChemPaperLib.SurfaceAndCatalysis.LangmuirIsotherm.singleSite_boltzmann_eq_coverage \
  ChemPaperLib.SurfaceAndCatalysis.LangmuirIsotherm.grandPotential_hasDerivAt_coverage ChemPaperLib.SurfaceAndCatalysis.LangmuirIsotherm.competitiveCoverage_eq_boltzmann_site ChemPaperLib.SurfaceAndCatalysis.LangmuirIsotherm.firstPrinciples_langmuir_witness \
  ChemPaperLib.SurfaceAndCatalysis.LangmuirIsotherm.modelAssumptions_nonempty
```

### SA-M3-MolecularGraph-v1

```yaml
record_id: SA-M3-MolecularGraph-v1
audit_kind: catalog_entry
entry_id: M3-MolecularGraph
module: ChemPaperLib/Structure/MolecularGraph.lean
watched_files:
  - ChemPaperLib/Structure/MolecularGraph.lean
audited_commit: 9708f5725fdf3bb79ce22c5a1eb7e00e973fd4da
scope: full_registered_decls
derived_status: current
auditors:
  claude_opus_5_5: verified_with_caveats
  gpt_6_2_astra: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 11
audited_declarations:
  - ChemPaperLib.Structure.MolecularGraph.cycleRank_nonneg
  - ChemPaperLib.Structure.MolecularGraph.cycleRank_eq_zero_of_isAcyclic
  - ChemPaperLib.Structure.MolecularGraph.alkane_hydrogenCount
  - ChemPaperLib.Structure.MolecularGraph.tree_leaves_bound
  - ChemPaperLib.Structure.MolecularGraph.nat_truncation_single_vertex
  - ChemPaperLib.Structure.MolecularGraph.isTree_of_connected_and_card
  - ChemPaperLib.Structure.MolecularGraph.isTree_of_connected_and_hydrogenCount
  - ChemPaperLib.Structure.MolecularGraph.walk_parity
  - ChemPaperLib.Structure.MolecularGraph.even_closed_walk
  - ChemPaperLib.Structure.MolecularGraph.C5_not_twoColorable
  - ChemPaperLib.Structure.MolecularGraph.C6_twoColorable
```

- **`checks.symbol`**: Matches elementary graph theory for molecular sigma skeletons: `cycleRank_nonneg` (`|E| - |V| + c ≥ 0` in `ℤ`), `cycleRank_eq_zero_of_isAcyclic`, `alkane_hydrogenCount` (`∑_v (4 - deg v) = 2|V| + 2` for trees), `tree_leaves_bound`, `nat_truncation_single_vertex` (`(0:ℕ)-1+1 = 1` vs `(0:ℤ)-1+1 = 0`), `isTree_of_connected_and_card`, `isTree_of_connected_and_hydrogenCount`, `walk_parity`, `even_closed_walk`, `C5_not_twoColorable`, and `C6_twoColorable`.
- **`checks.premises`**: Finite simple graph instances plus `IsAcyclic`, `IsTree`, `2 ≤ |V|`, connectedness, or a valid two-coloring where stated (no `ModelAssumptions` structure). Counterexamples: `C₃` has cycle rank `1 ≠ 0`; `C₆` has `H = 12 ≠ 14`; a 1-vertex tree has 0 leaves; `C₃` plus an isolated vertex has `|E| + 1 = |V|` and `H = 2|V| + 2` without being a tree (connectedness is essential); the star `K_{1,5}` is a legal tree where the central vertex contributes `4 - 5 = -1`, showing that tetravalency (`deg v ≤ 4`) is NOT a hypothesis of the hydrogen-count theorems.
- **`checks.strength`**: Exact graph-theoretic counting and walk-parity results. The formal alkane identity is algebraically broader than realizable saturated hydrocarbons because `deg v ≤ 4` is a modeling assumption in prose only. `cycleRank` is defined as the integer `|E| - |V| + c` (equivalence with cycle-space dimension is not registered); `nat_truncation_single_vertex` is an arithmetic footnote without a graph argument.
- **`boundaries`**: Unlabeled simple graphs only (no atom types, bond-order assignments, electronic spectra, or aromaticity criteria); bond-order excess is handled only by the unregistered definition `totalIHD`; `C₅` and `C₆` are specific ring examples rather than a general odd-cycle bipartiteness criterion.
- **`evidence`**: Primary references: Diestel, *Graph Theory*, §§1.5–1.6; IUPAC Gold Book A00222 (alkanes `C_n H_{2n+2}`); Trinajstić, *Chemical Graph Theory*. The `standard_only` axiom profile is certified by repository CI on `audited_commit` (`9708f5725fdf3bb79ce22c5a1eb7e00e973fd4da`); the blind semantic review sessions themselves were strictly read-only source inspections without rebuilding. Reproducible axiom-audit command(s):

```bash
scripts/verify_axioms.sh --profile standard_only ChemPaperLib.Structure.MolecularGraph \
  ChemPaperLib.Structure.MolecularGraph.cycleRank_nonneg ChemPaperLib.Structure.MolecularGraph.cycleRank_eq_zero_of_isAcyclic ChemPaperLib.Structure.MolecularGraph.alkane_hydrogenCount \
  ChemPaperLib.Structure.MolecularGraph.tree_leaves_bound ChemPaperLib.Structure.MolecularGraph.nat_truncation_single_vertex ChemPaperLib.Structure.MolecularGraph.isTree_of_connected_and_card \
  ChemPaperLib.Structure.MolecularGraph.isTree_of_connected_and_hydrogenCount ChemPaperLib.Structure.MolecularGraph.walk_parity ChemPaperLib.Structure.MolecularGraph.even_closed_walk \
  ChemPaperLib.Structure.MolecularGraph.C5_not_twoColorable ChemPaperLib.Structure.MolecularGraph.C6_twoColorable
```

### SA-Conjecture-UniversalIonization-v1

```yaml
record_id: SA-Conjecture-UniversalIonization-v1
audit_kind: catalog_entry
entry_id: Conjecture-UniversalIonization
module: Conjectures/UniversalIonization
watched_files:
  - Conjectures/UniversalIonization/IntervalArith.lean
  - Conjectures/UniversalIonization/SecantConcavity.lean
  - Conjectures/UniversalIonization/CosineSOSCore.lean
  - Conjectures/UniversalIonization/CertC1.lean
  - Conjectures/UniversalIonization/CertC2.lean
  - Conjectures/UniversalIonization/CertC3.lean
  - Conjectures/UniversalIonization/HPSAlgebraS3.lean
  - Conjectures/UniversalIonization/HPSAlgebraOther.lean
  - Conjectures/UniversalIonization/MainTheorems.lean
  - PAPERS.md
  - Conjectures/UniversalIonization/paper/main.tex
  - lake-manifest.json
  - lean-toolchain
audited_commit: 9708f5725fdf3bb79ce22c5a1eb7e00e973fd4da
scope: full_registered_decls
derived_status: current
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_2_astra: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 62
audited_declarations:
  - Conjectures.UniversalIonization.IntervalArith.fdiv_sound
  - Conjectures.UniversalIonization.IntervalArith.cdiv_sound
  - Conjectures.UniversalIonization.IntervalArith.expFixed_sound
  - Conjectures.UniversalIonization.IntervalArith.cosFixed_sound
  - Conjectures.UniversalIonization.IntervalArith.exp_three_gt_twenty
  - Conjectures.UniversalIonization.IntervalArith.exp_three_lt_twentyone
  - Conjectures.UniversalIonization.SecantConcavity.secant_concavity_lower_bound
  - Conjectures.UniversalIonization.SecantConcavity.checkLeaves_sound
  - Conjectures.UniversalIonization.SecantConcavity.certH_nonneg_of_checkLeaves
  - Conjectures.UniversalIonization.CosineSOSCore.pointwise_cosine_sos_s3
  - Conjectures.UniversalIonization.CosineSOSCore.pointwise_cosine_sos_s2
  - Conjectures.UniversalIonization.CosineSOSCore.discrete_sum_full_s3
  - Conjectures.UniversalIonization.CosineSOSCore.discrete_sum_offdiag_s3
  - Conjectures.UniversalIonization.CosineSOSCore.discrete_sum_full_s2
  - Conjectures.UniversalIonization.CosineSOSCore.discrete_sum_offdiag_s2
  - Conjectures.UniversalIonization.CosineSOSCore.betaRad_le_one
  - Conjectures.UniversalIonization.CosineSOSCore.betaRad_ge_of_cert_s3
  - Conjectures.UniversalIonization.CosineSOSCore.betaRad_ge_of_cert_s2
  - Conjectures.UniversalIonization.CertC1.check_C1_s3_m1
  - Conjectures.UniversalIonization.CertC1.cert_c1_nonneg
  - Conjectures.UniversalIonization.CertC1.betaRad_s3_ge_c1
  - Conjectures.UniversalIonization.CertC2.check_C2_s3_m6
  - Conjectures.UniversalIonization.CertC2.cert_c2_nonneg
  - Conjectures.UniversalIonization.CertC2.betaRad_s3_ge_c2
  - Conjectures.UniversalIonization.CertC3.check_C3_s2_m4
  - Conjectures.UniversalIonization.CertC3.cert_c3_nonneg
  - Conjectures.UniversalIonization.CertC3.betaRad_s2_ge_c3
  - Conjectures.UniversalIonization.HPSAlgebraS3.c_kin_s3_lt
  - Conjectures.UniversalIonization.HPSAlgebraS3.HPSAtomInputS3.nonempty_witness
  - Conjectures.UniversalIonization.HPSAlgebraS3.hps_s3_bound_of_beta_ge
  - Conjectures.UniversalIonization.HPSAlgebraS3.hps_s3_endpoint_bound
  - Conjectures.UniversalIonization.HPSAlgebraS3.hps_s3_compact_Z4
  - Conjectures.UniversalIonization.HPSAlgebraS3.hps_s3_compact_Z2
  - Conjectures.UniversalIonization.HPSAlgebraS3.hps_s3_compact_Z1
  - Conjectures.UniversalIonization.HPSAlgebraS3.hps_s3_compact_m1_Z4
  - Conjectures.UniversalIonization.HPSAlgebraOther.c_kin_s2_lt
  - Conjectures.UniversalIonization.HPSAlgebraOther.s2_discrete_lower_bound
  - Conjectures.UniversalIonization.HPSAlgebraOther.hartree_s2_bound_of_beta_ge
  - Conjectures.UniversalIonization.HPSAlgebraOther.hps_s2_fermion_bound_of_beta_ge
  - Conjectures.UniversalIonization.HPSAlgebraOther.HPSAtomInputS2.nonempty_witness
  - Conjectures.UniversalIonization.HPSAlgebraOther.BGBBosonInputS2.nonempty_witness
  - Conjectures.UniversalIonization.HPSAlgebraOther.bgb_s2_boson_general_bound
  - Conjectures.UniversalIonization.HPSAlgebraOther.bgb_s2_boson_conditional_Z10
  - Conjectures.UniversalIonization.HPSAlgebraOther.bgb_s2_boson_conditional_Z12
  - Conjectures.UniversalIonization.MainTheorems.fermion_ionization_s3_m1_Z4
  - Conjectures.UniversalIonization.MainTheorems.fermion_ionization_s3_m6_Z4
  - Conjectures.UniversalIonization.MainTheorems.fermion_ionization_s3_m6_Z2
  - Conjectures.UniversalIonization.MainTheorems.fermion_ionization_s3_m6_Z1
  - Conjectures.UniversalIonization.MainTheorems.fermion_ionization_s2_m4_Z2
  - Conjectures.UniversalIonization.MainTheorems.boson_ionization_s2_m4_conditional_Z10
  - Conjectures.UniversalIonization.MainTheorems.boson_ionization_s2_m4_conditional_Z12
  - Conjectures.UniversalIonization.MainTheorems.hartree_ionization_s2_m4
  - Conjectures.UniversalIonization.MainTheorems.fermion_s3_interface_nonempty
  - Conjectures.UniversalIonization.MainTheorems.fermion_s2_interface_nonempty
  - Conjectures.UniversalIonization.MainTheorems.boson_s2_interface_nonempty
  - Conjectures.UniversalIonization.MainTheorems.fermion_ionization_s3_m1_Z4_allN
  - Conjectures.UniversalIonization.MainTheorems.fermion_ionization_s3_m6_Z4_allN
  - Conjectures.UniversalIonization.MainTheorems.fermion_ionization_s3_m6_Z2_allN
  - Conjectures.UniversalIonization.MainTheorems.fermion_ionization_s3_m6_Z1_allN
  - Conjectures.UniversalIonization.MainTheorems.fermion_ionization_s2_m4_Z2_allN
  - Conjectures.UniversalIonization.MainTheorems.boson_ionization_s2_m4_conditional_Z10_allN
  - Conjectures.UniversalIonization.MainTheorems.boson_ionization_s2_m4_conditional_Z12_allN
```

- **`checks.symbol`**: All 62 registered declarations across 9 modules match the companion manuscript layer by layer: fixed-point interval arithmetic (`fdiv_sound`, `cdiv_sound`, `expFixed_sound`, `cosFixed_sound`, `20 < e³ < 21`), secant-concavity leaf checker (`secant_concavity_lower_bound`, `checkLeaves_sound`, `certH_nonneg_of_checkLeaves`), cosine sum-of-squares core and radial infimum `β_s^rad` (`pointwise_cosine_sos_s3/s2`, discrete full/off-diagonal sums, `betaRad_le_one`, `betaRad_ge_of_cert_s3/s2`), three kernel-checked rational certificates `C1` (`β_3^rad ≥ 91/100`), `C2` (`β_3^rad ≥ 2297/2500`), `C3` (`β_2^rad ≥ 4327/5000`), and all HPS/BGB/Hartree ionization bounds (fermions `s = 3` for `Z ≥ 4, 2, 1` with `c = 3.91, 3.96, 4.11`; `s = 2` for `Z ≥ 2` with `c = 2.87`; Hartree `N_h ≤ (6250/4327) Z`; bosons for `Z ≥ 10, 12`; plus the 7 `*_allN` universal-`N` forms).
- **`checks.premises`**: `checkLeaves_sound` covers `[0, 3]` and requires the explicit tail budget to extend to `u ≥ 0`. Atomic bounds consume named input records (`HPSAtomInputS3`, `HPSAtomInputS2`, `BGBBosonInputS2`, `HartreeInputS2`): the HPS and BGB interfaces carry `2 ≤ N`, `0 ≤ α`, `β_rad ≤ β`, mean-field and kinetic/BGB inequalities, Lieb's `N < 2Z + 1`, and for `BGBBosonInputS2` the sign conditions `0 < C_IE` and `0 ≤ D` (the numerical upper bounds `C_IE ≤ 1242/10000` and `D ≤ 4433118/10000000` are passed separately as `hCIE` and `hD` to the boson ionization theorems); `HartreeInputS2` carries `0 < Z`, `β_rad ≤ β`, and the Benguria–Tubino (2022, Theorem 3.1) inequality `hbt : N_h ≤ (5 / (4 * β)) * Z` (positivity of `β` is derived from the `C3` bound `4327/5000 ≤ β_rad` together with `β_rad ≤ β`), yielding `N_h ≤ (6250/4327) Z`. The three HPS and BGB interfaces (`HPSAtomInputS3`, `HPSAtomInputS2`, `BGBBosonInputS2`) carry kernel-checked nonemptiness witnesses (`nonempty_witness`, `fermion_s3_interface_nonempty`, `fermion_s2_interface_nonempty`, `boson_s2_interface_nonempty`, e.g. `(Z, N) = (10, 10)` for `s = 3` and `(12, 2)` for `s = 2`); no separate registered nonemptiness witness is listed for `HartreeInputS2`. Dropping `β_rad ≤ β` severs transfer of the certified radial constant to the mean-field or Hartree bound; dropping `hlieb`, `hkinetic`, or `hbt` removes the `Z`-cutoffs and `N`-vs-`Z` linkage; fixing `Z` and taking arbitrarily large `N` refutes any bound without the input record.
- **`checks.strength`**: Unconditional kernel-checked radial constant lower bounds (`decide +kernel`) paired with conditional non-asymptotic ionization bounds matching all rational constants and `Z`-cutoffs in the companion paper. `*_allN` closes `N ≤ 1` automatically while still requiring the input hypothesis for `N ≥ 2`.
- **`boundaries`**: **Disclosed conditional reduction**: the ionization theorems quantify over abstract real tuples satisfying the HPS/BGB/Hartree inequalities and do not formalize the `N`-electron Schrödinger operator or `N_c(Z)` directly (interface witnesses certify algebraic satisfiability only). No proof of irrationality of `β_rad` is registered (any remark on irrationality in the companion manuscript lies outside registered Lean scope); strict numerical improvement over literature `m_3 = 0.8941` / `m_2 = 0.8284` is not separately registered.
- **`evidence`**: Primary references: Companion paper `Conjectures/UniversalIonization/paper/main.tex` (Zenodo DOI `10.5281/zenodo.25106392`, `tab:modules`, `def:radialdomain`, `rem:assumptions`). The `standard_only` axiom profile is certified by repository CI on `audited_commit` (`9708f5725fdf3bb79ce22c5a1eb7e00e973fd4da`); the blind semantic review sessions themselves were strictly read-only source inspections without rebuilding. Reproducible axiom-audit command(s):

```bash
scripts/verify_axioms.sh --profile standard_only Conjectures.UniversalIonization.IntervalArith \
  Conjectures.UniversalIonization.IntervalArith.fdiv_sound Conjectures.UniversalIonization.IntervalArith.cdiv_sound Conjectures.UniversalIonization.IntervalArith.expFixed_sound \
  Conjectures.UniversalIonization.IntervalArith.cosFixed_sound Conjectures.UniversalIonization.IntervalArith.exp_three_gt_twenty Conjectures.UniversalIonization.IntervalArith.exp_three_lt_twentyone
scripts/verify_axioms.sh --profile standard_only Conjectures.UniversalIonization.SecantConcavity Conjectures.UniversalIonization.SecantConcavity.secant_concavity_lower_bound Conjectures.UniversalIonization.SecantConcavity.checkLeaves_sound Conjectures.UniversalIonization.SecantConcavity.certH_nonneg_of_checkLeaves
scripts/verify_axioms.sh --profile standard_only Conjectures.UniversalIonization.CosineSOSCore \
  Conjectures.UniversalIonization.CosineSOSCore.pointwise_cosine_sos_s3 Conjectures.UniversalIonization.CosineSOSCore.pointwise_cosine_sos_s2 Conjectures.UniversalIonization.CosineSOSCore.discrete_sum_full_s3 \
  Conjectures.UniversalIonization.CosineSOSCore.discrete_sum_offdiag_s3 Conjectures.UniversalIonization.CosineSOSCore.discrete_sum_full_s2 Conjectures.UniversalIonization.CosineSOSCore.discrete_sum_offdiag_s2 \
  Conjectures.UniversalIonization.CosineSOSCore.betaRad_le_one Conjectures.UniversalIonization.CosineSOSCore.betaRad_ge_of_cert_s3 Conjectures.UniversalIonization.CosineSOSCore.betaRad_ge_of_cert_s2
scripts/verify_axioms.sh --profile standard_only Conjectures.UniversalIonization.CertC1 Conjectures.UniversalIonization.CertC1.check_C1_s3_m1 Conjectures.UniversalIonization.CertC1.cert_c1_nonneg Conjectures.UniversalIonization.CertC1.betaRad_s3_ge_c1
scripts/verify_axioms.sh --profile standard_only Conjectures.UniversalIonization.CertC2 Conjectures.UniversalIonization.CertC2.check_C2_s3_m6 Conjectures.UniversalIonization.CertC2.cert_c2_nonneg Conjectures.UniversalIonization.CertC2.betaRad_s3_ge_c2
scripts/verify_axioms.sh --profile standard_only Conjectures.UniversalIonization.CertC3 Conjectures.UniversalIonization.CertC3.check_C3_s2_m4 Conjectures.UniversalIonization.CertC3.cert_c3_nonneg Conjectures.UniversalIonization.CertC3.betaRad_s2_ge_c3
scripts/verify_axioms.sh --profile standard_only Conjectures.UniversalIonization.HPSAlgebraS3 \
  Conjectures.UniversalIonization.HPSAlgebraS3.c_kin_s3_lt Conjectures.UniversalIonization.HPSAlgebraS3.HPSAtomInputS3.nonempty_witness Conjectures.UniversalIonization.HPSAlgebraS3.hps_s3_bound_of_beta_ge \
  Conjectures.UniversalIonization.HPSAlgebraS3.hps_s3_endpoint_bound Conjectures.UniversalIonization.HPSAlgebraS3.hps_s3_compact_Z4 Conjectures.UniversalIonization.HPSAlgebraS3.hps_s3_compact_Z2 \
  Conjectures.UniversalIonization.HPSAlgebraS3.hps_s3_compact_Z1 Conjectures.UniversalIonization.HPSAlgebraS3.hps_s3_compact_m1_Z4
scripts/verify_axioms.sh --profile standard_only Conjectures.UniversalIonization.HPSAlgebraOther \
  Conjectures.UniversalIonization.HPSAlgebraOther.c_kin_s2_lt Conjectures.UniversalIonization.HPSAlgebraOther.s2_discrete_lower_bound Conjectures.UniversalIonization.HPSAlgebraOther.hartree_s2_bound_of_beta_ge \
  Conjectures.UniversalIonization.HPSAlgebraOther.hps_s2_fermion_bound_of_beta_ge Conjectures.UniversalIonization.HPSAlgebraOther.HPSAtomInputS2.nonempty_witness Conjectures.UniversalIonization.HPSAlgebraOther.BGBBosonInputS2.nonempty_witness \
  Conjectures.UniversalIonization.HPSAlgebraOther.bgb_s2_boson_general_bound Conjectures.UniversalIonization.HPSAlgebraOther.bgb_s2_boson_conditional_Z10 Conjectures.UniversalIonization.HPSAlgebraOther.bgb_s2_boson_conditional_Z12
scripts/verify_axioms.sh --profile standard_only Conjectures.UniversalIonization.MainTheorems \
  Conjectures.UniversalIonization.MainTheorems.fermion_ionization_s3_m1_Z4 Conjectures.UniversalIonization.MainTheorems.fermion_ionization_s3_m6_Z4 Conjectures.UniversalIonization.MainTheorems.fermion_ionization_s3_m6_Z2 \
  Conjectures.UniversalIonization.MainTheorems.fermion_ionization_s3_m6_Z1 Conjectures.UniversalIonization.MainTheorems.fermion_ionization_s2_m4_Z2 Conjectures.UniversalIonization.MainTheorems.boson_ionization_s2_m4_conditional_Z10 \
  Conjectures.UniversalIonization.MainTheorems.boson_ionization_s2_m4_conditional_Z12 Conjectures.UniversalIonization.MainTheorems.hartree_ionization_s2_m4 Conjectures.UniversalIonization.MainTheorems.fermion_s3_interface_nonempty \
  Conjectures.UniversalIonization.MainTheorems.fermion_s2_interface_nonempty Conjectures.UniversalIonization.MainTheorems.boson_s2_interface_nonempty Conjectures.UniversalIonization.MainTheorems.fermion_ionization_s3_m1_Z4_allN \
  Conjectures.UniversalIonization.MainTheorems.fermion_ionization_s3_m6_Z4_allN Conjectures.UniversalIonization.MainTheorems.fermion_ionization_s3_m6_Z2_allN Conjectures.UniversalIonization.MainTheorems.fermion_ionization_s3_m6_Z1_allN \
  Conjectures.UniversalIonization.MainTheorems.fermion_ionization_s2_m4_Z2_allN Conjectures.UniversalIonization.MainTheorems.boson_ionization_s2_m4_conditional_Z10_allN Conjectures.UniversalIonization.MainTheorems.boson_ionization_s2_m4_conditional_Z12_allN
```

### SA-Conjecture-ElectrocatalysisGlobalLimits-v1

```yaml
record_id: SA-Conjecture-ElectrocatalysisGlobalLimits-v1
audit_kind: catalog_entry
entry_id: Conjecture-ElectrocatalysisGlobalLimits
module: Conjectures/ElectrocatalysisGlobalLimits
watched_files:
  - Conjectures/ElectrocatalysisGlobalLimits/Statement.lean
  - Conjectures/ElectrocatalysisGlobalLimits/Core.lean
  - Conjectures/ElectrocatalysisGlobalLimits/CompatOER.lean
  - Conjectures/ElectrocatalysisGlobalLimits/SabatierLSR.lean
  - Conjectures/ElectrocatalysisGlobalLimits/TafelNoGo.lean
  - Conjectures/ElectrocatalysisGlobalLimits/NonlinearCO2RR.lean
  - Papers/ElectrocatalysisHER_OER/Defs.lean
  - ChemPaperLib/Electrochemistry/ButlerVolmer.lean
  - PAPERS.md
  - Conjectures/ElectrocatalysisGlobalLimits/paper/main.tex
  - Conjectures/ElectrocatalysisGlobalLimits/paper/appendix.tex
  - Conjectures/ElectrocatalysisGlobalLimits/paper/sec_framework.tex
  - Conjectures/ElectrocatalysisGlobalLimits/paper/sec_suite1.tex
  - Conjectures/ElectrocatalysisGlobalLimits/paper/sec_suite2.tex
  - Conjectures/ElectrocatalysisGlobalLimits/paper/sec_suite3.tex
  - lake-manifest.json
  - lean-toolchain
audited_commit: 9708f5725fdf3bb79ce22c5a1eb7e00e973fd4da
scope: full_registered_decls
derived_status: current
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_2_astra: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 51
audited_declarations:
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.c0_exp_weighted_jensen
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.c0_exp_weighted_jensen_eq_iff
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.c1_unicyclic_steady_exists_unique
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.c2_christiansenTerm_eq_exp
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.c2_flux_eq_exp_ratio
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.c3_compat_oer_denom
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.c3_compat_oer_netFlux
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.c3_compat_oer_flux
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1a_sabatier_global_ceiling
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1a_sabatier_ceiling_eq_m1
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1a_sabatier_ceiling_eq_iff
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1a_sabatier_single_term_ratio
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1a_sabatier_single_term_ratio_bounds
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1a_het_denom_lower
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1a_het_global_ceiling
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1a_het_fwd_ceiling_strict
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1b_oer_lsr_high_ceiling
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1b_oer_lsr_low_ceiling
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1b_oer_lsr_crossover_iff
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1b_oer_lsr_crossover_half_iff
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1b_oer_lsr_half_ceiling
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1b_oer_lsr_half_ceiling_ratio
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1b_oer_lsr_half_ceiling_ratio_tendsto
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1b_oer_lsr_three_term_doubling
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1b_oer_lsr_single_term_gt_two_iff
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1b_oer_lsr_centered_single_term_gt_two
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm2a_hasDerivAt_neg_log_denom
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm2a_hasDerivAt_log_flux
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm2a_alphaTilde_mem_Icc_of_bounds
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm2a_alphaTilde_envelope_unit_n
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm2a_log_flux_deriv_pos_of_nonneg
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm2b_hasDerivAt_alphaTilde
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm2b_slopeVar_eq_zero_iff
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm2b_slopeVar_pos_iff
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm2b_log_flux_second_deriv_eq
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm2b_log_flux_second_deriv_neg
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm2b_tafelSlope_lt_of_alphaApp_pos
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm2b_tafelSlope_strictMonoOn
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm2b_alphaTilde_deriv_popoviciu_bounds
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm2b_alphaTilde_deriv_popoviciu_unit_n
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm2c_parallel_log_sum_second_deriv_identity
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm2c_parallel_two_cycle_positive_curvature_witness
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm3a_co2rrVF_sum_eq_zero
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm3a_co2rr_unique_positive_steady_state
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm3b_co2rr_selectivity_upper_bound
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm3b_co2rr_carbon_selectivity_bound
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm3b_co2rr_selectivity_eps_tight
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm3c_co2rr_gammaNL_mem
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm3c_co2rr_her_log_deriv_bounds
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm3c_co2rr_elasticity_identity
  - Conjectures.ElectrocatalysisGlobalLimits.Statement.thm3c_co2rr_selectivity_sensitivity_envelope
```

- **`checks.symbol`**: All 51 wrapper declarations in `Statement.lean` correspond one-to-one with `appendix.tex` #1–#51 and their source proofs across `Core`, `CompatOER`, `SabatierLSR`, `TafelNoGo`, and `NonlinearCO2RR`: `C0`–`C3` (weighted exponential Jensen + equality iff, unique positive normalized unicyclic steady state, Christiansen exponential flux ratio, 4-step OER compatibility); `1A`–`1B` (m-step Sabatier global ceiling, `m = 1` identity, `m ≥ 2` equality iff, `(m, m²)` single-term bracket, heterogeneous harmonic bounds, 4-step OER LSR ceilings, crossover, `α = 1/2` ratio limit `2 exp(-βδ/4)`, 3-term doubling); `2A`–`2C` (exact `-log Z` and `log J` derivatives, `α̃` envelope, `dα̃/dη = -f Var`, strict concavity of `log J` for `m ≥ 2`, monotone Tafel slope, Popoviciu `-(b-a)²/4` bound, parallel two-cycle positive-curvature witness `1/16 - 64/63²`); `3A`–`3C` (unique positive simplex steady state for 5-variable CO₂RR/HER, quadratic selectivity ceiling + `ε`-tightness, elasticity identity, sensitivity envelope).
- **`checks.premises`**: `UnicyclicECatParams m` (`NeZero m`, positive `ν_i, β, f, ∑ n_i`, gauge-fixed `∑ dG0 = 0`), unit electron count `n_i = 1` and uniform `α` for homogeneous `1A`, `m ≥ 2` and `0 < α_i < 1` for heterogeneous/LSR bounds, `η > 0`, and 10 strictly positive rate constants in `CO2RRHERRates`. Explicit witnesses inhabit the structures (`thm2c_parallel_two_cycle_positive_curvature_witness` and `thm3b_co2rr_selectivity_eps_tight`). Counterexamples: dropping rate positivity degenerates the Christiansen denominator; dropping `n_i = 1` invalidates the Sabatier factor `m`; dropping `0 < α < 1` breaks `α^α (1-α)^{1-α}`; dropping the quadratic step `k₂` collapses the CO₂RR selectivity bound to the linear case.
- **`checks.strength`**: Exact in dimensionless overpotential `u = fη > 0`; all constants (`(m, m²)`, `1/4`, `1/16 - 64/63²`, quadratic root) match the companion paper verbatim. In `2B`, strict concavity of `log J` holds for `m ≥ 2` at `η > 0`; `2C` proves that summing two individually concave unicyclic fluxes can yield positive curvature.
- **`boundaries`**: Applies strictly to the frozen Butler–Volmer mass-action unicyclic and 7-step CO₂RR/HER models (not physical electrodes with transport or double-layer effects); `thm1b_oer_lsr_half_ceiling_ratio_tendsto` applies to the ceiling ratio, not a claim that measured flux ratios attain that limit; strict Tafel-slope monotonicity additionally requires nonnegative `n_i, α_i`; `thm3a` proves steady-state uniqueness on the simplex without proving dynamical convergence; `thm3b` proves `ε`-tightness rather than attainment; `thm2b_log_flux_second_deriv_eq` expresses the second derivative via nested `deriv` at `η > 0`.
- **`evidence`**: Primary references: Companion paper `Conjectures/ElectrocatalysisGlobalLimits/paper/` (`main.tex`, `appendix.tex`, `sec_framework.tex`, `sec_suite1–3.tex`; Zenodo DOI `10.5281/zenodo.25106397`). The `standard_only` axiom profile is certified by repository CI on `audited_commit` (`9708f5725fdf3bb79ce22c5a1eb7e00e973fd4da`); the blind semantic review sessions themselves were strictly read-only source inspections without rebuilding. Reproducible axiom-audit command(s):

```bash
scripts/verify_axioms.sh --profile standard_only Conjectures.ElectrocatalysisGlobalLimits.Statement \
  Conjectures.ElectrocatalysisGlobalLimits.Statement.c0_exp_weighted_jensen Conjectures.ElectrocatalysisGlobalLimits.Statement.c0_exp_weighted_jensen_eq_iff Conjectures.ElectrocatalysisGlobalLimits.Statement.c1_unicyclic_steady_exists_unique \
  Conjectures.ElectrocatalysisGlobalLimits.Statement.c2_christiansenTerm_eq_exp Conjectures.ElectrocatalysisGlobalLimits.Statement.c2_flux_eq_exp_ratio Conjectures.ElectrocatalysisGlobalLimits.Statement.c3_compat_oer_denom \
  Conjectures.ElectrocatalysisGlobalLimits.Statement.c3_compat_oer_netFlux Conjectures.ElectrocatalysisGlobalLimits.Statement.c3_compat_oer_flux Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1a_sabatier_global_ceiling \
  Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1a_sabatier_ceiling_eq_m1 Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1a_sabatier_ceiling_eq_iff Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1a_sabatier_single_term_ratio \
  Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1a_sabatier_single_term_ratio_bounds Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1a_het_denom_lower Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1a_het_global_ceiling \
  Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1a_het_fwd_ceiling_strict Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1b_oer_lsr_high_ceiling Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1b_oer_lsr_low_ceiling \
  Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1b_oer_lsr_crossover_iff Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1b_oer_lsr_crossover_half_iff Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1b_oer_lsr_half_ceiling \
  Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1b_oer_lsr_half_ceiling_ratio Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1b_oer_lsr_half_ceiling_ratio_tendsto Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1b_oer_lsr_three_term_doubling \
  Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1b_oer_lsr_single_term_gt_two_iff Conjectures.ElectrocatalysisGlobalLimits.Statement.thm1b_oer_lsr_centered_single_term_gt_two Conjectures.ElectrocatalysisGlobalLimits.Statement.thm2a_hasDerivAt_neg_log_denom \
  Conjectures.ElectrocatalysisGlobalLimits.Statement.thm2a_hasDerivAt_log_flux Conjectures.ElectrocatalysisGlobalLimits.Statement.thm2a_alphaTilde_mem_Icc_of_bounds Conjectures.ElectrocatalysisGlobalLimits.Statement.thm2a_alphaTilde_envelope_unit_n \
  Conjectures.ElectrocatalysisGlobalLimits.Statement.thm2a_log_flux_deriv_pos_of_nonneg Conjectures.ElectrocatalysisGlobalLimits.Statement.thm2b_hasDerivAt_alphaTilde Conjectures.ElectrocatalysisGlobalLimits.Statement.thm2b_slopeVar_eq_zero_iff \
  Conjectures.ElectrocatalysisGlobalLimits.Statement.thm2b_slopeVar_pos_iff Conjectures.ElectrocatalysisGlobalLimits.Statement.thm2b_log_flux_second_deriv_eq Conjectures.ElectrocatalysisGlobalLimits.Statement.thm2b_log_flux_second_deriv_neg \
  Conjectures.ElectrocatalysisGlobalLimits.Statement.thm2b_tafelSlope_lt_of_alphaApp_pos Conjectures.ElectrocatalysisGlobalLimits.Statement.thm2b_tafelSlope_strictMonoOn Conjectures.ElectrocatalysisGlobalLimits.Statement.thm2b_alphaTilde_deriv_popoviciu_bounds \
  Conjectures.ElectrocatalysisGlobalLimits.Statement.thm2b_alphaTilde_deriv_popoviciu_unit_n Conjectures.ElectrocatalysisGlobalLimits.Statement.thm2c_parallel_log_sum_second_deriv_identity Conjectures.ElectrocatalysisGlobalLimits.Statement.thm2c_parallel_two_cycle_positive_curvature_witness \
  Conjectures.ElectrocatalysisGlobalLimits.Statement.thm3a_co2rrVF_sum_eq_zero Conjectures.ElectrocatalysisGlobalLimits.Statement.thm3a_co2rr_unique_positive_steady_state Conjectures.ElectrocatalysisGlobalLimits.Statement.thm3b_co2rr_selectivity_upper_bound \
  Conjectures.ElectrocatalysisGlobalLimits.Statement.thm3b_co2rr_carbon_selectivity_bound Conjectures.ElectrocatalysisGlobalLimits.Statement.thm3b_co2rr_selectivity_eps_tight Conjectures.ElectrocatalysisGlobalLimits.Statement.thm3c_co2rr_gammaNL_mem \
  Conjectures.ElectrocatalysisGlobalLimits.Statement.thm3c_co2rr_her_log_deriv_bounds Conjectures.ElectrocatalysisGlobalLimits.Statement.thm3c_co2rr_elasticity_identity Conjectures.ElectrocatalysisGlobalLimits.Statement.thm3c_co2rr_selectivity_sensitivity_envelope
```

### SA-Conjecture-LowerEndotacticPersistence-v1

```yaml
record_id: SA-Conjecture-LowerEndotacticPersistence-v1
audit_kind: catalog_entry
entry_id: Conjecture-LowerEndotacticPersistence
module: Conjectures/LowerEndotacticPersistence
watched_files:
  - Conjectures/LowerEndotacticPersistence/Defs.lean
  - Conjectures/LowerEndotacticPersistence/LowerEndotactic.lean
  - Conjectures/LowerEndotacticPersistence/CaratheodoryMono.lean
  - Conjectures/LowerEndotacticPersistence/Main.lean
  - Conjectures/LowerEndotacticPersistence/OneSidedBarrier.lean
  - Conjectures/LowerEndotacticPersistence/GMASRegime2A.lean
  - Conjectures/LowerEndotacticPersistence/Examples/BlowUp3D.lean
  - vendor/openai-math-persistence/lean/GAC/Persistence/Model/Network.lean
  - PAPERS.md
  - Conjectures/LowerEndotacticPersistence/paper/main.tex
  - lake-manifest.json
  - lean-toolchain
audited_commit: 9708f5725fdf3bb79ce22c5a1eb7e00e973fd4da
scope: full_registered_decls
derived_status: current
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_2_astra: verified_faithful
verdict: verified_faithful
audited_declarations_count: 14
audited_declarations:
  - LowerEndotacticPersistence.isLowerEndotactic_iff_witness
  - LowerEndotacticPersistence.exists_single_strict_witness_of_lowerEndotactic
  - LowerEndotacticPersistence.caratheodory_affineMinimum_monotoneOn
  - LowerEndotacticPersistence.uniform_persistence_of_lowerEndotactic_caratheodory
  - LowerEndotacticPersistence.liminf_pos_of_lowerEndotactic_caratheodory
  - LowerEndotacticPersistence.bounded_persistent_of_lowerEndotactic
  - LowerEndotacticPersistence.blowup3D_isLowerEndotactic
  - LowerEndotacticPersistence.blowup3D_not_ordinaryEndotactic
  - LowerEndotacticPersistence.blowup3D_not_weaklyReversible
  - LowerEndotacticPersistence.blowup3D_no_global_positive_solution_from_blowup_seed
  - LowerEndotacticPersistence.blowup3D_has_bounded_solution_and_persistent
  - LowerEndotacticPersistence.gmas_regime2A_linkage_persistence
  - LowerEndotacticPersistence.gmas_regime2A_global_persistence
  - LowerEndotacticPersistence.gmas_regime2A_3D_example
```

- **`checks.symbol`**: All 14 registered declarations match the companion manuscript verbatim: lower-endotactic witness characterizations (`isLowerEndotactic_iff_witness`, `exists_single_strict_witness_of_lowerEndotactic`), affine-minimum monotonicity along Carathéodory trajectories (`caratheodory_affineMinimum_monotoneOn`), arbitrary-positive-dimension uniform persistence (`uniform_persistence_of_lowerEndotactic_caratheodory`, with `ε` quantified before `κ, x₀, x`), positive `liminf` and integer-complex corollaries (`liminf_pos_of_lowerEndotactic_caratheodory`, `bounded_persistent_of_lowerEndotactic`), all 5 `BlowUp3D` dichotomy theorems (lower-endotactic, not ordinary endotactic, not weakly reversible, no global positive solution from `(1, 1, 4)`, bounded persistent solution from `(1, 1, 1)`), and all 3 `GMASRegime2A` theorems (linkage persistence, global affine-diagonal persistence, 3D inhibitory example).
- **`checks.premises`**: Consumes `0 < d`, `IsLowerEndotactic N` (quantifying over nonnegative `r ∈ ℝ^d_{≥ 0}`), `0 < kmin ≤ kmax`, `0 < δ₀ ≤ M`, measurable a.e. `[kmin, kmax]` rate history `κ`, positive Carathéodory solution, and the a priori upper bound `x_i(t) ≤ M` for all `t ≥ 0`. Explicit finite networks (`blowup3DNetwork` and the 3D inhibitory GMAS network) witness non-vacuity of both sides of the boundedness dichotomy. Counterexample for dropping the a priori upper bound: the companion paper's unbounded 2D network (`0 → X, 0 → Y, X+Y → Y`, not itself registered) has `x(t) → 0`; dropping `0 < d` makes `Fin d` empty; dropping `0 < kmin` or positivity breaks the Carathéodory integral estimates.
- **`checks.strength`**: Quantifier order matches the paper clause by clause (`ε` depends only on `(N, kmin, kmax, M, δ₀)`), proved constructively via one-sided barriers rather than non-constructive compactness; positive `liminf` holds even when `M` varies per trajectory.
- **`boundaries`**: Positivity, global forward existence, and the upper bound `M` are inputs rather than derived consequences; `blowup3D_no_global_positive_solution_from_blowup_seed` proves non-existence of a global positive solution without registering an explicit finite blow-up time; GMAS Regime 2A covers a strict subclass (classwise lower-endotactic networks with positive diagonal scaling `D` and per-class affine kinetic orders); `r = 0` is vacuously satisfied as intended; real-complex networks generalize integer complexes (embedded via `ofNatNetwork`).
- **`evidence`**: Primary references: Companion paper `Conjectures/LowerEndotacticPersistence/paper/main.tex` (`tab:correspondence`, `thm:main`, `rem:quantifiers`, `thm:3dblowup`, `thm:gmas`; Zenodo DOI `10.5281/zenodo.25106402`). The `standard_only` axiom profile is certified by repository CI on `audited_commit` (`9708f5725fdf3bb79ce22c5a1eb7e00e973fd4da`); the blind semantic review sessions themselves were strictly read-only source inspections without rebuilding. Reproducible axiom-audit command(s):

```bash
scripts/verify_axioms.sh --profile standard_only Conjectures.LowerEndotacticPersistence.LowerEndotactic LowerEndotacticPersistence.isLowerEndotactic_iff_witness LowerEndotacticPersistence.exists_single_strict_witness_of_lowerEndotactic
scripts/verify_axioms.sh --profile standard_only Conjectures.LowerEndotacticPersistence.CaratheodoryMono LowerEndotacticPersistence.caratheodory_affineMinimum_monotoneOn
scripts/verify_axioms.sh --profile standard_only Conjectures.LowerEndotacticPersistence.Main LowerEndotacticPersistence.uniform_persistence_of_lowerEndotactic_caratheodory LowerEndotacticPersistence.liminf_pos_of_lowerEndotactic_caratheodory LowerEndotacticPersistence.bounded_persistent_of_lowerEndotactic
scripts/verify_axioms.sh --profile standard_only Conjectures.LowerEndotacticPersistence.Examples.BlowUp3D \
  LowerEndotacticPersistence.blowup3D_isLowerEndotactic LowerEndotacticPersistence.blowup3D_not_ordinaryEndotactic LowerEndotacticPersistence.blowup3D_not_weaklyReversible \
  LowerEndotacticPersistence.blowup3D_no_global_positive_solution_from_blowup_seed LowerEndotacticPersistence.blowup3D_has_bounded_solution_and_persistent
scripts/verify_axioms.sh --profile standard_only Conjectures.LowerEndotacticPersistence.GMASRegime2A LowerEndotacticPersistence.gmas_regime2A_linkage_persistence LowerEndotacticPersistence.gmas_regime2A_global_persistence LowerEndotacticPersistence.gmas_regime2A_3D_example
```

### SA-Conjecture-PerdewSun-ExactExchangeBound-v1

```yaml
record_id: SA-Conjecture-PerdewSun-ExactExchangeBound-v1
audit_kind: catalog_entry
entry_id: Conjecture-PerdewSun-ExactExchangeBound
module: Conjectures/PerdewSunFx
watched_files:
  - Conjectures/PerdewSunFx/Sub120/Sub120MainBound.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120Envelope.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120Exchange.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120Model.lean
  - Conjectures/PerdewSunFx/Core/SlaterExchange.lean
  - Conjectures/PerdewSunFx/Core/ScaleLocalizedBochner.lean
  - Conjectures/PerdewSunFx/N2/RadialN2Bound.lean
  - Conjectures/PerdewSunFx/N2/MonopoleTransfer.lean
  - Conjectures/PerdewSunFx/N2/Newton.lean
  - Conjectures/PerdewSunFx/N2/AngularConstants.lean
  - Conjectures/PerdewSunFx/N2Bridge/SphereMeasure.lean
  - Conjectures/PerdewSunFx/N2Bridge/PolarTransport.lean
  - Conjectures/PerdewSunFx/N2Bridge/RadialVolume.lean
  - Conjectures/PerdewSunFx/N2Bridge/SphereProjection.lean
  - Conjectures/PerdewSunFx/N2Bridge/DipoleProjection.lean
  - Conjectures/PerdewSunFx/N2Bridge/AngularMoments.lean
  - Conjectures/PerdewSunFx/N2Bridge/PairCoordinates.lean
  - Conjectures/PerdewSunFx/N2Bridge/NewtonShell.lean
  - Conjectures/PerdewSunFx/N2Bridge/RadialCoulomb.lean
  - Conjectures/PerdewSunFx/N2Bridge/ShellForm.lean
  - Conjectures/PerdewSunFx/N2Bridge/ShellL2.lean
  - Conjectures/PerdewSunFx/N2Bridge/DipoleOperator.lean
  - Conjectures/PerdewSunFx/N2Bridge/AffineResidual.lean
  - Conjectures/PerdewSunFx/N2Bridge/VectorShell.lean
  - Conjectures/PerdewSunFx/N2Bridge/LogRadius.lean
  - Conjectures/PerdewSunFx/N2Bridge/SlaterShellData.lean
  - Conjectures/PerdewSunFx/N2Bridge/SlaterShellEnergy.lean
  - Conjectures/PerdewSunFx/N2Bridge/RadialSlaterN2.lean
  - PAPERS.md
  - Conjectures/PerdewSunFx/paper/main.tex
  - lake-manifest.json
  - lean-toolchain
audited_commit: 9708f5725fdf3bb79ce22c5a1eb7e00e973fd4da
scope: full_registered_decls
derived_status: current
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_2_astra: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 61
audited_declarations:
  - PerdewSunFx.Sub120.slater_exchange_bound_polarized_11159
  - PerdewSunFx.Sub120.slater_exchange_bound_unpolarized_08857
  - PerdewSunFx.Sub120.slater_exchange_enhancement_factor_11992
  - PerdewSunFx.Sub120.sub120_enhancement_factor_lt_six_fifths
  - PerdewSunFx.Sub120.slater_exchange_enhancement_factor_lt_120
  - PerdewSunFx.Sub120.sub120_bound_lt_prev_signed_bound
  - PerdewSunFx.Sub120.sub120_bound_lt_classical_neg_corr_barrier
  - PerdewSunFx.N2.sphereArea_real_univ
  - PerdewSunFx.N2.polar_preserves
  - PerdewSunFx.N2.integral_spherical_coordinates
  - PerdewSunFx.N2.integral_ball_hasDerivAt_sphere
  - PerdewSunFx.N2.measurePreserving_sphereRadius
  - PerdewSunFx.N2.measurePreserving_radius
  - PerdewSunFx.N2.radialVolume_ae_pos
  - PerdewSunFx.N2.integral_radialVolume
  - PerdewSunFx.N2.integral_norm_eq_radialVolume
  - PerdewSunFx.N2.integrable_norm_iff_radialVolume
  - PerdewSunFx.N2.integral_sphereProbability
  - PerdewSunFx.N2.integral_radialVolume_sphereProbability
  - PerdewSunFx.N2.sphereArea_integral_inner
  - PerdewSunFx.N2.sphereArea_map_inner
  - PerdewSunFx.N2.sphereProbability_integral_zonal
  - PerdewSunFx.N2.sphereLinear_mean
  - PerdewSunFx.N2.sphereLinear_second_moment
  - PerdewSunFx.N2.shellLinear_memLp_top
  - PerdewSunFx.N2.dipoleProjection_orthogonal
  - PerdewSunFx.N2.sphere_zonal_linear_moment
  - PerdewSunFx.N2.measurePreserving_shellPairPoint
  - PerdewSunFx.N2.integral_shellPairPoint
  - PerdewSunFx.N2.sphere_shell_distance
  - PerdewSunFx.N2.sphereArea_newton_shell
  - PerdewSunFx.N2.sphereArea_dipole_shell
  - PerdewSunFx.N2.sphereProbability_newton_shell
  - PerdewSunFx.N2.lintegral_radial_coulomb
  - PerdewSunFx.N2.coulombSelf_radial_eq_newtonSelf
  - PerdewSunFx.N2.finiteCoulomb_radial_iff
  - PerdewSunFx.N2.shellForm_integrable
  - PerdewSunFx.N2.shellForm_symmetric
  - PerdewSunFx.N2.shellForm_schur_add
  - PerdewSunFx.N2.unitShellKernel_L2_bound
  - PerdewSunFx.N2.sphereArea_coulomb_L2_dipole
  - PerdewSunFx.N2.unitShellKernel_continuous
  - PerdewSunFx.N2.shellForm_mean_zero_dipole_add
  - PerdewSunFx.N2.shellForm_mean_zero_dipole
  - PerdewSunFx.N2.shellForm_covariance_dipole
  - PerdewSunFx.N2.shell_affine_residual_bound
  - PerdewSunFx.N2.shellSpinIntegral_le_monopole_dipole
  - PerdewSunFx.N2.radialDipoleTerm_aestronglyMeasurable
  - PerdewSunFx.N2.radialDipoleTerm_ae_nonneg
  - PerdewSunFx.N2.radial_dipole_mass_two
  - PerdewSunFx.N2.norm_blochPoint_le_one
  - PerdewSunFx.N2.blochPoint_aestronglyMeasurable
  - PerdewSunFx.N2.norm_shellMeanBloch_le_one
  - PerdewSunFx.N2.shellMeanBloch_aestronglyMeasurable
  - PerdewSunFx.N2.radialNonradialDeficit_nonneg
  - PerdewSunFx.N2.radial_spin_balance
  - PerdewSunFx.N2.spin_radial_bound
  - PerdewSunFx.N2.oneElectronRadialCoulombBound_iff_newton
  - PerdewSunFx.N2.n2_radial_exchange_monopole_split
  - PerdewSunFx.N2.radialSlaterN2_deficit
  - PerdewSunFx.N2.radialSlaterN2_bound
```

- **`checks.symbol`**: All 61 registered declarations across 19 modules match the companion manuscript: 7 `Sub120` theorems establish the polarized Slater exchange bound `C_pol ≤ 2789639/2500000 = 1.1158556`, closed-shell unpolarized bound `1107069/1250000 = 0.8856552`, enhancement factor `F_x ≤ 2997917/2500000 = 1.1991668 < 6/5 = 1.20`, and strict margins below the prior signed bound (`5698489/5000000`) and classical negative-correlation barrier `(3/2)(π/6)^{1/3}`; 54 `N2Bridge` theorems connect spherical measure (`4π`), polar transport, radial volume, zonal/dipole projections, Newton shell identity (`4π / max r s`), shell `L²`/dipole bounds, Bloch-vector shell bounds, the exact `N = 2` radial monopole-plus-spin split (`n2_radial_exchange_monopole_split`), `OneElectronRadialCoulombBound C ↔ OneElectronNewtonBound C`, and the conditional radial transfer with `1/1000` nonradial deficit (`radialSlaterN2_deficit`, `radialSlaterN2_bound`).
- **`checks.premises`**: `SlaterOrbitals N` supplies finite orthonormal measurable square-integrable complex orbitals in `ℝ³`; `Sub120` envelope checks run via `decide +kernel` on explicit rational tables; `N2` theorems additionally consume radial total density `density φ x = ρRad ‖x‖`, `FiniteCoulomb (density φ)`, `Integrable (ρ^{4/3})`, `27/25 ≤ C`, and `OneElectronRadialCoulombBound C`; intermediate dipole covariance lemmas require zero spherical mean and strict radius ratio `t < 1`. Non-vacuous across all `N` (including `N = 0, 1` and the uniform-ball hedgehog example). Dropping `FiniteCoulomb` allows infinite exchange energy; dropping radial symmetry breaks the monopole split; dropping `C ≥ 27/25` leaves the proved shell-dipole regime.
- **`checks.strength`**: Exact match to the kernel-checked `1.1158556` / `0.8856552` / `1.1991668 < 1.20` constants. Energy inequalities are stated in `ℝ≥0∞` with `≤` (strictness sits in `2997917/2500000 < 6/5`, giving strict `F_x < 1.20` whenever `0 < ∫ ρ^{4/3} < ∞`; at `N = 0` both sides are `0`, and for infinite density integral the RHS is `⊤`). In `radialSlaterN2_deficit`, strict improvement over `C` holds only when the nonradial deficit `J > 0`.
- **`boundaries`**: Does not prove the full Perdew–Sun optimal-constant conjecture (`C_pol = C_1`) or supply `OneElectronRadialCoulombBound C` at the conjectured optimum; the manuscript's sharper non-kernel-checked constant (`1.1094715`) and sharper paper-level deficit (`0.01260856` vs Lean's `1/1000`) are outside the registered Lean declarations; the `N = 2` transfer applies strictly to radially symmetric total densities with `C ≥ 27/25`.
- **`evidence`**: Primary references: Companion paper `Conjectures/PerdewSunFx/paper/main.tex` (`eq:exdef`, `eq:fxdef`, `eq:ltonefive`, `eq:n2monopole`, `eq:n2transfer`, `sec:tier3`; Zenodo DOI `10.5281/zenodo.25106406`). The `standard_only` axiom profile is certified by repository CI on `audited_commit` (`9708f5725fdf3bb79ce22c5a1eb7e00e973fd4da`); the blind semantic review sessions themselves were strictly read-only source inspections without rebuilding. Reproducible axiom-audit command(s):

```bash
scripts/verify_axioms.sh --profile standard_only Conjectures.PerdewSunFx.Sub120.Sub120MainBound \
  PerdewSunFx.Sub120.slater_exchange_bound_polarized_11159 PerdewSunFx.Sub120.slater_exchange_bound_unpolarized_08857 PerdewSunFx.Sub120.slater_exchange_enhancement_factor_11992 \
  PerdewSunFx.Sub120.sub120_enhancement_factor_lt_six_fifths PerdewSunFx.Sub120.slater_exchange_enhancement_factor_lt_120 PerdewSunFx.Sub120.sub120_bound_lt_prev_signed_bound \
  PerdewSunFx.Sub120.sub120_bound_lt_classical_neg_corr_barrier
scripts/verify_axioms.sh --profile standard_only Conjectures.PerdewSunFx.N2Bridge.SphereMeasure PerdewSunFx.N2.sphereArea_real_univ PerdewSunFx.N2.polar_preserves PerdewSunFx.N2.integral_spherical_coordinates PerdewSunFx.N2.integral_ball_hasDerivAt_sphere
scripts/verify_axioms.sh --profile standard_only Conjectures.PerdewSunFx.N2Bridge.PolarTransport PerdewSunFx.N2.measurePreserving_sphereRadius PerdewSunFx.N2.measurePreserving_radius
scripts/verify_axioms.sh --profile standard_only Conjectures.PerdewSunFx.N2Bridge.RadialVolume \
  PerdewSunFx.N2.radialVolume_ae_pos PerdewSunFx.N2.integral_radialVolume PerdewSunFx.N2.integral_norm_eq_radialVolume \
  PerdewSunFx.N2.integrable_norm_iff_radialVolume PerdewSunFx.N2.integral_sphereProbability PerdewSunFx.N2.integral_radialVolume_sphereProbability
scripts/verify_axioms.sh --profile standard_only Conjectures.PerdewSunFx.N2Bridge.SphereProjection PerdewSunFx.N2.sphereArea_integral_inner PerdewSunFx.N2.sphereArea_map_inner
scripts/verify_axioms.sh --profile standard_only Conjectures.PerdewSunFx.N2Bridge.DipoleProjection \
  PerdewSunFx.N2.sphereProbability_integral_zonal PerdewSunFx.N2.sphereLinear_mean PerdewSunFx.N2.sphereLinear_second_moment \
  PerdewSunFx.N2.shellLinear_memLp_top PerdewSunFx.N2.dipoleProjection_orthogonal
scripts/verify_axioms.sh --profile standard_only Conjectures.PerdewSunFx.N2Bridge.AngularMoments PerdewSunFx.N2.sphere_zonal_linear_moment
scripts/verify_axioms.sh --profile standard_only Conjectures.PerdewSunFx.N2Bridge.PairCoordinates PerdewSunFx.N2.measurePreserving_shellPairPoint PerdewSunFx.N2.integral_shellPairPoint
scripts/verify_axioms.sh --profile standard_only Conjectures.PerdewSunFx.N2Bridge.NewtonShell PerdewSunFx.N2.sphere_shell_distance PerdewSunFx.N2.sphereArea_newton_shell PerdewSunFx.N2.sphereArea_dipole_shell
scripts/verify_axioms.sh --profile standard_only Conjectures.PerdewSunFx.N2Bridge.RadialCoulomb PerdewSunFx.N2.sphereProbability_newton_shell PerdewSunFx.N2.lintegral_radial_coulomb PerdewSunFx.N2.coulombSelf_radial_eq_newtonSelf PerdewSunFx.N2.finiteCoulomb_radial_iff
scripts/verify_axioms.sh --profile standard_only Conjectures.PerdewSunFx.N2Bridge.ShellForm PerdewSunFx.N2.shellForm_integrable PerdewSunFx.N2.shellForm_symmetric PerdewSunFx.N2.shellForm_schur_add
scripts/verify_axioms.sh --profile standard_only Conjectures.PerdewSunFx.N2Bridge.ShellL2 PerdewSunFx.N2.unitShellKernel_L2_bound PerdewSunFx.N2.sphereArea_coulomb_L2_dipole
scripts/verify_axioms.sh --profile standard_only Conjectures.PerdewSunFx.N2Bridge.DipoleOperator PerdewSunFx.N2.unitShellKernel_continuous PerdewSunFx.N2.shellForm_mean_zero_dipole_add PerdewSunFx.N2.shellForm_mean_zero_dipole PerdewSunFx.N2.shellForm_covariance_dipole
scripts/verify_axioms.sh --profile standard_only Conjectures.PerdewSunFx.N2Bridge.AffineResidual PerdewSunFx.N2.shell_affine_residual_bound
scripts/verify_axioms.sh --profile standard_only Conjectures.PerdewSunFx.N2Bridge.VectorShell PerdewSunFx.N2.shellSpinIntegral_le_monopole_dipole
scripts/verify_axioms.sh --profile standard_only Conjectures.PerdewSunFx.N2Bridge.LogRadius PerdewSunFx.N2.radialDipoleTerm_aestronglyMeasurable PerdewSunFx.N2.radialDipoleTerm_ae_nonneg PerdewSunFx.N2.radial_dipole_mass_two
scripts/verify_axioms.sh --profile standard_only Conjectures.PerdewSunFx.N2Bridge.SlaterShellData \
  PerdewSunFx.N2.norm_blochPoint_le_one PerdewSunFx.N2.blochPoint_aestronglyMeasurable PerdewSunFx.N2.norm_shellMeanBloch_le_one \
  PerdewSunFx.N2.shellMeanBloch_aestronglyMeasurable PerdewSunFx.N2.radialNonradialDeficit_nonneg PerdewSunFx.N2.radial_spin_balance
scripts/verify_axioms.sh --profile standard_only Conjectures.PerdewSunFx.N2Bridge.SlaterShellEnergy PerdewSunFx.N2.spin_radial_bound
scripts/verify_axioms.sh --profile standard_only Conjectures.PerdewSunFx.N2Bridge.RadialSlaterN2 PerdewSunFx.N2.oneElectronRadialCoulombBound_iff_newton PerdewSunFx.N2.n2_radial_exchange_monopole_split PerdewSunFx.N2.radialSlaterN2_deficit PerdewSunFx.N2.radialSlaterN2_bound
```

### SA-M4-W1-NernstEquation-v1

```yaml
record_id: SA-M4-W1-NernstEquation-v1
audit_kind: catalog_entry
entry_id: M4-W1-NernstEquation
module: ChemPaperLib/Electrochemistry/NernstEquation.lean
watched_files:
  - ChemPaperLib/Electrochemistry/NernstEquation.lean
  - ChemPaperLib/Foundations/Premises.lean
  - ChemPaperLib/Electrochemistry/ElectrochemicalPotential.lean
  - ChemPaperLib/Thermodynamics/OpenThermodynamics.lean
audited_commit: 9708f5725fdf3bb79ce22c5a1eb7e00e973fd4da
scope: full_registered_decls
derived_status: current
auditors:
  claude_opus_5_5: verified_with_caveats
  gpt_6_2_astra: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 23
audited_declarations:
  - ChemPaperLib.Electrochemistry.NernstEquation.nernst_eq_standard_add_log_inv
  - ChemPaperLib.Electrochemistry.NernstEquation.nernst_at_unit_quotient
  - ChemPaperLib.Electrochemistry.NernstEquation.nernst_strictAntiOn
  - ChemPaperLib.Electrochemistry.NernstEquation.nernst_hasDerivAt_log
  - ChemPaperLib.Electrochemistry.NernstEquation.nernst_slope_pos
  - ChemPaperLib.Electrochemistry.NernstEquation.equilibrium_constant_from_E0
  - ChemPaperLib.Electrochemistry.NernstEquation.nernst_eq_zero_iff
  - ChemPaperLib.Electrochemistry.NernstEquation.nernst_conc_cell
  - ChemPaperLib.Electrochemistry.NernstEquation.nernst_temperature_slope
  - ChemPaperLib.Electrochemistry.NernstEquation.nernst_eq_gibbs
  - ChemPaperLib.Electrochemistry.NernstEquation.nernst_temperatureCoefficient_of_gibbs
  - ChemPaperLib.Electrochemistry.NernstEquation.nernst_pressureCoefficient_of_gibbs
  - ChemPaperLib.Electrochemistry.NernstEquation.nernst_strictMono_in_E0
  - ChemPaperLib.Electrochemistry.NernstEquation.nernst_additive_in_log
  - ChemPaperLib.Electrochemistry.NernstEquation.nernst_le_standard_of_quotient_ge_one
  - ChemPaperLib.Electrochemistry.NernstEquation.cellEMF_of_electrochem_balance
  - ChemPaperLib.Electrochemistry.NernstEquation.nernst_of_ideal_electrochem_balance
  - ChemPaperLib.Electrochemistry.NernstEquation.nernst_gauge_invariant
  - ChemPaperLib.Electrochemistry.NernstEquation.nernst_of_openThermodynamics_zeroCurrent
  - ChemPaperLib.Electrochemistry.NernstEquation.equilibriumConstant_of_zeroPotential
  - ChemPaperLib.Electrochemistry.NernstEquation.gibbsHelmholtz_enthalpy_of_cellPotential
  - ChemPaperLib.Electrochemistry.NernstEquation.firstPrinciples_nernst_witness
  - ChemPaperLib.Electrochemistry.NernstEquation.modelAssumptions_nonempty
```

- **`checks.symbol`**: Faithful formalization of the Nernst equation `E = E⁰ - (RT/(nF)) ln Q` and reversible-cell thermodynamics: reciprocal/unit/concentration-cell/monotonicity/additivity forms (`nernst_eq_standard_add_log_inv`, `nernst_at_unit_quotient`, `nernst_strictAntiOn`, `nernst_hasDerivAt_log`, `nernst_slope_pos`, `nernst_conc_cell`, `nernst_strictMono_in_E0`, `nernst_additive_in_log`, `nernst_le_standard_of_quotient_ge_one`), equilibrium constant and zero-potential conditions (`equilibrium_constant_from_E0`, `nernst_eq_zero_iff`, `equilibriumConstant_of_zeroPotential`), Gibbs/temperature/pressure/Gibbs–Helmholtz coefficients (`nernst_temperature_slope`, `nernst_eq_gibbs`, `nernst_temperatureCoefficient_of_gibbs`, `nernst_pressureCoefficient_of_gibbs`, `gibbsHelmholtz_enthalpy_of_cellPotential`), electrochemical-potential balance, gauge invariance, and open-thermodynamics zero-current equivalence (`cellEMF_of_electrochem_balance`, `nernst_of_ideal_electrochem_balance`, `nernst_gauge_invariant`, `nernst_of_openThermodynamics_zeroCurrent`), plus witnesses.
- **`checks.premises`**: Consumes `0 < R, T, n, F, Q`, `nF ≠ 0`, `0 < a_i`, and `LocalDetailedBalance` with `x ∈ K.domain`, `0 < N.nuElectron ()`, and ideal/dimensionless potential identifications (`hmuX`, `hmuE`). Witnesses: `modelAssumptions_nonempty` (`E⁰ = R = T = n = F = 1, Q = 2`) and `firstPrinciples_nernst_witness` (2-species, `n = 2`, `E = E_eq = 1/2`, `σ = 0`). Counterexamples: `n = 0` flattens `nernst` to `E⁰` (breaking `nernst_strictAntiOn` and `nernst_slope_pos`) and allows arbitrary electrode potential difference when `ΔG = 0`; dropping `LocalDetailedBalance` allows `forward = reverse = 1` at arbitrary `E`.
- **`checks.strength`**: Exact algebraic Nernst law for all `Q > 0` with dimensionless shift `nF(E - E⁰)/(RT) = -ln Q`; `E = 0` occurs at `Q = K`, whereas zero current occurs at `E = E_eq(Q)` (possibly nonzero), and flux sign follows `E ⋚ E_eq` for a locally detailed-balanced channel. Outside reversible ideal equilibrium, `nernst_eq_gibbs` survives algebraically but no longer predicts measured terminal voltage.
- **`boundaries`**: Ideal unit-activity solutions (no Debye–Hückel activity coefficients, ohmic drop, liquid-junction potentials, or electrode kinetics); natural logarithm (`ln`, not `log₁₀`); integer stoichiometry (`ν : ι → ℤ`); single-reaction open-system theorem with no material chemostat (`Empty`). **Naming and docstring caveats**: `nernst_hasDerivAt_log` differentiates with respect to `Q` (not `ln Q`); `nernst_temperature_slope` is the partial derivative at fixed `E⁰, Q` (distinct from fixed-`p` Gibbs coefficient `ΔS/(nF)`); `equilibrium_constant_from_E0` and `nernst_eq_gibbs` carry no positivity hypotheses and remain literally true at degenerate inputs via Lean totalization (`Real.log |x|` and `x/0 = 0`), so the module docstring overstates logical failure at `Q ≤ 0` (physical meaning and differentiability at `Q = 0` fail, whereas `nernst_eq_standard_add_log_inv` persists totalized); public `modelAssumptions_bridge` exists in source outside the 23 registered declarations.
- **`evidence`**: Primary references: Nernst, *Z. Phys. Chem.* 4 (1889) 129–181; IUPAC Gold Book 09068 & 09064; NBS *J. Res.* 76A (1972) 185; Bard & Faulkner, 2e (2001), ch. 1–2; Atkins & de Paula, 11e, ch. 6; BIPM *SI Brochure*, 9e (2019). The `standard_only` axiom profile is certified by repository CI on `audited_commit` (`9708f5725fdf3bb79ce22c5a1eb7e00e973fd4da`); the blind semantic review sessions themselves were strictly read-only source inspections without rebuilding. Reproducible axiom-audit command(s):

```bash
scripts/verify_axioms.sh --profile standard_only ChemPaperLib.Electrochemistry.NernstEquation \
  ChemPaperLib.Electrochemistry.NernstEquation.nernst_eq_standard_add_log_inv ChemPaperLib.Electrochemistry.NernstEquation.nernst_at_unit_quotient ChemPaperLib.Electrochemistry.NernstEquation.nernst_strictAntiOn \
  ChemPaperLib.Electrochemistry.NernstEquation.nernst_hasDerivAt_log ChemPaperLib.Electrochemistry.NernstEquation.nernst_slope_pos ChemPaperLib.Electrochemistry.NernstEquation.equilibrium_constant_from_E0 \
  ChemPaperLib.Electrochemistry.NernstEquation.nernst_eq_zero_iff ChemPaperLib.Electrochemistry.NernstEquation.nernst_conc_cell ChemPaperLib.Electrochemistry.NernstEquation.nernst_temperature_slope \
  ChemPaperLib.Electrochemistry.NernstEquation.nernst_eq_gibbs ChemPaperLib.Electrochemistry.NernstEquation.nernst_temperatureCoefficient_of_gibbs ChemPaperLib.Electrochemistry.NernstEquation.nernst_pressureCoefficient_of_gibbs \
  ChemPaperLib.Electrochemistry.NernstEquation.nernst_strictMono_in_E0 ChemPaperLib.Electrochemistry.NernstEquation.nernst_additive_in_log ChemPaperLib.Electrochemistry.NernstEquation.nernst_le_standard_of_quotient_ge_one \
  ChemPaperLib.Electrochemistry.NernstEquation.cellEMF_of_electrochem_balance ChemPaperLib.Electrochemistry.NernstEquation.nernst_of_ideal_electrochem_balance ChemPaperLib.Electrochemistry.NernstEquation.nernst_gauge_invariant \
  ChemPaperLib.Electrochemistry.NernstEquation.nernst_of_openThermodynamics_zeroCurrent ChemPaperLib.Electrochemistry.NernstEquation.equilibriumConstant_of_zeroPotential ChemPaperLib.Electrochemistry.NernstEquation.gibbsHelmholtz_enthalpy_of_cellPotential \
  ChemPaperLib.Electrochemistry.NernstEquation.firstPrinciples_nernst_witness ChemPaperLib.Electrochemistry.NernstEquation.modelAssumptions_nonempty
```

### SA-M5-W25-ThermalDesorption-v1

```yaml
record_id: SA-M5-W25-ThermalDesorption-v1
audit_kind: catalog_entry
entry_id: M5-W25-ThermalDesorption
module: ChemPaperLib/SurfaceAndCatalysis/ThermalDesorption.lean
watched_files:
  - ChemPaperLib/SurfaceAndCatalysis/ThermalDesorption.lean
  - ChemPaperLib/SurfaceAndCatalysis/ArrheniusLaw.lean
  - ChemPaperLib/Kinetics/ArrheniusLaw.lean
  - ChemPaperLib/Dynamics/Flow.lean
audited_commit: 9708f5725fdf3bb79ce22c5a1eb7e00e973fd4da
scope: full_registered_decls
derived_status: current
auditors:
  claude_opus_5_5: verified_with_caveats
  gpt_6_2_astra: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 40
audited_declarations:
  - ChemPaperLib.SurfaceAndCatalysis.ThermalDesorption.arrhenius_continuousOn_Ioi
  - ChemPaperLib.SurfaceAndCatalysis.ThermalDesorption.desorptionIntegral_hasDerivAt
  - ChemPaperLib.SurfaceAndCatalysis.ThermalDesorption.coverage_eq_redhead_form
  - ChemPaperLib.SurfaceAndCatalysis.ThermalDesorption.coverage_pos
  - ChemPaperLib.SurfaceAndCatalysis.ThermalDesorption.coverage_linear_in_initial
  - ChemPaperLib.SurfaceAndCatalysis.ThermalDesorption.coverage_initial
  - ChemPaperLib.SurfaceAndCatalysis.ThermalDesorption.coverage_hasDerivAt
  - ChemPaperLib.SurfaceAndCatalysis.ThermalDesorption.coverage_strictAntiOn
  - ChemPaperLib.SurfaceAndCatalysis.ThermalDesorption.tpd_ode
  - ChemPaperLib.SurfaceAndCatalysis.ThermalDesorption.tpdTraj_hasDerivAt
  - ChemPaperLib.SurfaceAndCatalysis.ThermalDesorption.tpd_isGlobalForwardSolution
  - ChemPaperLib.SurfaceAndCatalysis.ThermalDesorption.desorptionRate_pos
  - ChemPaperLib.SurfaceAndCatalysis.ThermalDesorption.desorptionRate_proportional
  - ChemPaperLib.SurfaceAndCatalysis.ThermalDesorption.desorptionRate_hasDerivAt
  - ChemPaperLib.SurfaceAndCatalysis.ThermalDesorption.isPeak_iff_slope_zero
  - ChemPaperLib.SurfaceAndCatalysis.ThermalDesorption.peak_condition
  - ChemPaperLib.SurfaceAndCatalysis.ThermalDesorption.peak_condition_independent_of_initialCoverage
  - ChemPaperLib.SurfaceAndCatalysis.ThermalDesorption.peakSlopeFactor_strictAntiOn
  - ChemPaperLib.SurfaceAndCatalysis.ThermalDesorption.peakSlopeFactor_continuousOn
  - ChemPaperLib.SurfaceAndCatalysis.ThermalDesorption.peak_exists
  - ChemPaperLib.SurfaceAndCatalysis.ThermalDesorption.peak_exists_unique
  - ChemPaperLib.SurfaceAndCatalysis.ThermalDesorption.isPeak_iff_peakFn
  - ChemPaperLib.SurfaceAndCatalysis.ThermalDesorption.peakFn_strictAntiOn
  - ChemPaperLib.SurfaceAndCatalysis.ThermalDesorption.peakFn_strictMonoOn_energy
  - ChemPaperLib.SurfaceAndCatalysis.ThermalDesorption.peakTemp_strictMono_heatingRate
  - ChemPaperLib.SurfaceAndCatalysis.ThermalDesorption.peakTemp_strictMono_energy
  - ChemPaperLib.SurfaceAndCatalysis.ThermalDesorption.peakTemp_strictAnti_preExp
  - ChemPaperLib.SurfaceAndCatalysis.ThermalDesorption.desorptionRate_bellShaped
  - ChemPaperLib.SurfaceAndCatalysis.ThermalDesorption.peak_isStrictMax
  - ChemPaperLib.SurfaceAndCatalysis.ThermalDesorption.firstOrder_inflection_iff
  - ChemPaperLib.SurfaceAndCatalysis.ThermalDesorption.kissinger_line
  - ChemPaperLib.SurfaceAndCatalysis.ThermalDesorption.redhead_error_bound
  - ChemPaperLib.SurfaceAndCatalysis.ThermalDesorption.secondCoverage_initial
  - ChemPaperLib.SurfaceAndCatalysis.ThermalDesorption.secondOrder_tpd_ode
  - ChemPaperLib.SurfaceAndCatalysis.ThermalDesorption.secondOrder_peak_condition
  - ChemPaperLib.SurfaceAndCatalysis.ThermalDesorption.secondOrder_peak_strictAnti_initialCoverage
  - ChemPaperLib.SurfaceAndCatalysis.ThermalDesorption.secondOrder_peak_strictMax
  - ChemPaperLib.SurfaceAndCatalysis.ThermalDesorption.secondOrder_peak_exists_unique
  - ChemPaperLib.SurfaceAndCatalysis.ThermalDesorption.modelAssumptions_bridge
  - ChemPaperLib.SurfaceAndCatalysis.ThermalDesorption.modelAssumptions_nonempty
```

- **`checks.symbol`**: All 40 registered declarations (including `modelAssumptions_bridge`) accurately formalize first- and second-order Polanyi–Wigner thermal desorption: first-order coverage ODE/integral (`tpd_ode`, `tpd_isGlobalForwardSolution`, `coverage_eq_redhead_form`, `coverage_strictAntiOn`), Redhead peak condition `E/(RT_p²) = (ν/β) exp(-E/(RT_p))`, existence/uniqueness, independence of initial coverage, bell shape, strict global maximum, inflection equivalence, and parameter trends (`peakTemp_strictMono_heatingRate`, `peakTemp_strictMono_energy`, `peakTemp_strictAnti_preExp`), exact `kissinger_line` (`ln(β/T_p²) = ln(νR/E) - (E/R)(1/T_p)`), certified `≤ 2%` `redhead_error_bound` on `25 ≤ E/(RT_p) ≤ 40`, and second-order ODE, peak condition, inverse initial-coverage shift, and strict max/uniqueness.
- **`checks.premises`**: Consumes `0 < E, ν, β, R, T₀, θ₀` (`ModelAssumptions` records `θ₀ ∈ (0, 1]`, though only `0 < θ₀` enters the proofs) and `0 < deriv (secondRate ...) T₀` in `secondOrder_peak_exists_unique`. Witness: `modelAssumptions_nonempty` (`E = ν = β = R = T₀ = 1, θ₀ = 1/2`), which also satisfies the positive initial second-order slope `1 - e^{-1} > 0`. Counterexamples: `E = -1` makes `peakSlopeFactor < 0` everywhere (no peak); `ν = 0` or `c = 0` makes rate identically zero; `β = 0` degenerates the integral via totalized division; for second order with `E = ν = β = R = c = 1, T₀ = 2`, initial slope factor `1/4 - 2 e^{-1/2} < 0` precludes any interior stationary peak above `T₀`.
- **`checks.strength`**: Exact first-order peak equation and Kissinger line hold for all positive parameters. The Redhead 3.64 inversion carries a proved `≤ 2%` relative-error bound strictly on the dimensionless window `25 ≤ x = E/(RT_p) ≤ 40` (at `x = 1`, `E = R = T_p = β = 1, ν = e` yields a valid root with `364%` relative error, while exact `IsPeak` and `kissinger_line` still hold). The second-order interior-peak criterion is `2 c k(T₀) R T₀² / (β E) < 1`.
- **`boundaries`**: Uniform surface, no readsorption, no lateral interactions, no surface diffusion, constant `E, ν`, and constant positive linear ramp `T = T₀ + βt` (here `β` denotes heating rate, not inverse thermal energy). Backward continuation to `0 < T < T₀` can give first-order coverage `> 1`, and a positive peak root may lie below `T₀` (so a forward ramp starting above it attains its measured maximum at `T₀`); `θ₀ ≤ 1` is a physical-domain guard only; `tpd_ode`'s docstring indirectly attributes `arrhenius` to the re-export module `SurfaceAndCatalysis.ArrheniusLaw` rather than its defining module `Kinetics.ArrheniusLaw`.
- **`evidence`**: Primary references: Redhead, *Vacuum* 12 (1962) 203–211, eqs. (4)–(6); Kissinger, *Anal. Chem.* 29 (1957) 1702–1706; King, *Surf. Sci.* 47 (1975) 384–402; Atkins & de Paula, 11e, ch. 25. The `standard_only` axiom profile is certified by repository CI on `audited_commit` (`9708f5725fdf3bb79ce22c5a1eb7e00e973fd4da`); the blind semantic review sessions themselves were strictly read-only source inspections without rebuilding. Reproducible axiom-audit command(s):

```bash
scripts/verify_axioms.sh --profile standard_only ChemPaperLib.SurfaceAndCatalysis.ThermalDesorption \
  ChemPaperLib.SurfaceAndCatalysis.ThermalDesorption.arrhenius_continuousOn_Ioi ChemPaperLib.SurfaceAndCatalysis.ThermalDesorption.desorptionIntegral_hasDerivAt ChemPaperLib.SurfaceAndCatalysis.ThermalDesorption.coverage_eq_redhead_form \
  ChemPaperLib.SurfaceAndCatalysis.ThermalDesorption.coverage_pos ChemPaperLib.SurfaceAndCatalysis.ThermalDesorption.coverage_linear_in_initial ChemPaperLib.SurfaceAndCatalysis.ThermalDesorption.coverage_initial \
  ChemPaperLib.SurfaceAndCatalysis.ThermalDesorption.coverage_hasDerivAt ChemPaperLib.SurfaceAndCatalysis.ThermalDesorption.coverage_strictAntiOn ChemPaperLib.SurfaceAndCatalysis.ThermalDesorption.tpd_ode \
  ChemPaperLib.SurfaceAndCatalysis.ThermalDesorption.tpdTraj_hasDerivAt ChemPaperLib.SurfaceAndCatalysis.ThermalDesorption.tpd_isGlobalForwardSolution ChemPaperLib.SurfaceAndCatalysis.ThermalDesorption.desorptionRate_pos \
  ChemPaperLib.SurfaceAndCatalysis.ThermalDesorption.desorptionRate_proportional ChemPaperLib.SurfaceAndCatalysis.ThermalDesorption.desorptionRate_hasDerivAt ChemPaperLib.SurfaceAndCatalysis.ThermalDesorption.isPeak_iff_slope_zero \
  ChemPaperLib.SurfaceAndCatalysis.ThermalDesorption.peak_condition ChemPaperLib.SurfaceAndCatalysis.ThermalDesorption.peak_condition_independent_of_initialCoverage ChemPaperLib.SurfaceAndCatalysis.ThermalDesorption.peakSlopeFactor_strictAntiOn \
  ChemPaperLib.SurfaceAndCatalysis.ThermalDesorption.peakSlopeFactor_continuousOn ChemPaperLib.SurfaceAndCatalysis.ThermalDesorption.peak_exists ChemPaperLib.SurfaceAndCatalysis.ThermalDesorption.peak_exists_unique \
  ChemPaperLib.SurfaceAndCatalysis.ThermalDesorption.isPeak_iff_peakFn ChemPaperLib.SurfaceAndCatalysis.ThermalDesorption.peakFn_strictAntiOn ChemPaperLib.SurfaceAndCatalysis.ThermalDesorption.peakFn_strictMonoOn_energy \
  ChemPaperLib.SurfaceAndCatalysis.ThermalDesorption.peakTemp_strictMono_heatingRate ChemPaperLib.SurfaceAndCatalysis.ThermalDesorption.peakTemp_strictMono_energy ChemPaperLib.SurfaceAndCatalysis.ThermalDesorption.peakTemp_strictAnti_preExp \
  ChemPaperLib.SurfaceAndCatalysis.ThermalDesorption.desorptionRate_bellShaped ChemPaperLib.SurfaceAndCatalysis.ThermalDesorption.peak_isStrictMax ChemPaperLib.SurfaceAndCatalysis.ThermalDesorption.firstOrder_inflection_iff \
  ChemPaperLib.SurfaceAndCatalysis.ThermalDesorption.kissinger_line ChemPaperLib.SurfaceAndCatalysis.ThermalDesorption.redhead_error_bound ChemPaperLib.SurfaceAndCatalysis.ThermalDesorption.secondCoverage_initial \
  ChemPaperLib.SurfaceAndCatalysis.ThermalDesorption.secondOrder_tpd_ode ChemPaperLib.SurfaceAndCatalysis.ThermalDesorption.secondOrder_peak_condition ChemPaperLib.SurfaceAndCatalysis.ThermalDesorption.secondOrder_peak_strictAnti_initialCoverage \
  ChemPaperLib.SurfaceAndCatalysis.ThermalDesorption.secondOrder_peak_strictMax ChemPaperLib.SurfaceAndCatalysis.ThermalDesorption.secondOrder_peak_exists_unique ChemPaperLib.SurfaceAndCatalysis.ThermalDesorption.modelAssumptions_bridge \
  ChemPaperLib.SurfaceAndCatalysis.ThermalDesorption.modelAssumptions_nonempty
```

### SA-M2-GibbsPhaseRule-v1

```yaml
record_id: SA-M2-GibbsPhaseRule-v1
audit_kind: catalog_entry
entry_id: M2-GibbsPhaseRule
module: ChemPaperLib/Thermodynamics/GibbsPhaseRule.lean
watched_files:
  - ChemPaperLib/Thermodynamics/GibbsPhaseRule.lean
  - ChemPaperLib/Thermodynamics/GibbsDuhem.lean
  - ChemPaperLib/Foundations/Stoichiometry.lean
  - docs/domains.md
  - lake-manifest.json
  - lean-toolchain
audited_commit: 9708f5725fdf3bb79ce22c5a1eb7e00e973fd4da
scope: full_registered_decls
derived_status: current
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_2_astra: verified_faithful
verdict: verified_faithful
audited_declarations_count: 17
audited_declarations:
  - ChemPaperLib.Thermodynamics.GibbsPhaseRule.finrank_state
  - ChemPaperLib.Thermodynamics.GibbsPhaseRule.affinityResidual_apply
  - ChemPaperLib.Thermodynamics.GibbsPhaseRule.jointResidual_eq_zero_iff
  - ChemPaperLib.Thermodynamics.GibbsPhaseRule.gibbsDuhemPhaseDeriv_apply
  - ChemPaperLib.Thermodynamics.GibbsPhaseRule.finrank_affinitySpace
  - ChemPaperLib.Thermodynamics.GibbsPhaseRule.jointResidual_hasStrictFDerivAt
  - ChemPaperLib.Thermodynamics.GibbsPhaseRule.finrank_jointResidual_codomain
  - ChemPaperLib.Thermodynamics.GibbsPhaseRule.exists_local_coexistence_parametrization
  - ChemPaperLib.Thermodynamics.GibbsPhaseRule.gibbs_phase_rule_add
  - ChemPaperLib.Thermodynamics.GibbsPhaseRule.gibbs_phase_rule_components
  - ChemPaperLib.Thermodynamics.GibbsPhaseRule.gibbs_phase_rule_nonreactive
  - ChemPaperLib.Thermodynamics.GibbsPhaseRule.gibbs_phase_rule_triple_point
  - ChemPaperLib.Thermodynamics.GibbsPhaseRule.gibbs_phase_rule_add_int
  - ChemPaperLib.Thermodynamics.GibbsPhaseRule.gibbs_phase_rule_components_int
  - ChemPaperLib.Thermodynamics.GibbsPhaseRule.gibbs_phase_rule_nonreactive_int
  - ChemPaperLib.Thermodynamics.GibbsPhaseRule.gibbs_phase_rule_triple_point_int
  - ChemPaperLib.Thermodynamics.GibbsPhaseRule.gibbs_phase_rule_gibbsDuhem_int
```

- **`checks.symbol`**: Exact match to the reacting Gibbs phase rule `F = C - P + 2` (`C = |ι| - rank S`) and local coexistence manifold parametrization: dimension bookkeeping (`finrank_state`, `finrank_affinitySpace`, `finrank_jointResidual_codomain`), residual and Gibbs–Duhem maps (`affinityResidual_apply`, `jointResidual_eq_zero_iff`, `gibbsDuhemPhaseDeriv_apply`, `jointResidual_hasStrictFDerivAt`), local implicit-function parametrization (`exists_local_coexistence_parametrization`), additive/component/nonreactive/triple-point rules (`gibbs_phase_rule_add`, `gibbs_phase_rule_components`, `gibbs_phase_rule_nonreactive`, `gibbs_phase_rule_triple_point`), and the 5 integer-stoichiometry variants (`*_int`, `gibbs_phase_rule_gibbsDuhem_int`).
- **`checks.premises`**: Finite species `ι` and phases `Phase`, stoichiometric matrix `S`, surjectivity `hsurj` of `jointDeriv DΦ S` (regular coexistence point), plus `HasStrictFDerivAt Φ DΦ z₀` and `jointResidual Φ S z₀ = 0` for local parametrization. Satisfiable (e.g., non-reactive single-species single-phase system with temperature-coordinate residual; no `ModelAssumptions` structure). Counterexamples: dropping `hsurj` (e.g., identically zero phase residual with no reactions) gives kernel dimension `|ι| + 2`, refuting `F = C - P + 2` (critical points); dropping strict Fréchet differentiability breaks the implicit-function bijection.
- **`checks.strength`**: Derived from rank-nullity and the strict implicit-function theorem rather than postulated. Both untruncated additive (`F + P + rank S = |ι| + 2`) and natural-number subtraction (`F = (C + 2) - P`) forms are registered.
- **`boundaries`**: Regular local coexistence points only (excludes critical points, global phase existence, and global phase diagrams); `Phase` is an abstract finite index type; natural-number subtraction in `gibbs_phase_rule_components` truncates at `0` if `P > C + 2` (guarded by `hsurj` in valid systems; cite `gibbs_phase_rule_add` when avoiding `ℕ` subtraction); Gibbs–Duhem rows represent intensive increments at a fixed extensive phase state `x`.
- **`evidence`**: Primary references: IUPAC Gold Book, *phase rule* P04533 (`F = C - P + 2`). The `standard_only` axiom profile is certified by repository CI on `audited_commit` (`9708f5725fdf3bb79ce22c5a1eb7e00e973fd4da`); the blind semantic review sessions themselves were strictly read-only source inspections without rebuilding. Reproducible axiom-audit command(s):

```bash
scripts/verify_axioms.sh --profile standard_only ChemPaperLib.Thermodynamics.GibbsPhaseRule \
  ChemPaperLib.Thermodynamics.GibbsPhaseRule.finrank_state ChemPaperLib.Thermodynamics.GibbsPhaseRule.affinityResidual_apply ChemPaperLib.Thermodynamics.GibbsPhaseRule.jointResidual_eq_zero_iff \
  ChemPaperLib.Thermodynamics.GibbsPhaseRule.gibbsDuhemPhaseDeriv_apply ChemPaperLib.Thermodynamics.GibbsPhaseRule.finrank_affinitySpace ChemPaperLib.Thermodynamics.GibbsPhaseRule.jointResidual_hasStrictFDerivAt \
  ChemPaperLib.Thermodynamics.GibbsPhaseRule.finrank_jointResidual_codomain ChemPaperLib.Thermodynamics.GibbsPhaseRule.exists_local_coexistence_parametrization ChemPaperLib.Thermodynamics.GibbsPhaseRule.gibbs_phase_rule_add \
  ChemPaperLib.Thermodynamics.GibbsPhaseRule.gibbs_phase_rule_components ChemPaperLib.Thermodynamics.GibbsPhaseRule.gibbs_phase_rule_nonreactive ChemPaperLib.Thermodynamics.GibbsPhaseRule.gibbs_phase_rule_triple_point \
  ChemPaperLib.Thermodynamics.GibbsPhaseRule.gibbs_phase_rule_add_int ChemPaperLib.Thermodynamics.GibbsPhaseRule.gibbs_phase_rule_components_int ChemPaperLib.Thermodynamics.GibbsPhaseRule.gibbs_phase_rule_nonreactive_int \
  ChemPaperLib.Thermodynamics.GibbsPhaseRule.gibbs_phase_rule_triple_point_int ChemPaperLib.Thermodynamics.GibbsPhaseRule.gibbs_phase_rule_gibbsDuhem_int
```

### SA-M4-W2-HammettEquation-v1

```yaml
record_id: SA-M4-W2-HammettEquation-v1
audit_kind: catalog_entry
entry_id: M4-W2-HammettEquation
module: ChemPaperLib/OrganicAndInorganic/HammettEquation.lean
watched_files:
  - ChemPaperLib/OrganicAndInorganic/HammettEquation.lean
  - ChemPaperLib/Foundations/Premises.lean
  - docs/domains.md
  - lake-manifest.json
  - lean-toolchain
audited_commit: 9708f5725fdf3bb79ce22c5a1eb7e00e973fd4da
scope: full_registered_decls
derived_status: current
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_2_astra: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 16
audited_declarations:
  - ChemPaperLib.OrganicAndInorganic.HammettEquation.log10_exp
  - ChemPaperLib.OrganicAndInorganic.HammettEquation.rateRatio_pos
  - ChemPaperLib.OrganicAndInorganic.HammettEquation.rateRatio_zero
  - ChemPaperLib.OrganicAndInorganic.HammettEquation.hammett_relation
  - ChemPaperLib.OrganicAndInorganic.HammettEquation.hammett_relation_of_rates
  - ChemPaperLib.OrganicAndInorganic.HammettEquation.hammett_iff_freeEnergy
  - ChemPaperLib.OrganicAndInorganic.HammettEquation.barrier_lowered_iff
  - ChemPaperLib.OrganicAndInorganic.HammettEquation.sigmaFromRatio_mul
  - ChemPaperLib.OrganicAndInorganic.HammettEquation.sigmaFromRatio_one
  - ChemPaperLib.OrganicAndInorganic.HammettEquation.sigmaFromRatio_pos_iff
  - ChemPaperLib.OrganicAndInorganic.HammettEquation.sigmaFromRatio_swap
  - ChemPaperLib.OrganicAndInorganic.HammettEquation.sigmaFromRatio_neg_iff
  - ChemPaperLib.OrganicAndInorganic.HammettEquation.rateRatio_strictMono
  - ChemPaperLib.OrganicAndInorganic.HammettEquation.rateRatio_strictAnti
  - ChemPaperLib.OrganicAndInorganic.HammettEquation.rateRatio_add
  - ChemPaperLib.OrganicAndInorganic.HammettEquation.modelAssumptions_nonempty
```

- **`checks.symbol`**: Exact match to the Hammett linear free-energy relation `log₁₀(k_X/k_H) = ρ σ`: base-10 exponential identities (`log10_exp`, `rateRatio_pos`, `rateRatio_zero`, `hammett_relation`, `hammett_relation_of_rates`), free-energy equivalence `ΔΔG‡ = -(ln 10) R T ρ σ` and barrier-lowering criterion (`hammett_iff_freeEnergy`, `barrier_lowered_iff`), reference-equilibrium substituent constant `σ` algebra (`sigmaFromRatio_mul/one/pos_iff/swap/neg_iff`), monotonicity and multiplicativity (`rateRatio_strictMono`, `rateRatio_strictAnti`, `rateRatio_add`), and `modelAssumptions_nonempty`.
- **`checks.premises`**: Rate theorems require `0 < k_X, k_H` and `hxr : k_X = k_H * rateRatio ρ σ`; free-energy and barrier-lowering equivalences require `0 < R, T`; `sigmaFromRatio` theorems require `0 < K_X, K_H`; `ModelAssumptions` extends `ThermalState` with `Kref > 0`. Witness: `modelAssumptions_nonempty` (`ρ = 1, σ = 0, R = T = Kref = 1`). Counterexamples: `ρ = σ = 1, k_X = k_H = 1` satisfies rate positivity without obeying the Hammett relation (showing `hxr` is load-bearing); dropping `0 < k_X, k_H` breaks `hammett_iff_freeEnergy`; dropping `0 < R, T` breaks `barrier_lowered_iff`.
- **`checks.strength`**: The exponential form `rateRatio ρ σ = exp(ln 10 · ρ σ)` is a disclosed constitutive model choice; the substantive theorems are the free-energy equivalence, barrier-lowering criterion, reference-equilibrium `σ` laws, and monotonicity in `σ`. Mathematical identities hold for all real `ρ, σ` with no numerical `|ρσ|` cutoff.
- **`boundaries`**: Single reaction series in one solvent at one temperature with conserved mechanism; `rateRatio_add` is model-internal exponential multiplicativity, not an empirical proof of multi-substituent additivity; `ρ` and `σ` are free real parameters (not derived from electronic structure); barrier interpretation of `deltaG` is a modeling identification; public `modelAssumptions_bridge` exists in source outside the 16 registered declarations.
- **`evidence`**: Primary references: Hammett, *J. Am. Chem. Soc.* 59 (1937) 96–103; IUPAC Gold Book H02732. The `standard_only` axiom profile is certified by repository CI on `audited_commit` (`9708f5725fdf3bb79ce22c5a1eb7e00e973fd4da`); the blind semantic review sessions themselves were strictly read-only source inspections without rebuilding. Reproducible axiom-audit command(s):

```bash
scripts/verify_axioms.sh --profile standard_only ChemPaperLib.OrganicAndInorganic.HammettEquation \
  ChemPaperLib.OrganicAndInorganic.HammettEquation.log10_exp ChemPaperLib.OrganicAndInorganic.HammettEquation.rateRatio_pos ChemPaperLib.OrganicAndInorganic.HammettEquation.rateRatio_zero \
  ChemPaperLib.OrganicAndInorganic.HammettEquation.hammett_relation ChemPaperLib.OrganicAndInorganic.HammettEquation.hammett_relation_of_rates ChemPaperLib.OrganicAndInorganic.HammettEquation.hammett_iff_freeEnergy \
  ChemPaperLib.OrganicAndInorganic.HammettEquation.barrier_lowered_iff ChemPaperLib.OrganicAndInorganic.HammettEquation.sigmaFromRatio_mul ChemPaperLib.OrganicAndInorganic.HammettEquation.sigmaFromRatio_one \
  ChemPaperLib.OrganicAndInorganic.HammettEquation.sigmaFromRatio_pos_iff ChemPaperLib.OrganicAndInorganic.HammettEquation.sigmaFromRatio_swap ChemPaperLib.OrganicAndInorganic.HammettEquation.sigmaFromRatio_neg_iff \
  ChemPaperLib.OrganicAndInorganic.HammettEquation.rateRatio_strictMono ChemPaperLib.OrganicAndInorganic.HammettEquation.rateRatio_strictAnti ChemPaperLib.OrganicAndInorganic.HammettEquation.rateRatio_add \
  ChemPaperLib.OrganicAndInorganic.HammettEquation.modelAssumptions_nonempty
```

### SA-M3-Chromatography-v1

```yaml
record_id: SA-M3-Chromatography-v1
audit_kind: catalog_entry
entry_id: M3-Chromatography
module: ChemPaperLib/AnalyticalChemistry/Chromatography.lean
watched_files:
  - ChemPaperLib/AnalyticalChemistry/Chromatography.lean
  - docs/domains.md
  - lake-manifest.json
  - lean-toolchain
audited_commit: 9708f5725fdf3bb79ce22c5a1eb7e00e973fd4da
scope: full_registered_decls
derived_status: current
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_2_astra: verified_faithful
verdict: verified_faithful
audited_declarations_count: 19
audited_declarations:
  - ChemPaperLib.AnalyticalChemistry.Chromatography.vanDeemter_sub_hMin
  - ChemPaperLib.AnalyticalChemistry.Chromatography.hMin_le_vanDeemter
  - ChemPaperLib.AnalyticalChemistry.Chromatography.vanDeemter_ge_hMin
  - ChemPaperLib.AnalyticalChemistry.Chromatography.vanDeemter_eq_hMin_iff
  - ChemPaperLib.AnalyticalChemistry.Chromatography.hMin_pos
  - ChemPaperLib.AnalyticalChemistry.Chromatography.vanDeemter_pos
  - ChemPaperLib.AnalyticalChemistry.Chromatography.hasDerivAt_vanDeemter
  - ChemPaperLib.AnalyticalChemistry.Chromatography.deriv_vanDeemter_uOpt
  - ChemPaperLib.AnalyticalChemistry.Chromatography.hasDerivAt_vanDeemter_deriv
  - ChemPaperLib.AnalyticalChemistry.Chromatography.deriv2_vanDeemter_pos
  - ChemPaperLib.AnalyticalChemistry.Chromatography.strictConvexOn_vanDeemter
  - ChemPaperLib.AnalyticalChemistry.Chromatography.strictAntiOn_vanDeemter_left
  - ChemPaperLib.AnalyticalChemistry.Chromatography.strictMonoOn_vanDeemter_right
  - ChemPaperLib.AnalyticalChemistry.Chromatography.purnellResolution_strictMono_N
  - ChemPaperLib.AnalyticalChemistry.Chromatography.purnellResolution_strictMono_alpha
  - ChemPaperLib.AnalyticalChemistry.Chromatography.purnellResolution_strictMono_k
  - ChemPaperLib.AnalyticalChemistry.Chromatography.resolutionOfVelocity_le_opt
  - ChemPaperLib.AnalyticalChemistry.Chromatography.resolutionOfVelocity_eq_opt_iff
  - ChemPaperLib.AnalyticalChemistry.Chromatography.modelAssumptions_nonempty
```

- **`checks.symbol`**: Exact match to the van Deemter plate-height curve `H(u) = A + B/u + C u` (`u_opt = √(B/C)`, `H_min = A + 2√(BC)`) and Purnell resolution `R_s = (√N/4)((α - 1)/α)(k/(1 + k))` (`N = L/H`): completion-of-squares minimum and equality iff (`vanDeemter_sub_hMin`, `hMin_le_vanDeemter`, `vanDeemter_ge_hMin`, `vanDeemter_eq_hMin_iff`), positivity, derivatives, strict convexity, and branch monotonicity (`hMin_pos`, `vanDeemter_pos`, `hasDerivAt_vanDeemter`, `deriv_vanDeemter_uOpt`, `hasDerivAt_vanDeemter_deriv`, `deriv2_vanDeemter_pos`, `strictConvexOn_vanDeemter`, `strictAntiOn_vanDeemter_left`, `strictMonoOn_vanDeemter_right`), Purnell monotonicity in `N, α, k`, unique optimal resolution at `u_opt` (`resolutionOfVelocity_le_opt`, `resolutionOfVelocity_eq_opt_iff`), and `modelAssumptions_nonempty`.
- **`checks.premises`**: Minimum and unique attainment require `0 < B, C, u` (`A` arbitrary); positivity adds `0 ≤ A`; strict convexity needs only `0 < B, u`; velocity-resolution optimization consumes `ModelAssumptions L A B C α k` (`L, B, C, k > 0`, `A ≥ 0`, `α > 1`). Witness: `modelAssumptions_nonempty` (`(1, 1, 1, 1, 2, 1)`). Counterexamples: `C = 0, B > 0` eliminates the minimizer on `u > 0`; `B ≤ 0` breaks strict convexity; `α = 1` makes resolution identically zero; `k ≤ 0` breaks `k`-monotonicity.
- **`checks.strength`**: Dimensionless velocity ratio `u/u_opt` splits `H(u)` into strict decrease on `(0, u_opt]` and strict increase on `[u_opt, ∞)`, yielding a unique global resolution maximizer at `u_opt`. Derivative and strict-convexity theorems survive arbitrary real `A, C` whenever `B > 0`.
- **`boundaries`**: Velocity domain `u > 0`; constitutive van Deemter and Purnell formulas (constant coefficients, linear isotherms, Gaussian closely eluting peaks, `k` denoting retention factor of the later-eluting peak, no transport derivation or overloading cutoff); `vanDeemter_ge_hMin` is an alias of `hMin_le_vanDeemter` (19 registered names correspond to 18 distinct propositions).
- **`evidence`**: Primary references: van Deemter, Zuiderweg & Klinkenberg, *Chem. Eng. Sci.* 5 (1956) 271–289; Purnell, *J. Chem. Soc.* (1960) 1268. The `standard_only` axiom profile is certified by repository CI on `audited_commit` (`9708f5725fdf3bb79ce22c5a1eb7e00e973fd4da`); the blind semantic review sessions themselves were strictly read-only source inspections without rebuilding. Reproducible axiom-audit command(s):

```bash
scripts/verify_axioms.sh --profile standard_only ChemPaperLib.AnalyticalChemistry.Chromatography \
  ChemPaperLib.AnalyticalChemistry.Chromatography.vanDeemter_sub_hMin ChemPaperLib.AnalyticalChemistry.Chromatography.hMin_le_vanDeemter ChemPaperLib.AnalyticalChemistry.Chromatography.vanDeemter_ge_hMin \
  ChemPaperLib.AnalyticalChemistry.Chromatography.vanDeemter_eq_hMin_iff ChemPaperLib.AnalyticalChemistry.Chromatography.hMin_pos ChemPaperLib.AnalyticalChemistry.Chromatography.vanDeemter_pos \
  ChemPaperLib.AnalyticalChemistry.Chromatography.hasDerivAt_vanDeemter ChemPaperLib.AnalyticalChemistry.Chromatography.deriv_vanDeemter_uOpt ChemPaperLib.AnalyticalChemistry.Chromatography.hasDerivAt_vanDeemter_deriv \
  ChemPaperLib.AnalyticalChemistry.Chromatography.deriv2_vanDeemter_pos ChemPaperLib.AnalyticalChemistry.Chromatography.strictConvexOn_vanDeemter ChemPaperLib.AnalyticalChemistry.Chromatography.strictAntiOn_vanDeemter_left \
  ChemPaperLib.AnalyticalChemistry.Chromatography.strictMonoOn_vanDeemter_right ChemPaperLib.AnalyticalChemistry.Chromatography.purnellResolution_strictMono_N ChemPaperLib.AnalyticalChemistry.Chromatography.purnellResolution_strictMono_alpha \
  ChemPaperLib.AnalyticalChemistry.Chromatography.purnellResolution_strictMono_k ChemPaperLib.AnalyticalChemistry.Chromatography.resolutionOfVelocity_le_opt ChemPaperLib.AnalyticalChemistry.Chromatography.resolutionOfVelocity_eq_opt_iff \
  ChemPaperLib.AnalyticalChemistry.Chromatography.modelAssumptions_nonempty
```

### SA-M4-W5-HenryLaw-v1

```yaml
record_id: SA-M4-W5-HenryLaw-v1
audit_kind: catalog_entry
entry_id: M4-W5-HenryLaw
module: ChemPaperLib/ChemicalEngineering/HenryLaw.lean
watched_files:
  - ChemPaperLib/ChemicalEngineering/HenryLaw.lean
  - ChemPaperLib/Foundations/Premises.lean
  - ChemPaperLib/Thermodynamics/GibbsDuhem.lean
  - docs/domains.md
  - lake-manifest.json
  - lean-toolchain
audited_commit: 9708f5725fdf3bb79ce22c5a1eb7e00e973fd4da
scope: full_registered_decls
derived_status: current
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_2_astra: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 16
audited_declarations:
  - ChemPaperLib.ChemicalEngineering.HenryLaw.stationary_iff_equal_potentials
  - ChemPaperLib.ChemicalEngineering.HenryLaw.henryConstant_pos
  - ChemPaperLib.ChemicalEngineering.HenryLaw.log_henryConstant
  - ChemPaperLib.ChemicalEngineering.HenryLaw.equilibrium_log_activity_gap
  - ChemPaperLib.ChemicalEngineering.HenryLaw.pressure_eq_henry_mul_activity
  - ChemPaperLib.ChemicalEngineering.HenryLaw.dilute_pressure
  - ChemPaperLib.ChemicalEngineering.HenryLaw.henry_ratio_independent
  - ChemPaperLib.ChemicalEngineering.HenryLaw.dilute_pressure_increasing
  - ChemPaperLib.ChemicalEngineering.HenryLaw.infinite_dilution_limit
  - ChemPaperLib.ChemicalEngineering.HenryLaw.log_henryConstant_hasDerivAt
  - ChemPaperLib.ChemicalEngineering.HenryLaw.log_henryConstant_deriv_of_solution_enthalpy
  - ChemPaperLib.ChemicalEngineering.HenryLaw.distribution_eq_henry_ratio
  - ChemPaperLib.ChemicalEngineering.HenryLaw.distribution_independent
  - ChemPaperLib.ChemicalEngineering.HenryLaw.distribution_eq_exp_transfer
  - ChemPaperLib.ChemicalEngineering.HenryLaw.log_henryConstant_deriv_of_heat_released
  - ChemPaperLib.ChemicalEngineering.HenryLaw.modelAssumptions_nonempty
```

- **`checks.symbol`**: Exact match to pressure-convention Henry's law `p = H a` (`H = p_ref exp((μ°_liq - μ°_gas)/(RT))`) and phase distribution: variational chemical-potential stationarity (`stationary_iff_equal_potentials`), Henry constant properties (`henryConstant_pos`, `log_henryConstant`, `equilibrium_log_activity_gap`), activity and ideal-dilute laws (`pressure_eq_henry_mul_activity`, `dilute_pressure`, `henry_ratio_independent`, `dilute_pressure_increasing`, `infinite_dilution_limit`), temperature derivatives in both sign conventions (`log_henryConstant_hasDerivAt`, `log_henryConstant_deriv_of_solution_enthalpy` with `-ΔH_sol/(RT²)`, `log_henryConstant_deriv_of_heat_released` with `+q_rel/(RT²)`), two-liquid distribution (`distribution_eq_henry_ratio`, `distribution_independent`, `distribution_eq_exp_transfer`), and `modelAssumptions_nonempty`.
- **`checks.premises`**: Consumes `0 < R, T, p_ref, p, a` (or `x`) and `Equilibrium`; `infinite_dilution_limit` requires `γ → 1` along `0⁺` and eventual positivity/equilibrium; temperature laws require differentiability of `G(T), L(T)` at fixed `p_ref` and enthalpy identification; `ModelAssumptions` extends `ThermalState` with differentiability and local minimum of `U` plus ideal-gas/dilute activity identities. Witness: `modelAssumptions_nonempty` constructs an explicit quadratic-shifted `U` with a genuine local minimum at `R = T = p_ref = p = 1, x = 1/2`. Counterexamples: constant `γ = 2` yields `p/x = 2H ≠ H` (breaking `infinite_dilution_limit`); dropping local-minimum stationarity severs the variational route from `U`; dropping positivity of `p, a, x` breaks `exp(log u) = u`.
- **`checks.strength`**: Derives Henry's law from chemical-potential equality rather than postulating it, and explicitly separates opposite-sign temperature conventions (`solution_enthalpy` vs `heat_released`). Outside ideal-dilute solutions (`γ ≠ 1`), `pressure_eq_henry_mul_activity`, `infinite_dilution_limit`, `stationary_iff_equal_potentials`, and `log_henryConstant_hasDerivAt` survive.
- **`boundaries`**: Single non-reacting solute between one ideal gas and one ideal-dilute liquid (no electrolyte/salting-out or finite-concentration nonideality; no concentration/pressure cutoff encoded); distribution ratios require both liquids to share the same gas reference, pressure, and temperature; `p_ref` is arbitrary positive so `H` is reference-dependent; `stationary_iff_equal_potentials` is a derivative-coordinate equivalence only (full variational bridge from local minimum to `p = H x` lives in source's unregistered `modelAssumptions_bridge`).
- **`evidence`**: Primary references: Seader, Henley & Roper, *Separation Process Principles*, 3e, ch. 2; IUPAC Gold Book H02783. The `standard_only` axiom profile is certified by repository CI on `audited_commit` (`9708f5725fdf3bb79ce22c5a1eb7e00e973fd4da`); the blind semantic review sessions themselves were strictly read-only source inspections without rebuilding. Reproducible axiom-audit command(s):

```bash
scripts/verify_axioms.sh --profile standard_only ChemPaperLib.ChemicalEngineering.HenryLaw \
  ChemPaperLib.ChemicalEngineering.HenryLaw.stationary_iff_equal_potentials ChemPaperLib.ChemicalEngineering.HenryLaw.henryConstant_pos ChemPaperLib.ChemicalEngineering.HenryLaw.log_henryConstant \
  ChemPaperLib.ChemicalEngineering.HenryLaw.equilibrium_log_activity_gap ChemPaperLib.ChemicalEngineering.HenryLaw.pressure_eq_henry_mul_activity ChemPaperLib.ChemicalEngineering.HenryLaw.dilute_pressure \
  ChemPaperLib.ChemicalEngineering.HenryLaw.henry_ratio_independent ChemPaperLib.ChemicalEngineering.HenryLaw.dilute_pressure_increasing ChemPaperLib.ChemicalEngineering.HenryLaw.infinite_dilution_limit \
  ChemPaperLib.ChemicalEngineering.HenryLaw.log_henryConstant_hasDerivAt ChemPaperLib.ChemicalEngineering.HenryLaw.log_henryConstant_deriv_of_solution_enthalpy ChemPaperLib.ChemicalEngineering.HenryLaw.distribution_eq_henry_ratio \
  ChemPaperLib.ChemicalEngineering.HenryLaw.distribution_independent ChemPaperLib.ChemicalEngineering.HenryLaw.distribution_eq_exp_transfer ChemPaperLib.ChemicalEngineering.HenryLaw.log_henryConstant_deriv_of_heat_released \
  ChemPaperLib.ChemicalEngineering.HenryLaw.modelAssumptions_nonempty
```

## Appended v2 Re-Audit & Refresh Records (77c4469c)

The five independent dual-blind `v2` records below are anchored at `audited_commit: 77c4469cf3285981e6071408a87be529886de6ec` (diff baseline `9708f5725fdf3bb79ce22c5a1eb7e00e973fd4da`). Across all five entries, the Lean module sources and direct imported definition files are byte-identical between `9708f572` and `77c4469c`, all 84 registered declarations (83 theorems + 1 alias `vanDeemter_ge_hMin`) match `formalization.yaml` with zero `sorry`, `axiom`, `native_decide`, `unsafe`, `opaque`, or `implemented_by`, and the only catalog/domain wording change among the five entries is the PR #66 correction of `M4-W1-SpinHalf`'s title and bilingual domain summary rows.

> **`watched_files` policy note for `v2` records**: Global `docs/domains.md` (which triggered staleness on four `v1` records; `docs/zh-CN/domains.md` was not listed in `v1` `watched_files`) is intentionally excluded from `watched_files` on these `v2` records. Because `docs/domains.md` is a repository-wide summary table, unrelated edits to other entries caused false staleness without changing any audited Lean source or declaration. Declaration-set drift remains enforced by comparing `audited_declarations` against `formalization.yaml` (`verified_declarations`), while prose title, summary, and domain-table count accuracy are verified during PR review—noting explicitly as the remaining tradeoff that edits solely to an entry's prose title, summary, or domain-table count do not trigger either of the two `stale` rules.

### SA-M4-W1-SpinHalf-v2

```yaml
record_id: SA-M4-W1-SpinHalf-v2
audit_kind: catalog_entry
entry_id: M4-W1-SpinHalf
module: ChemPaperLib/QuantumChemistry/SpinHalf.lean
watched_files:
  - ChemPaperLib/QuantumChemistry/SpinHalf.lean
  - lake-manifest.json
  - lean-toolchain
audited_commit: 77c4469cf3285981e6071408a87be529886de6ec
scope: full_registered_decls
derived_status: current
supersedes: SA-M4-W1-SpinHalf-v1
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_2_astra: verified_faithful
verdict: verified_faithful
audited_declarations_count: 16
audited_declarations:
  - ChemPaperLib.QuantumChemistry.SpinHalf.pauli_isHermitian
  - ChemPaperLib.QuantumChemistry.SpinHalf.pauli_trace_zero
  - ChemPaperLib.QuantumChemistry.SpinHalf.pauli_sq
  - ChemPaperLib.QuantumChemistry.SpinHalf.pauli_anticommute
  - ChemPaperLib.QuantumChemistry.SpinHalf.pauli_cyclic_commutator
  - ChemPaperLib.QuantumChemistry.SpinHalf.spin_state_dimension
  - ChemPaperLib.QuantumChemistry.SpinHalf.sigma1_eigen_pair
  - ChemPaperLib.QuantumChemistry.SpinHalf.sigma2_eigen_pair
  - ChemPaperLib.QuantumChemistry.SpinHalf.sigma3_eigen_pair
  - ChemPaperLib.QuantumChemistry.SpinHalf.pauli_eigenvalue_sq
  - ChemPaperLib.QuantumChemistry.SpinHalf.spin_half_spectrum
  - ChemPaperLib.QuantumChemistry.SpinHalf.blochVector_dot_self
  - ChemPaperLib.QuantumChemistry.SpinHalf.bloch_sphere_surjective
  - ChemPaperLib.QuantumChemistry.SpinHalf.blochVector_third_eq_population_difference
  - ChemPaperLib.QuantumChemistry.SpinHalf.bloch_orthogonal_iff_antipodal
  - ChemPaperLib.QuantumChemistry.SpinHalf.modelAssumptions_nonempty
```

- **`checks.symbol`**: All 16 registered FQNs resolve uniquely in `ChemPaperLib.QuantumChemistry.SpinHalf` with zero `sorry`/`axiom`/`native_decide`, and the revised catalog title (`Pauli spin-half algebra, coordinate-axis spectra, and Bloch sphere surjection`) and bilingual `docs/domains.md` / `docs/zh-CN/domains.md` rows now match exactly what Lean proves. `pauli_isHermitian`, `pauli_trace_zero`, `pauli_sq`, `pauli_anticommute`, `pauli_cyclic_commutator` (structure constant `2i`), and `spin_state_dimension` establish the Pauli spin-half algebra; `spin_half_spectrum` (quantified over `k : Fin 3` for `spinOp k = ½ • pauli k`) together with `sigma1/2/3_eigen_pair` and `pauli_eigenvalue_sq` (`μ² = 1`) establish the coordinate-axis spectra with nonzero `±1/2` eigenvectors; `blochVector_dot_self`, `bloch_sphere_surjective` (constructing normalized preimages across `S²`, including both poles), `blochVector_third_eq_population_difference`, and `bloch_orthogonal_iff_antipodal` establish the Bloch-sphere surjection and geometry. Two public helper theorems outside the 16-item registration list exist in source: `overlap_normSq_eq_bloch` (the analytic core supporting `blochVector_dot_self` and `bloch_orthogonal_iff_antipodal`) and `modelAssumptions_bridge`.
- **`checks.premises`**: Pauli matrices are defined on `ℂ²` over `k : Fin 3` with `S_k = σ_k / 2` (`ℏ = 1`); Pauli algebra and coordinate-axis spectral theorems do not require normalization. Bloch-sphere theorems consume `IsPureState ψ := ∑ |ψ_i|² = 1` on raw normalized spinors (no global-phase equivalence class). `modelAssumptions_nonempty` inhabits `ModelAssumptions` with `ψ = (1, 0)`. Load-bearing hypotheses: `pauli_anticommute` requires `k ≠ l`; `bloch_sphere_surjective` requires `u₀² + u₁² + u₂² = 1` (at `u = 0` no pure-state preimage exists); `bloch_orthogonal_iff_antipodal` requires purity on both states (`(1, 0)` vs `(0, 2)` breaks the equivalence).
- **`checks.strength`**: Exact finite-dimensional algebraic and geometric identities with no numerical parameter window. Both `v1` wording mismatches are resolved at `77c4469c`: the catalog title and both domain tables now claim coordinate-axis spectra (`Fin 3`) and Bloch-sphere surjection (`bloch_sphere_surjective`), eliminating the `v1` `needs_revision` finding.
- **`boundaries`**: Pure normalized two-component spinors only (no mixed states `‖b‖ < 1`, decoherence, orbital, or relativistic degrees of freedom); `ℏ = 1`; quantification is over the three Cartesian coordinate axes `Fin 3` only (not arbitrary directions `n̂ · σ` for `n̂ ∈ S²`); no `U(1)` global-phase quotient is formalized—for example, `(1, 0)` and `(-1, 0)` both map to the north pole `(0, 0, 1)`—and no bijection is claimed; `overlap_normSq_eq_bloch` and `modelAssumptions_bridge` are public in source but unregistered.
- **`evidence`**: Primary references: Pauli (1927); Bloch (1946); Preskill, *Ph219 Lecture Notes*, ch. 2 §§2.2–2.3; Nielsen & Chuang. Lean source is byte-identical between `9708f572` and `77c4469c`; the `standard_only` axiom profile is certified by repository CI on `audited_commit` (`77c4469cf3285981e6071408a87be529886de6ec`), while the dual-blind `v2` reviews were strictly read-only inspections without rebuilding. Reproducible axiom-audit command(s):

```bash
scripts/verify_axioms.sh --profile standard_only ChemPaperLib.QuantumChemistry.SpinHalf \
  ChemPaperLib.QuantumChemistry.SpinHalf.pauli_isHermitian ChemPaperLib.QuantumChemistry.SpinHalf.pauli_trace_zero ChemPaperLib.QuantumChemistry.SpinHalf.pauli_sq \
  ChemPaperLib.QuantumChemistry.SpinHalf.pauli_anticommute ChemPaperLib.QuantumChemistry.SpinHalf.pauli_cyclic_commutator ChemPaperLib.QuantumChemistry.SpinHalf.spin_state_dimension \
  ChemPaperLib.QuantumChemistry.SpinHalf.sigma1_eigen_pair ChemPaperLib.QuantumChemistry.SpinHalf.sigma2_eigen_pair ChemPaperLib.QuantumChemistry.SpinHalf.sigma3_eigen_pair \
  ChemPaperLib.QuantumChemistry.SpinHalf.pauli_eigenvalue_sq ChemPaperLib.QuantumChemistry.SpinHalf.spin_half_spectrum ChemPaperLib.QuantumChemistry.SpinHalf.blochVector_dot_self \
  ChemPaperLib.QuantumChemistry.SpinHalf.bloch_sphere_surjective ChemPaperLib.QuantumChemistry.SpinHalf.blochVector_third_eq_population_difference ChemPaperLib.QuantumChemistry.SpinHalf.bloch_orthogonal_iff_antipodal \
  ChemPaperLib.QuantumChemistry.SpinHalf.modelAssumptions_nonempty
```

### SA-M2-GibbsPhaseRule-v2

```yaml
record_id: SA-M2-GibbsPhaseRule-v2
audit_kind: catalog_entry
entry_id: M2-GibbsPhaseRule
module: ChemPaperLib/Thermodynamics/GibbsPhaseRule.lean
watched_files:
  - ChemPaperLib/Thermodynamics/GibbsPhaseRule.lean
  - ChemPaperLib/Thermodynamics/GibbsDuhem.lean
  - ChemPaperLib/Foundations/Stoichiometry.lean
  - lake-manifest.json
  - lean-toolchain
audited_commit: 77c4469cf3285981e6071408a87be529886de6ec
scope: full_registered_decls
derived_status: current
supersedes: SA-M2-GibbsPhaseRule-v1
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_2_astra: verified_faithful
verdict: verified_faithful
audited_declarations_count: 17
audited_declarations:
  - ChemPaperLib.Thermodynamics.GibbsPhaseRule.finrank_state
  - ChemPaperLib.Thermodynamics.GibbsPhaseRule.affinityResidual_apply
  - ChemPaperLib.Thermodynamics.GibbsPhaseRule.jointResidual_eq_zero_iff
  - ChemPaperLib.Thermodynamics.GibbsPhaseRule.gibbsDuhemPhaseDeriv_apply
  - ChemPaperLib.Thermodynamics.GibbsPhaseRule.finrank_affinitySpace
  - ChemPaperLib.Thermodynamics.GibbsPhaseRule.jointResidual_hasStrictFDerivAt
  - ChemPaperLib.Thermodynamics.GibbsPhaseRule.finrank_jointResidual_codomain
  - ChemPaperLib.Thermodynamics.GibbsPhaseRule.exists_local_coexistence_parametrization
  - ChemPaperLib.Thermodynamics.GibbsPhaseRule.gibbs_phase_rule_add
  - ChemPaperLib.Thermodynamics.GibbsPhaseRule.gibbs_phase_rule_components
  - ChemPaperLib.Thermodynamics.GibbsPhaseRule.gibbs_phase_rule_nonreactive
  - ChemPaperLib.Thermodynamics.GibbsPhaseRule.gibbs_phase_rule_triple_point
  - ChemPaperLib.Thermodynamics.GibbsPhaseRule.gibbs_phase_rule_add_int
  - ChemPaperLib.Thermodynamics.GibbsPhaseRule.gibbs_phase_rule_components_int
  - ChemPaperLib.Thermodynamics.GibbsPhaseRule.gibbs_phase_rule_nonreactive_int
  - ChemPaperLib.Thermodynamics.GibbsPhaseRule.gibbs_phase_rule_triple_point_int
  - ChemPaperLib.Thermodynamics.GibbsPhaseRule.gibbs_phase_rule_gibbsDuhem_int
```

- **`checks.symbol`**: All 17 registered FQNs resolve uniquely in `ChemPaperLib.Thermodynamics.GibbsPhaseRule` (no public theorem exists outside the registration list) with zero `sorry`/`axiom`/`native_decide`. `finrank_state` gives `dim State ι = |ι| + 2` for `State ι = ℝ × ℝ × (ι → ℝ)`; `AffinitySpace S := range Sᵀ.mulVecLin` gives `finrank_affinitySpace = S.rank` (`r`), and `finrank_jointResidual_codomain = P + rank S`. Rank–nullity yields the untruncated reacting rule `F + P + r = N + 2` (`gibbs_phase_rule_add`), component form `F = (C + 2) - P` with `C = |ι| - rank S` (`gibbs_phase_rule_components`), nonreactive `F = N - P + 2` (`gibbs_phase_rule_nonreactive`), and triple-point `F = 0` for `C = 1, P = 3` (`gibbs_phase_rule_triple_point`). `exists_local_coexistence_parametrization` applies the strict implicit-function theorem (`BijOn` between an open neighborhood in the tangent kernel and the nearby coexistence zero set, with strict derivative equal to the kernel inclusion), supported by `jointResidual_hasStrictFDerivAt`, `jointResidual_eq_zero_iff`, `affinityResidual_apply`, and `gibbsDuhemPhaseDeriv_apply`, plus the 5 integer-stoichiometry `*_int` specializations via `castReal`.
- **`checks.premises`**: Finite `ι`, `Phase`, `R`; algebraic counting requires surjectivity `hsurj : Surjective (jointDeriv DΦ S)` (regularity of the joint derivative, load-bearing since a zero phase residual with no reactions yields kernel dimension `|ι| + 2` and fails at critical points); local parametrization additionally requires `HasStrictFDerivAt Φ DΦ z₀` and `jointResidual Φ S z₀ = 0`. Consumed imports match intent: `State` and `intensiveResidual` (`S dT - V dp + ∑ n_i dμ_i`) from `GibbsDuhem.lean`, and `StoichMatrix`/`castReal` from `Stoichiometry.lean`.
- **`checks.strength`**: Derived from rank–nullity and the strict implicit-function theorem (Mathlib `implicitToOpenPartialHomeomorph`), not postulated. Both untruncated additive and `ℕ`-subtraction component forms are registered, and all items in the catalog title and bilingual domain summaries correspond directly to registered theorems.
- **`boundaries`**: Local regular coexistence points only—no global phase existence, global phase diagram, global uniqueness, or singular/critical-point dimension analysis; triple-point invariance states `F = 0` without asserting existence of a substance's triple point; `Phase` and `R` are abstract finite index types and `S` an abstract matrix; `gibbs_phase_rule_components` uses `ℕ` subtraction (truncates at `0` if `P > C + 2`; cite `gibbs_phase_rule_add` to avoid truncation); Gibbs–Duhem rows encode intensive increments at a fixed extensive phase state `x`, not phase-specific equations of state.
- **`evidence`**: Primary references: IUPAC Gold Book, *phase rule* (P04533), `F = C - P + 2`; standard rank–nullity and implicit-function theorem. Module and direct imports (`GibbsDuhem.lean`, `Stoichiometry.lean`), catalog entry, and bilingual domain rows are unchanged between `9708f572` and `77c4469c`; `standard_only` axiom profile is certified by repository CI on `audited_commit` (`77c4469cf3285981e6071408a87be529886de6ec`), while the dual-blind `v2` reviews were strictly read-only inspections without rebuilding. Reproducible axiom-audit command(s):

```bash
scripts/verify_axioms.sh --profile standard_only ChemPaperLib.Thermodynamics.GibbsPhaseRule \
  ChemPaperLib.Thermodynamics.GibbsPhaseRule.finrank_state ChemPaperLib.Thermodynamics.GibbsPhaseRule.affinityResidual_apply ChemPaperLib.Thermodynamics.GibbsPhaseRule.jointResidual_eq_zero_iff \
  ChemPaperLib.Thermodynamics.GibbsPhaseRule.gibbsDuhemPhaseDeriv_apply ChemPaperLib.Thermodynamics.GibbsPhaseRule.finrank_affinitySpace ChemPaperLib.Thermodynamics.GibbsPhaseRule.jointResidual_hasStrictFDerivAt \
  ChemPaperLib.Thermodynamics.GibbsPhaseRule.finrank_jointResidual_codomain ChemPaperLib.Thermodynamics.GibbsPhaseRule.exists_local_coexistence_parametrization ChemPaperLib.Thermodynamics.GibbsPhaseRule.gibbs_phase_rule_add \
  ChemPaperLib.Thermodynamics.GibbsPhaseRule.gibbs_phase_rule_components ChemPaperLib.Thermodynamics.GibbsPhaseRule.gibbs_phase_rule_nonreactive ChemPaperLib.Thermodynamics.GibbsPhaseRule.gibbs_phase_rule_triple_point \
  ChemPaperLib.Thermodynamics.GibbsPhaseRule.gibbs_phase_rule_add_int ChemPaperLib.Thermodynamics.GibbsPhaseRule.gibbs_phase_rule_components_int ChemPaperLib.Thermodynamics.GibbsPhaseRule.gibbs_phase_rule_nonreactive_int \
  ChemPaperLib.Thermodynamics.GibbsPhaseRule.gibbs_phase_rule_triple_point_int ChemPaperLib.Thermodynamics.GibbsPhaseRule.gibbs_phase_rule_gibbsDuhem_int
```

### SA-M4-W2-HammettEquation-v2

```yaml
record_id: SA-M4-W2-HammettEquation-v2
audit_kind: catalog_entry
entry_id: M4-W2-HammettEquation
module: ChemPaperLib/OrganicAndInorganic/HammettEquation.lean
watched_files:
  - ChemPaperLib/OrganicAndInorganic/HammettEquation.lean
  - ChemPaperLib/Foundations/Premises.lean
  - lake-manifest.json
  - lean-toolchain
audited_commit: 77c4469cf3285981e6071408a87be529886de6ec
scope: full_registered_decls
derived_status: current
supersedes: SA-M4-W2-HammettEquation-v1
auditors:
  claude_opus_5_5: verified_with_caveats
  gpt_6_2_astra: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 16
audited_declarations:
  - ChemPaperLib.OrganicAndInorganic.HammettEquation.log10_exp
  - ChemPaperLib.OrganicAndInorganic.HammettEquation.rateRatio_pos
  - ChemPaperLib.OrganicAndInorganic.HammettEquation.rateRatio_zero
  - ChemPaperLib.OrganicAndInorganic.HammettEquation.hammett_relation
  - ChemPaperLib.OrganicAndInorganic.HammettEquation.hammett_relation_of_rates
  - ChemPaperLib.OrganicAndInorganic.HammettEquation.hammett_iff_freeEnergy
  - ChemPaperLib.OrganicAndInorganic.HammettEquation.barrier_lowered_iff
  - ChemPaperLib.OrganicAndInorganic.HammettEquation.sigmaFromRatio_mul
  - ChemPaperLib.OrganicAndInorganic.HammettEquation.sigmaFromRatio_one
  - ChemPaperLib.OrganicAndInorganic.HammettEquation.sigmaFromRatio_pos_iff
  - ChemPaperLib.OrganicAndInorganic.HammettEquation.sigmaFromRatio_swap
  - ChemPaperLib.OrganicAndInorganic.HammettEquation.sigmaFromRatio_neg_iff
  - ChemPaperLib.OrganicAndInorganic.HammettEquation.rateRatio_strictMono
  - ChemPaperLib.OrganicAndInorganic.HammettEquation.rateRatio_strictAnti
  - ChemPaperLib.OrganicAndInorganic.HammettEquation.rateRatio_add
  - ChemPaperLib.OrganicAndInorganic.HammettEquation.modelAssumptions_nonempty
```

- **`checks.symbol`**: All 16 registered FQNs resolve uniquely in `ChemPaperLib.OrganicAndInorganic.HammettEquation` with zero `sorry`/`axiom`/`native_decide`. `rateRatio ρ σ := exp(ln 10 · ρ σ)` encodes the constitutive correlation; `log10_exp` and `hammett_relation` yield `log₁₀(rateRatio ρ σ) = ρ σ`, and `hammett_relation_of_rates` transfers this to positive rates under `k_X = k_H · rateRatio ρ σ`. `hammett_iff_freeEnergy` proves the equivalence between `log₁₀(k_X/k_H) = ρ σ` and `freeEnergyDifference R T k_X k_H = -(ln 10) R T ρ σ` for positive `R, T, k_X, k_H`, and `barrier_lowered_iff` equates `ΔG‡ < 0` with `0 < ρ σ`. The `sigmaFromRatio_*` block (`mul`, `one`, `pos_iff`, `swap`, `neg_iff`) and `rateRatio_strictMono`/`_strictAnti`/`_add` are exact. `modelAssumptions_bridge` is public in source outside the 16 registered declarations.
- **`checks.premises`**: Positivity `0 < R, T` (via `ThermalState` in `Premises.lean`) and `0 < k_X, k_H, K_X, K_H` are explicit in the theorem signatures (`hammett_iff_freeEnergy` explicitly takes `0 < R, T, k_X, k_H` as domain positivity hypotheses and proves the equivalence algebraically over the shared `Real.log (k_X / k_H)` term); `ModelAssumptions` extends `ThermalState` with `ρ, σ, Kref, Kref_pos` and is inhabited by `modelAssumptions_nonempty` at `(ρ, σ, R, T, Kref) = (1, 0, 1, 1, 1)`. Dropping `hxr` in `hammett_relation_of_rates` admits positive rates violating the correlation.
- **`checks.strength`** (caveat): Linearity of `log₁₀ k` in `σ` is **constitutive rather than derived** (`rateRatio` is defined as `exp(ln 10 · ρ σ)`), so applying empirical linearity to observed rates requires assuming the model hypothesis `hxr`. The substantive content lies in the free-energy equivalence (which itself does not prove either side for empirical data), the barrier-lowering sign criterion, reference-equilibrium `σ`-algebra, and monotonicity. Both independent auditors agree on `verified_with_caveats`, matching the disclosed `ModelAssumptions` and title.
- **`boundaries`**: Single reaction series in one solvent at one temperature with conserved mechanism; `ρ` and `σ` are free real inputs not derived from electronic structure or benzoic-acid tables; no steric/through-space terms and no `|ρσ|` cutoff; `rateRatio_add` is model-internal exponential multiplicativity rather than empirical meta/para additivity; the barrier interpretation of `deltaG` is a modeling identification, and the `ρ' = -(ln 10) R T ρ` form appears only in prose; `modelAssumptions_bridge` is public but unregistered.
- **`evidence`**: Primary references: Hammett, *J. Am. Chem. Soc.* 59 (1937) 96–103; IUPAC Gold Book H02732. Module, `Premises.lean`, catalog entry, and bilingual domain rows are unchanged between `9708f572` and `77c4469c`; `standard_only` axiom profile is certified by repository CI on `audited_commit` (`77c4469cf3285981e6071408a87be529886de6ec`), while the dual-blind `v2` reviews were strictly read-only inspections without rebuilding. Reproducible axiom-audit command(s):

```bash
scripts/verify_axioms.sh --profile standard_only ChemPaperLib.OrganicAndInorganic.HammettEquation \
  ChemPaperLib.OrganicAndInorganic.HammettEquation.log10_exp ChemPaperLib.OrganicAndInorganic.HammettEquation.rateRatio_pos ChemPaperLib.OrganicAndInorganic.HammettEquation.rateRatio_zero \
  ChemPaperLib.OrganicAndInorganic.HammettEquation.hammett_relation ChemPaperLib.OrganicAndInorganic.HammettEquation.hammett_relation_of_rates ChemPaperLib.OrganicAndInorganic.HammettEquation.hammett_iff_freeEnergy \
  ChemPaperLib.OrganicAndInorganic.HammettEquation.barrier_lowered_iff ChemPaperLib.OrganicAndInorganic.HammettEquation.sigmaFromRatio_mul ChemPaperLib.OrganicAndInorganic.HammettEquation.sigmaFromRatio_one \
  ChemPaperLib.OrganicAndInorganic.HammettEquation.sigmaFromRatio_pos_iff ChemPaperLib.OrganicAndInorganic.HammettEquation.sigmaFromRatio_swap ChemPaperLib.OrganicAndInorganic.HammettEquation.sigmaFromRatio_neg_iff \
  ChemPaperLib.OrganicAndInorganic.HammettEquation.rateRatio_strictMono ChemPaperLib.OrganicAndInorganic.HammettEquation.rateRatio_strictAnti ChemPaperLib.OrganicAndInorganic.HammettEquation.rateRatio_add \
  ChemPaperLib.OrganicAndInorganic.HammettEquation.modelAssumptions_nonempty
```

### SA-M3-Chromatography-v2

```yaml
record_id: SA-M3-Chromatography-v2
audit_kind: catalog_entry
entry_id: M3-Chromatography
module: ChemPaperLib/AnalyticalChemistry/Chromatography.lean
watched_files:
  - ChemPaperLib/AnalyticalChemistry/Chromatography.lean
  - lake-manifest.json
  - lean-toolchain
audited_commit: 77c4469cf3285981e6071408a87be529886de6ec
scope: full_registered_decls
derived_status: current
supersedes: SA-M3-Chromatography-v1
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_2_astra: verified_faithful
verdict: verified_faithful
audited_declarations_count: 19
audited_declarations:
  - ChemPaperLib.AnalyticalChemistry.Chromatography.vanDeemter_sub_hMin
  - ChemPaperLib.AnalyticalChemistry.Chromatography.hMin_le_vanDeemter
  - ChemPaperLib.AnalyticalChemistry.Chromatography.vanDeemter_ge_hMin
  - ChemPaperLib.AnalyticalChemistry.Chromatography.vanDeemter_eq_hMin_iff
  - ChemPaperLib.AnalyticalChemistry.Chromatography.hMin_pos
  - ChemPaperLib.AnalyticalChemistry.Chromatography.vanDeemter_pos
  - ChemPaperLib.AnalyticalChemistry.Chromatography.hasDerivAt_vanDeemter
  - ChemPaperLib.AnalyticalChemistry.Chromatography.deriv_vanDeemter_uOpt
  - ChemPaperLib.AnalyticalChemistry.Chromatography.hasDerivAt_vanDeemter_deriv
  - ChemPaperLib.AnalyticalChemistry.Chromatography.deriv2_vanDeemter_pos
  - ChemPaperLib.AnalyticalChemistry.Chromatography.strictConvexOn_vanDeemter
  - ChemPaperLib.AnalyticalChemistry.Chromatography.strictAntiOn_vanDeemter_left
  - ChemPaperLib.AnalyticalChemistry.Chromatography.strictMonoOn_vanDeemter_right
  - ChemPaperLib.AnalyticalChemistry.Chromatography.purnellResolution_strictMono_N
  - ChemPaperLib.AnalyticalChemistry.Chromatography.purnellResolution_strictMono_alpha
  - ChemPaperLib.AnalyticalChemistry.Chromatography.purnellResolution_strictMono_k
  - ChemPaperLib.AnalyticalChemistry.Chromatography.resolutionOfVelocity_le_opt
  - ChemPaperLib.AnalyticalChemistry.Chromatography.resolutionOfVelocity_eq_opt_iff
  - ChemPaperLib.AnalyticalChemistry.Chromatography.modelAssumptions_nonempty
```

- **`checks.symbol`**: All 19 registered FQNs resolve uniquely in `ChemPaperLib.AnalyticalChemistry.Chromatography` with zero `sorry`/`axiom`/`native_decide`. `vanDeemter A B C u = A + B/u + C u`, `uOpt = √(B/C)`, `hMin = A + 2√(BC)`, `plateNumber L H = L/H`, and `purnellResolution N α k = (√N/4)((α - 1)/α)(k/(1 + k))` match literature conventions. `vanDeemter_sub_hMin` completes the square `(√(B/u) - √(Cu))²`, yielding `hMin_le_vanDeemter`, `vanDeemter_ge_hMin` (an `alias` of `hMin_le_vanDeemter`), `vanDeemter_eq_hMin_iff` (`↔ u = uOpt`), positivity, first/second derivatives (`2B/u³ > 0`), strict convexity, and strict branch monotonicity; `purnellResolution_strictMono_*` and `resolutionOfVelocity_le_opt`/`_eq_opt_iff` transfer the unique plate-height minimum to a unique resolution maximizer at `uOpt`.
- **`checks.premises`**: Minimum and attainment require `0 < B, C, u` (`A` free); `hMin_pos` and `vanDeemter_pos` add `0 ≤ A`; `strictConvexOn_vanDeemter` needs only `0 < B`; velocity-optimization theorems consume `ModelAssumptions L A B C α k` (`L, B, C, k > 0`, `A ≥ 0`, `α > 1`), inhabited by `modelAssumptions_nonempty`. Load-bearing counterexamples: `C = 0` removes the positive minimizer; `B ≤ 0` breaks strict convexity; `α = 1` zeroes resolution.
- **`checks.strength`**: Exact real-analysis statements over `u > 0` with no numerical velocity window; for `B > 0` and `u > 0` the second derivative `2B/u³` is strictly positive everywhere (global strict convexity on `u > 0`), while the dimensionless ratio `u / uOpt` separates the strictly decreasing (`0 < u < uOpt`) and strictly increasing (`u > uOpt`) branches of plate height.
- **`boundaries`**: Fixed column length, constant constitutive `A, B, C` coefficients, selectivity `α`, and later-eluting peak retention factor `k` (linear isotherms, Gaussian closely eluting peaks; no transport derivation, velocity-dependent coefficients, or column overloading); `vanDeemter_ge_hMin` is an `alias` of `hMin_le_vanDeemter`, so the 19 registered names correspond to 18 distinct propositions and must not be double-counted as independent theorems.
- **`evidence`**: Primary references: van Deemter, Zuiderweg & Klinkenberg, *Chem. Eng. Sci.* 5 (1956) 271–289; Purnell, *J. Chem. Soc.* (1960) 1268. Module, catalog entry, and bilingual domain rows are unchanged between `9708f572` and `77c4469c`; `standard_only` axiom profile is certified by repository CI on `audited_commit` (`77c4469cf3285981e6071408a87be529886de6ec`), while the dual-blind `v2` reviews were strictly read-only inspections without rebuilding. Reproducible axiom-audit command(s):

```bash
scripts/verify_axioms.sh --profile standard_only ChemPaperLib.AnalyticalChemistry.Chromatography \
  ChemPaperLib.AnalyticalChemistry.Chromatography.vanDeemter_sub_hMin ChemPaperLib.AnalyticalChemistry.Chromatography.hMin_le_vanDeemter ChemPaperLib.AnalyticalChemistry.Chromatography.vanDeemter_ge_hMin \
  ChemPaperLib.AnalyticalChemistry.Chromatography.vanDeemter_eq_hMin_iff ChemPaperLib.AnalyticalChemistry.Chromatography.hMin_pos ChemPaperLib.AnalyticalChemistry.Chromatography.vanDeemter_pos \
  ChemPaperLib.AnalyticalChemistry.Chromatography.hasDerivAt_vanDeemter ChemPaperLib.AnalyticalChemistry.Chromatography.deriv_vanDeemter_uOpt ChemPaperLib.AnalyticalChemistry.Chromatography.hasDerivAt_vanDeemter_deriv \
  ChemPaperLib.AnalyticalChemistry.Chromatography.deriv2_vanDeemter_pos ChemPaperLib.AnalyticalChemistry.Chromatography.strictConvexOn_vanDeemter ChemPaperLib.AnalyticalChemistry.Chromatography.strictAntiOn_vanDeemter_left \
  ChemPaperLib.AnalyticalChemistry.Chromatography.strictMonoOn_vanDeemter_right ChemPaperLib.AnalyticalChemistry.Chromatography.purnellResolution_strictMono_N ChemPaperLib.AnalyticalChemistry.Chromatography.purnellResolution_strictMono_alpha \
  ChemPaperLib.AnalyticalChemistry.Chromatography.purnellResolution_strictMono_k ChemPaperLib.AnalyticalChemistry.Chromatography.resolutionOfVelocity_le_opt ChemPaperLib.AnalyticalChemistry.Chromatography.resolutionOfVelocity_eq_opt_iff \
  ChemPaperLib.AnalyticalChemistry.Chromatography.modelAssumptions_nonempty
```

### SA-M4-W5-HenryLaw-v2

```yaml
record_id: SA-M4-W5-HenryLaw-v2
audit_kind: catalog_entry
entry_id: M4-W5-HenryLaw
module: ChemPaperLib/ChemicalEngineering/HenryLaw.lean
watched_files:
  - ChemPaperLib/ChemicalEngineering/HenryLaw.lean
  - ChemPaperLib/Foundations/Premises.lean
  - ChemPaperLib/Thermodynamics/GibbsDuhem.lean
  - lake-manifest.json
  - lean-toolchain
audited_commit: 77c4469cf3285981e6071408a87be529886de6ec
scope: full_registered_decls
derived_status: current
supersedes: SA-M4-W5-HenryLaw-v1
auditors:
  claude_opus_5_5: verified_with_caveats
  gpt_6_2_astra: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 16
audited_declarations:
  - ChemPaperLib.ChemicalEngineering.HenryLaw.stationary_iff_equal_potentials
  - ChemPaperLib.ChemicalEngineering.HenryLaw.henryConstant_pos
  - ChemPaperLib.ChemicalEngineering.HenryLaw.log_henryConstant
  - ChemPaperLib.ChemicalEngineering.HenryLaw.equilibrium_log_activity_gap
  - ChemPaperLib.ChemicalEngineering.HenryLaw.pressure_eq_henry_mul_activity
  - ChemPaperLib.ChemicalEngineering.HenryLaw.dilute_pressure
  - ChemPaperLib.ChemicalEngineering.HenryLaw.henry_ratio_independent
  - ChemPaperLib.ChemicalEngineering.HenryLaw.dilute_pressure_increasing
  - ChemPaperLib.ChemicalEngineering.HenryLaw.infinite_dilution_limit
  - ChemPaperLib.ChemicalEngineering.HenryLaw.log_henryConstant_hasDerivAt
  - ChemPaperLib.ChemicalEngineering.HenryLaw.log_henryConstant_deriv_of_solution_enthalpy
  - ChemPaperLib.ChemicalEngineering.HenryLaw.distribution_eq_henry_ratio
  - ChemPaperLib.ChemicalEngineering.HenryLaw.distribution_independent
  - ChemPaperLib.ChemicalEngineering.HenryLaw.distribution_eq_exp_transfer
  - ChemPaperLib.ChemicalEngineering.HenryLaw.log_henryConstant_deriv_of_heat_released
  - ChemPaperLib.ChemicalEngineering.HenryLaw.modelAssumptions_nonempty
```

- **`checks.symbol`**: All 16 registered FQNs resolve uniquely in `ChemPaperLib.ChemicalEngineering.HenryLaw` with zero `sorry`/`axiom`/`native_decide`. Chemical potentials `μ° + RT ln a` with ideal-gas activity `p/pRef` yield `henryConstant R T pRef μ°_gas μ°_liq = pRef · exp((μ°_liq - μ°_gas)/(RT))`; `pressure_eq_henry_mul_activity` derives `p = H · a`, and `dilute_pressure` specializes `a = x`. `henryConstant_pos`, `log_henryConstant`, `equilibrium_log_activity_gap`, `henry_ratio_independent`, `dilute_pressure_increasing`, `infinite_dilution_limit` (`γ(x) → 1` as `x → 0⁺`, from either side of `1`, ⟹ `p(x)/x → H`), and two-liquid distribution (`distribution_eq_henry_ratio`, `distribution_independent`, `distribution_eq_exp_transfer` with `(μ°_A - μ°_B)/(RT)`) match standard definitions. Temperature derivatives explicitly distinguish opposite sign conventions (`standardEnthalpy μ μ' T = μ - T μ'` yields `-ΔH_sol/(RT²)` in `log_henryConstant_deriv_of_solution_enthalpy` and `+q/(RT²)` in `log_henryConstant_deriv_of_heat_released`). `stationary_iff_equal_potentials` reduces `fderiv U z transferDirection = 0` to `μ_gas = μ_liq`. Public `modelAssumptions_bridge` exists in source outside the 16 registered declarations.
- **`checks.premises`**: Positivity premises are stated per theorem: `log_henryConstant` and `henryConstant_pos` require only `0 < pRef`; `equilibrium_log_activity_gap` requires `0 < R, T` and `Equilibrium`; `pressure_eq_henry_mul_activity` and its corollaries require `0 < R, T, pRef, p, a` (or `x`) and `Equilibrium`. `GibbsDuhem.lean` supplies state coordinates, chemical-potential partial derivatives, and total energy derivative; temperature laws require `HasDerivAt G g' T`, `HasDerivAt L l' T`, and enthalpy identification; `infinite_dilution_limit` requires `Tendsto γ (𝓝[>] 0) (𝓝 1)` plus eventual positivity and equilibrium. `ModelAssumptions` extends `ThermalState` with 14 local fields (differentiability and local minimality of `U` along `transferDirection`, positive `pRef, p, x`, and constitutive activity identities), inhabited by `modelAssumptions_nonempty` via an explicit quadratic-shifted `U`. Dropping local minimality severs the variational route from `U` to `p = H x`; constant `γ = 2` breaks the infinite-dilution limit.
- **`checks.strength`** (caveat): The registered declarations genuinely derive Henry's law from chemical-potential equality and separate both enthalpy sign conventions; however, the end-to-end variational bridge from a local minimum of `U` to `p = H x` lives only in the unregistered public theorem `modelAssumptions_bridge`, while registered `stationary_iff_equal_potentials` is a derivative-coordinate equivalence. No finite-concentration activity-coefficient model beyond `γ ≡ 1` is registered in `dilute_pressure`. Both independent auditors agree on `verified_with_caveats`.
- **`boundaries`**: One non-reacting solute between an ideal gas and an ideal-dilute liquid; no salting-out, electrolyte, or finite-concentration nonideality beyond the `γ → 1` limit; `pRef` is arbitrary positive so `H` is reference-scale dependent; distribution ratios require a shared gas reference, pressure, and temperature; no physical units or `x ≤ 1` bound are encoded on `x`.
- **`evidence`**: Primary references: Seader, Henley & Roper, *Separation Process Principles*, 3e, ch. 2; IUPAC Gold Book H02783. Module, direct imports (`Premises.lean`, `GibbsDuhem.lean`), catalog entry, and bilingual domain rows are unchanged between `9708f572` and `77c4469c`; `standard_only` axiom profile is certified by repository CI on `audited_commit` (`77c4469cf3285981e6071408a87be529886de6ec`), while the dual-blind `v2` reviews were strictly read-only inspections without rebuilding. Reproducible axiom-audit command(s):

```bash
scripts/verify_axioms.sh --profile standard_only ChemPaperLib.ChemicalEngineering.HenryLaw \
  ChemPaperLib.ChemicalEngineering.HenryLaw.stationary_iff_equal_potentials ChemPaperLib.ChemicalEngineering.HenryLaw.henryConstant_pos ChemPaperLib.ChemicalEngineering.HenryLaw.log_henryConstant \
  ChemPaperLib.ChemicalEngineering.HenryLaw.equilibrium_log_activity_gap ChemPaperLib.ChemicalEngineering.HenryLaw.pressure_eq_henry_mul_activity ChemPaperLib.ChemicalEngineering.HenryLaw.dilute_pressure \
  ChemPaperLib.ChemicalEngineering.HenryLaw.henry_ratio_independent ChemPaperLib.ChemicalEngineering.HenryLaw.dilute_pressure_increasing ChemPaperLib.ChemicalEngineering.HenryLaw.infinite_dilution_limit \
  ChemPaperLib.ChemicalEngineering.HenryLaw.log_henryConstant_hasDerivAt ChemPaperLib.ChemicalEngineering.HenryLaw.log_henryConstant_deriv_of_solution_enthalpy ChemPaperLib.ChemicalEngineering.HenryLaw.distribution_eq_henry_ratio \
  ChemPaperLib.ChemicalEngineering.HenryLaw.distribution_independent ChemPaperLib.ChemicalEngineering.HenryLaw.distribution_eq_exp_transfer ChemPaperLib.ChemicalEngineering.HenryLaw.log_henryConstant_deriv_of_heat_released \
  ChemPaperLib.ChemicalEngineering.HenryLaw.modelAssumptions_nonempty
```

## Infrastructure Module Audit Records (`audit_kind: infrastructure_module`)

Infrastructure modules are unregistered foundational dependencies (`entry_id: null`). They are audited for premise-chain completeness and are **never counted** in the 39-entry `proved` coverage numerator or denominator.

### SA-INFRA-Premises-v1

```yaml
record_id: SA-INFRA-Premises-v1
audit_kind: infrastructure_module
entry_id: null
module: ChemPaperLib/Foundations/Premises.lean
watched_files:
  - ChemPaperLib/Foundations/Premises.lean
  - ChemPaperLib/Foundations/Units.lean
audited_commit: 9708f5725fdf3bb79ce22c5a1eb7e00e973fd4da
scope: full_registered_decls
derived_status: current
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_2_astra: verified_faithful
verdict: verified_faithful
audited_declarations_count: 12
audited_declarations:
  - ChemPaperLib.Foundations.Premises.PositiveTemperature
  - ChemPaperLib.Foundations.Premises.GasConstant
  - ChemPaperLib.Foundations.Premises.BoltzmannConstant
  - ChemPaperLib.Foundations.Premises.FaradayConstant
  - ChemPaperLib.Foundations.Premises.PlanckConstant
  - ChemPaperLib.Foundations.Premises.ThermalState
  - ChemPaperLib.Foundations.Premises.positiveTemperature_nonempty
  - ChemPaperLib.Foundations.Premises.gasConstant_nonempty
  - ChemPaperLib.Foundations.Premises.boltzmannConstant_nonempty
  - ChemPaperLib.Foundations.Premises.faradayConstant_nonempty
  - ChemPaperLib.Foundations.Premises.planckConstant_nonempty
  - ChemPaperLib.Foundations.Premises.thermalState_nonempty
```

- **`checks.symbol`**: Six purely symbolic positivity structures (`PositiveTemperature`, `GasConstant`, `BoltzmannConstant`, `FaradayConstant`, `PlanckConstant`, `ThermalState`) and six explicit `Nonempty` witnesses (`1` with `zero_lt_one`). Corresponds to the named SI physical quantities without pinning numerical CODATA values.
- **`checks.premises`**: Introduces zero `axiom`, zero typeclass, and zero `@[simp]` lemmas; every primitive record pairs a real scalar with strict positivity and is explicitly inhabited. Dropping positivity (e.g., `T_pos` or `R_pos`) admits `T = 0` or `R = 0`, breaking downstream reciprocal-temperature and `RT > 0` obligations.
- **`checks.strength`**: No dimensionless validity window—exact positivity only, keeping downstream theorems scale-free. Does not impose SI numerical values or inter-constant identities (`R = N_A k_B`, `F = N_A e`).
- **`boundaries`**: Plain real scalars (dimensioned constants live in `ChemPaperLib/Foundations/Units.lean`); unit witnesses establish satisfiability only. In addition to the 12 author-written top-level declarations listed above, Lean elaborates 96 compiler-generated support declarations (constructors, projections, eliminators, injectivity/sizeOf helpers) under `ChemPaperLib.Foundations.Premises`, carrying no independent mathematical content. Excluded from the 39-entry `proved` coverage denominator and numerator.
- **`evidence`**: Primary references: BIPM, *SI Brochure*, 9e (2019), §2.2 & Table 1; IUPAC Green Book, 3e (2007), ch. 2. Because `ChemPaperLib/Foundations/Premises.lean` is an unregistered infrastructure module, `scripts/check_repo.py` does not invoke a dedicated CI `verify_axioms.sh` group for it (though its declarations are imported by registered modules). Direct axiom evidence on `audited_commit` (`9708f5725fdf3bb79ce22c5a1eb7e00e973fd4da`) comes from the read-only `lean --stdin` `#print axioms` queries on the 6 witness theorems and a `Lean.collectAxioms` scan across all 108 constants in the `ChemPaperLib.Foundations.Premises` namespace performed during the GPT-6.2-Astra pilot audit (exited `0`, axiom union `{propext, Classical.choice, Quot.sound}`); `scripts/verify_axioms.sh` itself was not re-run in the read-only checkout. Reproducible check commands:

```bash
scripts/verify_axioms.sh --profile standard_only ChemPaperLib.Foundations.Premises \
  ChemPaperLib.Foundations.Premises.positiveTemperature_nonempty \
  ChemPaperLib.Foundations.Premises.gasConstant_nonempty \
  ChemPaperLib.Foundations.Premises.boltzmannConstant_nonempty \
  ChemPaperLib.Foundations.Premises.faradayConstant_nonempty \
  ChemPaperLib.Foundations.Premises.planckConstant_nonempty \
  ChemPaperLib.Foundations.Premises.thermalState_nonempty
scripts/verify_axioms.sh --check-statement ChemPaperLib.Foundations.Premises \
  ChemPaperLib.Foundations.Premises.PositiveTemperature \
  ChemPaperLib.Foundations.Premises.GasConstant \
  ChemPaperLib.Foundations.Premises.BoltzmannConstant \
  ChemPaperLib.Foundations.Premises.FaradayConstant \
  ChemPaperLib.Foundations.Premises.PlanckConstant \
  ChemPaperLib.Foundations.Premises.ThermalState
```
