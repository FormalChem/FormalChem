# Semantic Audit Registry

> 中文版： [`zh-CN/SEMANTIC_AUDIT.md`](zh-CN/SEMANTIC_AUDIT.md)。英文页为准；两页在同一次提交内维护。

Lean's kernel verifies that a proof inhabits a type; it cannot verify that the type faithfully represents the intended chemistry or physics. This registry is FormalChem's public, append-only record of independent dual-model semantic audits for Tier-0 `proved` entries in [`formalization.yaml`](../formalization.yaml), complementing the kernel audit described in [`verification.md`](verification.md) and the integrity policy in [`AI-POLICY.md`](../AI-POLICY.md).

## Architecture, Versioning, and Staleness Rules

1. **Two distinct record kinds (`audit_kind`)**:
   - `catalog_entry`: audits a registered `status: proved` entry in [`formalization.yaml`](../formalization.yaml). Only `catalog_entry` records count toward the Tier-0 `proved` coverage numerator and denominator.
   - `infrastructure_module`: audits an unregistered foundational dependency module (`entry_id: null`, e.g., `ChemPaperLib/Foundations/Premises.lean`). Infrastructure records live in their own section at the end of this document and are **never** counted in the `proved` coverage numerator or denominator.
2. **Append-only versioning (`record_id`)**:
   - Catalog records use `SA-<entry_id>-v<n>` and infrastructure records use `SA-INFRA-<Module>-v<n>`. Existing records are **never edited in place**.
   - Each record's `derived_status` (`current`, `stale`, or `superseded`) is a derived view defined against a target commit `HEAD` and the append log: any older version `v<k>` (`k < n`) derives `superseded`; the latest version `v<n>` derives `stale` if either staleness condition triggers, and `current` otherwise. The `derived_status` column and Coverage Summary below are **static Markdown snapshots evaluated at `d3ab711339b6e37f6b96b70b94b4a8cf55a583b0`** (`scripts/check_repo.py` does not parse this file or recompute these fields in CI); they must be recomputed whenever a PR modifies any path in `watched_files`, changes `verified_declarations` in `formalization.yaml` for an audited entry, or appends a new `v<n>` record.
3. **Dual-condition staleness invalidation rules**:
   - Under these rules, a latest record becomes `stale` (and is removed from the `current` passing numerator upon recomputation) if **either**:
     1. **Watched-file diff**: `git diff --name-only <audited_commit>..HEAD -- <watched_files>` is non-empty; **or**
     2. **Declaration-set drift** (mandatory for `catalog_entry`): the entry's `verified_declarations` fully qualified name (FQN) set in `formalization.yaml` at `HEAD` differs by any addition, deletion, or rename from the record's frozen `audited_declarations` snapshot.
   - **Snapshot non-staleness check (at `d3ab7113`)**: Across all 29 unchanged latest catalog records (12 `v1` records anchored at `9708f5725fdf3bb79ce22c5a1eb7e00e973fd4da`, 5 `v2` records anchored at `77c4469cf3285981e6071408a87be529886de6ec`, and 12 `v1` records anchored at `620b4b4ba67f82766f1aef1448e9a852e3248c7c`) and `SA-INFRA-Premises-v1` (anchored at `9708f572`), `git diff --name-only <audited_commit>..d3ab711339b6e37f6b96b70b94b4a8cf55a583b0 -- <watched_files>` is empty and every `verified_declarations` set in `formalization.yaml` at `d3ab7113` matches `audited_declarations` verbatim. The remaining 10 Tier-0 catalog entries (5 resolving all prior `v1` companion-paper wording catches after PR #70 and PR #72, 4 refreshing untouched `9708f572` companion-paper suites while dropping global `PAPERS.md` from `watched_files`, and 1 refreshing `M4-W16-TransitionStateTheory` after PR #69's behavior-preserving `CollisionTheory.ModelAssumptions` refactor) have appended independent dual-blind `v2` records anchored at `d3ab711339b6e37f6b96b70b94b4a8cf55a583b0` with zero watched-file diff and zero declaration drift. Therefore all 39 latest Tier-0 catalog records (24 `v1` + 15 `v2`) and `SA-INFRA-Premises-v1` have `derived_status: current` at `d3ab7113` (**0 `stale`**), and the 15 preserved historical `v1` records derive `superseded`.
4. **Dual-blind reconciliation and read-only audit boundary**:
   - Every audited object was reviewed independently without cross-reading by two heterogeneous models (**Claude Opus 5.5** and **GPT-6.2-Astra**) at its recorded `audited_commit` (`9708f5725fdf3bb79ce22c5a1eb7e00e973fd4da` for the initial `v1` records; `77c4469cf3285981e6071408a87be529886de6ec` for the first 5 refreshed `v2` records; `620b4b4ba67f82766f1aef1448e9a852e3248c7c` for the 18 Tier-0 completion `v1` records; `d3ab711339b6e37f6b96b70b94b4a8cf55a583b0` for the 10 appended `v2` re-audit and refresh records).
   - Each record prints both individual verdicts verbatim (`auditors.claude_opus_5_5`, `auditors.gpt_6_2_astra`) and computes the conservative joint `verdict` as the stricter of the two (`needs_revision` > `verified_with_caveats` > `verified_faithful`).
   - For all 39 registered `catalog_entry` records, the `standard_only` axiom profile is certified by repository CI on `audited_commit` (`scripts/check_repo.py` → `scripts/verify_axioms.sh`). None of the blind semantic review sessions rebuilt the project or re-ran `scripts/verify_axioms.sh`; in addition, during the initial pilot (5 entries + `Foundations/Premises.lean`), the GPT-6.2-Astra session ran read-only `lean --stdin` `#print axioms` queries over each target and a `Lean.collectAxioms` scan across all 108 constants in the `ChemPaperLib.Foundations.Premises` namespace (all 6 invocations exited `0` with axiom union `{propext, Classical.choice, Quot.sound}`).
5. **Standing `watched_files` and admission policy**:
   - **Suite-local `watched_files` scope**: `watched_files` tracks only module- or suite-local Lean sources, direct internal Lean dependencies, suite-local documentation and manuscripts (`.md`, `.tex`, local manifests/scripts), and pinned toolchain manifests (`lake-manifest.json`, `lean-toolchain`). Repository-wide generated or aggregate indexes (`PAPERS.md`, `PAPERS.zh-CN.md`, `README.md`, `docs/domains.md`) are excluded so unrelated catalog edits do not trigger false staleness; declaration-set drift remains enforced against `formalization.yaml` (`verified_declarations`).
   - **Admission expectation for new suites**: Newly ingested frontier suites and flagship catalog entries are expected to carry independent dual-blind semantic audit records upon admission so repository semantic-audit coverage does not regress as the catalog grows.

## Coverage Summary

The Tier-0 priority roster comprises **39 deduplicated `proved` catalog entries**: **14** Group A high-citation hubs, **12** Group B companion-paper conjecture suites (matching Section 1 of [`PAPERS.md`](../PAPERS.md)), and **13** Group C representative physical laws. Only latest records with `scope: full_registered_decls`, `verdict ∈ {verified_faithful, verified_with_caveats}`, and `derived_status: current` count toward the passing numerator.

| Metric | Count | Share of Tier-0 (39) | Notes |
|---|---:|---:|---|
| Tier-0 deduplicated `proved` denominator | **39** | 100.0% | 14 Group A + 12 Group B + 13 Group C |
| Tier-0 audited (`full_registered_decls`, non-stale at `d3ab7113`) | **39** | **100.0%** | **39** passing + **0** `needs_revision` (**0** `pending`, **0** `stale`) |
| `current` passing (`full_registered_decls`, non-stale at `d3ab7113`) | **39** | **100.0%** | **11** `verified_faithful` + **28** `verified_with_caveats` |
| `needs_revision` (current, excluded from passing numerator) | **0** | **0.0%** | All 6 historical `v1` `needs_revision` findings (`M4-W1-SpinHalf` + 5 companion-paper wording catches) resolved and re-verified as passing `v2` records |
| `pending` (Tier-0 remaining) | **0** | 0.0% | Tier-0 roster 100% audited & passing (486 remaining non-Tier-0 `proved` entries pending) |
| `partial_scope` | **0** | 0.0% | None |
| `stale` | **0** | 0.0% | Zero watched-file or declaration-set drift across all 40 current records (39 catalog + 1 infrastructure) at `d3ab7113` |
| `superseded` | **15** | — | Preserved historical `v1` records (5 superseded at `77c4469c` + 10 superseded at `d3ab7113`) |
| Total registered declarations audited (39 distinct catalog entries) | **1,314** | — | 100% FQN-matched to `formalization.yaml` at `d3ab7113` |
| Infrastructure module records (excluded from `proved` ratio) | **1** | — | `SA-INFRA-Premises-v1` (`verified_faithful`, `current`, 12 top-level declarations) |
| Total appended records in registry | **55** | — | 21 initial `v1` + 5 `v2` (`77c4469c`) + 18 completion `v1` (`620b4b4b`) + 10 `v2` (`d3ab7113`) + 1 infrastructure `v1` |

> **Milestone (`d3ab7113`)**: All **39 / 39 (100.0%)** Tier-0 `proved` catalog entries (1,314 registered declarations) now hold current, passing independent dual-model blind semantic audits (**11** `verified_faithful` + **28** `verified_with_caveats`, **0** `needs_revision`, **0** `stale`, **0** `pending`). Every historical `v1` `needs_revision` item has been resolved and re-verified (`M4-W1-SpinHalf` semantically re-audited at `77c4469c` and confirmed non-stale at `d3ab7113`, plus the five companion-paper wording, reproducibility, and kernel-attribution catches resolved in PR #70 and PR #72 and semantically re-audited at `d3ab7113`).

## Master Index of Audited Tier-0 Catalog Entries (39)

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
| [`SA-M2-GibbsDuhem-v1`](#sa-m2-gibbsduhem-v1) | `M2-GibbsDuhem` | Group A (Hub) | `ChemPaperLib/Thermodynamics/GibbsDuhem.lean` | 7 | `verified_faithful` | `verified_faithful` | **`verified_faithful`** | `current` |
| [`SA-M2-Stoichiometry-v1`](#sa-m2-stoichiometry-v1) | `M2-Stoichiometry` | Group A (Hub) | `ChemPaperLib/Foundations/Stoichiometry.lean` | 15 | `verified_faithful` | `verified_faithful` | **`verified_faithful`** | `current` |
| [`SA-M4-W5-MicrocanonicalEnsemble-v1`](#sa-m4-w5-microcanonicalensemble-v1) | `M4-W5-MicrocanonicalEnsemble` | Group A (Hub) | `ChemPaperLib/StatisticalMechanics/MicrocanonicalEnsemble.lean` | 16 | `verified_with_caveats` | `verified_with_caveats` | **`verified_with_caveats`** | `current` |
| [`SA-Conjecture-UniversalIonization-v2`](#sa-conjecture-universalionization-v2) | `Conjecture-UniversalIonization` | Group B (Companion Paper) | `Conjectures/UniversalIonization` | 62 | `verified_with_caveats` | `verified_with_caveats` | **`verified_with_caveats`** | `current` |
| [`SA-Conjecture-ElectrocatalysisGlobalLimits-v2`](#sa-conjecture-electrocatalysisgloballimits-v2) | `Conjecture-ElectrocatalysisGlobalLimits` | Group B (Companion Paper) | `Conjectures/ElectrocatalysisGlobalLimits` | 51 | `verified_with_caveats` | `verified_with_caveats` | **`verified_with_caveats`** | `current` |
| [`SA-Conjecture-LowerEndotacticPersistence-v2`](#sa-conjecture-lowerendotacticpersistence-v2) | `Conjecture-LowerEndotacticPersistence` | Group B (Companion Paper) | `Conjectures/LowerEndotacticPersistence` | 14 | `verified_faithful` | `verified_faithful` | **`verified_faithful`** | `current` |
| [`SA-Conjecture-PerdewSun-ExactExchangeBound-v2`](#sa-conjecture-perdewsun-exactexchangebound-v2) | `Conjecture-PerdewSun-ExactExchangeBound` | Group B (Companion Paper) | `Conjectures/PerdewSunFx` | 61 | `verified_with_caveats` | `verified_with_caveats` | **`verified_with_caveats`** | `current` |
| [`SA-Conjecture-LJ8-GlobalOptimality-v1`](#sa-conjecture-lj8-globaloptimality-v1) | `Conjecture-LJ8-GlobalOptimality` | Group B (Companion Paper) | `Conjectures/LJ8GlobalMin` | 78 | `verified_with_caveats` | `verified_with_caveats` | **`verified_with_caveats`** | `current` |
| [`SA-Conjecture-Be-IonizationBound-v1`](#sa-conjecture-be-ionizationbound-v1) | `Conjecture-Be-IonizationBound` | Group B (Companion Paper) | `Conjectures/BeIonization` | 23 | `verified_with_caveats` | `verified_with_caveats` | **`verified_with_caveats`** | `current` |
| [`SA-Conjecture-Muller-AtomicQ2-PowerThreshold-v2`](#sa-conjecture-muller-atomicq2-powerthreshold-v2) | `Conjecture-Muller-AtomicQ2-PowerThreshold` | Group B (Companion Paper) | `Conjectures/MullerQ2Atomic` | 149 | `verified_with_caveats` | `verified_with_caveats` | **`verified_with_caveats`** | `current` |
| [`SA-Conjecture-2DLJ5to7-GlobalOptimality-v2`](#sa-conjecture-2dlj5to7-globaloptimality-v2) | `Conjecture-2DLJ5to7-GlobalOptimality` | Group B (Companion Paper) | `Conjectures/MorseAnd2DLJ` | 106 | `verified_with_caveats` | `verified_with_caveats` | **`verified_with_caveats`** | `current` |
| [`SA-Conjecture-CatalysisHopf-ERK-v2`](#sa-conjecture-catalysishopf-erk-v2) | `Conjecture-CatalysisHopf-ERK` | Group B (Companion Paper) | `Conjectures/CatalysisHopfERK` | 102 | `verified_with_caveats` | `verified_with_caveats` | **`verified_with_caveats`** | `current` |
| [`SA-Conjecture-PhaseEq-NRTL-Wilson-v1`](#sa-conjecture-phaseeq-nrtl-wilson-v1) | `Conjecture-PhaseEq-NRTL-Wilson` | Group B (Companion Paper) | `Conjectures/PhaseEqThermo` | 106 | `verified_with_caveats` | `verified_with_caveats` | **`verified_with_caveats`** | `current` |
| [`SA-Conjecture-FancherHorowitz-TUR-v2`](#sa-conjecture-fancherhorowitz-tur-v2) | `Conjecture-FancherHorowitz-TUR` | Group B (Companion Paper) | `Conjectures/FancherHorowitz` | 63 | `verified_with_caveats` | `verified_with_caveats` | **`verified_with_caveats`** | `current` |
| [`SA-Conjecture-Mohar-MedianEigenvalues-v2`](#sa-conjecture-mohar-medianeigenvalues-v2) | `Conjecture-Mohar-MedianEigenvalues` | Group B (Companion Paper) | `Conjectures/Mohar` | 64 | `verified_with_caveats` | `verified_with_caveats` | **`verified_with_caveats`** | `current` |
| [`SA-M4-W1-NernstEquation-v1`](#sa-m4-w1-nernstequation-v1) | `M4-W1-NernstEquation` | Group C (Physical Law) | `ChemPaperLib/Electrochemistry/NernstEquation.lean` | 23 | `verified_with_caveats` | `verified_with_caveats` | **`verified_with_caveats`** | `current` |
| [`SA-M5-W25-ThermalDesorption-v1`](#sa-m5-w25-thermaldesorption-v1) | `M5-W25-ThermalDesorption` | Group C (Physical Law) | `ChemPaperLib/SurfaceAndCatalysis/ThermalDesorption.lean` | 40 | `verified_with_caveats` | `verified_with_caveats` | **`verified_with_caveats`** | `current` |
| [`SA-M2-GibbsPhaseRule-v2`](#sa-m2-gibbsphaserule-v2) | `M2-GibbsPhaseRule` | Group C (Physical Law) | `ChemPaperLib/Thermodynamics/GibbsPhaseRule.lean` | 17 | `verified_faithful` | `verified_faithful` | **`verified_faithful`** | `current` |
| [`SA-M4-W2-HammettEquation-v2`](#sa-m4-w2-hammettequation-v2) | `M4-W2-HammettEquation` | Group C (Physical Law) | `ChemPaperLib/OrganicAndInorganic/HammettEquation.lean` | 16 | `verified_with_caveats` | `verified_with_caveats` | **`verified_with_caveats`** | `current` |
| [`SA-M3-Chromatography-v2`](#sa-m3-chromatography-v2) | `M3-Chromatography` | Group C (Physical Law) | `ChemPaperLib/AnalyticalChemistry/Chromatography.lean` | 19 | `verified_faithful` | `verified_faithful` | **`verified_faithful`** | `current` |
| [`SA-M4-W5-HenryLaw-v2`](#sa-m4-w5-henrylaw-v2) | `M4-W5-HenryLaw` | Group C (Physical Law) | `ChemPaperLib/ChemicalEngineering/HenryLaw.lean` | 16 | `verified_with_caveats` | `verified_with_caveats` | **`verified_with_caveats`** | `current` |
| [`SA-M5-W34-ClapeyronEquation-v1`](#sa-m5-w34-clapeyronequation-v1) | `M5-W34-ClapeyronEquation` | Group C (Physical Law) | `ChemPaperLib/Thermodynamics/ClapeyronEquation.lean` | 15 | `verified_faithful` | `verified_faithful` | **`verified_faithful`** | `current` |
| [`SA-M5-W34-VanTHoffEquation-v1`](#sa-m5-w34-vanthoffequation-v1) | `M5-W34-VanTHoffEquation` | Group C (Physical Law) | `ChemPaperLib/Thermodynamics/VanTHoffEquation.lean` | 13 | `verified_faithful` | `verified_faithful` | **`verified_faithful`** | `current` |
| [`SA-M4-W5-DulongPetit-v1`](#sa-m4-w5-dulongpetit-v1) | `M4-W5-DulongPetit` | Group C (Physical Law) | `ChemPaperLib/MaterialsAndSolidState/DulongPetit.lean` | 16 | `verified_with_caveats` | `verified_faithful` | **`verified_with_caveats`** | `current` |
| [`SA-M4-W10-OsmoticVirial-v1`](#sa-m4-w10-osmoticvirial-v1) | `M4-W10-OsmoticVirial` | Group C (Physical Law) | `ChemPaperLib/PolymerAndSoftMatter/OsmoticVirial.lean` | 16 | `verified_with_caveats` | `verified_with_caveats` | **`verified_with_caveats`** | `current` |
| [`SA-M3-FloryHuggins-v1`](#sa-m3-floryhuggins-v1) | `M3-FloryHuggins` | Group C (Physical Law) | `ChemPaperLib/PolymerAndSoftMatter/FloryHuggins.lean` | 24 | `verified_with_caveats` | `verified_with_caveats` | **`verified_with_caveats`** | `current` |
| [`SA-M4-W16-TransitionStateTheory-v2`](#sa-m4-w16-transitionstatetheory-v2) | `M4-W16-TransitionStateTheory` | Group C (Physical Law) | `ChemPaperLib/Kinetics/TransitionStateTheory.lean` | 15 | `verified_with_caveats` | `verified_with_caveats` | **`verified_with_caveats`** | `current` |
| [`SA-M5-W33-DetailedBalance-v1`](#sa-m5-w33-detailedbalance-v1) | `M5-W33-DetailedBalance` | Group C (Physical Law) | `ChemPaperLib/Kinetics/DetailedBalance.lean` | 19 | `verified_faithful` | `verified_faithful` | **`verified_faithful`** | `current` |

### Preserved Historical `superseded` Records (15)

Per the append-only invariant, the 15 `v1` records below remain byte-for-byte intact in the append log (retaining their original `9708f572` or `620b4b4b` snapshot YAML) and derive `superseded` at `d3ab7113`:

| Historical Record | Entry ID | `v1` Verdict | Superseded By | Reason |
|---|---|---|---|---|
| [`SA-M4-W1-SpinHalf-v1`](#sa-m4-w1-spinhalf-v1) | `M4-W1-SpinHalf` | `needs_revision` | [`SA-M4-W1-SpinHalf-v2`](#sa-m4-w1-spinhalf-v2) | Catalog title & domain summary fixed in PR #66; re-audited at `77c4469c` |
| [`SA-M2-GibbsPhaseRule-v1`](#sa-m2-gibbsphaserule-v1) | `M2-GibbsPhaseRule` | `verified_faithful` | [`SA-M2-GibbsPhaseRule-v2`](#sa-m2-gibbsphaserule-v2) | `v1` watched global `docs/domains.md`; refreshed at `77c4469c` |
| [`SA-M4-W2-HammettEquation-v1`](#sa-m4-w2-hammettequation-v1) | `M4-W2-HammettEquation` | `verified_with_caveats` | [`SA-M4-W2-HammettEquation-v2`](#sa-m4-w2-hammettequation-v2) | `v1` watched global `docs/domains.md`; refreshed at `77c4469c` |
| [`SA-M3-Chromatography-v1`](#sa-m3-chromatography-v1) | `M3-Chromatography` | `verified_faithful` | [`SA-M3-Chromatography-v2`](#sa-m3-chromatography-v2) | `v1` watched global `docs/domains.md`; refreshed at `77c4469c` |
| [`SA-M4-W5-HenryLaw-v1`](#sa-m4-w5-henrylaw-v1) | `M4-W5-HenryLaw` | `verified_with_caveats` | [`SA-M4-W5-HenryLaw-v2`](#sa-m4-w5-henrylaw-v2) | `v1` watched global `docs/domains.md`; refreshed at `77c4469c` |
| [`SA-Conjecture-Muller-AtomicQ2-PowerThreshold-v1`](#sa-conjecture-muller-atomicq2-powerthreshold-v1) | `Conjecture-Muller-AtomicQ2-PowerThreshold` | `needs_revision` | [`SA-Conjecture-Muller-AtomicQ2-PowerThreshold-v2`](#sa-conjecture-muller-atomicq2-powerthreshold-v2) | Companion-paper wording & reproducibility fixes in PR #70 and PR #72; re-audited at `d3ab7113` |
| [`SA-Conjecture-2DLJ5to7-GlobalOptimality-v1`](#sa-conjecture-2dlj5to7-globaloptimality-v1) | `Conjecture-2DLJ5to7-GlobalOptimality` | `needs_revision` | [`SA-Conjecture-2DLJ5to7-GlobalOptimality-v2`](#sa-conjecture-2dlj5to7-globaloptimality-v2) | Companion-paper wording & certificate-availability fixes in PR #70 and PR #72; re-audited at `d3ab7113` |
| [`SA-Conjecture-CatalysisHopf-ERK-v1`](#sa-conjecture-catalysishopf-erk-v1) | `Conjecture-CatalysisHopf-ERK` | `needs_revision` | [`SA-Conjecture-CatalysisHopf-ERK-v2`](#sa-conjecture-catalysishopf-erk-v2) | Companion-paper root count, repro command & kernel-attribution fixes in PR #70 and PR #72; re-audited at `d3ab7113` |
| [`SA-Conjecture-FancherHorowitz-TUR-v1`](#sa-conjecture-fancherhorowitz-tur-v1) | `Conjecture-FancherHorowitz-TUR` | `needs_revision` | [`SA-Conjecture-FancherHorowitz-TUR-v2`](#sa-conjecture-fancherhorowitz-tur-v2) | Companion-paper approximation wording, external-census qualifiers & inventory fixes in PR #70 and PR #72; re-audited at `d3ab7113` |
| [`SA-Conjecture-Mohar-MedianEigenvalues-v1`](#sa-conjecture-mohar-medianeigenvalues-v1) | `Conjecture-Mohar-MedianEigenvalues` | `needs_revision` | [`SA-Conjecture-Mohar-MedianEigenvalues-v2`](#sa-conjecture-mohar-medianeigenvalues-v2) | Companion-paper attribution, namespace/script & tail-mass scope fixes in PR #70 and PR #72; re-audited at `d3ab7113` |
| [`SA-Conjecture-UniversalIonization-v1`](#sa-conjecture-universalionization-v1) | `Conjecture-UniversalIonization` | `verified_with_caveats` | [`SA-Conjecture-UniversalIonization-v2`](#sa-conjecture-universalionization-v2) | `v1` watched global `PAPERS.md`; suite untouched and refreshed at `d3ab7113` |
| [`SA-Conjecture-ElectrocatalysisGlobalLimits-v1`](#sa-conjecture-electrocatalysisgloballimits-v1) | `Conjecture-ElectrocatalysisGlobalLimits` | `verified_with_caveats` | [`SA-Conjecture-ElectrocatalysisGlobalLimits-v2`](#sa-conjecture-electrocatalysisgloballimits-v2) | `v1` watched global `PAPERS.md`; suite untouched and refreshed at `d3ab7113` |
| [`SA-Conjecture-LowerEndotacticPersistence-v1`](#sa-conjecture-lowerendotacticpersistence-v1) | `Conjecture-LowerEndotacticPersistence` | `verified_faithful` | [`SA-Conjecture-LowerEndotacticPersistence-v2`](#sa-conjecture-lowerendotacticpersistence-v2) | `v1` watched global `PAPERS.md`; suite untouched and refreshed at `d3ab7113` |
| [`SA-Conjecture-PerdewSun-ExactExchangeBound-v1`](#sa-conjecture-perdewsun-exactexchangebound-v1) | `Conjecture-PerdewSun-ExactExchangeBound` | `verified_with_caveats` | [`SA-Conjecture-PerdewSun-ExactExchangeBound-v2`](#sa-conjecture-perdewsun-exactexchangebound-v2) | `v1` watched global `PAPERS.md`; suite untouched and refreshed at `d3ab7113` |
| [`SA-M4-W16-TransitionStateTheory-v1`](#sa-m4-w16-transitionstatetheory-v1) | `M4-W16-TransitionStateTheory` | `verified_with_caveats` | [`SA-M4-W16-TransitionStateTheory-v2`](#sa-m4-w16-transitionstatetheory-v2) | Watched dependency `CollisionTheory.lean` refactored in PR #69 (behavior-preserving); refreshed at `d3ab7113` |

## Pending Tier-0 Catalog Entries (0)

All **39 / 39 (100.0%)** Tier-0 `proved` catalog entries have now passed independent dual-model blind semantic audit at `d3ab7113` (**0** Tier-0 `pending`). The remaining **486** non-Tier-0 `proved` entries in [`formalization.yaml`](../formalization.yaml) (`525 - 39`—covering all 7 `Papers/` suites, the remaining unaudited conjecture/comparator entries, and remaining `core_library` modules) remain `pending` (`待核定`) for Tier-1 semantic audit expansion.

## Actionable `needs_revision` Queue (0)

There are currently **0** open `needs_revision` items at `d3ab7113`. All five prior companion-paper wording, reproducibility, and kernel-attribution catches (`Conjecture-Muller-AtomicQ2-PowerThreshold`, `Conjecture-2DLJ5to7-GlobalOptimality`, `Conjecture-CatalysisHopf-ERK`, `Conjecture-FancherHorowitz-TUR`, and `Conjecture-Mohar-MedianEigenvalues`) were resolved in PR #70 and PR #72 and re-verified as passing `v2` records below. For the next open semantic-audit targets across the remaining unaudited `Papers/` suites and `core_library` modules, see [`GETTING_STARTED_TASKS.md`](GETTING_STARTED_TASKS.md#track-1--semantic-fidelity-audits).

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

## Appended v1 Tier-0 Completion Records (620b4b4b)

The 18 independent dual-blind `v1` records below are anchored at `audited_commit: 620b4b4ba67f82766f1aef1448e9a852e3248c7c` and complete 100% dual-model semantic audit coverage across the 39-entry Tier-0 roster (**847** newly audited registered declarations across the remaining 3 Group A hubs, 7 Group C physical laws, and 8 Group B companion-paper conjecture suites; zero `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `opaque`, `implemented_by`, or `@[extern]`). Following the `watched_files` policy introduced on the `v2` records, global summary files (`docs/domains.md`, `docs/zh-CN/domains.md`, `formalization.yaml`, `PAPERS.md`, `PROOFS.md`) are excluded from `watched_files` (declaration-set drift remains enforced by Rule 2 against `formalization.yaml`), while each record watches its own Lean module(s), direct in-repo imports, entry-specific documentation and certificates, `lake-manifest.json`, and `lean-toolchain`.

### SA-M2-GibbsDuhem-v1

```yaml
record_id: SA-M2-GibbsDuhem-v1
audit_kind: catalog_entry
entry_id: M2-GibbsDuhem
module: ChemPaperLib/Thermodynamics/GibbsDuhem.lean
watched_files:
  - ChemPaperLib/Thermodynamics/GibbsDuhem.lean
  - ChemPaperLib/Thermodynamics/OpenThermodynamics.lean
  - lake-manifest.json
  - lean-toolchain
audited_commit: 620b4b4ba67f82766f1aef1448e9a852e3248c7c
scope: full_registered_decls
derived_status: current
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_2_astra: verified_faithful
verdict: verified_faithful
audited_declarations_count: 7
audited_declarations:
  - ChemPaperLib.Thermodynamics.GibbsDuhem.euler_homogeneous_one
  - ChemPaperLib.Thermodynamics.GibbsDuhem.intensiveResidual_apply
  - ChemPaperLib.Thermodynamics.GibbsDuhem.internalEnergy_fderiv_apply
  - ChemPaperLib.Thermodynamics.GibbsDuhem.euler_internalEnergy
  - ChemPaperLib.Thermodynamics.GibbsDuhem.gibbsDuhem_intensiveResidual
  - ChemPaperLib.Thermodynamics.GibbsDuhem.gibbsDuhem_differential
  - ChemPaperLib.Thermodynamics.GibbsDuhem.freeEnergy_hasFDerivAt
```

- **`checks.symbol`**: All 7 registered FQNs resolve uniquely to public theorems in `ChemPaperLib.Thermodynamics.GibbsDuhem` (no unregistered public theorems) with zero `sorry`/`axiom`/`native_decide`. `State ι := ℝ × ℝ × (ι → ℝ)` encodes `(S, V, n)`; `intensiveVariables U x = (∂U/∂S, -∂U/∂V, ∂U/∂n_i)` matches the mechanical sign convention `p = -∂U/∂V`, and `intensiveResidual z q = z_S q_T - z_V q_p + ∑ z_{n_i} q_{μ_i}` restores the Gibbs pairing. `euler_homogeneous_one` and `euler_internalEnergy` establish `U = TS - pV + ∑ μ_i n_i`; `gibbsDuhem_intensiveResidual` and `gibbsDuhem_differential` derive `S dT - V dp + ∑ n_i dμ_i = 0` along differentiable state/intensive paths; `freeEnergy_hasFDerivAt` adapts `OpenThermodynamics.LocalDetailedBalance` chemical potentials to a total Fréchet derivative.
- **`checks.premises`**: `euler_homogeneous_one` and `euler_internalEnergy` require `ExtensiveOn U D` (`D` open, closed under positive scaling, `U(a • x) = a · U x`), `DifferentiableOn ℝ U D`, and `x ∈ D` (differentiability and degree-1 homogeneity are both load-bearing: `U(x, y) = x + |y|` is degree-1 homogeneous on rays yet `fderiv` at `(1, 0)` defaults to `0`, and `U(s) = s²` at `s = 1` gives `1 ≠ 2`; note `ExtensiveOn.smul_mem` is not invoked separately in `euler_homogeneous_one`). `intensiveResidual_apply` and `internalEnergy_fderiv_apply` carry no differentiability hypotheses. `gibbsDuhem_*` additionally require `HasDerivAt x v t`, `HasDerivAt (intensiveVariables U ∘ x) dq t`, and `x t ∈ D` (supplying an arbitrary `dq` unrelated to the intensive path breaks the identity). `freeEnergy_hasFDerivAt` takes `LocalDetailedBalance L`, differentiability of `Φ` at `x`, and the explicit partial-derivative identification `hμ : ∂Φ/∂x_i = L.muX x i` (without `hμ`, `Φ = 0` with `muX = 1` falsifies the conclusion). Nonempty linear models (`U(S, V, n) = S - 2V + ∑ n_i`) witness satisfiability.
- **`checks.strength`**: Dimension-free first-order analysis on arbitrary normed real vector spaces (no basis, convexity, or dimension bound), holding at every interior point of the extensive cone including degenerate boundary-like coordinates `(V = 0, n_i = 0)` inside `D`. `internalEnergy_fderiv_apply` expands `fderiv ℝ U x` without extensivity.
- **`boundaries`**: First-order differential identities only: no second-order thermodynamic stability, convexity of `U`, or phase rule (handled by `M2-GibbsPhaseRule`). `internalEnergy_fderiv_apply` evaluates Lean's totalized `fderiv` (defaulting to `0` at non-differentiable points such as `|S|` at `0`), so it does not certify differentiability. `freeEnergy_hasFDerivAt` consumes `hμ` as an explicit assumption and neither constructs `Φ` from kinetics nor proves integrability of `L.muX` from local detailed balance.
- **`evidence`**: Primary references: Gibbs, *On the Equilibrium of Heterogeneous Substances* (1876–1878); Callen, *Thermodynamics and an Introduction to Thermostatistics*, 2e (1985), ch. 1–3; Euler's homogeneous-function theorem. The `standard_only` axiom profile is certified by repository CI on `audited_commit` (`620b4b4ba67f82766f1aef1448e9a852e3248c7c`); both blind semantic reviews were strictly read-only source inspections without rebuilding. Reproducible axiom-audit command(s):

```bash
scripts/verify_axioms.sh --profile standard_only ChemPaperLib.Thermodynamics.GibbsDuhem \
  ChemPaperLib.Thermodynamics.GibbsDuhem.euler_homogeneous_one ChemPaperLib.Thermodynamics.GibbsDuhem.intensiveResidual_apply ChemPaperLib.Thermodynamics.GibbsDuhem.internalEnergy_fderiv_apply \
  ChemPaperLib.Thermodynamics.GibbsDuhem.euler_internalEnergy ChemPaperLib.Thermodynamics.GibbsDuhem.gibbsDuhem_intensiveResidual ChemPaperLib.Thermodynamics.GibbsDuhem.gibbsDuhem_differential \
  ChemPaperLib.Thermodynamics.GibbsDuhem.freeEnergy_hasFDerivAt
```

### SA-M2-Stoichiometry-v1

```yaml
record_id: SA-M2-Stoichiometry-v1
audit_kind: catalog_entry
entry_id: M2-Stoichiometry
module: ChemPaperLib/Foundations/Stoichiometry.lean
watched_files:
  - ChemPaperLib/Foundations/Stoichiometry.lean
  - lake-manifest.json
  - lean-toolchain
audited_commit: 620b4b4ba67f82766f1aef1448e9a852e3248c7c
scope: full_registered_decls
derived_status: current
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_2_astra: verified_faithful
verdict: verified_faithful
audited_declarations_count: 15
audited_declarations:
  - ChemPaperLib.Foundations.Stoichiometry.castRat_apply
  - ChemPaperLib.Foundations.Stoichiometry.castReal_apply
  - ChemPaperLib.Foundations.Stoichiometry.ratCastReal_castRat
  - ChemPaperLib.Foundations.Stoichiometry.stoichSubspace_eq_span_cols
  - ChemPaperLib.Foundations.Stoichiometry.mem_conservationSubspace_iff
  - ChemPaperLib.Foundations.Stoichiometry.dotProduct_eq_zero_of_mem_conservationSubspace
  - ChemPaperLib.Foundations.Stoichiometry.elementBalanced_iff_mul_eq_zero
  - ChemPaperLib.Foundations.Stoichiometry.mul_eq_zero_iff_range_le_ker
  - ChemPaperLib.Foundations.Stoichiometry.elementBalanced_iff_range_le_ker
  - ChemPaperLib.Foundations.Stoichiometry.finrank_conservationSubspace_add_rank
  - ChemPaperLib.Foundations.Stoichiometry.conservation_on_compatClass
  - ChemPaperLib.Foundations.Stoichiometry.element_conservation_on_compatClass
  - ChemPaperLib.Foundations.Stoichiometry.fullStoichMatrix_internal_flux
  - ChemPaperLib.Foundations.Stoichiometry.fullStoichMatrix_balance_blocks
  - ChemPaperLib.Foundations.Stoichiometry.openSystem_full_conservation
```

- **`checks.symbol`**: All 15 registered FQNs resolve uniquely to public theorems in `ChemPaperLib.Foundations.Stoichiometry` (no unregistered public theorems) with zero `sorry`/`axiom`/`native_decide`. `StoichMatrix`, `ElementMatrix`, and `stoichLinMap` are public `abbrev`s. `castRat_apply`, `castReal_apply`, and `ratCastReal_castRat` verify consistent `ℤ → ℚ → ℝ` casts; `stoichSubspace S = range S.mulVecLin` equals the column span (`stoichSubspace_eq_span_cols`); `conservationSubspace S = ker (Sᵀ.mulVecLin)` captures left-nullspace invariants (`mem_conservationSubspace_iff`, `dotProduct_eq_zero_of_mem_conservationSubspace`); `ElementBalanced E S ↔ E * S = 0` (`elementBalanced_iff_mul_eq_zero`) and range-in-kernel equivalence (`mul_eq_zero_iff_range_le_ker`, `elementBalanced_iff_range_le_ker`) match standard stoichiometry; `finrank_conservationSubspace_add_rank` gives `dim(ker Sᵀ) + rank S = |species|`; `conservation_on_compatClass`, `element_conservation_on_compatClass`, `fullStoichMatrix_internal_flux`, `fullStoichMatrix_balance_blocks`, and `openSystem_full_conservation` establish closed- and open-system (internal `X`, reservoir `Y`, electron `Unit`) conservation.
- **`checks.premises`**: Requires finite index types (`Fintype`) for species and reactions (elements `ε` are quantified per element without `[Fintype ε]`), plus field structure `K` for `finrank_conservationSubspace_add_rank` (no full-rank assumption on `S`). Integer matrix casts reflect zero faithfully via `exact_mod_cast`. Load-bearing counterexamples: dropping `ElementBalanced` (`E = [1, 1]`, `S = (2, -1)ᵀ`, `c = 0`, `x = S`) yields `E·x = 1 ≠ 0 = E·c`; dropping `x - c ∈ stoichSubspace` (`S = 0, E = 1, x - c = 1`) breaks element conservation; in `openSystem_full_conservation`, `fullStoichMatrix_balance_blocks` shows the assembled product `E_X S_X + E_Y S_Y + E_e s_e = 0` is required rather than individual block vanishing. Nonempty witnesses include `S = (-1, 1)ᵀ`, `E = (1, 1)` and open exchange `E_X = E_Y = 1, E_e = 0, S_X = 1, S_Y = -1`.
- **`checks.strength`**: Exact linear-algebraic and integer-arithmetic conservation laws requiring no rate law, reversibility, thermodynamics, or full-rank hypothesis; rank–nullity holds over any field `K` and charge balance enters uniformly as a signed row (`sElectron`).
- **`boundaries`**: Finite species and reaction sets only (element indices `ε` need not be finite). Compatibility classes are affine linear conditions: conservation theorems do not require nonnegative concentrations (`x, c ≥ 0`) and do not prove dynamical trajectory reachability between `c` and `x`. The element/charge matrix `E` is supplied by the caller rather than constructed from molecular formulas; the electron row is generic rather than tied to a physical charge table.
- **`evidence`**: Primary references: Aris, *Prolegomena to the Rational Analysis of Systems of Chemical Reactions* (1965); Smith & Missen, *Chemical Reaction Equilibrium Analysis* (1982); Famili & Palsson, *Biophys. J.* 85 (2003) 16–26. The `standard_only` axiom profile is certified by repository CI on `audited_commit` (`620b4b4ba67f82766f1aef1448e9a852e3248c7c`); both blind semantic reviews were strictly read-only source inspections without rebuilding. Reproducible axiom-audit command(s):

```bash
scripts/verify_axioms.sh --profile standard_only ChemPaperLib.Foundations.Stoichiometry \
  ChemPaperLib.Foundations.Stoichiometry.castRat_apply ChemPaperLib.Foundations.Stoichiometry.castReal_apply ChemPaperLib.Foundations.Stoichiometry.ratCastReal_castRat \
  ChemPaperLib.Foundations.Stoichiometry.stoichSubspace_eq_span_cols ChemPaperLib.Foundations.Stoichiometry.mem_conservationSubspace_iff ChemPaperLib.Foundations.Stoichiometry.dotProduct_eq_zero_of_mem_conservationSubspace \
  ChemPaperLib.Foundations.Stoichiometry.elementBalanced_iff_mul_eq_zero ChemPaperLib.Foundations.Stoichiometry.mul_eq_zero_iff_range_le_ker ChemPaperLib.Foundations.Stoichiometry.elementBalanced_iff_range_le_ker \
  ChemPaperLib.Foundations.Stoichiometry.finrank_conservationSubspace_add_rank ChemPaperLib.Foundations.Stoichiometry.conservation_on_compatClass ChemPaperLib.Foundations.Stoichiometry.element_conservation_on_compatClass \
  ChemPaperLib.Foundations.Stoichiometry.fullStoichMatrix_internal_flux ChemPaperLib.Foundations.Stoichiometry.fullStoichMatrix_balance_blocks ChemPaperLib.Foundations.Stoichiometry.openSystem_full_conservation
```

### SA-M4-W5-MicrocanonicalEnsemble-v1

```yaml
record_id: SA-M4-W5-MicrocanonicalEnsemble-v1
audit_kind: catalog_entry
entry_id: M4-W5-MicrocanonicalEnsemble
module: ChemPaperLib/StatisticalMechanics/MicrocanonicalEnsemble.lean
watched_files:
  - ChemPaperLib/StatisticalMechanics/MicrocanonicalEnsemble.lean
  - lake-manifest.json
  - lean-toolchain
audited_commit: 620b4b4ba67f82766f1aef1448e9a852e3248c7c
scope: full_registered_decls
derived_status: current
auditors:
  claude_opus_5_5: verified_with_caveats
  gpt_6_2_astra: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 16
audited_declarations:
  - ChemPaperLib.StatisticalMechanics.MicrocanonicalEnsemble.mem_energyShell
  - ChemPaperLib.StatisticalMechanics.MicrocanonicalEnsemble.singleton_probability
  - ChemPaperLib.StatisticalMechanics.MicrocanonicalEnsemble.probability_outside_shell
  - ChemPaperLib.StatisticalMechanics.MicrocanonicalEnsemble.equal_a_priori
  - ChemPaperLib.StatisticalMechanics.MicrocanonicalEnsemble.shell_probability_normalized
  - ChemPaperLib.StatisticalMechanics.MicrocanonicalEnsemble.boltzmann_entropy
  - ChemPaperLib.StatisticalMechanics.MicrocanonicalEnsemble.independent_probability_mul
  - ChemPaperLib.StatisticalMechanics.MicrocanonicalEnsemble.independent_entropy_add
  - ChemPaperLib.StatisticalMechanics.MicrocanonicalEnsemble.entropyProfile_hasDerivAt
  - ChemPaperLib.StatisticalMechanics.MicrocanonicalEnsemble.temperature_eq_inv_entropy_deriv
  - ChemPaperLib.StatisticalMechanics.MicrocanonicalEnsemble.temperature_pos_of_count_growth
  - ChemPaperLib.StatisticalMechanics.MicrocanonicalEnsemble.oscillator_spectrum_unbounded
  - ChemPaperLib.StatisticalMechanics.MicrocanonicalEnsemble.oscillator_shell_card
  - ChemPaperLib.StatisticalMechanics.MicrocanonicalEnsemble.oscillator_entropy_interpolation
  - ChemPaperLib.StatisticalMechanics.MicrocanonicalEnsemble.oscillator_temperature
  - ChemPaperLib.StatisticalMechanics.MicrocanonicalEnsemble.modelAssumptions_nonempty
```

- **`checks.symbol`**: All 16 registered FQNs resolve uniquely to public theorems in `ChemPaperLib.StatisticalMechanics.MicrocanonicalEnsemble` with zero `sorry`/`axiom`/`native_decide`. `energyShell` filters a finite state set by energy; `shellProbability` defines normalized counting measure `|event ∩ shell| / |shell|`, yielding `equal_a_priori`, `shell_probability_normalized`, and `boltzmann_entropy` (`-k ∑ p log p = k log |shell|`) plus product-shell multiplicativity/additivity (`independent_probability_mul`, `independent_entropy_add`). `entropyProfile k count E = k log(count E)` and `temperature = dU/dS` satisfy `entropyProfile_hasDerivAt`, `temperature_eq_inv_entropy_deriv`, and `temperature_pos_of_count_growth`, instantiated on the two-oscillator antidiagonal shell (`oscillator_shell_card` `= n + 1`, `oscillator_entropy_interpolation`, `oscillator_temperature` `= (E + 1)/k`). One additional proved public theorem, `modelAssumptions_bridge`, exists in source outside the 16 registered declarations.
- **`checks.premises`**: Discrete membership lemmas (`mem_energyShell`, `singleton_probability`, `probability_outside_shell`, `equal_a_priori`) require only membership; `shell_probability_normalized`, `boltzmann_entropy`, and `independent_entropy_add` require nonempty shell(s) (an empty shell breaks normalization by Lean's `0 / 0 = 0`, and one empty plus one 2-state shell breaks entropy additivity `0 ≠ log 2`, while `boltzmann_entropy` holds accidentally on `∅` via `Real.log 0 = 0`). `entropyProfile_hasDerivAt` needs `HasDerivAt count slope E` and `0 < count E` (`count(x) = x` at `0` breaks differentiability); `temperature_eq_inv_entropy_deriv` requires differentiability and a local inverse `U ∘ S =ᶠ id` near `E` (pointwise composition at one point fails for `S(x) = x, U = 0`); `temperature_pos_of_count_growth` adds `0 < k` and `0 < slope` (`count = exp(-E)` gives `T = -1`). `modelAssumptions_nonempty` inhabits `ModelAssumptions` via the two-oscillator witness at `level = 1, k = 1`.
- **`checks.strength`** (caveat): **Caveat**: Discrete shell probability, normalization, Boltzmann entropy, and product-shell additivity hold unconditionally on arbitrary finite nonempty shells without a thermodynamic limit; however, equal a priori probability is definitional via counting measure (not derived from ergodic/Liouville dynamics), temperature depends on a chosen smooth interpolation of discrete shell counts, and the public connecting theorem `modelAssumptions_bridge` (linking `shellEntropy`, `entropyProfile`, and `0 < temperature`) is unregistered in `formalization.yaml`.
- **`boundaries`**: Discrete counting measure only (not phase-space Liouville measure, no equivalence of ensembles, no thermodynamic limit `N → ∞`). Negative-temperature regimes are excluded by `growth : 0 < slope`. Discrete shell counts do not uniquely determine temperature: for example, `count(E) = E + 1` and `E + 1 + sin(2πE)/(4π)` coincide on every natural energy level yet yield derivatives `1` vs `3/2` at `E = 1` (`T = 2` vs `4/3` at `k = 1`). `modelAssumptions_bridge` is public in source but absent from `verified_declarations`.
- **`evidence`**: Primary references: Gibbs, *Elementary Principles in Statistical Mechanics* (1902), ch. X; Pathria & Beale, *Statistical Mechanics*, 3e, ch. 1–2. The `standard_only` axiom profile is certified by repository CI on `audited_commit` (`620b4b4ba67f82766f1aef1448e9a852e3248c7c`); both blind semantic reviews were strictly read-only source inspections without rebuilding. Reproducible axiom-audit command(s):

```bash
scripts/verify_axioms.sh --profile standard_only ChemPaperLib.StatisticalMechanics.MicrocanonicalEnsemble \
  ChemPaperLib.StatisticalMechanics.MicrocanonicalEnsemble.mem_energyShell ChemPaperLib.StatisticalMechanics.MicrocanonicalEnsemble.singleton_probability ChemPaperLib.StatisticalMechanics.MicrocanonicalEnsemble.probability_outside_shell \
  ChemPaperLib.StatisticalMechanics.MicrocanonicalEnsemble.equal_a_priori ChemPaperLib.StatisticalMechanics.MicrocanonicalEnsemble.shell_probability_normalized ChemPaperLib.StatisticalMechanics.MicrocanonicalEnsemble.boltzmann_entropy \
  ChemPaperLib.StatisticalMechanics.MicrocanonicalEnsemble.independent_probability_mul ChemPaperLib.StatisticalMechanics.MicrocanonicalEnsemble.independent_entropy_add ChemPaperLib.StatisticalMechanics.MicrocanonicalEnsemble.entropyProfile_hasDerivAt \
  ChemPaperLib.StatisticalMechanics.MicrocanonicalEnsemble.temperature_eq_inv_entropy_deriv ChemPaperLib.StatisticalMechanics.MicrocanonicalEnsemble.temperature_pos_of_count_growth ChemPaperLib.StatisticalMechanics.MicrocanonicalEnsemble.oscillator_spectrum_unbounded \
  ChemPaperLib.StatisticalMechanics.MicrocanonicalEnsemble.oscillator_shell_card ChemPaperLib.StatisticalMechanics.MicrocanonicalEnsemble.oscillator_entropy_interpolation ChemPaperLib.StatisticalMechanics.MicrocanonicalEnsemble.oscillator_temperature \
  ChemPaperLib.StatisticalMechanics.MicrocanonicalEnsemble.modelAssumptions_nonempty
```

### SA-M5-W34-ClapeyronEquation-v1

```yaml
record_id: SA-M5-W34-ClapeyronEquation-v1
audit_kind: catalog_entry
entry_id: M5-W34-ClapeyronEquation
module: ChemPaperLib/Thermodynamics/ClapeyronEquation.lean
watched_files:
  - ChemPaperLib/Thermodynamics/ClapeyronEquation.lean
  - ChemPaperLib/EnvironmentalAndGeochemistry/PhaseBoundaryClapeyron.lean
  - ChemPaperLib/Thermodynamics/ChemicalEquilibrium.lean
  - lake-manifest.json
  - lean-toolchain
audited_commit: 620b4b4ba67f82766f1aef1448e9a852e3248c7c
scope: full_registered_decls
derived_status: current
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_2_astra: verified_faithful
verdict: verified_faithful
audited_declarations_count: 15
audited_declarations:
  - ChemPaperLib.Thermodynamics.ClapeyronEquation.gibbs_molar_properties
  - ChemPaperLib.Thermodynamics.ClapeyronEquation.clapeyron
  - ChemPaperLib.Thermodynamics.ClapeyronEquation.slope_sign_of_entropy_gain
  - ChemPaperLib.Thermodynamics.ClapeyronEquation.clausiusClapeyron
  - ChemPaperLib.Thermodynamics.ClapeyronEquation.finite_volume_correction
  - ChemPaperLib.Thermodynamics.ClapeyronEquation.exact_pressure_strictMonoOn
  - ChemPaperLib.Thermodynamics.ClapeyronEquation.vapour_pressure_strictMonoOn
  - ChemPaperLib.Thermodynamics.ClapeyronEquation.boiling_temperature_order
  - ChemPaperLib.Thermodynamics.ClapeyronEquation.integrated_log_pressure
  - ChemPaperLib.Thermodynamics.ClapeyronEquation.exponential_vapour_pressure
  - ChemPaperLib.Thermodynamics.ClapeyronEquation.inverse_temperature_line
  - ChemPaperLib.Thermodynamics.ClapeyronEquation.boiling_entropy_plot
  - ChemPaperLib.Thermodynamics.ClapeyronEquation.liquid_vapour_example
  - ChemPaperLib.Thermodynamics.ClapeyronEquation.ice_like_melting_example
  - ChemPaperLib.Thermodynamics.ClapeyronEquation.constant_latent_heat_example
```

- **`checks.symbol`**: All 15 registered FQNs resolve uniquely to public theorems in `ChemPaperLib.Thermodynamics.ClapeyronEquation` (no unregistered public theorems) with zero `sorry`/`axiom`/`native_decide`. `molarEntropy = -∂g/∂T`, `molarVolume = ∂g/∂p`, `molarEnthalpy = g + T s`, and oriented phase jump `jump q = q(second) - q(first)` match standard single-component phase coexistence. `gibbs_molar_properties` recovers `(s, v, h)` from `GibbsAt`; `clapeyron` proves `Δh = T Δs` and `dp/dT = Δs/Δv = Δh/(T Δv)`; `slope_sign_of_entropy_gain` splits positive and negative `Δv` signs; `clausiusClapeyron` derives `d(ln p)/dT = Δh/(R T²)` and `d(ln p)/d(1/T) = -Δh/R`; `finite_volume_correction` establishes the exact factor `1/(1 - v_cond/v_vap)`; monotonicity (`exact_pressure_strictMonoOn`, `vapour_pressure_strictMonoOn`, `boiling_temperature_order`), constant-`L` integrated forms (`integrated_log_pressure`, `exponential_vapour_pressure`, `inverse_temperature_line`, `boiling_entropy_plot`), and three explicit realizable models (`liquid_vapour_example`, `ice_like_melting_example`, `constant_latent_heat_example`) match conventions exactly.
- **`checks.premises`**: `clapeyron` requires `CoexistenceAt` (local equal potentials near `T`, differentiability of both potentials and `p`), `0 < T`, and `Δv ≠ 0` (at a critical point `Δv = 0` or on single-point intersection `g_1 = 0, g_2 = p - 1, p(T) = T`, the coexistence derivative breaks). `clausiusClapeyron` consumes `IdealVapourAt` (`p, T, R > 0`, `p v_vap = R T`, `v_cond = 0`); `finite_volume_correction` replaces `v_cond = 0` by `0 < v_cond < v_vap` (with `Δh > 0` for the strict underestimate inequality). Integrated laws require a convex interval, `IdealVapourAt` on the interval, and constant latent heat `L` (for variable latent heat `g_1 = 0, g_2 = -T² + T ln p, p = exp T, R = 1`, `Δh = T²`, true `ln(p(2)/p(1)) = 1` vs constant-`L(1)` prediction `1/2`). Three explicit examples witness positive slope (`+1`), negative ice-like slope (`-1` on `0 < T < 3`), and `p = exp(-1/T)`.
- **`checks.strength`**: Exact first-order Clapeyron equation without ideal-vapour restriction; Clausius–Clapeyron, finite-volume correction, boiling-point ordering, and integrated exponential laws carry their exact additional physical assumptions explicitly. Note the module accurately neglects condensed (not vapour) molar volume.
- **`boundaries`**: Single non-reacting component and first-order coexistence curves only; critical points are excluded by `Δv ≠ 0`. No universal Trouton entropy constant is postulated (`boiling_entropy_plot` substitutes `Δh(a) = a Δs(a)`). Two-temperature exponential/linear `1/T` laws hold only under constant latent heat `L` over the interval.
- **`evidence`**: Primary references: Clausius, *Ann. Phys.* 155 (1850) 368–397 & 500–524; Callen, *Thermodynamics and an Introduction to Thermostatistics*, 2e (1985), ch. 9. The `standard_only` axiom profile is certified by repository CI on `audited_commit` (`620b4b4ba67f82766f1aef1448e9a852e3248c7c`); both blind semantic reviews were strictly read-only source inspections without rebuilding. Reproducible axiom-audit command(s):

```bash
scripts/verify_axioms.sh --profile standard_only ChemPaperLib.Thermodynamics.ClapeyronEquation \
  ChemPaperLib.Thermodynamics.ClapeyronEquation.gibbs_molar_properties ChemPaperLib.Thermodynamics.ClapeyronEquation.clapeyron ChemPaperLib.Thermodynamics.ClapeyronEquation.slope_sign_of_entropy_gain \
  ChemPaperLib.Thermodynamics.ClapeyronEquation.clausiusClapeyron ChemPaperLib.Thermodynamics.ClapeyronEquation.finite_volume_correction ChemPaperLib.Thermodynamics.ClapeyronEquation.exact_pressure_strictMonoOn \
  ChemPaperLib.Thermodynamics.ClapeyronEquation.vapour_pressure_strictMonoOn ChemPaperLib.Thermodynamics.ClapeyronEquation.boiling_temperature_order ChemPaperLib.Thermodynamics.ClapeyronEquation.integrated_log_pressure \
  ChemPaperLib.Thermodynamics.ClapeyronEquation.exponential_vapour_pressure ChemPaperLib.Thermodynamics.ClapeyronEquation.inverse_temperature_line ChemPaperLib.Thermodynamics.ClapeyronEquation.boiling_entropy_plot \
  ChemPaperLib.Thermodynamics.ClapeyronEquation.liquid_vapour_example ChemPaperLib.Thermodynamics.ClapeyronEquation.ice_like_melting_example ChemPaperLib.Thermodynamics.ClapeyronEquation.constant_latent_heat_example
```

### SA-M5-W34-VanTHoffEquation-v1

```yaml
record_id: SA-M5-W34-VanTHoffEquation-v1
audit_kind: catalog_entry
entry_id: M5-W34-VanTHoffEquation
module: ChemPaperLib/Thermodynamics/VanTHoffEquation.lean
watched_files:
  - ChemPaperLib/Thermodynamics/VanTHoffEquation.lean
  - ChemPaperLib/Thermodynamics/ChemicalEquilibrium.lean
  - lake-manifest.json
  - lean-toolchain
audited_commit: 620b4b4ba67f82766f1aef1448e9a852e3248c7c
scope: full_registered_decls
derived_status: current
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_2_astra: verified_faithful
verdict: verified_faithful
audited_declarations_count: 13
audited_declarations:
  - ChemPaperLib.Thermodynamics.VanTHoffEquation.logK_derivatives
  - ChemPaperLib.Thermodynamics.VanTHoffEquation.logK_derivatives_const
  - ChemPaperLib.Thermodynamics.VanTHoffEquation.endothermic_strictMono
  - ChemPaperLib.Thermodynamics.VanTHoffEquation.exothermic_strictAnti
  - ChemPaperLib.Thermodynamics.VanTHoffEquation.kirchhoff_integrated
  - ChemPaperLib.Thermodynamics.VanTHoffEquation.constant_enthalpy_integrated
  - ChemPaperLib.Thermodynamics.VanTHoffEquation.thermoneutral_constant
  - ChemPaperLib.Thermodynamics.VanTHoffEquation.constant_enthalpy_plot
  - ChemPaperLib.Thermodynamics.VanTHoffEquation.extent_quotient_strictMono
  - ChemPaperLib.Thermodynamics.VanTHoffEquation.thermal_equilibrium_extent
  - ChemPaperLib.Thermodynamics.VanTHoffEquation.endothermic_isomerization
  - ChemPaperLib.Thermodynamics.VanTHoffEquation.exothermic_isomerization
  - ChemPaperLib.Thermodynamics.VanTHoffEquation.modelAssumptions_nonempty
```

- **`checks.symbol`**: All 13 registered FQNs resolve uniquely to public theorems in `ChemPaperLib.Thermodynamics.VanTHoffEquation` (no unregistered public theorems) with zero `sorry`/`axiom`/`native_decide`. `K = exp(-(g_p - g_r)/(R T))` along fixed-pressure standard paths satisfies `logK_derivatives` (`d(ln K)/dT = ΔH/(R T²)` and `d(ln K)/d(1/T) = -ΔH/R`), `logK_derivatives_const`, `endothermic_strictMono`, `exothermic_strictAnti`, `kirchhoff_integrated` (affine `ΔH(t) = ΔH(a) + C(t - a)` adding `(C/R) ln(b/a)`), `constant_enthalpy_integrated`, `thermoneutral_constant`, `constant_enthalpy_plot` (intercept `ΔS(a)/R`), `extent_quotient_strictMono`, `thermal_equilibrium_extent`, and closed-form `A ⇌ B` witnesses `endothermic_isomerization` and `exothermic_isomerization` (`extent = K/(1 + K)`), plus `modelAssumptions_nonempty`.
- **`checks.premises`**: `ModelAssumptions` bundles `0 < R`, a convex temperature domain `D` with `0 < T` on `D`, and `GibbsAt` for product and reactant (consumed via `ChemicalEquilibrium.vanTHoff`; `R = 0` breaks division and `exp(-ΔG/(RT))`). Strict Le Chatelier monotonicity requires strict `0 < ΔH` or `ΔH < 0` on `D` (identical standard states give `ΔH = 0` and constant `K = 1`). `kirchhoff_integrated` requires affine `ΔH` on `uIcc a b ⊆ D`; constant-enthalpy formulas fail for variable `ΔH` (e.g., `ΔH = T²/2` yields true `ln(K(2)/K(1)) = 1/2` vs frozen-`H(1)` `1/4`). `extent_quotient_strictMono` requires mixed-sign stoichiometry (`∃ ν > 0` and `∃ ν < 0`) and positive moles on `(lo, hi)` (without `hG`), whereas `thermal_equilibrium_extent` requires mixed-sign stoichiometry, a positive reference inventory `href`, and `hG` matching `standardReactionGibbs` on `D`; single-sign stoichiometry degenerates the feasible extent interval. Explicit quadratic-energy and isomerization witnesses inhabit all structures.
- **`checks.strength`**: Pointwise differential van 't Hoff laws hold for arbitrary smooth temperature-dependent `ΔH(T)` at fixed pressure; integrated forms explicitly specify affine (Kirchhoff) or constant `ΔH`; `thermal_equilibrium_extent` proves a genuine unique interior Gibbs minimizer and monotone extent response.
- **`boundaries`**: Fixed reference pressure with no pressure dependence of `K`; extent-of-reaction theorems assume an ideal mole-fraction mixture (no non-ideal activity coefficients). Integrated two-temperature and linear `1/T` laws apply only under constant or affine `ΔH` over `uIcc a b`.
- **`evidence`**: Primary references: van 't Hoff, *Études de dynamique chimique* (1884); Atkins & de Paula, *Physical Chemistry*, 10e (2014), ch. 6. The `standard_only` axiom profile is certified by repository CI on `audited_commit` (`620b4b4ba67f82766f1aef1448e9a852e3248c7c`); both blind semantic reviews were strictly read-only source inspections without rebuilding. Reproducible axiom-audit command(s):

```bash
scripts/verify_axioms.sh --profile standard_only ChemPaperLib.Thermodynamics.VanTHoffEquation \
  ChemPaperLib.Thermodynamics.VanTHoffEquation.logK_derivatives ChemPaperLib.Thermodynamics.VanTHoffEquation.logK_derivatives_const ChemPaperLib.Thermodynamics.VanTHoffEquation.endothermic_strictMono \
  ChemPaperLib.Thermodynamics.VanTHoffEquation.exothermic_strictAnti ChemPaperLib.Thermodynamics.VanTHoffEquation.kirchhoff_integrated ChemPaperLib.Thermodynamics.VanTHoffEquation.constant_enthalpy_integrated \
  ChemPaperLib.Thermodynamics.VanTHoffEquation.thermoneutral_constant ChemPaperLib.Thermodynamics.VanTHoffEquation.constant_enthalpy_plot ChemPaperLib.Thermodynamics.VanTHoffEquation.extent_quotient_strictMono \
  ChemPaperLib.Thermodynamics.VanTHoffEquation.thermal_equilibrium_extent ChemPaperLib.Thermodynamics.VanTHoffEquation.endothermic_isomerization ChemPaperLib.Thermodynamics.VanTHoffEquation.exothermic_isomerization \
  ChemPaperLib.Thermodynamics.VanTHoffEquation.modelAssumptions_nonempty
```

### SA-M4-W5-DulongPetit-v1

```yaml
record_id: SA-M4-W5-DulongPetit-v1
audit_kind: catalog_entry
entry_id: M4-W5-DulongPetit
module: ChemPaperLib/MaterialsAndSolidState/DulongPetit.lean
watched_files:
  - ChemPaperLib/MaterialsAndSolidState/DulongPetit.lean
  - ChemPaperLib/Foundations/Premises.lean
  - ChemPaperLib/Foundations/Units.lean
  - ChemPaperLib/StatisticalMechanics/Equipartition.lean
  - lake-manifest.json
  - lean-toolchain
audited_commit: 620b4b4ba67f82766f1aef1448e9a852e3248c7c
scope: full_registered_decls
derived_status: current
auditors:
  claude_opus_5_5: verified_with_caveats
  gpt_6_2_astra: verified_faithful
verdict: verified_with_caveats
audited_declarations_count: 16
audited_declarations:
  - ChemPaperLib.MaterialsAndSolidState.DulongPetit.classicalMolarEnergy_gasConstant
  - ChemPaperLib.MaterialsAndSolidState.DulongPetit.dulongPetit_molar_heat_capacity
  - ChemPaperLib.MaterialsAndSolidState.DulongPetit.modePartition_eq_tsum
  - ChemPaperLib.MaterialsAndSolidState.DulongPetit.modeMeanEnergy_eq_neg_deriv_log_partition
  - ChemPaperLib.MaterialsAndSolidState.DulongPetit.hasDerivAt_modeMeanEnergy
  - ChemPaperLib.MaterialsAndSolidState.DulongPetit.einsteinFactor_lt_one
  - ChemPaperLib.MaterialsAndSolidState.DulongPetit.molarEinstein_lt_dulongPetit
  - ChemPaperLib.MaterialsAndSolidState.DulongPetit.molarEinstein_tendsto_dulongPetit
  - ChemPaperLib.MaterialsAndSolidState.DulongPetit.molarEinstein_tendsto_zero
  - ChemPaperLib.MaterialsAndSolidState.DulongPetit.molarPhonon_lt_dulongPetit
  - ChemPaperLib.MaterialsAndSolidState.DulongPetit.molarPhonon_tendsto_dulongPetit
  - ChemPaperLib.MaterialsAndSolidState.DulongPetit.molarPhonon_tendsto_zero
  - ChemPaperLib.MaterialsAndSolidState.DulongPetit.debyeMolarHeatCapacity_lt_dulongPetit
  - ChemPaperLib.MaterialsAndSolidState.DulongPetit.debyeMolarHeatCapacity_tendsto_dulongPetit
  - ChemPaperLib.MaterialsAndSolidState.DulongPetit.debyeMolarHeatCapacity_tendsto_zero
  - ChemPaperLib.MaterialsAndSolidState.DulongPetit.modelAssumptions_nonempty
```

- **`checks.symbol`**: All 16 registered FQNs resolve uniquely to public theorems in `ChemPaperLib.MaterialsAndSolidState.DulongPetit` with zero `sorry`/`axiom`/`native_decide`. Classical 6-DOF harmonic equipartition (`dofSumEnergy kB T 6 = 3 k_B T`) and `gasConstant_value_eq` (`R = N_A k_B`) yield `classicalMolarEnergy_gasConstant` (`3 R T`) and `dulongPetit_molar_heat_capacity` (`C_V = 3 R`). Quantum harmonic mode partition (`modePartition_eq_tsum`), `modeMeanEnergy_eq_neg_deriv_log_partition`, `hasDerivAt_modeMeanEnergy`, and `einsteinFactor_lt_one` (`< 1` for `x > 0`) feed strict sub-classical bounds (`< 3 R`), `T → +∞` limits (`→ 3 R`), and `T → 0⁺` vanishing (`→ 0`) for Einstein, three-branch phonon, and Debye-density (`debyeDensity = 9 n θ²/θ_D³` on `[0, θ_D]`) molar heat capacities, plus `modelAssumptions_nonempty`. One additional proved public theorem, `modelAssumptions_bridge`, exists in source outside the 16 registered declarations.
- **`checks.premises`**: Classical theorems consume `0 < T` and positive SI constants from `Foundations.Units`; `modePartition_eq_tsum` and `einsteinFactor_lt_one` consume `0 < x` (`x < 0` diverges the geometric series; at `x = 0`, Lean evaluates the factor to `0` while the right limit is `1`); Einstein, phonon, and Debye bounds/limits require strictly positive characteristic temperatures (`0 < θ`, `0 < θ_i`, `0 < θ_D`) and fixed spectra (`θ = 0` collapses molar Einstein heat capacity to `0`, breaking the `3 R` high-`T` limit; a temperature-tracked `θ = T` freezes the factor at `e/(e - 1)² < 1`). Debye limits use dominated convergence against `debyeDensity N_A θ_D θ · k_B`. `modelAssumptions_nonempty` inhabits `ModelAssumptions` at `atoms = kB = θ = T = 1`.
- **`checks.strength`** (caveat): **Caveat**: Classical `3 R` is genuinely derived from Gaussian phase-space equipartition rather than postulated, and strict sub-classicality plus both `T → +∞` (`3 R`) and `T → 0⁺` (`0`) limits are proved across Einstein, 3-branch phonon, and Debye models. However, (i) the public proved theorem `modelAssumptions_bridge` is unregistered in `formalization.yaml`, (ii) the module header cites `oscillatorEnergy_eq`, which is `private`, and (iii) the Debye low-temperature theorem proves vanishing (`→ 0`) only—no `T³` scaling law or coefficient is claimed or proved.
- **`boundaries`**: Independent harmonic fixed-frequency modes only; excludes anharmonicity, electronic heat capacity, lattice expansion (`C_p - C_V`), and Debye `T³` low-temperature asymptotics. `ModelAssumptions.atoms` is a positive real scalar while molar theorems use fixed SI `avogadroConstant` and `boltzmannConstant` from `Foundations.Units`. `modelAssumptions_bridge` is public in source but absent from `verified_declarations`.
- **`evidence`**: Primary references: Petit & Dulong (1819); Einstein, *Ann. Phys.* 327 (1907) 180–190; Debye, *Ann. Phys.* 344 (1912) 789–839; Kittel & Kroemer, *Thermal Physics*, 2e, ch. 2–5. The `standard_only` axiom profile is certified by repository CI on `audited_commit` (`620b4b4ba67f82766f1aef1448e9a852e3248c7c`); both blind semantic reviews were strictly read-only source inspections without rebuilding. Reproducible axiom-audit command(s):

```bash
scripts/verify_axioms.sh --profile standard_only ChemPaperLib.MaterialsAndSolidState.DulongPetit \
  ChemPaperLib.MaterialsAndSolidState.DulongPetit.classicalMolarEnergy_gasConstant ChemPaperLib.MaterialsAndSolidState.DulongPetit.dulongPetit_molar_heat_capacity ChemPaperLib.MaterialsAndSolidState.DulongPetit.modePartition_eq_tsum \
  ChemPaperLib.MaterialsAndSolidState.DulongPetit.modeMeanEnergy_eq_neg_deriv_log_partition ChemPaperLib.MaterialsAndSolidState.DulongPetit.hasDerivAt_modeMeanEnergy ChemPaperLib.MaterialsAndSolidState.DulongPetit.einsteinFactor_lt_one \
  ChemPaperLib.MaterialsAndSolidState.DulongPetit.molarEinstein_lt_dulongPetit ChemPaperLib.MaterialsAndSolidState.DulongPetit.molarEinstein_tendsto_dulongPetit ChemPaperLib.MaterialsAndSolidState.DulongPetit.molarEinstein_tendsto_zero \
  ChemPaperLib.MaterialsAndSolidState.DulongPetit.molarPhonon_lt_dulongPetit ChemPaperLib.MaterialsAndSolidState.DulongPetit.molarPhonon_tendsto_dulongPetit ChemPaperLib.MaterialsAndSolidState.DulongPetit.molarPhonon_tendsto_zero \
  ChemPaperLib.MaterialsAndSolidState.DulongPetit.debyeMolarHeatCapacity_lt_dulongPetit ChemPaperLib.MaterialsAndSolidState.DulongPetit.debyeMolarHeatCapacity_tendsto_dulongPetit ChemPaperLib.MaterialsAndSolidState.DulongPetit.debyeMolarHeatCapacity_tendsto_zero \
  ChemPaperLib.MaterialsAndSolidState.DulongPetit.modelAssumptions_nonempty
```

### SA-M4-W10-OsmoticVirial-v1

```yaml
record_id: SA-M4-W10-OsmoticVirial-v1
audit_kind: catalog_entry
entry_id: M4-W10-OsmoticVirial
module: ChemPaperLib/PolymerAndSoftMatter/OsmoticVirial.lean
watched_files:
  - ChemPaperLib/PolymerAndSoftMatter/OsmoticVirial.lean
  - ChemPaperLib/Foundations/Premises.lean
  - ChemPaperLib/PolymerAndSoftMatter/FloryHuggins.lean
  - lake-manifest.json
  - lean-toolchain
audited_commit: 620b4b4ba67f82766f1aef1448e9a852e3248c7c
scope: full_registered_decls
derived_status: current
auditors:
  claude_opus_5_5: verified_with_caveats
  gpt_6_2_astra: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 16
audited_declarations:
  - ChemPaperLib.PolymerAndSoftMatter.OsmoticVirial.solventPotential_eq_freeEnergy_sub
  - ChemPaperLib.PolymerAndSoftMatter.OsmoticVirial.solventPotential_hasDerivAt_totalFreeEnergy
  - ChemPaperLib.PolymerAndSoftMatter.OsmoticVirial.osmoticPressure_eq_iff_equilibrium
  - ChemPaperLib.PolymerAndSoftMatter.OsmoticVirial.osmoticPressure_zero
  - ChemPaperLib.PolymerAndSoftMatter.OsmoticVirial.logTail_abs_le
  - ChemPaperLib.PolymerAndSoftMatter.OsmoticVirial.osmoticPressure_virial
  - ChemPaperLib.PolymerAndSoftMatter.OsmoticVirial.osmoticPressure_virial_factored
  - ChemPaperLib.PolymerAndSoftMatter.OsmoticVirial.osmoticPressure_remainder_bound
  - ChemPaperLib.PolymerAndSoftMatter.OsmoticVirial.secondVirial_pos_iff
  - ChemPaperLib.PolymerAndSoftMatter.OsmoticVirial.secondVirial_zero_iff
  - ChemPaperLib.PolymerAndSoftMatter.OsmoticVirial.secondVirial_neg_iff
  - ChemPaperLib.PolymerAndSoftMatter.OsmoticVirial.idealPressure_strictMono
  - ChemPaperLib.PolymerAndSoftMatter.OsmoticVirial.osmoticPressure_hasDerivAt_zero
  - ChemPaperLib.PolymerAndSoftMatter.OsmoticVirial.reducedPressure_tendsto_inv_molarMass
  - ChemPaperLib.PolymerAndSoftMatter.OsmoticVirial.osmoticPressure_div_ideal_tendsto_one
  - ChemPaperLib.PolymerAndSoftMatter.OsmoticVirial.modelAssumptions_nonempty
```

- **`checks.symbol`**: All 16 registered FQNs resolve uniquely to public theorems in `ChemPaperLib.PolymerAndSoftMatter.OsmoticVirial` with zero `sorry`/`axiom`/`native_decide`. `chainSites = v̄ M_n / V_1`, `solventPotential N χ φ = log(1 - φ) + (1 - 1/N) φ + χ φ²` (identified with `f - φ f'` of `FloryHuggins` via `solventPotential_eq_freeEnergy_sub` and `solventPotential_hasDerivAt_totalFreeEnergy`), `osmoticPressure = -(R T / V_1) · solventPotential`, `idealPressure = R T c / M_n`, and mass-concentration second virial coefficient `secondVirial = v̄²(1/2 - χ)/V_1` match Flory's polymer osmotic-pressure conventions. `osmoticPressure_virial`, `osmoticPressure_virial_factored`, `logTail_abs_le`, `osmoticPressure_remainder_bound`, `secondVirial_{pos,zero,neg}_iff`, `idealPressure_strictMono`, `osmoticPressure_hasDerivAt_zero`, `reducedPressure_tendsto_inv_molarMass`, `osmoticPressure_div_ideal_tendsto_one`, and `modelAssumptions_nonempty` all match standard statements. One additional proved public theorem, `modelAssumptions_bridge`, exists in source outside the 16 registered declarations.
- **`checks.premises`**: `solventPotential_*` require `0 < N` and `φ ∈ (0, 1)` (outside `(0, 1)`, `Real.log` totalization invalidates the derivative identity); `osmoticPressure_virial` is an exact algebraic identity for all real `c` using nonzero `v̄, M_n, V_1`; `osmoticPressure_virial_factored` requires `0 < c`; `logTail_abs_le` requires `|φ| < 1` and `osmoticPressure_remainder_bound` requires `0 ≤ c` and `v̄ c < 1` (at `φ = 1`, `logTail = -3/2` while the RHS totalizes to `0`; at `φ = 3/2`, the RHS is negative). `secondVirial_*_iff` need only positive `v̄, V_1` (`v̄ = 0` forces `A_2 = 0` for all `χ`); dilute right-limits require `0 < R, T, M_n, V_1, v̄`. `modelAssumptions_nonempty` inhabits `ModelAssumptions` (extending `ThermalState`) at `R = T = M_n = V_1 = v̄ = 1, χ = 0`.
- **`checks.strength`** (caveat): **Caveat**: The virial decomposition, remainder bound on `0 ≤ φ < 1`, `A_2` sign trichotomy at `χ = 1/2`, and both `c → 0⁺` van 't Hoff limits are proved cleanly; however, (i) the public proved theorem `modelAssumptions_bridge` is unregistered in `formalization.yaml`, (ii) `osmoticPressure_eq_iff_equilibrium` is an algebraic rearrangement of the definition (`V_1 ≠ 0`) rather than an independent thermodynamic derivation, and (iii) strict monotonicity is registered only for `idealPressure`—not total `osmoticPressure` (at unit parameters and `χ = 3`, `Π'(1/2) = -1 < 0`).
- **`boundaries`**: Incompressible binary Flory–Huggins lattice with constant `χ` and constant partial specific volume `v̄` (no ternary interactions, polydispersity, or polyelectrolytes); `secondVirial` is mass-concentration `A_2`, not number-concentration `B_2`. Algebraic decomposition holds over all `ℝ`, but error control is restricted to `0 ≤ v̄ c < 1` (`Real.log` totalizes outside `φ < 1`). `modelAssumptions_bridge` is public but unregistered.
- **`evidence`**: Primary references: Huggins, *Ann. N.Y. Acad. Sci.* 43 (1942) 1–32; Flory, *Principles of Polymer Chemistry* (1953), ch. XII. The `standard_only` axiom profile is certified by repository CI on `audited_commit` (`620b4b4ba67f82766f1aef1448e9a852e3248c7c`); both blind semantic reviews were strictly read-only source inspections without rebuilding. Reproducible axiom-audit command(s):

```bash
scripts/verify_axioms.sh --profile standard_only ChemPaperLib.PolymerAndSoftMatter.OsmoticVirial \
  ChemPaperLib.PolymerAndSoftMatter.OsmoticVirial.solventPotential_eq_freeEnergy_sub ChemPaperLib.PolymerAndSoftMatter.OsmoticVirial.solventPotential_hasDerivAt_totalFreeEnergy ChemPaperLib.PolymerAndSoftMatter.OsmoticVirial.osmoticPressure_eq_iff_equilibrium \
  ChemPaperLib.PolymerAndSoftMatter.OsmoticVirial.osmoticPressure_zero ChemPaperLib.PolymerAndSoftMatter.OsmoticVirial.logTail_abs_le ChemPaperLib.PolymerAndSoftMatter.OsmoticVirial.osmoticPressure_virial \
  ChemPaperLib.PolymerAndSoftMatter.OsmoticVirial.osmoticPressure_virial_factored ChemPaperLib.PolymerAndSoftMatter.OsmoticVirial.osmoticPressure_remainder_bound ChemPaperLib.PolymerAndSoftMatter.OsmoticVirial.secondVirial_pos_iff \
  ChemPaperLib.PolymerAndSoftMatter.OsmoticVirial.secondVirial_zero_iff ChemPaperLib.PolymerAndSoftMatter.OsmoticVirial.secondVirial_neg_iff ChemPaperLib.PolymerAndSoftMatter.OsmoticVirial.idealPressure_strictMono \
  ChemPaperLib.PolymerAndSoftMatter.OsmoticVirial.osmoticPressure_hasDerivAt_zero ChemPaperLib.PolymerAndSoftMatter.OsmoticVirial.reducedPressure_tendsto_inv_molarMass ChemPaperLib.PolymerAndSoftMatter.OsmoticVirial.osmoticPressure_div_ideal_tendsto_one \
  ChemPaperLib.PolymerAndSoftMatter.OsmoticVirial.modelAssumptions_nonempty
```

### SA-M3-FloryHuggins-v1

```yaml
record_id: SA-M3-FloryHuggins-v1
audit_kind: catalog_entry
entry_id: M3-FloryHuggins
module: ChemPaperLib/PolymerAndSoftMatter/FloryHuggins.lean
watched_files:
  - ChemPaperLib/PolymerAndSoftMatter/FloryHuggins.lean
  - ChemPaperLib/Foundations/JensenConvexity.lean
  - lake-manifest.json
  - lean-toolchain
audited_commit: 620b4b4ba67f82766f1aef1448e9a852e3248c7c
scope: full_registered_decls
derived_status: current
auditors:
  claude_opus_5_5: verified_with_caveats
  gpt_6_2_astra: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 24
audited_declarations:
  - ChemPaperLib.PolymerAndSoftMatter.FloryHuggins.hasDerivAt_fhFreeEnergy
  - ChemPaperLib.PolymerAndSoftMatter.FloryHuggins.hasDerivAt_fhDeriv1
  - ChemPaperLib.PolymerAndSoftMatter.FloryHuggins.hasDerivAt_fhDeriv2
  - ChemPaperLib.PolymerAndSoftMatter.FloryHuggins.fhDeriv2_nonneg_iff
  - ChemPaperLib.PolymerAndSoftMatter.FloryHuggins.fhDeriv2_pos_iff
  - ChemPaperLib.PolymerAndSoftMatter.FloryHuggins.fhDeriv2_neg_iff
  - ChemPaperLib.PolymerAndSoftMatter.FloryHuggins.phiCrit_mem_Ioo
  - ChemPaperLib.PolymerAndSoftMatter.FloryHuggins.chiSpinodal_sub_chiCrit
  - ChemPaperLib.PolymerAndSoftMatter.FloryHuggins.chiCrit_le_chiSpinodal
  - ChemPaperLib.PolymerAndSoftMatter.FloryHuggins.chiSpinodal_eq_chiCrit_iff
  - ChemPaperLib.PolymerAndSoftMatter.FloryHuggins.fhDeriv3_phiCrit
  - ChemPaperLib.PolymerAndSoftMatter.FloryHuggins.phiCrit_one
  - ChemPaperLib.PolymerAndSoftMatter.FloryHuggins.chiCrit_one
  - ChemPaperLib.PolymerAndSoftMatter.FloryHuggins.convexOn_fhFreeEnergy_of_le_chiCrit
  - ChemPaperLib.PolymerAndSoftMatter.FloryHuggins.strictConvexOn_fhFreeEnergy_of_lt_chiCrit
  - ChemPaperLib.PolymerAndSoftMatter.FloryHuggins.exists_spinodal_interval_of_chiCrit_lt
  - ChemPaperLib.PolymerAndSoftMatter.FloryHuggins.lattice_contact_enthalpy_per_site
  - ChemPaperLib.PolymerAndSoftMatter.FloryHuggins.floryMeanField_ratio_eq
  - ChemPaperLib.PolymerAndSoftMatter.FloryHuggins.stirling_log_choose_per_site_tendsto
  - ChemPaperLib.PolymerAndSoftMatter.FloryHuggins.floryHuggins_combinatorial_entropy_tendsto
  - ChemPaperLib.PolymerAndSoftMatter.FloryHuggins.floryHuggins_freeEnergy_thermodynamic_limit
  - ChemPaperLib.PolymerAndSoftMatter.FloryHuggins.singlePhase_unique_min_of_lt_chiCrit
  - ChemPaperLib.PolymerAndSoftMatter.FloryHuggins.commonTangent_requires_supercritical_chi
  - ChemPaperLib.PolymerAndSoftMatter.FloryHuggins.firstPrinciples_floryHuggins_witness
```

- **`checks.symbol`**: All 24 registered FQNs resolve uniquely to public theorems in `ChemPaperLib.PolymerAndSoftMatter.FloryHuggins` (no unregistered public theorems; `fhFreeEnergy`/`fhDeriv1–3` are public `abbrev`s of `mixingFreeEnergy*`) with zero `sorry`/`axiom`/`native_decide`. `mixingFreeEnergy N χ φ = (φ/N) log φ + (1 - φ) log(1 - φ) + χ φ(1 - φ)` (in `k_B T` units per lattice site), derivatives `fhDeriv1–3`, spinodal `chiSpinodal = ½(1/(Nφ) + 1/(1 - φ))`, and unique critical consolute point `phiCrit = 1/(1 + √N)`, `chiCrit = ½(1 + 1/√N)²` (`fhDeriv3_phiCrit = 0`, `N = 1` specialization `(1/2, 2)`) match standard Flory–Huggins theory, together with convexity (`χ ≤ χ_c`), strict convexity (`χ < χ_c`), supercritical spinodal interval (`χ > χ_c`), Stirling thermodynamic-limit entropy and free-energy convergence, `singlePhase_unique_min_of_lt_chiCrit`, `commonTangent_requires_supercritical_chi`, and `firstPrinciples_floryHuggins_witness`.
- **`checks.premises`**: Derivative identities require `0 < N` and `φ ∈ (0, 1)` (endpoint logarithms are singular); `fhDeriv2_*_iff` are unconditional algebraic equivalences; critical-point identities require `0 < N` (`N = 0` gives `phiCrit = 1`, `φ = 2` breaks `chiCrit_le_chiSpinodal`); convexity and spinodal-interval theorems take `N ≥ 1` (used for `N > 0`) and `χ ≤ χ_c` / `χ < χ_c` / `χ > χ_c` (at `N = 1, χ = 3`, curvature at `1/2` is `-2`; at `χ = 2`, no negative curvature exists). The finite-lattice ratio `floryMeanField_ratio_eq` requires `0 < N, np, cEff` while allowing `ns = 0` (`cEff = 0` falsifies it); the Stirling thermodynamic-limit theorems require strictly positive `N, n_s0, n_p0, cEff`. Equal-slope premise is nonvacuous (e.g., `N = 1, χ = 2 ln 3` gives `f'(1/4) = f'(3/4) = 0`).
- **`checks.strength`** (caveat): **Caveat**: The continuum Flory–Huggins functional, spinodal minimum `(φ_c, χ_c)`, subcritical convexity, supercritical spinodal instability, and thermodynamic-limit convergence are proved faithfully; however, (i) the finite-lattice combinatorial weight (`floryMeanField_ratio_eq`) uses a documented vacancy-update mean-field variant whose finite-`M` counts differ from Flory's original fixed-vacancy counting (`2` vs `3/2` for one dimer plus one solvent site, agreeing in the thermodynamic limit), (ii) `commonTangent_requires_supercritical_chi` proves only that equal first derivatives at two distinct interior points force `χ_c < χ` (not binodal existence or equal-secant common-tangent construction; equal slopes alone do not yield a common tangent, e.g. `x³ - x` at `±1`), and (iii) `singlePhase_unique_min_of_lt_chiCrit` proves uniqueness (at most one), not existence.
- **`boundaries`**: Incompressible binary mean-field lattice with random-mixing contact enthalpy (`lattice_contact_enthalpy_per_site` encodes random-mixing contact frequencies by definition); excludes chain correlations/self-avoiding walks, polydispersity, multicomponent mixtures, and binodal phase-coexistence construction.
- **`evidence`**: Primary references: Huggins, *J. Chem. Phys.* 9 (1941) 440; Flory, *J. Chem. Phys.* 10 (1942) 51–61; de Gennes, *Scaling Concepts in Polymer Physics* (1979), ch. III. The `standard_only` axiom profile is certified by repository CI on `audited_commit` (`620b4b4ba67f82766f1aef1448e9a852e3248c7c`); both blind semantic reviews were strictly read-only source inspections without rebuilding. Reproducible axiom-audit command(s):

```bash
scripts/verify_axioms.sh --profile standard_only ChemPaperLib.PolymerAndSoftMatter.FloryHuggins \
  ChemPaperLib.PolymerAndSoftMatter.FloryHuggins.hasDerivAt_fhFreeEnergy ChemPaperLib.PolymerAndSoftMatter.FloryHuggins.hasDerivAt_fhDeriv1 ChemPaperLib.PolymerAndSoftMatter.FloryHuggins.hasDerivAt_fhDeriv2 \
  ChemPaperLib.PolymerAndSoftMatter.FloryHuggins.fhDeriv2_nonneg_iff ChemPaperLib.PolymerAndSoftMatter.FloryHuggins.fhDeriv2_pos_iff ChemPaperLib.PolymerAndSoftMatter.FloryHuggins.fhDeriv2_neg_iff \
  ChemPaperLib.PolymerAndSoftMatter.FloryHuggins.phiCrit_mem_Ioo ChemPaperLib.PolymerAndSoftMatter.FloryHuggins.chiSpinodal_sub_chiCrit ChemPaperLib.PolymerAndSoftMatter.FloryHuggins.chiCrit_le_chiSpinodal \
  ChemPaperLib.PolymerAndSoftMatter.FloryHuggins.chiSpinodal_eq_chiCrit_iff ChemPaperLib.PolymerAndSoftMatter.FloryHuggins.fhDeriv3_phiCrit ChemPaperLib.PolymerAndSoftMatter.FloryHuggins.phiCrit_one \
  ChemPaperLib.PolymerAndSoftMatter.FloryHuggins.chiCrit_one ChemPaperLib.PolymerAndSoftMatter.FloryHuggins.convexOn_fhFreeEnergy_of_le_chiCrit ChemPaperLib.PolymerAndSoftMatter.FloryHuggins.strictConvexOn_fhFreeEnergy_of_lt_chiCrit \
  ChemPaperLib.PolymerAndSoftMatter.FloryHuggins.exists_spinodal_interval_of_chiCrit_lt ChemPaperLib.PolymerAndSoftMatter.FloryHuggins.lattice_contact_enthalpy_per_site ChemPaperLib.PolymerAndSoftMatter.FloryHuggins.floryMeanField_ratio_eq \
  ChemPaperLib.PolymerAndSoftMatter.FloryHuggins.stirling_log_choose_per_site_tendsto ChemPaperLib.PolymerAndSoftMatter.FloryHuggins.floryHuggins_combinatorial_entropy_tendsto ChemPaperLib.PolymerAndSoftMatter.FloryHuggins.floryHuggins_freeEnergy_thermodynamic_limit \
  ChemPaperLib.PolymerAndSoftMatter.FloryHuggins.singlePhase_unique_min_of_lt_chiCrit ChemPaperLib.PolymerAndSoftMatter.FloryHuggins.commonTangent_requires_supercritical_chi ChemPaperLib.PolymerAndSoftMatter.FloryHuggins.firstPrinciples_floryHuggins_witness
```

### SA-M4-W16-TransitionStateTheory-v1

```yaml
record_id: SA-M4-W16-TransitionStateTheory-v1
audit_kind: catalog_entry
entry_id: M4-W16-TransitionStateTheory
module: ChemPaperLib/Kinetics/TransitionStateTheory.lean
watched_files:
  - ChemPaperLib/Kinetics/TransitionStateTheory.lean
  - ChemPaperLib/Foundations/Premises.lean
  - ChemPaperLib/Kinetics/CollisionTheory.lean
  - lake-manifest.json
  - lean-toolchain
audited_commit: 620b4b4ba67f82766f1aef1448e9a852e3248c7c
scope: full_registered_decls
derived_status: current
auditors:
  claude_opus_5_5: verified_with_caveats
  gpt_6_2_astra: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 15
audited_declarations:
  - ChemPaperLib.Kinetics.TransitionStateTheory.normalFlux_eq
  - ChemPaperLib.Kinetics.TransitionStateTheory.surfaceRate_eq_partition
  - ChemPaperLib.Kinetics.TransitionStateTheory.partitionRate_unit_condition
  - ChemPaperLib.Kinetics.TransitionStateTheory.surfaceRate_eq_eyring
  - ChemPaperLib.Kinetics.TransitionStateTheory.activationGibbs_decomposition
  - ChemPaperLib.Kinetics.TransitionStateTheory.eyringPlot_affine_iff
  - ChemPaperLib.Kinetics.TransitionStateTheory.eyringPlot_hasDerivAt
  - ChemPaperLib.Kinetics.TransitionStateTheory.activationEntropy_from_intercept
  - ChemPaperLib.Kinetics.TransitionStateTheory.transmission_entropy_counterexample
  - ChemPaperLib.Kinetics.TransitionStateTheory.variableBarrier_nonaffine
  - ChemPaperLib.Kinetics.TransitionStateTheory.apparentActivationEnergy_eq
  - ChemPaperLib.Kinetics.TransitionStateTheory.collisionRate_eq_iff
  - ChemPaperLib.Kinetics.TransitionStateTheory.microscopicReversibility
  - ChemPaperLib.Kinetics.TransitionStateTheory.detailedBalance_iff
  - ChemPaperLib.Kinetics.TransitionStateTheory.modelAssumptions_nonempty
```

- **`checks.symbol`**: All 15 registered FQNs resolve uniquely to public theorems in `ChemPaperLib.Kinetics.TransitionStateTheory` with zero `sorry`/`axiom`/`native_decide`. `normalFlux = ∫₀^∞ (p/m) exp(-p²/(2 m k_B T)) dp = k_B T` (`normalFlux_eq`), `surfaceRate = κ q‡ normalFlux / (h q)` via quasi-equilibrium (`surfaceRate_eq_partition`, `partitionRate_unit_condition`), `activationGibbs = -R T log(q‡/q)` (`surfaceRate_eq_eyring`), `activationGibbs_decomposition`, Eyring-plot affine/tangent identities (`eyringPlot_affine_iff`, `eyringPlot_hasDerivAt`, `activationEntropy_from_intercept`), non-identifiability and non-affinity witnesses (`transmission_entropy_counterexample`, `variableBarrier_nonaffine`), `apparentActivationEnergy_eq` (`E_a = ΔH‡ + R T`), `collisionRate_eq_iff`, `microscopicReversibility`, `detailedBalance_iff`, and `modelAssumptions_nonempty` match Eyring transition-state theory. One additional proved public theorem, `modelAssumptions_bridge`, exists in source outside the 15 registered declarations.
- **`checks.premises`**: `normalFlux_eq` requires `0 < k_B, T, m` (`m = 0` collapses the integrand to `0` by Lean division); `surfaceRate_eq_partition` relies on `ModelAssumptions` including `quasiEquilibrium : surface · q_R = reactant · q‡` (without quasi-equilibrium, surface population is decoupled from `q‡/q`); `partitionRate_unit_condition` proves `rate = ideal ↔ κ = 1` and `rate < ideal ↔ κ < 1` (requiring `0 < qSurface`); `activationGibbs_decomposition` takes the explicit factorization `q‡/q = exp(ΔS‡/R) exp(-ΔH‡/(RT))` as input; `eyringPlot_affine_iff` requires positive prefactor `κ k_B / h` and `0 < R, x` (no derivative hypothesis), whereas `eyringPlot_hasDerivAt` and `activationEntropy_from_intercept` additionally require `HasDerivAt G (-S) x⁻¹`; `microscopicReversibility` requires positive shared prefactor and `0 < T` (`κ = 0` zeroes the ratio, with no activity parameter `a`), whereas `detailedBalance_iff` additionally requires `0 < a` (`a = b = 0` gives equal zero flux without the activity ratio); `collisionRate_eq_iff` matches Boltzmann factors under `R = N k_B, H = N E` (`0 < k_B, T, N, m`, `0 ≤ E`, without requiring positivity of `κ, h, σ, n`). `modelAssumptions_nonempty` witnesses `κ = 1/2` (rate `1/2` vs ideal `1`).
- **`checks.strength`** (caveat): **Caveat**: The Eyring rate law is derived from a genuine half-line Gaussian flux integral plus quasi-equilibrium, and `transmission_entropy_counterexample` (`(κ, ΔS‡) = (e⁻¹, 1)` vs `(1, 0)`) proves an exact no-go result on separating `κ` from `ΔS‡` via Eyring-plot intercepts alone. However, (i) the public proved theorem `modelAssumptions_bridge` (packaging `0 ≤ rate ≤ ideal` via `0 ≤ κ ≤ 1`) is unregistered in `formalization.yaml`, (ii) exact partition-rate equality holds only at unit transmission `κ = 1` under explicit quasi-equilibrium, and (iii) `activationGibbs_decomposition` assumes the exponential factorization of `q‡/q`.
- **`boundaries`**: Classical separable reaction coordinate with scalar transmission `κ ∈ [0, 1]`; excludes quantum tunneling, dynamical recrossing beyond scalar `κ`, and temperature-dependent standard-state volume corrections in `E_a = ΔH‡ + R T`. `microscopicReversibility` assumes shared saddle point and identical forward/reverse prefactors (`κ_f = 1/2, κ_r = 1` at equal energies violates it). `κ = 0` is outside logarithmic Eyring-plot interpretation. `modelAssumptions_bridge` is public in source but unregistered.
- **`evidence`**: Primary references: Eyring, *J. Chem. Phys.* 3 (1935) 107–115; Laidler & King, *J. Phys. Chem.* 87 (1983) 2657–2664. The `standard_only` axiom profile is certified by repository CI on `audited_commit` (`620b4b4ba67f82766f1aef1448e9a852e3248c7c`); both blind semantic reviews were strictly read-only source inspections without rebuilding. Reproducible axiom-audit command(s):

```bash
scripts/verify_axioms.sh --profile standard_only ChemPaperLib.Kinetics.TransitionStateTheory \
  ChemPaperLib.Kinetics.TransitionStateTheory.normalFlux_eq ChemPaperLib.Kinetics.TransitionStateTheory.surfaceRate_eq_partition ChemPaperLib.Kinetics.TransitionStateTheory.partitionRate_unit_condition \
  ChemPaperLib.Kinetics.TransitionStateTheory.surfaceRate_eq_eyring ChemPaperLib.Kinetics.TransitionStateTheory.activationGibbs_decomposition ChemPaperLib.Kinetics.TransitionStateTheory.eyringPlot_affine_iff \
  ChemPaperLib.Kinetics.TransitionStateTheory.eyringPlot_hasDerivAt ChemPaperLib.Kinetics.TransitionStateTheory.activationEntropy_from_intercept ChemPaperLib.Kinetics.TransitionStateTheory.transmission_entropy_counterexample \
  ChemPaperLib.Kinetics.TransitionStateTheory.variableBarrier_nonaffine ChemPaperLib.Kinetics.TransitionStateTheory.apparentActivationEnergy_eq ChemPaperLib.Kinetics.TransitionStateTheory.collisionRate_eq_iff \
  ChemPaperLib.Kinetics.TransitionStateTheory.microscopicReversibility ChemPaperLib.Kinetics.TransitionStateTheory.detailedBalance_iff ChemPaperLib.Kinetics.TransitionStateTheory.modelAssumptions_nonempty
```

### SA-M5-W33-DetailedBalance-v1

```yaml
record_id: SA-M5-W33-DetailedBalance-v1
audit_kind: catalog_entry
entry_id: M5-W33-DetailedBalance
module: ChemPaperLib/Kinetics/DetailedBalance.lean
watched_files:
  - ChemPaperLib/Kinetics/DetailedBalance.lean
  - ChemPaperLib/Dynamics/DetailedBalance.lean
  - ChemPaperLib/Kinetics/EquilibriumFromKinetics.lean
  - lake-manifest.json
  - lean-toolchain
audited_commit: 620b4b4ba67f82766f1aef1448e9a852e3248c7c
scope: full_registered_decls
derived_status: current
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_2_astra: verified_faithful
verdict: verified_faithful
audited_declarations_count: 19
audited_declarations:
  - ChemPaperLib.Kinetics.DetailedBalance.balanced_iff_directedChannels
  - ChemPaperLib.Kinetics.DetailedBalance.velocity_eq_massActionVF
  - ChemPaperLib.Kinetics.DetailedBalance.balanced_iff_log
  - ChemPaperLib.Kinetics.DetailedBalance.logCycle_iff_potential
  - ChemPaperLib.Kinetics.DetailedBalance.logCycle_iff_productCycle
  - ChemPaperLib.Kinetics.DetailedBalance.exists_balanced_iff_productCycle
  - ChemPaperLib.Kinetics.DetailedBalance.productCycle_iff_chemicalPotential
  - ChemPaperLib.Kinetics.DetailedBalance.freeEnergy_nonneg
  - ChemPaperLib.Kinetics.DetailedBalance.dissipation_nonneg
  - ChemPaperLib.Kinetics.DetailedBalance.dissipation_eq_zero_iff
  - ChemPaperLib.Kinetics.DetailedBalance.freeEnergy_hasDerivAt
  - ChemPaperLib.Kinetics.DetailedBalance.freeEnergy_deriv_neg
  - ChemPaperLib.Kinetics.DetailedBalance.steady_iff_balanced
  - ChemPaperLib.Kinetics.DetailedBalance.balanced_unique
  - ChemPaperLib.Kinetics.DetailedBalance.steady_unique
  - ChemPaperLib.Kinetics.DetailedBalance.triangle_product_iff
  - ChemPaperLib.Kinetics.DetailedBalance.triangle_closed_walks
  - ChemPaperLib.Kinetics.DetailedBalance.triangle_consistent
  - ChemPaperLib.Kinetics.DetailedBalance.triangle_inconsistent
```

- **`checks.symbol`**: All 19 registered FQNs resolve uniquely to public theorems in `ChemPaperLib.Kinetics.DetailedBalance` (no unregistered public theorems; `stoichMap` is an `abbrev` of `ReactionNetwork.columnMap`) with zero `sorry`/`axiom`/`native_decide`. `balanced_iff_directedChannels` and `velocity_eq_massActionVF` bridge paired reversible channels (`R ⊕ R`) to `ReactionNetwork`; `balanced_iff_log`, `logCycle_iff_potential` (Fredholm duality), `logCycle_iff_productCycle` (real-kernel Wegscheider condition `∏ K_r^{v_r} = 1`), `exists_balanced_iff_productCycle`, and `productCycle_iff_chemicalPotential` establish the full equivalence between Wegscheider cycles, existence of a positive detailed-balanced state, and standard chemical potentials. Horn–Jackson Lyapunov free energy (`freeEnergy_nonneg`, `dissipation_nonneg`, `dissipation_eq_zero_iff`, `freeEnergy_hasDerivAt`, `freeEnergy_deriv_neg`), `steady_iff_balanced`, compatibility-class uniqueness (`balanced_unique`, `steady_unique`), and unimolecular triangle theorems (`triangle_product_iff`, `triangle_closed_walks`, `triangle_consistent`, `triangle_inconsistent`) match literature exactly.
- **`checks.premises`**: Finite species and reaction types with strictly positive reversible `RatePair` constants. `balanced_iff_log` and dissipation lemmas require `IsPos x` (`x = (0, 0)` on `A ⇌ B` satisfies log equations trivially while failing `Balanced`; zero forward flux with positive reverse flux makes the Lean `Real.log 0 = 0` term negative). `productCycle_iff_chemicalPotential` requires `0 < R, T` (`R T = 0` breaks `K = 2`). `freeEnergy_hasDerivAt`, `freeEnergy_deriv_neg`, `steady_iff_balanced`, and `steady_unique` require a detailed-balanced reference `hr` (without `hr`, a cyclic triangle with `k_f = 2, k_r = 1` has `x = (1, 1, 1)` stationary yet unbalanced); `balanced_unique`/`steady_unique` require a shared `PosCompatClass` (in `A ⇌ B` with unit rates, `(1, 1)` and `(2, 2)` lie in distinct classes). `triangle_consistent` (`(2, 1), (3, 1), (1, 6)` with `(1, 2, 6)`) and `triangle_inconsistent` (`(2, 1), (3, 1), (1, 5)`) witness both sides.
- **`checks.strength`**: Exact equivalence across real-vector stoichiometric cycles (`ker stoichMap`, stronger than simple graph cycles), positive detailed balance, and standard chemical potentials, plus free-energy non-increase along positive ODE solutions with strict decrease at non-equilibrium states (`¬ Balanced`, while both dissipation and free-energy derivative equal zero at positive detailed-balance equilibria), `steady ↔ balanced` under a detailed-balanced reference, and compatibility-class uniqueness.
- **`boundaries`**: Strictly positive concentrations and positive reversible mass-action rates only (no boundary equilibria). Uniqueness theorems establish at most one positive steady/balanced state per compatibility class without proving existence in every class or global asymptotic convergence. The Markov-generator closed-walk link (`triangle_closed_walks`) is a one-way implication restricted to the unimolecular 3-state triangle.
- **`evidence`**: Primary references: Wegscheider, *Z. phys. Chem.* 39 (1901) 257–303 / *Monatsh. Chem.* 22 (1901) 849–906; Horn & Jackson, *Arch. Rational Mech. Anal.* 47 (1972) 81–116. The `standard_only` axiom profile is certified by repository CI on `audited_commit` (`620b4b4ba67f82766f1aef1448e9a852e3248c7c`); both blind semantic reviews were strictly read-only source inspections without rebuilding. Reproducible axiom-audit command(s):

```bash
scripts/verify_axioms.sh --profile standard_only ChemPaperLib.Kinetics.DetailedBalance \
  ChemPaperLib.Kinetics.DetailedBalance.balanced_iff_directedChannels ChemPaperLib.Kinetics.DetailedBalance.velocity_eq_massActionVF ChemPaperLib.Kinetics.DetailedBalance.balanced_iff_log \
  ChemPaperLib.Kinetics.DetailedBalance.logCycle_iff_potential ChemPaperLib.Kinetics.DetailedBalance.logCycle_iff_productCycle ChemPaperLib.Kinetics.DetailedBalance.exists_balanced_iff_productCycle \
  ChemPaperLib.Kinetics.DetailedBalance.productCycle_iff_chemicalPotential ChemPaperLib.Kinetics.DetailedBalance.freeEnergy_nonneg ChemPaperLib.Kinetics.DetailedBalance.dissipation_nonneg \
  ChemPaperLib.Kinetics.DetailedBalance.dissipation_eq_zero_iff ChemPaperLib.Kinetics.DetailedBalance.freeEnergy_hasDerivAt ChemPaperLib.Kinetics.DetailedBalance.freeEnergy_deriv_neg \
  ChemPaperLib.Kinetics.DetailedBalance.steady_iff_balanced ChemPaperLib.Kinetics.DetailedBalance.balanced_unique ChemPaperLib.Kinetics.DetailedBalance.steady_unique \
  ChemPaperLib.Kinetics.DetailedBalance.triangle_product_iff ChemPaperLib.Kinetics.DetailedBalance.triangle_closed_walks ChemPaperLib.Kinetics.DetailedBalance.triangle_consistent \
  ChemPaperLib.Kinetics.DetailedBalance.triangle_inconsistent
```

### SA-Conjecture-LJ8-GlobalOptimality-v1

```yaml
record_id: SA-Conjecture-LJ8-GlobalOptimality-v1
audit_kind: catalog_entry
entry_id: Conjecture-LJ8-GlobalOptimality
module: Conjectures/LJ8GlobalMin
watched_files:
  - Conjectures/LJ8GlobalMin/LJ8RigidityUniqueness.lean
  - Conjectures/LJ8GlobalMin/LJ8SoundnessKernel.lean
  - Conjectures/LJ8GlobalMin/LJ8SparseGraphExclusion.lean
  - Conjectures/LJ8GlobalMin/LJ8UpperAndSeparation.lean
  - Conjectures/LJ8GlobalMin/Main.lean
  - Conjectures/LJ8GlobalMin/DERIVATION.md
  - Conjectures/LJ8GlobalMin/README.md
  - Conjectures/LJ8GlobalMin/manifest/master_cs_localization_receipt.json
  - Conjectures/LJ8GlobalMin/manifest/master_full_lj8_report.json
  - Conjectures/LJ8GlobalMin/manifest/master_non_cs_manifest.json
  - Conjectures/LJ8GlobalMin/paper/main.tex
  - Conjectures/LJ8GlobalMin/scripts/verify_all_non_cs.py
  - Conjectures/LJ8GlobalMin/scripts/verify_cs_v5.py
  - lake-manifest.json
  - lean-toolchain
audited_commit: 620b4b4ba67f82766f1aef1448e9a852e3248c7c
scope: full_registered_decls
derived_status: current
auditors:
  claude_opus_5_5: verified_with_caveats
  gpt_6_2_astra: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 78
audited_declarations:
  - LJ8SoundnessKernel.ljPair_eq_square
  - LJ8SoundnessKernel.ljPair_ge_neg_one
  - LJ8SoundnessKernel.ljEnergy_dilate
  - LJ8SoundnessKernel.ljEnergy_hasDerivAt_dilate_one
  - LJ8SoundnessKernel.dilation_stationary_of_isLocalExtr
  - LJ8SoundnessKernel.stationary_virial_identity
  - LJ8SoundnessKernel.ljEnergy_virial_shift
  - LJ8SoundnessKernel.edge_inner_eq_sqDist
  - LJ8SoundnessKernel.traceless_tensor_gram_sum_squares
  - LJ8SoundnessKernel.traceless_tensor_gram_psd
  - LJ8SoundnessKernel.collisionFree_iff_pair_positive
  - LJ8SoundnessKernel.lifted_tensor_entry_eq
  - LJ8SoundnessKernel.traceless_tensor_lifted_cut_nonneg
  - LJ8SoundnessKernel.centered_gram_psd
  - LJ8SoundnessKernel.centered_gram_sqDist
  - LJ8SoundnessKernel.centered_gram_trace_sq_le
  - LJ8SoundnessKernel.sum_sqDist
  - LJ8SoundnessKernel.sum_sqDist_sq
  - LJ8SoundnessKernel.rank3_distance_moment_ineq
  - LJ8SoundnessKernel.rank3_distance_moment_ineq_eight
  - LJ8SoundnessKernel.rank3_distance_moment_ineq_seven
  - LJ8SoundnessKernel.lp_dual_certificate_sound
  - LJ8SoundnessKernel.vertex_deletion_sound
  - LJ8SoundnessKernel.ljPair_ge_neg_quarter
  - LJ8SoundnessKernel.vertex_deletion_lower_bound
  - LJ8SoundnessKernel.lj8_zero_long_pair_lower
  - LJ8SoundnessKernel.lj8_zero_long_stationary_energy_gt
  - LJ8SoundnessKernel.lj8_zero_long_stationary_excluded
  - LJ8UpperAndSeparation.lj8_Cs_witness_upper_bound
  - LJ8UpperAndSeparation.lj8_D2d_witness_upper_bound
  - LJ8UpperAndSeparation.ljPair_ge_neg_quarter_iff
  - LJ8UpperAndSeparation.ljPair_ge_neg_quarter_iff_branches
  - LJ8UpperAndSeparation.rmin_9013_eliminates_short_weak
  - LJ8UpperAndSeparation.rmin_9013_weak_sqDist_gt
  - LJ8UpperAndSeparation.ljPair_lt_neg_quarter_of_lt_weak_root
  - LJ8UpperAndSeparation.ljPair_lt_neg_quarter_of_le_qlow
  - LJ8UpperAndSeparation.ljPair_strictMonoOn
  - LJ8UpperAndSeparation.lj8_sublevel_rmin_83647
  - LJ8UpperAndSeparation.lj8_sublevel_rmin_8364
  - LJ8UpperAndSeparation.lj8_sublevel_rmin_5_6
  - LJ8UpperAndSeparation.ljEnergy_hasDerivAt_translateParticle_zero
  - LJ8UpperAndSeparation.stationary_axial_force_balance
  - LJ8SparseGraphExclusion.TracelessCut.sound
  - LJ8SparseGraphExclusion.GramCut.sound
  - LJ8SparseGraphExclusion.RLTCut.sound
  - LJ8SparseGraphExclusion.DualLowerCertificate.sound
  - LJ8SparseGraphExclusion.FarkasCertificate.sound
  - LJ8SparseGraphExclusion.lj8_zero_weak_a_minus_energy_gt
  - LJ8SparseGraphExclusion.lj8_zero_weak_a_minus_excluded
  - LJ8SparseGraphExclusion.lj8_one_weak_a_minus_excluded
  - LJ8RigidityUniqueness.lj8_energy_ge_weak_edge_count
  - LJ8RigidityUniqueness.lj8_at_most_ten_weak_edges
  - LJ8RigidityUniqueness.projector_frobenius_contraction
  - LJ8RigidityUniqueness.gram_from_squared_distances
  - LJ8RigidityUniqueness.gram_frob_le_half_dist_sq
  - LJ8RigidityUniqueness.gram_diff_eq_sym_product
  - LJ8RigidityUniqueness.sym_product_frobenius_lower
  - LJ8RigidityUniqueness.frobNorm_triangle
  - LJ8RigidityUniqueness.procrustes_configuration_gram_lower
  - LJ8RigidityUniqueness.procrustes_cross_gram_square_lower
  - LJ8RigidityUniqueness.procrustes_cross_gram_lower
  - LJ8RigidityUniqueness.procrustes_midpoint_gram_lower
  - LJ8RigidityUniqueness.procrustes_displacement_bound
  - LJ8RigidityUniqueness.procrustes_orthogonal_to_rigid_motions
  - LJ8RigidityUniqueness.taylor_second_order_integral_remainder
  - LJ8RigidityUniqueness.taylor_second_order_integral_coercivity
  - LJ8RigidityUniqueness.gershgorin_posDef
  - LJ8RigidityUniqueness.sliced_hessian_strict_minimum
  - LJ8RigidityUniqueness.certificate_procrustes_constants
  - LJ8RigidityUniqueness.certificate_thirty_two_slice_weights
  - LJ8RigidityUniqueness.certificate_reference_error_margin
  - LJ8RigidityUniqueness.certificate_gram_error_margin
  - LJ8RigidityUniqueness.gram_ref_frob_le
  - LJ8RigidityUniqueness.frobNorm_of_gram_bounds
  - LJ8RigidityUniqueness.distance_error_triangle
  - LJ8RigidityUniqueness.exists_orthogonal_procrustes
  - LJ8RigidityUniqueness.gramReferenceError_eq_double_centering
  - LJ8RigidityUniqueness.lj8_global_uniqueness_assembly
```

- **`checks.symbol`**: All 78 registered FQNs resolve uniquely to public `theorem` declarations across 4 modules (`LJ8SoundnessKernel` 28, `LJ8UpperAndSeparation` 14, `LJ8SparseGraphExclusion` 8 [including the 5 standalone `*.sound` theorems `TracelessCut.sound`, `GramCut.sound`, `RLTCut.sound`, `DualLowerCertificate.sound`, and `FarkasCertificate.sound`], `LJ8RigidityUniqueness` 28), with zero `sorry`/`admit`/`axiom`/`native_decide` and 85 kernel-checked `decide +kernel` calls across 83 lines (two lines in `LJ8SparseGraphExclusion.lean:1150, 1534` contain two calls each). Core theorems cover pair-potential algebra, virial and axial identities, weak/strong branch dichotomy, rank-3 distance moments, LP/Farkas/RLT/Gram/traceless-tensor cut soundness, rational `C_s` (`E < -396429783843/20000000000`) and `D_{2d}` upper bounds, `≤ 10` weak edges, 0/1 weak-edge box exclusions, Procrustes displacement bounds, 32-slice Taylor-integral Hessian coercivity, and the headline assembly `lj8_global_uniqueness_assembly`.
- **`checks.premises`**: `lj8_global_uniqueness_assembly` assumes `hmin : globalMinimizer X`, collision-free centered candidate `Y` satisfying `ljEnergy Y ≤ energyUpper`, `gramLower (4262231/5000000) (Yᵀ * Y)`, reference-error bound, plus receipt-level hypotheses `hsep` (separation `q_ij > (9013/10000)²`), `hincident` (incident-edge filters `|S| = 1, 2, 3 → ≤ 4, 7, 9`), `hexclude` (non-`C_s` weak-graph exclusion), `hleaves` (`C_s` leaf localization), and `cert : SlicedHessianCertificate ljEnergy Y (403/10000) 32 κ` (including rigid-slice span, positive margin, and stationarity). Only rational `csConfig` (`ljEnergy csConfig < -19.82148919215 = energyUpper`, `LJ8UpperAndSeparation.lean:47`) witnesses nonemptiness of the `energyUpper` collision-free sublevel; `d2dConfig` satisfies its own separate collision-free energy bound (`< -19.76529785`, lying above `energyUpper`), and no Lean witness simultaneously instantiates the exact Krawczyk stationary point `Y`, `cert`, and minimizer existence.
- **`checks.strength`** (caveat): **Caveat**: The registered title accurately scopes the Lean development as a *conditional global-uniqueness assembly*. `lj8_global_uniqueness_assembly` proves `ljEnergy X = ljEnergy Y ∧ congruent X Y` (modulo `S_8 × E(3)`, including reflections), with neither an existence quantifier for a global minimizer nor point-group certification nor two-sided narrow energy enclosure inside Lean. `lj8_sublevel_rmin_83647` requires a 7-particle lower-bound input, while `0.9013` separation enters as a hypothesis.
- **`boundaries`**: **Disclosed external trust boundary**: existence of a collision-free global minimizer (paper compactness argument), exact Krawczyk stationary point `Y`, `C_s` symmetry, narrow energy enclosure, 36-case separation, 1,055-graph exclusion, 5,927-node localization tree, and four imported constants (`L_5, L_6, L_7`, `D_8 < 24827/10000`) are discharged outside Lean by the manuscript and exact-rational Python replay (the rational upper-bound witness `csConfig` is distinct from `Y`). In addition, `paper/main.tex` cites stale `Lean 4.34.1` (pinned repository toolchain is `v4.36.0`).
- **`evidence`**: Primary references: Companion paper `Conjectures/LJ8GlobalMin/paper/main.tex` (Zenodo DOI `10.5281/zenodo.25106408`; `DERIVATION.md` §§2, 4.2, 5; `manifest/master_full_lj8_report.json`). The `standard_only` axiom profile is certified by repository CI on `audited_commit` (`620b4b4ba67f82766f1aef1448e9a852e3248c7c`); both blind semantic reviews were strictly read-only source inspections without rebuilding or re-running the external Python replay. Reproducible axiom-audit command(s):

```bash
scripts/verify_axioms.sh --profile standard_only Conjectures.LJ8GlobalMin.LJ8SoundnessKernel \
  LJ8SoundnessKernel.ljPair_eq_square LJ8SoundnessKernel.ljPair_ge_neg_one LJ8SoundnessKernel.ljEnergy_dilate \
  LJ8SoundnessKernel.ljEnergy_hasDerivAt_dilate_one LJ8SoundnessKernel.dilation_stationary_of_isLocalExtr LJ8SoundnessKernel.stationary_virial_identity \
  LJ8SoundnessKernel.ljEnergy_virial_shift LJ8SoundnessKernel.edge_inner_eq_sqDist LJ8SoundnessKernel.traceless_tensor_gram_sum_squares \
  LJ8SoundnessKernel.traceless_tensor_gram_psd LJ8SoundnessKernel.collisionFree_iff_pair_positive LJ8SoundnessKernel.lifted_tensor_entry_eq \
  LJ8SoundnessKernel.traceless_tensor_lifted_cut_nonneg LJ8SoundnessKernel.centered_gram_psd LJ8SoundnessKernel.centered_gram_sqDist \
  LJ8SoundnessKernel.centered_gram_trace_sq_le LJ8SoundnessKernel.sum_sqDist LJ8SoundnessKernel.sum_sqDist_sq \
  LJ8SoundnessKernel.rank3_distance_moment_ineq LJ8SoundnessKernel.rank3_distance_moment_ineq_eight LJ8SoundnessKernel.rank3_distance_moment_ineq_seven \
  LJ8SoundnessKernel.lp_dual_certificate_sound LJ8SoundnessKernel.vertex_deletion_sound LJ8SoundnessKernel.ljPair_ge_neg_quarter \
  LJ8SoundnessKernel.vertex_deletion_lower_bound LJ8SoundnessKernel.lj8_zero_long_pair_lower LJ8SoundnessKernel.lj8_zero_long_stationary_energy_gt \
  LJ8SoundnessKernel.lj8_zero_long_stationary_excluded
scripts/verify_axioms.sh --profile standard_only Conjectures.LJ8GlobalMin.LJ8UpperAndSeparation \
  LJ8UpperAndSeparation.lj8_Cs_witness_upper_bound LJ8UpperAndSeparation.lj8_D2d_witness_upper_bound LJ8UpperAndSeparation.ljPair_ge_neg_quarter_iff \
  LJ8UpperAndSeparation.ljPair_ge_neg_quarter_iff_branches LJ8UpperAndSeparation.rmin_9013_eliminates_short_weak LJ8UpperAndSeparation.rmin_9013_weak_sqDist_gt \
  LJ8UpperAndSeparation.ljPair_lt_neg_quarter_of_lt_weak_root LJ8UpperAndSeparation.ljPair_lt_neg_quarter_of_le_qlow LJ8UpperAndSeparation.ljPair_strictMonoOn \
  LJ8UpperAndSeparation.lj8_sublevel_rmin_83647 LJ8UpperAndSeparation.lj8_sublevel_rmin_8364 LJ8UpperAndSeparation.lj8_sublevel_rmin_5_6 \
  LJ8UpperAndSeparation.ljEnergy_hasDerivAt_translateParticle_zero LJ8UpperAndSeparation.stationary_axial_force_balance
scripts/verify_axioms.sh --profile standard_only Conjectures.LJ8GlobalMin.LJ8SparseGraphExclusion \
  LJ8SparseGraphExclusion.TracelessCut.sound LJ8SparseGraphExclusion.GramCut.sound LJ8SparseGraphExclusion.RLTCut.sound \
  LJ8SparseGraphExclusion.DualLowerCertificate.sound LJ8SparseGraphExclusion.FarkasCertificate.sound LJ8SparseGraphExclusion.lj8_zero_weak_a_minus_energy_gt \
  LJ8SparseGraphExclusion.lj8_zero_weak_a_minus_excluded LJ8SparseGraphExclusion.lj8_one_weak_a_minus_excluded
scripts/verify_axioms.sh --profile standard_only Conjectures.LJ8GlobalMin.LJ8RigidityUniqueness \
  LJ8RigidityUniqueness.lj8_energy_ge_weak_edge_count LJ8RigidityUniqueness.lj8_at_most_ten_weak_edges LJ8RigidityUniqueness.projector_frobenius_contraction \
  LJ8RigidityUniqueness.gram_from_squared_distances LJ8RigidityUniqueness.gram_frob_le_half_dist_sq LJ8RigidityUniqueness.gram_diff_eq_sym_product \
  LJ8RigidityUniqueness.sym_product_frobenius_lower LJ8RigidityUniqueness.frobNorm_triangle LJ8RigidityUniqueness.procrustes_configuration_gram_lower \
  LJ8RigidityUniqueness.procrustes_cross_gram_square_lower LJ8RigidityUniqueness.procrustes_cross_gram_lower LJ8RigidityUniqueness.procrustes_midpoint_gram_lower \
  LJ8RigidityUniqueness.procrustes_displacement_bound LJ8RigidityUniqueness.procrustes_orthogonal_to_rigid_motions LJ8RigidityUniqueness.taylor_second_order_integral_remainder \
  LJ8RigidityUniqueness.taylor_second_order_integral_coercivity LJ8RigidityUniqueness.gershgorin_posDef LJ8RigidityUniqueness.sliced_hessian_strict_minimum \
  LJ8RigidityUniqueness.certificate_procrustes_constants LJ8RigidityUniqueness.certificate_thirty_two_slice_weights LJ8RigidityUniqueness.certificate_reference_error_margin \
  LJ8RigidityUniqueness.certificate_gram_error_margin LJ8RigidityUniqueness.gram_ref_frob_le LJ8RigidityUniqueness.frobNorm_of_gram_bounds \
  LJ8RigidityUniqueness.distance_error_triangle LJ8RigidityUniqueness.exists_orthogonal_procrustes LJ8RigidityUniqueness.gramReferenceError_eq_double_centering \
  LJ8RigidityUniqueness.lj8_global_uniqueness_assembly
```

### SA-Conjecture-Be-IonizationBound-v1

```yaml
record_id: SA-Conjecture-Be-IonizationBound-v1
audit_kind: catalog_entry
entry_id: Conjecture-Be-IonizationBound
module: Conjectures/BeIonization
watched_files:
  - Conjectures/BeIonization/Bernstein.lean
  - Conjectures/BeIonization/HomogeneousBe7.lean
  - Conjectures/BeIonization/Main.lean
  - Conjectures/BeIonization/NeutralBeTrial.lean
  - Conjectures/BeIonization/RadialRiccati.lean
  - Conjectures/BeIonization/RiccatiData.lean
  - Conjectures/BeIonization/SpectralFramework.lean
  - Conjectures/BeIonization/DERIVATION.md
  - Conjectures/BeIonization/README.md
  - Conjectures/BeIonization/cert/homogeneous_leaves.json
  - Conjectures/BeIonization/cert/riccati_certs.json
  - Conjectures/BeIonization/paper/main.tex
  - lake-manifest.json
  - lean-toolchain
audited_commit: 620b4b4ba67f82766f1aef1448e9a852e3248c7c
scope: full_registered_decls
derived_status: current
auditors:
  claude_opus_5_5: verified_with_caveats
  gpt_6_2_astra: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 23
audited_declarations:
  - BeIonization.Bernstein.checkBernstein1D_sound
  - BeIonization.Bernstein.shiftPoly_eval
  - BeIonization.Bernstein.shiftPoly_nonneg
  - BeIonization.Bernstein.checkBernstein2D_sound
  - BeIonization.Bernstein.boxes_sound
  - BeIonization.Bernstein.checkSubdivided_sound
  - BeIonization.NeutralBeTrial.orthogonality_moments
  - BeIonization.NeutralBeTrial.orthogonality_1s_2s
  - BeIonization.NeutralBeTrial.slater1s22s2Energy_4_1_eq
  - BeIonization.NeutralBeTrial.neutral_be_upper_bound
  - BeIonization.HomogeneousBe7.minorant_square_nonneg
  - BeIonization.HomogeneousBe7.laplace_legendre_pair_bound
  - BeIonization.HomogeneousBe7.cauchy_pair_bound
  - BeIonization.HomogeneousBe7.constant_screen_ge_seven
  - BeIonization.RadialRiccati.riccatiCertValid_of_check
  - BeIonization.RiccatiData.certS0_valid
  - BeIonization.RiccatiData.certS1_valid
  - BeIonization.RiccatiData.certS2_valid
  - BeIonization.RiccatiData.certP0_valid
  - BeIonization.be_nonbinding_ge_seven
  - BeIonization.be_nonbinding_seven
  - BeIonization.be_nonbinding_eight
  - BeIonization.be_ionization_bound_le_six
```

- **`checks.symbol`**: All 23 registered FQNs resolve uniquely to public theorems across 6 modules (`Bernstein` 6, `NeutralBeTrial` 4, `HomogeneousBe7` 4, `RadialRiccati` 1, `RiccatiData` 4, `Main` 4; `SpectralFramework.lean` defines the interface with 0 registered theorems, and `RiccatiData.lean` contains 12 unregistered numerical projection helpers), with zero `sorry`/`admit`/`axiom`/`native_decide` and 15 `decide +kernel` checks. 19 registered theorems are unconditional (1D/2D Bernstein soundness, `1s²2s²` Slater–Condon bound `≤ -289/20`, 11-leaf minorant and `4N/7` constant-screen bound for all `N ≥ 7`, Riccati checker soundness, and 4 certified Riccati supersolutions `certS0/S1/S2/P0_valid`); 4 headline theorems in `Main.lean` (`be_nonbinding_ge_seven`, `be_nonbinding_seven`, `be_nonbinding_eight`, `be_ionization_bound_le_six`) assemble the bound `N_c(4) ≤ 6`.
- **`checks.premises`**: All 4 headline theorems in `Main.lean` quantify over `M : AtomicSpectralModel` (`SpectralFramework.lean`, 5 fields: `hvz_mono`, `rayleigh_ritz_1s2_2s2`, `quadratic_removal_constant_screen` encoding the many-body removal + Pauli/Ky Fan counting step, `radial_index_mono_ell`, and `riccati_supersolution` mapping `RiccatiCertValid c` to `radialNegIndex c.ℓ c.τ ≤ #cuts`). Concrete unconditional inputs feed `-289/20`, thresholds `-102/25, -81/100, -2/5`, and margin `+49/200`. **No `Nonempty AtomicSpectralModel` witness exists in Lean** at `620b4b4b`.
- **`checks.strength`** (caveat): **Caveat**: The finite-dimensional layer (19 theorems: Bernstein, Slater–Condon trial arithmetic, 11-leaf screen, and 4 kernel-checked Riccati certificates) is genuinely proved unconditionally; however, the 4 headline theorems are conditional on `AtomicSpectralModel` whose analytic fields (`quadratic_removal_constant_screen` and `riccati_supersolution`) are proved only in the companion manuscript and have no Lean inhabitant. `be_ionization_bound_le_six` proves `E N < E (N - 1) → N ≤ 6` (one-way upper bound; `N = 5, 6` remain open).
- **`boundaries`**: **Disclosed conditional spectral interface**: the `N`-electron Coulomb operator `H_{N,4}`, HVZ monotonicity, min–max/Pauli/Ky Fan removal, and Sturm comparison are not formalized in Lean (as stated in the registry title, `README.md`, and `paper/main.tex`). In `DERIVATION.md` lines 16–19, the `cert*_valid` entries are summarized by their negative-index consequences, which actually require composing with `M.riccati_supersolution`. `E(0) = 0` appears in comments rather than as a structure field. `paper/main.tex` cites stale `Lean 4.34.1` (`v4.36.0` pinned).
- **`evidence`**: Primary references: Companion paper `Conjectures/BeIonization/paper/main.tex` (Zenodo DOI `10.5281/zenodo.25106414`; `DERIVATION.md` §§2, 4.5, 5; `README.md`). The `standard_only` axiom profile is certified by repository CI on `audited_commit` (`620b4b4ba67f82766f1aef1448e9a852e3248c7c`); both blind semantic reviews were strictly read-only source inspections without rebuilding. Reproducible axiom-audit command(s):

```bash
scripts/verify_axioms.sh --profile standard_only Conjectures.BeIonization.Bernstein \
  BeIonization.Bernstein.checkBernstein1D_sound BeIonization.Bernstein.shiftPoly_eval BeIonization.Bernstein.shiftPoly_nonneg \
  BeIonization.Bernstein.checkBernstein2D_sound BeIonization.Bernstein.boxes_sound BeIonization.Bernstein.checkSubdivided_sound
scripts/verify_axioms.sh --profile standard_only Conjectures.BeIonization.NeutralBeTrial BeIonization.NeutralBeTrial.orthogonality_moments BeIonization.NeutralBeTrial.orthogonality_1s_2s BeIonization.NeutralBeTrial.slater1s22s2Energy_4_1_eq BeIonization.NeutralBeTrial.neutral_be_upper_bound
scripts/verify_axioms.sh --profile standard_only Conjectures.BeIonization.HomogeneousBe7 BeIonization.HomogeneousBe7.minorant_square_nonneg BeIonization.HomogeneousBe7.laplace_legendre_pair_bound BeIonization.HomogeneousBe7.cauchy_pair_bound BeIonization.HomogeneousBe7.constant_screen_ge_seven
scripts/verify_axioms.sh --profile standard_only Conjectures.BeIonization.RadialRiccati BeIonization.RadialRiccati.riccatiCertValid_of_check
scripts/verify_axioms.sh --profile standard_only Conjectures.BeIonization.RiccatiData BeIonization.RiccatiData.certS0_valid BeIonization.RiccatiData.certS1_valid BeIonization.RiccatiData.certS2_valid BeIonization.RiccatiData.certP0_valid
scripts/verify_axioms.sh --profile standard_only Conjectures.BeIonization.Main BeIonization.be_nonbinding_ge_seven BeIonization.be_nonbinding_seven BeIonization.be_nonbinding_eight BeIonization.be_ionization_bound_le_six
```

### SA-Conjecture-Muller-AtomicQ2-PowerThreshold-v1

```yaml
record_id: SA-Conjecture-Muller-AtomicQ2-PowerThreshold-v1
audit_kind: catalog_entry
entry_id: Conjecture-Muller-AtomicQ2-PowerThreshold
module: Conjectures/MullerQ2Atomic
watched_files:
  - Conjectures/MullerQ2Atomic/CHFContinuumDisproof.lean
  - Conjectures/MullerQ2Atomic/Main.lean
  - Conjectures/MullerQ2Atomic/MullerQ2NeonContinuum.lean
  - Conjectures/MullerQ2Atomic/MullerQ2ShellMechanism.lean
  - Conjectures/MullerQ2Atomic/PowerFunctionalSharpThreshold.lean
  - Conjectures/MullerQ2Atomic/DERIVATION.md
  - Conjectures/MullerQ2Atomic/README.md
  - Conjectures/MullerQ2Atomic/paper/main.tex
  - Conjectures/MullerQ2Atomic/paper/sections/01_introduction.tex
  - Conjectures/MullerQ2Atomic/paper/sections/02_setting.tex
  - Conjectures/MullerQ2Atomic/paper/sections/03_mechanism.tex
  - Conjectures/MullerQ2Atomic/paper/sections/04_main_theorem.tex
  - Conjectures/MullerQ2Atomic/paper/sections/05_chf.tex
  - Conjectures/MullerQ2Atomic/paper/sections/06_power.tex
  - Conjectures/MullerQ2Atomic/paper/sections/07_verification.tex
  - Conjectures/MullerQ2Atomic/paper/sections/08_exploratory.tex
  - Conjectures/MullerQ2Atomic/paper/sections/09_discussion.tex
  - Conjectures/MullerQ2Atomic/paper/sections/10_ai_disclosure.tex
  - Conjectures/MullerQ2Atomic/paper/sections/11_data_availability.tex
  - lake-manifest.json
  - lean-toolchain
audited_commit: 620b4b4ba67f82766f1aef1448e9a852e3248c7c
scope: full_registered_decls
derived_status: current
auditors:
  claude_opus_5_5: verified_with_caveats
  gpt_6_2_astra: needs_revision
verdict: needs_revision
audited_declarations_count: 149
audited_declarations:
  - MullerQ2ShellMechanism.mp2Monopole_eq
  - MullerQ2ShellMechanism.mullerMonopole_square
  - MullerQ2ShellMechanism.mullerMonopole_lower
  - MullerQ2ShellMechanism.mullerMonopoleOpt_eq
  - MullerQ2ShellMechanism.mullerMonopole_minimum
  - MullerQ2ShellMechanism.monopole_muller_minus_mp2
  - MullerQ2ShellMechanism.monopole_gap_zero_at_K1
  - MullerQ2ShellMechanism.monopole_gap_pos_of_two_le
  - MullerQ2ShellMechanism.monopole_mp2_ratio
  - MullerQ2ShellMechanism.resolvent_identity
  - MullerQ2ShellMechanism.resolvent_residual_upper
  - MullerQ2ShellMechanism.resolvent_muller_lower
  - MullerQ2ShellMechanism.sylvester_equation
  - MullerQ2ShellMechanism.sylvester_minimum
  - MullerQ2ShellMechanism.sylvester_posSemidef
  - MullerQ2ShellMechanism.centrifugal_comparison
  - MullerQ2ShellMechanism.high_l_telescoping
  - MullerQ2ShellMechanism.high_l_sum_bound
  - MullerQ2ShellMechanism.hydrogenic_slater_condon_table
  - MullerQ2ShellMechanism.mullerN2Core_eq
  - MullerQ2ShellMechanism.neon_closed_shell_agrees
  - MullerQ2ShellMechanism.neon_first_order_energy_exact
  - MullerQ2ShellMechanism.neon_zeroth_order_energy_exact
  - MullerQ2ShellMechanism.li_fci_levels_exact
  - MullerQ2ShellMechanism.li_fci_hamiltonian_diagonal
  - MullerQ2ShellMechanism.li_fci_energy_exact
  - MullerQ2ShellMechanism.li_fci_ground_energy
  - MullerQ2ShellMechanism.li_muller_strictly_below_fci
  - CHFContinuumDisproof.occupation_split
  - CHFContinuumDisproof.occupation_polynomial
  - CHFContinuumDisproof.occupation_le_sqrt
  - CHFContinuumDisproof.finite_rank_functional_ordering
  - CHFContinuumDisproof.single_site_self_interaction
  - CHFContinuumDisproof.single_site_self_interaction_neg
  - CHFContinuumDisproof.ims_gradient_identity
  - CHFContinuumDisproof.ims_differentiated_partition
  - CHFContinuumDisproof.ims_trigonometric_gradient
  - CHFContinuumDisproof.ims_trigonometric_partition_derivatives
  - CHFContinuumDisproof.ims_pointwise_quadratic_form
  - CHFContinuumDisproof.hydrogen_ims_lower
  - CHFContinuumDisproof.ims_integrated_quadratic_form
  - CHFContinuumDisproof.hydrogen_radial_moment
  - CHFContinuumDisproof.hydrogen_1s_direct_radial_integral
  - CHFContinuumDisproof.hydrogen_transition_radial_integral
  - CHFContinuumDisproof.sto_spin_trial_expansion
  - CHFContinuumDisproof.sto_trial_formula
  - CHFContinuumDisproof.sto_trial_strict_upper
  - CHFContinuumDisproof.pi_lt_twenty_two_sevenths
  - CHFContinuumDisproof.ims_rational_lower
  - CHFContinuumDisproof.sto_ims_gap_20
  - CHFContinuumDisproof.sto_ims_gap_24
  - CHFContinuumDisproof.sto_ims_gap_32
  - CHFContinuumDisproof.sto_ims_gap_48
  - CHFContinuumDisproof.sto_ims_gap_64
  - CHFContinuumDisproof.chf_h2plus_continuum_upper_bound_disproof
  - CHFContinuumDisproof.chf_h2plus_continuum_at_twenty
  - CHFContinuumDisproof.hydrogen_trial_expansion
  - CHFContinuumDisproof.neutral_hydrogen_trial_strict_upper
  - CHFContinuumDisproof.neutral_hydrogen_exact_ground
  - CHFContinuumDisproof.chf_neutral_hydrogen_upper_bound_disproof
  - CHFContinuumDisproof.hydrogen_cutoff_1s_radial_integral
  - CHFContinuumDisproof.hydrogen_cutoff_2p_radial_integral
  - CHFContinuumDisproof.exp_neg_nat_upper
  - CHFContinuumDisproof.hydrogen_cutoff_tail_bounds
  - CHFContinuumDisproof.hydrogen_cutoff_errors
  - CHFContinuumDisproof.hydrogen_coupling_gt_one_sixty_fourth
  - CHFContinuumDisproof.hydrogen_cutoff_exchange_lower
  - CHFContinuumDisproof.cutoff_hydrogen_site_upper
  - CHFContinuumDisproof.neutral_h2_intersite_kernel
  - CHFContinuumDisproof.chf_neutral_h2_continuum_upper_bound_disproof
  - CHFContinuumDisproof.neutral_h2_gap_positive
  - PowerFunctionalSharpThreshold.power_young_minimum
  - PowerFunctionalSharpThreshold.power_young_scaled
  - PowerFunctionalSharpThreshold.chf_rounding_strict
  - PowerFunctionalSharpThreshold.chf_rounding_nonneg
  - PowerFunctionalSharpThreshold.low_energy_excess
  - PowerFunctionalSharpThreshold.tail_power_trace
  - PowerFunctionalSharpThreshold.leading_two_trace_bound
  - PowerFunctionalSharpThreshold.chf_correction_trace_weights
  - PowerFunctionalSharpThreshold.power_natural_orbital_rounding
  - PowerFunctionalSharpThreshold.chf_natural_orbital_rounding
  - PowerFunctionalSharpThreshold.pair_coupling_radial_formula
  - PowerFunctionalSharpThreshold.pair_drop_exact
  - PowerFunctionalSharpThreshold.rayleigh_quotient_drop
  - PowerFunctionalSharpThreshold.hf_square_completion
  - PowerFunctionalSharpThreshold.radial_response_slope_upper
  - PowerFunctionalSharpThreshold.hf_reference_lower_scaled
  - PowerFunctionalSharpThreshold.centered_rayleigh_quotient
  - PowerFunctionalSharpThreshold.two_determinant_reference_upper
  - PowerFunctionalSharpThreshold.HeLikeContinuumModel.power_le_hf
  - PowerFunctionalSharpThreshold.HeLikeContinuumModel.power_inf_mono
  - PowerFunctionalSharpThreshold.HeLikeContinuumModel.muller_le_power_and_hf
  - PowerFunctionalSharpThreshold.HeLikeContinuumModel.hf_reference_lower
  - PowerFunctionalSharpThreshold.HeLikeContinuumModel.exact_reference_upper
  - PowerFunctionalSharpThreshold.HeLikeContinuumModel.chf_eq_hf
  - PowerFunctionalSharpThreshold.HeLikeContinuumModel.power_lower_from_rounding
  - PowerFunctionalSharpThreshold.HeLikeContinuumModel.power_one_eq_hf
  - PowerFunctionalSharpThreshold.heLikeContinuumModel_nonempty
  - PowerFunctionalSharpThreshold.chf_he_like_lower_bound_disproof
  - PowerFunctionalSharpThreshold.power_functional_alpha_one
  - PowerFunctionalSharpThreshold.chf_he_like_gap_positive
  - PowerFunctionalSharpThreshold.power_functional_sharp_threshold_general
  - PowerFunctionalSharpThreshold.power_functional_alpha_three_quarters
  - PowerFunctionalSharpThreshold.power_functional_alpha_two_thirds
  - PowerFunctionalSharpThreshold.power_functional_alpha_three_fifths
  - PowerFunctionalSharpThreshold.power_gap_positive
  - MullerQ2NeonContinuum.loss_constants
  - MullerQ2NeonContinuum.offset_constants
  - MullerQ2NeonContinuum.spectral_gap
  - MullerQ2NeonContinuum.shifted_kinetic_form
  - MullerQ2NeonContinuum.localization_norms
  - MullerQ2NeonContinuum.trace_sqrt_bound
  - MullerQ2NeonContinuum.core_coulomb
  - MullerQ2NeonContinuum.prelocalization
  - MullerQ2NeonContinuum.prelocalization_quadratic
  - MullerQ2NeonContinuum.localized_quadratic_loss
  - MullerQ2NeonContinuum.localized_spectral_cut
  - MullerQ2NeonContinuum.rounding
  - MullerQ2NeonContinuum.rounding_angular_multiplicities
  - MullerQ2NeonContinuum.rounding_norms
  - MullerQ2NeonContinuum.exchange_monotonicity
  - MullerQ2NeonContinuum.virtual_projection_identity
  - MullerQ2NeonContinuum.virtual_projection
  - MullerQ2NeonContinuum.virtual_remainder
  - MullerQ2NeonContinuum.virtual_square_completion
  - MullerQ2NeonContinuum.singles_projection_identity
  - MullerQ2NeonContinuum.singles_projection
  - MullerQ2NeonContinuum.singles_remainder
  - MullerQ2NeonContinuum.singles_square_completion
  - MullerQ2NeonContinuum.angular_tail_constant
  - MullerQ2NeonContinuum.angular_tail_sum
  - MullerQ2NeonContinuum.muller_sturmian_offsets
  - MullerQ2NeonContinuum.muller_angular_tail
  - MullerQ2NeonContinuum.muller_lower_scaled
  - MullerQ2NeonContinuum.shifted_ten_electron_form
  - MullerQ2NeonContinuum.exact_trial_interaction_bound
  - MullerQ2NeonContinuum.ten_electron_pair_bound
  - MullerQ2NeonContinuum.trial_receipt_constants
  - MullerQ2NeonContinuum.exact_trial_certificate
  - MullerQ2NeonContinuum.trial_rayleigh_identity
  - MullerQ2NeonContinuum.normalized_offset_upper
  - MullerQ2NeonContinuum.exact_trial_rayleigh_upper
  - MullerQ2NeonContinuum.NeonContinuumModel.muller_lower
  - MullerQ2NeonContinuum.NeonContinuumModel.exact_upper
  - MullerQ2NeonContinuum.finite_charge_cutoff
  - MullerQ2NeonContinuum.muller_q2_neon_continuum_disproof
  - MullerQ2NeonContinuum.muller_q2_neon_continuum_disproof_nat
  - MullerQ2NeonContinuum.muller_q2_neon_continuum_asymptotic
  - MullerQ2NeonContinuum.neon_continuum_model_nonvacuous
```

- **`checks.symbol`**: All 149 registered FQNs resolve uniquely to public theorems across 4 modules (`MullerQ2ShellMechanism` 28, `CHFContinuumDisproof` 43, `PowerFunctionalSharpThreshold` 35, `MullerQ2NeonContinuum` 43), with zero `sorry`/`admit`/`axiom`/`native_decide` and 1 `decide +kernel` check. Formalized content covers the shell monopole gap `K(K - 1) F_0² / Δ`, molecular/atomic CHF upper-bound disproofs (`H_2^+`, neutral `H`, `H_2` at discrete `R ∈ {20, 24, 32, 48, 64}` and `R = 200000`), He-like CHF lower-bound disproof (`Z ≥ 57397`, gap `392/43046721`), power-functional violation for `1/2 < α < 1` above `chargeThreshold α` (and `α = 1`, `3/4`, `2/3`, `3/5`), and the neon-like `q = 2` Müller lower-bound counterexample for `Z ≥ 933,035,176,847` (`gap_cert > 6484/10⁶`).
- **`checks.premises`**: All continuum disproofs consume abstract interfaces: `NeonContinuumModel` (spherical averaging, low-energy quadratic forms, Coulomb bounds, 105-digit Sturmian endpoint data, exact trial norm/energy decompositions), `HydrogenIMSData`/`HydrogenSTOData` (plus `BddBelow`), and `HeLikeContinuumModel` (HF/CHF/power projections, monotonicity, Fock/pair bounds). Synthetic witnesses (`neon_continuum_model_nonvacuous` using `Unit/Unit/Bool` for `Z ≥ 10⁶` and `heLikeContinuumModel_nonempty` using `Unit/Unit/ℝ` for `Z ≥ 256`) establish formal consistency of the interfaces only—not physical realization of 10-electron/2-electron Coulomb states or molecular IMS/STO data.
- **`checks.strength`** (`needs_revision`): **`needs_revision` (documentary/catalog wording; 0 broken Lean proofs)**: All 149 Lean proofs compile cleanly and verify their stated conditional inequalities, but two public prose/catalog precision catches require revision before `v2` re-audit: (1) **Catalog title & `PAPERS.md` overbroad phrasing** (`formalization.yaml`, `PAPERS.md:34`): after qualifying the neon-like Müller counterexample as conditional, the title appends "*plus the two-sided CHF disproof and the sharp power-functional exponent `alpha_c = 1/2`*" without stating that both are likewise conditional on continuum-model interfaces and that sharpness at `α = 1/2` relies on the external Frank–Lieb–Seiringer–Siedentop (2007) Proposition 12 (`EPower(1/2) ≤ Eexact`, not proved in Lean; indeed `heLikeContinuumModel_nonempty` at `PowerFunctionalSharpThreshold.lean:774–790` sets `power ≡ ref` while `exactEnergy 1 = ref - t · pairCoupling < ref`, directly violating the physical `α = 1/2` endpoint); (2) **Physical explanation error (`paper/sections/05_chf.tex:58–60`)**: states "*There is no spatial overlap and no off-centre exchange*", whereas two-center hydrogenic `1s` spatial orbitals remain strictly positive everywhere (spatial overlap is nonzero; cross-center exchange vanishes due to **opposite-spin** spin-orbital orthogonality).
- **`boundaries`**: **Actionable revision items**: (i) qualify the two-sided CHF disproof and power-functional violation in `formalization.yaml` and `PAPERS.md` as conditional on their continuum interfaces and cite FLSS (2007) Prop. 12 as the external `α = 1/2` endpoint; (ii) fix the "no spatial overlap" wording in `Conjectures/MullerQ2Atomic/paper/sections/05_chf.tex:58–60` to opposite-spin spin-orbital orthogonality; (iii) update stale `Lean v4.34.1` strings in `07_verification.tex` and `11_data_availability.tex` to `v4.36.0`. Additional caveats: `Z_0 = 933,035,176,847` is asymptotic; discrete `H_2^+` certificates cover `R ∈ {20, 24, 32, 48, 64}` (not all `R ≥ 19`); 105-digit Sturmian endpoints and floating-point matrix checks are external inputs.
- **`evidence`**: Primary references: Companion paper `Conjectures/MullerQ2Atomic/paper/main.tex` and `sections/01–11*.tex` (Zenodo DOI `10.5281/zenodo.25106416`); Frank, Lieb, Seiringer & Siedentop (2007), Prop. 12. The `standard_only` axiom profile is certified by repository CI on `audited_commit` (`620b4b4ba67f82766f1aef1448e9a852e3248c7c`); both blind semantic reviews were strictly read-only source inspections without rebuilding. Reproducible axiom-audit command(s):

```bash
scripts/verify_axioms.sh --profile standard_only Conjectures.MullerQ2Atomic.MullerQ2ShellMechanism \
  MullerQ2ShellMechanism.mp2Monopole_eq MullerQ2ShellMechanism.mullerMonopole_square MullerQ2ShellMechanism.mullerMonopole_lower \
  MullerQ2ShellMechanism.mullerMonopoleOpt_eq MullerQ2ShellMechanism.mullerMonopole_minimum MullerQ2ShellMechanism.monopole_muller_minus_mp2 \
  MullerQ2ShellMechanism.monopole_gap_zero_at_K1 MullerQ2ShellMechanism.monopole_gap_pos_of_two_le MullerQ2ShellMechanism.monopole_mp2_ratio \
  MullerQ2ShellMechanism.resolvent_identity MullerQ2ShellMechanism.resolvent_residual_upper MullerQ2ShellMechanism.resolvent_muller_lower \
  MullerQ2ShellMechanism.sylvester_equation MullerQ2ShellMechanism.sylvester_minimum MullerQ2ShellMechanism.sylvester_posSemidef \
  MullerQ2ShellMechanism.centrifugal_comparison MullerQ2ShellMechanism.high_l_telescoping MullerQ2ShellMechanism.high_l_sum_bound \
  MullerQ2ShellMechanism.hydrogenic_slater_condon_table MullerQ2ShellMechanism.mullerN2Core_eq MullerQ2ShellMechanism.neon_closed_shell_agrees \
  MullerQ2ShellMechanism.neon_first_order_energy_exact MullerQ2ShellMechanism.neon_zeroth_order_energy_exact MullerQ2ShellMechanism.li_fci_levels_exact \
  MullerQ2ShellMechanism.li_fci_hamiltonian_diagonal MullerQ2ShellMechanism.li_fci_energy_exact MullerQ2ShellMechanism.li_fci_ground_energy \
  MullerQ2ShellMechanism.li_muller_strictly_below_fci
scripts/verify_axioms.sh --profile standard_only Conjectures.MullerQ2Atomic.CHFContinuumDisproof \
  CHFContinuumDisproof.occupation_split CHFContinuumDisproof.occupation_polynomial CHFContinuumDisproof.occupation_le_sqrt \
  CHFContinuumDisproof.finite_rank_functional_ordering CHFContinuumDisproof.single_site_self_interaction CHFContinuumDisproof.single_site_self_interaction_neg \
  CHFContinuumDisproof.ims_gradient_identity CHFContinuumDisproof.ims_differentiated_partition CHFContinuumDisproof.ims_trigonometric_gradient \
  CHFContinuumDisproof.ims_trigonometric_partition_derivatives CHFContinuumDisproof.ims_pointwise_quadratic_form CHFContinuumDisproof.hydrogen_ims_lower \
  CHFContinuumDisproof.ims_integrated_quadratic_form CHFContinuumDisproof.hydrogen_radial_moment CHFContinuumDisproof.hydrogen_1s_direct_radial_integral \
  CHFContinuumDisproof.hydrogen_transition_radial_integral CHFContinuumDisproof.sto_spin_trial_expansion CHFContinuumDisproof.sto_trial_formula \
  CHFContinuumDisproof.sto_trial_strict_upper CHFContinuumDisproof.pi_lt_twenty_two_sevenths CHFContinuumDisproof.ims_rational_lower \
  CHFContinuumDisproof.sto_ims_gap_20 CHFContinuumDisproof.sto_ims_gap_24 CHFContinuumDisproof.sto_ims_gap_32 \
  CHFContinuumDisproof.sto_ims_gap_48 CHFContinuumDisproof.sto_ims_gap_64 CHFContinuumDisproof.chf_h2plus_continuum_upper_bound_disproof \
  CHFContinuumDisproof.chf_h2plus_continuum_at_twenty CHFContinuumDisproof.hydrogen_trial_expansion CHFContinuumDisproof.neutral_hydrogen_trial_strict_upper \
  CHFContinuumDisproof.neutral_hydrogen_exact_ground CHFContinuumDisproof.chf_neutral_hydrogen_upper_bound_disproof CHFContinuumDisproof.hydrogen_cutoff_1s_radial_integral \
  CHFContinuumDisproof.hydrogen_cutoff_2p_radial_integral CHFContinuumDisproof.exp_neg_nat_upper CHFContinuumDisproof.hydrogen_cutoff_tail_bounds \
  CHFContinuumDisproof.hydrogen_cutoff_errors CHFContinuumDisproof.hydrogen_coupling_gt_one_sixty_fourth CHFContinuumDisproof.hydrogen_cutoff_exchange_lower \
  CHFContinuumDisproof.cutoff_hydrogen_site_upper CHFContinuumDisproof.neutral_h2_intersite_kernel CHFContinuumDisproof.chf_neutral_h2_continuum_upper_bound_disproof \
  CHFContinuumDisproof.neutral_h2_gap_positive
scripts/verify_axioms.sh --profile standard_only Conjectures.MullerQ2Atomic.PowerFunctionalSharpThreshold \
  PowerFunctionalSharpThreshold.power_young_minimum PowerFunctionalSharpThreshold.power_young_scaled PowerFunctionalSharpThreshold.chf_rounding_strict \
  PowerFunctionalSharpThreshold.chf_rounding_nonneg PowerFunctionalSharpThreshold.low_energy_excess PowerFunctionalSharpThreshold.tail_power_trace \
  PowerFunctionalSharpThreshold.leading_two_trace_bound PowerFunctionalSharpThreshold.chf_correction_trace_weights PowerFunctionalSharpThreshold.power_natural_orbital_rounding \
  PowerFunctionalSharpThreshold.chf_natural_orbital_rounding PowerFunctionalSharpThreshold.pair_coupling_radial_formula PowerFunctionalSharpThreshold.pair_drop_exact \
  PowerFunctionalSharpThreshold.rayleigh_quotient_drop PowerFunctionalSharpThreshold.hf_square_completion PowerFunctionalSharpThreshold.radial_response_slope_upper \
  PowerFunctionalSharpThreshold.hf_reference_lower_scaled PowerFunctionalSharpThreshold.centered_rayleigh_quotient PowerFunctionalSharpThreshold.two_determinant_reference_upper \
  PowerFunctionalSharpThreshold.HeLikeContinuumModel.power_le_hf PowerFunctionalSharpThreshold.HeLikeContinuumModel.power_inf_mono PowerFunctionalSharpThreshold.HeLikeContinuumModel.muller_le_power_and_hf \
  PowerFunctionalSharpThreshold.HeLikeContinuumModel.hf_reference_lower PowerFunctionalSharpThreshold.HeLikeContinuumModel.exact_reference_upper PowerFunctionalSharpThreshold.HeLikeContinuumModel.chf_eq_hf \
  PowerFunctionalSharpThreshold.HeLikeContinuumModel.power_lower_from_rounding PowerFunctionalSharpThreshold.HeLikeContinuumModel.power_one_eq_hf PowerFunctionalSharpThreshold.heLikeContinuumModel_nonempty \
  PowerFunctionalSharpThreshold.chf_he_like_lower_bound_disproof PowerFunctionalSharpThreshold.power_functional_alpha_one PowerFunctionalSharpThreshold.chf_he_like_gap_positive \
  PowerFunctionalSharpThreshold.power_functional_sharp_threshold_general PowerFunctionalSharpThreshold.power_functional_alpha_three_quarters PowerFunctionalSharpThreshold.power_functional_alpha_two_thirds \
  PowerFunctionalSharpThreshold.power_functional_alpha_three_fifths PowerFunctionalSharpThreshold.power_gap_positive
scripts/verify_axioms.sh --profile standard_only Conjectures.MullerQ2Atomic.MullerQ2NeonContinuum \
  MullerQ2NeonContinuum.loss_constants MullerQ2NeonContinuum.offset_constants MullerQ2NeonContinuum.spectral_gap \
  MullerQ2NeonContinuum.shifted_kinetic_form MullerQ2NeonContinuum.localization_norms MullerQ2NeonContinuum.trace_sqrt_bound \
  MullerQ2NeonContinuum.core_coulomb MullerQ2NeonContinuum.prelocalization MullerQ2NeonContinuum.prelocalization_quadratic \
  MullerQ2NeonContinuum.localized_quadratic_loss MullerQ2NeonContinuum.localized_spectral_cut MullerQ2NeonContinuum.rounding \
  MullerQ2NeonContinuum.rounding_angular_multiplicities MullerQ2NeonContinuum.rounding_norms MullerQ2NeonContinuum.exchange_monotonicity \
  MullerQ2NeonContinuum.virtual_projection_identity MullerQ2NeonContinuum.virtual_projection MullerQ2NeonContinuum.virtual_remainder \
  MullerQ2NeonContinuum.virtual_square_completion MullerQ2NeonContinuum.singles_projection_identity MullerQ2NeonContinuum.singles_projection \
  MullerQ2NeonContinuum.singles_remainder MullerQ2NeonContinuum.singles_square_completion MullerQ2NeonContinuum.angular_tail_constant \
  MullerQ2NeonContinuum.angular_tail_sum MullerQ2NeonContinuum.muller_sturmian_offsets MullerQ2NeonContinuum.muller_angular_tail \
  MullerQ2NeonContinuum.muller_lower_scaled MullerQ2NeonContinuum.shifted_ten_electron_form MullerQ2NeonContinuum.exact_trial_interaction_bound \
  MullerQ2NeonContinuum.ten_electron_pair_bound MullerQ2NeonContinuum.trial_receipt_constants MullerQ2NeonContinuum.exact_trial_certificate \
  MullerQ2NeonContinuum.trial_rayleigh_identity MullerQ2NeonContinuum.normalized_offset_upper MullerQ2NeonContinuum.exact_trial_rayleigh_upper \
  MullerQ2NeonContinuum.NeonContinuumModel.muller_lower MullerQ2NeonContinuum.NeonContinuumModel.exact_upper MullerQ2NeonContinuum.finite_charge_cutoff \
  MullerQ2NeonContinuum.muller_q2_neon_continuum_disproof MullerQ2NeonContinuum.muller_q2_neon_continuum_disproof_nat MullerQ2NeonContinuum.muller_q2_neon_continuum_asymptotic \
  MullerQ2NeonContinuum.neon_continuum_model_nonvacuous
```

### SA-Conjecture-2DLJ5to7-GlobalOptimality-v1

```yaml
record_id: SA-Conjecture-2DLJ5to7-GlobalOptimality-v1
audit_kind: catalog_entry
entry_id: Conjecture-2DLJ5to7-GlobalOptimality
module: Conjectures/MorseAnd2DLJ
watched_files:
  - Conjectures/MorseAnd2DLJ/GeneralRigidityUniqueness.lean
  - Conjectures/MorseAnd2DLJ/GeneralSoundnessKernel.lean
  - Conjectures/MorseAnd2DLJ/LJ2DSeparationAndWitness.lean
  - Conjectures/MorseAnd2DLJ/Main.lean
  - Conjectures/MorseAnd2DLJ/MorseSeparationAndTransition.lean
  - Conjectures/MorseAnd2DLJ/DERIVATION.md
  - Conjectures/MorseAnd2DLJ/README.md
  - Conjectures/MorseAnd2DLJ/certificates/manifest.json
  - Conjectures/MorseAnd2DLJ/certificates/master_lj2d_4_7_report.json
  - Conjectures/MorseAnd2DLJ/paper/main.tex
  - lake-manifest.json
  - lean-toolchain
audited_commit: 620b4b4ba67f82766f1aef1448e9a852e3248c7c
scope: full_registered_decls
derived_status: current
auditors:
  claude_opus_5_5: verified_with_caveats
  gpt_6_2_astra: needs_revision
verdict: needs_revision
audited_declarations_count: 106
audited_declarations:
  - GeneralSoundnessKernel.edge_inner_eq_sqDist
  - GeneralSoundnessKernel.traceless_tensor_gram_sum_squares
  - GeneralSoundnessKernel.traceless_tensor_gram_psd
  - GeneralSoundnessKernel.traceless_tensor_gram_psd_dim2
  - GeneralSoundnessKernel.traceless_tensor_gram_psd_dim3
  - GeneralSoundnessKernel.lifted_tensor_entry_eq
  - GeneralSoundnessKernel.traceless_tensor_lifted_cut_nonneg
  - GeneralSoundnessKernel.centered_gram_psd
  - GeneralSoundnessKernel.centered_gram_sqDist
  - GeneralSoundnessKernel.centered_gram_eq_double_centered
  - GeneralSoundnessKernel.double_centered_distance_psd
  - GeneralSoundnessKernel.centered_gram_trace_sq_le
  - GeneralSoundnessKernel.sum_sqDist
  - GeneralSoundnessKernel.sum_sqDist_sq
  - GeneralSoundnessKernel.rank_d_distance_moment_ineq
  - GeneralSoundnessKernel.rank_d_distance_moment_ineq_dim2
  - GeneralSoundnessKernel.rank_d_distance_moment_ineq_dim3
  - GeneralSoundnessKernel.rank_d_centered_distance_moment_ineq
  - GeneralSoundnessKernel.rank_d_centered_distance_moment_ineq_dim2
  - GeneralSoundnessKernel.rank_d_centered_distance_moment_ineq_dim3
  - GeneralSoundnessKernel.shor_lift_psd
  - GeneralSoundnessKernel.lp_sdp_dual_certificate_sound
  - GeneralSoundnessKernel.farkas_infeasibility_sound
  - GeneralSoundnessKernel.lp_sdp_dual_certificate_sound_of_zero_residual
  - GeneralSoundnessKernel.farkas_infeasibility_sound_of_zero_residual
  - GeneralSoundnessKernel.unordered_pairs_card
  - GeneralSoundnessKernel.energy_ge_weak_edge_count
  - GeneralSoundnessKernel.weak_edge_count_le
  - GeneralSoundnessKernel.retained_pairs_card
  - GeneralSoundnessKernel.incident_pairs_card
  - GeneralSoundnessKernel.vertex_deletion_energy_lower_bound
  - GeneralRigidityUniqueness.projector_frobenius_contraction
  - GeneralRigidityUniqueness.gram_from_squared_distances
  - GeneralRigidityUniqueness.gram_frob_le_half_dist_sq
  - GeneralRigidityUniqueness.gram_diff_eq_sym_product
  - GeneralRigidityUniqueness.sym_product_frobenius_lower
  - GeneralRigidityUniqueness.procrustes_configuration_gram_lower
  - GeneralRigidityUniqueness.procrustes_cross_gram_square_lower
  - GeneralRigidityUniqueness.procrustes_cross_gram_lower
  - GeneralRigidityUniqueness.procrustes_midpoint_gram_lower
  - GeneralRigidityUniqueness.procrustes_displacement_bound
  - GeneralRigidityUniqueness.orthogonal_group_isCompact
  - GeneralRigidityUniqueness.exists_orthogonal_procrustes
  - GeneralRigidityUniqueness.procrustes_cross_posSemidef
  - GeneralRigidityUniqueness.procrustes_orthogonal_to_rigid_motions
  - GeneralRigidityUniqueness.procrustes_gram_bound
  - GeneralRigidityUniqueness.procrustes_displacement_le_gram_error
  - GeneralRigidityUniqueness.centered_center
  - GeneralRigidityUniqueness.gram_center
  - GeneralRigidityUniqueness.procrustes_glue_of_gram_bound
  - GeneralRigidityUniqueness.congruent_collisionFree
  - GeneralRigidityUniqueness.procrustes_glue_of_distance_bound
  - GeneralRigidityUniqueness.pairEnergy_symmetryInvariant
  - GeneralRigidityUniqueness.taylor_second_order_integral_remainder
  - GeneralRigidityUniqueness.taylor_second_order_integral_coercivity
  - GeneralRigidityUniqueness.gershgorin_lower_bound
  - GeneralRigidityUniqueness.gershgorin_posDef
  - GeneralRigidityUniqueness.sliced_hessian_integral_coercivity
  - GeneralRigidityUniqueness.sliced_hessian_strict_minimum
  - GeneralRigidityUniqueness.isOpen_collisionFree
  - GeneralRigidityUniqueness.congruent_globalMinimizer
  - GeneralRigidityUniqueness.global_minimizer_stationary
  - GeneralRigidityUniqueness.global_optimality_and_uniqueness_assembly
  - GeneralRigidityUniqueness.global_optimality_and_uniqueness_of_stationary_gluing
  - LJ2DSeparationAndWitness.ljPair_ge_neg_one
  - LJ2DSeparationAndWitness.ljPair_strictAntiOn
  - LJ2DSeparationAndWitness.ljPair_strictMonoOn
  - LJ2DSeparationAndWitness.ljPair_eq_neg_one_iff
  - LJ2DSeparationAndWitness.ljPair_ge_neg_tau_iff_branches
  - LJ2DSeparationAndWitness.ljPair_eliminates_short_weak
  - LJ2DSeparationAndWitness.lj2d_3_global_min_and_unique
  - LJ2DSeparationAndWitness.lj2d_3_equilateral_witness
  - LJ2DSeparationAndWitness.lj2d_4_witness_upper_bound
  - LJ2DSeparationAndWitness.lj2d_5_witness_upper_bound
  - LJ2DSeparationAndWitness.lj2d_6_witness_upper_bound
  - LJ2DSeparationAndWitness.lj2d_7_witness_upper_bound
  - LJ2DSeparationAndWitness.lj2d_8_witness_upper_bound
  - LJ2DSeparationAndWitness.lj2d_7_centered_hexagon_upper_bound
  - LJ2DSeparationAndWitness.lj2d_sublevel_star_budget_rmin
  - LJ2DSeparationAndWitness.ljEnergy_hasDerivAt_translateParticle_zero
  - LJ2DSeparationAndWitness.lj2d_stationary_axial_force_balance
  - LJ2DSeparationAndWitness.lj2d_stationary_virial_zero
  - LJ2DSeparationAndWitness.plane_four_points_max_sqDist_ge_two_rmin_sq
  - MorseSeparationAndTransition.morsePair_ge_neg_one
  - MorseSeparationAndTransition.morsePair_eq_neg_one_iff
  - MorseSeparationAndTransition.morsePair_strictAntiOn
  - MorseSeparationAndTransition.morsePair_strictMonoOn
  - MorseSeparationAndTransition.morseU_sq_hasDerivAt
  - MorseSeparationAndTransition.morseU_sq_second_deriv
  - MorseSeparationAndTransition.morseU_sq_second_deriv_pos
  - MorseSeparationAndTransition.morseU_sq_strictConvexOn
  - MorseSeparationAndTransition.exp_taylor_lower_bound
  - MorseSeparationAndTransition.exp_taylor_upper_bound
  - MorseSeparationAndTransition.morse4_global_min_and_unique
  - MorseSeparationAndTransition.morse4_tetrahedron_attains
  - MorseSeparationAndTransition.morse_sublevel_star_budget_rmin
  - MorseSeparationAndTransition.morse_stationary_virial_zero
  - MorseSeparationAndTransition.morse_stationary_axial_force_balance
  - MorseSeparationAndTransition.morse8_witnesses_collisionFree
  - MorseSeparationAndTransition.morse8_rho3_D2d_upper_bound
  - MorseSeparationAndTransition.morse8_rho6_Cs_upper_bound
  - MorseSeparationAndTransition.morse8_rho3_D2d_lt_Cs
  - MorseSeparationAndTransition.morse8_rho6_Cs_lt_D2d
  - MorseSeparationAndTransition.exists_morse8_energy_crossover
  - MorseSeparationAndTransition.morse8_D2d_not_equiv_Cs
  - MorseSeparationAndTransition.morse8_structural_phase_transition
```

- **`checks.symbol`**: All 106 registered FQNs resolve uniquely to public theorems across 4 modules (`GeneralSoundnessKernel` 31, `GeneralRigidityUniqueness` 33, `LJ2DSeparationAndWitness` 19, `MorseSeparationAndTransition` 23), with zero `sorry`/`admit`/`axiom`/`native_decide` and 10 `decide +kernel` checks. Unconditional Lean results include 2D `LJ_3` global optimality/uniqueness (`E ≥ -3`), 3D `Morse_4` global optimality/uniqueness (`E ≥ -6` for all `ρ > 0`), rational witness upper bounds for 2D `LJ_4..8` (including centered-hexagon `LJ_7 < -12.5348665`), rank-`d` moment/LP-SDP/Farkas soundness, Procrustes and Taylor-integral coercivity, and fixed-configuration `Morse_8` energy reversal/crossover; conditional Lean results include `global_optimality_and_uniqueness_assembly`, `global_optimality_and_uniqueness_of_stationary_gluing`, and `morse8_structural_phase_transition`.
- **`checks.premises`**: `global_optimality_and_uniqueness_assembly` consumes collision-free stationary `Y`, symmetry invariance, `E Y ≤ U`, `SlicedHessianCertificate`, weak-graph partition (`hpartition`), exclusion (`hexclude`), and rigid-slice gluing (`hglue`); the stationary-gluing variant adds attainment and differentiability. Concrete per-`N` (`N = 5, 6, 7`) certificates are not instantiated in Lean (discharged externally by solver-free Python replay of 198 SHA-256-locked certificates). `morse8_structural_phase_transition` assumes every global minimizer at `ρ = 3` (resp. `6`) lies within squared-distance error `ε < 1/2` of the `D_{2d}` (resp. `C_s`) witness.
- **`checks.strength`** (`needs_revision`): **`needs_revision` (manuscript prose precision; 0 broken Lean proofs)**: The registry title accurately scopes the Lean suite as a conditional assembly, and all 106 Lean theorems are sound, but two manuscript wording overstatements require correction before `v2` re-audit: (1) **Abstract point-group overclaim (`paper/main.tex:78`)**: labels the unique global minimizers of `LJ_5` and `LJ_6` as `C_s` without qualification, whereas the body (`main.tex:268, 282, 304`) restricts `C_s` to the reference geometry and `certificates/master_lj2d_4_7_report.json` records `levels.5.point_group = null` and `levels.6.point_group = null` (only `levels.7.point_group = "C6v"` is certified); (2) **Overbroad `CollisionFree` quantifier claim (`paper/main.tex:605`)**: states that *every* energy, separation, rigidity, and uniqueness theorem across the three Layer A files restricts quantification strictly to `CollisionFree X`, whereas abstract theorems such as `GeneralRigidityUniqueness.sliced_hessian_strict_minimum` (`GeneralRigidityUniqueness.lean:1074`) are stated for an abstract `E` and slice without a `CollisionFree` parameter.
- **`boundaries`**: **Actionable revision items**: (i) qualify `paper/main.tex:78` so `C_s` for `LJ_5`/`LJ_6` refers to the reference geometry (matching the body and `master_lj2d_4_7_report.json`); (ii) narrow `paper/main.tex:605` so `CollisionFree` is attributed to configuration-level global-extremum, assembly, and separation theorems rather than every rigidity lemma; (iii) update stale `Lean 4.34.1` strings in `paper/main.tex` to `v4.36.0`. Additional caveats: the paper's "83 public theorems" counts the 3 planar modules (`31 + 33 + 19`), excluding the 23 Morse declarations; `N = 5, 6, 7` global optimality and exact `E_7^* = -149827467/11952857` rely on the external 198-certificate Python replay.
- **`evidence`**: Primary references: Companion paper `Conjectures/MorseAnd2DLJ/paper/main.tex` (Zenodo DOI `10.5281/zenodo.25106421`; `DERIVATION.md`; `certificates/master_lj2d_4_7_report.json`). The `standard_only` axiom profile is certified by repository CI on `audited_commit` (`620b4b4ba67f82766f1aef1448e9a852e3248c7c`); both blind semantic reviews were strictly read-only source inspections without rebuilding or re-running the external Python replay. Reproducible axiom-audit command(s):

```bash
scripts/verify_axioms.sh --profile standard_only Conjectures.MorseAnd2DLJ.GeneralSoundnessKernel \
  GeneralSoundnessKernel.edge_inner_eq_sqDist GeneralSoundnessKernel.traceless_tensor_gram_sum_squares GeneralSoundnessKernel.traceless_tensor_gram_psd \
  GeneralSoundnessKernel.traceless_tensor_gram_psd_dim2 GeneralSoundnessKernel.traceless_tensor_gram_psd_dim3 GeneralSoundnessKernel.lifted_tensor_entry_eq \
  GeneralSoundnessKernel.traceless_tensor_lifted_cut_nonneg GeneralSoundnessKernel.centered_gram_psd GeneralSoundnessKernel.centered_gram_sqDist \
  GeneralSoundnessKernel.centered_gram_eq_double_centered GeneralSoundnessKernel.double_centered_distance_psd GeneralSoundnessKernel.centered_gram_trace_sq_le \
  GeneralSoundnessKernel.sum_sqDist GeneralSoundnessKernel.sum_sqDist_sq GeneralSoundnessKernel.rank_d_distance_moment_ineq \
  GeneralSoundnessKernel.rank_d_distance_moment_ineq_dim2 GeneralSoundnessKernel.rank_d_distance_moment_ineq_dim3 GeneralSoundnessKernel.rank_d_centered_distance_moment_ineq \
  GeneralSoundnessKernel.rank_d_centered_distance_moment_ineq_dim2 GeneralSoundnessKernel.rank_d_centered_distance_moment_ineq_dim3 GeneralSoundnessKernel.shor_lift_psd \
  GeneralSoundnessKernel.lp_sdp_dual_certificate_sound GeneralSoundnessKernel.farkas_infeasibility_sound GeneralSoundnessKernel.lp_sdp_dual_certificate_sound_of_zero_residual \
  GeneralSoundnessKernel.farkas_infeasibility_sound_of_zero_residual GeneralSoundnessKernel.unordered_pairs_card GeneralSoundnessKernel.energy_ge_weak_edge_count \
  GeneralSoundnessKernel.weak_edge_count_le GeneralSoundnessKernel.retained_pairs_card GeneralSoundnessKernel.incident_pairs_card \
  GeneralSoundnessKernel.vertex_deletion_energy_lower_bound
scripts/verify_axioms.sh --profile standard_only Conjectures.MorseAnd2DLJ.GeneralRigidityUniqueness \
  GeneralRigidityUniqueness.projector_frobenius_contraction GeneralRigidityUniqueness.gram_from_squared_distances GeneralRigidityUniqueness.gram_frob_le_half_dist_sq \
  GeneralRigidityUniqueness.gram_diff_eq_sym_product GeneralRigidityUniqueness.sym_product_frobenius_lower GeneralRigidityUniqueness.procrustes_configuration_gram_lower \
  GeneralRigidityUniqueness.procrustes_cross_gram_square_lower GeneralRigidityUniqueness.procrustes_cross_gram_lower GeneralRigidityUniqueness.procrustes_midpoint_gram_lower \
  GeneralRigidityUniqueness.procrustes_displacement_bound GeneralRigidityUniqueness.orthogonal_group_isCompact GeneralRigidityUniqueness.exists_orthogonal_procrustes \
  GeneralRigidityUniqueness.procrustes_cross_posSemidef GeneralRigidityUniqueness.procrustes_orthogonal_to_rigid_motions GeneralRigidityUniqueness.procrustes_gram_bound \
  GeneralRigidityUniqueness.procrustes_displacement_le_gram_error GeneralRigidityUniqueness.centered_center GeneralRigidityUniqueness.gram_center \
  GeneralRigidityUniqueness.procrustes_glue_of_gram_bound GeneralRigidityUniqueness.congruent_collisionFree GeneralRigidityUniqueness.procrustes_glue_of_distance_bound \
  GeneralRigidityUniqueness.pairEnergy_symmetryInvariant GeneralRigidityUniqueness.taylor_second_order_integral_remainder GeneralRigidityUniqueness.taylor_second_order_integral_coercivity \
  GeneralRigidityUniqueness.gershgorin_lower_bound GeneralRigidityUniqueness.gershgorin_posDef GeneralRigidityUniqueness.sliced_hessian_integral_coercivity \
  GeneralRigidityUniqueness.sliced_hessian_strict_minimum GeneralRigidityUniqueness.isOpen_collisionFree GeneralRigidityUniqueness.congruent_globalMinimizer \
  GeneralRigidityUniqueness.global_minimizer_stationary GeneralRigidityUniqueness.global_optimality_and_uniqueness_assembly GeneralRigidityUniqueness.global_optimality_and_uniqueness_of_stationary_gluing
scripts/verify_axioms.sh --profile standard_only Conjectures.MorseAnd2DLJ.LJ2DSeparationAndWitness \
  LJ2DSeparationAndWitness.ljPair_ge_neg_one LJ2DSeparationAndWitness.ljPair_strictAntiOn LJ2DSeparationAndWitness.ljPair_strictMonoOn \
  LJ2DSeparationAndWitness.ljPair_eq_neg_one_iff LJ2DSeparationAndWitness.ljPair_ge_neg_tau_iff_branches LJ2DSeparationAndWitness.ljPair_eliminates_short_weak \
  LJ2DSeparationAndWitness.lj2d_3_global_min_and_unique LJ2DSeparationAndWitness.lj2d_3_equilateral_witness LJ2DSeparationAndWitness.lj2d_4_witness_upper_bound \
  LJ2DSeparationAndWitness.lj2d_5_witness_upper_bound LJ2DSeparationAndWitness.lj2d_6_witness_upper_bound LJ2DSeparationAndWitness.lj2d_7_witness_upper_bound \
  LJ2DSeparationAndWitness.lj2d_8_witness_upper_bound LJ2DSeparationAndWitness.lj2d_7_centered_hexagon_upper_bound LJ2DSeparationAndWitness.lj2d_sublevel_star_budget_rmin \
  LJ2DSeparationAndWitness.ljEnergy_hasDerivAt_translateParticle_zero LJ2DSeparationAndWitness.lj2d_stationary_axial_force_balance LJ2DSeparationAndWitness.lj2d_stationary_virial_zero \
  LJ2DSeparationAndWitness.plane_four_points_max_sqDist_ge_two_rmin_sq
scripts/verify_axioms.sh --profile standard_only Conjectures.MorseAnd2DLJ.MorseSeparationAndTransition \
  MorseSeparationAndTransition.morsePair_ge_neg_one MorseSeparationAndTransition.morsePair_eq_neg_one_iff MorseSeparationAndTransition.morsePair_strictAntiOn \
  MorseSeparationAndTransition.morsePair_strictMonoOn MorseSeparationAndTransition.morseU_sq_hasDerivAt MorseSeparationAndTransition.morseU_sq_second_deriv \
  MorseSeparationAndTransition.morseU_sq_second_deriv_pos MorseSeparationAndTransition.morseU_sq_strictConvexOn MorseSeparationAndTransition.exp_taylor_lower_bound \
  MorseSeparationAndTransition.exp_taylor_upper_bound MorseSeparationAndTransition.morse4_global_min_and_unique MorseSeparationAndTransition.morse4_tetrahedron_attains \
  MorseSeparationAndTransition.morse_sublevel_star_budget_rmin MorseSeparationAndTransition.morse_stationary_virial_zero MorseSeparationAndTransition.morse_stationary_axial_force_balance \
  MorseSeparationAndTransition.morse8_witnesses_collisionFree MorseSeparationAndTransition.morse8_rho3_D2d_upper_bound MorseSeparationAndTransition.morse8_rho6_Cs_upper_bound \
  MorseSeparationAndTransition.morse8_rho3_D2d_lt_Cs MorseSeparationAndTransition.morse8_rho6_Cs_lt_D2d MorseSeparationAndTransition.exists_morse8_energy_crossover \
  MorseSeparationAndTransition.morse8_D2d_not_equiv_Cs MorseSeparationAndTransition.morse8_structural_phase_transition
```

### SA-Conjecture-CatalysisHopf-ERK-v1

```yaml
record_id: SA-Conjecture-CatalysisHopf-ERK-v1
audit_kind: catalog_entry
entry_id: Conjecture-CatalysisHopf-ERK
module: Conjectures/CatalysisHopfERK
watched_files:
  - Conjectures/CatalysisHopfERK/ERK/CurveDifferentiation.lean
  - Conjectures/CatalysisHopfERK/ERK/Defs.lean
  - Conjectures/CatalysisHopfERK/ERK/Degree.lean
  - Conjectures/CatalysisHopfERK/ERK/Elimination.lean
  - Conjectures/CatalysisHopfERK/ERK/Frames.lean
  - Conjectures/CatalysisHopfERK/ERK/FullPolynomialMatrix.lean
  - Conjectures/CatalysisHopfERK/ERK/FullStability.lean
  - Conjectures/CatalysisHopfERK/ERK/Gershgorin.lean
  - Conjectures/CatalysisHopfERK/ERK/IntervalMatrix.lean
  - Conjectures/CatalysisHopfERK/ERK/Jacobian.lean
  - Conjectures/CatalysisHopfERK/ERK/JacobianEntries.lean
  - Conjectures/CatalysisHopfERK/ERK/KineticMinor.lean
  - Conjectures/CatalysisHopfERK/ERK/KonZeroPolynomialMatrix.lean
  - Conjectures/CatalysisHopfERK/ERK/KonZeroStability.lean
  - Conjectures/CatalysisHopfERK/ERK/NegativeBranch.lean
  - Conjectures/CatalysisHopfERK/ERK/Nonphysical.lean
  - Conjectures/CatalysisHopfERK/ERK/ODE.lean
  - Conjectures/CatalysisHopfERK/ERK/PhysicalBranch.lean
  - Conjectures/CatalysisHopfERK/ERK/Quadratic.lean
  - Conjectures/CatalysisHopfERK/ERK/Reduction.lean
  - Conjectures/CatalysisHopfERK/ERK/RootIntervals.lean
  - Conjectures/CatalysisHopfERK/ERK/Sharpness.lean
  - Conjectures/CatalysisHopfERK/ERK/Slope.lean
  - Conjectures/CatalysisHopfERK/ERK/StabilitySign.lean
  - Conjectures/CatalysisHopfERK/ERK/StableCount.lean
  - Conjectures/CatalysisHopfERK/ERK/StableWitnesses.lean
  - Conjectures/CatalysisHopfERK/ERK/Statement.lean
  - Conjectures/CatalysisHopfERK/ERK/Stoichiometry.lean
  - Conjectures/CatalysisHopfERK/ERK/Tangents.lean
  - Conjectures/CatalysisHopfERK/ERK/UpperBound.lean
  - Conjectures/CatalysisHopfERK/ERK/WitnessFull.lean
  - Conjectures/CatalysisHopfERK/ERK/WitnessKonZero.lean
  - Conjectures/CatalysisHopfERK/FeliuKaihnsa/Certificates.lean
  - Conjectures/CatalysisHopfERK/FeliuKaihnsa/Counterexamples.lean
  - Conjectures/CatalysisHopfERK/FeliuKaihnsa/Crossing.lean
  - Conjectures/CatalysisHopfERK/FeliuKaihnsa/Defs.lean
  - Conjectures/CatalysisHopfERK/FeliuKaihnsa/Exclusions.lean
  - Conjectures/CatalysisHopfERK/FeliuKaihnsa/Hurwitz.lean
  - Conjectures/CatalysisHopfERK/FeliuKaihnsa/Lyapunov.lean
  - Conjectures/CatalysisHopfERK/FeliuKaihnsa/Minimality.lean
  - Conjectures/CatalysisHopfERK/FeliuKaihnsa/Net4Hopf.lean
  - Conjectures/CatalysisHopfERK/FeliuKaihnsa/Net4Lyapunov.lean
  - Conjectures/CatalysisHopfERK/FeliuKaihnsa/Net4MinimalRank2.lean
  - Conjectures/CatalysisHopfERK/FeliuKaihnsa/Net5Hopf.lean
  - Conjectures/CatalysisHopfERK/FeliuKaihnsa/Net5Lyapunov.lean
  - Conjectures/CatalysisHopfERK/FeliuKaihnsa/Net5Simultaneous.lean
  - Conjectures/CatalysisHopfERK/FeliuKaihnsa/NetLVReverseBimolecular.lean
  - Conjectures/CatalysisHopfERK/FeliuKaihnsa/PlanarNetworks.lean
  - Conjectures/CatalysisHopfERK/FeliuKaihnsa/Spectral.lean
  - Conjectures/CatalysisHopfERK/FeliuKaihnsa/Statement.lean
  - Conjectures/CatalysisHopfERK/FeliuKaihnsa/TwoSpeciesBoundary.lean
  - Conjectures/CatalysisHopfERK/Main.lean
  - Conjectures/CatalysisHopfERK/scripts/feliu_kaihnsa/Exclusions.lean
  - ChemPaperLib/Kinetics/MassAction.lean
  - ChemPaperLib/Kinetics/Network.lean
  - Conjectures/CatalysisHopfERK/DERIVATION.md
  - Conjectures/CatalysisHopfERK/README.md
  - Conjectures/CatalysisHopfERK/paper/fig_kinase_curve.tex
  - Conjectures/CatalysisHopfERK/paper/fig_network.tex
  - Conjectures/CatalysisHopfERK/paper/main.tex
  - Conjectures/CatalysisHopfERK/paper/tab_eigen_left.tex
  - Conjectures/CatalysisHopfERK/paper/tab_eigen_right.tex
  - Conjectures/CatalysisHopfERK/paper/tab_konzero.tex
  - Conjectures/CatalysisHopfERK/paper/tab_konzero_eigen.tex
  - Conjectures/CatalysisHopfERK/paper/tab_steady.tex
  - Conjectures/CatalysisHopfERK/paper/tab_summary.tex
  - lake-manifest.json
  - lean-toolchain
audited_commit: 620b4b4ba67f82766f1aef1448e9a852e3248c7c
scope: full_registered_decls
derived_status: current
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_2_astra: needs_revision
verdict: needs_revision
audited_declarations_count: 102
audited_declarations:
  - CatalysisHopfERK.ERK.erkFull_five_posEquilibria
  - CatalysisHopfERK.ERK.erkKonZero_three_posEquilibria
  - CatalysisHopfERK.ERK.erkFull_atMost_five_posEquilibria
  - CatalysisHopfERK.ERK.erkKonZero_atMost_three_posEquilibria
  - CatalysisHopfERK.ERK.erkFull_atMost_three_stable_posEquilibria
  - CatalysisHopfERK.ERK.erkKonZero_atMost_two_stable_posEquilibria
  - CatalysisHopfERK.ERK.erkFull_disproves_conjecture_5_10
  - CatalysisHopfERK.ERK.erkKonZero_attains_three_posEquilibria_two_stable
  - CatalysisHopfERK.FeliuKaihnsa.Statement.massActionJac_apply
  - CatalysisHopfERK.FeliuKaihnsa.Statement.jac_flux
  - CatalysisHopfERK.FeliuKaihnsa.Statement.root_isStoich
  - CatalysisHopfERK.FeliuKaihnsa.Statement.eigen_charpoly
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net5_motif
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net5_channels
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net5_molecularity
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net5_stoich
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net5_positive
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net5_equilibrium
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net5_jacobian
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net5_witness_on_branch
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net5_charpoly
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net5_pair
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net5_third_eigenvalue
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net5_branch_eq
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net5_branch_charpoly
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net5_eigenvalue_data
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net5_crossing
  - CatalysisHopfERK.FeliuKaihnsa.Statement.translated5_real
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net5Deleted_flux
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net5Deleted_charpoly
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net5Deleted_jac
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net5Deleted_no_crossing
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net5Deleted_no_pair
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net5Deleted_distinct
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net4_motif
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net4_channels
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net4_conservation
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net4_positive
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net4_equilibrium
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net4_reduced_jacobian
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net4_witness_rate
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net4_jacobian
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net4_charpoly
  - CatalysisHopfERK.FeliuKaihnsa.Statement.onLeaf_apply
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net4_pair
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net4_zero_not_stoich
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net4_branch
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net4_eigenvalue_data
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net4_crossing
  - CatalysisHopfERK.FeliuKaihnsa.Statement.translated4_real
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net4Deleted_flux
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net4Deleted_jac
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net4Deleted_charpoly
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net4Deleted_distinct
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net4Deleted_no_crossing
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net4Deleted_reduced
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net4Deleted_no_pair
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net4Deleted_reduced_distinct
  - CatalysisHopfERK.FeliuKaihnsa.Statement.netLV_motif
  - CatalysisHopfERK.FeliuKaihnsa.Statement.netLV_channels
  - CatalysisHopfERK.FeliuKaihnsa.Statement.netLV_stoich
  - CatalysisHopfERK.FeliuKaihnsa.Statement.lvUnit_positive
  - CatalysisHopfERK.FeliuKaihnsa.Statement.lvUnit_equilibrium
  - CatalysisHopfERK.FeliuKaihnsa.Statement.lvUnit_pair
  - CatalysisHopfERK.FeliuKaihnsa.Statement.netLV_positive
  - CatalysisHopfERK.FeliuKaihnsa.Statement.netLV_equilibrium
  - CatalysisHopfERK.FeliuKaihnsa.Statement.netLV_charpoly
  - CatalysisHopfERK.FeliuKaihnsa.Statement.netLV_jacobian
  - CatalysisHopfERK.FeliuKaihnsa.Statement.netLVFull_flux
  - CatalysisHopfERK.FeliuKaihnsa.Statement.netLVFull_jac
  - CatalysisHopfERK.FeliuKaihnsa.Statement.netLVFull_no_crossing
  - CatalysisHopfERK.FeliuKaihnsa.Statement.netLVFull_charpoly
  - CatalysisHopfERK.FeliuKaihnsa.Statement.netLVFull_no_pair
  - CatalysisHopfERK.FeliuKaihnsa.Statement.netLVDeleted_flux
  - CatalysisHopfERK.FeliuKaihnsa.Statement.netLVDeleted_jac
  - CatalysisHopfERK.FeliuKaihnsa.Statement.netLVDeleted_charpoly
  - CatalysisHopfERK.FeliuKaihnsa.Statement.netLVDeleted_distinct
  - CatalysisHopfERK.FeliuKaihnsa.Statement.planar_discriminants
  - CatalysisHopfERK.FeliuKaihnsa.Statement.hasFDerivAt_massActionVF
  - CatalysisHopfERK.FeliuKaihnsa.Statement.four_channels_needed
  - CatalysisHopfERK.FeliuKaihnsa.Statement.removal_preserves_stoich
  - CatalysisHopfERK.FeliuKaihnsa.Statement.five_reaction_counterexamples
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net5_crossing_family
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net5_lyapunov
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net5Deleted_hurwitz
  - CatalysisHopfERK.FeliuKaihnsa.Statement.four_reaction_counterexamples
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net4_stoich
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net4_rank
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net4_reduced_charpoly
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net4_crossing_family
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net4_lyapunov
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net4Deleted_trace_zero
  - CatalysisHopfERK.FeliuKaihnsa.Statement.bimolecular_counterexamples
  - CatalysisHopfERK.FeliuKaihnsa.Statement.netLV_bimolecular
  - CatalysisHopfERK.FeliuKaihnsa.Statement.lvUnit_charpoly
  - CatalysisHopfERK.FeliuKaihnsa.Statement.netLVFull_hurwitz
  - CatalysisHopfERK.FeliuKaihnsa.Statement.netLVDeleted_hurwitz
  - CatalysisHopfERK.FeliuKaihnsa.Statement.two_species_full
  - CatalysisHopfERK.FeliuKaihnsa.Statement.two_species_deleted
  - CatalysisHopfERK.FeliuKaihnsa.Statement.planar_charpoly_containment
  - CatalysisHopfERK.FeliuKaihnsa.Statement.two_species_containment
  - CatalysisHopfERK.FeliuKaihnsa.Statement.planar_reduced_containment
```

- **`checks.symbol`**: All 102 registered FQNs resolve uniquely across 3 modules (`ERK.Statement`: 8 theorem declarations; `FeliuKaihnsa.Certificates`: 70 aliases; `FeliuKaihnsa.Statement`: 24 aliases, all 94 aliases resolving to proved internal theorems across `FeliuKaihnsa/*`), with zero `sorry`/`admit`/`axiom`/`native_decide`. ERK theorems establish sharp upper bounds and attained rational witnesses `(5, 3)` for the full 12-species, 18-channel network (refuting Conjecture 5.10) and `(3, 2)` with exact class characterization for the `k_on = 0` 17-channel subnetwork. Feliu–Kaihnsa theorems verify three reverse-step deletion counterexample families (`net5`, `net4`, `netLV`) with explicit Jacobians, characteristic polynomials, crossing speeds (`5/202`, `-355/294`), first Lyapunov coefficients (`-6985/34138`, `-448865/132006`), rank-2 minimality, and two-species containment.
- **`checks.premises`**: ERK upper bounds quantify over all strictly positive rate vectors (`18` full / `17` for `k_on = 0`) and positive compatibility classes `IsPos x_0`; `IsHurwitzStable` checks negative real parts on the 9D stoichiometric subspace via kernel-evaluated rational interval matrices (`decide`, not `native_decide`). Witnesses construct states via sign-changing polynomial brackets at totals `(107/25, 37/10, 1)` and `(5, 7/5, 1)`. Deletion counterexamples explicitly verify `IsIsolatedIntermediateMotif`, channel relations, positive rates, and positive equilibria (`four_channels_needed` additionally requires stoichiometric rank `≥ 2`).
- **`checks.strength`** (`needs_revision`): **`needs_revision` (documentary/reproducibility wording; 0 broken Lean proofs)**: Every registered ERK sharp bound and Feliu–Kaihnsa counterexample theorem is sound and faithful, but documentary precision defects require correction before `v2` re-audit: (1) **Root-count misstatement (`DERIVATION.md:252`)**: describes the degree-7 eliminant `P_7` as having "*five positive roots*", whereas `P_7` has **six** positive real roots and one negative root (`paper/main.tex:767–786` lists the 6th positive root in `(3.69, 3.70)` as a non-physical ghost root, confirmed by `P_7(369/100) = 279036005467509/12500000 > 0` and `P_7(37/10) = -39308123159/625 < 0`), of which **five** are *physical* positive roots yielding positive equilibria; (2) **Broken/stale reproducibility command & toolchain (`paper/main.tex:1136` and version lines)**: the printed `verify_axioms.sh` command omits `--profile standard_only` and drops the `Conjectures.` module prefix (`CatalysisHopfERK.ERK.Statement`), and `paper/main.tex` cites stale `Lean 4.34.1` (`v4.36.0` pinned).
- **`boundaries`**: **Actionable revision items**: (i) change `DERIVATION.md:252` from "five positive roots" to "five physical positive roots" (noting the 6th non-physical positive root in `(3.69, 3.70)`); (ii) update the `verify_axioms.sh` command at `paper/main.tex:1136` to include `--profile standard_only` and `Conjectures.CatalysisHopfERK.ERK.Statement`, and update `Lean 4.34.1` strings to `v4.36.0`; (iii) clarify the sub-suite mapping where `PAPERS.md:36` counts all 102 declarations while `paper/main.tex` covers the 8 ERK theorems (94 Feliu–Kaihnsa declarations are documented in `DERIVATION.md`/`README.md`). Additional caveats: `HasSimpleHopfCrossing` certifies local spectral transversality (limit-cycle existence/supercriticality relies on classical Hopf theorem); `netLV` certifies a pure-imaginary pair only (not transversal crossing); Routh-table saddle counts in `main.tex` lie outside the 8 registered ERK theorems.
- **`evidence`**: Primary references: Companion paper `Conjectures/CatalysisHopfERK/paper/main.tex` (Zenodo DOI `10.5281/zenodo.25106429`; `DERIVATION.md`; `README.md`). The `standard_only` axiom profile is certified by repository CI on `audited_commit` (`620b4b4ba67f82766f1aef1448e9a852e3248c7c`); both blind semantic reviews were strictly read-only source inspections without rebuilding. Reproducible axiom-audit command(s):

```bash
scripts/verify_axioms.sh --profile standard_only Conjectures.CatalysisHopfERK.ERK.Statement \
  CatalysisHopfERK.ERK.erkFull_five_posEquilibria CatalysisHopfERK.ERK.erkKonZero_three_posEquilibria CatalysisHopfERK.ERK.erkFull_atMost_five_posEquilibria \
  CatalysisHopfERK.ERK.erkKonZero_atMost_three_posEquilibria CatalysisHopfERK.ERK.erkFull_atMost_three_stable_posEquilibria CatalysisHopfERK.ERK.erkKonZero_atMost_two_stable_posEquilibria \
  CatalysisHopfERK.ERK.erkFull_disproves_conjecture_5_10 CatalysisHopfERK.ERK.erkKonZero_attains_three_posEquilibria_two_stable
scripts/verify_axioms.sh --profile standard_only Conjectures.CatalysisHopfERK.FeliuKaihnsa.Certificates \
  CatalysisHopfERK.FeliuKaihnsa.Statement.massActionJac_apply CatalysisHopfERK.FeliuKaihnsa.Statement.jac_flux CatalysisHopfERK.FeliuKaihnsa.Statement.root_isStoich \
  CatalysisHopfERK.FeliuKaihnsa.Statement.eigen_charpoly CatalysisHopfERK.FeliuKaihnsa.Statement.net5_motif CatalysisHopfERK.FeliuKaihnsa.Statement.net5_channels \
  CatalysisHopfERK.FeliuKaihnsa.Statement.net5_molecularity CatalysisHopfERK.FeliuKaihnsa.Statement.net5_stoich CatalysisHopfERK.FeliuKaihnsa.Statement.net5_positive \
  CatalysisHopfERK.FeliuKaihnsa.Statement.net5_equilibrium CatalysisHopfERK.FeliuKaihnsa.Statement.net5_jacobian CatalysisHopfERK.FeliuKaihnsa.Statement.net5_witness_on_branch \
  CatalysisHopfERK.FeliuKaihnsa.Statement.net5_charpoly CatalysisHopfERK.FeliuKaihnsa.Statement.net5_pair CatalysisHopfERK.FeliuKaihnsa.Statement.net5_third_eigenvalue \
  CatalysisHopfERK.FeliuKaihnsa.Statement.net5_branch_eq CatalysisHopfERK.FeliuKaihnsa.Statement.net5_branch_charpoly CatalysisHopfERK.FeliuKaihnsa.Statement.net5_eigenvalue_data \
  CatalysisHopfERK.FeliuKaihnsa.Statement.net5_crossing CatalysisHopfERK.FeliuKaihnsa.Statement.translated5_real CatalysisHopfERK.FeliuKaihnsa.Statement.net5Deleted_flux \
  CatalysisHopfERK.FeliuKaihnsa.Statement.net5Deleted_charpoly CatalysisHopfERK.FeliuKaihnsa.Statement.net5Deleted_jac CatalysisHopfERK.FeliuKaihnsa.Statement.net5Deleted_no_crossing \
  CatalysisHopfERK.FeliuKaihnsa.Statement.net5Deleted_no_pair CatalysisHopfERK.FeliuKaihnsa.Statement.net5Deleted_distinct CatalysisHopfERK.FeliuKaihnsa.Statement.net4_motif \
  CatalysisHopfERK.FeliuKaihnsa.Statement.net4_channels CatalysisHopfERK.FeliuKaihnsa.Statement.net4_conservation CatalysisHopfERK.FeliuKaihnsa.Statement.net4_positive \
  CatalysisHopfERK.FeliuKaihnsa.Statement.net4_equilibrium CatalysisHopfERK.FeliuKaihnsa.Statement.net4_reduced_jacobian CatalysisHopfERK.FeliuKaihnsa.Statement.net4_witness_rate \
  CatalysisHopfERK.FeliuKaihnsa.Statement.net4_jacobian CatalysisHopfERK.FeliuKaihnsa.Statement.net4_charpoly CatalysisHopfERK.FeliuKaihnsa.Statement.onLeaf_apply \
  CatalysisHopfERK.FeliuKaihnsa.Statement.net4_pair CatalysisHopfERK.FeliuKaihnsa.Statement.net4_zero_not_stoich CatalysisHopfERK.FeliuKaihnsa.Statement.net4_branch \
  CatalysisHopfERK.FeliuKaihnsa.Statement.net4_eigenvalue_data CatalysisHopfERK.FeliuKaihnsa.Statement.net4_crossing CatalysisHopfERK.FeliuKaihnsa.Statement.translated4_real \
  CatalysisHopfERK.FeliuKaihnsa.Statement.net4Deleted_flux CatalysisHopfERK.FeliuKaihnsa.Statement.net4Deleted_jac CatalysisHopfERK.FeliuKaihnsa.Statement.net4Deleted_charpoly \
  CatalysisHopfERK.FeliuKaihnsa.Statement.net4Deleted_distinct CatalysisHopfERK.FeliuKaihnsa.Statement.net4Deleted_no_crossing CatalysisHopfERK.FeliuKaihnsa.Statement.net4Deleted_reduced \
  CatalysisHopfERK.FeliuKaihnsa.Statement.net4Deleted_no_pair CatalysisHopfERK.FeliuKaihnsa.Statement.net4Deleted_reduced_distinct CatalysisHopfERK.FeliuKaihnsa.Statement.netLV_motif \
  CatalysisHopfERK.FeliuKaihnsa.Statement.netLV_channels CatalysisHopfERK.FeliuKaihnsa.Statement.netLV_stoich CatalysisHopfERK.FeliuKaihnsa.Statement.lvUnit_positive \
  CatalysisHopfERK.FeliuKaihnsa.Statement.lvUnit_equilibrium CatalysisHopfERK.FeliuKaihnsa.Statement.lvUnit_pair CatalysisHopfERK.FeliuKaihnsa.Statement.netLV_positive \
  CatalysisHopfERK.FeliuKaihnsa.Statement.netLV_equilibrium CatalysisHopfERK.FeliuKaihnsa.Statement.netLV_charpoly CatalysisHopfERK.FeliuKaihnsa.Statement.netLV_jacobian \
  CatalysisHopfERK.FeliuKaihnsa.Statement.netLVFull_flux CatalysisHopfERK.FeliuKaihnsa.Statement.netLVFull_jac CatalysisHopfERK.FeliuKaihnsa.Statement.netLVFull_no_crossing \
  CatalysisHopfERK.FeliuKaihnsa.Statement.netLVFull_charpoly CatalysisHopfERK.FeliuKaihnsa.Statement.netLVFull_no_pair CatalysisHopfERK.FeliuKaihnsa.Statement.netLVDeleted_flux \
  CatalysisHopfERK.FeliuKaihnsa.Statement.netLVDeleted_jac CatalysisHopfERK.FeliuKaihnsa.Statement.netLVDeleted_charpoly CatalysisHopfERK.FeliuKaihnsa.Statement.netLVDeleted_distinct \
  CatalysisHopfERK.FeliuKaihnsa.Statement.planar_discriminants
scripts/verify_axioms.sh --profile standard_only Conjectures.CatalysisHopfERK.FeliuKaihnsa.Statement \
  CatalysisHopfERK.FeliuKaihnsa.Statement.hasFDerivAt_massActionVF CatalysisHopfERK.FeliuKaihnsa.Statement.four_channels_needed CatalysisHopfERK.FeliuKaihnsa.Statement.removal_preserves_stoich \
  CatalysisHopfERK.FeliuKaihnsa.Statement.five_reaction_counterexamples CatalysisHopfERK.FeliuKaihnsa.Statement.net5_crossing_family CatalysisHopfERK.FeliuKaihnsa.Statement.net5_lyapunov \
  CatalysisHopfERK.FeliuKaihnsa.Statement.net5Deleted_hurwitz CatalysisHopfERK.FeliuKaihnsa.Statement.four_reaction_counterexamples CatalysisHopfERK.FeliuKaihnsa.Statement.net4_stoich \
  CatalysisHopfERK.FeliuKaihnsa.Statement.net4_rank CatalysisHopfERK.FeliuKaihnsa.Statement.net4_reduced_charpoly CatalysisHopfERK.FeliuKaihnsa.Statement.net4_crossing_family \
  CatalysisHopfERK.FeliuKaihnsa.Statement.net4_lyapunov CatalysisHopfERK.FeliuKaihnsa.Statement.net4Deleted_trace_zero CatalysisHopfERK.FeliuKaihnsa.Statement.bimolecular_counterexamples \
  CatalysisHopfERK.FeliuKaihnsa.Statement.netLV_bimolecular CatalysisHopfERK.FeliuKaihnsa.Statement.lvUnit_charpoly CatalysisHopfERK.FeliuKaihnsa.Statement.netLVFull_hurwitz \
  CatalysisHopfERK.FeliuKaihnsa.Statement.netLVDeleted_hurwitz CatalysisHopfERK.FeliuKaihnsa.Statement.two_species_full CatalysisHopfERK.FeliuKaihnsa.Statement.two_species_deleted \
  CatalysisHopfERK.FeliuKaihnsa.Statement.planar_charpoly_containment CatalysisHopfERK.FeliuKaihnsa.Statement.two_species_containment CatalysisHopfERK.FeliuKaihnsa.Statement.planar_reduced_containment
```

### SA-Conjecture-PhaseEq-NRTL-Wilson-v1

```yaml
record_id: SA-Conjecture-PhaseEq-NRTL-Wilson-v1
audit_kind: catalog_entry
entry_id: Conjecture-PhaseEq-NRTL-Wilson
module: Conjectures/PhaseEqThermo
watched_files:
  - Conjectures/PhaseEqThermo/Defs.lean
  - Conjectures/PhaseEqThermo/Main.lean
  - Conjectures/PhaseEqThermo/NRTL.lean
  - Conjectures/PhaseEqThermo/RegularSolution.lean
  - Conjectures/PhaseEqThermo/TsubokaKatayama.lean
  - Conjectures/PhaseEqThermo/Wilson.lean
  - Conjectures/PhaseEqThermo/DERIVATION.md
  - Conjectures/PhaseEqThermo/README.md
  - Conjectures/PhaseEqThermo/certificates/nrtl_llle_cert.json
  - Conjectures/PhaseEqThermo/certificates/regular_llle_analysis.json
  - Conjectures/PhaseEqThermo/paper/main.tex
  - lake-manifest.json
  - lean-toolchain
audited_commit: 620b4b4ba67f82766f1aef1448e9a852e3248c7c
scope: full_registered_decls
derived_status: current
auditors:
  claude_opus_5_5: verified_with_caveats
  gpt_6_2_astra: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 106
audited_declarations:
  - PhaseEqThermo.convex_posOrthant
  - PhaseEqThermo.convex_openSimplex
  - PhaseEqThermo.tpdFromGrad_eq_tpdFromChemPot
  - PhaseEqThermo.StrictConvexOn_no_phase_split
  - PhaseEqThermo.wilsonDenom_pos
  - PhaseEqThermo.wilsonGmix_eq_ideal_add_excess
  - PhaseEqThermo.perspective_log_convex
  - PhaseEqThermo.perspective_log_eq_iff
  - PhaseEqThermo.coordFunctional_apply
  - PhaseEqThermo.wilsonGmix_convexOn_posOrthant_of_nonneg
  - PhaseEqThermo.wilsonGmix_convexOn_openSimplex_of_nonneg
  - PhaseEqThermo.wilsonGmix_convexOn_posOrthant
  - PhaseEqThermo.wilsonGmix_convexOn_openSimplex
  - PhaseEqThermo.wilsonGmix_eq_iff_ratios
  - PhaseEqThermo.wilsonGmix_eq_iff_ray
  - PhaseEqThermo.wilsonGmix_strictConvexOn_openSimplex
  - PhaseEqThermo.wilsonGmix_strictConvexOn_standard
  - PhaseEqThermo.wilsonGmix_identity
  - PhaseEqThermo.wilson_no_phase_split
  - PhaseEqThermo.wilson_euler
  - PhaseEqThermo.wilson_hasFDerivAt
  - PhaseEqThermo.wilson_tpd_closed
  - PhaseEqThermo.wilson_tpd_nonneg
  - PhaseEqThermo.wilson_tpd_zero_iff
  - PhaseEqThermo.wilson_no_negative_tpd
  - PhaseEqThermo.wilson_chemPot_injective
  - PhaseEqThermo.wilson_no_common_tangent
  - PhaseEqThermo.tkWilsonGmix_simplex
  - PhaseEqThermo.tkWilsonGmix_eq_ideal_add_excess
  - PhaseEqThermo.tkWilsonGmix_homogeneous
  - PhaseEqThermo.tkWilsonGmix_equal_volumes
  - PhaseEqThermo.tkWilsonGmix_strictConvexOn_equal_volumes
  - PhaseEqThermo.tkWilson_no_phase_split_equal_volumes
  - PhaseEqThermo.tkWilsonChemPot_equal_volumes
  - PhaseEqThermo.tkWilson_no_common_tangent_equal_volumes
  - PhaseEqThermo.tkWilson_euler
  - PhaseEqThermo.tkWilson_hasFDerivAt
  - PhaseEqThermo.tkWilson_binary_midpoint_violation
  - PhaseEqThermo.tkWilson_binary_not_convex
  - PhaseEqThermo.tkWilson_binary_negative_tpd
  - PhaseEqThermo.tkWilson_binary_common_tangent
  - PhaseEqThermo.regSolGmix_simplex
  - PhaseEqThermo.regSolGmix_homogeneous
  - PhaseEqThermo.regSol_euler
  - PhaseEqThermo.regSol_hasFDerivAt
  - PhaseEqThermo.regHessDet_spinodal
  - PhaseEqThermo.regSol_directional_second
  - PhaseEqThermo.regSecondDeriv_reduced
  - PhaseEqThermo.regHess_posDef_iff
  - PhaseEqThermo.regGlobal_posDef_iff
  - PhaseEqThermo.regQuadFace_discriminant_iff
  - PhaseEqThermo.regGlobal_posDef_discriminant_iff
  - PhaseEqThermo.regConvex_curvature_nonneg
  - PhaseEqThermo.regStrictConvex_of_faces_nonneg
  - PhaseEqThermo.regNoPhaseSplit_of_faces_nonneg
  - PhaseEqThermo.regNoCommonTangent_of_faces_nonneg
  - PhaseEqThermo.regIsland_spinodal
  - PhaseEqThermo.regIsland_not_convex
  - PhaseEqThermo.regSym_strictConvex
  - PhaseEqThermo.regCenter_spinodal
  - PhaseEqThermo.regCenter_curvature
  - PhaseEqThermo.regCenter_posDef_iff
  - PhaseEqThermo.regFourPhase_contacts
  - PhaseEqThermo.regFourPhase_global
  - PhaseEqThermo.regFourPhase_minimum_value
  - PhaseEqThermo.regFourPhase_support
  - PhaseEqThermo.regFourPhase_LLLE
  - PhaseEqThermo.regIso_restriction
  - PhaseEqThermo.regIso_tcp_iff
  - PhaseEqThermo.regIso_tcp_axis_curvature
  - PhaseEqThermo.regIso_tcp_symmetric_iff
  - PhaseEqThermo.regEntropy_lower
  - PhaseEqThermo.regCentralRegion_positive
  - PhaseEqThermo.regThreePhase_of_large_pairs
  - PhaseEqThermo.regTilted_support_below_center
  - PhaseEqThermo.regIsland_binary_edges
  - PhaseEqThermo.regStrip_no_LLLE
  - PhaseEqThermo.regStrip_no_LLLE_cyclic
  - PhaseEqThermo.regIso_relaxed_path_derivatives
  - PhaseEqThermo.regIso_effective_quartic
  - PhaseEqThermo.regTilted_parameter_interval
  - PhaseEqThermo.nrtlGmix_simplex
  - PhaseEqThermo.nrtlGmix_homogeneous
  - PhaseEqThermo.nrtl_euler
  - PhaseEqThermo.nrtl_hasFDerivAt
  - PhaseEqThermo.nrtl_ideal_curvature_lower
  - PhaseEqThermo.nrtl_line_hasDerivAt
  - PhaseEqThermo.nrtl_ideal_curvature_sharp
  - PhaseEqThermo.nrtl_line_hasDerivAt_deriv
  - PhaseEqThermo.nrtl_second_deriv
  - PhaseEqThermo.nrtl_excess_curvature_bound
  - PhaseEqThermo.nrtl_curvature_pos_of_bound
  - PhaseEqThermo.nrtlGmix_strictConvexOn_of_bound
  - PhaseEqThermo.nrtl_no_phase_split_of_bound
  - PhaseEqThermo.nrtl_no_common_tangent_of_bound
  - PhaseEqThermo.nrtl_symmetric_matrix
  - PhaseEqThermo.nrtl_symmetric_curvature_parameters
  - PhaseEqThermo.nrtl_ternary_three_quarters_bound
  - PhaseEqThermo.nrtl_ternary_three_quarters_strictConvex
  - PhaseEqThermo.nrtl_ternary_three_quarters_no_phase_split
  - PhaseEqThermo.nrtl_ternary_three_quarters_no_common_tangent
  - PhaseEqThermo.nrtl_LLLE_matrix
  - PhaseEqThermo.nrtl_LLLE_simplex_formula
  - PhaseEqThermo.nrtl_symmetric_strict_LLLE
  - PhaseEqThermo.nrtl_LLLE_negative_tpd
  - PhaseEqThermo.nrtl_LLLE_not_convex
```

- **`checks.symbol`**: All 106 registered FQNs resolve uniquely to public theorems across 5 modules (`Defs` 4, `Wilson` 23, `TsubokaKatayama` 14, `RegularSolution` 40, `NRTL` 25), with zero `sorry`/`admit`/`axiom`/`native_decide`. Definitions (`OpenSimplex`, `IsPhaseSplit`, `IsCommonTangentEquilibrium`, `wilsonGmix`, `tkWilsonGmix`, `regSolGmix`, `nrtlGmix`, `NRTLConvexityBound`) reproduce the standard activity-coefficient models verbatim. Theorems prove Wilson global strict convexity and no-phase-split/no-common-tangent on `OpenSimplex n` for entrywise `Λ > 0`, Tsuboka–Katayama equal-volume collapse and binary non-convexity/negative-TPD/common-tangent witness (`t = 1/4`), regular-solution Hessian/face criteria, Meijering spinodal island (`(-4, 19/10, 19/10)` at `(1/4, 1/4, 1/2)`), `ω ≤ 2` strict convexity, `ω = 4 ln 2` four-phase contact, LLLE existence and strip exclusions, NRTL exact 2nd derivative and `L¹` curvature bound (`2(1 + d)b < 1 ⇒` strict convexity / no phase split / no common tangent), symmetric ternary instantiation (`α = 1/5, t = 3/4`), and analytic `nrtl_symmetric_strict_LLLE` (`α = 1/5, t = 5 ln 2`).
- **`checks.premises`**: Wilson strict convexity requires entrywise `0 < Λ i j` on `OpenSimplex n` (nonnegative with positive row sums gives non-strict convexity; positive rays can tie on the orthant). NRTL convexity takes `0 < G i j`, `NRTLConvexityBound τ G d b` (`0 ≤ d, b` and the two per-entry column inequalities), and strict `2(1 + d)b < 1` (sufficiency only: at equality `2(1 + d)b = 1`, e.g., symmetric binary `α = 0, t = 1`, the energy remains strictly convex with zero midpoint curvature). Explicit ternary witnesses establish nonemptiness of both strictly convex and strict-LLLE parameter regimes.
- **`checks.strength`** (caveat): **Caveat**: All 106 Lean theorems are faithful and properly qualified (open simplex, strict inequality, sufficient-only); caveats concern the manuscript-to-kernel boundary and stale manuscript metadata: (i) the `O(n²)` closed-form column-spread reduction to `NRTLConvexityBound` for general asymmetric matrices is a paper-level proof (only the symmetric cross-section is instantiated in Lean); (ii) the `α → 0` binary tightness remark (`prop:alpha0`) is analytic and unformalized (disclosed in `README.md`, though presented in the abstract without marking it unformalized); (iii) `paper/main.tex` (`lines 55, 82, 1552–1578`) carries stale `Lean 4.34.1` strings, states the suite is outside the main build, and cites a non-existent `scripts/verify_all.sh` (at `620b4b4b` it builds in `Conjectures.+` under `v4.36.0` and is audited by `scripts/verify_axioms.sh` / `scripts/check_repo.py`).
- **`boundaries`**: Sufficient-only convexity criteria on `OpenSimplex n` (failing `2(1 + d)b < 1` does not certify phase split; algorithmic fallback is paper-level). Two JSON files under `certificates/` (`nrtl_llle_cert.json`, `regular_llle_analysis.json`) are un-formalized numerical artifacts whose generator (`nrtl_llle_certify.py`) is not in the repository (disclosed in `README.md`, not consumed by Lean). `nrtl_symmetric_strict_LLLE` proves existence of a strict three-liquid equilibrium analytically without asserting uniqueness or coordinate boxes.
- **`evidence`**: Primary references: Companion paper `Conjectures/PhaseEqThermo/paper/main.tex` (Zenodo DOI `10.5281/zenodo.25106434`; `DERIVATION.md`; `README.md`). The `standard_only` axiom profile is certified by repository CI on `audited_commit` (`620b4b4ba67f82766f1aef1448e9a852e3248c7c`); both blind semantic reviews were strictly read-only source inspections without rebuilding. Reproducible axiom-audit command(s):

```bash
scripts/verify_axioms.sh --profile standard_only Conjectures.PhaseEqThermo.Defs PhaseEqThermo.convex_posOrthant PhaseEqThermo.convex_openSimplex PhaseEqThermo.tpdFromGrad_eq_tpdFromChemPot PhaseEqThermo.StrictConvexOn_no_phase_split
scripts/verify_axioms.sh --profile standard_only Conjectures.PhaseEqThermo.Wilson \
  PhaseEqThermo.wilsonDenom_pos PhaseEqThermo.wilsonGmix_eq_ideal_add_excess PhaseEqThermo.perspective_log_convex \
  PhaseEqThermo.perspective_log_eq_iff PhaseEqThermo.coordFunctional_apply PhaseEqThermo.wilsonGmix_convexOn_posOrthant_of_nonneg \
  PhaseEqThermo.wilsonGmix_convexOn_openSimplex_of_nonneg PhaseEqThermo.wilsonGmix_convexOn_posOrthant PhaseEqThermo.wilsonGmix_convexOn_openSimplex \
  PhaseEqThermo.wilsonGmix_eq_iff_ratios PhaseEqThermo.wilsonGmix_eq_iff_ray PhaseEqThermo.wilsonGmix_strictConvexOn_openSimplex \
  PhaseEqThermo.wilsonGmix_strictConvexOn_standard PhaseEqThermo.wilsonGmix_identity PhaseEqThermo.wilson_no_phase_split \
  PhaseEqThermo.wilson_euler PhaseEqThermo.wilson_hasFDerivAt PhaseEqThermo.wilson_tpd_closed \
  PhaseEqThermo.wilson_tpd_nonneg PhaseEqThermo.wilson_tpd_zero_iff PhaseEqThermo.wilson_no_negative_tpd \
  PhaseEqThermo.wilson_chemPot_injective PhaseEqThermo.wilson_no_common_tangent
scripts/verify_axioms.sh --profile standard_only Conjectures.PhaseEqThermo.TsubokaKatayama \
  PhaseEqThermo.tkWilsonGmix_simplex PhaseEqThermo.tkWilsonGmix_eq_ideal_add_excess PhaseEqThermo.tkWilsonGmix_homogeneous \
  PhaseEqThermo.tkWilsonGmix_equal_volumes PhaseEqThermo.tkWilsonGmix_strictConvexOn_equal_volumes PhaseEqThermo.tkWilson_no_phase_split_equal_volumes \
  PhaseEqThermo.tkWilsonChemPot_equal_volumes PhaseEqThermo.tkWilson_no_common_tangent_equal_volumes PhaseEqThermo.tkWilson_euler \
  PhaseEqThermo.tkWilson_hasFDerivAt PhaseEqThermo.tkWilson_binary_midpoint_violation PhaseEqThermo.tkWilson_binary_not_convex \
  PhaseEqThermo.tkWilson_binary_negative_tpd PhaseEqThermo.tkWilson_binary_common_tangent
scripts/verify_axioms.sh --profile standard_only Conjectures.PhaseEqThermo.RegularSolution \
  PhaseEqThermo.regSolGmix_simplex PhaseEqThermo.regSolGmix_homogeneous PhaseEqThermo.regSol_euler \
  PhaseEqThermo.regSol_hasFDerivAt PhaseEqThermo.regHessDet_spinodal PhaseEqThermo.regSol_directional_second \
  PhaseEqThermo.regSecondDeriv_reduced PhaseEqThermo.regHess_posDef_iff PhaseEqThermo.regGlobal_posDef_iff \
  PhaseEqThermo.regQuadFace_discriminant_iff PhaseEqThermo.regGlobal_posDef_discriminant_iff PhaseEqThermo.regConvex_curvature_nonneg \
  PhaseEqThermo.regStrictConvex_of_faces_nonneg PhaseEqThermo.regNoPhaseSplit_of_faces_nonneg PhaseEqThermo.regNoCommonTangent_of_faces_nonneg \
  PhaseEqThermo.regIsland_spinodal PhaseEqThermo.regIsland_not_convex PhaseEqThermo.regSym_strictConvex \
  PhaseEqThermo.regCenter_spinodal PhaseEqThermo.regCenter_curvature PhaseEqThermo.regCenter_posDef_iff \
  PhaseEqThermo.regFourPhase_contacts PhaseEqThermo.regFourPhase_global PhaseEqThermo.regFourPhase_minimum_value \
  PhaseEqThermo.regFourPhase_support PhaseEqThermo.regFourPhase_LLLE PhaseEqThermo.regIso_restriction \
  PhaseEqThermo.regIso_tcp_iff PhaseEqThermo.regIso_tcp_axis_curvature PhaseEqThermo.regIso_tcp_symmetric_iff \
  PhaseEqThermo.regEntropy_lower PhaseEqThermo.regCentralRegion_positive PhaseEqThermo.regThreePhase_of_large_pairs \
  PhaseEqThermo.regTilted_support_below_center PhaseEqThermo.regIsland_binary_edges PhaseEqThermo.regStrip_no_LLLE \
  PhaseEqThermo.regStrip_no_LLLE_cyclic PhaseEqThermo.regIso_relaxed_path_derivatives PhaseEqThermo.regIso_effective_quartic \
  PhaseEqThermo.regTilted_parameter_interval
scripts/verify_axioms.sh --profile standard_only Conjectures.PhaseEqThermo.NRTL \
  PhaseEqThermo.nrtlGmix_simplex PhaseEqThermo.nrtlGmix_homogeneous PhaseEqThermo.nrtl_euler \
  PhaseEqThermo.nrtl_hasFDerivAt PhaseEqThermo.nrtl_ideal_curvature_lower PhaseEqThermo.nrtl_line_hasDerivAt \
  PhaseEqThermo.nrtl_ideal_curvature_sharp PhaseEqThermo.nrtl_line_hasDerivAt_deriv PhaseEqThermo.nrtl_second_deriv \
  PhaseEqThermo.nrtl_excess_curvature_bound PhaseEqThermo.nrtl_curvature_pos_of_bound PhaseEqThermo.nrtlGmix_strictConvexOn_of_bound \
  PhaseEqThermo.nrtl_no_phase_split_of_bound PhaseEqThermo.nrtl_no_common_tangent_of_bound PhaseEqThermo.nrtl_symmetric_matrix \
  PhaseEqThermo.nrtl_symmetric_curvature_parameters PhaseEqThermo.nrtl_ternary_three_quarters_bound PhaseEqThermo.nrtl_ternary_three_quarters_strictConvex \
  PhaseEqThermo.nrtl_ternary_three_quarters_no_phase_split PhaseEqThermo.nrtl_ternary_three_quarters_no_common_tangent PhaseEqThermo.nrtl_LLLE_matrix \
  PhaseEqThermo.nrtl_LLLE_simplex_formula PhaseEqThermo.nrtl_symmetric_strict_LLLE PhaseEqThermo.nrtl_LLLE_negative_tpd \
  PhaseEqThermo.nrtl_LLLE_not_convex
```

### SA-Conjecture-FancherHorowitz-TUR-v1

```yaml
record_id: SA-Conjecture-FancherHorowitz-TUR-v1
audit_kind: catalog_entry
entry_id: Conjecture-FancherHorowitz-TUR
module: Conjectures/FancherHorowitz
watched_files:
  - Conjectures/FancherHorowitz/AdjointDualityC.lean
  - Conjectures/FancherHorowitz/BidirectedCycles.lean
  - Conjectures/FancherHorowitz/BinaryCutConjectureC.lean
  - Conjectures/FancherHorowitz/BipartiteCutC.lean
  - Conjectures/FancherHorowitz/CactusClosure.lean
  - Conjectures/FancherHorowitz/Defs.lean
  - Conjectures/FancherHorowitz/DetailedBalance.lean
  - Conjectures/FancherHorowitz/GeneralTheorems.lean
  - Conjectures/FancherHorowitz/GeneralizedTheta.lean
  - Conjectures/FancherHorowitz/Main.lean
  - Conjectures/FancherHorowitz/MultigraphLifting.lean
  - Conjectures/FancherHorowitz/N3Complete.lean
  - Conjectures/FancherHorowitz/N4Complete.lean
  - Conjectures/FancherHorowitz/OneSidedBinaryCutC.lean
  - Conjectures/FancherHorowitz/Q3Erratum.lean
  - Conjectures/FancherHorowitz/Q3ErratumLimit.lean
  - Conjectures/FancherHorowitz/RefutationAB.lean
  - Conjectures/FancherHorowitz/RefutationAB_N5.lean
  - Conjectures/FancherHorowitz/RefutationCompleteGraphs.lean
  - Conjectures/FancherHorowitz/SingleBranching.lean
  - Conjectures/FancherHorowitz/StrictSeparationN5.lean
  - Conjectures/FancherHorowitz/SubgraphClosure.lean
  - Conjectures/FancherHorowitz/ThetaK23Complete.lean
  - Conjectures/FancherHorowitz/TreewidthTwoComplete.lean
  - Conjectures/FancherHorowitz/DERIVATION.md
  - Conjectures/FancherHorowitz/README.md
  - Conjectures/FancherHorowitz/paper/figures/fig_binary_cut_k22.tex
  - Conjectures/FancherHorowitz/paper/figures/fig_gn5_counterexample.tex
  - Conjectures/FancherHorowitz/paper/figures/fig_hierarchy.tex
  - Conjectures/FancherHorowitz/paper/figures/fig_q3_erratum.tex
  - Conjectures/FancherHorowitz/paper/figures/fig_tw2_induction.tex
  - Conjectures/FancherHorowitz/paper/main.tex
  - lake-manifest.json
  - lean-toolchain
audited_commit: 620b4b4ba67f82766f1aef1448e9a852e3248c7c
scope: full_registered_decls
derived_status: current
auditors:
  claude_opus_5_5: verified_with_caveats
  gpt_6_2_astra: needs_revision
verdict: needs_revision
audited_declarations_count: 63
audited_declarations:
  - FancherHorowitz.adjObs_surjective_zeroSum
  - FancherHorowitz.balLaplacian_strictly_accretive
  - FancherHorowitz.conjectureC_iff_forall_adjObs_bound
  - FancherHorowitz.conjectureC_iff_forall_eq8
  - FancherHorowitz.globalW_potential_implies_adjObs_bound
  - FancherHorowitz.oneSidedBinaryCut_eq8_all_N
  - FancherHorowitz.conjectureA_bidirCycle
  - FancherHorowitz.isUniquelyConstructable_bidirCycle_iff
  - FancherHorowitz.adjoint_edge_identity_all_N
  - FancherHorowitz.adjoint_trilinear_identity_all_N
  - FancherHorowitz.binaryCut_conjectureC_all_N
  - FancherHorowitz.kirchhoff_stationary_all_N
  - FancherHorowitz.bidirected_allCuts_N_le_five
  - FancherHorowitz.bidirected_twoComponent_binaryCut_all_N
  - FancherHorowitz.bipartite_minSideTwo_conjectureC_all_N
  - FancherHorowitz.bipartite_minSideTwo_eq8_all_N
  - FancherHorowitz.bipartite_voronoiSC_conjectureC_all_N
  - FancherHorowitz.multi_bipartite_minSideTwo_conjectureC_all_N
  - FancherHorowitz.conjectureADom_bidirCycle
  - FancherHorowitz.conjectureADom_wedge
  - FancherHorowitz.conjectures_cactus_spanning_subgraph
  - FancherHorowitz.conjectureADom_detailedBalance
  - FancherHorowitz.conjectureA_iff_conjectureB
  - FancherHorowitz.conjectureADom_generalizedTheta
  - FancherHorowitz.conjectures_K2k
  - FancherHorowitz.multiConjectures_K2k_all_multigraphs
  - FancherHorowitz.multiConjectureA_iff_multiConjectureB
  - FancherHorowitz.multiConjectures_at_most_four_states
  - FancherHorowitz.multiConjectures_bidirCycle_all_multigraphs
  - FancherHorowitz.conjectureADom_K4
  - FancherHorowitz.conjectures_four_state_of_strongly_connected
  - FancherHorowitz.sharp_dimension_threshold_AB
  - FancherHorowitz.multi_adjoint_trilinear_gap_all_N
  - FancherHorowitz.multi_oneSidedBinaryCut_conjectureC_all_N
  - FancherHorowitz.not_gcs_K22_all_families
  - FancherHorowitz.oneSidedBinaryCut_conjectureC_all_N
  - FancherHorowitz.singletonCut_conjectureC_all_N
  - FancherHorowitz.q3_erratum_refutation
  - FancherHorowitz.q3_finite_rate_refutes_three_quarters
  - FancherHorowitz.q3_finite_rate_sensitivity_approx_quarter
  - FancherHorowitz.L_n5_separation_gap
  - FancherHorowitz.not_conjectureA_G_n5
  - FancherHorowitz.not_conjectureB_G_n5
  - FancherHorowitz.not_conjectureB_completeGraph_all_ge_five
  - FancherHorowitz.conjectureADom_singleBranching
  - FancherHorowitz.multiConjectures_bicyclic
  - FancherHorowitz.multiConjectures_singleBranching_all_multigraphs
  - FancherHorowitz.pl_first_hit_prob
  - FancherHorowitz.conjectureC_G_n5
  - FancherHorowitz.conjectureC_prime_G_n5
  - FancherHorowitz.strict_separation_AB_vs_C
  - FancherHorowitz.conjectureA_of_spanning_supergraph
  - FancherHorowitz.conjectureADom_K23
  - FancherHorowitz.conjectureADom_Theta123
  - FancherHorowitz.G_n5_hasK4Minor
  - FancherHorowitz.P_mat_balFlux
  - FancherHorowitz.balancedFlux_conjectureADom_noK4Minor
  - FancherHorowitz.conjectureADom_noK4Minor
  - FancherHorowitz.multiConjectures_noK4Minor
  - FancherHorowitz.noK4Minor_exists_deg_le_two
  - FancherHorowitz.noK4Minor_of_contract
  - FancherHorowitz.noK4Minor_of_subgraph
  - FancherHorowitz.sharp_minor_threshold_AB
```

- **`checks.symbol`**: All 63 registered FQNs resolve uniquely to public theorems across 20 modules, with zero `sorry`/`admit`/`axiom`/`native_decide`. Formalized predicates (`ConjectureA/B/C`, `MultiConjectureA/B`, `TreeFamily`, `IsUniquelyConstructable`, `treeSum`, `steadyState`, `P_mat`, `G_factor`, `logResponse`, `covariance`) encode finite spanning-tree sums over loopless directed (multi)graphs. Headline theorems prove `conjectureA_iff_conjectureB`, `sharp_dimension_threshold_AB` (`N ≤ 4` universal vs `K_N` counterexample for `N ≥ 5`, with minimal 5-state 8-arc witness `G_n5` having gap `13/7125`), `sharp_minor_threshold_AB` (`K_4`-minor-free vs `G_n5`), `strict_separation_AB_vs_C`, `conjectureC_iff_forall_eq8` via adjoint trilinear collapse and balanced-Laplacian accretivity, the all-`N` binary-cut Conjecture C hierarchy, and the `Q_3` erratum (`q3_erratum_refutation`, `q3_finite_rate_refutes_three_quarters`, `q3_finite_rate_sensitivity_approx_quarter`).
- **`checks.premises`**: Threshold theorems assume finite loopless strongly connected digraphs/multigraphs with strictly positive edge rates (`W > 0`); `A`/`B` select convex weights independent of perturbation `d`, whereas `C` allows weights to depend on fixed `(W, d)`. Concrete positive-rate witnesses (`G_n5`, `K_4`, `K_{2,k}`, bidirected cycles, detailed-balance graphs, and the `Q_3` Gray-code Hamilton cycle) establish non-vacuity. On `Q_3`, strictly positive finite rates force strictly positive steady-state probabilities at all 8 states, so `π_two` (supported on `{000, 111}`) is realized only in the limit.
- **`checks.strength`** (`needs_revision`): **`needs_revision` (documentary/abstract wording; 0 broken Lean proofs)**: All 63 Lean theorems are faithful and verify the sharp thresholds, strict `A ⇔ B ⊊ C' ⇒ C` separation, and `Q_3` refutation of `3/4`, but documentary overstatements require correction before `v2` re-audit: (1) **Exact-attainment misstatement (`DERIVATION.md:17`)**: states "*the value [1/4] is reached by strictly positive finite rates*", whereas `q3_finite_rate_sensitivity_approx_quarter` (`Q3ErratumLimit.lean:309`) proves `∀ δ > 0, ∀ ε_0 > 0, ∃ W > 0` with `|obsResponse - 1/4| < δ` and `|steadyState - π_two| < ε_0` (arbitrarily close approximation; exact attainment at finite positive rates is not established by this theorem, while exact `1/4` is proved for the limit distribution `π_two` in `cov_Q_bound_alphaGray_eq_quarter`); (2) **Abstract trust-boundary & minimality overstatements (`paper/main.tex:143`)**: (i) reports the exhaustive `N ≤ 5` SI Theorem 1 (`U(G) = D(G)`) census (`21,589/21,589` families) without marking that it is an external computation whose replay script is absent from the repository (as `README.md` discloses), and (ii) calls `1/4` "*the true uniquely constructable minimum sensitivity*" without separating the Lean upper-bound witness (`≤ 1/4` and `< 3/4`, as `README.md` states) from the external enumeration lower bound (`main.tex:671–676`); (3) **Missing registration-scope qualifier & stale filename/toolchain (`paper/main.tex:728, 737`)**: cites `224` public theorems across the 24 Lean files (matching `README.md:75`) without noting that `63` of them are registered in `formalization.yaml`, and cites stale `FancherHorowitz.lean` and `Lean v4.34.1` (at `620b4b4b`: `Conjectures/FancherHorowitz/Main.lean`, `v4.36.0`).
- **`boundaries`**: **Actionable revision items**: (i) change `DERIVATION.md:17` from "is reached by" to "is approximated arbitrarily closely by strictly positive finite rates"; (ii) add trust-boundary qualifiers to `paper/main.tex:143` for the external `N ≤ 5` census and the external lower-bound side of `1/4`; (iii) in `paper/main.tex:728, 737`, keep both counts with explicit scopes (`224` public Lean theorems across the 24 files / `63` registered in `formalization.yaml`) and sync `FancherHorowitz.lean` → `Conjectures/FancherHorowitz/Main.lean` and `Lean v4.34.1` → `v4.36.0`. Additional caveats: `N ≤ 3` Conjecture C (`N3Complete.lean`) is proved in tree but unregistered; Lean formalizes finite spanning-tree sums (identification with physical `∂_λ ln π_r` is a modeling step, and no entropy-production/variance TUR is formalized); general Conjecture C for `N ≥ 5` and SI Theorem 1 for `N ≥ 6` remain open.
- **`evidence`**: Primary references: Companion paper `Conjectures/FancherHorowitz/paper/main.tex` (Zenodo DOI `10.5281/zenodo.25106436`; `DERIVATION.md`; `README.md`). The `standard_only` axiom profile is certified by repository CI on `audited_commit` (`620b4b4ba67f82766f1aef1448e9a852e3248c7c`); both blind semantic reviews were strictly read-only source inspections without rebuilding. Reproducible axiom-audit command(s):

```bash
scripts/verify_axioms.sh --profile standard_only Conjectures.FancherHorowitz.AdjointDualityC \
  FancherHorowitz.adjObs_surjective_zeroSum FancherHorowitz.balLaplacian_strictly_accretive FancherHorowitz.conjectureC_iff_forall_adjObs_bound \
  FancherHorowitz.conjectureC_iff_forall_eq8 FancherHorowitz.globalW_potential_implies_adjObs_bound FancherHorowitz.oneSidedBinaryCut_eq8_all_N
scripts/verify_axioms.sh --profile standard_only Conjectures.FancherHorowitz.BidirectedCycles FancherHorowitz.conjectureA_bidirCycle FancherHorowitz.isUniquelyConstructable_bidirCycle_iff
scripts/verify_axioms.sh --profile standard_only Conjectures.FancherHorowitz.BinaryCutConjectureC FancherHorowitz.adjoint_edge_identity_all_N FancherHorowitz.adjoint_trilinear_identity_all_N FancherHorowitz.binaryCut_conjectureC_all_N FancherHorowitz.kirchhoff_stationary_all_N
scripts/verify_axioms.sh --profile standard_only Conjectures.FancherHorowitz.BipartiteCutC \
  FancherHorowitz.bidirected_allCuts_N_le_five FancherHorowitz.bidirected_twoComponent_binaryCut_all_N FancherHorowitz.bipartite_minSideTwo_conjectureC_all_N \
  FancherHorowitz.bipartite_minSideTwo_eq8_all_N FancherHorowitz.bipartite_voronoiSC_conjectureC_all_N FancherHorowitz.multi_bipartite_minSideTwo_conjectureC_all_N
scripts/verify_axioms.sh --profile standard_only Conjectures.FancherHorowitz.CactusClosure FancherHorowitz.conjectureADom_bidirCycle FancherHorowitz.conjectureADom_wedge FancherHorowitz.conjectures_cactus_spanning_subgraph
scripts/verify_axioms.sh --profile standard_only Conjectures.FancherHorowitz.DetailedBalance FancherHorowitz.conjectureADom_detailedBalance
scripts/verify_axioms.sh --profile standard_only Conjectures.FancherHorowitz.GeneralTheorems FancherHorowitz.conjectureA_iff_conjectureB
scripts/verify_axioms.sh --profile standard_only Conjectures.FancherHorowitz.GeneralizedTheta FancherHorowitz.conjectureADom_generalizedTheta FancherHorowitz.conjectures_K2k FancherHorowitz.multiConjectures_K2k_all_multigraphs
scripts/verify_axioms.sh --profile standard_only Conjectures.FancherHorowitz.MultigraphLifting FancherHorowitz.multiConjectureA_iff_multiConjectureB FancherHorowitz.multiConjectures_at_most_four_states FancherHorowitz.multiConjectures_bidirCycle_all_multigraphs
scripts/verify_axioms.sh --profile standard_only Conjectures.FancherHorowitz.N4Complete FancherHorowitz.conjectureADom_K4 FancherHorowitz.conjectures_four_state_of_strongly_connected FancherHorowitz.sharp_dimension_threshold_AB
scripts/verify_axioms.sh --profile standard_only Conjectures.FancherHorowitz.OneSidedBinaryCutC \
  FancherHorowitz.multi_adjoint_trilinear_gap_all_N FancherHorowitz.multi_oneSidedBinaryCut_conjectureC_all_N FancherHorowitz.not_gcs_K22_all_families \
  FancherHorowitz.oneSidedBinaryCut_conjectureC_all_N FancherHorowitz.singletonCut_conjectureC_all_N
scripts/verify_axioms.sh --profile standard_only Conjectures.FancherHorowitz.Q3Erratum FancherHorowitz.q3_erratum_refutation
scripts/verify_axioms.sh --profile standard_only Conjectures.FancherHorowitz.Q3ErratumLimit FancherHorowitz.q3_finite_rate_refutes_three_quarters FancherHorowitz.q3_finite_rate_sensitivity_approx_quarter
scripts/verify_axioms.sh --profile standard_only Conjectures.FancherHorowitz.RefutationAB_N5 FancherHorowitz.L_n5_separation_gap FancherHorowitz.not_conjectureA_G_n5 FancherHorowitz.not_conjectureB_G_n5
scripts/verify_axioms.sh --profile standard_only Conjectures.FancherHorowitz.RefutationCompleteGraphs FancherHorowitz.not_conjectureB_completeGraph_all_ge_five
scripts/verify_axioms.sh --profile standard_only Conjectures.FancherHorowitz.SingleBranching FancherHorowitz.conjectureADom_singleBranching FancherHorowitz.multiConjectures_bicyclic FancherHorowitz.multiConjectures_singleBranching_all_multigraphs FancherHorowitz.pl_first_hit_prob
scripts/verify_axioms.sh --profile standard_only Conjectures.FancherHorowitz.StrictSeparationN5 FancherHorowitz.conjectureC_G_n5 FancherHorowitz.conjectureC_prime_G_n5 FancherHorowitz.strict_separation_AB_vs_C
scripts/verify_axioms.sh --profile standard_only Conjectures.FancherHorowitz.SubgraphClosure FancherHorowitz.conjectureA_of_spanning_supergraph
scripts/verify_axioms.sh --profile standard_only Conjectures.FancherHorowitz.ThetaK23Complete FancherHorowitz.conjectureADom_K23 FancherHorowitz.conjectureADom_Theta123
scripts/verify_axioms.sh --profile standard_only Conjectures.FancherHorowitz.TreewidthTwoComplete \
  FancherHorowitz.G_n5_hasK4Minor FancherHorowitz.P_mat_balFlux FancherHorowitz.balancedFlux_conjectureADom_noK4Minor \
  FancherHorowitz.conjectureADom_noK4Minor FancherHorowitz.multiConjectures_noK4Minor FancherHorowitz.noK4Minor_exists_deg_le_two \
  FancherHorowitz.noK4Minor_of_contract FancherHorowitz.noK4Minor_of_subgraph FancherHorowitz.sharp_minor_threshold_AB
```

### SA-Conjecture-Mohar-MedianEigenvalues-v1

```yaml
record_id: SA-Conjecture-Mohar-MedianEigenvalues-v1
audit_kind: catalog_entry
entry_id: Conjecture-Mohar-MedianEigenvalues
module: Conjectures/Mohar
watched_files:
  - Conjectures/Mohar/D4/CertificateBounds.lean
  - Conjectures/Mohar/D4/GraphMoments.lean
  - Conjectures/Mohar/D4/Integrality.lean
  - Conjectures/Mohar/D4/IntervalBounds.lean
  - Conjectures/Mohar/D4/Main.lean
  - Conjectures/Mohar/D4/Polynomials.lean
  - Conjectures/Mohar/Extensions/Conjecture62Extensions.lean
  - Conjectures/Mohar/Extensions/Conjecture62Girth.lean
  - Conjectures/Mohar/Extensions/Conjecture64Connected.lean
  - Conjectures/Mohar/Extensions/Conjecture64Disproof.lean
  - Conjectures/Mohar/Extensions/NonProjectivePlaneGaps.lean
  - Conjectures/Mohar/General/GraphMoments.lean
  - Conjectures/Mohar/General/Integrality.lean
  - Conjectures/Mohar/General/LargeD.lean
  - Conjectures/Mohar/General/MoharAllD.lean
  - Conjectures/Mohar/General/MoharTheorem.lean
  - Conjectures/Mohar/General/Pilot6.lean
  - Conjectures/Mohar/General/Pilot7.lean
  - Conjectures/Mohar/General/ReflectiveArithmetic.lean
  - Conjectures/Mohar/General/ReflectiveChecker.lean
  - Conjectures/Mohar/General/ReflectivePolynomials.lean
  - Conjectures/Mohar/General/SmallDegrees/D11.lean
  - Conjectures/Mohar/General/SmallDegrees/D12.lean
  - Conjectures/Mohar/General/SmallDegrees/D13.lean
  - Conjectures/Mohar/General/SmallDegrees/D14.lean
  - Conjectures/Mohar/General/SmallDegrees/D15.lean
  - Conjectures/Mohar/General/SmallDegrees/D16.lean
  - Conjectures/Mohar/General/SmallDegrees/D18.lean
  - Conjectures/Mohar/General/SmallDegrees/D19.lean
  - Conjectures/Mohar/General/SmallDegrees/D20.lean
  - Conjectures/Mohar/General/SmallDegrees/D21.lean
  - Conjectures/Mohar/General/SmallDegrees/D22.lean
  - Conjectures/Mohar/General/SmallDegrees/D23.lean
  - Conjectures/Mohar/General/SmallDegrees/D24.lean
  - Conjectures/Mohar/General/SmallDegrees/D25.lean
  - Conjectures/Mohar/General/SmallDegrees/D27.lean
  - Conjectures/Mohar/General/SmallDegrees/D28.lean
  - Conjectures/Mohar/General/SmallDegrees/D29.lean
  - Conjectures/Mohar/General/SmallDegrees/D3.lean
  - Conjectures/Mohar/General/SmallDegrees/D30.lean
  - Conjectures/Mohar/General/SmallDegrees/D31.lean
  - Conjectures/Mohar/General/SmallDegrees/D32.lean
  - Conjectures/Mohar/General/SmallDegrees/D33.lean
  - Conjectures/Mohar/General/SmallDegrees/D34.lean
  - Conjectures/Mohar/General/SmallDegrees/D35.lean
  - Conjectures/Mohar/General/SmallDegrees/D36.lean
  - Conjectures/Mohar/General/SmallDegrees/D38.lean
  - Conjectures/Mohar/General/SmallDegrees/D39.lean
  - Conjectures/Mohar/General/SmallDegrees/D8.lean
  - Conjectures/Mohar/General/SmallDegrees/D9.lean
  - Conjectures/Mohar/General/SmallDegreesAll.lean
  - Conjectures/Mohar/General/UpperAndSquare.lean
  - Conjectures/Mohar/DERIVATION.md
  - Conjectures/Mohar/README.md
  - Conjectures/Mohar/README.zh-CN.md
  - Conjectures/Mohar/paper/main.tex
  - lake-manifest.json
  - lean-toolchain
audited_commit: 620b4b4ba67f82766f1aef1448e9a852e3248c7c
scope: full_registered_decls
derived_status: current
auditors:
  claude_opus_5_5: verified_with_caveats
  gpt_6_2_astra: needs_revision
verdict: needs_revision
audited_declarations_count: 64
audited_declarations:
  - MoharD4.mohar_d4_neg_tail_lt_general
  - MoharD4.mohar_d4_neg_tail_lt
  - MoharD4.mohar_d4_lower_median_ge_neg_sqrt_three_general
  - MoharD4.mohar_d4_lower_median_ge_neg_sqrt_three
  - MoharGeneral.mohar_neg_tail_lt
  - MoharGeneral.mohar_lower_bound
  - MoharGeneral.mohar_median_bounds
  - MoharGeneral.mohar_median_abs_bounds
  - MoharGeneral.mohar_median_abs_bounds_fin
  - MoharGeneral.mohar_median_abs_bounds_ge_two
  - MoharGeneral.mohar_median_abs_bounds_ge_two_fin
  - MoharExtensions.petersenRook_degree_sum
  - MoharExtensions.petersenRook_average_degree
  - MoharExtensions.petersenRook_average_degree_range
  - MoharExtensions.petersenRookVector_eigen
  - MoharExtensions.petersenRookVector_independent
  - MoharExtensions.petersenRook_card_eigenvalues_le_neg_two
  - MoharExtensions.petersenRook_lower_median_le_neg_two
  - MoharExtensions.conjecture64_disproved
  - MoharExtensions.not_conjecture64
  - MoharExtensions.connectedWitness_connected
  - MoharExtensions.connectedWitness_degree_sum
  - MoharExtensions.connectedWitness_average_degree
  - MoharExtensions.connectedWitness_card_eigenvalues_le_neg_two
  - MoharExtensions.connectedWitness_lower_median_le_neg_two
  - MoharExtensions.connectedWitness_lower_median_eq_neg_two
  - MoharExtensions.conjecture64_connected_disproved
  - MoharExtensions.not_conjecture64_connected
  - MoharExtensions.mohar_d4_median_abs_le_five_fourths_of_traces
  - MoharExtensions.girth7_adjacency_moments
  - MoharExtensions.mohar_d4_girth7_median_abs_le_five_fourths
  - MoharExtensions.mohar_d4_girth7_median_abs_le_sqrt_two
  - MoharExtensions.mohar_d4_tf_sparse_cycles_le_seven_fifths
  - MoharExtensions.card_eigenvalue_tail_add_finrank_le
  - MoharExtensions.card_eigenvalue_tail_le_compl
  - MoharExtensions.median_abs_le_of_principal_form
  - MoharExtensions.lower_median_of_principal_form
  - MoharExtensions.lower_median_ge_neg_one_of_induced_cliques
  - MoharExtensions.median_abs_le_of_weighted_adjacency
  - MoharExtensions.median_abs_le_sqrt_two_of_induced_paths
  - MoharExtensions.block_tail_le_of_one_vector
  - MoharExtensions.median_abs_le_of_independent_part_vector
  - MoharExtensions.median_abs_le_sqrt_two_of_cross_neighbor_difference
  - MoharExtensions.cubic_adjacency_tail_counts
  - MoharExtensions.edgeIncidence_mul_transpose
  - MoharExtensions.edgeIncidence_transpose_mul
  - MoharExtensions.lineGraph_median_abs_le_seven_fifths
  - MoharExtensions.squareFree_regular_fourth_diag
  - MoharExtensions.cubic_squareFree_fourth_trace
  - MoharExtensions.lineGraph_squareFree_cubic_median_abs_le_seven_fifths
  - MoharExtensions.projectivePlanePolynomial_diagonal_zero
  - MoharExtensions.projectivePlanePolynomial_indefinite
  - MoharExtensions.degreeEight_moment_matching_tail_obstruction
  - MoharExtensions.no_degreeEight_tail_majorant
  - MoharGeneral.bruck_ryser_order_six
  - MoharGeneral.not_hasProjectivePlane_six
  - MoharGeneral.projectivePlane_spectral_defect
  - MoharGeneral.mohar_non_pp_upper_gap
  - MoharGeneral.mohar_non_pp_triangle_free_lower_gap
  - MoharGeneral.mohar_d4_connected_nonbipartite_upper_gap
  - MoharGeneral.mohar_d7_upper_gap
  - MoharGeneral.mohar_d7_triangle_free_lower_gap
  - MoharGeneral.mohar_d11_upper_gap
  - MoharGeneral.mohar_d11_triangle_free_lower_gap
```

- **`checks.symbol`**: All 64 registered FQNs resolve uniquely to public theorems across 8 modules (`D4.Main` 4, `General.MoharTheorem` 5, `General.MoharAllD` 2, `Extensions.Conjecture64Disproof` 9, `Extensions.Conjecture64Connected` 8, `Extensions.Conjecture62Girth` 5, `Extensions.Conjecture62Extensions` 21, `Extensions.NonProjectivePlaneGaps` 10), with zero `sorry`/`admit`/`axiom`/`native_decide` (reflective finite-degree certificates use kernel-checked `decide +kernel`). Zero-based median indices `⌊(n - 1)/2⌋` and `⌊n/2⌋` on descending `eigenvalues₀` match Mohar conventions. Theorems prove Mohar's conjecture unconditionally for all `d ≥ 2` (`|λ_h|, |λ_ℓ| ≤ √(d - 1)`), disconnected (`Petersen ⊔ (K_4 □ K_4)`, `d̄ = 63/13`) and connected (`E_8`-root 16-vertex, `d̄ = 39/8`) Conjecture 6.4 disproofs on `[63/13, 5)` and `[39/8, 5)`, quantitative gaps (`1/166723584` at `d = 4` connected non-bipartite, `1/47752317312` unconditional at `d = 7` via Bruck–Ryser order 6, `1/4572158008704` conditional on `¬ HasProjectivePlane 10` at `d = 11`), and Conjecture 6.2 structural bounds (`5/4` at girth `≥ 7`, `7/5` for sparse triangle-free and cubic line graphs, plus degree-`≤ 8` moment no-go).
- **`checks.premises`**: Finite nonempty simple undirected graphs with decidable adjacency and pointwise `degree v ≤ d`. `d = 2` is handled separately; `d ≥ 3` combines analytic large-`d` (`d ≥ 40`), perfect-square `d = k² + 1`, and finite reflective certificates. `HasProjectivePlane q` encodes a `(q² + q + 1)` 0/1 incidence matrix satisfying `N Nᵀ = q I + J` (`q = 6` refuted in Lean; `¬ HasProjectivePlane 10` passed as hypothesis for `d = 11`). Triangle-free lower gaps require `tr(A³) = 0`; `7/5` sparse-cycle bound requires the explicit trace budget `tr(A⁵)/10 + max(0, sixthTraceExcess)/12 ≤ (4/3)|V|`.
- **`checks.strength`** (`needs_revision`): **`needs_revision` (manuscript attribution/tooling wording; 0 broken Lean proofs)**: Mohar's `d ≥ 2` theorem, both Conjecture 6.4 disproofs, the quantitative gaps, and the Conjecture 6.2 structural bounds are faithfully proved, but three manuscript attribution errors in `paper/main.tex` require correction before `v2` re-audit: (1) **Equality vs inequality misattribution (`paper/main.tex:118`)**: labels the full disconnected Conjecture 6.4 statement including `λ_ℓ(G_0) = -2` as *Lean 4 verified*, whereas `Conjecture64Disproof.lean` registers only `petersenRook_lower_median_le_neg_two` (`≤ -2`, which suffices for the disproof; equality comes analytically from the paper's spectrum, unlike the connected witness which does prove `connectedWitness_lower_median_eq_neg_two`); (2) **Unformalized graph-to-moments bridge (`paper/main.tex:168, 781–795`)**: labels the 78-vertex girth-6 4-regular non-bipartite graph moment no-go as *Lean 4 verified*, whereas `Conjecture62Extensions.lean` hardcodes `degreeEightMoment = (78, 0, 312, 0, 2184, 0, 24624, 56, 343880)/78` without formalizing the 78-vertex graph or proving its girth, non-bipartiteness, or adjacency traces in Lean; (3) **Namespace count & non-existent scripts (`paper/main.tex:64, 823`)**: attributes `7` declarations to `MoharGeneral` and `53` to `MoharExtensions` (by FQN namespace, the 10 declarations in `Extensions/NonProjectivePlaneGaps.lean` live in `MoharGeneral`, so the actual namespace split is `17 / 43 / 4`, as `README.md` reconciles), and cites non-existent `verify_mohar.sh` and `verify_extensions.sh` scripts (actual entrypoints are `scripts/verify_axioms.sh` and `scripts/check_repo.py`).
- **`boundaries`**: **Actionable revision items**: (i) in `paper/main.tex:118`, distinguish Lean-verified `λ_ℓ(G_0) ≤ -2` from analytic `= -2`; (ii) in `paper/main.tex:168, 781–795`, mark the 78-vertex graph-to-moment computation as external/exact-rational while keeping the 10-point measure obstruction and LP-duality no-go as Lean-verified; (iii) in `paper/main.tex:64, 823`, fix the `17 / 43 / 4` namespace attribution (or label `7 / 53 / 4` explicitly as directory counts) and replace `verify_mohar.sh`/`verify_extensions.sh` with `scripts/verify_axioms.sh` and `scripts/check_repo.py`. Note: `paper/main.tex` already reports `Lean 4 (v4.36.0)` accurately. General Conjecture 6.2 (`√2`) remains open; positive Conjecture 6.4 regimes, sixth-moment weighted defect, and the `n ≤ 12` census are outside the 64 Lean declarations.
- **`evidence`**: Primary references: Companion paper `Conjectures/Mohar/paper/main.tex` (Zenodo DOI `10.5281/zenodo.25106438`; `DERIVATION.md`; `README.md`). The `standard_only` axiom profile is certified by repository CI on `audited_commit` (`620b4b4ba67f82766f1aef1448e9a852e3248c7c`); both blind semantic reviews were strictly read-only source inspections without rebuilding. Reproducible axiom-audit command(s):

```bash
scripts/verify_axioms.sh --profile standard_only Conjectures.Mohar.D4.Main MoharD4.mohar_d4_neg_tail_lt_general MoharD4.mohar_d4_neg_tail_lt MoharD4.mohar_d4_lower_median_ge_neg_sqrt_three_general MoharD4.mohar_d4_lower_median_ge_neg_sqrt_three
scripts/verify_axioms.sh --profile standard_only Conjectures.Mohar.General.MoharTheorem \
  MoharGeneral.mohar_neg_tail_lt MoharGeneral.mohar_lower_bound MoharGeneral.mohar_median_bounds \
  MoharGeneral.mohar_median_abs_bounds MoharGeneral.mohar_median_abs_bounds_fin
scripts/verify_axioms.sh --profile standard_only Conjectures.Mohar.General.MoharAllD MoharGeneral.mohar_median_abs_bounds_ge_two MoharGeneral.mohar_median_abs_bounds_ge_two_fin
scripts/verify_axioms.sh --profile standard_only Conjectures.Mohar.Extensions.Conjecture64Disproof \
  MoharExtensions.petersenRook_degree_sum MoharExtensions.petersenRook_average_degree MoharExtensions.petersenRook_average_degree_range \
  MoharExtensions.petersenRookVector_eigen MoharExtensions.petersenRookVector_independent MoharExtensions.petersenRook_card_eigenvalues_le_neg_two \
  MoharExtensions.petersenRook_lower_median_le_neg_two MoharExtensions.conjecture64_disproved MoharExtensions.not_conjecture64
scripts/verify_axioms.sh --profile standard_only Conjectures.Mohar.Extensions.Conjecture64Connected \
  MoharExtensions.connectedWitness_connected MoharExtensions.connectedWitness_degree_sum MoharExtensions.connectedWitness_average_degree \
  MoharExtensions.connectedWitness_card_eigenvalues_le_neg_two MoharExtensions.connectedWitness_lower_median_le_neg_two MoharExtensions.connectedWitness_lower_median_eq_neg_two \
  MoharExtensions.conjecture64_connected_disproved MoharExtensions.not_conjecture64_connected
scripts/verify_axioms.sh --profile standard_only Conjectures.Mohar.Extensions.Conjecture62Girth \
  MoharExtensions.mohar_d4_median_abs_le_five_fourths_of_traces MoharExtensions.girth7_adjacency_moments MoharExtensions.mohar_d4_girth7_median_abs_le_five_fourths \
  MoharExtensions.mohar_d4_girth7_median_abs_le_sqrt_two MoharExtensions.mohar_d4_tf_sparse_cycles_le_seven_fifths
scripts/verify_axioms.sh --profile standard_only Conjectures.Mohar.Extensions.Conjecture62Extensions \
  MoharExtensions.card_eigenvalue_tail_add_finrank_le MoharExtensions.card_eigenvalue_tail_le_compl MoharExtensions.median_abs_le_of_principal_form \
  MoharExtensions.lower_median_of_principal_form MoharExtensions.lower_median_ge_neg_one_of_induced_cliques MoharExtensions.median_abs_le_of_weighted_adjacency \
  MoharExtensions.median_abs_le_sqrt_two_of_induced_paths MoharExtensions.block_tail_le_of_one_vector MoharExtensions.median_abs_le_of_independent_part_vector \
  MoharExtensions.median_abs_le_sqrt_two_of_cross_neighbor_difference MoharExtensions.cubic_adjacency_tail_counts MoharExtensions.edgeIncidence_mul_transpose \
  MoharExtensions.edgeIncidence_transpose_mul MoharExtensions.lineGraph_median_abs_le_seven_fifths MoharExtensions.squareFree_regular_fourth_diag \
  MoharExtensions.cubic_squareFree_fourth_trace MoharExtensions.lineGraph_squareFree_cubic_median_abs_le_seven_fifths MoharExtensions.projectivePlanePolynomial_diagonal_zero \
  MoharExtensions.projectivePlanePolynomial_indefinite MoharExtensions.degreeEight_moment_matching_tail_obstruction MoharExtensions.no_degreeEight_tail_majorant
scripts/verify_axioms.sh --profile standard_only Conjectures.Mohar.Extensions.NonProjectivePlaneGaps \
  MoharGeneral.bruck_ryser_order_six MoharGeneral.not_hasProjectivePlane_six MoharGeneral.projectivePlane_spectral_defect \
  MoharGeneral.mohar_non_pp_upper_gap MoharGeneral.mohar_non_pp_triangle_free_lower_gap MoharGeneral.mohar_d4_connected_nonbipartite_upper_gap \
  MoharGeneral.mohar_d7_upper_gap MoharGeneral.mohar_d7_triangle_free_lower_gap MoharGeneral.mohar_d11_upper_gap \
  MoharGeneral.mohar_d11_triangle_free_lower_gap
```

## Appended v2 Re-Audit & Refresh Records (d3ab7113)

The ten independent dual-blind `v2` records below are anchored at `audited_commit: d3ab711339b6e37f6b96b70b94b4a8cf55a583b0` (PR #72 head, following PR #69, PR #70, and PR #71). Together they resolve all five prior `v1` companion-paper wording, reproducibility, and kernel-attribution catches, refresh the four untouched `9708f572` companion-paper suites while dropping global `PAPERS.md` from `watched_files` under the standing suite-local watch policy, and refresh `M4-W16-TransitionStateTheory` after PR #69's behavior-preserving `CollisionTheory.ModelAssumptions` refactor. Across all 10 entries (687 registered declarations), every registered FQN matches `formalization.yaml` verbatim with zero `sorry`, `admit`, `axiom`, `native_decide`, or `unsafe`, bringing Tier-0 semantic-audit passing coverage to **39 / 39 (100.0%)** with **0 `needs_revision`**, **0 `stale`**, and **0 `pending`**.

### SA-Conjecture-Muller-AtomicQ2-PowerThreshold-v2

```yaml
record_id: SA-Conjecture-Muller-AtomicQ2-PowerThreshold-v2
audit_kind: catalog_entry
entry_id: Conjecture-Muller-AtomicQ2-PowerThreshold
module: Conjectures/MullerQ2Atomic
watched_files:
  - Conjectures/MullerQ2Atomic/CHFContinuumDisproof.lean
  - Conjectures/MullerQ2Atomic/Main.lean
  - Conjectures/MullerQ2Atomic/MullerQ2NeonContinuum.lean
  - Conjectures/MullerQ2Atomic/MullerQ2ShellMechanism.lean
  - Conjectures/MullerQ2Atomic/PowerFunctionalSharpThreshold.lean
  - Conjectures/MullerQ2Atomic/DERIVATION.md
  - Conjectures/MullerQ2Atomic/README.md
  - Conjectures/MullerQ2Atomic/paper/main.tex
  - Conjectures/MullerQ2Atomic/paper/sections/01_introduction.tex
  - Conjectures/MullerQ2Atomic/paper/sections/02_setting.tex
  - Conjectures/MullerQ2Atomic/paper/sections/03_mechanism.tex
  - Conjectures/MullerQ2Atomic/paper/sections/04_main_theorem.tex
  - Conjectures/MullerQ2Atomic/paper/sections/05_chf.tex
  - Conjectures/MullerQ2Atomic/paper/sections/06_power.tex
  - Conjectures/MullerQ2Atomic/paper/sections/07_verification.tex
  - Conjectures/MullerQ2Atomic/paper/sections/08_exploratory.tex
  - Conjectures/MullerQ2Atomic/paper/sections/09_discussion.tex
  - Conjectures/MullerQ2Atomic/paper/sections/10_ai_disclosure.tex
  - Conjectures/MullerQ2Atomic/paper/sections/11_data_availability.tex
  - lake-manifest.json
  - lean-toolchain
audited_commit: d3ab711339b6e37f6b96b70b94b4a8cf55a583b0
scope: full_registered_decls
derived_status: current
supersedes: SA-Conjecture-Muller-AtomicQ2-PowerThreshold-v1
auditors:
  claude_opus_5_5: verified_with_caveats
  gpt_6_2_astra: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 149
audited_declarations:
  - MullerQ2ShellMechanism.mp2Monopole_eq
  - MullerQ2ShellMechanism.mullerMonopole_square
  - MullerQ2ShellMechanism.mullerMonopole_lower
  - MullerQ2ShellMechanism.mullerMonopoleOpt_eq
  - MullerQ2ShellMechanism.mullerMonopole_minimum
  - MullerQ2ShellMechanism.monopole_muller_minus_mp2
  - MullerQ2ShellMechanism.monopole_gap_zero_at_K1
  - MullerQ2ShellMechanism.monopole_gap_pos_of_two_le
  - MullerQ2ShellMechanism.monopole_mp2_ratio
  - MullerQ2ShellMechanism.resolvent_identity
  - MullerQ2ShellMechanism.resolvent_residual_upper
  - MullerQ2ShellMechanism.resolvent_muller_lower
  - MullerQ2ShellMechanism.sylvester_equation
  - MullerQ2ShellMechanism.sylvester_minimum
  - MullerQ2ShellMechanism.sylvester_posSemidef
  - MullerQ2ShellMechanism.centrifugal_comparison
  - MullerQ2ShellMechanism.high_l_telescoping
  - MullerQ2ShellMechanism.high_l_sum_bound
  - MullerQ2ShellMechanism.hydrogenic_slater_condon_table
  - MullerQ2ShellMechanism.mullerN2Core_eq
  - MullerQ2ShellMechanism.neon_closed_shell_agrees
  - MullerQ2ShellMechanism.neon_first_order_energy_exact
  - MullerQ2ShellMechanism.neon_zeroth_order_energy_exact
  - MullerQ2ShellMechanism.li_fci_levels_exact
  - MullerQ2ShellMechanism.li_fci_hamiltonian_diagonal
  - MullerQ2ShellMechanism.li_fci_energy_exact
  - MullerQ2ShellMechanism.li_fci_ground_energy
  - MullerQ2ShellMechanism.li_muller_strictly_below_fci
  - CHFContinuumDisproof.occupation_split
  - CHFContinuumDisproof.occupation_polynomial
  - CHFContinuumDisproof.occupation_le_sqrt
  - CHFContinuumDisproof.finite_rank_functional_ordering
  - CHFContinuumDisproof.single_site_self_interaction
  - CHFContinuumDisproof.single_site_self_interaction_neg
  - CHFContinuumDisproof.ims_gradient_identity
  - CHFContinuumDisproof.ims_differentiated_partition
  - CHFContinuumDisproof.ims_trigonometric_gradient
  - CHFContinuumDisproof.ims_trigonometric_partition_derivatives
  - CHFContinuumDisproof.ims_pointwise_quadratic_form
  - CHFContinuumDisproof.hydrogen_ims_lower
  - CHFContinuumDisproof.ims_integrated_quadratic_form
  - CHFContinuumDisproof.hydrogen_radial_moment
  - CHFContinuumDisproof.hydrogen_1s_direct_radial_integral
  - CHFContinuumDisproof.hydrogen_transition_radial_integral
  - CHFContinuumDisproof.sto_spin_trial_expansion
  - CHFContinuumDisproof.sto_trial_formula
  - CHFContinuumDisproof.sto_trial_strict_upper
  - CHFContinuumDisproof.pi_lt_twenty_two_sevenths
  - CHFContinuumDisproof.ims_rational_lower
  - CHFContinuumDisproof.sto_ims_gap_20
  - CHFContinuumDisproof.sto_ims_gap_24
  - CHFContinuumDisproof.sto_ims_gap_32
  - CHFContinuumDisproof.sto_ims_gap_48
  - CHFContinuumDisproof.sto_ims_gap_64
  - CHFContinuumDisproof.chf_h2plus_continuum_upper_bound_disproof
  - CHFContinuumDisproof.chf_h2plus_continuum_at_twenty
  - CHFContinuumDisproof.hydrogen_trial_expansion
  - CHFContinuumDisproof.neutral_hydrogen_trial_strict_upper
  - CHFContinuumDisproof.neutral_hydrogen_exact_ground
  - CHFContinuumDisproof.chf_neutral_hydrogen_upper_bound_disproof
  - CHFContinuumDisproof.hydrogen_cutoff_1s_radial_integral
  - CHFContinuumDisproof.hydrogen_cutoff_2p_radial_integral
  - CHFContinuumDisproof.exp_neg_nat_upper
  - CHFContinuumDisproof.hydrogen_cutoff_tail_bounds
  - CHFContinuumDisproof.hydrogen_cutoff_errors
  - CHFContinuumDisproof.hydrogen_coupling_gt_one_sixty_fourth
  - CHFContinuumDisproof.hydrogen_cutoff_exchange_lower
  - CHFContinuumDisproof.cutoff_hydrogen_site_upper
  - CHFContinuumDisproof.neutral_h2_intersite_kernel
  - CHFContinuumDisproof.chf_neutral_h2_continuum_upper_bound_disproof
  - CHFContinuumDisproof.neutral_h2_gap_positive
  - PowerFunctionalSharpThreshold.power_young_minimum
  - PowerFunctionalSharpThreshold.power_young_scaled
  - PowerFunctionalSharpThreshold.chf_rounding_strict
  - PowerFunctionalSharpThreshold.chf_rounding_nonneg
  - PowerFunctionalSharpThreshold.low_energy_excess
  - PowerFunctionalSharpThreshold.tail_power_trace
  - PowerFunctionalSharpThreshold.leading_two_trace_bound
  - PowerFunctionalSharpThreshold.chf_correction_trace_weights
  - PowerFunctionalSharpThreshold.power_natural_orbital_rounding
  - PowerFunctionalSharpThreshold.chf_natural_orbital_rounding
  - PowerFunctionalSharpThreshold.pair_coupling_radial_formula
  - PowerFunctionalSharpThreshold.pair_drop_exact
  - PowerFunctionalSharpThreshold.rayleigh_quotient_drop
  - PowerFunctionalSharpThreshold.hf_square_completion
  - PowerFunctionalSharpThreshold.radial_response_slope_upper
  - PowerFunctionalSharpThreshold.hf_reference_lower_scaled
  - PowerFunctionalSharpThreshold.centered_rayleigh_quotient
  - PowerFunctionalSharpThreshold.two_determinant_reference_upper
  - PowerFunctionalSharpThreshold.HeLikeContinuumModel.power_le_hf
  - PowerFunctionalSharpThreshold.HeLikeContinuumModel.power_inf_mono
  - PowerFunctionalSharpThreshold.HeLikeContinuumModel.muller_le_power_and_hf
  - PowerFunctionalSharpThreshold.HeLikeContinuumModel.hf_reference_lower
  - PowerFunctionalSharpThreshold.HeLikeContinuumModel.exact_reference_upper
  - PowerFunctionalSharpThreshold.HeLikeContinuumModel.chf_eq_hf
  - PowerFunctionalSharpThreshold.HeLikeContinuumModel.power_lower_from_rounding
  - PowerFunctionalSharpThreshold.HeLikeContinuumModel.power_one_eq_hf
  - PowerFunctionalSharpThreshold.heLikeContinuumModel_nonempty
  - PowerFunctionalSharpThreshold.chf_he_like_lower_bound_disproof
  - PowerFunctionalSharpThreshold.power_functional_alpha_one
  - PowerFunctionalSharpThreshold.chf_he_like_gap_positive
  - PowerFunctionalSharpThreshold.power_functional_sharp_threshold_general
  - PowerFunctionalSharpThreshold.power_functional_alpha_three_quarters
  - PowerFunctionalSharpThreshold.power_functional_alpha_two_thirds
  - PowerFunctionalSharpThreshold.power_functional_alpha_three_fifths
  - PowerFunctionalSharpThreshold.power_gap_positive
  - MullerQ2NeonContinuum.loss_constants
  - MullerQ2NeonContinuum.offset_constants
  - MullerQ2NeonContinuum.spectral_gap
  - MullerQ2NeonContinuum.shifted_kinetic_form
  - MullerQ2NeonContinuum.localization_norms
  - MullerQ2NeonContinuum.trace_sqrt_bound
  - MullerQ2NeonContinuum.core_coulomb
  - MullerQ2NeonContinuum.prelocalization
  - MullerQ2NeonContinuum.prelocalization_quadratic
  - MullerQ2NeonContinuum.localized_quadratic_loss
  - MullerQ2NeonContinuum.localized_spectral_cut
  - MullerQ2NeonContinuum.rounding
  - MullerQ2NeonContinuum.rounding_angular_multiplicities
  - MullerQ2NeonContinuum.rounding_norms
  - MullerQ2NeonContinuum.exchange_monotonicity
  - MullerQ2NeonContinuum.virtual_projection_identity
  - MullerQ2NeonContinuum.virtual_projection
  - MullerQ2NeonContinuum.virtual_remainder
  - MullerQ2NeonContinuum.virtual_square_completion
  - MullerQ2NeonContinuum.singles_projection_identity
  - MullerQ2NeonContinuum.singles_projection
  - MullerQ2NeonContinuum.singles_remainder
  - MullerQ2NeonContinuum.singles_square_completion
  - MullerQ2NeonContinuum.angular_tail_constant
  - MullerQ2NeonContinuum.angular_tail_sum
  - MullerQ2NeonContinuum.muller_sturmian_offsets
  - MullerQ2NeonContinuum.muller_angular_tail
  - MullerQ2NeonContinuum.muller_lower_scaled
  - MullerQ2NeonContinuum.shifted_ten_electron_form
  - MullerQ2NeonContinuum.exact_trial_interaction_bound
  - MullerQ2NeonContinuum.ten_electron_pair_bound
  - MullerQ2NeonContinuum.trial_receipt_constants
  - MullerQ2NeonContinuum.exact_trial_certificate
  - MullerQ2NeonContinuum.trial_rayleigh_identity
  - MullerQ2NeonContinuum.normalized_offset_upper
  - MullerQ2NeonContinuum.exact_trial_rayleigh_upper
  - MullerQ2NeonContinuum.NeonContinuumModel.muller_lower
  - MullerQ2NeonContinuum.NeonContinuumModel.exact_upper
  - MullerQ2NeonContinuum.finite_charge_cutoff
  - MullerQ2NeonContinuum.muller_q2_neon_continuum_disproof
  - MullerQ2NeonContinuum.muller_q2_neon_continuum_disproof_nat
  - MullerQ2NeonContinuum.muller_q2_neon_continuum_asymptotic
  - MullerQ2NeonContinuum.neon_continuum_model_nonvacuous
```

- **`checks.symbol`**: All 149 registered FQNs across the four proof modules (`MullerQ2ShellMechanism` 28, `CHFContinuumDisproof` 43, `PowerFunctionalSharpThreshold` 35, `MullerQ2NeonContinuum` 43) resolve uniquely to public theorems with zero `sorry`/`admit`/`axiom`/`native_decide`/`unsafe`. All five suite Lean modules, `lake-manifest.json`, and `lean-toolchain` are byte-identical between `620b4b4b` and `d3ab7113`, and the 149-declaration registration list in `formalization.yaml` is unchanged.
- **`checks.premises`**: Unchanged from `v1`: neon-like disproof theorems consume `NeonContinuumModel` and `Z ≥ 933035176847` (`MullerQ2NeonContinuum.lean:40, 1006, 1086`); CHF continuum upper-bound disproofs consume `HydrogenIMSData`, `HydrogenSTOData`, and strict gap hypotheses (`CHFContinuumDisproof.lean:331–356`); two-electron lower-bound and power-functional threshold theorems consume `HeLikeContinuumModel` (`PowerFunctionalSharpThreshold.lean:572, 861, 871, 894`), with explicit nonvacuity witnesses (`neon_continuum_model_nonvacuous`, `heLikeContinuumModel_nonempty`).
- **`checks.strength`**: All `v1` documentary, physical-wording, and reproducibility catches are resolved at `d3ab7113` (PR #70 + PR #72) with zero new inaccuracies: (1) `formalization.yaml:1725`, `PAPERS.md:44`, `DERIVATION.md:1`, and `README.md` now explicitly qualify the two-sided CHF continuum disproofs and power-functional violation thresholds (`α ∈ (1/2, 1]`) as conditional on the continuum-model interfaces and cite Frank–Lieb–Seiringer–Siedentop (2007) Prop. 12 for the external `α = 1/2` endpoint; (2) `paper/sections/05_chf.tex:58–61` replaces the erroneous "no spatial overlap" claim with the physically accurate statement that the two `1s` spatial orbitals have nonzero spatial overlap while opposite spins render the spin orbitals orthogonal so cross-centre exchange vanishes; (3) all stale `Lean v4.34.1` references in `07_verification.tex` and `11_data_availability.tex` are updated to `v4.36.0` (0 suite-wide hits remaining); and (4) `07_verification.tex` and `11_data_availability.tex` now accurately describe the actual per-declaration `[standard_only]` + `cmp` output of `scripts/verify_axioms.sh` (without a fabricated `PASS` summary line), reflect that the four proof modules sit directly under `Conjectures/MullerQ2Atomic/` (not a `Lean/` subdirectory) with rational endpoints embedded in `MullerQ2NeonContinuum.lean`, and separate runnable in-repo Lean verification from non-distributed external Sturmian/finite-`Z` Python workflows.
- **`boundaries`**: Disclosed scope boundaries carry forward from `v1`: the continuum disproofs quantify over abstract model interfaces rather than formalizing the `N`-electron Schrödinger operator; the nonemptiness witnesses establish algebraic consistency rather than instantiating a physical Coulomb atom; the `α = 1/2` lower-bound endpoint relies externally on FLSS (2007) Prop. 12; and the external 105-digit Sturmian / finite-`Z` certificate generators (`sturmian.py`, `finite_z.py`, `verify_finite_z_chain.py`) are not distributed in-tree.
- **`evidence`**: Primary references: Companion paper `Conjectures/MullerQ2Atomic/paper/main.tex` and `sections/01–11*.tex` (Zenodo DOI `10.5281/zenodo.25106416`); Frank, Lieb, Seiringer & Siedentop (2007), Prop. 12. Diff `620b4b4b..d3ab7113` touches only `DERIVATION.md`, `README.md`, `paper/sections/{05_chf,07_verification,11_data_availability}.tex`, and the entry title in `formalization.yaml` (0 `.lean` edits). The `standard_only` axiom profile is certified by repository CI on `audited_commit` (`d3ab711339b6e37f6b96b70b94b4a8cf55a583b0`); both blind `v2` reviews were strictly read-only source inspections without rebuilding. Reproducible axiom-audit command(s):

```bash
scripts/verify_axioms.sh --profile standard_only Conjectures.MullerQ2Atomic.MullerQ2ShellMechanism \
  MullerQ2ShellMechanism.mp2Monopole_eq MullerQ2ShellMechanism.mullerMonopole_square MullerQ2ShellMechanism.mullerMonopole_lower \
  MullerQ2ShellMechanism.mullerMonopoleOpt_eq MullerQ2ShellMechanism.mullerMonopole_minimum MullerQ2ShellMechanism.monopole_muller_minus_mp2 \
  MullerQ2ShellMechanism.monopole_gap_zero_at_K1 MullerQ2ShellMechanism.monopole_gap_pos_of_two_le MullerQ2ShellMechanism.monopole_mp2_ratio \
  MullerQ2ShellMechanism.resolvent_identity MullerQ2ShellMechanism.resolvent_residual_upper MullerQ2ShellMechanism.resolvent_muller_lower \
  MullerQ2ShellMechanism.sylvester_equation MullerQ2ShellMechanism.sylvester_minimum MullerQ2ShellMechanism.sylvester_posSemidef \
  MullerQ2ShellMechanism.centrifugal_comparison MullerQ2ShellMechanism.high_l_telescoping MullerQ2ShellMechanism.high_l_sum_bound \
  MullerQ2ShellMechanism.hydrogenic_slater_condon_table MullerQ2ShellMechanism.mullerN2Core_eq MullerQ2ShellMechanism.neon_closed_shell_agrees \
  MullerQ2ShellMechanism.neon_first_order_energy_exact MullerQ2ShellMechanism.neon_zeroth_order_energy_exact MullerQ2ShellMechanism.li_fci_levels_exact \
  MullerQ2ShellMechanism.li_fci_hamiltonian_diagonal MullerQ2ShellMechanism.li_fci_energy_exact MullerQ2ShellMechanism.li_fci_ground_energy \
  MullerQ2ShellMechanism.li_muller_strictly_below_fci
scripts/verify_axioms.sh --profile standard_only Conjectures.MullerQ2Atomic.CHFContinuumDisproof \
  CHFContinuumDisproof.occupation_split CHFContinuumDisproof.occupation_polynomial CHFContinuumDisproof.occupation_le_sqrt \
  CHFContinuumDisproof.finite_rank_functional_ordering CHFContinuumDisproof.single_site_self_interaction CHFContinuumDisproof.single_site_self_interaction_neg \
  CHFContinuumDisproof.ims_gradient_identity CHFContinuumDisproof.ims_differentiated_partition CHFContinuumDisproof.ims_trigonometric_gradient \
  CHFContinuumDisproof.ims_trigonometric_partition_derivatives CHFContinuumDisproof.ims_pointwise_quadratic_form CHFContinuumDisproof.hydrogen_ims_lower \
  CHFContinuumDisproof.ims_integrated_quadratic_form CHFContinuumDisproof.hydrogen_radial_moment CHFContinuumDisproof.hydrogen_1s_direct_radial_integral \
  CHFContinuumDisproof.hydrogen_transition_radial_integral CHFContinuumDisproof.sto_spin_trial_expansion CHFContinuumDisproof.sto_trial_formula \
  CHFContinuumDisproof.sto_trial_strict_upper CHFContinuumDisproof.pi_lt_twenty_two_sevenths CHFContinuumDisproof.ims_rational_lower \
  CHFContinuumDisproof.sto_ims_gap_20 CHFContinuumDisproof.sto_ims_gap_24 CHFContinuumDisproof.sto_ims_gap_32 \
  CHFContinuumDisproof.sto_ims_gap_48 CHFContinuumDisproof.sto_ims_gap_64 CHFContinuumDisproof.chf_h2plus_continuum_upper_bound_disproof \
  CHFContinuumDisproof.chf_h2plus_continuum_at_twenty CHFContinuumDisproof.hydrogen_trial_expansion CHFContinuumDisproof.neutral_hydrogen_trial_strict_upper \
  CHFContinuumDisproof.neutral_hydrogen_exact_ground CHFContinuumDisproof.chf_neutral_hydrogen_upper_bound_disproof CHFContinuumDisproof.hydrogen_cutoff_1s_radial_integral \
  CHFContinuumDisproof.hydrogen_cutoff_2p_radial_integral CHFContinuumDisproof.exp_neg_nat_upper CHFContinuumDisproof.hydrogen_cutoff_tail_bounds \
  CHFContinuumDisproof.hydrogen_cutoff_errors CHFContinuumDisproof.hydrogen_coupling_gt_one_sixty_fourth CHFContinuumDisproof.hydrogen_cutoff_exchange_lower \
  CHFContinuumDisproof.cutoff_hydrogen_site_upper CHFContinuumDisproof.neutral_h2_intersite_kernel CHFContinuumDisproof.chf_neutral_h2_continuum_upper_bound_disproof \
  CHFContinuumDisproof.neutral_h2_gap_positive
scripts/verify_axioms.sh --profile standard_only Conjectures.MullerQ2Atomic.PowerFunctionalSharpThreshold \
  PowerFunctionalSharpThreshold.power_young_minimum PowerFunctionalSharpThreshold.power_young_scaled PowerFunctionalSharpThreshold.chf_rounding_strict \
  PowerFunctionalSharpThreshold.chf_rounding_nonneg PowerFunctionalSharpThreshold.low_energy_excess PowerFunctionalSharpThreshold.tail_power_trace \
  PowerFunctionalSharpThreshold.leading_two_trace_bound PowerFunctionalSharpThreshold.chf_correction_trace_weights PowerFunctionalSharpThreshold.power_natural_orbital_rounding \
  PowerFunctionalSharpThreshold.chf_natural_orbital_rounding PowerFunctionalSharpThreshold.pair_coupling_radial_formula PowerFunctionalSharpThreshold.pair_drop_exact \
  PowerFunctionalSharpThreshold.rayleigh_quotient_drop PowerFunctionalSharpThreshold.hf_square_completion PowerFunctionalSharpThreshold.radial_response_slope_upper \
  PowerFunctionalSharpThreshold.hf_reference_lower_scaled PowerFunctionalSharpThreshold.centered_rayleigh_quotient PowerFunctionalSharpThreshold.two_determinant_reference_upper \
  PowerFunctionalSharpThreshold.HeLikeContinuumModel.power_le_hf PowerFunctionalSharpThreshold.HeLikeContinuumModel.power_inf_mono PowerFunctionalSharpThreshold.HeLikeContinuumModel.muller_le_power_and_hf \
  PowerFunctionalSharpThreshold.HeLikeContinuumModel.hf_reference_lower PowerFunctionalSharpThreshold.HeLikeContinuumModel.exact_reference_upper PowerFunctionalSharpThreshold.HeLikeContinuumModel.chf_eq_hf \
  PowerFunctionalSharpThreshold.HeLikeContinuumModel.power_lower_from_rounding PowerFunctionalSharpThreshold.HeLikeContinuumModel.power_one_eq_hf PowerFunctionalSharpThreshold.heLikeContinuumModel_nonempty \
  PowerFunctionalSharpThreshold.chf_he_like_lower_bound_disproof PowerFunctionalSharpThreshold.power_functional_alpha_one PowerFunctionalSharpThreshold.chf_he_like_gap_positive \
  PowerFunctionalSharpThreshold.power_functional_sharp_threshold_general PowerFunctionalSharpThreshold.power_functional_alpha_three_quarters PowerFunctionalSharpThreshold.power_functional_alpha_two_thirds \
  PowerFunctionalSharpThreshold.power_functional_alpha_three_fifths PowerFunctionalSharpThreshold.power_gap_positive
scripts/verify_axioms.sh --profile standard_only Conjectures.MullerQ2Atomic.MullerQ2NeonContinuum \
  MullerQ2NeonContinuum.loss_constants MullerQ2NeonContinuum.offset_constants MullerQ2NeonContinuum.spectral_gap \
  MullerQ2NeonContinuum.shifted_kinetic_form MullerQ2NeonContinuum.localization_norms MullerQ2NeonContinuum.trace_sqrt_bound \
  MullerQ2NeonContinuum.core_coulomb MullerQ2NeonContinuum.prelocalization MullerQ2NeonContinuum.prelocalization_quadratic \
  MullerQ2NeonContinuum.localized_quadratic_loss MullerQ2NeonContinuum.localized_spectral_cut MullerQ2NeonContinuum.rounding \
  MullerQ2NeonContinuum.rounding_angular_multiplicities MullerQ2NeonContinuum.rounding_norms MullerQ2NeonContinuum.exchange_monotonicity \
  MullerQ2NeonContinuum.virtual_projection_identity MullerQ2NeonContinuum.virtual_projection MullerQ2NeonContinuum.virtual_remainder \
  MullerQ2NeonContinuum.virtual_square_completion MullerQ2NeonContinuum.singles_projection_identity MullerQ2NeonContinuum.singles_projection \
  MullerQ2NeonContinuum.singles_remainder MullerQ2NeonContinuum.singles_square_completion MullerQ2NeonContinuum.angular_tail_constant \
  MullerQ2NeonContinuum.angular_tail_sum MullerQ2NeonContinuum.muller_sturmian_offsets MullerQ2NeonContinuum.muller_angular_tail \
  MullerQ2NeonContinuum.muller_lower_scaled MullerQ2NeonContinuum.shifted_ten_electron_form MullerQ2NeonContinuum.exact_trial_interaction_bound \
  MullerQ2NeonContinuum.ten_electron_pair_bound MullerQ2NeonContinuum.trial_receipt_constants MullerQ2NeonContinuum.exact_trial_certificate \
  MullerQ2NeonContinuum.trial_rayleigh_identity MullerQ2NeonContinuum.normalized_offset_upper MullerQ2NeonContinuum.exact_trial_rayleigh_upper \
  MullerQ2NeonContinuum.NeonContinuumModel.muller_lower MullerQ2NeonContinuum.NeonContinuumModel.exact_upper MullerQ2NeonContinuum.finite_charge_cutoff \
  MullerQ2NeonContinuum.muller_q2_neon_continuum_disproof MullerQ2NeonContinuum.muller_q2_neon_continuum_disproof_nat MullerQ2NeonContinuum.muller_q2_neon_continuum_asymptotic \
  MullerQ2NeonContinuum.neon_continuum_model_nonvacuous
```

### SA-Conjecture-2DLJ5to7-GlobalOptimality-v2

```yaml
record_id: SA-Conjecture-2DLJ5to7-GlobalOptimality-v2
audit_kind: catalog_entry
entry_id: Conjecture-2DLJ5to7-GlobalOptimality
module: Conjectures/MorseAnd2DLJ
watched_files:
  - Conjectures/MorseAnd2DLJ/GeneralRigidityUniqueness.lean
  - Conjectures/MorseAnd2DLJ/GeneralSoundnessKernel.lean
  - Conjectures/MorseAnd2DLJ/LJ2DSeparationAndWitness.lean
  - Conjectures/MorseAnd2DLJ/Main.lean
  - Conjectures/MorseAnd2DLJ/MorseSeparationAndTransition.lean
  - Conjectures/MorseAnd2DLJ/DERIVATION.md
  - Conjectures/MorseAnd2DLJ/README.md
  - Conjectures/MorseAnd2DLJ/certificates/manifest.json
  - Conjectures/MorseAnd2DLJ/certificates/master_lj2d_4_7_report.json
  - Conjectures/MorseAnd2DLJ/paper/main.tex
  - lake-manifest.json
  - lean-toolchain
audited_commit: d3ab711339b6e37f6b96b70b94b4a8cf55a583b0
scope: full_registered_decls
derived_status: current
supersedes: SA-Conjecture-2DLJ5to7-GlobalOptimality-v1
auditors:
  claude_opus_5_5: verified_with_caveats
  gpt_6_2_astra: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 106
audited_declarations:
  - GeneralSoundnessKernel.edge_inner_eq_sqDist
  - GeneralSoundnessKernel.traceless_tensor_gram_sum_squares
  - GeneralSoundnessKernel.traceless_tensor_gram_psd
  - GeneralSoundnessKernel.traceless_tensor_gram_psd_dim2
  - GeneralSoundnessKernel.traceless_tensor_gram_psd_dim3
  - GeneralSoundnessKernel.lifted_tensor_entry_eq
  - GeneralSoundnessKernel.traceless_tensor_lifted_cut_nonneg
  - GeneralSoundnessKernel.centered_gram_psd
  - GeneralSoundnessKernel.centered_gram_sqDist
  - GeneralSoundnessKernel.centered_gram_eq_double_centered
  - GeneralSoundnessKernel.double_centered_distance_psd
  - GeneralSoundnessKernel.centered_gram_trace_sq_le
  - GeneralSoundnessKernel.sum_sqDist
  - GeneralSoundnessKernel.sum_sqDist_sq
  - GeneralSoundnessKernel.rank_d_distance_moment_ineq
  - GeneralSoundnessKernel.rank_d_distance_moment_ineq_dim2
  - GeneralSoundnessKernel.rank_d_distance_moment_ineq_dim3
  - GeneralSoundnessKernel.rank_d_centered_distance_moment_ineq
  - GeneralSoundnessKernel.rank_d_centered_distance_moment_ineq_dim2
  - GeneralSoundnessKernel.rank_d_centered_distance_moment_ineq_dim3
  - GeneralSoundnessKernel.shor_lift_psd
  - GeneralSoundnessKernel.lp_sdp_dual_certificate_sound
  - GeneralSoundnessKernel.farkas_infeasibility_sound
  - GeneralSoundnessKernel.lp_sdp_dual_certificate_sound_of_zero_residual
  - GeneralSoundnessKernel.farkas_infeasibility_sound_of_zero_residual
  - GeneralSoundnessKernel.unordered_pairs_card
  - GeneralSoundnessKernel.energy_ge_weak_edge_count
  - GeneralSoundnessKernel.weak_edge_count_le
  - GeneralSoundnessKernel.retained_pairs_card
  - GeneralSoundnessKernel.incident_pairs_card
  - GeneralSoundnessKernel.vertex_deletion_energy_lower_bound
  - GeneralRigidityUniqueness.projector_frobenius_contraction
  - GeneralRigidityUniqueness.gram_from_squared_distances
  - GeneralRigidityUniqueness.gram_frob_le_half_dist_sq
  - GeneralRigidityUniqueness.gram_diff_eq_sym_product
  - GeneralRigidityUniqueness.sym_product_frobenius_lower
  - GeneralRigidityUniqueness.procrustes_configuration_gram_lower
  - GeneralRigidityUniqueness.procrustes_cross_gram_square_lower
  - GeneralRigidityUniqueness.procrustes_cross_gram_lower
  - GeneralRigidityUniqueness.procrustes_midpoint_gram_lower
  - GeneralRigidityUniqueness.procrustes_displacement_bound
  - GeneralRigidityUniqueness.orthogonal_group_isCompact
  - GeneralRigidityUniqueness.exists_orthogonal_procrustes
  - GeneralRigidityUniqueness.procrustes_cross_posSemidef
  - GeneralRigidityUniqueness.procrustes_orthogonal_to_rigid_motions
  - GeneralRigidityUniqueness.procrustes_gram_bound
  - GeneralRigidityUniqueness.procrustes_displacement_le_gram_error
  - GeneralRigidityUniqueness.centered_center
  - GeneralRigidityUniqueness.gram_center
  - GeneralRigidityUniqueness.procrustes_glue_of_gram_bound
  - GeneralRigidityUniqueness.congruent_collisionFree
  - GeneralRigidityUniqueness.procrustes_glue_of_distance_bound
  - GeneralRigidityUniqueness.pairEnergy_symmetryInvariant
  - GeneralRigidityUniqueness.taylor_second_order_integral_remainder
  - GeneralRigidityUniqueness.taylor_second_order_integral_coercivity
  - GeneralRigidityUniqueness.gershgorin_lower_bound
  - GeneralRigidityUniqueness.gershgorin_posDef
  - GeneralRigidityUniqueness.sliced_hessian_integral_coercivity
  - GeneralRigidityUniqueness.sliced_hessian_strict_minimum
  - GeneralRigidityUniqueness.isOpen_collisionFree
  - GeneralRigidityUniqueness.congruent_globalMinimizer
  - GeneralRigidityUniqueness.global_minimizer_stationary
  - GeneralRigidityUniqueness.global_optimality_and_uniqueness_assembly
  - GeneralRigidityUniqueness.global_optimality_and_uniqueness_of_stationary_gluing
  - LJ2DSeparationAndWitness.ljPair_ge_neg_one
  - LJ2DSeparationAndWitness.ljPair_strictAntiOn
  - LJ2DSeparationAndWitness.ljPair_strictMonoOn
  - LJ2DSeparationAndWitness.ljPair_eq_neg_one_iff
  - LJ2DSeparationAndWitness.ljPair_ge_neg_tau_iff_branches
  - LJ2DSeparationAndWitness.ljPair_eliminates_short_weak
  - LJ2DSeparationAndWitness.lj2d_3_global_min_and_unique
  - LJ2DSeparationAndWitness.lj2d_3_equilateral_witness
  - LJ2DSeparationAndWitness.lj2d_4_witness_upper_bound
  - LJ2DSeparationAndWitness.lj2d_5_witness_upper_bound
  - LJ2DSeparationAndWitness.lj2d_6_witness_upper_bound
  - LJ2DSeparationAndWitness.lj2d_7_witness_upper_bound
  - LJ2DSeparationAndWitness.lj2d_8_witness_upper_bound
  - LJ2DSeparationAndWitness.lj2d_7_centered_hexagon_upper_bound
  - LJ2DSeparationAndWitness.lj2d_sublevel_star_budget_rmin
  - LJ2DSeparationAndWitness.ljEnergy_hasDerivAt_translateParticle_zero
  - LJ2DSeparationAndWitness.lj2d_stationary_axial_force_balance
  - LJ2DSeparationAndWitness.lj2d_stationary_virial_zero
  - LJ2DSeparationAndWitness.plane_four_points_max_sqDist_ge_two_rmin_sq
  - MorseSeparationAndTransition.morsePair_ge_neg_one
  - MorseSeparationAndTransition.morsePair_eq_neg_one_iff
  - MorseSeparationAndTransition.morsePair_strictAntiOn
  - MorseSeparationAndTransition.morsePair_strictMonoOn
  - MorseSeparationAndTransition.morseU_sq_hasDerivAt
  - MorseSeparationAndTransition.morseU_sq_second_deriv
  - MorseSeparationAndTransition.morseU_sq_second_deriv_pos
  - MorseSeparationAndTransition.morseU_sq_strictConvexOn
  - MorseSeparationAndTransition.exp_taylor_lower_bound
  - MorseSeparationAndTransition.exp_taylor_upper_bound
  - MorseSeparationAndTransition.morse4_global_min_and_unique
  - MorseSeparationAndTransition.morse4_tetrahedron_attains
  - MorseSeparationAndTransition.morse_sublevel_star_budget_rmin
  - MorseSeparationAndTransition.morse_stationary_virial_zero
  - MorseSeparationAndTransition.morse_stationary_axial_force_balance
  - MorseSeparationAndTransition.morse8_witnesses_collisionFree
  - MorseSeparationAndTransition.morse8_rho3_D2d_upper_bound
  - MorseSeparationAndTransition.morse8_rho6_Cs_upper_bound
  - MorseSeparationAndTransition.morse8_rho3_D2d_lt_Cs
  - MorseSeparationAndTransition.morse8_rho6_Cs_lt_D2d
  - MorseSeparationAndTransition.exists_morse8_energy_crossover
  - MorseSeparationAndTransition.morse8_D2d_not_equiv_Cs
  - MorseSeparationAndTransition.morse8_structural_phase_transition
```

- **`checks.symbol`**: All 106 registered FQNs across the four modules (`GeneralSoundnessKernel` 31, `GeneralRigidityUniqueness` 33, `LJ2DSeparationAndWitness` 19, `MorseSeparationAndTransition` 23 — 83 planar + 23 Morse) resolve uniquely to public theorems with zero `sorry`/`admit`/`axiom`/`native_decide`/`unsafe`. All five Lean files, both JSON certificate metadata files, this entry's block in `formalization.yaml`, `lake-manifest.json`, and `lean-toolchain` are byte-identical between `620b4b4b` and `d3ab7113`.
- **`checks.premises`**: Unchanged from `v1`: `sliced_hessian_strict_minimum` (`GeneralRigidityUniqueness.lean:1074`) operates on abstract `{E}`, `{Y}`, `SlicedHessianCertificate`, `Stationary`, and `rigidSlice` without a `CollisionFree` hypothesis; `GlobalMinimizer` and the two global-uniqueness assembly theorems (`GeneralRigidityUniqueness.lean:1104, 1135, 1158`) restrict competitors to `CollisionFree` and require exclusion/localization hypotheses; `lj2d_sublevel_star_budget_rmin` (`LJ2DSeparationAndWitness.lean:374`) is likewise collision-insensitive.
- **`checks.strength`**: All `v1` manuscript precision and reproducibility catches are resolved at `d3ab7113` (PR #70 + PR #72) with independent source verification: (1) `paper/main.tex:78` and conclusion (`main.tex:653`) now restrict `C_s` on `LJ_5`/`LJ_6` to the reference geometries and state explicitly that exact point-group certification in Layer B is performed only for `N = 7` (`C_6v`), matching `certificates/master_lj2d_4_7_report.json` (`point_group: null` for levels 4–6 and `"C6v"` for level 7); (2) `paper/main.tex:605–607` scopes `CollisionFree` accurately to the configuration-level global-minimality, witness, uniqueness-assembly, and collision-sensitive energy/separation theorems while explicitly noting that abstract rigidity, sliced-Hessian coercivity, and `lj2d_sublevel_star_budget_rmin` do not carry `CollisionFree`; (3) all stale `Lean 4.34.1` strings are updated to `v4.36.0` (0 suite-wide hits remaining); and (4) `paper/main.tex:613–646` accurately distinguishes the two metadata files tracked in-tree (`certificates/manifest.json`, `certificates/master_lj2d_4_7_report.json`) from the 198 certificate bodies (194 compressed + 4 level files) and `lj2d/verify_lj2d_4_7.py` awaiting external Zenodo deposit, while specifying the exact Lake target and per-module `verify_axioms.sh` arguments.
- **`boundaries`**: Disclosed scope boundaries carry forward from `v1`: global optimality for `N = 5, 6, 7`—and exact `E_7^*` / `C_6v` point-group certification specifically for `N = 7`—combine the conditional Layer A Lean assembly theorems with the external 198-certificate solver-free Python replay (author-run `total_failures: 0` recorded in `master_lj2d_4_7_report.json`; full Layer B replay is not runnable from this checkout alone); the paper's "83 public theorems" count refers to the three planar modules (`31 + 33 + 19`), excluding the 23 registered Morse declarations.
- **`evidence`**: Primary references: Companion paper `Conjectures/MorseAnd2DLJ/paper/main.tex` (Zenodo DOI `10.5281/zenodo.25106421`; `DERIVATION.md`; `certificates/master_lj2d_4_7_report.json`). Diff `620b4b4b..d3ab7113` within the suite touches strictly `paper/main.tex` (0 `.lean`, 0 `.json`, 0 `formalization.yaml` edits). The `standard_only` axiom profile is certified by repository CI on `audited_commit` (`d3ab711339b6e37f6b96b70b94b4a8cf55a583b0`); both blind `v2` reviews were strictly read-only source inspections without rebuilding. Reproducible axiom-audit command(s):

```bash
scripts/verify_axioms.sh --profile standard_only Conjectures.MorseAnd2DLJ.GeneralSoundnessKernel \
  GeneralSoundnessKernel.edge_inner_eq_sqDist GeneralSoundnessKernel.traceless_tensor_gram_sum_squares GeneralSoundnessKernel.traceless_tensor_gram_psd \
  GeneralSoundnessKernel.traceless_tensor_gram_psd_dim2 GeneralSoundnessKernel.traceless_tensor_gram_psd_dim3 GeneralSoundnessKernel.lifted_tensor_entry_eq \
  GeneralSoundnessKernel.traceless_tensor_lifted_cut_nonneg GeneralSoundnessKernel.centered_gram_psd GeneralSoundnessKernel.centered_gram_sqDist \
  GeneralSoundnessKernel.centered_gram_eq_double_centered GeneralSoundnessKernel.double_centered_distance_psd GeneralSoundnessKernel.centered_gram_trace_sq_le \
  GeneralSoundnessKernel.sum_sqDist GeneralSoundnessKernel.sum_sqDist_sq GeneralSoundnessKernel.rank_d_distance_moment_ineq \
  GeneralSoundnessKernel.rank_d_distance_moment_ineq_dim2 GeneralSoundnessKernel.rank_d_distance_moment_ineq_dim3 GeneralSoundnessKernel.rank_d_centered_distance_moment_ineq \
  GeneralSoundnessKernel.rank_d_centered_distance_moment_ineq_dim2 GeneralSoundnessKernel.rank_d_centered_distance_moment_ineq_dim3 GeneralSoundnessKernel.shor_lift_psd \
  GeneralSoundnessKernel.lp_sdp_dual_certificate_sound GeneralSoundnessKernel.farkas_infeasibility_sound GeneralSoundnessKernel.lp_sdp_dual_certificate_sound_of_zero_residual \
  GeneralSoundnessKernel.farkas_infeasibility_sound_of_zero_residual GeneralSoundnessKernel.unordered_pairs_card GeneralSoundnessKernel.energy_ge_weak_edge_count \
  GeneralSoundnessKernel.weak_edge_count_le GeneralSoundnessKernel.retained_pairs_card GeneralSoundnessKernel.incident_pairs_card \
  GeneralSoundnessKernel.vertex_deletion_energy_lower_bound
scripts/verify_axioms.sh --profile standard_only Conjectures.MorseAnd2DLJ.GeneralRigidityUniqueness \
  GeneralRigidityUniqueness.projector_frobenius_contraction GeneralRigidityUniqueness.gram_from_squared_distances GeneralRigidityUniqueness.gram_frob_le_half_dist_sq \
  GeneralRigidityUniqueness.gram_diff_eq_sym_product GeneralRigidityUniqueness.sym_product_frobenius_lower GeneralRigidityUniqueness.procrustes_configuration_gram_lower \
  GeneralRigidityUniqueness.procrustes_cross_gram_square_lower GeneralRigidityUniqueness.procrustes_cross_gram_lower GeneralRigidityUniqueness.procrustes_midpoint_gram_lower \
  GeneralRigidityUniqueness.procrustes_displacement_bound GeneralRigidityUniqueness.orthogonal_group_isCompact GeneralRigidityUniqueness.exists_orthogonal_procrustes \
  GeneralRigidityUniqueness.procrustes_cross_posSemidef GeneralRigidityUniqueness.procrustes_orthogonal_to_rigid_motions GeneralRigidityUniqueness.procrustes_gram_bound \
  GeneralRigidityUniqueness.procrustes_displacement_le_gram_error GeneralRigidityUniqueness.centered_center GeneralRigidityUniqueness.gram_center \
  GeneralRigidityUniqueness.procrustes_glue_of_gram_bound GeneralRigidityUniqueness.congruent_collisionFree GeneralRigidityUniqueness.procrustes_glue_of_distance_bound \
  GeneralRigidityUniqueness.pairEnergy_symmetryInvariant GeneralRigidityUniqueness.taylor_second_order_integral_remainder GeneralRigidityUniqueness.taylor_second_order_integral_coercivity \
  GeneralRigidityUniqueness.gershgorin_lower_bound GeneralRigidityUniqueness.gershgorin_posDef GeneralRigidityUniqueness.sliced_hessian_integral_coercivity \
  GeneralRigidityUniqueness.sliced_hessian_strict_minimum GeneralRigidityUniqueness.isOpen_collisionFree GeneralRigidityUniqueness.congruent_globalMinimizer \
  GeneralRigidityUniqueness.global_minimizer_stationary GeneralRigidityUniqueness.global_optimality_and_uniqueness_assembly GeneralRigidityUniqueness.global_optimality_and_uniqueness_of_stationary_gluing
scripts/verify_axioms.sh --profile standard_only Conjectures.MorseAnd2DLJ.LJ2DSeparationAndWitness \
  LJ2DSeparationAndWitness.ljPair_ge_neg_one LJ2DSeparationAndWitness.ljPair_strictAntiOn LJ2DSeparationAndWitness.ljPair_strictMonoOn \
  LJ2DSeparationAndWitness.ljPair_eq_neg_one_iff LJ2DSeparationAndWitness.ljPair_ge_neg_tau_iff_branches LJ2DSeparationAndWitness.ljPair_eliminates_short_weak \
  LJ2DSeparationAndWitness.lj2d_3_global_min_and_unique LJ2DSeparationAndWitness.lj2d_3_equilateral_witness LJ2DSeparationAndWitness.lj2d_4_witness_upper_bound \
  LJ2DSeparationAndWitness.lj2d_5_witness_upper_bound LJ2DSeparationAndWitness.lj2d_6_witness_upper_bound LJ2DSeparationAndWitness.lj2d_7_witness_upper_bound \
  LJ2DSeparationAndWitness.lj2d_8_witness_upper_bound LJ2DSeparationAndWitness.lj2d_7_centered_hexagon_upper_bound LJ2DSeparationAndWitness.lj2d_sublevel_star_budget_rmin \
  LJ2DSeparationAndWitness.ljEnergy_hasDerivAt_translateParticle_zero LJ2DSeparationAndWitness.lj2d_stationary_axial_force_balance LJ2DSeparationAndWitness.lj2d_stationary_virial_zero \
  LJ2DSeparationAndWitness.plane_four_points_max_sqDist_ge_two_rmin_sq
scripts/verify_axioms.sh --profile standard_only Conjectures.MorseAnd2DLJ.MorseSeparationAndTransition \
  MorseSeparationAndTransition.morsePair_ge_neg_one MorseSeparationAndTransition.morsePair_eq_neg_one_iff MorseSeparationAndTransition.morsePair_strictAntiOn \
  MorseSeparationAndTransition.morsePair_strictMonoOn MorseSeparationAndTransition.morseU_sq_hasDerivAt MorseSeparationAndTransition.morseU_sq_second_deriv \
  MorseSeparationAndTransition.morseU_sq_second_deriv_pos MorseSeparationAndTransition.morseU_sq_strictConvexOn MorseSeparationAndTransition.exp_taylor_lower_bound \
  MorseSeparationAndTransition.exp_taylor_upper_bound MorseSeparationAndTransition.morse4_global_min_and_unique MorseSeparationAndTransition.morse4_tetrahedron_attains \
  MorseSeparationAndTransition.morse_sublevel_star_budget_rmin MorseSeparationAndTransition.morse_stationary_virial_zero MorseSeparationAndTransition.morse_stationary_axial_force_balance \
  MorseSeparationAndTransition.morse8_witnesses_collisionFree MorseSeparationAndTransition.morse8_rho3_D2d_upper_bound MorseSeparationAndTransition.morse8_rho6_Cs_upper_bound \
  MorseSeparationAndTransition.morse8_rho3_D2d_lt_Cs MorseSeparationAndTransition.morse8_rho6_Cs_lt_D2d MorseSeparationAndTransition.exists_morse8_energy_crossover \
  MorseSeparationAndTransition.morse8_D2d_not_equiv_Cs MorseSeparationAndTransition.morse8_structural_phase_transition
```

### SA-Conjecture-CatalysisHopf-ERK-v2

```yaml
record_id: SA-Conjecture-CatalysisHopf-ERK-v2
audit_kind: catalog_entry
entry_id: Conjecture-CatalysisHopf-ERK
module: Conjectures/CatalysisHopfERK
watched_files:
  - Conjectures/CatalysisHopfERK/ERK/CurveDifferentiation.lean
  - Conjectures/CatalysisHopfERK/ERK/Defs.lean
  - Conjectures/CatalysisHopfERK/ERK/Degree.lean
  - Conjectures/CatalysisHopfERK/ERK/Elimination.lean
  - Conjectures/CatalysisHopfERK/ERK/Frames.lean
  - Conjectures/CatalysisHopfERK/ERK/FullPolynomialMatrix.lean
  - Conjectures/CatalysisHopfERK/ERK/FullStability.lean
  - Conjectures/CatalysisHopfERK/ERK/Gershgorin.lean
  - Conjectures/CatalysisHopfERK/ERK/IntervalMatrix.lean
  - Conjectures/CatalysisHopfERK/ERK/Jacobian.lean
  - Conjectures/CatalysisHopfERK/ERK/JacobianEntries.lean
  - Conjectures/CatalysisHopfERK/ERK/KineticMinor.lean
  - Conjectures/CatalysisHopfERK/ERK/KonZeroPolynomialMatrix.lean
  - Conjectures/CatalysisHopfERK/ERK/KonZeroStability.lean
  - Conjectures/CatalysisHopfERK/ERK/NegativeBranch.lean
  - Conjectures/CatalysisHopfERK/ERK/Nonphysical.lean
  - Conjectures/CatalysisHopfERK/ERK/ODE.lean
  - Conjectures/CatalysisHopfERK/ERK/PhysicalBranch.lean
  - Conjectures/CatalysisHopfERK/ERK/Quadratic.lean
  - Conjectures/CatalysisHopfERK/ERK/Reduction.lean
  - Conjectures/CatalysisHopfERK/ERK/RootIntervals.lean
  - Conjectures/CatalysisHopfERK/ERK/Sharpness.lean
  - Conjectures/CatalysisHopfERK/ERK/Slope.lean
  - Conjectures/CatalysisHopfERK/ERK/StabilitySign.lean
  - Conjectures/CatalysisHopfERK/ERK/StableCount.lean
  - Conjectures/CatalysisHopfERK/ERK/StableWitnesses.lean
  - Conjectures/CatalysisHopfERK/ERK/Statement.lean
  - Conjectures/CatalysisHopfERK/ERK/Stoichiometry.lean
  - Conjectures/CatalysisHopfERK/ERK/Tangents.lean
  - Conjectures/CatalysisHopfERK/ERK/UpperBound.lean
  - Conjectures/CatalysisHopfERK/ERK/WitnessFull.lean
  - Conjectures/CatalysisHopfERK/ERK/WitnessKonZero.lean
  - Conjectures/CatalysisHopfERK/FeliuKaihnsa/Certificates.lean
  - Conjectures/CatalysisHopfERK/FeliuKaihnsa/Counterexamples.lean
  - Conjectures/CatalysisHopfERK/FeliuKaihnsa/Crossing.lean
  - Conjectures/CatalysisHopfERK/FeliuKaihnsa/Defs.lean
  - Conjectures/CatalysisHopfERK/FeliuKaihnsa/Exclusions.lean
  - Conjectures/CatalysisHopfERK/FeliuKaihnsa/Hurwitz.lean
  - Conjectures/CatalysisHopfERK/FeliuKaihnsa/Lyapunov.lean
  - Conjectures/CatalysisHopfERK/FeliuKaihnsa/Minimality.lean
  - Conjectures/CatalysisHopfERK/FeliuKaihnsa/Net4Hopf.lean
  - Conjectures/CatalysisHopfERK/FeliuKaihnsa/Net4Lyapunov.lean
  - Conjectures/CatalysisHopfERK/FeliuKaihnsa/Net4MinimalRank2.lean
  - Conjectures/CatalysisHopfERK/FeliuKaihnsa/Net5Hopf.lean
  - Conjectures/CatalysisHopfERK/FeliuKaihnsa/Net5Lyapunov.lean
  - Conjectures/CatalysisHopfERK/FeliuKaihnsa/Net5Simultaneous.lean
  - Conjectures/CatalysisHopfERK/FeliuKaihnsa/NetLVReverseBimolecular.lean
  - Conjectures/CatalysisHopfERK/FeliuKaihnsa/PlanarNetworks.lean
  - Conjectures/CatalysisHopfERK/FeliuKaihnsa/Spectral.lean
  - Conjectures/CatalysisHopfERK/FeliuKaihnsa/Statement.lean
  - Conjectures/CatalysisHopfERK/FeliuKaihnsa/TwoSpeciesBoundary.lean
  - Conjectures/CatalysisHopfERK/Main.lean
  - Conjectures/CatalysisHopfERK/scripts/feliu_kaihnsa/Exclusions.lean
  - ChemPaperLib/Kinetics/MassAction.lean
  - ChemPaperLib/Kinetics/Network.lean
  - Conjectures/CatalysisHopfERK/DERIVATION.md
  - Conjectures/CatalysisHopfERK/README.md
  - Conjectures/CatalysisHopfERK/paper/fig_kinase_curve.tex
  - Conjectures/CatalysisHopfERK/paper/fig_network.tex
  - Conjectures/CatalysisHopfERK/paper/main.tex
  - Conjectures/CatalysisHopfERK/paper/tab_eigen_left.tex
  - Conjectures/CatalysisHopfERK/paper/tab_eigen_right.tex
  - Conjectures/CatalysisHopfERK/paper/tab_konzero.tex
  - Conjectures/CatalysisHopfERK/paper/tab_konzero_eigen.tex
  - Conjectures/CatalysisHopfERK/paper/tab_steady.tex
  - Conjectures/CatalysisHopfERK/paper/tab_summary.tex
  - lake-manifest.json
  - lean-toolchain
audited_commit: d3ab711339b6e37f6b96b70b94b4a8cf55a583b0
scope: full_registered_decls
derived_status: current
supersedes: SA-Conjecture-CatalysisHopf-ERK-v1
auditors:
  claude_opus_5_5: verified_with_caveats
  gpt_6_2_astra: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 102
audited_declarations:
  - CatalysisHopfERK.ERK.erkFull_five_posEquilibria
  - CatalysisHopfERK.ERK.erkKonZero_three_posEquilibria
  - CatalysisHopfERK.ERK.erkFull_atMost_five_posEquilibria
  - CatalysisHopfERK.ERK.erkKonZero_atMost_three_posEquilibria
  - CatalysisHopfERK.ERK.erkFull_atMost_three_stable_posEquilibria
  - CatalysisHopfERK.ERK.erkKonZero_atMost_two_stable_posEquilibria
  - CatalysisHopfERK.ERK.erkFull_disproves_conjecture_5_10
  - CatalysisHopfERK.ERK.erkKonZero_attains_three_posEquilibria_two_stable
  - CatalysisHopfERK.FeliuKaihnsa.Statement.massActionJac_apply
  - CatalysisHopfERK.FeliuKaihnsa.Statement.jac_flux
  - CatalysisHopfERK.FeliuKaihnsa.Statement.root_isStoich
  - CatalysisHopfERK.FeliuKaihnsa.Statement.eigen_charpoly
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net5_motif
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net5_channels
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net5_molecularity
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net5_stoich
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net5_positive
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net5_equilibrium
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net5_jacobian
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net5_witness_on_branch
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net5_charpoly
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net5_pair
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net5_third_eigenvalue
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net5_branch_eq
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net5_branch_charpoly
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net5_eigenvalue_data
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net5_crossing
  - CatalysisHopfERK.FeliuKaihnsa.Statement.translated5_real
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net5Deleted_flux
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net5Deleted_charpoly
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net5Deleted_jac
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net5Deleted_no_crossing
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net5Deleted_no_pair
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net5Deleted_distinct
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net4_motif
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net4_channels
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net4_conservation
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net4_positive
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net4_equilibrium
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net4_reduced_jacobian
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net4_witness_rate
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net4_jacobian
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net4_charpoly
  - CatalysisHopfERK.FeliuKaihnsa.Statement.onLeaf_apply
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net4_pair
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net4_zero_not_stoich
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net4_branch
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net4_eigenvalue_data
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net4_crossing
  - CatalysisHopfERK.FeliuKaihnsa.Statement.translated4_real
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net4Deleted_flux
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net4Deleted_jac
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net4Deleted_charpoly
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net4Deleted_distinct
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net4Deleted_no_crossing
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net4Deleted_reduced
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net4Deleted_no_pair
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net4Deleted_reduced_distinct
  - CatalysisHopfERK.FeliuKaihnsa.Statement.netLV_motif
  - CatalysisHopfERK.FeliuKaihnsa.Statement.netLV_channels
  - CatalysisHopfERK.FeliuKaihnsa.Statement.netLV_stoich
  - CatalysisHopfERK.FeliuKaihnsa.Statement.lvUnit_positive
  - CatalysisHopfERK.FeliuKaihnsa.Statement.lvUnit_equilibrium
  - CatalysisHopfERK.FeliuKaihnsa.Statement.lvUnit_pair
  - CatalysisHopfERK.FeliuKaihnsa.Statement.netLV_positive
  - CatalysisHopfERK.FeliuKaihnsa.Statement.netLV_equilibrium
  - CatalysisHopfERK.FeliuKaihnsa.Statement.netLV_charpoly
  - CatalysisHopfERK.FeliuKaihnsa.Statement.netLV_jacobian
  - CatalysisHopfERK.FeliuKaihnsa.Statement.netLVFull_flux
  - CatalysisHopfERK.FeliuKaihnsa.Statement.netLVFull_jac
  - CatalysisHopfERK.FeliuKaihnsa.Statement.netLVFull_no_crossing
  - CatalysisHopfERK.FeliuKaihnsa.Statement.netLVFull_charpoly
  - CatalysisHopfERK.FeliuKaihnsa.Statement.netLVFull_no_pair
  - CatalysisHopfERK.FeliuKaihnsa.Statement.netLVDeleted_flux
  - CatalysisHopfERK.FeliuKaihnsa.Statement.netLVDeleted_jac
  - CatalysisHopfERK.FeliuKaihnsa.Statement.netLVDeleted_charpoly
  - CatalysisHopfERK.FeliuKaihnsa.Statement.netLVDeleted_distinct
  - CatalysisHopfERK.FeliuKaihnsa.Statement.planar_discriminants
  - CatalysisHopfERK.FeliuKaihnsa.Statement.hasFDerivAt_massActionVF
  - CatalysisHopfERK.FeliuKaihnsa.Statement.four_channels_needed
  - CatalysisHopfERK.FeliuKaihnsa.Statement.removal_preserves_stoich
  - CatalysisHopfERK.FeliuKaihnsa.Statement.five_reaction_counterexamples
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net5_crossing_family
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net5_lyapunov
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net5Deleted_hurwitz
  - CatalysisHopfERK.FeliuKaihnsa.Statement.four_reaction_counterexamples
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net4_stoich
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net4_rank
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net4_reduced_charpoly
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net4_crossing_family
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net4_lyapunov
  - CatalysisHopfERK.FeliuKaihnsa.Statement.net4Deleted_trace_zero
  - CatalysisHopfERK.FeliuKaihnsa.Statement.bimolecular_counterexamples
  - CatalysisHopfERK.FeliuKaihnsa.Statement.netLV_bimolecular
  - CatalysisHopfERK.FeliuKaihnsa.Statement.lvUnit_charpoly
  - CatalysisHopfERK.FeliuKaihnsa.Statement.netLVFull_hurwitz
  - CatalysisHopfERK.FeliuKaihnsa.Statement.netLVDeleted_hurwitz
  - CatalysisHopfERK.FeliuKaihnsa.Statement.two_species_full
  - CatalysisHopfERK.FeliuKaihnsa.Statement.two_species_deleted
  - CatalysisHopfERK.FeliuKaihnsa.Statement.planar_charpoly_containment
  - CatalysisHopfERK.FeliuKaihnsa.Statement.two_species_containment
  - CatalysisHopfERK.FeliuKaihnsa.Statement.planar_reduced_containment
```

- **`checks.symbol`**: All 102 registered FQNs (8 ERK theorems in `ERK/Statement.lean` + 94 Feliu–Kaihnsa theorem aliases in `FeliuKaihnsa/Certificates.lean` and `FeliuKaihnsa/Statement.lean` resolving through the local import graph to their public definitions) resolve uniquely with zero `sorry`/`admit`/`axiom`/`native_decide`/`unsafe`. All 55 watched Lean files (including `ChemPaperLib/Kinetics/{MassAction,Network}.lean`), this entry's block in `formalization.yaml`, `lake-manifest.json`, and `lean-toolchain` are byte-identical between `620b4b4b` and `d3ab7113`.
- **`checks.premises`**: Unchanged from `v1`: `ERK/Statement.lean:11–86` fixes the 18-reaction full ERK network and 17-reaction `k_on = 0` subnetwork, quantifying upper bounds over positive rates and positive stoichiometric compatibility classes and certifying Hurwitz stability of designated witness states via kernel-checked rational interval matrices (`decide`, not `native_decide`); the Feliu–Kaihnsa branch establishes separate spectral-crossing and reverse-step-deletion counterexamples.
- **`checks.strength`**: All `v1` documentary, tooling, and kernel-attribution catches are resolved at `d3ab7113` (PR #70 + PR #72) with independent verification: (1) `DERIVATION.md:252` now distinguishes the six positive roots of `P_7` (five corresponding to positive equilibria plus one non-physical positive root in `(3.69, 3.70)`, alongside one negative root, verified by exact-rational sign changes on `ERK/WitnessFull.lean:10–11`) and corrects the stale symbol `WitnessFull.roots` to `FullWitness.roots` (matching namespace `CatalysisHopfERK.ERK.FullWitness` at `ERK/WitnessFull.lean:5`); (2) `paper/main.tex:1117–1146` fixes the build target to `lake build Conjectures.CatalysisHopfERK.Main` (verified present), fixes `bash scripts/verify_axioms.sh --profile standard_only Conjectures.CatalysisHopfERK.ERK.Statement ...`, updates all `Lean 4.34.1` strings to `v4.36.0` (0 hits remaining), and reconciles the 8 ERK vs 94 Feliu–Kaihnsa (`70 + 24` aliases) = 102 total mapping across `PAPERS.md:46`, `README.md`, and `DERIVATION.md`; and (3) `paper/main.tex` narrows the Lean-kernel attribution to the proved count bounds and designated Hurwitz-stable equilibria (three full-network and two `k_on = 0` stable states in `ERK/Statement.lean`), explicitly attributing the one-right-half-plane-eigenvalue count at each saddle to an external outward-rounded interval Routh computation and disclosing that external numerical scripts under `scripts/erk_steady_states` are not bundled in this repository.
- **`boundaries`**: Disclosed scope boundaries carry forward from `v1`: `HasSimpleHopfCrossing` certifies local spectral transversality only (limit-cycle existence requires invoking the classical Hopf bifurcation theorem); `netLV` certifies a purely imaginary eigenvalue pair only; the exact unstable-eigenvalue count at the two ERK saddles and numerical search workflows lie outside the 8 registered ERK Lean theorems.
- **`evidence`**: Primary references: Companion paper `Conjectures/CatalysisHopfERK/paper/main.tex` (Zenodo DOI `10.5281/zenodo.25106429`; `DERIVATION.md`; `README.md`). Diff `620b4b4b..d3ab7113` within the suite touches strictly `DERIVATION.md` and `paper/main.tex` (0 `.lean`, 0 `formalization.yaml` edits). The `standard_only` axiom profile is certified by repository CI on `audited_commit` (`d3ab711339b6e37f6b96b70b94b4a8cf55a583b0`); both blind `v2` reviews were strictly read-only source inspections without rebuilding. Reproducible axiom-audit command(s):

```bash
scripts/verify_axioms.sh --profile standard_only Conjectures.CatalysisHopfERK.ERK.Statement \
  CatalysisHopfERK.ERK.erkFull_five_posEquilibria CatalysisHopfERK.ERK.erkKonZero_three_posEquilibria CatalysisHopfERK.ERK.erkFull_atMost_five_posEquilibria \
  CatalysisHopfERK.ERK.erkKonZero_atMost_three_posEquilibria CatalysisHopfERK.ERK.erkFull_atMost_three_stable_posEquilibria CatalysisHopfERK.ERK.erkKonZero_atMost_two_stable_posEquilibria \
  CatalysisHopfERK.ERK.erkFull_disproves_conjecture_5_10 CatalysisHopfERK.ERK.erkKonZero_attains_three_posEquilibria_two_stable
scripts/verify_axioms.sh --profile standard_only Conjectures.CatalysisHopfERK.FeliuKaihnsa.Certificates \
  CatalysisHopfERK.FeliuKaihnsa.Statement.massActionJac_apply CatalysisHopfERK.FeliuKaihnsa.Statement.jac_flux CatalysisHopfERK.FeliuKaihnsa.Statement.root_isStoich \
  CatalysisHopfERK.FeliuKaihnsa.Statement.eigen_charpoly CatalysisHopfERK.FeliuKaihnsa.Statement.net5_motif CatalysisHopfERK.FeliuKaihnsa.Statement.net5_channels \
  CatalysisHopfERK.FeliuKaihnsa.Statement.net5_molecularity CatalysisHopfERK.FeliuKaihnsa.Statement.net5_stoich CatalysisHopfERK.FeliuKaihnsa.Statement.net5_positive \
  CatalysisHopfERK.FeliuKaihnsa.Statement.net5_equilibrium CatalysisHopfERK.FeliuKaihnsa.Statement.net5_jacobian CatalysisHopfERK.FeliuKaihnsa.Statement.net5_witness_on_branch \
  CatalysisHopfERK.FeliuKaihnsa.Statement.net5_charpoly CatalysisHopfERK.FeliuKaihnsa.Statement.net5_pair CatalysisHopfERK.FeliuKaihnsa.Statement.net5_third_eigenvalue \
  CatalysisHopfERK.FeliuKaihnsa.Statement.net5_branch_eq CatalysisHopfERK.FeliuKaihnsa.Statement.net5_branch_charpoly CatalysisHopfERK.FeliuKaihnsa.Statement.net5_eigenvalue_data \
  CatalysisHopfERK.FeliuKaihnsa.Statement.net5_crossing CatalysisHopfERK.FeliuKaihnsa.Statement.translated5_real CatalysisHopfERK.FeliuKaihnsa.Statement.net5Deleted_flux \
  CatalysisHopfERK.FeliuKaihnsa.Statement.net5Deleted_charpoly CatalysisHopfERK.FeliuKaihnsa.Statement.net5Deleted_jac CatalysisHopfERK.FeliuKaihnsa.Statement.net5Deleted_no_crossing \
  CatalysisHopfERK.FeliuKaihnsa.Statement.net5Deleted_no_pair CatalysisHopfERK.FeliuKaihnsa.Statement.net5Deleted_distinct CatalysisHopfERK.FeliuKaihnsa.Statement.net4_motif \
  CatalysisHopfERK.FeliuKaihnsa.Statement.net4_channels CatalysisHopfERK.FeliuKaihnsa.Statement.net4_conservation CatalysisHopfERK.FeliuKaihnsa.Statement.net4_positive \
  CatalysisHopfERK.FeliuKaihnsa.Statement.net4_equilibrium CatalysisHopfERK.FeliuKaihnsa.Statement.net4_reduced_jacobian CatalysisHopfERK.FeliuKaihnsa.Statement.net4_witness_rate \
  CatalysisHopfERK.FeliuKaihnsa.Statement.net4_jacobian CatalysisHopfERK.FeliuKaihnsa.Statement.net4_charpoly CatalysisHopfERK.FeliuKaihnsa.Statement.onLeaf_apply \
  CatalysisHopfERK.FeliuKaihnsa.Statement.net4_pair CatalysisHopfERK.FeliuKaihnsa.Statement.net4_zero_not_stoich CatalysisHopfERK.FeliuKaihnsa.Statement.net4_branch \
  CatalysisHopfERK.FeliuKaihnsa.Statement.net4_eigenvalue_data CatalysisHopfERK.FeliuKaihnsa.Statement.net4_crossing CatalysisHopfERK.FeliuKaihnsa.Statement.translated4_real \
  CatalysisHopfERK.FeliuKaihnsa.Statement.net4Deleted_flux CatalysisHopfERK.FeliuKaihnsa.Statement.net4Deleted_jac CatalysisHopfERK.FeliuKaihnsa.Statement.net4Deleted_charpoly \
  CatalysisHopfERK.FeliuKaihnsa.Statement.net4Deleted_distinct CatalysisHopfERK.FeliuKaihnsa.Statement.net4Deleted_no_crossing CatalysisHopfERK.FeliuKaihnsa.Statement.net4Deleted_reduced \
  CatalysisHopfERK.FeliuKaihnsa.Statement.net4Deleted_no_pair CatalysisHopfERK.FeliuKaihnsa.Statement.net4Deleted_reduced_distinct CatalysisHopfERK.FeliuKaihnsa.Statement.netLV_motif \
  CatalysisHopfERK.FeliuKaihnsa.Statement.netLV_channels CatalysisHopfERK.FeliuKaihnsa.Statement.netLV_stoich CatalysisHopfERK.FeliuKaihnsa.Statement.lvUnit_positive \
  CatalysisHopfERK.FeliuKaihnsa.Statement.lvUnit_equilibrium CatalysisHopfERK.FeliuKaihnsa.Statement.lvUnit_pair CatalysisHopfERK.FeliuKaihnsa.Statement.netLV_positive \
  CatalysisHopfERK.FeliuKaihnsa.Statement.netLV_equilibrium CatalysisHopfERK.FeliuKaihnsa.Statement.netLV_charpoly CatalysisHopfERK.FeliuKaihnsa.Statement.netLV_jacobian \
  CatalysisHopfERK.FeliuKaihnsa.Statement.netLVFull_flux CatalysisHopfERK.FeliuKaihnsa.Statement.netLVFull_jac CatalysisHopfERK.FeliuKaihnsa.Statement.netLVFull_no_crossing \
  CatalysisHopfERK.FeliuKaihnsa.Statement.netLVFull_charpoly CatalysisHopfERK.FeliuKaihnsa.Statement.netLVFull_no_pair CatalysisHopfERK.FeliuKaihnsa.Statement.netLVDeleted_flux \
  CatalysisHopfERK.FeliuKaihnsa.Statement.netLVDeleted_jac CatalysisHopfERK.FeliuKaihnsa.Statement.netLVDeleted_charpoly CatalysisHopfERK.FeliuKaihnsa.Statement.netLVDeleted_distinct \
  CatalysisHopfERK.FeliuKaihnsa.Statement.planar_discriminants
scripts/verify_axioms.sh --profile standard_only Conjectures.CatalysisHopfERK.FeliuKaihnsa.Statement \
  CatalysisHopfERK.FeliuKaihnsa.Statement.hasFDerivAt_massActionVF CatalysisHopfERK.FeliuKaihnsa.Statement.four_channels_needed CatalysisHopfERK.FeliuKaihnsa.Statement.removal_preserves_stoich \
  CatalysisHopfERK.FeliuKaihnsa.Statement.five_reaction_counterexamples CatalysisHopfERK.FeliuKaihnsa.Statement.net5_crossing_family CatalysisHopfERK.FeliuKaihnsa.Statement.net5_lyapunov \
  CatalysisHopfERK.FeliuKaihnsa.Statement.net5Deleted_hurwitz CatalysisHopfERK.FeliuKaihnsa.Statement.four_reaction_counterexamples CatalysisHopfERK.FeliuKaihnsa.Statement.net4_stoich \
  CatalysisHopfERK.FeliuKaihnsa.Statement.net4_rank CatalysisHopfERK.FeliuKaihnsa.Statement.net4_reduced_charpoly CatalysisHopfERK.FeliuKaihnsa.Statement.net4_crossing_family \
  CatalysisHopfERK.FeliuKaihnsa.Statement.net4_lyapunov CatalysisHopfERK.FeliuKaihnsa.Statement.net4Deleted_trace_zero CatalysisHopfERK.FeliuKaihnsa.Statement.bimolecular_counterexamples \
  CatalysisHopfERK.FeliuKaihnsa.Statement.netLV_bimolecular CatalysisHopfERK.FeliuKaihnsa.Statement.lvUnit_charpoly CatalysisHopfERK.FeliuKaihnsa.Statement.netLVFull_hurwitz \
  CatalysisHopfERK.FeliuKaihnsa.Statement.netLVDeleted_hurwitz CatalysisHopfERK.FeliuKaihnsa.Statement.two_species_full CatalysisHopfERK.FeliuKaihnsa.Statement.two_species_deleted \
  CatalysisHopfERK.FeliuKaihnsa.Statement.planar_charpoly_containment CatalysisHopfERK.FeliuKaihnsa.Statement.two_species_containment CatalysisHopfERK.FeliuKaihnsa.Statement.planar_reduced_containment
```

### SA-Conjecture-FancherHorowitz-TUR-v2

```yaml
record_id: SA-Conjecture-FancherHorowitz-TUR-v2
audit_kind: catalog_entry
entry_id: Conjecture-FancherHorowitz-TUR
module: Conjectures/FancherHorowitz
watched_files:
  - Conjectures/FancherHorowitz/AdjointDualityC.lean
  - Conjectures/FancherHorowitz/BidirectedCycles.lean
  - Conjectures/FancherHorowitz/BinaryCutConjectureC.lean
  - Conjectures/FancherHorowitz/BipartiteCutC.lean
  - Conjectures/FancherHorowitz/CactusClosure.lean
  - Conjectures/FancherHorowitz/Defs.lean
  - Conjectures/FancherHorowitz/DetailedBalance.lean
  - Conjectures/FancherHorowitz/GeneralTheorems.lean
  - Conjectures/FancherHorowitz/GeneralizedTheta.lean
  - Conjectures/FancherHorowitz/Main.lean
  - Conjectures/FancherHorowitz/MultigraphLifting.lean
  - Conjectures/FancherHorowitz/N3Complete.lean
  - Conjectures/FancherHorowitz/N4Complete.lean
  - Conjectures/FancherHorowitz/OneSidedBinaryCutC.lean
  - Conjectures/FancherHorowitz/Q3Erratum.lean
  - Conjectures/FancherHorowitz/Q3ErratumLimit.lean
  - Conjectures/FancherHorowitz/RefutationAB.lean
  - Conjectures/FancherHorowitz/RefutationAB_N5.lean
  - Conjectures/FancherHorowitz/RefutationCompleteGraphs.lean
  - Conjectures/FancherHorowitz/SingleBranching.lean
  - Conjectures/FancherHorowitz/StrictSeparationN5.lean
  - Conjectures/FancherHorowitz/SubgraphClosure.lean
  - Conjectures/FancherHorowitz/ThetaK23Complete.lean
  - Conjectures/FancherHorowitz/TreewidthTwoComplete.lean
  - Conjectures/FancherHorowitz/DERIVATION.md
  - Conjectures/FancherHorowitz/README.md
  - Conjectures/FancherHorowitz/paper/figures/fig_binary_cut_k22.tex
  - Conjectures/FancherHorowitz/paper/figures/fig_gn5_counterexample.tex
  - Conjectures/FancherHorowitz/paper/figures/fig_hierarchy.tex
  - Conjectures/FancherHorowitz/paper/figures/fig_q3_erratum.tex
  - Conjectures/FancherHorowitz/paper/figures/fig_tw2_induction.tex
  - Conjectures/FancherHorowitz/paper/main.tex
  - lake-manifest.json
  - lean-toolchain
audited_commit: d3ab711339b6e37f6b96b70b94b4a8cf55a583b0
scope: full_registered_decls
derived_status: current
supersedes: SA-Conjecture-FancherHorowitz-TUR-v1
auditors:
  claude_opus_5_5: verified_with_caveats
  gpt_6_2_astra: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 63
audited_declarations:
  - FancherHorowitz.adjObs_surjective_zeroSum
  - FancherHorowitz.balLaplacian_strictly_accretive
  - FancherHorowitz.conjectureC_iff_forall_adjObs_bound
  - FancherHorowitz.conjectureC_iff_forall_eq8
  - FancherHorowitz.globalW_potential_implies_adjObs_bound
  - FancherHorowitz.oneSidedBinaryCut_eq8_all_N
  - FancherHorowitz.conjectureA_bidirCycle
  - FancherHorowitz.isUniquelyConstructable_bidirCycle_iff
  - FancherHorowitz.adjoint_edge_identity_all_N
  - FancherHorowitz.adjoint_trilinear_identity_all_N
  - FancherHorowitz.binaryCut_conjectureC_all_N
  - FancherHorowitz.kirchhoff_stationary_all_N
  - FancherHorowitz.bidirected_allCuts_N_le_five
  - FancherHorowitz.bidirected_twoComponent_binaryCut_all_N
  - FancherHorowitz.bipartite_minSideTwo_conjectureC_all_N
  - FancherHorowitz.bipartite_minSideTwo_eq8_all_N
  - FancherHorowitz.bipartite_voronoiSC_conjectureC_all_N
  - FancherHorowitz.multi_bipartite_minSideTwo_conjectureC_all_N
  - FancherHorowitz.conjectureADom_bidirCycle
  - FancherHorowitz.conjectureADom_wedge
  - FancherHorowitz.conjectures_cactus_spanning_subgraph
  - FancherHorowitz.conjectureADom_detailedBalance
  - FancherHorowitz.conjectureA_iff_conjectureB
  - FancherHorowitz.conjectureADom_generalizedTheta
  - FancherHorowitz.conjectures_K2k
  - FancherHorowitz.multiConjectures_K2k_all_multigraphs
  - FancherHorowitz.multiConjectureA_iff_multiConjectureB
  - FancherHorowitz.multiConjectures_at_most_four_states
  - FancherHorowitz.multiConjectures_bidirCycle_all_multigraphs
  - FancherHorowitz.conjectureADom_K4
  - FancherHorowitz.conjectures_four_state_of_strongly_connected
  - FancherHorowitz.sharp_dimension_threshold_AB
  - FancherHorowitz.multi_adjoint_trilinear_gap_all_N
  - FancherHorowitz.multi_oneSidedBinaryCut_conjectureC_all_N
  - FancherHorowitz.not_gcs_K22_all_families
  - FancherHorowitz.oneSidedBinaryCut_conjectureC_all_N
  - FancherHorowitz.singletonCut_conjectureC_all_N
  - FancherHorowitz.q3_erratum_refutation
  - FancherHorowitz.q3_finite_rate_refutes_three_quarters
  - FancherHorowitz.q3_finite_rate_sensitivity_approx_quarter
  - FancherHorowitz.L_n5_separation_gap
  - FancherHorowitz.not_conjectureA_G_n5
  - FancherHorowitz.not_conjectureB_G_n5
  - FancherHorowitz.not_conjectureB_completeGraph_all_ge_five
  - FancherHorowitz.conjectureADom_singleBranching
  - FancherHorowitz.multiConjectures_bicyclic
  - FancherHorowitz.multiConjectures_singleBranching_all_multigraphs
  - FancherHorowitz.pl_first_hit_prob
  - FancherHorowitz.conjectureC_G_n5
  - FancherHorowitz.conjectureC_prime_G_n5
  - FancherHorowitz.strict_separation_AB_vs_C
  - FancherHorowitz.conjectureA_of_spanning_supergraph
  - FancherHorowitz.conjectureADom_K23
  - FancherHorowitz.conjectureADom_Theta123
  - FancherHorowitz.G_n5_hasK4Minor
  - FancherHorowitz.P_mat_balFlux
  - FancherHorowitz.balancedFlux_conjectureADom_noK4Minor
  - FancherHorowitz.conjectureADom_noK4Minor
  - FancherHorowitz.multiConjectures_noK4Minor
  - FancherHorowitz.noK4Minor_exists_deg_le_two
  - FancherHorowitz.noK4Minor_of_contract
  - FancherHorowitz.noK4Minor_of_subgraph
  - FancherHorowitz.sharp_minor_threshold_AB
```

- **`checks.symbol`**: All 63 registered FQNs across the 24 `Conjectures/FancherHorowitz/*.lean` modules (224 public theorems + 775 private theorems in total across 20,052 lines, of which 63 core headline declarations are registered) resolve uniquely with zero `sorry`/`admit`/`axiom`/`native_decide`/`unsafe`. All 24 Lean files, this entry's block in `formalization.yaml`, `lake-manifest.json`, and `lean-toolchain` are byte-identical between `620b4b4b` and `d3ab7113`.
- **`checks.premises`**: Unchanged from `v1`: finite spanning-tree sums over loopless directed (multi)graphs; `q3_finite_rate_sensitivity_approx_quarter` (`Q3ErratumLimit.lean:309–313`) takes arbitrary positive tolerances `δ, ε₀` and exhibits strictly positive finite rates on `Q_3` within `δ` of `1/4` (alongside `q3_finite_rate_refutes_three_quarters` at line 345 strictly refuting the `3/4` lower bound at positive finite rates).
- **`checks.strength`**: All `v1` documentary, external-computation, and inventory catches are resolved at `d3ab7113` (PR #70 + PR #72) with independent verification: (1) `DERIVATION.md:17, 282`, `README.md:55–56`, and `paper/main.tex:143, 666` now distinguish exact limit covariance from arbitrary finite-rate approximation (`|obsResponse - 1/4| < δ`), citing `q3_finite_rate_sensitivity_approx_quarter` alongside `q3_finite_rate_refutes_three_quarters`; (2) the abstract and body of `paper/main.tex` stratify the `N ≤ 5` SI Theorem 1 census and the `384²` endpoint enumeration explicitly as external exact-arithmetic computations (not checked in the Lean 4 kernel), separating them from the Lean-proved refutation of `3/4`; (3) `paper/main.tex:728, 737` reconciles the `224` public Lean theorems across 24 files with the `63` registered headline declarations in `formalization.yaml`, renames stale `FancherHorowitz.lean` to `Main.lean` (verified present), and updates `Lean v4.34.1`/`Mathlib v4.34.1` to `v4.36.0`; and (4) `paper/main.tex` aligns all suite line counts to the measured `20,052` lines across 24 files (`N4Complete` 1,099, `BidirectedCycles` 1,428, `ThetaK23Complete` 1,414, `BipartiteCutC` 1,855, `Q3ErratumLimit` 356) and updates Code Availability to separate the distributed Lean suite from the external, non-distributed `verify_fraction.py` / `tensor_census.py` replay scripts.
- **`boundaries`**: Disclosed scope boundaries carry forward from `v1`: Lean formalizes the finite spanning-tree response ratio (identifying it with `∂_λ ln π_r` is an unformalized modeling bridge); the `N ≤ 5` SI Theorem 1 census and the `384²` lower-bound enumeration are external exact-arithmetic results requiring external scripts for independent replay; general fixed-`(W, d)` Conjecture C for `N ≥ 5` and SI Theorem 1 for `N ≥ 6` remain open.
- **`evidence`**: Primary references: Companion paper `Conjectures/FancherHorowitz/paper/main.tex` (Zenodo DOI `10.5281/zenodo.25106436`; `DERIVATION.md`; `README.md`). Diff `620b4b4b..d3ab7113` within the suite touches strictly `DERIVATION.md`, `README.md`, and `paper/main.tex` (0 `.lean`, 0 `formalization.yaml` edits). The `standard_only` axiom profile is certified by repository CI on `audited_commit` (`d3ab711339b6e37f6b96b70b94b4a8cf55a583b0`); both blind `v2` reviews were strictly read-only source inspections without rebuilding. Reproducible axiom-audit command(s):

```bash
scripts/verify_axioms.sh --profile standard_only Conjectures.FancherHorowitz.AdjointDualityC \
  FancherHorowitz.adjObs_surjective_zeroSum FancherHorowitz.balLaplacian_strictly_accretive FancherHorowitz.conjectureC_iff_forall_adjObs_bound \
  FancherHorowitz.conjectureC_iff_forall_eq8 FancherHorowitz.globalW_potential_implies_adjObs_bound FancherHorowitz.oneSidedBinaryCut_eq8_all_N
scripts/verify_axioms.sh --profile standard_only Conjectures.FancherHorowitz.BidirectedCycles FancherHorowitz.conjectureA_bidirCycle FancherHorowitz.isUniquelyConstructable_bidirCycle_iff
scripts/verify_axioms.sh --profile standard_only Conjectures.FancherHorowitz.BinaryCutConjectureC FancherHorowitz.adjoint_edge_identity_all_N FancherHorowitz.adjoint_trilinear_identity_all_N FancherHorowitz.binaryCut_conjectureC_all_N FancherHorowitz.kirchhoff_stationary_all_N
scripts/verify_axioms.sh --profile standard_only Conjectures.FancherHorowitz.BipartiteCutC \
  FancherHorowitz.bidirected_allCuts_N_le_five FancherHorowitz.bidirected_twoComponent_binaryCut_all_N FancherHorowitz.bipartite_minSideTwo_conjectureC_all_N \
  FancherHorowitz.bipartite_minSideTwo_eq8_all_N FancherHorowitz.bipartite_voronoiSC_conjectureC_all_N FancherHorowitz.multi_bipartite_minSideTwo_conjectureC_all_N
scripts/verify_axioms.sh --profile standard_only Conjectures.FancherHorowitz.CactusClosure FancherHorowitz.conjectureADom_bidirCycle FancherHorowitz.conjectureADom_wedge FancherHorowitz.conjectures_cactus_spanning_subgraph
scripts/verify_axioms.sh --profile standard_only Conjectures.FancherHorowitz.DetailedBalance FancherHorowitz.conjectureADom_detailedBalance
scripts/verify_axioms.sh --profile standard_only Conjectures.FancherHorowitz.GeneralTheorems FancherHorowitz.conjectureA_iff_conjectureB
scripts/verify_axioms.sh --profile standard_only Conjectures.FancherHorowitz.GeneralizedTheta FancherHorowitz.conjectureADom_generalizedTheta FancherHorowitz.conjectures_K2k FancherHorowitz.multiConjectures_K2k_all_multigraphs
scripts/verify_axioms.sh --profile standard_only Conjectures.FancherHorowitz.MultigraphLifting FancherHorowitz.multiConjectureA_iff_multiConjectureB FancherHorowitz.multiConjectures_at_most_four_states FancherHorowitz.multiConjectures_bidirCycle_all_multigraphs
scripts/verify_axioms.sh --profile standard_only Conjectures.FancherHorowitz.N4Complete FancherHorowitz.conjectureADom_K4 FancherHorowitz.conjectures_four_state_of_strongly_connected FancherHorowitz.sharp_dimension_threshold_AB
scripts/verify_axioms.sh --profile standard_only Conjectures.FancherHorowitz.OneSidedBinaryCutC \
  FancherHorowitz.multi_adjoint_trilinear_gap_all_N FancherHorowitz.multi_oneSidedBinaryCut_conjectureC_all_N FancherHorowitz.not_gcs_K22_all_families \
  FancherHorowitz.oneSidedBinaryCut_conjectureC_all_N FancherHorowitz.singletonCut_conjectureC_all_N
scripts/verify_axioms.sh --profile standard_only Conjectures.FancherHorowitz.Q3Erratum FancherHorowitz.q3_erratum_refutation
scripts/verify_axioms.sh --profile standard_only Conjectures.FancherHorowitz.Q3ErratumLimit FancherHorowitz.q3_finite_rate_refutes_three_quarters FancherHorowitz.q3_finite_rate_sensitivity_approx_quarter
scripts/verify_axioms.sh --profile standard_only Conjectures.FancherHorowitz.RefutationAB_N5 FancherHorowitz.L_n5_separation_gap FancherHorowitz.not_conjectureA_G_n5 FancherHorowitz.not_conjectureB_G_n5
scripts/verify_axioms.sh --profile standard_only Conjectures.FancherHorowitz.RefutationCompleteGraphs FancherHorowitz.not_conjectureB_completeGraph_all_ge_five
scripts/verify_axioms.sh --profile standard_only Conjectures.FancherHorowitz.SingleBranching FancherHorowitz.conjectureADom_singleBranching FancherHorowitz.multiConjectures_bicyclic FancherHorowitz.multiConjectures_singleBranching_all_multigraphs FancherHorowitz.pl_first_hit_prob
scripts/verify_axioms.sh --profile standard_only Conjectures.FancherHorowitz.StrictSeparationN5 FancherHorowitz.conjectureC_G_n5 FancherHorowitz.conjectureC_prime_G_n5 FancherHorowitz.strict_separation_AB_vs_C
scripts/verify_axioms.sh --profile standard_only Conjectures.FancherHorowitz.SubgraphClosure FancherHorowitz.conjectureA_of_spanning_supergraph
scripts/verify_axioms.sh --profile standard_only Conjectures.FancherHorowitz.ThetaK23Complete FancherHorowitz.conjectureADom_K23 FancherHorowitz.conjectureADom_Theta123
scripts/verify_axioms.sh --profile standard_only Conjectures.FancherHorowitz.TreewidthTwoComplete \
  FancherHorowitz.G_n5_hasK4Minor FancherHorowitz.P_mat_balFlux FancherHorowitz.balancedFlux_conjectureADom_noK4Minor \
  FancherHorowitz.conjectureADom_noK4Minor FancherHorowitz.multiConjectures_noK4Minor FancherHorowitz.noK4Minor_exists_deg_le_two \
  FancherHorowitz.noK4Minor_of_contract FancherHorowitz.noK4Minor_of_subgraph FancherHorowitz.sharp_minor_threshold_AB
```

### SA-Conjecture-Mohar-MedianEigenvalues-v2

```yaml
record_id: SA-Conjecture-Mohar-MedianEigenvalues-v2
audit_kind: catalog_entry
entry_id: Conjecture-Mohar-MedianEigenvalues
module: Conjectures/Mohar
watched_files:
  - Conjectures/Mohar/D4/CertificateBounds.lean
  - Conjectures/Mohar/D4/GraphMoments.lean
  - Conjectures/Mohar/D4/Integrality.lean
  - Conjectures/Mohar/D4/IntervalBounds.lean
  - Conjectures/Mohar/D4/Main.lean
  - Conjectures/Mohar/D4/Polynomials.lean
  - Conjectures/Mohar/Extensions/Conjecture62Extensions.lean
  - Conjectures/Mohar/Extensions/Conjecture62Girth.lean
  - Conjectures/Mohar/Extensions/Conjecture64Connected.lean
  - Conjectures/Mohar/Extensions/Conjecture64Disproof.lean
  - Conjectures/Mohar/Extensions/NonProjectivePlaneGaps.lean
  - Conjectures/Mohar/General/GraphMoments.lean
  - Conjectures/Mohar/General/Integrality.lean
  - Conjectures/Mohar/General/LargeD.lean
  - Conjectures/Mohar/General/MoharAllD.lean
  - Conjectures/Mohar/General/MoharTheorem.lean
  - Conjectures/Mohar/General/Pilot6.lean
  - Conjectures/Mohar/General/Pilot7.lean
  - Conjectures/Mohar/General/ReflectiveArithmetic.lean
  - Conjectures/Mohar/General/ReflectiveChecker.lean
  - Conjectures/Mohar/General/ReflectivePolynomials.lean
  - Conjectures/Mohar/General/SmallDegrees/D11.lean
  - Conjectures/Mohar/General/SmallDegrees/D12.lean
  - Conjectures/Mohar/General/SmallDegrees/D13.lean
  - Conjectures/Mohar/General/SmallDegrees/D14.lean
  - Conjectures/Mohar/General/SmallDegrees/D15.lean
  - Conjectures/Mohar/General/SmallDegrees/D16.lean
  - Conjectures/Mohar/General/SmallDegrees/D18.lean
  - Conjectures/Mohar/General/SmallDegrees/D19.lean
  - Conjectures/Mohar/General/SmallDegrees/D20.lean
  - Conjectures/Mohar/General/SmallDegrees/D21.lean
  - Conjectures/Mohar/General/SmallDegrees/D22.lean
  - Conjectures/Mohar/General/SmallDegrees/D23.lean
  - Conjectures/Mohar/General/SmallDegrees/D24.lean
  - Conjectures/Mohar/General/SmallDegrees/D25.lean
  - Conjectures/Mohar/General/SmallDegrees/D27.lean
  - Conjectures/Mohar/General/SmallDegrees/D28.lean
  - Conjectures/Mohar/General/SmallDegrees/D29.lean
  - Conjectures/Mohar/General/SmallDegrees/D3.lean
  - Conjectures/Mohar/General/SmallDegrees/D30.lean
  - Conjectures/Mohar/General/SmallDegrees/D31.lean
  - Conjectures/Mohar/General/SmallDegrees/D32.lean
  - Conjectures/Mohar/General/SmallDegrees/D33.lean
  - Conjectures/Mohar/General/SmallDegrees/D34.lean
  - Conjectures/Mohar/General/SmallDegrees/D35.lean
  - Conjectures/Mohar/General/SmallDegrees/D36.lean
  - Conjectures/Mohar/General/SmallDegrees/D38.lean
  - Conjectures/Mohar/General/SmallDegrees/D39.lean
  - Conjectures/Mohar/General/SmallDegrees/D8.lean
  - Conjectures/Mohar/General/SmallDegrees/D9.lean
  - Conjectures/Mohar/General/SmallDegreesAll.lean
  - Conjectures/Mohar/General/UpperAndSquare.lean
  - Conjectures/Mohar/DERIVATION.md
  - Conjectures/Mohar/README.md
  - Conjectures/Mohar/README.zh-CN.md
  - Conjectures/Mohar/paper/main.tex
  - lake-manifest.json
  - lean-toolchain
audited_commit: d3ab711339b6e37f6b96b70b94b4a8cf55a583b0
scope: full_registered_decls
derived_status: current
supersedes: SA-Conjecture-Mohar-MedianEigenvalues-v1
auditors:
  claude_opus_5_5: verified_with_caveats
  gpt_6_2_astra: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 64
audited_declarations:
  - MoharD4.mohar_d4_neg_tail_lt_general
  - MoharD4.mohar_d4_neg_tail_lt
  - MoharD4.mohar_d4_lower_median_ge_neg_sqrt_three_general
  - MoharD4.mohar_d4_lower_median_ge_neg_sqrt_three
  - MoharGeneral.mohar_neg_tail_lt
  - MoharGeneral.mohar_lower_bound
  - MoharGeneral.mohar_median_bounds
  - MoharGeneral.mohar_median_abs_bounds
  - MoharGeneral.mohar_median_abs_bounds_fin
  - MoharGeneral.mohar_median_abs_bounds_ge_two
  - MoharGeneral.mohar_median_abs_bounds_ge_two_fin
  - MoharExtensions.petersenRook_degree_sum
  - MoharExtensions.petersenRook_average_degree
  - MoharExtensions.petersenRook_average_degree_range
  - MoharExtensions.petersenRookVector_eigen
  - MoharExtensions.petersenRookVector_independent
  - MoharExtensions.petersenRook_card_eigenvalues_le_neg_two
  - MoharExtensions.petersenRook_lower_median_le_neg_two
  - MoharExtensions.conjecture64_disproved
  - MoharExtensions.not_conjecture64
  - MoharExtensions.connectedWitness_connected
  - MoharExtensions.connectedWitness_degree_sum
  - MoharExtensions.connectedWitness_average_degree
  - MoharExtensions.connectedWitness_card_eigenvalues_le_neg_two
  - MoharExtensions.connectedWitness_lower_median_le_neg_two
  - MoharExtensions.connectedWitness_lower_median_eq_neg_two
  - MoharExtensions.conjecture64_connected_disproved
  - MoharExtensions.not_conjecture64_connected
  - MoharExtensions.mohar_d4_median_abs_le_five_fourths_of_traces
  - MoharExtensions.girth7_adjacency_moments
  - MoharExtensions.mohar_d4_girth7_median_abs_le_five_fourths
  - MoharExtensions.mohar_d4_girth7_median_abs_le_sqrt_two
  - MoharExtensions.mohar_d4_tf_sparse_cycles_le_seven_fifths
  - MoharExtensions.card_eigenvalue_tail_add_finrank_le
  - MoharExtensions.card_eigenvalue_tail_le_compl
  - MoharExtensions.median_abs_le_of_principal_form
  - MoharExtensions.lower_median_of_principal_form
  - MoharExtensions.lower_median_ge_neg_one_of_induced_cliques
  - MoharExtensions.median_abs_le_of_weighted_adjacency
  - MoharExtensions.median_abs_le_sqrt_two_of_induced_paths
  - MoharExtensions.block_tail_le_of_one_vector
  - MoharExtensions.median_abs_le_of_independent_part_vector
  - MoharExtensions.median_abs_le_sqrt_two_of_cross_neighbor_difference
  - MoharExtensions.cubic_adjacency_tail_counts
  - MoharExtensions.edgeIncidence_mul_transpose
  - MoharExtensions.edgeIncidence_transpose_mul
  - MoharExtensions.lineGraph_median_abs_le_seven_fifths
  - MoharExtensions.squareFree_regular_fourth_diag
  - MoharExtensions.cubic_squareFree_fourth_trace
  - MoharExtensions.lineGraph_squareFree_cubic_median_abs_le_seven_fifths
  - MoharExtensions.projectivePlanePolynomial_diagonal_zero
  - MoharExtensions.projectivePlanePolynomial_indefinite
  - MoharExtensions.degreeEight_moment_matching_tail_obstruction
  - MoharExtensions.no_degreeEight_tail_majorant
  - MoharGeneral.bruck_ryser_order_six
  - MoharGeneral.not_hasProjectivePlane_six
  - MoharGeneral.projectivePlane_spectral_defect
  - MoharGeneral.mohar_non_pp_upper_gap
  - MoharGeneral.mohar_non_pp_triangle_free_lower_gap
  - MoharGeneral.mohar_d4_connected_nonbipartite_upper_gap
  - MoharGeneral.mohar_d7_upper_gap
  - MoharGeneral.mohar_d7_triangle_free_lower_gap
  - MoharGeneral.mohar_d11_upper_gap
  - MoharGeneral.mohar_d11_triangle_free_lower_gap
```

- **`checks.symbol`**: All 64 registered FQNs across the 8 registered modules (by directory: `General` 7, `Extensions` 53, `D4` 4; by FQN namespace: `MoharGeneral` 17 because `Extensions/NonProjectivePlaneGaps.lean` opens `namespace MoharGeneral` for its 10 declarations, `MoharExtensions` 43, `MoharD4` 4) resolve uniquely to public theorems with zero `sorry`/`admit`/`axiom`/`native_decide`/`unsafe` (reflective finite-degree certificates use kernel-checked `decide +kernel`). All 52 watched Lean files, this entry's block in `formalization.yaml`, `lake-manifest.json`, and `lean-toolchain` are byte-identical between `620b4b4b` and `d3ab7113`.
- **`checks.premises`**: Unchanged from `v1`: finite nonempty simple undirected graphs with decidable adjacency and pointwise `degree v ≤ d`; disconnected Conjecture 6.4 disproof (`Extensions/Conjecture64Disproof.lean:147, 181`) proves `≤ -2`, whereas the connected witness (`Extensions/Conjecture64Connected.lean:268, 276`) proves `= -2`; the degree-`≤ 8` no-go consumes the stored normalized rational trace tuple `degreeEightMoment` (`Extensions/Conjecture62Extensions.lean:941–942`).
- **`checks.strength`**: All `v1` attribution, tooling, and tail-mass scope catches are resolved at `d3ab7113` (PR #70 + PR #72) with independent source verification: (1) `paper/main.tex:118` and `DERIVATION.md` now separate the Lean-proved inequality `λ_ℓ(G_0) ≤ -2` (`petersenRook_lower_median_le_neg_two`, which suffices for the disproof) from the analytic equality `λ_ℓ(G_0) = -2`; (2) `paper/main.tex:168, 781–795` explicitly marks the 78-vertex girth-6 4-regular graph-to-traces calculation as external and recorded as the stored tuple `degreeEightMoment` in `Conjecture62Extensions.lean`, while narrowing the Lean-verified claim to strict tail masses exceeding `1/2` (matching `degreeEight_moment_matching_tail_obstruction` at line 986 via `decide +kernel`) and attributing the sharper `≈ 50.96%` / `≈ 51.01%` percentages (`W_+ ≈ 0.509637`, `W_- ≈ 0.510084`, independently checked by exact-rational summation) to external rational evaluation of the witness weights; and (3) `paper/main.tex:64, 823` reconciles the `7 / 53 / 4` directory split with the `17 / 43 / 4` namespace split (`NonProjectivePlaneGaps.lean:12` confirmed in `MoharGeneral`) and replaces absent `verify_mohar.sh`/`verify_extensions.sh` with `lake build Conjectures`, `bash scripts/verify_axioms.sh --profile standard_only ...`, and `python3 -B scripts/check_repo.py`. The lone historical provenance mention of `v4.34.1` (`main.tex:808`) explicitly notes porting to current `v4.36.0` with zero statement changes.
- **`boundaries`**: Disclosed scope boundaries carry forward from `v1`: the degree-`≤ 8` no-go applies to polynomial majorants on the specified moment tuple and does not settle general Conjecture 6.2 (`√2`); positive Conjecture 6.4 regimes, sixth-moment weighted defect, and the `n ≤ 12` census lie outside the 64 registered Lean declarations.
- **`evidence`**: Primary references: Companion paper `Conjectures/Mohar/paper/main.tex` (Zenodo DOI `10.5281/zenodo.25106438`; `DERIVATION.md`; `README.md`). Diff `620b4b4b..d3ab7113` within the suite touches strictly `DERIVATION.md` and `paper/main.tex` (0 `.lean`, 0 `formalization.yaml` edits). The `standard_only` axiom profile is certified by repository CI on `audited_commit` (`d3ab711339b6e37f6b96b70b94b4a8cf55a583b0`); both blind `v2` reviews were strictly read-only source inspections without rebuilding. Reproducible axiom-audit command(s):

```bash
scripts/verify_axioms.sh --profile standard_only Conjectures.Mohar.D4.Main MoharD4.mohar_d4_neg_tail_lt_general MoharD4.mohar_d4_neg_tail_lt MoharD4.mohar_d4_lower_median_ge_neg_sqrt_three_general MoharD4.mohar_d4_lower_median_ge_neg_sqrt_three
scripts/verify_axioms.sh --profile standard_only Conjectures.Mohar.General.MoharTheorem \
  MoharGeneral.mohar_neg_tail_lt MoharGeneral.mohar_lower_bound MoharGeneral.mohar_median_bounds \
  MoharGeneral.mohar_median_abs_bounds MoharGeneral.mohar_median_abs_bounds_fin
scripts/verify_axioms.sh --profile standard_only Conjectures.Mohar.General.MoharAllD MoharGeneral.mohar_median_abs_bounds_ge_two MoharGeneral.mohar_median_abs_bounds_ge_two_fin
scripts/verify_axioms.sh --profile standard_only Conjectures.Mohar.Extensions.Conjecture64Disproof \
  MoharExtensions.petersenRook_degree_sum MoharExtensions.petersenRook_average_degree MoharExtensions.petersenRook_average_degree_range \
  MoharExtensions.petersenRookVector_eigen MoharExtensions.petersenRookVector_independent MoharExtensions.petersenRook_card_eigenvalues_le_neg_two \
  MoharExtensions.petersenRook_lower_median_le_neg_two MoharExtensions.conjecture64_disproved MoharExtensions.not_conjecture64
scripts/verify_axioms.sh --profile standard_only Conjectures.Mohar.Extensions.Conjecture64Connected \
  MoharExtensions.connectedWitness_connected MoharExtensions.connectedWitness_degree_sum MoharExtensions.connectedWitness_average_degree \
  MoharExtensions.connectedWitness_card_eigenvalues_le_neg_two MoharExtensions.connectedWitness_lower_median_le_neg_two MoharExtensions.connectedWitness_lower_median_eq_neg_two \
  MoharExtensions.conjecture64_connected_disproved MoharExtensions.not_conjecture64_connected
scripts/verify_axioms.sh --profile standard_only Conjectures.Mohar.Extensions.Conjecture62Girth \
  MoharExtensions.mohar_d4_median_abs_le_five_fourths_of_traces MoharExtensions.girth7_adjacency_moments MoharExtensions.mohar_d4_girth7_median_abs_le_five_fourths \
  MoharExtensions.mohar_d4_girth7_median_abs_le_sqrt_two MoharExtensions.mohar_d4_tf_sparse_cycles_le_seven_fifths
scripts/verify_axioms.sh --profile standard_only Conjectures.Mohar.Extensions.Conjecture62Extensions \
  MoharExtensions.card_eigenvalue_tail_add_finrank_le MoharExtensions.card_eigenvalue_tail_le_compl MoharExtensions.median_abs_le_of_principal_form \
  MoharExtensions.lower_median_of_principal_form MoharExtensions.lower_median_ge_neg_one_of_induced_cliques MoharExtensions.median_abs_le_of_weighted_adjacency \
  MoharExtensions.median_abs_le_sqrt_two_of_induced_paths MoharExtensions.block_tail_le_of_one_vector MoharExtensions.median_abs_le_of_independent_part_vector \
  MoharExtensions.median_abs_le_sqrt_two_of_cross_neighbor_difference MoharExtensions.cubic_adjacency_tail_counts MoharExtensions.edgeIncidence_mul_transpose \
  MoharExtensions.edgeIncidence_transpose_mul MoharExtensions.lineGraph_median_abs_le_seven_fifths MoharExtensions.squareFree_regular_fourth_diag \
  MoharExtensions.cubic_squareFree_fourth_trace MoharExtensions.lineGraph_squareFree_cubic_median_abs_le_seven_fifths MoharExtensions.projectivePlanePolynomial_diagonal_zero \
  MoharExtensions.projectivePlanePolynomial_indefinite MoharExtensions.degreeEight_moment_matching_tail_obstruction MoharExtensions.no_degreeEight_tail_majorant
scripts/verify_axioms.sh --profile standard_only Conjectures.Mohar.Extensions.NonProjectivePlaneGaps \
  MoharGeneral.bruck_ryser_order_six MoharGeneral.not_hasProjectivePlane_six MoharGeneral.projectivePlane_spectral_defect \
  MoharGeneral.mohar_non_pp_upper_gap MoharGeneral.mohar_non_pp_triangle_free_lower_gap MoharGeneral.mohar_d4_connected_nonbipartite_upper_gap \
  MoharGeneral.mohar_d7_upper_gap MoharGeneral.mohar_d7_triangle_free_lower_gap MoharGeneral.mohar_d11_upper_gap \
  MoharGeneral.mohar_d11_triangle_free_lower_gap
```

### SA-Conjecture-UniversalIonization-v2

```yaml
record_id: SA-Conjecture-UniversalIonization-v2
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
  - Conjectures/UniversalIonization/DERIVATION.md
  - Conjectures/UniversalIonization/paper/main.tex
  - lake-manifest.json
  - lean-toolchain
audited_commit: d3ab711339b6e37f6b96b70b94b4a8cf55a583b0
scope: full_registered_decls
derived_status: current
supersedes: SA-Conjecture-UniversalIonization-v1
auditors:
  claude_opus_5_5: verified_with_caveats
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

- **`checks.symbol`**: All 62 registered FQNs across the 9 suite modules (`IntervalArith`, `SecantConcavity`, `CosineSOSCore`, `CertC1`, `CertC2`, `CertC3`, `HPSAlgebraS3`, `HPSAlgebraOther`, `MainTheorems`) resolve uniquely to public theorems with zero `sorry`/`admit`/`axiom`/`native_decide`/`unsafe`. Every suite-local Lean, TeX, and Markdown file, the `formalization.yaml` entry block, `lake-manifest.json`, and `lean-toolchain` are byte-identical between `9708f572` and `d3ab7113`.
- **`checks.premises`**: Unchanged from `v1`: `checkLeaves_sound` requires the explicit tail budget beyond `[0, 3]`; atomic ionization bounds consume the named interface records (`HPSAtomInputS3`, `HPSAtomInputS2`, `BGBBosonInputS2`, `HartreeInputS2`) with `β_rad ≤ β`, mean-field/kinetic/BGB/Lieb hypotheses, and explicit `Z`-cutoffs, paired with nonemptiness witnesses (`fermion_s3_interface_nonempty`, `fermion_s2_interface_nonempty`, `boson_s2_interface_nonempty`).
- **`checks.strength`**: Unchanged from `v1`: unconditional kernel-checked cosine sum-of-squares radial certificates (`C1`, `C2`, `C3` via `decide +kernel`) paired with conditional non-asymptotic ionization bounds (`*_allN` handles `N ≤ 1` directly and retains the interface for `N ≥ 2`). `SA-Conjecture-UniversalIonization-v1` derived `stale` at `d3ab7113` solely because global `PAPERS.md` was regenerated by unrelated catalog additions; the suite's own row (`PAPERS.md:38`: 62 declarations, `QuantumChemistry`, conditional non-asymptotic ionization bounds) was independently confirmed accurate and unchanged, and global `PAPERS.md` is removed from `watched_files` under the standing suite-local watch policy (with `DERIVATION.md` included alongside `paper/main.tex`).
- **`boundaries`**: Disclosed conditional reduction carries forward from `v1`: ionization theorems quantify over abstract real tuples satisfying the HPS/BGB/Hartree interfaces rather than formalizing the `N`-electron Schrödinger operator or physical `N_c(Z)`; interface witnesses certify algebraic satisfiability only; irrationality of `β_rad` and strict comparison against every literature constant lie outside registered Lean declarations.
- **`evidence`**: Primary references: Companion paper `Conjectures/UniversalIonization/paper/main.tex` (Zenodo DOI `10.5281/zenodo.25106392`, `tab:modules`, `def:radialdomain`, `rem:assumptions`; `DERIVATION.md`). Diff `9708f572..d3ab7113` across all 13 `v2` watched files and the `formalization.yaml` entry block is empty. The `standard_only` axiom profile is certified by repository CI on `audited_commit` (`d3ab711339b6e37f6b96b70b94b4a8cf55a583b0`); both blind `v2` reviews were strictly read-only source inspections without rebuilding. Reproducible axiom-audit command(s):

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

### SA-Conjecture-ElectrocatalysisGlobalLimits-v2

```yaml
record_id: SA-Conjecture-ElectrocatalysisGlobalLimits-v2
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
  - Conjectures/ElectrocatalysisGlobalLimits/DERIVATION.md
  - Conjectures/ElectrocatalysisGlobalLimits/paper/main.tex
  - Conjectures/ElectrocatalysisGlobalLimits/paper/appendix.tex
  - Conjectures/ElectrocatalysisGlobalLimits/paper/sec_intro.tex
  - Conjectures/ElectrocatalysisGlobalLimits/paper/sec_framework.tex
  - Conjectures/ElectrocatalysisGlobalLimits/paper/sec_suite1.tex
  - Conjectures/ElectrocatalysisGlobalLimits/paper/sec_suite2.tex
  - Conjectures/ElectrocatalysisGlobalLimits/paper/sec_suite3.tex
  - Conjectures/ElectrocatalysisGlobalLimits/paper/sec_implications.tex
  - Conjectures/ElectrocatalysisGlobalLimits/paper/sec_conclusion.tex
  - Conjectures/ElectrocatalysisGlobalLimits/paper/figs/fig1.tex
  - Conjectures/ElectrocatalysisGlobalLimits/paper/figs/fig2.tex
  - Conjectures/ElectrocatalysisGlobalLimits/paper/figs/fig3.tex
  - lake-manifest.json
  - lean-toolchain
audited_commit: d3ab711339b6e37f6b96b70b94b4a8cf55a583b0
scope: full_registered_decls
derived_status: current
supersedes: SA-Conjecture-ElectrocatalysisGlobalLimits-v1
auditors:
  claude_opus_5_5: verified_with_caveats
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

- **`checks.symbol`**: All 51 registered wrapper FQNs in `Statement.lean` (matching `appendix.tex` #1–#51 and their underlying proofs across `Core`, `CompatOER`, `SabatierLSR`, `TafelNoGo`, and `NonlinearCO2RR`) resolve uniquely to public theorems with zero executable `sorry`/`admit`/`axiom`/`native_decide`/`unsafe` (the single raw word `axiom` occurs inside a module doc comment at `Statement.lean:13`). All 23 `v2` watched files (suite Lean/TeX/Markdown sources, `Papers/ElectrocatalysisHER_OER/Defs.lean`, `ChemPaperLib/Electrochemistry/ButlerVolmer.lean`, `lake-manifest.json`, `lean-toolchain`) and the `formalization.yaml` entry block are byte-identical between `9708f572` and `d3ab7113`.
- **`checks.premises`**: Unchanged from `v1`: `UnicyclicECatParams` and `CO2RRHERRates` positivity premises, four-step unicyclic OER LSR parameters (`Statement.lean:132–186`), overpotential/cycle/sign hypotheses for strict log-concavity and monotone Tafel slope (`Statement.lean:258–279`), and fixed CO₂RR/HER rate data (`Statement.lean:325–352`).
- **`checks.strength`**: Unchanged from `v1`: exact Sabatier ceilings, OER LSR crossover and `α = 1/2` flux-ratio upper-bound limit `2 exp(-βδ/4)`, strict log-flux concavity and monotone Tafel slope for unicyclic mechanisms, parallel two-cycle positive-curvature witness, and unique positive CO₂RR/HER steady state with strict selectivity upper bounds and an `ε`-tight family. `SA-Conjecture-ElectrocatalysisGlobalLimits-v1` derived `stale` at `d3ab7113` solely because global `PAPERS.md` was regenerated by unrelated catalog additions; the suite's row (`PAPERS.md:39`: 51 theorems, `Electrochemistry`, plus explicit `appendix.tex` link at line 52) was independently verified accurate, and global `PAPERS.md` is dropped from `watched_files` while expanding local coverage to `DERIVATION.md` and all suite `.tex` files.
- **`boundaries`**: Disclosed scope boundaries carry forward from `v1`: frozen mass-action and Butler–Volmer kinetic models without transport or double-layer effects; `thm3a_co2rr_unique_positive_steady_state` proves steady-state uniqueness without dynamical global convergence; `thm3b_co2rr_selectivity_eps_tight` proves `ε`-tightness rather than finite-parameter attainment.
- **`evidence`**: Primary references: Companion paper `Conjectures/ElectrocatalysisGlobalLimits/paper/` (`main.tex`, `appendix.tex`, `sec_intro.tex`, `sec_framework.tex`, `sec_suite1–3.tex`, `sec_implications.tex`, `sec_conclusion.tex`, `figs/fig1–3.tex`; `DERIVATION.md`; Zenodo DOI `10.5281/zenodo.25106397`). Diff `9708f572..d3ab7113` across all 23 `v2` watched files and the `formalization.yaml` entry block is empty. The `standard_only` axiom profile is certified by repository CI on `audited_commit` (`d3ab711339b6e37f6b96b70b94b4a8cf55a583b0`); both blind `v2` reviews were strictly read-only source inspections without rebuilding. Reproducible axiom-audit command(s):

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

### SA-Conjecture-LowerEndotacticPersistence-v2

```yaml
record_id: SA-Conjecture-LowerEndotacticPersistence-v2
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
  - Conjectures/LowerEndotacticPersistence/DERIVATION.md
  - Conjectures/LowerEndotacticPersistence/paper/main.tex
  - lake-manifest.json
  - lean-toolchain
audited_commit: d3ab711339b6e37f6b96b70b94b4a8cf55a583b0
scope: full_registered_decls
derived_status: current
supersedes: SA-Conjecture-LowerEndotacticPersistence-v1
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

- **`checks.symbol`**: All 14 registered FQNs across `LowerEndotactic`, `CaratheodoryMono`, `Main`, `Examples/BlowUp3D`, and `GMASRegime2A` resolve uniquely to public theorems with zero `sorry`/`admit`/`axiom`/`native_decide`/`unsafe`. All 12 `v2` watched files (7 suite Lean files, vendored `vendor/openai-math-persistence/lean/GAC/Persistence/Model/Network.lean`, `DERIVATION.md`, `paper/main.tex`, `lake-manifest.json`, `lean-toolchain`) and the `formalization.yaml` entry block are byte-identical between `9708f572` and `d3ab7113`.
- **`checks.premises`**: Unchanged from `v1`: `Main.lean:7–23` quantifies over arbitrary positive dimension `d > 0`, lower-endotactic real-complex networks, positive bounded rate intervals, uniform upper bound `M`, and initial floor `δ₀`, with uniform persistence constant `ε` chosen strictly before `(κ, x₀, x)`; `Main.lean:58–66` explicitly states global forward existence, positivity, and uniform boundedness for integer-complex networks.
- **`checks.strength`**: Unchanged from `v1` (`verified_faithful` by both independent reviewers): quantifier order, 3D blow-up dichotomy (5 theorems in `Examples/BlowUp3D.lean`), and GMAS Regime 2A persistence (3 theorems in `GMASRegime2A.lean`) match `paper/main.tex` and `PAPERS.md:40` (14 `Kinetics` declarations, bounded positive trajectories) faithfully. `SA-Conjecture-LowerEndotacticPersistence-v1` derived `stale` at `d3ab7113` solely because global `PAPERS.md` was regenerated by unrelated catalog additions; global `PAPERS.md` is dropped from `watched_files` and `DERIVATION.md` is included under the standing suite-local watch policy.
- **`boundaries`**: Positivity, global forward existence, and the a-priori trajectory bound `M` are explicit inputs (justified by the 3D blow-up obstruction `blowup3D_no_global_positive_solution_from_blowup_seed` at `Examples/BlowUp3D.lean:138`, paired with the bounded persistent witness at line 195); GMAS Regime 2A (`GMASRegime2A.lean:266, 294`) is an explicitly scoped linkage-class/kinetic-order subclass.
- **`evidence`**: Primary references: Companion paper `Conjectures/LowerEndotacticPersistence/paper/main.tex` (`tab:correspondence`, `thm:main`, `rem:quantifiers`, `thm:3dblowup`, `thm:gmas`; `DERIVATION.md`; Zenodo DOI `10.5281/zenodo.25106402`). Diff `9708f572..d3ab7113` across all 12 `v2` watched files and the `formalization.yaml` entry block is empty. The `standard_only` axiom profile is certified by repository CI on `audited_commit` (`d3ab711339b6e37f6b96b70b94b4a8cf55a583b0`); both blind `v2` reviews were strictly read-only source inspections without rebuilding. Reproducible axiom-audit command(s):

```bash
scripts/verify_axioms.sh --profile standard_only Conjectures.LowerEndotacticPersistence.LowerEndotactic LowerEndotacticPersistence.isLowerEndotactic_iff_witness LowerEndotacticPersistence.exists_single_strict_witness_of_lowerEndotactic
scripts/verify_axioms.sh --profile standard_only Conjectures.LowerEndotacticPersistence.CaratheodoryMono LowerEndotacticPersistence.caratheodory_affineMinimum_monotoneOn
scripts/verify_axioms.sh --profile standard_only Conjectures.LowerEndotacticPersistence.Main LowerEndotacticPersistence.uniform_persistence_of_lowerEndotactic_caratheodory LowerEndotacticPersistence.liminf_pos_of_lowerEndotactic_caratheodory LowerEndotacticPersistence.bounded_persistent_of_lowerEndotactic
scripts/verify_axioms.sh --profile standard_only Conjectures.LowerEndotacticPersistence.Examples.BlowUp3D \
  LowerEndotacticPersistence.blowup3D_isLowerEndotactic LowerEndotacticPersistence.blowup3D_not_ordinaryEndotactic LowerEndotacticPersistence.blowup3D_not_weaklyReversible \
  LowerEndotacticPersistence.blowup3D_no_global_positive_solution_from_blowup_seed LowerEndotacticPersistence.blowup3D_has_bounded_solution_and_persistent
scripts/verify_axioms.sh --profile standard_only Conjectures.LowerEndotacticPersistence.GMASRegime2A LowerEndotacticPersistence.gmas_regime2A_linkage_persistence LowerEndotacticPersistence.gmas_regime2A_global_persistence LowerEndotacticPersistence.gmas_regime2A_3D_example
```

### SA-Conjecture-PerdewSun-ExactExchangeBound-v2

```yaml
record_id: SA-Conjecture-PerdewSun-ExactExchangeBound-v2
audit_kind: catalog_entry
entry_id: Conjecture-PerdewSun-ExactExchangeBound
module: Conjectures/PerdewSunFx
watched_files:
  - Conjectures/PerdewSunFx/Core/BallFourier.lean
  - Conjectures/PerdewSunFx/Core/BoxWindows.lean
  - Conjectures/PerdewSunFx/Core/CertChecks0.lean
  - Conjectures/PerdewSunFx/Core/CertChecks1.lean
  - Conjectures/PerdewSunFx/Core/CertChecks2.lean
  - Conjectures/PerdewSunFx/Core/CertChecks3.lean
  - Conjectures/PerdewSunFx/Core/CertData.lean
  - Conjectures/PerdewSunFx/Core/CertReflect.lean
  - Conjectures/PerdewSunFx/Core/Certificate.lean
  - Conjectures/PerdewSunFx/Core/Cover.lean
  - Conjectures/PerdewSunFx/Core/CoverRadial.lean
  - Conjectures/PerdewSunFx/Core/ExchangeEnvelope.lean
  - Conjectures/PerdewSunFx/Core/RadialKnots.lean
  - Conjectures/PerdewSunFx/Core/RaySoundness.lean
  - Conjectures/PerdewSunFx/Core/ScaleLocalizedBochner.lean
  - Conjectures/PerdewSunFx/Core/SincSlater.lean
  - Conjectures/PerdewSunFx/Core/SincTaylor.lean
  - Conjectures/PerdewSunFx/Core/SinePolynomial.lean
  - Conjectures/PerdewSunFx/Core/SineSoundness.lean
  - Conjectures/PerdewSunFx/Core/SlaterExchange.lean
  - Conjectures/PerdewSunFx/Core/SlaterSpectral.lean
  - Conjectures/PerdewSunFx/Core/StepWindows.lean
  - Conjectures/PerdewSunFx/Main.lean
  - Conjectures/PerdewSunFx/N2/AngularConstants.lean
  - Conjectures/PerdewSunFx/N2/BallRadialPartition.lean
  - Conjectures/PerdewSunFx/N2/BinaryShell.lean
  - Conjectures/PerdewSunFx/N2/ConvexSlack.lean
  - Conjectures/PerdewSunFx/N2/DipoleEstimate.lean
  - Conjectures/PerdewSunFx/N2/LogKernel.lean
  - Conjectures/PerdewSunFx/N2/LogKernelLp.lean
  - Conjectures/PerdewSunFx/N2/LogMoments.lean
  - Conjectures/PerdewSunFx/N2/Median.lean
  - Conjectures/PerdewSunFx/N2/MonopoleTransfer.lean
  - Conjectures/PerdewSunFx/N2/Multipoles.lean
  - Conjectures/PerdewSunFx/N2/Newton.lean
  - Conjectures/PerdewSunFx/N2/RadialN2Bound.lean
  - Conjectures/PerdewSunFx/N2/ShellKernels.lean
  - Conjectures/PerdewSunFx/N2/SlackCurvature.lean
  - Conjectures/PerdewSunFx/N2Bridge/AffineResidual.lean
  - Conjectures/PerdewSunFx/N2Bridge/AngularMoments.lean
  - Conjectures/PerdewSunFx/N2Bridge/DipoleOperator.lean
  - Conjectures/PerdewSunFx/N2Bridge/DipoleProjection.lean
  - Conjectures/PerdewSunFx/N2Bridge/LogRadius.lean
  - Conjectures/PerdewSunFx/N2Bridge/NewtonShell.lean
  - Conjectures/PerdewSunFx/N2Bridge/PairCoordinates.lean
  - Conjectures/PerdewSunFx/N2Bridge/PolarTransport.lean
  - Conjectures/PerdewSunFx/N2Bridge/RadialCoulomb.lean
  - Conjectures/PerdewSunFx/N2Bridge/RadialSlaterN2.lean
  - Conjectures/PerdewSunFx/N2Bridge/RadialVolume.lean
  - Conjectures/PerdewSunFx/N2Bridge/ShellForm.lean
  - Conjectures/PerdewSunFx/N2Bridge/ShellL2.lean
  - Conjectures/PerdewSunFx/N2Bridge/SlaterShellData.lean
  - Conjectures/PerdewSunFx/N2Bridge/SlaterShellEnergy.lean
  - Conjectures/PerdewSunFx/N2Bridge/SphereMeasure.lean
  - Conjectures/PerdewSunFx/N2Bridge/SphereProjection.lean
  - Conjectures/PerdewSunFx/N2Bridge/VectorShell.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120Axis.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120Collect.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120Cover.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChecks.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk0.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk1.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk10.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk100.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk101.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk102.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk103.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk104.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk105.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk106.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk107.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk108.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk109.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk11.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk110.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk111.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk112.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk113.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk114.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk115.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk116.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk117.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk118.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk119.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk12.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk120.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk121.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk122.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk123.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk124.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk125.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk126.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk127.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk128.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk129.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk13.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk130.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk131.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk132.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk133.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk134.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk135.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk136.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk137.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk138.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk139.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk14.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk140.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk141.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk142.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk143.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk144.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk145.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk146.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk147.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk148.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk149.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk15.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk150.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk151.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk152.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk153.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk154.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk155.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk156.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk157.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk158.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk159.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk16.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk17.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk18.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk19.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk2.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk20.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk21.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk22.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk23.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk24.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk25.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk26.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk27.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk28.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk29.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk3.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk30.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk31.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk32.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk33.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk34.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk35.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk36.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk37.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk38.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk39.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk4.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk40.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk41.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk42.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk43.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk44.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk45.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk46.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk47.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk48.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk49.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk5.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk50.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk51.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk52.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk53.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk54.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk55.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk56.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk57.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk58.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk59.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk6.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk60.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk61.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk62.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk63.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk64.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk65.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk66.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk67.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk68.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk69.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk7.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk70.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk71.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk72.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk73.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk74.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk75.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk76.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk77.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk78.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk79.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk8.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk80.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk81.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk82.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk83.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk84.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk85.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk86.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk87.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk88.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk89.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk9.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk90.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk91.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk92.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk93.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk94.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk95.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk96.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk97.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk98.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverChunk99.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverData0.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverData1.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverData10.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverData11.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverData12.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverData13.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverData14.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverData15.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverData2.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverData3.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverData4.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverData5.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverData6.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverData7.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverData8.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverData9.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverJoin0.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverJoin1.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverJoin10.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverJoin11.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverJoin12.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverJoin13.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverJoin14.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverJoin15.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverJoin2.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverJoin3.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverJoin4.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverJoin5.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverJoin6.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverJoin7.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverJoin8.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120CoverJoin9.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120Curvature.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120Envelope.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120Exchange.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120Inputs.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120Joins.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120Literals.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120MainBound.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120Model.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120Packing.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120Poly190.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120Poly300.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120Poly94.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120Profiles.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120Radial.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120SampleChunk0.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120SampleChunk1.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120SampleChunk10.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120SampleChunk11.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120SampleChunk12.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120SampleChunk13.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120SampleChunk14.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120SampleChunk15.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120SampleChunk16.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120SampleChunk17.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120SampleChunk2.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120SampleChunk3.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120SampleChunk4.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120SampleChunk5.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120SampleChunk6.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120SampleChunk7.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120SampleChunk8.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120SampleChunk9.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120SampleData.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120SampleProof.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120Samples.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120Sectors.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120Tail.lean
  - Conjectures/PerdewSunFx/Sub120/Sub120Taylor.lean
  - Conjectures/PerdewSunFx/DERIVATION.md
  - Conjectures/PerdewSunFx/README.md
  - Conjectures/PerdewSunFx/certificates/lean_sub120_cert.json
  - Conjectures/PerdewSunFx/certificates/record_cert.json
  - Conjectures/PerdewSunFx/paper/data/README.md
  - Conjectures/PerdewSunFx/paper/data/search_gaussian_states.json
  - Conjectures/PerdewSunFx/paper/data/search_spectral_droplets.json
  - Conjectures/PerdewSunFx/paper/main.bbl
  - Conjectures/PerdewSunFx/paper/main.tex
  - Conjectures/PerdewSunFx/paper/make_figures.py
  - Conjectures/PerdewSunFx/paper/refs.bib
  - lake-manifest.json
  - lean-toolchain
audited_commit: d3ab711339b6e37f6b96b70b94b4a8cf55a583b0
scope: full_registered_decls
derived_status: current
supersedes: SA-Conjecture-PerdewSun-ExactExchangeBound-v1
auditors:
  claude_opus_5_5: verified_with_caveats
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

- **`checks.symbol`**: All 61 registered FQNs across the 19 registered modules (`Sub120/Sub120MainBound` 7 + 18 `N2Bridge/*` modules 54) resolve uniquely to public theorems with zero `sorry`/`admit`/`axiom`/`native_decide`/`unsafe`. The entire `Conjectures/PerdewSunFx/` directory tree (all 290 Lean files including generated `Sub120` cover/sample chunks, plus all suite Markdown/TeX files), the `formalization.yaml` entry block, `lake-manifest.json`, and `lean-toolchain` are byte-identical between `9708f572` and `d3ab7113`.
- **`checks.premises`**: Unchanged from `v1`: `Sub120/Sub120MainBound.lean:44–63` bounds exact exchange by a rational coefficient times the density integral (requiring a positive finite denominator for ratio forms); `N2Bridge/RadialSlaterN2.lean:106–126` requires radially symmetric total density, finite Coulomb energy, integrability, `C ≥ 27/25`, and a supplied one-electron radial bound at `C`.
- **`checks.strength`**: Unchanged from `v1`: kernel-checked `Sub120` Slater bounds (`1.1158556` polarized, `0.8856552` unpolarized, enhancement factor `2997917/2500000 = 1.1991668 < 6/5`) and the exact two-electron radial transfer theorem (`1/1000` deficit) through spherical-measure, Newton-shell, and Bloch-vector modules match `paper/main.tex` and `PAPERS.md:41` (61 `QuantumChemistry` declarations). `SA-Conjecture-PerdewSun-ExactExchangeBound-v1` derived `stale` at `d3ab7113` solely because global `PAPERS.md` was regenerated by unrelated catalog additions; global `PAPERS.md` is dropped from `watched_files` while expanding local coverage to all 301 git-tracked files under `Conjectures/PerdewSunFx/` (all 290 suite `.lean` files including the generated `Sub120` cover/sample proof dependencies plus all 11 suite documentation, manuscript, bibliography, script, and certificate/data files) together with `lake-manifest.json` and `lean-toolchain` (303 watched files total).
- **`boundaries`**: Disclosed scope boundaries carry forward from `v1`: does not prove the full optimal-constant Perdew–Sun conjecture (`C_pol = C_1`); the manuscript's sharper non-kernel constant (`1.1094715`) and larger paper-level deficit (`0.01260856` vs Lean's `1/1000`) lie outside the 61 registered declarations; the `N = 2` transfer applies strictly to radially symmetric total densities with `C ≥ 27/25`. Note that all generated `Sub120` cover/sample chunk `.lean` files were also verified byte-identical `9708f572..d3ab7113`.
- **`evidence`**: Primary references: Companion paper `Conjectures/PerdewSunFx/paper/main.tex` (`eq:exdef`, `eq:fxdef`, `eq:ltonefive`, `eq:n2monopole`, `eq:n2transfer`, `sec:tier3`; `DERIVATION.md`; `README.md`; Zenodo DOI `10.5281/zenodo.25106406`). Diff `9708f572..d3ab7113` across all 301 tracked files in `Conjectures/PerdewSunFx/` plus `lake-manifest.json` and `lean-toolchain` (all 303 `v2` watched files) and the `formalization.yaml` entry block is empty. The `standard_only` axiom profile is certified by repository CI on `audited_commit` (`d3ab711339b6e37f6b96b70b94b4a8cf55a583b0`); both blind `v2` reviews were strictly read-only source inspections without rebuilding. Reproducible axiom-audit command(s):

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

### SA-M4-W16-TransitionStateTheory-v2

```yaml
record_id: SA-M4-W16-TransitionStateTheory-v2
audit_kind: catalog_entry
entry_id: M4-W16-TransitionStateTheory
module: ChemPaperLib/Kinetics/TransitionStateTheory.lean
watched_files:
  - ChemPaperLib/Kinetics/TransitionStateTheory.lean
  - ChemPaperLib/Foundations/Premises.lean
  - ChemPaperLib/Kinetics/CollisionTheory.lean
  - lake-manifest.json
  - lean-toolchain
audited_commit: d3ab711339b6e37f6b96b70b94b4a8cf55a583b0
scope: full_registered_decls
derived_status: current
supersedes: SA-M4-W16-TransitionStateTheory-v1
auditors:
  claude_opus_5_5: verified_with_caveats
  gpt_6_2_astra: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 15
audited_declarations:
  - ChemPaperLib.Kinetics.TransitionStateTheory.normalFlux_eq
  - ChemPaperLib.Kinetics.TransitionStateTheory.surfaceRate_eq_partition
  - ChemPaperLib.Kinetics.TransitionStateTheory.partitionRate_unit_condition
  - ChemPaperLib.Kinetics.TransitionStateTheory.surfaceRate_eq_eyring
  - ChemPaperLib.Kinetics.TransitionStateTheory.activationGibbs_decomposition
  - ChemPaperLib.Kinetics.TransitionStateTheory.eyringPlot_affine_iff
  - ChemPaperLib.Kinetics.TransitionStateTheory.eyringPlot_hasDerivAt
  - ChemPaperLib.Kinetics.TransitionStateTheory.activationEntropy_from_intercept
  - ChemPaperLib.Kinetics.TransitionStateTheory.transmission_entropy_counterexample
  - ChemPaperLib.Kinetics.TransitionStateTheory.variableBarrier_nonaffine
  - ChemPaperLib.Kinetics.TransitionStateTheory.apparentActivationEnergy_eq
  - ChemPaperLib.Kinetics.TransitionStateTheory.collisionRate_eq_iff
  - ChemPaperLib.Kinetics.TransitionStateTheory.microscopicReversibility
  - ChemPaperLib.Kinetics.TransitionStateTheory.detailedBalance_iff
  - ChemPaperLib.Kinetics.TransitionStateTheory.modelAssumptions_nonempty
```

- **`checks.symbol`**: All 15 registered FQNs in `ChemPaperLib.Kinetics.TransitionStateTheory` (`normalFlux_eq` through `modelAssumptions_nonempty`) resolve uniquely to public theorems with zero `sorry`/`admit`/`axiom`/`native_decide`/`unsafe`. Between `620b4b4b` and `d3ab7113`, `TransitionStateTheory.lean`, `Foundations/Premises.lean`, `lake-manifest.json`, `lean-toolchain`, and the `M4-W16-TransitionStateTheory` entry in `formalization.yaml` are all byte-identical.
- **`checks.premises`**: Unchanged from `v1`: `TransitionStateTheory.ModelAssumptions` (`extends ThermalState, BoltzmannConstant`, line 58) packages positive thermal/partition parameters and explicit `quasiEquilibrium`; `activationGibbs_decomposition` takes exponential partition factorization as input; Eyring-plot tangent/intercept theorems require `HasDerivAt G (-S) x⁻¹`; `detailedBalance_iff` requires positive shared prefactor, `0 < T`, and `0 < a`; `modelAssumptions_nonempty` witnesses `κ = 1/2`.
- **`checks.strength`**: Re-audit confirms the `v1` verdict (`verified_with_caveats`) with zero semantic impact from the sole watched-file diff (`ChemPaperLib/Kinetics/CollisionTheory.lean`, +13/-5 lines in PR #69): `CollisionTheory.lean` added `import ChemPaperLib.Foundations.Premises`, added a structured `## ModelAssumptions` docstring section, refactored `structure CollisionTheory.ModelAssumptions` to `extends Foundations.Premises.PositiveTemperature` (inheriting `T : ℝ` and `T_pos : 0 < T` from `Premises.lean:15` instead of declaring them locally), and updated `CollisionTheory.modelAssumptions_nonempty` to named-field construction. This is a behavior-preserving premise-sharing refactor of an unregistered structure in `CollisionTheory`; `TransitionStateTheory.lean` retains its own unchanged `ModelAssumptions` structure, and `collisionRate_eq_iff` (`TransitionStateTheory.lean:238–249`) calls only scalar `CollisionTheory` functions and lemmas (`thresholdRateCoefficient`, `rateCoefficient`, `meanRelativeSpeed_eq_closedForm`, `reactionProbability_eq`), which are completely untouched. All `v1` scientific findings and caveats (`modelAssumptions_bridge` public-but-unregistered, exact partition-rate equality only at `κ = 1`, exponential factorization assumed in `activationGibbs_decomposition`) carry forward verbatim.
- **`boundaries`**: Disclosed scope boundaries carry forward from `v1`: classical separable reaction coordinate with scalar transmission `κ ∈ [0, 1]` (excluding quantum tunneling, dynamical recrossing beyond scalar `κ`, and standard-state volume corrections in `E_a = ΔH‡ + R T`); `κ = 0` lies outside logarithmic Eyring-plot interpretation; `modelAssumptions_bridge` (line 293) is public in source but unregistered; the refactored `CollisionTheory.ModelAssumptions` constructor layout affects only callers of `CollisionTheory.ModelAssumptions` itself, not the scalar `CollisionTheory` calls inside `TransitionStateTheory`.
- **`evidence`**: Primary references: Eyring, *J. Chem. Phys.* 3 (1935) 107–115; Laidler & King, *J. Phys. Chem.* 87 (1983) 2657–2664. Diff `620b4b4b..d3ab7113` across the five watched files touches strictly `ChemPaperLib/Kinetics/CollisionTheory.lean` (PR #69 behavior-preserving `extends PositiveTemperature` refactor + docstring). The `standard_only` axiom profile is certified by repository CI on `audited_commit` (`d3ab711339b6e37f6b96b70b94b4a8cf55a583b0`); both blind `v2` reviews were strictly read-only source inspections without rebuilding. Reproducible axiom-audit command(s):

```bash
scripts/verify_axioms.sh --profile standard_only ChemPaperLib.Kinetics.TransitionStateTheory \
  ChemPaperLib.Kinetics.TransitionStateTheory.normalFlux_eq ChemPaperLib.Kinetics.TransitionStateTheory.surfaceRate_eq_partition ChemPaperLib.Kinetics.TransitionStateTheory.partitionRate_unit_condition \
  ChemPaperLib.Kinetics.TransitionStateTheory.surfaceRate_eq_eyring ChemPaperLib.Kinetics.TransitionStateTheory.activationGibbs_decomposition ChemPaperLib.Kinetics.TransitionStateTheory.eyringPlot_affine_iff \
  ChemPaperLib.Kinetics.TransitionStateTheory.eyringPlot_hasDerivAt ChemPaperLib.Kinetics.TransitionStateTheory.activationEntropy_from_intercept ChemPaperLib.Kinetics.TransitionStateTheory.transmission_entropy_counterexample \
  ChemPaperLib.Kinetics.TransitionStateTheory.variableBarrier_nonaffine ChemPaperLib.Kinetics.TransitionStateTheory.apparentActivationEnergy_eq ChemPaperLib.Kinetics.TransitionStateTheory.collisionRate_eq_iff \
  ChemPaperLib.Kinetics.TransitionStateTheory.microscopicReversibility ChemPaperLib.Kinetics.TransitionStateTheory.detailedBalance_iff ChemPaperLib.Kinetics.TransitionStateTheory.modelAssumptions_nonempty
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
