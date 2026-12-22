# Semantic Audit Registry

> Chinese overview: [`zh-CN/SEMANTIC_AUDIT.md`](zh-CN/SEMANTIC_AUDIT.md). This English page is authoritative.

<!-- generated:coverage:begin -->
**Generated coverage** — active `proved` entries in [`formalization.yaml`](../formalization.yaml) compared with the latest `catalog_entry` records in this registry:

- Active `proved` entries audited: **362 / 362** (100.0%)
- Latest active audit records: **362** (`verified_faithful`: **141**, `verified_with_caveats`: **221**, `needs_revision`: **0**)
- Audited declarations: **7,328 / 7,328** (100.0%)
- Compaction baseline: `SA-BASELINE-COMPACT-v1` at `588c7f89163edf6151b4032ed2d89b0ca8a24887` (362 carried records)
<!-- generated:coverage:end -->

## Scope

This registry is FormalChem's public, append-only record of independent dual-model semantic audits for `proved` entries in [`formalization.yaml`](../formalization.yaml). The Lean kernel verifies that a proof inhabits its type; the audit verifies that the type faithfully represents the intended chemistry or physics. The integrity policy is in [`AI-POLICY.md`](AI-POLICY.md) and the kernel audit is described in [`verification.md`](verification.md).

## Methodology and Staleness Rules

1. **Record kinds.** Every active record has `audit_kind: catalog_entry` and one `entry_id` registered as `status: proved` in [`formalization.yaml`](../formalization.yaml). `SA-BASELINE-COMPACT-v1` is the single `audit_kind: baseline` root block. Forward dependency upgrades use `audit_kind: migration`, `migration_type: deps`, and `record_id: SA-MIGRATION-DEPS-v{n}`.
2. **Compaction baseline.** `SA-BASELINE-COMPACT-v1` pins `baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887` and the SHA-256 of the archived ledger at that commit. The 362 carried records below preserve each entry's original `record_id`, `entry_id`, `audited_commit`, `verdict`, `auditors`, `audited_declarations`, `scope`, `derived_status`, and original `caveats`/`provenance` where present; they set `supersedes: null` and `baseline_commit` and carry re-derived `watched_files`. `scripts/audit.py` cross-checks every carried record against `git show 588c7f89...:docs/SEMANTIC_AUDIT.md` on every field except re-derived `watched_files`, `supersedes`, and `baseline_commit`.
3. **Append-only post-baseline records.** Any record without `baseline_commit` is a new or updated audit (`SA-<entry_id>-v{n+1}`) and must satisfy the strict schema: two auditors from distinct model families, explicit `provenance` (one author source disjoint from the auditor families; `independent_of_author: true`; `review_commit == audited_commit`), `caveats` consistent with the joint `verdict`, and `is_ancestor(588c7f89, audited_commit)`. Joint verdicts take the stricter of the two auditor verdicts (`needs_revision` > `verified_with_caveats` > `verified_faithful`).
4. **Watched files and staleness.** For each entry, `watched_files` covers the entry module and its transitive local `FormalChem/**/*.lean` dependencies, transitive upstream `Chemlib/**/*.lean` dependencies, `lean-toolchain`, and `lake-manifest.json`. A carried record's staleness cursor starts at the compaction baseline; a post-baseline record's cursor starts at its own `audited_commit`. The audit fails if any watched file changed after the cursor, or if the entry's `verified_declarations` no longer equal `audited_declarations`.
5. **Forward dependency migrations.** A `SA-MIGRATION-DEPS-v{n}` block is seeded at the compaction baseline, must be a single-parent commit whose parent is its `source_commit`, must appear in contiguous version order, and must bind before/after `lean-toolchain`, `lake-manifest.json`, the `formalization.yaml` chemlib pin, `scripts/statement_fingerprints.json` (with exact changed declaration keys), changed watched upstream files, and the upstream audit/catalog digests. Any watched local `FormalChem/` file changed by the migration requires a fresh post-migration audit record for that entry.

## Historical Archive

| Item | Value |
|---|---|
| Archive anchor (`COMPACT_BASELINE`) | `588c7f89163edf6151b4032ed2d89b0ca8a24887` |
| Archived ledger | `docs/SEMANTIC_AUDIT.md` at `588c7f89163edf6151b4032ed2d89b0ca8a24887` |
| Archived ledger SHA-256 | `02a50d915642b7eb018ae9579630d456f71a4b5e74a5908bd779681943a08d98` |
| Archived legacy records | Full `v0.5.0`–`v0.19.0` ledger, including 174 non-catalog pre-split/transferred legacy records (plus the transferred `SA-INFRA-Premises` infrastructure record), all 629 superseded versions, and 15 historical migration blocks |

The full pre-compaction ledger is permanently archived at commit `588c7f89163edf6151b4032ed2d89b0ca8a24887`; inspect it with `git show 588c7f89163edf6151b4032ed2d89b0ca8a24887:docs/SEMANTIC_AUDIT.md`.

## Baseline Block

```yaml
record_id: SA-BASELINE-COMPACT-v1
audit_kind: baseline
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
archived_ledger_sha256: 02a50d915642b7eb018ae9579630d456f71a4b5e74a5908bd779681943a08d98
carried_records_count: 362
```

## Active Audit Records (362)

### `SA-M2-ReactionBalancing-v2`

```yaml
record_id: SA-M2-ReactionBalancing-v2
audit_kind: catalog_entry
entry_id: M2-ReactionBalancing
module: FormalChem/Foundations/ReactionBalancing.lean
watched_files:
- Chemlib/Foundations/Farkas.lean
- Chemlib/Foundations/Stoichiometry.lean
- FormalChem/Foundations/ReactionBalancing.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 895d2657a9fece609ddbc9538e61ad7b2027a695
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  gemini_4_neon: verified_faithful
  gpt_6_2_astra: verified_faithful
verdict: verified_faithful
audited_declarations_count: 10
audited_declarations:
- FormalChem.Foundations.ReactionBalancing.isBalancedReaction_iff_mulVec_eq_zero
- FormalChem.Foundations.ReactionBalancing.exists_nontrivial_balancing_iff
- FormalChem.Foundations.ReactionBalancing.exists_pos_balancing_iff
- FormalChem.Foundations.ReactionBalancing.not_exists_pos_balancing_of_weight
- FormalChem.Foundations.ReactionBalancing.not_exists_pos_balancing_of_row
- FormalChem.Foundations.ReactionBalancing.isSteadyStateFlux_iff_mulVec_eq_zero
- FormalChem.Foundations.ReactionBalancing.exists_nat_steadyStateFlux_of_real
- FormalChem.Foundations.ReactionBalancing.exists_nontrivial_steadyStateFlux_iff
- FormalChem.Foundations.ReactionBalancing.exists_pos_steadyStateFlux_iff
- FormalChem.Foundations.ReactionBalancing.mem_conservationSubspace_of_pos_steadyStateFlux
```

### `SA-M2-FluxCone-v1`

```yaml
record_id: SA-M2-FluxCone-v1
audit_kind: catalog_entry
entry_id: M2-FluxCone
module: FormalChem/Biochemistry/FluxCone.lean
watched_files:
- Chemlib/Foundations/Stoichiometry.lean
- FormalChem/Biochemistry/FluxCone.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 086c7b7d619e1ad06ccfa0586fdeb0467392b0fa
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  gemini_4_neon: verified_faithful
  gpt_6_2_astra: verified_faithful
verdict: verified_faithful
audited_declarations_count: 10
audited_declarations:
- FormalChem.Biochemistry.FluxCone.mem_fluxCone
- FormalChem.Biochemistry.FluxCone.fluxCone_salient
- FormalChem.Biochemistry.FluxCone.mem_fluxSupport
- FormalChem.Biochemistry.FluxCone.efm_unique_up_to_pos_scale
- FormalChem.Biochemistry.FluxCone.isEFM_iff_extremeRay
- FormalChem.Biochemistry.FluxCone.fluxCone_eq_efm_conic_span
- FormalChem.Biochemistry.FluxCone.splitReversibleMatrix_mulVec
- FormalChem.Biochemistry.FluxCone.trivialReversiblePair_netFlux
- FormalChem.Biochemistry.FluxCone.trivialReversiblePair_mem_splitCone
- FormalChem.Biochemistry.FluxCone.trivialReversiblePair_not_originalEFM
```

### `SA-M2-FBA-v1`

```yaml
record_id: SA-M2-FBA-v1
audit_kind: catalog_entry
entry_id: M2-FBA
module: FormalChem/Biochemistry/FBA.lean
watched_files:
- Chemlib/Foundations/Farkas.lean
- Chemlib/Foundations/Stoichiometry.lean
- FormalChem/Biochemistry/FBA.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 086c7b7d619e1ad06ccfa0586fdeb0467392b0fa
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  gemini_4_neon: verified_faithful
  gpt_6_2_astra: verified_faithful
verdict: verified_faithful
audited_declarations_count: 10
audited_declarations:
- FormalChem.Biochemistry.FBA.fba_weak_duality
- FormalChem.Biochemistry.FBA.fba_complementary_slackness_iff
- FormalChem.Biochemistry.FBA.isCompact_fluxPolytope
- FormalChem.Biochemistry.FBA.exists_fba_primal_optimal
- FormalChem.Biochemistry.FBA.fba_strong_duality
- FormalChem.Biochemistry.FBA.conserved_pool_invariant
- FormalChem.Biochemistry.FBA.conserved_pool_species_upper_bound
- FormalChem.Biochemistry.FBA.conserved_pool_invariant_castReal
- FormalChem.Biochemistry.FBA.conserved_pool_species_upper_bound_castReal
- FormalChem.Biochemistry.FBA.element_conservation_along_trajectory
```

### `SA-M2-LiebYngvason-v1`

```yaml
record_id: SA-M2-LiebYngvason-v1
audit_kind: catalog_entry
entry_id: M2-LiebYngvason
module: FormalChem/Thermodynamics/LiebYngvason.lean
watched_files:
- FormalChem/Thermodynamics/LiebYngvason.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 086c7b7d619e1ad06ccfa0586fdeb0467392b0fa
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  gemini_4_neon: verified_faithful
  gpt_6_2_astra: verified_faithful
verdict: verified_faithful
audited_declarations_count: 18
audited_declarations:
- FormalChem.Thermodynamics.LiebYngvason.ScaledProduct.weightedSum_state
- FormalChem.Thermodynamics.LiebYngvason.ScaledProduct.totalScale_state
- FormalChem.Thermodynamics.LiebYngvason.ScaledProduct.weightedSum_add
- FormalChem.Thermodynamics.LiebYngvason.ScaledProduct.weightedSum_smul
- FormalChem.Thermodynamics.LiebYngvason.ScaledProduct.weightedSum_ofFamily
- FormalChem.Thermodynamics.LiebYngvason.ScaledProduct.totalScale_ofFamily
- FormalChem.Thermodynamics.LiebYngvason.cancel
- FormalChem.Thermodynamics.LiebYngvason.mem_referenceCut_iff
- FormalChem.Thermodynamics.LiebYngvason.referenceCut_nonempty
- FormalChem.Thermodynamics.LiebYngvason.referenceCut_bddAbove
- FormalChem.Thermodynamics.LiebYngvason.referenceCut_band
- FormalChem.Thermodynamics.LiebYngvason.canonicalEntropy_ref_zero
- FormalChem.Thermodynamics.LiebYngvason.canonicalEntropy_ref_one
- FormalChem.Thermodynamics.LiebYngvason.canonicalEntropy_scaledProduct_iff_prec
- FormalChem.Thermodynamics.LiebYngvason.canonicalEntropy_ofFamily_iff_prec
- FormalChem.Thermodynamics.LiebYngvason.canonicalEntropy_iff_prec
- FormalChem.Thermodynamics.LiebYngvason.canonicalEntropy_affine_unique
- FormalChem.Thermodynamics.LiebYngvason.canonicalEntropy_affine_unique_scaled
```

### `SA-M3-MolecularDynamics-v1`

```yaml
record_id: SA-M3-MolecularDynamics-v1
audit_kind: catalog_entry
entry_id: M3-MolecularDynamics
module: FormalChem/ComputationalChemistry/MolecularDynamics.lean
watched_files:
- FormalChem/ComputationalChemistry/MolecularDynamics.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 086c7b7d619e1ad06ccfa0586fdeb0467392b0fa
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  gemini_4_neon: verified_with_caveats
  gpt_6_2_astra: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 14
audited_declarations:
- FormalChem.ComputationalChemistry.MolecularDynamics.verletStep_eq_explicit
- FormalChem.ComputationalChemistry.MolecularDynamics.verletStep_reversible
- FormalChem.ComputationalChemistry.MolecularDynamics.verletStep_momFlip_symm
- FormalChem.ComputationalChemistry.MolecularDynamics.jacobianPhase_verletStep
- FormalChem.ComputationalChemistry.MolecularDynamics.verletStep_det_eq_one
- FormalChem.ComputationalChemistry.MolecularDynamics.verletStep_symplectic
- FormalChem.ComputationalChemistry.MolecularDynamics.verletStep_preserves_J
- FormalChem.ComputationalChemistry.MolecularDynamics.verletStep_symplectic_of_potential
- FormalChem.ComputationalChemistry.MolecularDynamics.harmonicVerletStep_eq_verletStep
- FormalChem.ComputationalChemistry.MolecularDynamics.harmonicShadowEnergy_step
- FormalChem.ComputationalChemistry.MolecularDynamics.harmonicShadowEnergy_conserved
- FormalChem.ComputationalChemistry.MolecularDynamics.harmonicShadowEnergy_pos_def
- FormalChem.ComputationalChemistry.MolecularDynamics.harmonicEnergy_error_bound_all_time
- FormalChem.ComputationalChemistry.MolecularDynamics.massAssumptions_nonempty
```

### `SA-M3-BeerLambert-v2`

```yaml
record_id: SA-M3-BeerLambert-v2
audit_kind: catalog_entry
entry_id: M3-BeerLambert
module: FormalChem/AnalyticalChemistry/BeerLambert.lean
watched_files:
- FormalChem/AnalyticalChemistry/BeerLambert.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 03d4faae880f00be659f5ba517e4b69e5282e560
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_with_caveats
  gemini_4_neon: verified_with_caveats
verdict: verified_with_caveats
caveats:
- The attenuation coefficient is a constant constitutive input per channel with additive multicomponent absorbance and no
  scattering, fluorescence or nonlinear saturation.
- The inverse problem ranges over all real concentration vectors rather than the nonnegative orthant, and the slab attenuation
  ODE assumes a homogeneous medium with only boundary-face continuity.
provenance:
  independent_of_author: true
  review_commit: 03d4faae880f00be659f5ba517e4b69e5282e560
audited_declarations_count: 15
audited_declarations:
- FormalChem.AnalyticalChemistry.BeerLambert.identifiable_tfae
- FormalChem.AnalyticalChemistry.BeerLambert.leftInvOLS_mul_self
- FormalChem.AnalyticalChemistry.BeerLambert.recoverConc_leftInvOLS
- FormalChem.AnalyticalChemistry.BeerLambert.error_propagation_exact
- FormalChem.AnalyticalChemistry.BeerLambert.error_propagation_bound
- FormalChem.AnalyticalChemistry.BeerLambert.leftInv_gram_pythagoras
- FormalChem.AnalyticalChemistry.BeerLambert.leftInvOLS_gauss_markov_optimal
- FormalChem.AnalyticalChemistry.BeerLambert.leftInvOLS_frobenius_sq_eq
- FormalChem.AnalyticalChemistry.BeerLambert.leftInvOLS_frobenius_le
- FormalChem.AnalyticalChemistry.BeerLambert.leftInvOLS_opNorm_le
- FormalChem.AnalyticalChemistry.BeerLambert.recoverConc_leftInvOLS_min_residual
- FormalChem.AnalyticalChemistry.BeerLambert.recoverConc_leftInvOLS_min_residual_eq_iff
- FormalChem.AnalyticalChemistry.BeerLambert.radiativeAttenuation_unique
- FormalChem.AnalyticalChemistry.BeerLambert.radiativeAttenuation_absorbance
- FormalChem.AnalyticalChemistry.BeerLambert.radiativeAttenuation_recoverConc
```

### `SA-M3-StepGrowth-v1`

```yaml
record_id: SA-M3-StepGrowth-v1
audit_kind: catalog_entry
entry_id: M3-StepGrowth
module: FormalChem/PolymerAndSoftMatter/StepGrowth.lean
watched_files:
- FormalChem/PolymerAndSoftMatter/StepGrowth.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 086c7b7d619e1ad06ccfa0586fdeb0467392b0fa
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  gemini_4_neon: verified_faithful
  gpt_6_2_astra: verified_faithful
verdict: verified_faithful
audited_declarations_count: 31
audited_declarations:
- FormalChem.PolymerAndSoftMatter.StepGrowth.carothersNonStoichDPn_one
- FormalChem.PolymerAndSoftMatter.StepGrowth.carothersNonStoichDPn_denom_pos
- FormalChem.PolymerAndSoftMatter.StepGrowth.carothersNonStoichDPn_ge_one
- FormalChem.PolymerAndSoftMatter.StepGrowth.carothersNonStoichDPn_strictMono_p
- FormalChem.PolymerAndSoftMatter.StepGrowth.carothersDPn_strictMonoOn
- FormalChem.PolymerAndSoftMatter.StepGrowth.carothersNonStoichDPn_strictMono_r
- FormalChem.PolymerAndSoftMatter.StepGrowth.carothersNonStoichDPn_complete_conversion
- FormalChem.PolymerAndSoftMatter.StepGrowth.sfNumber_of_model
- FormalChem.PolymerAndSoftMatter.StepGrowth.hasSum_sfNumber
- FormalChem.PolymerAndSoftMatter.StepGrowth.tsum_sfNumber
- FormalChem.PolymerAndSoftMatter.StepGrowth.tsum_sfNumberAt
- FormalChem.PolymerAndSoftMatter.StepGrowth.hasSum_sfWeight
- FormalChem.PolymerAndSoftMatter.StepGrowth.tsum_sfWeight
- FormalChem.PolymerAndSoftMatter.StepGrowth.sfDPn_eq_carothers
- FormalChem.PolymerAndSoftMatter.StepGrowth.sfDPw_eq
- FormalChem.PolymerAndSoftMatter.StepGrowth.dispersity_eq
- FormalChem.PolymerAndSoftMatter.StepGrowth.dispersity_lt_two
- FormalChem.PolymerAndSoftMatter.StepGrowth.gelPoint_pos
- FormalChem.PolymerAndSoftMatter.StepGrowth.gelPoint_le_half
- FormalChem.PolymerAndSoftMatter.StepGrowth.floryStockmayerDPw_ge_one
- FormalChem.PolymerAndSoftMatter.StepGrowth.floryStockmayerDPw_strictMonoOn
- FormalChem.PolymerAndSoftMatter.StepGrowth.tendsto_floryStockmayerDPw_atTop
- FormalChem.PolymerAndSoftMatter.StepGrowth.carothersNonStoichDPn_of_group_balance
- FormalChem.PolymerAndSoftMatter.StepGrowth.secondOrder_conversion_of_ode
- FormalChem.PolymerAndSoftMatter.StepGrowth.florySmoluchowski_totalChains_ode
- FormalChem.PolymerAndSoftMatter.StepGrowth.florySmoluchowski_masterEq_solution
- FormalChem.PolymerAndSoftMatter.StepGrowth.florySmoluchowski_masterEq_unique
- FormalChem.PolymerAndSoftMatter.StepGrowth.sfNumber_sfWeight_of_masterEq
- FormalChem.PolymerAndSoftMatter.StepGrowth.floryStockmayerDPw_of_branching_expectation
- FormalChem.PolymerAndSoftMatter.StepGrowth.firstPrinciples_stepGrowth_witness
- FormalChem.PolymerAndSoftMatter.StepGrowth.modelAssumptions_nonempty
```

### `SA-M3-QSSA-v1`

```yaml
record_id: SA-M3-QSSA-v1
audit_kind: catalog_entry
entry_id: M3-QSSA
module: FormalChem/Biochemistry/QSSA.lean
watched_files:
- FormalChem/Biochemistry/QSSA.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 086c7b7d619e1ad06ccfa0586fdeb0467392b0fa
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  gemini_4_neon: verified_faithful
  gpt_6_2_astra: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 24
audited_declarations:
- FormalChem.Biochemistry.QSSA.MMParams.K_M_pos
- FormalChem.Biochemistry.QSSA.epsSS_eq_eta_div
- FormalChem.Biochemistry.QSSA.tC_div_tS_eq
- FormalChem.Biochemistry.QSSA.tC_div_tS_le_epsSS
- FormalChem.Biochemistry.QSSA.enzyme_conservation
- FormalChem.Biochemistry.QSSA.substrate_plus_complex_antitone
- FormalChem.Biochemistry.QSSA.substrate_plus_complex_le_initial
- FormalChem.Biochemistry.QSSA.invariant_box_bounds
- FormalChem.Biochemistry.QSSA.cQSS_nonneg
- FormalChem.Biochemistry.QSSA.cQSS_lt_e0
- FormalChem.Biochemistry.QSSA.cQSS_strictMonoOn
- FormalChem.Biochemistry.QSSA.hasDerivAt_cQSS
- FormalChem.Biochemistry.QSSA.cQSS_deriv_le
- FormalChem.Biochemistry.QSSA.cQSS_nullcline
- FormalChem.Biochemistry.QSSA.relaxation_rate_le_mu
- FormalChem.Biochemistry.QSSA.drift_nonneg
- FormalChem.Biochemistry.QSSA.hasDerivWithinAt_qssaResidual
- FormalChem.Biochemistry.QSSA.exp_decay_of_deriv_le_neg_mul
- FormalChem.Biochemistry.QSSA.driftBound_eq
- FormalChem.Biochemistry.QSSA.drift_domination
- FormalChem.Biochemistry.QSSA.qssa_error_bound_of_substrate_floor
- FormalChem.Biochemistry.QSSA.qssa_error_bound_global
- FormalChem.Biochemistry.QSSA.qssa_error_bound_segel_slemrod
- FormalChem.Biochemistry.QSSA.segel_slemrod_drift_term_le
```

### `SA-M3-Separations-v1`

```yaml
record_id: SA-M3-Separations-v1
audit_kind: catalog_entry
entry_id: M3-Separations
module: FormalChem/ChemicalEngineering/Separations.lean
watched_files:
- FormalChem/ChemicalEngineering/Separations.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 086c7b7d619e1ad06ccfa0586fdeb0467392b0fa
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  gemini_4_neon: verified_with_caveats
  gpt_6_2_astra: verified_faithful
verdict: verified_with_caveats
audited_declarations_count: 21
audited_declarations:
- FormalChem.ChemicalEngineering.Separations.fenskeNmin_pos
- FormalChem.ChemicalEngineering.Separations.fenskeNmin_spec
- FormalChem.ChemicalEngineering.Separations.fenskeNmin_strictMono_xD
- FormalChem.ChemicalEngineering.Separations.fenskeNmin_strictAnti_xB
- FormalChem.ChemicalEngineering.Separations.fenskeNmin_strictAnti_alpha
- FormalChem.ChemicalEngineering.Separations.fenskeStages_spec
- FormalChem.ChemicalEngineering.Separations.kremserRecovery_eq_one_sub_inv_sum
- FormalChem.ChemicalEngineering.Separations.kremserRecovery_nonneg
- FormalChem.ChemicalEngineering.Separations.kremserRecovery_lt_one
- FormalChem.ChemicalEngineering.Separations.kremserRecovery_zero_stages
- FormalChem.ChemicalEngineering.Separations.kremserRecovery_unit_factor
- FormalChem.ChemicalEngineering.Separations.kremserRecovery_strictMono_nat
- FormalChem.ChemicalEngineering.Separations.kremserRecovery_strictMono_A
- FormalChem.ChemicalEngineering.Separations.tendsto_kremserRecovery_atTop_one
- FormalChem.ChemicalEngineering.Separations.tendsto_kremserRecovery_atTop_self
- FormalChem.ChemicalEngineering.Separations.atomEconomy_pos
- FormalChem.ChemicalEngineering.Separations.atomEconomy_le_one
- FormalChem.ChemicalEngineering.Separations.eFactor_eq_atomEconomy_inv_sub_one
- FormalChem.ChemicalEngineering.Separations.eFactorActual_sub_eq
- FormalChem.ChemicalEngineering.Separations.eFactorActual_ge
- FormalChem.ChemicalEngineering.Separations.eFactorActual_eq_iff
```

### `SA-M3-SelectionRules-v1`

```yaml
record_id: SA-M3-SelectionRules-v1
audit_kind: catalog_entry
entry_id: M3-SelectionRules
module: FormalChem/SpectroscopyAndPhotochemistry/SelectionRules.lean
watched_files:
- FormalChem/SpectroscopyAndPhotochemistry/SelectionRules.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 086c7b7d619e1ad06ccfa0586fdeb0467392b0fa
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  gemini_4_neon: verified_faithful
  gpt_6_2_astra: verified_faithful
verdict: verified_faithful
audited_declarations_count: 30
audited_declarations:
- FormalChem.SpectroscopyAndPhotochemistry.SelectionRules.projG_apply
- FormalChem.SpectroscopyAndPhotochemistry.SelectionRules.projU_apply
- FormalChem.SpectroscopyAndPhotochemistry.SelectionRules.projG_add_projU
- FormalChem.SpectroscopyAndPhotochemistry.SelectionRules.decomp_gerade_ungerade
- FormalChem.SpectroscopyAndPhotochemistry.SelectionRules.isEvenState_iff_snd_eq_zero
- FormalChem.SpectroscopyAndPhotochemistry.SelectionRules.isOddState_iff_fst_eq_zero
- FormalChem.SpectroscopyAndPhotochemistry.SelectionRules.not_even_and_odd
- FormalChem.SpectroscopyAndPhotochemistry.SelectionRules.projG_idempotent
- FormalChem.SpectroscopyAndPhotochemistry.SelectionRules.projU_idempotent
- FormalChem.SpectroscopyAndPhotochemistry.SelectionRules.invariantBilin_even_odd_eq_zero
- FormalChem.SpectroscopyAndPhotochemistry.SelectionRules.invariantBilin_odd_even_eq_zero
- FormalChem.SpectroscopyAndPhotochemistry.SelectionRules.evenOp_maps_even
- FormalChem.SpectroscopyAndPhotochemistry.SelectionRules.evenOp_maps_odd
- FormalChem.SpectroscopyAndPhotochemistry.SelectionRules.oddOp_flips_parity
- FormalChem.SpectroscopyAndPhotochemistry.SelectionRules.evenOp_couples_same_parity
- FormalChem.SpectroscopyAndPhotochemistry.SelectionRules.oddOp_couples_opposite_parity
- FormalChem.SpectroscopyAndPhotochemistry.SelectionRules.mutualExclusion
- FormalChem.SpectroscopyAndPhotochemistry.SelectionRules.mutualExclusion_example
- FormalChem.SpectroscopyAndPhotochemistry.SelectionRules.example_transition_nonvanishing
- FormalChem.SpectroscopyAndPhotochemistry.SelectionRules.morseSpacing_eq
- FormalChem.SpectroscopyAndPhotochemistry.SelectionRules.morseSpacing_strictAnti
- FormalChem.SpectroscopyAndPhotochemistry.SelectionRules.morseSpacing_pos_iff
- FormalChem.SpectroscopyAndPhotochemistry.SelectionRules.isBoundLevel_zero_iff
- FormalChem.SpectroscopyAndPhotochemistry.SelectionRules.isBoundLevel_iff_vertex
- FormalChem.SpectroscopyAndPhotochemistry.SelectionRules.morseVMax_lt
- FormalChem.SpectroscopyAndPhotochemistry.SelectionRules.birgeSponer_telescope
- FormalChem.SpectroscopyAndPhotochemistry.SelectionRules.morseEnergy_sub_le_dissoc
- FormalChem.SpectroscopyAndPhotochemistry.SelectionRules.morseEnergy_sub_eq_iff
- FormalChem.SpectroscopyAndPhotochemistry.SelectionRules.morseDissocBound_attained_iff
- FormalChem.SpectroscopyAndPhotochemistry.SelectionRules.morse_bound_sum_lt_dissoc
```

### `SA-M3-Photophysics-v1`

```yaml
record_id: SA-M3-Photophysics-v1
audit_kind: catalog_entry
entry_id: M3-Photophysics
module: FormalChem/SpectroscopyAndPhotochemistry/Photophysics.lean
watched_files:
- FormalChem/SpectroscopyAndPhotochemistry/Photophysics.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 086c7b7d619e1ad06ccfa0586fdeb0467392b0fa
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  gemini_4_neon: verified_with_caveats
  gpt_6_2_astra: verified_faithful
verdict: verified_with_caveats
audited_declarations_count: 21
audited_declarations:
- FormalChem.SpectroscopyAndPhotochemistry.Photophysics.phi_total
- FormalChem.SpectroscopyAndPhotochemistry.Photophysics.phi_mem_Icc
- FormalChem.SpectroscopyAndPhotochemistry.Photophysics.phi_radiative_le_one
- FormalChem.SpectroscopyAndPhotochemistry.Photophysics.sternVolmer_intensity
- FormalChem.SpectroscopyAndPhotochemistry.Photophysics.sternVolmer_lifetime
- FormalChem.SpectroscopyAndPhotochemistry.Photophysics.integral_dampedPhase
- FormalChem.SpectroscopyAndPhotochemistry.Photophysics.lorenzAbs_eq_re
- FormalChem.SpectroscopyAndPhotochemistry.Photophysics.lorenzDisp_eq_im
- FormalChem.SpectroscopyAndPhotochemistry.Photophysics.lorenzAbs_pos
- FormalChem.SpectroscopyAndPhotochemistry.Photophysics.lorenzAbs_max
- FormalChem.SpectroscopyAndPhotochemistry.Photophysics.lorenzAbs_half_max_iff
- FormalChem.SpectroscopyAndPhotochemistry.Photophysics.lorenzAbs_fwhm
- FormalChem.SpectroscopyAndPhotochemistry.Photophysics.blochV_denom_pos
- FormalChem.SpectroscopyAndPhotochemistry.Photophysics.blochV_pos
- FormalChem.SpectroscopyAndPhotochemistry.Photophysics.blochSteadyState_exists
- FormalChem.SpectroscopyAndPhotochemistry.Photophysics.blochSteadyState_v_eq
- FormalChem.SpectroscopyAndPhotochemistry.Photophysics.blochSteadyState_unique
- FormalChem.SpectroscopyAndPhotochemistry.Photophysics.blochV_saturated_fwhm
- FormalChem.SpectroscopyAndPhotochemistry.Photophysics.tendsto_blochV_weak_punctured
- FormalChem.SpectroscopyAndPhotochemistry.Photophysics.tendsto_blochV_weak
- FormalChem.SpectroscopyAndPhotochemistry.Photophysics.tendsto_fwhmSat_weak
```

### `SA-M3-AquaticAndPourbaix-v2`

```yaml
record_id: SA-M3-AquaticAndPourbaix-v2
audit_kind: catalog_entry
entry_id: M3-AquaticAndPourbaix
module: FormalChem/EnvironmentalAndGeochemistry/AquaticAndPourbaix.lean
watched_files:
- Chemlib/Electrochemistry/ElectrochemicalPotential.lean
- Chemlib/Electrochemistry/NernstEquation.lean
- Chemlib/Foundations/Premises.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/Thermodynamics/ChemicalEquilibrium.lean
- Chemlib/Thermodynamics/ChemicalPotential.lean
- Chemlib/Thermodynamics/GibbsHelmholtz.lean
- Chemlib/Thermodynamics/MaxwellRelations.lean
- Chemlib/Thermodynamics/OpenThermodynamics.lean
- FormalChem/EnvironmentalAndGeochemistry/AquaticAndPourbaix.lean
- lake-manifest.json
- lean-toolchain
audited_commit: acac4857689624f5072d1f110b5be39605800162
scope: derivation_depth_dual_blind_audit
derived_status: fresh
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_with_caveats
  kimi_k3_1_pro: verified_with_caveats
verdict: verified_with_caveats
caveats:
- Equilibrium predominance uses affine species free energies over a finite nonempty species family with fixed activity corrections,
  selecting the global minimum and ignoring kinetic metastability; domains may be empty, unbounded, or overlap where species
  tie.
- Water-boundary and Pourbaix-line derivations assume ideal chemical potentials, reversible electrochemical balance, and one
  proton per electron; the oxygen boundary reuses the hydrogen-line balance with fixed species contributions absorbed into
  an effective standard potential, and oxygen-above-hydrogen ordering is not proved.
- Carbonate buffering assumes a closed dilute system with unit activity coefficients, positive dissociation constants (physically
  K1 > K2), pure carbonate alkalinity C_T(alpha1 + 2*alpha2) omitting [OH-]-[H+] and borate alkalinity, and fixed positive
  alkalinity for the Revelle derivative.
- 'Some algebraic statements extend beyond the physical domain via totalized division: alpha_crossovers omits positivity guards
  on K1 and K2, waterWindow theorems leave the Nernst slope s0 unconstrained, and revelleFactor_eq_closed is definitional.'
provenance:
  independent_of_author: true
  review_commit: acac4857689624f5072d1f110b5be39605800162
audited_declarations_count: 28
audited_declarations:
- FormalChem.EnvironmentalAndGeochemistry.AquaticAndPourbaix.pourbaix_continuous
- FormalChem.EnvironmentalAndGeochemistry.AquaticAndPourbaix.predominanceDomain_closed
- FormalChem.EnvironmentalAndGeochemistry.AquaticAndPourbaix.predominanceDomain_convex
- FormalChem.EnvironmentalAndGeochemistry.AquaticAndPourbaix.predominanceDomain_cover
- FormalChem.EnvironmentalAndGeochemistry.AquaticAndPourbaix.predominanceDomain_can_be_empty
- FormalChem.EnvironmentalAndGeochemistry.AquaticAndPourbaix.predominanceDomain_unbounded
- FormalChem.EnvironmentalAndGeochemistry.AquaticAndPourbaix.waterWindow_conv
- FormalChem.EnvironmentalAndGeochemistry.AquaticAndPourbaix.waterWindow_width
- FormalChem.EnvironmentalAndGeochemistry.AquaticAndPourbaix.triplePoint_unique
- FormalChem.EnvironmentalAndGeochemistry.AquaticAndPourbaix.triplePoint_stable_requires_global_lowest
- FormalChem.EnvironmentalAndGeochemistry.AquaticAndPourbaix.alpha_pos
- FormalChem.EnvironmentalAndGeochemistry.AquaticAndPourbaix.alpha_sum_one
- FormalChem.EnvironmentalAndGeochemistry.AquaticAndPourbaix.alpha0_strictAnti_pH
- FormalChem.EnvironmentalAndGeochemistry.AquaticAndPourbaix.alpha2_strictMono_pH
- FormalChem.EnvironmentalAndGeochemistry.AquaticAndPourbaix.alpha1_max_iff
- FormalChem.EnvironmentalAndGeochemistry.AquaticAndPourbaix.alpha_crossovers
- FormalChem.EnvironmentalAndGeochemistry.AquaticAndPourbaix.carbAlk_fixedAlkCT
- FormalChem.EnvironmentalAndGeochemistry.AquaticAndPourbaix.fixedAlkCT_hasDerivAt
- FormalChem.EnvironmentalAndGeochemistry.AquaticAndPourbaix.revelleFactor_eq_closed
- FormalChem.EnvironmentalAndGeochemistry.AquaticAndPourbaix.revelleFactor_eq_implicit
- FormalChem.EnvironmentalAndGeochemistry.AquaticAndPourbaix.revelle_gt_one
- FormalChem.EnvironmentalAndGeochemistry.AquaticAndPourbaix.proton_chemicalPotential_pH
- FormalChem.EnvironmentalAndGeochemistry.AquaticAndPourbaix.pourbaixG_of_electrochem_reaction
- FormalChem.EnvironmentalAndGeochemistry.AquaticAndPourbaix.waterBoundary_of_electrochem_balance
- FormalChem.EnvironmentalAndGeochemistry.AquaticAndPourbaix.waterBoundary_EO2_of_electrochem_balance
- FormalChem.EnvironmentalAndGeochemistry.AquaticAndPourbaix.predominance_boundary_of_equal_gibbs
- FormalChem.EnvironmentalAndGeochemistry.AquaticAndPourbaix.bjerrum_of_dissociation_equilibria
- FormalChem.EnvironmentalAndGeochemistry.AquaticAndPourbaix.dissociation_of_chemicalPotential_eq
```

### `SA-M3-AtmosphericAndBoxModels-v1`

```yaml
record_id: SA-M3-AtmosphericAndBoxModels-v1
audit_kind: catalog_entry
entry_id: M3-AtmosphericAndBoxModels
module: FormalChem/EnvironmentalAndGeochemistry/AtmosphericAndBoxModels.lean
watched_files:
- FormalChem/EnvironmentalAndGeochemistry/AtmosphericAndBoxModels.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 086c7b7d619e1ad06ccfa0586fdeb0467392b0fa
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  gemini_4_neon: verified_with_caveats
  gpt_6_2_astra: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 23
audited_declarations:
- FormalChem.EnvironmentalAndGeochemistry.AtmosphericAndBoxModels.leightonO3_pos
- FormalChem.EnvironmentalAndGeochemistry.AtmosphericAndBoxModels.leightonO3_steady
- FormalChem.EnvironmentalAndGeochemistry.AtmosphericAndBoxModels.leightonO3_strictMono_J
- FormalChem.EnvironmentalAndGeochemistry.AtmosphericAndBoxModels.leightonO3_strictAnti_k
- FormalChem.EnvironmentalAndGeochemistry.AtmosphericAndBoxModels.leightonO3_strictAnti_NO
- FormalChem.EnvironmentalAndGeochemistry.AtmosphericAndBoxModels.chapmanResidual_unique_pos_root
- FormalChem.EnvironmentalAndGeochemistry.AtmosphericAndBoxModels.chapmanPosRoot_pos
- FormalChem.EnvironmentalAndGeochemistry.AtmosphericAndBoxModels.chapmanSteady_existsUnique
- FormalChem.EnvironmentalAndGeochemistry.AtmosphericAndBoxModels.chapmanO3_sq
- FormalChem.EnvironmentalAndGeochemistry.AtmosphericAndBoxModels.chapmanO3_sq_bracket
- FormalChem.EnvironmentalAndGeochemistry.AtmosphericAndBoxModels.chapmanO3_error
- FormalChem.EnvironmentalAndGeochemistry.AtmosphericAndBoxModels.chapmanO3_strictMono_J2
- FormalChem.EnvironmentalAndGeochemistry.AtmosphericAndBoxModels.chapmanO3_strictAnti_J3
- FormalChem.EnvironmentalAndGeochemistry.AtmosphericAndBoxModels.zmatrix_comparison
- FormalChem.EnvironmentalAndGeochemistry.AtmosphericAndBoxModels.negBoxA_inv_nonneg
- FormalChem.EnvironmentalAndGeochemistry.AtmosphericAndBoxModels.steadyState_solves
- FormalChem.EnvironmentalAndGeochemistry.AtmosphericAndBoxModels.steadyState_unique
- FormalChem.EnvironmentalAndGeochemistry.AtmosphericAndBoxModels.steadyState_eq_zero_of_inflow_zero
- FormalChem.EnvironmentalAndGeochemistry.AtmosphericAndBoxModels.steadyState_nonneg
- FormalChem.EnvironmentalAndGeochemistry.AtmosphericAndBoxModels.steadyState_pos
- FormalChem.EnvironmentalAndGeochemistry.AtmosphericAndBoxModels.steadyState_massBalance
- FormalChem.EnvironmentalAndGeochemistry.AtmosphericAndBoxModels.littleLaw
- FormalChem.EnvironmentalAndGeochemistry.AtmosphericAndBoxModels.residenceTime_pos
```

### `SA-M3-Stereochemistry-v5`

```yaml
record_id: SA-M3-Stereochemistry-v5
audit_kind: catalog_entry
entry_id: M3-Stereochemistry
module: FormalChem/Structure/Stereochemistry.lean
watched_files:
- Chemlib/Structure/TetrahedralChirality.lean
- FormalChem/Structure/Stereochemistry.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 6197494bc4f8f7d0c61b9090180d719767f46f8c
scope: v0.13.0 in-place deduplication / hygiene refresh after chemlib v0.13.0 migration
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_with_caveats
  kimi_k3_1_pro: verified_faithful
verdict: verified_with_caveats
caveats:
- The geometry models a single rigid four-site tetrahedral centre; multicentre diastereomers and meso compounds, bond relaxation,
  and full molecular point-group classification are outside scope.
- meso_example is a one-centre improper-symmetry witness rather than an IUPAC multicentre meso compound, and reflection theorems
  assume only det S = -1 rather than orthogonality; orbit-stabilizer results act on abstract Fin 4 sites.
- The four new Chemlib bridge theorems (orientMat_eq_chemlib, orient_eq_chemlib, diffDet_eq_chemlib, achiral_of_duplicate_ligand_label_bridge)
  are definitional aliases or direct delegation to Chemlib.Structure.TetrahedralChirality and do not construct an orthogonal
  improper spatial symmetry.
- Removal of the global attribute [simp] TetrahedralChirality.diffDet changes simplifier behavior for any external importer
  relying on implicit diffDet unfolding; all in-repository callers now unfold TetrahedralChirality.diffDet explicitly.
provenance:
  independent_of_author: true
  review_commit: 6197494bc4f8f7d0c61b9090180d719767f46f8c
audited_declarations_count: 16
audited_declarations:
- FormalChem.Structure.Stereochemistry.orient_perm
- FormalChem.Structure.Stereochemistry.orient_eq_diffDet
- FormalChem.Structure.Stereochemistry.orient_reflection
- FormalChem.Structure.Stereochemistry.orient_perm_iff_even
- FormalChem.Structure.Stereochemistry.chiralSign_wellDefined
- FormalChem.Structure.Stereochemistry.achiral_even_is_planar
- FormalChem.Structure.Stereochemistry.meso_example
- FormalChem.Structure.Stereochemistry.orient_eq_zero_of_affine_dependent
- FormalChem.Structure.Stereochemistry.orbit_stabilizer_general
- FormalChem.Structure.Stereochemistry.orbit_stabilizer_label_preserving
- FormalChem.Structure.Stereochemistry.orbit_stabilizer
- FormalChem.Structure.Stereochemistry.stabilizer_card
- FormalChem.Structure.Stereochemistry.orientMat_eq_chemlib
- FormalChem.Structure.Stereochemistry.orient_eq_chemlib
- FormalChem.Structure.Stereochemistry.diffDet_eq_chemlib
- FormalChem.Structure.Stereochemistry.achiral_of_duplicate_ligand_label_bridge
```

### `SA-M3-HohenbergKohnAndHuckel-v2`

```yaml
record_id: SA-M3-HohenbergKohnAndHuckel-v2
audit_kind: catalog_entry
entry_id: M3-HohenbergKohnAndHuckel
module: FormalChem/QuantumChemistry/HohenbergKohnAndHuckel.lean
watched_files:
- FormalChem/QuantumChemistry/HohenbergKohnAndHuckel.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 895d2657a9fece609ddbc9538e61ad7b2027a695
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  gemini_4_neon: verified_with_caveats
  gpt_6_2_astra: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 16
audited_declarations:
- FormalChem.QuantumChemistry.HohenbergKohnAndHuckel.hk_first
- FormalChem.QuantumChemistry.HohenbergKohnAndHuckel.hk_first_const
- FormalChem.QuantumChemistry.HohenbergKohnAndHuckel.hk_counterexample
- FormalChem.QuantumChemistry.HohenbergKohnAndHuckel.hk_second
- FormalChem.QuantumChemistry.HohenbergKohnAndHuckel.twoSiteN1_strictAnti
- FormalChem.QuantumChemistry.HohenbergKohnAndHuckel.twoSite_density_injective
- FormalChem.QuantumChemistry.HohenbergKohnAndHuckel.twoSite_degenerate
- FormalChem.QuantumChemistry.HohenbergKohnAndHuckel.twoSiteN1_ground_density
- FormalChem.QuantumChemistry.HohenbergKohnAndHuckel.hueckel_eigen
- FormalChem.QuantumChemistry.HohenbergKohnAndHuckel.hueckelCoeff_zero
- FormalChem.QuantumChemistry.HohenbergKohnAndHuckel.hueckel_pairing
- FormalChem.QuantumChemistry.HohenbergKohnAndHuckel.hueckel_cos_sum_zero
- FormalChem.QuantumChemistry.HohenbergKohnAndHuckel.hueckel_trace
- FormalChem.QuantumChemistry.HohenbergKohnAndHuckel.hueckelEnergy_not_const
- FormalChem.QuantumChemistry.HohenbergKohnAndHuckel.hueckel_totalPiEnergy
- FormalChem.QuantumChemistry.HohenbergKohnAndHuckel.openChain_eigen
```

### `SA-M3-Crystallography-v1`

```yaml
record_id: SA-M3-Crystallography-v1
audit_kind: catalog_entry
entry_id: M3-Crystallography
module: FormalChem/MaterialsAndSolidState/Crystallography.lean
watched_files:
- FormalChem/MaterialsAndSolidState/Crystallography.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 086c7b7d619e1ad06ccfa0586fdeb0467392b0fa
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  gemini_4_neon: verified_with_caveats
  gpt_6_2_astra: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 9
audited_declarations:
- FormalChem.MaterialsAndSolidState.Crystallography.reciprocal_biorthogonal
- FormalChem.MaterialsAndSolidState.Crystallography.det_reciprocal
- FormalChem.MaterialsAndSolidState.Crystallography.volume_product
- FormalChem.MaterialsAndSolidState.Crystallography.dSpacing_pos
- FormalChem.MaterialsAndSolidState.Crystallography.bragg_iff_laue
- FormalChem.MaterialsAndSolidState.Crystallography.laue_phase
- FormalChem.MaterialsAndSolidState.Crystallography.dSpacing_neg
- FormalChem.MaterialsAndSolidState.Crystallography.dSpacing_scale
- FormalChem.MaterialsAndSolidState.Crystallography.dSpacing_cubic_110
```

### `SA-M3-BandTheory-v3`

```yaml
record_id: SA-M3-BandTheory-v3
audit_kind: catalog_entry
entry_id: M3-BandTheory
module: FormalChem/MaterialsAndSolidState/BandTheory.lean
watched_files:
- FormalChem/MaterialsAndSolidState/BandTheory.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 03d4faae880f00be659f5ba517e4b69e5282e560
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_with_caveats
  gemini_4_neon: verified_with_caveats
verdict: verified_with_caveats
caveats:
- One orbital per site with real nearest-neighbour hopping and no interactions or spin-orbit coupling; the lattice Hamiltonian
  acts pointwise on Z-indexed sequences without a Hilbert-space or self-adjointness framework.
- Dimerization amplitudes remain free parameters and the SSH gap compares branches at equal wave vector; at a band touching
  the Bloch dimer ansatz vanishes and a nonzero eigenstate is supplied separately by a single-sublattice vector.
provenance:
  independent_of_author: true
  review_commit: 03d4faae880f00be659f5ba517e4b69e5282e560
audited_declarations_count: 21
audited_declarations:
- FormalChem.MaterialsAndSolidState.BandTheory.disp_periodic
- FormalChem.MaterialsAndSolidState.BandTheory.disp_even
- FormalChem.MaterialsAndSolidState.BandTheory.dispDeriv_hasDerivAt
- FormalChem.MaterialsAndSolidState.BandTheory.dispCurv_hasDerivAt
- FormalChem.MaterialsAndSolidState.BandTheory.disp_second_deriv
- FormalChem.MaterialsAndSolidState.BandTheory.groupVel_zero_center
- FormalChem.MaterialsAndSolidState.BandTheory.groupVel_zero_boundary
- FormalChem.MaterialsAndSolidState.BandTheory.curv_bottom_pos
- FormalChem.MaterialsAndSolidState.BandTheory.curv_top_neg
- FormalChem.MaterialsAndSolidState.BandTheory.curv_eq_zero_iff
- FormalChem.MaterialsAndSolidState.BandTheory.sshBranchSq_nonneg
- FormalChem.MaterialsAndSolidState.BandTheory.sshGap_ge
- FormalChem.MaterialsAndSolidState.BandTheory.ssh_gap_global
- FormalChem.MaterialsAndSolidState.BandTheory.ssh_gap_opposite_sign
- FormalChem.MaterialsAndSolidState.BandTheory.peierls_gap
- FormalChem.MaterialsAndSolidState.BandTheory.sshGap_zero_iff
- FormalChem.MaterialsAndSolidState.BandTheory.tbHamiltonian_bloch_eigenstate
- FormalChem.MaterialsAndSolidState.BandTheory.sshCoupling_normSq_eq
- FormalChem.MaterialsAndSolidState.BandTheory.sshHamiltonian_bloch_sq
- FormalChem.MaterialsAndSolidState.BandTheory.sshHamiltonian_bloch_eigenstates
- FormalChem.MaterialsAndSolidState.BandTheory.sshGap_bloch_eigenvalues
```

### `SA-M3-AromaticityAndPericyclic-v1`

```yaml
record_id: SA-M3-AromaticityAndPericyclic-v1
audit_kind: catalog_entry
entry_id: M3-AromaticityAndPericyclic
module: FormalChem/OrganicAndInorganic/AromaticityAndPericyclic.lean
watched_files:
- FormalChem/OrganicAndInorganic/AromaticityAndPericyclic.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 086c7b7d619e1ad06ccfa0586fdeb0467392b0fa
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  gemini_4_neon: verified_with_caveats
  gpt_6_2_astra: verified_faithful
verdict: verified_with_caveats
audited_declarations_count: 10
audited_declarations:
- FormalChem.OrganicAndInorganic.AromaticityAndPericyclic.orb_lt_alpha_iff
- FormalChem.OrganicAndInorganic.AromaticityAndPericyclic.closedShellSet_eq_lowEnergy
- FormalChem.OrganicAndInorganic.AromaticityAndPericyclic.annulene_4n2
- FormalChem.OrganicAndInorganic.AromaticityAndPericyclic.annulene_4n2_gap
- FormalChem.OrganicAndInorganic.AromaticityAndPericyclic.annulene_4n_degenerate
- FormalChem.OrganicAndInorganic.AromaticityAndPericyclic.annulene_4n_bondingCount
- FormalChem.OrganicAndInorganic.AromaticityAndPericyclic.mirror_parity
- FormalChem.OrganicAndInorganic.AromaticityAndPericyclic.wh_thermal
- FormalChem.OrganicAndInorganic.AromaticityAndPericyclic.wh_photochemical
- FormalChem.OrganicAndInorganic.AromaticityAndPericyclic.wh_dichotomy
```

### `SA-M3-CoordinationChemistry-v3`

```yaml
record_id: SA-M3-CoordinationChemistry-v3
audit_kind: catalog_entry
entry_id: M3-CoordinationChemistry
module: FormalChem/OrganicAndInorganic/CoordinationChemistry.lean
watched_files:
- FormalChem/OrganicAndInorganic/CoordinationChemistry.lean
- lake-manifest.json
- lean-toolchain
audited_commit: e69c38e1d45711e2d9b4be4c88878a2c06458935
scope: Wave C L1 -> L2 model-derived upgrade and full-module dual-blind semantic audit (23 declarations)
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_with_caveats
  deepseek_v4_1_flash: verified_with_caveats
verdict: verified_with_caveats
caveats:
- Crystal-field splitting gaps Delta, Delta_t, pairing energy P, and spin-state degeneracies remain empirical inputs; Racah
  parameters, covalency, spin-orbit coupling, and Jahn-Teller distortions are excluded.
- The spin-crossover fraction models a two-state canonical ensemble with temperature-independent energies and degeneracies
  and no cooperative intermolecular interactions; positive transition temperature requires E_LS < E_HS and g_LS < g_HS.
provenance:
  independent_of_author: true
  review_commit: e69c38e1d45711e2d9b4be4c88878a2c06458935
audited_declarations_count: 23
audited_declarations:
- FormalChem.OrganicAndInorganic.CoordinationChemistry.barycenter_oct
- FormalChem.OrganicAndInorganic.CoordinationChemistry.barycenter_tet
- FormalChem.OrganicAndInorganic.CoordinationChemistry.barycenter_general
- FormalChem.OrganicAndInorganic.CoordinationChemistry.cfseO_eq
- FormalChem.OrganicAndInorganic.CoordinationChemistry.hsOcc_values
- FormalChem.OrganicAndInorganic.CoordinationChemistry.hsOcc_capacity
- FormalChem.OrganicAndInorganic.CoordinationChemistry.crossover_d4
- FormalChem.OrganicAndInorganic.CoordinationChemistry.crossover_d5
- FormalChem.OrganicAndInorganic.CoordinationChemistry.crossover_d6
- FormalChem.OrganicAndInorganic.CoordinationChemistry.crossover_d7
- FormalChem.OrganicAndInorganic.CoordinationChemistry.cfseHS_extremum
- FormalChem.OrganicAndInorganic.CoordinationChemistry.cfseLS_extremum
- FormalChem.OrganicAndInorganic.CoordinationChemistry.eighteen_electron
- FormalChem.OrganicAndInorganic.CoordinationChemistry.no_eighteen_of_odd
- FormalChem.OrganicAndInorganic.CoordinationChemistry.crossover_exists_iff
- FormalChem.OrganicAndInorganic.CoordinationChemistry.octCrystalField_trace
- FormalChem.OrganicAndInorganic.CoordinationChemistry.tetCrystalField_trace
- FormalChem.OrganicAndInorganic.CoordinationChemistry.octahedral_levels_unique
- FormalChem.OrganicAndInorganic.CoordinationChemistry.tetrahedral_levels_unique
- FormalChem.OrganicAndInorganic.CoordinationChemistry.spinCrossover_half_iff
- FormalChem.OrganicAndInorganic.CoordinationChemistry.spinCrossover_strictMono
- FormalChem.OrganicAndInorganic.CoordinationChemistry.spinCrossover_tendsto_lowT
- FormalChem.OrganicAndInorganic.CoordinationChemistry.spinCrossover_tendsto_highT
```

### `SA-M4-W1-SolubilityProductPrecipitation-v2`

```yaml
record_id: SA-M4-W1-SolubilityProductPrecipitation-v2
audit_kind: catalog_entry
entry_id: M4-W1-SolubilityProductPrecipitation
module: FormalChem/AnalyticalChemistry/SolubilityProductPrecipitation.lean
watched_files:
- Chemlib/Kinetics/MassAction.lean
- Chemlib/Kinetics/Network.lean
- Chemlib/Meta/SimpSets.lean
- FormalChem/AnalyticalChemistry/SolubilityProductPrecipitation.lean
- lake-manifest.json
- lean-toolchain
audited_commit: e883850d8250613acd4739dcafac80f76fbf6a98
scope: Wave A boilerplate ModelAssumptions retirement full-module dual-blind re-audit (22 declarations)
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_faithful
  deepseek_v4_1_flash: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  independent_of_author: true
  review_commit: e883850d8250613acd4739dcafac80f76fbf6a98
audited_declarations_count: 22
audited_declarations:
- FormalChem.AnalyticalChemistry.SolubilityProductPrecipitation.molarSolubility_rpow
- FormalChem.AnalyticalChemistry.SolubilityProductPrecipitation.molarSolubility_pos
- FormalChem.AnalyticalChemistry.SolubilityProductPrecipitation.molarSolubility_unique
- FormalChem.AnalyticalChemistry.SolubilityProductPrecipitation.ionProduct_eq
- FormalChem.AnalyticalChemistry.SolubilityProductPrecipitation.solubilityOneOne_pos
- FormalChem.AnalyticalChemistry.SolubilityProductPrecipitation.solubilityOneOne_eq_iff
- FormalChem.AnalyticalChemistry.SolubilityProductPrecipitation.solubilityOneOne_strictAntiOn
- FormalChem.AnalyticalChemistry.SolubilityProductPrecipitation.solubilityOneOne_strictConvexOn
- FormalChem.AnalyticalChemistry.SolubilityProductPrecipitation.solubilityOneOne_tendsto_zero
- FormalChem.AnalyticalChemistry.SolubilityProductPrecipitation.solubilityOneOne_at_zero
- FormalChem.AnalyticalChemistry.SolubilityProductPrecipitation.residualFraction_lt_one
- FormalChem.AnalyticalChemistry.SolubilityProductPrecipitation.separationCriterion_necessary
- FormalChem.AnalyticalChemistry.SolubilityProductPrecipitation.separationCriterion_sufficient
- FormalChem.AnalyticalChemistry.SolubilityProductPrecipitation.commonIon_strictAnti_general
- FormalChem.AnalyticalChemistry.SolubilityProductPrecipitation.commonIon_strictConvex_general
- FormalChem.AnalyticalChemistry.SolubilityProductPrecipitation.dissolutionNetwork_detailedBalance_iff
- FormalChem.AnalyticalChemistry.SolubilityProductPrecipitation.ksp_of_chemicalPotential_equilibrium
- FormalChem.AnalyticalChemistry.SolubilityProductPrecipitation.molarSolubility_of_dissolution_equilibrium
- FormalChem.AnalyticalChemistry.SolubilityProductPrecipitation.solubilityOneOne_of_commonIon_equilibrium
- FormalChem.AnalyticalChemistry.SolubilityProductPrecipitation.existsUnique_commonIon_solubility
- FormalChem.AnalyticalChemistry.SolubilityProductPrecipitation.selectivePrecipitation_of_gibbs_driving_forces
- FormalChem.AnalyticalChemistry.SolubilityProductPrecipitation.firstPrinciples_solubility_witness
```

### `SA-M4-W1-HaldaneRelationReversibleKinetics-v3`

```yaml
record_id: SA-M4-W1-HaldaneRelationReversibleKinetics-v3
audit_kind: catalog_entry
entry_id: M4-W1-HaldaneRelationReversibleKinetics
module: FormalChem/Biochemistry/HaldaneRelationReversibleKinetics.lean
watched_files:
- Chemlib/Dynamics/DetailedBalance.lean
- Chemlib/Dynamics/Flow.lean
- Chemlib/Dynamics/LinearSystems.lean
- Chemlib/Foundations/PerronFrobenius.lean
- Chemlib/Foundations/Premises.lean
- Chemlib/Kinetics/ArrheniusLaw.lean
- Chemlib/Kinetics/DetailedBalance.lean
- Chemlib/Kinetics/EquilibriumFromKinetics.lean
- Chemlib/Kinetics/FirstOrderRateLaws.lean
- Chemlib/Kinetics/MassAction.lean
- Chemlib/Kinetics/Network.lean
- Chemlib/Kinetics/ReversibleFirstOrder.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/StatisticalMechanics/Equipartition.lean
- Chemlib/Thermodynamics/ChemicalEquilibrium.lean
- Chemlib/Thermodynamics/ChemicalPotential.lean
- Chemlib/Thermodynamics/GibbsHelmholtz.lean
- Chemlib/Thermodynamics/MaxwellRelations.lean
- Chemlib/Thermodynamics/OpenThermodynamics.lean
- FormalChem/Biochemistry/HaldaneRelationReversibleKinetics.lean
- lake-manifest.json
- lean-toolchain
audited_commit: e883850d8250613acd4739dcafac80f76fbf6a98
scope: Wave A boilerplate ModelAssumptions retirement full-module dual-blind re-audit (22 declarations)
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_faithful
  deepseek_v4_1_flash: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  independent_of_author: true
  review_commit: e883850d8250613acd4739dcafac80f76fbf6a98
audited_declarations_count: 22
audited_declarations:
- FormalChem.Biochemistry.HaldaneRelationReversibleKinetics.rateLaw_eq_ratio
- FormalChem.Biochemistry.HaldaneRelationReversibleKinetics.denominator_pos
- FormalChem.Biochemistry.HaldaneRelationReversibleKinetics.reversibleRate_eq_zero_iff
- FormalChem.Biochemistry.HaldaneRelationReversibleKinetics.equilibriumRatio_pos
- FormalChem.Biochemistry.HaldaneRelationReversibleKinetics.haldane_relation
- FormalChem.Biochemistry.HaldaneRelationReversibleKinetics.detailedBalance_forces_Keq
- FormalChem.Biochemistry.HaldaneRelationReversibleKinetics.haldane_necessary
- FormalChem.Biochemistry.HaldaneRelationReversibleKinetics.rate_strictMonoOn_S
- FormalChem.Biochemistry.HaldaneRelationReversibleKinetics.rate_strictAntiOn_P
- FormalChem.Biochemistry.HaldaneRelationReversibleKinetics.rate_le_Vf
- FormalChem.Biochemistry.HaldaneRelationReversibleKinetics.rate_scale_invariant
- FormalChem.Biochemistry.HaldaneRelationReversibleKinetics.haldane_reverse
- FormalChem.Biochemistry.HaldaneRelationReversibleKinetics.rate_sign_iff_below_equilibrium
- FormalChem.Biochemistry.HaldaneRelationReversibleKinetics.rate_eq_zero_iff_product_ratio
- FormalChem.Biochemistry.HaldaneRelationReversibleKinetics.specificity_pos
- FormalChem.Biochemistry.HaldaneRelationReversibleKinetics.enzymeNetwork_enzyme_conservation
- FormalChem.Biochemistry.HaldaneRelationReversibleKinetics.enzymeNetwork_detailedBalance_forces_haldane
- FormalChem.Biochemistry.HaldaneRelationReversibleKinetics.reversibleRate_of_massAction_qssa
- FormalChem.Biochemistry.HaldaneRelationReversibleKinetics.haldane_of_zero_qssa_flux
- FormalChem.Biochemistry.HaldaneRelationReversibleKinetics.qssa_entropyProduction_nonneg
- FormalChem.Biochemistry.HaldaneRelationReversibleKinetics.haldane_of_chemicalPotential_balance
- FormalChem.Biochemistry.HaldaneRelationReversibleKinetics.firstPrinciples_haldane_witness
```

### `SA-M4-W2-CrystalPacking-v2`

```yaml
record_id: SA-M4-W2-CrystalPacking-v2
audit_kind: catalog_entry
entry_id: M4-W2-CrystalPacking
module: FormalChem/MaterialsAndSolidState/CrystalPacking.lean
watched_files:
- FormalChem/MaterialsAndSolidState/CrystalPacking.lean
- lake-manifest.json
- lean-toolchain
audited_commit: e883850d8250613acd4739dcafac80f76fbf6a98
scope: Wave A boilerplate ModelAssumptions retirement full-module dual-blind re-audit (15 declarations)
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_faithful
  deepseek_v4_1_flash: verified_with_caveats
verdict: verified_with_caveats
caveats:
- Sphere counts (1, 2, and 4 per conventional cell) and contact lengths are stipulated for ideal SC, BCC, and FCC cells rather
  than derived from 3D atomic coordinates and non-overlap constraints; HCP and global optimality are excluded.
provenance:
  independent_of_author: true
  review_commit: e883850d8250613acd4739dcafac80f76fbf6a98
audited_declarations_count: 15
audited_declarations:
- FormalChem.MaterialsAndSolidState.CrystalPacking.packingFraction_pos
- FormalChem.MaterialsAndSolidState.CrystalPacking.simpleCubic_contact
- FormalChem.MaterialsAndSolidState.CrystalPacking.bodyCentred_contact
- FormalChem.MaterialsAndSolidState.CrystalPacking.faceCentred_contact
- FormalChem.MaterialsAndSolidState.CrystalPacking.simpleCubic_packing
- FormalChem.MaterialsAndSolidState.CrystalPacking.bodyCentred_packing
- FormalChem.MaterialsAndSolidState.CrystalPacking.faceCentred_packing
- FormalChem.MaterialsAndSolidState.CrystalPacking.simpleCubic_lt_bodyCentred
- FormalChem.MaterialsAndSolidState.CrystalPacking.bodyCentred_lt_faceCentred
- FormalChem.MaterialsAndSolidState.CrystalPacking.simpleCubic_lt_faceCentred
- FormalChem.MaterialsAndSolidState.CrystalPacking.faceCentred_greatest
- FormalChem.MaterialsAndSolidState.CrystalPacking.simpleCubic_least
- FormalChem.MaterialsAndSolidState.CrystalPacking.faceCentred_lt_one
- FormalChem.MaterialsAndSolidState.CrystalPacking.packing_ratio_bodyCentred_simpleCubic
- FormalChem.MaterialsAndSolidState.CrystalPacking.packing_ratio_faceCentred_simpleCubic
```

### `SA-M4-W2-ConformationalAveraging-v4`

```yaml
record_id: SA-M4-W2-ConformationalAveraging-v4
audit_kind: catalog_entry
entry_id: M4-W2-ConformationalAveraging
module: FormalChem/ComputationalChemistry/ConformationalAveraging.lean
watched_files:
- Chemlib/StatisticalMechanics/FinsetEnsemble.lean
- Chemlib/StatisticalMechanics/MicrocanonicalEnsemble.lean
- FormalChem/ComputationalChemistry/ConformationalAveraging.lean
- lake-manifest.json
- lean-toolchain
audited_commit: e883850d8250613acd4739dcafac80f76fbf6a98
scope: Wave A boilerplate ModelAssumptions retirement full-module dual-blind re-audit (18 declarations)
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_faithful
  deepseek_v4_1_flash: verified_with_caveats
verdict: verified_with_caveats
caveats:
- Models a finite ensemble of fixed-geometry conformers at fixed temperature, excluding intra-basin conformational entropy
  and inter-conformer coupling; physical interpretation requires positive kT as stated in the free-energy theorems.
provenance:
  independent_of_author: true
  review_commit: e883850d8250613acd4739dcafac80f76fbf6a98
audited_declarations_count: 18
audited_declarations:
- FormalChem.ComputationalChemistry.ConformationalAveraging.weight_pos
- FormalChem.ComputationalChemistry.ConformationalAveraging.weight_ratio
- FormalChem.ComputationalChemistry.ConformationalAveraging.weights_sum_one
- FormalChem.ComputationalChemistry.ConformationalAveraging.average_bounds
- FormalChem.ComputationalChemistry.ConformationalAveraging.average_const
- FormalChem.ComputationalChemistry.ConformationalAveraging.partition_pos
- FormalChem.ComputationalChemistry.ConformationalAveraging.partition_ge_lowest
- FormalChem.ComputationalChemistry.ConformationalAveraging.freeEnergy_le_energy
- FormalChem.ComputationalChemistry.ConformationalAveraging.freeEnergy_ge_min
- FormalChem.ComputationalChemistry.ConformationalAveraging.freeEnergy_shift
- FormalChem.ComputationalChemistry.ConformationalAveraging.partition_shift
- FormalChem.ComputationalChemistry.ConformationalAveraging.weight_le_of_energy_le
- FormalChem.ComputationalChemistry.ConformationalAveraging.partition_antitone
- FormalChem.ComputationalChemistry.ConformationalAveraging.gap_decay
- FormalChem.ComputationalChemistry.ConformationalAveraging.average_highEnergy_contribution
- FormalChem.ComputationalChemistry.ConformationalAveraging.weight_lt_one_of_pos
- FormalChem.ComputationalChemistry.ConformationalAveraging.partition_le_card_mul
- FormalChem.ComputationalChemistry.ConformationalAveraging.average_shift
```

### `SA-M4-W2-IsotopeMixing-v3`

```yaml
record_id: SA-M4-W2-IsotopeMixing-v3
audit_kind: catalog_entry
entry_id: M4-W2-IsotopeMixing
module: FormalChem/EnvironmentalAndGeochemistry/IsotopeMixing.lean
watched_files:
- Chemlib/Foundations/Stoichiometry.lean
- FormalChem/EnvironmentalAndGeochemistry/IsotopeMixing.lean
- lake-manifest.json
- lean-toolchain
audited_commit: e883850d8250613acd4739dcafac80f76fbf6a98
scope: Wave A boilerplate ModelAssumptions retirement full-module dual-blind re-audit (16 declarations)
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_faithful
  deepseek_v4_1_flash: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  independent_of_author: true
  review_commit: e883850d8250613acd4739dcafac80f76fbf6a98
audited_declarations_count: 16
audited_declarations:
- FormalChem.EnvironmentalAndGeochemistry.IsotopeMixing.delta_affine
- FormalChem.EnvironmentalAndGeochemistry.IsotopeMixing.delta_affine_decomposition
- FormalChem.EnvironmentalAndGeochemistry.IsotopeMixing.delta_zero
- FormalChem.EnvironmentalAndGeochemistry.IsotopeMixing.delta_strictMono
- FormalChem.EnvironmentalAndGeochemistry.IsotopeMixing.mix_zero
- FormalChem.EnvironmentalAndGeochemistry.IsotopeMixing.mix_one
- FormalChem.EnvironmentalAndGeochemistry.IsotopeMixing.mix_pos
- FormalChem.EnvironmentalAndGeochemistry.IsotopeMixing.mixtureAmounts_mem_compatClass
- FormalChem.EnvironmentalAndGeochemistry.IsotopeMixing.total_amount_conserved
- FormalChem.EnvironmentalAndGeochemistry.IsotopeMixing.mixture_ratio_eq_mix
- FormalChem.EnvironmentalAndGeochemistry.IsotopeMixing.effectiveFraction_eq_q
- FormalChem.EnvironmentalAndGeochemistry.IsotopeMixing.effectiveFraction_sub
- FormalChem.EnvironmentalAndGeochemistry.IsotopeMixing.delta_mixture_exact
- FormalChem.EnvironmentalAndGeochemistry.IsotopeMixing.two_isotope_collinear
- FormalChem.EnvironmentalAndGeochemistry.IsotopeMixing.fraction_from_delta
- FormalChem.EnvironmentalAndGeochemistry.IsotopeMixing.mix_idem
```

### `SA-M4-W2-SedimentationEquilibrium-v4`

```yaml
record_id: SA-M4-W2-SedimentationEquilibrium-v4
audit_kind: catalog_entry
entry_id: M4-W2-SedimentationEquilibrium
module: FormalChem/PolymerAndSoftMatter/SedimentationEquilibrium.lean
watched_files:
- Chemlib/Foundations/Premises.lean
- Chemlib/PolymerAndSoftMatter/StokesEinstein.lean
- Chemlib/StatisticalMechanics/Equipartition.lean
- Chemlib/StatisticalMechanics/RandomWalkDiffusion.lean
- FormalChem/PolymerAndSoftMatter/SedimentationEquilibrium.lean
- lake-manifest.json
- lean-toolchain
audited_commit: e883850d8250613acd4739dcafac80f76fbf6a98
scope: Wave A boilerplate ModelAssumptions retirement full-module dual-blind re-audit (25 declarations)
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_faithful
  kimi_k3_1_pro: verified_with_caveats
verdict: verified_with_caveats
caveats:
- Free-energy minimization and uniqueness are proved among strictly positive site densities; boundary profiles with zero occupancy
  at any lattice site lie outside those two theorems.
provenance:
  independent_of_author: true
  review_commit: e883850d8250613acd4739dcafac80f76fbf6a98
audited_declarations_count: 25
audited_declarations:
- FormalChem.PolymerAndSoftMatter.SedimentationEquilibrium.profile_pos
- FormalChem.PolymerAndSoftMatter.SedimentationEquilibrium.profile_zero
- FormalChem.PolymerAndSoftMatter.SedimentationEquilibrium.profile_ratio
- FormalChem.PolymerAndSoftMatter.SedimentationEquilibrium.profile_at_scaleHeight
- FormalChem.PolymerAndSoftMatter.SedimentationEquilibrium.scaleHeight_pos
- FormalChem.PolymerAndSoftMatter.SedimentationEquilibrium.scaleHeight_strictAnti_mass
- FormalChem.PolymerAndSoftMatter.SedimentationEquilibrium.scaleHeight_strictMono_temp
- FormalChem.PolymerAndSoftMatter.SedimentationEquilibrium.profile_uniform_of_neutral
- FormalChem.PolymerAndSoftMatter.SedimentationEquilibrium.profile_hasDerivAt
- FormalChem.PolymerAndSoftMatter.SedimentationEquilibrium.chemicalPotential_const
- FormalChem.PolymerAndSoftMatter.SedimentationEquilibrium.driftDiffusion_zero_flux
- FormalChem.PolymerAndSoftMatter.SedimentationEquilibrium.freeEnergy_ge
- FormalChem.PolymerAndSoftMatter.SedimentationEquilibrium.freeEnergy_eq_iff
- FormalChem.PolymerAndSoftMatter.SedimentationEquilibrium.freeEnergy_sub_gibbs
- FormalChem.PolymerAndSoftMatter.SedimentationEquilibrium.gibbs_nonneg
- FormalChem.PolymerAndSoftMatter.SedimentationEquilibrium.profile_mono_n0
- FormalChem.PolymerAndSoftMatter.SedimentationEquilibrium.profile_zero_flux
- FormalChem.PolymerAndSoftMatter.SedimentationEquilibrium.profile_decay
- FormalChem.PolymerAndSoftMatter.SedimentationEquilibrium.half_height
- FormalChem.PolymerAndSoftMatter.SedimentationEquilibrium.eqProfile_pos
- FormalChem.PolymerAndSoftMatter.SedimentationEquilibrium.log_eqProfile
- FormalChem.PolymerAndSoftMatter.SedimentationEquilibrium.freeEnergy_term_sub
- FormalChem.PolymerAndSoftMatter.SedimentationEquilibrium.freeEnergy_diff
- FormalChem.PolymerAndSoftMatter.SedimentationEquilibrium.gibbs_eq_iff
- FormalChem.PolymerAndSoftMatter.SedimentationEquilibrium.profile_zero_flux_of_pos_temp
```

### `SA-M4-W3-RigidRotor-v3`

```yaml
record_id: SA-M4-W3-RigidRotor-v3
audit_kind: catalog_entry
entry_id: M4-W3-RigidRotor
module: FormalChem/StatisticalMechanics/RigidRotor.lean
watched_files:
- Chemlib/StatisticalMechanics/Equipartition.lean
- FormalChem/StatisticalMechanics/RigidRotor.lean
- lake-manifest.json
- lean-toolchain
audited_commit: e883850d8250613acd4739dcafac80f76fbf6a98
scope: Wave A boilerplate ModelAssumptions retirement full-module dual-blind re-audit (15 declarations)
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_faithful
  deepseek_v4_1_flash: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  independent_of_author: true
  review_commit: e883850d8250613acd4739dcafac80f76fbf6a98
audited_declarations_count: 15
audited_declarations:
- FormalChem.StatisticalMechanics.RigidRotor.rotorLevel_zero
- FormalChem.StatisticalMechanics.RigidRotor.rotorLevel_strictMono
- FormalChem.StatisticalMechanics.RigidRotor.rotorWeight_pos
- FormalChem.StatisticalMechanics.RigidRotor.rotorWeight_summable
- FormalChem.StatisticalMechanics.RigidRotor.rotPartitionQuantum_pos
- FormalChem.StatisticalMechanics.RigidRotor.rotPartitionQuantum_strictMono_temperature
- FormalChem.StatisticalMechanics.RigidRotor.rotationalEnergy_eq_equipartition
- FormalChem.StatisticalMechanics.RigidRotor.rotPartitionQuantum_tendsto_classical
- FormalChem.StatisticalMechanics.RigidRotor.rotHeatCapacityOverR_tendsto_one_atTop
- FormalChem.StatisticalMechanics.RigidRotor.rotHeatCapacityOverR_tendsto_zero_lowT
- FormalChem.StatisticalMechanics.RigidRotor.rotEnergyQuantum_hasDerivAt
- FormalChem.StatisticalMechanics.RigidRotor.rotHeatCapacityOverR_pos
- FormalChem.StatisticalMechanics.RigidRotor.rotEntropy_symmetry_shift
- FormalChem.StatisticalMechanics.RigidRotor.rotEntropy_strictAnti_symmetry
- FormalChem.StatisticalMechanics.RigidRotor.rotClassicalHeatCapacity_eq
```

### `SA-M4-W3-UncertaintyPropagation-v2`

```yaml
record_id: SA-M4-W3-UncertaintyPropagation-v2
audit_kind: catalog_entry
entry_id: M4-W3-UncertaintyPropagation
module: FormalChem/AnalyticalChemistry/UncertaintyPropagation.lean
watched_files:
- FormalChem/AnalyticalChemistry/UncertaintyPropagation.lean
- lake-manifest.json
- lean-toolchain
audited_commit: de75f6e50398d0b103a240736233c4b238979d8b
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_faithful
  deepseek_v4_1_flash: verified_with_caveats
verdict: verified_with_caveats
caveats:
- First-order linearization only; propagatedCovariance_nonneg_of_correlation_bounds covers 2x2 correlation matrices with unit
  diagonal and |rho| <= 1, and sampleVariance_linearCombination assumes only sum p = 1 without nonnegativity.
provenance:
  independent_of_author: true
  generating_model_family: gpt
  review_commit: de75f6e50398d0b103a240736233c4b238979d8b
audited_declarations_count: 15
audited_declarations:
- FormalChem.AnalyticalChemistry.UncertaintyPropagation.linearizedDeviation_sq_eq_double_sum
- FormalChem.AnalyticalChemistry.UncertaintyPropagation.propagatedVariance_eq_sum_squares
- FormalChem.AnalyticalChemistry.UncertaintyPropagation.propagatedVariance_nonneg
- FormalChem.AnalyticalChemistry.UncertaintyPropagation.propagatedVariance_zero_iff
- FormalChem.AnalyticalChemistry.UncertaintyPropagation.propagatedVariance_mono_sigma
- FormalChem.AnalyticalChemistry.UncertaintyPropagation.sampleVariance_linearCombination
- FormalChem.AnalyticalChemistry.UncertaintyPropagation.propagatedCovariance_binary
- FormalChem.AnalyticalChemistry.UncertaintyPropagation.propagatedCovariance_unit_correlation
- FormalChem.AnalyticalChemistry.UncertaintyPropagation.propagatedCovariance_nonneg_of_correlation_bounds
- FormalChem.AnalyticalChemistry.UncertaintyPropagation.product_partial_deriv_first
- FormalChem.AnalyticalChemistry.UncertaintyPropagation.product_partial_deriv_second
- FormalChem.AnalyticalChemistry.UncertaintyPropagation.quotient_partial_deriv_first
- FormalChem.AnalyticalChemistry.UncertaintyPropagation.quotient_partial_deriv_second
- FormalChem.AnalyticalChemistry.UncertaintyPropagation.propagatedVariance_product_eq_relative
- FormalChem.AnalyticalChemistry.UncertaintyPropagation.propagatedVariance_quotient_eq_relative
```

### `SA-M4-W3-TwoStateProteinFolding-v2`

```yaml
record_id: SA-M4-W3-TwoStateProteinFolding-v2
audit_kind: catalog_entry
entry_id: M4-W3-TwoStateProteinFolding
module: FormalChem/Biochemistry/TwoStateProteinFolding.lean
watched_files:
- FormalChem/Biochemistry/TwoStateProteinFolding.lean
- lake-manifest.json
- lean-toolchain
audited_commit: e883850d8250613acd4739dcafac80f76fbf6a98
scope: Wave A boilerplate ModelAssumptions retirement full-module dual-blind re-audit (15 declarations)
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_faithful
  deepseek_v4_1_flash: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  independent_of_author: true
  review_commit: e883850d8250613acd4739dcafac80f76fbf6a98
audited_declarations_count: 15
audited_declarations:
- FormalChem.Biochemistry.TwoStateProteinFolding.foldedFractionFromConstant_eq_population
- FormalChem.Biochemistry.TwoStateProteinFolding.foldedFraction_pos
- FormalChem.Biochemistry.TwoStateProteinFolding.foldedFraction_lt_one
- FormalChem.Biochemistry.TwoStateProteinFolding.foldedFraction_complement
- FormalChem.Biochemistry.TwoStateProteinFolding.foldedFraction_strictAnti_freeEnergy
- FormalChem.Biochemistry.TwoStateProteinFolding.foldedFraction_strictAnti_denaturant
- FormalChem.Biochemistry.TwoStateProteinFolding.midpoint_eq_freeEnergy_zero
- FormalChem.Biochemistry.TwoStateProteinFolding.foldedFraction_at_midpoint
- FormalChem.Biochemistry.TwoStateProteinFolding.foldedFraction_slope_at_midpoint
- FormalChem.Biochemistry.TwoStateProteinFolding.meanEnergy_eq_unfolded_add_foldedExcess
- FormalChem.Biochemistry.TwoStateProteinFolding.foldedFraction_tendsto_zero
- FormalChem.Biochemistry.TwoStateProteinFolding.foldedFraction_tendsto_one
- FormalChem.Biochemistry.TwoStateProteinFolding.equilibrium_eq_boltzmann_ratio
- FormalChem.Biochemistry.TwoStateProteinFolding.vanTHoff_slope
- FormalChem.Biochemistry.TwoStateProteinFolding.vanTHoffEnthalpy_eq_calorimetric
```

### `SA-M4-W5-ReactionEnthalpy-v3`

```yaml
record_id: SA-M4-W5-ReactionEnthalpy-v3
audit_kind: catalog_entry
entry_id: M4-W5-ReactionEnthalpy
module: FormalChem/ChemicalEngineering/ReactionEnthalpy.lean
watched_files:
- Chemlib/Thermodynamics/LegendreStability.lean
- FormalChem/ChemicalEngineering/ReactionEnthalpy.lean
- lake-manifest.json
- lean-toolchain
audited_commit: de75f6e50398d0b103a240736233c4b238979d8b
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_faithful
  deepseek_v4_1_flash: verified_with_caveats
verdict: verified_with_caveats
caveats:
- heatPerConversion is the signed heat -Delta H_r per unit written reaction extent (not normalized by feed or fractional conversion);
  single-phase standard-state model without latent heat or pressure contributions.
provenance:
  independent_of_author: true
  generating_model_family: gpt
  review_commit: de75f6e50398d0b103a240736233c4b238979d8b
audited_declarations_count: 15
audited_declarations:
- FormalChem.ChemicalEngineering.ReactionEnthalpy.molarEnthalpy_hasDerivAt
- FormalChem.ChemicalEngineering.ReactionEnthalpy.reactionEnthalpy_eq_reference_add_integral
- FormalChem.ChemicalEngineering.ReactionEnthalpy.reactionEnthalpy_hasDerivAt
- FormalChem.ChemicalEngineering.ReactionEnthalpy.deriv_reactionEnthalpy
- FormalChem.ChemicalEngineering.ReactionEnthalpy.reactionEnthalpy_sub_eq_integral
- FormalChem.ChemicalEngineering.ReactionEnthalpy.reactionEnthalpy_const_deltaCp_affine
- FormalChem.ChemicalEngineering.ReactionEnthalpy.reactionEnthalpy_strictMono
- FormalChem.ChemicalEngineering.ReactionEnthalpy.reactionEnthalpy_strictAnti
- FormalChem.ChemicalEngineering.ReactionEnthalpy.hess_add
- FormalChem.ChemicalEngineering.ReactionEnthalpy.hess_smul
- FormalChem.ChemicalEngineering.ReactionEnthalpy.hess_sum
- FormalChem.ChemicalEngineering.ReactionEnthalpy.hess_cycle_zero
- FormalChem.ChemicalEngineering.ReactionEnthalpy.reactionEnthalpy_neg
- FormalChem.ChemicalEngineering.ReactionEnthalpy.exothermic_magnitude_strictAnti
- FormalChem.ChemicalEngineering.ReactionEnthalpy.heatPerConversion_strictAnti
```

### `SA-M4-W5-CauchyBinet-v2`

```yaml
record_id: SA-M4-W5-CauchyBinet-v2
audit_kind: catalog_entry
entry_id: M4-W5-CauchyBinet
module: FormalChem/Foundations/CauchyBinet.lean
watched_files:
- FormalChem/Foundations/CauchyBinet.lean
- lake-manifest.json
- lean-toolchain
audited_commit: de75f6e50398d0b103a240736233c4b238979d8b
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_faithful
  deepseek_v4_1_flash: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  independent_of_author: true
  generating_model_family: gpt
  review_commit: de75f6e50398d0b103a240736233c4b238979d8b
audited_declarations_count: 15
audited_declarations:
- FormalChem.Foundations.CauchyBinet.cauchyBinet
- FormalChem.Foundations.CauchyBinet.det_mul_transpose_eq_sum_sq
- FormalChem.Foundations.CauchyBinet.det_transpose_mul_eq_sum_sq
- FormalChem.Foundations.CauchyBinet.det_mul_transpose_nonneg
- FormalChem.Foundations.CauchyBinet.det_mul_transpose_pos_iff_exists_minor
- FormalChem.Foundations.CauchyBinet.det_mul_transpose_eq_zero_iff_minors
- FormalChem.Foundations.CauchyBinet.gram_in_basis
- FormalChem.Foundations.CauchyBinet.gram_det_nonneg
- FormalChem.Foundations.CauchyBinet.linearIndependent_iff_gram_det_pos
- FormalChem.Foundations.CauchyBinet.gram_det_zero_iff_dependent
- FormalChem.Foundations.CauchyBinet.gram_det_in_basis
- FormalChem.Foundations.CauchyBinet.parallelepiped_volume_sq
- FormalChem.Foundations.CauchyBinet.parallelepiped_volume_sq_in_basis
- FormalChem.Foundations.CauchyBinet.parallelepiped_volume_pos_iff
- FormalChem.Foundations.CauchyBinet.lebesgue_volume_sq_in_basis
```

### `SA-M4-W5-Gershgorin-v3`

```yaml
record_id: SA-M4-W5-Gershgorin-v3
audit_kind: catalog_entry
entry_id: M4-W5-Gershgorin
module: FormalChem/Foundations/Gershgorin.lean
watched_files:
- FormalChem/Foundations/Gershgorin.lean
- lake-manifest.json
- lean-toolchain
audited_commit: de75f6e50398d0b103a240736233c4b238979d8b
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_faithful
  deepseek_v4_1_flash: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  independent_of_author: true
  generating_model_family: gpt
  review_commit: de75f6e50398d0b103a240736233c4b238979d8b
audited_declarations_count: 15
audited_declarations:
- FormalChem.Foundations.Gershgorin.gershgorin_row
- FormalChem.Foundations.Gershgorin.root_mem_row_disc
- FormalChem.Foundations.Gershgorin.root_mem_col_disc
- FormalChem.Foundations.Gershgorin.eigenvalue_mem_col_disc
- FormalChem.Foundations.Gershgorin.homotopy_disc_subset
- FormalChem.Foundations.Gershgorin.separated_row_discs_count
- FormalChem.Foundations.Gershgorin.separated_col_discs_count
- FormalChem.Foundations.Gershgorin.strictDominant_det_ne_zero_row
- FormalChem.Foundations.Gershgorin.strictDominant_det_ne_zero_col
- FormalChem.Foundations.Gershgorin.strictDominant_isUnit_row
- FormalChem.Foundations.Gershgorin.strictDominant_isUnit_col
- FormalChem.Foundations.Gershgorin.real_symm_quadForm_lower_bound
- FormalChem.Foundations.Gershgorin.real_symm_posDef_of_strict_dominant
- FormalChem.Foundations.Gershgorin.root_re_nonpos
- FormalChem.Foundations.Gershgorin.compartment_eigenvalue_re_nonpos
```

### `SA-M4-W5-LeverRule-v3`

```yaml
record_id: SA-M4-W5-LeverRule-v3
audit_kind: catalog_entry
entry_id: M4-W5-LeverRule
module: FormalChem/MaterialsAndSolidState/LeverRule.lean
watched_files:
- Chemlib/Thermodynamics/LeverRule.lean
- FormalChem/MaterialsAndSolidState/LeverRule.lean
- lake-manifest.json
- lean-toolchain
audited_commit: e883850d8250613acd4739dcafac80f76fbf6a98
scope: Wave A boilerplate ModelAssumptions retirement full-module dual-blind re-audit (15 declarations)
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_with_caveats
  deepseek_v4_1_flash: verified_with_caveats
verdict: verified_with_caveats
caveats:
- Mass fractions at fixed terminal tie-line compositions supplied as inputs rather than derived from a free-energy model,
  excluding interfacial energy, coring, and eutectic reaction kinetics; physical interior positivity requires cAlpha < c0
  < cEutectic < cBeta.
provenance:
  independent_of_author: true
  review_commit: e883850d8250613acd4739dcafac80f76fbf6a98
audited_declarations_count: 15
audited_declarations:
- FormalChem.MaterialsAndSolidState.LeverRule.microconstituentFractions_sum
- FormalChem.MaterialsAndSolidState.LeverRule.microconstituentFractions_unique
- FormalChem.MaterialsAndSolidState.LeverRule.proeutecticFraction_nonneg
- FormalChem.MaterialsAndSolidState.LeverRule.proeutecticFraction_le_one
- FormalChem.MaterialsAndSolidState.LeverRule.eutecticMicroconstituent_nonneg
- FormalChem.MaterialsAndSolidState.LeverRule.eutecticMicroconstituent_le_one
- FormalChem.MaterialsAndSolidState.LeverRule.eutecticMicroconstituent_endpoint_solubility
- FormalChem.MaterialsAndSolidState.LeverRule.eutecticMicroconstituent_endpoint_eutectic
- FormalChem.MaterialsAndSolidState.LeverRule.eutecticMicroconstituent_slope
- FormalChem.MaterialsAndSolidState.LeverRule.eutecticMicroconstituent_strictMono
- FormalChem.MaterialsAndSolidState.LeverRule.proeutecticFraction_strictAnti
- FormalChem.MaterialsAndSolidState.LeverRule.totalAlphaFraction_bounds
- FormalChem.MaterialsAndSolidState.LeverRule.totalAlphaFraction_endpoints
- FormalChem.MaterialsAndSolidState.LeverRule.totalAlphaFraction_decomposition
- FormalChem.MaterialsAndSolidState.LeverRule.proeutecticFraction_lt_totalAlphaFraction
```

### `SA-M4-W5-ChemicalShift-v2`

```yaml
record_id: SA-M4-W5-ChemicalShift-v2
audit_kind: catalog_entry
entry_id: M4-W5-ChemicalShift
module: FormalChem/SpectroscopyAndPhotochemistry/ChemicalShift.lean
watched_files:
- FormalChem/SpectroscopyAndPhotochemistry/ChemicalShift.lean
- lake-manifest.json
- lean-toolchain
audited_commit: e883850d8250613acd4739dcafac80f76fbf6a98
scope: Wave A boilerplate ModelAssumptions retirement full-module dual-blind re-audit (15 declarations)
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_faithful
  deepseek_v4_1_flash: verified_with_caveats
verdict: verified_with_caveats
caveats:
- Models an isotropic scalar shielding constant, excluding shielding tensors, spin-spin coupling, and relaxation; the Lamb
  diamagnetic response uses a discretised positive-weight radial-shell sum with a free positive prefactor rather than an electronic
  wavefunction derivation.
provenance:
  independent_of_author: true
  review_commit: e883850d8250613acd4739dcafac80f76fbf6a98
audited_declarations_count: 15
audited_declarations:
- FormalChem.SpectroscopyAndPhotochemistry.ChemicalShift.localField_pos_and_lt
- FormalChem.SpectroscopyAndPhotochemistry.ChemicalShift.larmorFreq_affine_in_shielding
- FormalChem.SpectroscopyAndPhotochemistry.ChemicalShift.larmorFreq_hasDerivAt_shielding
- FormalChem.SpectroscopyAndPhotochemistry.ChemicalShift.larmorFreq_strictAntiOn_shielding
- FormalChem.SpectroscopyAndPhotochemistry.ChemicalShift.larmorFreq_gt_iff_shielding_lt
- FormalChem.SpectroscopyAndPhotochemistry.ChemicalShift.larmorFreq_ratio_of_localField
- FormalChem.SpectroscopyAndPhotochemistry.ChemicalShift.shiftPPM_eq_shielding
- FormalChem.SpectroscopyAndPhotochemistry.ChemicalShift.shiftPPM_scale_eq
- FormalChem.SpectroscopyAndPhotochemistry.ChemicalShift.shiftPPM_fieldIndependent
- FormalChem.SpectroscopyAndPhotochemistry.ChemicalShift.shiftPPM_gyrMagneticIndependent
- FormalChem.SpectroscopyAndPhotochemistry.ChemicalShift.shiftPPM_ref
- FormalChem.SpectroscopyAndPhotochemistry.ChemicalShift.shiftPPM_pos_iff
- FormalChem.SpectroscopyAndPhotochemistry.ChemicalShift.shiftPPM_strictAntiOn_shielding
- FormalChem.SpectroscopyAndPhotochemistry.ChemicalShift.lambDiamagneticShielding_strictResponse
- FormalChem.SpectroscopyAndPhotochemistry.ChemicalShift.shiftPPM_change_reference
```

### `SA-M4-W6-ConductometricTitration-v1`

```yaml
record_id: SA-M4-W6-ConductometricTitration-v1
audit_kind: catalog_entry
entry_id: M4-W6-ConductometricTitration
module: FormalChem/AnalyticalChemistry/ConductometricTitration.lean
watched_files:
- FormalChem/AnalyticalChemistry/ConductometricTitration.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 086c7b7d619e1ad06ccfa0586fdeb0467392b0fa
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  gemini_4_neon: verified_with_caveats
  gpt_6_2_astra: verified_faithful
verdict: verified_with_caveats
audited_declarations_count: 16
audited_declarations:
- FormalChem.AnalyticalChemistry.ConductometricTitration.dilution_correction
- FormalChem.AnalyticalChemistry.ConductometricTitration.extent_eq_min_iff
- FormalChem.AnalyticalChemistry.ConductometricTitration.stoichiometry_iff
- FormalChem.AnalyticalChemistry.ConductometricTitration.corrected_before
- FormalChem.AnalyticalChemistry.ConductometricTitration.corrected_after
- FormalChem.AnalyticalChemistry.ConductometricTitration.slope_jump
- FormalChem.AnalyticalChemistry.ConductometricTitration.intersection_iff
- FormalChem.AnalyticalChemistry.ConductometricTitration.unique_intersection
- FormalChem.AnalyticalChemistry.ConductometricTitration.strong_beforeSlope_neg
- FormalChem.AnalyticalChemistry.ConductometricTitration.strong_decreases_before
- FormalChem.AnalyticalChemistry.ConductometricTitration.increases_after
- FormalChem.AnalyticalChemistry.ConductometricTitration.strong_unique_minimum
- FormalChem.AnalyticalChemistry.ConductometricTitration.weak_increases_before
- FormalChem.AnalyticalChemistry.ConductometricTitration.weak_steepens_iff
- FormalChem.AnalyticalChemistry.ConductometricTitration.weak_unique_intersection_iff
- FormalChem.AnalyticalChemistry.ConductometricTitration.modelAssumptions_nonempty
```

### `SA-M4-W6-DetectionLimitsFiguresOfMerit-v3`

```yaml
record_id: SA-M4-W6-DetectionLimitsFiguresOfMerit-v3
audit_kind: catalog_entry
entry_id: M4-W6-DetectionLimitsFiguresOfMerit
module: FormalChem/AnalyticalChemistry/DetectionLimitsFiguresOfMerit.lean
watched_files:
- FormalChem/AnalyticalChemistry/DetectionLimitsFiguresOfMerit.lean
- lake-manifest.json
- lean-toolchain
audited_commit: de75f6e50398d0b103a240736233c4b238979d8b
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_faithful
  deepseek_v4_1_flash: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  independent_of_author: true
  generating_model_family: gpt
  review_commit: de75f6e50398d0b103a240736233c4b238979d8b
audited_declarations_count: 22
audited_declarations:
- FormalChem.AnalyticalChemistry.DetectionLimitsFiguresOfMerit.gaussianBlank_upperTail
- FormalChem.AnalyticalChemistry.DetectionLimitsFiguresOfMerit.signalToNoise_linear
- FormalChem.AnalyticalChemistry.DetectionLimitsFiguresOfMerit.analyticalSensitivity_eq
- FormalChem.AnalyticalChemistry.DetectionLimitsFiguresOfMerit.criterion_iff
- FormalChem.AnalyticalChemistry.DetectionLimitsFiguresOfMerit.detectionLimit_eq
- FormalChem.AnalyticalChemistry.DetectionLimitsFiguresOfMerit.quantificationLimit_eq
- FormalChem.AnalyticalChemistry.DetectionLimitsFiguresOfMerit.quantificationLimit_proportional
- FormalChem.AnalyticalChemistry.DetectionLimitsFiguresOfMerit.limit_times_sensitivity
- FormalChem.AnalyticalChemistry.DetectionLimitsFiguresOfMerit.relativeSD_at_detectionLimit
- FormalChem.AnalyticalChemistry.DetectionLimitsFiguresOfMerit.relativeSD_at_quantificationLimit
- FormalChem.AnalyticalChemistry.DetectionLimitsFiguresOfMerit.replicateMean_variance
- FormalChem.AnalyticalChemistry.DetectionLimitsFiguresOfMerit.replicateMean_sd
- FormalChem.AnalyticalChemistry.DetectionLimitsFiguresOfMerit.detectionLimit_replicateMean
- FormalChem.AnalyticalChemistry.DetectionLimitsFiguresOfMerit.linearRange_eq_interval
- FormalChem.AnalyticalChemistry.DetectionLimitsFiguresOfMerit.linearRange_foldSpan
- FormalChem.AnalyticalChemistry.DetectionLimitsFiguresOfMerit.gaussianBlank_falsePositive_eq
- FormalChem.AnalyticalChemistry.DetectionLimitsFiguresOfMerit.gaussianBlank_falsePositive_strictAnti
- FormalChem.AnalyticalChemistry.DetectionLimitsFiguresOfMerit.gaussian_detectionPower_at_criticalLimit
- FormalChem.AnalyticalChemistry.DetectionLimitsFiguresOfMerit.currie_detectionLimit_symmetric_errors
- FormalChem.AnalyticalChemistry.DetectionLimitsFiguresOfMerit.chebyshev_blank_exceedance_bound
- FormalChem.AnalyticalChemistry.DetectionLimitsFiguresOfMerit.detectionLimit_replicateMean_strictAnti
- FormalChem.AnalyticalChemistry.DetectionLimitsFiguresOfMerit.detectionLimit_replicateMean_tendsto_zero
```

### `SA-M4-W6-KineticMethodsOfAnalysis-v1`

```yaml
record_id: SA-M4-W6-KineticMethodsOfAnalysis-v1
audit_kind: catalog_entry
entry_id: M4-W6-KineticMethodsOfAnalysis
module: FormalChem/AnalyticalChemistry/KineticMethodsOfAnalysis.lean
watched_files:
- Chemlib/NuclearAndRadiochemistry/RadiocarbonDating.lean
- FormalChem/AnalyticalChemistry/KineticMethodsOfAnalysis.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 086c7b7d619e1ad06ccfa0586fdeb0467392b0fa
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  gemini_4_neon: verified_faithful
  gpt_6_2_astra: verified_faithful
verdict: verified_faithful
audited_declarations_count: 16
audited_declarations:
- FormalChem.AnalyticalChemistry.KineticMethodsOfAnalysis.concentration_eq_exp
- FormalChem.AnalyticalChemistry.KineticMethodsOfAnalysis.initialRate_eq
- FormalChem.AnalyticalChemistry.KineticMethodsOfAnalysis.fixedTime_change
- FormalChem.AnalyticalChemistry.KineticMethodsOfAnalysis.fixedTime_slope_bounds
- FormalChem.AnalyticalChemistry.KineticMethodsOfAnalysis.fixedTime_detector
- FormalChem.AnalyticalChemistry.KineticMethodsOfAnalysis.fixedTime_underestimates_initialRate
- FormalChem.AnalyticalChemistry.KineticMethodsOfAnalysis.rateBias_lt_of_change_lt
- FormalChem.AnalyticalChemistry.KineticMethodsOfAnalysis.rateBias_tendsto_zero
- FormalChem.AnalyticalChemistry.KineticMethodsOfAnalysis.variableTime_threshold
- FormalChem.AnalyticalChemistry.KineticMethodsOfAnalysis.variableTime_recover_initial
- FormalChem.AnalyticalChemistry.KineticMethodsOfAnalysis.mixture_initialRate
- FormalChem.AnalyticalChemistry.KineticMethodsOfAnalysis.mixture_fixedTime
- FormalChem.AnalyticalChemistry.KineticMethodsOfAnalysis.mixture_determinant_ne_zero
- FormalChem.AnalyticalChemistry.KineticMethodsOfAnalysis.mixture_recover_both
- FormalChem.AnalyticalChemistry.KineticMethodsOfAnalysis.mixture_equalRates
- FormalChem.AnalyticalChemistry.KineticMethodsOfAnalysis.modelAssumptions_nonempty
```

### `SA-M4-W7-QualityControlCharts-v1`

```yaml
record_id: SA-M4-W7-QualityControlCharts-v1
audit_kind: catalog_entry
entry_id: M4-W7-QualityControlCharts
module: FormalChem/AnalyticalChemistry/QualityControlCharts.lean
watched_files:
- FormalChem/AnalyticalChemistry/QualityControlCharts.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 086c7b7d619e1ad06ccfa0586fdeb0467392b0fa
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  gemini_4_neon: verified_faithful
  gpt_6_2_astra: verified_faithful
verdict: verified_faithful
audited_declarations_count: 16
audited_declarations:
- FormalChem.AnalyticalChemistry.QualityControlCharts.subgroupMean_expectation
- FormalChem.AnalyticalChemistry.QualityControlCharts.subgroupMean_variance
- FormalChem.AnalyticalChemistry.QualityControlCharts.subgroupMean_gaussian
- FormalChem.AnalyticalChemistry.QualityControlCharts.shewhart_control_limits
- FormalChem.AnalyticalChemistry.QualityControlCharts.shewhart_two_sided_rate
- FormalChem.AnalyticalChemistry.QualityControlCharts.three_sigma_false_alarm
- FormalChem.AnalyticalChemistry.QualityControlCharts.standardized_subgroup_law
- FormalChem.AnalyticalChemistry.QualityControlCharts.fixed_side_run_probability
- FormalChem.AnalyticalChemistry.QualityControlCharts.shifted_run_power
- FormalChem.AnalyticalChemistry.QualityControlCharts.combined_rule_false_alarm
- FormalChem.AnalyticalChemistry.QualityControlCharts.cusum_sustained_shift
- FormalChem.AnalyticalChemistry.QualityControlCharts.cusum_detection_time
- FormalChem.AnalyticalChemistry.QualityControlCharts.cusum_expected_drift
- FormalChem.AnalyticalChemistry.QualityControlCharts.geometric_average_run_length
- FormalChem.AnalyticalChemistry.QualityControlCharts.average_run_length_antitone
- FormalChem.AnalyticalChemistry.QualityControlCharts.modelAssumptions_nonempty
```

### `SA-M4-W7-RedoxIndicatorTransition-v2`

```yaml
record_id: SA-M4-W7-RedoxIndicatorTransition-v2
audit_kind: catalog_entry
entry_id: M4-W7-RedoxIndicatorTransition
module: FormalChem/AnalyticalChemistry/RedoxIndicatorTransition.lean
watched_files:
- Chemlib/Electrochemistry/ElectrochemicalPotential.lean
- Chemlib/Electrochemistry/NernstEquation.lean
- Chemlib/Foundations/Premises.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/Thermodynamics/ChemicalEquilibrium.lean
- Chemlib/Thermodynamics/ChemicalPotential.lean
- Chemlib/Thermodynamics/GibbsHelmholtz.lean
- Chemlib/Thermodynamics/MaxwellRelations.lean
- Chemlib/Thermodynamics/OpenThermodynamics.lean
- FormalChem/AnalyticalChemistry/RedoxIndicatorTransition.lean
- lake-manifest.json
- lean-toolchain
audited_commit: acac4857689624f5072d1f110b5be39605800162
scope: derivation_depth_dual_blind_audit
derived_status: fresh
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_with_caveats
  kimi_k3_1_pro: verified_with_caveats
verdict: verified_with_caveats
caveats:
- The potential and oxidized-fraction derivations assume an ideal reversible two-state Ox + n e <-> Red indicator at fixed
  temperature, medium, and formal potential determined by the standard Gibbs energy of the couple; unequal activity coefficients,
  intermediates, kinetic lag, and indicator consumption are excluded.
- The visual transition band relies on empirical colour-ratio thresholds [1/10, 10] and the corresponding oxidized-fraction
  window [1/11, 10/11]; spectra, mixed-colour perception, and perceptual variability are outside the model.
- Endpoint existence and overlap assume an externally supplied continuous monotone titration potential-volume segment.
provenance:
  independent_of_author: true
  review_commit: acac4857689624f5072d1f110b5be39605800162
audited_declarations_count: 22
audited_declarations:
- FormalChem.AnalyticalChemistry.RedoxIndicatorTransition.potential_eq_log_ratio
- FormalChem.AnalyticalChemistry.RedoxIndicatorTransition.potential_strictMonoOn
- FormalChem.AnalyticalChemistry.RedoxIndicatorTransition.potential_at_equal_activities
- FormalChem.AnalyticalChemistry.RedoxIndicatorTransition.lower_threshold_potential
- FormalChem.AnalyticalChemistry.RedoxIndicatorTransition.upper_threshold_potential
- FormalChem.AnalyticalChemistry.RedoxIndicatorTransition.potential_in_band_iff
- FormalChem.AnalyticalChemistry.RedoxIndicatorTransition.transitionRange_eq_interval
- FormalChem.AnalyticalChemistry.RedoxIndicatorTransition.one_electron_transitionRange
- FormalChem.AnalyticalChemistry.RedoxIndicatorTransition.threshold_midpoint
- FormalChem.AnalyticalChemistry.RedoxIndicatorTransition.transitionWidth_eq
- FormalChem.AnalyticalChemistry.RedoxIndicatorTransition.transitionWidth_pos
- FormalChem.AnalyticalChemistry.RedoxIndicatorTransition.transitionWidth_inverse_electron_count
- FormalChem.AnalyticalChemistry.RedoxIndicatorTransition.two_electron_half_width
- FormalChem.AnalyticalChemistry.RedoxIndicatorTransition.endpoint_overlap_iff
- FormalChem.AnalyticalChemistry.RedoxIndicatorTransition.endpoint_on_monotone_segment_iff
- FormalChem.AnalyticalChemistry.RedoxIndicatorTransition.modelAssumptions_nonempty
- FormalChem.AnalyticalChemistry.RedoxIndicatorTransition.potential_of_electrochem_balance
- FormalChem.AnalyticalChemistry.RedoxIndicatorTransition.oxFraction_of_ratio
- FormalChem.AnalyticalChemistry.RedoxIndicatorTransition.oxFraction_at_formalPotential
- FormalChem.AnalyticalChemistry.RedoxIndicatorTransition.oxFraction_hasDerivAt
- FormalChem.AnalyticalChemistry.RedoxIndicatorTransition.oxFraction_max_slope_iff
- FormalChem.AnalyticalChemistry.RedoxIndicatorTransition.mem_transitionRange_iff_oxFraction
```

### `SA-M4-W6-DegreeOfReductionBalance-v2`

```yaml
record_id: SA-M4-W6-DegreeOfReductionBalance-v2
audit_kind: catalog_entry
entry_id: M4-W6-DegreeOfReductionBalance
module: FormalChem/Biochemistry/DegreeOfReductionBalance.lean
watched_files:
- Chemlib/Foundations/Stoichiometry.lean
- FormalChem/Biochemistry/DegreeOfReductionBalance.lean
- lake-manifest.json
- lean-toolchain
audited_commit: de75f6e50398d0b103a240736233c4b238979d8b
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_faithful
  deepseek_v4_1_flash: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  independent_of_author: true
  generating_model_family: gpt
  review_commit: de75f6e50398d0b103a240736233c4b238979d8b
audited_declarations_count: 15
audited_declarations:
- FormalChem.Biochemistry.DegreeOfReductionBalance.oxidation_electrons_eq
- FormalChem.Biochemistry.DegreeOfReductionBalance.oxidation_electrons_existsUnique
- FormalChem.Biochemistry.DegreeOfReductionBalance.degree_formula
- FormalChem.Biochemistry.DegreeOfReductionBalance.neutral_degree_per_carbon
- FormalChem.Biochemistry.DegreeOfReductionBalance.balanced_reaction_conserves_degree
- FormalChem.Biochemistry.DegreeOfReductionBalance.inorganic_electron_balance
- FormalChem.Biochemistry.DegreeOfReductionBalance.growth_carbon_balance
- FormalChem.Biochemistry.DegreeOfReductionBalance.available_electron_balance
- FormalChem.Biochemistry.DegreeOfReductionBalance.product_rates_without_acceptor
- FormalChem.Biochemistry.DegreeOfReductionBalance.respiratory_quotient
- FormalChem.Biochemistry.DegreeOfReductionBalance.complete_oxidation_quotient
- FormalChem.Biochemistry.DegreeOfReductionBalance.feasible_yields_iff
- FormalChem.Biochemistry.DegreeOfReductionBalance.biomass_yield_le
- FormalChem.Biochemistry.DegreeOfReductionBalance.biomass_yield_eq_iff
- FormalChem.Biochemistry.DegreeOfReductionBalance.maximum_product_yield
```

### `SA-M4-W6-OsmoticVirial-v1`

```yaml
record_id: SA-M4-W6-OsmoticVirial-v1
audit_kind: catalog_entry
entry_id: M4-W6-OsmoticVirial
module: FormalChem/Biochemistry/OsmoticVirial.lean
watched_files:
- Chemlib/Foundations/Premises.lean
- Chemlib/Foundations/Units.lean
- Chemlib/Meta/Attributes.lean
- Chemlib/Meta/DimEq.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/StatisticalMechanics/BoltzmannGibbs.lean
- FormalChem/Biochemistry/OsmoticVirial.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 086c7b7d619e1ad06ccfa0586fdeb0467392b0fa
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  gemini_4_neon: verified_with_caveats
  gpt_6_2_astra: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 16
audited_declarations:
- FormalChem.Biochemistry.OsmoticVirial.secondVirial_of_meanForce
- FormalChem.Biochemistry.OsmoticVirial.secondVirial_split
- FormalChem.Biochemistry.OsmoticVirial.secondVirial_pos_iff
- FormalChem.Biochemistry.OsmoticVirial.secondVirial_neg_iff
- FormalChem.Biochemistry.OsmoticVirial.theta_iff
- FormalChem.Biochemistry.OsmoticVirial.hardSphere_secondVirial
- FormalChem.Biochemistry.OsmoticVirial.donnan_ion_excess
- FormalChem.Biochemistry.OsmoticVirial.donnan_mass_coefficient
- FormalChem.Biochemistry.OsmoticVirial.osmoticPressure_from_solvent
- FormalChem.Biochemistry.OsmoticVirial.osmoticPressure_expansion
- FormalChem.Biochemistry.OsmoticVirial.reducedPressure_slope
- FormalChem.Biochemistry.OsmoticVirial.reducedPressure_dilute
- FormalChem.Biochemistry.OsmoticVirial.repulsive_pressure_excess
- FormalChem.Biochemistry.OsmoticVirial.attractive_pressure_deficit
- FormalChem.Biochemistry.OsmoticVirial.quadratic_osmotic_stability
- FormalChem.Biochemistry.OsmoticVirial.modelAssumptions_nonempty
```

### `SA-M4-W7-ProteinChargeIsoelectricPoint-v3`

```yaml
record_id: SA-M4-W7-ProteinChargeIsoelectricPoint-v3
audit_kind: catalog_entry
entry_id: M4-W7-ProteinChargeIsoelectricPoint
module: FormalChem/Biochemistry/ProteinChargeIsoelectricPoint.lean
watched_files:
- Chemlib/AnalyticalChemistry/AcidBase.lean
- Chemlib/Kinetics/MassAction.lean
- Chemlib/Kinetics/Network.lean
- Chemlib/Meta/SimpSets.lean
- FormalChem/Biochemistry/ProteinChargeIsoelectricPoint.lean
- lake-manifest.json
- lean-toolchain
audited_commit: e883850d8250613acd4739dcafac80f76fbf6a98
scope: Wave A boilerplate ModelAssumptions retirement full-module dual-blind re-audit (18 declarations)
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_faithful
  deepseek_v4_1_flash: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  independent_of_author: true
  review_commit: e883850d8250613acd4739dcafac80f76fbf6a98
audited_declarations_count: 18
audited_declarations:
- FormalChem.Biochemistry.ProteinChargeIsoelectricPoint.deprotonated_hendersonHasselbalch
- FormalChem.Biochemistry.ProteinChargeIsoelectricPoint.deprotonated_eq_sigmoid
- FormalChem.Biochemistry.ProteinChargeIsoelectricPoint.netCharge_eq_occupancySums
- FormalChem.Biochemistry.ProteinChargeIsoelectricPoint.hasDerivAt_netCharge
- FormalChem.Biochemistry.ProteinChargeIsoelectricPoint.bufferCapacity_eq_neg_deriv
- FormalChem.Biochemistry.ProteinChargeIsoelectricPoint.bufferCapacity_pos
- FormalChem.Biochemistry.ProteinChargeIsoelectricPoint.netCharge_strictAnti
- FormalChem.Biochemistry.ProteinChargeIsoelectricPoint.netCharge_tendsto_atBot
- FormalChem.Biochemistry.ProteinChargeIsoelectricPoint.netCharge_tendsto_atTop
- FormalChem.Biochemistry.ProteinChargeIsoelectricPoint.existsUnique_isoelectricPoint
- FormalChem.Biochemistry.ProteinChargeIsoelectricPoint.netCharge_pos_below
- FormalChem.Biochemistry.ProteinChargeIsoelectricPoint.netCharge_neg_above
- FormalChem.Biochemistry.ProteinChargeIsoelectricPoint.netCharge_add_basic
- FormalChem.Biochemistry.ProteinChargeIsoelectricPoint.isoelectricPoint_lt_add_basic
- FormalChem.Biochemistry.ProteinChargeIsoelectricPoint.twoSite_isoelectricPoint_iff
- FormalChem.Biochemistry.ProteinChargeIsoelectricPoint.deprotonated_of_massAction
- FormalChem.Biochemistry.ProteinChargeIsoelectricPoint.deprotonated_of_grandCanonical
- FormalChem.Biochemistry.ProteinChargeIsoelectricPoint.netCharge_of_grandCanonical_isoelectricPoint
```

### `SA-M4-W6-ScatchardAnalysis-v2`

```yaml
record_id: SA-M4-W6-ScatchardAnalysis-v2
audit_kind: catalog_entry
entry_id: M4-W6-ScatchardAnalysis
module: FormalChem/Biochemistry/ScatchardAnalysis.lean
watched_files:
- Chemlib/Dynamics/Flow.lean
- Chemlib/Dynamics/ScalarFlows.lean
- Chemlib/Kinetics/MassAction.lean
- Chemlib/Kinetics/Network.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/StatisticalMechanics/BoltzmannGibbs.lean
- Chemlib/SurfaceAndCatalysis/LangmuirIsotherm.lean
- FormalChem/Biochemistry/ScatchardAnalysis.lean
- lake-manifest.json
- lean-toolchain
audited_commit: de75f6e50398d0b103a240736233c4b238979d8b
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_faithful
  deepseek_v4_1_flash: verified_with_caveats
verdict: verified_with_caveats
caveats:
- OLS bias theorem assumes a uniform finite design with symmetric bound-coordinate errors +/-e rather than a general regression
  error model; heterogeneous_strict_chord requires a nonempty class index and two distinct dissociation constants.
provenance:
  independent_of_author: true
  generating_model_family: gpt
  review_commit: de75f6e50398d0b103a240736233c4b238979d8b
audited_declarations_count: 15
audited_declarations:
- FormalChem.Biochemistry.ScatchardAnalysis.isotherm_of_site_balance
- FormalChem.Biochemistry.ScatchardAnalysis.bound_range
- FormalChem.Biochemistry.ScatchardAnalysis.scatchard_line
- FormalChem.Biochemistry.ScatchardAnalysis.scatchard_secant_slope
- FormalChem.Biochemistry.ScatchardAnalysis.scatchard_intercepts
- FormalChem.Biochemistry.ScatchardAnalysis.totalBound_of_site_balances
- FormalChem.Biochemistry.ScatchardAnalysis.totalBound_over_free
- FormalChem.Biochemistry.ScatchardAnalysis.totalBound_strictMonoOn
- FormalChem.Biochemistry.ScatchardAnalysis.equal_affinities_line
- FormalChem.Biochemistry.ScatchardAnalysis.heterogeneous_strict_chord
- FormalChem.Biochemistry.ScatchardAnalysis.cooperative_pair_above_chord
- FormalChem.Biochemistry.ScatchardAnalysis.axis_error_covariance_pos
- FormalChem.Biochemistry.ScatchardAnalysis.paired_residual_score
- FormalChem.Biochemistry.ScatchardAnalysis.paired_means_on_line
- FormalChem.Biochemistry.ScatchardAnalysis.paired_ols_slope_bias
```

### `SA-M4-W6-ConversionSelectivity-v2`

```yaml
record_id: SA-M4-W6-ConversionSelectivity-v2
audit_kind: catalog_entry
entry_id: M4-W6-ConversionSelectivity
module: FormalChem/ChemicalEngineering/ConversionSelectivity.lean
watched_files:
- Chemlib/Foundations/Stoichiometry.lean
- FormalChem/ChemicalEngineering/ConversionSelectivity.lean
- lake-manifest.json
- lean-toolchain
audited_commit: de75f6e50398d0b103a240736233c4b238979d8b
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_faithful
  deepseek_v4_1_flash: verified_with_caveats
verdict: verified_with_caveats
caveats:
- Selectivity and yield use Lean's totalized division x/0 = 0 at zero consumption or feed; PlugFlowBalance and SeriesTank
  assume steady ideal kinetics with no accumulation, recycle, or deactivation.
provenance:
  independent_of_author: true
  generating_model_family: gpt
  review_commit: de75f6e50398d0b103a240736233c4b238979d8b
audited_declarations_count: 15
audited_declarations:
- FormalChem.ChemicalEngineering.ConversionSelectivity.consumption_eq_product_sum
- FormalChem.ChemicalEngineering.ConversionSelectivity.yield_eq_conversion_mul_selectivity
- FormalChem.ChemicalEngineering.ConversionSelectivity.fractions_mem_unitInterval
- FormalChem.ChemicalEngineering.ConversionSelectivity.yield_le_conversion
- FormalChem.ChemicalEngineering.ConversionSelectivity.cstr_selectivity_eq_exit
- FormalChem.ChemicalEngineering.ConversionSelectivity.pfr_selectivity_eq_weightedAverage
- FormalChem.ChemicalEngineering.ConversionSelectivity.pfr_selectivity_between_endpoints
- FormalChem.ChemicalEngineering.ConversionSelectivity.parallel_outlet_from_extents
- FormalChem.ChemicalEngineering.ConversionSelectivity.parallel_selectivity_strictMono
- FormalChem.ChemicalEngineering.ConversionSelectivity.parallel_optimum_at_upper_endpoint
- FormalChem.ChemicalEngineering.ConversionSelectivity.series_outlet_from_extents
- FormalChem.ChemicalEngineering.ConversionSelectivity.series_yield_bound
- FormalChem.ChemicalEngineering.ConversionSelectivity.series_tank_yield_from_balances
- FormalChem.ChemicalEngineering.ConversionSelectivity.series_tank_selectivity_from_balances
- FormalChem.ChemicalEngineering.ConversionSelectivity.series_tank_optimal_residence
```

### `SA-M4-W6-MolecularMechanicsForceField-v4`

```yaml
record_id: SA-M4-W6-MolecularMechanicsForceField-v4
audit_kind: catalog_entry
entry_id: M4-W6-MolecularMechanicsForceField
module: FormalChem/ComputationalChemistry/MolecularMechanicsForceField.lean
watched_files:
- Chemlib/ComputationalChemistry/Equivariance.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/Structure/MolecularGraph.lean
- FormalChem/ComputationalChemistry/MolecularMechanicsForceField.lean
- lake-manifest.json
- lean-toolchain
audited_commit: de75f6e50398d0b103a240736233c4b238979d8b
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_with_caveats
  deepseek_v4_1_flash: verified_with_caveats
verdict: verified_with_caveats
caveats:
- bondAngle and dihedral are totalized at degenerate geometries (zero-length bonds or collinear atoms yield 0/0 -> arccos
  0 = pi/2 and Complex.arg 0 = 0), where they carry no geometric meaning.
- Smoothness and local-minimum theorems require RegularAt chart hypotheses; nonbonded pairs include 1-3 pairs with exclusions
  represented by zero profiles, and potential_equilibrium_global_min assumes each term attains its minimum at the rest geometry.
provenance:
  independent_of_author: true
  generating_model_family: gpt
  review_commit: de75f6e50398d0b103a240736233c4b238979d8b
audited_declarations_count: 15
audited_declarations:
- FormalChem.ComputationalChemistry.MolecularMechanicsForceField.bondLength_rigid
- FormalChem.ComputationalChemistry.MolecularMechanicsForceField.bondAngle_rigid
- FormalChem.ComputationalChemistry.MolecularMechanicsForceField.dihedral_rigid
- FormalChem.ComputationalChemistry.MolecularMechanicsForceField.potential_rigid
- FormalChem.ComputationalChemistry.MolecularMechanicsForceField.sum_force_eq_zero
- FormalChem.ComputationalChemistry.MolecularMechanicsForceField.sum_torque_eq_zero
- FormalChem.ComputationalChemistry.MolecularMechanicsForceField.stretchEnergy_nonneg
- FormalChem.ComputationalChemistry.MolecularMechanicsForceField.bendEnergy_nonneg
- FormalChem.ComputationalChemistry.MolecularMechanicsForceField.harmonic_equilibrium_global_min
- FormalChem.ComputationalChemistry.MolecularMechanicsForceField.potential_equilibrium_global_min
- FormalChem.ComputationalChemistry.MolecularMechanicsForceField.spanningTree_chord_count
- FormalChem.ComputationalChemistry.MolecularMechanicsForceField.zMatrixSlot_count
- FormalChem.ComputationalChemistry.MolecularMechanicsForceField.potential_smoothAt
- FormalChem.ComputationalChemistry.MolecularMechanicsForceField.localMin_force_and_curvature
- FormalChem.ComputationalChemistry.MolecularMechanicsForceField.localMin_of_minimizing_sequence
```

### `SA-M4-W6-CellEfficiency-v4`

```yaml
record_id: SA-M4-W6-CellEfficiency-v4
audit_kind: catalog_entry
entry_id: M4-W6-CellEfficiency
module: FormalChem/Electrochemistry/CellEfficiency.lean
watched_files:
- Chemlib/Electrochemistry/ButlerVolmer.lean
- Chemlib/Electrochemistry/ElectrochemicalPotential.lean
- Chemlib/Electrochemistry/InterfaceKinetics.lean
- Chemlib/Electrochemistry/Marcus.lean
- Chemlib/Electrochemistry/NernstEquation.lean
- Chemlib/Electrochemistry/TafelKinetics.lean
- Chemlib/Foundations/Premises.lean
- Chemlib/Kinetics/ArrheniusLaw.lean
- Chemlib/Kinetics/CollisionTheory.lean
- Chemlib/Kinetics/TransitionStateTheory.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/StatisticalMechanics/Equipartition.lean
- Chemlib/Thermodynamics/ChemicalEquilibrium.lean
- Chemlib/Thermodynamics/ChemicalPotential.lean
- Chemlib/Thermodynamics/GibbsHelmholtz.lean
- Chemlib/Thermodynamics/MaxwellRelations.lean
- Chemlib/Thermodynamics/OpenThermodynamics.lean
- FormalChem/Electrochemistry/CellEfficiency.lean
- FormalChem/Electrochemistry/OverpotentialDecomposition.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 04cd1e9cfa2b45fab1e636beb00178ad0a52ea58
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_with_caveats
  deepseek_v4_1_flash: verified_with_caveats
verdict: verified_with_caveats
caveats:
- Steady-state lumped cell model excludes crossover, ageing, heat integration, and auxiliary loads; ohmic peak-power assumes
  constant area-specific resistance, and transport theorems require positive bulk equilibrium voltage, nonnegative scale,
  nonpositive flux, and sub-limiting flux.
- Lean's totalized division and Real.log make algebraic identities such as drivenVoltage_nernst_eq_gibbs_add_loss and energyEfficiency_eq_voltage_mul_faradaic
  hold unconditionally, while physical interpretation requires positive denominators and nonnegative losses.
provenance:
  independent_of_author: true
  generating_model_family: gpt
  review_commit: 04cd1e9cfa2b45fab1e636beb00178ad0a52ea58
audited_declarations_count: 19
audited_declarations:
- FormalChem.Electrochemistry.CellEfficiency.drivenVoltage_nernst_eq_gibbs_add_loss
- FormalChem.Electrochemistry.CellEfficiency.faradaicEfficiency_mem_unitInterval
- FormalChem.Electrochemistry.CellEfficiency.faradaicEfficiency_eq_one_iff
- FormalChem.Electrochemistry.CellEfficiency.driven_voltageEfficiency_mem_unitInterval
- FormalChem.Electrochemistry.CellEfficiency.energyEfficiency_eq_voltage_mul_faradaic
- FormalChem.Electrochemistry.CellEfficiency.driven_energyEfficiency_mem_unitInterval
- FormalChem.Electrochemistry.CellEfficiency.polarization_power_balance
- FormalChem.Electrochemistry.CellEfficiency.input_sub_useful_power
- FormalChem.Electrochemistry.CellEfficiency.driven_energyEfficiency_eq_one_iff
- FormalChem.Electrochemistry.CellEfficiency.energyEfficiency_strictAntiOn_overpotential
- FormalChem.Electrochemistry.CellEfficiency.energyEfficiency_strictMonoOn_reversibleVoltage
- FormalChem.Electrochemistry.CellEfficiency.discharge_voltageEfficiency_mem_unitInterval
- FormalChem.Electrochemistry.CellEfficiency.ohmicPower_peak_gap
- FormalChem.Electrochemistry.CellEfficiency.ohmicPower_le_peak
- FormalChem.Electrochemistry.CellEfficiency.ohmicPower_eq_peak_iff
- FormalChem.Electrochemistry.CellEfficiency.drivenVoltage_of_transport_kinetics
- FormalChem.Electrochemistry.CellEfficiency.driven_voltageEfficiency_of_transport_kinetics
- FormalChem.Electrochemistry.CellEfficiency.driven_energyEfficiency_of_transport_kinetics
- FormalChem.Electrochemistry.CellEfficiency.ohmicPower_of_potentialProfile
```

### `SA-M4-W6-FaradayLaws-v2`

```yaml
record_id: SA-M4-W6-FaradayLaws-v2
audit_kind: catalog_entry
entry_id: M4-W6-FaradayLaws
module: FormalChem/Electrochemistry/FaradayLaws.lean
watched_files:
- Chemlib/Foundations/Stoichiometry.lean
- Chemlib/Foundations/Units.lean
- Chemlib/Meta/Attributes.lean
- Chemlib/Meta/DimEq.lean
- Chemlib/Meta/SimpSets.lean
- FormalChem/Electrochemistry/FaradayLaws.lean
- lake-manifest.json
- lean-toolchain
audited_commit: acac4857689624f5072d1f110b5be39605800162
scope: derivation_depth_dual_blind_audit
derived_status: fresh
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_with_caveats
  kimi_k3_1_pro: verified_with_caveats
verdict: verified_with_caveats
caveats:
- Each branch run is a single-pathway stoichiometric electrolysis whose entire branch current drives one reaction; parallel
  pathways are represented only as an explicit finite sum of branch currents plus a separate integrable capacitive current,
  without competitive kinetics, double-layer dynamics, chemical dissolution, or non-stoichiometric deposits.
- Integrated extents, charges, and masses are signed oriented interval integrals; Faradaic efficiencies require positive total
  charge and a common sign convention, while derivative and multi-pathway laws require continuous current or product rate
  and an integrable capacitive current.
- The multi-pathway efficiency sum is at most one only for nonnegative net capacitive charge and equals one exactly when that
  net capacitive charge vanishes; branch efficiencies are bookkeeping ratios rather than mechanistic selectivities.
- The dimensional bridge verifies coherent SI base dimensions for M*Q/(z*F) = mass and adds no unit conversions or positivity
  beyond ModelAssumptions.
provenance:
  independent_of_author: true
  review_commit: acac4857689624f5072d1f110b5be39605800162
audited_declarations_count: 23
audited_declarations:
- FormalChem.Electrochemistry.FaradayLaws.electronRate_eq_stoich
- FormalChem.Electrochemistry.FaradayLaws.passedCharge_add_adjacent
- FormalChem.Electrochemistry.FaradayLaws.passedCharge_constant
- FormalChem.Electrochemistry.FaradayLaws.current_eq_faraday_mul_rate
- FormalChem.Electrochemistry.FaradayLaws.charge_eq_faraday_mul_extent
- FormalChem.Electrochemistry.FaradayLaws.faradayFirstLaw
- FormalChem.Electrochemistry.FaradayLaws.depositedMass_scales_with_charge
- FormalChem.Electrochemistry.FaradayLaws.depositedMass_lt_of_charge_lt
- FormalChem.Electrochemistry.FaradayLaws.equalCharge_mass_cross_mul
- FormalChem.Electrochemistry.FaradayLaws.faradaySecondLaw
- FormalChem.Electrochemistry.FaradayLaws.series_charge_eq
- FormalChem.Electrochemistry.FaradayLaws.series_electron_amount_eq
- FormalChem.Electrochemistry.FaradayLaws.efficiency_mem_unitInterval
- FormalChem.Electrochemistry.FaradayLaws.efficiency_eq_one_iff
- FormalChem.Electrochemistry.FaradayLaws.efficiency_singlePathway
- FormalChem.Electrochemistry.FaradayLaws.modelAssumptions_nonempty
- FormalChem.Electrochemistry.FaradayLaws.passedCharge_hasDerivAt
- FormalChem.Electrochemistry.FaradayLaws.depositedMass_hasDerivAt
- FormalChem.Electrochemistry.FaradayLaws.multiPathway_charge_conservation
- FormalChem.Electrochemistry.FaradayLaws.multiPathway_efficiency_sum_le_one
- FormalChem.Electrochemistry.FaradayLaws.multiPathway_efficiency_sum_eq_one_iff
- FormalChem.Electrochemistry.FaradayLaws.faradayMass_dim
- FormalChem.Electrochemistry.FaradayLaws.depositedMassQuantity_eq_faradayFirstLaw
```

### `SA-M4-W7-SolubilityProduct-v2`

```yaml
record_id: SA-M4-W7-SolubilityProduct-v2
audit_kind: catalog_entry
entry_id: M4-W7-SolubilityProduct
module: FormalChem/EnvironmentalAndGeochemistry/SolubilityProduct.lean
watched_files:
- Chemlib/Kinetics/MassAction.lean
- Chemlib/Kinetics/Network.lean
- Chemlib/Meta/SimpSets.lean
- FormalChem/AnalyticalChemistry/SolubilityProductPrecipitation.lean
- FormalChem/EnvironmentalAndGeochemistry/SolubilityProduct.lean
- lake-manifest.json
- lean-toolchain
audited_commit: e883850d8250613acd4739dcafac80f76fbf6a98
scope: Wave A boilerplate ModelAssumptions retirement full-module dual-blind re-audit (16 declarations)
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_faithful
  deepseek_v4_1_flash: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  independent_of_author: true
  review_commit: e883850d8250613acd4739dcafac80f76fbf6a98
audited_declarations_count: 16
audited_declarations:
- FormalChem.EnvironmentalAndGeochemistry.SolubilityProduct.ionProduct_eq
- FormalChem.EnvironmentalAndGeochemistry.SolubilityProduct.detailedBalance_iff
- FormalChem.EnvironmentalAndGeochemistry.SolubilityProduct.pureWater_product
- FormalChem.EnvironmentalAndGeochemistry.SolubilityProduct.dissolutionProduct_strictMonoOn
- FormalChem.EnvironmentalAndGeochemistry.SolubilityProduct.existsUnique_solubility
- FormalChem.EnvironmentalAndGeochemistry.SolubilityProduct.solubility_spec
- FormalChem.EnvironmentalAndGeochemistry.SolubilityProduct.pureWater_solubility
- FormalChem.EnvironmentalAndGeochemistry.SolubilityProduct.solubility_strictAnti
- FormalChem.EnvironmentalAndGeochemistry.SolubilityProduct.commonIon_lt_pureWater
- FormalChem.EnvironmentalAndGeochemistry.SolubilityProduct.precipitationGibbs_eq_neg_log_ratio
- FormalChem.EnvironmentalAndGeochemistry.SolubilityProduct.precipitation_favorable_iff
- FormalChem.EnvironmentalAndGeochemistry.SolubilityProduct.chemicalEquilibrium_iff
- FormalChem.EnvironmentalAndGeochemistry.SolubilityProduct.saturationIndex_pos_iff
- FormalChem.EnvironmentalAndGeochemistry.SolubilityProduct.saturationIndex_neg_iff
- FormalChem.EnvironmentalAndGeochemistry.SolubilityProduct.saturationIndex_zero_iff
- FormalChem.EnvironmentalAndGeochemistry.SolubilityProduct.modelAssumptions_nonempty
```

### `SA-M4-W7-BirkhoffVonNeumann-v2`

```yaml
record_id: SA-M4-W7-BirkhoffVonNeumann-v2
audit_kind: catalog_entry
entry_id: M4-W7-BirkhoffVonNeumann
module: FormalChem/Foundations/BirkhoffVonNeumann.lean
watched_files:
- FormalChem/Foundations/BirkhoffVonNeumann.lean
- lake-manifest.json
- lean-toolchain
audited_commit: de75f6e50398d0b103a240736233c4b238979d8b
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_faithful
  deepseek_v4_1_flash: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  independent_of_author: true
  generating_model_family: gpt
  review_commit: de75f6e50398d0b103a240736233c4b238979d8b
audited_declarations_count: 15
audited_declarations:
- FormalChem.Foundations.BirkhoffVonNeumann.hallCondition
- FormalChem.Foundations.BirkhoffVonNeumann.existsPositivePermutation
- FormalChem.Foundations.BirkhoffVonNeumann.existsMatchingSubtraction
- FormalChem.Foundations.BirkhoffVonNeumann.scaledPermutationDecomposition
- FormalChem.Foundations.BirkhoffVonNeumann.convexCombination
- FormalChem.Foundations.BirkhoffVonNeumann.polytope_eq_convexHull
- FormalChem.Foundations.BirkhoffVonNeumann.entry_mem_unitInterval
- FormalChem.Foundations.BirkhoffVonNeumann.permutation_extreme
- FormalChem.Foundations.BirkhoffVonNeumann.extremePoints_eq_permutations
- FormalChem.Foundations.BirkhoffVonNeumann.weightedPermutations_mem
- FormalChem.Foundations.BirkhoffVonNeumann.linearValue_eq_average
- FormalChem.Foundations.BirkhoffVonNeumann.linearUpperBound_iff
- FormalChem.Foundations.BirkhoffVonNeumann.linearMaximum
- FormalChem.Foundations.BirkhoffVonNeumann.linearMinimum
- FormalChem.Foundations.BirkhoffVonNeumann.average_eq_bound_iff
```

### `SA-M4-W7-SylvesterInertia-v2`

```yaml
record_id: SA-M4-W7-SylvesterInertia-v2
audit_kind: catalog_entry
entry_id: M4-W7-SylvesterInertia
module: FormalChem/Foundations/SylvesterInertia.lean
watched_files:
- FormalChem/Foundations/SylvesterInertia.lean
- lake-manifest.json
- lean-toolchain
audited_commit: de75f6e50398d0b103a240736233c4b238979d8b
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_faithful
  deepseek_v4_1_flash: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  independent_of_author: true
  generating_model_family: gpt
  review_commit: de75f6e50398d0b103a240736233c4b238979d8b
audited_declarations_count: 15
audited_declarations:
- FormalChem.Foundations.SylvesterInertia.quadraticForm_congruence
- FormalChem.Foundations.SylvesterInertia.positiveIndex_isGreatest
- FormalChem.Foundations.SylvesterInertia.negativeIndex_isGreatest
- FormalChem.Foundations.SylvesterInertia.inertia_congruence
- FormalChem.Foundations.SylvesterInertia.inertia_dimension
- FormalChem.Foundations.SylvesterInertia.inertia_diagonal
- FormalChem.Foundations.SylvesterInertia.positiveIndex_eq_eigenvalueCount
- FormalChem.Foundations.SylvesterInertia.negativeIndex_eq_eigenvalueCount
- FormalChem.Foundations.SylvesterInertia.nullity_eq_zeroEigenvalueCount
- FormalChem.Foundations.SylvesterInertia.eigenvalueCounts_congruence
- FormalChem.Foundations.SylvesterInertia.exists_signDiagonal
- FormalChem.Foundations.SylvesterInertia.posDef_iff_leadingMinors
- FormalChem.Foundations.SylvesterInertia.morseIndex_congruence
- FormalChem.Foundations.SylvesterInertia.minimumCurvature_congruence
- FormalChem.Foundations.SylvesterInertia.stationaryHessian_coordinateChange
```

### `SA-M4-W7-PositronAnnihilationPairProduction-v2`

```yaml
record_id: SA-M4-W7-PositronAnnihilationPairProduction-v2
audit_kind: catalog_entry
entry_id: M4-W7-PositronAnnihilationPairProduction
module: FormalChem/NuclearAndRadiochemistry/PositronAnnihilationPairProduction.lean
watched_files:
- FormalChem/NuclearAndRadiochemistry/PositronAnnihilationPairProduction.lean
- lake-manifest.json
- lean-toolchain
audited_commit: de75f6e50398d0b103a240736233c4b238979d8b
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_with_caveats
  deepseek_v4_1_flash: verified_with_caveats
verdict: verified_with_caveats
caveats:
- Longitudinal Doppler results use a first-order model in bound-electron momentum, neglect binding and kinetic energy corrections
  to the energy sum, and exclude three-photon channels.
- The 511 keV rest energy is rounded, and pair thresholds are purely kinematic (independent of cross section) for a target
  initially at rest.
provenance:
  independent_of_author: true
  generating_model_family: gpt
  review_commit: de75f6e50398d0b103a240736233c4b238979d8b
audited_declarations_count: 15
audited_declarations:
- FormalChem.NuclearAndRadiochemistry.PositronAnnihilationPairProduction.mass_shell
- FormalChem.NuclearAndRadiochemistry.PositronAnnihilationPairProduction.massive_pair_timelike
- FormalChem.NuclearAndRadiochemistry.PositronAnnihilationPairProduction.no_single_photon_annihilation
- FormalChem.NuclearAndRadiochemistry.PositronAnnihilationPairProduction.no_vacuum_pair_production
- FormalChem.NuclearAndRadiochemistry.PositronAnnihilationPairProduction.rest_photon_energies
- FormalChem.NuclearAndRadiochemistry.PositronAnnihilationPairProduction.rest_photons_back_to_back
- FormalChem.NuclearAndRadiochemistry.PositronAnnihilationPairProduction.annihilation_line_keV
- FormalChem.NuclearAndRadiochemistry.PositronAnnihilationPairProduction.photon_target_invariant
- FormalChem.NuclearAndRadiochemistry.PositronAnnihilationPairProduction.final_invariant_lower_bound
- FormalChem.NuclearAndRadiochemistry.PositronAnnihilationPairProduction.nuclear_pair_threshold
- FormalChem.NuclearAndRadiochemistry.PositronAnnihilationPairProduction.no_pair_below_1_022_MeV
- FormalChem.NuclearAndRadiochemistry.PositronAnnihilationPairProduction.free_electron_triplet_threshold
- FormalChem.NuclearAndRadiochemistry.PositronAnnihilationPairProduction.longitudinal_doppler_shift
- FormalChem.NuclearAndRadiochemistry.PositronAnnihilationPairProduction.doppler_line_width
- FormalChem.NuclearAndRadiochemistry.PositronAnnihilationPairProduction.momentum_width_from_line
```

### `SA-M4-W7-RadiationDoseShielding-v3`

```yaml
record_id: SA-M4-W7-RadiationDoseShielding-v3
audit_kind: catalog_entry
entry_id: M4-W7-RadiationDoseShielding
module: FormalChem/NuclearAndRadiochemistry/RadiationDoseShielding.lean
watched_files:
- Chemlib/NuclearAndRadiochemistry/DecayChains.lean
- Chemlib/NuclearAndRadiochemistry/RadiationAttenuation.lean
- FormalChem/NuclearAndRadiochemistry/RadiationDoseShielding.lean
- lake-manifest.json
- lean-toolchain
audited_commit: e883850d8250613acd4739dcafac80f76fbf6a98
scope: Wave A boilerplate ModelAssumptions retirement full-module dual-blind re-audit (15 declarations)
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_with_caveats
  deepseek_v4_1_flash: verified_faithful
verdict: verified_with_caveats
caveats:
- Absorbed, equivalent, and effective dose, inverse-square fluence, exponential transmission, buildup, and time-distance-shielding
  equalities and bounds carry explicit nonnegativity and positivity hypotheses on each individual theorem.
provenance:
  independent_of_author: true
  review_commit: e883850d8250613acd4739dcafac80f76fbf6a98
audited_declarations_count: 15
audited_declarations:
- FormalChem.NuclearAndRadiochemistry.RadiationDoseShielding.absorbedDose_of_energy_derivative
- FormalChem.NuclearAndRadiochemistry.RadiationDoseShielding.absorbedDose_uniform
- FormalChem.NuclearAndRadiochemistry.RadiationDoseShielding.equivalentDose_single
- FormalChem.NuclearAndRadiochemistry.RadiationDoseShielding.effectiveDose_uniform
- FormalChem.NuclearAndRadiochemistry.RadiationDoseShielding.effectiveDose_bounds
- FormalChem.NuclearAndRadiochemistry.RadiationDoseShielding.fluence_of_sphere_balance
- FormalChem.NuclearAndRadiochemistry.RadiationDoseShielding.fluence_inverse_square
- FormalChem.NuclearAndRadiochemistry.RadiationDoseShielding.doseRate_inverse_square
- FormalChem.NuclearAndRadiochemistry.RadiationDoseShielding.doseRate_double_distance
- FormalChem.NuclearAndRadiochemistry.RadiationDoseShielding.transmission_of_removal
- FormalChem.NuclearAndRadiochemistry.RadiationDoseShielding.transmission_bounds
- FormalChem.NuclearAndRadiochemistry.RadiationDoseShielding.shieldedRate_with_buildup
- FormalChem.NuclearAndRadiochemistry.RadiationDoseShielding.primaryRate_le_shieldedRate
- FormalChem.NuclearAndRadiochemistry.RadiationDoseShielding.exposureDose_constant
- FormalChem.NuclearAndRadiochemistry.RadiationDoseShielding.time_distance_shielding
```

### `SA-M4-W7-RadiochemicalYield-v2`

```yaml
record_id: SA-M4-W7-RadiochemicalYield-v2
audit_kind: catalog_entry
entry_id: M4-W7-RadiochemicalYield
module: FormalChem/NuclearAndRadiochemistry/RadiochemicalYield.lean
watched_files:
- Chemlib/NuclearAndRadiochemistry/RadiocarbonDating.lean
- FormalChem/NuclearAndRadiochemistry/RadiochemicalYield.lean
- lake-manifest.json
- lean-toolchain
audited_commit: e883850d8250613acd4739dcafac80f76fbf6a98
scope: Wave A boilerplate ModelAssumptions retirement full-module dual-blind re-audit (15 declarations)
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_faithful
  kimi_k3_1_pro: verified_with_caveats
verdict: verified_with_caveats
caveats:
- Decay correction, mass-activity conversion, carrier-free bounds, and isotope dilution require positive activity/mass parameters,
  recovery in (0, 1], and nonnegative elapsed time supplied per theorem.
provenance:
  independent_of_author: true
  review_commit: e883850d8250613acd4739dcafac80f76fbf6a98
audited_declarations_count: 15
audited_declarations:
- FormalChem.NuclearAndRadiochemistry.RadiochemicalYield.trueActivity_of_measured
- FormalChem.NuclearAndRadiochemistry.RadiochemicalYield.uncorrectedYield_eq
- FormalChem.NuclearAndRadiochemistry.RadiochemicalYield.decayCorrectedYield_eq
- FormalChem.NuclearAndRadiochemistry.RadiochemicalYield.decayCorrectedYield_of_uncorrected
- FormalChem.NuclearAndRadiochemistry.RadiochemicalYield.rate_of_halfLife
- FormalChem.NuclearAndRadiochemistry.RadiochemicalYield.activity_eq_mass_mul
- FormalChem.NuclearAndRadiochemistry.RadiochemicalYield.specificActivity_eq_massFraction
- FormalChem.NuclearAndRadiochemistry.RadiochemicalYield.carrierFree_specificActivity
- FormalChem.NuclearAndRadiochemistry.RadiochemicalYield.specificActivity_le_carrierFree
- FormalChem.NuclearAndRadiochemistry.RadiochemicalYield.specificActivity_eq_max_iff
- FormalChem.NuclearAndRadiochemistry.RadiochemicalYield.carrierFree_specificActivity_of_halfLife
- FormalChem.NuclearAndRadiochemistry.RadiochemicalYield.carrierFree_mass_of_activity_halfLife
- FormalChem.NuclearAndRadiochemistry.RadiochemicalYield.mass_lt_of_specificActivity_gt
- FormalChem.NuclearAndRadiochemistry.RadiochemicalYield.aliquot_specificActivity
- FormalChem.NuclearAndRadiochemistry.RadiochemicalYield.isotopeDilution_unknownMass
```

### `SA-M4-W7-AlkaneConformationalAnalysis-v5`

```yaml
record_id: SA-M4-W7-AlkaneConformationalAnalysis-v5
audit_kind: catalog_entry
entry_id: M4-W7-AlkaneConformationalAnalysis
module: FormalChem/OrganicAndInorganic/AlkaneConformationalAnalysis.lean
watched_files:
- Chemlib/Meta/SimpSets.lean
- Chemlib/StatisticalMechanics/BoltzmannGibbs.lean
- FormalChem/OrganicAndInorganic/AlkaneConformationalAnalysis.lean
- lake-manifest.json
- lean-toolchain
audited_commit: de75f6e50398d0b103a240736233c4b238979d8b
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_faithful
  deepseek_v4_1_flash: verified_with_caveats
verdict: verified_with_caveats
caveats:
- Three-state rigid-rotor canonical ensemble with equal intrawell factors and fitted profiles (no absolute barrier or solvent
  effects); rotamer definitions use totalized division at R*T = 0 while thermal theorems require R, T > 0.
provenance:
  independent_of_author: true
  generating_model_family: gpt
  review_commit: de75f6e50398d0b103a240736233c4b238979d8b
audited_declarations_count: 22
audited_declarations:
- FormalChem.OrganicAndInorganic.AlkaneConformationalAnalysis.ethane_periodic
- FormalChem.OrganicAndInorganic.AlkaneConformationalAnalysis.ethane_derivatives
- FormalChem.OrganicAndInorganic.AlkaneConformationalAnalysis.ethane_stationary_curvature
- FormalChem.OrganicAndInorganic.AlkaneConformationalAnalysis.ethane_global_minima
- FormalChem.OrganicAndInorganic.AlkaneConformationalAnalysis.ethane_global_maxima
- FormalChem.OrganicAndInorganic.AlkaneConformationalAnalysis.butane_periodic
- FormalChem.OrganicAndInorganic.AlkaneConformationalAnalysis.butane_derivatives
- FormalChem.OrganicAndInorganic.AlkaneConformationalAnalysis.butane_stationary_iff
- FormalChem.OrganicAndInorganic.AlkaneConformationalAnalysis.butane_anti_unique_minimum
- FormalChem.OrganicAndInorganic.AlkaneConformationalAnalysis.butane_gauche_minima
- FormalChem.OrganicAndInorganic.AlkaneConformationalAnalysis.butane_eclipsed_maxima
- FormalChem.OrganicAndInorganic.AlkaneConformationalAnalysis.populations_sum_one
- FormalChem.OrganicAndInorganic.AlkaneConformationalAnalysis.anti_to_gauche_ratio
- FormalChem.OrganicAndInorganic.AlkaneConformationalAnalysis.gauche_populations_equal
- FormalChem.OrganicAndInorganic.AlkaneConformationalAnalysis.total_gauche_to_anti_ratio
- FormalChem.OrganicAndInorganic.AlkaneConformationalAnalysis.butane_eq_work_integral
- FormalChem.OrganicAndInorganic.AlkaneConformationalAnalysis.ethane_eq_work_integral
- FormalChem.OrganicAndInorganic.AlkaneConformationalAnalysis.rotamer_partitionFunction_eq
- FormalChem.OrganicAndInorganic.AlkaneConformationalAnalysis.rotamer_meanEnergy_eq
- FormalChem.OrganicAndInorganic.AlkaneConformationalAnalysis.rotamer_heatCapacity_pos
- FormalChem.OrganicAndInorganic.AlkaneConformationalAnalysis.rotamer_anti_tendsto_highT
- FormalChem.OrganicAndInorganic.AlkaneConformationalAnalysis.rotamer_anti_tendsto_lowT
```

### `SA-M4-W6-FirstLawCycle-v1`

```yaml
record_id: SA-M4-W6-FirstLawCycle-v1
audit_kind: catalog_entry
entry_id: M4-W6-FirstLawCycle
module: FormalChem/Thermodynamics/FirstLawCycle.lean
watched_files:
- FormalChem/Thermodynamics/FirstLawCycle.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 086c7b7d619e1ad06ccfa0586fdeb0467392b0fa
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  gemini_4_neon: verified_faithful
  gpt_6_2_astra: verified_faithful
verdict: verified_faithful
audited_declarations_count: 16
audited_declarations:
- FormalChem.Thermodynamics.FirstLawCycle.balance_append
- FormalChem.Thermodynamics.FirstLawCycle.cycle_heat_add_workOn
- FormalChem.Thermodynamics.FirstLawCycle.balance_return
- FormalChem.Thermodynamics.FirstLawCycle.balance_path_independent
- FormalChem.Thermodynamics.FirstLawCycle.internalEnergy_self
- FormalChem.Thermodynamics.FirstLawCycle.internalEnergy_difference
- FormalChem.Thermodynamics.FirstLawCycle.internalEnergy_change_reference
- FormalChem.Thermodynamics.FirstLawCycle.balance_zero_iff_energy_eq
- FormalChem.Thermodynamics.FirstLawCycle.internalEnergy_unique_up_to_constant
- FormalChem.Thermodynamics.FirstLawCycle.heat_difference_eq_work_difference
- FormalChem.Thermodynamics.FirstLawCycle.adiabatic_work_eq_energy_decrease
- FormalChem.Thermodynamics.FirstLawCycle.adiabatic_work_unique
- FormalChem.Thermodynamics.FirstLawCycle.adiabatic_cycle_work_zero
- FormalChem.Thermodynamics.FirstLawCycle.adiabatic_work_from_other_path
- FormalChem.Thermodynamics.FirstLawCycle.internalEnergy_hasFDerivAt
- FormalChem.Thermodynamics.FirstLawCycle.modelAssumptions_nonempty
```

### `SA-M4-W10-MethodValidationStatistics-v2`

```yaml
record_id: SA-M4-W10-MethodValidationStatistics-v2
audit_kind: catalog_entry
entry_id: M4-W10-MethodValidationStatistics
module: FormalChem/AnalyticalChemistry/MethodValidationStatistics.lean
watched_files:
- FormalChem/AnalyticalChemistry/MethodValidationStatistics.lean
- lake-manifest.json
- lean-toolchain
audited_commit: de75f6e50398d0b103a240736233c4b238979d8b
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_faithful
  deepseek_v4_1_flash: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  independent_of_author: true
  generating_model_family: gpt
  review_commit: de75f6e50398d0b103a240736233c4b238979d8b
audited_declarations_count: 15
audited_declarations:
- FormalChem.AnalyticalChemistry.MethodValidationStatistics.residualSS_eq
- FormalChem.AnalyticalChemistry.MethodValidationStatistics.mse_eq_bias_sq_add_variance
- FormalChem.AnalyticalChemistry.MethodValidationStatistics.mse_eq_variance_iff_unbiased
- FormalChem.AnalyticalChemistry.MethodValidationStatistics.variance_sampleMean
- FormalChem.AnalyticalChemistry.MethodValidationStatistics.sampleVariance_unbiased
- FormalChem.AnalyticalChemistry.MethodValidationStatistics.totalVariance_repeatability_betweenLabs
- FormalChem.AnalyticalChemistry.MethodValidationStatistics.spikeRecovery_affine
- FormalChem.AnalyticalChemistry.MethodValidationStatistics.sampleVariance_scaled_law
- FormalChem.AnalyticalChemistry.MethodValidationStatistics.tStatistic_hasLaw
- FormalChem.AnalyticalChemistry.MethodValidationStatistics.t_reject_iff
- FormalChem.AnalyticalChemistry.MethodValidationStatistics.t_test_size
- FormalChem.AnalyticalChemistry.MethodValidationStatistics.varianceRatio_hasLaw
- FormalChem.AnalyticalChemistry.MethodValidationStatistics.f_test_size
- FormalChem.AnalyticalChemistry.MethodValidationStatistics.dixonQ_mem_unitInterval
- FormalChem.AnalyticalChemistry.MethodValidationStatistics.dixon_reject_iff
```

### `SA-M4-W10-PhotometricErrorPropagation-v2`

```yaml
record_id: SA-M4-W10-PhotometricErrorPropagation-v2
audit_kind: catalog_entry
entry_id: M4-W10-PhotometricErrorPropagation
module: FormalChem/AnalyticalChemistry/PhotometricErrorPropagation.lean
watched_files:
- FormalChem/AnalyticalChemistry/BeerLambert.lean
- FormalChem/AnalyticalChemistry/PhotometricErrorPropagation.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 03d4faae880f00be659f5ba517e4b69e5282e560
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_with_caveats
  gemini_4_neon: verified_with_caveats
verdict: verified_with_caveats
caveats:
- Ideal single-wavelength Beer-Lambert slab with constant attenuation coefficient and additive transmittance noise, excluding
  stray light, source drift and spectral overlap.
- The optimum statement concerns the first-order additive-noise error curve at unit natural optical depth and carries no statistical
  noise model.
provenance:
  independent_of_author: true
  review_commit: 03d4faae880f00be659f5ba517e4b69e5282e560
audited_declarations_count: 18
audited_declarations:
- FormalChem.AnalyticalChemistry.PhotometricErrorPropagation.absorbance_hasDerivAt
- FormalChem.AnalyticalChemistry.PhotometricErrorPropagation.beer_lambert
- FormalChem.AnalyticalChemistry.PhotometricErrorPropagation.concentration_hasDerivAt
- FormalChem.AnalyticalChemistry.PhotometricErrorPropagation.differential_relative_error
- FormalChem.AnalyticalChemistry.PhotometricErrorPropagation.additive_error
- FormalChem.AnalyticalChemistry.PhotometricErrorPropagation.shot_noise_error
- FormalChem.AnalyticalChemistry.PhotometricErrorPropagation.depthCurve_hasDerivAt
- FormalChem.AnalyticalChemistry.PhotometricErrorPropagation.errorCurve_hasDerivAt
- FormalChem.AnalyticalChemistry.PhotometricErrorPropagation.additive_unique_min
- FormalChem.AnalyticalChemistry.PhotometricErrorPropagation.shot_noise_unique_min
- FormalChem.AnalyticalChemistry.PhotometricErrorPropagation.optimum_absorbances
- FormalChem.AnalyticalChemistry.PhotometricErrorPropagation.errorCurve_at_zero
- FormalChem.AnalyticalChemistry.PhotometricErrorPropagation.errorCurve_at_one
- FormalChem.AnalyticalChemistry.PhotometricErrorPropagation.multiplicative_error
- FormalChem.AnalyticalChemistry.PhotometricErrorPropagation.multiplicative_strictMono
- FormalChem.AnalyticalChemistry.PhotometricErrorPropagation.modelAssumptions_nonempty
- FormalChem.AnalyticalChemistry.PhotometricErrorPropagation.transmittance_of_radiativeAttenuation
- FormalChem.AnalyticalChemistry.PhotometricErrorPropagation.radiativeAttenuation_error_bound
```

### `SA-M4-W10-StandardAdditionAndInternalStandard-v3`

```yaml
record_id: SA-M4-W10-StandardAdditionAndInternalStandard-v3
audit_kind: catalog_entry
entry_id: M4-W10-StandardAdditionAndInternalStandard
module: FormalChem/AnalyticalChemistry/StandardAdditionAndInternalStandard.lean
watched_files:
- FormalChem/AnalyticalChemistry/StandardAdditionAndInternalStandard.lean
- lake-manifest.json
- lean-toolchain
audited_commit: e69c38e1d45711e2d9b4be4c88878a2c06458935
scope: Wave C L1 -> L2 model-derived upgrade and full-module dual-blind semantic audit (22 declarations)
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_with_caveats
  deepseek_v4_1_flash: verified_with_caveats
verdict: verified_with_caveats
caveats:
- The OLS slope and intercept recovery theorems assume an exact noiseless affine calibration response on a finite spike design
  with positive centered sum of squares.
- standardAdditionEstimator assumes known blank and matrix sensitivity with additive zero-mean finite-variance noise on a
  single reading, while internalStandardEstimator assumes an exact common positive multiplicative gain with no independent
  channel noise or drift.
provenance:
  independent_of_author: true
  review_commit: e69c38e1d45711e2d9b4be4c88878a2c06458935
audited_declarations_count: 22
audited_declarations:
- FormalChem.AnalyticalChemistry.StandardAdditionAndInternalStandard.signal_increment
- FormalChem.AnalyticalChemistry.StandardAdditionAndInternalStandard.spikeSlope_eq
- FormalChem.AnalyticalChemistry.StandardAdditionAndInternalStandard.xIntercept_eq
- FormalChem.AnalyticalChemistry.StandardAdditionAndInternalStandard.signal_zero_iff
- FormalChem.AnalyticalChemistry.StandardAdditionAndInternalStandard.blank_free_xIntercept
- FormalChem.AnalyticalChemistry.StandardAdditionAndInternalStandard.matrix_factor_invariance
- FormalChem.AnalyticalChemistry.StandardAdditionAndInternalStandard.amount_bias
- FormalChem.AnalyticalChemistry.StandardAdditionAndInternalStandard.nonzero_blank_bias
- FormalChem.AnalyticalChemistry.StandardAdditionAndInternalStandard.blank_subtraction_recovers_amount
- FormalChem.AnalyticalChemistry.StandardAdditionAndInternalStandard.channel_gain_scaling
- FormalChem.AnalyticalChemistry.StandardAdditionAndInternalStandard.signal_ratio_cancel
- FormalChem.AnalyticalChemistry.StandardAdditionAndInternalStandard.signal_ratio_gain_invariant
- FormalChem.AnalyticalChemistry.StandardAdditionAndInternalStandard.signal_ratio_response_factor
- FormalChem.AnalyticalChemistry.StandardAdditionAndInternalStandard.signal_ratio_linear
- FormalChem.AnalyticalChemistry.StandardAdditionAndInternalStandard.ratio_recovers_amount
- FormalChem.AnalyticalChemistry.StandardAdditionAndInternalStandard.ols_slope_recovers_sensitivity
- FormalChem.AnalyticalChemistry.StandardAdditionAndInternalStandard.ols_intercept_recovers_amount
- FormalChem.AnalyticalChemistry.StandardAdditionAndInternalStandard.standardAddition_estimator_unbiased
- FormalChem.AnalyticalChemistry.StandardAdditionAndInternalStandard.standardAddition_estimator_variance
- FormalChem.AnalyticalChemistry.StandardAdditionAndInternalStandard.internalStandard_randomGain_invariance
- FormalChem.AnalyticalChemistry.StandardAdditionAndInternalStandard.internalStandard_estimator_exact
- FormalChem.AnalyticalChemistry.StandardAdditionAndInternalStandard.internalStandard_estimator_variance_zero
```

### `SA-M4-W10-WeightedCalibrationRegression-v1`

```yaml
record_id: SA-M4-W10-WeightedCalibrationRegression-v1
audit_kind: catalog_entry
entry_id: M4-W10-WeightedCalibrationRegression
module: FormalChem/AnalyticalChemistry/WeightedCalibrationRegression.lean
watched_files:
- FormalChem/AnalyticalChemistry/WeightedCalibrationRegression.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 086c7b7d619e1ad06ccfa0586fdeb0467392b0fa
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  gemini_4_neon: verified_faithful
  gpt_6_2_astra: verified_faithful
verdict: verified_faithful
audited_declarations_count: 16
audited_declarations:
- FormalChem.AnalyticalChemistry.WeightedCalibrationRegression.normalEquations
- FormalChem.AnalyticalChemistry.WeightedCalibrationRegression.residualSumSquares_decomposition
- FormalChem.AnalyticalChemistry.WeightedCalibrationRegression.unique_global_minimizer
- FormalChem.AnalyticalChemistry.WeightedCalibrationRegression.contrast_linear
- FormalChem.AnalyticalChemistry.WeightedCalibrationRegression.unbiasedWeights_iff
- FormalChem.AnalyticalChemistry.WeightedCalibrationRegression.varianceFactor_exact
- FormalChem.AnalyticalChemistry.WeightedCalibrationRegression.aitken_variance_gap
- FormalChem.AnalyticalChemistry.WeightedCalibrationRegression.contrast_unbiased
- FormalChem.AnalyticalChemistry.WeightedCalibrationRegression.contrast_variance
- FormalChem.AnalyticalChemistry.WeightedCalibrationRegression.gaussMarkov
- FormalChem.AnalyticalChemistry.WeightedCalibrationRegression.strict_improvement_over_ols_iff
- FormalChem.AnalyticalChemistry.WeightedCalibrationRegression.coincides_with_ols_iff_constant
- FormalChem.AnalyticalChemistry.WeightedCalibrationRegression.inverseCalibration_derivative
- FormalChem.AnalyticalChemistry.WeightedCalibrationRegression.inverseCalibration_standardError
- FormalChem.AnalyticalChemistry.WeightedCalibrationRegression.interpolationSE_strictMono
- FormalChem.AnalyticalChemistry.WeightedCalibrationRegression.modelAssumptions_nonempty
```

### `SA-M4-W10-PhotolysisRate-v3`

```yaml
record_id: SA-M4-W10-PhotolysisRate-v3
audit_kind: catalog_entry
entry_id: M4-W10-PhotolysisRate
module: FormalChem/EnvironmentalAndGeochemistry/PhotolysisRate.lean
watched_files:
- FormalChem/EnvironmentalAndGeochemistry/PhotolysisRate.lean
- FormalChem/SpectroscopyAndPhotochemistry/Photophysics.lean
- lake-manifest.json
- lean-toolchain
audited_commit: de75f6e50398d0b103a240736233c4b238979d8b
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_with_caveats
  deepseek_v4_1_flash: verified_with_caveats
verdict: verified_with_caveats
caveats:
- slantOpticalDepth and slant attenuation divide by cos theta; slantOpticalDepth_eq_integral and chapmanActinicFlux_unique
  omit cos theta != 0, so at cos theta = 0 the identities hold only via Lean's division-by-zero totalization (physical slant-ray
  model requires cos theta > 0).
provenance:
  independent_of_author: true
  generating_model_family: gpt
  review_commit: de75f6e50398d0b103a240736233c4b238979d8b
audited_declarations_count: 22
audited_declarations:
- FormalChem.EnvironmentalAndGeochemistry.PhotolysisRate.frequency_eq_integral
- FormalChem.EnvironmentalAndGeochemistry.PhotolysisRate.frequency_constant_band
- FormalChem.EnvironmentalAndGeochemistry.PhotolysisRate.frequency_two_bands
- FormalChem.EnvironmentalAndGeochemistry.PhotolysisRate.frequency_nonneg
- FormalChem.EnvironmentalAndGeochemistry.PhotolysisRate.tripletFrequency_le_nonradiative
- FormalChem.EnvironmentalAndGeochemistry.PhotolysisRate.frequency_dark
- FormalChem.EnvironmentalAndGeochemistry.PhotolysisRate.frequency_scale
- FormalChem.EnvironmentalAndGeochemistry.PhotolysisRate.frequency_add
- FormalChem.EnvironmentalAndGeochemistry.PhotolysisRate.actinicFlux_at_depth
- FormalChem.EnvironmentalAndGeochemistry.PhotolysisRate.frequency_at_depth
- FormalChem.EnvironmentalAndGeochemistry.PhotolysisRate.frequency_lt_surface
- FormalChem.EnvironmentalAndGeochemistry.PhotolysisRate.concentration_eq_exponential
- FormalChem.EnvironmentalAndGeochemistry.PhotolysisRate.concentration_constant_in_dark
- FormalChem.EnvironmentalAndGeochemistry.PhotolysisRate.eFoldingTime_iff
- FormalChem.EnvironmentalAndGeochemistry.PhotolysisRate.meanLifetime_eq_reciprocal
- FormalChem.EnvironmentalAndGeochemistry.PhotolysisRate.hydrostatic_density_unique
- FormalChem.EnvironmentalAndGeochemistry.PhotolysisRate.slantOpticalDepth_eq_integral
- FormalChem.EnvironmentalAndGeochemistry.PhotolysisRate.slantOpticalDepth_hasDerivAt
- FormalChem.EnvironmentalAndGeochemistry.PhotolysisRate.chapmanActinicFlux_unique
- FormalChem.EnvironmentalAndGeochemistry.PhotolysisRate.chapmanProduction_eq_opticalDepth
- FormalChem.EnvironmentalAndGeochemistry.PhotolysisRate.chapmanProduction_le_peak
- FormalChem.EnvironmentalAndGeochemistry.PhotolysisRate.chapmanProduction_eq_peak_iff
```

### `SA-M4-W8-BensonGroupAdditivity-v3`

```yaml
record_id: SA-M4-W8-BensonGroupAdditivity-v3
audit_kind: catalog_entry
entry_id: M4-W8-BensonGroupAdditivity
module: FormalChem/OrganicAndInorganic/BensonGroupAdditivity.lean
watched_files:
- Chemlib/Thermodynamics/OpenThermodynamics.lean
- FormalChem/OrganicAndInorganic/BensonGroupAdditivity.lean
- lake-manifest.json
- lean-toolchain
audited_commit: de75f6e50398d0b103a240736233c4b238979d8b
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_with_caveats
  deepseek_v4_1_flash: verified_with_caveats
verdict: verified_with_caveats
caveats:
- Group additivity is a linear first-shell increment plus per-species zero-order offset model at 298 K; isomer constructions
  use ordered chains between fixed distinguishable end groups rather than general molecular graphs.
- Uncertainty propagation holds only when per-species deviations lie within the supplied radii; steric, conjugation, and ring-strain
  terms are not formalized.
provenance:
  independent_of_author: true
  generating_model_family: gpt
  review_commit: de75f6e50398d0b103a240736233c4b238979d8b
audited_declarations_count: 15
audited_declarations:
- FormalChem.OrganicAndInorganic.BensonGroupAdditivity.enthalpy_count_formula
- FormalChem.OrganicAndInorganic.BensonGroupAdditivity.enthalpy_append
- FormalChem.OrganicAndInorganic.BensonGroupAdditivity.composition_of_perm
- FormalChem.OrganicAndInorganic.BensonGroupAdditivity.distinct_chains_same_estimates
- FormalChem.OrganicAndInorganic.BensonGroupAdditivity.isomers_prescribed_enthalpy_gap
- FormalChem.OrganicAndInorganic.BensonGroupAdditivity.symmetry_entropy_shift
- FormalChem.OrganicAndInorganic.BensonGroupAdditivity.reaction_enthalpy
- FormalChem.OrganicAndInorganic.BensonGroupAdditivity.reaction_entropy
- FormalChem.OrganicAndInorganic.BensonGroupAdditivity.reaction_heatCapacity
- FormalChem.OrganicAndInorganic.BensonGroupAdditivity.group_balanced_cancellation
- FormalChem.OrganicAndInorganic.BensonGroupAdditivity.isodesmic_cancellation
- FormalChem.OrganicAndInorganic.BensonGroupAdditivity.homologous_CH2_increment
- FormalChem.OrganicAndInorganic.BensonGroupAdditivity.homologous_exchange
- FormalChem.OrganicAndInorganic.BensonGroupAdditivity.entropy_of_permuted_groups
- FormalChem.OrganicAndInorganic.BensonGroupAdditivity.reaction_uncertainty
```

### `SA-M4-W8-VSEPRGeometryPrediction-v1`

```yaml
record_id: SA-M4-W8-VSEPRGeometryPrediction-v1
audit_kind: catalog_entry
entry_id: M4-W8-VSEPRGeometryPrediction
module: FormalChem/OrganicAndInorganic/VSEPRGeometryPrediction.lean
watched_files:
- FormalChem/OrganicAndInorganic/VSEPRGeometryPrediction.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 086c7b7d619e1ad06ccfa0586fdeb0467392b0fa
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  gemini_4_neon: verified_with_caveats
  gpt_6_2_astra: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 16
audited_declarations:
- FormalChem.OrganicAndInorganic.VSEPRGeometryPrediction.centered_simplex_minimizes
- FormalChem.OrganicAndInorganic.VSEPRGeometryPrediction.linear_minimum_angle
- FormalChem.OrganicAndInorganic.VSEPRGeometryPrediction.trigonal_minimum_angle
- FormalChem.OrganicAndInorganic.VSEPRGeometryPrediction.tetrahedral_minimum_angle
- FormalChem.OrganicAndInorganic.VSEPRGeometryPrediction.trigonal_bipyramid_minimum
- FormalChem.OrganicAndInorganic.VSEPRGeometryPrediction.octahedral_minimum
- FormalChem.OrganicAndInorganic.VSEPRGeometryPrediction.steric_number_unique_parent
- FormalChem.OrganicAndInorganic.VSEPRGeometryPrediction.pair_repulsion_order
- FormalChem.OrganicAndInorganic.VSEPRGeometryPrediction.pyramidal_bond_angle_compression
- FormalChem.OrganicAndInorganic.VSEPRGeometryPrediction.bipyramid_right_angles
- FormalChem.OrganicAndInorganic.VSEPRGeometryPrediction.bipyramid_preferred_iff
- FormalChem.OrganicAndInorganic.VSEPRGeometryPrediction.single_lone_equatorial
- FormalChem.OrganicAndInorganic.VSEPRGeometryPrediction.double_lone_equatorial
- FormalChem.OrganicAndInorganic.VSEPRGeometryPrediction.octahedral_preferred_iff
- FormalChem.OrganicAndInorganic.VSEPRGeometryPrediction.octahedral_trans_before_cis
- FormalChem.OrganicAndInorganic.VSEPRGeometryPrediction.modelAssumptions_nonempty
```

### `SA-M4-W10-SmoluchowskiCoagulation-v3`

```yaml
record_id: SA-M4-W10-SmoluchowskiCoagulation-v3
audit_kind: catalog_entry
entry_id: M4-W10-SmoluchowskiCoagulation
module: FormalChem/PolymerAndSoftMatter/SmoluchowskiCoagulation.lean
watched_files:
- Chemlib/Foundations/Premises.lean
- Chemlib/PolymerAndSoftMatter/StokesEinstein.lean
- Chemlib/StatisticalMechanics/Equipartition.lean
- Chemlib/StatisticalMechanics/RandomWalkDiffusion.lean
- FormalChem/PolymerAndSoftMatter/SmoluchowskiCoagulation.lean
- lake-manifest.json
- lean-toolchain
audited_commit: de75f6e50398d0b103a240736233c4b238979d8b
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_faithful
  deepseek_v4_1_flash: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  independent_of_author: true
  generating_model_family: gpt
  review_commit: de75f6e50398d0b103a240736233c4b238979d8b
audited_declarations_count: 15
audited_declarations:
- FormalChem.PolymerAndSoftMatter.SmoluchowskiCoagulation.absorbingKernel_eq
- FormalChem.PolymerAndSoftMatter.SmoluchowskiCoagulation.equalSphereKernel_eq
- FormalChem.PolymerAndSoftMatter.SmoluchowskiCoagulation.equalSphereKernel_radius_independent
- FormalChem.PolymerAndSoftMatter.SmoluchowskiCoagulation.stickingRate_bound
- FormalChem.PolymerAndSoftMatter.SmoluchowskiCoagulation.number_hasDerivAt
- FormalChem.PolymerAndSoftMatter.SmoluchowskiCoagulation.mass_conserved
- FormalChem.PolymerAndSoftMatter.SmoluchowskiCoagulation.numberProfile_hasDerivAt
- FormalChem.PolymerAndSoftMatter.SmoluchowskiCoagulation.numberSolution_unique
- FormalChem.PolymerAndSoftMatter.SmoluchowskiCoagulation.halfTime_characterization
- FormalChem.PolymerAndSoftMatter.SmoluchowskiCoagulation.monodisperse_initial
- FormalChem.PolymerAndSoftMatter.SmoluchowskiCoagulation.monodisperse_number
- FormalChem.PolymerAndSoftMatter.SmoluchowskiCoagulation.monodisperse_mass
- FormalChem.PolymerAndSoftMatter.SmoluchowskiCoagulation.monodisperse_solves
- FormalChem.PolymerAndSoftMatter.SmoluchowskiCoagulation.monodisperse_unique
- FormalChem.PolymerAndSoftMatter.SmoluchowskiCoagulation.meanSize_linear
```

### `SA-M4-W10-DopplerBroadening-v2`

```yaml
record_id: SA-M4-W10-DopplerBroadening-v2
audit_kind: catalog_entry
entry_id: M4-W10-DopplerBroadening
module: FormalChem/SpectroscopyAndPhotochemistry/DopplerBroadening.lean
watched_files:
- Chemlib/QuantumChemistry/AngularMomentum.lean
- Chemlib/QuantumChemistry/SpinHalf.lean
- Chemlib/SpectroscopyAndPhotochemistry/RotationalSpectrum.lean
- FormalChem/SpectroscopyAndPhotochemistry/DopplerBroadening.lean
- lake-manifest.json
- lean-toolchain
audited_commit: e883850d8250613acd4739dcafac80f76fbf6a98
scope: Wave A boilerplate ModelAssumptions retirement full-module dual-blind re-audit (15 declarations)
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_faithful
  deepseek_v4_1_flash: verified_with_caveats
verdict: verified_with_caveats
caveats:
- Uses a nonrelativistic linear Doppler shift and isotropic Maxwellian beam-axis marginal, excluding collisional narrowing,
  speed-dependent broadening, and saturation; physical FWHM interpretation requires a positive centre frequency nu0.
provenance:
  independent_of_author: true
  review_commit: e883850d8250613acd4739dcafac80f76fbf6a98
audited_declarations_count: 15
audited_declarations:
- FormalChem.SpectroscopyAndPhotochemistry.DopplerBroadening.dopplerLine_eq_velocityDensity
- FormalChem.SpectroscopyAndPhotochemistry.DopplerBroadening.doppler_changeOfVariables
- FormalChem.SpectroscopyAndPhotochemistry.DopplerBroadening.dopplerLine_integral
- FormalChem.SpectroscopyAndPhotochemistry.DopplerBroadening.dopplerLine_symmetric
- FormalChem.SpectroscopyAndPhotochemistry.DopplerBroadening.dopplerLine_unique_peak
- FormalChem.SpectroscopyAndPhotochemistry.DopplerBroadening.dopplerLine_halfMaximum_iff
- FormalChem.SpectroscopyAndPhotochemistry.DopplerBroadening.fwhm_eq
- FormalChem.SpectroscopyAndPhotochemistry.DopplerBroadening.fwhm_temperature_scale
- FormalChem.SpectroscopyAndPhotochemistry.DopplerBroadening.fwhm_mass_scale
- FormalChem.SpectroscopyAndPhotochemistry.DopplerBroadening.fwhm_molar
- FormalChem.SpectroscopyAndPhotochemistry.DopplerBroadening.voigt_convolution
- FormalChem.SpectroscopyAndPhotochemistry.DopplerBroadening.voigt_integral
- FormalChem.SpectroscopyAndPhotochemistry.DopplerBroadening.voigt_symmetric
- FormalChem.SpectroscopyAndPhotochemistry.DopplerBroadening.voigt_tendsto_gaussian
- FormalChem.SpectroscopyAndPhotochemistry.DopplerBroadening.voigt_tendsto_lorentzian
```

### `SA-M4-W8-DensityOfStates-v2`

```yaml
record_id: SA-M4-W8-DensityOfStates-v2
audit_kind: catalog_entry
entry_id: M4-W8-DensityOfStates
module: FormalChem/StatisticalMechanics/DensityOfStates.lean
watched_files:
- FormalChem/StatisticalMechanics/DensityOfStates.lean
- lake-manifest.json
- lean-toolchain
audited_commit: de75f6e50398d0b103a240736233c4b238979d8b
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_with_caveats
  deepseek_v4_1_flash: verified_with_caveats
verdict: verified_with_caveats
caveats:
- Replaces the discrete momentum lattice by the continuum phase-space density V/(2*pi*hbar)^d for a spinless single particle
  in a Dirichlet box, excluding spin and interactions.
- Canonical derivative, variance, and convexity identities are restricted to the interior of the exponential-integrability
  domain.
provenance:
  independent_of_author: true
  generating_model_family: gpt
  review_commit: de75f6e50398d0b103a240736233c4b238979d8b
audited_declarations_count: 15
audited_declarations:
- FormalChem.StatisticalMechanics.DensityOfStates.kineticSublevel_eq_ball
- FormalChem.StatisticalMechanics.DensityOfStates.freeParticleCount_eq
- FormalChem.StatisticalMechanics.DensityOfStates.freeParticleDensity_eq
- FormalChem.StatisticalMechanics.DensityOfStates.freeParticleDensity_three
- FormalChem.StatisticalMechanics.DensityOfStates.canonicalPartition_eq_laplace
- FormalChem.StatisticalMechanics.DensityOfStates.partition_convolution
- FormalChem.StatisticalMechanics.DensityOfStates.partition_pos
- FormalChem.StatisticalMechanics.DensityOfStates.partition_hasDerivAt
- FormalChem.StatisticalMechanics.DensityOfStates.meanEnergy_eq_neg_deriv_logPartition
- FormalChem.StatisticalMechanics.DensityOfStates.energyVariance_eq_second_deriv_logPartition
- FormalChem.StatisticalMechanics.DensityOfStates.logPartition_second_deriv_nonneg
- FormalChem.StatisticalMechanics.DensityOfStates.logPartition_convexOn
- FormalChem.StatisticalMechanics.DensityOfStates.powerLawPartition_eq
- FormalChem.StatisticalMechanics.DensityOfStates.powerLawPartition_pos
- FormalChem.StatisticalMechanics.DensityOfStates.freeParticlePartition_eq
```

### `SA-M4-W8-KineticTheory-v2`

```yaml
record_id: SA-M4-W8-KineticTheory-v2
audit_kind: catalog_entry
entry_id: M4-W8-KineticTheory
module: FormalChem/StatisticalMechanics/KineticTheory.lean
watched_files:
- Chemlib/StatisticalMechanics/Equipartition.lean
- FormalChem/StatisticalMechanics/KineticTheory.lean
- lake-manifest.json
- lean-toolchain
audited_commit: e883850d8250613acd4739dcafac80f76fbf6a98
scope: Wave A boilerplate ModelAssumptions retirement full-module dual-blind re-audit (15 declarations)
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_faithful
  deepseek_v4_1_flash: verified_with_caveats
verdict: verified_with_caveats
caveats:
- Dilute classical hard-sphere gas identities hold for all positive parameters without imposing a formal dilute-gas cutoff
  density * diameter^3 << 1; maxwell_stationary holds for any energy-conserving binary collision kernel.
provenance:
  independent_of_author: true
  review_commit: e883850d8250613acd4739dcafac80f76fbf6a98
audited_declarations_count: 15
audited_declarations:
- FormalChem.StatisticalMechanics.KineticTheory.radial_reduction
- FormalChem.StatisticalMechanics.KineticTheory.speedDensity_normalized
- FormalChem.StatisticalMechanics.KineticTheory.velocityDensity_normalized
- FormalChem.StatisticalMechanics.KineticTheory.maxwell_stationary
- FormalChem.StatisticalMechanics.KineticTheory.meanSpeed_eq
- FormalChem.StatisticalMechanics.KineticTheory.meanSquareSpeed_eq
- FormalChem.StatisticalMechanics.KineticTheory.rmsSpeed_eq
- FormalChem.StatisticalMechanics.KineticTheory.speedDensity_hasDerivAt
- FormalChem.StatisticalMechanics.KineticTheory.mostProbableSpeed_unique
- FormalChem.StatisticalMechanics.KineticTheory.meanToMode_ratio
- FormalChem.StatisticalMechanics.KineticTheory.characteristicSpeeds_ordered
- FormalChem.StatisticalMechanics.KineticTheory.entropy_maximal
- FormalChem.StatisticalMechanics.KineticTheory.relativeVelocityDensity_eq
- FormalChem.StatisticalMechanics.KineticTheory.collisionFrequency_eq
- FormalChem.StatisticalMechanics.KineticTheory.meanFreePath_eq
```

### `SA-M4-W8-CayleyPrufer-v2`

```yaml
record_id: SA-M4-W8-CayleyPrufer-v2
audit_kind: catalog_entry
entry_id: M4-W8-CayleyPrufer
module: FormalChem/Structure/CayleyPrufer.lean
watched_files:
- FormalChem/Structure/CayleyPrufer.lean
- lake-manifest.json
- lean-toolchain
audited_commit: de75f6e50398d0b103a240736233c4b238979d8b
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_faithful
  deepseek_v4_1_flash: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  independent_of_author: true
  generating_model_family: gpt
  review_commit: de75f6e50398d0b103a240736233c4b238979d8b
audited_declarations_count: 15
audited_declarations:
- FormalChem.Structure.CayleyPrufer.encode_length
- FormalChem.Structure.CayleyPrufer.degree_eq_count_add_one
- FormalChem.Structure.CayleyPrufer.count_eq_degree_sub_one
- FormalChem.Structure.CayleyPrufer.leaf_iff_absent
- FormalChem.Structure.CayleyPrufer.decode_encode
- FormalChem.Structure.CayleyPrufer.encode_decode
- FormalChem.Structure.CayleyPrufer.encode_bijective
- FormalChem.Structure.CayleyPrufer.decode_bijective
- FormalChem.Structure.CayleyPrufer.cayley_formula
- FormalChem.Structure.CayleyPrufer.degree_decode
- FormalChem.Structure.CayleyPrufer.tree_degree_sum
- FormalChem.Structure.CayleyPrufer.word_multiplicity_count
- FormalChem.Structure.CayleyPrufer.prescribed_degree_count
- FormalChem.Structure.CayleyPrufer.prescribed_degree_factorial
- FormalChem.Structure.CayleyPrufer.degree_sequence_realizable
```

### `SA-M4-W8-WienerIndex-v2`

```yaml
record_id: SA-M4-W8-WienerIndex-v2
audit_kind: catalog_entry
entry_id: M4-W8-WienerIndex
module: FormalChem/Structure/WienerIndex.lean
watched_files:
- FormalChem/Structure/WienerIndex.lean
- lake-manifest.json
- lean-toolchain
audited_commit: de75f6e50398d0b103a240736233c4b238979d8b
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_faithful
  deepseek_v4_1_flash: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  independent_of_author: true
  generating_model_family: gpt
  review_commit: de75f6e50398d0b103a240736233c4b238979d8b
audited_declarations_count: 15
audited_declarations:
- FormalChem.Structure.WienerIndex.wienerIndex_unordered
- FormalChem.Structure.WienerIndex.twice_wienerIndex
- FormalChem.Structure.WienerIndex.component_dist
- FormalChem.Structure.WienerIndex.wienerIndex_components
- FormalChem.Structure.WienerIndex.cutSide_partition
- FormalChem.Structure.WienerIndex.wienerIndex_edge_cuts
- FormalChem.Structure.WienerIndex.cutSide_card_sum
- FormalChem.Structure.WienerIndex.tree_lower_bound
- FormalChem.Structure.WienerIndex.wienerIndex_star
- FormalChem.Structure.WienerIndex.tree_transmission_le
- FormalChem.Structure.WienerIndex.tree_upper_bound
- FormalChem.Structure.WienerIndex.path_dist
- FormalChem.Structure.WienerIndex.wienerIndex_path
- FormalChem.Structure.WienerIndex.tree_bounds
- FormalChem.Structure.WienerIndex.star_le_tree_le_path
```

### `SA-M4-W8-AdsorptionRelaxation-v3`

```yaml
record_id: SA-M4-W8-AdsorptionRelaxation-v3
audit_kind: catalog_entry
entry_id: M4-W8-AdsorptionRelaxation
module: FormalChem/SurfaceAndCatalysis/AdsorptionRelaxation.lean
watched_files:
- Chemlib/Dynamics/Flow.lean
- Chemlib/Dynamics/ScalarFlows.lean
- Chemlib/Kinetics/MassAction.lean
- Chemlib/Kinetics/Network.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/StatisticalMechanics/BoltzmannGibbs.lean
- Chemlib/SurfaceAndCatalysis/LangmuirIsotherm.lean
- FormalChem/SurfaceAndCatalysis/AdsorptionRelaxation.lean
- lake-manifest.json
- lean-toolchain
audited_commit: e883850d8250613acd4739dcafac80f76fbf6a98
scope: Wave A boilerplate ModelAssumptions retirement full-module dual-blind re-audit (15 declarations)
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_faithful
  deepseek_v4_1_flash: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  independent_of_author: true
  review_commit: e883850d8250613acd4739dcafac80f76fbf6a98
audited_declarations_count: 15
audited_declarations:
- FormalChem.SurfaceAndCatalysis.AdsorptionRelaxation.desorption_le_rate
- FormalChem.SurfaceAndCatalysis.AdsorptionRelaxation.rate_strictMono_pressure
- FormalChem.SurfaceAndCatalysis.AdsorptionRelaxation.equilibrium_iff_zero_flux
- FormalChem.SurfaceAndCatalysis.AdsorptionRelaxation.equilibrium_eq_langmuir
- FormalChem.SurfaceAndCatalysis.AdsorptionRelaxation.equilibrium_mem_unitInterval
- FormalChem.SurfaceAndCatalysis.AdsorptionRelaxation.netFlux_eq_centered
- FormalChem.SurfaceAndCatalysis.AdsorptionRelaxation.solution_formula
- FormalChem.SurfaceAndCatalysis.AdsorptionRelaxation.existsUnique_solution
- FormalChem.SurfaceAndCatalysis.AdsorptionRelaxation.solution_isGlobalForwardSolution
- FormalChem.SurfaceAndCatalysis.AdsorptionRelaxation.solution_monotone_from_below
- FormalChem.SurfaceAndCatalysis.AdsorptionRelaxation.solution_antitone_from_above
- FormalChem.SurfaceAndCatalysis.AdsorptionRelaxation.solution_tendsto_equilibrium
- FormalChem.SurfaceAndCatalysis.AdsorptionRelaxation.solution_mem_unitInterval
- FormalChem.SurfaceAndCatalysis.AdsorptionRelaxation.relaxationTime_iff
- FormalChem.SurfaceAndCatalysis.AdsorptionRelaxation.relaxationTime_strictAntiOn_pressure
```

### `SA-M4-W8-AdsorptionVanHoff-v3`

```yaml
record_id: SA-M4-W8-AdsorptionVanHoff-v3
audit_kind: catalog_entry
entry_id: M4-W8-AdsorptionVanHoff
module: FormalChem/SurfaceAndCatalysis/AdsorptionVanHoff.lean
watched_files:
- Chemlib/Dynamics/Flow.lean
- Chemlib/Dynamics/ScalarFlows.lean
- Chemlib/Kinetics/MassAction.lean
- Chemlib/Kinetics/Network.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/StatisticalMechanics/BoltzmannGibbs.lean
- Chemlib/SurfaceAndCatalysis/LangmuirIsotherm.lean
- Chemlib/Thermodynamics/LegendreStability.lean
- FormalChem/SurfaceAndCatalysis/AdsorptionVanHoff.lean
- lake-manifest.json
- lean-toolchain
audited_commit: de75f6e50398d0b103a240736233c4b238979d8b
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_with_caveats
  deepseek_v4_1_flash: verified_with_caveats
verdict: verified_with_caveats
caveats:
- Assumes temperature-independent standard adsorption enthalpy and entropy (Delta Cp = 0) and non-interacting equivalent Langmuir
  sites; strict monotonicity in T requires exothermic H < 0.
- Lean's totalized division gives equilibriumConstant = 1 at R = 0 or T = 0; physical reading requires R, T > 0 and 0 < theta
  < 1 for isostere results.
provenance:
  independent_of_author: true
  generating_model_family: gpt
  review_commit: de75f6e50398d0b103a240736233c4b238979d8b
audited_declarations_count: 15
audited_declarations:
- FormalChem.SurfaceAndCatalysis.AdsorptionVanHoff.fixedState_gibbs_difference
- FormalChem.SurfaceAndCatalysis.AdsorptionVanHoff.equilibriumConstant_of_freeEnergy_balance
- FormalChem.SurfaceAndCatalysis.AdsorptionVanHoff.equilibriumConstant_eq_exp
- FormalChem.SurfaceAndCatalysis.AdsorptionVanHoff.logEquilibriumConstant_hasDerivAt
- FormalChem.SurfaceAndCatalysis.AdsorptionVanHoff.vanTHoff_intervalIntegral
- FormalChem.SurfaceAndCatalysis.AdsorptionVanHoff.vanTHoff_log_ratio
- FormalChem.SurfaceAndCatalysis.AdsorptionVanHoff.equilibriumConstant_hasDerivAt
- FormalChem.SurfaceAndCatalysis.AdsorptionVanHoff.equilibriumConstant_strictAntiOn
- FormalChem.SurfaceAndCatalysis.AdsorptionVanHoff.isobarCoverage_hasDerivAt
- FormalChem.SurfaceAndCatalysis.AdsorptionVanHoff.isobarCoverage_strictAntiOn
- FormalChem.SurfaceAndCatalysis.AdsorptionVanHoff.isosterePressure_pos
- FormalChem.SurfaceAndCatalysis.AdsorptionVanHoff.coverage_eq_iff_pressure_eq_isostere
- FormalChem.SurfaceAndCatalysis.AdsorptionVanHoff.logIsosterePressure_hasDerivAt
- FormalChem.SurfaceAndCatalysis.AdsorptionVanHoff.isostericHeat_eq_neg_enthalpy
- FormalChem.SurfaceAndCatalysis.AdsorptionVanHoff.isostericHeat_independent_of_coverage
```

### `SA-M4-W8-Deactivation-v2`

```yaml
record_id: SA-M4-W8-Deactivation-v2
audit_kind: catalog_entry
entry_id: M4-W8-Deactivation
module: FormalChem/SurfaceAndCatalysis/Deactivation.lean
watched_files:
- Chemlib/Dynamics/Flow.lean
- Chemlib/Kinetics/ArrheniusLaw.lean
- Chemlib/Kinetics/MassAction.lean
- Chemlib/Kinetics/Network.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/StatisticalMechanics/Equipartition.lean
- FormalChem/SurfaceAndCatalysis/Deactivation.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 895d2657a9fece609ddbc9538e61ad7b2027a695
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  gemini_4_neon: verified_with_caveats
  gpt_6_2_astra: verified_faithful
verdict: verified_with_caveats
audited_declarations_count: 17
audited_declarations:
- FormalChem.SurfaceAndCatalysis.Deactivation.firstOrder_exp_solution
- FormalChem.SurfaceAndCatalysis.Deactivation.firstOrder_unique
- FormalChem.SurfaceAndCatalysis.Deactivation.firstOrder_forwardSolution
- FormalChem.SurfaceAndCatalysis.Deactivation.firstOrder_strictAnti
- FormalChem.SurfaceAndCatalysis.Deactivation.firstOrder_halfLife_iff
- FormalChem.SurfaceAndCatalysis.Deactivation.secondOrder_solution
- FormalChem.SurfaceAndCatalysis.Deactivation.secondOrder_unique
- FormalChem.SurfaceAndCatalysis.Deactivation.conversion_of_balance
- FormalChem.SurfaceAndCatalysis.Deactivation.exitConversion_strictAnti
- FormalChem.SurfaceAndCatalysis.Deactivation.cumulativeYield_eq
- FormalChem.SurfaceAndCatalysis.Deactivation.cumulativeYield_strictAnti
- FormalChem.SurfaceAndCatalysis.Deactivation.cumulativeYield_tendsto
- FormalChem.SurfaceAndCatalysis.Deactivation.constantRate_iff_reciprocalTemperature
- FormalChem.SurfaceAndCatalysis.Deactivation.constantRate_feasible_iff
- FormalChem.SurfaceAndCatalysis.Deactivation.constantRate_temperature_strictMono
- FormalChem.SurfaceAndCatalysis.Deactivation.modelAssumptions_nonempty
- FormalChem.SurfaceAndCatalysis.Deactivation.modelAssumptions_bridge
```

### `SA-M4-W10-LangmuirHinshelwood-v4`

```yaml
record_id: SA-M4-W10-LangmuirHinshelwood-v4
audit_kind: catalog_entry
entry_id: M4-W10-LangmuirHinshelwood
module: FormalChem/SurfaceAndCatalysis/LangmuirHinshelwood.lean
watched_files:
- Chemlib/Dynamics/Flow.lean
- Chemlib/Dynamics/ScalarFlows.lean
- Chemlib/Kinetics/MassAction.lean
- Chemlib/Kinetics/Network.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/StatisticalMechanics/BoltzmannGibbs.lean
- Chemlib/SurfaceAndCatalysis/CompetitiveLangmuir.lean
- Chemlib/SurfaceAndCatalysis/LangmuirIsotherm.lean
- FormalChem/SurfaceAndCatalysis/LangmuirHinshelwood.lean
- lake-manifest.json
- lean-toolchain
audited_commit: e883850d8250613acd4739dcafac80f76fbf6a98
scope: Wave A boilerplate ModelAssumptions retirement full-module dual-blind re-audit (16 declarations)
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_faithful
  deepseek_v4_1_flash: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  independent_of_author: true
  review_commit: e883850d8250613acd4739dcafac80f76fbf6a98
audited_declarations_count: 16
audited_declarations:
- FormalChem.SurfaceAndCatalysis.LangmuirHinshelwood.rate_eq
- FormalChem.SurfaceAndCatalysis.LangmuirHinshelwood.rate_eq_of_siteBalance
- FormalChem.SurfaceAndCatalysis.LangmuirHinshelwood.rate_pos
- FormalChem.SurfaceAndCatalysis.LangmuirHinshelwood.rate_hasDerivAt
- FormalChem.SurfaceAndCatalysis.LangmuirHinshelwood.rate_strictMonoOn
- FormalChem.SurfaceAndCatalysis.LangmuirHinshelwood.rate_strictAntiOn
- FormalChem.SurfaceAndCatalysis.LangmuirHinshelwood.rate_lt_at_optimalPressure
- FormalChem.SurfaceAndCatalysis.LangmuirHinshelwood.rate_maximal_iff
- FormalChem.SurfaceAndCatalysis.LangmuirHinshelwood.coverage1_at_optimalPressure
- FormalChem.SurfaceAndCatalysis.LangmuirHinshelwood.rate_at_optimalPressure
- FormalChem.SurfaceAndCatalysis.LangmuirHinshelwood.rate_lt_quarter
- FormalChem.SurfaceAndCatalysis.LangmuirHinshelwood.apparentOrder_eq
- FormalChem.SurfaceAndCatalysis.LangmuirHinshelwood.apparentOrder_tendsto_low
- FormalChem.SurfaceAndCatalysis.LangmuirHinshelwood.apparentOrder_at_optimalPressure
- FormalChem.SurfaceAndCatalysis.LangmuirHinshelwood.apparentOrder_tendsto_high
- FormalChem.SurfaceAndCatalysis.LangmuirHinshelwood.rate_eq_of_steadyAdsorptionODE
```

### `SA-M4-W8-SiteBlocking-v3`

```yaml
record_id: SA-M4-W8-SiteBlocking-v3
audit_kind: catalog_entry
entry_id: M4-W8-SiteBlocking
module: FormalChem/SurfaceAndCatalysis/SiteBlocking.lean
watched_files:
- Chemlib/Dynamics/Flow.lean
- Chemlib/Dynamics/ScalarFlows.lean
- Chemlib/Kinetics/ArrheniusLaw.lean
- Chemlib/Kinetics/MassAction.lean
- Chemlib/Kinetics/Network.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/StatisticalMechanics/BoltzmannGibbs.lean
- Chemlib/StatisticalMechanics/Equipartition.lean
- Chemlib/SurfaceAndCatalysis/CompetitiveLangmuir.lean
- Chemlib/SurfaceAndCatalysis/LangmuirIsotherm.lean
- FormalChem/SurfaceAndCatalysis/SiteBlocking.lean
- lake-manifest.json
- lean-toolchain
audited_commit: de75f6e50398d0b103a240736233c4b238979d8b
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_with_caveats
  deepseek_v4_1_flash: verified_with_caveats
verdict: verified_with_caveats
caveats:
- Ensemble rate is the phenomenological independent-site law clean*(1-theta)^m at fixed intrinsic kinetics, excluding reconstruction
  and bulk diffusion; electronic promotion is modeled as a fixed-coverage, fixed-prefactor Arrhenius barrier reduction.
- poisonCoverage_of_balance requires nonzero desorption constants (totalized division otherwise).
provenance:
  independent_of_author: true
  generating_model_family: gpt
  review_commit: de75f6e50398d0b103a240736233c4b238979d8b
audited_declarations_count: 15
audited_declarations:
- FormalChem.SurfaceAndCatalysis.SiteBlocking.accessibleSites_of_conservation
- FormalChem.SurfaceAndCatalysis.SiteBlocking.ensembleRate_eq
- FormalChem.SurfaceAndCatalysis.SiteBlocking.poisoningFactor_eq
- FormalChem.SurfaceAndCatalysis.SiteBlocking.ensembleRate_strictAnti_coverage
- FormalChem.SurfaceAndCatalysis.SiteBlocking.ensembleRate_endpoints
- FormalChem.SurfaceAndCatalysis.SiteBlocking.ensembleRate_pos_iff
- FormalChem.SurfaceAndCatalysis.SiteBlocking.ensembleRate_strictAnti_size
- FormalChem.SurfaceAndCatalysis.SiteBlocking.poisonCoverage_of_balance
- FormalChem.SurfaceAndCatalysis.SiteBlocking.poisonCoverage_strictMono_poisonPressure
- FormalChem.SurfaceAndCatalysis.SiteBlocking.poisonCoverage_strictAnti_reactantPressure
- FormalChem.SurfaceAndCatalysis.SiteBlocking.equilibriumRate_strictAnti_poisonPressure
- FormalChem.SurfaceAndCatalysis.SiteBlocking.equilibriumRate_strictMono_reactantPressure
- FormalChem.SurfaceAndCatalysis.SiteBlocking.equilibriumPoisoningFactor_eq
- FormalChem.SurfaceAndCatalysis.SiteBlocking.promotedRate_eq
- FormalChem.SurfaceAndCatalysis.SiteBlocking.promotedRate_gt
```

### `SA-M4-W8-Thermochemistry-v1`

```yaml
record_id: SA-M4-W8-Thermochemistry-v1
audit_kind: catalog_entry
entry_id: M4-W8-Thermochemistry
module: FormalChem/Thermodynamics/Thermochemistry.lean
watched_files:
- Chemlib/Foundations/Stoichiometry.lean
- FormalChem/Thermodynamics/Thermochemistry.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 086c7b7d619e1ad06ccfa0586fdeb0467392b0fa
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  gemini_4_neon: verified_faithful
  gpt_6_2_astra: verified_faithful
verdict: verified_faithful
audited_declarations_count: 16
audited_declarations:
- FormalChem.Thermodynamics.Thermochemistry.reactionEnthalpy_eq_state_difference
- FormalChem.Thermodynamics.Thermochemistry.formationEnthalpy_reference
- FormalChem.Thermodynamics.Thermochemistry.reactionEnthalpy_eq_formation_difference
- FormalChem.Thermodynamics.Thermochemistry.formation_difference_of_balanced_network
- FormalChem.Thermodynamics.Thermochemistry.hess_sum
- FormalChem.Thermodynamics.Thermochemistry.hess_path_independence
- FormalChem.Thermodynamics.Thermochemistry.hess_cycle
- FormalChem.Thermodynamics.Thermochemistry.reactionEnthalpy_reverse
- FormalChem.Thermodynamics.Thermochemistry.kirchhoff_hasDerivAt
- FormalChem.Thermodynamics.Thermochemistry.kirchhoff_deriv_products_minus_reactants
- FormalChem.Thermodynamics.Thermochemistry.kirchhoff_integral
- FormalChem.Thermodynamics.Thermochemistry.kirchhoff_constant_heat_capacity
- FormalChem.Thermodynamics.Thermochemistry.kirchhoff_phase_transition
- FormalChem.Thermodynamics.Thermochemistry.reactionEnthalpy_sub_internalEnergy
- FormalChem.Thermodynamics.Thermochemistry.idealGas_reactionEnthalpy_sub_internalEnergy
- FormalChem.Thermodynamics.Thermochemistry.modelAssumptions_nonempty
```

### `SA-M4-W9-ResidenceTimeDistribution-v2`

```yaml
record_id: SA-M4-W9-ResidenceTimeDistribution-v2
audit_kind: catalog_entry
entry_id: M4-W9-ResidenceTimeDistribution
module: FormalChem/ChemicalEngineering/ResidenceTimeDistribution.lean
watched_files:
- Chemlib/ChemicalEngineering/Reactors.lean
- FormalChem/ChemicalEngineering/ResidenceTimeDistribution.lean
- lake-manifest.json
- lean-toolchain
audited_commit: de75f6e50398d0b103a240736233c4b238979d8b
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_with_caveats
  deepseek_v4_1_flash: verified_with_caveats
verdict: verified_with_caveats
caveats:
- 'Ideal-reactor scope: constant density and volumetric flow, non-reacting non-adsorbing tracer, perfect mixing in CSTR, pure
  delay PFR with no axial dispersion.'
- Series densities are physically indexed by n >= 1 equal stages at fixed total space time tau (n = 0 is only a totalized
  formal case).
provenance:
  independent_of_author: true
  generating_model_family: gpt
  review_commit: de75f6e50398d0b103a240736233c4b238979d8b
audited_declarations_count: 15
audited_declarations:
- FormalChem.ChemicalEngineering.ResidenceTimeDistribution.cstr_from_balance
- FormalChem.ChemicalEngineering.ResidenceTimeDistribution.cstr_cumulative
- FormalChem.ChemicalEngineering.ResidenceTimeDistribution.pfr_delay
- FormalChem.ChemicalEngineering.ResidenceTimeDistribution.pfr_mean
- FormalChem.ChemicalEngineering.ResidenceTimeDistribution.pfr_variance
- FormalChem.ChemicalEngineering.ResidenceTimeDistribution.series_erlang
- FormalChem.ChemicalEngineering.ResidenceTimeDistribution.series_one_eq_cstr
- FormalChem.ChemicalEngineering.ResidenceTimeDistribution.series_normalization
- FormalChem.ChemicalEngineering.ResidenceTimeDistribution.series_mean
- FormalChem.ChemicalEngineering.ResidenceTimeDistribution.series_variance
- FormalChem.ChemicalEngineering.ResidenceTimeDistribution.cstr_normalization
- FormalChem.ChemicalEngineering.ResidenceTimeDistribution.cstr_mean
- FormalChem.ChemicalEngineering.ResidenceTimeDistribution.cstr_variance
- FormalChem.ChemicalEngineering.ResidenceTimeDistribution.series_variance_strictAnti
- FormalChem.ChemicalEngineering.ResidenceTimeDistribution.series_variance_tendsto
```

### `SA-M4-W9-PopulationAnalysis-v2`

```yaml
record_id: SA-M4-W9-PopulationAnalysis-v2
audit_kind: catalog_entry
entry_id: M4-W9-PopulationAnalysis
module: FormalChem/ComputationalChemistry/PopulationAnalysis.lean
watched_files:
- FormalChem/ComputationalChemistry/PopulationAnalysis.lean
- lake-manifest.json
- lean-toolchain
audited_commit: de75f6e50398d0b103a240736233c4b238979d8b
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_with_caveats
  deepseek_v4_1_flash: verified_with_caveats
verdict: verified_with_caveats
caveats:
- Mulliken populations and charges use a diagonal atomic projector basis partition and are basis-dependent with no physical
  uniqueness; invariance holds only under intra-atomic block-diagonal basis transformations.
- The single-determinant trace identity assumes orbital normalization C^T*S*C = 1, while general trace/overlap identities
  treat P and S as arbitrary real matrices.
provenance:
  independent_of_author: true
  generating_model_family: gpt
  review_commit: de75f6e50398d0b103a240736233c4b238979d8b
audited_declarations_count: 15
audited_declarations:
- FormalChem.ComputationalChemistry.PopulationAnalysis.population_eq_sum_diagonal
- FormalChem.ComputationalChemistry.PopulationAnalysis.sum_population_eq_trace
- FormalChem.ComputationalChemistry.PopulationAnalysis.sum_population_eq_electron_count
- FormalChem.ComputationalChemistry.PopulationAnalysis.sum_charge_eq_molecular_charge
- FormalChem.ComputationalChemistry.PopulationAnalysis.population_eq_net_add_overlap
- FormalChem.ComputationalChemistry.PopulationAnalysis.population_eq_net_add_half_pair_overlap
- FormalChem.ComputationalChemistry.PopulationAnalysis.population_orthonormal_basis
- FormalChem.ComputationalChemistry.PopulationAnalysis.orbital_density_trace
- FormalChem.ComputationalChemistry.PopulationAnalysis.closed_shell_density_trace
- FormalChem.ComputationalChemistry.PopulationAnalysis.transformed_density_overlap
- FormalChem.ComputationalChemistry.PopulationAnalysis.atomProjector_commutes_of_block_diagonal
- FormalChem.ComputationalChemistry.PopulationAnalysis.population_invariant_within_atom
- FormalChem.ComputationalChemistry.PopulationAnalysis.charge_invariant_within_atom
- FormalChem.ComputationalChemistry.PopulationAnalysis.mixingRotation_orthogonal
- FormalChem.ComputationalChemistry.PopulationAnalysis.mixingRotation_strictly_changes_charge
```

### `SA-M4-W9-GeothermalConduction-v2`

```yaml
record_id: SA-M4-W9-GeothermalConduction-v2
audit_kind: catalog_entry
entry_id: M4-W9-GeothermalConduction
module: FormalChem/EnvironmentalAndGeochemistry/GeothermalConduction.lean
watched_files:
- FormalChem/EnvironmentalAndGeochemistry/GeothermalConduction.lean
- lake-manifest.json
- lean-toolchain
audited_commit: de75f6e50398d0b103a240736233c4b238979d8b
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_with_caveats
  deepseek_v4_1_flash: verified_with_caveats
verdict: verified_with_caveats
caveats:
- One-dimensional steady conduction with constant conductivity and volumetric heating, no advection or time dependence; fields
  and uniqueness are constrained only on [0, L].
- temperature_strictMonoOn additionally requires nonnegative basal flux.
provenance:
  independent_of_author: true
  generating_model_family: gpt
  review_commit: de75f6e50398d0b103a240736233c4b238979d8b
audited_declarations_count: 14
audited_declarations:
- FormalChem.EnvironmentalAndGeochemistry.GeothermalConduction.upwardFlux_eq_conductivity_mul_deriv
- FormalChem.EnvironmentalAndGeochemistry.GeothermalConduction.flux_eq_surface_sub_production
- FormalChem.EnvironmentalAndGeochemistry.GeothermalConduction.gradient_eq_affine
- FormalChem.EnvironmentalAndGeochemistry.GeothermalConduction.steady_temperature_curvature
- FormalChem.EnvironmentalAndGeochemistry.GeothermalConduction.temperature_eq_quadratic
- FormalChem.EnvironmentalAndGeochemistry.GeothermalConduction.surface_data_unique
- FormalChem.EnvironmentalAndGeochemistry.GeothermalConduction.no_production_linear_unique
- FormalChem.EnvironmentalAndGeochemistry.GeothermalConduction.surface_flux_eq_basal_plus_production
- FormalChem.EnvironmentalAndGeochemistry.GeothermalConduction.basal_flux_data_unique
- FormalChem.EnvironmentalAndGeochemistry.GeothermalConduction.endpoint_temperatures_unique
- FormalChem.EnvironmentalAndGeochemistry.GeothermalConduction.flux_strictAntiOn
- FormalChem.EnvironmentalAndGeochemistry.GeothermalConduction.gradient_strictAntiOn
- FormalChem.EnvironmentalAndGeochemistry.GeothermalConduction.temperature_strictMonoOn
- FormalChem.EnvironmentalAndGeochemistry.GeothermalConduction.basal_temperature_excess
```

### `SA-M4-W13-LiebigMinimum-v2`

```yaml
record_id: SA-M4-W13-LiebigMinimum-v2
audit_kind: catalog_entry
entry_id: M4-W13-LiebigMinimum
module: FormalChem/EnvironmentalAndGeochemistry/LiebigMinimum.lean
watched_files:
- FormalChem/EnvironmentalAndGeochemistry/LiebigMinimum.lean
- lake-manifest.json
- lean-toolchain
audited_commit: de75f6e50398d0b103a240736233c4b238979d8b
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_faithful
  deepseek_v4_1_flash: verified_with_caveats
verdict: verified_with_caveats
caveats:
- Static independent-resource model where growth is the supremum of feasible rates without resource interactions or dynamics;
  nonlimiting_marginal_zero is a finite forward difference quotient rather than a derivative.
provenance:
  independent_of_author: true
  generating_model_family: gpt
  review_commit: de75f6e50398d0b103a240736233c4b238979d8b
audited_declarations_count: 15
audited_declarations:
- FormalChem.EnvironmentalAndGeochemistry.LiebigMinimum.feasible_iff_le_minimum
- FormalChem.EnvironmentalAndGeochemistry.LiebigMinimum.growth_eq_minimum
- FormalChem.EnvironmentalAndGeochemistry.LiebigMinimum.exists_limiting_resource
- FormalChem.EnvironmentalAndGeochemistry.LiebigMinimum.growth_mono
- FormalChem.EnvironmentalAndGeochemistry.LiebigMinimum.growth_scale_invariant_of_individual
- FormalChem.EnvironmentalAndGeochemistry.LiebigMinimum.scale_invariance_converse_counterexample
- FormalChem.EnvironmentalAndGeochemistry.LiebigMinimum.nonlimiting_enrichment_eq
- FormalChem.EnvironmentalAndGeochemistry.LiebigMinimum.nonlimiting_marginal_zero
- FormalChem.EnvironmentalAndGeochemistry.LiebigMinimum.limiting_growth_increment
- FormalChem.EnvironmentalAndGeochemistry.LiebigMinimum.limiting_enrichment_strict_iff
- FormalChem.EnvironmentalAndGeochemistry.LiebigMinimum.tied_enrichment_eq
- FormalChem.EnvironmentalAndGeochemistry.LiebigMinimum.limiting_plateau_counterexample
- FormalChem.EnvironmentalAndGeochemistry.LiebigMinimum.enrichment_strict_iff
- FormalChem.EnvironmentalAndGeochemistry.LiebigMinimum.budget_growth_eq_minimum
- FormalChem.EnvironmentalAndGeochemistry.LiebigMinimum.budget_growth_scales
```

### `SA-M4-W9-MetalSpeciation-v1`

```yaml
record_id: SA-M4-W9-MetalSpeciation-v1
audit_kind: catalog_entry
entry_id: M4-W9-MetalSpeciation
module: FormalChem/EnvironmentalAndGeochemistry/MetalSpeciation.lean
watched_files:
- Chemlib/AnalyticalChemistry/AcidBase.lean
- Chemlib/Kinetics/MassAction.lean
- Chemlib/Kinetics/Network.lean
- Chemlib/Meta/SimpSets.lean
- FormalChem/EnvironmentalAndGeochemistry/MetalSpeciation.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 086c7b7d619e1ad06ccfa0586fdeb0467392b0fa
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  gemini_4_neon: verified_faithful
  gpt_6_2_astra: verified_faithful
verdict: verified_faithful
audited_declarations_count: 16
audited_declarations:
- FormalChem.EnvironmentalAndGeochemistry.MetalSpeciation.total_eq_free_mul_bindingSum
- FormalChem.EnvironmentalAndGeochemistry.MetalSpeciation.fraction_eq_alpha
- FormalChem.EnvironmentalAndGeochemistry.MetalSpeciation.alpha_mem_Ioo
- FormalChem.EnvironmentalAndGeochemistry.MetalSpeciation.sum_alpha
- FormalChem.EnvironmentalAndGeochemistry.MetalSpeciation.variance_pos
- FormalChem.EnvironmentalAndGeochemistry.MetalSpeciation.hasDerivAt_mean_log
- FormalChem.EnvironmentalAndGeochemistry.MetalSpeciation.strictMonoOn_mean
- FormalChem.EnvironmentalAndGeochemistry.MetalSpeciation.tendsto_mean_zero
- FormalChem.EnvironmentalAndGeochemistry.MetalSpeciation.tendsto_mean_atTop
- FormalChem.EnvironmentalAndGeochemistry.MetalSpeciation.alpha_ratio
- FormalChem.EnvironmentalAndGeochemistry.MetalSpeciation.dominance_shift
- FormalChem.EnvironmentalAndGeochemistry.MetalSpeciation.conditional_cumulative
- FormalChem.EnvironmentalAndGeochemistry.MetalSpeciation.conditional_formation
- FormalChem.EnvironmentalAndGeochemistry.MetalSpeciation.conditional_formation_le
- FormalChem.EnvironmentalAndGeochemistry.MetalSpeciation.conditional_monoprotic
- FormalChem.EnvironmentalAndGeochemistry.MetalSpeciation.modelAssumptions_nonempty
```

### `SA-M4-W13-KKTDuality-v2`

```yaml
record_id: SA-M4-W13-KKTDuality-v2
audit_kind: catalog_entry
entry_id: M4-W13-KKTDuality
module: FormalChem/Foundations/KKTDuality.lean
watched_files:
- Chemlib/Foundations/Farkas.lean
- Chemlib/Foundations/JensenConvexity.lean
- FormalChem/Foundations/KKTDuality.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 895d2657a9fece609ddbc9538e61ad7b2027a695
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  gemini_4_neon: verified_with_caveats
  gpt_6_2_astra: verified_faithful
verdict: verified_with_caveats
audited_declarations_count: 16
audited_declarations:
- FormalChem.Foundations.KKTDuality.feasible_convex
- FormalChem.Foundations.KKTDuality.lagrangian_convex
- FormalChem.Foundations.KKTDuality.lagrangian_le_objective
- FormalChem.Foundations.KKTDuality.weak_duality
- FormalChem.Foundations.KKTDuality.weak_duality_values
- FormalChem.Foundations.KKTDuality.lower_bound_multipliers
- FormalChem.Foundations.KKTDuality.dual_attainment
- FormalChem.Foundations.KKTDuality.strong_duality_of_slater
- FormalChem.Foundations.KKTDuality.complementary_slackness
- FormalChem.Foundations.KKTDuality.support_subset_active
- FormalChem.Foundations.KKTDuality.kkt_necessary
- FormalChem.Foundations.KKTDuality.kkt_sufficient
- FormalChem.Foundations.KKTDuality.optimal_iff_kkt
- FormalChem.Foundations.KKTDuality.kkt_iff_zero_gap
- FormalChem.Foundations.KKTDuality.active_with_zero_multiplier
- FormalChem.Foundations.KKTDuality.modelAssumptions_bridge
```

### `SA-M4-W13-Majorization-v2`

```yaml
record_id: SA-M4-W13-Majorization-v2
audit_kind: catalog_entry
entry_id: M4-W13-Majorization
module: FormalChem/Foundations/Majorization.lean
watched_files:
- FormalChem/Foundations/Majorization.lean
- lake-manifest.json
- lean-toolchain
audited_commit: de75f6e50398d0b103a240736233c4b238979d8b
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_faithful
  deepseek_v4_1_flash: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  independent_of_author: true
  generating_model_family: gpt
  review_commit: de75f6e50398d0b103a240736233c4b238979d8b
audited_declarations_count: 15
audited_declarations:
- FormalChem.Foundations.Majorization.majorizes_refl
- FormalChem.Foundations.Majorization.majorizes_trans
- FormalChem.Foundations.Majorization.majorizes_perm
- FormalChem.Foundations.Majorization.transfer_preserves_sum
- FormalChem.Foundations.Majorization.reachable_perm
- FormalChem.Foundations.Majorization.reachable_of_majorizes
- FormalChem.Foundations.Majorization.transfer_convex_le
- FormalChem.Foundations.Majorization.schur_convex
- FormalChem.Foundations.Majorization.karamata
- FormalChem.Foundations.Majorization.majorizes_iff_excess
- FormalChem.Foundations.Majorization.transfer_majorizes
- FormalChem.Foundations.Majorization.majorizes_iff_reachable
- FormalChem.Foundations.Majorization.noncrossing_counterexample
- FormalChem.Foundations.Majorization.majorizes_constant
- FormalChem.Foundations.Majorization.majorizes_mean
```

### `SA-M4-W13-MatrixInversionUpdate-v2`

```yaml
record_id: SA-M4-W13-MatrixInversionUpdate-v2
audit_kind: catalog_entry
entry_id: M4-W13-MatrixInversionUpdate
module: FormalChem/Foundations/MatrixInversionUpdate.lean
watched_files:
- FormalChem/Foundations/MatrixInversionUpdate.lean
- lake-manifest.json
- lean-toolchain
audited_commit: de75f6e50398d0b103a240736233c4b238979d8b
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_faithful
  deepseek_v4_1_flash: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  independent_of_author: true
  generating_model_family: gpt
  review_commit: de75f6e50398d0b103a240736233c4b238979d8b
audited_declarations_count: 15
audited_declarations:
- FormalChem.Foundations.MatrixInversionUpdate.block_ldu
- FormalChem.Foundations.MatrixInversionUpdate.det_block_top
- FormalChem.Foundations.MatrixInversionUpdate.det_block_bottom
- FormalChem.Foundations.MatrixInversionUpdate.block_isUnit_iff
- FormalChem.Foundations.MatrixInversionUpdate.inv_block_top
- FormalChem.Foundations.MatrixInversionUpdate.inv_block_bottom
- FormalChem.Foundations.MatrixInversionUpdate.det_lowRank_update
- FormalChem.Foundations.MatrixInversionUpdate.woodbury
- FormalChem.Foundations.MatrixInversionUpdate.rankOne_mulVec
- FormalChem.Foundations.MatrixInversionUpdate.det_rankOne_update
- FormalChem.Foundations.MatrixInversionUpdate.det_one_add_rankOne
- FormalChem.Foundations.MatrixInversionUpdate.rankOne_isUnit_iff
- FormalChem.Foundations.MatrixInversionUpdate.rankOne_kernel_of_zero
- FormalChem.Foundations.MatrixInversionUpdate.sherman_morrison
- FormalChem.Foundations.MatrixInversionUpdate.rankOne_solve
```

### `SA-M4-W13-SchurComplement-v2`

```yaml
record_id: SA-M4-W13-SchurComplement-v2
audit_kind: catalog_entry
entry_id: M4-W13-SchurComplement
module: FormalChem/Foundations/SchurComplement.lean
watched_files:
- FormalChem/Foundations/SchurComplement.lean
- lake-manifest.json
- lean-toolchain
audited_commit: de75f6e50398d0b103a240736233c4b238979d8b
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_faithful
  deepseek_v4_1_flash: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  independent_of_author: true
  generating_model_family: gpt
  review_commit: de75f6e50398d0b103a240736233c4b238979d8b
audited_declarations_count: 15
audited_declarations:
- FormalChem.Foundations.SchurComplement.block_ldu
- FormalChem.Foundations.SchurComplement.block_det_factorization
- FormalChem.Foundations.SchurComplement.block_isUnit_iff
- FormalChem.Foundations.SchurComplement.block_complete_square
- FormalChem.Foundations.SchurComplement.block_posSemidef_iff
- FormalChem.Foundations.SchurComplement.block_posDef_iff
- FormalChem.Foundations.SchurComplement.offDiagonal_counterexample
- FormalChem.Foundations.SchurComplement.borderedPivot_isUnit
- FormalChem.Foundations.SchurComplement.tangentLift_injective
- FormalChem.Foundations.SchurComplement.constraint_iff_tangentLift
- FormalChem.Foundations.SchurComplement.borderedSchur_eq_pullback
- FormalChem.Foundations.SchurComplement.bordered_det_factorization
- FormalChem.Foundations.SchurComplement.tangent_quadratic_eq
- FormalChem.Foundations.SchurComplement.constrained_negative_iff
- FormalChem.Foundations.SchurComplement.constrained_negative_iff_finite
```

### `SA-M4-W13-SeparationAndTangent-v2`

```yaml
record_id: SA-M4-W13-SeparationAndTangent-v2
audit_kind: catalog_entry
entry_id: M4-W13-SeparationAndTangent
module: FormalChem/Foundations/SeparationAndTangent.lean
watched_files:
- Chemlib/Foundations/JensenConvexity.lean
- FormalChem/Foundations/SeparationAndTangent.lean
- lake-manifest.json
- lean-toolchain
audited_commit: de75f6e50398d0b103a240736233c4b238979d8b
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_faithful
  deepseek_v4_1_flash: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  independent_of_author: true
  generating_model_family: gpt
  review_commit: de75f6e50398d0b103a240736233c4b238979d8b
audited_declarations_count: 15
audited_declarations:
- FormalChem.Foundations.SeparationAndTangent.exists_projection_normal
- FormalChem.Foundations.SeparationAndTangent.strict_separation_closed_point
- FormalChem.Foundations.SeparationAndTangent.mem_iff_all_containing_halfspaces
- FormalChem.Foundations.SeparationAndTangent.convex_interior_closure
- FormalChem.Foundations.SeparationAndTangent.supporting_hyperplane_at_frontier
- FormalChem.Foundations.SeparationAndTangent.supporting_slope_iff_secant_bounds
- FormalChem.Foundations.SeparationAndTangent.exists_supporting_slope_iff_bounded_secants
- FormalChem.Foundations.SeparationAndTangent.exists_supporting_slope_at_interior
- FormalChem.Foundations.SeparationAndTangent.tangent_line_bounds_and_touches
- FormalChem.Foundations.SeparationAndTangent.supporting_slope_eq_derivative
- FormalChem.Foundations.SeparationAndTangent.supporting_slopes_bound_chord
- FormalChem.Foundations.SeparationAndTangent.common_tangent_slope_eq_chord
- FormalChem.Foundations.SeparationAndTangent.common_tangent_affine_on_mixtures
- FormalChem.Foundations.SeparationAndTangent.gibbs_two_phase_common_tangent
- FormalChem.Foundations.SeparationAndTangent.neg_sqrt_endpoint_no_supporting_slope
```

### `SA-M4-W13-AcidBaseCatalysis-v2`

```yaml
record_id: SA-M4-W13-AcidBaseCatalysis-v2
audit_kind: catalog_entry
entry_id: M4-W13-AcidBaseCatalysis
module: FormalChem/Kinetics/AcidBaseCatalysis.lean
watched_files:
- Chemlib/Kinetics/ArrheniusLaw.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/StatisticalMechanics/Equipartition.lean
- FormalChem/Kinetics/AcidBaseCatalysis.lean
- lake-manifest.json
- lean-toolchain
audited_commit: e883850d8250613acd4739dcafac80f76fbf6a98
scope: Wave A boilerplate ModelAssumptions retirement full-module dual-blind re-audit (15 declarations)
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_faithful
  deepseek_v4_1_flash: verified_with_caveats
verdict: verified_with_caveats
caveats:
- The Bronsted linear free-energy relation is postulated via linear interpolation of activation energies rather than derived
  microscopically; physical nonnegativity of rate constants and concentrations must be supplied by callers, and the strict
  slope bound a < 1 is explicitly required in solvent-leveling asymptotics.
provenance:
  independent_of_author: true
  review_commit: e883850d8250613acd4739dcafac80f76fbf6a98
audited_declarations_count: 15
audited_declarations:
- FormalChem.Kinetics.AcidBaseCatalysis.buffer_partition
- FormalChem.Kinetics.AcidBaseCatalysis.observedRate_eq_background_add_buffer
- FormalChem.Kinetics.AcidBaseCatalysis.observedRate_eq_weighted_totals
- FormalChem.Kinetics.AcidBaseCatalysis.bronsted_slope_mem_Icc
- FormalChem.Kinetics.AcidBaseCatalysis.bronsted_log_affine
- FormalChem.Kinetics.AcidBaseCatalysis.intrinsic_log_hasDerivAt
- FormalChem.Kinetics.AcidBaseCatalysis.intrinsic_slope_tendsto_zero_iff
- FormalChem.Kinetics.AcidBaseCatalysis.intrinsic_eq_reference_mul_exp
- FormalChem.Kinetics.AcidBaseCatalysis.leveledRate_of_proton_balance
- FormalChem.Kinetics.AcidBaseCatalysis.molecularChannel_tendsto_zero
- FormalChem.Kinetics.AcidBaseCatalysis.solvatedChannel_tendsto_specific
- FormalChem.Kinetics.AcidBaseCatalysis.leveledRate_tendsto_specific
- FormalChem.Kinetics.AcidBaseCatalysis.leveled_logSlope_tendsto_zero
- FormalChem.Kinetics.AcidBaseCatalysis.unitSlope_tendsto_residual
- FormalChem.Kinetics.AcidBaseCatalysis.unitSlope_not_specific
```

### `SA-M4-W13-RadicalPolymerization-v2`

```yaml
record_id: SA-M4-W13-RadicalPolymerization-v2
audit_kind: catalog_entry
entry_id: M4-W13-RadicalPolymerization
module: FormalChem/Kinetics/RadicalPolymerization.lean
watched_files:
- Chemlib/Kinetics/ArrheniusLaw.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/StatisticalMechanics/Equipartition.lean
- FormalChem/Kinetics/RadicalPolymerization.lean
- lake-manifest.json
- lean-toolchain
audited_commit: e883850d8250613acd4739dcafac80f76fbf6a98
scope: Wave A boilerplate ModelAssumptions retirement full-module dual-blind re-audit (15 declarations)
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_with_caveats
  deepseek_v4_1_flash: verified_with_caveats
verdict: verified_with_caveats
caveats:
- Low-conversion quasi-steady-state kinetics with chain-length-independent kp and kt, excluding chain transfer, depropagation,
  primary-radical termination, gel effects, and transients.
- Physical initiator efficiency 0 < f <= 1 and positive isothermal parameters must be supplied by callers where intended,
  as individual theorems enforce only the weaker positivity hypotheses needed for each identity.
provenance:
  independent_of_author: true
  review_commit: e883850d8250613acd4739dcafac80f76fbf6a98
audited_declarations_count: 15
audited_declarations:
- FormalChem.Kinetics.RadicalPolymerization.steadyState_iff_flux_balance
- FormalChem.Kinetics.RadicalPolymerization.steadyState_radical_eq_sqrt
- FormalChem.Kinetics.RadicalPolymerization.existsUnique_steadyState
- FormalChem.Kinetics.RadicalPolymerization.steadyState_zero_iff_zero_initiation
- FormalChem.Kinetics.RadicalPolymerization.zero_termination_steadyState_iff
- FormalChem.Kinetics.RadicalPolymerization.steadyState_radical_massAction
- FormalChem.Kinetics.RadicalPolymerization.propagation_rate_law
- FormalChem.Kinetics.RadicalPolymerization.propagation_scales_with_initiator
- FormalChem.Kinetics.RadicalPolymerization.chainLength_iff_hazard_balance
- FormalChem.Kinetics.RadicalPolymerization.existsUnique_chainLength
- FormalChem.Kinetics.RadicalPolymerization.chainLength_eq_rate_ratio
- FormalChem.Kinetics.RadicalPolymerization.chainLength_inverse_sqrt_law
- FormalChem.Kinetics.RadicalPolymerization.chainLength_scales_with_initiator
- FormalChem.Kinetics.RadicalPolymerization.no_finite_chainLength_at_zero_initiation
- FormalChem.Kinetics.RadicalPolymerization.propagation_arrhenius_coefficient
```

### `SA-M4-W13-CurieWeiss-v2`

```yaml
record_id: SA-M4-W13-CurieWeiss-v2
audit_kind: catalog_entry
entry_id: M4-W13-CurieWeiss
module: FormalChem/MaterialsAndSolidState/CurieWeiss.lean
watched_files:
- Chemlib/Meta/SimpSets.lean
- Chemlib/StatisticalMechanics/BoltzmannGibbs.lean
- FormalChem/MaterialsAndSolidState/CurieWeiss.lean
- lake-manifest.json
- lean-toolchain
audited_commit: e883850d8250613acd4739dcafac80f76fbf6a98
scope: Wave A boilerplate ModelAssumptions retirement full-module dual-blind re-audit (15 declarations)
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_with_caveats
  deepseek_v4_1_flash: verified_with_caveats
verdict: verified_with_caveats
caveats:
- Mean-field model without spatial correlations or critical fluctuations; the response-branch formula chi = C/(T - theta)
  includes the unstable subcritical paramagnetic branch, and nonzero subcritical fixed-point existence does not establish
  uniqueness or free-energy stability.
- spin_curie_weiss_law is stated for arbitrary real magnetic moment mu and Boltzmann constant k with T > 0, so physical positivity
  and moment conversion mu = g*(n/2)*muB must be supplied by callers.
provenance:
  independent_of_author: true
  review_commit: e883850d8250613acd4739dcafac80f76fbf6a98
audited_declarations_count: 15
audited_declarations:
- FormalChem.MaterialsAndSolidState.CurieWeiss.classical_slope
- FormalChem.MaterialsAndSolidState.CurieWeiss.curie_law
- FormalChem.MaterialsAndSolidState.CurieWeiss.molecular_field_response
- FormalChem.MaterialsAndSolidState.CurieWeiss.curie_weiss_law
- FormalChem.MaterialsAndSolidState.CurieWeiss.spin_second_moment
- FormalChem.MaterialsAndSolidState.CurieWeiss.brillouin_canonical
- FormalChem.MaterialsAndSolidState.CurieWeiss.brillouin_odd
- FormalChem.MaterialsAndSolidState.CurieWeiss.brillouin_slope
- FormalChem.MaterialsAndSolidState.CurieWeiss.classical_limit
- FormalChem.MaterialsAndSolidState.CurieWeiss.brillouin_le_one
- FormalChem.MaterialsAndSolidState.CurieWeiss.brillouin_lt_tangent
- FormalChem.MaterialsAndSolidState.CurieWeiss.self_consistency
- FormalChem.MaterialsAndSolidState.CurieWeiss.nonzero_equilibrium_iff
- FormalChem.MaterialsAndSolidState.CurieWeiss.classical_transition
- FormalChem.MaterialsAndSolidState.CurieWeiss.spin_curie_weiss_law
```

### `SA-M4-W13-GriffithFracture-v2`

```yaml
record_id: SA-M4-W13-GriffithFracture-v2
audit_kind: catalog_entry
entry_id: M4-W13-GriffithFracture
module: FormalChem/MaterialsAndSolidState/GriffithFracture.lean
watched_files:
- Chemlib/Thermodynamics/LegendreStability.lean
- FormalChem/MaterialsAndSolidState/GriffithFracture.lean
- lake-manifest.json
- lean-toolchain
audited_commit: de75f6e50398d0b103a240736233c4b238979d8b
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_with_caveats
  deepseek_v4_1_flash: verified_with_caveats
verdict: verified_with_caveats
caveats:
- Linear-elastic plane-stress infinite plate with a sharp traction-free slit, constant surface energy, and no plastic work,
  per unit thickness.
- Signed-stress and surface statements are algebraic continuations; the tensile threshold concerns nonnegative loads.
provenance:
  independent_of_author: true
  generating_model_family: gpt
  review_commit: de75f6e50398d0b103a240736233c4b238979d8b
audited_declarations_count: 15
audited_declarations:
- FormalChem.MaterialsAndSolidState.GriffithFracture.openingVolume_eq
- FormalChem.MaterialsAndSolidState.GriffithFracture.releasedEnergy_eq
- FormalChem.MaterialsAndSolidState.GriffithFracture.energyReleaseRate_eq
- FormalChem.MaterialsAndSolidState.GriffithFracture.totalEnergy_hasDerivAt
- FormalChem.MaterialsAndSolidState.GriffithFracture.favourable_iff_release_exceeds_surfaceCost
- FormalChem.MaterialsAndSolidState.GriffithFracture.criticalStress_eq
- FormalChem.MaterialsAndSolidState.GriffithFracture.stationary_iff_criticalStress
- FormalChem.MaterialsAndSolidState.GriffithFracture.favourable_iff_above_criticalStress
- FormalChem.MaterialsAndSolidState.GriffithFracture.criticalStress_strictAntiOn_halfLength
- FormalChem.MaterialsAndSolidState.GriffithFracture.criticalStress_strictMonoOn_surfaceEnergy
- FormalChem.MaterialsAndSolidState.GriffithFracture.stationary_iff_criticalLength
- FormalChem.MaterialsAndSolidState.GriffithFracture.energy_increment
- FormalChem.MaterialsAndSolidState.GriffithFracture.stationary_strictGlobalMaximum
- FormalChem.MaterialsAndSolidState.GriffithFracture.totalEnergy_strictAntiOn_beyond_criticalLength
- FormalChem.MaterialsAndSolidState.GriffithFracture.zeroSurfaceEnergy_boundary
```

### `SA-M4-W13-VoigtReussBounds-v1`

```yaml
record_id: SA-M4-W13-VoigtReussBounds-v1
audit_kind: catalog_entry
entry_id: M4-W13-VoigtReussBounds
module: FormalChem/MaterialsAndSolidState/VoigtReussBounds.lean
watched_files:
- Chemlib/Thermodynamics/LegendreStability.lean
- FormalChem/MaterialsAndSolidState/VoigtReussBounds.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 086c7b7d619e1ad06ccfa0586fdeb0467392b0fa
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  gemini_4_neon: verified_with_caveats
  gpt_6_2_astra: verified_faithful
verdict: verified_with_caveats
audited_declarations_count: 16
audited_declarations:
- FormalChem.MaterialsAndSolidState.VoigtReussBounds.uniform_strain_response
- FormalChem.MaterialsAndSolidState.VoigtReussBounds.uniform_stress_response
- FormalChem.MaterialsAndSolidState.VoigtReussBounds.voigt_eq_arithmetic
- FormalChem.MaterialsAndSolidState.VoigtReussBounds.reuss_eq_harmonic
- FormalChem.MaterialsAndSolidState.VoigtReussBounds.energy_excess
- FormalChem.MaterialsAndSolidState.VoigtReussBounds.reuss_le_effective
- FormalChem.MaterialsAndSolidState.VoigtReussBounds.effective_le_voigt
- FormalChem.MaterialsAndSolidState.VoigtReussBounds.effective_eq_voigt_of_uniform_strain
- FormalChem.MaterialsAndSolidState.VoigtReussBounds.effective_eq_reuss_of_uniform_stress
- FormalChem.MaterialsAndSolidState.VoigtReussBounds.voigt_reuss_gap
- FormalChem.MaterialsAndSolidState.VoigtReussBounds.bounds_coincide_iff
- FormalChem.MaterialsAndSolidState.VoigtReussBounds.bounds_coincide_iff_same_stiffness
- FormalChem.MaterialsAndSolidState.VoigtReussBounds.identical_phases_effective
- FormalChem.MaterialsAndSolidState.VoigtReussBounds.pure_phase_effective
- FormalChem.MaterialsAndSolidState.VoigtReussBounds.distinct_phases_can_attain_either
- FormalChem.MaterialsAndSolidState.VoigtReussBounds.modelAssumptions_nonempty
```

### `SA-M4-W13-BetaDecayEnergetics-v2`

```yaml
record_id: SA-M4-W13-BetaDecayEnergetics-v2
audit_kind: catalog_entry
entry_id: M4-W13-BetaDecayEnergetics
module: FormalChem/NuclearAndRadiochemistry/BetaDecayEnergetics.lean
watched_files:
- FormalChem/NuclearAndRadiochemistry/BetaDecayEnergetics.lean
- lake-manifest.json
- lean-toolchain
audited_commit: e883850d8250613acd4739dcafac80f76fbf6a98
scope: Wave A boilerplate ModelAssumptions retirement full-module dual-blind re-audit (15 declarations)
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_with_caveats
  deepseek_v4_1_flash: verified_with_caveats
verdict: verified_with_caveats
caveats:
- Masses are rest energies in c = 1 units with massless neutrinos, neglecting electronic binding, vacancy energies, and nuclear
  excitation; spectral means neglect recoil and Coulomb distortion using allowed phase-space weights, while the endpoint includes
  two-body recoil.
provenance:
  independent_of_author: true
  review_commit: e883850d8250613acd4739dcafac80f76fbf6a98
audited_declarations_count: 15
audited_declarations:
- FormalChem.NuclearAndRadiochemistry.BetaDecayEnergetics.betaMinus_atomic
- FormalChem.NuclearAndRadiochemistry.BetaDecayEnergetics.betaPlus_atomic
- FormalChem.NuclearAndRadiochemistry.BetaDecayEnergetics.capture_atomic
- FormalChem.NuclearAndRadiochemistry.BetaDecayEnergetics.betaMinus_open_iff
- FormalChem.NuclearAndRadiochemistry.BetaDecayEnergetics.capture_open_iff
- FormalChem.NuclearAndRadiochemistry.BetaDecayEnergetics.betaPlus_open_iff
- FormalChem.NuclearAndRadiochemistry.BetaDecayEnergetics.capture_only_iff
- FormalChem.NuclearAndRadiochemistry.BetaDecayEnergetics.betaPlus_implies_capture
- FormalChem.NuclearAndRadiochemistry.BetaDecayEnergetics.energiesAtRecoil_interval
- FormalChem.NuclearAndRadiochemistry.BetaDecayEnergetics.endpoint_at_recoil
- FormalChem.NuclearAndRadiochemistry.BetaDecayEnergetics.endpoint_recoil_mass_shell
- FormalChem.NuclearAndRadiochemistry.BetaDecayEnergetics.meanEnergy_fixed_shape
- FormalChem.NuclearAndRadiochemistry.BetaDecayEnergetics.ultrarelativistic_mean
- FormalChem.NuclearAndRadiochemistry.BetaDecayEnergetics.nonrelativistic_mean
- FormalChem.NuclearAndRadiochemistry.BetaDecayEnergetics.no_common_mean_fraction
```

### `SA-M4-W13-ComptonScatteringKinematics-v1`

```yaml
record_id: SA-M4-W13-ComptonScatteringKinematics-v1
audit_kind: catalog_entry
entry_id: M4-W13-ComptonScatteringKinematics
module: FormalChem/NuclearAndRadiochemistry/ComptonScatteringKinematics.lean
watched_files:
- FormalChem/NuclearAndRadiochemistry/ComptonScatteringKinematics.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 086c7b7d619e1ad06ccfa0586fdeb0467392b0fa
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  gemini_4_neon: verified_faithful
  gpt_6_2_astra: verified_faithful
verdict: verified_faithful
audited_declarations_count: 16
audited_declarations:
- FormalChem.NuclearAndRadiochemistry.ComptonScatteringKinematics.scattering_balance
- FormalChem.NuclearAndRadiochemistry.ComptonScatteringKinematics.scattered_energy
- FormalChem.NuclearAndRadiochemistry.ComptonScatteringKinematics.scattered_energy_pos
- FormalChem.NuclearAndRadiochemistry.ComptonScatteringKinematics.reciprocal_energy_shift
- FormalChem.NuclearAndRadiochemistry.ComptonScatteringKinematics.wavelength_shift
- FormalChem.NuclearAndRadiochemistry.ComptonScatteringKinematics.forward_energy
- FormalChem.NuclearAndRadiochemistry.ComptonScatteringKinematics.backward_energy
- FormalChem.NuclearAndRadiochemistry.ComptonScatteringKinematics.scattered_energy_strictAntiOn
- FormalChem.NuclearAndRadiochemistry.ComptonScatteringKinematics.backward_minimum
- FormalChem.NuclearAndRadiochemistry.ComptonScatteringKinematics.recoil_energy_transfer
- FormalChem.NuclearAndRadiochemistry.ComptonScatteringKinematics.recoil_strictMonoOn
- FormalChem.NuclearAndRadiochemistry.ComptonScatteringKinematics.backward_maximum
- FormalChem.NuclearAndRadiochemistry.ComptonScatteringKinematics.recoil_edge
- FormalChem.NuclearAndRadiochemistry.ComptonScatteringKinematics.recoil_nonneg
- FormalChem.NuclearAndRadiochemistry.ComptonScatteringKinematics.model_exists
- FormalChem.NuclearAndRadiochemistry.ComptonScatteringKinematics.modelAssumptions_nonempty
```

### `SA-M4-W13-NuclearFissionEnergetics-v2`

```yaml
record_id: SA-M4-W13-NuclearFissionEnergetics-v2
audit_kind: catalog_entry
entry_id: M4-W13-NuclearFissionEnergetics
module: FormalChem/NuclearAndRadiochemistry/NuclearFissionEnergetics.lean
watched_files:
- FormalChem/NuclearAndRadiochemistry/NuclearFissionEnergetics.lean
- lake-manifest.json
- lean-toolchain
audited_commit: de75f6e50398d0b103a240736233c4b238979d8b
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_with_caveats
  deepseek_v4_1_flash: verified_with_caveats
verdict: verified_with_caveats
caveats:
- Symmetric liquid-drop model omits shell effects, asymmetric splits, and prompt neutrons; the cubic quadrupole expansion
  is local to the sphere and its maximum defines a model barrier.
- Rate comparison uses fixed-energy parabolic-barrier transmission with fixed curvature, surface scale, and frequency; scission
  motion is purely radial with conserved relative mechanical energy.
provenance:
  independent_of_author: true
  generating_model_family: gpt
  review_commit: de75f6e50398d0b103a240736233c4b238979d8b
audited_declarations_count: 15
audited_declarations:
- FormalChem.NuclearAndRadiochemistry.NuclearFissionEnergetics.release_eq_binding_gain
- FormalChem.NuclearAndRadiochemistry.NuclearFissionEnergetics.fragment_surface_sum
- FormalChem.NuclearAndRadiochemistry.NuclearFissionEnergetics.fragment_coulomb_sum
- FormalChem.NuclearAndRadiochemistry.NuclearFissionEnergetics.symmetric_release
- FormalChem.NuclearAndRadiochemistry.NuclearFissionEnergetics.exothermic_iff
- FormalChem.NuclearAndRadiochemistry.NuclearFissionEnergetics.endothermic_example
- FormalChem.NuclearAndRadiochemistry.NuclearFissionEnergetics.fissility_eq_charge_mass_ratio
- FormalChem.NuclearAndRadiochemistry.NuclearFissionEnergetics.saddle_maximizes
- FormalChem.NuclearAndRadiochemistry.NuclearFissionEnergetics.barrier_eq_peak
- FormalChem.NuclearAndRadiochemistry.NuclearFissionEnergetics.barrier_antitone
- FormalChem.NuclearAndRadiochemistry.NuclearFissionEnergetics.barrier_zero_iff
- FormalChem.NuclearAndRadiochemistry.NuclearFissionEnergetics.rate_mono_charge_mass_ratio
- FormalChem.NuclearAndRadiochemistry.NuclearFissionEnergetics.kinetic_gain
- FormalChem.NuclearAndRadiochemistry.NuclearFissionEnergetics.kinetic_limit
- FormalChem.NuclearAndRadiochemistry.NuclearFissionEnergetics.kinetic_limit_from_rest
```

### `SA-M4-W13-RadioactiveCountingStatistics-v2`

```yaml
record_id: SA-M4-W13-RadioactiveCountingStatistics-v2
audit_kind: catalog_entry
entry_id: M4-W13-RadioactiveCountingStatistics
module: FormalChem/NuclearAndRadiochemistry/RadioactiveCountingStatistics.lean
watched_files:
- FormalChem/NuclearAndRadiochemistry/RadioactiveCountingStatistics.lean
- lake-manifest.json
- lean-toolchain
audited_commit: de75f6e50398d0b103a240736233c4b238979d8b
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_with_caveats
  deepseek_v4_1_flash: verified_with_caveats
verdict: verified_with_caveats
caveats:
- Constant background-free Poisson source applied to incident counts before detector losses.
- Extending (paralyzable) model assumes independent Poisson increments in the preceding window; non-extending model assumes
  disjoint busy intervals via an abstract live-time balance.
provenance:
  independent_of_author: true
  generating_model_family: gpt
  review_commit: de75f6e50398d0b103a240736233c4b238979d8b
audited_declarations_count: 15
audited_declarations:
- FormalChem.NuclearAndRadiochemistry.RadioactiveCountingStatistics.binomialSlotLimit
- FormalChem.NuclearAndRadiochemistry.RadioactiveCountingStatistics.intervalCountLaw
- FormalChem.NuclearAndRadiochemistry.RadioactiveCountingStatistics.intervalCountMean
- FormalChem.NuclearAndRadiochemistry.RadioactiveCountingStatistics.intervalCountVariance
- FormalChem.NuclearAndRadiochemistry.RadioactiveCountingStatistics.emptyWindowProbability
- FormalChem.NuclearAndRadiochemistry.RadioactiveCountingStatistics.paralysableRate
- FormalChem.NuclearAndRadiochemistry.RadioactiveCountingStatistics.nonparalysableRate
- FormalChem.NuclearAndRadiochemistry.RadioactiveCountingStatistics.nonparalysableStrictMono
- FormalChem.NuclearAndRadiochemistry.RadioactiveCountingStatistics.nonparalysableCorrection
- FormalChem.NuclearAndRadiochemistry.RadioactiveCountingStatistics.nonparalysableRange
- FormalChem.NuclearAndRadiochemistry.RadioactiveCountingStatistics.nonparalysableCorrectionStrictMono
- FormalChem.NuclearAndRadiochemistry.RadioactiveCountingStatistics.paralysableIncreasing
- FormalChem.NuclearAndRadiochemistry.RadioactiveCountingStatistics.paralysableDecreasing
- FormalChem.NuclearAndRadiochemistry.RadioactiveCountingStatistics.paralysableUniquePeak
- FormalChem.NuclearAndRadiochemistry.RadioactiveCountingStatistics.paralysableTwoRates
```

### `SA-M4-W4-Gronwall-v3`

```yaml
record_id: SA-M4-W4-Gronwall-v3
audit_kind: catalog_entry
entry_id: M4-W4-Gronwall
module: FormalChem/Dynamics/Gronwall.lean
watched_files:
- FormalChem/Dynamics/Gronwall.lean
- lake-manifest.json
- lean-toolchain
audited_commit: e883850d8250613acd4739dcafac80f76fbf6a98
scope: Wave A boilerplate ModelAssumptions retirement full-module dual-blind re-audit (15 declarations)
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_faithful
  deepseek_v4_1_flash: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  independent_of_author: true
  review_commit: e883850d8250613acd4739dcafac80f76fbf6a98
audited_declarations_count: 15
audited_declarations:
- FormalChem.Dynamics.Gronwall.comparisonSolution_unique
- FormalChem.Dynamics.Gronwall.nonautonomous_rate_solution
- FormalChem.Dynamics.Gronwall.damped_trajectory_steadyState_bound
- FormalChem.Dynamics.Gronwall.perturbed_trajectory_error_bound
- FormalChem.Dynamics.Gronwall.nonautonomous_comparison
- FormalChem.Dynamics.Gronwall.integral_gronwall_bound
- FormalChem.Dynamics.Gronwall.concentration_integral_affine_bound
- FormalChem.Dynamics.Gronwall.solution_unique
- FormalChem.Dynamics.Gronwall.subsolution_le_comparison
- FormalChem.Dynamics.Gronwall.biharyQuadratic_init
- FormalChem.Dynamics.Gronwall.biharyQuadratic_hasDerivAt
- FormalChem.Dynamics.Gronwall.biharyQuadratic_pos
- FormalChem.Dynamics.Gronwall.blowUpTime_pos
- FormalChem.Dynamics.Gronwall.biharyQuadratic_comparison_bound
- FormalChem.Dynamics.Gronwall.biharyQuadratic_integral_bound
```

### `SA-M4-W4-DimensionalAnalysis-v3`

```yaml
record_id: SA-M4-W4-DimensionalAnalysis-v3
audit_kind: catalog_entry
entry_id: M4-W4-DimensionalAnalysis
module: FormalChem/Foundations/DimensionalAnalysis.lean
watched_files:
- FormalChem/Foundations/DimensionalAnalysis.lean
- lake-manifest.json
- lean-toolchain
audited_commit: de75f6e50398d0b103a240736233c4b238979d8b
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_faithful
  deepseek_v4_1_flash: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  independent_of_author: true
  generating_model_family: gpt
  review_commit: de75f6e50398d0b103a240736233c4b238979d8b
audited_declarations_count: 15
audited_declarations:
- FormalChem.Foundations.DimensionalAnalysis.zero_isDimensionless
- FormalChem.Foundations.DimensionalAnalysis.isDimensionless_iff_mem_span
- FormalChem.Foundations.DimensionalAnalysis.isDimensionless_add
- FormalChem.Foundations.DimensionalAnalysis.isDimensionless_smul
- FormalChem.Foundations.DimensionalAnalysis.rankNullity
- FormalChem.Foundations.DimensionalAnalysis.piGroupCount_eq
- FormalChem.Foundations.DimensionalAnalysis.piGroupCount_eq_of_fullRowRank
- FormalChem.Foundations.DimensionalAnalysis.exists_dimensionlessGroupBasis
- FormalChem.Foundations.DimensionalAnalysis.dimensionless_factors_of_mem
- FormalChem.Foundations.DimensionalAnalysis.span_rows_groupMatrix_eq
- FormalChem.Foundations.DimensionalAnalysis.rank_groupMatrix_eq
- FormalChem.Foundations.DimensionalAnalysis.dimensionlessSpace_saturated
- FormalChem.Foundations.DimensionalAnalysis.lawLogResponse_eq_mulVec
- FormalChem.Foundations.DimensionalAnalysis.law_invariant_iff_dimensionless
- FormalChem.Foundations.DimensionalAnalysis.homogeneousLaw_factors_through_groups
```

### `SA-M4-W4-ReactionQValueThreshold-v4`

```yaml
record_id: SA-M4-W4-ReactionQValueThreshold-v4
audit_kind: catalog_entry
entry_id: M4-W4-ReactionQValueThreshold
module: FormalChem/NuclearAndRadiochemistry/ReactionQValueThreshold.lean
watched_files:
- FormalChem/NuclearAndRadiochemistry/ReactionQValueThreshold.lean
- lake-manifest.json
- lean-toolchain
audited_commit: de75f6e50398d0b103a240736233c4b238979d8b
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_with_caveats
  deepseek_v4_1_flash: verified_faithful
verdict: verified_with_caveats
caveats:
- Q is defined from relativistic rest energy (m c^2) while kinetic energy, momentum, and the threshold formula are non-relativistic,
  so the hybrid model is valid only for v << c.
- The threshold is purely kinematic for a stationary target in ground states, excluding cross sections, excitation, and photon
  momentum.
provenance:
  independent_of_author: true
  generating_model_family: gpt
  review_commit: de75f6e50398d0b103a240736233c4b238979d8b
audited_declarations_count: 15
audited_declarations:
- FormalChem.NuclearAndRadiochemistry.ReactionQValueThreshold.releasedEnergy_eq_massDifference
- FormalChem.NuclearAndRadiochemistry.ReactionQValueThreshold.releasedEnergy_pos_iff_exothermic
- FormalChem.NuclearAndRadiochemistry.ReactionQValueThreshold.releasedEnergy_neg_iff_endothermic
- FormalChem.NuclearAndRadiochemistry.ReactionQValueThreshold.releasedEnergy_strictAnti_finalMass
- FormalChem.NuclearAndRadiochemistry.ReactionQValueThreshold.availableEnergy_eq_comKineticEnergy
- FormalChem.NuclearAndRadiochemistry.ReactionQValueThreshold.feasible_iff_physicalThreshold_le
- FormalChem.NuclearAndRadiochemistry.ReactionQValueThreshold.physicalThreshold_eq_of_endothermic
- FormalChem.NuclearAndRadiochemistry.ReactionQValueThreshold.physicalThreshold_eq_zero_of_exothermic
- FormalChem.NuclearAndRadiochemistry.ReactionQValueThreshold.physicalThreshold_eq_max
- FormalChem.NuclearAndRadiochemistry.ReactionQValueThreshold.physicalThreshold_nonneg
- FormalChem.NuclearAndRadiochemistry.ReactionQValueThreshold.comKineticEnergy_at_physicalThreshold
- FormalChem.NuclearAndRadiochemistry.ReactionQValueThreshold.comKineticEnergy_le_lab
- FormalChem.NuclearAndRadiochemistry.ReactionQValueThreshold.comKineticEnergy_ratio
- FormalChem.NuclearAndRadiochemistry.ReactionQValueThreshold.comKineticEnergy_strictMono_lab
- FormalChem.NuclearAndRadiochemistry.ReactionQValueThreshold.comKineticEnergy_pos
```

### `SA-M4-W4-CurtinHammettPrinciple-v3`

```yaml
record_id: SA-M4-W4-CurtinHammettPrinciple-v3
audit_kind: catalog_entry
entry_id: M4-W4-CurtinHammettPrinciple
module: FormalChem/OrganicAndInorganic/CurtinHammettPrinciple.lean
watched_files:
- FormalChem/OrganicAndInorganic/CurtinHammettPrinciple.lean
- lake-manifest.json
- lean-toolchain
audited_commit: e883850d8250613acd4739dcafac80f76fbf6a98
scope: Wave A boilerplate ModelAssumptions retirement full-module dual-blind re-audit (15 declarations)
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_faithful
  kimi_k3_1_pro: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  independent_of_author: true
  review_commit: e883850d8250613acd4739dcafac80f76fbf6a98
audited_declarations_count: 15
audited_declarations:
- FormalChem.OrganicAndInorganic.CurtinHammettPrinciple.rateConstant_pos
- FormalChem.OrganicAndInorganic.CurtinHammettPrinciple.population_pos
- FormalChem.OrganicAndInorganic.CurtinHammettPrinciple.partition_pos
- FormalChem.OrganicAndInorganic.CurtinHammettPrinciple.population_ratio
- FormalChem.OrganicAndInorganic.CurtinHammettPrinciple.population_normalized
- FormalChem.OrganicAndInorganic.CurtinHammettPrinciple.productRate_eq
- FormalChem.OrganicAndInorganic.CurtinHammettPrinciple.curtinHammett_formula
- FormalChem.OrganicAndInorganic.CurtinHammettPrinciple.productRatio_eq_ts_only
- FormalChem.OrganicAndInorganic.CurtinHammettPrinciple.detailedBalance_fastExchangeRatio
- FormalChem.OrganicAndInorganic.CurtinHammettPrinciple.productRatioFromTS_strictAnti
- FormalChem.OrganicAndInorganic.CurtinHammettPrinciple.lowerTS_dominates
- FormalChem.OrganicAndInorganic.CurtinHammettPrinciple.twoStateFlux_conserved
- FormalChem.OrganicAndInorganic.CurtinHammettPrinciple.fluxBalance_terminalRatio
- FormalChem.OrganicAndInorganic.CurtinHammettPrinciple.fastExchange_tendsto
- FormalChem.OrganicAndInorganic.CurtinHammettPrinciple.finiteExchange_ne_fastExchange
```

### `SA-M4-W11-ComplexometricAndRedoxTitration-v2`

```yaml
record_id: SA-M4-W11-ComplexometricAndRedoxTitration-v2
audit_kind: catalog_entry
entry_id: M4-W11-ComplexometricAndRedoxTitration
module: FormalChem/AnalyticalChemistry/ComplexometricAndRedoxTitration.lean
watched_files:
- FormalChem/AnalyticalChemistry/ComplexometricAndRedoxTitration.lean
- lake-manifest.json
- lean-toolchain
audited_commit: de75f6e50398d0b103a240736233c4b238979d8b
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_faithful
  deepseek_v4_1_flash: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  independent_of_author: true
  generating_model_family: gpt
  review_commit: de75f6e50398d0b103a240736233c4b238979d8b
audited_declarations_count: 15
audited_declarations:
- FormalChem.AnalyticalChemistry.ComplexometricAndRedoxTitration.conditionalFormation_eq
- FormalChem.AnalyticalChemistry.ComplexometricAndRedoxTitration.conditionalFormation_le_absolute
- FormalChem.AnalyticalChemistry.ComplexometricAndRedoxTitration.freeLigand_eq_freeMetal
- FormalChem.AnalyticalChemistry.ComplexometricAndRedoxTitration.conversion_massAction
- FormalChem.AnalyticalChemistry.ComplexometricAndRedoxTitration.conversionDemand_strictMonoOn
- FormalChem.AnalyticalChemistry.ComplexometricAndRedoxTitration.conversion_target_iff
- FormalChem.AnalyticalChemistry.ComplexometricAndRedoxTitration.conversion_999_per_mille
- FormalChem.AnalyticalChemistry.ComplexometricAndRedoxTitration.equivalence_reciprocal_quotients
- FormalChem.AnalyticalChemistry.ComplexometricAndRedoxTitration.equivalence_potential_mean
- FormalChem.AnalyticalChemistry.ComplexometricAndRedoxTitration.formalSeparation_eq_log_ratio
- FormalChem.AnalyticalChemistry.ComplexometricAndRedoxTitration.redox_ratio_iff_separation
- FormalChem.AnalyticalChemistry.ComplexometricAndRedoxTitration.redox_conversion_target_iff
- FormalChem.AnalyticalChemistry.ComplexometricAndRedoxTitration.redox_threeDecade_separation
- FormalChem.AnalyticalChemistry.ComplexometricAndRedoxTitration.redox_roomTemperature_separation
- FormalChem.AnalyticalChemistry.ComplexometricAndRedoxTitration.endpoint_potential_jump
```

### `SA-M4-W11-IonSelectiveElectrodeSelectivity-v2`

```yaml
record_id: SA-M4-W11-IonSelectiveElectrodeSelectivity-v2
audit_kind: catalog_entry
entry_id: M4-W11-IonSelectiveElectrodeSelectivity
module: FormalChem/AnalyticalChemistry/IonSelectiveElectrodeSelectivity.lean
watched_files:
- Chemlib/Electrochemistry/ElectrochemicalPotential.lean
- Chemlib/Foundations/Premises.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/Thermodynamics/ChemicalEquilibrium.lean
- Chemlib/Thermodynamics/ChemicalPotential.lean
- Chemlib/Thermodynamics/GibbsHelmholtz.lean
- Chemlib/Thermodynamics/MaxwellRelations.lean
- FormalChem/AnalyticalChemistry/IonSelectiveElectrodeSelectivity.lean
- lake-manifest.json
- lean-toolchain
audited_commit: f26e8fd0c809edf9ede4f321904d073b1f3c6854
scope: derivation_depth_and_registration_dual_blind_audit
derived_status: fresh
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_with_caveats
  gemini_4_neon: verified_with_caveats
verdict: verified_with_caveats
caveats:
- The first-principles phase-boundary derivation (IonExchangeEquilibrium) covers binary ideal equal-valence ion exchange (z_i
  = z_j = z != 0) with membrane activities proportional to site populations, complete site occupancy m_i + m_j = c_site, and
  zero membrane diffusion potential; multi-ion and unequal-valence (z_i != z_j) Nikolsky-Eisenman exponents remain empirical.
- Steady-state single-boundary response with a fixed internal reference potential absorbed into the intercept; drift, response
  time, and ion-pair association are excluded.
provenance:
  independent_of_author: true
  review_commit: f26e8fd0c809edf9ede4f321904d073b1f3c6854
audited_declarations_count: 22
audited_declarations:
- FormalChem.AnalyticalChemistry.IonSelectiveElectrodeSelectivity.nernstPotentialDifference
- FormalChem.AnalyticalChemistry.IonSelectiveElectrodeSelectivity.nikolskyEisenman
- FormalChem.AnalyticalChemistry.IonSelectiveElectrodeSelectivity.apparentActivity_eq
- FormalChem.AnalyticalChemistry.IonSelectiveElectrodeSelectivity.selectivityCoefficient_equalPotential
- FormalChem.AnalyticalChemistry.IonSelectiveElectrodeSelectivity.relativeActivityError_le_iff
- FormalChem.AnalyticalChemistry.IonSelectiveElectrodeSelectivity.interferencePotentialError
- FormalChem.AnalyticalChemistry.IonSelectiveElectrodeSelectivity.potentialError_le_iff
- FormalChem.AnalyticalChemistry.IonSelectiveElectrodeSelectivity.backgroundPlateau
- FormalChem.AnalyticalChemistry.IonSelectiveElectrodeSelectivity.highActivityAsymptote
- FormalChem.AnalyticalChemistry.IonSelectiveElectrodeSelectivity.detectionLimit_iff
- FormalChem.AnalyticalChemistry.IonSelectiveElectrodeSelectivity.decadeSlope
- FormalChem.AnalyticalChemistry.IonSelectiveElectrodeSelectivity.roomTemperatureSlope
- FormalChem.AnalyticalChemistry.IonSelectiveElectrodeSelectivity.subNernstianSlope
- FormalChem.AnalyticalChemistry.IonSelectiveElectrodeSelectivity.mixedDecadeSlope
- FormalChem.AnalyticalChemistry.IonSelectiveElectrodeSelectivity.firstOrderInterference
- FormalChem.AnalyticalChemistry.IonSelectiveElectrodeSelectivity.modelAssumptions_nonempty
- FormalChem.AnalyticalChemistry.IonSelectiveElectrodeSelectivity.modelAssumptions_bridge
- FormalChem.AnalyticalChemistry.IonSelectiveElectrodeSelectivity.ionExchange_partition_ratio
- FormalChem.AnalyticalChemistry.IonSelectiveElectrodeSelectivity.ionExchange_membrane_fractions
- FormalChem.AnalyticalChemistry.IonSelectiveElectrodeSelectivity.ionExchange_phaseBoundaryPotential
- FormalChem.AnalyticalChemistry.IonSelectiveElectrodeSelectivity.ionExchange_reciprocity
- FormalChem.AnalyticalChemistry.IonSelectiveElectrodeSelectivity.ionExchangeEquilibrium_nonempty
```

### `SA-M4-W11-IsotopeDilutionMassSpectrometry-v2`

```yaml
record_id: SA-M4-W11-IsotopeDilutionMassSpectrometry-v2
audit_kind: catalog_entry
entry_id: M4-W11-IsotopeDilutionMassSpectrometry
module: FormalChem/AnalyticalChemistry/IsotopeDilutionMassSpectrometry.lean
watched_files:
- FormalChem/AnalyticalChemistry/IsotopeDilutionMassSpectrometry.lean
- FormalChem/AnalyticalChemistry/UncertaintyPropagation.lean
- lake-manifest.json
- lean-toolchain
audited_commit: de75f6e50398d0b103a240736233c4b238979d8b
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_faithful
  deepseek_v4_1_flash: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  independent_of_author: true
  generating_model_family: gpt
  review_commit: de75f6e50398d0b103a240736233c4b238979d8b
audited_declarations_count: 15
audited_declarations:
- FormalChem.AnalyticalChemistry.IsotopeDilutionMassSpectrometry.isotope_inventory
- FormalChem.AnalyticalChemistry.IsotopeDilutionMassSpectrometry.blendRatio_between
- FormalChem.AnalyticalChemistry.IsotopeDilutionMassSpectrometry.isotope_dilution_equation
- FormalChem.AnalyticalChemistry.IsotopeDilutionMassSpectrometry.recovered_ratio
- FormalChem.AnalyticalChemistry.IsotopeDilutionMassSpectrometry.recovered_sampleAmount
- FormalChem.AnalyticalChemistry.IsotopeDilutionMassSpectrometry.sampleAmount_hasDerivAt
- FormalChem.AnalyticalChemistry.IsotopeDilutionMassSpectrometry.relative_sensitivity_eq_amplification
- FormalChem.AnalyticalChemistry.IsotopeDilutionMassSpectrometry.amplification_hasDerivAt
- FormalChem.AnalyticalChemistry.IsotopeDilutionMassSpectrometry.amplification_stationary_iff
- FormalChem.AnalyticalChemistry.IsotopeDilutionMassSpectrometry.optimum_attainable
- FormalChem.AnalyticalChemistry.IsotopeDilutionMassSpectrometry.optimum_strict_minimum
- FormalChem.AnalyticalChemistry.IsotopeDilutionMassSpectrometry.sampleAmount_relative_differential
- FormalChem.AnalyticalChemistry.IsotopeDilutionMassSpectrometry.relative_variance_budget
- FormalChem.AnalyticalChemistry.IsotopeDilutionMassSpectrometry.blend_sensitivity_dominates
- FormalChem.AnalyticalChemistry.IsotopeDilutionMassSpectrometry.blend_variance_dominates
```

### `SA-M4-W11-SignalAveragingAndFiltering-v1`

```yaml
record_id: SA-M4-W11-SignalAveragingAndFiltering-v1
audit_kind: catalog_entry
entry_id: M4-W11-SignalAveragingAndFiltering
module: FormalChem/AnalyticalChemistry/SignalAveragingAndFiltering.lean
watched_files:
- FormalChem/AnalyticalChemistry/SignalAveragingAndFiltering.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 086c7b7d619e1ad06ccfa0586fdeb0467392b0fa
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  gemini_4_neon: verified_with_caveats
  gpt_6_2_astra: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 16
audited_declarations:
- FormalChem.AnalyticalChemistry.SignalAveragingAndFiltering.filtered_expectation
- FormalChem.AnalyticalChemistry.SignalAveragingAndFiltering.filtered_variance
- FormalChem.AnalyticalChemistry.SignalAveragingAndFiltering.normalized_filter_preserves_dc
- FormalChem.AnalyticalChemistry.SignalAveragingAndFiltering.ensemble_mean
- FormalChem.AnalyticalChemistry.SignalAveragingAndFiltering.boxcar_variance
- FormalChem.AnalyticalChemistry.SignalAveragingAndFiltering.ensemble_standard_deviation
- FormalChem.AnalyticalChemistry.SignalAveragingAndFiltering.ensemble_snr_gain
- FormalChem.AnalyticalChemistry.SignalAveragingAndFiltering.normalized_energy_lower_bound
- FormalChem.AnalyticalChemistry.SignalAveragingAndFiltering.boxcar_minimizes_variance
- FormalChem.AnalyticalChemistry.SignalAveragingAndFiltering.polynomial_filter_unbiased
- FormalChem.AnalyticalChemistry.SignalAveragingAndFiltering.matched_filter_snr
- FormalChem.AnalyticalChemistry.SignalAveragingAndFiltering.matched_filter_optimal
- FormalChem.AnalyticalChemistry.SignalAveragingAndFiltering.smoothedLine_shape
- FormalChem.AnalyticalChemistry.SignalAveragingAndFiltering.smoothedLine_half_max
- FormalChem.AnalyticalChemistry.SignalAveragingAndFiltering.lorentzian_resolution_loss
- FormalChem.AnalyticalChemistry.SignalAveragingAndFiltering.modelAssumptions_nonempty
```

### `SA-M4-W11-CoulometricAnalysis-v4`

```yaml
record_id: SA-M4-W11-CoulometricAnalysis-v4
audit_kind: catalog_entry
entry_id: M4-W11-CoulometricAnalysis
module: FormalChem/AnalyticalChemistry/CoulometricAnalysis.lean
watched_files:
- Chemlib/Foundations/Stoichiometry.lean
- Chemlib/Foundations/Units.lean
- Chemlib/Kinetics/ArrheniusLaw.lean
- Chemlib/Kinetics/FirstOrderRateLaws.lean
- Chemlib/Meta/Attributes.lean
- Chemlib/Meta/DimEq.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/StatisticalMechanics/Equipartition.lean
- FormalChem/AnalyticalChemistry/CoulometricAnalysis.lean
- FormalChem/Electrochemistry/FaradayLaws.lean
- lake-manifest.json
- lean-toolchain
audited_commit: de75f6e50398d0b103a240736233c4b238979d8b
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_with_caveats
  deepseek_v4_1_flash: verified_with_caveats
verdict: verified_with_caveats
caveats:
- potentiostatic_amount_limit omits 0 < z and 0 < F; at z = 0 or F = 0 both sides vanish only through Lean's division-by-zero
  totalization in apparentAmount.
provenance:
  independent_of_author: true
  generating_model_family: gpt
  review_commit: de75f6e50398d0b103a240736233c4b238979d8b
audited_declarations_count: 21
audited_declarations:
- FormalChem.AnalyticalChemistry.CoulometricAnalysis.faraday_amount_iff
- FormalChem.AnalyticalChemistry.CoulometricAnalysis.charge_constant
- FormalChem.AnalyticalChemistry.CoulometricAnalysis.constantCurrent_completion_iff
- FormalChem.AnalyticalChemistry.CoulometricAnalysis.completionTime_strictAnti
- FormalChem.AnalyticalChemistry.CoulometricAnalysis.potentiostatic_charge
- FormalChem.AnalyticalChemistry.CoulometricAnalysis.potentiostatic_charge_limit
- FormalChem.AnalyticalChemistry.CoulometricAnalysis.potentiostatic_amount_limit
- FormalChem.AnalyticalChemistry.CoulometricAnalysis.charge_add
- FormalChem.AnalyticalChemistry.CoulometricAnalysis.currentEfficiency_eq_one_iff
- FormalChem.AnalyticalChemistry.CoulometricAnalysis.absolute_amount_iff_unitEfficiency
- FormalChem.AnalyticalChemistry.CoulometricAnalysis.apparentElectronNumber_eq_div_efficiency
- FormalChem.AnalyticalChemistry.CoulometricAnalysis.apparentElectronNumber_gt_of_efficiency_lt_one
- FormalChem.AnalyticalChemistry.CoulometricAnalysis.apparentAmount_gt_of_efficiency_lt_one
- FormalChem.AnalyticalChemistry.CoulometricAnalysis.amount_bias_eq_background
- FormalChem.AnalyticalChemistry.CoulometricAnalysis.positive_background_bias
- FormalChem.AnalyticalChemistry.CoulometricAnalysis.apparentAmount_gt_of_pos_background
- FormalChem.AnalyticalChemistry.CoulometricAnalysis.potentiostaticCurrent_of_depletion_ode
- FormalChem.AnalyticalChemistry.CoulometricAnalysis.finiteTime_charge_of_depletion_ode
- FormalChem.AnalyticalChemistry.CoulometricAnalysis.exhaustive_charge_of_depletion_ode
- FormalChem.AnalyticalChemistry.CoulometricAnalysis.exhaustive_amount_of_depletion_ode
- FormalChem.AnalyticalChemistry.CoulometricAnalysis.faradayCharge_of_faradayLaws
```

### `SA-M4-W11-EnergyChargeCoupling-v2`

```yaml
record_id: SA-M4-W11-EnergyChargeCoupling-v2
audit_kind: catalog_entry
entry_id: M4-W11-EnergyChargeCoupling
module: FormalChem/Biochemistry/EnergyChargeCoupling.lean
watched_files:
- FormalChem/Biochemistry/EnergyChargeCoupling.lean
- lake-manifest.json
- lean-toolchain
audited_commit: de75f6e50398d0b103a240736233c4b238979d8b
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_faithful
  deepseek_v4_1_flash: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  independent_of_author: true
  generating_model_family: gpt
  review_commit: de75f6e50398d0b103a240736233c4b238979d8b
audited_declarations_count: 15
audited_declarations:
- FormalChem.Biochemistry.EnergyChargeCoupling.charge_mem_unitInterval
- FormalChem.Biochemistry.EnergyChargeCoupling.charge_eq_zero_iff_pure_amp
- FormalChem.Biochemistry.EnergyChargeCoupling.charge_eq_one_iff_pure_atp
- FormalChem.Biochemistry.EnergyChargeCoupling.equilibrium_iff_kinase_quotient
- FormalChem.Biochemistry.EnergyChargeCoupling.fractions_satisfy_composition
- FormalChem.Biochemistry.EnergyChargeCoupling.composition_existsUnique
- FormalChem.Biochemistry.EnergyChargeCoupling.fractions_eq_of_charge_eq
- FormalChem.Biochemistry.EnergyChargeCoupling.pool_eq_of_conserved_total_and_charge
- FormalChem.Biochemistry.EnergyChargeCoupling.charge_eq_of_atp_amp_ratio
- FormalChem.Biochemistry.EnergyChargeCoupling.chargeFromRatio_strictMonoOn
- FormalChem.Biochemistry.EnergyChargeCoupling.charge_lt_iff_ratio_lt
- FormalChem.Biochemistry.EnergyChargeCoupling.pathway_gibbs_eq_sum
- FormalChem.Biochemistry.EnergyChargeCoupling.pathway_forward_iff
- FormalChem.Biochemistry.EnergyChargeCoupling.atp_hydrolysis_gibbs
- FormalChem.Biochemistry.EnergyChargeCoupling.atp_coupled_forward_iff
```

### `SA-M4-W11-NucleicAcidMelting-v2`

```yaml
record_id: SA-M4-W11-NucleicAcidMelting-v2
audit_kind: catalog_entry
entry_id: M4-W11-NucleicAcidMelting
module: FormalChem/Biochemistry/NucleicAcidMelting.lean
watched_files:
- FormalChem/Biochemistry/NucleicAcidMelting.lean
- lake-manifest.json
- lean-toolchain
audited_commit: de75f6e50398d0b103a240736233c4b238979d8b
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_with_caveats
  deepseek_v4_1_flash: verified_with_caveats
verdict: verified_with_caveats
caveats:
- meltingTemperature totalizes to 0 at zero denominator, and reciprocalMelting_log_slope lacks H != 0 or a nonvanishing-denominator
  hypothesis, so at H = 0 or S + R log(C/a) = 0 the identity relies on Lean's 1/0 = 0 convention; the physical domain requires
  H < 0 and S + R log(C/a) < 0.
provenance:
  independent_of_author: true
  generating_model_family: gpt
  review_commit: de75f6e50398d0b103a240736233c4b238979d8b
audited_declarations_count: 15
audited_declarations:
- FormalChem.Biochemistry.NucleicAcidMelting.selfComplementary_mass_action
- FormalChem.Biochemistry.NucleicAcidMelting.nonSelfComplementary_mass_action
- FormalChem.Biochemistry.NucleicAcidMelting.mass_action_iff_duplexFraction
- FormalChem.Biochemistry.NucleicAcidMelting.duplexFraction_sigmoid
- FormalChem.Biochemistry.NucleicAcidMelting.log_association
- FormalChem.Biochemistry.NucleicAcidMelting.duplexFraction_strictAnti_temperature
- FormalChem.Biochemistry.NucleicAcidMelting.halfHybridised_iff_reciprocal_temperature
- FormalChem.Biochemistry.NucleicAcidMelting.selfComplementary_melting
- FormalChem.Biochemistry.NucleicAcidMelting.nonSelfComplementary_melting
- FormalChem.Biochemistry.NucleicAcidMelting.reciprocalMelting_log_slope
- FormalChem.Biochemistry.NucleicAcidMelting.meltingTemperature_strictMono_concentration
- FormalChem.Biochemistry.NucleicAcidMelting.meltingTemperature_strictMono_salt
- FormalChem.Biochemistry.NucleicAcidMelting.nearestNeighbour_gibbs_additive
- FormalChem.Biochemistry.NucleicAcidMelting.transitionWidth_quartiles
- FormalChem.Biochemistry.NucleicAcidMelting.absorbance_linear_melted
```

### `SA-M4-W11-ProtonMotiveForce-v2`

```yaml
record_id: SA-M4-W11-ProtonMotiveForce-v2
audit_kind: catalog_entry
entry_id: M4-W11-ProtonMotiveForce
module: FormalChem/Biochemistry/ProtonMotiveForce.lean
watched_files:
- Chemlib/AnalyticalChemistry/AcidBase.lean
- Chemlib/Electrochemistry/ElectrochemicalPotential.lean
- Chemlib/Electrochemistry/NernstEquation.lean
- Chemlib/Foundations/Premises.lean
- Chemlib/Kinetics/MassAction.lean
- Chemlib/Kinetics/Network.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/Thermodynamics/ChemicalEquilibrium.lean
- Chemlib/Thermodynamics/ChemicalPotential.lean
- Chemlib/Thermodynamics/GibbsHelmholtz.lean
- Chemlib/Thermodynamics/MaxwellRelations.lean
- Chemlib/Thermodynamics/OpenThermodynamics.lean
- FormalChem/Biochemistry/ProtonMotiveForce.lean
- lake-manifest.json
- lean-toolchain
audited_commit: de75f6e50398d0b103a240736233c4b238979d8b
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_faithful
  deepseek_v4_1_flash: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  independent_of_author: true
  generating_model_family: gpt
  review_commit: de75f6e50398d0b103a240736233c4b238979d8b
audited_declarations_count: 15
audited_declarations:
- FormalChem.Biochemistry.ProtonMotiveForce.transferEnergy_eq_potential_difference
- FormalChem.Biochemistry.ProtonMotiveForce.log_ratio_eq_pH_difference
- FormalChem.Biochemistry.ProtonMotiveForce.mitchell_equation
- FormalChem.Biochemistry.ProtonMotiveForce.pH_coefficient_pos
- FormalChem.Biochemistry.ProtonMotiveForce.outward_proton_gibbs_energy
- FormalChem.Biochemistry.ProtonMotiveForce.downhill_proton_gibbs_energy
- FormalChem.Biochemistry.ProtonMotiveForce.atp_stoichiometry_iff
- FormalChem.Biochemistry.ProtonMotiveForce.atp_stall_iff
- FormalChem.Biochemistry.ProtonMotiveForce.synthesisEnergy_at_zero_pmf
- FormalChem.Biochemistry.ProtonMotiveForce.phosphate_oxygen_bound
- FormalChem.Biochemistry.ProtonMotiveForce.phosphate_oxygen_eq_iff
- FormalChem.Biochemistry.ProtonMotiveForce.ion_energy_eq_nernst_displacement
- FormalChem.Biochemistry.ProtonMotiveForce.permeant_ion_equilibrium_iff
- FormalChem.Biochemistry.ProtonMotiveForce.uncoupler_equilibrium_iff
- FormalChem.Biochemistry.ProtonMotiveForce.atp_uphill_at_uncoupler_equilibrium
```

### `SA-M4-W11-SequenceAlignmentOptimality-v2`

```yaml
record_id: SA-M4-W11-SequenceAlignmentOptimality-v2
audit_kind: catalog_entry
entry_id: M4-W11-SequenceAlignmentOptimality
module: FormalChem/Biochemistry/SequenceAlignmentOptimality.lean
watched_files:
- FormalChem/Biochemistry/SequenceAlignmentOptimality.lean
- lake-manifest.json
- lean-toolchain
audited_commit: de75f6e50398d0b103a240736233c4b238979d8b
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_faithful
  deepseek_v4_1_flash: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  independent_of_author: true
  generating_model_family: gpt
  review_commit: de75f6e50398d0b103a240736233c4b238979d8b
audited_declarations_count: 15
audited_declarations:
- FormalChem.Biochemistry.SequenceAlignmentOptimality.dp_origin
- FormalChem.Biochemistry.SequenceAlignmentOptimality.dp_left_boundary
- FormalChem.Biochemistry.SequenceAlignmentOptimality.dp_right_boundary
- FormalChem.Biochemistry.SequenceAlignmentOptimality.dp_recurrence
- FormalChem.Biochemistry.SequenceAlignmentOptimality.score_le_dp
- FormalChem.Biochemistry.SequenceAlignmentOptimality.traceback_attains
- FormalChem.Biochemistry.SequenceAlignmentOptimality.needlemanWunsch_optimal
- FormalChem.Biochemistry.SequenceAlignmentOptimality.smithWaterman_endpoint_optimal
- FormalChem.Biochemistry.SequenceAlignmentOptimality.fragment_score
- FormalChem.Biochemistry.SequenceAlignmentOptimality.attachOlder_score
- FormalChem.Biochemistry.SequenceAlignmentOptimality.localTraceback_attains
- FormalChem.Biochemistry.SequenceAlignmentOptimality.smithWaterman_optimal
- FormalChem.Biochemistry.SequenceAlignmentOptimality.bellman_decomposition
- FormalChem.Biochemistry.SequenceAlignmentOptimality.editDistance_isLeast
- FormalChem.Biochemistry.SequenceAlignmentOptimality.editDistance_triangle
```

### `SA-M4-W11-EnzymeTemperatureOptimum-v3`

```yaml
record_id: SA-M4-W11-EnzymeTemperatureOptimum-v3
audit_kind: catalog_entry
entry_id: M4-W11-EnzymeTemperatureOptimum
module: FormalChem/Biochemistry/EnzymeTemperatureOptimum.lean
watched_files:
- Chemlib/Kinetics/ArrheniusLaw.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/StatisticalMechanics/Equipartition.lean
- FormalChem/Biochemistry/EnzymeTemperatureOptimum.lean
- lake-manifest.json
- lean-toolchain
audited_commit: e883850d8250613acd4739dcafac80f76fbf6a98
scope: Wave A boilerplate ModelAssumptions retirement full-module dual-blind re-audit (15 declarations)
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_with_caveats
  deepseek_v4_1_flash: verified_faithful
verdict: verified_with_caveats
caveats:
- Physical positivity hypotheses (activation parameters, gas constant, time, and temperature) are carried directly in each
  theorem signature rather than in a shared parameter record; derivative theorems require only the subset needed for the stated
  identity.
provenance:
  independent_of_author: true
  review_commit: e883850d8250613acd4739dcafac80f76fbf6a98
audited_declarations_count: 15
audited_declarations:
- FormalChem.Biochemistry.EnzymeTemperatureOptimum.survival_initial_and_hasDerivAt
- FormalChem.Biochemistry.EnzymeTemperatureOptimum.irreversibleActivity_hasDerivAt
- FormalChem.Biochemistry.EnzymeTemperatureOptimum.irreversibleOptimum_balance
- FormalChem.Biochemistry.EnzymeTemperatureOptimum.irreversibleActivity_bellShaped
- FormalChem.Biochemistry.EnzymeTemperatureOptimum.irreversibleActivity_no_peak
- FormalChem.Biochemistry.EnzymeTemperatureOptimum.irreversibleActivity_unique_optimum_iff
- FormalChem.Biochemistry.EnzymeTemperatureOptimum.irreversibleActivity_energy_comparison_counterexamples
- FormalChem.Biochemistry.EnzymeTemperatureOptimum.irreversibleOptimum_strictAnti_time
- FormalChem.Biochemistry.EnzymeTemperatureOptimum.irreversibleOptimum_strictAnti_rate
- FormalChem.Biochemistry.EnzymeTemperatureOptimum.linearActivity_hasDerivAt
- FormalChem.Biochemistry.EnzymeTemperatureOptimum.linearOptimum_balance
- FormalChem.Biochemistry.EnzymeTemperatureOptimum.linearActivity_bellShaped
- FormalChem.Biochemistry.EnzymeTemperatureOptimum.linearActivity_localMax_iff
- FormalChem.Biochemistry.EnzymeTemperatureOptimum.linearOptimum_strictAnti_rate
- FormalChem.Biochemistry.EnzymeTemperatureOptimum.linearOptimum_strictAnti_time
```

### `SA-M4-W11-PhotosyntheticQuantumRequirement-v2`

```yaml
record_id: SA-M4-W11-PhotosyntheticQuantumRequirement-v2
audit_kind: catalog_entry
entry_id: M4-W11-PhotosyntheticQuantumRequirement
module: FormalChem/Biochemistry/PhotosyntheticQuantumRequirement.lean
watched_files:
- FormalChem/Biochemistry/PhotosyntheticQuantumRequirement.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 04cd1e9cfa2b45fab1e636beb00178ad0a52ea58
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_with_caveats
  deepseek_v4_1_flash: verified_with_caveats
verdict: verified_with_caveats
caveats:
- The 8-photon-per-O2 minimum rests on the linear-transport PhotonBudget axiom (one photon per electron per photosystem);
  cyclic electron transport, antenna organization, and photorespiration lie outside the model.
- All photons share one representative wavelength via molarPhotonEnergy, and conversion-efficiency caps take the four-electrons-per-carbon
  and energy-balance inequalities as explicit hypotheses.
provenance:
  independent_of_author: true
  generating_model_family: gpt
  review_commit: 04cd1e9cfa2b45fab1e636beb00178ad0a52ea58
audited_declarations_count: 15
audited_declarations:
- FormalChem.Biochemistry.PhotosyntheticQuantumRequirement.waterOxidation_electrons
- FormalChem.Biochemistry.PhotosyntheticQuantumRequirement.carbonFixed_eq_oxygen
- FormalChem.Biochemistry.PhotosyntheticQuantumRequirement.serialPhotonBudget_iff
- FormalChem.Biochemistry.PhotosyntheticQuantumRequirement.oxygenPhotonMinimum
- FormalChem.Biochemistry.PhotosyntheticQuantumRequirement.carbonPhotonRequirement
- FormalChem.Biochemistry.PhotosyntheticQuantumRequirement.molarPhotonEnergy_pos
- FormalChem.Biochemistry.PhotosyntheticQuantumRequirement.photonRequirement_perPair
- FormalChem.Biochemistry.PhotosyntheticQuantumRequirement.photonRequirement_perOxygen
- FormalChem.Biochemistry.PhotosyntheticQuantumRequirement.jointPhotonMinimum
- FormalChem.Biochemistry.PhotosyntheticQuantumRequirement.eightPhotons_feasible_iff
- FormalChem.Biochemistry.PhotosyntheticQuantumRequirement.conversionEfficiency_nonneg
- FormalChem.Biochemistry.PhotosyntheticQuantumRequirement.conversionEfficiency_le_one
- FormalChem.Biochemistry.PhotosyntheticQuantumRequirement.conversionEfficiency_antitone
- FormalChem.Biochemistry.PhotosyntheticQuantumRequirement.conversionEfficiency_le_stoichiometricCap
- FormalChem.Biochemistry.PhotosyntheticQuantumRequirement.conversionEfficiency_le_jointCap
```

### `SA-M4-W11-PHRateProfile-v2`

```yaml
record_id: SA-M4-W11-PHRateProfile-v2
audit_kind: catalog_entry
entry_id: M4-W11-PHRateProfile
module: FormalChem/Biochemistry/PHRateProfile.lean
watched_files:
- Chemlib/AnalyticalChemistry/AcidBase.lean
- Chemlib/Kinetics/MassAction.lean
- Chemlib/Kinetics/Network.lean
- Chemlib/Meta/SimpSets.lean
- FormalChem/Biochemistry/PHRateProfile.lean
- lake-manifest.json
- lean-toolchain
audited_commit: de75f6e50398d0b103a240736233c4b238979d8b
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_faithful
  deepseek_v4_1_flash: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  independent_of_author: true
  generating_model_family: gpt
  review_commit: de75f6e50398d0b103a240736233c4b238979d8b
audited_declarations_count: 15
audited_declarations:
- FormalChem.Biochemistry.PHRateProfile.rate_from_mass_action
- FormalChem.Biochemistry.PHRateProfile.hasDerivAt_rate
- FormalChem.Biochemistry.PHRateProfile.stationary_iff
- FormalChem.Biochemistry.PHRateProfile.strict_global_maximum
- FormalChem.Biochemistry.PHRateProfile.optimum_pH
- FormalChem.Biochemistry.PHRateProfile.symmetric_about_optimum
- FormalChem.Biochemistry.PHRateProfile.peak_lt_intrinsic
- FormalChem.Biochemistry.PHRateProfile.separated_pKa_half_peak
- FormalChem.Biochemistry.PHRateProfile.hasDerivAt_logRate
- FormalChem.Biochemistry.PHRateProfile.asymptotic_log_slopes
- FormalChem.Biochemistry.PHRateProfile.half_height_iff
- FormalChem.Biochemistry.PHRateProfile.full_width_half_maximum
- FormalChem.Biochemistry.PHRateProfile.hasDerivAt_singleFraction
- FormalChem.Biochemistry.PHRateProfile.singleFraction_strictMono
- FormalChem.Biochemistry.PHRateProfile.singleFraction_inflection
```

### `SA-M4-W11-EffectivenessNTU-v2`

```yaml
record_id: SA-M4-W11-EffectivenessNTU-v2
audit_kind: catalog_entry
entry_id: M4-W11-EffectivenessNTU
module: FormalChem/ChemicalEngineering/EffectivenessNTU.lean
watched_files:
- Chemlib/ChemicalEngineering/HeatExchangerLMTD.lean
- FormalChem/ChemicalEngineering/EffectivenessNTU.lean
- lake-manifest.json
- lean-toolchain
audited_commit: e883850d8250613acd4739dcafac80f76fbf6a98
scope: Wave A boilerplate ModelAssumptions retirement full-module dual-blind re-audit (15 declarations)
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_faithful
  deepseek_v4_1_flash: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  independent_of_author: true
  review_commit: e883850d8250613acd4739dcafac80f76fbf6a98
audited_declarations_count: 15
audited_declarations:
- FormalChem.ChemicalEngineering.EffectivenessNTU.terminal_gap
- FormalChem.ChemicalEngineering.EffectivenessNTU.parallel_of_balances
- FormalChem.ChemicalEngineering.EffectivenessNTU.balanced_of_balances
- FormalChem.ChemicalEngineering.EffectivenessNTU.counter_of_balances
- FormalChem.ChemicalEngineering.EffectivenessNTU.counter_unbalanced
- FormalChem.ChemicalEngineering.EffectivenessNTU.counter_balanced
- FormalChem.ChemicalEngineering.EffectivenessNTU.reservoir_value
- FormalChem.ChemicalEngineering.EffectivenessNTU.balanced_limit
- FormalChem.ChemicalEngineering.EffectivenessNTU.reservoir_limit
- FormalChem.ChemicalEngineering.EffectivenessNTU.effectiveness_bounds
- FormalChem.ChemicalEngineering.EffectivenessNTU.effectiveness_strictMono
- FormalChem.ChemicalEngineering.EffectivenessNTU.balanced_strictConcave
- FormalChem.ChemicalEngineering.EffectivenessNTU.parallel_lt_counter
- FormalChem.ChemicalEngineering.EffectivenessNTU.counter_tendsto_one
- FormalChem.ChemicalEngineering.EffectivenessNTU.counter_area_limit_iff
```

### `SA-M4-W11-ErgunPackedBed-v4`

```yaml
record_id: SA-M4-W11-ErgunPackedBed-v4
audit_kind: catalog_entry
entry_id: M4-W11-ErgunPackedBed
module: FormalChem/ChemicalEngineering/ErgunPackedBed.lean
watched_files:
- Chemlib/ChemicalEngineering/HagenPoiseuille.lean
- FormalChem/ChemicalEngineering/ErgunPackedBed.lean
- lake-manifest.json
- lean-toolchain
audited_commit: e883850d8250613acd4739dcafac80f76fbf6a98
scope: Wave A boilerplate ModelAssumptions retirement full-module dual-blind re-audit (19 declarations)
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_faithful
  deepseek_v4_1_flash: verified_with_caveats
verdict: verified_with_caveats
caveats:
- The constants 150 and 7/4 in the Ergun friction law, along with the tortuosity/shape factor 25/12 and kinetic head-loss
  coefficient 7/3, are empirical inputs for a random packing of uniform spheres without wall channelling and may not transfer
  to non-spherical or non-uniform beds.
provenance:
  independent_of_author: true
  review_commit: e883850d8250613acd4739dcafac80f76fbf6a98
audited_declarations_count: 19
audited_declarations:
- FormalChem.ChemicalEngineering.ErgunPackedBed.hydraulicDiameter_eq
- FormalChem.ChemicalEngineering.ErgunPackedBed.blakeKozeny
- FormalChem.ChemicalEngineering.ErgunPackedBed.burkePlummer
- FormalChem.ChemicalEngineering.ErgunPackedBed.ergunEquation
- FormalChem.ChemicalEngineering.ErgunPackedBed.frictionFactor_eq
- FormalChem.ChemicalEngineering.ErgunPackedBed.resistanceRatio
- FormalChem.ChemicalEngineering.ErgunPackedBed.crossover
- FormalChem.ChemicalEngineering.ErgunPackedBed.dominance
- FormalChem.ChemicalEngineering.ErgunPackedBed.lowRe_limit
- FormalChem.ChemicalEngineering.ErgunPackedBed.highRe_limit
- FormalChem.ChemicalEngineering.ErgunPackedBed.gradient_pos
- FormalChem.ChemicalEngineering.ErgunPackedBed.gradient_strictMono_velocity
- FormalChem.ChemicalEngineering.ErgunPackedBed.gradient_strictAnti_diameter
- FormalChem.ChemicalEngineering.ErgunPackedBed.gradient_strictAnti_porosity
- FormalChem.ChemicalEngineering.ErgunPackedBed.gradient_strictConvex_velocity
- FormalChem.ChemicalEngineering.ErgunPackedBed.kozenyCarman_of_hagenPoiseuille
- FormalChem.ChemicalEngineering.ErgunPackedBed.viscous_of_hagenPoiseuille
- FormalChem.ChemicalEngineering.ErgunPackedBed.viscous_of_radialStokes
- FormalChem.ChemicalEngineering.ErgunPackedBed.ergun_of_poiseuille_and_kinetic
```

### `SA-M4-W12-ConsecutiveReactions-v2`

```yaml
record_id: SA-M4-W12-ConsecutiveReactions-v2
audit_kind: catalog_entry
entry_id: M4-W12-ConsecutiveReactions
module: FormalChem/ChemicalEngineering/ConsecutiveReactions.lean
watched_files:
- Chemlib/Dynamics/Flow.lean
- Chemlib/Kinetics/MassAction.lean
- Chemlib/Kinetics/Network.lean
- Chemlib/Meta/SimpSets.lean
- FormalChem/ChemicalEngineering/ConsecutiveReactions.lean
- lake-manifest.json
- lean-toolchain
audited_commit: e883850d8250613acd4739dcafac80f76fbf6a98
scope: Wave A boilerplate ModelAssumptions retirement full-module dual-blind re-audit (15 declarations)
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_faithful
  deepseek_v4_1_flash: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  independent_of_author: true
  review_commit: e883850d8250613acd4739dcafac80f76fbf6a98
audited_declarations_count: 15
audited_declarations:
- FormalChem.ChemicalEngineering.ConsecutiveReactions.solution_exists
- FormalChem.ChemicalEngineering.ConsecutiveReactions.reactant_concentration
- FormalChem.ChemicalEngineering.ConsecutiveReactions.intermediate_unequal
- FormalChem.ChemicalEngineering.ConsecutiveReactions.intermediate_equal
- FormalChem.ChemicalEngineering.ConsecutiveReactions.zero_feed_degeneracy
- FormalChem.ChemicalEngineering.ConsecutiveReactions.intermediate_coalescing_rates
- FormalChem.ChemicalEngineering.ConsecutiveReactions.peak_time_unequal
- FormalChem.ChemicalEngineering.ConsecutiveReactions.peak_concentration_unequal
- FormalChem.ChemicalEngineering.ConsecutiveReactions.peak_time_equal
- FormalChem.ChemicalEngineering.ConsecutiveReactions.peak_concentration_equal
- FormalChem.ChemicalEngineering.ConsecutiveReactions.peakYield_unequal
- FormalChem.ChemicalEngineering.ConsecutiveReactions.peakYield_equal
- FormalChem.ChemicalEngineering.ConsecutiveReactions.peakYield_strictAntiOn
- FormalChem.ChemicalEngineering.ConsecutiveReactions.peakYield_tendsto_one
- FormalChem.ChemicalEngineering.ConsecutiveReactions.peak_concentration_scaled
```

### `SA-M4-W12-EquilibriumConversion-v2`

```yaml
record_id: SA-M4-W12-EquilibriumConversion-v2
audit_kind: catalog_entry
entry_id: M4-W12-EquilibriumConversion
module: FormalChem/ChemicalEngineering/EquilibriumConversion.lean
watched_files:
- Chemlib/ChemicalEngineering/Reactors.lean
- Chemlib/Thermodynamics/LegendreStability.lean
- FormalChem/ChemicalEngineering/EquilibriumConversion.lean
- lake-manifest.json
- lean-toolchain
audited_commit: de75f6e50398d0b103a240736233c4b238979d8b
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_with_caveats
  deepseek_v4_1_flash: verified_with_caveats
verdict: verified_with_caveats
caveats:
- pfrVolume_eq omits 0 < kr (and 0 < q); at kr = 0 both sides evaluate to 0 only by Lean's division-by-zero totalization of
  tauPFR, whereas the physical PFR volume diverges at zero rate (positivity appears in pfrVolume_tendsto and cstrVolume_eq).
provenance:
  independent_of_author: true
  generating_model_family: gpt
  review_commit: de75f6e50398d0b103a240736233c4b238979d8b
audited_declarations_count: 15
audited_declarations:
- FormalChem.ChemicalEngineering.EquilibriumConversion.equilibrium_with_product_iff
- FormalChem.ChemicalEngineering.EquilibriumConversion.pureFeed_equilibrium_existsUnique
- FormalChem.ChemicalEngineering.EquilibriumConversion.equilibriumConversion_eq
- FormalChem.ChemicalEngineering.EquilibriumConversion.equilibriumConversion_mem_Ioo
- FormalChem.ChemicalEngineering.EquilibriumConversion.equilibriumConversion_strictMonoOn
- FormalChem.ChemicalEngineering.EquilibriumConversion.reactionGibbs_zero_iff
- FormalChem.ChemicalEngineering.EquilibriumConversion.equilibriumConstant_hasDerivAt
- FormalChem.ChemicalEngineering.EquilibriumConversion.exothermic_conversion_strictAntiOn
- FormalChem.ChemicalEngineering.EquilibriumConversion.netRate_factorization
- FormalChem.ChemicalEngineering.EquilibriumConversion.netRate_pos_iff
- FormalChem.ChemicalEngineering.EquilibriumConversion.cstrVolume_eq
- FormalChem.ChemicalEngineering.EquilibriumConversion.cstrVolume_tendsto
- FormalChem.ChemicalEngineering.EquilibriumConversion.pfrVolume_eq
- FormalChem.ChemicalEngineering.EquilibriumConversion.pfrVolume_tendsto
- FormalChem.ChemicalEngineering.EquilibriumConversion.squareRootRate_finiteVolume
```

### `SA-M4-W12-GeometryOptimization-v2`

```yaml
record_id: SA-M4-W12-GeometryOptimization-v2
audit_kind: catalog_entry
entry_id: M4-W12-GeometryOptimization
module: FormalChem/ComputationalChemistry/GeometryOptimization.lean
watched_files:
- FormalChem/ComputationalChemistry/GeometryOptimization.lean
- lake-manifest.json
- lean-toolchain
audited_commit: e883850d8250613acd4739dcafac80f76fbf6a98
scope: Wave A boilerplate ModelAssumptions retirement full-module dual-blind re-audit (15 declarations)
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_faithful
  deepseek_v4_1_flash: verified_with_caveats
verdict: verified_with_caveats
caveats:
- Eigen-coordinate Hessian criteria assume the quadratic form is already diagonal in an orthonormal eigenbasis with nonzero
  eigenvalues and apply at nondegenerate stationary points; the nonstationary-limit construction does not enforce the consecutive
  BFGS update recursion, and no global BFGS convergence theorem is asserted.
provenance:
  independent_of_author: true
  review_commit: e883850d8250613acd4739dcafac80f76fbf6a98
audited_declarations_count: 15
audited_declarations:
- FormalChem.ComputationalChemistry.GeometryOptimization.curvature_nonnegative_on_minimum
- FormalChem.ComputationalChemistry.GeometryOptimization.minimum_iff_positive_definite_hessian
- FormalChem.ComputationalChemistry.GeometryOptimization.minimum_iff_positive_eigenvalues
- FormalChem.ComputationalChemistry.GeometryOptimization.index_one_iff_unique_negative
- FormalChem.ComputationalChemistry.GeometryOptimization.index_one_has_higher_and_lower
- FormalChem.ComputationalChemistry.GeometryOptimization.quartic_degenerate_minimum
- FormalChem.ComputationalChemistry.GeometryOptimization.bfgs_secant
- FormalChem.ComputationalChemistry.GeometryOptimization.bfgs_symmetric
- FormalChem.ComputationalChemistry.GeometryOptimization.bfgs_positive_definite
- FormalChem.ComputationalChemistry.GeometryOptimization.wolfe_positive_curvature
- FormalChem.ComputationalChemistry.GeometryOptimization.wolfe_gradient_tends_to_zero
- FormalChem.ComputationalChemistry.GeometryOptimization.cluster_point_stationary
- FormalChem.ComputationalChemistry.GeometryOptimization.full_newton_quadratic_bound
- FormalChem.ComputationalChemistry.GeometryOptimization.wolfe_secant_nonstationary_limit
- FormalChem.ComputationalChemistry.GeometryOptimization.damped_newton_wolfe_not_quadratic
```

### `SA-M4-W12-NormalModesThermochemistry-v2`

```yaml
record_id: SA-M4-W12-NormalModesThermochemistry-v2
audit_kind: catalog_entry
entry_id: M4-W12-NormalModesThermochemistry
module: FormalChem/ComputationalChemistry/NormalModesThermochemistry.lean
watched_files:
- Chemlib/Meta/SimpSets.lean
- Chemlib/StatisticalMechanics/BoltzmannGibbs.lean
- FormalChem/ComputationalChemistry/NormalModesThermochemistry.lean
- lake-manifest.json
- lean-toolchain
audited_commit: de75f6e50398d0b103a240736233c4b238979d8b
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_with_caveats
  deepseek_v4_1_flash: verified_with_caveats
verdict: verified_with_caveats
caveats:
- Harmonic RRHO ideal-gas factorization in units hbar = k_B = 1; Nonlinear geometry excludes linear molecules (3N - 5).
- normal_mode_basis provides an eigenbasis without asserting positive eigenvalues; thermochemical convergence and additivity
  require positive frequencies and summable sector spectra.
provenance:
  independent_of_author: true
  generating_model_family: gpt
  review_commit: de75f6e50398d0b103a240736233c4b238979d8b
audited_declarations_count: 15
audited_declarations:
- FormalChem.ComputationalChemistry.NormalModesThermochemistry.weightedRigid_injective
- FormalChem.ComputationalChemistry.NormalModesThermochemistry.rigid_rank_six
- FormalChem.ComputationalChemistry.NormalModesThermochemistry.normal_mode_count
- FormalChem.ComputationalChemistry.NormalModesThermochemistry.weightedHessian_symmetric
- FormalChem.ComputationalChemistry.NormalModesThermochemistry.weightedHessian_rigid_zero
- FormalChem.ComputationalChemistry.NormalModesThermochemistry.normal_mode_basis
- FormalChem.ComputationalChemistry.NormalModesThermochemistry.oscillator_diagonal
- FormalChem.ComputationalChemistry.NormalModesThermochemistry.zero_point_isLeast
- FormalChem.ComputationalChemistry.NormalModesThermochemistry.oscillator_summable_iff
- FormalChem.ComputationalChemistry.NormalModesThermochemistry.oscillator_hasSum
- FormalChem.ComputationalChemistry.NormalModesThermochemistry.vibrational_hasSum
- FormalChem.ComputationalChemistry.NormalModesThermochemistry.molecular_partition
- FormalChem.ComputationalChemistry.NormalModesThermochemistry.helmholtz_additive
- FormalChem.ComputationalChemistry.NormalModesThermochemistry.thermalCorrections_additive
- FormalChem.ComputationalChemistry.NormalModesThermochemistry.quartic_minimum_flat_mode
```

### `SA-M4-W12-MetropolisMonteCarlo-v2`

```yaml
record_id: SA-M4-W12-MetropolisMonteCarlo-v2
audit_kind: catalog_entry
entry_id: M4-W12-MetropolisMonteCarlo
module: FormalChem/ComputationalChemistry/MetropolisMonteCarlo.lean
watched_files:
- FormalChem/ComputationalChemistry/MetropolisMonteCarlo.lean
- lake-manifest.json
- lean-toolchain
audited_commit: de75f6e50398d0b103a240736233c4b238979d8b
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_with_caveats
  deepseek_v4_1_flash: verified_faithful
verdict: verified_with_caveats
caveats:
- weight divides by T, and acceptance_energy, boltzmann_stationary, detailed_balance, and converge_to_boltzmann omit 0 < T;
  at T = 0 Lean's totalization makes exp(-E/0) = 1, degenerating Boltzmann weights to uniform and acceptance to 1 (only acceptance_downhill
  carries 0 < T).
provenance:
  independent_of_author: true
  generating_model_family: gpt
  review_commit: de75f6e50398d0b103a240736233c4b238979d8b
audited_declarations_count: 15
audited_declarations:
- FormalChem.ComputationalChemistry.MetropolisMonteCarlo.acceptance_energy
- FormalChem.ComputationalChemistry.MetropolisMonteCarlo.acceptance_downhill
- FormalChem.ComputationalChemistry.MetropolisMonteCarlo.boltzmann_probability
- FormalChem.ComputationalChemistry.MetropolisMonteCarlo.transition_stochastic
- FormalChem.ComputationalChemistry.MetropolisMonteCarlo.detailed_balance
- FormalChem.ComputationalChemistry.MetropolisMonteCarlo.boltzmann_stationary
- FormalChem.ComputationalChemistry.MetropolisMonteCarlo.unique_stationary
- FormalChem.ComputationalChemistry.MetropolisMonteCarlo.converge_to_boltzmann
- FormalChem.ComputationalChemistry.MetropolisMonteCarlo.independent_mean_variance
- FormalChem.ComputationalChemistry.MetropolisMonteCarlo.independent_standard_error
- FormalChem.ComputationalChemistry.MetropolisMonteCarlo.correlated_mean_variance
- FormalChem.ComputationalChemistry.MetropolisMonteCarlo.asymptotic_mean_variance
- FormalChem.ComputationalChemistry.MetropolisMonteCarlo.effective_sample_fraction
- FormalChem.ComputationalChemistry.MetropolisMonteCarlo.effective_fraction_lt_one_iff
- FormalChem.ComputationalChemistry.MetropolisMonteCarlo.anticorrelated_two_state
```

### `SA-M4-W12-KernelMachineLearningPotentials-v2`

```yaml
record_id: SA-M4-W12-KernelMachineLearningPotentials-v2
audit_kind: catalog_entry
entry_id: M4-W12-KernelMachineLearningPotentials
module: FormalChem/ComputationalChemistry/KernelMachineLearningPotentials.lean
watched_files:
- Chemlib/ComputationalChemistry/Equivariance.lean
- FormalChem/ComputationalChemistry/KernelMachineLearningPotentials.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 4ce8dafb9fad8911cfc3489771ccb0750e7d786c
scope: v0.14.0 namespace migration and full-module dual-blind semantic audit
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_with_caveats
  kimi_k3_1_pro: verified_with_caveats
verdict: verified_with_caveats
caveats:
- Predictions are linear kernel-ridge regressions in a real RKHS with a fixed reproducing kernel, scalar labels, and a strictly
  positive isotropic ridge penalty; the Gaussian posterior and variance formulas require centred joint Gaussianity and fail
  for covariance-only priors.
- The atom-additive potential uses shared per-species readouts of pairwise squared-distance descriptors, so orientation-dependent,
  many-body, cutoff, and charge-aware interactions enter only through the supplied channel.
provenance:
  independent_of_author: true
  review_commit: 4ce8dafb9fad8911cfc3489771ccb0750e7d786c
audited_declarations_count: 15
audited_declarations:
- FormalChem.ComputationalChemistry.KernelMachineLearningPotentials.expansion_evaluation
- FormalChem.ComputationalChemistry.KernelMachineLearningPotentials.ridgeMatrix_posDef
- FormalChem.ComputationalChemistry.KernelMachineLearningPotentials.ridge_coefficients_unique
- FormalChem.ComputationalChemistry.KernelMachineLearningPotentials.ridge_excess
- FormalChem.ComputationalChemistry.KernelMachineLearningPotentials.ridge_representer
- FormalChem.ComputationalChemistry.KernelMachineLearningPotentials.ridge_prediction_weights
- FormalChem.ComputationalChemistry.KernelMachineLearningPotentials.atomicEnergy_invariant
- FormalChem.ComputationalChemistry.KernelMachineLearningPotentials.pairSq_rigid
- FormalChem.ComputationalChemistry.KernelMachineLearningPotentials.localEnergy_relabel
- FormalChem.ComputationalChemistry.KernelMachineLearningPotentials.localEnergy_rigid
- FormalChem.ComputationalChemistry.KernelMachineLearningPotentials.residual_uncorrelated
- FormalChem.ComputationalChemistry.KernelMachineLearningPotentials.linear_prediction_variance
- FormalChem.ComputationalChemistry.KernelMachineLearningPotentials.kernel_best_linear_unbiased
- FormalChem.ComputationalChemistry.KernelMachineLearningPotentials.gaussian_posterior
- FormalChem.ComputationalChemistry.KernelMachineLearningPotentials.covariance_only_counterexample
```

### `SA-M4-W12-GraphCanonicalization-v2`

```yaml
record_id: SA-M4-W12-GraphCanonicalization-v2
audit_kind: catalog_entry
entry_id: M4-W12-GraphCanonicalization
module: FormalChem/ComputationalChemistry/GraphCanonicalization.lean
watched_files:
- FormalChem/ComputationalChemistry/GraphCanonicalization.lean
- lake-manifest.json
- lean-toolchain
audited_commit: de75f6e50398d0b103a240736233c4b238979d8b
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_faithful
  deepseek_v4_1_flash: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  independent_of_author: true
  generating_model_family: gpt
  review_commit: de75f6e50398d0b103a240736233c4b238979d8b
audited_declarations_count: 15
audited_declarations:
- FormalChem.ComputationalChemistry.GraphCanonicalization.canonicalString_invariant
- FormalChem.ComputationalChemistry.GraphCanonicalization.canonicalString_eq_iff
- FormalChem.ComputationalChemistry.GraphCanonicalization.isomorphism_decision_correct
- FormalChem.ComputationalChemistry.GraphCanonicalization.denseColours_correct
- FormalChem.ComputationalChemistry.GraphCanonicalization.colours_refine
- FormalChem.ComputationalChemistry.GraphCanonicalization.colours_equivalence
- FormalChem.ComputationalChemistry.GraphCanonicalization.colours_stabilize
- FormalChem.ComputationalChemistry.GraphCanonicalization.refinement_polynomial_work
- FormalChem.ComputationalChemistry.GraphCanonicalization.automorphism_same_colour
- FormalChem.ComputationalChemistry.GraphCanonicalization.histogram_invariant
- FormalChem.ComputationalChemistry.GraphCanonicalization.histogram_mismatch_not_isomorphic
- FormalChem.ComputationalChemistry.GraphCanonicalization.tree_histogram_iff
- FormalChem.ComputationalChemistry.GraphCanonicalization.regular_colours_uniform
- FormalChem.ComputationalChemistry.GraphCanonicalization.stable_colour_strictly_coarser_than_orbits
- FormalChem.ComputationalChemistry.GraphCanonicalization.regular_graphs_indistinguishable
```

### `SA-M4-W12-DistanceGeometryEmbedding-v2`

```yaml
record_id: SA-M4-W12-DistanceGeometryEmbedding-v2
audit_kind: catalog_entry
entry_id: M4-W12-DistanceGeometryEmbedding
module: FormalChem/ComputationalChemistry/DistanceGeometryEmbedding.lean
watched_files:
- FormalChem/ComputationalChemistry/DistanceGeometryEmbedding.lean
- lake-manifest.json
- lean-toolchain
audited_commit: de75f6e50398d0b103a240736233c4b238979d8b
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_faithful
  deepseek_v4_1_flash: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  independent_of_author: true
  generating_model_family: gpt
  review_commit: de75f6e50398d0b103a240736233c4b238979d8b
audited_declarations_count: 15
audited_declarations:
- FormalChem.ComputationalChemistry.DistanceGeometryEmbedding.anchoredGram_distances
- FormalChem.ComputationalChemistry.DistanceGeometryEmbedding.squared_distance_from_gram
- FormalChem.ComputationalChemistry.DistanceGeometryEmbedding.gram_rank_le_three
- FormalChem.ComputationalChemistry.DistanceGeometryEmbedding.exists_configuration_of_psd_rank
- FormalChem.ComputationalChemistry.DistanceGeometryEmbedding.realizable_iff_gram
- FormalChem.ComputationalChemistry.DistanceGeometryEmbedding.realizable_iff_all_origins
- FormalChem.ComputationalChemistry.DistanceGeometryEmbedding.smoothStep_tightens
- FormalChem.ComputationalChemistry.DistanceGeometryEmbedding.smoothStep_triangle_bounds
- FormalChem.ComputationalChemistry.DistanceGeometryEmbedding.smoothStep_preserves
- FormalChem.ComputationalChemistry.DistanceGeometryEmbedding.smooth_tightens
- FormalChem.ComputationalChemistry.DistanceGeometryEmbedding.smooth_compatible_iff
- FormalChem.ComputationalChemistry.DistanceGeometryEmbedding.smooth_intervals_nonempty
- FormalChem.ComputationalChemistry.DistanceGeometryEmbedding.smooth_upper_triangle
- FormalChem.ComputationalChemistry.DistanceGeometryEmbedding.lower_sum_counterexample
- FormalChem.ComputationalChemistry.DistanceGeometryEmbedding.triangle_bounds_do_not_certify_three_dimensions
```

### `SA-M4-W12-BasisSetSuperpositionError-v1`

```yaml
record_id: SA-M4-W12-BasisSetSuperpositionError-v1
audit_kind: catalog_entry
entry_id: M4-W12-BasisSetSuperpositionError
module: FormalChem/ComputationalChemistry/BasisSetSuperpositionError.lean
watched_files:
- Chemlib/QuantumChemistry/VariationalPrinciple.lean
- FormalChem/ComputationalChemistry/BasisSetSuperpositionError.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 086c7b7d619e1ad06ccfa0586fdeb0467392b0fa
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  gemini_4_neon: verified_with_caveats
  gpt_6_2_astra: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 15
audited_declarations:
- FormalChem.ComputationalChemistry.BasisSetSuperpositionError.basisEnergy_ge_groundEnergy
- FormalChem.ComputationalChemistry.BasisSetSuperpositionError.basisEnergy_antitone
- FormalChem.ComputationalChemistry.BasisSetSuperpositionError.basisEnergy_lt_iff_trial
- FormalChem.ComputationalChemistry.BasisSetSuperpositionError.basisEnergy_eq_groundEnergy_of_eigenstate
- FormalChem.ComputationalChemistry.BasisSetSuperpositionError.counterpoise_shift
- FormalChem.ComputationalChemistry.BasisSetSuperpositionError.rawInteraction_le_counterpoise
- FormalChem.ComputationalChemistry.BasisSetSuperpositionError.counterpoise_eq_raw_iff
- FormalChem.ComputationalChemistry.BasisSetSuperpositionError.counterpoise_residual
- FormalChem.ComputationalChemistry.BasisSetSuperpositionError.counterpoise_exact_iff
- FormalChem.ComputationalChemistry.BasisSetSuperpositionError.reference_error_decomposition
- FormalChem.ComputationalChemistry.BasisSetSuperpositionError.referenceInteraction_bounds
- FormalChem.ComputationalChemistry.BasisSetSuperpositionError.correctionError_pos_iff
- FormalChem.ComputationalChemistry.BasisSetSuperpositionError.reference_split_nonunique
- FormalChem.ComputationalChemistry.BasisSetSuperpositionError.strict_enlargement_equal_energy
- FormalChem.ComputationalChemistry.BasisSetSuperpositionError.counterpoise_inexact_example
```

### `SA-M4-W12-OverpotentialDecomposition-v5`

```yaml
record_id: SA-M4-W12-OverpotentialDecomposition-v5
audit_kind: catalog_entry
entry_id: M4-W12-OverpotentialDecomposition
module: FormalChem/Electrochemistry/OverpotentialDecomposition.lean
watched_files:
- Chemlib/Electrochemistry/ButlerVolmer.lean
- Chemlib/Electrochemistry/ElectrochemicalPotential.lean
- Chemlib/Electrochemistry/InterfaceKinetics.lean
- Chemlib/Electrochemistry/Marcus.lean
- Chemlib/Electrochemistry/NernstEquation.lean
- Chemlib/Electrochemistry/TafelKinetics.lean
- Chemlib/Foundations/Premises.lean
- Chemlib/Kinetics/ArrheniusLaw.lean
- Chemlib/Kinetics/CollisionTheory.lean
- Chemlib/Kinetics/TransitionStateTheory.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/StatisticalMechanics/Equipartition.lean
- Chemlib/Thermodynamics/ChemicalEquilibrium.lean
- Chemlib/Thermodynamics/ChemicalPotential.lean
- Chemlib/Thermodynamics/GibbsHelmholtz.lean
- Chemlib/Thermodynamics/MaxwellRelations.lean
- Chemlib/Thermodynamics/OpenThermodynamics.lean
- FormalChem/Electrochemistry/OverpotentialDecomposition.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 04cd1e9cfa2b45fab1e636beb00178ad0a52ea58
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_with_caveats
  deepseek_v4_1_flash: verified_with_caveats
verdict: verified_with_caveats
caveats:
- Lumped 1-D electrode/electrolyte slab with constant conductivity and current-independent Butler-Volmer kinetics; concentration-dependent
  conductivity, double-layer charging, and mass-transport limiting currents are excluded.
- Nernst concentration terms use totalized Real.log (physically meaningful only for positive surface/bulk activities), and
  interior_min_marginal_balance requires an interior local minimum in a free current variable.
provenance:
  independent_of_author: true
  generating_model_family: gpt
  review_commit: 04cd1e9cfa2b45fab1e636beb00178ad0a52ea58
audited_declarations_count: 19
audited_declarations:
- FormalChem.Electrochemistry.OverpotentialDecomposition.activation_inverse
- FormalChem.Electrochemistry.OverpotentialDecomposition.activation_nonneg_iff
- FormalChem.Electrochemistry.OverpotentialDecomposition.concentration_drop_eq_log_ratio
- FormalChem.Electrochemistry.OverpotentialDecomposition.ohmic_drop_linear
- FormalChem.Electrochemistry.OverpotentialDecomposition.voltage_decomposition
- FormalChem.Electrochemistry.OverpotentialDecomposition.driven_losses_nonneg
- FormalChem.Electrochemistry.OverpotentialDecomposition.driven_cell_voltage_decomposition
- FormalChem.Electrochemistry.OverpotentialDecomposition.interior_min_marginal_balance
- FormalChem.Electrochemistry.OverpotentialDecomposition.constrained_min_counterexample
- FormalChem.Electrochemistry.OverpotentialDecomposition.low_current_activation_slope
- FormalChem.Electrochemistry.OverpotentialDecomposition.low_current_activation_dominates
- FormalChem.Electrochemistry.OverpotentialDecomposition.low_current_ohmic_dominates
- FormalChem.Electrochemistry.OverpotentialDecomposition.high_current_tafel_limit
- FormalChem.Electrochemistry.OverpotentialDecomposition.high_current_activation_to_ohmic_ratio
- FormalChem.Electrochemistry.OverpotentialDecomposition.high_current_ohmic_dominates
- FormalChem.Electrochemistry.OverpotentialDecomposition.diffusionLayer_surface_eq
- FormalChem.Electrochemistry.OverpotentialDecomposition.concentration_overpotential_of_diffusionLayer
- FormalChem.Electrochemistry.OverpotentialDecomposition.ohmic_drop_of_potentialProfile
- FormalChem.Electrochemistry.OverpotentialDecomposition.voltage_decomposition_of_transport
```

### `SA-M4-W12-CorrosionMixedPotential-v5`

```yaml
record_id: SA-M4-W12-CorrosionMixedPotential-v5
audit_kind: catalog_entry
entry_id: M4-W12-CorrosionMixedPotential
module: FormalChem/Electrochemistry/CorrosionMixedPotential.lean
watched_files:
- Chemlib/Electrochemistry/ButlerVolmer.lean
- Chemlib/Electrochemistry/ElectrochemicalPotential.lean
- Chemlib/Electrochemistry/InterfaceKinetics.lean
- Chemlib/Electrochemistry/Marcus.lean
- Chemlib/Electrochemistry/NernstEquation.lean
- Chemlib/Electrochemistry/TafelKinetics.lean
- Chemlib/Foundations/Premises.lean
- Chemlib/Kinetics/ArrheniusLaw.lean
- Chemlib/Kinetics/CollisionTheory.lean
- Chemlib/Kinetics/TransitionStateTheory.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/StatisticalMechanics/Equipartition.lean
- Chemlib/Thermodynamics/ChemicalEquilibrium.lean
- Chemlib/Thermodynamics/ChemicalPotential.lean
- Chemlib/Thermodynamics/GibbsHelmholtz.lean
- Chemlib/Thermodynamics/MaxwellRelations.lean
- Chemlib/Thermodynamics/OpenThermodynamics.lean
- FormalChem/Electrochemistry/CorrosionMixedPotential.lean
- lake-manifest.json
- lean-toolchain
audited_commit: e883850d8250613acd4739dcafac80f76fbf6a98
scope: Wave A boilerplate ModelAssumptions retirement full-module dual-blind re-audit (19 declarations)
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_with_caveats
  deepseek_v4_1_flash: verified_with_caveats
verdict: verified_with_caveats
caveats:
- Closed-form mixed-potential and corrosion-current formulas use irreversible single-branch Tafel kinetics on an equipotential
  surface, neglecting ohmic drop, mass-transport limits, passive films, and additional redox couples; the full Butler-Volmer
  section bounds reverse-branch truncation error under matched Tafel slopes.
- Equilibrium potentials may appear in either order and the mixed potential need not lie between them without the explicit
  inequality hypotheses stated in the between-potential theorems.
provenance:
  independent_of_author: true
  review_commit: e883850d8250613acd4739dcafac80f76fbf6a98
audited_declarations_count: 19
audited_declarations:
- FormalChem.Electrochemistry.CorrosionMixedPotential.partialCurrent_pos
- FormalChem.Electrochemistry.CorrosionMixedPotential.partialCurrent_log_ratio
- FormalChem.Electrochemistry.CorrosionMixedPotential.netCurrent_zero_iff
- FormalChem.Electrochemistry.CorrosionMixedPotential.corrosionCurrent_eq_common
- FormalChem.Electrochemistry.CorrosionMixedPotential.mixedPotential_iff
- FormalChem.Electrochemistry.CorrosionMixedPotential.mixedPotential_existsUnique
- FormalChem.Electrochemistry.CorrosionMixedPotential.mixedPotential_inverse_slope_formula
- FormalChem.Electrochemistry.CorrosionMixedPotential.mixedPotential_weightedMean_iff
- FormalChem.Electrochemistry.CorrosionMixedPotential.mixedPotential_between_iff
- FormalChem.Electrochemistry.CorrosionMixedPotential.equal_exchange_strictly_between
- FormalChem.Electrochemistry.CorrosionMixedPotential.mixedPotential_outside_example
- FormalChem.Electrochemistry.CorrosionMixedPotential.corrosionCurrent_formula
- FormalChem.Electrochemistry.CorrosionMixedPotential.corrosionCurrent_increases_exchange
- FormalChem.Electrochemistry.CorrosionMixedPotential.corrosionCurrent_decreases_slope_iff
- FormalChem.Electrochemistry.CorrosionMixedPotential.corrosionCurrent_slope_reversal
- FormalChem.Electrochemistry.CorrosionMixedPotential.fullNetCurrent_strictMono
- FormalChem.Electrochemistry.CorrosionMixedPotential.fullNetCurrent_existsUnique_zero
- FormalChem.Electrochemistry.CorrosionMixedPotential.fullMixedPotential_between
- FormalChem.Electrochemistry.CorrosionMixedPotential.fullNetCurrent_sub_tafel_bound
```

### `SA-M4-W14-NeutronActivationAnalysis-v3`

```yaml
record_id: SA-M4-W14-NeutronActivationAnalysis-v3
audit_kind: catalog_entry
entry_id: M4-W14-NeutronActivationAnalysis
module: FormalChem/NuclearAndRadiochemistry/NeutronActivationAnalysis.lean
watched_files:
- FormalChem/NuclearAndRadiochemistry/NeutronActivationAnalysis.lean
- lake-manifest.json
- lean-toolchain
audited_commit: de75f6e50398d0b103a240736233c4b238979d8b
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_with_caveats
  deepseek_v4_1_flash: verified_with_caveats
verdict: verified_with_caveats
caveats:
- Thin target with negligible burnup, single first-order decaying product, and constant production during irradiation.
- Only right derivatives at phase start are required; cooling assumes no further production and background/competing channels
  are omitted.
provenance:
  independent_of_author: true
  generating_model_family: gpt
  review_commit: de75f6e50398d0b103a240736233c4b238979d8b
audited_declarations_count: 14
audited_declarations:
- FormalChem.NuclearAndRadiochemistry.NeutronActivationAnalysis.activity_of_balance
- FormalChem.NuclearAndRadiochemistry.NeutronActivationAnalysis.irradiation_activity
- FormalChem.NuclearAndRadiochemistry.NeutronActivationAnalysis.saturationFactor_eq
- FormalChem.NuclearAndRadiochemistry.NeutronActivationAnalysis.saturationFactor_bounds
- FormalChem.NuclearAndRadiochemistry.NeutronActivationAnalysis.saturationFactor_strictMono
- FormalChem.NuclearAndRadiochemistry.NeutronActivationAnalysis.saturationFactor_at_halfLives
- FormalChem.NuclearAndRadiochemistry.NeutronActivationAnalysis.saturationFactor_tendsto_one
- FormalChem.NuclearAndRadiochemistry.NeutronActivationAnalysis.activity_tendsto_source
- FormalChem.NuclearAndRadiochemistry.NeutronActivationAnalysis.marginal_gain
- FormalChem.NuclearAndRadiochemistry.NeutronActivationAnalysis.marginal_gain_tendsto_zero
- FormalChem.NuclearAndRadiochemistry.NeutronActivationAnalysis.cooling_activity
- FormalChem.NuclearAndRadiochemistry.NeutronActivationAnalysis.delayed_activity
- FormalChem.NuclearAndRadiochemistry.NeutronActivationAnalysis.delayed_activity_lt_cooled_saturation
- FormalChem.NuclearAndRadiochemistry.NeutronActivationAnalysis.delayed_activity_tendsto
```

### `SA-M4-W14-IsochronDating-v2`

```yaml
record_id: SA-M4-W14-IsochronDating-v2
audit_kind: catalog_entry
entry_id: M4-W14-IsochronDating
module: FormalChem/NuclearAndRadiochemistry/IsochronDating.lean
watched_files:
- FormalChem/NuclearAndRadiochemistry/IsochronDating.lean
- lake-manifest.json
- lean-toolchain
audited_commit: de75f6e50398d0b103a240736233c4b238979d8b
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_with_caveats
  deepseek_v4_1_flash: verified_with_caveats
verdict: verified_with_caveats
caveats:
- Balance laws apply only after closure with constant reference isotope; statistical line fitting and slope-error estimation
  are outside scope.
- Uncertainty is first-order propagation at fixed decay rate; Sample requires only right derivatives on [0, inf).
provenance:
  independent_of_author: true
  generating_model_family: gpt
  review_commit: de75f6e50398d0b103a240736233c4b238979d8b
audited_declarations_count: 15
audited_declarations:
- FormalChem.NuclearAndRadiochemistry.IsochronDating.parent_at_closure
- FormalChem.NuclearAndRadiochemistry.IsochronDating.total_inventory_conserved
- FormalChem.NuclearAndRadiochemistry.IsochronDating.daughter_ingrowth
- FormalChem.NuclearAndRadiochemistry.IsochronDating.isotope_ratio_affine
- FormalChem.NuclearAndRadiochemistry.IsochronDating.suite_isochron_iff
- FormalChem.NuclearAndRadiochemistry.IsochronDating.common_intercept_iff
- FormalChem.NuclearAndRadiochemistry.IsochronDating.slope_from_two_samples
- FormalChem.NuclearAndRadiochemistry.IsochronDating.slope_nonneg_iff
- FormalChem.NuclearAndRadiochemistry.IsochronDating.age_from_slope_iff
- FormalChem.NuclearAndRadiochemistry.IsochronDating.age_from_two_samples
- FormalChem.NuclearAndRadiochemistry.IsochronDating.age_hasDerivAt
- FormalChem.NuclearAndRadiochemistry.IsochronDating.first_order_age_uncertainty
- FormalChem.NuclearAndRadiochemistry.IsochronDating.finite_age_change
- FormalChem.NuclearAndRadiochemistry.IsochronDating.finite_age_change_lt_linear
- FormalChem.NuclearAndRadiochemistry.IsochronDating.collinearity_without_common_initial
```

### `SA-M4-W14-DecayHeat-v1`

```yaml
record_id: SA-M4-W14-DecayHeat-v1
audit_kind: catalog_entry
entry_id: M4-W14-DecayHeat
module: FormalChem/NuclearAndRadiochemistry/DecayHeat.lean
watched_files:
- FormalChem/NuclearAndRadiochemistry/DecayHeat.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 086c7b7d619e1ad06ccfa0586fdeb0467392b0fa
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  gemini_4_neon: verified_faithful
  gpt_6_2_astra: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 16
audited_declarations:
- FormalChem.NuclearAndRadiochemistry.DecayHeat.inventory_after_shutdown
- FormalChem.NuclearAndRadiochemistry.DecayHeat.heatPower_exponential_sum
- FormalChem.NuclearAndRadiochemistry.DecayHeat.finite_inventory_scaled_limit
- FormalChem.NuclearAndRadiochemistry.DecayHeat.constant_production_buildup
- FormalChem.NuclearAndRadiochemistry.DecayHeat.integrated_heat_inventory_loss
- FormalChem.NuclearAndRadiochemistry.DecayHeat.firstHour_fraction_bounds
- FormalChem.NuclearAndRadiochemistry.DecayHeat.firstHour_fraction_arbitrary
- FormalChem.NuclearAndRadiochemistry.DecayHeat.firstHour_removal_required
- FormalChem.NuclearAndRadiochemistry.DecayHeat.equilibrium_spectrum_power_law
- FormalChem.NuclearAndRadiochemistry.DecayHeat.binned_spectrum_bounds
- FormalChem.NuclearAndRadiochemistry.DecayHeat.binned_spectrum_power_law_limit
- FormalChem.NuclearAndRadiochemistry.DecayHeat.finite_irradiation_power_law
- FormalChem.NuclearAndRadiochemistry.DecayHeat.long_irradiation_limit
- FormalChem.NuclearAndRadiochemistry.DecayHeat.wayWigner_measured_samples
- FormalChem.NuclearAndRadiochemistry.DecayHeat.wayWigner_firstHour_fraction
- FormalChem.NuclearAndRadiochemistry.DecayHeat.modelAssumptions_nonempty
```

### `SA-M4-W14-FissionProductYields-v2`

```yaml
record_id: SA-M4-W14-FissionProductYields-v2
audit_kind: catalog_entry
entry_id: M4-W14-FissionProductYields
module: FormalChem/NuclearAndRadiochemistry/FissionProductYields.lean
watched_files:
- FormalChem/NuclearAndRadiochemistry/FissionProductYields.lean
- lake-manifest.json
- lean-toolchain
audited_commit: de75f6e50398d0b103a240736233c4b238979d8b
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_with_caveats
  deepseek_v4_1_flash: verified_with_caveats
verdict: verified_with_caveats
caveats:
- Bimodality depends on empirical rise/fall monotonicity and symmetric-suppression gap inputs; conservation alone permits
  a central maximum.
- Decay calculation is a finite serial isobaric chain without feedback branches; prompt-neutron convention must match the
  event mass balance.
provenance:
  independent_of_author: true
  generating_model_family: gpt
  review_commit: de75f6e50398d0b103a240736233c4b238979d8b
audited_declarations_count: 14
audited_declarations:
- FormalChem.NuclearAndRadiochemistry.FissionProductYields.massYield_nonneg
- FormalChem.NuclearAndRadiochemistry.FissionProductYields.sum_massYield
- FormalChem.NuclearAndRadiochemistry.FissionProductYields.massMoment_eq_parent_sub_emission
- FormalChem.NuclearAndRadiochemistry.FissionProductYields.massMoment_eq_parent_iff
- FormalChem.NuclearAndRadiochemistry.FissionProductYields.complementaryYield_light
- FormalChem.NuclearAndRadiochemistry.FissionProductYields.complementaryYield_reflect
- FormalChem.NuclearAndRadiochemistry.FissionProductYields.complementaryYield_center
- FormalChem.NuclearAndRadiochemistry.FissionProductYields.symmetricSplit_counterexample
- FormalChem.NuclearAndRadiochemistry.FissionProductYields.empirical_bimodal
- FormalChem.NuclearAndRadiochemistry.FissionProductYields.oddParent_bimodal
- FormalChem.NuclearAndRadiochemistry.FissionProductYields.stableYield_path_sum
- FormalChem.NuclearAndRadiochemistry.FissionProductYields.stableYield_ge_direct
- FormalChem.NuclearAndRadiochemistry.FissionProductYields.stableYield_le_independent_sum
- FormalChem.NuclearAndRadiochemistry.FissionProductYields.stableYield_eq_sum_of_unit_branches
```

### `SA-M4-W14-CyclohexaneConformersAndAValues-v2`

```yaml
record_id: SA-M4-W14-CyclohexaneConformersAndAValues-v2
audit_kind: catalog_entry
entry_id: M4-W14-CyclohexaneConformersAndAValues
module: FormalChem/OrganicAndInorganic/CyclohexaneConformersAndAValues.lean
watched_files:
- FormalChem/OrganicAndInorganic/CyclohexaneConformersAndAValues.lean
- lake-manifest.json
- lean-toolchain
audited_commit: e883850d8250613acd4739dcafac80f76fbf6a98
scope: Wave A boilerplate ModelAssumptions retirement full-module dual-blind re-audit (15 declarations)
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_with_caveats
  kimi_k3_1_pro: verified_faithful
verdict: verified_with_caveats
caveats:
- Ideal tetrahedral geometry, two-state Boltzmann populations, and additive diaxial contact energies with positive R, T, and
  total concentration carried directly in the theorem hypotheses.
provenance:
  independent_of_author: true
  review_commit: e883850d8250613acd4739dcafac80f76fbf6a98
audited_declarations_count: 15
audited_declarations:
- FormalChem.OrganicAndInorganic.CyclohexaneConformersAndAValues.chair_torsion
- FormalChem.OrganicAndInorganic.CyclohexaneConformersAndAValues.ring_torsions_up_to_reversal
- FormalChem.OrganicAndInorganic.CyclohexaneConformersAndAValues.boat_torsion
- FormalChem.OrganicAndInorganic.CyclohexaneConformersAndAValues.skeleton_tetrahedral
- FormalChem.OrganicAndInorganic.CyclohexaneConformersAndAValues.chair_directed_readings
- FormalChem.OrganicAndInorganic.CyclohexaneConformersAndAValues.boat_has_two_eclipsed_bonds
- FormalChem.OrganicAndInorganic.CyclohexaneConformersAndAValues.ringFlip_preserves_carbon_and_face
- FormalChem.OrganicAndInorganic.CyclohexaneConformersAndAValues.ringFlip_exchanges_sites
- FormalChem.OrganicAndInorganic.CyclohexaneConformersAndAValues.ringFlip_involutive
- FormalChem.OrganicAndInorganic.CyclohexaneConformersAndAValues.ringFlip_bijective
- FormalChem.OrganicAndInorganic.CyclohexaneConformersAndAValues.chair_site_counts
- FormalChem.OrganicAndInorganic.CyclohexaneConformersAndAValues.equilibrium_concentrations
- FormalChem.OrganicAndInorganic.CyclohexaneConformersAndAValues.equilibrium_ratio
- FormalChem.OrganicAndInorganic.CyclohexaneConformersAndAValues.aValue_eq_energyDifference
- FormalChem.OrganicAndInorganic.CyclohexaneConformersAndAValues.diaxial_energy_gap
```

### `SA-M4-W14-ProchiralityAndStereotopicFaces-v5`

```yaml
record_id: SA-M4-W14-ProchiralityAndStereotopicFaces-v5
audit_kind: catalog_entry
entry_id: M4-W14-ProchiralityAndStereotopicFaces
module: FormalChem/OrganicAndInorganic/ProchiralityAndStereotopicFaces.lean
watched_files:
- Chemlib/Structure/TetrahedralChirality.lean
- FormalChem/OrganicAndInorganic/ProchiralityAndStereotopicFaces.lean
- FormalChem/Structure/Stereochemistry.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 6197494bc4f8f7d0c61b9090180d719767f46f8c
scope: v0.13.0 namespace migration / transitive dependency refresh after chemlib v0.13.0 promotion
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_with_caveats
  kimi_k3_1_pro: verified_faithful
verdict: verified_with_caveats
caveats:
- The replacement-test classification is formulated for rigid nondegenerate four-site tetrahedral frames and permutation subgroups
  of S4; conformational flexibility, multicentre stereochemistry, and explicit CIP priority-tree computation are outside scope.
- replacement_trichotomy takes constitutional equivalence as an explicit witness hypothesis with K supplied as an abstract
  subgroup parameter, and Re/Si assignment uses the stipulated viewing and priority orientation with coplanar frames undefined.
provenance:
  independent_of_author: true
  review_commit: 6197494bc4f8f7d0c61b9090180d719767f46f8c
audited_declarations_count: 15
audited_declarations:
- FormalChem.OrganicAndInorganic.ProchiralityAndStereotopicFaces.marked_match_iff
- FormalChem.OrganicAndInorganic.ProchiralityAndStereotopicFaces.homotopic_iff_proper
- FormalChem.OrganicAndInorganic.ProchiralityAndStereotopicFaces.mirror_superposition_iff_improper
- FormalChem.OrganicAndInorganic.ProchiralityAndStereotopicFaces.enantiotopic_iff_improper_only
- FormalChem.OrganicAndInorganic.ProchiralityAndStereotopicFaces.diastereotopic_iff_separate_orbits
- FormalChem.OrganicAndInorganic.ProchiralityAndStereotopicFaces.replacement_trichotomy
- FormalChem.OrganicAndInorganic.ProchiralityAndStereotopicFaces.enantiotopic_replacements_chiral
- FormalChem.OrganicAndInorganic.ProchiralityAndStereotopicFaces.prochiral_parent_symmetries
- FormalChem.OrganicAndInorganic.ProchiralityAndStereotopicFaces.prochiral_unique_enantiotopic_pair
- FormalChem.OrganicAndInorganic.ProchiralityAndStereotopicFaces.modelAssumptions_realized
- FormalChem.OrganicAndInorganic.ProchiralityAndStereotopicFaces.whole_scaffold_counterexample
- FormalChem.OrganicAndInorganic.ProchiralityAndStereotopicFaces.face_undefined_iff_coplanar
- FormalChem.OrganicAndInorganic.ProchiralityAndStereotopicFaces.proper_frame_preserves_face
- FormalChem.OrganicAndInorganic.ProchiralityAndStereotopicFaces.improper_frame_exchanges_faces
- FormalChem.OrganicAndInorganic.ProchiralityAndStereotopicFaces.reflection_exchanges_re_si
```

### `SA-M4-W14-SN2WaldenInversion-v6`

```yaml
record_id: SA-M4-W14-SN2WaldenInversion-v6
audit_kind: catalog_entry
entry_id: M4-W14-SN2WaldenInversion
module: FormalChem/OrganicAndInorganic/SN2WaldenInversion.lean
watched_files:
- Chemlib/Structure/TetrahedralChirality.lean
- FormalChem/OrganicAndInorganic/SN2WaldenInversion.lean
- FormalChem/Structure/Stereochemistry.lean
- lake-manifest.json
- lean-toolchain
audited_commit: de75f6e50398d0b103a240736233c4b238979d8b
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_with_caveats
  deepseek_v4_1_flash: verified_with_caveats
verdict: verified_with_caveats
caveats:
- Umbrella path and quartic double-well energy are postulated model inputs; CIP priority orders at endpoints are external
  inputs.
- Quasi-equilibrium activated-complex balance assumes an ideal dilute mixture with equal encounter coefficients at fixed medium
  and temperature.
provenance:
  independent_of_author: true
  generating_model_family: gpt
  review_commit: de75f6e50398d0b103a240736233c4b238979d8b
audited_declarations_count: 14
audited_declarations:
- FormalChem.OrganicAndInorganic.SN2WaldenInversion.transition_energy_strict_max
- FormalChem.OrganicAndInorganic.SN2WaldenInversion.backside_axial_collinear
- FormalChem.OrganicAndInorganic.SN2WaldenInversion.axial_sites_straddle_carbon
- FormalChem.OrganicAndInorganic.SN2WaldenInversion.equatorial_gram_of_balance
- FormalChem.OrganicAndInorganic.SN2WaldenInversion.trigonalBipyramid_iff_planar_crossing
- FormalChem.OrganicAndInorganic.SN2WaldenInversion.transitionState_trigonalBipyramid
- FormalChem.OrganicAndInorganic.SN2WaldenInversion.frame_determinant
- FormalChem.OrganicAndInorganic.SN2WaldenInversion.walden_inversion
- FormalChem.OrganicAndInorganic.SN2WaldenInversion.descriptor_inverts_iff_same_parity
- FormalChem.OrganicAndInorganic.SN2WaldenInversion.priority_swap_retains_R
- FormalChem.OrganicAndInorganic.SN2WaldenInversion.encounter_flux_factorizes
- FormalChem.OrganicAndInorganic.SN2WaldenInversion.activated_concentration
- FormalChem.OrganicAndInorganic.SN2WaldenInversion.second_order_rate_law
- FormalChem.OrganicAndInorganic.SN2WaldenInversion.independent_concentration_scaling
```

### `SA-M4-W14-E2AntiPeriplanarElimination-v2`

```yaml
record_id: SA-M4-W14-E2AntiPeriplanarElimination-v2
audit_kind: catalog_entry
entry_id: M4-W14-E2AntiPeriplanarElimination
module: FormalChem/OrganicAndInorganic/E2AntiPeriplanarElimination.lean
watched_files:
- FormalChem/OrganicAndInorganic/E2AntiPeriplanarElimination.lean
- lake-manifest.json
- lean-toolchain
audited_commit: e883850d8250613acd4739dcafac80f76fbf6a98
scope: Wave A boilerplate ModelAssumptions retirement full-module dual-blind re-audit (15 declarations)
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_faithful
  kimi_k3_1_pro: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  independent_of_author: true
  review_commit: e883850d8250613acd4739dcafac80f76fbf6a98
audited_declarations_count: 15
audited_declarations:
- FormalChem.OrganicAndInorganic.E2AntiPeriplanarElimination.orbitalOverlap_rotation
- FormalChem.OrganicAndInorganic.E2AntiPeriplanarElimination.orbitalOverlap_anti
- FormalChem.OrganicAndInorganic.E2AntiPeriplanarElimination.overlapStrength_deficit
- FormalChem.OrganicAndInorganic.E2AntiPeriplanarElimination.overlapStrength_globalMaximum
- FormalChem.OrganicAndInorganic.E2AntiPeriplanarElimination.overlapStrength_maximal_iff
- FormalChem.OrganicAndInorganic.E2AntiPeriplanarElimination.syn_anti_tie_without_invariant_channel
- FormalChem.OrganicAndInorganic.E2AntiPeriplanarElimination.anti_energy_shift_strict
- FormalChem.OrganicAndInorganic.E2AntiPeriplanarElimination.chair_axial_dihedral
- FormalChem.OrganicAndInorganic.E2AntiPeriplanarElimination.chair_nonaxial_gauche
- FormalChem.OrganicAndInorganic.E2AntiPeriplanarElimination.chair_anti_iff_transDiaxial
- FormalChem.OrganicAndInorganic.E2AntiPeriplanarElimination.chair_overlap_maximal_iff_transDiaxial
- FormalChem.OrganicAndInorganic.E2AntiPeriplanarElimination.rigid_product_iff
- FormalChem.OrganicAndInorganic.E2AntiPeriplanarElimination.rigid_product_existsUnique
- FormalChem.OrganicAndInorganic.E2AntiPeriplanarElimination.chair_product_geometry
- FormalChem.OrganicAndInorganic.E2AntiPeriplanarElimination.rigid_product_degenerate_iff
```

### `SA-M4-W14-GrunwaldWinsteinSolventScale-v2`

```yaml
record_id: SA-M4-W14-GrunwaldWinsteinSolventScale-v2
audit_kind: catalog_entry
entry_id: M4-W14-GrunwaldWinsteinSolventScale
module: FormalChem/OrganicAndInorganic/GrunwaldWinsteinSolventScale.lean
watched_files:
- FormalChem/OrganicAndInorganic/GrunwaldWinsteinSolventScale.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 895d2657a9fece609ddbc9538e61ad7b2027a695
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  gemini_4_neon: verified_with_caveats
  gpt_6_2_astra: verified_faithful
verdict: verified_with_caveats
audited_declarations_count: 15
audited_declarations:
- FormalChem.OrganicAndInorganic.GrunwaldWinsteinSolventScale.rate_pos
- FormalChem.OrganicAndInorganic.GrunwaldWinsteinSolventScale.logRateRatio_of_state_energies
- FormalChem.OrganicAndInorganic.GrunwaldWinsteinSolventScale.ionisingPower_at_standard
- FormalChem.OrganicAndInorganic.GrunwaldWinsteinSolventScale.ionisingPower_of_reference
- FormalChem.OrganicAndInorganic.GrunwaldWinsteinSolventScale.reference_unit_sensitivity
- FormalChem.OrganicAndInorganic.GrunwaldWinsteinSolventScale.two_parameter_relation
- FormalChem.OrganicAndInorganic.GrunwaldWinsteinSolventScale.grunwaldWinstein_relation
- FormalChem.OrganicAndInorganic.GrunwaldWinsteinSolventScale.sensitivity_from_solvent_pair
- FormalChem.OrganicAndInorganic.GrunwaldWinsteinSolventScale.sensitivity_eq_iff_charge_separation_eq
- FormalChem.OrganicAndInorganic.GrunwaldWinsteinSolventScale.equal_sensitivity_rate_ratio
- FormalChem.OrganicAndInorganic.GrunwaldWinsteinSolventScale.common_slope_iff
- FormalChem.OrganicAndInorganic.GrunwaldWinsteinSolventScale.scatter_iff_observable_witness
- FormalChem.OrganicAndInorganic.GrunwaldWinsteinSolventScale.matched_power_scatter
- FormalChem.OrganicAndInorganic.GrunwaldWinsteinSolventScale.proportional_second_coordinate_fit
- FormalChem.OrganicAndInorganic.GrunwaldWinsteinSolventScale.collinear_series_counterexample
```

### `SA-M4-W14-BellEvansPolanyiRelation-v2`

```yaml
record_id: SA-M4-W14-BellEvansPolanyiRelation-v2
audit_kind: catalog_entry
entry_id: M4-W14-BellEvansPolanyiRelation
module: FormalChem/OrganicAndInorganic/BellEvansPolanyiRelation.lean
watched_files:
- Chemlib/Electrochemistry/Marcus.lean
- FormalChem/OrganicAndInorganic/BellEvansPolanyiRelation.lean
- lake-manifest.json
- lean-toolchain
audited_commit: e883850d8250613acd4739dcafac80f76fbf6a98
scope: Wave A boilerplate ModelAssumptions retirement full-module dual-blind re-audit (15 declarations)
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_with_caveats
  kimi_k3_1_pro: verified_with_caveats
verdict: verified_with_caveats
caveats:
- Concerns the reduced Marcus barrier (equal positive force constant, distinct minima, reaction free energy strictly inside
  the reorganization window) and separately assumed affine series; the diabatic parabola crossing connection resides in the
  imported Chemlib.Electrochemistry.Marcus lemmas.
provenance:
  independent_of_author: true
  review_commit: e883850d8250613acd4739dcafac80f76fbf6a98
audited_declarations_count: 15
audited_declarations:
- FormalChem.OrganicAndInorganic.BellEvansPolanyiRelation.barrier_deriv
- FormalChem.OrganicAndInorganic.BellEvansPolanyiRelation.normal_slope_iff
- FormalChem.OrganicAndInorganic.BellEvansPolanyiRelation.endpoint_slopes
- FormalChem.OrganicAndInorganic.BellEvansPolanyiRelation.local_affine_approximation
- FormalChem.OrganicAndInorganic.BellEvansPolanyiRelation.tangent_remainder
- FormalChem.OrganicAndInorganic.BellEvansPolanyiRelation.tangent_le_barrier
- FormalChem.OrganicAndInorganic.BellEvansPolanyiRelation.tangent_exact_iff
- FormalChem.OrganicAndInorganic.BellEvansPolanyiRelation.tangent_error_bound
- FormalChem.OrganicAndInorganic.BellEvansPolanyiRelation.no_global_affine_barrier
- FormalChem.OrganicAndInorganic.BellEvansPolanyiRelation.secant_slope_at_midpoint
- FormalChem.OrganicAndInorganic.BellEvansPolanyiRelation.marcus_reverse_barrier
- FormalChem.OrganicAndInorganic.BellEvansPolanyiRelation.marcus_reverse_slope
- FormalChem.OrganicAndInorganic.BellEvansPolanyiRelation.barrier_difference
- FormalChem.OrganicAndInorganic.BellEvansPolanyiRelation.reverse_affine_series
- FormalChem.OrganicAndInorganic.BellEvansPolanyiRelation.affine_enthalpy_iff
```

### `SA-M4-W14-RadicalHalogenationSelectivity-v4`

```yaml
record_id: SA-M4-W14-RadicalHalogenationSelectivity-v4
audit_kind: catalog_entry
entry_id: M4-W14-RadicalHalogenationSelectivity
module: FormalChem/OrganicAndInorganic/RadicalHalogenationSelectivity.lean
watched_files:
- Chemlib/Kinetics/ArrheniusLaw.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/StatisticalMechanics/Equipartition.lean
- FormalChem/OrganicAndInorganic/RadicalHalogenationSelectivity.lean
- lake-manifest.json
- lean-toolchain
audited_commit: e883850d8250613acd4739dcafac80f76fbf6a98
scope: Wave A boilerplate ModelAssumptions retirement full-module dual-blind re-audit (20 declarations)
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_with_caveats
  kimi_k3_1_pro: verified_faithful
verdict: verified_with_caveats
caveats:
- Hammond-Arrhenius selectivity model assuming positive temperature, ordered bond energies, and 0 < alphaCl < alphaBr < 1,
  excluding steric, polar, diffusion, and chain-termination effects; in rate-law theorems T denotes elapsed time while temp
  denotes temperature.
provenance:
  independent_of_author: true
  review_commit: e883850d8250613acd4739dcafac80f76fbf6a98
audited_declarations_count: 20
audited_declarations:
- FormalChem.OrganicAndInorganic.RadicalHalogenationSelectivity.product_fractions
- FormalChem.OrganicAndInorganic.RadicalHalogenationSelectivity.product_ratio_with_sites
- FormalChem.OrganicAndInorganic.RadicalHalogenationSelectivity.product_ratio_eq_rate_ratio_iff
- FormalChem.OrganicAndInorganic.RadicalHalogenationSelectivity.selectivity_eq_exp
- FormalChem.OrganicAndInorganic.RadicalHalogenationSelectivity.product_ratio_eq_weighted_exp
- FormalChem.OrganicAndInorganic.RadicalHalogenationSelectivity.hammond_log
- FormalChem.OrganicAndInorganic.RadicalHalogenationSelectivity.hammond_log10
- FormalChem.OrganicAndInorganic.RadicalHalogenationSelectivity.uncorrected_log10_iff
- FormalChem.OrganicAndInorganic.RadicalHalogenationSelectivity.partial_barrier_shift
- FormalChem.OrganicAndInorganic.RadicalHalogenationSelectivity.tertiary_secondary_primary_rates
- FormalChem.OrganicAndInorganic.RadicalHalogenationSelectivity.selectivity_strictMono
- FormalChem.OrganicAndInorganic.RadicalHalogenationSelectivity.selectivity_limit_zero
- FormalChem.OrganicAndInorganic.RadicalHalogenationSelectivity.selectivity_limit_one
- FormalChem.OrganicAndInorganic.RadicalHalogenationSelectivity.selectivity_bounds
- FormalChem.OrganicAndInorganic.RadicalHalogenationSelectivity.bromination_more_selective
- FormalChem.OrganicAndInorganic.RadicalHalogenationSelectivity.yield_eq_amount_of_parallel_ode
- FormalChem.OrganicAndInorganic.RadicalHalogenationSelectivity.selectivity_of_parallel_ode
- FormalChem.OrganicAndInorganic.RadicalHalogenationSelectivity.bulk_ratio_of_parallel_ode_arrhenius
- FormalChem.OrganicAndInorganic.RadicalHalogenationSelectivity.selectivity_strictAntiOn_temp
- FormalChem.OrganicAndInorganic.RadicalHalogenationSelectivity.selectivity_tendsto_one_atTop_temp
```

### `SA-M4-W14-ChelateEffect-v2`

```yaml
record_id: SA-M4-W14-ChelateEffect-v2
audit_kind: catalog_entry
entry_id: M4-W14-ChelateEffect
module: FormalChem/OrganicAndInorganic/ChelateEffect.lean
watched_files:
- FormalChem/OrganicAndInorganic/ChelateEffect.lean
- lake-manifest.json
- lean-toolchain
audited_commit: de75f6e50398d0b103a240736233c4b238979d8b
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_with_caveats
  deepseek_v4_1_flash: verified_with_caveats
verdict: verified_with_caveats
caveats:
- Ideal equal-weight state-counting model at fixed temperature and ionic strength; interactions, specific solvation, and ring
  strain are excluded.
- Macrocycle comparisons assume identical bound states and identical binding enthalpy.
provenance:
  independent_of_author: true
  generating_model_family: gpt
  review_commit: de75f6e50398d0b103a240736233c4b238979d8b
audited_declarations_count: 15
audited_declarations:
- FormalChem.OrganicAndInorganic.ChelateEffect.uniform_entropy_eq_log_card
- FormalChem.OrganicAndInorganic.ChelateEffect.released_water_entropy
- FormalChem.OrganicAndInorganic.ChelateEffect.net_translation_entropy
- FormalChem.OrganicAndInorganic.ChelateEffect.net_translation_pos_iff
- FormalChem.OrganicAndInorganic.ChelateEffect.exchange_entropy_balance
- FormalChem.OrganicAndInorganic.ChelateEffect.ring_closure_entropy_gain
- FormalChem.OrganicAndInorganic.ChelateEffect.ring_closure_entropy_favored
- FormalChem.OrganicAndInorganic.ChelateEffect.exchange_gibbs_balance
- FormalChem.OrganicAndInorganic.ChelateEffect.translation_dominates_iff
- FormalChem.OrganicAndInorganic.ChelateEffect.favorable_of_translation
- FormalChem.OrganicAndInorganic.ChelateEffect.unfavorable_enthalpy_exists
- FormalChem.OrganicAndInorganic.ChelateEffect.macrocycle_entropy_gain
- FormalChem.OrganicAndInorganic.ChelateEffect.macrocycle_entropy_gt_iff
- FormalChem.OrganicAndInorganic.ChelateEffect.macrocycle_gibbs_gain
- FormalChem.OrganicAndInorganic.ChelateEffect.macrocycle_gibbs_lt_iff
```

### `SA-M4-W14-LigandSubstitutionMechanisms-v2`

```yaml
record_id: SA-M4-W14-LigandSubstitutionMechanisms-v2
audit_kind: catalog_entry
entry_id: M4-W14-LigandSubstitutionMechanisms
module: FormalChem/OrganicAndInorganic/LigandSubstitutionMechanisms.lean
watched_files:
- FormalChem/OrganicAndInorganic/LigandSubstitutionMechanisms.lean
- lake-manifest.json
- lean-toolchain
audited_commit: e883850d8250613acd4739dcafac80f76fbf6a98
scope: Wave A boilerplate ModelAssumptions retirement full-module dual-blind re-audit (15 declarations)
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_faithful
  kimi_k3_1_pro: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  independent_of_author: true
  review_commit: e883850d8250613acd4739dcafac80f76fbf6a98
audited_declarations_count: 15
audited_declarations:
- FormalChem.OrganicAndInorganic.LigandSubstitutionMechanisms.observed_affine
- FormalChem.OrganicAndInorganic.LigandSubstitutionMechanisms.ligandOrder_formula
- FormalChem.OrganicAndInorganic.LigandSubstitutionMechanisms.zero_order_iff
- FormalChem.OrganicAndInorganic.LigandSubstitutionMechanisms.mixed_order_iff
- FormalChem.OrganicAndInorganic.LigandSubstitutionMechanisms.first_order_iff
- FormalChem.OrganicAndInorganic.LigandSubstitutionMechanisms.kinetic_order_trichotomy
- FormalChem.OrganicAndInorganic.LigandSubstitutionMechanisms.dissociative_independence_iff
- FormalChem.OrganicAndInorganic.LigandSubstitutionMechanisms.two_concentrations_identify
- FormalChem.OrganicAndInorganic.LigandSubstitutionMechanisms.interchange_second_order
- FormalChem.OrganicAndInorganic.LigandSubstitutionMechanisms.parent_loss_both_routes
- FormalChem.OrganicAndInorganic.LigandSubstitutionMechanisms.intermediate_detection_counterexample
- FormalChem.OrganicAndInorganic.LigandSubstitutionMechanisms.trans_capture_ratio
- FormalChem.OrganicAndInorganic.LigandSubstitutionMechanisms.trans_rate_lt_iff
- FormalChem.OrganicAndInorganic.LigandSubstitutionMechanisms.trans_series_strictMono
- FormalChem.OrganicAndInorganic.LigandSubstitutionMechanisms.ground_state_order_counterexample
```

### `SA-M4-W14-ChemicalEquilibriumStatMech-v4`

```yaml
record_id: SA-M4-W14-ChemicalEquilibriumStatMech-v4
audit_kind: catalog_entry
entry_id: M4-W14-ChemicalEquilibriumStatMech
module: FormalChem/StatisticalMechanics/ChemicalEquilibriumStatMech.lean
watched_files:
- Chemlib/StatisticalMechanics/Equipartition.lean
- FormalChem/StatisticalMechanics/ChemicalEquilibriumStatMech.lean
- FormalChem/StatisticalMechanics/RigidRotor.lean
- lake-manifest.json
- lean-toolchain
audited_commit: e883850d8250613acd4739dcafac80f76fbf6a98
scope: Wave A boilerplate ModelAssumptions retirement full-module dual-blind re-audit (15 declarations)
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_faithful
  deepseek_v4_1_flash: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  independent_of_author: true
  review_commit: e883850d8250613acd4739dcafac80f76fbf6a98
audited_declarations_count: 15
audited_declarations:
- FormalChem.StatisticalMechanics.ChemicalEquilibriumStatMech.grandPartition_eq_exp
- FormalChem.StatisticalMechanics.ChemicalEquilibriumStatMech.meanOccupation_eq
- FormalChem.StatisticalMechanics.ChemicalEquilibriumStatMech.density_eq
- FormalChem.StatisticalMechanics.ChemicalEquilibriumStatMech.equilibrium_density_product
- FormalChem.StatisticalMechanics.ChemicalEquilibriumStatMech.translation_gaussian
- FormalChem.StatisticalMechanics.ChemicalEquilibriumStatMech.translation_wavelength
- FormalChem.StatisticalMechanics.ChemicalEquilibriumStatMech.wavelength_ratio_cubed
- FormalChem.StatisticalMechanics.ChemicalEquilibriumStatMech.translation_mass_ratio
- FormalChem.StatisticalMechanics.ChemicalEquilibriumStatMech.wavelength_exponent_counterexample
- FormalChem.StatisticalMechanics.ChemicalEquilibriumStatMech.separable_state_sum
- FormalChem.StatisticalMechanics.ChemicalEquilibriumStatMech.exchange_partition_ratio
- FormalChem.StatisticalMechanics.ChemicalEquilibriumStatMech.rotorMolecule_factors
- FormalChem.StatisticalMechanics.ChemicalEquilibriumStatMech.isotope_mechanical_reduction
- FormalChem.StatisticalMechanics.ChemicalEquilibriumStatMech.diatomic_mass_factor
- FormalChem.StatisticalMechanics.ChemicalEquilibriumStatMech.ground_energy_cancels
```

### `SA-M4-W15-GaussianIntegrals-v4`

```yaml
record_id: SA-M4-W15-GaussianIntegrals-v4
audit_kind: catalog_entry
entry_id: M4-W15-GaussianIntegrals
module: FormalChem/ComputationalChemistry/GaussianIntegrals.lean
watched_files:
- Chemlib/QuantumChemistry/DeterminantExpansion.lean
- Chemlib/QuantumChemistry/GaussianIntegrals.lean
- Chemlib/QuantumChemistry/SlaterDeterminant.lean
- Chemlib/QuantumChemistry/SpinHalf.lean
- FormalChem/ComputationalChemistry/GaussianIntegrals.lean
- lake-manifest.json
- lean-toolchain
audited_commit: de75f6e50398d0b103a240736233c4b238979d8b
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_faithful
  deepseek_v4_1_flash: verified_with_caveats
verdict: verified_with_caveats
caveats:
- Primitive Cartesian Gaussians are unnormalized, the inverse-distance Coulomb kernel is totalized to 0 at coincidence as
  a measure-zero convention, and the divided forward Boys recurrence requires T != 0.
provenance:
  independent_of_author: true
  generating_model_family: gpt
  review_commit: de75f6e50398d0b103a240736233c4b238979d8b
audited_declarations_count: 15
audited_declarations:
- FormalChem.ComputationalChemistry.GaussianIntegrals.productCenter_on_segment
- FormalChem.ComputationalChemistry.GaussianIntegrals.gaussian_product
- FormalChem.ComputationalChemistry.GaussianIntegrals.overlap
- FormalChem.ComputationalChemistry.GaussianIntegrals.boys_zero
- FormalChem.ComputationalChemistry.GaussianIntegrals.boys_recurrence
- FormalChem.ComputationalChemistry.GaussianIntegrals.coulomb_laplace
- FormalChem.ComputationalChemistry.GaussianIntegrals.nuclear_attraction
- FormalChem.ComputationalChemistry.GaussianIntegrals.four_center_eri
- FormalChem.ComputationalChemistry.GaussianIntegrals.cartesian_nuclear_attraction
- FormalChem.ComputationalChemistry.GaussianIntegrals.cartesian_eri
- FormalChem.ComputationalChemistry.GaussianIntegrals.moment_evaluation
- FormalChem.ComputationalChemistry.GaussianIntegrals.cartesian_overlap
- FormalChem.ComputationalChemistry.GaussianIntegrals.cartesian_kinetic
- FormalChem.ComputationalChemistry.GaussianIntegrals.boys_derivative
- FormalChem.ComputationalChemistry.GaussianIntegrals.eri_horizontal_recurrences
```

### `SA-M4-W15-BetheWeizsackerMassFormula-v3`

```yaml
record_id: SA-M4-W15-BetheWeizsackerMassFormula-v3
audit_kind: catalog_entry
entry_id: M4-W15-BetheWeizsackerMassFormula
module: FormalChem/NuclearAndRadiochemistry/BetheWeizsackerMassFormula.lean
watched_files:
- Chemlib/NuclearAndRadiochemistry/IsotopeAndStability.lean
- FormalChem/NuclearAndRadiochemistry/BetheWeizsackerMassFormula.lean
- lake-manifest.json
- lean-toolchain
audited_commit: e69c38e1d45711e2d9b4be4c88878a2c06458935
scope: Wave C L1 -> L2 model-derived upgrade and full-module dual-blind semantic audit (26 declarations)
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_with_caveats
  deepseek_v4_1_flash: verified_with_caveats
verdict: verified_with_caveats
caveats:
- The liquid-drop assembly uses an incompressible uniform sphere of density rho, surface tension sigma, a uniformly charged
  sphere, and a two-species three-dimensional free Fermi gas expanded to second order in delta = N - Z; bulk binding density,
  surface tension, radius constant, and pairing remain empirical inputs.
- liquidDropCoefficients sets pairing := 0 as a placeholder unused by smoothBinding, so bindingEnergy with those coefficients
  omits pairing; deformation, shell corrections, and reaction rates lie outside the liquid-drop model.
provenance:
  independent_of_author: true
  review_commit: e69c38e1d45711e2d9b4be4c88878a2c06458935
audited_declarations_count: 26
audited_declarations:
- FormalChem.NuclearAndRadiochemistry.BetheWeizsackerMassFormula.modelAssumptions_satisfiable
- FormalChem.NuclearAndRadiochemistry.BetheWeizsackerMassFormula.massDefect_five_terms
- FormalChem.NuclearAndRadiochemistry.BetheWeizsackerMassFormula.smoothBinding_strictConcave
- FormalChem.NuclearAndRadiochemistry.BetheWeizsackerMassFormula.smoothBinding_vertex_gap
- FormalChem.NuclearAndRadiochemistry.BetheWeizsackerMassFormula.smoothBinding_integer_max_iff
- FormalChem.NuclearAndRadiochemistry.BetheWeizsackerMassFormula.pairing_isobar_branches
- FormalChem.NuclearAndRadiochemistry.BetheWeizsackerMassFormula.pairedBinding_integer_max_iff
- FormalChem.NuclearAndRadiochemistry.BetheWeizsackerMassFormula.evenEven_beats_oddOdd_iff
- FormalChem.NuclearAndRadiochemistry.BetheWeizsackerMassFormula.pairing_counterexample
- FormalChem.NuclearAndRadiochemistry.BetheWeizsackerMassFormula.atomicMass_valley_difference
- FormalChem.NuclearAndRadiochemistry.BetheWeizsackerMassFormula.specificBinding_eq
- FormalChem.NuclearAndRadiochemistry.BetheWeizsackerMassFormula.specificBinding_strictMono_below_peak
- FormalChem.NuclearAndRadiochemistry.BetheWeizsackerMassFormula.specificBinding_strictAnti_above_peak
- FormalChem.NuclearAndRadiochemistry.BetheWeizsackerMassFormula.specificBinding_unique_peak
- FormalChem.NuclearAndRadiochemistry.BetheWeizsackerMassFormula.fusion_fission_binding_trends
- FormalChem.NuclearAndRadiochemistry.BetheWeizsackerMassFormula.sphere_volume
- FormalChem.NuclearAndRadiochemistry.BetheWeizsackerMassFormula.sphere_area
- FormalChem.NuclearAndRadiochemistry.BetheWeizsackerMassFormula.surface_energy
- FormalChem.NuclearAndRadiochemistry.BetheWeizsackerMassFormula.enclosed_charge_deriv
- FormalChem.NuclearAndRadiochemistry.BetheWeizsackerMassFormula.sphere_coulomb_integral
- FormalChem.NuclearAndRadiochemistry.BetheWeizsackerMassFormula.nuclear_coulomb_energy
- FormalChem.NuclearAndRadiochemistry.BetheWeizsackerMassFormula.fermiEnergy_strict_min
- FormalChem.NuclearAndRadiochemistry.BetheWeizsackerMassFormula.fermiEnergy_stationary
- FormalChem.NuclearAndRadiochemistry.BetheWeizsackerMassFormula.fermiEnergy_second_deriv
- FormalChem.NuclearAndRadiochemistry.BetheWeizsackerMassFormula.fermi_quadratic_term
- FormalChem.NuclearAndRadiochemistry.BetheWeizsackerMassFormula.liquidDrop_smoothBinding_eq
```

### `SA-M4-W15-HundsRulesTermSymbols-v1`

```yaml
record_id: SA-M4-W15-HundsRulesTermSymbols-v1
audit_kind: catalog_entry
entry_id: M4-W15-HundsRulesTermSymbols
module: FormalChem/OrganicAndInorganic/HundsRulesTermSymbols.lean
watched_files:
- FormalChem/OrganicAndInorganic/HundsRulesTermSymbols.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 086c7b7d619e1ad06ccfa0586fdeb0467392b0fa
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  gemini_4_neon: verified_faithful
  gpt_6_2_astra: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 16
audited_declarations:
- FormalChem.OrganicAndInorganic.HundsRulesTermSymbols.microstate_count
- FormalChem.OrganicAndInorganic.HundsRulesTermSymbols.shell_generating_function
- FormalChem.OrganicAndInorganic.HundsRulesTermSymbols.term_dimension
- FormalChem.OrganicAndInorganic.HundsRulesTermSymbols.particle_hole_weights
- FormalChem.OrganicAndInorganic.HundsRulesTermSymbols.particle_hole_terms
- FormalChem.OrganicAndInorganic.HundsRulesTermSymbols.russell_saunders_decomposition
- FormalChem.OrganicAndInorganic.HundsRulesTermSymbols.total_term_dimension
- FormalChem.OrganicAndInorganic.HundsRulesTermSymbols.hund_term_occurs
- FormalChem.OrganicAndInorganic.HundsRulesTermSymbols.hund_first_rule
- FormalChem.OrganicAndInorganic.HundsRulesTermSymbols.hund_second_rule
- FormalChem.OrganicAndInorganic.HundsRulesTermSymbols.lande_interval_rule
- FormalChem.OrganicAndInorganic.HundsRulesTermSymbols.hund_third_below
- FormalChem.OrganicAndInorganic.HundsRulesTermSymbols.hund_third_above
- FormalChem.OrganicAndInorganic.HundsRulesTermSymbols.half_filled_level
- FormalChem.OrganicAndInorganic.HundsRulesTermSymbols.modelAssumptions_satisfiable
- FormalChem.OrganicAndInorganic.HundsRulesTermSymbols.modelAssumptions_nonempty
```

### `SA-M4-W15-DissociativeAdsorption-v3`

```yaml
record_id: SA-M4-W15-DissociativeAdsorption-v3
audit_kind: catalog_entry
entry_id: M4-W15-DissociativeAdsorption
module: FormalChem/SurfaceAndCatalysis/DissociativeAdsorption.lean
watched_files:
- Chemlib/Dynamics/Flow.lean
- Chemlib/Dynamics/ScalarFlows.lean
- Chemlib/Kinetics/MassAction.lean
- Chemlib/Kinetics/Network.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/StatisticalMechanics/BoltzmannGibbs.lean
- Chemlib/SurfaceAndCatalysis/LangmuirIsotherm.lean
- FormalChem/SurfaceAndCatalysis/DissociativeAdsorption.lean
- lake-manifest.json
- lean-toolchain
audited_commit: de75f6e50398d0b103a240736233c4b238979d8b
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_with_caveats
  deepseek_v4_1_flash: verified_with_caveats
verdict: verified_with_caveats
caveats:
- Ideal Langmuir model with independent equivalent sites and no lateral interactions; pressure enters through activity K*p,
  and Sieverts' law is stated as a ratio limit in activity units.
provenance:
  independent_of_author: true
  generating_model_family: gpt
  review_commit: de75f6e50398d0b103a240736233c4b238979d8b
audited_declarations_count: 14
audited_declarations:
- FormalChem.SurfaceAndCatalysis.DissociativeAdsorption.nSite_balance_iff
- FormalChem.SurfaceAndCatalysis.DissociativeAdsorption.diatomic_balance_iff
- FormalChem.SurfaceAndCatalysis.DissociativeAdsorption.coverage_strictMonoOn
- FormalChem.SurfaceAndCatalysis.DissociativeAdsorption.coverage_tendsto_zero
- FormalChem.SurfaceAndCatalysis.DissociativeAdsorption.coverage_tendsto_one
- FormalChem.SurfaceAndCatalysis.DissociativeAdsorption.nSite_molecular_comparison
- FormalChem.SurfaceAndCatalysis.DissociativeAdsorption.molecular_lt_coverage
- FormalChem.SurfaceAndCatalysis.DissociativeAdsorption.coverage_lt_molecular
- FormalChem.SurfaceAndCatalysis.DissociativeAdsorption.coverage_eq_molecular_iff
- FormalChem.SurfaceAndCatalysis.DissociativeAdsorption.quarter_activity_counterexample
- FormalChem.SurfaceAndCatalysis.DissociativeAdsorption.sieverts_low_pressure
- FormalChem.SurfaceAndCatalysis.DissociativeAdsorption.apparentOrder_eq
- FormalChem.SurfaceAndCatalysis.DissociativeAdsorption.apparentOrder_tendsto_half
- FormalChem.SurfaceAndCatalysis.DissociativeAdsorption.apparentOrder_tendsto_zero
```

### `SA-M4-W15-PolyproticSpeciationAndTitration-v2`

```yaml
record_id: SA-M4-W15-PolyproticSpeciationAndTitration-v2
audit_kind: catalog_entry
entry_id: M4-W15-PolyproticSpeciationAndTitration
module: FormalChem/AnalyticalChemistry/PolyproticSpeciationAndTitration.lean
watched_files:
- FormalChem/AnalyticalChemistry/PolyproticSpeciationAndTitration.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 895d2657a9fece609ddbc9538e61ad7b2027a695
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  gemini_4_neon: verified_with_caveats
  gpt_6_2_astra: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 16
audited_declarations:
- FormalChem.AnalyticalChemistry.PolyproticSpeciationAndTitration.alpha_pos
- FormalChem.AnalyticalChemistry.PolyproticSpeciationAndTitration.sum_alpha
- FormalChem.AnalyticalChemistry.PolyproticSpeciationAndTitration.equilibrium_iff
- FormalChem.AnalyticalChemistry.PolyproticSpeciationAndTitration.adjacent_crossover
- FormalChem.AnalyticalChemistry.PolyproticSpeciationAndTitration.mean_hasDerivAt
- FormalChem.AnalyticalChemistry.PolyproticSpeciationAndTitration.variance_pos
- FormalChem.AnalyticalChemistry.PolyproticSpeciationAndTitration.mean_strictMonoOn
- FormalChem.AnalyticalChemistry.PolyproticSpeciationAndTitration.terminal_fractions_monotone
- FormalChem.AnalyticalChemistry.PolyproticSpeciationAndTitration.intermediate_fraction_unimodal
- FormalChem.AnalyticalChemistry.PolyproticSpeciationAndTitration.mean_log_h_hasDerivAt
- FormalChem.AnalyticalChemistry.PolyproticSpeciationAndTitration.chargeBalance_existsUnique
- FormalChem.AnalyticalChemistry.PolyproticSpeciationAndTitration.titrationPH_strictMono
- FormalChem.AnalyticalChemistry.PolyproticSpeciationAndTitration.bufferCapacity_hasDerivAt_pos
- FormalChem.AnalyticalChemistry.PolyproticSpeciationAndTitration.modelAssumptions_satisfiable
- FormalChem.AnalyticalChemistry.PolyproticSpeciationAndTitration.separated_diprotic_counterexample
- FormalChem.AnalyticalChemistry.PolyproticSpeciationAndTitration.modelAssumptions_bridge
```

### `SA-M4-W15-IsotopePatternMassSpectrometry-v3`

```yaml
record_id: SA-M4-W15-IsotopePatternMassSpectrometry-v3
audit_kind: catalog_entry
entry_id: M4-W15-IsotopePatternMassSpectrometry
module: FormalChem/AnalyticalChemistry/IsotopePatternMassSpectrometry.lean
watched_files:
- FormalChem/AnalyticalChemistry/IsotopePatternMassSpectrometry.lean
- lake-manifest.json
- lean-toolchain
audited_commit: de75f6e50398d0b103a240736233c4b238979d8b
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_faithful
  deepseek_v4_1_flash: verified_with_caveats
verdict: verified_with_caveats
caveats:
- Nominal-mass generating-polynomial lattice for independent atoms and binary first satellites; exact isotope mass defects
  and multi-element bin structure are outside scope, and the exponential light-peak bound assumes a nonnegative background
  envelope.
provenance:
  independent_of_author: true
  generating_model_family: gpt
  review_commit: de75f6e50398d0b103a240736233c4b238979d8b
audited_declarations_count: 14
audited_declarations:
- FormalChem.AnalyticalChemistry.IsotopePatternMassSpectrometry.convolution_coeff
- FormalChem.AnalyticalChemistry.IsotopePatternMassSpectrometry.convolution_closed
- FormalChem.AnalyticalChemistry.IsotopePatternMassSpectrometry.convolution_assoc_comm
- FormalChem.AnalyticalChemistry.IsotopePatternMassSpectrometry.molecular_envelope_normalized
- FormalChem.AnalyticalChemistry.IsotopePatternMassSpectrometry.moments_eq_mass_sums
- FormalChem.AnalyticalChemistry.IsotopePatternMassSpectrometry.molecular_moments_add
- FormalChem.AnalyticalChemistry.IsotopePatternMassSpectrometry.binary_peak_formula
- FormalChem.AnalyticalChemistry.IsotopePatternMassSpectrometry.binary_peak_ratio
- FormalChem.AnalyticalChemistry.IsotopePatternMassSpectrometry.binary_mass_spacing
- FormalChem.AnalyticalChemistry.IsotopePatternMassSpectrometry.binary_adjacent_peaks
- FormalChem.AnalyticalChemistry.IsotopePatternMassSpectrometry.binary_mode_iff
- FormalChem.AnalyticalChemistry.IsotopePatternMassSpectrometry.monoisotopic_base_peak_iff
- FormalChem.AnalyticalChemistry.IsotopePatternMassSpectrometry.relative_light_peak_exponential_bound
- FormalChem.AnalyticalChemistry.IsotopePatternMassSpectrometry.relative_light_peak_plateau
```

### `SA-M4-W15-AllostericMWCModel-v4`

```yaml
record_id: SA-M4-W15-AllostericMWCModel-v4
audit_kind: catalog_entry
entry_id: M4-W15-AllostericMWCModel
module: FormalChem/Biochemistry/AllostericMWCModel.lean
watched_files:
- Chemlib/Biochemistry/ProteinLigandBindingAdair.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/StatisticalMechanics/BoltzmannGibbs.lean
- Chemlib/StatisticalMechanics/GrandCanonical.lean
- FormalChem/Biochemistry/AllostericMWCModel.lean
- lake-manifest.json
- lean-toolchain
audited_commit: e883850d8250613acd4739dcafac80f76fbf6a98
scope: Wave A boilerplate ModelAssumptions retirement full-module dual-blind re-audit (16 declarations)
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_faithful
  deepseek_v4_1_flash: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  independent_of_author: true
  review_commit: e883850d8250613acd4739dcafac80f76fbf6a98
audited_declarations_count: 16
audited_declarations:
- FormalChem.Biochemistry.AllostericMWCModel.relaxedFraction_formula
- FormalChem.Biochemistry.AllostericMWCModel.saturation_formula
- FormalChem.Biochemistry.AllostericMWCModel.saturation_odds
- FormalChem.Biochemistry.AllostericMWCModel.hillSlope_formula
- FormalChem.Biochemistry.AllostericMWCModel.saturation_mem_unitInterval
- FormalChem.Biochemistry.AllostericMWCModel.hillSlope_bounds
- FormalChem.Biochemistry.AllostericMWCModel.hillSlope_gt_one_iff
- FormalChem.Biochemistry.AllostericMWCModel.saturation_shift_iff
- FormalChem.Biochemistry.AllostericMWCModel.effectiveL_bias
- FormalChem.Biochemistry.AllostericMWCModel.half_saturation_iff
- FormalChem.Biochemistry.AllostericMWCModel.median_activity_counterexample
- FormalChem.Biochemistry.AllostericMWCModel.twoSite_curvature
- FormalChem.Biochemistry.AllostericMWCModel.twoSite_convex_region_iff
- FormalChem.Biochemistry.AllostericMWCModel.sigmoidal_counterexample
- FormalChem.Biochemistry.AllostericMWCModel.partition_eq_bindingPolynomial
- FormalChem.Biochemistry.AllostericMWCModel.saturation_eq_fractionalOccupancy
```

### `SA-M4-W15-MetabolicControlAnalysis-v4`

```yaml
record_id: SA-M4-W15-MetabolicControlAnalysis-v4
audit_kind: catalog_entry
entry_id: M4-W15-MetabolicControlAnalysis
module: FormalChem/Biochemistry/MetabolicControlAnalysis.lean
watched_files:
- Chemlib/Kinetics/MassAction.lean
- Chemlib/Kinetics/Network.lean
- Chemlib/Meta/SimpSets.lean
- FormalChem/Biochemistry/MetabolicControlAnalysis.lean
- lake-manifest.json
- lean-toolchain
audited_commit: d619f4c214b7f965dafdaea574a49d9c2761f45c
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_3_astra: verified_faithful
verdict: verified_faithful
audited_declarations_count: 15
audited_declarations:
- FormalChem.Biochemistry.MetabolicControlAnalysis.massAction_balance
- FormalChem.Biochemistry.MetabolicControlAnalysis.uniform_activity_balance
- FormalChem.Biochemistry.MetabolicControlAnalysis.concentration_homogeneous
- FormalChem.Biochemistry.MetabolicControlAnalysis.flux_homogeneous
- FormalChem.Biochemistry.MetabolicControlAnalysis.flux_derivative
- FormalChem.Biochemistry.MetabolicControlAnalysis.differentiated_balance
- FormalChem.Biochemistry.MetabolicControlAnalysis.concentration_euler
- FormalChem.Biochemistry.MetabolicControlAnalysis.flux_euler
- FormalChem.Biochemistry.MetabolicControlAnalysis.flux_summation
- FormalChem.Biochemistry.MetabolicControlAnalysis.concentration_summation
- FormalChem.Biochemistry.MetabolicControlAnalysis.flux_connectivity
- FormalChem.Biochemistry.MetabolicControlAnalysis.concentration_connectivity
- FormalChem.Biochemistry.MetabolicControlAnalysis.response_factorization
- FormalChem.Biochemistry.MetabolicControlAnalysis.modelAssumptions_satisfiable
- FormalChem.Biochemistry.MetabolicControlAnalysis.quadratic_activity_counterexample
```

### `SA-M4-W15-MembranePotentialGHK-v3`

```yaml
record_id: SA-M4-W15-MembranePotentialGHK-v3
audit_kind: catalog_entry
entry_id: M4-W15-MembranePotentialGHK
module: FormalChem/Biochemistry/MembranePotentialGHK.lean
watched_files:
- FormalChem/Biochemistry/MembranePotentialGHK.lean
- lake-manifest.json
- lean-toolchain
audited_commit: de75f6e50398d0b103a240736233c4b238979d8b
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_with_caveats
  deepseek_v4_1_flash: verified_with_caveats
verdict: verified_with_caveats
caveats:
- 'Multi-ion voltage and net-current theorems use Ion with cation : Bool, covering monovalent species (z = +/-1) only under
  a constant affine field on a unit slab.'
- Donnan balance covers individual permeant-ion electrochemical equilibrium only, without bulk charge balance or fixed-charge
  inventories.
provenance:
  independent_of_author: true
  generating_model_family: gpt
  review_commit: de75f6e50398d0b103a240736233c4b238979d8b
audited_declarations_count: 14
audited_declarations:
- FormalChem.Biochemistry.MembranePotentialGHK.integratingFactor_profile
- FormalChem.Biochemistry.MembranePotentialGHK.zeroField_flux
- FormalChem.Biochemistry.MembranePotentialGHK.steadyFlux_eq_goldman
- FormalChem.Biochemistry.MembranePotentialGHK.singleIon_current
- FormalChem.Biochemistry.MembranePotentialGHK.monovalent_current
- FormalChem.Biochemistry.MembranePotentialGHK.netCurrent_factorization
- FormalChem.Biochemistry.MembranePotentialGHK.zeroCurrent_iff_voltage
- FormalChem.Biochemistry.MembranePotentialGHK.singlePermeant_nernst
- FormalChem.Biochemistry.MembranePotentialGHK.donnan_balance_iff
- FormalChem.Biochemistry.MembranePotentialGHK.voltage_bounds
- FormalChem.Biochemistry.MembranePotentialGHK.strict_bounds_iff
- FormalChem.Biochemistry.MembranePotentialGHK.equalPotentials_counterexample
- FormalChem.Biochemistry.MembranePotentialGHK.permeability_monotonicity
- FormalChem.Biochemistry.MembranePotentialGHK.reversal_without_donnan
```

### `SA-M4-W15-ZeroOrderUltrasensitivity-v3`

```yaml
record_id: SA-M4-W15-ZeroOrderUltrasensitivity-v3
audit_kind: catalog_entry
entry_id: M4-W15-ZeroOrderUltrasensitivity
module: FormalChem/Biochemistry/ZeroOrderUltrasensitivity.lean
watched_files:
- FormalChem/Biochemistry/ZeroOrderUltrasensitivity.lean
- lake-manifest.json
- lean-toolchain
audited_commit: e883850d8250613acd4739dcafac80f76fbf6a98
scope: Wave A boilerplate ModelAssumptions retirement full-module dual-blind re-audit (14 declarations)
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_faithful
  deepseek_v4_1_flash: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  independent_of_author: true
  review_commit: e883850d8250613acd4739dcafac80f76fbf6a98
audited_declarations_count: 14
audited_declarations:
- FormalChem.Biochemistry.ZeroOrderUltrasensitivity.balance_iff_quadratic
- FormalChem.Biochemistry.ZeroOrderUltrasensitivity.unique_physical_root
- FormalChem.Biochemistry.ZeroOrderUltrasensitivity.response_strictMonoOn
- FormalChem.Biochemistry.ZeroOrderUltrasensitivity.half_activation
- FormalChem.Biochemistry.ZeroOrderUltrasensitivity.equal_activity_value_and_slope
- FormalChem.Biochemistry.ZeroOrderUltrasensitivity.hillCoefficient_formula
- FormalChem.Biochemistry.ZeroOrderUltrasensitivity.hillCoefficient_strictAnti
- FormalChem.Biochemistry.ZeroOrderUltrasensitivity.hillCoefficient_tendsto_atTop
- FormalChem.Biochemistry.ZeroOrderUltrasensitivity.hillCoefficient_symmetry
- FormalChem.Biochemistry.ZeroOrderUltrasensitivity.switch_slope_diverges_iff
- FormalChem.Biochemistry.ZeroOrderUltrasensitivity.switch_slope_path_examples
- FormalChem.Biochemistry.ZeroOrderUltrasensitivity.zero_order_step
- FormalChem.Biochemistry.ZeroOrderUltrasensitivity.first_order_michaelian
- FormalChem.Biochemistry.ZeroOrderUltrasensitivity.response_shape
```

### `SA-M4-W15-KineticProofreading-v3`

```yaml
record_id: SA-M4-W15-KineticProofreading-v3
audit_kind: catalog_entry
entry_id: M4-W15-KineticProofreading
module: FormalChem/Biochemistry/KineticProofreading.lean
watched_files:
- FormalChem/Biochemistry/KineticProofreading.lean
- lake-manifest.json
- lean-toolchain
audited_commit: e883850d8250613acd4739dcafac80f76fbf6a98
scope: Wave A boilerplate ModelAssumptions retirement full-module dual-blind re-audit (14 declarations)
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_with_caveats
  deepseek_v4_1_flash: verified_faithful
verdict: verified_with_caveats
caveats:
- Models a multi-step irreversible proofreading cascade parameterized by the abstract discrimination factor f and forward/off
  rates; positivity and rate hypotheses are carried directly on each theorem.
provenance:
  independent_of_author: true
  review_commit: e883850d8250613acd4739dcafac80f76fbf6a98
audited_declarations_count: 14
audited_declarations:
- FormalChem.Biochemistry.KineticProofreading.detailedBalance_odds
- FormalChem.Biochemistry.KineticProofreading.stationary_exit_currents
- FormalChem.Biochemistry.KineticProofreading.cascade_odds
- FormalChem.Biochemistry.KineticProofreading.cascade_strict_floor
- FormalChem.Biochemistry.KineticProofreading.single_trial_bounds
- FormalChem.Biochemistry.KineticProofreading.sharp_floor_limit
- FormalChem.Biochemistry.KineticProofreading.finite_rate_counterexample
- FormalChem.Biochemistry.KineticProofreading.normalized_error_fraction
- FormalChem.Biochemistry.KineticProofreading.speed_error_bound
- FormalChem.Biochemistry.KineticProofreading.work_per_correct_product
- FormalChem.Biochemistry.KineticProofreading.work_error_bound
- FormalChem.Biochemistry.KineticProofreading.cascade_fuel_lower_bound
- FormalChem.Biochemistry.KineticProofreading.linear_cost_counterexample
- FormalChem.Biochemistry.KineticProofreading.successful_path_work
```

### `SA-M4-W16-BETIsotherm-v3`

```yaml
record_id: SA-M4-W16-BETIsotherm-v3
audit_kind: catalog_entry
entry_id: M4-W16-BETIsotherm
module: FormalChem/SurfaceAndCatalysis/BETIsotherm.lean
watched_files:
- Chemlib/Dynamics/Flow.lean
- Chemlib/Dynamics/ScalarFlows.lean
- Chemlib/Kinetics/MassAction.lean
- Chemlib/Kinetics/Network.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/StatisticalMechanics/BoltzmannGibbs.lean
- Chemlib/SurfaceAndCatalysis/LangmuirIsotherm.lean
- FormalChem/SurfaceAndCatalysis/BETIsotherm.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 2a26b9a3b1ea548a02b0c4fbfe0f86f5897f1bfe
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_with_caveats
  deepseek_v4_1_flash: verified_with_caveats
verdict: verified_with_caveats
caveats:
- The added saturation-boundary counterexample betOrdinate_affine_saturation_counterexample relies on Lean's totalized real
  division (1/0 = 0) at the pole x = 1 outside the model pressure window (0, 1); in ordinary real analysis coverage diverges
  as x -> 1- and the continuous one-sided limit of betOrdinate approaches the affine right-hand side, so the theorem witnesses
  indispensability of the x in (0, 1) hypothesis in Lean's totalized semantics rather than a physical failure of BET linearization.
provenance:
  independent_of_author: true
  author_kind: human
  review_commit: 2a26b9a3b1ea548a02b0c4fbfe0f86f5897f1bfe
audited_declarations_count: 17
audited_declarations:
- FormalChem.SurfaceAndCatalysis.BETIsotherm.modelAssumptions_nonempty
- FormalChem.SurfaceAndCatalysis.BETIsotherm.layerFractions_of_balance
- FormalChem.SurfaceAndCatalysis.BETIsotherm.coverage_of_layer_balance
- FormalChem.SurfaceAndCatalysis.BETIsotherm.betOrdinate_affine
- FormalChem.SurfaceAndCatalysis.BETIsotherm.parameters_of_affine
- FormalChem.SurfaceAndCatalysis.BETIsotherm.coverage_tendsto_zero
- FormalChem.SurfaceAndCatalysis.BETIsotherm.coverage_tendsto_atTop
- FormalChem.SurfaceAndCatalysis.BETIsotherm.coverage_strictMonoOn
- FormalChem.SurfaceAndCatalysis.BETIsotherm.monolayer_langmuir_limit
- FormalChem.SurfaceAndCatalysis.BETIsotherm.coverage_eq_one_iff
- FormalChem.SurfaceAndCatalysis.BETIsotherm.normalized_ordinate_conditions
- FormalChem.SurfaceAndCatalysis.BETIsotherm.coverage_second_derivative
- FormalChem.SurfaceAndCatalysis.BETIsotherm.coverage_inflection_iff
- FormalChem.SurfaceAndCatalysis.BETIsotherm.coverage_convexOn_iff
- FormalChem.SurfaceAndCatalysis.BETIsotherm.catalog_counterexample
- FormalChem.SurfaceAndCatalysis.BETIsotherm.betOrdinate_affine_saturation_counterexample
- FormalChem.SurfaceAndCatalysis.BETIsotherm.modelAssumptions_bridge
```

### `SA-M4-W16-BisubstrateKinetics-v2`

```yaml
record_id: SA-M4-W16-BisubstrateKinetics-v2
audit_kind: catalog_entry
entry_id: M4-W16-BisubstrateKinetics
module: FormalChem/Biochemistry/BisubstrateKinetics.lean
watched_files:
- FormalChem/Biochemistry/BisubstrateKinetics.lean
- lake-manifest.json
- lean-toolchain
audited_commit: de75f6e50398d0b103a240736233c4b238979d8b
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_with_caveats
  deepseek_v4_1_flash: verified_with_caveats
verdict: verified_with_caveats
caveats:
- Random bisubstrate model is treated only under rapid binding equilibrium; the ordered model uses irreversible turnover in
  initial-rate assays.
- The four-form collision comparison does not resolve encounter complexes; comparisons are restricted to the stated mass-action
  and rapid-equilibrium schemes.
provenance:
  independent_of_author: true
  generating_model_family: gpt
  review_commit: de75f6e50398d0b103a240736233c4b238979d8b
audited_declarations_count: 14
audited_declarations:
- FormalChem.Biochemistry.BisubstrateKinetics.ordered_steady_state
- FormalChem.Biochemistry.BisubstrateKinetics.random_rapid_equilibrium
- FormalChem.Biochemistry.BisubstrateKinetics.pingPong_steady_state
- FormalChem.Biochemistry.BisubstrateKinetics.reciprocal_rate
- FormalChem.Biochemistry.BisubstrateKinetics.sequential_intersection
- FormalChem.Biochemistry.BisubstrateKinetics.pingPong_parallel
- FormalChem.Biochemistry.BisubstrateKinetics.inhibition_conditions
- FormalChem.Biochemistry.BisubstrateKinetics.free_enzyme_product_counterexample
- FormalChem.Biochemistry.BisubstrateKinetics.ordered_product_inhibition
- FormalChem.Biochemistry.BisubstrateKinetics.ordered_random_indistinguishable
- FormalChem.Biochemistry.BisubstrateKinetics.denominator_degree_two_iff
- FormalChem.Biochemistry.BisubstrateKinetics.four_form_degree_counterexample
- FormalChem.Biochemistry.BisubstrateKinetics.elementary_haldane
- FormalChem.Biochemistry.BisubstrateKinetics.specificity_haldane
```

### `SA-M4-W16-PathwayThermodynamicFeasibility-v4`

```yaml
record_id: SA-M4-W16-PathwayThermodynamicFeasibility-v4
audit_kind: catalog_entry
entry_id: M4-W16-PathwayThermodynamicFeasibility
module: FormalChem/Biochemistry/PathwayThermodynamicFeasibility.lean
watched_files:
- Chemlib/Dynamics/DetailedBalance.lean
- Chemlib/Dynamics/Flow.lean
- Chemlib/Dynamics/LinearSystems.lean
- Chemlib/Foundations/Farkas.lean
- Chemlib/Foundations/MotzkinTransposition.lean
- Chemlib/Foundations/PerronFrobenius.lean
- Chemlib/Foundations/Premises.lean
- Chemlib/Kinetics/ArrheniusLaw.lean
- Chemlib/Kinetics/DetailedBalance.lean
- Chemlib/Kinetics/EquilibriumFromKinetics.lean
- Chemlib/Kinetics/FirstOrderRateLaws.lean
- Chemlib/Kinetics/MassAction.lean
- Chemlib/Kinetics/Network.lean
- Chemlib/Kinetics/ReversibleFirstOrder.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/StatisticalMechanics/Equipartition.lean
- Chemlib/Thermodynamics/ChemicalEquilibrium.lean
- Chemlib/Thermodynamics/ChemicalPotential.lean
- Chemlib/Thermodynamics/GibbsHelmholtz.lean
- Chemlib/Thermodynamics/MaxwellRelations.lean
- FormalChem/Biochemistry/PathwayThermodynamicFeasibility.lean
- lake-manifest.json
- lean-toolchain
audited_commit: e883850d8250613acd4739dcafac80f76fbf6a98
scope: Wave A boilerplate ModelAssumptions retirement full-module dual-blind re-audit (14 declarations)
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_faithful
  deepseek_v4_1_flash: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  independent_of_author: true
  review_commit: e883850d8250613acd4739dcafac80f76fbf6a98
audited_declarations_count: 14
audited_declarations:
- FormalChem.Biochemistry.PathwayThermodynamicFeasibility.gibbs_from_massAction
- FormalChem.Biochemistry.PathwayThermodynamicFeasibility.gibbs_eq_potential
- FormalChem.Biochemistry.PathwayThermodynamicFeasibility.netConversion_energy
- FormalChem.Biochemistry.PathwayThermodynamicFeasibility.potential_iff_cycleLaw
- FormalChem.Biochemistry.PathwayThermodynamicFeasibility.fluxFeasible_iff_cycleFree
- FormalChem.Biochemistry.PathwayThermodynamicFeasibility.linearPath_energy
- FormalChem.Biochemistry.PathwayThermodynamicFeasibility.dissipation_zero_criterion
- FormalChem.Biochemistry.PathwayThermodynamicFeasibility.reversible_dissipation
- FormalChem.Biochemistry.PathwayThermodynamicFeasibility.stalled_counterexample
- FormalChem.Biochemistry.PathwayThermodynamicFeasibility.zeroLoopEnergy_counterexample
- FormalChem.Biochemistry.PathwayThermodynamicFeasibility.concentrationWindow_iff
- FormalChem.Biochemistry.PathwayThermodynamicFeasibility.mdf_attained
- FormalChem.Biochemistry.PathwayThermodynamicFeasibility.concentrationMargin_iff_le_mdf
- FormalChem.Biochemistry.PathwayThermodynamicFeasibility.mdf_weighted_bound
```

### `SA-M4-W16-PinchAnalysis-v2`

```yaml
record_id: SA-M4-W16-PinchAnalysis-v2
audit_kind: catalog_entry
entry_id: M4-W16-PinchAnalysis
module: FormalChem/ChemicalEngineering/PinchAnalysis.lean
watched_files:
- Chemlib/ChemicalEngineering/HeatExchangerLMTD.lean
- FormalChem/ChemicalEngineering/PinchAnalysis.lean
- lake-manifest.json
- lean-toolchain
audited_commit: de75f6e50398d0b103a240736233c4b238979d8b
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_faithful
  deepseek_v4_1_flash: verified_with_caveats
verdict: verified_with_caveats
caveats:
- Cascade and utility targets assume unrestricted stream splitting/mixing and downhill heat routing without matching constraints;
  area bounds depend on the modeled Network inventories and installedTrainArea/trainArea family.
provenance:
  independent_of_author: true
  generating_model_family: gpt
  review_commit: de75f6e50398d0b103a240736233c4b238979d8b
audited_declarations_count: 14
audited_declarations:
- FormalChem.ChemicalEngineering.PinchAnalysis.shifted_match_dominance
- FormalChem.ChemicalEngineering.PinchAnalysis.interval_energy_balance
- FormalChem.ChemicalEngineering.PinchAnalysis.utility_targets_extrema
- FormalChem.ChemicalEngineering.PinchAnalysis.feasible_cascade_iff
- FormalChem.ChemicalEngineering.PinchAnalysis.pinch_iff_zero_residual
- FormalChem.ChemicalEngineering.PinchAnalysis.pinch_subcascades
- FormalChem.ChemicalEngineering.PinchAnalysis.pinch_utility_penalty
- FormalChem.ChemicalEngineering.PinchAnalysis.network_utility_lower_bounds
- FormalChem.ChemicalEngineering.PinchAnalysis.optimal_iff_pinch_rules
- FormalChem.ChemicalEngineering.PinchAnalysis.utilities_mono_approach
- FormalChem.ChemicalEngineering.PinchAnalysis.problem_table_feasible_iff
- FormalChem.ChemicalEngineering.PinchAnalysis.balanced_pair_targets
- FormalChem.ChemicalEngineering.PinchAnalysis.area_comparison_iff
- FormalChem.ChemicalEngineering.PinchAnalysis.network_area_counterexample
```

### `SA-M4-W16-FourierTransformInstrumentation-v2`

```yaml
record_id: SA-M4-W16-FourierTransformInstrumentation-v2
audit_kind: catalog_entry
entry_id: M4-W16-FourierTransformInstrumentation
module: FormalChem/AnalyticalChemistry/FourierTransformInstrumentation.lean
watched_files:
- FormalChem/AnalyticalChemistry/FourierTransformInstrumentation.lean
- lake-manifest.json
- lean-toolchain
audited_commit: e883850d8250613acd4739dcafac80f76fbf6a98
scope: Wave A boilerplate ModelAssumptions retirement full-module dual-blind re-audit (14 declarations)
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_faithful
  deepseek_v4_1_flash: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  independent_of_author: true
  review_commit: e883850d8250613acd4739dcafac80f76fbf6a98
audited_declarations_count: 14
audited_declarations:
- FormalChem.AnalyticalChemistry.FourierTransformInstrumentation.fellgett_detector_snr
- FormalChem.AnalyticalChemistry.FourierTransformInstrumentation.shot_noise_equal_flux
- FormalChem.AnalyticalChemistry.FourierTransformInstrumentation.boxLine_eq_sinc
- FormalChem.AnalyticalChemistry.FourierTransformInstrumentation.boxLine_first_null
- FormalChem.AnalyticalChemistry.FourierTransformInstrumentation.tentLine_eq_sinc_sq
- FormalChem.AnalyticalChemistry.FourierTransformInstrumentation.apodization_resolution_sidelobes
- FormalChem.AnalyticalChemistry.FourierTransformInstrumentation.window_dft_convolution
- FormalChem.AnalyticalChemistry.FourierTransformInstrumentation.exponential_line_half_width
- FormalChem.AnalyticalChemistry.FourierTransformInstrumentation.exponential_snr_counterexample
- FormalChem.AnalyticalChemistry.FourierTransformInstrumentation.nyquist_band_reconstruction
- FormalChem.AnalyticalChemistry.FourierTransformInstrumentation.sampled_cosine_alias_iff
- FormalChem.AnalyticalChemistry.FourierTransformInstrumentation.nyquist_endpoint_counterexample
- FormalChem.AnalyticalChemistry.FourierTransformInstrumentation.dft_bin_spacing
- FormalChem.AnalyticalChemistry.FourierTransformInstrumentation.zero_fill_preserves_response
```

### `SA-M4-W16-PrincipalComponentCalibration-v3`

```yaml
record_id: SA-M4-W16-PrincipalComponentCalibration-v3
audit_kind: catalog_entry
entry_id: M4-W16-PrincipalComponentCalibration
module: FormalChem/AnalyticalChemistry/PrincipalComponentCalibration.lean
watched_files:
- FormalChem/AnalyticalChemistry/PrincipalComponentCalibration.lean
- lake-manifest.json
- lean-toolchain
audited_commit: de75f6e50398d0b103a240736233c4b238979d8b
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_with_caveats
  deepseek_v4_1_flash: verified_with_caveats
verdict: verified_with_caveats
caveats:
- Sample covariance divides by m - 1 (used with m >= 2); PCR bias/variance and one-component tradeoff assume a fixed design
  and a finite discrete isotropic zero-mean noise law in coefficient-space MSE with k <= rank X.
provenance:
  independent_of_author: true
  generating_model_family: gpt
  review_commit: de75f6e50398d0b103a240736233c4b238979d8b
audited_declarations_count: 14
audited_declarations:
- FormalChem.AnalyticalChemistry.PrincipalComponentCalibration.loadings_orthonormal
- FormalChem.AnalyticalChemistry.PrincipalComponentCalibration.scores_inner
- FormalChem.AnalyticalChemistry.PrincipalComponentCalibration.first_component_maximises
- FormalChem.AnalyticalChemistry.PrincipalComponentCalibration.scatter_trace_eq_sum
- FormalChem.AnalyticalChemistry.PrincipalComponentCalibration.positive_components_iff_rank
- FormalChem.AnalyticalChemistry.PrincipalComponentCalibration.truncated_rank_le
- FormalChem.AnalyticalChemistry.PrincipalComponentCalibration.spectral_best_approximation
- FormalChem.AnalyticalChemistry.PrincipalComponentCalibration.truncated_frobenius_error
- FormalChem.AnalyticalChemistry.PrincipalComponentCalibration.frobenius_best_approximation
- FormalChem.AnalyticalChemistry.PrincipalComponentCalibration.pcr_coefficient_moments
- FormalChem.AnalyticalChemistry.PrincipalComponentCalibration.pcr_bias_variance
- FormalChem.AnalyticalChemistry.PrincipalComponentCalibration.pcr_one_component_tradeoff
- FormalChem.AnalyticalChemistry.PrincipalComponentCalibration.calibration_dimensions
- FormalChem.AnalyticalChemistry.PrincipalComponentCalibration.sample_variance_maximised
```

### `SA-M4-W16-RandlesSevcik-v1`

```yaml
record_id: SA-M4-W16-RandlesSevcik-v1
audit_kind: catalog_entry
entry_id: M4-W16-RandlesSevcik
module: FormalChem/Electrochemistry/RandlesSevcik.lean
watched_files:
- Chemlib/ChemicalEngineering/Transport.lean
- Chemlib/Electrochemistry/ElectrochemicalPotential.lean
- Chemlib/Electrochemistry/NernstEquation.lean
- Chemlib/Foundations/Premises.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/Thermodynamics/ChemicalEquilibrium.lean
- Chemlib/Thermodynamics/ChemicalPotential.lean
- Chemlib/Thermodynamics/GibbsHelmholtz.lean
- Chemlib/Thermodynamics/MaxwellRelations.lean
- Chemlib/Thermodynamics/OpenThermodynamics.lean
- FormalChem/Electrochemistry/RandlesSevcik.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 086c7b7d619e1ad06ccfa0586fdeb0467392b0fa
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  gemini_4_neon: verified_with_caveats
  gpt_6_2_astra: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 15
audited_declarations:
- FormalChem.Electrochemistry.RandlesSevcik.nernst_linear_ramp
- FormalChem.Electrochemistry.RandlesSevcik.nernst_coverage_bounds
- FormalChem.Electrochemistry.RandlesSevcik.planar_step_diffusion
- FormalChem.Electrochemistry.RandlesSevcik.planar_step_limits
- FormalChem.Electrochemistry.RandlesSevcik.abel_current_similarity
- FormalChem.Electrochemistry.RandlesSevcik.universal_peak_exists
- FormalChem.Electrochemistry.RandlesSevcik.truncated_scan_counterexample
- FormalChem.Electrochemistry.RandlesSevcik.window_attains_peak_iff
- FormalChem.Electrochemistry.RandlesSevcik.randles_sevcik_peak_current
- FormalChem.Electrochemistry.RandlesSevcik.peak_current_scan_rate_ratio
- FormalChem.Electrochemistry.RandlesSevcik.triangular_scan_extrema
- FormalChem.Electrochemistry.RandlesSevcik.peak_potentials_scan_rate_independent
- FormalChem.Electrochemistry.RandlesSevcik.adsorption_peak_current
- FormalChem.Electrochemistry.RandlesSevcik.scan_rate_discrimination
- FormalChem.Electrochemistry.RandlesSevcik.modelAssumptions_nonempty
```

### `SA-M4-W16-KramersDegeneracy-v2`

```yaml
record_id: SA-M4-W16-KramersDegeneracy-v2
audit_kind: catalog_entry
entry_id: M4-W16-KramersDegeneracy
module: FormalChem/QuantumChemistry/KramersDegeneracy.lean
watched_files:
- Chemlib/QuantumChemistry/SpinHalf.lean
- FormalChem/QuantumChemistry/KramersDegeneracy.lean
- lake-manifest.json
- lean-toolchain
audited_commit: de75f6e50398d0b103a240736233c4b238979d8b
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_faithful
  deepseek_v4_1_flash: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  independent_of_author: true
  generating_model_family: gpt
  review_commit: de75f6e50398d0b103a240736233c4b238979d8b
audited_declarations_count: 14
audited_declarations:
- FormalChem.QuantumChemistry.KramersDegeneracy.partner_orthogonal
- FormalChem.QuantumChemistry.KramersDegeneracy.partner_energy_iff
- FormalChem.QuantumChemistry.KramersDegeneracy.kramers_partner
- FormalChem.QuantumChemistry.KramersDegeneracy.eigenspace_finrank_even
- FormalChem.QuantumChemistry.KramersDegeneracy.kramers_degeneracy
- FormalChem.QuantumChemistry.KramersDegeneracy.perturbation_preserves_evenness
- FormalChem.QuantumChemistry.KramersDegeneracy.spinReversal_pauli
- FormalChem.QuantumChemistry.KramersDegeneracy.spinReversal_square
- FormalChem.QuantumChemistry.KramersDegeneracy.electron_tensor_square
- FormalChem.QuantumChemistry.KramersDegeneracy.odd_electron_square
- FormalChem.QuantumChemistry.KramersDegeneracy.even_electron_square
- FormalChem.QuantumChemistry.KramersDegeneracy.electron_tensor_antiunitary
- FormalChem.QuantumChemistry.KramersDegeneracy.two_electron_simple_energy
- FormalChem.QuantumChemistry.KramersDegeneracy.nonreal_simple_energy
```

### `SA-M4-W16-HSABHardness-v3`

```yaml
record_id: SA-M4-W16-HSABHardness-v3
audit_kind: catalog_entry
entry_id: M4-W16-HSABHardness
module: FormalChem/OrganicAndInorganic/HSABHardness.lean
watched_files:
- FormalChem/OrganicAndInorganic/HSABHardness.lean
- lake-manifest.json
- lean-toolchain
audited_commit: e883850d8250613acd4739dcafac80f76fbf6a98
scope: Wave A boilerplate ModelAssumptions retirement full-module dual-blind re-audit (18 declarations)
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_faithful
  kimi_k3_1_pro: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  independent_of_author: true
  review_commit: e883850d8250613acd4739dcafac80f76fbf6a98
audited_declarations_count: 18
audited_declarations:
- FormalChem.OrganicAndInorganic.HSABHardness.energy_derivatives
- FormalChem.OrganicAndInorganic.HSABHardness.mulliken_electronegativity
- FormalChem.OrganicAndInorganic.HSABHardness.pearson_hardness
- FormalChem.OrganicAndInorganic.HSABHardness.transfer_energy_expansion
- FormalChem.OrganicAndInorganic.HSABHardness.transfer_complete_square
- FormalChem.OrganicAndInorganic.HSABHardness.unique_optimal_transfer
- FormalChem.OrganicAndInorganic.HSABHardness.sanderson_equalization
- FormalChem.OrganicAndInorganic.HSABHardness.stabilization_energy
- FormalChem.OrganicAndInorganic.HSABHardness.electrophilicity
- FormalChem.OrganicAndInorganic.HSABHardness.maximum_hardness
- FormalChem.OrganicAndInorganic.HSABHardness.stabilization_order_at_fixed_gap
- FormalChem.OrganicAndInorganic.HSABHardness.hsab_exchange_favorable_iff
- FormalChem.OrganicAndInorganic.HSABHardness.hsab_matching_of_common_gap
- FormalChem.OrganicAndInorganic.HSABHardness.hsab_exchange_counterexample
- FormalChem.OrganicAndInorganic.HSABHardness.quadratic_taylor_remainder
- FormalChem.OrganicAndInorganic.HSABHardness.finiteDiff_electronegativity_tendsto
- FormalChem.OrganicAndInorganic.HSABHardness.finiteDiff_hardness_tendsto
- FormalChem.OrganicAndInorganic.HSABHardness.variational_interaction_secondOrder
```

### `SA-M4-W16-WadeMingosClusterRules-v2`

```yaml
record_id: SA-M4-W16-WadeMingosClusterRules-v2
audit_kind: catalog_entry
entry_id: M4-W16-WadeMingosClusterRules
module: FormalChem/OrganicAndInorganic/WadeMingosClusterRules.lean
watched_files:
- FormalChem/OrganicAndInorganic/WadeMingosClusterRules.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 895d2657a9fece609ddbc9538e61ad7b2027a695
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  gemini_4_neon: verified_faithful
  gpt_6_2_astra: verified_faithful
verdict: verified_faithful
audited_declarations_count: 15
audited_declarations:
- FormalChem.OrganicAndInorganic.WadeMingosClusterRules.modelAssumptions_nonempty
- FormalChem.OrganicAndInorganic.WadeMingosClusterRules.closo_rule
- FormalChem.OrganicAndInorganic.WadeMingosClusterRules.nido_rule
- FormalChem.OrganicAndInorganic.WadeMingosClusterRules.arachno_rule
- FormalChem.OrganicAndInorganic.WadeMingosClusterRules.hypho_rule
- FormalChem.OrganicAndInorganic.WadeMingosClusterRules.vacancy_class_iff
- FormalChem.OrganicAndInorganic.WadeMingosClusterRules.isoelectronic_class
- FormalChem.OrganicAndInorganic.WadeMingosClusterRules.borane_formulae
- FormalChem.OrganicAndInorganic.WadeMingosClusterRules.skeletal_half_valence_iff
- FormalChem.OrganicAndInorganic.WadeMingosClusterRules.hexaborate_counterexample
- FormalChem.OrganicAndInorganic.WadeMingosClusterRules.condensation_balance
- FormalChem.OrganicAndInorganic.WadeMingosClusterRules.vertex_condensation
- FormalChem.OrganicAndInorganic.WadeMingosClusterRules.edge_condensation
- FormalChem.OrganicAndInorganic.WadeMingosClusterRules.face_condensation
- FormalChem.OrganicAndInorganic.WadeMingosClusterRules.capping_principle
```

### `SA-M4-W16-IrvingWilliamsSeries-v4`

```yaml
record_id: SA-M4-W16-IrvingWilliamsSeries-v4
audit_kind: catalog_entry
entry_id: M4-W16-IrvingWilliamsSeries
module: FormalChem/OrganicAndInorganic/IrvingWilliamsSeries.lean
watched_files:
- FormalChem/OrganicAndInorganic/CoordinationChemistry.lean
- FormalChem/OrganicAndInorganic/IrvingWilliamsSeries.lean
- lake-manifest.json
- lean-toolchain
audited_commit: e69c38e1d45711e2d9b4be4c88878a2c06458935
scope: Wave C transitive dependency (CoordinationChemistry) full-module dual-blind re-audit (15 declarations)
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_with_caveats
  deepseek_v4_1_flash: verified_with_caveats
verdict: verified_with_caveats
caveats:
- Octahedral high-spin crystal-field stabilization weights combine with an inverse-radius ionic baseline, a constant ligand-minus-water
  splitting gain across d5-d10, and a net d9 Jahn-Teller stabilization input; covalency, vibronic coupling, and coordination-geometry
  changes are excluded.
- The Ni-Cu and Cu-Zn orderings require explicit positive margin hypotheses (nickelMargin, zincMargin), so the Zn drop has
  no universal positive lower bound when the margin fails.
provenance:
  independent_of_author: true
  review_commit: e69c38e1d45711e2d9b4be4c88878a2c06458935
audited_declarations_count: 15
audited_declarations:
- FormalChem.OrganicAndInorganic.IrvingWilliamsSeries.lfse_double_hump
- FormalChem.OrganicAndInorganic.IrvingWilliamsSeries.corrected_residual
- FormalChem.OrganicAndInorganic.IrvingWilliamsSeries.endpoint_residuals
- FormalChem.OrganicAndInorganic.IrvingWilliamsSeries.positive_manganese_deviation_impossible
- FormalChem.OrganicAndInorganic.IrvingWilliamsSeries.ionic_step_pos
- FormalChem.OrganicAndInorganic.IrvingWilliamsSeries.early_step_identity
- FormalChem.OrganicAndInorganic.IrvingWilliamsSeries.nickel_copper_iff
- FormalChem.OrganicAndInorganic.IrvingWilliamsSeries.copper_zinc_iff
- FormalChem.OrganicAndInorganic.IrvingWilliamsSeries.series_iff
- FormalChem.OrganicAndInorganic.IrvingWilliamsSeries.weak_field_boundary
- FormalChem.OrganicAndInorganic.IrvingWilliamsSeries.reversed_field_counterexample
- FormalChem.OrganicAndInorganic.IrvingWilliamsSeries.enhanced_field_counterexample
- FormalChem.OrganicAndInorganic.IrvingWilliamsSeries.series_of_assumptions
- FormalChem.OrganicAndInorganic.IrvingWilliamsSeries.modelAssumptions_satisfiable
- FormalChem.OrganicAndInorganic.IrvingWilliamsSeries.distortion_obstructs_affine_residual
```

### `SA-M4-W16-MaierSaupeNematic-v4`

```yaml
record_id: SA-M4-W16-MaierSaupeNematic-v4
audit_kind: catalog_entry
entry_id: M4-W16-MaierSaupeNematic
module: FormalChem/PolymerAndSoftMatter/MaierSaupeNematic.lean
watched_files:
- Chemlib/Meta/SimpSets.lean
- Chemlib/StatisticalMechanics/BoltzmannGibbs.lean
- FormalChem/PolymerAndSoftMatter/MaierSaupeNematic.lean
- lake-manifest.json
- lean-toolchain
audited_commit: e883850d8250613acd4739dcafac80f76fbf6a98
scope: Wave A boilerplate ModelAssumptions retirement full-module dual-blind re-audit (14 declarations)
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_with_caveats
  kimi_k3_1_pro: verified_with_caveats
verdict: verified_with_caveats
caveats:
- Stationary, spinodal, Landau, coexistence, and order-parameter jump theorems are stated in the reduced dimensionless potential
  (t = kB*T/U, x = U*S/(kB*T)); physical dimensional use requires positive coupling U and positive thermal energy.
provenance:
  independent_of_author: true
  review_commit: e883850d8250613acd4739dcafac80f76fbf6a98
audited_declarations_count: 14
audited_declarations:
- FormalChem.PolymerAndSoftMatter.MaierSaupeNematic.finite_grid_weights
- FormalChem.PolymerAndSoftMatter.MaierSaupeNematic.exponential_self_consistency
- FormalChem.PolymerAndSoftMatter.MaierSaupeNematic.isotropic_stationary
- FormalChem.PolymerAndSoftMatter.MaierSaupeNematic.isotropic_moments
- FormalChem.PolymerAndSoftMatter.MaierSaupeNematic.spinodal_sign
- FormalChem.PolymerAndSoftMatter.MaierSaupeNematic.landau_expansion
- FormalChem.PolymerAndSoftMatter.MaierSaupeNematic.orientational_order
- FormalChem.PolymerAndSoftMatter.MaierSaupeNematic.prolate_preferred
- FormalChem.PolymerAndSoftMatter.MaierSaupeNematic.transition_spec
- FormalChem.PolymerAndSoftMatter.MaierSaupeNematic.coexistence
- FormalChem.PolymerAndSoftMatter.MaierSaupeNematic.above_transition
- FormalChem.PolymerAndSoftMatter.MaierSaupeNematic.below_transition
- FormalChem.PolymerAndSoftMatter.MaierSaupeNematic.equilibrium_jump
- FormalChem.PolymerAndSoftMatter.MaierSaupeNematic.zero_coupling_flat
```

### `SA-M4-W17-HartreeFockSCF-v1`

```yaml
record_id: SA-M4-W17-HartreeFockSCF-v1
audit_kind: catalog_entry
entry_id: M4-W17-HartreeFockSCF
module: FormalChem/ComputationalChemistry/HartreeFockSCF.lean
watched_files:
- Chemlib/QuantumChemistry/VariationalPrinciple.lean
- FormalChem/ComputationalChemistry/HartreeFockSCF.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 086c7b7d619e1ad06ccfa0586fdeb0467392b0fa
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  gemini_4_neon: verified_faithful
  gpt_6_2_astra: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 15
audited_declarations:
- FormalChem.ComputationalChemistry.HartreeFockSCF.energy_hasDerivAt
- FormalChem.ComputationalChemistry.HartreeFockSCF.roothaanHall_iff_stationary
- FormalChem.ComputationalChemistry.HartreeFockSCF.canonical_roothaanHall
- FormalChem.ComputationalChemistry.HartreeFockSCF.lowdin_orthogonalizes
- FormalChem.ComputationalChemistry.HartreeFockSCF.lowdin_reduction
- FormalChem.ComputationalChemistry.HartreeFockSCF.brillouin_fock_block
- FormalChem.ComputationalChemistry.HartreeFockSCF.spin_energy_increment
- FormalChem.ComputationalChemistry.HartreeFockSCF.koopmans_frozen_removal
- FormalChem.ComputationalChemistry.HartreeFockSCF.brillouin_single_excitation
- FormalChem.ComputationalChemistry.HartreeFockSCF.determinant_variational_bound
- FormalChem.ComputationalChemistry.HartreeFockSCF.energy_second_variation
- FormalChem.ComputationalChemistry.HartreeFockSCF.stability_iff_hessian_spectrum
- FormalChem.ComputationalChemistry.HartreeFockSCF.model_exists
- FormalChem.ComputationalChemistry.HartreeFockSCF.fock_ne_multiplier_example
- FormalChem.ComputationalChemistry.HartreeFockSCF.zero_curvature_descent
```

### `SA-M4-W17-ConfigurationInteraction-v2`

```yaml
record_id: SA-M4-W17-ConfigurationInteraction-v2
audit_kind: catalog_entry
entry_id: M4-W17-ConfigurationInteraction
module: FormalChem/ComputationalChemistry/ConfigurationInteraction.lean
watched_files:
- Chemlib/QuantumChemistry/VariationalPrinciple.lean
- FormalChem/ComputationalChemistry/ConfigurationInteraction.lean
- lake-manifest.json
- lean-toolchain
audited_commit: de75f6e50398d0b103a240736233c4b238979d8b
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_faithful
  deepseek_v4_1_flash: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  independent_of_author: true
  generating_model_family: gpt
  review_commit: de75f6e50398d0b103a240736233c4b238979d8b
audited_declarations_count: 14
audited_declarations:
- FormalChem.ComputationalChemistry.ConfigurationInteraction.ground_isLeast_spectrum
- FormalChem.ComputationalChemistry.ConfigurationInteraction.ci_variational_upper_bound
- FormalChem.ComputationalChemistry.ConfigurationInteraction.fullCI_ground_attained
- FormalChem.ComputationalChemistry.ConfigurationInteraction.fullCI_rayleigh_minimum
- FormalChem.ComputationalChemistry.ConfigurationInteraction.compression_expectation
- FormalChem.ComputationalChemistry.ConfigurationInteraction.nested_ci_ground_mono
- FormalChem.ComputationalChemistry.ConfigurationInteraction.hum_interlacing
- FormalChem.ComputationalChemistry.ConfigurationInteraction.separated_spectrum
- FormalChem.ComputationalChemistry.ConfigurationInteraction.fullCI_size_consistent
- FormalChem.ComputationalChemistry.ConfigurationInteraction.cisd_basis_iff
- FormalChem.ComputationalChemistry.ConfigurationInteraction.fragment_ground
- FormalChem.ComputationalChemistry.ConfigurationInteraction.cisd_ground
- FormalChem.ComputationalChemistry.ConfigurationInteraction.cisd_not_size_consistent
- FormalChem.ComputationalChemistry.ConfigurationInteraction.cisd_zero_coupling_additive
```

### `SA-M4-W17-MollerPlessetPerturbation-v2`

```yaml
record_id: SA-M4-W17-MollerPlessetPerturbation-v2
audit_kind: catalog_entry
entry_id: M4-W17-MollerPlessetPerturbation
module: FormalChem/ComputationalChemistry/MollerPlessetPerturbation.lean
watched_files:
- Chemlib/QuantumChemistry/VariationalPrinciple.lean
- FormalChem/ComputationalChemistry/MollerPlessetPerturbation.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 895d2657a9fece609ddbc9538e61ad7b2027a695
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  gemini_4_neon: verified_with_caveats
  gpt_6_2_astra: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 15
audited_declarations:
- FormalChem.ComputationalChemistry.MollerPlessetPerturbation.firstOrder_hartreeFock
- FormalChem.ComputationalChemistry.MollerPlessetPerturbation.firstOrder_amplitude_iff
- FormalChem.ComputationalChemistry.MollerPlessetPerturbation.secondOrder_energy_formula
- FormalChem.ComputationalChemistry.MollerPlessetPerturbation.rayleighSchrodinger_secondOrder
- FormalChem.ComputationalChemistry.MollerPlessetPerturbation.mp2_orbital_pair_sum
- FormalChem.ComputationalChemistry.MollerPlessetPerturbation.mp2_term_nonpos
- FormalChem.ComputationalChemistry.MollerPlessetPerturbation.mp2_energy_nonpos
- FormalChem.ComputationalChemistry.MollerPlessetPerturbation.mp2_energy_neg_iff
- FormalChem.ComputationalChemistry.MollerPlessetPerturbation.mp2_size_additive
- FormalChem.ComputationalChemistry.MollerPlessetPerturbation.gap_and_coupling_counterexamples
- FormalChem.ComputationalChemistry.MollerPlessetPerturbation.dispersionC6_pos_iff
- FormalChem.ComputationalChemistry.MollerPlessetPerturbation.dispersion_dipole_energy
- FormalChem.ComputationalChemistry.MollerPlessetPerturbation.dispersion_asymptotic
- FormalChem.ComputationalChemistry.MollerPlessetPerturbation.model_exists
- FormalChem.ComputationalChemistry.MollerPlessetPerturbation.mp2_nonvariational
```

### `SA-M4-W17-CoupledClusterExponential-v2`

```yaml
record_id: SA-M4-W17-CoupledClusterExponential-v2
audit_kind: catalog_entry
entry_id: M4-W17-CoupledClusterExponential
module: FormalChem/ComputationalChemistry/CoupledClusterExponential.lean
watched_files:
- Chemlib/QuantumChemistry/VariationalPrinciple.lean
- FormalChem/ComputationalChemistry/CoupledClusterExponential.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 895d2657a9fece609ddbc9538e61ad7b2027a695
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  gemini_4_neon: verified_faithful
  gpt_6_2_astra: verified_faithful
verdict: verified_faithful
audited_declarations_count: 15
audited_declarations:
- FormalChem.ComputationalChemistry.CoupledClusterExponential.cluster_nilpotent
- FormalChem.ComputationalChemistry.CoupledClusterExponential.exponential_terminates
- FormalChem.ComputationalChemistry.CoupledClusterExponential.reference_energy
- FormalChem.ComputationalChemistry.CoupledClusterExponential.doubles_energy_polynomial
- FormalChem.ComputationalChemistry.CoupledClusterExponential.fragment_exponential
- FormalChem.ComputationalChemistry.CoupledClusterExponential.fragment_wavefunction
- FormalChem.ComputationalChemistry.CoupledClusterExponential.fragment_similarity
- FormalChem.ComputationalChemistry.CoupledClusterExponential.fragment_energy_additive
- FormalChem.ComputationalChemistry.CoupledClusterExponential.fragment_projected_equations
- FormalChem.ComputationalChemistry.CoupledClusterExponential.bch_tail_zero
- FormalChem.ComputationalChemistry.CoupledClusterExponential.bch_exact
- FormalChem.ComputationalChemistry.CoupledClusterExponential.bch_fourth_order
- FormalChem.ComputationalChemistry.CoupledClusterExponential.projected_singles_below_spectrum
- FormalChem.ComputationalChemistry.CoupledClusterExponential.similarity_nonhermitian
- FormalChem.ComputationalChemistry.CoupledClusterExponential.model_exists
```

### `SA-M4-W17-KohnShamDensityFunctional-v3`

```yaml
record_id: SA-M4-W17-KohnShamDensityFunctional-v3
audit_kind: catalog_entry
entry_id: M4-W17-KohnShamDensityFunctional
module: FormalChem/ComputationalChemistry/KohnShamDensityFunctional.lean
watched_files:
- Chemlib/QuantumChemistry/VariationalPrinciple.lean
- FormalChem/ComputationalChemistry/KohnShamDensityFunctional.lean
- lake-manifest.json
- lean-toolchain
audited_commit: de75f6e50398d0b103a240736233c4b238979d8b
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_with_caveats
  deepseek_v4_1_flash: verified_with_caveats
verdict: verified_with_caveats
caveats:
- Finite-lattice model; FrontierBranch takes an externally supplied active orbital, orthogonal core projector, and Hamiltonian/XC
  data on each fractional-occupation branch without enforcing global occupied/virtual ordering or shared data across branches.
- fundamental_gap assumes a supplied limiting LUMO eigenpair and a spatially uniform limiting KS matrix jump; Janak's theorem
  requires differentiability and envelope-touching hypotheses.
provenance:
  independent_of_author: true
  generating_model_family: gpt
  review_commit: de75f6e50398d0b103a240736233c4b238979d8b
audited_declarations_count: 14
audited_declarations:
- FormalChem.ComputationalChemistry.KohnShamDensityFunctional.levy_ground
- FormalChem.ComputationalChemistry.KohnShamDensityFunctional.ks_search_decomposition
- FormalChem.ComputationalChemistry.KohnShamDensityFunctional.ks_ground_density
- FormalChem.ComputationalChemistry.KohnShamDensityFunctional.hartree_derivative
- FormalChem.ComputationalChemistry.KohnShamDensityFunctional.effective_potential
- FormalChem.ComputationalChemistry.KohnShamDensityFunctional.orbital_stationarity
- FormalChem.ComputationalChemistry.KohnShamDensityFunctional.kohn_sham_equations
- FormalChem.ComputationalChemistry.KohnShamDensityFunctional.occupation_variation
- FormalChem.ComputationalChemistry.KohnShamDensityFunctional.janak
- FormalChem.ComputationalChemistry.KohnShamDensityFunctional.fractional_convex_bounds
- FormalChem.ComputationalChemistry.KohnShamDensityFunctional.ensemble_segment
- FormalChem.ComputationalChemistry.KohnShamDensityFunctional.homo_ionization
- FormalChem.ComputationalChemistry.KohnShamDensityFunctional.potential_jump
- FormalChem.ComputationalChemistry.KohnShamDensityFunctional.fundamental_gap
```

### `SA-M4-W17-AlchemicalFreeEnergy-v1`

```yaml
record_id: SA-M4-W17-AlchemicalFreeEnergy-v1
audit_kind: catalog_entry
entry_id: M4-W17-AlchemicalFreeEnergy
module: FormalChem/ComputationalChemistry/AlchemicalFreeEnergy.lean
watched_files:
- Chemlib/Foundations/JensenConvexity.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/StatisticalMechanics/BoltzmannGibbs.lean
- FormalChem/ComputationalChemistry/AlchemicalFreeEnergy.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 086c7b7d619e1ad06ccfa0586fdeb0467392b0fa
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  gemini_4_neon: verified_faithful
  gpt_6_2_astra: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 15
audited_declarations:
- FormalChem.ComputationalChemistry.AlchemicalFreeEnergy.exp_neg_deltaF
- FormalChem.ComputationalChemistry.AlchemicalFreeEnergy.perturbation_reweighting
- FormalChem.ComputationalChemistry.AlchemicalFreeEnergy.zwanzig
- FormalChem.ComputationalChemistry.AlchemicalFreeEnergy.partition_hasDerivAt
- FormalChem.ComputationalChemistry.AlchemicalFreeEnergy.freeEnergy_hasDerivAt
- FormalChem.ComputationalChemistry.AlchemicalFreeEnergy.thermodynamic_integration
- FormalChem.ComputationalChemistry.AlchemicalFreeEnergy.pathWeight_nonneg
- FormalChem.ComputationalChemistry.AlchemicalFreeEnergy.pathWeight_sum_one
- FormalChem.ComputationalChemistry.AlchemicalFreeEnergy.weighted_endpoint
- FormalChem.ComputationalChemistry.AlchemicalFreeEnergy.jarzynski
- FormalChem.ComputationalChemistry.AlchemicalFreeEnergy.second_law
- FormalChem.ComputationalChemistry.AlchemicalFreeEnergy.bennett_acceptance_logistic
- FormalChem.ComputationalChemistry.AlchemicalFreeEnergy.bennett_unbiased
- FormalChem.ComputationalChemistry.AlchemicalFreeEnergy.bennett_minimum_variance
- FormalChem.ComputationalChemistry.AlchemicalFreeEnergy.model_exists
```

### `SA-M4-W17-UmbrellaSamplingWHAM-v1`

```yaml
record_id: SA-M4-W17-UmbrellaSamplingWHAM-v1
audit_kind: catalog_entry
entry_id: M4-W17-UmbrellaSamplingWHAM
module: FormalChem/ComputationalChemistry/UmbrellaSamplingWHAM.lean
watched_files:
- Chemlib/Meta/SimpSets.lean
- Chemlib/StatisticalMechanics/BoltzmannGibbs.lean
- FormalChem/ComputationalChemistry/UmbrellaSamplingWHAM.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 086c7b7d619e1ad06ccfa0586fdeb0467392b0fa
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  gemini_4_neon: verified_faithful
  gpt_6_2_astra: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 15
audited_declarations:
- FormalChem.ComputationalChemistry.UmbrellaSamplingWHAM.windowPartition_pos
- FormalChem.ComputationalChemistry.UmbrellaSamplingWHAM.windowLaw_sum_one
- FormalChem.ComputationalChemistry.UmbrellaSamplingWHAM.singleWindow_reweight
- FormalChem.ComputationalChemistry.UmbrellaSamplingWHAM.singleWindow_pmf
- FormalChem.ComputationalChemistry.UmbrellaSamplingWHAM.objective_convex
- FormalChem.ComputationalChemistry.UmbrellaSamplingWHAM.objective_directional_derivative
- FormalChem.ComputationalChemistry.UmbrellaSamplingWHAM.stationary_iff_balanced
- FormalChem.ComputationalChemistry.UmbrellaSamplingWHAM.balanced_iff_wham
- FormalChem.ComputationalChemistry.UmbrellaSamplingWHAM.wham_iff_mbar
- FormalChem.ComputationalChemistry.UmbrellaSamplingWHAM.objective_gauge
- FormalChem.ComputationalChemistry.UmbrellaSamplingWHAM.wham_gauge
- FormalChem.ComputationalChemistry.UmbrellaSamplingWHAM.solutions_agree_on_support
- FormalChem.ComputationalChemistry.UmbrellaSamplingWHAM.connected_unique_mod_gauge
- FormalChem.ComputationalChemistry.UmbrellaSamplingWHAM.disconnected_nonidentifiable
- FormalChem.ComputationalChemistry.UmbrellaSamplingWHAM.model_exists
```

### `SA-M4-W17-PeriodicBoundaryEwald-v2`

```yaml
record_id: SA-M4-W17-PeriodicBoundaryEwald-v2
audit_kind: catalog_entry
entry_id: M4-W17-PeriodicBoundaryEwald
module: FormalChem/ComputationalChemistry/PeriodicBoundaryEwald.lean
watched_files:
- FormalChem/ComputationalChemistry/PeriodicBoundaryEwald.lean
- lake-manifest.json
- lean-toolchain
audited_commit: de75f6e50398d0b103a240736233c4b238979d8b
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_with_caveats
  deepseek_v4_1_flash: verified_with_caveats
verdict: verified_with_caveats
caveats:
- Unit cubic cell with point charges and conducting (tin-foil) reciprocal boundary condition omitting the k = 0 mode; total-energy
  alpha invariance requires charge neutrality.
- Minimum-image cutoff uniqueness holds sharply only for R < 1/2 and fails at R = 1/2; coincident pairs carry the regularized
  Ewald self-term convention.
provenance:
  independent_of_author: true
  generating_model_family: gpt
  review_commit: de75f6e50398d0b103a240736233c4b238979d8b
audited_declarations_count: 14
audited_declarations:
- FormalChem.ComputationalChemistry.PeriodicBoundaryEwald.mic_nearest
- FormalChem.ComputationalChemistry.PeriodicBoundaryEwald.mic_triangle
- FormalChem.ComputationalChemistry.PeriodicBoundaryEwald.mic_periodic
- FormalChem.ComputationalChemistry.PeriodicBoundaryEwald.cutoff_unique_iff
- FormalChem.ComputationalChemistry.PeriodicBoundaryEwald.lattice_gaussian_summable
- FormalChem.ComputationalChemistry.PeriodicBoundaryEwald.gaussian_poisson
- FormalChem.ComputationalChemistry.PeriodicBoundaryEwald.coulomb_split
- FormalChem.ComputationalChemistry.PeriodicBoundaryEwald.real_space_abs_summable
- FormalChem.ComputationalChemistry.PeriodicBoundaryEwald.reciprocal_space_abs_summable
- FormalChem.ComputationalChemistry.PeriodicBoundaryEwald.zero_mode_weight
- FormalChem.ComputationalChemistry.PeriodicBoundaryEwald.nonneutral_zero_mode_diverges
- FormalChem.ComputationalChemistry.PeriodicBoundaryEwald.neutrality_iff_finite_zero_mode
- FormalChem.ComputationalChemistry.PeriodicBoundaryEwald.reciprocal_zero_excluded
- FormalChem.ComputationalChemistry.PeriodicBoundaryEwald.total_energy_alpha_invariant
```

### `SA-M4-W17-ThermostatsAndBarostats-v1`

```yaml
record_id: SA-M4-W17-ThermostatsAndBarostats-v1
audit_kind: catalog_entry
entry_id: M4-W17-ThermostatsAndBarostats
module: FormalChem/ComputationalChemistry/ThermostatsAndBarostats.lean
watched_files:
- Chemlib/Meta/SimpSets.lean
- Chemlib/StatisticalMechanics/BoltzmannGibbs.lean
- FormalChem/ComputationalChemistry/ThermostatsAndBarostats.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 086c7b7d619e1ad06ccfa0586fdeb0467392b0fa
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  gemini_4_neon: verified_with_caveats
  gpt_6_2_astra: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 15
audited_declarations:
- FormalChem.ComputationalChemistry.ThermostatsAndBarostats.extendedEnergy_conserved
- FormalChem.ComputationalChemistry.ThermostatsAndBarostats.phaseDivergence_eq
- FormalChem.ComputationalChemistry.ThermostatsAndBarostats.weightedLiouville_stationary
- FormalChem.ComputationalChemistry.ThermostatsAndBarostats.physical_marginal
- FormalChem.ComputationalChemistry.ThermostatsAndBarostats.ergodic_physical_sampling
- FormalChem.ComputationalChemistry.ThermostatsAndBarostats.andersen_maxwell_stationary
- FormalChem.ComputationalChemistry.ThermostatsAndBarostats.langevin_gibbs_stationary
- FormalChem.ComputationalChemistry.ThermostatsAndBarostats.npt_mixedMoments
- FormalChem.ComputationalChemistry.ThermostatsAndBarostats.npt_volume_response
- FormalChem.ComputationalChemistry.ThermostatsAndBarostats.npt_volume_kinetic_covariance
- FormalChem.ComputationalChemistry.ThermostatsAndBarostats.npt_mean_kinetic_pressure
- FormalChem.ComputationalChemistry.ThermostatsAndBarostats.canonical_kinetic_variance
- FormalChem.ComputationalChemistry.ThermostatsAndBarostats.berendsen_kinetic_moments
- FormalChem.ComputationalChemistry.ThermostatsAndBarostats.berendsen_variance_counterexample
- FormalChem.ComputationalChemistry.ThermostatsAndBarostats.model_exists
```

### `SA-M4-W17-VariationalQuantumMonteCarlo-v3`

```yaml
record_id: SA-M4-W17-VariationalQuantumMonteCarlo-v3
audit_kind: catalog_entry
entry_id: M4-W17-VariationalQuantumMonteCarlo
module: FormalChem/ComputationalChemistry/VariationalQuantumMonteCarlo.lean
watched_files:
- Chemlib/QuantumChemistry/VariationalPrinciple.lean
- FormalChem/ComputationalChemistry/VariationalQuantumMonteCarlo.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 04cd1e9cfa2b45fab1e636beb00178ad0a52ea58
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_with_caveats
  deepseek_v4_1_flash: verified_with_caveats
verdict: verified_with_caveats
caveats:
- Finite-dimensional real symmetric configuration Hamiltonian; fixedNodeEnergy is the ideal Dirichlet variational energy on
  the node-complement subspace, excluding DMC time-step and population-control biases.
- localEnergy and rayleigh use Lean's totalized division (x / 0 = 0), so physical unbiasedness requires a nonzero state, and
  zeroVariance_iff_eigenstate/variance_eq_residual require the nodeCompatibility hypothesis.
provenance:
  independent_of_author: true
  generating_model_family: gpt
  review_commit: 04cd1e9cfa2b45fab1e636beb00178ad0a52ea58
audited_declarations_count: 14
audited_declarations:
- FormalChem.ComputationalChemistry.VariationalQuantumMonteCarlo.bornWeight_normalized
- FormalChem.ComputationalChemistry.VariationalQuantumMonteCarlo.localEnergy_unbiased
- FormalChem.ComputationalChemistry.VariationalQuantumMonteCarlo.sampleMean_unbiased
- FormalChem.ComputationalChemistry.VariationalQuantumMonteCarlo.variance_eq_residual
- FormalChem.ComputationalChemistry.VariationalQuantumMonteCarlo.zeroVariance_iff_eigenstate
- FormalChem.ComputationalChemistry.VariationalQuantumMonteCarlo.variance_tendsto_zero
- FormalChem.ComputationalChemistry.VariationalQuantumMonteCarlo.projectedWeight_ratio
- FormalChem.ComputationalChemistry.VariationalQuantumMonteCarlo.imaginaryTime_tendsto_ground
- FormalChem.ComputationalChemistry.VariationalQuantumMonteCarlo.groundProjection_eigenstate
- FormalChem.ComputationalChemistry.VariationalQuantumMonteCarlo.fixedNode_minimum_attained
- FormalChem.ComputationalChemistry.VariationalQuantumMonteCarlo.fixedNodeEnergy_eq_dirichletGround
- FormalChem.ComputationalChemistry.VariationalQuantumMonteCarlo.fixedNode_upper_bound
- FormalChem.ComputationalChemistry.VariationalQuantumMonteCarlo.fixedNode_eq_iff
- FormalChem.ComputationalChemistry.VariationalQuantumMonteCarlo.fixedNode_strict
```

### `SA-M4-W17-TensorNetworkDMRG-v2`

```yaml
record_id: SA-M4-W17-TensorNetworkDMRG-v2
audit_kind: catalog_entry
entry_id: M4-W17-TensorNetworkDMRG
module: FormalChem/ComputationalChemistry/TensorNetworkDMRG.lean
watched_files:
- FormalChem/ComputationalChemistry/TensorNetworkDMRG.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 895d2657a9fece609ddbc9538e61ad7b2027a695
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  gemini_4_neon: verified_with_caveats
  gpt_6_2_astra: verified_faithful
verdict: verified_with_caveats
audited_declarations_count: 15
audited_declarations:
- FormalChem.ComputationalChemistry.TensorNetworkDMRG.schmidtRank_le_bond
- FormalChem.ComputationalChemistry.TensorNetworkDMRG.exact_bond_factorization
- FormalChem.ComputationalChemistry.TensorNetworkDMRG.canonical_forms_equivalent
- FormalChem.ComputationalChemistry.TensorNetworkDMRG.gauge_invariance
- FormalChem.ComputationalChemistry.TensorNetworkDMRG.entropy_le_log_bond
- FormalChem.ComputationalChemistry.TensorNetworkDMRG.truncation_error_eq_discardedWeight
- FormalChem.ComputationalChemistry.TensorNetworkDMRG.truncation_rank_le
- FormalChem.ComputationalChemistry.TensorNetworkDMRG.eckartYoung
- FormalChem.ComputationalChemistry.TensorNetworkDMRG.exact_recovery_at_schmidtRank
- FormalChem.ComputationalChemistry.TensorNetworkDMRG.chain_cut_rank_le
- FormalChem.ComputationalChemistry.TensorNetworkDMRG.entropy_controls_discardedWeight
- FormalChem.ComputationalChemistry.TensorNetworkDMRG.twoSite_minimizer_exists
- FormalChem.ComputationalChemistry.TensorNetworkDMRG.sweep_rayleigh_antitone
- FormalChem.ComputationalChemistry.TensorNetworkDMRG.ground_state_representable
- FormalChem.ComputationalChemistry.TensorNetworkDMRG.model_exists
```

### `SA-M4-W17-WulffConstruction-v3`

```yaml
record_id: SA-M4-W17-WulffConstruction-v3
audit_kind: catalog_entry
entry_id: M4-W17-WulffConstruction
module: FormalChem/MaterialsAndSolidState/WulffConstruction.lean
watched_files:
- Chemlib/Thermodynamics/GibbsDuhem.lean
- Chemlib/Thermodynamics/OpenThermodynamics.lean
- FormalChem/MaterialsAndSolidState/WulffConstruction.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 14f1c6b90795e066556b10f9e1c593685c7464dc
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  gemini_4_neon: verified_faithful
  gpt_6_2_astra: verified_faithful
verdict: verified_faithful
audited_declarations_count: 15
audited_declarations:
- FormalChem.MaterialsAndSolidState.WulffConstruction.wulff_eq_iInter
- FormalChem.MaterialsAndSolidState.WulffConstruction.wulff_convex
- FormalChem.MaterialsAndSolidState.WulffConstruction.wulff_ball_bounds
- FormalChem.MaterialsAndSolidState.WulffConstruction.wulff_isCompact
- FormalChem.MaterialsAndSolidState.WulffConstruction.support_le_energy
- FormalChem.MaterialsAndSolidState.WulffConstruction.wulff_support_envelope
- FormalChem.MaterialsAndSolidState.WulffConstruction.contact_iff_support_eq
- FormalChem.MaterialsAndSolidState.WulffConstruction.inactive_orientation_absent
- FormalChem.MaterialsAndSolidState.WulffConstruction.wulff_scale
- FormalChem.MaterialsAndSolidState.WulffConstruction.facet_distance_ratio
- FormalChem.MaterialsAndSolidState.WulffConstruction.isotropic_wulff
- FormalChem.MaterialsAndSolidState.WulffConstruction.wulff_surfaceEnergy
- FormalChem.MaterialsAndSolidState.WulffConstruction.fixedVolume_surfaceEnergy_min
- FormalChem.MaterialsAndSolidState.WulffConstruction.orthorhombic_fixedVolume_min
- FormalChem.MaterialsAndSolidState.WulffConstruction.model_exists
```

### `SA-M4-W17-SommerfeldGas-v1`

```yaml
record_id: SA-M4-W17-SommerfeldGas-v1
audit_kind: catalog_entry
entry_id: M4-W17-SommerfeldGas
module: FormalChem/MaterialsAndSolidState/SommerfeldGas.lean
watched_files:
- Chemlib/Foundations/Premises.lean
- Chemlib/StatisticalMechanics/IdealGasAndEnsembles.lean
- FormalChem/MaterialsAndSolidState/SommerfeldGas.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 086c7b7d619e1ad06ccfa0586fdeb0467392b0fa
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  gemini_4_neon: verified_faithful
  gpt_6_2_astra: verified_faithful
verdict: verified_faithful
audited_declarations_count: 15
audited_declarations:
- FormalChem.MaterialsAndSolidState.SommerfeldGas.densityOfStates_from_modes
- FormalChem.MaterialsAndSolidState.SommerfeldGas.occupation_zeroTemperature
- FormalChem.MaterialsAndSolidState.SommerfeldGas.particleCount_integral
- FormalChem.MaterialsAndSolidState.SommerfeldGas.fermiEnergy_from_density
- FormalChem.MaterialsAndSolidState.SommerfeldGas.energy_integral
- FormalChem.MaterialsAndSolidState.SommerfeldGas.meanEnergy_zero
- FormalChem.MaterialsAndSolidState.SommerfeldGas.degeneracyPressure
- FormalChem.MaterialsAndSolidState.SommerfeldGas.fermiDirac_tailMoment
- FormalChem.MaterialsAndSolidState.SommerfeldGas.fermiDirac_moments
- FormalChem.MaterialsAndSolidState.SommerfeldGas.sommerfeldExpansion
- FormalChem.MaterialsAndSolidState.SommerfeldGas.fixedNumber
- FormalChem.MaterialsAndSolidState.SommerfeldGas.chemicalPotential_lowTemperature
- FormalChem.MaterialsAndSolidState.SommerfeldGas.heatCapacity_linear
- FormalChem.MaterialsAndSolidState.SommerfeldGas.heatCapacity_density
- FormalChem.MaterialsAndSolidState.SommerfeldGas.model_exists
```

### `SA-M4-W17-BlochTheorem-v3`

```yaml
record_id: SA-M4-W17-BlochTheorem-v3
audit_kind: catalog_entry
entry_id: M4-W17-BlochTheorem
module: FormalChem/MaterialsAndSolidState/BlochTheorem.lean
watched_files:
- Chemlib/QuantumChemistry/VariationalPrinciple.lean
- FormalChem/MaterialsAndSolidState/BandTheory.lean
- FormalChem/MaterialsAndSolidState/BlochTheorem.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 03d4faae880f00be659f5ba517e4b69e5282e560
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_with_caveats
  gemini_4_neon: verified_with_caveats
verdict: verified_with_caveats
caveats:
- Finite chain of N cells with Born-von Karman boundary conditions; momenta live in ZMod N and the reciprocal period is 2pi
  in cell units.
- The reduction applies to any linear Hamiltonian commuting with cell translations, including vector-valued intracell amplitudes;
  the scalar cosine band is realised only for one orbital per cell with real nearest-neighbour hopping.
provenance:
  independent_of_author: true
  review_commit: 03d4faae880f00be659f5ba517e4b69e5282e560
audited_declarations_count: 16
audited_declarations:
- FormalChem.MaterialsAndSolidState.BlochTheorem.translation_group
- FormalChem.MaterialsAndSolidState.BlochTheorem.translation_unitary
- FormalChem.MaterialsAndSolidState.BlochTheorem.phase_character
- FormalChem.MaterialsAndSolidState.BlochTheorem.quantized_phase
- FormalChem.MaterialsAndSolidState.BlochTheorem.bloch_decomposition
- FormalChem.MaterialsAndSolidState.BlochTheorem.periodic_hamiltonian_commutes
- FormalChem.MaterialsAndSolidState.BlochTheorem.hamiltonian_bloch_fiber
- FormalChem.MaterialsAndSolidState.BlochTheorem.translation_eigencharacter
- FormalChem.MaterialsAndSolidState.BlochTheorem.spectrum_eq_union
- FormalChem.MaterialsAndSolidState.BlochTheorem.reciprocal_equivalence
- FormalChem.MaterialsAndSolidState.BlochTheorem.first_brillouin_reduction
- FormalChem.MaterialsAndSolidState.BlochTheorem.tight_binding_dispersion
- FormalChem.MaterialsAndSolidState.BlochTheorem.band_reciprocal_period
- FormalChem.MaterialsAndSolidState.BlochTheorem.time_reversal_energy
- FormalChem.MaterialsAndSolidState.BlochTheorem.model_exists
- FormalChem.MaterialsAndSolidState.BlochTheorem.modelAssumptions_bridge
```

### `SA-M4-W17-FrontierOrbitalPerturbation-v2`

```yaml
record_id: SA-M4-W17-FrontierOrbitalPerturbation-v2
audit_kind: catalog_entry
entry_id: M4-W17-FrontierOrbitalPerturbation
module: FormalChem/OrganicAndInorganic/FrontierOrbitalPerturbation.lean
watched_files:
- FormalChem/OrganicAndInorganic/FrontierOrbitalPerturbation.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 895d2657a9fece609ddbc9538e61ad7b2027a695
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  gemini_4_neon: verified_faithful
  gpt_6_2_astra: verified_faithful
verdict: verified_faithful
audited_declarations_count: 15
audited_declarations:
- FormalChem.OrganicAndInorganic.FrontierOrbitalPerturbation.closedShell_nonneg
- FormalChem.OrganicAndInorganic.FrontierOrbitalPerturbation.electrostatic_attractive_iff
- FormalChem.OrganicAndInorganic.FrontierOrbitalPerturbation.klopmanSalem_decomposition
- FormalChem.OrganicAndInorganic.FrontierOrbitalPerturbation.mixing_minimum
- FormalChem.OrganicAndInorganic.FrontierOrbitalPerturbation.stabilization_strictAnti_gap
- FormalChem.OrganicAndInorganic.FrontierOrbitalPerturbation.orbital_control_iff
- FormalChem.OrganicAndInorganic.FrontierOrbitalPerturbation.secular_roots
- FormalChem.OrganicAndInorganic.FrontierOrbitalPerturbation.exact_splitting
- FormalChem.OrganicAndInorganic.FrontierOrbitalPerturbation.degenerate_splitting
- FormalChem.OrganicAndInorganic.FrontierOrbitalPerturbation.perturbation_error
- FormalChem.OrganicAndInorganic.FrontierOrbitalPerturbation.fourth_order_bound
- FormalChem.OrganicAndInorganic.FrontierOrbitalPerturbation.breakdown_boundary
- FormalChem.OrganicAndInorganic.FrontierOrbitalPerturbation.site_factorization
- FormalChem.OrganicAndInorganic.FrontierOrbitalPerturbation.site_maximum_iff
- FormalChem.OrganicAndInorganic.FrontierOrbitalPerturbation.model_exists
```

### `SA-M4-W17-JahnTellerTheorem-v2`

```yaml
record_id: SA-M4-W17-JahnTellerTheorem-v2
audit_kind: catalog_entry
entry_id: M4-W17-JahnTellerTheorem
module: FormalChem/OrganicAndInorganic/JahnTellerTheorem.lean
watched_files:
- FormalChem/OrganicAndInorganic/JahnTellerTheorem.lean
- lake-manifest.json
- lean-toolchain
audited_commit: de75f6e50398d0b103a240736233c4b238979d8b
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_with_caveats
  deepseek_v4_1_flash: verified_with_caveats
verdict: verified_with_caveats
caveats:
- Results cover only linear E x e coupling in a real orbital doublet with isotropic harmonic stiffness, without quadratic
  warping, spin-orbit coupling, or additional modes.
- linear_bend_selection and kramers_scalar are algebraic symmetry checks under explicitly supplied half-turn and time-reversal
  action hypotheses.
provenance:
  independent_of_author: true
  generating_model_family: gpt
  review_commit: de75f6e50398d0b103a240736233c4b238979d8b
audited_declarations_count: 14
audited_declarations:
- FormalChem.OrganicAndInorganic.JahnTellerTheorem.symmetric_square_decomposition
- FormalChem.OrganicAndInorganic.JahnTellerTheorem.symmetric_channels_rotation
- FormalChem.OrganicAndInorganic.JahnTellerTheorem.secular_factorization
- FormalChem.OrganicAndInorganic.JahnTellerTheorem.electronic_levels
- FormalChem.OrganicAndInorganic.JahnTellerTheorem.conical_gap
- FormalChem.OrganicAndInorganic.JahnTellerTheorem.sheets_meet_iff
- FormalChem.OrganicAndInorganic.JahnTellerTheorem.completed_square
- FormalChem.OrganicAndInorganic.JahnTellerTheorem.minimum_circle
- FormalChem.OrganicAndInorganic.JahnTellerTheorem.axis_minimizers
- FormalChem.OrganicAndInorganic.JahnTellerTheorem.stabilization_energy
- FormalChem.OrganicAndInorganic.JahnTellerTheorem.arbitrarily_small_descent
- FormalChem.OrganicAndInorganic.JahnTellerTheorem.conical_cusp
- FormalChem.OrganicAndInorganic.JahnTellerTheorem.linear_bend_selection
- FormalChem.OrganicAndInorganic.JahnTellerTheorem.kramers_scalar
```

### `SA-M4-W18-AlphaDecayGamowTheory-v1`

```yaml
record_id: SA-M4-W18-AlphaDecayGamowTheory-v1
audit_kind: catalog_entry
entry_id: M4-W18-AlphaDecayGamowTheory
module: FormalChem/NuclearAndRadiochemistry/AlphaDecayGamowTheory.lean
watched_files:
- FormalChem/NuclearAndRadiochemistry/AlphaDecayGamowTheory.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 086c7b7d619e1ad06ccfa0586fdeb0467392b0fa
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  gemini_4_neon: verified_faithful
  gpt_6_2_astra: verified_faithful
verdict: verified_faithful
audited_declarations_count: 15
audited_declarations:
- FormalChem.NuclearAndRadiochemistry.AlphaDecayGamowTheory.coulomb_barrier_integral
- FormalChem.NuclearAndRadiochemistry.AlphaDecayGamowTheory.turningRadius_potential
- FormalChem.NuclearAndRadiochemistry.AlphaDecayGamowTheory.gamowExponent_closed
- FormalChem.NuclearAndRadiochemistry.AlphaDecayGamowTheory.transmission_closed
- FormalChem.NuclearAndRadiochemistry.AlphaDecayGamowTheory.gamowExponent_point_velocity
- FormalChem.NuclearAndRadiochemistry.AlphaDecayGamowTheory.transmission_between_zero_and_one
- FormalChem.NuclearAndRadiochemistry.AlphaDecayGamowTheory.survival_at_halfLife
- FormalChem.NuclearAndRadiochemistry.AlphaDecayGamowTheory.geigerNuttall_finiteRadius
- FormalChem.NuclearAndRadiochemistry.AlphaDecayGamowTheory.geigerNuttall_point
- FormalChem.NuclearAndRadiochemistry.AlphaDecayGamowTheory.geigerNuttall_radius_limit
- FormalChem.NuclearAndRadiochemistry.AlphaDecayGamowTheory.finiteRadius_shortens_halfLife
- FormalChem.NuclearAndRadiochemistry.AlphaDecayGamowTheory.finiteRadius_nonaffine
- FormalChem.NuclearAndRadiochemistry.AlphaDecayGamowTheory.halfLife_decades_iff
- FormalChem.NuclearAndRadiochemistry.AlphaDecayGamowTheory.three_MeV_twenty_decades
- FormalChem.NuclearAndRadiochemistry.AlphaDecayGamowTheory.model_exists
```

### `SA-M4-W18-DeuteronBoundState-v1`

```yaml
record_id: SA-M4-W18-DeuteronBoundState-v1
audit_kind: catalog_entry
entry_id: M4-W18-DeuteronBoundState
module: FormalChem/NuclearAndRadiochemistry/DeuteronBoundState.lean
watched_files:
- FormalChem/NuclearAndRadiochemistry/DeuteronBoundState.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 086c7b7d619e1ad06ccfa0586fdeb0467392b0fa
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  gemini_4_neon: verified_faithful
  gpt_6_2_astra: verified_faithful
verdict: verified_faithful
audited_declarations_count: 16
audited_declarations:
- FormalChem.NuclearAndRadiochemistry.DeuteronBoundState.regular_interior
- FormalChem.NuclearAndRadiochemistry.DeuteronBoundState.decaying_exterior
- FormalChem.NuclearAndRadiochemistry.DeuteronBoundState.mode_iff_matching
- FormalChem.NuclearAndRadiochemistry.DeuteronBoundState.cotangent_matching
- FormalChem.NuclearAndRadiochemistry.DeuteronBoundState.no_bound_state
- FormalChem.NuclearAndRadiochemistry.DeuteronBoundState.unique_bound_state
- FormalChem.NuclearAndRadiochemistry.DeuteronBoundState.no_excited_radial_level
- FormalChem.NuclearAndRadiochemistry.DeuteronBoundState.physical_level_iff
- FormalChem.NuclearAndRadiochemistry.DeuteronBoundState.binding_energy_range
- FormalChem.NuclearAndRadiochemistry.DeuteronBoundState.tail_moments
- FormalChem.NuclearAndRadiochemistry.DeuteronBoundState.rms_radius_binding_energy
- FormalChem.NuclearAndRadiochemistry.DeuteronBoundState.deuteron_quantum_numbers
- FormalChem.NuclearAndRadiochemistry.DeuteronBoundState.pure_s_quadrupole_zero
- FormalChem.NuclearAndRadiochemistry.DeuteronBoundState.nonzero_quadrupole_requires_d
- FormalChem.NuclearAndRadiochemistry.DeuteronBoundState.model_exists
- FormalChem.NuclearAndRadiochemistry.DeuteronBoundState.modelAssumptions_nonempty
```

### `SA-M4-W18-NuclearShellModel-v2`

```yaml
record_id: SA-M4-W18-NuclearShellModel-v2
audit_kind: catalog_entry
entry_id: M4-W18-NuclearShellModel
module: FormalChem/NuclearAndRadiochemistry/NuclearShellModel.lean
watched_files:
- Chemlib/QuantumChemistry/AngularMomentum.lean
- Chemlib/QuantumChemistry/SpinHalf.lean
- FormalChem/NuclearAndRadiochemistry/NuclearShellModel.lean
- lake-manifest.json
- lean-toolchain
audited_commit: e69c38e1d45711e2d9b4be4c88878a2c06458935
scope: Wave C L1 -> L2 model-derived upgrade and full-module dual-blind semantic audit (22 declarations)
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_with_caveats
  deepseek_v4_1_flash: verified_with_caveats
verdict: verified_with_caveats
caveats:
- The operator-level spin-orbit eigenvalue theorems are conditional on commuting Cartesian L and S components and a simultaneous
  Casimir eigenvector for L^2, S^2 (s = 1/2), and J^2 (j = l +/- 1/2).
- Magic-number reproduction still uses a stipulated modified-oscillator energy ordering with empirical Woods-Saxon/spin-orbit
  parameters on the truncated N = 0..6 basis; deformation, pairing, and residual interactions are excluded.
provenance:
  independent_of_author: true
  review_commit: e69c38e1d45711e2d9b4be4c88878a2c06458935
audited_declarations_count: 22
audited_declarations:
- FormalChem.NuclearAndRadiochemistry.NuclearShellModel.oscillator_degeneracy
- FormalChem.NuclearAndRadiochemistry.NuclearShellModel.oscillator_closures
- FormalChem.NuclearAndRadiochemistry.NuclearShellModel.subshell_capacity
- FormalChem.NuclearAndRadiochemistry.NuclearShellModel.aligned_eigenvalue
- FormalChem.NuclearAndRadiochemistry.NuclearShellModel.opposed_eigenvalue
- FormalChem.NuclearAndRadiochemistry.NuclearShellModel.spinOrbit_splitting
- FormalChem.NuclearAndRadiochemistry.NuclearShellModel.aligned_energy_lt
- FormalChem.NuclearAndRadiochemistry.NuclearShellModel.intruder_shift_strictAnti
- FormalChem.NuclearAndRadiochemistry.NuclearShellModel.orbital_energy_formula
- FormalChem.NuclearAndRadiochemistry.NuclearShellModel.ordered_spectrum
- FormalChem.NuclearAndRadiochemistry.NuclearShellModel.magic_numbers_exact
- FormalChem.NuclearAndRadiochemistry.NuclearShellModel.separation_energy_jump
- FormalChem.NuclearAndRadiochemistry.NuclearShellModel.first_excitation_gap
- FormalChem.NuclearAndRadiochemistry.NuclearShellModel.closed_shell_signatures
- FormalChem.NuclearAndRadiochemistry.NuclearShellModel.model_exists
- FormalChem.NuclearAndRadiochemistry.NuclearShellModel.totalAngularMomentum_cartesian
- FormalChem.NuclearAndRadiochemistry.NuclearShellModel.two_mul_spinOrbitOp_eq_casimir_diff
- FormalChem.NuclearAndRadiochemistry.NuclearShellModel.spinOrbitOp_eigenvalue
- FormalChem.NuclearAndRadiochemistry.NuclearShellModel.spinOrbitOp_eigenvalue_aligned
- FormalChem.NuclearAndRadiochemistry.NuclearShellModel.spinOrbitOp_eigenvalue_opposed
- FormalChem.NuclearAndRadiochemistry.NuclearShellModel.oscillatorTriples_card
- FormalChem.NuclearAndRadiochemistry.NuclearShellModel.oscillatorCapacity_eq_two_mul_triples
```

### `SA-M4-W18-MossbauerRecoilFreeFraction-v4`

```yaml
record_id: SA-M4-W18-MossbauerRecoilFreeFraction-v4
audit_kind: catalog_entry
entry_id: M4-W18-MossbauerRecoilFreeFraction
module: FormalChem/NuclearAndRadiochemistry/MossbauerRecoilFreeFraction.lean
watched_files:
- Chemlib/Meta/SimpSets.lean
- Chemlib/StatisticalMechanics/BoltzmannGibbs.lean
- Chemlib/StatisticalMechanics/HarmonicOscillatorEnsemble.lean
- FormalChem/NuclearAndRadiochemistry/MossbauerRecoilFreeFraction.lean
- lake-manifest.json
- lean-toolchain
audited_commit: de75f6e50398d0b103a240736233c4b238979d8b
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_with_caveats
  deepseek_v4_1_flash: verified_with_caveats
verdict: verified_with_caveats
caveats:
- Harmonic isotropic Debye spectrum with centered Gaussian nuclear displacement; anharmonicity, defect modes, anisotropy,
  and line-tail overlaps are excluded.
- thermalKernel and modeVariance totalize to 0 for T <= 0, so spectral decomposition requires T >= 0 and strict anti-monotonicity
  holds only on [0, inf); nonrelativistic recoil error is bounded by (recoil R E)^2/(2R).
provenance:
  independent_of_author: true
  generating_model_family: gpt
  review_commit: de75f6e50398d0b103a240736233c4b238979d8b
audited_declarations_count: 14
audited_declarations:
- FormalChem.NuclearAndRadiochemistry.MossbauerRecoilFreeFraction.relativistic_recoil_of_conservation
- FormalChem.NuclearAndRadiochemistry.MossbauerRecoilFreeFraction.nonrelativistic_recoil_of_conservation
- FormalChem.NuclearAndRadiochemistry.MossbauerRecoilFreeFraction.nonrelativistic_recoil_error
- FormalChem.NuclearAndRadiochemistry.MossbauerRecoilFreeFraction.free_line_centers_of_conservation
- FormalChem.NuclearAndRadiochemistry.MossbauerRecoilFreeFraction.iron57_recoil_and_line_separation
- FormalChem.NuclearAndRadiochemistry.MossbauerRecoilFreeFraction.oscillator_mean_occupation
- FormalChem.NuclearAndRadiochemistry.MossbauerRecoilFreeFraction.gaussian_elastic_fraction
- FormalChem.NuclearAndRadiochemistry.MossbauerRecoilFreeFraction.fraction_tendsto_one_of_variance_tendsto_zero
- FormalChem.NuclearAndRadiochemistry.MossbauerRecoilFreeFraction.debye_spectral_decomposition
- FormalChem.NuclearAndRadiochemistry.MossbauerRecoilFreeFraction.debye_zero_point_variance
- FormalChem.NuclearAndRadiochemistry.MossbauerRecoilFreeFraction.debye_variance_cold_limit
- FormalChem.NuclearAndRadiochemistry.MossbauerRecoilFreeFraction.debye_fraction_zero
- FormalChem.NuclearAndRadiochemistry.MossbauerRecoilFreeFraction.debye_fraction_cold_limit
- FormalChem.NuclearAndRadiochemistry.MossbauerRecoilFreeFraction.debye_fraction_strictAntiOn
```

### `SA-M4-W18-CycloadditionSigmatropicRules-v3`

```yaml
record_id: SA-M4-W18-CycloadditionSigmatropicRules-v3
audit_kind: catalog_entry
entry_id: M4-W18-CycloadditionSigmatropicRules
module: FormalChem/OrganicAndInorganic/CycloadditionSigmatropicRules.lean
watched_files:
- FormalChem/OrganicAndInorganic/AromaticityAndPericyclic.lean
- FormalChem/OrganicAndInorganic/CycloadditionSigmatropicRules.lean
- lake-manifest.json
- lean-toolchain
audited_commit: de75f6e50398d0b103a240736233c4b238979d8b
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_with_caveats
  deepseek_v4_1_flash: verified_with_caveats
verdict: verified_with_caveats
caveats:
- Frontier-orbital shell multiplicities (Huckel/Mobius) are taken as model input; selection rules cover only orbital symmetry
  of concerted paths, not geometric accessibility or reaction rates.
provenance:
  independent_of_author: true
  generating_model_family: gpt
  review_commit: de75f6e50398d0b103a240736233c4b238979d8b
audited_declarations_count: 14
audited_declarations:
- FormalChem.OrganicAndInorganic.CycloadditionSigmatropicRules.terminal_phase_parity
- FormalChem.OrganicAndInorganic.CycloadditionSigmatropicRules.woodward_hoffmann_count
- FormalChem.OrganicAndInorganic.CycloadditionSigmatropicRules.thermal_supra_supra_iff
- FormalChem.OrganicAndInorganic.CycloadditionSigmatropicRules.photo_supra_supra_iff
- FormalChem.OrganicAndInorganic.CycloadditionSigmatropicRules.thermal_supra_antara_iff
- FormalChem.OrganicAndInorganic.CycloadditionSigmatropicRules.photo_supra_antara_iff
- FormalChem.OrganicAndInorganic.CycloadditionSigmatropicRules.diels_alder_thermal
- FormalChem.OrganicAndInorganic.CycloadditionSigmatropicRules.two_plus_two_thermal_forbidden
- FormalChem.OrganicAndInorganic.CycloadditionSigmatropicRules.two_plus_two_photo_allowed
- FormalChem.OrganicAndInorganic.CycloadditionSigmatropicRules.hydrogen_shift_supra_iff
- FormalChem.OrganicAndInorganic.CycloadditionSigmatropicRules.hydrogen_shift_antara_iff
- FormalChem.OrganicAndInorganic.CycloadditionSigmatropicRules.hydrogen_shift_one_five
- FormalChem.OrganicAndInorganic.CycloadditionSigmatropicRules.hydrogen_shift_one_three
- FormalChem.OrganicAndInorganic.CycloadditionSigmatropicRules.hydrogen_shift_one_seven
```

### `SA-M4-W18-OrganometallicCatalyticCycle-v2`

```yaml
record_id: SA-M4-W18-OrganometallicCatalyticCycle-v2
audit_kind: catalog_entry
entry_id: M4-W18-OrganometallicCatalyticCycle
module: FormalChem/OrganicAndInorganic/OrganometallicCatalyticCycle.lean
watched_files:
- Chemlib/Kinetics/MassAction.lean
- Chemlib/Kinetics/Network.lean
- Chemlib/Meta/SimpSets.lean
- FormalChem/OrganicAndInorganic/OrganometallicCatalyticCycle.lean
- lake-manifest.json
- lean-toolchain
audited_commit: de75f6e50398d0b103a240736233c4b238979d8b
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_faithful
  deepseek_v4_1_flash: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  independent_of_author: true
  generating_model_family: gpt
  review_commit: de75f6e50398d0b103a240736233c4b238979d8b
audited_declarations_count: 14
audited_declarations:
- FormalChem.OrganicAndInorganic.OrganometallicCatalyticCycle.steady_iff_common_flux
- FormalChem.OrganicAndInorganic.OrganometallicCatalyticCycle.catalyst_balance
- FormalChem.OrganicAndInorganic.OrganometallicCatalyticCycle.catalyst_conserved
- FormalChem.OrganicAndInorganic.OrganometallicCatalyticCycle.turnover_eq_common_flux
- FormalChem.OrganicAndInorganic.OrganometallicCatalyticCycle.cycle_path_identity
- FormalChem.OrganicAndInorganic.OrganometallicCatalyticCycle.path_denominator_pos
- FormalChem.OrganicAndInorganic.OrganometallicCatalyticCycle.turnover_closed_form
- FormalChem.OrganicAndInorganic.OrganometallicCatalyticCycle.step_equilibrium_ratio
- FormalChem.OrganicAndInorganic.OrganometallicCatalyticCycle.equilibrium_product
- FormalChem.OrganicAndInorganic.OrganometallicCatalyticCycle.inconsistent_no_detailed_balance
- FormalChem.OrganicAndInorganic.OrganometallicCatalyticCycle.inconsistent_example
- FormalChem.OrganicAndInorganic.OrganometallicCatalyticCycle.driving_iff_positive_turnover
- FormalChem.OrganicAndInorganic.OrganometallicCatalyticCycle.eyring_path_time
- FormalChem.OrganicAndInorganic.OrganometallicCatalyticCycle.energetic_span_upper_bound
```

### `SA-M4-W18-Planarity-v2`

```yaml
record_id: SA-M4-W18-Planarity-v2
audit_kind: catalog_entry
entry_id: M4-W18-Planarity
module: FormalChem/Structure/Planarity.lean
watched_files:
- Chemlib/Meta/SimpSets.lean
- Chemlib/Structure/MolecularGraph.lean
- FormalChem/Structure/Planarity.lean
- lake-manifest.json
- lean-toolchain
audited_commit: de75f6e50398d0b103a240736233c4b238979d8b
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_with_caveats
  deepseek_v4_1_flash: verified_with_caveats
verdict: verified_with_caveats
caveats:
- Planar is combinatorial (existence of a spherical rotation system); equivalence to topological/straight-line planarity and
  the converse Kuratowski implication are not formalized.
provenance:
  independent_of_author: true
  generating_model_family: gpt
  review_commit: de75f6e50398d0b103a240736233c4b238979d8b
audited_declarations_count: 14
audited_declarations:
- FormalChem.Structure.Planarity.dart_count
- FormalChem.Structure.Planarity.spherical_edge_bound
- FormalChem.Structure.Planarity.triangleFree_edge_bound
- FormalChem.Structure.Planarity.parabola_vertex_clear
- FormalChem.Structure.Planarity.parabola_drawing_iff
- FormalChem.Structure.Planarity.planar_edge_bound
- FormalChem.Structure.Planarity.planar_triangleFree_bound
- FormalChem.Structure.Planarity.k5_not_planar
- FormalChem.Structure.Planarity.k33_not_planar
- FormalChem.Structure.Planarity.Subdivision.suppress_spherical
- FormalChem.Structure.Planarity.Subdivision.planar_suppression
- FormalChem.Structure.Planarity.k5_subdivision_not_planar
- FormalChem.Structure.Planarity.k33_subdivision_not_planar
- FormalChem.Structure.Planarity.fan_straight_line
```

### `SA-M5-W20-RadiusOfGyration-v2`

```yaml
record_id: SA-M5-W20-RadiusOfGyration-v2
audit_kind: catalog_entry
entry_id: M5-W20-RadiusOfGyration
module: FormalChem/PolymerAndSoftMatter/RadiusOfGyration.lean
watched_files:
- Chemlib/PolymerAndSoftMatter/FreelyJointedChain.lean
- FormalChem/PolymerAndSoftMatter/RadiusOfGyration.lean
- lake-manifest.json
- lean-toolchain
audited_commit: d619f4c214b7f965dafdaea574a49d9c2761f45c
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_3_astra: verified_faithful
verdict: verified_faithful
audited_declarations_count: 12
audited_declarations:
- FormalChem.PolymerAndSoftMatter.RadiusOfGyration.radiusSq_eq_ordered_pairs
- FormalChem.PolymerAndSoftMatter.RadiusOfGyration.radiusSq_eq_unordered_pairs
- FormalChem.PolymerAndSoftMatter.RadiusOfGyration.gaussianRadiusSq_eq
- FormalChem.PolymerAndSoftMatter.RadiusOfGyration.gaussian_radius_endpoint_ratio
- FormalChem.PolymerAndSoftMatter.RadiusOfGyration.gaussianRadius_eq
- FormalChem.PolymerAndSoftMatter.RadiusOfGyration.gaussianRadius_strictMonoOn
- FormalChem.PolymerAndSoftMatter.RadiusOfGyration.gaussianRadius_scale
- FormalChem.PolymerAndSoftMatter.RadiusOfGyration.gaussianRadius_div_sqrt
- FormalChem.PolymerAndSoftMatter.RadiusOfGyration.bead_last
- FormalChem.PolymerAndSoftMatter.RadiusOfGyration.bead_pair_mean_square
- FormalChem.PolymerAndSoftMatter.RadiusOfGyration.discrete_radiusSq_mean
- FormalChem.PolymerAndSoftMatter.RadiusOfGyration.discrete_radius_endpoint_ratio_tendsto
```

### `SA-M5-W20-EinsteinSolid-v2`

```yaml
record_id: SA-M5-W20-EinsteinSolid-v2
audit_kind: catalog_entry
entry_id: M5-W20-EinsteinSolid
module: FormalChem/StatisticalMechanics/EinsteinSolid.lean
watched_files:
- Chemlib/Foundations/Premises.lean
- Chemlib/Foundations/Units.lean
- Chemlib/MaterialsAndSolidState/DulongPetit.lean
- Chemlib/Meta/Attributes.lean
- Chemlib/Meta/DimEq.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/StatisticalMechanics/BoltzmannGibbs.lean
- Chemlib/StatisticalMechanics/Equipartition.lean
- Chemlib/StatisticalMechanics/HarmonicOscillatorEnsemble.lean
- Chemlib/StatisticalMechanics/MicrocanonicalEnsemble.lean
- FormalChem/StatisticalMechanics/EinsteinSolid.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 6197494bc4f8f7d0c61b9090180d719767f46f8c
scope: v0.13.0 in-place deduplication / hygiene refresh after chemlib v0.13.0 migration
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_faithful
  kimi_k3_1_pro: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  independent_of_author: true
  review_commit: 6197494bc4f8f7d0c61b9090180d719767f46f8c
audited_declarations_count: 15
audited_declarations:
- FormalChem.StatisticalMechanics.EinsteinSolid.occupationShell_card
- FormalChem.StatisticalMechanics.EinsteinSolid.occupationShell_entropy
- FormalChem.StatisticalMechanics.EinsteinSolid.modeSum_shifted
- FormalChem.StatisticalMechanics.EinsteinSolid.modeSum_absolute
- FormalChem.StatisticalMechanics.EinsteinSolid.partition_shifted
- FormalChem.StatisticalMechanics.EinsteinSolid.partition_absolute
- FormalChem.StatisticalMechanics.EinsteinSolid.meanEnergy_shifted
- FormalChem.StatisticalMechanics.EinsteinSolid.meanEnergy_absolute
- FormalChem.StatisticalMechanics.EinsteinSolid.meanEnergy_hasDerivAt_temperature
- FormalChem.StatisticalMechanics.EinsteinSolid.heatCapacity_eq
- FormalChem.StatisticalMechanics.EinsteinSolid.heatCapacity_bounds
- FormalChem.StatisticalMechanics.EinsteinSolid.heatCapacity_tendsto_dulongPetit
- FormalChem.StatisticalMechanics.EinsteinSolid.heatCapacity_lowTemperature_ratio
- FormalChem.StatisticalMechanics.EinsteinSolid.heatCapacity_tendsto_zero
- FormalChem.StatisticalMechanics.EinsteinSolid.modelAssumptions_nonempty
```

### `SA-M5-W20-KamkeComparison-v4`

```yaml
record_id: SA-M5-W20-KamkeComparison-v4
audit_kind: catalog_entry
entry_id: M5-W20-KamkeComparison
module: FormalChem/Dynamics/KamkeComparison.lean
watched_files:
- Chemlib/Dynamics/Flow.lean
- Chemlib/Dynamics/LinearSystems.lean
- Chemlib/Kinetics/MassAction.lean
- Chemlib/Kinetics/Network.lean
- Chemlib/Meta/SimpSets.lean
- FormalChem/Dynamics/Gronwall.lean
- FormalChem/Dynamics/KamkeComparison.lean
- lake-manifest.json
- lean-toolchain
audited_commit: e883850d8250613acd4739dcafac80f76fbf6a98
scope: Wave A boilerplate ModelAssumptions retirement full-module dual-blind re-audit (14 declarations)
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_faithful
  deepseek_v4_1_flash: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  independent_of_author: true
  review_commit: e883850d8250613acd4739dcafac80f76fbf6a98
audited_declarations_count: 14
audited_declarations:
- FormalChem.Dynamics.KamkeComparison.quasimonotone_of_offDiagonal
- FormalChem.Dynamics.KamkeComparison.offDiagonal_of_quasimonotone
- FormalChem.Dynamics.KamkeComparison.quasimonotone_iff_offDiagonal
- FormalChem.Dynamics.KamkeComparison.strict_comparison
- FormalChem.Dynamics.KamkeComparison.kamke_comparison
- FormalChem.Dynamics.KamkeComparison.solutions_ordered
- FormalChem.Dynamics.KamkeComparison.solutions_ordered_of_offDiagonal
- FormalChem.Dynamics.KamkeComparison.metzler_exp_monotone
- FormalChem.Dynamics.KamkeComparison.metzler_exp_nonnegative
- FormalChem.Dynamics.KamkeComparison.limits_ordered
- FormalChem.Dynamics.KamkeComparison.omega_upper_witness
- FormalChem.Dynamics.KamkeComparison.omega_lower_witness
- FormalChem.Dynamics.KamkeComparison.omega_coordinate_extrema
- FormalChem.Dynamics.KamkeComparison.omega_sup_le_inf_of_convergence
```

### `SA-M5-W20-MineralDissolution-v2`

```yaml
record_id: SA-M5-W20-MineralDissolution-v2
audit_kind: catalog_entry
entry_id: M5-W20-MineralDissolution
module: FormalChem/EnvironmentalAndGeochemistry/MineralDissolution.lean
watched_files:
- Chemlib/Kinetics/ArrheniusLaw.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/QuantumChemistry/VariationalPrinciple.lean
- Chemlib/StatisticalMechanics/BoltzmannGibbs.lean
- Chemlib/StatisticalMechanics/Equipartition.lean
- Chemlib/StatisticalMechanics/HarmonicOscillatorEnsemble.lean
- Chemlib/SurfaceAndCatalysis/EyringTST.lean
- FormalChem/EnvironmentalAndGeochemistry/MineralDissolution.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 03d4faae880f00be659f5ba517e4b69e5282e560
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_with_caveats
  gemini_4_neon: verified_with_caveats
verdict: verified_with_caveats
caveats:
- One reversible elementary step on a uniform surface with unit solid activity and aqueous activity as the reaction quotient;
  forward and reverse steps share a saddle.
- Temperature derivatives specify which quantity is held fixed; the new minimal constructor removes the redundant positivity
  premise without changing existing structure fields.
provenance:
  independent_of_author: true
  review_commit: 03d4faae880f00be659f5ba517e4b69e5282e560
audited_declarations_count: 27
audited_declarations:
- FormalChem.EnvironmentalAndGeochemistry.MineralDissolution.affinity_eq_log
- FormalChem.EnvironmentalAndGeochemistry.MineralDissolution.saturationRatio_eq_exp
- FormalChem.EnvironmentalAndGeochemistry.MineralDissolution.eyring_balance
- FormalChem.EnvironmentalAndGeochemistry.MineralDissolution.eyring_balance_of_activationRatios
- FormalChem.EnvironmentalAndGeochemistry.MineralDissolution.netRate_eq_saturation
- FormalChem.EnvironmentalAndGeochemistry.MineralDissolution.affinityRate_eq
- FormalChem.EnvironmentalAndGeochemistry.MineralDissolution.netRate_eq_affinityRate
- FormalChem.EnvironmentalAndGeochemistry.MineralDissolution.netRate_eq_lasaga
- FormalChem.EnvironmentalAndGeochemistry.MineralDissolution.affinityRate_hasDerivAt
- FormalChem.EnvironmentalAndGeochemistry.MineralDissolution.affinityRate_deriv_pos
- FormalChem.EnvironmentalAndGeochemistry.MineralDissolution.affinityRate_strictMono
- FormalChem.EnvironmentalAndGeochemistry.MineralDissolution.affinityRate_deriv2_neg
- FormalChem.EnvironmentalAndGeochemistry.MineralDissolution.affinityRate_strictConcaveOn
- FormalChem.EnvironmentalAndGeochemistry.MineralDissolution.netRate_sign
- FormalChem.EnvironmentalAndGeochemistry.MineralDissolution.equilibrium_hasDerivAt
- FormalChem.EnvironmentalAndGeochemistry.MineralDissolution.nearEquilibrium_ratio
- FormalChem.EnvironmentalAndGeochemistry.MineralDissolution.affinityRate_le_linear
- FormalChem.EnvironmentalAndGeochemistry.MineralDissolution.affinityRate_lt_forward
- FormalChem.EnvironmentalAndGeochemistry.MineralDissolution.farFromEquilibrium_plateau
- FormalChem.EnvironmentalAndGeochemistry.MineralDissolution.fixedSaturation_strictMonoOn
- FormalChem.EnvironmentalAndGeochemistry.MineralDissolution.fixedAffinity_hasDerivAt
- FormalChem.EnvironmentalAndGeochemistry.MineralDissolution.fixedAffinity_deriv_pos_iff
- FormalChem.EnvironmentalAndGeochemistry.MineralDissolution.fixedAffinity_deriv_pos_of_thermalEnergy_le
- FormalChem.EnvironmentalAndGeochemistry.MineralDissolution.fixedAffinity_deriv_pos_eventually
- FormalChem.EnvironmentalAndGeochemistry.MineralDissolution.modelAssumptions_nonempty
- FormalChem.EnvironmentalAndGeochemistry.MineralDissolution.reverse_pos_of_balance
- FormalChem.EnvironmentalAndGeochemistry.MineralDissolution.ModelAssumptions.of_forward_equilibrium
```

### `SA-M5-W20-FugacityModel-v2`

```yaml
record_id: SA-M5-W20-FugacityModel-v2
audit_kind: catalog_entry
entry_id: M5-W20-FugacityModel
module: FormalChem/EnvironmentalAndGeochemistry/FugacityModel.lean
watched_files:
- Chemlib/ChemicalEngineering/HenryLaw.lean
- Chemlib/Foundations/Premises.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/Thermodynamics/ChemicalEquilibrium.lean
- Chemlib/Thermodynamics/ChemicalPotential.lean
- Chemlib/Thermodynamics/GibbsDuhem.lean
- Chemlib/Thermodynamics/GibbsHelmholtz.lean
- Chemlib/Thermodynamics/MaxwellRelations.lean
- Chemlib/Thermodynamics/OpenThermodynamics.lean
- FormalChem/EnvironmentalAndGeochemistry/FugacityModel.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 7b7dcf990a27c21f3149fdaa98ecf0b4e43ca2f9
scope: chemlib_v060_migration_dual_blind_audit
derived_status: fresh
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_faithful
  gemini_4_neon: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  independent_of_author: true
  review_commit: 7b7dcf990a27c21f3149fdaa98ecf0b4e43ca2f9
audited_declarations_count: 17
audited_declarations:
- FormalChem.EnvironmentalAndGeochemistry.FugacityModel.fugacity_eq
- FormalChem.EnvironmentalAndGeochemistry.FugacityModel.common_fugacity_and_amounts
- FormalChem.EnvironmentalAndGeochemistry.FugacityModel.partition_coefficient
- FormalChem.EnvironmentalAndGeochemistry.FugacityModel.air_water_capacity_ratio
- FormalChem.EnvironmentalAndGeochemistry.FugacityModel.unique_balancing_fugacity
- FormalChem.EnvironmentalAndGeochemistry.FugacityModel.fugacity_of_balance
- FormalChem.EnvironmentalAndGeochemistry.FugacityModel.amount_of_balance
- FormalChem.EnvironmentalAndGeochemistry.FugacityModel.mass_fraction
- FormalChem.EnvironmentalAndGeochemistry.FugacityModel.mass_fraction_pos
- FormalChem.EnvironmentalAndGeochemistry.FugacityModel.mass_fractions_sum_one
- FormalChem.EnvironmentalAndGeochemistry.FugacityModel.fraction_independent_of_total
- FormalChem.EnvironmentalAndGeochemistry.FugacityModel.amount_independent_of_initial_distribution
- FormalChem.EnvironmentalAndGeochemistry.FugacityModel.strictMonoOn_own_capacity
- FormalChem.EnvironmentalAndGeochemistry.FugacityModel.strictMonoOn_own_volume
- FormalChem.EnvironmentalAndGeochemistry.FugacityModel.own_capacity_hasDerivAt
- FormalChem.EnvironmentalAndGeochemistry.FugacityModel.own_volume_hasDerivAt
- FormalChem.EnvironmentalAndGeochemistry.FugacityModel.strictAntiOn_other_capacity
```

### `SA-M5-W20-WeylInequalities-v1`

```yaml
record_id: SA-M5-W20-WeylInequalities-v1
audit_kind: catalog_entry
entry_id: M5-W20-WeylInequalities
module: FormalChem/Foundations/WeylInequalities.lean
watched_files:
- Chemlib/Foundations/CourantFischer.lean
- FormalChem/Foundations/WeylInequalities.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 086c7b7d619e1ad06ccfa0586fdeb0467392b0fa
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  gemini_4_neon: verified_faithful
  gpt_6_2_astra: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 14
audited_declarations:
- FormalChem.Foundations.WeylInequalities.weyl_upper
- FormalChem.Foundations.WeylInequalities.eigenvalue_neg
- FormalChem.Foundations.WeylInequalities.weyl_lower
- FormalChem.Foundations.WeylInequalities.weyl_perturbation_bounds
- FormalChem.Foundations.WeylInequalities.weyl_monotone
- FormalChem.Foundations.WeylInequalities.weyl_perturbation_norm
- FormalChem.Foundations.WeylInequalities.operatorNorm_eq_max_abs_eigenvalue
- FormalChem.Foundations.WeylInequalities.lidskii_trace
- FormalChem.Foundations.WeylInequalities.ky_fan_maximum
- FormalChem.Foundations.WeylInequalities.ky_fan_sum_le
- FormalChem.Foundations.WeylInequalities.lidskii_upper_majorization
- FormalChem.Foundations.WeylInequalities.wielandt_sum_le
- FormalChem.Foundations.WeylInequalities.lidskii_lower_majorization
- FormalChem.Foundations.WeylInequalities.lidskii_lower_prefix
```

### `SA-M5-W20-EnzymeInhibition-v1`

```yaml
record_id: SA-M5-W20-EnzymeInhibition-v1
audit_kind: catalog_entry
entry_id: M5-W20-EnzymeInhibition
module: FormalChem/Kinetics/EnzymeInhibition.lean
watched_files:
- Chemlib/Kinetics/ArrheniusLaw.lean
- Chemlib/Kinetics/FirstOrderRateLaws.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/StatisticalMechanics/Equipartition.lean
- FormalChem/Biochemistry/QSSA.lean
- FormalChem/Kinetics/EnzymeInhibition.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 086c7b7d619e1ad06ccfa0586fdeb0467392b0fa
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  gemini_4_neon: verified_faithful
  gpt_6_2_astra: verified_faithful
verdict: verified_faithful
audited_declarations_count: 23
audited_declarations:
- FormalChem.Kinetics.EnzymeInhibition.single_turnover_flux
- FormalChem.Kinetics.EnzymeInhibition.mixed_mass_action_iff
- FormalChem.Kinetics.EnzymeInhibition.active_complex_eq
- FormalChem.Kinetics.EnzymeInhibition.populations_equilibrium
- FormalChem.Kinetics.EnzymeInhibition.rate_eq
- FormalChem.Kinetics.EnzymeInhibition.mixed_rate
- FormalChem.Kinetics.EnzymeInhibition.competitive_conservation
- FormalChem.Kinetics.EnzymeInhibition.competitive_rate
- FormalChem.Kinetics.EnzymeInhibition.noncompetitive_rate
- FormalChem.Kinetics.EnzymeInhibition.uncompetitive_rate
- FormalChem.Kinetics.EnzymeInhibition.noncompetitive_half_saturation_iff
- FormalChem.Kinetics.EnzymeInhibition.competitive_saturation
- FormalChem.Kinetics.EnzymeInhibition.noncompetitive_saturation
- FormalChem.Kinetics.EnzymeInhibition.competitive_strictAntiOn
- FormalChem.Kinetics.EnzymeInhibition.competitive_lineweaver_burk
- FormalChem.Kinetics.EnzymeInhibition.competitive_slope_and_intercept
- FormalChem.Kinetics.EnzymeInhibition.noncompetitive_lineweaver_burk
- FormalChem.Kinetics.EnzymeInhibition.noncompetitive_x_intercept
- FormalChem.Kinetics.EnzymeInhibition.ic50_spec
- FormalChem.Kinetics.EnzymeInhibition.mixed_ic50
- FormalChem.Kinetics.EnzymeInhibition.competitive_ic50
- FormalChem.Kinetics.EnzymeInhibition.competitive_ic50_gt_ki
- FormalChem.Kinetics.EnzymeInhibition.noncompetitive_ic50
```

### `SA-M5-W20-SolidStateDiffusion-v3`

```yaml
record_id: SA-M5-W20-SolidStateDiffusion-v3
audit_kind: catalog_entry
entry_id: M5-W20-SolidStateDiffusion
module: FormalChem/MaterialsAndSolidState/SolidStateDiffusion.lean
watched_files:
- Chemlib/ChemicalEngineering/FickDiffusion.lean
- Chemlib/ChemicalEngineering/Transport.lean
- Chemlib/Foundations/Premises.lean
- Chemlib/Foundations/Units.lean
- Chemlib/Kinetics/ArrheniusLaw.lean
- Chemlib/MaterialsAndSolidState/DulongPetit.lean
- Chemlib/Meta/Attributes.lean
- Chemlib/Meta/DimEq.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/StatisticalMechanics/Equipartition.lean
- Chemlib/Thermodynamics/ChemicalEquilibrium.lean
- Chemlib/Thermodynamics/ChemicalPotential.lean
- Chemlib/Thermodynamics/GibbsHelmholtz.lean
- Chemlib/Thermodynamics/MaxwellRelations.lean
- FormalChem/MaterialsAndSolidState/SolidStateDiffusion.lean
- lake-manifest.json
- lean-toolchain
audited_commit: d619f4c214b7f965dafdaea574a49d9c2761f45c
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_3_astra: verified_faithful
verdict: verified_faithful
audited_declarations_count: 18
audited_declarations:
- FormalChem.MaterialsAndSolidState.SolidStateDiffusion.fick_second_law_1D
- FormalChem.MaterialsAndSolidState.SolidStateDiffusion.heat_equation_1D
- FormalChem.MaterialsAndSolidState.SolidStateDiffusion.fick_second_law
- FormalChem.MaterialsAndSolidState.SolidStateDiffusion.divergence_diffusivity_gradient
- FormalChem.MaterialsAndSolidState.SolidStateDiffusion.modelAssumptions_bridge
- FormalChem.MaterialsAndSolidState.SolidStateDiffusion.heat_equation
- FormalChem.MaterialsAndSolidState.SolidStateDiffusion.gaussian_heat_equation
- FormalChem.MaterialsAndSolidState.SolidStateDiffusion.gaussian_mass
- FormalChem.MaterialsAndSolidState.SolidStateDiffusion.affine_slab_solution
- FormalChem.MaterialsAndSolidState.SolidStateDiffusion.steady_slab_unique
- FormalChem.MaterialsAndSolidState.SolidStateDiffusion.diffusivity_hasDerivAt
- FormalChem.MaterialsAndSolidState.SolidStateDiffusion.diffusivity_deriv_pos
- FormalChem.MaterialsAndSolidState.SolidStateDiffusion.diffusivity_strictMonoOn
- FormalChem.MaterialsAndSolidState.SolidStateDiffusion.log_diffusivity_affine
- FormalChem.MaterialsAndSolidState.SolidStateDiffusion.diffusivity_classical_molar_energy
- FormalChem.MaterialsAndSolidState.SolidStateDiffusion.flux_strictMonoOn_temperature
- FormalChem.MaterialsAndSolidState.SolidStateDiffusion.slabFlux_strictMonoOn_temperature
- FormalChem.MaterialsAndSolidState.SolidStateDiffusion.modelAssumptions_nonempty
```

### `SA-M5-W20-LowdinOrthogonalization-v3`

```yaml
record_id: SA-M5-W20-LowdinOrthogonalization-v3
audit_kind: catalog_entry
entry_id: M5-W20-LowdinOrthogonalization
module: FormalChem/QuantumChemistry/LowdinOrthogonalization.lean
watched_files:
- Chemlib/QuantumChemistry/DeterminantExpansion.lean
- Chemlib/QuantumChemistry/SlaterDeterminant.lean
- Chemlib/QuantumChemistry/SpinHalf.lean
- FormalChem/Foundations/CauchyBinet.lean
- FormalChem/QuantumChemistry/LowdinOrthogonalization.lean
- lake-manifest.json
- lean-toolchain
audited_commit: de75f6e50398d0b103a240736233c4b238979d8b
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_faithful
  deepseek_v4_1_flash: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  independent_of_author: true
  generating_model_family: gpt
  review_commit: de75f6e50398d0b103a240736233c4b238979d8b
audited_declarations_count: 22
audited_declarations:
- FormalChem.QuantumChemistry.LowdinOrthogonalization.overlapSqrt_posDef
- FormalChem.QuantumChemistry.LowdinOrthogonalization.inverseSqrt_posDef
- FormalChem.QuantumChemistry.LowdinOrthogonalization.overlapSqrt_sq
- FormalChem.QuantumChemistry.LowdinOrthogonalization.overlapSqrt_mul_inverseSqrt
- FormalChem.QuantumChemistry.LowdinOrthogonalization.inverseSqrt_mul_overlapSqrt
- FormalChem.QuantumChemistry.LowdinOrthogonalization.inverseSqrt_sq
- FormalChem.QuantumChemistry.LowdinOrthogonalization.overlapSqrt_unique
- FormalChem.QuantumChemistry.LowdinOrthogonalization.inverseSqrt_unique
- FormalChem.QuantumChemistry.LowdinOrthogonalization.inverseSqrt_isUnit
- FormalChem.QuantumChemistry.LowdinOrthogonalization.inverseSqrt_orthogonalizes
- FormalChem.QuantumChemistry.LowdinOrthogonalization.gram_mixOrbitals
- FormalChem.QuantumChemistry.LowdinOrthogonalization.lowdin_orthonormal
- FormalChem.QuantumChemistry.LowdinOrthogonalization.lowdin_span
- FormalChem.QuantumChemistry.LowdinOrthogonalization.lowdin_of_gram_det_pos
- FormalChem.QuantumChemistry.LowdinOrthogonalization.unitary_factor_eq
- FormalChem.QuantumChemistry.LowdinOrthogonalization.orthogonalizes_iff_unique_unitary
- FormalChem.QuantumChemistry.LowdinOrthogonalization.unitary_between
- FormalChem.QuantumChemistry.LowdinOrthogonalization.distance_trace_matrix
- FormalChem.QuantumChemistry.LowdinOrthogonalization.distance_trace
- FormalChem.QuantumChemistry.LowdinOrthogonalization.trace_overlapSqrt_unitary_lt
- FormalChem.QuantumChemistry.LowdinOrthogonalization.lowdin_distance_strict
- FormalChem.QuantumChemistry.LowdinOrthogonalization.lowdin_distance_minimal
```

### `SA-M5-W21-BellEvansPolanyi-v4`

```yaml
record_id: SA-M5-W21-BellEvansPolanyi-v4
audit_kind: catalog_entry
entry_id: M5-W21-BellEvansPolanyi
module: FormalChem/SurfaceAndCatalysis/BellEvansPolanyi.lean
watched_files:
- Chemlib/Dynamics/Flow.lean
- Chemlib/Dynamics/ScalarFlows.lean
- Chemlib/Foundations/Premises.lean
- Chemlib/Kinetics/ArrheniusLaw.lean
- Chemlib/Kinetics/MassAction.lean
- Chemlib/Kinetics/Network.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/StatisticalMechanics/BoltzmannGibbs.lean
- Chemlib/StatisticalMechanics/Equipartition.lean
- Chemlib/SurfaceAndCatalysis/ArrheniusLaw.lean
- Chemlib/SurfaceAndCatalysis/LangmuirIsotherm.lean
- Chemlib/Thermodynamics/LegendreStability.lean
- FormalChem/SurfaceAndCatalysis/AdsorptionVanHoff.lean
- FormalChem/SurfaceAndCatalysis/BellEvansPolanyi.lean
- lake-manifest.json
- lean-toolchain
audited_commit: de75f6e50398d0b103a240736233c4b238979d8b
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_with_caveats
  deepseek_v4_1_flash: verified_with_caveats
verdict: verified_with_caveats
caveats:
- Assumes an affine barrier-enthalpy law with fixed alpha and beta across a reaction family at fixed temperature, entropy,
  and prefactor ratio exp(Delta S/R); the barrier interval requires 0 < alpha < 1.
- The local diabatic BEP law uses two equal-curvature harmonic surfaces with displaced minima, neglecting electronic coupling
  and nonadiabatic rates, with a quadratic remainder away from Delta E0.
provenance:
  independent_of_author: true
  generating_model_family: gpt
  review_commit: de75f6e50398d0b103a240736233c4b238979d8b
audited_declarations_count: 23
audited_declarations:
- FormalChem.SurfaceAndCatalysis.BellEvansPolanyi.reverseBarrier_eq
- FormalChem.SurfaceAndCatalysis.BellEvansPolanyi.reverseBarrier_pos_iff
- FormalChem.SurfaceAndCatalysis.BellEvansPolanyi.barriers_under_reversal
- FormalChem.SurfaceAndCatalysis.BellEvansPolanyi.barriers_pos_iff
- FormalChem.SurfaceAndCatalysis.BellEvansPolanyi.logEquilibrium_eq
- FormalChem.SurfaceAndCatalysis.BellEvansPolanyi.rateRatio_eq_equilibriumConstant
- FormalChem.SurfaceAndCatalysis.BellEvansPolanyi.logForwardRate_affine_logEquilibrium
- FormalChem.SurfaceAndCatalysis.BellEvansPolanyi.logForwardRate_hasDerivAt_enthalpy
- FormalChem.SurfaceAndCatalysis.BellEvansPolanyi.logReverseRate_hasDerivAt_enthalpy
- FormalChem.SurfaceAndCatalysis.BellEvansPolanyi.logEquilibrium_hasDerivAt_enthalpy
- FormalChem.SurfaceAndCatalysis.BellEvansPolanyi.logEquilibrium_enthalpyOfLogEquilibrium
- FormalChem.SurfaceAndCatalysis.BellEvansPolanyi.logForwardRate_hasDerivAt_logEquilibrium
- FormalChem.SurfaceAndCatalysis.BellEvansPolanyi.logReverseRate_hasDerivAt_logEquilibrium
- FormalChem.SurfaceAndCatalysis.BellEvansPolanyi.bronstedExponent_difference
- FormalChem.SurfaceAndCatalysis.BellEvansPolanyi.logReverseRate_enthalpyOfLogReverseRate
- FormalChem.SurfaceAndCatalysis.BellEvansPolanyi.logForwardRate_hasDerivAt_logReverseRate
- FormalChem.SurfaceAndCatalysis.BellEvansPolanyi.modelAssumptions_nonempty
- FormalChem.SurfaceAndCatalysis.BellEvansPolanyi.diabaticCrossing_iff
- FormalChem.SurfaceAndCatalysis.BellEvansPolanyi.diabaticBarrier_eq_pes
- FormalChem.SurfaceAndCatalysis.BellEvansPolanyi.hammond_postulate_hasDerivAt
- FormalChem.SurfaceAndCatalysis.BellEvansPolanyi.diabaticBarrier_hasDerivAt
- FormalChem.SurfaceAndCatalysis.BellEvansPolanyi.diabaticBarrier_slope_mem_Ioo
- FormalChem.SurfaceAndCatalysis.BellEvansPolanyi.diabaticBarrier_bep_tangent_error
```

### `SA-M5-W21-CanonicalLabelling-v1`

```yaml
record_id: SA-M5-W21-CanonicalLabelling-v1
audit_kind: catalog_entry
entry_id: M5-W21-CanonicalLabelling
module: FormalChem/Structure/CanonicalLabelling.lean
watched_files:
- Chemlib/Meta/SimpSets.lean
- Chemlib/Structure/DegreeSequences.lean
- Chemlib/Structure/MolecularGraph.lean
- FormalChem/Structure/CanonicalLabelling.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 086c7b7d619e1ad06ccfa0586fdeb0467392b0fa
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  gemini_4_neon: verified_with_caveats
  gpt_6_2_astra: verified_faithful
verdict: verified_with_caveats
audited_declarations_count: 14
audited_declarations:
- FormalChem.Structure.CanonicalLabelling.ec_zero
- FormalChem.Structure.CanonicalLabelling.ec_succ
- FormalChem.Structure.CanonicalLabelling.refine_iso
- FormalChem.Structure.CanonicalLabelling.ec_iso
- FormalChem.Structure.CanonicalLabelling.colorPartition_succ_le
- FormalChem.Structure.CanonicalLabelling.numClasses_monotone
- FormalChem.Structure.CanonicalLabelling.numClasses_le_card
- FormalChem.Structure.CanonicalLabelling.numClasses_eq_iff
- FormalChem.Structure.CanonicalLabelling.stable_of_numClasses_eq
- FormalChem.Structure.CanonicalLabelling.exists_stable_round
- FormalChem.Structure.CanonicalLabelling.same_orbit_same_color
- FormalChem.Structure.CanonicalLabelling.regular_same_color
- FormalChem.Structure.CanonicalLabelling.triangleSquare_regular
- FormalChem.Structure.CanonicalLabelling.triangleSquare_counterexample
```

### `SA-M5-W21-RamanScattering-v2`

```yaml
record_id: SA-M5-W21-RamanScattering-v2
audit_kind: catalog_entry
entry_id: M5-W21-RamanScattering
module: FormalChem/SpectroscopyAndPhotochemistry/RamanScattering.lean
watched_files:
- Chemlib/Foundations/Premises.lean
- Chemlib/SpectroscopyAndPhotochemistry/VibrationalNormalModes.lean
- FormalChem/SpectroscopyAndPhotochemistry/RamanScattering.lean
- lake-manifest.json
- lean-toolchain
audited_commit: d619f4c214b7f965dafdaea574a49d9c2761f45c
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_with_caveats
  gpt_6_3_astra: verified_faithful
verdict: verified_with_caveats
audited_declarations_count: 27
audited_declarations:
- FormalChem.SpectroscopyAndPhotochemistry.RamanScattering.stokes_frequency
- FormalChem.SpectroscopyAndPhotochemistry.RamanScattering.antiStokes_frequency
- FormalChem.SpectroscopyAndPhotochemistry.RamanScattering.rayleigh_frequency
- FormalChem.SpectroscopyAndPhotochemistry.RamanScattering.raman_shift
- FormalChem.SpectroscopyAndPhotochemistry.RamanScattering.shift_independent_of_laser
- FormalChem.SpectroscopyAndPhotochemistry.RamanScattering.stokes_wavenumber_shift
- FormalChem.SpectroscopyAndPhotochemistry.RamanScattering.normal_mode_shift_sq
- FormalChem.SpectroscopyAndPhotochemistry.RamanScattering.placzek_remainder
- FormalChem.SpectroscopyAndPhotochemistry.RamanScattering.induced_dipole_sidebands
- FormalChem.SpectroscopyAndPhotochemistry.RamanScattering.sideband_nonzero_iff
- FormalChem.SpectroscopyAndPhotochemistry.RamanScattering.adjacent_coordinate_elements
- FormalChem.SpectroscopyAndPhotochemistry.RamanScattering.adjacent_polarizability_elements
- FormalChem.SpectroscopyAndPhotochemistry.RamanScattering.raman_active_iff
- FormalChem.SpectroscopyAndPhotochemistry.RamanScattering.adjacent_line_strength
- FormalChem.SpectroscopyAndPhotochemistry.RamanScattering.centrosymmetric_mutual_exclusion
- FormalChem.SpectroscopyAndPhotochemistry.RamanScattering.population_geometric
- FormalChem.SpectroscopyAndPhotochemistry.RamanScattering.population_normalized
- FormalChem.SpectroscopyAndPhotochemistry.RamanScattering.adjacent_population_ratio
- FormalChem.SpectroscopyAndPhotochemistry.RamanScattering.stokes_intensity_pos
- FormalChem.SpectroscopyAndPhotochemistry.RamanScattering.intensity_ratio
- FormalChem.SpectroscopyAndPhotochemistry.RamanScattering.matrix_element_intensity_ratio
- FormalChem.SpectroscopyAndPhotochemistry.RamanScattering.antiStokes_lt_stokes
- FormalChem.SpectroscopyAndPhotochemistry.RamanScattering.radiated_intensity_ratio
- FormalChem.SpectroscopyAndPhotochemistry.RamanScattering.intensity_ratio_strictMonoOn
- FormalChem.SpectroscopyAndPhotochemistry.RamanScattering.intensity_ratio_tendsto_zero
- FormalChem.SpectroscopyAndPhotochemistry.RamanScattering.intensity_ratio_tendsto_one
- FormalChem.SpectroscopyAndPhotochemistry.RamanScattering.modelAssumptions_nonempty
```

### `SA-M5-W21-FranckCondon-v2`

```yaml
record_id: SA-M5-W21-FranckCondon-v2
audit_kind: catalog_entry
entry_id: M5-W21-FranckCondon
module: FormalChem/SpectroscopyAndPhotochemistry/FranckCondon.lean
watched_files:
- Chemlib/SpectroscopyAndPhotochemistry/VibrationalNormalModes.lean
- FormalChem/SpectroscopyAndPhotochemistry/FranckCondon.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 895d2657a9fece609ddbc9538e61ad7b2027a695
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  gemini_4_neon: verified_faithful
  gpt_6_2_astra: verified_faithful
verdict: verified_faithful
audited_declarations_count: 23
audited_declarations:
- FormalChem.SpectroscopyAndPhotochemistry.FranckCondon.condon_factorization
- FormalChem.SpectroscopyAndPhotochemistry.FranckCondon.condon_probability
- FormalChem.SpectroscopyAndPhotochemistry.FranckCondon.factor_sum_rule
- FormalChem.SpectroscopyAndPhotochemistry.FranckCondon.displacement_sq
- FormalChem.SpectroscopyAndPhotochemistry.FranckCondon.huangRhys_nonneg
- FormalChem.SpectroscopyAndPhotochemistry.FranckCondon.ladderCoeff_eq
- FormalChem.SpectroscopyAndPhotochemistry.FranckCondon.displacedVacuum_norm
- FormalChem.SpectroscopyAndPhotochemistry.FranckCondon.displacedVacuum_coeff
- FormalChem.SpectroscopyAndPhotochemistry.FranckCondon.displacedVacuum_lowering
- FormalChem.SpectroscopyAndPhotochemistry.FranckCondon.numberState_norm
- FormalChem.SpectroscopyAndPhotochemistry.FranckCondon.numberState_eigenenergy
- FormalChem.SpectroscopyAndPhotochemistry.FranckCondon.initialLowering_eq
- FormalChem.SpectroscopyAndPhotochemistry.FranckCondon.initialLowering_vacuum
- FormalChem.SpectroscopyAndPhotochemistry.FranckCondon.displaced_oscillator_poisson
- FormalChem.SpectroscopyAndPhotochemistry.FranckCondon.groundFactor_sum
- FormalChem.SpectroscopyAndPhotochemistry.FranckCondon.groundFactor_mean
- FormalChem.SpectroscopyAndPhotochemistry.FranckCondon.groundFactor_variance
- FormalChem.SpectroscopyAndPhotochemistry.FranckCondon.mode_iff
- FormalChem.SpectroscopyAndPhotochemistry.FranckCondon.floor_is_mode
- FormalChem.SpectroscopyAndPhotochemistry.FranckCondon.integer_modes
- FormalChem.SpectroscopyAndPhotochemistry.FranckCondon.vertical_energy
- FormalChem.SpectroscopyAndPhotochemistry.FranckCondon.vertical_turning_radius
- FormalChem.SpectroscopyAndPhotochemistry.FranckCondon.modal_turning_radius_bound
```

### `SA-M5-W21-CarnotTheorems-v1`

```yaml
record_id: SA-M5-W21-CarnotTheorems-v1
audit_kind: catalog_entry
entry_id: M5-W21-CarnotTheorems
module: FormalChem/Thermodynamics/CarnotTheorems.lean
watched_files:
- FormalChem/Thermodynamics/CarnotTheorems.lean
- FormalChem/Thermodynamics/FirstLawCycle.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 086c7b7d619e1ad06ccfa0586fdeb0467392b0fa
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  gemini_4_neon: verified_with_caveats
  gpt_6_2_astra: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 23
audited_declarations:
- FormalChem.Thermodynamics.CarnotTheorems.entropyProduction_nonneg
- FormalChem.Thermodynamics.CarnotTheorems.entropy_balance
- FormalChem.Thermodynamics.CarnotTheorems.work_eq_net_heat
- FormalChem.Thermodynamics.CarnotTheorems.efficiency_decomposition
- FormalChem.Thermodynamics.CarnotTheorems.efficiency_le_carnot
- FormalChem.Thermodynamics.CarnotTheorems.work_le_carnot
- FormalChem.Thermodynamics.CarnotTheorems.rejectedHeat_pos
- FormalChem.Thermodynamics.CarnotTheorems.efficiency_lt_one
- FormalChem.Thermodynamics.CarnotTheorems.efficiency_eq_carnot_iff
- FormalChem.Thermodynamics.CarnotTheorems.efficiency_lt_carnot_iff
- FormalChem.Thermodynamics.CarnotTheorems.reversible_efficiencies_eq
- FormalChem.Thermodynamics.CarnotTheorems.refrigerator_work_pos
- FormalChem.Thermodynamics.CarnotTheorems.refrigeratorCOP_le_carnot
- FormalChem.Thermodynamics.CarnotTheorems.heatPumpCOP_le_carnot
- FormalChem.Thermodynamics.CarnotTheorems.carnot_strictMonoOn_hot
- FormalChem.Thermodynamics.CarnotTheorems.carnot_strictAnti_cold
- FormalChem.Thermodynamics.CarnotTheorems.carnot_hasDerivAt_hot
- FormalChem.Thermodynamics.CarnotTheorems.carnot_hasDerivAt_cold
- FormalChem.Thermodynamics.CarnotTheorems.carnot_deriv_hot_pos
- FormalChem.Thermodynamics.CarnotTheorems.carnot_deriv_cold_neg
- FormalChem.Thermodynamics.CarnotTheorems.carnot_tendsto_hot_atTop
- FormalChem.Thermodynamics.CarnotTheorems.carnot_tendsto_cold_zero_right
- FormalChem.Thermodynamics.CarnotTheorems.exists_reversible_carnot_cycle
```

### `SA-M5-W21-TransientDiffusion-v2`

```yaml
record_id: SA-M5-W21-TransientDiffusion-v2
audit_kind: catalog_entry
entry_id: M5-W21-TransientDiffusion
module: FormalChem/EnvironmentalAndGeochemistry/TransientDiffusion.lean
watched_files:
- Chemlib/ChemicalEngineering/FickDiffusion.lean
- Chemlib/ChemicalEngineering/Transport.lean
- Chemlib/Foundations/Premises.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/Thermodynamics/ChemicalEquilibrium.lean
- Chemlib/Thermodynamics/ChemicalPotential.lean
- Chemlib/Thermodynamics/GibbsHelmholtz.lean
- Chemlib/Thermodynamics/MaxwellRelations.lean
- FormalChem/EnvironmentalAndGeochemistry/TransientDiffusion.lean
- lake-manifest.json
- lean-toolchain
audited_commit: e883850d8250613acd4739dcafac80f76fbf6a98
scope: Wave A boilerplate ModelAssumptions retirement full-module dual-blind re-audit (23 declarations)
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_faithful
  deepseek_v4_1_flash: verified_with_caveats
verdict: verified_with_caveats
caveats:
- One-dimensional instantaneous planar point release on an infinite homogeneous domain with constant diffusivity, excluding
  advection, boundaries, chemical reaction, and sorption; physical interpretation requires positive M, D, and t.
provenance:
  independent_of_author: true
  review_commit: e883850d8250613acd4739dcafac80f76fbf6a98
audited_declarations_count: 23
audited_declarations:
- FormalChem.EnvironmentalAndGeochemistry.TransientDiffusion.concentration_pos
- FormalChem.EnvironmentalAndGeochemistry.TransientDiffusion.hasDerivAt_space
- FormalChem.EnvironmentalAndGeochemistry.TransientDiffusion.hasDerivAt_time
- FormalChem.EnvironmentalAndGeochemistry.TransientDiffusion.hasDerivAt_space_second
- FormalChem.EnvironmentalAndGeochemistry.TransientDiffusion.diffusion_equation
- FormalChem.EnvironmentalAndGeochemistry.TransientDiffusion.slabFlux_tendsto
- FormalChem.EnvironmentalAndGeochemistry.TransientDiffusion.mass_conservation
- FormalChem.EnvironmentalAndGeochemistry.TransientDiffusion.first_moment
- FormalChem.EnvironmentalAndGeochemistry.TransientDiffusion.second_moment
- FormalChem.EnvironmentalAndGeochemistry.TransientDiffusion.variance_growth
- FormalChem.EnvironmentalAndGeochemistry.TransientDiffusion.concentration_origin
- FormalChem.EnvironmentalAndGeochemistry.TransientDiffusion.tendsto_origin
- FormalChem.EnvironmentalAndGeochemistry.TransientDiffusion.tendsto_off_origin
- FormalChem.EnvironmentalAndGeochemistry.TransientDiffusion.tendsto_local_mass
- FormalChem.EnvironmentalAndGeochemistry.TransientDiffusion.peakTime_pos
- FormalChem.EnvironmentalAndGeochemistry.TransientDiffusion.time_deriv_pos
- FormalChem.EnvironmentalAndGeochemistry.TransientDiffusion.time_deriv_zero_iff
- FormalChem.EnvironmentalAndGeochemistry.TransientDiffusion.time_deriv_neg
- FormalChem.EnvironmentalAndGeochemistry.TransientDiffusion.strictMonoOn_before_peak
- FormalChem.EnvironmentalAndGeochemistry.TransientDiffusion.strictAntiOn_after_peak
- FormalChem.EnvironmentalAndGeochemistry.TransientDiffusion.unique_peak
- FormalChem.EnvironmentalAndGeochemistry.TransientDiffusion.peak_height
- FormalChem.EnvironmentalAndGeochemistry.TransientDiffusion.tendsto_at_infty
```

### `SA-M5-W21-PlanckRadiation-v3`

```yaml
record_id: SA-M5-W21-PlanckRadiation-v3
audit_kind: catalog_entry
entry_id: M5-W21-PlanckRadiation
module: FormalChem/StatisticalMechanics/PlanckRadiation.lean
watched_files:
- Chemlib/Meta/SimpSets.lean
- Chemlib/StatisticalMechanics/BoltzmannGibbs.lean
- Chemlib/StatisticalMechanics/HarmonicOscillatorEnsemble.lean
- Chemlib/StatisticalMechanics/MicrocanonicalEnsemble.lean
- FormalChem/StatisticalMechanics/PlanckRadiation.lean
- lake-manifest.json
- lean-toolchain
audited_commit: de75f6e50398d0b103a240736233c4b238979d8b
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_with_caveats
  deepseek_v4_1_flash: verified_with_caveats
verdict: verified_with_caveats
caveats:
- Ideal blackbody cavity thermodynamics with continuum mode density 8*pi*nu^2/c^3, zero photon chemical potential, subtracted
  ground-state energy, and isotropic flux; finite-size corrections and interactions are excluded.
- planck_spectrum, spectral_scaling, and totalDensity_scaling omit c > 0 and hold at c = 0 only via Lean's totalized division;
  physical scope requires positive h, k, c, T.
provenance:
  independent_of_author: true
  generating_model_family: gpt
  review_commit: de75f6e50398d0b103a240736233c4b238979d8b
audited_declarations_count: 28
audited_declarations:
- FormalChem.StatisticalMechanics.PlanckRadiation.partition_eq
- FormalChem.StatisticalMechanics.PlanckRadiation.polarization_pair_partition
- FormalChem.StatisticalMechanics.PlanckRadiation.occupation_eq
- FormalChem.StatisticalMechanics.PlanckRadiation.occupation_pos
- FormalChem.StatisticalMechanics.PlanckRadiation.occupation_eq_log_deriv
- FormalChem.StatisticalMechanics.PlanckRadiation.rayleigh_jeans_limit
- FormalChem.StatisticalMechanics.PlanckRadiation.wien_tail
- FormalChem.StatisticalMechanics.PlanckRadiation.planck_spectrum
- FormalChem.StatisticalMechanics.PlanckRadiation.spectral_scaling
- FormalChem.StatisticalMechanics.PlanckRadiation.profile_hasDerivAt
- FormalChem.StatisticalMechanics.PlanckRadiation.wien_root_bounds
- FormalChem.StatisticalMechanics.PlanckRadiation.wien_equation
- FormalChem.StatisticalMechanics.PlanckRadiation.wien_equation_exp_neg
- FormalChem.StatisticalMechanics.PlanckRadiation.wien_equation_iff
- FormalChem.StatisticalMechanics.PlanckRadiation.profile_increases
- FormalChem.StatisticalMechanics.PlanckRadiation.profile_decreases
- FormalChem.StatisticalMechanics.PlanckRadiation.profile_strict_max
- FormalChem.StatisticalMechanics.PlanckRadiation.peakFrequency_strictMono
- FormalChem.StatisticalMechanics.PlanckRadiation.spectrum_strict_max
- FormalChem.StatisticalMechanics.PlanckRadiation.bose_kernel_series
- FormalChem.StatisticalMechanics.PlanckRadiation.integral_cubic_exp
- FormalChem.StatisticalMechanics.PlanckRadiation.profile_integral_series
- FormalChem.StatisticalMechanics.PlanckRadiation.profile_integral
- FormalChem.StatisticalMechanics.PlanckRadiation.profile_integral_zeta
- FormalChem.StatisticalMechanics.PlanckRadiation.totalDensity_scaling
- FormalChem.StatisticalMechanics.PlanckRadiation.stefan_boltzmann_density
- FormalChem.StatisticalMechanics.PlanckRadiation.flux_eq_quarter
- FormalChem.StatisticalMechanics.PlanckRadiation.stefan_boltzmann_flux
```

### `SA-M5-W21-ColligativeProperties-v2`

```yaml
record_id: SA-M5-W21-ColligativeProperties-v2
audit_kind: catalog_entry
entry_id: M5-W21-ColligativeProperties
module: FormalChem/Thermodynamics/ColligativeProperties.lean
watched_files:
- Chemlib/Foundations/Premises.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/Thermodynamics/ActivityCoefficients.lean
- Chemlib/Thermodynamics/ChemicalEquilibrium.lean
- Chemlib/Thermodynamics/ChemicalPotential.lean
- Chemlib/Thermodynamics/GibbsDuhem.lean
- Chemlib/Thermodynamics/GibbsHelmholtz.lean
- Chemlib/Thermodynamics/IdealSolutionMixing.lean
- Chemlib/Thermodynamics/MaxwellRelations.lean
- Chemlib/Thermodynamics/OpenThermodynamics.lean
- FormalChem/Thermodynamics/ColligativeProperties.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 58ddca3855e2df463bd864c4e728633019508e4e
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  gemini_4_neon: verified_with_caveats
  gpt_6_2_astra: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 25
audited_declarations:
- FormalChem.Thermodynamics.ColligativeProperties.idealSolventPotential
- FormalChem.Thermodynamics.ColligativeProperties.soluteFraction_molality
- FormalChem.Thermodynamics.ColligativeProperties.molality_soluteFraction
- FormalChem.Thermodynamics.ColligativeProperties.membraneEquilibrium_iff
- FormalChem.Thermodynamics.ColligativeProperties.osmoticPressure_pos
- FormalChem.Thermodynamics.ColligativeProperties.osmoticPressure_strictMonoOn
- FormalChem.Thermodynamics.ColligativeProperties.osmoticPressure_strictConvexOn
- FormalChem.Thermodynamics.ColligativeProperties.osmoticPressure_lowerBound
- FormalChem.Thermodynamics.ColligativeProperties.vanTHoff_hasDerivAt
- FormalChem.Thermodynamics.ColligativeProperties.vanTHoff_tendsto
- FormalChem.Thermodynamics.ColligativeProperties.boilingEquilibrium_iff
- FormalChem.Thermodynamics.ColligativeProperties.freezingEquilibrium_iff
- FormalChem.Thermodynamics.ColligativeProperties.boilingPoint_pos_iff
- FormalChem.Thermodynamics.ColligativeProperties.boilingEquilibrium_existsUnique_iff
- FormalChem.Thermodynamics.ColligativeProperties.boilingPoint_exact
- FormalChem.Thermodynamics.ColligativeProperties.freezingPoint_exact
- FormalChem.Thermodynamics.ColligativeProperties.freezingEquilibrium_existsUnique
- FormalChem.Thermodynamics.ColligativeProperties.ebullioscopicConstant_pos
- FormalChem.Thermodynamics.ColligativeProperties.cryoscopicConstant_pos
- FormalChem.Thermodynamics.ColligativeProperties.boilingElevation_hasDerivAt
- FormalChem.Thermodynamics.ColligativeProperties.boilingPoint_eventually_pos
- FormalChem.Thermodynamics.ColligativeProperties.boilingElevation_tendsto
- FormalChem.Thermodynamics.ColligativeProperties.freezingDepression_hasDerivAt
- FormalChem.Thermodynamics.ColligativeProperties.freezingDepression_tendsto
- FormalChem.Thermodynamics.ColligativeProperties.shifts_eq_of_molality_eq
```

### `SA-M5-W21-TwoLevelRabi-v2`

```yaml
record_id: SA-M5-W21-TwoLevelRabi-v2
audit_kind: catalog_entry
entry_id: M5-W21-TwoLevelRabi
module: FormalChem/SpectroscopyAndPhotochemistry/TwoLevelRabi.lean
watched_files:
- Chemlib/Foundations/Premises.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/SpectroscopyAndPhotochemistry/EinsteinCoefficients.lean
- Chemlib/StatisticalMechanics/BoltzmannGibbs.lean
- Chemlib/StatisticalMechanics/HarmonicOscillatorEnsemble.lean
- FormalChem/SpectroscopyAndPhotochemistry/TwoLevelRabi.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 58ddca3855e2df463bd864c4e728633019508e4e
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  gemini_4_neon: verified_faithful
  gpt_6_2_astra: verified_faithful
verdict: verified_faithful
audited_declarations_count: 21
audited_declarations:
- FormalChem.SpectroscopyAndPhotochemistry.TwoLevelRabi.hamiltonian_isHermitian
- FormalChem.SpectroscopyAndPhotochemistry.TwoLevelRabi.totalProbability_hasDerivAt
- FormalChem.SpectroscopyAndPhotochemistry.TwoLevelRabi.totalProbability_conserved
- FormalChem.SpectroscopyAndPhotochemistry.TwoLevelRabi.totalProbability_eq_one_of_normalized
- FormalChem.SpectroscopyAndPhotochemistry.TwoLevelRabi.totalProbability_eq_one
- FormalChem.SpectroscopyAndPhotochemistry.TwoLevelRabi.solution_unique
- FormalChem.SpectroscopyAndPhotochemistry.TwoLevelRabi.rabiState_groundIVP
- FormalChem.SpectroscopyAndPhotochemistry.TwoLevelRabi.groundIVP_iff_eq_rabiState
- FormalChem.SpectroscopyAndPhotochemistry.TwoLevelRabi.excitedPopulation_eq
- FormalChem.SpectroscopyAndPhotochemistry.TwoLevelRabi.resonance_frequency
- FormalChem.SpectroscopyAndPhotochemistry.TwoLevelRabi.resonance_population
- FormalChem.SpectroscopyAndPhotochemistry.TwoLevelRabi.resonance_pulses
- FormalChem.SpectroscopyAndPhotochemistry.TwoLevelRabi.resonance_maximum
- FormalChem.SpectroscopyAndPhotochemistry.TwoLevelRabi.amplitude_eq_ratio_sq
- FormalChem.SpectroscopyAndPhotochemistry.TwoLevelRabi.frequency_lt_of_abs_detuning_lt
- FormalChem.SpectroscopyAndPhotochemistry.TwoLevelRabi.amplitude_lt_of_abs_detuning_lt
- FormalChem.SpectroscopyAndPhotochemistry.TwoLevelRabi.off_resonance_bounds
- FormalChem.SpectroscopyAndPhotochemistry.TwoLevelRabi.amplitude_at_half_width
- FormalChem.SpectroscopyAndPhotochemistry.TwoLevelRabi.population_envelope
- FormalChem.SpectroscopyAndPhotochemistry.TwoLevelRabi.detuned_maximum
- FormalChem.SpectroscopyAndPhotochemistry.TwoLevelRabi.full_inversion_iff_resonant_laser
```

### `SA-M5-W21-SlaterCondonRules-v1`

```yaml
record_id: SA-M5-W21-SlaterCondonRules-v1
audit_kind: catalog_entry
entry_id: M5-W21-SlaterCondonRules
module: FormalChem/QuantumChemistry/SlaterCondonRules.lean
watched_files:
- Chemlib/QuantumChemistry/DeterminantExpansion.lean
- Chemlib/QuantumChemistry/SlaterDeterminant.lean
- Chemlib/QuantumChemistry/SpinHalf.lean
- FormalChem/QuantumChemistry/SlaterCondonRules.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 086c7b7d619e1ad06ccfa0586fdeb0467392b0fa
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  gemini_4_neon: verified_with_caveats
  gpt_6_2_astra: verified_faithful
verdict: verified_with_caveats
audited_declarations_count: 17
audited_declarations:
- FormalChem.QuantumChemistry.SlaterCondonRules.overlap_eq_amplitude
- FormalChem.QuantumChemistry.SlaterCondonRules.overlap_eq_slater_inner
- FormalChem.QuantumChemistry.SlaterCondonRules.hamiltonian_permutation
- FormalChem.QuantumChemistry.SlaterCondonRules.overlap_electron_permutation
- FormalChem.QuantumChemistry.SlaterCondonRules.overlap_double_expansion
- FormalChem.QuantumChemistry.SlaterCondonRules.diagonal_oneBody
- FormalChem.QuantumChemistry.SlaterCondonRules.diagonal_twoBody
- FormalChem.QuantumChemistry.SlaterCondonRules.diagonal_twoBody_distinct
- FormalChem.QuantumChemistry.SlaterCondonRules.diagonal_hamiltonian
- FormalChem.QuantumChemistry.SlaterCondonRules.aligned_single
- FormalChem.QuantumChemistry.SlaterCondonRules.single_oneBody
- FormalChem.QuantumChemistry.SlaterCondonRules.single_twoBody
- FormalChem.QuantumChemistry.SlaterCondonRules.single_twoBody_common
- FormalChem.QuantumChemistry.SlaterCondonRules.single_hamiltonian
- FormalChem.QuantumChemistry.SlaterCondonRules.double_oneBody
- FormalChem.QuantumChemistry.SlaterCondonRules.double_twoBody
- FormalChem.QuantumChemistry.SlaterCondonRules.more_than_two_vanish
```

### `SA-M5-W21-StructureFactor-v1`

```yaml
record_id: SA-M5-W21-StructureFactor-v1
audit_kind: catalog_entry
entry_id: M5-W21-StructureFactor
module: FormalChem/StatisticalMechanics/StructureFactor.lean
watched_files:
- Chemlib/Foundations/Premises.lean
- Chemlib/StatisticalMechanics/MicrocanonicalEnsemble.lean
- FormalChem/StatisticalMechanics/StructureFactor.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 086c7b7d619e1ad06ccfa0586fdeb0467392b0fa
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  gemini_4_neon: verified_with_caveats
  gpt_6_2_astra: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 28
audited_declarations:
- FormalChem.StatisticalMechanics.StructureFactor.structureFactor_eq_integral
- FormalChem.StatisticalMechanics.StructureFactor.structureFactor_fourier
- FormalChem.StatisticalMechanics.StructureFactor.structureFactor_even
- FormalChem.StatisticalMechanics.StructureFactor.structureFactor_real
- FormalChem.StatisticalMechanics.StructureFactor.structureFactor_idealGas
- FormalChem.StatisticalMechanics.StructureFactor.structureFactor_zero
- FormalChem.StatisticalMechanics.StructureFactor.structureFactor_tendsto_zeroWave
- FormalChem.StatisticalMechanics.StructureFactor.structureFactor_highWave
- FormalChem.StatisticalMechanics.StructureFactor.structureFactor_of_norm_tendsto_atTop
- FormalChem.StatisticalMechanics.StructureFactor.pairDistribution_tendsto_one
- FormalChem.StatisticalMechanics.StructureFactor.pairDistribution_of_cluster
- FormalChem.StatisticalMechanics.StructureFactor.pairDistribution_of_monotone_tail
- FormalChem.StatisticalMechanics.StructureFactor.canonical_from_shells
- FormalChem.StatisticalMechanics.StructureFactor.grandPartition_eq_tsum
- FormalChem.StatisticalMechanics.StructureFactor.grandPartition_from_shells
- FormalChem.StatisticalMechanics.StructureFactor.log_grandPartition_hasDerivAt
- FormalChem.StatisticalMechanics.StructureFactor.meanNumber_hasDerivAt
- FormalChem.StatisticalMechanics.StructureFactor.log_grandPartition_secondDeriv
- FormalChem.StatisticalMechanics.StructureFactor.fluctuation_response
- FormalChem.StatisticalMechanics.StructureFactor.compressibility_sum_rule
- FormalChem.StatisticalMechanics.StructureFactor.compressibility_limit
- FormalChem.StatisticalMechanics.StructureFactor.zeroWave_pos
- FormalChem.StatisticalMechanics.StructureFactor.ideal_compressibility
- FormalChem.StatisticalMechanics.StructureFactor.radial_integrable_iff
- FormalChem.StatisticalMechanics.StructureFactor.structureFactor_spherical
- FormalChem.StatisticalMechanics.StructureFactor.yukawa_decorrelation
- FormalChem.StatisticalMechanics.StructureFactor.yukawa_structureFactor
- FormalChem.StatisticalMechanics.StructureFactor.modelAssumptions_nonempty
```

### `SA-M5-W21-AlkaneIsomers-v3`

```yaml
record_id: SA-M5-W21-AlkaneIsomers-v3
audit_kind: catalog_entry
entry_id: M5-W21-AlkaneIsomers
module: FormalChem/Structure/AlkaneIsomers.lean
watched_files:
- Chemlib/Structure/BurnsideOrbits.lean
- Chemlib/Structure/PolyaEnumeration.lean
- FormalChem/Structure/AlkaneIsomers.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 4ce8dafb9fad8911cfc3489771ccb0750e7d786c
scope: v0.14.0 namespace migration and full-module dual-blind semantic audit
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_with_caveats
  kimi_k3_1_pro: verified_with_caveats
verdict: verified_with_caveats
caveats:
- The enumeration counts unlabelled topological carbon skeletons of maximum degree four with implicit hydrogens; stereoisomers,
  conformers, isotopes, heteroatom substitution, and three-dimensional geometry are not modelled.
- The recursive species and Pólya–Otter recurrence are formal combinatorial constructions; a bijection with isomorphism classes
  of unrooted simple-graph carbon trees is outside the proved declarations of this module.
provenance:
  independent_of_author: true
  review_commit: 4ce8dafb9fad8911cfc3489771ccb0750e7d786c
audited_declarations_count: 18
audited_declarations:
- FormalChem.Structure.AlkaneIsomers.cycle_sum_two
- FormalChem.Structure.AlkaneIsomers.cycle_sum_three
- FormalChem.Structure.AlkaneIsomers.cycle_sum_four
- FormalChem.Structure.AlkaneIsomers.graded_burnside
- FormalChem.Structure.AlkaneIsomers.cycleCoeff_eq_coeff
- FormalChem.Structure.AlkaneIsomers.radical_zero
- FormalChem.Structure.AlkaneIsomers.radical_recurrence
- FormalChem.Structure.AlkaneIsomers.radical_divisibility
- FormalChem.Structure.AlkaneIsomers.radical_initial
- FormalChem.Structure.AlkaneIsomers.card_planted
- FormalChem.Structure.AlkaneIsomers.vertex_recurrence
- FormalChem.Structure.AlkaneIsomers.edge_recurrence
- FormalChem.Structure.AlkaneIsomers.symmetry_recurrence
- FormalChem.Structure.AlkaneIsomers.alkane_initial
- FormalChem.Structure.AlkaneIsomers.center_dissimilarity
- FormalChem.Structure.AlkaneIsomers.height_stabilizes
- FormalChem.Structure.AlkaneIsomers.alkane_eq_center_coeff
- FormalChem.Structure.AlkaneIsomers.alkane_nonneg
```

### `SA-M5-W21-StochasticSimulation-v2`

```yaml
record_id: SA-M5-W21-StochasticSimulation-v2
audit_kind: catalog_entry
entry_id: M5-W21-StochasticSimulation
module: FormalChem/Kinetics/StochasticSimulation.lean
watched_files:
- Chemlib/Kinetics/ArrheniusLaw.lean
- Chemlib/Kinetics/FirstOrderRateLaws.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/StatisticalMechanics/Equipartition.lean
- FormalChem/Kinetics/StochasticSimulation.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 895d2657a9fece609ddbc9538e61ad7b2027a695
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  gemini_4_neon: verified_with_caveats
  gpt_6_2_astra: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 41
audited_declarations:
- FormalChem.Kinetics.StochasticSimulation.weights_sum
- FormalChem.Kinetics.StochasticSimulation.inactive_weight
- FormalChem.Kinetics.StochasticSimulation.product_survival
- FormalChem.Kinetics.StochasticSimulation.survival_rate_law
- FormalChem.Kinetics.StochasticSimulation.waiting_density
- FormalChem.Kinetics.StochasticSimulation.mean_wait
- FormalChem.Kinetics.StochasticSimulation.noFiring_probability
- FormalChem.Kinetics.StochasticSimulation.race_joint_law
- FormalChem.Kinetics.StochasticSimulation.winner_probability
- FormalChem.Kinetics.StochasticSimulation.race_independent
- FormalChem.Kinetics.StochasticSimulation.nextTime_law
- FormalChem.Kinetics.StochasticSimulation.nextTime_is_minimum
- FormalChem.Kinetics.StochasticSimulation.joint_density_factorization
- FormalChem.Kinetics.StochasticSimulation.race_joint_density
- FormalChem.Kinetics.StochasticSimulation.exponential_mean
- FormalChem.Kinetics.StochasticSimulation.nextTime_mean
- FormalChem.Kinetics.StochasticSimulation.uniform_channel
- FormalChem.Kinetics.StochasticSimulation.uniform_wait
- FormalChem.Kinetics.StochasticSimulation.direct_method_rectangle
- FormalChem.Kinetics.StochasticSimulation.channelBin_unique
- FormalChem.Kinetics.StochasticSimulation.inverse_wait_law
- FormalChem.Kinetics.StochasticSimulation.direct_eq_race
- FormalChem.Kinetics.StochasticSimulation.generator_off_diagonal
- FormalChem.Kinetics.StochasticSimulation.generator_row_sum
- FormalChem.Kinetics.StochasticSimulation.generator_diagonal
- FormalChem.Kinetics.StochasticSimulation.firstJump_normalized
- FormalChem.Kinetics.StochasticSimulation.firstJump_iff_transition
- FormalChem.Kinetics.StochasticSimulation.firstJump_iff_forward
- FormalChem.Kinetics.StochasticSimulation.cme_derivative
- FormalChem.Kinetics.StochasticSimulation.cme_unique
- FormalChem.Kinetics.StochasticSimulation.cme_from_state
- FormalChem.Kinetics.StochasticSimulation.renewStep_uniform_draws
- FormalChem.Kinetics.StochasticSimulation.transition_firstJump
- FormalChem.Kinetics.StochasticSimulation.finiteHistories_converge
- FormalChem.Kinetics.StochasticSimulation.transition_nonneg
- FormalChem.Kinetics.StochasticSimulation.transition_row_sum
- FormalChem.Kinetics.StochasticSimulation.empirical_moments
- FormalChem.Kinetics.StochasticSimulation.empirical_chebyshev
- FormalChem.Kinetics.StochasticSimulation.empirical_convergence
- FormalChem.Kinetics.StochasticSimulation.gillespie_empirical_moments
- FormalChem.Kinetics.StochasticSimulation.gillespie_empirical_limit
```

### `SA-M5-W21-HartmanGrobman-v2`

```yaml
record_id: SA-M5-W21-HartmanGrobman-v2
audit_kind: catalog_entry
entry_id: M5-W21-HartmanGrobman
module: FormalChem/Dynamics/HartmanGrobman.lean
watched_files:
- Chemlib/Dynamics/Flow.lean
- Chemlib/Dynamics/LinearSystems.lean
- Chemlib/Kinetics/MassAction.lean
- Chemlib/Kinetics/Network.lean
- Chemlib/Meta/SimpSets.lean
- FormalChem/Dynamics/HartmanGrobman.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 895d2657a9fece609ddbc9538e61ad7b2027a695
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  gemini_4_neon: verified_with_caveats
  gpt_6_2_astra: verified_faithful
verdict: verified_with_caveats
audited_declarations_count: 19
audited_declarations:
- FormalChem.Dynamics.HartmanGrobman.Conjugates.symm
- FormalChem.Dynamics.HartmanGrobman.Conjugates.trans
- FormalChem.Dynamics.HartmanGrobman.Conjugates.image_orbit
- FormalChem.Dynamics.HartmanGrobman.Conjugates.equilibrium_iff
- FormalChem.Dynamics.HartmanGrobman.Conjugates.returnTime_iff
- FormalChem.Dynamics.HartmanGrobman.Conjugates.leastPeriod_iff
- FormalChem.Dynamics.HartmanGrobman.Conjugates.positiveElapsedTime
- FormalChem.Dynamics.HartmanGrobman.Conjugates.image_limitSet
- FormalChem.Dynamics.HartmanGrobman.conjugate_scalarDecay
- FormalChem.Dynamics.HartmanGrobman.conjugate_of_contracts
- FormalChem.Dynamics.HartmanGrobman.conjugate_of_split_dimensions
- FormalChem.Dynamics.HartmanGrobman.existsUnique_bounded_semiconjugacy
- FormalChem.Dynamics.HartmanGrobman.discrete_conjugacy
- FormalChem.Dynamics.HartmanGrobman.discrete_conjugacy_of_small_lipschitz
- FormalChem.Dynamics.HartmanGrobman.flow_conjugacy
- FormalChem.Dynamics.HartmanGrobman.bounded_cutoff
- FormalChem.Dynamics.HartmanGrobman.noninjective_perturbation
- FormalChem.Dynamics.HartmanGrobman.local_discrete_conjugacy
- FormalChem.Dynamics.HartmanGrobman.local_flow_conjugacy
```

### `SA-M5-W22-ValenceConstraints-v2`

```yaml
record_id: SA-M5-W22-ValenceConstraints-v2
audit_kind: catalog_entry
entry_id: M5-W22-ValenceConstraints
module: FormalChem/Structure/ValenceConstraints.lean
watched_files:
- Chemlib/Foundations/Premises.lean
- Chemlib/Foundations/Stoichiometry.lean
- Chemlib/Kinetics/MassAction.lean
- Chemlib/Kinetics/Network.lean
- Chemlib/Kinetics/StoichCore.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/Structure/ChemicalGraph.lean
- Chemlib/Structure/DegreeSequences.lean
- Chemlib/Structure/MolecularGraph.lean
- Chemlib/Thermodynamics/ChemicalEquilibrium.lean
- Chemlib/Thermodynamics/ChemicalPotential.lean
- Chemlib/Thermodynamics/GibbsHelmholtz.lean
- Chemlib/Thermodynamics/MaxwellRelations.lean
- Chemlib/Thermodynamics/OpenThermodynamics.lean
- FormalChem/Structure/ValenceConstraints.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 5348b08ea193f06f3853b4ed4d70269bb7d39120
scope: chemlib_v080_adoption_dual_blind_audit
derived_status: fresh
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_with_caveats
  kimi_k3_1_pro: verified_with_caveats
verdict: verified_with_caveats
caveats:
- The local valence model enforces fixed neutral integer valence caps (C=4, N=3, O=2, X=1) on finite simple heavy-atom skeletons
  and excludes electronic structure, radicals, hypervalence, and charge-dependent valence adjustments.
- The bond-order bridges (totalBondOrder_eq_degreeSequence_of_single, excessBondOrder_eq_zero_of_single, implicitHydrogens_eq_chemlib_of_single)
  require every edge to have bond order one and do not establish analogous equalities for multiple bonds.
- degreeOfUnsaturation_eq_rank_add_excess is an arithmetic identity valid without connectivity, while interpreting E + 1 -
  V as independent cycle rank still requires connected-skeleton hypotheses.
provenance:
  independent_of_author: true
  review_commit: 5348b08ea193f06f3853b4ed4d70269bb7d39120
audited_declarations_count: 23
audited_declarations:
- FormalChem.Structure.ValenceConstraints.handshaking
- FormalChem.Structure.ValenceConstraints.carbon_maxDegree_le_four
- FormalChem.Structure.ValenceConstraints.valence_balance
- FormalChem.Structure.ValenceConstraints.implicitHydrogens_eq
- FormalChem.Structure.ValenceConstraints.carbon_edge_bound
- FormalChem.Structure.ValenceConstraints.carbon_hydrogens_even
- FormalChem.Structure.ValenceConstraints.tree_edge_count
- FormalChem.Structure.ValenceConstraints.alkane_formula
- FormalChem.Structure.ValenceConstraints.connected_vertex_bound
- FormalChem.Structure.ValenceConstraints.connectedCycleRank_eq_cycleRank
- FormalChem.Structure.ValenceConstraints.connectedCycleRank_zero_iff_tree
- FormalChem.Structure.ValenceConstraints.carbon_hydrogens_add_twice_rank
- FormalChem.Structure.ValenceConstraints.carbon_hydrogens_of_rank
- FormalChem.Structure.ValenceConstraints.sum_incidentExcess
- FormalChem.Structure.ValenceConstraints.organic_formula_balance
- FormalChem.Structure.ValenceConstraints.twice_dbe_eq
- FormalChem.Structure.ValenceConstraints.nitrogen_rule
- FormalChem.Structure.ValenceConstraints.modelAssumptions_nonempty
- FormalChem.Structure.ValenceConstraints.organicModelAssumptions_nonempty
- FormalChem.Structure.ValenceConstraints.totalBondOrder_eq_degreeSequence_of_single
- FormalChem.Structure.ValenceConstraints.excessBondOrder_eq_zero_of_single
- FormalChem.Structure.ValenceConstraints.implicitHydrogens_eq_chemlib_of_single
- FormalChem.Structure.ValenceConstraints.degreeOfUnsaturation_eq_rank_add_excess
```

### `SA-M5-W22-ParallelReactions-v1`

```yaml
record_id: SA-M5-W22-ParallelReactions-v1
audit_kind: catalog_entry
entry_id: M5-W22-ParallelReactions
module: FormalChem/Kinetics/ParallelReactions.lean
watched_files:
- Chemlib/Kinetics/ArrheniusLaw.lean
- Chemlib/Kinetics/FirstOrderRateLaws.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/StatisticalMechanics/Equipartition.lean
- FormalChem/Kinetics/ParallelReactions.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 086c7b7d619e1ad06ccfa0586fdeb0467392b0fa
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  gemini_4_neon: verified_faithful
  gpt_6_2_astra: verified_faithful
verdict: verified_faithful
audited_declarations_count: 15
audited_declarations:
- FormalChem.Kinetics.ParallelReactions.totalRate_pos
- FormalChem.Kinetics.ParallelReactions.mass_conservation
- FormalChem.Kinetics.ParallelReactions.reactant_trajectory
- FormalChem.Kinetics.ParallelReactions.remainingFraction_eq_exp
- FormalChem.Kinetics.ParallelReactions.consumedFraction_eq_one_sub_exp
- FormalChem.Kinetics.ParallelReactions.reactant_tendsto_zero
- FormalChem.Kinetics.ParallelReactions.product_eq_share_consumed
- FormalChem.Kinetics.ParallelReactions.product_trajectory
- FormalChem.Kinetics.ParallelReactions.solution_existsUnique
- FormalChem.Kinetics.ParallelReactions.branching_ratio
- FormalChem.Kinetics.ParallelReactions.selectivity_eq_rate_fraction
- FormalChem.Kinetics.ParallelReactions.selectivity_pos
- FormalChem.Kinetics.ParallelReactions.selectivity_lt_one
- FormalChem.Kinetics.ParallelReactions.sum_selectivity_eq_one
- FormalChem.Kinetics.ParallelReactions.final_product_yield
```

### `SA-M5-W22-SecondOrderRateLaws-v1`

```yaml
record_id: SA-M5-W22-SecondOrderRateLaws-v1
audit_kind: catalog_entry
entry_id: M5-W22-SecondOrderRateLaws
module: FormalChem/Kinetics/SecondOrderRateLaws.lean
watched_files:
- Chemlib/Kinetics/ArrheniusLaw.lean
- Chemlib/Kinetics/FirstOrderRateLaws.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/StatisticalMechanics/Equipartition.lean
- FormalChem/Kinetics/SecondOrderRateLaws.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 086c7b7d619e1ad06ccfa0586fdeb0467392b0fa
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  gemini_4_neon: verified_faithful
  gpt_6_2_astra: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 23
audited_declarations:
- FormalChem.Kinetics.SecondOrderRateLaws.concentration_pos
- FormalChem.Kinetics.SecondOrderRateLaws.inverse_concentration_hasDerivAt
- FormalChem.Kinetics.SecondOrderRateLaws.inverse_concentration_affine
- FormalChem.Kinetics.SecondOrderRateLaws.integrated_rate_law
- FormalChem.Kinetics.SecondOrderRateLaws.explicit_isSolution
- FormalChem.Kinetics.SecondOrderRateLaws.solution_unique
- FormalChem.Kinetics.SecondOrderRateLaws.concentration_strictAntiOn
- FormalChem.Kinetics.SecondOrderRateLaws.concentration_tendsto_zero
- FormalChem.Kinetics.SecondOrderRateLaws.half_life_iff
- FormalChem.Kinetics.SecondOrderRateLaws.concentration_after_halvings
- FormalChem.Kinetics.SecondOrderRateLaws.concentration_at_three_half_lives
- FormalChem.Kinetics.SecondOrderRateLaws.halving_intervals
- FormalChem.Kinetics.SecondOrderRateLaws.stoichiometric_difference
- FormalChem.Kinetics.SecondOrderRateLaws.pair_concentrations_pos
- FormalChem.Kinetics.SecondOrderRateLaws.log_ratio_hasDerivAt
- FormalChem.Kinetics.SecondOrderRateLaws.log_ratio_affine
- FormalChem.Kinetics.SecondOrderRateLaws.unequal_integrated_rate_law
- FormalChem.Kinetics.SecondOrderRateLaws.pair_explicit_solution
- FormalChem.Kinetics.SecondOrderRateLaws.pair_explicit_isSolution
- FormalChem.Kinetics.SecondOrderRateLaws.pair_solution_unique
- FormalChem.Kinetics.SecondOrderRateLaws.limiting_reactant_depletion
- FormalChem.Kinetics.SecondOrderRateLaws.equal_initial_limit
- FormalChem.Kinetics.SecondOrderRateLaws.equal_initial_limit_along_solution
```

### `SA-M5-W22-FilmTheory-v2`

```yaml
record_id: SA-M5-W22-FilmTheory-v2
audit_kind: catalog_entry
entry_id: M5-W22-FilmTheory
module: FormalChem/ChemicalEngineering/FilmTheory.lean
watched_files:
- Chemlib/ChemicalEngineering/FickDiffusion.lean
- Chemlib/ChemicalEngineering/Transport.lean
- Chemlib/Foundations/Premises.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/Thermodynamics/ChemicalEquilibrium.lean
- Chemlib/Thermodynamics/ChemicalPotential.lean
- Chemlib/Thermodynamics/GibbsHelmholtz.lean
- Chemlib/Thermodynamics/MaxwellRelations.lean
- FormalChem/ChemicalEngineering/FilmTheory.lean
- lake-manifest.json
- lean-toolchain
audited_commit: de75f6e50398d0b103a240736233c4b238979d8b
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_faithful
  deepseek_v4_1_flash: verified_with_caveats
verdict: verified_with_caveats
caveats:
- Two stagnant planar films with local linear Henry equilibrium and no interfacial resistance or reaction; kG, kL, and m remain
  abstract parameters without an in-file diffusivity/thickness derivation.
provenance:
  independent_of_author: true
  generating_model_family: gpt
  review_commit: de75f6e50398d0b103a240736233c4b238979d8b
audited_declarations_count: 16
audited_declarations:
- FormalChem.ChemicalEngineering.FilmTheory.balanced_iff_coordinates
- FormalChem.ChemicalEngineering.FilmTheory.tieLine_iff_balance
- FormalChem.ChemicalEngineering.FilmTheory.unique_tieLine_intersection
- FormalChem.ChemicalEngineering.FilmTheory.overallLiquid_eq_mul_overallGas
- FormalChem.ChemicalEngineering.FilmTheory.overall_flux
- FormalChem.ChemicalEngineering.FilmTheory.resistances_in_series
- FormalChem.ChemicalEngineering.FilmTheory.overallGas_bounds
- FormalChem.ChemicalEngineering.FilmTheory.resistance_fractions
- FormalChem.ChemicalEngineering.FilmTheory.totalResistance_bounds
- FormalChem.ChemicalEngineering.FilmTheory.gas_controlled_limit
- FormalChem.ChemicalEngineering.FilmTheory.liquid_controlled_limit
- FormalChem.ChemicalEngineering.FilmTheory.interfaceC_eq_ratioC
- FormalChem.ChemicalEngineering.FilmTheory.interfaceC_between
- FormalChem.ChemicalEngineering.FilmTheory.interface_strictAntiOn_ratio
- FormalChem.ChemicalEngineering.FilmTheory.interface_strictMonoOn_ratio
- FormalChem.ChemicalEngineering.FilmTheory.interface_ratio_limit
```

### `SA-M5-W22-DryingKinetics-v2`

```yaml
record_id: SA-M5-W22-DryingKinetics-v2
audit_kind: catalog_entry
entry_id: M5-W22-DryingKinetics
module: FormalChem/ChemicalEngineering/DryingKinetics.lean
watched_files:
- Chemlib/ChemicalEngineering/HenryLaw.lean
- Chemlib/Foundations/Premises.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/Thermodynamics/ChemicalEquilibrium.lean
- Chemlib/Thermodynamics/ChemicalPotential.lean
- Chemlib/Thermodynamics/GibbsDuhem.lean
- Chemlib/Thermodynamics/GibbsHelmholtz.lean
- Chemlib/Thermodynamics/MaxwellRelations.lean
- Chemlib/Thermodynamics/OpenThermodynamics.lean
- FormalChem/ChemicalEngineering/DryingKinetics.lean
- lake-manifest.json
- lean-toolchain
audited_commit: f26e8fd0c809edf9ede4f321904d073b1f3c6854
scope: derivation_depth_and_registration_dual_blind_audit
derived_status: fresh
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_with_caveats
  gemini_4_neon: verified_with_caveats
verdict: verified_with_caveats
caveats:
- Fixed dry mass and exposed area with a positive transfer coefficient that increases strictly with air velocity.
- The falling-rate flux is linear in free moisture below the critical moisture, with equilibrium moisture strictly below it.
- The wet surface holds a fixed vapour pressure at a fixed air state, so no surface-temperature or humidity transient is modelled.
- WetBulbBalance is a purely algebraic steady heat-mass balance h (Tg - Twb) = lambda_v kp (ps - pb) without heat-mass analogy
  closure or surface-temperature dynamics.
- The slab diffusion theorems constructively verify only the leading cosine eigenmode Xeq + A cos(pi x / (2 L)) exp(-pi^2
  D t / (4 L^2)) matched to the lumped falling-rate ODE via (2/pi) A = critical - equilibrium and decay d v = pi^2 D / (4
  L^2), rather than solving general initial moisture profiles.
provenance:
  independent_of_author: true
  review_commit: f26e8fd0c809edf9ede4f321904d073b1f3c6854
audited_declarations_count: 30
audited_declarations:
- FormalChem.ChemicalEngineering.DryingKinetics.constantRate_pos
- FormalChem.ChemicalEngineering.DryingKinetics.constantRate_of_surface_equilibrium
- FormalChem.ChemicalEngineering.DryingKinetics.rate_of_critical_le
- FormalChem.ChemicalEngineering.DryingKinetics.rate_of_le_critical
- FormalChem.ChemicalEngineering.DryingKinetics.rate_continuous
- FormalChem.ChemicalEngineering.DryingKinetics.rate_critical
- FormalChem.ChemicalEngineering.DryingKinetics.rate_equilibrium
- FormalChem.ChemicalEngineering.DryingKinetics.balance_iff_flux
- FormalChem.ChemicalEngineering.DryingKinetics.linear_balance
- FormalChem.ChemicalEngineering.DryingKinetics.constant_trajectory
- FormalChem.ChemicalEngineering.DryingKinetics.exponential_balance
- FormalChem.ChemicalEngineering.DryingKinetics.falling_trajectory
- FormalChem.ChemicalEngineering.DryingKinetics.constantTime_eq
- FormalChem.ChemicalEngineering.DryingKinetics.fallingTime_eq
- FormalChem.ChemicalEngineering.DryingKinetics.constant_hitting_time
- FormalChem.ChemicalEngineering.DryingKinetics.falling_hitting_time
- FormalChem.ChemicalEngineering.DryingKinetics.totalTime_eq
- FormalChem.ChemicalEngineering.DryingKinetics.totalTime_of_balance
- FormalChem.ChemicalEngineering.DryingKinetics.totalTime_critical_self
- FormalChem.ChemicalEngineering.DryingKinetics.totalTime_strictMono_initial
- FormalChem.ChemicalEngineering.DryingKinetics.totalTime_strictAnti_final
- FormalChem.ChemicalEngineering.DryingKinetics.totalTime_strictAnti_velocity
- FormalChem.ChemicalEngineering.DryingKinetics.totalTime_tendsto_at_equilibrium
- FormalChem.ChemicalEngineering.DryingKinetics.modelAssumptions_nonempty
- FormalChem.ChemicalEngineering.DryingKinetics.constantRate_of_wetBulb
- FormalChem.ChemicalEngineering.DryingKinetics.slabMode_satisfies_diffusion_pde
- FormalChem.ChemicalEngineering.DryingKinetics.slabMode_zeroFlux_center
- FormalChem.ChemicalEngineering.DryingKinetics.slabMode_surface_equilibrium
- FormalChem.ChemicalEngineering.DryingKinetics.slabMeanMoisture_eq
- FormalChem.ChemicalEngineering.DryingKinetics.slabMeanMoisture_satisfies_balance
```

### `SA-M5-W22-DepositionVelocity-v4`

```yaml
record_id: SA-M5-W22-DepositionVelocity-v4
audit_kind: catalog_entry
entry_id: M5-W22-DepositionVelocity
module: FormalChem/EnvironmentalAndGeochemistry/DepositionVelocity.lean
watched_files:
- FormalChem/EnvironmentalAndGeochemistry/DepositionVelocity.lean
- FormalChem/EnvironmentalAndGeochemistry/PhotolysisRate.lean
- FormalChem/SpectroscopyAndPhotochemistry/Photophysics.lean
- lake-manifest.json
- lean-toolchain
audited_commit: de75f6e50398d0b103a240736233c4b238979d8b
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_faithful
  deepseek_v4_1_flash: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  independent_of_author: true
  generating_model_family: gpt
  review_commit: de75f6e50398d0b103a240736233c4b238979d8b
audited_declarations_count: 24
audited_declarations:
- FormalChem.EnvironmentalAndGeochemistry.DepositionVelocity.fluxBalance_iff
- FormalChem.EnvironmentalAndGeochemistry.DepositionVelocity.existsUnique_fluxBalance
- FormalChem.EnvironmentalAndGeochemistry.DepositionVelocity.velocity_pos
- FormalChem.EnvironmentalAndGeochemistry.DepositionVelocity.velocity_strictAntiOn
- FormalChem.EnvironmentalAndGeochemistry.DepositionVelocity.velocity_hasDerivAt
- FormalChem.EnvironmentalAndGeochemistry.DepositionVelocity.velocity_bounds
- FormalChem.EnvironmentalAndGeochemistry.DepositionVelocity.surface_dominates
- FormalChem.EnvironmentalAndGeochemistry.DepositionVelocity.parallel_surface_iff
- FormalChem.EnvironmentalAndGeochemistry.DepositionVelocity.lifetime_eq
- FormalChem.EnvironmentalAndGeochemistry.DepositionVelocity.column_firstOrderLoss
- FormalChem.EnvironmentalAndGeochemistry.DepositionVelocity.modelAssumptions_bridge
- FormalChem.EnvironmentalAndGeochemistry.DepositionVelocity.exponential_hasDerivAt
- FormalChem.EnvironmentalAndGeochemistry.DepositionVelocity.loss_unique
- FormalChem.EnvironmentalAndGeochemistry.DepositionVelocity.deposition_decay
- FormalChem.EnvironmentalAndGeochemistry.DepositionVelocity.deposition_eFoldingTime_iff
- FormalChem.EnvironmentalAndGeochemistry.DepositionVelocity.deposition_halfLife_iff
- FormalChem.EnvironmentalAndGeochemistry.DepositionVelocity.deposition_photolysis_lifetime
- FormalChem.EnvironmentalAndGeochemistry.DepositionVelocity.modelAssumptions_nonempty
- FormalChem.EnvironmentalAndGeochemistry.DepositionVelocity.modelAssumptions_totalLoss_pos
- FormalChem.EnvironmentalAndGeochemistry.DepositionVelocity.modelAssumptions_tendsto_zero
- FormalChem.EnvironmentalAndGeochemistry.DepositionVelocity.layerResistance_pos
- FormalChem.EnvironmentalAndGeochemistry.DepositionVelocity.diffusiveLayer_flux_eq
- FormalChem.EnvironmentalAndGeochemistry.DepositionVelocity.layerResistance_const
- FormalChem.EnvironmentalAndGeochemistry.DepositionVelocity.fluxBalance_of_diffusiveLayers
```

### `SA-M5-W22-GasParticlePartitioning-v3`

```yaml
record_id: SA-M5-W22-GasParticlePartitioning-v3
audit_kind: catalog_entry
entry_id: M5-W22-GasParticlePartitioning
module: FormalChem/EnvironmentalAndGeochemistry/GasParticlePartitioning.lean
watched_files:
- Chemlib/ChemicalEngineering/HenryLaw.lean
- Chemlib/Dynamics/Flow.lean
- Chemlib/Dynamics/ScalarFlows.lean
- Chemlib/Foundations/Premises.lean
- Chemlib/Kinetics/MassAction.lean
- Chemlib/Kinetics/Network.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/StatisticalMechanics/BoltzmannGibbs.lean
- Chemlib/SurfaceAndCatalysis/LangmuirIsotherm.lean
- Chemlib/Thermodynamics/ChemicalEquilibrium.lean
- Chemlib/Thermodynamics/ChemicalPotential.lean
- Chemlib/Thermodynamics/GibbsDuhem.lean
- Chemlib/Thermodynamics/GibbsHelmholtz.lean
- Chemlib/Thermodynamics/MaxwellRelations.lean
- Chemlib/Thermodynamics/OpenThermodynamics.lean
- FormalChem/EnvironmentalAndGeochemistry/GasParticlePartitioning.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 2daef48a034343800102bc2acd1a542f838e4ffb
scope: v0.15.0 in-place deduplication (LangmuirIsotherm) and full-module dual-blind semantic audit
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_with_caveats
  kimi_k3_1_pro: verified_with_caveats
verdict: verified_with_caveats
caveats:
- Models equilibrium absorptive partitioning of a nonreacting trace solute between an ideal gas and a homogeneous organic
  liquid at fixed temperature, with surface adsorption excluded and liquid nonideality represented by a constant activity
  coefficient.
- The Pankow partition coefficient assumes homogeneous absorbing mass without particle size distributions, composition heterogeneity,
  or mass-transfer kinetics, and sensitivity theorems vary one parameter at a time.
provenance:
  independent_of_author: true
  review_commit: 2daef48a034343800102bc2acd1a542f838e4ffb
audited_declarations_count: 23
audited_declarations:
- FormalChem.EnvironmentalAndGeochemistry.GasParticlePartitioning.modified_raoult
- FormalChem.EnvironmentalAndGeochemistry.GasParticlePartitioning.partitionCoefficient_eq_pankow
- FormalChem.EnvironmentalAndGeochemistry.GasParticlePartitioning.partitionCoefficient_eq_density_form
- FormalChem.EnvironmentalAndGeochemistry.GasParticlePartitioning.partitionCoefficient_density_proportionality
- FormalChem.EnvironmentalAndGeochemistry.GasParticlePartitioning.fraction_of_mass_balance
- FormalChem.EnvironmentalAndGeochemistry.GasParticlePartitioning.equilibrium_boundFraction
- FormalChem.EnvironmentalAndGeochemistry.GasParticlePartitioning.boundFraction_mem_Ioo
- FormalChem.EnvironmentalAndGeochemistry.GasParticlePartitioning.boundFraction_half_iff
- FormalChem.EnvironmentalAndGeochemistry.GasParticlePartitioning.boundFraction_hasDerivAt_tsp
- FormalChem.EnvironmentalAndGeochemistry.GasParticlePartitioning.boundFraction_hasDerivAt_coefficient
- FormalChem.EnvironmentalAndGeochemistry.GasParticlePartitioning.boundFraction_strictMonoOn_tsp
- FormalChem.EnvironmentalAndGeochemistry.GasParticlePartitioning.boundFraction_strictMonoOn_coefficient
- FormalChem.EnvironmentalAndGeochemistry.GasParticlePartitioning.boundFraction_tendsto_tsp_zero
- FormalChem.EnvironmentalAndGeochemistry.GasParticlePartitioning.boundFraction_tendsto_tsp_atTop
- FormalChem.EnvironmentalAndGeochemistry.GasParticlePartitioning.particleFraction_hasDerivAt_pressure
- FormalChem.EnvironmentalAndGeochemistry.GasParticlePartitioning.particleFraction_hasDerivAt_gamma
- FormalChem.EnvironmentalAndGeochemistry.GasParticlePartitioning.particleFraction_strictAntiOn_pressure
- FormalChem.EnvironmentalAndGeochemistry.GasParticlePartitioning.particleFraction_strictAntiOn_gamma
- FormalChem.EnvironmentalAndGeochemistry.GasParticlePartitioning.particleFraction_strictMonoOn_organicFraction
- FormalChem.EnvironmentalAndGeochemistry.GasParticlePartitioning.particleFraction_tendsto_pressure_zero
- FormalChem.EnvironmentalAndGeochemistry.GasParticlePartitioning.particleFraction_tendsto_pressure_atTop
- FormalChem.EnvironmentalAndGeochemistry.GasParticlePartitioning.log_pankowCoefficient_hasDerivAt
- FormalChem.EnvironmentalAndGeochemistry.GasParticlePartitioning.modelAssumptions_nonempty
```

### `SA-M5-W22-CollatzWielandt-v2`

```yaml
record_id: SA-M5-W22-CollatzWielandt-v2
audit_kind: catalog_entry
entry_id: M5-W22-CollatzWielandt
module: FormalChem/Foundations/CollatzWielandt.lean
watched_files:
- Chemlib/Foundations/PerronFrobenius.lean
- FormalChem/Foundations/CollatzWielandt.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 895d2657a9fece609ddbc9538e61ad7b2027a695
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  gemini_4_neon: verified_faithful
  gpt_6_2_astra: verified_faithful
verdict: verified_faithful
audited_declarations_count: 9
audited_declarations:
- FormalChem.Foundations.CollatzWielandt.inf_maxQuotient_eq_radius
- FormalChem.Foundations.CollatzWielandt.quotient_bounds
- FormalChem.Foundations.CollatzWielandt.isGreatest_supportMinQuotient
- FormalChem.Foundations.CollatzWielandt.sup_supportMinQuotient_eq_radius
- FormalChem.Foundations.CollatzWielandt.positive_eigenvector_eq_radius
- FormalChem.Foundations.CollatzWielandt.positive_eigenvector_extrema
- FormalChem.Foundations.CollatzWielandt.irreducible_attainment
- FormalChem.Foundations.CollatzWielandt.irreducible_quotient_formulas
- FormalChem.Foundations.CollatzWielandt.diagonal_counterexample
```

### `SA-M5-W22-DecoratedCospans-v2`

```yaml
record_id: SA-M5-W22-DecoratedCospans-v2
audit_kind: catalog_entry
entry_id: M5-W22-DecoratedCospans
module: FormalChem/Composition/DecoratedCospans.lean
watched_files:
- Chemlib/Composition/OpenNetworks.lean
- Chemlib/Composition/StoichiometricMonoid.lean
- Chemlib/Foundations/Stoichiometry.lean
- FormalChem/Composition/DecoratedCospans.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 895d2657a9fece609ddbc9538e61ad7b2027a695
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  gemini_4_neon: verified_with_caveats
  gpt_6_2_astra: verified_faithful
verdict: verified_with_caveats
audited_declarations_count: 17
audited_declarations:
- FormalChem.Composition.DecoratedCospans.Pushout.glue
- FormalChem.Composition.DecoratedCospans.Pushout.hom_ext
- FormalChem.Composition.DecoratedCospans.Pushout.universal
- FormalChem.Composition.DecoratedCospans.Cospan.comp_dec
- FormalChem.Composition.DecoratedCospans.Hom.comp_assoc
- FormalChem.Composition.DecoratedCospans.Hom.id_comp
- FormalChem.Composition.DecoratedCospans.Hom.comp_id
- FormalChem.Composition.DecoratedCospans.Hom.tensor_comp
- FormalChem.Composition.DecoratedCospans.Change.onHom_tensor
- FormalChem.Composition.DecoratedCospans.Change.onHom_id
- FormalChem.Composition.DecoratedCospans.Change.onHom_comp
- FormalChem.Composition.DecoratedCospans.decorate_cospan
- FormalChem.Composition.DecoratedCospans.decorate_strong
- FormalChem.Composition.DecoratedCospans.graph_comp_edges
- FormalChem.Composition.DecoratedCospans.ofNetwork_identity
- FormalChem.Composition.DecoratedCospans.ofNetwork_tensor
- FormalChem.Composition.DecoratedCospans.ofNetwork_comp
```

### `SA-M5-W22-DonnanEquilibrium-v3`

```yaml
record_id: SA-M5-W22-DonnanEquilibrium-v3
audit_kind: catalog_entry
entry_id: M5-W22-DonnanEquilibrium
module: FormalChem/Electrochemistry/DonnanEquilibrium.lean
watched_files:
- Chemlib/Electrochemistry/ElectrochemicalPotential.lean
- Chemlib/Foundations/Premises.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/Thermodynamics/ChemicalEquilibrium.lean
- Chemlib/Thermodynamics/ChemicalPotential.lean
- Chemlib/Thermodynamics/GibbsHelmholtz.lean
- Chemlib/Thermodynamics/MaxwellRelations.lean
- FormalChem/Electrochemistry/DonnanEquilibrium.lean
- lake-manifest.json
- lean-toolchain
audited_commit: de75f6e50398d0b103a240736233c4b238979d8b
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_faithful
  deepseek_v4_1_flash: verified_with_caveats
verdict: verified_with_caveats
caveats:
- Explicit results assume ideal-dilute activities for a symmetric monovalent 1:1 salt with equal external concentrations;
  activity coefficients and multivalent mixtures are not covered.
provenance:
  independent_of_author: true
  generating_model_family: gpt
  review_commit: de75f6e50398d0b103a240736233c4b238979d8b
audited_declarations_count: 20
audited_declarations:
- FormalChem.Electrochemistry.DonnanEquilibrium.ionEquilibrium_iff_potential
- FormalChem.Electrochemistry.DonnanEquilibrium.potential_from_both_ions
- FormalChem.Electrochemistry.DonnanEquilibrium.valence_power_product
- FormalChem.Electrochemistry.DonnanEquilibrium.symmetric_product
- FormalChem.Electrochemistry.DonnanEquilibrium.equilibrium_composition
- FormalChem.Electrochemistry.DonnanEquilibrium.composition_eq
- FormalChem.Electrochemistry.DonnanEquilibrium.existsUnique_composition
- FormalChem.Electrochemistry.DonnanEquilibrium.partitionRatio_formula
- FormalChem.Electrochemistry.DonnanEquilibrium.partitionRatio_neg
- FormalChem.Electrochemistry.DonnanEquilibrium.partitionRatio_hasDerivAt
- FormalChem.Electrochemistry.DonnanEquilibrium.partitionRatio_strictAnti
- FormalChem.Electrochemistry.DonnanEquilibrium.potential_eq_of_equilibrium
- FormalChem.Electrochemistry.DonnanEquilibrium.explicit_ion_equilibria
- FormalChem.Electrochemistry.DonnanEquilibrium.potential_eq_zero_iff
- FormalChem.Electrochemistry.DonnanEquilibrium.osmoticExcess_formula
- FormalChem.Electrochemistry.DonnanEquilibrium.osmoticExcess_lt_iff_abs_lt
- FormalChem.Electrochemistry.DonnanEquilibrium.osmoticExcess_pos_iff
- FormalChem.Electrochemistry.DonnanEquilibrium.osmoticExcess_eq_zero_iff
- FormalChem.Electrochemistry.DonnanEquilibrium.partitionRatio_tendsto_one
- FormalChem.Electrochemistry.DonnanEquilibrium.potential_tendsto_zero
```

### `SA-M5-W22-Brusselator-v1`

```yaml
record_id: SA-M5-W22-Brusselator-v1
audit_kind: catalog_entry
entry_id: M5-W22-Brusselator
module: FormalChem/Dynamics/Brusselator.lean
watched_files:
- Chemlib/Dynamics/Flow.lean
- Chemlib/Dynamics/LinearSystems.lean
- Chemlib/Kinetics/MassAction.lean
- Chemlib/Kinetics/Network.lean
- Chemlib/Meta/SimpSets.lean
- FormalChem/Dynamics/Brusselator.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 086c7b7d619e1ad06ccfa0586fdeb0467392b0fa
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  gemini_4_neon: verified_faithful
  gpt_6_2_astra: verified_faithful
verdict: verified_faithful
audited_declarations_count: 20
audited_declarations:
- FormalChem.Dynamics.Brusselator.steadyState_iff
- FormalChem.Dynamics.Brusselator.steadyState_pos
- FormalChem.Dynamics.Brusselator.field_hasFDerivAt
- FormalChem.Dynamics.Brusselator.jacobian_trace
- FormalChem.Dynamics.Brusselator.jacobian_det
- FormalChem.Dynamics.Brusselator.jacobian_charpoly
- FormalChem.Dynamics.Brusselator.discriminant_neg_iff
- FormalChem.Dynamics.Brusselator.hasEigenvalue_iff
- FormalChem.Dynamics.Brusselator.node_spectrum
- FormalChem.Dynamics.Brusselator.focus_spectrum
- FormalChem.Dynamics.Brusselator.onset_spectrum
- FormalChem.Dynamics.Brusselator.onset_transversality
- FormalChem.Dynamics.Brusselator.eigenvalue_re_pos
- FormalChem.Dynamics.Brusselator.linearized_asymptoticallyStable_iff
- FormalChem.Dynamics.Brusselator.linearized_unstable
- FormalChem.Dynamics.Brusselator.linearized_stable_at_onset
- FormalChem.Dynamics.Brusselator.linearized_exponential_decay
- FormalChem.Dynamics.Brusselator.quadratic_lyapunov
- FormalChem.Dynamics.Brusselator.modelAssumptions_bridge
- FormalChem.Dynamics.Brusselator.modelAssumptions_nonempty
```

### `SA-M5-W22-SaddleNodeBifurcation-v1`

```yaml
record_id: SA-M5-W22-SaddleNodeBifurcation-v1
audit_kind: catalog_entry
entry_id: M5-W22-SaddleNodeBifurcation
module: FormalChem/Dynamics/SaddleNodeBifurcation.lean
watched_files:
- Chemlib/Dynamics/Flow.lean
- Chemlib/Dynamics/ScalarFlows.lean
- Chemlib/Kinetics/MassAction.lean
- Chemlib/Kinetics/Network.lean
- Chemlib/Meta/SimpSets.lean
- FormalChem/Dynamics/SaddleNodeBifurcation.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 086c7b7d619e1ad06ccfa0586fdeb0467392b0fa
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  gemini_4_neon: verified_faithful
  gpt_6_2_astra: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 17
audited_declarations:
- FormalChem.Dynamics.SaddleNodeBifurcation.reflected_solution
- FormalChem.Dynamics.SaddleNodeBifurcation.negative_parameter
- FormalChem.Dynamics.SaddleNodeBifurcation.critical_equilibrium
- FormalChem.Dynamics.SaddleNodeBifurcation.positive_parameter
- FormalChem.Dynamics.SaddleNodeBifurcation.branches_collide
- FormalChem.Dynamics.SaddleNodeBifurcation.criticalOrbit_initial
- FormalChem.Dynamics.SaddleNodeBifurcation.criticalOrbit_hasDerivAt
- FormalChem.Dynamics.SaddleNodeBifurcation.criticalOrbit_unique
- FormalChem.Dynamics.SaddleNodeBifurcation.critical_attraction
- FormalChem.Dynamics.SaddleNodeBifurcation.critical_escape
- FormalChem.Dynamics.SaddleNodeBifurcation.critical_not_lyapunovStable
- FormalChem.Dynamics.SaddleNodeBifurcation.branchOrbit_hasDerivAt
- FormalChem.Dynamics.SaddleNodeBifurcation.branchOrbit_attraction
- FormalChem.Dynamics.SaddleNodeBifurcation.field_modelAssumptions
- FormalChem.Dynamics.SaddleNodeBifurcation.rescaled_solution
- FormalChem.Dynamics.SaddleNodeBifurcation.generic_fold_reduction
- FormalChem.Dynamics.SaddleNodeBifurcation.equilibrium_graph
```

### `SA-M5-W22-ClebschGordan-v1`

```yaml
record_id: SA-M5-W22-ClebschGordan-v1
audit_kind: catalog_entry
entry_id: M5-W22-ClebschGordan
module: FormalChem/QuantumChemistry/ClebschGordan.lean
watched_files:
- Chemlib/QuantumChemistry/AngularMomentum.lean
- Chemlib/QuantumChemistry/SpinHalf.lean
- FormalChem/QuantumChemistry/ClebschGordan.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 086c7b7d619e1ad06ccfa0586fdeb0467392b0fa
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  gemini_4_neon: verified_faithful
  gpt_6_2_astra: verified_faithful
verdict: verified_faithful
audited_declarations_count: 28
audited_declarations:
- FormalChem.QuantumChemistry.ClebschGordan.admissible_spin
- FormalChem.QuantumChemistry.ClebschGordan.dimension_identity
- FormalChem.QuantumChemistry.ClebschGordan.character_series
- FormalChem.QuantumChemistry.ClebschGordan.spin_cartesian
- FormalChem.QuantumChemistry.ClebschGordan.total_cartesian
- FormalChem.QuantumChemistry.ClebschGordan.tensor_sum_matrix
- FormalChem.QuantumChemistry.ClebschGordan.total_raising
- FormalChem.QuantumChemistry.ClebschGordan.total_lowering
- FormalChem.QuantumChemistry.ClebschGordan.total_projection
- FormalChem.QuantumChemistry.ClebschGordan.projection_casimir_commute
- FormalChem.QuantumChemistry.ClebschGordan.highest_spec
- FormalChem.QuantumChemistry.ClebschGordan.coupled_projection
- FormalChem.QuantumChemistry.ClebschGordan.coupled_casimir
- FormalChem.QuantumChemistry.ClebschGordan.cg_overlap
- FormalChem.QuantumChemistry.ClebschGordan.cg_from_ladder
- FormalChem.QuantumChemistry.ClebschGordan.cg_unitary
- FormalChem.QuantumChemistry.ClebschGordan.magnetic_selection
- FormalChem.QuantumChemistry.ClebschGordan.multiplet_casimir
- FormalChem.QuantumChemistry.ClebschGordan.multiplet_dimension
- FormalChem.QuantumChemistry.ClebschGordan.multiplets_orthogonal
- FormalChem.QuantumChemistry.ClebschGordan.multiplet_direct_sum
- FormalChem.QuantumChemistry.ClebschGordan.tensor_product_decomposition
- FormalChem.QuantumChemistry.ClebschGordan.multiplet_invariant
- FormalChem.QuantumChemistry.ClebschGordan.multiplet_projection_spectrum
- FormalChem.QuantumChemistry.ClebschGordan.multiplet_irreducible
- FormalChem.QuantumChemistry.ClebschGordan.column_orthogonality
- FormalChem.QuantumChemistry.ClebschGordan.row_orthogonality
- FormalChem.QuantumChemistry.ClebschGordan.two_spin_half_coefficients
```

### `SA-M5-W22-AlgebraicConnectivity-v1`

```yaml
record_id: SA-M5-W22-AlgebraicConnectivity-v1
audit_kind: catalog_entry
entry_id: M5-W22-AlgebraicConnectivity
module: FormalChem/Foundations/AlgebraicConnectivity.lean
watched_files:
- Chemlib/Foundations/MatrixTree.lean
- FormalChem/Foundations/AlgebraicConnectivity.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 086c7b7d619e1ad06ccfa0586fdeb0467392b0fa
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  gemini_4_neon: verified_faithful
  gpt_6_2_astra: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 22
audited_declarations:
- FormalChem.Foundations.AlgebraicConnectivity.laplacian_posSemidef
- FormalChem.Foundations.AlgebraicConnectivity.laplacian_one
- FormalChem.Foundations.AlgebraicConnectivity.laplacian_energy
- FormalChem.Foundations.AlgebraicConnectivity.zero_multiplicity
- FormalChem.Foundations.AlgebraicConnectivity.zero_eigenvalue_count
- FormalChem.Foundations.AlgebraicConnectivity.zero_is_eigenvalue
- FormalChem.Foundations.AlgebraicConnectivity.poincare
- FormalChem.Foundations.AlgebraicConnectivity.exists_fiedler
- FormalChem.Foundations.AlgebraicConnectivity.rayleigh_fiedler
- FormalChem.Foundations.AlgebraicConnectivity.rayleigh_eq_iff_fiedler
- FormalChem.Foundations.AlgebraicConnectivity.rayleigh_minimum
- FormalChem.Foundations.AlgebraicConnectivity.lambdaTwo_eq_inf
- FormalChem.Foundations.AlgebraicConnectivity.connected_iff_lambdaTwo_pos
- FormalChem.Foundations.AlgebraicConnectivity.lambdaTwo_mono
- FormalChem.Foundations.AlgebraicConnectivity.spectral_cut_bound
- FormalChem.Foundations.AlgebraicConnectivity.fiedler_signs
- FormalChem.Foundations.AlgebraicConnectivity.fiedler_nodal_domains
- FormalChem.Foundations.AlgebraicConnectivity.isFiedler_of_eigen
- FormalChem.Foundations.AlgebraicConnectivity.pathThree_lambdaTwo
- FormalChem.Foundations.AlgebraicConnectivity.pathThree_fiedler_zero
- FormalChem.Foundations.AlgebraicConnectivity.pathThree_middle_zero
- FormalChem.Foundations.AlgebraicConnectivity.pathThree_cut_gap
```

### `SA-M5-W22-LotkaVolterra-v1`

```yaml
record_id: SA-M5-W22-LotkaVolterra-v1
audit_kind: catalog_entry
entry_id: M5-W22-LotkaVolterra
module: FormalChem/Dynamics/LotkaVolterra.lean
watched_files:
- Chemlib/Dynamics/FirstIntegrals.lean
- FormalChem/Dynamics/LotkaVolterra.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 086c7b7d619e1ad06ccfa0586fdeb0467392b0fa
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  gemini_4_neon: verified_faithful
  gpt_6_2_astra: verified_faithful
verdict: verified_faithful
audited_declarations_count: 21
audited_declarations:
- FormalChem.Dynamics.LotkaVolterra.equilibrium_mem
- FormalChem.Dynamics.LotkaVolterra.field_equilibrium
- FormalChem.Dynamics.LotkaVolterra.field_eq_zero_iff
- FormalChem.Dynamics.LotkaVolterra.lieDerivative_zero
- FormalChem.Dynamics.LotkaVolterra.energy_hasDerivAt
- FormalChem.Dynamics.LotkaVolterra.energy_conserved
- FormalChem.Dynamics.LotkaVolterra.energy_strictConvexOn
- FormalChem.Dynamics.LotkaVolterra.strict_minimum
- FormalChem.Dynamics.LotkaVolterra.sublevel_bounds
- FormalChem.Dynamics.LotkaVolterra.compact_sublevel
- FormalChem.Dynamics.LotkaVolterra.sublevel_invariant
- FormalChem.Dynamics.LotkaVolterra.compact_level
- FormalChem.Dynamics.LotkaVolterra.stable
- FormalChem.Dynamics.LotkaVolterra.no_convergence
- FormalChem.Dynamics.LotkaVolterra.time_averages
- FormalChem.Dynamics.LotkaVolterra.harvesting_shift
- FormalChem.Dynamics.LotkaVolterra.jacobian_eq
- FormalChem.Dynamics.LotkaVolterra.jacobian_invariants
- FormalChem.Dynamics.LotkaVolterra.jacobian_spectrum
- FormalChem.Dynamics.LotkaVolterra.level_is_periodic_orbit
- FormalChem.Dynamics.LotkaVolterra.trajectory_periodic
```

### `SA-M5-W23-SurfaceCatalysis-v3`

```yaml
record_id: SA-M5-W23-SurfaceCatalysis-v3
audit_kind: catalog_entry
entry_id: M5-W23-SurfaceCatalysis
module: FormalChem/Kinetics/SurfaceCatalysis.lean
watched_files:
- Chemlib/Dynamics/Flow.lean
- Chemlib/Dynamics/ScalarFlows.lean
- Chemlib/Kinetics/MassAction.lean
- Chemlib/Kinetics/Network.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/StatisticalMechanics/BoltzmannGibbs.lean
- Chemlib/SurfaceAndCatalysis/CompetitiveLangmuir.lean
- Chemlib/SurfaceAndCatalysis/EleyRideal.lean
- Chemlib/SurfaceAndCatalysis/LangmuirIsotherm.lean
- Chemlib/SurfaceAndCatalysis/Occupancy.lean
- Chemlib/SurfaceAndCatalysis/Simplex.lean
- FormalChem/Kinetics/SurfaceCatalysis.lean
- FormalChem/SurfaceAndCatalysis/LangmuirHinshelwood.lean
- lake-manifest.json
- lean-toolchain
audited_commit: e883850d8250613acd4739dcafac80f76fbf6a98
scope: Wave A boilerplate ModelAssumptions retirement full-module dual-blind re-audit (17 declarations)
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_faithful
  deepseek_v4_1_flash: verified_with_caveats
verdict: verified_with_caveats
caveats:
- Kinetic coordinates use forward rate constants with reverse constants fixed by equilibrium ratios, requiring positive turnover
  away from equilibrium; single-RDS conclusions assume one dominant slow step, and Langmuir-Hinshelwood / Eley-Rideal specializations
  assume quasi-equilibrated adsorption and direct impact respectively.
provenance:
  independent_of_author: true
  review_commit: e883850d8250613acd4739dcafac80f76fbf6a98
audited_declarations_count: 17
audited_declarations:
- FormalChem.Kinetics.SurfaceCatalysis.logStep_reverse
- FormalChem.Kinetics.SurfaceCatalysis.logStep_ratio
- FormalChem.Kinetics.SurfaceCatalysis.logRate_hasDerivAt
- FormalChem.Kinetics.SurfaceCatalysis.degree_fixed_equilibrium
- FormalChem.Kinetics.SurfaceCatalysis.degree_eq_partial
- FormalChem.Kinetics.SurfaceCatalysis.euler_rate
- FormalChem.Kinetics.SurfaceCatalysis.campbell_summation
- FormalChem.Kinetics.SurfaceCatalysis.single_rds_iff
- FormalChem.Kinetics.SurfaceCatalysis.seriesRate_homogeneous
- FormalChem.Kinetics.SurfaceCatalysis.seriesRate_of_steady_flux
- FormalChem.Kinetics.SurfaceCatalysis.series_degree
- FormalChem.Kinetics.SurfaceCatalysis.reversible_chain_degree
- FormalChem.Kinetics.SurfaceCatalysis.series_degree_mem_Icc
- FormalChem.Kinetics.SurfaceCatalysis.series_summation
- FormalChem.Kinetics.SurfaceCatalysis.series_slow_step_limit
- FormalChem.Kinetics.SurfaceCatalysis.langmuirHinshelwood_rds
- FormalChem.Kinetics.SurfaceCatalysis.eleyRideal_rds
```

### `SA-M5-W23-KineticIsotopeEffect-v1`

```yaml
record_id: SA-M5-W23-KineticIsotopeEffect-v1
audit_kind: catalog_entry
entry_id: M5-W23-KineticIsotopeEffect
module: FormalChem/Kinetics/KineticIsotopeEffect.lean
watched_files:
- Chemlib/Foundations/Premises.lean
- Chemlib/Kinetics/ArrheniusLaw.lean
- Chemlib/Kinetics/CollisionTheory.lean
- Chemlib/Kinetics/TransitionStateTheory.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/StatisticalMechanics/Equipartition.lean
- FormalChem/Kinetics/KineticIsotopeEffect.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 086c7b7d619e1ad06ccfa0586fdeb0467392b0fa
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  gemini_4_neon: verified_faithful
  gpt_6_2_astra: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 19
audited_declarations:
- FormalChem.Kinetics.KineticIsotopeEffect.qVib_eq_inv_sinh
- FormalChem.Kinetics.KineticIsotopeEffect.rateRatio_partition
- FormalChem.Kinetics.KineticIsotopeEffect.bigeleisen
- FormalChem.Kinetics.KineticIsotopeEffect.rpfr_eq_prod
- FormalChem.Kinetics.KineticIsotopeEffect.tellerRedlich_cancellation
- FormalChem.Kinetics.KineticIsotopeEffect.rateRatio_swap
- FormalChem.Kinetics.KineticIsotopeEffect.rateRatio_self
- FormalChem.Kinetics.KineticIsotopeEffect.rateRatio_split
- FormalChem.Kinetics.KineticIsotopeEffect.reduced_split
- FormalChem.Kinetics.KineticIsotopeEffect.oscillator_tendsto_one
- FormalChem.Kinetics.KineticIsotopeEffect.zpe_tendsto_one
- FormalChem.Kinetics.KineticIsotopeEffect.excitation_tendsto_one
- FormalChem.Kinetics.KineticIsotopeEffect.rateRatio_highTemperature
- FormalChem.Kinetics.KineticIsotopeEffect.normal_of_gap
- FormalChem.Kinetics.KineticIsotopeEffect.normal_at_lowTemperature
- FormalChem.Kinetics.KineticIsotopeEffect.reducedExcitationRatio_tendsto_one
- FormalChem.Kinetics.KineticIsotopeEffect.bigeleisen_split
- FormalChem.Kinetics.KineticIsotopeEffect.normal_of_reactant_shift
- FormalChem.Kinetics.KineticIsotopeEffect.gap_alone_counterexample
```

### `SA-M5-W23-ActivationVolume-v1`

```yaml
record_id: SA-M5-W23-ActivationVolume-v1
audit_kind: catalog_entry
entry_id: M5-W23-ActivationVolume
module: FormalChem/Kinetics/ActivationVolume.lean
watched_files:
- Chemlib/Foundations/Premises.lean
- Chemlib/Kinetics/ArrheniusLaw.lean
- Chemlib/Kinetics/CollisionTheory.lean
- Chemlib/Kinetics/TransitionStateTheory.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/StatisticalMechanics/Equipartition.lean
- FormalChem/Kinetics/ActivationVolume.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 086c7b7d619e1ad06ccfa0586fdeb0467392b0fa
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  gemini_4_neon: verified_faithful
  gpt_6_2_astra: verified_faithful
verdict: verified_faithful
audited_declarations_count: 12
audited_declarations:
- FormalChem.Kinetics.ActivationVolume.partitionBarrier_hasDerivAt
- FormalChem.Kinetics.ActivationVolume.rate_hasDerivAt
- FormalChem.Kinetics.ActivationVolume.logRate_hasDerivAt
- FormalChem.Kinetics.ActivationVolume.rate_deriv_sign
- FormalChem.Kinetics.ActivationVolume.rate_strictMonoOn
- FormalChem.Kinetics.ActivationVolume.rate_strictAntiOn
- FormalChem.Kinetics.ActivationVolume.rate_eq_of_constant_volume
- FormalChem.Kinetics.ActivationVolume.rate_eq_of_zero_volume
- FormalChem.Kinetics.ActivationVolume.logRateRatio_of_affine_volume
- FormalChem.Kinetics.ActivationVolume.elementaryBarrier_hasDerivAt
- FormalChem.Kinetics.ActivationVolume.reversible_activationVolumes
- FormalChem.Kinetics.ActivationVolume.logEquilibrium_hasDerivAt
```

### `SA-M5-W23-PointDefects-v1`

```yaml
record_id: SA-M5-W23-PointDefects-v1
audit_kind: catalog_entry
entry_id: M5-W23-PointDefects
module: FormalChem/MaterialsAndSolidState/PointDefects.lean
watched_files:
- Chemlib/MaterialsAndSolidState/EinsteinHeatCapacity.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/StatisticalMechanics/BoltzmannGibbs.lean
- Chemlib/StatisticalMechanics/HarmonicOscillatorEnsemble.lean
- FormalChem/MaterialsAndSolidState/PointDefects.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 086c7b7d619e1ad06ccfa0586fdeb0467392b0fa
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  gemini_4_neon: verified_with_caveats
  gpt_6_2_astra: verified_faithful
verdict: verified_with_caveats
audited_declarations_count: 20
audited_declarations:
- FormalChem.MaterialsAndSolidState.PointDefects.schottkyFreeEnergy_hasDerivAt
- FormalChem.MaterialsAndSolidState.PointDefects.frenkelFreeEnergy_hasDerivAt
- FormalChem.MaterialsAndSolidState.PointDefects.schottkyFreeEnergy_second
- FormalChem.MaterialsAndSolidState.PointDefects.frenkelFreeEnergy_second
- FormalChem.MaterialsAndSolidState.PointDefects.schottky_stationary_iff
- FormalChem.MaterialsAndSolidState.PointDefects.frenkel_stationary_iff
- FormalChem.MaterialsAndSolidState.PointDefects.schottkyExact_eq
- FormalChem.MaterialsAndSolidState.PointDefects.schottky_stationary_iff_closed_form
- FormalChem.MaterialsAndSolidState.PointDefects.schottky_equilibrium
- FormalChem.MaterialsAndSolidState.PointDefects.frenkel_equilibrium
- FormalChem.MaterialsAndSolidState.PointDefects.schottky_temperature
- FormalChem.MaterialsAndSolidState.PointDefects.frenkel_temperature
- FormalChem.MaterialsAndSolidState.PointDefects.frenkel_capacity
- FormalChem.MaterialsAndSolidState.PointDefects.frenkelDilute_scale
- FormalChem.MaterialsAndSolidState.PointDefects.schottky_low_temperature
- FormalChem.MaterialsAndSolidState.PointDefects.schottky_site_fraction_dilute_limit
- FormalChem.MaterialsAndSolidState.PointDefects.frenkel_low_temperature
- FormalChem.MaterialsAndSolidState.PointDefects.dilute_pair_arrhenius
- FormalChem.MaterialsAndSolidState.PointDefects.schottkyExact_arrhenius
- FormalChem.MaterialsAndSolidState.PointDefects.frenkelExact_arrhenius
```

### `SA-M5-W23-ScheilSolidification-v3`

```yaml
record_id: SA-M5-W23-ScheilSolidification-v3
audit_kind: catalog_entry
entry_id: M5-W23-ScheilSolidification
module: FormalChem/MaterialsAndSolidState/ScheilSolidification.lean
watched_files:
- Chemlib/Thermodynamics/LeverRule.lean
- FormalChem/MaterialsAndSolidState/LeverRule.lean
- FormalChem/MaterialsAndSolidState/ScheilSolidification.lean
- lake-manifest.json
- lean-toolchain
audited_commit: e883850d8250613acd4739dcafac80f76fbf6a98
scope: Wave A boilerplate ModelAssumptions retirement full-module dual-blind re-audit (21 declarations)
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_faithful
  deepseek_v4_1_flash: verified_with_caveats
verdict: verified_with_caveats
caveats:
- Assumes a planar solidification front, constant partition coefficient, no solid-state diffusion, and complete liquid mixing;
  convection, dendrite morphology, and back-diffusion are excluded, and physical solidification requires 0 < k < 1.
provenance:
  independent_of_author: true
  review_commit: e883850d8250613acd4739dcafac80f76fbf6a98
audited_declarations_count: 21
audited_declarations:
- FormalChem.MaterialsAndSolidState.ScheilSolidification.initial_compositions
- FormalChem.MaterialsAndSolidState.ScheilSolidification.liquid_hasDerivAt
- FormalChem.MaterialsAndSolidState.ScheilSolidification.solid_hasDerivAt
- FormalChem.MaterialsAndSolidState.ScheilSolidification.profiles_satisfyBalance
- FormalChem.MaterialsAndSolidState.ScheilSolidification.profiles_unique
- FormalChem.MaterialsAndSolidState.ScheilSolidification.global_conservation
- FormalChem.MaterialsAndSolidState.ScheilSolidification.derivatives_pos
- FormalChem.MaterialsAndSolidState.ScheilSolidification.profiles_strictMonoOn
- FormalChem.MaterialsAndSolidState.ScheilSolidification.initial_solid_lt_bulk
- FormalChem.MaterialsAndSolidState.ScheilSolidification.profiles_tendsto_atTop
- FormalChem.MaterialsAndSolidState.ScheilSolidification.solid_strictAntiOn
- FormalChem.MaterialsAndSolidState.ScheilSolidification.solid_tendsto_zero
- FormalChem.MaterialsAndSolidState.ScheilSolidification.solid_partition_one
- FormalChem.MaterialsAndSolidState.ScheilSolidification.eutectic_fractions
- FormalChem.MaterialsAndSolidState.ScheilSolidification.eutectic_log_law
- FormalChem.MaterialsAndSolidState.ScheilSolidification.eutectic_crossing
- FormalChem.MaterialsAndSolidState.ScheilSolidification.existsUnique_eutectic
- FormalChem.MaterialsAndSolidState.ScheilSolidification.eutecticLiquid_strictAntiOn_partition
- FormalChem.MaterialsAndSolidState.ScheilSolidification.eutecticSolid_strictMonoOn_partition
- FormalChem.MaterialsAndSolidState.ScheilSolidification.eutecticLiquid_strictMonoOn_ratio
- FormalChem.MaterialsAndSolidState.ScheilSolidification.eutecticLiquid_gt_equilibrium
```

### `SA-M5-W23-PersistenceLength-v1`

```yaml
record_id: SA-M5-W23-PersistenceLength-v1
audit_kind: catalog_entry
entry_id: M5-W23-PersistenceLength
module: FormalChem/PolymerAndSoftMatter/PersistenceLength.lean
watched_files:
- Chemlib/PolymerAndSoftMatter/FreelyJointedChain.lean
- FormalChem/PolymerAndSoftMatter/PersistenceLength.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 086c7b7d619e1ad06ccfa0586fdeb0467392b0fa
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  gemini_4_neon: verified_faithful
  gpt_6_2_astra: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 18
audited_declarations:
- FormalChem.PolymerAndSoftMatter.PersistenceLength.discrete_tangent_correlation
- FormalChem.PolymerAndSoftMatter.PersistenceLength.uniform_mesh_correlation
- FormalChem.PolymerAndSoftMatter.PersistenceLength.discrete_continuum_limit
- FormalChem.PolymerAndSoftMatter.PersistenceLength.chain_continuum_limit
- FormalChem.PolymerAndSoftMatter.PersistenceLength.linear_calibration_limit
- FormalChem.PolymerAndSoftMatter.PersistenceLength.semigroup_characterization
- FormalChem.PolymerAndSoftMatter.PersistenceLength.endpoint_meanSquare_eq
- FormalChem.PolymerAndSoftMatter.PersistenceLength.kratky_porod_formula
- FormalChem.PolymerAndSoftMatter.PersistenceLength.strictMono_length
- FormalChem.PolymerAndSoftMatter.PersistenceLength.meanSquare_pos
- FormalChem.PolymerAndSoftMatter.PersistenceLength.strictMono_persistence
- FormalChem.PolymerAndSoftMatter.PersistenceLength.coil_error
- FormalChem.PolymerAndSoftMatter.PersistenceLength.meanSquare_lt_min
- FormalChem.PolymerAndSoftMatter.PersistenceLength.rod_bounds
- FormalChem.PolymerAndSoftMatter.PersistenceLength.rod_limit
- FormalChem.PolymerAndSoftMatter.PersistenceLength.coil_limit
- FormalChem.PolymerAndSoftMatter.PersistenceLength.kuhn_chain_limit
- FormalChem.PolymerAndSoftMatter.PersistenceLength.modelAssumptions_nonempty
```

### `SA-M5-W23-DepletionInteraction-v2`

```yaml
record_id: SA-M5-W23-DepletionInteraction-v2
audit_kind: catalog_entry
entry_id: M5-W23-DepletionInteraction
module: FormalChem/PolymerAndSoftMatter/DepletionInteraction.lean
watched_files:
- Chemlib/Foundations/JensenConvexity.lean
- Chemlib/Foundations/Premises.lean
- Chemlib/PolymerAndSoftMatter/FloryHuggins.lean
- Chemlib/PolymerAndSoftMatter/OsmoticVirial.lean
- Chemlib/PolymerAndSoftMatter/StokesEinstein.lean
- Chemlib/StatisticalMechanics/Equipartition.lean
- Chemlib/StatisticalMechanics/RandomWalkDiffusion.lean
- FormalChem/PolymerAndSoftMatter/DepletionInteraction.lean
- lake-manifest.json
- lean-toolchain
audited_commit: d619f4c214b7f965dafdaea574a49d9c2761f45c
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_with_caveats
  gpt_6_3_astra: verified_faithful
verdict: verified_with_caveats
audited_declarations_count: 19
audited_declarations:
- FormalChem.PolymerAndSoftMatter.DepletionInteraction.overlapVolume_eq_disk_integral
- FormalChem.PolymerAndSoftMatter.DepletionInteraction.overlapVolume_factored
- FormalChem.PolymerAndSoftMatter.DepletionInteraction.overlapVolume_normalized
- FormalChem.PolymerAndSoftMatter.DepletionInteraction.overlapVolume_zero
- FormalChem.PolymerAndSoftMatter.DepletionInteraction.pressure_eq_number_density
- FormalChem.PolymerAndSoftMatter.DepletionInteraction.potential_neg
- FormalChem.PolymerAndSoftMatter.DepletionInteraction.potential_zero_of_gap
- FormalChem.PolymerAndSoftMatter.DepletionInteraction.potential_continuous
- FormalChem.PolymerAndSoftMatter.DepletionInteraction.potential_continuousAt_cutoff
- FormalChem.PolymerAndSoftMatter.DepletionInteraction.radialForce_neg
- FormalChem.PolymerAndSoftMatter.DepletionInteraction.potential_strictMono_distance
- FormalChem.PolymerAndSoftMatter.DepletionInteraction.depth_strictMono_concentration
- FormalChem.PolymerAndSoftMatter.DepletionInteraction.potential_strictAnti_concentration
- FormalChem.PolymerAndSoftMatter.DepletionInteraction.depth_linear_concentration
- FormalChem.PolymerAndSoftMatter.DepletionInteraction.attraction_range
- FormalChem.PolymerAndSoftMatter.DepletionInteraction.ideal_attraction_range
- FormalChem.PolymerAndSoftMatter.DepletionInteraction.range_from_diffusion
- FormalChem.PolymerAndSoftMatter.DepletionInteraction.contact_depth
- FormalChem.PolymerAndSoftMatter.DepletionInteraction.contact_depth_thin_limit
```

### `SA-M5-W23-AdditionTheorem-v1`

```yaml
record_id: SA-M5-W23-AdditionTheorem-v1
audit_kind: catalog_entry
entry_id: M5-W23-AdditionTheorem
module: FormalChem/QuantumChemistry/AdditionTheorem.lean
watched_files:
- Chemlib/QuantumChemistry/AngularMomentum.lean
- Chemlib/QuantumChemistry/SpinHalf.lean
- FormalChem/QuantumChemistry/AdditionTheorem.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 086c7b7d619e1ad06ccfa0586fdeb0467392b0fa
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  gemini_4_neon: verified_faithful
  gpt_6_2_astra: verified_faithful
verdict: verified_faithful
audited_declarations_count: 20
audited_declarations:
- FormalChem.QuantumChemistry.AdditionTheorem.addition_theorem
- FormalChem.QuantumChemistry.AdditionTheorem.legendre_one
- FormalChem.QuantumChemistry.AdditionTheorem.unsold
- FormalChem.QuantumChemistry.AdditionTheorem.closed_subshell
- FormalChem.QuantumChemistry.AdditionTheorem.density_direction_independent
- FormalChem.QuantumChemistry.AdditionTheorem.s_subshell
- FormalChem.QuantumChemistry.AdditionTheorem.p_subshell
- FormalChem.QuantumChemistry.AdditionTheorem.d_subshell
- FormalChem.QuantumChemistry.AdditionTheorem.kernel_rotation_invariant
- FormalChem.QuantumChemistry.AdditionTheorem.density_rotation_invariant
- FormalChem.QuantumChemistry.AdditionTheorem.legendre_rodrigues
- FormalChem.QuantumChemistry.AdditionTheorem.hopf_surjective
- FormalChem.QuantumChemistry.AdditionTheorem.surface_area
- FormalChem.QuantumChemistry.AdditionTheorem.harmonic_orthonormal
- FormalChem.QuantumChemistry.AdditionTheorem.orbital_cartesian
- FormalChem.QuantumChemistry.AdditionTheorem.harmonic_multiplet
- FormalChem.QuantumChemistry.AdditionTheorem.legendre_natDegree
- FormalChem.QuantumChemistry.AdditionTheorem.solid_homogeneous
- FormalChem.QuantumChemistry.AdditionTheorem.solid_harmonic
- FormalChem.QuantumChemistry.AdditionTheorem.harmonic_from_solid
```

### `SA-M5-W23-CircularDichroism-v1`

```yaml
record_id: SA-M5-W23-CircularDichroism-v1
audit_kind: catalog_entry
entry_id: M5-W23-CircularDichroism
module: FormalChem/SpectroscopyAndPhotochemistry/CircularDichroism.lean
watched_files:
- Chemlib/Foundations/Premises.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/SpectroscopyAndPhotochemistry/EinsteinCoefficients.lean
- Chemlib/StatisticalMechanics/BoltzmannGibbs.lean
- Chemlib/StatisticalMechanics/HarmonicOscillatorEnsemble.lean
- FormalChem/SpectroscopyAndPhotochemistry/CircularDichroism.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 086c7b7d619e1ad06ccfa0586fdeb0467392b0fa
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  gemini_4_neon: verified_faithful
  gpt_6_2_astra: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 18
audited_declarations:
- FormalChem.SpectroscopyAndPhotochemistry.CircularDichroism.rotationalStrength_swap
- FormalChem.SpectroscopyAndPhotochemistry.CircularDichroism.rotationalStrength_self
- FormalChem.SpectroscopyAndPhotochemistry.CircularDichroism.rotationalStrength_inversion
- FormalChem.SpectroscopyAndPhotochemistry.CircularDichroism.rotationalStrength_zero_of_definite_parity
- FormalChem.SpectroscopyAndPhotochemistry.CircularDichroism.kuhnFactor_eq
- FormalChem.SpectroscopyAndPhotochemistry.CircularDichroism.asymmetryRatio_eq_half
- FormalChem.SpectroscopyAndPhotochemistry.CircularDichroism.kuhnFactor_swap
- FormalChem.SpectroscopyAndPhotochemistry.CircularDichroism.kuhnFactor_zero_iff
- FormalChem.SpectroscopyAndPhotochemistry.CircularDichroism.kuhnFactor_abs_le_two
- FormalChem.SpectroscopyAndPhotochemistry.CircularDichroism.asymmetryRatio_mem_Icc
- FormalChem.SpectroscopyAndPhotochemistry.CircularDichroism.firstOrderAbsorption_eq
- FormalChem.SpectroscopyAndPhotochemistry.CircularDichroism.rosenfeld_mean_and_difference
- FormalChem.SpectroscopyAndPhotochemistry.CircularDichroism.kuhnFactor_eq_four_rotationalStrength_div_dipoleStrength
- FormalChem.SpectroscopyAndPhotochemistry.CircularDichroism.rotationalStrength_abs_le
- FormalChem.SpectroscopyAndPhotochemistry.CircularDichroism.kuhnFactor_abs_le_dipole_norm_ratio
- FormalChem.SpectroscopyAndPhotochemistry.CircularDichroism.einstein_absorption_balance
- FormalChem.SpectroscopyAndPhotochemistry.CircularDichroism.sum_rotationalStrength_eq
- FormalChem.SpectroscopyAndPhotochemistry.CircularDichroism.kuhn_rosenfeld_sum_rule
```

### `SA-M5-W23-TwoLevelSystem-v1`

```yaml
record_id: SA-M5-W23-TwoLevelSystem-v1
audit_kind: catalog_entry
entry_id: M5-W23-TwoLevelSystem
module: FormalChem/StatisticalMechanics/TwoLevelSystem.lean
watched_files:
- Chemlib/StatisticalMechanics/MicrocanonicalEnsemble.lean
- FormalChem/StatisticalMechanics/TwoLevelSystem.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 086c7b7d619e1ad06ccfa0586fdeb0467392b0fa
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  gemini_4_neon: verified_faithful
  gpt_6_2_astra: verified_faithful
verdict: verified_faithful
audited_declarations_count: 36
audited_declarations:
- FormalChem.StatisticalMechanics.TwoLevelSystem.singlePartition_eq
- FormalChem.StatisticalMechanics.TwoLevelSystem.partition_eq
- FormalChem.StatisticalMechanics.TwoLevelSystem.level_probabilities
- FormalChem.StatisticalMechanics.TwoLevelSystem.population_ratio
- FormalChem.StatisticalMechanics.TwoLevelSystem.meanEnergy_eq_population
- FormalChem.StatisticalMechanics.TwoLevelSystem.logPartition_hasDerivAt
- FormalChem.StatisticalMechanics.TwoLevelSystem.canonicalEntropy_eq_gibbs
- FormalChem.StatisticalMechanics.TwoLevelSystem.meanEnergy_temperature_hasDerivAt
- FormalChem.StatisticalMechanics.TwoLevelSystem.schottky_cosh
- FormalChem.StatisticalMechanics.TwoLevelSystem.heatCapacity_pos
- FormalChem.StatisticalMechanics.TwoLevelSystem.heatCapacity_cold_limit
- FormalChem.StatisticalMechanics.TwoLevelSystem.heatCapacity_cold_asymptotic
- FormalChem.StatisticalMechanics.TwoLevelSystem.heatCapacity_hot_limit
- FormalChem.StatisticalMechanics.TwoLevelSystem.heatCapacity_hot_asymptotic
- FormalChem.StatisticalMechanics.TwoLevelSystem.schottky_hasDerivAt
- FormalChem.StatisticalMechanics.TwoLevelSystem.schottky_stationary_iff
- FormalChem.StatisticalMechanics.TwoLevelSystem.peakEquation_iff_coth
- FormalChem.StatisticalMechanics.TwoLevelSystem.peakEquation_iff_exp
- FormalChem.StatisticalMechanics.TwoLevelSystem.schottky_unique_root
- FormalChem.StatisticalMechanics.TwoLevelSystem.schottky_anomaly
- FormalChem.StatisticalMechanics.TwoLevelSystem.configuration_energy
- FormalChem.StatisticalMechanics.TwoLevelSystem.multiplicity
- FormalChem.StatisticalMechanics.TwoLevelSystem.shellEntropy_eq
- FormalChem.StatisticalMechanics.TwoLevelSystem.multiplicity_symmetric
- FormalChem.StatisticalMechanics.TwoLevelSystem.multiplicity_increasing
- FormalChem.StatisticalMechanics.TwoLevelSystem.multiplicity_central_max
- FormalChem.StatisticalMechanics.TwoLevelSystem.multiplicity_decreasing
- FormalChem.StatisticalMechanics.TwoLevelSystem.entropyPerSpin_eq
- FormalChem.StatisticalMechanics.TwoLevelSystem.entropyPerSpin_hasDerivAt
- FormalChem.StatisticalMechanics.TwoLevelSystem.entropyAtEnergy_hasDerivAt
- FormalChem.StatisticalMechanics.TwoLevelSystem.inverseTemperature_eq_entropy_deriv
- FormalChem.StatisticalMechanics.TwoLevelSystem.temperature_below_half
- FormalChem.StatisticalMechanics.TwoLevelSystem.entropy_maximum
- FormalChem.StatisticalMechanics.TwoLevelSystem.temperature_under_inversion
- FormalChem.StatisticalMechanics.TwoLevelSystem.entropyAtEnergy_monotonicity
- FormalChem.StatisticalMechanics.TwoLevelSystem.modelAssumptions_nonempty
```

### `SA-M5-W23-EnsembleEquivalence-v3`

```yaml
record_id: SA-M5-W23-EnsembleEquivalence-v3
audit_kind: catalog_entry
entry_id: M5-W23-EnsembleEquivalence
module: FormalChem/StatisticalMechanics/EnsembleEquivalence.lean
watched_files:
- Chemlib/StatisticalMechanics/FinsetEnsemble.lean
- Chemlib/StatisticalMechanics/MicrocanonicalEnsemble.lean
- FormalChem/StatisticalMechanics/EnsembleEquivalence.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 4585da219a7cefe9033811e30604c1cccb4ef924
scope: v0.12.0 in-place deduplication against chemlib (all registered statements preserved; prior mathematical caveats preserved)
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_faithful
  kimi_k3_1_pro: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  independent_of_author: true
  review_commit: 4585da219a7cefe9033811e30604c1cccb4ef924
audited_declarations_count: 32
audited_declarations:
- FormalChem.StatisticalMechanics.EnsembleEquivalence.logPartition_hasDerivAt
- FormalChem.StatisticalMechanics.EnsembleEquivalence.meanEnergy_hasDerivAt
- FormalChem.StatisticalMechanics.EnsembleEquivalence.logPartition_second_deriv
- FormalChem.StatisticalMechanics.EnsembleEquivalence.fluctuation_heatCapacity
- FormalChem.StatisticalMechanics.EnsembleEquivalence.partition_product
- FormalChem.StatisticalMechanics.EnsembleEquivalence.meanEnergy_product
- FormalChem.StatisticalMechanics.EnsembleEquivalence.variance_product
- FormalChem.StatisticalMechanics.EnsembleEquivalence.relative_width
- FormalChem.StatisticalMechanics.EnsembleEquivalence.relative_width_tendsto
- FormalChem.StatisticalMechanics.EnsembleEquivalence.chebyshev_density
- FormalChem.StatisticalMechanics.EnsembleEquivalence.chebyshev_tendsto
- FormalChem.StatisticalMechanics.EnsembleEquivalence.canonical_entropy_formula
- FormalChem.StatisticalMechanics.EnsembleEquivalence.canonical_entropy_density
- FormalChem.StatisticalMechanics.EnsembleEquivalence.free_energy_density
- FormalChem.StatisticalMechanics.EnsembleEquivalence.heat_capacity_density
- FormalChem.StatisticalMechanics.EnsembleEquivalence.legendre_bound
- FormalChem.StatisticalMechanics.EnsembleEquivalence.shellEntropy_legendre_bound
- FormalChem.StatisticalMechanics.EnsembleEquivalence.exists_dominant_level
- FormalChem.StatisticalMechanics.EnsembleEquivalence.polynomial_log_density
- FormalChem.StatisticalMechanics.EnsembleEquivalence.saddle_entropy_tendsto
- FormalChem.StatisticalMechanics.EnsembleEquivalence.partition_by_shells
- FormalChem.StatisticalMechanics.EnsembleEquivalence.exists_saddle_entropy_limit
- FormalChem.StatisticalMechanics.EnsembleEquivalence.entropy_slope_at_contact
- FormalChem.StatisticalMechanics.EnsembleEquivalence.legendre_heat_capacity
- FormalChem.StatisticalMechanics.EnsembleEquivalence.single_phase_equivalence
- FormalChem.StatisticalMechanics.EnsembleEquivalence.binary_entropy_limit
- FormalChem.StatisticalMechanics.EnsembleEquivalence.binary_shell_entropy
- FormalChem.StatisticalMechanics.EnsembleEquivalence.binary_legendre_duality
- FormalChem.StatisticalMechanics.EnsembleEquivalence.binary_canonical_entropy
- FormalChem.StatisticalMechanics.EnsembleEquivalence.binary_ensemble_equivalence
- FormalChem.StatisticalMechanics.EnsembleEquivalence.binary_free_energy
- FormalChem.StatisticalMechanics.EnsembleEquivalence.binary_heat_capacity
```

### `SA-M5-W23-FreeEnergyPerturbation-v3`

```yaml
record_id: SA-M5-W23-FreeEnergyPerturbation-v3
audit_kind: catalog_entry
entry_id: M5-W23-FreeEnergyPerturbation
module: FormalChem/StatisticalMechanics/FreeEnergyPerturbation.lean
watched_files:
- Chemlib/StatisticalMechanics/FinsetEnsemble.lean
- Chemlib/StatisticalMechanics/MicrocanonicalEnsemble.lean
- FormalChem/StatisticalMechanics/FreeEnergyPerturbation.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 6197494bc4f8f7d0c61b9090180d719767f46f8c
scope: v0.13.0 in-place deduplication / hygiene refresh after chemlib v0.13.0 migration
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_with_caveats
  kimi_k3_1_pro: verified_faithful
verdict: verified_with_caveats
caveats:
- Finite microstate sets with counting measure and inverse temperature beta = 1/(k T).
- All identities concern exact ensemble expectations rather than sampled estimators.
- Free energies are compared at fixed microstate set and reference, with no continuum limit taken.
provenance:
  independent_of_author: true
  review_commit: 6197494bc4f8f7d0c61b9090180d719767f46f8c
audited_declarations_count: 19
audited_declarations:
- FormalChem.StatisticalMechanics.FreeEnergyPerturbation.partition_pos
- FormalChem.StatisticalMechanics.FreeEnergyPerturbation.weight_sum
- FormalChem.StatisticalMechanics.FreeEnergyPerturbation.weight_on_shell
- FormalChem.StatisticalMechanics.FreeEnergyPerturbation.zwanzig
- FormalChem.StatisticalMechanics.FreeEnergyPerturbation.zwanzig_forward_reverse
- FormalChem.StatisticalMechanics.FreeEnergyPerturbation.constant_shift
- FormalChem.StatisticalMechanics.FreeEnergyPerturbation.zero_shift
- FormalChem.StatisticalMechanics.FreeEnergyPerturbation.gibbs_bogoliubov
- FormalChem.StatisticalMechanics.FreeEnergyPerturbation.variance_nonneg
- FormalChem.StatisticalMechanics.FreeEnergyPerturbation.freeEnergy_path_hasDerivAt
- FormalChem.StatisticalMechanics.FreeEnergyPerturbation.thermodynamic_integration
- FormalChem.StatisticalMechanics.FreeEnergyPerturbation.thermodynamic_integration_eq_zwanzig
- FormalChem.StatisticalMechanics.FreeEnergyPerturbation.coupling_freeEnergy_hasDerivAt
- FormalChem.StatisticalMechanics.FreeEnergyPerturbation.coupling_freeEnergy_second
- FormalChem.StatisticalMechanics.FreeEnergyPerturbation.cumulants_at_zero
- FormalChem.StatisticalMechanics.FreeEnergyPerturbation.coupling_freeEnergy_concave
- FormalChem.StatisticalMechanics.FreeEnergyPerturbation.linear_thermodynamic_integration
- FormalChem.StatisticalMechanics.FreeEnergyPerturbation.second_order_cumulant
- FormalChem.StatisticalMechanics.FreeEnergyPerturbation.two_state_truncation_strict
```

### `SA-M5-W23-MolecularSpanningTrees-v1`

```yaml
record_id: SA-M5-W23-MolecularSpanningTrees-v1
audit_kind: catalog_entry
entry_id: M5-W23-MolecularSpanningTrees
module: FormalChem/Structure/MolecularSpanningTrees.lean
watched_files:
- Chemlib/Foundations/MatrixTree.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/Structure/MolecularGraph.lean
- FormalChem/Structure/MolecularSpanningTrees.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 086c7b7d619e1ad06ccfa0586fdeb0467392b0fa
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  gemini_4_neon: verified_faithful
  gpt_6_2_astra: verified_faithful
verdict: verified_faithful
audited_declarations_count: 23
audited_declarations:
- FormalChem.Structure.MolecularSpanningTrees.treeCount_pos_iff_connected
- FormalChem.Structure.MolecularSpanningTrees.treeCount_of_isTree
- FormalChem.Structure.MolecularSpanningTrees.oriented_treeCount_eq
- FormalChem.Structure.MolecularSpanningTrees.oriented_laplacian_eq
- FormalChem.Structure.MolecularSpanningTrees.principal_minor_eq_treeCount
- FormalChem.Structure.MolecularSpanningTrees.cofactor_eq_treeCount
- FormalChem.Structure.MolecularSpanningTrees.charpoly_derivative_at_zero
- FormalChem.Structure.MolecularSpanningTrees.charpoly_coeff_one
- FormalChem.Structure.MolecularSpanningTrees.abs_charpoly_coeff_one
- FormalChem.Structure.MolecularSpanningTrees.reverse_charpoly_coeff_one
- FormalChem.Structure.MolecularSpanningTrees.adjugate_eq_treeCount
- FormalChem.Structure.MolecularSpanningTrees.lapMatrix_charpoly_coeff_one
- FormalChem.Structure.MolecularSpanningTrees.abs_lapMatrix_charpoly_coeff_one
- FormalChem.Structure.MolecularSpanningTrees.delete_isTree_iff_not_isBridge
- FormalChem.Structure.MolecularSpanningTrees.delete_isTree_iff_mem_cycle
- FormalChem.Structure.MolecularSpanningTrees.unicyclic_cycle_edges_unique
- FormalChem.Structure.MolecularSpanningTrees.treeCount_eq_cycle_length
- FormalChem.Structure.MolecularSpanningTrees.cycleRank_one_iff
- FormalChem.Structure.MolecularSpanningTrees.exists_cycle_of_cycleRank_one
- FormalChem.Structure.MolecularSpanningTrees.treeCount_cycleGraph
- FormalChem.Structure.MolecularSpanningTrees.cyclopropane_treeCount
- FormalChem.Structure.MolecularSpanningTrees.cyclohexane_treeCount
- FormalChem.Structure.MolecularSpanningTrees.methylcyclopropane_treeCount
```

### `SA-M5-W23-ConnectivityIndex-v1`

```yaml
record_id: SA-M5-W23-ConnectivityIndex-v1
audit_kind: catalog_entry
entry_id: M5-W23-ConnectivityIndex
module: FormalChem/Structure/ConnectivityIndex.lean
watched_files:
- Chemlib/Meta/SimpSets.lean
- Chemlib/Structure/DegreeSequences.lean
- Chemlib/Structure/MolecularGraph.lean
- FormalChem/Structure/ConnectivityIndex.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 086c7b7d619e1ad06ccfa0586fdeb0467392b0fa
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  gemini_4_neon: verified_faithful
  gpt_6_2_astra: verified_faithful
verdict: verified_faithful
audited_declarations_count: 16
audited_declarations:
- FormalChem.Structure.ConnectivityIndex.randicIndex_nonneg
- FormalChem.Structure.ConnectivityIndex.randicIndex_le_active
- FormalChem.Structure.ConnectivityIndex.randicIndex_le_half
- FormalChem.Structure.ConnectivityIndex.randicIndex_eq_active_iff
- FormalChem.Structure.ConnectivityIndex.randicIndex_eq_half_iff
- FormalChem.Structure.ConnectivityIndex.randicIndex_iso
- FormalChem.Structure.ConnectivityIndex.randicIndex_components
- FormalChem.Structure.ConnectivityIndex.randicIndex_disjointUnion
- FormalChem.Structure.ConnectivityIndex.randicIndex_tree_upper
- FormalChem.Structure.ConnectivityIndex.randicIndex_path
- FormalChem.Structure.ConnectivityIndex.randicIndex_tree_upper_eq_iff
- FormalChem.Structure.ConnectivityIndex.path_three_counterexample
- FormalChem.Structure.ConnectivityIndex.randicIndex_star
- FormalChem.Structure.ConnectivityIndex.randicIndex_tree_lower
- FormalChem.Structure.ConnectivityIndex.randicIndex_isopentane
- FormalChem.Structure.ConnectivityIndex.pentane_branching_order
```

### `SA-M5-W23-SurfaceDiffusion-v1`

```yaml
record_id: SA-M5-W23-SurfaceDiffusion-v1
audit_kind: catalog_entry
entry_id: M5-W23-SurfaceDiffusion
module: FormalChem/SurfaceAndCatalysis/SurfaceDiffusion.lean
watched_files:
- Chemlib/Dynamics/Flow.lean
- Chemlib/Dynamics/ScalarFlows.lean
- Chemlib/Kinetics/ArrheniusLaw.lean
- Chemlib/Kinetics/MassAction.lean
- Chemlib/Kinetics/Network.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/StatisticalMechanics/BoltzmannGibbs.lean
- Chemlib/StatisticalMechanics/Equipartition.lean
- Chemlib/SurfaceAndCatalysis/ArrheniusLaw.lean
- Chemlib/SurfaceAndCatalysis/LangmuirIsotherm.lean
- FormalChem/SurfaceAndCatalysis/SurfaceDiffusion.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 086c7b7d619e1ad06ccfa0586fdeb0467392b0fa
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  gemini_4_neon: verified_faithful
  gpt_6_2_astra: verified_faithful
verdict: verified_faithful
audited_declarations_count: 19
audited_declarations:
- FormalChem.SurfaceAndCatalysis.SurfaceDiffusion.walk_mean_zero
- FormalChem.SurfaceAndCatalysis.SurfaceDiffusion.walk_coordinate_msd
- FormalChem.SurfaceAndCatalysis.SurfaceDiffusion.walk_msd
- FormalChem.SurfaceAndCatalysis.SurfaceDiffusion.poisson_firstMoment_hasSum
- FormalChem.SurfaceAndCatalysis.SurfaceDiffusion.poissonExpectation_eq_measure_sum
- FormalChem.SurfaceAndCatalysis.SurfaceDiffusion.poisson_msd
- FormalChem.SurfaceAndCatalysis.SurfaceDiffusion.poisson_variance_one
- FormalChem.SurfaceAndCatalysis.SurfaceDiffusion.einstein_limit
- FormalChem.SurfaceAndCatalysis.SurfaceDiffusion.diffusivity_one
- FormalChem.SurfaceAndCatalysis.SurfaceDiffusion.diffusivity_two
- FormalChem.SurfaceAndCatalysis.SurfaceDiffusion.diffusivity_three
- FormalChem.SurfaceAndCatalysis.SurfaceDiffusion.activated_eq_arrhenius
- FormalChem.SurfaceAndCatalysis.SurfaceDiffusion.activated_pos
- FormalChem.SurfaceAndCatalysis.SurfaceDiffusion.activated_hasDerivAt
- FormalChem.SurfaceAndCatalysis.SurfaceDiffusion.activated_deriv_pos
- FormalChem.SurfaceAndCatalysis.SurfaceDiffusion.activated_strictMonoOn
- FormalChem.SurfaceAndCatalysis.SurfaceDiffusion.activated_tendsto_zero
- FormalChem.SurfaceAndCatalysis.SurfaceDiffusion.activated_tendsto_atTop
- FormalChem.SurfaceAndCatalysis.SurfaceDiffusion.arrheniusPlot_slope
```

### `SA-M5-W24-MaxwellConstruction-v3`

```yaml
record_id: SA-M5-W24-MaxwellConstruction-v3
audit_kind: catalog_entry
entry_id: M5-W24-MaxwellConstruction
module: FormalChem/Thermodynamics/MaxwellConstruction.lean
watched_files:
- Chemlib/Thermodynamics/VanDerWaals.lean
- FormalChem/Thermodynamics/MaxwellConstruction.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 4585da219a7cefe9033811e30604c1cccb4ef924
scope: v0.12.0 namespace migration / transitive dependency refresh after chemlib v0.12.0 promotion and Stereochemistry deduplication
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_with_caveats
  kimi_k3_1_pro: verified_faithful
verdict: verified_with_caveats
caveats:
- A subcritical isotherm with a loop containing both stable branches, single-valued on each branch, with outer volume bounds
  covering the full spinodal interval.
- No critical fluctuation corrections are included, and the concrete example is a van der Waals fluid.
provenance:
  independent_of_author: true
  review_commit: 4585da219a7cefe9033811e30604c1cccb4ef924
audited_declarations_count: 23
audited_declarations:
- FormalChem.Thermodynamics.MaxwellConstruction.area_eq_gibbs_sub
- FormalChem.Thermodynamics.MaxwellConstruction.spinodal_pressure_lt
- FormalChem.Thermodynamics.MaxwellConstruction.branch_roots
- FormalChem.Thermodynamics.MaxwellConstruction.phi_eq_gibbs_sub
- FormalChem.Thermodynamics.MaxwellConstruction.phi_strictAntiOn
- FormalChem.Thermodynamics.MaxwellConstruction.phi_continuousOn
- FormalChem.Thermodynamics.MaxwellConstruction.roots_strictly_bracket_spinodals
- FormalChem.Thermodynamics.MaxwellConstruction.equalArea_iff_equalGibbs
- FormalChem.Thermodynamics.MaxwellConstruction.equalGibbs_iff_supportingTangent
- FormalChem.Thermodynamics.MaxwellConstruction.equal_lobes_iff
- FormalChem.Thermodynamics.MaxwellConstruction.lobe_areas_pos
- FormalChem.Thermodynamics.MaxwellConstruction.phi_endpoint_signs
- FormalChem.Thermodynamics.MaxwellConstruction.existsUnique_coexistence
- FormalChem.Thermodynamics.MaxwellConstruction.phi_near_spinodals
- FormalChem.Thermodynamics.MaxwellConstruction.existsUnique_equal_lobes
- FormalChem.Thermodynamics.MaxwellConstruction.example_subcritical
- FormalChem.Thermodynamics.MaxwellConstruction.example_helmholtz_deriv
- FormalChem.Thermodynamics.MaxwellConstruction.example_spinodal_signs
- FormalChem.Thermodynamics.MaxwellConstruction.example_compressibility_signs
- FormalChem.Thermodynamics.MaxwellConstruction.example_stable_unstable_branches
- FormalChem.Thermodynamics.MaxwellConstruction.example_loop
- FormalChem.Thermodynamics.MaxwellConstruction.example_unique_coexistence
- FormalChem.Thermodynamics.MaxwellConstruction.example_global_gibbs_minima
```

### `SA-M5-W24-VirialExpansion-v4`

```yaml
record_id: SA-M5-W24-VirialExpansion-v4
audit_kind: catalog_entry
entry_id: M5-W24-VirialExpansion
module: FormalChem/Thermodynamics/VirialExpansion.lean
watched_files:
- Chemlib/Thermodynamics/VanDerWaals.lean
- FormalChem/Thermodynamics/VirialExpansion.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 4585da219a7cefe9033811e30604c1cccb4ef924
scope: v0.12.0 namespace migration / transitive dependency refresh after chemlib v0.12.0 promotion and Stereochemistry deduplication
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_with_caveats
  kimi_k3_1_pro: verified_faithful
verdict: verified_with_caveats
caveats:
- Molar-density virial series in the convergence domain b times rho below one, with the hard-core diameter twice the molecular
  radius.
- The microscopic Mayer integral is a number-density coefficient requiring unit conversion for molar use, only truncated orders
  are analysed, and the square-well law uses beta = 1/(k T).
provenance:
  independent_of_author: true
  review_commit: 4585da219a7cefe9033811e30604c1cccb4ef924
audited_declarations_count: 24
audited_declarations:
- FormalChem.Thermodynamics.VirialExpansion.compressibility_pressure_eq
- FormalChem.Thermodynamics.VirialExpansion.vdwZ_zero
- FormalChem.Thermodynamics.VirialExpansion.vdwRemainder_eq
- FormalChem.Thermodynamics.VirialExpansion.vdwTail_hasSum
- FormalChem.Thermodynamics.VirialExpansion.vdwExpansion
- FormalChem.Thermodynamics.VirialExpansion.vdwSecond_at_boyle
- FormalChem.Thermodynamics.VirialExpansion.vdwSecond_sign
- FormalChem.Thermodynamics.VirialExpansion.vdwAbsRemainder_eq
- FormalChem.Thermodynamics.VirialExpansion.vdwAbsRemainder_bound
- FormalChem.Thermodynamics.VirialExpansion.vdwRemainder_gt_quadratic
- FormalChem.Thermodynamics.VirialExpansion.vdwFirstOrder_error
- FormalChem.Thermodynamics.VirialExpansion.vdwCubicRemainder
- FormalChem.Thermodynamics.VirialExpansion.vdwAbsRemainder_limit
- FormalChem.Thermodynamics.VirialExpansion.remainder_le_of_nonpositive_tail
- FormalChem.Thermodynamics.VirialExpansion.mayer_nonpos
- FormalChem.Thermodynamics.VirialExpansion.pairSecond_nonneg
- FormalChem.Thermodynamics.VirialExpansion.pairSecond_mono
- FormalChem.Thermodynamics.VirialExpansion.hardSphere_second
- FormalChem.Thermodynamics.VirialExpansion.squareWell_second
- FormalChem.Thermodynamics.VirialExpansion.squareWell_strictMono
- FormalChem.Thermodynamics.VirialExpansion.squareWell_boyle_unique
- FormalChem.Thermodynamics.VirialExpansion.density_taylor
- FormalChem.Thermodynamics.VirialExpansion.density_firstOrder_error
- FormalChem.Thermodynamics.VirialExpansion.density_absRemainder_limit
```

### `SA-M5-W24-JouleThomson-v3`

```yaml
record_id: SA-M5-W24-JouleThomson-v3
audit_kind: catalog_entry
entry_id: M5-W24-JouleThomson
module: FormalChem/Thermodynamics/JouleThomson.lean
watched_files:
- Chemlib/Thermodynamics/MaxwellRelations.lean
- Chemlib/Thermodynamics/VanDerWaals.lean
- FormalChem/Thermodynamics/JouleThomson.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 4585da219a7cefe9033811e30604c1cccb4ef924
scope: v0.12.0 namespace migration / transitive dependency refresh after chemlib v0.12.0 promotion and Stereochemistry deduplication
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_with_caveats
  kimi_k3_1_pro: verified_faithful
verdict: verified_with_caveats
caveats:
- Steady adiabatic throttling of a single-phase fixed-composition fluid with negligible kinetic and potential energy changes,
  on a regular C^2 isenthalp with nonzero isobaric heat capacity.
- Two-phase throttling is excluded, and fluid-specific results use the truncated second virial or single-branch van der Waals
  equation of state.
provenance:
  independent_of_author: true
  review_commit: 4585da219a7cefe9033811e30604c1cccb4ef924
audited_declarations_count: 20
audited_declarations:
- FormalChem.Thermodynamics.JouleThomson.entropy_pressure_partial
- FormalChem.Thermodynamics.JouleThomson.enthalpy_pressure_partial
- FormalChem.Thermodynamics.JouleThomson.gibbsChart_enthalpy_response
- FormalChem.Thermodynamics.JouleThomson.isenthalpic_slope
- FormalChem.Thermodynamics.JouleThomson.inversion_iff
- FormalChem.Thermodynamics.JouleThomson.idealGas_responses
- FormalChem.Thermodynamics.JouleThomson.idealGas_thermal_expansion
- FormalChem.Thermodynamics.JouleThomson.pressureDrop_cools
- FormalChem.Thermodynamics.JouleThomson.pressureDrop_heats
- FormalChem.Thermodynamics.JouleThomson.idealGas_throttling
- FormalChem.Thermodynamics.JouleThomson.virial_responses
- FormalChem.Thermodynamics.JouleThomson.virial_boyle_iff
- FormalChem.Thermodynamics.JouleThomson.virial_vanDerWaals_inversion
- FormalChem.Thermodynamics.JouleThomson.inversion_iff_pressure_partials
- FormalChem.Thermodynamics.JouleThomson.vanDerWaals_inversion
- FormalChem.Thermodynamics.JouleThomson.inversionPressure_maximum
- FormalChem.Thermodynamics.JouleThomson.inversionPeak_critical_ratios
- FormalChem.Thermodynamics.JouleThomson.inversionTemperature_dilute_limit
- FormalChem.Thermodynamics.JouleThomson.inversionTemperature_lt_dilute_limit
- FormalChem.Thermodynamics.JouleThomson.modelAssumptions_nonempty
```

### `SA-M5-W24-ActivityCoefficientsDebyeHuckel-v1`

```yaml
record_id: SA-M5-W24-ActivityCoefficientsDebyeHuckel-v1
audit_kind: catalog_entry
entry_id: M5-W24-ActivityCoefficientsDebyeHuckel
module: FormalChem/AnalyticalChemistry/ActivityCoefficientsDebyeHuckel.lean
watched_files:
- Chemlib/ComputationalChemistry/ImplicitSolvationContinuum.lean
- Chemlib/Electrochemistry/DebyeHuckelActivity.lean
- FormalChem/AnalyticalChemistry/ActivityCoefficientsDebyeHuckel.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 086c7b7d619e1ad06ccfa0586fdeb0467392b0fa
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  gemini_4_neon: verified_with_caveats
  gpt_6_2_astra: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 26
audited_declarations:
- FormalChem.AnalyticalChemistry.ActivityCoefficientsDebyeHuckel.exterior_poissonBoltzmann
- FormalChem.AnalyticalChemistry.ActivityCoefficientsDebyeHuckel.exterior_field_matching
- FormalChem.AnalyticalChemistry.ActivityCoefficientsDebyeHuckel.finiteChargingEnergy_eq
- FormalChem.AnalyticalChemistry.ActivityCoefficientsDebyeHuckel.finiteChargingEnergy_screening_factor
- FormalChem.AnalyticalChemistry.ActivityCoefficientsDebyeHuckel.log10_extendedMeanActivity
- FormalChem.AnalyticalChemistry.ActivityCoefficientsDebyeHuckel.singleIon_charging_law
- FormalChem.AnalyticalChemistry.ActivityCoefficientsDebyeHuckel.log_mean_from_charging
- FormalChem.AnalyticalChemistry.ActivityCoefficientsDebyeHuckel.meanActivity_from_charging
- FormalChem.AnalyticalChemistry.ActivityCoefficientsDebyeHuckel.neutral_mean_squared_charge
- FormalChem.AnalyticalChemistry.ActivityCoefficientsDebyeHuckel.log10_mean_of_singleIon_laws
- FormalChem.AnalyticalChemistry.ActivityCoefficientsDebyeHuckel.meanActivity_gauge_invariant
- FormalChem.AnalyticalChemistry.ActivityCoefficientsDebyeHuckel.extendedLogMean_hasDerivAt
- FormalChem.AnalyticalChemistry.ActivityCoefficientsDebyeHuckel.extendedLogMean_deriv_neg
- FormalChem.AnalyticalChemistry.ActivityCoefficientsDebyeHuckel.extendedLogMean_strictAntiOn
- FormalChem.AnalyticalChemistry.ActivityCoefficientsDebyeHuckel.extendedMeanActivity_hasDerivAt
- FormalChem.AnalyticalChemistry.ActivityCoefficientsDebyeHuckel.extendedMeanActivity_deriv_neg
- FormalChem.AnalyticalChemistry.ActivityCoefficientsDebyeHuckel.extendedMeanActivity_strictAntiOn
- FormalChem.AnalyticalChemistry.ActivityCoefficientsDebyeHuckel.extendedMeanActivity_bounds
- FormalChem.AnalyticalChemistry.ActivityCoefficientsDebyeHuckel.extendedMeanActivity_tendsto_one
- FormalChem.AnalyticalChemistry.ActivityCoefficientsDebyeHuckel.extendedLogMean_tendsto_atTop
- FormalChem.AnalyticalChemistry.ActivityCoefficientsDebyeHuckel.log_ratio_tendsto_one
- FormalChem.AnalyticalChemistry.ActivityCoefficientsDebyeHuckel.finiteSizeCorrection_eq
- FormalChem.AnalyticalChemistry.ActivityCoefficientsDebyeHuckel.finiteSizeCorrection_pos
- FormalChem.AnalyticalChemistry.ActivityCoefficientsDebyeHuckel.limitingActivity_lt_extended
- FormalChem.AnalyticalChemistry.ActivityCoefficientsDebyeHuckel.finiteSizeCorrection_div_strength_tendsto
- FormalChem.AnalyticalChemistry.ActivityCoefficientsDebyeHuckel.finiteSizeCorrection_strictMonoOn_size
```

### `SA-M5-W24-AdiabaticReactor-v5`

```yaml
record_id: SA-M5-W24-AdiabaticReactor-v5
audit_kind: catalog_entry
entry_id: M5-W24-AdiabaticReactor
module: FormalChem/ChemicalEngineering/AdiabaticReactor.lean
watched_files:
- Chemlib/ChemicalEngineering/Reactors.lean
- Chemlib/Thermodynamics/LegendreStability.lean
- FormalChem/ChemicalEngineering/AdiabaticReactor.lean
- FormalChem/ChemicalEngineering/ReactionEnthalpy.lean
- lake-manifest.json
- lean-toolchain
audited_commit: de75f6e50398d0b103a240736233c4b238979d8b
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_faithful
  deepseek_v4_1_flash: verified_with_caveats
verdict: verified_with_caveats
caveats:
- Constant density and heat capacities, zero reaction heat-capacity change, and no shaft work or heat transfer; stability
  is the scalar slope criterion with positive thermal inertia rather than full transient dynamics.
provenance:
  independent_of_author: true
  generating_model_family: gpt
  review_commit: de75f6e50398d0b103a240736233c4b238979d8b
audited_declarations_count: 15
audited_declarations:
- FormalChem.ChemicalEngineering.AdiabaticReactor.enthalpy_balance_iff
- FormalChem.ChemicalEngineering.AdiabaticReactor.exothermic_rise
- FormalChem.ChemicalEngineering.AdiabaticReactor.endothermic_temperature_strictAnti
- FormalChem.ChemicalEngineering.AdiabaticReactor.rise_strictAnti_capacity
- FormalChem.ChemicalEngineering.AdiabaticReactor.massConversion_mem
- FormalChem.ChemicalEngineering.AdiabaticReactor.residence_time_iff
- FormalChem.ChemicalEngineering.AdiabaticReactor.intersection_iff
- FormalChem.ChemicalEngineering.AdiabaticReactor.coupled_balances_iff
- FormalChem.ChemicalEngineering.AdiabaticReactor.steady_temperature_bounds
- FormalChem.ChemicalEngineering.AdiabaticReactor.exists_steady
- FormalChem.ChemicalEngineering.AdiabaticReactor.unique_heat_intersection
- FormalChem.ChemicalEngineering.AdiabaticReactor.unique_heat_intersection_of_sup_lt
- FormalChem.ChemicalEngineering.AdiabaticReactor.consecutive_stability
- FormalChem.ChemicalEngineering.AdiabaticReactor.first_steady_stable
- FormalChem.ChemicalEngineering.AdiabaticReactor.arrhenius_three_steady
```

### `SA-M5-W24-AxialDispersion-v3`

```yaml
record_id: SA-M5-W24-AxialDispersion-v3
audit_kind: catalog_entry
entry_id: M5-W24-AxialDispersion
module: FormalChem/ChemicalEngineering/AxialDispersion.lean
watched_files:
- Chemlib/ChemicalEngineering/Reactors.lean
- FormalChem/ChemicalEngineering/AxialDispersion.lean
- FormalChem/ChemicalEngineering/ResidenceTimeDistribution.lean
- lake-manifest.json
- lean-toolchain
audited_commit: de75f6e50398d0b103a240736233c4b238979d8b
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_faithful
  deepseek_v4_1_flash: verified_with_caveats
verdict: verified_with_caveats
caveats:
- Closed-closed Danckwerts boundary conditions with constant velocity and first-order decay; open-open variance 2/Pe + 8/Pe^2
  is defined and its zero-Pe limit proved without an in-file derivation of that variance formula.
provenance:
  independent_of_author: true
  generating_model_family: gpt
  review_commit: de75f6e50398d0b103a240736233c4b238979d8b
audited_declarations_count: 20
audited_declarations:
- FormalChem.ChemicalEngineering.AxialDispersion.closedVariance_eq
- FormalChem.ChemicalEngineering.AxialDispersion.closedVariance_moment
- FormalChem.ChemicalEngineering.AxialDispersion.closedVariance_from_balances
- FormalChem.ChemicalEngineering.AxialDispersion.closedVariance_at_zero
- FormalChem.ChemicalEngineering.AxialDispersion.closedVariance_atTop
- FormalChem.ChemicalEngineering.AxialDispersion.closedVariance_derivative
- FormalChem.ChemicalEngineering.AxialDispersion.closedVariance_strictAnti
- FormalChem.ChemicalEngineering.AxialDispersion.closedVariance_ideal_bounds
- FormalChem.ChemicalEngineering.AxialDispersion.closedVariance_mem_Ioo
- FormalChem.ChemicalEngineering.AxialDispersion.openVariance_at_zero
- FormalChem.ChemicalEngineering.AxialDispersion.conversion_strictMono
- FormalChem.ChemicalEngineering.AxialDispersion.conversion_at_zero
- FormalChem.ChemicalEngineering.AxialDispersion.conversion_atTop
- FormalChem.ChemicalEngineering.AxialDispersion.conversion_ideal_bounds
- FormalChem.ChemicalEngineering.AxialDispersion.ideal_space_times
- FormalChem.ChemicalEngineering.AxialDispersion.concentration_derivatives
- FormalChem.ChemicalEngineering.AxialDispersion.concentration_solves
- FormalChem.ChemicalEngineering.AxialDispersion.conversion_eq_outlet
- FormalChem.ChemicalEngineering.AxialDispersion.wehner_wilhelm
- FormalChem.ChemicalEngineering.AxialDispersion.concentration_unique
```

### `SA-M5-W24-MembraneSeparation-v3`

```yaml
record_id: SA-M5-W24-MembraneSeparation-v3
audit_kind: catalog_entry
entry_id: M5-W24-MembraneSeparation
module: FormalChem/ChemicalEngineering/MembraneSeparation.lean
watched_files:
- Chemlib/ChemicalEngineering/HenryLaw.lean
- Chemlib/Foundations/Premises.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/Thermodynamics/ChemicalEquilibrium.lean
- Chemlib/Thermodynamics/ChemicalPotential.lean
- Chemlib/Thermodynamics/GibbsDuhem.lean
- Chemlib/Thermodynamics/GibbsHelmholtz.lean
- Chemlib/Thermodynamics/MaxwellRelations.lean
- Chemlib/Thermodynamics/OpenThermodynamics.lean
- FormalChem/ChemicalEngineering/MembraneSeparation.lean
- lake-manifest.json
- lean-toolchain
audited_commit: de75f6e50398d0b103a240736233c4b238979d8b
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_faithful
  deepseek_v4_1_flash: verified_with_caveats
verdict: verified_with_caveats
caveats:
- Ideal isothermal solution-diffusion slab with constant diffusivities and Henry sorption; the mixed-stage Weller-Steiner
  solution reaches ideal selectivity only in the infinite-pressure-ratio limit.
provenance:
  independent_of_author: true
  generating_model_family: gpt
  review_commit: de75f6e50398d0b103a240736233c4b238979d8b
audited_declarations_count: 22
audited_declarations:
- FormalChem.ChemicalEngineering.MembraneSeparation.sorption_eq
- FormalChem.ChemicalEngineering.MembraneSeparation.idealSelectivity_factorization
- FormalChem.ChemicalEngineering.MembraneSeparation.permeance_ratio
- FormalChem.ChemicalEngineering.MembraneSeparation.stageCut_balance
- FormalChem.ChemicalEngineering.MembraneSeparation.stageCut_enrichment
- FormalChem.ChemicalEngineering.MembraneSeparation.cumulativeFraction_eq
- FormalChem.ChemicalEngineering.MembraneSeparation.cumulativeFraction_weighted
- FormalChem.ChemicalEngineering.MembraneSeparation.cumulativeFraction_bounds
- FormalChem.ChemicalEngineering.MembraneSeparation.cumulativeFraction_strictBounds
- FormalChem.ChemicalEngineering.MembraneSeparation.wellerSteiner_of_fluxes
- FormalChem.ChemicalEngineering.MembraneSeparation.wellerSteiner_iff_quadratic
- FormalChem.ChemicalEngineering.MembraneSeparation.existsUnique_permeate
- FormalChem.ChemicalEngineering.MembraneSeparation.permeateFraction_spec
- FormalChem.ChemicalEngineering.MembraneSeparation.enrichment_lt_pressureRatio
- FormalChem.ChemicalEngineering.MembraneSeparation.separationFactor_bounds
- FormalChem.ChemicalEngineering.MembraneSeparation.pressureRatio_counterexample
- FormalChem.ChemicalEngineering.MembraneSeparation.permeateFraction_strictMonoOn
- FormalChem.ChemicalEngineering.MembraneSeparation.separationFactor_strictMonoOn
- FormalChem.ChemicalEngineering.MembraneSeparation.permeateFraction_tendsto_atTop
- FormalChem.ChemicalEngineering.MembraneSeparation.permeateFraction_tendsto_one
- FormalChem.ChemicalEngineering.MembraneSeparation.separationFactor_tendsto_atTop
- FormalChem.ChemicalEngineering.MembraneSeparation.separationFactor_tendsto_one
```

### `SA-M5-W24-TikhonovReduction-v2`

```yaml
record_id: SA-M5-W24-TikhonovReduction-v2
audit_kind: catalog_entry
entry_id: M5-W24-TikhonovReduction
module: FormalChem/Dynamics/TikhonovReduction.lean
watched_files:
- Chemlib/Dynamics/Flow.lean
- Chemlib/Dynamics/LinearSystems.lean
- Chemlib/Kinetics/MassAction.lean
- Chemlib/Kinetics/Network.lean
- Chemlib/Meta/SimpSets.lean
- FormalChem/Dynamics/TikhonovReduction.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 895d2657a9fece609ddbc9538e61ad7b2027a695
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  gemini_4_neon: verified_faithful
  gpt_6_2_astra: verified_faithful
verdict: verified_faithful
audited_declarations_count: 20
audited_declarations:
- FormalChem.Dynamics.TikhonovReduction.Model.root_iff
- FormalChem.Dynamics.TikhonovReduction.Model.reduced_iff
- FormalChem.Dynamics.TikhonovReduction.Model.frozen_exponential
- FormalChem.Dynamics.TikhonovReduction.Model.fast_energy_bound
- FormalChem.Dynamics.TikhonovReduction.Model.fast_bound
- FormalChem.Dynamics.TikhonovReduction.Model.slow_bound
- FormalChem.Dynamics.TikhonovReduction.Model.slow_sup_bound
- FormalChem.Dynamics.TikhonovReduction.Model.fast_reduced_bound
- FormalChem.Dynamics.TikhonovReduction.Model.uniform_convergence
- FormalChem.Dynamics.TikhonovReduction.Model.sup_convergence
- FormalChem.Dynamics.TikhonovReduction.Model.logarithmic_layer
- FormalChem.Dynamics.TikhonovReduction.Model.prepared_bound
- FormalChem.Dynamics.TikhonovReduction.Model.fixed_tolerance_layer
- FormalChem.Dynamics.TikhonovReduction.matrix_dissipative
- FormalChem.Dynamics.TikhonovReduction.generator_action
- FormalChem.Dynamics.TikhonovReduction.generator_hurwitz
- FormalChem.Dynamics.TikhonovReduction.generator_lyapunov
- FormalChem.Dynamics.TikhonovReduction.relaxation_solution
- FormalChem.Dynamics.TikhonovReduction.relaxation_errors
- FormalChem.Dynamics.TikhonovReduction.relaxation_convergence
```

### `SA-M5-W24-KohlrauschConductivity-v3`

```yaml
record_id: SA-M5-W24-KohlrauschConductivity-v3
audit_kind: catalog_entry
entry_id: M5-W24-KohlrauschConductivity
module: FormalChem/Electrochemistry/KohlrauschConductivity.lean
watched_files:
- Chemlib/ComputationalChemistry/ImplicitSolvationContinuum.lean
- Chemlib/Electrochemistry/DebyeHuckelActivity.lean
- Chemlib/Foundations/Premises.lean
- Chemlib/Foundations/Units.lean
- Chemlib/Meta/Attributes.lean
- Chemlib/Meta/DimEq.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/PolymerAndSoftMatter/StokesEinstein.lean
- Chemlib/StatisticalMechanics/Equipartition.lean
- Chemlib/StatisticalMechanics/RandomWalkDiffusion.lean
- FormalChem/Electrochemistry/KohlrauschConductivity.lean
- lake-manifest.json
- lean-toolchain
audited_commit: acac4857689624f5072d1f110b5be39605800162
scope: derivation_depth_dual_blind_audit
derived_status: fresh
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_with_caveats
  kimi_k3_1_pro: verified_with_caveats
verdict: verified_with_caveats
caveats:
- The Stokes drag balance, Nernst-Einstein, and Walden-product chain assumes isolated spherical ions in a Newtonian solvent
  with linear Stokes drag, thermal equilibrium, and fixed positive effective hydrodynamic radii a_i, charges z_i, and stoichiometry
  nu_i at infinite dilution, excluding ion-ion correlations, ion pairing, and solvation changes.
- Walden-product viscosity invariance holds only at infinite dilution for fixed a_i, z_i, and nu_i; changes in solvation or
  effective radius break the invariance, and the upstream harmonic-trap stiffness cancels from the final identities.
- The Onsager limiting law retains supplied first-order phenomenological relaxation and electrophoretic responses linear in
  inverse Debye length (kappa proportional to sqrt(c)); hydrodynamic derivation of these coefficients, high-field (Wien) effects,
  and higher-order screening terms are excluded.
provenance:
  independent_of_author: true
  review_commit: acac4857689624f5072d1f110b5be39605800162
audited_declarations_count: 23
audited_declarations:
- FormalChem.Electrochemistry.KohlrauschConductivity.conductivity_div_concentration
- FormalChem.Electrochemistry.KohlrauschConductivity.independent_migration
- FormalChem.Electrochemistry.KohlrauschConductivity.binary_independent_migration
- FormalChem.Electrochemistry.KohlrauschConductivity.weak_electrolyte_difference
- FormalChem.Electrochemistry.KohlrauschConductivity.transport_number_tendsto
- FormalChem.Electrochemistry.KohlrauschConductivity.limiting_transport_numbers_sum
- FormalChem.Electrochemistry.KohlrauschConductivity.screening_along_dilution
- FormalChem.Electrochemistry.KohlrauschConductivity.molarSum_corrected
- FormalChem.Electrochemistry.KohlrauschConductivity.debye_huckel_onsager
- FormalChem.Electrochemistry.KohlrauschConductivity.onsagerLine_hasDerivAt
- FormalChem.Electrochemistry.KohlrauschConductivity.onsagerConductivity_hasDerivAt
- FormalChem.Electrochemistry.KohlrauschConductivity.onsager_slopes_neg
- FormalChem.Electrochemistry.KohlrauschConductivity.slope_from_ionic_parameters
- FormalChem.Electrochemistry.KohlrauschConductivity.onsager_physical_bounds
- FormalChem.Electrochemistry.KohlrauschConductivity.onsagerLine_strictAntiOn
- FormalChem.Electrochemistry.KohlrauschConductivity.onsagerConductivity_strictAntiOn
- FormalChem.Electrochemistry.KohlrauschConductivity.onsager_ratio_tendsto
- FormalChem.Electrochemistry.KohlrauschConductivity.onsager_normalized_decrement
- FormalChem.Electrochemistry.KohlrauschConductivity.electricalMobility_of_force_balance
- FormalChem.Electrochemistry.KohlrauschConductivity.nernstEinstein_mobility_eq
- FormalChem.Electrochemistry.KohlrauschConductivity.nernstEinstein_ionConductivity
- FormalChem.Electrochemistry.KohlrauschConductivity.nernstEinstein_molarSum
- FormalChem.Electrochemistry.KohlrauschConductivity.walden_product_invariant
```

### `SA-M5-W24-WarburgImpedance-v1`

```yaml
record_id: SA-M5-W24-WarburgImpedance-v1
audit_kind: catalog_entry
entry_id: M5-W24-WarburgImpedance
module: FormalChem/Electrochemistry/WarburgImpedance.lean
watched_files:
- Chemlib/ChemicalEngineering/Transport.lean
- Chemlib/Electrochemistry/ElectrochemicalPotential.lean
- Chemlib/Electrochemistry/NernstEquation.lean
- Chemlib/Foundations/Premises.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/Thermodynamics/ChemicalEquilibrium.lean
- Chemlib/Thermodynamics/ChemicalPotential.lean
- Chemlib/Thermodynamics/GibbsHelmholtz.lean
- Chemlib/Thermodynamics/MaxwellRelations.lean
- Chemlib/Thermodynamics/OpenThermodynamics.lean
- FormalChem/Electrochemistry/RandlesSevcik.lean
- FormalChem/Electrochemistry/WarburgImpedance.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 086c7b7d619e1ad06ccfa0586fdeb0467392b0fa
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  gemini_4_neon: verified_faithful
  gpt_6_2_astra: verified_faithful
verdict: verified_faithful
audited_declarations_count: 21
audited_declarations:
- FormalChem.Electrochemistry.WarburgImpedance.waveNumber_sq
- FormalChem.Electrochemistry.WarburgImpedance.concentration_hasDerivAt
- FormalChem.Electrochemistry.WarburgImpedance.harmonic_diffusion
- FormalChem.Electrochemistry.WarburgImpedance.concentration_boundary
- FormalChem.Electrochemistry.WarburgImpedance.concentration_decay
- FormalChem.Electrochemistry.WarburgImpedance.concentration_unique
- FormalChem.Electrochemistry.WarburgImpedance.surfaceFlux_eq
- FormalChem.Electrochemistry.WarburgImpedance.surfaceFlux_eq_principal_sqrt
- FormalChem.Electrochemistry.WarburgImpedance.surfaceFlux_bijective
- FormalChem.Electrochemistry.WarburgImpedance.nernst_linearization
- FormalChem.Electrochemistry.WarburgImpedance.warburg_impedance
- FormalChem.Electrochemistry.WarburgImpedance.impedance_components
- FormalChem.Electrochemistry.WarburgImpedance.impedance_magnitudes
- FormalChem.Electrochemistry.WarburgImpedance.impedance_arg
- FormalChem.Electrochemistry.WarburgImpedance.components_strictAntiOn
- FormalChem.Electrochemistry.WarburgImpedance.components_hasDerivAt
- FormalChem.Electrochemistry.WarburgImpedance.components_frequency_limits
- FormalChem.Electrochemistry.WarburgImpedance.nyquist_ray
- FormalChem.Electrochemistry.WarburgImpedance.nyquist_slope
- FormalChem.Electrochemistry.WarburgImpedance.randles_series_nyquist
- FormalChem.Electrochemistry.WarburgImpedance.modelAssumptions_nonempty
```

### `SA-M5-W24-KohlerActivation-v2`

```yaml
record_id: SA-M5-W24-KohlerActivation-v2
audit_kind: catalog_entry
entry_id: M5-W24-KohlerActivation
module: FormalChem/EnvironmentalAndGeochemistry/KohlerActivation.lean
watched_files:
- Chemlib/Foundations/Premises.lean
- Chemlib/PolymerAndSoftMatter/WettingCapillarity.lean
- Chemlib/Thermodynamics/LegendreStability.lean
- FormalChem/EnvironmentalAndGeochemistry/KohlerActivation.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 895d2657a9fece609ddbc9538e61ad7b2027a695
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  gemini_4_neon: verified_with_caveats
  gpt_6_2_astra: verified_faithful
verdict: verified_with_caveats
audited_declarations_count: 19
audited_declarations:
- FormalChem.EnvironmentalAndGeochemistry.KohlerActivation.raoultLog_firstOrder
- FormalChem.EnvironmentalAndGeochemistry.KohlerActivation.kohlerCurve
- FormalChem.EnvironmentalAndGeochemistry.KohlerActivation.excessSaturation_firstOrder
- FormalChem.EnvironmentalAndGeochemistry.KohlerActivation.logSupersaturation_hasDerivAt
- FormalChem.EnvironmentalAndGeochemistry.KohlerActivation.logSupersaturation_deriv
- FormalChem.EnvironmentalAndGeochemistry.KohlerActivation.stationary_iff
- FormalChem.EnvironmentalAndGeochemistry.KohlerActivation.strictBranches
- FormalChem.EnvironmentalAndGeochemistry.KohlerActivation.criticalValue
- FormalChem.EnvironmentalAndGeochemistry.KohlerActivation.strictGlobalMaximum
- FormalChem.EnvironmentalAndGeochemistry.KohlerActivation.soluteCoefficient_volume
- FormalChem.EnvironmentalAndGeochemistry.KohlerActivation.soluteScaling
- FormalChem.EnvironmentalAndGeochemistry.KohlerActivation.curvatureScaling
- FormalChem.EnvironmentalAndGeochemistry.KohlerActivation.dryRadiusScaling
- FormalChem.EnvironmentalAndGeochemistry.KohlerActivation.criticalSupersaturation_strictAnti
- FormalChem.EnvironmentalAndGeochemistry.KohlerActivation.subcriticalEquilibria
- FormalChem.EnvironmentalAndGeochemistry.KohlerActivation.supercriticalGap
- FormalChem.EnvironmentalAndGeochemistry.KohlerActivation.supercriticalGrowth
- FormalChem.EnvironmentalAndGeochemistry.KohlerActivation.exists_supercriticalTrajectory
- FormalChem.EnvironmentalAndGeochemistry.KohlerActivation.modelAssumptions_nonempty
```

### `SA-M5-W24-LogarithmicNorm-v3`

```yaml
record_id: SA-M5-W24-LogarithmicNorm-v3
audit_kind: catalog_entry
entry_id: M5-W24-LogarithmicNorm
module: FormalChem/Foundations/LogarithmicNorm.lean
watched_files:
- FormalChem/Foundations/Gershgorin.lean
- FormalChem/Foundations/LogarithmicNorm.lean
- lake-manifest.json
- lean-toolchain
audited_commit: de75f6e50398d0b103a240736233c4b238979d8b
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_faithful
  deepseek_v4_1_flash: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  independent_of_author: true
  generating_model_family: gpt
  review_commit: de75f6e50398d0b103a240736233c4b238979d8b
audited_declarations_count: 17
audited_declarations:
- FormalChem.Foundations.LogarithmicNorm.tendsto_measure
- FormalChem.Foundations.LogarithmicNorm.abs_measure_le
- FormalChem.Foundations.LogarithmicNorm.measure_smul
- FormalChem.Foundations.LogarithmicNorm.measure_add_le
- FormalChem.Foundations.LogarithmicNorm.measure_scalar_one
- FormalChem.Foundations.LogarithmicNorm.measure_add_scalar_one
- FormalChem.Foundations.LogarithmicNorm.solution_upper
- FormalChem.Foundations.LogarithmicNorm.solution_lower
- FormalChem.Foundations.LogarithmicNorm.norm_exp_le
- FormalChem.Foundations.LogarithmicNorm.strict_contraction
- FormalChem.Foundations.LogarithmicNorm.solution_tendsto_zero
- FormalChem.Foundations.LogarithmicNorm.eigenvalue_re_le
- FormalChem.Foundations.LogarithmicNorm.euler_norm_sq
- FormalChem.Foundations.LogarithmicNorm.measure_eq_rayleigh
- FormalChem.Foundations.LogarithmicNorm.measure_isGreatest_symmetricPart
- FormalChem.Foundations.LogarithmicNorm.measure_linfty
- FormalChem.Foundations.LogarithmicNorm.measure_l1
```

### `SA-M5-W24-KramersEscape-v2`

```yaml
record_id: SA-M5-W24-KramersEscape-v2
audit_kind: catalog_entry
entry_id: M5-W24-KramersEscape
module: FormalChem/Kinetics/KramersEscape.lean
watched_files:
- Chemlib/Kinetics/ArrheniusLaw.lean
- Chemlib/Kinetics/CollisionTheory.lean
- Chemlib/Kinetics/DiffusionControlled.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/StatisticalMechanics/Equipartition.lean
- FormalChem/Kinetics/KramersEscape.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 895d2657a9fece609ddbc9538e61ad7b2027a695
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  gemini_4_neon: verified_with_caveats
  gpt_6_2_astra: verified_faithful
verdict: verified_with_caveats
audited_declarations_count: 27
audited_declarations:
- FormalChem.Kinetics.KramersEscape.langevin_mode_iff
- FormalChem.Kinetics.KramersEscape.unstableMode_unique
- FormalChem.Kinetics.KramersEscape.transmission_formula
- FormalChem.Kinetics.KramersEscape.transmission_strictAnti
- FormalChem.Kinetics.KramersEscape.transmission_bounds
- FormalChem.Kinetics.KramersEscape.spatialRate_weak_limit
- FormalChem.Kinetics.KramersEscape.spatialRate_strong_limit
- FormalChem.Kinetics.KramersEscape.spatialRate_overdamped_ratio
- FormalChem.Kinetics.KramersEscape.spatialRate_to_smoluchowski
- FormalChem.Kinetics.KramersEscape.energyRate_linear
- FormalChem.Kinetics.KramersEscape.energyRate_hasDerivAt
- FormalChem.Kinetics.KramersEscape.energyRate_strictMono
- FormalChem.Kinetics.KramersEscape.energyRate_weak_limit
- FormalChem.Kinetics.KramersEscape.escapeRate_product
- FormalChem.Kinetics.KramersEscape.escapeRate_resistances
- FormalChem.Kinetics.KramersEscape.escapeRate_bounds
- FormalChem.Kinetics.KramersEscape.escapeRate_weak_limits
- FormalChem.Kinetics.KramersEscape.escapeRate_strong_limits
- FormalChem.Kinetics.KramersEscape.overdampedBridge_resistances
- FormalChem.Kinetics.KramersEscape.overdampedBridge_product_bounds
- FormalChem.Kinetics.KramersEscape.overdampedBridge_limits
- FormalChem.Kinetics.KramersEscape.turnoverAt_unique
- FormalChem.Kinetics.KramersEscape.overdampedBridge_turnover
- FormalChem.Kinetics.KramersEscape.escapeRate_turnover
- FormalChem.Kinetics.KramersEscape.overdampedPeak_eq
- FormalChem.Kinetics.KramersEscape.escapeRate_peak_gt_overdamped
- FormalChem.Kinetics.KramersEscape.escapeRate_turnover_gt_overdamped
```

### `SA-M5-W24-MadelungLattice-v1`

```yaml
record_id: SA-M5-W24-MadelungLattice-v1
audit_kind: catalog_entry
entry_id: M5-W24-MadelungLattice
module: FormalChem/MaterialsAndSolidState/MadelungLattice.lean
watched_files:
- Chemlib/MaterialsAndSolidState/BornLandeLattice.lean
- Chemlib/Thermodynamics/LegendreStability.lean
- FormalChem/MaterialsAndSolidState/MadelungLattice.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 086c7b7d619e1ad06ccfa0586fdeb0467392b0fa
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  gemini_4_neon: verified_faithful
  gpt_6_2_astra: verified_faithful
verdict: verified_faithful
audited_declarations_count: 23
audited_declarations:
- FormalChem.MaterialsAndSolidState.MadelungLattice.madelung_dilate
- FormalChem.MaterialsAndSolidState.MadelungLattice.madelung_orient
- FormalChem.MaterialsAndSolidState.MadelungLattice.madelung_eq_of_coordination
- FormalChem.MaterialsAndSolidState.MadelungLattice.coulombEnergy_eq
- FormalChem.MaterialsAndSolidState.MadelungLattice.coulombEnergy_dilate
- FormalChem.MaterialsAndSolidState.MadelungLattice.latticeEnergy_eq
- FormalChem.MaterialsAndSolidState.MadelungLattice.bornLande_lattice_analysis
- FormalChem.MaterialsAndSolidState.MadelungLattice.chainSum_eq_symmetric_interval
- FormalChem.MaterialsAndSolidState.MadelungLattice.chainSum_tendsto
- FormalChem.MaterialsAndSolidState.MadelungLattice.chain_limit_bounds
- FormalChem.MaterialsAndSolidState.MadelungLattice.chain_limit_pos
- FormalChem.MaterialsAndSolidState.MadelungLattice.chain_absolute_diverges
- FormalChem.MaterialsAndSolidState.MadelungLattice.unbalancedChain_tendsto
- FormalChem.MaterialsAndSolidState.MadelungLattice.nacl_absolute_diverges
- FormalChem.MaterialsAndSolidState.MadelungLattice.product_norm_absolute_diverges
- FormalChem.MaterialsAndSolidState.MadelungLattice.first_cube_neutral
- FormalChem.MaterialsAndSolidState.MadelungLattice.second_cube_neutral
- FormalChem.MaterialsAndSolidState.MadelungLattice.first_cube_value
- FormalChem.MaterialsAndSolidState.MadelungLattice.first_cube_bounds
- FormalChem.MaterialsAndSolidState.MadelungLattice.second_cube_bounds
- FormalChem.MaterialsAndSolidState.MadelungLattice.mem_firstShell
- FormalChem.MaterialsAndSolidState.MadelungLattice.firstShell_charge
- FormalChem.MaterialsAndSolidState.MadelungLattice.firstShell_non_neutral
```

### `SA-M5-W24-ClassicalNucleation-v1`

```yaml
record_id: SA-M5-W24-ClassicalNucleation-v1
audit_kind: catalog_entry
entry_id: M5-W24-ClassicalNucleation
module: FormalChem/MaterialsAndSolidState/ClassicalNucleation.lean
watched_files:
- Chemlib/Dynamics/Flow.lean
- Chemlib/Kinetics/MassAction.lean
- Chemlib/Kinetics/Network.lean
- Chemlib/MaterialsAndSolidState/AvramiKinetics.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/Thermodynamics/LegendreStability.lean
- FormalChem/MaterialsAndSolidState/ClassicalNucleation.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 086c7b7d619e1ad06ccfa0586fdeb0467392b0fa
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  gemini_4_neon: verified_faithful
  gpt_6_2_astra: verified_faithful
verdict: verified_faithful
audited_declarations_count: 26
audited_declarations:
- FormalChem.MaterialsAndSolidState.ClassicalNucleation.formationEnergy_hasDerivAt
- FormalChem.MaterialsAndSolidState.ClassicalNucleation.formationEnergy_deriv
- FormalChem.MaterialsAndSolidState.ClassicalNucleation.formationEnergy_second
- FormalChem.MaterialsAndSolidState.ClassicalNucleation.criticalRadius_pos
- FormalChem.MaterialsAndSolidState.ClassicalNucleation.positive_critical_iff
- FormalChem.MaterialsAndSolidState.ClassicalNucleation.critical_curvature
- FormalChem.MaterialsAndSolidState.ClassicalNucleation.formationEnergy_strictMonoOn
- FormalChem.MaterialsAndSolidState.ClassicalNucleation.formationEnergy_strictAntiOn
- FormalChem.MaterialsAndSolidState.ClassicalNucleation.critical_strict_global_max
- FormalChem.MaterialsAndSolidState.ClassicalNucleation.critical_strict_local_max
- FormalChem.MaterialsAndSolidState.ClassicalNucleation.growth_threshold
- FormalChem.MaterialsAndSolidState.ClassicalNucleation.barrier_at_critical
- FormalChem.MaterialsAndSolidState.ClassicalNucleation.critical_force_instability
- FormalChem.MaterialsAndSolidState.ClassicalNucleation.negative_curvature_force_strictMonoOn
- FormalChem.MaterialsAndSolidState.ClassicalNucleation.criticalRadius_force_hasDerivAt
- FormalChem.MaterialsAndSolidState.ClassicalNucleation.barrier_force_hasDerivAt
- FormalChem.MaterialsAndSolidState.ClassicalNucleation.force_dependence
- FormalChem.MaterialsAndSolidState.ClassicalNucleation.surface_dependence
- FormalChem.MaterialsAndSolidState.ClassicalNucleation.turnbull_scaling
- FormalChem.MaterialsAndSolidState.ClassicalNucleation.steadyRate_strictMonoOn
- FormalChem.MaterialsAndSolidState.ClassicalNucleation.fixedThermal_undercooling_strictMonoOn
- FormalChem.MaterialsAndSolidState.ClassicalNucleation.fixedThermal_superexponential
- FormalChem.MaterialsAndSolidState.ClassicalNucleation.fixedThermal_tendsto_zero
- FormalChem.MaterialsAndSolidState.ClassicalNucleation.undercooledRate_nose
- FormalChem.MaterialsAndSolidState.ClassicalNucleation.undercooledRate_unique_max
- FormalChem.MaterialsAndSolidState.ClassicalNucleation.avrami_acceleration
```

### `SA-M5-W25-DLVOColloids-v5`

```yaml
record_id: SA-M5-W25-DLVOColloids-v5
audit_kind: catalog_entry
entry_id: M5-W25-DLVOColloids
module: FormalChem/PolymerAndSoftMatter/DLVOColloids.lean
watched_files:
- Chemlib/ComputationalChemistry/ImplicitSolvationContinuum.lean
- Chemlib/Electrochemistry/DebyeHuckelActivity.lean
- Chemlib/Foundations/Premises.lean
- Chemlib/PolymerAndSoftMatter/StokesEinstein.lean
- Chemlib/StatisticalMechanics/Equipartition.lean
- Chemlib/StatisticalMechanics/RandomWalkDiffusion.lean
- FormalChem/PolymerAndSoftMatter/DLVOColloids.lean
- FormalChem/PolymerAndSoftMatter/SmoluchowskiCoagulation.lean
- lake-manifest.json
- lean-toolchain
audited_commit: de75f6e50398d0b103a240736233c4b238979d8b
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_with_caveats
  deepseek_v4_1_flash: verified_with_caveats
verdict: verified_with_caveats
caveats:
- Pair potential uses Derjaguin sphere-sphere 1/h dispersion and constant-surface-potential screened Coulomb repulsion, excluding
  hydration, steric, and charge-regulation forces and planar 1/h^2 geometry.
- Sticking probability is postulated as exp(-Vmax/kT) rather than derived from the barrier, and Schulze-Hardy/CCC results
  assume a symmetric z:z electrolyte with constant high-potential gamma0.
provenance:
  independent_of_author: true
  generating_model_family: gpt
  review_commit: de75f6e50398d0b103a240736233c4b238979d8b
audited_declarations_count: 25
audited_declarations:
- FormalChem.PolymerAndSoftMatter.DLVOColloids.vdw_sphere_inv_first_power
- FormalChem.PolymerAndSoftMatter.DLVOColloids.vdw_planar_inv_second_power
- FormalChem.PolymerAndSoftMatter.DLVOColloids.potential_hasDerivAt
- FormalChem.PolymerAndSoftMatter.DLVOColloids.signSlope_hasDerivAt
- FormalChem.PolymerAndSoftMatter.DLVOColloids.potential_deriv
- FormalChem.PolymerAndSoftMatter.DLVOColloids.potential_deriv_eq_signSlope
- FormalChem.PolymerAndSoftMatter.DLVOColloids.signSlope_continuous
- FormalChem.PolymerAndSoftMatter.DLVOColloids.potential_continuousOn
- FormalChem.PolymerAndSoftMatter.DLVOColloids.potential_le_bound
- FormalChem.PolymerAndSoftMatter.DLVOColloids.potential_neg_of_lt_critical
- FormalChem.PolymerAndSoftMatter.DLVOColloids.critical_tangency
- FormalChem.PolymerAndSoftMatter.DLVOColloids.potential_tendsto_atBot
- FormalChem.PolymerAndSoftMatter.DLVOColloids.potential_tendsto_zero_atTop
- FormalChem.PolymerAndSoftMatter.DLVOColloids.potential_eventually_neg_atTop
- FormalChem.PolymerAndSoftMatter.DLVOColloids.signSlope_deriv
- FormalChem.PolymerAndSoftMatter.DLVOColloids.exists_primary_barrier_secondary_min
- FormalChem.PolymerAndSoftMatter.DLVOColloids.debyeLength_sq_symmetric
- FormalChem.PolymerAndSoftMatter.DLVOColloids.tanh_tendsto_one_atTop
- FormalChem.PolymerAndSoftMatter.DLVOColloids.gamma0_tendsto_one
- FormalChem.PolymerAndSoftMatter.DLVOColloids.cccConc_proportional
- FormalChem.PolymerAndSoftMatter.DLVOColloids.cccConc_inv_sixth_power
- FormalChem.PolymerAndSoftMatter.DLVOColloids.cccConc_valence_ratio
- FormalChem.PolymerAndSoftMatter.DLVOColloids.cccConc_satisfies_tangency
- FormalChem.PolymerAndSoftMatter.DLVOColloids.stickingProbability_mem_Icc
- FormalChem.PolymerAndSoftMatter.DLVOColloids.coagulation_bridge
```

### `SA-M5-W25-OnsagerNematic-v3`

```yaml
record_id: SA-M5-W25-OnsagerNematic-v3
audit_kind: catalog_entry
entry_id: M5-W25-OnsagerNematic
module: FormalChem/PolymerAndSoftMatter/OnsagerNematic.lean
watched_files:
- Chemlib/Meta/SimpSets.lean
- Chemlib/StatisticalMechanics/BoltzmannGibbs.lean
- FormalChem/PolymerAndSoftMatter/MaierSaupeNematic.lean
- FormalChem/PolymerAndSoftMatter/OnsagerNematic.lean
- lake-manifest.json
- lean-toolchain
audited_commit: e883850d8250613acd4739dcafac80f76fbf6a98
scope: Wave A boilerplate ModelAssumptions retirement full-module dual-blind re-audit (27 declarations)
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_faithful
  kimi_k3_1_pro: verified_with_caveats
verdict: verified_with_caveats
caveats:
- Coexistence concentration and order-parameter jump are established within the single-mode P2 trial family; higher Legendre
  modes and full two-phase density partitioning are outside the proved scope.
provenance:
  independent_of_author: true
  review_commit: e883850d8250613acd4739dcafac80f76fbf6a98
audited_declarations_count: 27
audited_declarations:
- FormalChem.PolymerAndSoftMatter.OnsagerNematic.isoSinAverage_eq
- FormalChem.PolymerAndSoftMatter.OnsagerNematic.onsager_second_virial
- FormalChem.PolymerAndSoftMatter.OnsagerNematic.kernel_P2_coefficient
- FormalChem.PolymerAndSoftMatter.OnsagerNematic.cubic_invariant
- FormalChem.PolymerAndSoftMatter.OnsagerNematic.cubic_invariant_pos
- FormalChem.PolymerAndSoftMatter.OnsagerNematic.entropy_zero
- FormalChem.PolymerAndSoftMatter.OnsagerNematic.entropy_nonneg
- FormalChem.PolymerAndSoftMatter.OnsagerNematic.entropy_pos
- FormalChem.PolymerAndSoftMatter.OnsagerNematic.entropy_eq_zero_iff
- FormalChem.PolymerAndSoftMatter.OnsagerNematic.landau_entropy
- FormalChem.PolymerAndSoftMatter.OnsagerNematic.landau_expansion
- FormalChem.PolymerAndSoftMatter.OnsagerNematic.packing_from_kernel
- FormalChem.PolymerAndSoftMatter.OnsagerNematic.spinodal_coefficient_zero_iff
- FormalChem.PolymerAndSoftMatter.OnsagerNematic.spinodal_critical_density
- FormalChem.PolymerAndSoftMatter.OnsagerNematic.isotropic_unstable
- FormalChem.PolymerAndSoftMatter.OnsagerNematic.isotropic_locally_stable
- FormalChem.PolymerAndSoftMatter.OnsagerNematic.coexistence
- FormalChem.PolymerAndSoftMatter.OnsagerNematic.first_order_below_spinodal
- FormalChem.PolymerAndSoftMatter.OnsagerNematic.order_parameter_jump
- FormalChem.PolymerAndSoftMatter.OnsagerNematic.transitionConcentration_pos
- FormalChem.PolymerAndSoftMatter.OnsagerNematic.transitionConcentration_lt_spinodal
- FormalChem.PolymerAndSoftMatter.OnsagerNematic.transition_density_gives_concentration
- FormalChem.PolymerAndSoftMatter.OnsagerNematic.transition_volume_fraction_eq
- FormalChem.PolymerAndSoftMatter.OnsagerNematic.transition_volume_fraction_strictAnti
- FormalChem.PolymerAndSoftMatter.OnsagerNematic.transition_density_scaling
- FormalChem.PolymerAndSoftMatter.OnsagerNematic.transition_density_strictAnti_length
- FormalChem.PolymerAndSoftMatter.OnsagerNematic.transition_density_strictAnti_diameter
```

### `SA-M5-W25-ManningCondensation-v3`

```yaml
record_id: SA-M5-W25-ManningCondensation-v3
audit_kind: catalog_entry
entry_id: M5-W25-ManningCondensation
module: FormalChem/PolymerAndSoftMatter/ManningCondensation.lean
watched_files:
- Chemlib/ComputationalChemistry/ImplicitSolvationContinuum.lean
- Chemlib/Electrochemistry/DebyeHuckelActivity.lean
- FormalChem/PolymerAndSoftMatter/ManningCondensation.lean
- lake-manifest.json
- lean-toolchain
audited_commit: d619f4c214b7f965dafdaea574a49d9c2761f45c
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_with_caveats
  gpt_6_3_astra: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 32
audited_declarations:
- FormalChem.PolymerAndSoftMatter.ManningCondensation.bjerrumLength_pos
- FormalChem.PolymerAndSoftMatter.ManningCondensation.coulombPotential_bjerrumLength
- FormalChem.PolymerAndSoftMatter.ManningCondensation.manningParameter_pos
- FormalChem.PolymerAndSoftMatter.ManningCondensation.configIntegral_converges_of_lt_one
- FormalChem.PolymerAndSoftMatter.ManningCondensation.configIntegral_diverges_of_eq_one
- FormalChem.PolymerAndSoftMatter.ManningCondensation.configIntegral_diverges_of_one_lt
- FormalChem.PolymerAndSoftMatter.ManningCondensation.configIntegral_diverges_of_one_le
- FormalChem.PolymerAndSoftMatter.ManningCondensation.condensedFraction_of_le_one
- FormalChem.PolymerAndSoftMatter.ManningCondensation.condensedFraction_of_one_lt
- FormalChem.PolymerAndSoftMatter.ManningCondensation.condensedFraction_monovalent
- FormalChem.PolymerAndSoftMatter.ManningCondensation.condensedFraction_monovalent_spacing
- FormalChem.PolymerAndSoftMatter.ManningCondensation.effectiveManning_of_le_one
- FormalChem.PolymerAndSoftMatter.ManningCondensation.effectiveManning_of_one_lt
- FormalChem.PolymerAndSoftMatter.ManningCondensation.effectiveManning_indep_above
- FormalChem.PolymerAndSoftMatter.ManningCondensation.effectiveSpacing_of_le_one
- FormalChem.PolymerAndSoftMatter.ManningCondensation.effectiveSpacing_of_one_lt
- FormalChem.PolymerAndSoftMatter.ManningCondensation.effectiveSpacing_monovalent_eq_bjerrum
- FormalChem.PolymerAndSoftMatter.ManningCondensation.effectiveSpacing_indep_above
- FormalChem.PolymerAndSoftMatter.ManningCondensation.condensedFraction_strictMonoOn
- FormalChem.PolymerAndSoftMatter.ManningCondensation.condensedFraction_tendsto_threshold
- FormalChem.PolymerAndSoftMatter.ManningCondensation.condensedFraction_tendsto_threshold_right
- FormalChem.PolymerAndSoftMatter.ManningCondensation.condensedFraction_tendsto_atTop
- FormalChem.PolymerAndSoftMatter.ManningCondensation.osmoticCoefficient_of_le_one
- FormalChem.PolymerAndSoftMatter.ManningCondensation.osmoticCoefficient_of_one_lt
- FormalChem.PolymerAndSoftMatter.ManningCondensation.osmoticCoefficient_threshold_eq_half
- FormalChem.PolymerAndSoftMatter.ManningCondensation.osmoticCoefficient_tendsto_threshold
- FormalChem.PolymerAndSoftMatter.ManningCondensation.osmoticCoefficient_strictAntiOn
- FormalChem.PolymerAndSoftMatter.ManningCondensation.osmoticCoefficient_mem_Ioo
- FormalChem.PolymerAndSoftMatter.ManningCondensation.freeCounterionOsmotic_eq_half
- FormalChem.PolymerAndSoftMatter.ManningCondensation.freeCounterionOsmotic_indep_above
- FormalChem.PolymerAndSoftMatter.ManningCondensation.osmoticPressurePerLength_eq
- FormalChem.PolymerAndSoftMatter.ManningCondensation.osmoticPressurePerLength_indep_of_b
```

### `SA-M5-W25-LaserGain-v2`

```yaml
record_id: SA-M5-W25-LaserGain-v2
audit_kind: catalog_entry
entry_id: M5-W25-LaserGain
module: FormalChem/SpectroscopyAndPhotochemistry/LaserGain.lean
watched_files:
- Chemlib/Foundations/Premises.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/SpectroscopyAndPhotochemistry/EinsteinCoefficients.lean
- Chemlib/StatisticalMechanics/BoltzmannGibbs.lean
- Chemlib/StatisticalMechanics/HarmonicOscillatorEnsemble.lean
- FormalChem/SpectroscopyAndPhotochemistry/LaserGain.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 895d2657a9fece609ddbc9538e61ad7b2027a695
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  gemini_4_neon: verified_with_caveats
  gpt_6_2_astra: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 33
audited_declarations:
- FormalChem.SpectroscopyAndPhotochemistry.LaserGain.GainMedium.crossSection_pos
- FormalChem.SpectroscopyAndPhotochemistry.LaserGain.GainMedium.netStimulatedRate_eq
- FormalChem.SpectroscopyAndPhotochemistry.LaserGain.intensity_hasDerivAt
- FormalChem.SpectroscopyAndPhotochemistry.LaserGain.intensity_unique
- FormalChem.SpectroscopyAndPhotochemistry.LaserGain.intensity_gt_iff
- FormalChem.SpectroscopyAndPhotochemistry.LaserGain.intensity_eq_iff
- FormalChem.SpectroscopyAndPhotochemistry.LaserGain.intensity_lt_iff
- FormalChem.SpectroscopyAndPhotochemistry.LaserGain.amplification_iff
- FormalChem.SpectroscopyAndPhotochemistry.LaserGain.transparency_iff
- FormalChem.SpectroscopyAndPhotochemistry.LaserGain.absorption_iff
- FormalChem.SpectroscopyAndPhotochemistry.LaserGain.thermal_no_inversion
- FormalChem.SpectroscopyAndPhotochemistry.LaserGain.thresholdGain_pos
- FormalChem.SpectroscopyAndPhotochemistry.LaserGain.roundTripGain_eq_one_iff
- FormalChem.SpectroscopyAndPhotochemistry.LaserGain.roundTripGain_gt_one_iff
- FormalChem.SpectroscopyAndPhotochemistry.LaserGain.gain_above_threshold_iff
- FormalChem.SpectroscopyAndPhotochemistry.LaserGain.ssInversion_eq
- FormalChem.SpectroscopyAndPhotochemistry.LaserGain.saturatedGain_from_inversion
- FormalChem.SpectroscopyAndPhotochemistry.LaserGain.saturatedGain_zero
- FormalChem.SpectroscopyAndPhotochemistry.LaserGain.saturatedGain_half
- FormalChem.SpectroscopyAndPhotochemistry.LaserGain.saturatedGain_strictAntiOn
- FormalChem.SpectroscopyAndPhotochemistry.LaserGain.saturatedGain_tendsto_zero
- FormalChem.SpectroscopyAndPhotochemistry.LaserGain.photonFlux_zero
- FormalChem.SpectroscopyAndPhotochemistry.LaserGain.Iss_eq
- FormalChem.SpectroscopyAndPhotochemistry.LaserGain.Iss_strictMono
- FormalChem.SpectroscopyAndPhotochemistry.LaserGain.Iss_pos
- FormalChem.SpectroscopyAndPhotochemistry.LaserGain.gain_clamping
- FormalChem.SpectroscopyAndPhotochemistry.LaserGain.Iss_rest
- FormalChem.SpectroscopyAndPhotochemistry.LaserGain.below_threshold_sat_lt
- FormalChem.SpectroscopyAndPhotochemistry.LaserGain.below_threshold_flux_neg
- FormalChem.SpectroscopyAndPhotochemistry.LaserGain.below_threshold_unique_rest
- FormalChem.SpectroscopyAndPhotochemistry.LaserGain.above_threshold_unique_rest
- FormalChem.SpectroscopyAndPhotochemistry.LaserGain.above_threshold_flux_pos
- FormalChem.SpectroscopyAndPhotochemistry.LaserGain.above_threshold_flux_neg
```

### `SA-M5-W25-SpinEcho-v2`

```yaml
record_id: SA-M5-W25-SpinEcho-v2
audit_kind: catalog_entry
entry_id: M5-W25-SpinEcho
module: FormalChem/SpectroscopyAndPhotochemistry/SpinEcho.lean
watched_files:
- FormalChem/SpectroscopyAndPhotochemistry/ChemicalShift.lean
- FormalChem/SpectroscopyAndPhotochemistry/SpinEcho.lean
- lake-manifest.json
- lean-toolchain
audited_commit: e883850d8250613acd4739dcafac80f76fbf6a98
scope: Wave A boilerplate ModelAssumptions retirement full-module dual-blind re-audit (34 declarations)
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_with_caveats
  deepseek_v4_1_flash: verified_with_caveats
verdict: verified_with_caveats
caveats:
- Diffusion attenuation enters through the closed-form phaseVariance definition rather than a derivation from the Bloch-Torrey
  PDE; J-modulation, radiation damping, multi-spin cross relaxation, and finite-pulse dynamics are excluded.
provenance:
  independent_of_author: true
  review_commit: e883850d8250613acd4739dcafac80f76fbf6a98
audited_declarations_count: 34
audited_declarations:
- FormalChem.SpectroscopyAndPhotochemistry.SpinEcho.larmorOffset_eq_shielding_gap
- FormalChem.SpectroscopyAndPhotochemistry.SpinEcho.larmorOffset_self
- FormalChem.SpectroscopyAndPhotochemistry.SpinEcho.transverseRate_re
- FormalChem.SpectroscopyAndPhotochemistry.SpinEcho.transverseSol_zero
- FormalChem.SpectroscopyAndPhotochemistry.SpinEcho.transverseSol_hasDerivAt
- FormalChem.SpectroscopyAndPhotochemistry.SpinEcho.transverseSol_unique
- FormalChem.SpectroscopyAndPhotochemistry.SpinEcho.transverseSol_norm
- FormalChem.SpectroscopyAndPhotochemistry.SpinEcho.echoSol_eq_transverseSol
- FormalChem.SpectroscopyAndPhotochemistry.SpinEcho.echoSol_hasDerivAt
- FormalChem.SpectroscopyAndPhotochemistry.SpinEcho.echoSol_at_pulse
- FormalChem.SpectroscopyAndPhotochemistry.SpinEcho.echoSol_at_echo
- FormalChem.SpectroscopyAndPhotochemistry.SpinEcho.echoSol_offset_independent
- FormalChem.SpectroscopyAndPhotochemistry.SpinEcho.echoSol_norm_at_echo
- FormalChem.SpectroscopyAndPhotochemistry.SpinEcho.echoSolY_at_pulse
- FormalChem.SpectroscopyAndPhotochemistry.SpinEcho.echoSolY_norm_at_echo
- FormalChem.SpectroscopyAndPhotochemistry.SpinEcho.fidEnsemble_eq_phasorSum
- FormalChem.SpectroscopyAndPhotochemistry.SpinEcho.fidEnsemble_norm_le
- FormalChem.SpectroscopyAndPhotochemistry.SpinEcho.phasorSum_norm_le
- FormalChem.SpectroscopyAndPhotochemistry.SpinEcho.phasorSum_norm_lt
- FormalChem.SpectroscopyAndPhotochemistry.SpinEcho.fidEnsemble_norm_lt
- FormalChem.SpectroscopyAndPhotochemistry.SpinEcho.echoEnsemble_norm_at_echo
- FormalChem.SpectroscopyAndPhotochemistry.SpinEcho.diffKernel_eq_left
- FormalChem.SpectroscopyAndPhotochemistry.SpinEcho.diffKernel_eq_right
- FormalChem.SpectroscopyAndPhotochemistry.SpinEcho.diffKernel_sq_integral
- FormalChem.SpectroscopyAndPhotochemistry.SpinEcho.phaseVariance_eq
- FormalChem.SpectroscopyAndPhotochemistry.SpinEcho.gaussianAttenuation_eq
- FormalChem.SpectroscopyAndPhotochemistry.SpinEcho.echoAmplitude_lt
- FormalChem.SpectroscopyAndPhotochemistry.SpinEcho.echoAmplitude_strictAnti_D
- FormalChem.SpectroscopyAndPhotochemistry.SpinEcho.echoAmplitude_strictAnti_Gsq
- FormalChem.SpectroscopyAndPhotochemistry.SpinEcho.echoAmplitude_strictAnti_tau
- FormalChem.SpectroscopyAndPhotochemistry.SpinEcho.cpmgExponent_closed
- FormalChem.SpectroscopyAndPhotochemistry.SpinEcho.cpmgExponent_reduction
- FormalChem.SpectroscopyAndPhotochemistry.SpinEcho.cpmgExponent_strictAnti
- FormalChem.SpectroscopyAndPhotochemistry.SpinEcho.echo_refocuses_chemical_shift
```

### `SA-M5-W25-MoessbauerEffect-v1`

```yaml
record_id: SA-M5-W25-MoessbauerEffect-v1
audit_kind: catalog_entry
entry_id: M5-W25-MoessbauerEffect
module: FormalChem/SpectroscopyAndPhotochemistry/MoessbauerEffect.lean
watched_files:
- Chemlib/Foundations/Premises.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/SpectroscopyAndPhotochemistry/EinsteinCoefficients.lean
- Chemlib/StatisticalMechanics/BoltzmannGibbs.lean
- Chemlib/StatisticalMechanics/HarmonicOscillatorEnsemble.lean
- FormalChem/SpectroscopyAndPhotochemistry/MoessbauerEffect.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 086c7b7d619e1ad06ccfa0586fdeb0467392b0fa
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  gemini_4_neon: verified_with_caveats
  gpt_6_2_astra: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 42
audited_declarations:
- FormalChem.SpectroscopyAndPhotochemistry.MoessbauerEffect.recoilEnergy_from_momentum
- FormalChem.SpectroscopyAndPhotochemistry.MoessbauerEffect.recoil_conservation
- FormalChem.SpectroscopyAndPhotochemistry.MoessbauerEffect.lineSeparation
- FormalChem.SpectroscopyAndPhotochemistry.MoessbauerEffect.recoilEnergy_macroscopic_limit
- FormalChem.SpectroscopyAndPhotochemistry.MoessbauerEffect.debyeKernel_zero
- FormalChem.SpectroscopyAndPhotochemistry.MoessbauerEffect.debyeKernel_of_ne
- FormalChem.SpectroscopyAndPhotochemistry.MoessbauerEffect.debyeKernel_pos
- FormalChem.SpectroscopyAndPhotochemistry.MoessbauerEffect.debyeKernel_le_one
- FormalChem.SpectroscopyAndPhotochemistry.MoessbauerEffect.debyeKernel_continuous
- FormalChem.SpectroscopyAndPhotochemistry.MoessbauerEffect.debyeKernel_strictAntiOn
- FormalChem.SpectroscopyAndPhotochemistry.MoessbauerEffect.debyeKernel_antitoneOn
- FormalChem.SpectroscopyAndPhotochemistry.MoessbauerEffect.debyeD_zero
- FormalChem.SpectroscopyAndPhotochemistry.MoessbauerEffect.debyeKernel_intervalIntegrable
- FormalChem.SpectroscopyAndPhotochemistry.MoessbauerEffect.debyeD_nonneg
- FormalChem.SpectroscopyAndPhotochemistry.MoessbauerEffect.debyeD_pos
- FormalChem.SpectroscopyAndPhotochemistry.MoessbauerEffect.debyeD_le
- FormalChem.SpectroscopyAndPhotochemistry.MoessbauerEffect.debyeD_eq_scaled
- FormalChem.SpectroscopyAndPhotochemistry.MoessbauerEffect.debyeD_hasDerivAt_zero
- FormalChem.SpectroscopyAndPhotochemistry.MoessbauerEffect.debyeD_div_tendsto_one
- FormalChem.SpectroscopyAndPhotochemistry.MoessbauerEffect.lambMoessbauer_mem_Ioo
- FormalChem.SpectroscopyAndPhotochemistry.MoessbauerEffect.lambMoessbauer_strictAntiOn_temperature
- FormalChem.SpectroscopyAndPhotochemistry.MoessbauerEffect.lambMoessbauer_strictAntiOn_recoil
- FormalChem.SpectroscopyAndPhotochemistry.MoessbauerEffect.lambMoessbauer_strictMonoOn_debye
- FormalChem.SpectroscopyAndPhotochemistry.MoessbauerEffect.lambMoessbauer_zeroTemp_limit
- FormalChem.SpectroscopyAndPhotochemistry.MoessbauerEffect.lambMoessbauer_highTemp_asymptotics
- FormalChem.SpectroscopyAndPhotochemistry.MoessbauerEffect.lambMoessbauer_highTemp_tendsto_zero
- FormalChem.SpectroscopyAndPhotochemistry.MoessbauerEffect.lambMoessbauer_freeNucleus_limit
- FormalChem.SpectroscopyAndPhotochemistry.MoessbauerEffect.naturalLinewidth_eq
- FormalChem.SpectroscopyAndPhotochemistry.MoessbauerEffect.lorentzian_peak
- FormalChem.SpectroscopyAndPhotochemistry.MoessbauerEffect.lorentzian_halfMax_iff
- FormalChem.SpectroscopyAndPhotochemistry.MoessbauerEffect.lorentzian_fwhm
- FormalChem.SpectroscopyAndPhotochemistry.MoessbauerEffect.recoilless_overlap_peak
- FormalChem.SpectroscopyAndPhotochemistry.MoessbauerEffect.freeNucleus_overlap_lt_recoilless
- FormalChem.SpectroscopyAndPhotochemistry.MoessbauerEffect.freeNucleus_overlap_vanishes
- FormalChem.SpectroscopyAndPhotochemistry.MoessbauerEffect.isomerRadialIntegral_eq
- FormalChem.SpectroscopyAndPhotochemistry.MoessbauerEffect.isomerLevelShift_eq
- FormalChem.SpectroscopyAndPhotochemistry.MoessbauerEffect.isomerShift_eq
- FormalChem.SpectroscopyAndPhotochemistry.MoessbauerEffect.quadrupoleEnergy_threeHalves_outer
- FormalChem.SpectroscopyAndPhotochemistry.MoessbauerEffect.quadrupoleEnergy_threeHalves_inner
- FormalChem.SpectroscopyAndPhotochemistry.MoessbauerEffect.quadrupoleSplitting_eq
- FormalChem.SpectroscopyAndPhotochemistry.MoessbauerEffect.quadrupoleSplitting_abs
- FormalChem.SpectroscopyAndPhotochemistry.MoessbauerEffect.moessbauer_bridge
```

### `SA-M5-W25-LineShapeTheory-v2`

```yaml
record_id: SA-M5-W25-LineShapeTheory-v2
audit_kind: catalog_entry
entry_id: M5-W25-LineShapeTheory
module: FormalChem/SpectroscopyAndPhotochemistry/LineShapeTheory.lean
watched_files:
- Chemlib/QuantumChemistry/AngularMomentum.lean
- Chemlib/QuantumChemistry/SpinHalf.lean
- Chemlib/SpectroscopyAndPhotochemistry/RotationalSpectrum.lean
- FormalChem/SpectroscopyAndPhotochemistry/DopplerBroadening.lean
- FormalChem/SpectroscopyAndPhotochemistry/LineShapeTheory.lean
- lake-manifest.json
- lean-toolchain
audited_commit: e883850d8250613acd4739dcafac80f76fbf6a98
scope: Wave A boilerplate ModelAssumptions retirement full-module dual-blind re-audit (24 declarations)
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_faithful
  deepseek_v4_1_flash: verified_with_caveats
verdict: verified_with_caveats
caveats:
- Built from the posited single-correlation-time Kubo phase integral and dipole relaxation function rather than from a constructed
  stationary Gaussian stochastic process; non-Gaussian modulation and population relaxation are excluded.
provenance:
  independent_of_author: true
  review_commit: e883850d8250613acd4739dcafac80f76fbf6a98
audited_declarations_count: 24
audited_declarations:
- FormalChem.SpectroscopyAndPhotochemistry.LineShapeTheory.kuboPhase_zero
- FormalChem.SpectroscopyAndPhotochemistry.LineShapeTheory.kuboPhase_eq_intervalIntegral
- FormalChem.SpectroscopyAndPhotochemistry.LineShapeTheory.hasDerivAt_kuboPhase
- FormalChem.SpectroscopyAndPhotochemistry.LineShapeTheory.hasDerivAt_kuboPhase_deriv
- FormalChem.SpectroscopyAndPhotochemistry.LineShapeTheory.kuboPhase_deriv_pos
- FormalChem.SpectroscopyAndPhotochemistry.LineShapeTheory.kuboPhase_secondDeriv_pos
- FormalChem.SpectroscopyAndPhotochemistry.LineShapeTheory.kuboPhase_nonneg
- FormalChem.SpectroscopyAndPhotochemistry.LineShapeTheory.dipoleRelax_pos
- FormalChem.SpectroscopyAndPhotochemistry.LineShapeTheory.dipoleRelax_even
- FormalChem.SpectroscopyAndPhotochemistry.LineShapeTheory.kuboPhase_fast_bound
- FormalChem.SpectroscopyAndPhotochemistry.LineShapeTheory.kuboPhase_slow_bound
- FormalChem.SpectroscopyAndPhotochemistry.LineShapeTheory.kuboPhase_mono_tau
- FormalChem.SpectroscopyAndPhotochemistry.LineShapeTheory.dipoleRelax_integrableOn
- FormalChem.SpectroscopyAndPhotochemistry.LineShapeTheory.lineShape_integrableOn
- FormalChem.SpectroscopyAndPhotochemistry.LineShapeTheory.lineShape_symmetric
- FormalChem.SpectroscopyAndPhotochemistry.LineShapeTheory.lineShape_zero
- FormalChem.SpectroscopyAndPhotochemistry.LineShapeTheory.lineShape_zero_pos
- FormalChem.SpectroscopyAndPhotochemistry.LineShapeTheory.lineShape_abs_le
- FormalChem.SpectroscopyAndPhotochemistry.LineShapeTheory.lineShapeGamma_eq
- FormalChem.SpectroscopyAndPhotochemistry.LineShapeTheory.lineShape_tendsto_lorentzian
- FormalChem.SpectroscopyAndPhotochemistry.LineShapeTheory.lorentzian_half_max_iff
- FormalChem.SpectroscopyAndPhotochemistry.LineShapeTheory.motional_narrowing
- FormalChem.SpectroscopyAndPhotochemistry.LineShapeTheory.lineShape_tendsto_gaussian
- FormalChem.SpectroscopyAndPhotochemistry.LineShapeTheory.gaussianShape_half_max_iff
```

### `SA-M5-W25-FermiGas-v2`

```yaml
record_id: SA-M5-W25-FermiGas-v2
audit_kind: catalog_entry
entry_id: M5-W25-FermiGas
module: FormalChem/StatisticalMechanics/FermiGas.lean
watched_files:
- Chemlib/StatisticalMechanics/MicrocanonicalEnsemble.lean
- FormalChem/StatisticalMechanics/FermiGas.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 895d2657a9fece609ddbc9538e61ad7b2027a695
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  gemini_4_neon: verified_with_caveats
  gpt_6_2_astra: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 31
audited_declarations:
- FormalChem.StatisticalMechanics.FermiGas.dosCoeff_pos
- FormalChem.StatisticalMechanics.FermiGas.dos_eq_sqrt
- FormalChem.StatisticalMechanics.FermiGas.numberBelow_eq
- FormalChem.StatisticalMechanics.FermiGas.numberBelow_fermiEnergy
- FormalChem.StatisticalMechanics.FermiGas.fermiEnergy_pos
- FormalChem.StatisticalMechanics.FermiGas.fermiEnergy_gs_two
- FormalChem.StatisticalMechanics.FermiGas.fermiEnergy_strictMonoOn
- FormalChem.StatisticalMechanics.FermiGas.groundState_shellEntropy_zero
- FormalChem.StatisticalMechanics.FermiGas.groundEnergy_eq
- FormalChem.StatisticalMechanics.FermiGas.groundEnergy_eq_three_fifths
- FormalChem.StatisticalMechanics.FermiGas.pressureAmp_pos
- FormalChem.StatisticalMechanics.FermiGas.groundEnergyOfVol_eq
- FormalChem.StatisticalMechanics.FermiGas.degeneracyPressure_eq
- FormalChem.StatisticalMechanics.FermiGas.degeneracyPressure_pos
- FormalChem.StatisticalMechanics.FermiGas.degeneracyPressure_eq_density
- FormalChem.StatisticalMechanics.FermiGas.bulkModulus_eq
- FormalChem.StatisticalMechanics.FermiGas.bulkModulus_pos
- FormalChem.StatisticalMechanics.FermiGas.fermiDirac_pos
- FormalChem.StatisticalMechanics.FermiGas.fermiDirac_lt_one
- FormalChem.StatisticalMechanics.FermiGas.fermiDirac_mem_Ioo
- FormalChem.StatisticalMechanics.FermiGas.fermiDirac_apply_mu
- FormalChem.StatisticalMechanics.FermiGas.fermiDirac_symm
- FormalChem.StatisticalMechanics.FermiGas.fermiDirac_strictAnti
- FormalChem.StatisticalMechanics.FermiGas.fermiDirac_tendsto_one_of_lt
- FormalChem.StatisticalMechanics.FermiGas.fermiDirac_tendsto_zero_of_gt
- FormalChem.StatisticalMechanics.FermiGas.sommerfeld_integral
- FormalChem.StatisticalMechanics.FermiGas.dos_pos
- FormalChem.StatisticalMechanics.FermiGas.heatCapacityLowT_hasDerivAt
- FormalChem.StatisticalMechanics.FermiGas.heatCapacityLowT_strictMono
- FormalChem.StatisticalMechanics.FermiGas.heatCapacityLowT_eq_number_form
- FormalChem.StatisticalMechanics.FermiGas.heatCapacityLowT_coeff_eq_sommerfeld
```

### `SA-M5-W25-CaratheodoryIntegrability-v3`

```yaml
record_id: SA-M5-W25-CaratheodoryIntegrability-v3
audit_kind: catalog_entry
entry_id: M5-W25-CaratheodoryIntegrability
module: FormalChem/Thermodynamics/CaratheodoryIntegrability.lean
watched_files:
- Chemlib/Thermodynamics/ClausiusInequality.lean
- FormalChem/Thermodynamics/CaratheodoryIntegrability.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 6197494bc4f8f7d0c61b9090180d719767f46f8c
scope: v0.13.0 namespace migration / transitive dependency refresh after chemlib v0.13.0 promotion
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_faithful
  kimi_k3_1_pro: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  independent_of_author: true
  review_commit: 6197494bc4f8f7d0c61b9090180d719767f46f8c
audited_declarations_count: 47
audited_declarations:
- FormalChem.Thermodynamics.CaratheodoryIntegrability.hasIntegratingFactor_univ_iff
- FormalChem.Thermodynamics.CaratheodoryIntegrability.entropy_const_of_leg
- FormalChem.Thermodynamics.CaratheodoryIntegrability.entropy_const_of_reachable
- FormalChem.Thermodynamics.CaratheodoryIntegrability.inaccessible_of_integratingFactor
- FormalChem.Thermodynamics.CaratheodoryIntegrability.exactForm_inaccessible
- FormalChem.Thermodynamics.CaratheodoryIntegrability.dX_apply
- FormalChem.Thermodynamics.CaratheodoryIntegrability.dY_apply
- FormalChem.Thermodynamics.CaratheodoryIntegrability.dZ_apply
- FormalChem.Thermodynamics.CaratheodoryIntegrability.darboux_apply
- FormalChem.Thermodynamics.CaratheodoryIntegrability.reachable_nhds_of_obstruction_ne_zero
- FormalChem.Thermodynamics.CaratheodoryIntegrability.reachable_open_of_obstruction_ne_zero
- FormalChem.Thermodynamics.CaratheodoryIntegrability.frobeniusObstruction_eq_zero_of_inaccessible
- FormalChem.Thermodynamics.CaratheodoryIntegrability.darboux_affineLeg
- FormalChem.Thermodynamics.CaratheodoryIntegrability.darboux_reachable
- FormalChem.Thermodynamics.CaratheodoryIntegrability.darboux_not_inaccessible
- FormalChem.Thermodynamics.CaratheodoryIntegrability.C1_darboux
- FormalChem.Thermodynamics.CaratheodoryIntegrability.C2_darboux
- FormalChem.Thermodynamics.CaratheodoryIntegrability.C3_darboux
- FormalChem.Thermodynamics.CaratheodoryIntegrability.hasFDerivAt_dY
- FormalChem.Thermodynamics.CaratheodoryIntegrability.fderiv_C1_darboux
- FormalChem.Thermodynamics.CaratheodoryIntegrability.darboux_obstruction
- FormalChem.Thermodynamics.CaratheodoryIntegrability.dX2_apply
- FormalChem.Thermodynamics.CaratheodoryIntegrability.dY2_apply
- FormalChem.Thermodynamics.CaratheodoryIntegrability.idealGasEntropy_hasFDerivAt
- FormalChem.Thermodynamics.CaratheodoryIntegrability.idealGasHeat_eq_temperature_smul_fderiv
- FormalChem.Thermodynamics.CaratheodoryIntegrability.idealGas_integratingFactor
- FormalChem.Thermodynamics.CaratheodoryIntegrability.exact_integratingFactor
- FormalChem.Thermodynamics.CaratheodoryIntegrability.separable_integratingFactor
- FormalChem.Thermodynamics.CaratheodoryIntegrability.exists_integratingFactor_separable
- FormalChem.Thermodynamics.CaratheodoryIntegrability.integratingFactor_reparam
- FormalChem.Thermodynamics.CaratheodoryIntegrability.projThetaS1_apply
- FormalChem.Thermodynamics.CaratheodoryIntegrability.projThetaS2_apply
- FormalChem.Thermodynamics.CaratheodoryIntegrability.C1_composite
- FormalChem.Thermodynamics.CaratheodoryIntegrability.C2_composite
- FormalChem.Thermodynamics.CaratheodoryIntegrability.C3_composite
- FormalChem.Thermodynamics.CaratheodoryIntegrability.dxf_C2_composite
- FormalChem.Thermodynamics.CaratheodoryIntegrability.dxf_C3_composite
- FormalChem.Thermodynamics.CaratheodoryIntegrability.composite_obstruction
- FormalChem.Thermodynamics.CaratheodoryIntegrability.composite_integrable_iff
- FormalChem.Thermodynamics.CaratheodoryIntegrability.composite_ratio_deriv_zero_iff
- FormalChem.Thermodynamics.CaratheodoryIntegrability.composite_obstruction_zero_iff_ratio_deriv_zero
- FormalChem.Thermodynamics.CaratheodoryIntegrability.sep_partial
- FormalChem.Thermodynamics.CaratheodoryIntegrability.composite_separated_integrable
- FormalChem.Thermodynamics.CaratheodoryIntegrability.composite_entropy_affine_unique
- FormalChem.Thermodynamics.CaratheodoryIntegrability.clausius_cycle_zero_iff_entropy_closed
- FormalChem.Thermodynamics.CaratheodoryIntegrability.clausius_reversible_cycle_zero
- FormalChem.Thermodynamics.CaratheodoryIntegrability.clausius_entropy_closed_of_reversible
```

### `SA-M5-W25-GibbsAdsorption-v3`

```yaml
record_id: SA-M5-W25-GibbsAdsorption-v3
audit_kind: catalog_entry
entry_id: M5-W25-GibbsAdsorption
module: FormalChem/Thermodynamics/GibbsAdsorption.lean
watched_files:
- Chemlib/Dynamics/Flow.lean
- Chemlib/Dynamics/ScalarFlows.lean
- Chemlib/Foundations/Premises.lean
- Chemlib/Kinetics/MassAction.lean
- Chemlib/Kinetics/Network.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/StatisticalMechanics/BoltzmannGibbs.lean
- Chemlib/SurfaceAndCatalysis/LangmuirIsotherm.lean
- Chemlib/Thermodynamics/ActivityCoefficients.lean
- Chemlib/Thermodynamics/ChemicalEquilibrium.lean
- Chemlib/Thermodynamics/ChemicalPotential.lean
- Chemlib/Thermodynamics/GibbsDuhem.lean
- Chemlib/Thermodynamics/GibbsHelmholtz.lean
- Chemlib/Thermodynamics/IdealSolutionMixing.lean
- Chemlib/Thermodynamics/MaxwellRelations.lean
- Chemlib/Thermodynamics/OpenThermodynamics.lean
- FormalChem/Thermodynamics/GibbsAdsorption.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 4ce8dafb9fad8911cfc3489771ccb0750e7d786c
scope: v0.14.0 in-place deduplication and full-module dual-blind semantic audit
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_with_caveats
  kimi_k3_1_pro: verified_with_caveats
verdict: verified_with_caveats
caveats:
- Surface thermodynamics is formalized for a planar interface in local equilibrium along quasi-static paths at constant temperature;
  curved interfaces, micellar aggregation, and an explicit surface equation of state are outside the model.
- The activity and concentration forms require RT > 0 and positive variables, and the concentration form assumes the ideal-dilute
  relation dμ/dc = RT/c, excluding non-ideal activity coefficients.
- The Szyszkowski–Langmuir witness reuses the non-interacting single-occupancy Langmuir monolayer coverage as an algebraic
  saturation function; lateral interactions and multilayer adsorption are excluded.
provenance:
  independent_of_author: true
  review_commit: 4ce8dafb9fad8911cfc3489771ccb0750e7d786c
audited_declarations_count: 18
audited_declarations:
- FormalChem.Thermodynamics.GibbsAdsorption.surface_gibbsDuhem
- FormalChem.Thermodynamics.GibbsAdsorption.surface_gibbs_adsorption_isotherm
- FormalChem.Thermodynamics.GibbsAdsorption.single_solute_isotherm
- FormalChem.Thermodynamics.GibbsAdsorption.relExcess_shift_invariant
- FormalChem.Thermodynamics.GibbsAdsorption.relExcess_solvent_free
- FormalChem.Thermodynamics.GibbsAdsorption.exists_solvent_free_surface
- FormalChem.Thermodynamics.GibbsAdsorption.activity_chemicalPotential_deriv
- FormalChem.Thermodynamics.GibbsAdsorption.surfaceExcess_wrt_chemicalPotential
- FormalChem.Thermodynamics.GibbsAdsorption.surfaceExcess_wrt_activity
- FormalChem.Thermodynamics.GibbsAdsorption.surfaceExcess_wrt_logActivity
- FormalChem.Thermodynamics.GibbsAdsorption.surfaceExcess_wrt_concentration
- FormalChem.Thermodynamics.GibbsAdsorption.surfaceExcess_sign
- FormalChem.Thermodynamics.GibbsAdsorption.surface_tension_strictAntiOn_of_pos_excess
- FormalChem.Thermodynamics.GibbsAdsorption.surface_tension_strictMonoOn_of_neg_excess
- FormalChem.Thermodynamics.GibbsAdsorption.szyszkowski_gibbs_isotherm
- FormalChem.Thermodynamics.GibbsAdsorption.langmuirExcess_mem_Ioo
- FormalChem.Thermodynamics.GibbsAdsorption.langmuirExcess_tendsto_atTop
- FormalChem.Thermodynamics.GibbsAdsorption.szyszkowski_strictAntiOn
```

### `SA-M5-W26-McCabeThiele-v2`

```yaml
record_id: SA-M5-W26-McCabeThiele-v2
audit_kind: catalog_entry
entry_id: M5-W26-McCabeThiele
module: FormalChem/ChemicalEngineering/McCabeThiele.lean
watched_files:
- Chemlib/ChemicalEngineering/BubbleDewPoint.lean
- Chemlib/Foundations/Premises.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/Thermodynamics/ChemicalEquilibrium.lean
- Chemlib/Thermodynamics/ChemicalPotential.lean
- Chemlib/Thermodynamics/GibbsHelmholtz.lean
- Chemlib/Thermodynamics/MaxwellRelations.lean
- FormalChem/ChemicalEngineering/McCabeThiele.lean
- FormalChem/ChemicalEngineering/Separations.lean
- lake-manifest.json
- lean-toolchain
audited_commit: d619f4c214b7f965dafdaea574a49d9c2761f45c
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_with_caveats
  gpt_6_3_astra: verified_faithful
verdict: verified_with_caveats
audited_declarations_count: 56
audited_declarations:
- FormalChem.ChemicalEngineering.McCabeThiele.yStar_denom_pos
- FormalChem.ChemicalEngineering.McCabeThiele.xStar_denom_pos
- FormalChem.ChemicalEngineering.McCabeThiele.yStar_zero
- FormalChem.ChemicalEngineering.McCabeThiele.xStar_zero
- FormalChem.ChemicalEngineering.McCabeThiele.yStar_one
- FormalChem.ChemicalEngineering.McCabeThiele.xStar_one
- FormalChem.ChemicalEngineering.McCabeThiele.yStar_nonneg
- FormalChem.ChemicalEngineering.McCabeThiele.yStar_le_one
- FormalChem.ChemicalEngineering.McCabeThiele.xStar_nonneg
- FormalChem.ChemicalEngineering.McCabeThiele.xStar_le_one
- FormalChem.ChemicalEngineering.McCabeThiele.xStar_yStar
- FormalChem.ChemicalEngineering.McCabeThiele.yStar_xStar
- FormalChem.ChemicalEngineering.McCabeThiele.yStar_strictMonoOn
- FormalChem.ChemicalEngineering.McCabeThiele.xStar_strictMonoOn
- FormalChem.ChemicalEngineering.McCabeThiele.yStar_gt_self
- FormalChem.ChemicalEngineering.McCabeThiele.yStar_mapsTo
- FormalChem.ChemicalEngineering.McCabeThiele.xStar_mapsTo
- FormalChem.ChemicalEngineering.McCabeThiele.yStar_bijOn
- FormalChem.ChemicalEngineering.McCabeThiele.oddsRatio_xStar
- FormalChem.ChemicalEngineering.McCabeThiele.xStar_sub
- FormalChem.ChemicalEngineering.McCabeThiele.xStar_sub_ge
- FormalChem.ChemicalEngineering.McCabeThiele.yStar_strict_chord
- FormalChem.ChemicalEngineering.McCabeThiele.yStar_strictConcaveOn
- FormalChem.ChemicalEngineering.McCabeThiele.yStar_concave
- FormalChem.ChemicalEngineering.McCabeThiele.yStar_eq_relativeVolatility_vapor
- FormalChem.ChemicalEngineering.McCabeThiele.Column.rect_balance
- FormalChem.ChemicalEngineering.McCabeThiele.Column.rect_of_flow_balances
- FormalChem.ChemicalEngineering.McCabeThiele.Column.strip_of_flow_balances
- FormalChem.ChemicalEngineering.McCabeThiele.Column.rect_slope
- FormalChem.ChemicalEngineering.McCabeThiele.Column.rect_distillate
- FormalChem.ChemicalEngineering.McCabeThiele.Column.strip_bottoms
- FormalChem.ChemicalEngineering.McCabeThiele.Column.feed_intersection
- FormalChem.ChemicalEngineering.McCabeThiele.Column.feed_intersection_iff
- FormalChem.ChemicalEngineering.McCabeThiele.Column.operating_rect
- FormalChem.ChemicalEngineering.McCabeThiele.Column.operating_strip
- FormalChem.ChemicalEngineering.McCabeThiele.Column.feed_pinch
- FormalChem.ChemicalEngineering.McCabeThiele.Column.feed_below_iff
- FormalChem.ChemicalEngineering.McCabeThiele.Column.rect_below_iff
- FormalChem.ChemicalEngineering.McCabeThiele.Column.feed_pinch_fixed
- FormalChem.ChemicalEngineering.McCabeThiele.Column.first_contact
- FormalChem.ChemicalEngineering.McCabeThiele.Column.reaches_iff
- FormalChem.ChemicalEngineering.McCabeThiele.Column.stageCount_spec
- FormalChem.ChemicalEngineering.McCabeThiele.Column.stageCount_le_iff
- FormalChem.ChemicalEngineering.McCabeThiele.Column.traj_strictAnti_R
- FormalChem.ChemicalEngineering.McCabeThiele.Column.stageCount_antitone
- FormalChem.ChemicalEngineering.McCabeThiele.Column.operating_total
- FormalChem.ChemicalEngineering.McCabeThiele.Column.total_step
- FormalChem.ChemicalEngineering.McCabeThiele.Column.total_odds
- FormalChem.ChemicalEngineering.McCabeThiele.Column.fenske_equations
- FormalChem.ChemicalEngineering.McCabeThiele.Column.total_reaches_iff
- FormalChem.ChemicalEngineering.McCabeThiele.Column.total_strictly_below_iff
- FormalChem.ChemicalEngineering.McCabeThiele.Column.stageCount_ge_fenske
- FormalChem.ChemicalEngineering.McCabeThiele.Column.traj_continuousAt_reflux
- FormalChem.ChemicalEngineering.McCabeThiele.Column.tendsto_traj_total
- FormalChem.ChemicalEngineering.McCabeThiele.Column.eventually_stageCount_eq_fenske
- FormalChem.ChemicalEngineering.McCabeThiele.Column.integral_total_reflux_boundary
```

### `SA-M5-W27-HypergraphCategory-v1`

```yaml
record_id: SA-M5-W27-HypergraphCategory-v1
audit_kind: catalog_entry
entry_id: M5-W27-HypergraphCategory
module: FormalChem/Composition/HypergraphCategory.lean
watched_files:
- Chemlib/Composition/OpenNetworks.lean
- Chemlib/Composition/StoichiometricMonoid.lean
- Chemlib/Composition/SymmetricMonoidalNetworks.lean
- Chemlib/Foundations/Stoichiometry.lean
- FormalChem/Composition/HypergraphCategory.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 086c7b7d619e1ad06ccfa0586fdeb0467392b0fa
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  gemini_4_neon: verified_faithful
  gpt_6_2_astra: verified_faithful
verdict: verified_faithful
audited_declarations_count: 11
audited_declarations:
- FormalChem.Composition.HypergraphCategory.unit_object_operations
- FormalChem.Composition.HypergraphCategory.split_merge_positive
- FormalChem.Composition.HypergraphCategory.spider_fusion
- FormalChem.Composition.HypergraphCategory.map_spider
- FormalChem.Composition.HypergraphCategory.diagram_eq_iff
- FormalChem.Composition.HypergraphCategory.exists_diagram
- FormalChem.Composition.HypergraphCategory.diagram_eq_junction_iff
- FormalChem.Composition.HypergraphCategory.junction_fusion
- FormalChem.Composition.HypergraphCategory.exists_numbering
- FormalChem.Composition.HypergraphCategory.numbered_frobenius_maps
- FormalChem.Composition.HypergraphCategory.finite_cospans_form_strict_hypergraph
```

### `SA-M5-W27-GraphicalLinearAlgebra-v2`

```yaml
record_id: SA-M5-W27-GraphicalLinearAlgebra-v2
audit_kind: catalog_entry
entry_id: M5-W27-GraphicalLinearAlgebra
module: FormalChem/Composition/GraphicalLinearAlgebra.lean
watched_files:
- Chemlib/Composition/SignalFlowGraphs.lean
- Chemlib/Composition/WiringDiagrams.lean
- FormalChem/Composition/GraphicalLinearAlgebra.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 2daef48a034343800102bc2acd1a542f838e4ffb
scope: v0.15.0 chemlib migration (SignalFlowGraphs) and full-module dual-blind semantic audit
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_faithful
  kimi_k3_1_pro: verified_with_caveats
verdict: verified_with_caveats
caveats:
- Covers finite ordered signal banks and linear relations over an arbitrary field; soundness and completeness apply to the
  matrix presentation of graphical linear algebra, while nonlinear diagrams and algorithmic complexity are outside scope.
provenance:
  independent_of_author: true
  review_commit: 2daef48a034343800102bc2acd1a542f838e4ffb
audited_declarations_count: 37
audited_declarations:
- FormalChem.Composition.GraphicalLinearAlgebra.matrix_faithful
- FormalChem.Composition.GraphicalLinearAlgebra.mem_span
- FormalChem.Composition.GraphicalLinearAlgebra.mem_cospan
- FormalChem.Composition.GraphicalLinearAlgebra.sem_subspaceSpan
- FormalChem.Composition.GraphicalLinearAlgebra.sem_quotientCospan
- FormalChem.Composition.GraphicalLinearAlgebra.fiber_universal
- FormalChem.Composition.GraphicalLinearAlgebra.pushout_universal
- FormalChem.Composition.GraphicalLinearAlgebra.sound
- FormalChem.Composition.GraphicalLinearAlgebra.span_normal_form
- FormalChem.Composition.GraphicalLinearAlgebra.cospan_normal_form
- FormalChem.Composition.GraphicalLinearAlgebra.complete
- FormalChem.Composition.GraphicalLinearAlgebra.mirror_law
- FormalChem.Composition.GraphicalLinearAlgebra.IH.interpretation_seq
- FormalChem.Composition.GraphicalLinearAlgebra.IH.interpretation_par
- FormalChem.Composition.GraphicalLinearAlgebra.mem_kernel
- FormalChem.Composition.GraphicalLinearAlgebra.mem_image
- FormalChem.Composition.GraphicalLinearAlgebra.mem_indeterminacy
- FormalChem.Composition.GraphicalLinearAlgebra.cokernel_surjective
- FormalChem.Composition.GraphicalLinearAlgebra.mem_cokernel_kernel
- FormalChem.Composition.GraphicalLinearAlgebra.cokernel_universal
- FormalChem.Composition.GraphicalLinearAlgebra.matrix_kernel
- FormalChem.Composition.GraphicalLinearAlgebra.matrix_image
- FormalChem.Composition.GraphicalLinearAlgebra.monoid_laws
- FormalChem.Composition.GraphicalLinearAlgebra.comonoid_laws
- FormalChem.Composition.GraphicalLinearAlgebra.bialgebra_laws
- FormalChem.Composition.GraphicalLinearAlgebra.scalar_laws
- FormalChem.Composition.GraphicalLinearAlgebra.antipode_laws
- FormalChem.Composition.GraphicalLinearAlgebra.copy_frobenius_laws
- FormalChem.Composition.GraphicalLinearAlgebra.add_frobenius_laws
- FormalChem.Composition.GraphicalLinearAlgebra.interaction_units
- FormalChem.Composition.GraphicalLinearAlgebra.interaction_scalars
- FormalChem.Composition.GraphicalLinearAlgebra.invertible_scalar_laws
- FormalChem.Composition.GraphicalLinearAlgebra.Circuit.ofMatrix_correct
- FormalChem.Composition.GraphicalLinearAlgebra.Circuit.expand_correct
- FormalChem.Composition.GraphicalLinearAlgebra.Circuit.presented_eq
- FormalChem.Composition.GraphicalLinearAlgebra.Circuit.expressive
- FormalChem.Composition.GraphicalLinearAlgebra.Circuit.cokernel_kernel
```

### `SA-M5-W27-StochasticPetri-v1`

```yaml
record_id: SA-M5-W27-StochasticPetri-v1
audit_kind: catalog_entry
entry_id: M5-W27-StochasticPetri
module: FormalChem/Composition/StochasticPetri.lean
watched_files:
- Chemlib/Composition/PetriNet.lean
- Chemlib/Composition/TInvariants.lean
- Chemlib/Kinetics/MassAction.lean
- Chemlib/Kinetics/Network.lean
- Chemlib/Meta/SimpSets.lean
- FormalChem/Composition/StochasticPetri.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 086c7b7d619e1ad06ccfa0586fdeb0467392b0fa
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  gemini_4_neon: verified_with_caveats
  gpt_6_2_astra: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 21
audited_declarations:
- FormalChem.Composition.StochasticPetri.propensity_nonneg
- FormalChem.Composition.StochasticPetri.propensity_zero_of_insufficient
- FormalChem.Composition.StochasticPetri.fire_of_propensity_ne_zero
- FormalChem.Composition.StochasticPetri.channel_probabilities
- FormalChem.Composition.StochasticPetri.firstEvent_generator
- FormalChem.Composition.StochasticPetri.qMatrix_nonneg_offDiagonal
- FormalChem.Composition.StochasticPetri.hasSum_qMatrix_mul
- FormalChem.Composition.StochasticPetri.generator_one
- FormalChem.Composition.StochasticPetri.qMatrix_conservative
- FormalChem.Composition.StochasticPetri.qMatrix_zero_of_not_reachable
- FormalChem.Composition.StochasticPetri.qMatrix_conservative_reachable
- FormalChem.Composition.StochasticPetri.qMatrix_zero_outside_stoichImage
- FormalChem.Composition.StochasticPetri.generator_coordinate
- FormalChem.Composition.StochasticPetri.generator_conservation_law
- FormalChem.Composition.StochasticPetri.mean_eq_integral_rates
- FormalChem.Composition.StochasticPetri.hasDerivAt_mean
- FormalChem.Composition.StochasticPetri.mean_derivative_eq_expected_generator
- FormalChem.Composition.StochasticPetri.propensity_monomolecular
- FormalChem.Composition.StochasticPetri.monomolecular_mean_ode
- FormalChem.Composition.StochasticPetri.factorialMoment_two
- FormalChem.Composition.StochasticPetri.mean_propensity_bimolecular
```

### `SA-M5-W27-DrudeConductivity-v4`

```yaml
record_id: SA-M5-W27-DrudeConductivity-v4
audit_kind: catalog_entry
entry_id: M5-W27-DrudeConductivity
module: FormalChem/MaterialsAndSolidState/DrudeConductivity.lean
watched_files:
- Chemlib/ChemicalEngineering/FickDiffusion.lean
- Chemlib/ChemicalEngineering/Transport.lean
- Chemlib/Foundations/Premises.lean
- Chemlib/Foundations/Units.lean
- Chemlib/Kinetics/ArrheniusLaw.lean
- Chemlib/MaterialsAndSolidState/DulongPetit.lean
- Chemlib/Meta/Attributes.lean
- Chemlib/Meta/DimEq.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/StatisticalMechanics/Equipartition.lean
- Chemlib/Thermodynamics/ChemicalEquilibrium.lean
- Chemlib/Thermodynamics/ChemicalPotential.lean
- Chemlib/Thermodynamics/GibbsHelmholtz.lean
- Chemlib/Thermodynamics/MaxwellRelations.lean
- FormalChem/MaterialsAndSolidState/DrudeConductivity.lean
- FormalChem/MaterialsAndSolidState/SolidStateDiffusion.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 0cc51442b8316e711a21845aa93cac08771aacf5
scope: v0100_typeclass_fingerprint_refresh_dual_blind_audit
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_faithful
  kimi_k3_1_pro: verified_with_caveats
verdict: verified_with_caveats
caveats:
- Classical independent carriers with one constant relaxation time and a single Cartesian component of the drift velocity.
- Optical results assume a vacuum interface, normal incidence, unit relative permeability and collisionless carriers.
- The Einstein relation uses local classical Boltzmann equilibrium with zero net particle flux.
provenance:
  independent_of_author: true
  review_commit: 0cc51442b8316e711a21845aa93cac08771aacf5
audited_declarations_count: 29
audited_declarations:
- FormalChem.MaterialsAndSolidState.DrudeConductivity.steady_velocity_iff
- FormalChem.MaterialsAndSolidState.DrudeConductivity.drift_speed
- FormalChem.MaterialsAndSolidState.DrudeConductivity.steady_current
- FormalChem.MaterialsAndSolidState.DrudeConductivity.dc_scaling
- FormalChem.MaterialsAndSolidState.DrudeConductivity.dc_pos
- FormalChem.MaterialsAndSolidState.DrudeConductivity.velocity_formula
- FormalChem.MaterialsAndSolidState.DrudeConductivity.velocity_ivp_iff
- FormalChem.MaterialsAndSolidState.DrudeConductivity.field_off_ivp_iff
- FormalChem.MaterialsAndSolidState.DrudeConductivity.velocity_tendsto
- FormalChem.MaterialsAndSolidState.DrudeConductivity.field_off_decay
- FormalChem.MaterialsAndSolidState.DrudeConductivity.harmonic_ode_iff
- FormalChem.MaterialsAndSolidState.DrudeConductivity.harmonic_current
- FormalChem.MaterialsAndSolidState.DrudeConductivity.ac_parts
- FormalChem.MaterialsAndSolidState.DrudeConductivity.ac_re_pos
- FormalChem.MaterialsAndSolidState.DrudeConductivity.ac_at_zero
- FormalChem.MaterialsAndSolidState.DrudeConductivity.ac_tendsto_dc
- FormalChem.MaterialsAndSolidState.DrudeConductivity.ac_tendsto_atTop
- FormalChem.MaterialsAndSolidState.DrudeConductivity.plasma_frequency_pos
- FormalChem.MaterialsAndSolidState.DrudeConductivity.plasma_frequency_sq
- FormalChem.MaterialsAndSolidState.DrudeConductivity.damped_dielectric_from_conductivity
- FormalChem.MaterialsAndSolidState.DrudeConductivity.dielectric_neg_iff
- FormalChem.MaterialsAndSolidState.DrudeConductivity.dielectric_at_plasma
- FormalChem.MaterialsAndSolidState.DrudeConductivity.dielectric_mem_unit_iff
- FormalChem.MaterialsAndSolidState.DrudeConductivity.dielectric_tendsto_one
- FormalChem.MaterialsAndSolidState.DrudeConductivity.refractive_index_below
- FormalChem.MaterialsAndSolidState.DrudeConductivity.reflectivity_below_plasma
- FormalChem.MaterialsAndSolidState.DrudeConductivity.reflectivity_above_plasma
- FormalChem.MaterialsAndSolidState.DrudeConductivity.einstein_relation
- FormalChem.MaterialsAndSolidState.DrudeConductivity.einstein_heat_equation
```

### `SA-M5-W27-RubberElasticity-v3`

```yaml
record_id: SA-M5-W27-RubberElasticity-v3
audit_kind: catalog_entry
entry_id: M5-W27-RubberElasticity
module: FormalChem/PolymerAndSoftMatter/RubberElasticity.lean
watched_files:
- Chemlib/Foundations/Premises.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/PolymerAndSoftMatter/FreelyJointedChain.lean
- Chemlib/PolymerAndSoftMatter/GaussianChainSpring.lean
- Chemlib/StatisticalMechanics/BoltzmannGibbs.lean
- FormalChem/PolymerAndSoftMatter/RubberElasticity.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 62d575a7593324d4c2df3412621e2146f56b69f6
scope: v090_chemlib_upgrade_and_bridge_dual_blind_refresh
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_with_caveats
  kimi_k3_256k: verified_faithful
verdict: verified_with_caveats
caveats:
- Affine deformation of elastically active Gaussian strands with explicit volume-preservation and positive-stretch hypotheses.
- Uniaxial loading assumes equal transverse stretches, and entanglements and finite extensibility are excluded.
provenance:
  independent_of_author: true
  review_commit: 62d575a7593324d4c2df3412621e2146f56b69f6
audited_declarations_count: 28
audited_declarations:
- FormalChem.PolymerAndSoftMatter.RubberElasticity.modelAssumptions_nonempty
- FormalChem.PolymerAndSoftMatter.RubberElasticity.shearModulus_pos
- FormalChem.PolymerAndSoftMatter.RubberElasticity.shearModulus_eq_molar
- FormalChem.PolymerAndSoftMatter.RubberElasticity.shearModulus_strictMono_density
- FormalChem.PolymerAndSoftMatter.RubberElasticity.networkEnergy_eq_neoHookean
- FormalChem.PolymerAndSoftMatter.RubberElasticity.neoHookean_nonneg
- FormalChem.PolymerAndSoftMatter.RubberElasticity.neoHookean_eq_zero_iff
- FormalChem.PolymerAndSoftMatter.RubberElasticity.networkEnergy_minimum
- FormalChem.PolymerAndSoftMatter.RubberElasticity.uniaxial_incompressible
- FormalChem.PolymerAndSoftMatter.RubberElasticity.neoHookean_uniaxial
- FormalChem.PolymerAndSoftMatter.RubberElasticity.uniaxialEnergy_hasDerivAt
- FormalChem.PolymerAndSoftMatter.RubberElasticity.trueStress_eq
- FormalChem.PolymerAndSoftMatter.RubberElasticity.nominalStress_hasDerivAt
- FormalChem.PolymerAndSoftMatter.RubberElasticity.nominalStress_strictMonoOn
- FormalChem.PolymerAndSoftMatter.RubberElasticity.trueStress_strictMonoOn
- FormalChem.PolymerAndSoftMatter.RubberElasticity.nominalStress_sign
- FormalChem.PolymerAndSoftMatter.RubberElasticity.trueStress_sign
- FormalChem.PolymerAndSoftMatter.RubberElasticity.uniaxialEnergy_strictConvexOn
- FormalChem.PolymerAndSoftMatter.RubberElasticity.youngModulus
- FormalChem.PolymerAndSoftMatter.RubberElasticity.poissonRatio
- FormalChem.PolymerAndSoftMatter.RubberElasticity.hookean_limit
- FormalChem.PolymerAndSoftMatter.RubberElasticity.molar_scaling
- FormalChem.PolymerAndSoftMatter.RubberElasticity.modulus_temperature_strictMono
- FormalChem.PolymerAndSoftMatter.RubberElasticity.modulus_molarMass_strictAntiOn
- FormalChem.PolymerAndSoftMatter.RubberElasticity.stress_temperature_strictMono
- FormalChem.PolymerAndSoftMatter.RubberElasticity.stress_molarMass_strictAntiOn
- FormalChem.PolymerAndSoftMatter.RubberElasticity.uniaxialEntropy_eq
- FormalChem.PolymerAndSoftMatter.RubberElasticity.adiabatic_extension_heats
```

### `SA-M5-W27-VirialTheorem-v2`

```yaml
record_id: SA-M5-W27-VirialTheorem-v2
audit_kind: catalog_entry
entry_id: M5-W27-VirialTheorem
module: FormalChem/QuantumChemistry/VirialTheorem.lean
watched_files:
- Chemlib/QuantumChemistry/AngularMomentum.lean
- Chemlib/QuantumChemistry/PerturbationSeries.lean
- Chemlib/QuantumChemistry/SpinHalf.lean
- FormalChem/QuantumChemistry/VirialTheorem.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 895d2657a9fece609ddbc9538e61ad7b2027a695
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  gemini_4_neon: verified_with_caveats
  gpt_6_2_astra: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 23
audited_declarations:
- FormalChem.QuantumChemistry.VirialTheorem.scaledEnergy_hasDerivAt
- FormalChem.QuantumChemistry.VirialTheorem.homogeneous_virial
- FormalChem.QuantumChemistry.VirialTheorem.eigenstate_commutator
- FormalChem.QuantumChemistry.VirialTheorem.dilation_energy_derivative
- FormalChem.QuantumChemistry.VirialTheorem.eigenstate_virial
- FormalChem.QuantumChemistry.VirialTheorem.normalized_eigenstate_virial
- FormalChem.QuantumChemistry.VirialTheorem.perturbation_commutator_stationary
- FormalChem.QuantumChemistry.VirialTheorem.coulomb_identities
- FormalChem.QuantumChemistry.VirialTheorem.coulomb_bound_state
- FormalChem.QuantumChemistry.VirialTheorem.harmonic_identities
- FormalChem.QuantumChemistry.VirialTheorem.coulomb_scaling_minimum
- FormalChem.QuantumChemistry.VirialTheorem.compress_mass
- FormalChem.QuantumChemistry.VirialTheorem.compress_kinetic
- FormalChem.QuantumChemistry.VirialTheorem.compress_potential
- FormalChem.QuantumChemistry.VirialTheorem.compress_energy
- FormalChem.QuantumChemistry.VirialTheorem.compression_minimum_virial
- FormalChem.QuantumChemistry.VirialTheorem.coulomb_trial_optimum
- FormalChem.QuantumChemistry.VirialTheorem.radial_moment
- FormalChem.QuantumChemistry.VirialTheorem.orbital_normalized
- FormalChem.QuantumChemistry.VirialTheorem.orbital_memLp
- FormalChem.QuantumChemistry.VirialTheorem.orbital_kinetic
- FormalChem.QuantumChemistry.VirialTheorem.orbital_potential
- FormalChem.QuantumChemistry.VirialTheorem.hydrogenic_minimum
```

### `SA-M5-W27-MollerPlesset-v1`

```yaml
record_id: SA-M5-W27-MollerPlesset-v1
audit_kind: catalog_entry
entry_id: M5-W27-MollerPlesset
module: FormalChem/QuantumChemistry/MollerPlesset.lean
watched_files:
- Chemlib/QuantumChemistry/AngularMomentum.lean
- Chemlib/QuantumChemistry/BrillouinTheorem.lean
- Chemlib/QuantumChemistry/DeterminantExpansion.lean
- Chemlib/QuantumChemistry/PerturbationSeries.lean
- Chemlib/QuantumChemistry/SlaterDeterminant.lean
- Chemlib/QuantumChemistry/SpinHalf.lean
- FormalChem/QuantumChemistry/MollerPlesset.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 086c7b7d619e1ad06ccfa0586fdeb0467392b0fa
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  gemini_4_neon: verified_with_caveats
  gpt_6_2_astra: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 25
audited_declarations:
- FormalChem.QuantumChemistry.MollerPlesset.determinant_normalized
- FormalChem.QuantumChemistry.MollerPlesset.reference_single_orthogonal
- FormalChem.QuantumChemistry.MollerPlesset.fock_additive
- FormalChem.QuantumChemistry.MollerPlesset.determinant_eigenvector
- FormalChem.QuantumChemistry.MollerPlesset.reference_eigenvalue
- FormalChem.QuantumChemistry.MollerPlesset.single_eigenvalue
- FormalChem.QuantumChemistry.MollerPlesset.double_eigenvalue
- FormalChem.QuantumChemistry.MollerPlesset.reference_ground
- FormalChem.QuantumChemistry.MollerPlesset.additive_fock_on_slater
- FormalChem.QuantumChemistry.MollerPlesset.partition
- FormalChem.QuantumChemistry.MollerPlesset.fock_reference_excited
- FormalChem.QuantumChemistry.MollerPlesset.fluctuation_reference_excited
- FormalChem.QuantumChemistry.MollerPlesset.singles_vanish
- FormalChem.QuantumChemistry.MollerPlesset.doubles_coupling
- FormalChem.QuantumChemistry.MollerPlesset.higher_vanish
- FormalChem.QuantumChemistry.MollerPlesset.series_matrices
- FormalChem.QuantumChemistry.MollerPlesset.zeroth_order
- FormalChem.QuantumChemistry.MollerPlesset.first_order_hartree_fock
- FormalChem.QuantumChemistry.MollerPlesset.correlation_integrals
- FormalChem.QuantumChemistry.MollerPlesset.inactive_second_order
- FormalChem.QuantumChemistry.MollerPlesset.second_order_mp2
- FormalChem.QuantumChemistry.MollerPlesset.denominator_negative
- FormalChem.QuantumChemistry.MollerPlesset.correlation_sign
- FormalChem.QuantumChemistry.MollerPlesset.mp_expansion
- FormalChem.QuantumChemistry.MollerPlesset.minimal_basis_witness
```

### `SA-M5-W27-DebyeModel-v2`

```yaml
record_id: SA-M5-W27-DebyeModel-v2
audit_kind: catalog_entry
entry_id: M5-W27-DebyeModel
module: FormalChem/StatisticalMechanics/DebyeModel.lean
watched_files:
- Chemlib/Foundations/Premises.lean
- Chemlib/Foundations/Units.lean
- Chemlib/MaterialsAndSolidState/DulongPetit.lean
- Chemlib/Meta/Attributes.lean
- Chemlib/Meta/DimEq.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/StatisticalMechanics/BoltzmannGibbs.lean
- Chemlib/StatisticalMechanics/Equipartition.lean
- Chemlib/StatisticalMechanics/HarmonicOscillatorEnsemble.lean
- Chemlib/StatisticalMechanics/MicrocanonicalEnsemble.lean
- FormalChem/StatisticalMechanics/DebyeModel.lean
- FormalChem/StatisticalMechanics/EinsteinSolid.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 6197494bc4f8f7d0c61b9090180d719767f46f8c
scope: v0.13.0 namespace migration / transitive dependency refresh after chemlib v0.13.0 promotion
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_faithful
  kimi_k3_1_pro: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  independent_of_author: true
  review_commit: 6197494bc4f8f7d0c61b9090180d719767f46f8c
audited_declarations_count: 19
audited_declarations:
- FormalChem.StatisticalMechanics.DebyeModel.modeCount
- FormalChem.StatisticalMechanics.DebyeModel.modeCount_eq_iff
- FormalChem.StatisticalMechanics.DebyeModel.density_normalized
- FormalChem.StatisticalMechanics.DebyeModel.einstein_mode
- FormalChem.StatisticalMechanics.DebyeModel.oscillatorCapacity_eq
- FormalChem.StatisticalMechanics.DebyeModel.kernel_continuous
- FormalChem.StatisticalMechanics.DebyeModel.kernel_intervalIntegrable
- FormalChem.StatisticalMechanics.DebyeModel.kernel_quadratic
- FormalChem.StatisticalMechanics.DebyeModel.heatCapacity_integral
- FormalChem.StatisticalMechanics.DebyeModel.heatCapacity_bounds
- FormalChem.StatisticalMechanics.DebyeModel.heatCapacity_strictMono
- FormalChem.StatisticalMechanics.DebyeModel.kernel_normalized_tendsto
- FormalChem.StatisticalMechanics.DebyeModel.heatCapacity_tendsto_dulongPetit
- FormalChem.StatisticalMechanics.DebyeModel.bose_integral
- FormalChem.StatisticalMechanics.DebyeModel.kernel_integrable
- FormalChem.StatisticalMechanics.DebyeModel.debye_integral
- FormalChem.StatisticalMechanics.DebyeModel.heatCapacity_lowTemperature_ratio
- FormalChem.StatisticalMechanics.DebyeModel.heatCapacity_cubic_law
- FormalChem.StatisticalMechanics.DebyeModel.modelAssumptions_nonempty
```

### `SA-M5-W27-TransferMatrix-v1`

```yaml
record_id: SA-M5-W27-TransferMatrix-v1
audit_kind: catalog_entry
entry_id: M5-W27-TransferMatrix
module: FormalChem/StatisticalMechanics/TransferMatrix.lean
watched_files:
- Chemlib/Foundations/PerronFrobenius.lean
- Chemlib/StatisticalMechanics/IsingChain.lean
- Chemlib/StatisticalMechanics/MicrocanonicalEnsemble.lean
- FormalChem/StatisticalMechanics/TransferMatrix.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 086c7b7d619e1ad06ccfa0586fdeb0467392b0fa
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  gemini_4_neon: verified_faithful
  gpt_6_2_astra: verified_faithful
verdict: verified_faithful
audited_declarations_count: 21
audited_declarations:
- FormalChem.StatisticalMechanics.TransferMatrix.path_sum
- FormalChem.StatisticalMechanics.TransferMatrix.partition_trace
- FormalChem.StatisticalMechanics.TransferMatrix.boltzmann_partition_trace
- FormalChem.StatisticalMechanics.TransferMatrix.ising_partition
- FormalChem.StatisticalMechanics.TransferMatrix.perron_thermodynamic_limit
- FormalChem.StatisticalMechanics.TransferMatrix.boltzmann_free_energy
- FormalChem.StatisticalMechanics.TransferMatrix.twoPoint_trace
- FormalChem.StatisticalMechanics.TransferMatrix.twoPoint_configuration_sum
- FormalChem.StatisticalMechanics.TransferMatrix.symmetric_resolution
- FormalChem.StatisticalMechanics.TransferMatrix.partition_spectral_remainder
- FormalChem.StatisticalMechanics.TransferMatrix.twoPoint_spectral
- FormalChem.StatisticalMechanics.TransferMatrix.connected_limit
- FormalChem.StatisticalMechanics.TransferMatrix.connected_bound
- FormalChem.StatisticalMechanics.TransferMatrix.connected_parity_amplitude
- FormalChem.StatisticalMechanics.TransferMatrix.correlation_length_of_parity_amplitudes
- FormalChem.StatisticalMechanics.TransferMatrix.correlation_length_rate
- FormalChem.StatisticalMechanics.TransferMatrix.ising_eigenvalues
- FormalChem.StatisticalMechanics.TransferMatrix.ising_resolution
- FormalChem.StatisticalMechanics.TransferMatrix.ising_spin_coupling
- FormalChem.StatisticalMechanics.TransferMatrix.ising_connected
- FormalChem.StatisticalMechanics.TransferMatrix.ising_correlation_length
```

### `SA-M5-W27-LeChatelierBraun-v3`

```yaml
record_id: SA-M5-W27-LeChatelierBraun-v3
audit_kind: catalog_entry
entry_id: M5-W27-LeChatelierBraun
module: FormalChem/Thermodynamics/LeChatelierBraun.lean
watched_files:
- Chemlib/Thermodynamics/HeatCapacityRelations.lean
- Chemlib/Thermodynamics/MaxwellRelations.lean
- FormalChem/Thermodynamics/LeChatelierBraun.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 4585da219a7cefe9033811e30604c1cccb4ef924
scope: v0.12.0 namespace migration / transitive dependency refresh after chemlib v0.12.0 promotion and Stereochemistry deduplication
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_faithful
  kimi_k3_1_pro: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  independent_of_author: true
  review_commit: 4585da219a7cefe9033811e30604c1cccb4ef924
audited_declarations_count: 20
audited_declarations:
- FormalChem.Thermodynamics.LeChatelierBraun.susceptibility_posDef
- FormalChem.Thermodynamics.LeChatelierBraun.susceptibility_posSemidef
- FormalChem.Thermodynamics.LeChatelierBraun.semidefinite_response
- FormalChem.Thermodynamics.LeChatelierBraun.extensive_response
- FormalChem.Thermodynamics.LeChatelierBraun.potential_response
- FormalChem.Thermodynamics.LeChatelierBraun.single_force_response
- FormalChem.Thermodynamics.LeChatelierBraun.response_work_pos
- FormalChem.Thermodynamics.LeChatelierBraun.relaxed_force
- FormalChem.Thermodynamics.LeChatelierBraun.relaxed_stiffness_bounds
- FormalChem.Thermodynamics.LeChatelierBraun.stiffness_drop_pos_iff
- FormalChem.Thermodynamics.LeChatelierBraun.relaxed_stiffness_lt
- FormalChem.Thermodynamics.LeChatelierBraun.stiffness_drop_posDef
- FormalChem.Thermodynamics.LeChatelierBraun.susceptibility_block
- FormalChem.Thermodynamics.LeChatelierBraun.relaxed_susceptibility_bounds
- FormalChem.Thermodynamics.LeChatelierBraun.responseMatrix_posDef_iff
- FormalChem.Thermodynamics.LeChatelierBraun.two_coordinate_bounds
- FormalChem.Thermodynamics.LeChatelierBraun.heatCapacity_schur
- FormalChem.Thermodynamics.LeChatelierBraun.heatCapacity_difference_nonneg
- FormalChem.Thermodynamics.LeChatelierBraun.compressibility_schur
- FormalChem.Thermodynamics.LeChatelierBraun.compressibility_difference_nonneg
```

### `SA-M5-W28-KuboLinearResponse-v3`

```yaml
record_id: SA-M5-W28-KuboLinearResponse-v3
audit_kind: catalog_entry
entry_id: M5-W28-KuboLinearResponse
module: FormalChem/StatisticalMechanics/KuboLinearResponse.lean
watched_files:
- Chemlib/Foundations/Premises.lean
- Chemlib/StatisticalMechanics/BrownianLangevin.lean
- Chemlib/StatisticalMechanics/RandomWalkDiffusion.lean
- FormalChem/StatisticalMechanics/KuboLinearResponse.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 6197494bc4f8f7d0c61b9090180d719767f46f8c
scope: v0.13.0 namespace migration / transitive dependency refresh after chemlib v0.13.0 promotion
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_with_caveats
  kimi_k3_1_pro: verified_faithful
verdict: verified_with_caveats
caveats:
- Classical linear response with a retarded kernel and the Fourier convention exp(+i omega t).
- The fluctuation-dissipation relation assumes a stationary canonical equilibrium correlation at inverse temperature beta.
- The Debye and Ornstein-Uhlenbeck examples assume a single exponential relaxation kernel.
provenance:
  independent_of_author: true
  review_commit: 6197494bc4f8f7d0c61b9090180d719767f46f8c
audited_declarations_count: 33
audited_declarations:
- FormalChem.StatisticalMechanics.KuboLinearResponse.retarded_before
- FormalChem.StatisticalMechanics.KuboLinearResponse.response_history
- FormalChem.StatisticalMechanics.KuboLinearResponse.response_linear
- FormalChem.StatisticalMechanics.KuboLinearResponse.response_causal
- FormalChem.StatisticalMechanics.KuboLinearResponse.response_translate
- FormalChem.StatisticalMechanics.KuboLinearResponse.response_step
- FormalChem.StatisticalMechanics.KuboLinearResponse.relaxation_derivative
- FormalChem.StatisticalMechanics.KuboLinearResponse.relaxation_derivative_at_switch
- FormalChem.StatisticalMechanics.KuboLinearResponse.inverseTemperature_pos
- FormalChem.StatisticalMechanics.KuboLinearResponse.classical_fdt
- FormalChem.StatisticalMechanics.KuboLinearResponse.classical_relaxation
- FormalChem.StatisticalMechanics.KuboLinearResponse.static_susceptibility
- FormalChem.StatisticalMechanics.KuboLinearResponse.onsager_regression
- FormalChem.StatisticalMechanics.KuboLinearResponse.normalized_regression
- FormalChem.StatisticalMechanics.KuboLinearResponse.stationary_flux_response
- FormalChem.StatisticalMechanics.KuboLinearResponse.equilibrium_history_response
- FormalChem.StatisticalMechanics.KuboLinearResponse.gibbs_step_derivative
- FormalChem.StatisticalMechanics.KuboLinearResponse.gibbs_step_response
- FormalChem.StatisticalMechanics.KuboLinearResponse.susceptibility_zero
- FormalChem.StatisticalMechanics.KuboLinearResponse.susceptibility_hermitian
- FormalChem.StatisticalMechanics.KuboLinearResponse.susceptibility_parity
- FormalChem.StatisticalMechanics.KuboLinearResponse.susceptibility_real
- FormalChem.StatisticalMechanics.KuboLinearResponse.susceptibility_imag
- FormalChem.StatisticalMechanics.KuboLinearResponse.even_power_spectrum
- FormalChem.StatisticalMechanics.KuboLinearResponse.frequency_fdt
- FormalChem.StatisticalMechanics.KuboLinearResponse.debye_classical_kernel
- FormalChem.StatisticalMechanics.KuboLinearResponse.debye_relaxation
- FormalChem.StatisticalMechanics.KuboLinearResponse.debye_susceptibility
- FormalChem.StatisticalMechanics.KuboLinearResponse.debye_components
- FormalChem.StatisticalMechanics.KuboLinearResponse.debye_loss_peak
- FormalChem.StatisticalMechanics.KuboLinearResponse.debye_sum_rule
- FormalChem.StatisticalMechanics.KuboLinearResponse.ou_mobility
- FormalChem.StatisticalMechanics.KuboLinearResponse.einstein_kubo
```

### `SA-M5-W28-CharacterTables-v2`

```yaml
record_id: SA-M5-W28-CharacterTables-v2
audit_kind: catalog_entry
entry_id: M5-W28-CharacterTables
module: FormalChem/Structure/CharacterTables.lean
watched_files:
- Chemlib/Meta/SimpSets.lean
- Chemlib/Structure/AutomorphismActions.lean
- Chemlib/Structure/BurnsideOrbits.lean
- Chemlib/Structure/MolecularGraph.lean
- Chemlib/Structure/PointGroupOperations.lean
- FormalChem/Structure/CharacterTables.lean
- lake-manifest.json
- lean-toolchain
audited_commit: b58e04087527bee6f3e9248cf8ca8c0cd644cf44
scope: v0.16.0 upstream promotion (PointGroupOperations) and full-module dual-blind semantic audit
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_with_caveats
  kimi_k3_1_pro: verified_faithful
verdict: verified_with_caveats
caveats:
- Finite-dimensional complex representations of finite groups only; continuous point groups (C∞v, D∞h), projective/spinor
  double groups, and real/quaternionic Frobenius-Schur classifications are outside the model.
- The spatial C3v example is an ideal rigid trigonal pyramid with three equivalent ligands on the positive coordinate axes
  and principal axis along (1,1,1); internal ligand geometry and geometric distortions are not represented.
provenance:
  independent_of_author: true
  review_commit: b58e04087527bee6f3e9248cf8ca8c0cd644cf44
audited_declarations_count: 39
audited_declarations:
- FormalChem.Structure.CharacterTables.character_conjugate
- FormalChem.Structure.CharacterTables.character_identity
- FormalChem.Structure.CharacterTables.character_inverse
- FormalChem.Structure.CharacterTables.character_multiplicity
- FormalChem.Structure.CharacterTables.first_orthogonality
- FormalChem.Structure.CharacterTables.irreducible_criterion
- FormalChem.Structure.CharacterTables.irrep_index_eq_iff
- FormalChem.Structure.CharacterTables.row_orthogonality
- FormalChem.Structure.CharacterTables.class_function_expansion
- FormalChem.Structure.CharacterTables.character_basis_apply
- FormalChem.Structure.CharacterTables.number_of_irreps
- FormalChem.Structure.CharacterTables.second_orthogonality
- FormalChem.Structure.CharacterTables.projector_formula
- FormalChem.Structure.CharacterTables.projector_equivariant
- FormalChem.Structure.CharacterTables.projector_on_irrep
- FormalChem.Structure.CharacterTables.projector_on_subrepresentation
- FormalChem.Structure.CharacterTables.projector_range
- FormalChem.Structure.CharacterTables.projector_idempotent
- FormalChem.Structure.CharacterTables.projector_orthogonal
- FormalChem.Structure.CharacterTables.projector_complete
- FormalChem.Structure.CharacterTables.regular_character
- FormalChem.Structure.CharacterTables.character_decomposition
- FormalChem.Structure.CharacterTables.regular_multiplicity
- FormalChem.Structure.CharacterTables.regular_decomposition
- FormalChem.Structure.CharacterTables.sum_squared_dimensions
- FormalChem.Structure.CharacterTables.c3v_faithful
- FormalChem.Structure.CharacterTables.c3v_nonabelian
- FormalChem.Structure.CharacterTables.c3v_mirror
- FormalChem.Structure.CharacterTables.c3v_mirror_trace
- FormalChem.Structure.CharacterTables.c3v_axis_unit
- FormalChem.Structure.CharacterTables.c3v_rotation
- FormalChem.Structure.CharacterTables.c3v_generators
- FormalChem.Structure.CharacterTables.c3v_invariant_plane
- FormalChem.Structure.CharacterTables.c3v_conjugacy_classes
- FormalChem.Structure.CharacterTables.c3v_character_entries
- FormalChem.Structure.CharacterTables.c3v_rows_orthonormal
- FormalChem.Structure.CharacterTables.c3v_rows_irreducible
- FormalChem.Structure.CharacterTables.c3v_degree_sum
- FormalChem.Structure.CharacterTables.c3v_table_exhaustive
```

### `SA-M5-W28-ChiralityCriterion-v6`

```yaml
record_id: SA-M5-W28-ChiralityCriterion-v6
audit_kind: catalog_entry
entry_id: M5-W28-ChiralityCriterion
module: FormalChem/Structure/ChiralityCriterion.lean
watched_files:
- Chemlib/Meta/SimpSets.lean
- Chemlib/Structure/AutomorphismActions.lean
- Chemlib/Structure/BurnsideOrbits.lean
- Chemlib/Structure/MolecularGraph.lean
- Chemlib/Structure/PointGroupOperations.lean
- Chemlib/Structure/TetrahedralChirality.lean
- FormalChem/Structure/ChiralityCriterion.lean
- FormalChem/Structure/Stereochemistry.lean
- lake-manifest.json
- lean-toolchain
audited_commit: b58e04087527bee6f3e9248cf8ca8c0cd644cf44
scope: v0.16.0 upstream promotion (PointGroupOperations) and full-module dual-blind semantic audit
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_with_caveats
  kimi_k3_1_pro: verified_with_caveats
verdict: verified_with_caveats
caveats:
- Configurations are rigid finite labelled point sets in centroid coordinates without bond-graph constraints; the tetrahedral
  example describes an ideal four-ligand centre without internal ligand geometry or conformational dynamics.
- Improper symmetry is expressed algebraically as an orthogonal operation of determinant -1; the module does not prove an
  axis-angle factorization into improperRotation or classify three-dimensional point groups.
provenance:
  independent_of_author: true
  review_commit: b58e04087527bee6f3e9248cf8ca8c0cd644cf44
audited_declarations_count: 20
audited_declarations:
- FormalChem.Structure.ChiralityCriterion.properSubgroup_eq_intersection
- FormalChem.Structure.ChiralityCriterion.improper_mul_improper
- FormalChem.Structure.ChiralityCriterion.proper_mul_improper
- FormalChem.Structure.ChiralityCriterion.improper_mul_proper
- FormalChem.Structure.ChiralityCriterion.normal_index_two_of_improper
- FormalChem.Structure.ChiralityCriterion.card_eq_twice_proper
- FormalChem.Structure.ChiralityCriterion.superimposable_image_iff
- FormalChem.Structure.ChiralityCriterion.achiral_iff_exists_improper
- FormalChem.Structure.ChiralityCriterion.chiral_iff_symmetryGroup_le_SO3
- FormalChem.Structure.ChiralityCriterion.tetrahedron_edge_squared
- FormalChem.Structure.ChiralityCriterion.tetrahedron_orientation
- FormalChem.Structure.ChiralityCriterion.tetrahedron_affineIndependent
- FormalChem.Structure.ChiralityCriterion.tetrahedron_affineSpan
- FormalChem.Structure.ChiralityCriterion.distinct_labels_symmetryGroup
- FormalChem.Structure.ChiralityCriterion.distinct_labels_chiral
- FormalChem.Structure.ChiralityCriterion.edgeReflection_apply
- FormalChem.Structure.ChiralityCriterion.edgeReflection_permutes_vertices
- FormalChem.Structure.ChiralityCriterion.improper_tetrahedral_permutation_odd
- FormalChem.Structure.ChiralityCriterion.equal_labels_reflection_mem
- FormalChem.Structure.ChiralityCriterion.equal_labels_achiral
```

### `SA-M5-W28-EnzymeInhibitionKinetics-v1`

```yaml
record_id: SA-M5-W28-EnzymeInhibitionKinetics-v1
audit_kind: catalog_entry
entry_id: M5-W28-EnzymeInhibitionKinetics
module: FormalChem/Biochemistry/EnzymeInhibitionKinetics.lean
watched_files:
- Chemlib/Kinetics/ArrheniusLaw.lean
- Chemlib/Kinetics/FirstOrderRateLaws.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/StatisticalMechanics/Equipartition.lean
- FormalChem/Biochemistry/EnzymeInhibitionKinetics.lean
- FormalChem/Biochemistry/QSSA.lean
- FormalChem/Kinetics/EnzymeInhibition.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 086c7b7d619e1ad06ccfa0586fdeb0467392b0fa
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  gemini_4_neon: verified_with_caveats
  gpt_6_2_astra: verified_faithful
verdict: verified_with_caveats
audited_declarations_count: 21
audited_declarations:
- FormalChem.Biochemistry.EnzymeInhibitionKinetics.velocity_of_species_balance
- FormalChem.Biochemistry.EnzymeInhibitionKinetics.mixedVelocity_eq_rate
- FormalChem.Biochemistry.EnzymeInhibitionKinetics.mixed_apparent_parameters
- FormalChem.Biochemistry.EnzymeInhibitionKinetics.uncompetitive_parameters
- FormalChem.Biochemistry.EnzymeInhibitionKinetics.competitive_reduction
- FormalChem.Biochemistry.EnzymeInhibitionKinetics.noncompetitive_reduction
- FormalChem.Biochemistry.EnzymeInhibitionKinetics.uncompetitive_reduction
- FormalChem.Biochemistry.EnzymeInhibitionKinetics.mixedVelocity_continuousAt
- FormalChem.Biochemistry.EnzymeInhibitionKinetics.competitive_limit
- FormalChem.Biochemistry.EnzymeInhibitionKinetics.uncompetitive_limit
- FormalChem.Biochemistry.EnzymeInhibitionKinetics.uncompetitive_lineweaver_burk
- FormalChem.Biochemistry.EnzymeInhibitionKinetics.uncompetitive_intercept_strictMono
- FormalChem.Biochemistry.EnzymeInhibitionKinetics.plot_coordinates
- FormalChem.Biochemistry.EnzymeInhibitionKinetics.plot_affine_forms
- FormalChem.Biochemistry.EnzymeInhibitionKinetics.dixon_parallel_iff
- FormalChem.Biochemistry.EnzymeInhibitionKinetics.cornishBowden_parallel_iff
- FormalChem.Biochemistry.EnzymeInhibitionKinetics.dixon_intersection
- FormalChem.Biochemistry.EnzymeInhibitionKinetics.cornishBowden_intersection
- FormalChem.Biochemistry.EnzymeInhibitionKinetics.dixon_ordinate_signs
- FormalChem.Biochemistry.EnzymeInhibitionKinetics.observed_abscissae
- FormalChem.Biochemistry.EnzymeInhibitionKinetics.classification_and_recovery
```

### `SA-M5-W28-Lumpability-v1`

```yaml
record_id: SA-M5-W28-Lumpability-v1
audit_kind: catalog_entry
entry_id: M5-W28-Lumpability
module: FormalChem/Composition/Lumpability.lean
watched_files:
- Chemlib/Dynamics/DetailedBalance.lean
- Chemlib/Dynamics/Flow.lean
- Chemlib/Dynamics/LinearSystems.lean
- Chemlib/Foundations/PerronFrobenius.lean
- Chemlib/Kinetics/MassAction.lean
- Chemlib/Kinetics/Network.lean
- Chemlib/Meta/SimpSets.lean
- FormalChem/Composition/Lumpability.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 086c7b7d619e1ad06ccfa0586fdeb0467392b0fa
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  gemini_4_neon: verified_faithful
  gpt_6_2_astra: verified_faithful
verdict: verified_faithful
audited_declarations_count: 19
audited_declarations:
- FormalChem.Composition.Lumpability.pushforward_apply
- FormalChem.Composition.Lumpability.intertwining_iff_blockSum
- FormalChem.Composition.Lumpability.lumpable_iff_exists_intertwining
- FormalChem.Composition.Lumpability.intertwining_unique
- FormalChem.Composition.Lumpability.aggregate_rowStochastic
- FormalChem.Composition.Lumpability.intertwining_pow
- FormalChem.Composition.Lumpability.intertwining_iff_evolution
- FormalChem.Composition.Lumpability.kemenySnell
- FormalChem.Composition.Lumpability.pushforward_distribution
- FormalChem.Composition.Lumpability.stationary_pushforward
- FormalChem.Composition.Lumpability.aggregate_generator
- FormalChem.Composition.Lumpability.lumpable_generator_iff
- FormalChem.Composition.Lumpability.detailedBalance_pushforward
- FormalChem.Composition.Lumpability.examplePartition_surjective
- FormalChem.Composition.Lumpability.exampleChain_stochastic
- FormalChem.Composition.Lumpability.exampleChain_intertwines
- FormalChem.Composition.Lumpability.exampleChain_lumpable
- FormalChem.Composition.Lumpability.exampleChain_equilibrium
- FormalChem.Composition.Lumpability.swapChain_counterexample
```

### `SA-M5-W28-LiquidJunction-v2`

```yaml
record_id: SA-M5-W28-LiquidJunction-v2
audit_kind: catalog_entry
entry_id: M5-W28-LiquidJunction
module: FormalChem/Electrochemistry/LiquidJunction.lean
watched_files:
- Chemlib/ChemicalEngineering/FickDiffusion.lean
- Chemlib/ChemicalEngineering/Transport.lean
- Chemlib/Electrochemistry/ElectrochemicalPotential.lean
- Chemlib/Electrochemistry/NernstPlanck.lean
- Chemlib/Foundations/Premises.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/Thermodynamics/ChemicalEquilibrium.lean
- Chemlib/Thermodynamics/ChemicalPotential.lean
- Chemlib/Thermodynamics/GibbsHelmholtz.lean
- Chemlib/Thermodynamics/MaxwellRelations.lean
- FormalChem/Electrochemistry/LiquidJunction.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 6197494bc4f8f7d0c61b9090180d719767f46f8c
scope: v0.13.0 namespace migration / transitive dependency refresh after chemlib v0.13.0 promotion
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_faithful
  kimi_k3_1_pro: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  independent_of_author: true
  review_commit: 6197494bc4f8f7d0c61b9090180d719767f46f8c
audited_declarations_count: 28
audited_declarations:
- FormalChem.Electrochemistry.LiquidJunction.strength_pos
- FormalChem.Electrochemistry.LiquidJunction.transport_pos_sum
- FormalChem.Electrochemistry.LiquidJunction.weightedSlope_eq
- FormalChem.Electrochemistry.LiquidJunction.gradient_of_zero_current
- FormalChem.Electrochemistry.LiquidJunction.local_log_gradient
- FormalChem.Electrochemistry.LiquidJunction.potential_difference
- FormalChem.Electrochemistry.LiquidJunction.junction_uniform
- FormalChem.Electrochemistry.LiquidJunction.junction_reverse_orientation
- FormalChem.Electrochemistry.LiquidJunction.junction_reverse_path
- FormalChem.Electrochemistry.LiquidJunction.mix_electroneutral
- FormalChem.Electrochemistry.LiquidJunction.integral_affine_reciprocal
- FormalChem.Electrochemistry.LiquidJunction.logFactor_limit
- FormalChem.Electrochemistry.LiquidJunction.junction_mix_eq_henderson
- FormalChem.Electrochemistry.LiquidJunction.henderson_unequal
- FormalChem.Electrochemistry.LiquidJunction.henderson_equal
- FormalChem.Electrochemistry.LiquidJunction.henderson_limit
- FormalChem.Electrochemistry.LiquidJunction.henderson_identical
- FormalChem.Electrochemistry.LiquidJunction.henderson_swap
- FormalChem.Electrochemistry.LiquidJunction.junction_constant_transport
- FormalChem.Electrochemistry.LiquidJunction.junction_identical_of_constant_transport
- FormalChem.Electrochemistry.LiquidJunction.transport_scaled
- FormalChem.Electrochemistry.LiquidJunction.junction_fixed_stoichiometry
- FormalChem.Electrochemistry.LiquidJunction.binary_electroneutral
- FormalChem.Electrochemistry.LiquidJunction.binary_junction
- FormalChem.Electrochemistry.LiquidJunction.binary_one_one
- FormalChem.Electrochemistry.LiquidJunction.binary_one_one_diffusivity
- FormalChem.Electrochemistry.LiquidJunction.binary_equal_diffusivities
- FormalChem.Electrochemistry.LiquidJunction.modelAssumptions_nonempty
```

### `SA-M5-W28-Bioaccumulation-v2`

```yaml
record_id: SA-M5-W28-Bioaccumulation-v2
audit_kind: catalog_entry
entry_id: M5-W28-Bioaccumulation
module: FormalChem/EnvironmentalAndGeochemistry/Bioaccumulation.lean
watched_files:
- Chemlib/ChemicalEngineering/HenryLaw.lean
- Chemlib/Foundations/Premises.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/Thermodynamics/ChemicalEquilibrium.lean
- Chemlib/Thermodynamics/ChemicalPotential.lean
- Chemlib/Thermodynamics/GibbsDuhem.lean
- Chemlib/Thermodynamics/GibbsHelmholtz.lean
- Chemlib/Thermodynamics/MaxwellRelations.lean
- Chemlib/Thermodynamics/OpenThermodynamics.lean
- FormalChem/EnvironmentalAndGeochemistry/Bioaccumulation.lean
- FormalChem/EnvironmentalAndGeochemistry/FugacityModel.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 7b7dcf990a27c21f3149fdaa98ecf0b4e43ca2f9
scope: chemlib_v060_migration_dual_blind_audit
derived_status: fresh
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_faithful
  gemini_4_neon: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  independent_of_author: true
  review_commit: 7b7dcf990a27c21f3149fdaa98ecf0b4e43ca2f9
audited_declarations_count: 19
audited_declarations:
- FormalChem.EnvironmentalAndGeochemistry.Bioaccumulation.steady_state_iff
- FormalChem.EnvironmentalAndGeochemistry.Bioaccumulation.bcf_at_steady_state
- FormalChem.EnvironmentalAndGeochemistry.Bioaccumulation.concentration_solves
- FormalChem.EnvironmentalAndGeochemistry.Bioaccumulation.integrating_factor_constant
- FormalChem.EnvironmentalAndGeochemistry.Bioaccumulation.solution_unique
- FormalChem.EnvironmentalAndGeochemistry.Bioaccumulation.uptake_from_below
- FormalChem.EnvironmentalAndGeochemistry.Bioaccumulation.clearance_from_above
- FormalChem.EnvironmentalAndGeochemistry.Bioaccumulation.tendsto_steady_state
- FormalChem.EnvironmentalAndGeochemistry.Bioaccumulation.depuration
- FormalChem.EnvironmentalAndGeochemistry.Bioaccumulation.depuration_half_life_iff
- FormalChem.EnvironmentalAndGeochemistry.Bioaccumulation.depuration_at_half_life
- FormalChem.EnvironmentalAndGeochemistry.Bioaccumulation.uptake_after_half_lives
- FormalChem.EnvironmentalAndGeochemistry.Bioaccumulation.uptake_at_half_life
- FormalChem.EnvironmentalAndGeochemistry.Bioaccumulation.dietary_bmf
- FormalChem.EnvironmentalAndGeochemistry.Bioaccumulation.trophic_profile
- FormalChem.EnvironmentalAndGeochemistry.Bioaccumulation.trophic_amplification_iff
- FormalChem.EnvironmentalAndGeochemistry.Bioaccumulation.equilibrium_bcf
- FormalChem.EnvironmentalAndGeochemistry.Bioaccumulation.factor_from_fugacities
- FormalChem.EnvironmentalAndGeochemistry.Bioaccumulation.lipid_bmf_and_fugacity
```

### `SA-M5-W28-MarkHouwink-v2`

```yaml
record_id: SA-M5-W28-MarkHouwink-v2
audit_kind: catalog_entry
entry_id: M5-W28-MarkHouwink
module: FormalChem/PolymerAndSoftMatter/MarkHouwink.lean
watched_files:
- Chemlib/PolymerAndSoftMatter/FreelyJointedChain.lean
- FormalChem/PolymerAndSoftMatter/MarkHouwink.lean
- FormalChem/PolymerAndSoftMatter/RadiusOfGyration.lean
- lake-manifest.json
- lean-toolchain
audited_commit: d619f4c214b7f965dafdaea574a49d9c2761f45c
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_3_astra: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 23
audited_declarations:
- FormalChem.PolymerAndSoftMatter.MarkHouwink.floryFox_scaling
- FormalChem.PolymerAndSoftMatter.MarkHouwink.theta_exponent
- FormalChem.PolymerAndSoftMatter.MarkHouwink.gaussian_theta_viscosity
- FormalChem.PolymerAndSoftMatter.MarkHouwink.good_solvent_exponent
- FormalChem.PolymerAndSoftMatter.MarkHouwink.exponent_range_iff
- FormalChem.PolymerAndSoftMatter.MarkHouwink.exponent_strictMono
- FormalChem.PolymerAndSoftMatter.MarkHouwink.viscosity_strictMonoOn
- FormalChem.PolymerAndSoftMatter.MarkHouwink.log_viscosity
- FormalChem.PolymerAndSoftMatter.MarkHouwink.Sample.sum_weight
- FormalChem.PolymerAndSoftMatter.MarkHouwink.Sample.mixture_eq_iff
- FormalChem.PolymerAndSoftMatter.MarkHouwink.Sample.moment_from_counts
- FormalChem.PolymerAndSoftMatter.MarkHouwink.Sample.average_one
- FormalChem.PolymerAndSoftMatter.MarkHouwink.Sample.average_neg_one
- FormalChem.PolymerAndSoftMatter.MarkHouwink.Sample.average_zero
- FormalChem.PolymerAndSoftMatter.MarkHouwink.Sample.tendsto_average_zero
- FormalChem.PolymerAndSoftMatter.MarkHouwink.Sample.average_of_monodisperse
- FormalChem.PolymerAndSoftMatter.MarkHouwink.Sample.strictMono_average
- FormalChem.PolymerAndSoftMatter.MarkHouwink.Sample.monotone_average
- FormalChem.PolymerAndSoftMatter.MarkHouwink.Sample.average_eq_iff_monodisperse
- FormalChem.PolymerAndSoftMatter.MarkHouwink.Sample.average_hierarchy
- FormalChem.PolymerAndSoftMatter.MarkHouwink.Sample.endpoint_equalities
- FormalChem.PolymerAndSoftMatter.MarkHouwink.binary_counterexample
- FormalChem.PolymerAndSoftMatter.MarkHouwink.binary_right_limit
```

### `SA-M5-W28-DegeneratePerturbation-v3`

```yaml
record_id: SA-M5-W28-DegeneratePerturbation-v3
audit_kind: catalog_entry
entry_id: M5-W28-DegeneratePerturbation
module: FormalChem/QuantumChemistry/DegeneratePerturbation.lean
watched_files:
- Chemlib/QuantumChemistry/AngularMomentum.lean
- Chemlib/QuantumChemistry/PerturbationSeries.lean
- Chemlib/QuantumChemistry/SpinHalf.lean
- FormalChem/QuantumChemistry/DegeneratePerturbation.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 14f1c6b90795e066556b10f9e1c593685c7464dc
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  gemini_4_neon: verified_faithful
  gpt_6_2_astra: verified_faithful
verdict: verified_faithful
audited_declarations_count: 14
audited_declarations:
- FormalChem.QuantumChemistry.DegeneratePerturbation.compression_symmetric
- FormalChem.QuantumChemistry.DegeneratePerturbation.differentiated_eigenbranch
- FormalChem.QuantumChemistry.DegeneratePerturbation.secular_eigenvector
- FormalChem.QuantumChemistry.DegeneratePerturbation.complementary_equation
- FormalChem.QuantumChemistry.DegeneratePerturbation.adapted_basis
- FormalChem.QuantumChemistry.DegeneratePerturbation.secular_determinant
- FormalChem.QuantumChemistry.DegeneratePerturbation.secular_basis_invariance
- FormalChem.QuantumChemistry.DegeneratePerturbation.simple_shift_phase
- FormalChem.QuantumChemistry.DegeneratePerturbation.complementary_basis
- FormalChem.QuantumChemistry.DegeneratePerturbation.second_order
- FormalChem.QuantumChemistry.DegeneratePerturbation.split_first_order
- FormalChem.QuantumChemistry.DegeneratePerturbation.two_orbital_states
- FormalChem.QuantumChemistry.DegeneratePerturbation.two_orbital_determinant
- FormalChem.QuantumChemistry.DegeneratePerturbation.two_orbital_splitting
```

### `SA-M5-W28-HylleraasUndheimMacDonald-v1`

```yaml
record_id: SA-M5-W28-HylleraasUndheimMacDonald-v1
audit_kind: catalog_entry
entry_id: M5-W28-HylleraasUndheimMacDonald
module: FormalChem/QuantumChemistry/HylleraasUndheimMacDonald.lean
watched_files:
- Chemlib/Foundations/CourantFischer.lean
- Chemlib/QuantumChemistry/AngularMomentum.lean
- Chemlib/QuantumChemistry/PerturbationSeries.lean
- Chemlib/QuantumChemistry/SpinHalf.lean
- FormalChem/QuantumChemistry/HylleraasUndheimMacDonald.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 086c7b7d619e1ad06ccfa0586fdeb0467392b0fa
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  gemini_4_neon: verified_faithful
  gpt_6_2_astra: verified_faithful
verdict: verified_faithful
audited_declarations_count: 13
audited_declarations:
- FormalChem.QuantumChemistry.HylleraasUndheimMacDonald.projected_action
- FormalChem.QuantumChemistry.HylleraasUndheimMacDonald.exact_le_ritz
- FormalChem.QuantumChemistry.HylleraasUndheimMacDonald.nested_interlacing
- FormalChem.QuantumChemistry.HylleraasUndheimMacDonald.ritz_monotone
- FormalChem.QuantumChemistry.HylleraasUndheimMacDonald.hum_interlacing
- FormalChem.QuantumChemistry.HylleraasUndheimMacDonald.ritz_eq_exact_of_top
- FormalChem.QuantumChemistry.HylleraasUndheimMacDonald.perturbation_ritz_bound
- FormalChem.QuantumChemistry.HylleraasUndheimMacDonald.overlap_posDef
- FormalChem.QuantumChemistry.HylleraasUndheimMacDonald.trial_basis_rayleigh
- FormalChem.QuantumChemistry.HylleraasUndheimMacDonald.stationary_iff
- FormalChem.QuantumChemistry.HylleraasUndheimMacDonald.secular_iff_stationary_value
- FormalChem.QuantumChemistry.HylleraasUndheimMacDonald.chain_hermitian
- FormalChem.QuantumChemistry.HylleraasUndheimMacDonald.strict_chain_witness
```

### `SA-M5-W28-McClelland-v1`

```yaml
record_id: SA-M5-W28-McClelland-v1
audit_kind: catalog_entry
entry_id: M5-W28-McClelland
module: FormalChem/Structure/McClelland.lean
watched_files:
- Chemlib/Foundations/PerronFrobenius.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/Structure/AdjacencySpectrum.lean
- Chemlib/Structure/MolecularGraph.lean
- FormalChem/Structure/McClelland.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 086c7b7d619e1ad06ccfa0586fdeb0467392b0fa
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  gemini_4_neon: verified_faithful
  gpt_6_2_astra: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 13
audited_declarations:
- FormalChem.Structure.McClelland.energy_eq_twice_positive_sum
- FormalChem.Structure.McClelland.energy_le_upperBound
- FormalChem.Structure.McClelland.upperBound_le_twice_sqrt
- FormalChem.Structure.McClelland.upperBound_strictMono_edges
- FormalChem.Structure.McClelland.upperBound_strictMono_vertices
- FormalChem.Structure.McClelland.energy_eq_upperBound_iff_abs
- FormalChem.Structure.McClelland.energy_eq_upperBound_iff_magnitude
- FormalChem.Structure.McClelland.energy_eq_upperBound_iff_regular
- FormalChem.Structure.McClelland.energy_eq_upperBound_iff_square
- FormalChem.Structure.McClelland.lowerBound_le_energy
- FormalChem.Structure.McClelland.ethylene_energy
- FormalChem.Structure.McClelland.allyl_spectrum
- FormalChem.Structure.McClelland.allyl_acyclic_strict
```

### `SA-M5-W29-HoffmanWielandt-v2`

```yaml
record_id: SA-M5-W29-HoffmanWielandt-v2
audit_kind: catalog_entry
entry_id: M5-W29-HoffmanWielandt
module: FormalChem/Foundations/HoffmanWielandt.lean
watched_files:
- Chemlib/Foundations/CourantFischer.lean
- FormalChem/Foundations/HoffmanWielandt.lean
- FormalChem/Foundations/WeylInequalities.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 895d2657a9fece609ddbc9538e61ad7b2027a695
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  gemini_4_neon: verified_faithful
  gpt_6_2_astra: verified_faithful
verdict: verified_faithful
audited_declarations_count: 11
audited_declarations:
- FormalChem.Foundations.HoffmanWielandt.overlap_doublyStochastic
- FormalChem.Foundations.HoffmanWielandt.trace_mul_eq_overlap_sum
- FormalChem.Foundations.HoffmanWielandt.frobenius_sq_eq_overlap_sum
- FormalChem.Foundations.HoffmanWielandt.doublyStochastic_rearrangement
- FormalChem.Foundations.HoffmanWielandt.doublyStochastic_maximum
- FormalChem.Foundations.HoffmanWielandt.optimal_matching
- FormalChem.Foundations.HoffmanWielandt.hoffman_wielandt_sq
- FormalChem.Foundations.HoffmanWielandt.hoffman_wielandt_eq_iff
- FormalChem.Foundations.HoffmanWielandt.hoffman_wielandt
- FormalChem.Foundations.HoffmanWielandt.sortedSpectrum_lipschitz
- FormalChem.Foundations.HoffmanWielandt.weyl_coordinate_bound
```

### `SA-M5-W29-FloryExponent-v2`

```yaml
record_id: SA-M5-W29-FloryExponent-v2
audit_kind: catalog_entry
entry_id: M5-W29-FloryExponent
module: FormalChem/PolymerAndSoftMatter/FloryExponent.lean
watched_files:
- Chemlib/Foundations/Premises.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/PolymerAndSoftMatter/FreelyJointedChain.lean
- Chemlib/PolymerAndSoftMatter/GaussianChainSpring.lean
- Chemlib/StatisticalMechanics/BoltzmannGibbs.lean
- FormalChem/PolymerAndSoftMatter/FloryExponent.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 62d575a7593324d4c2df3412621e2146f56b69f6
scope: v090_chemlib_upgrade_and_bridge_dual_blind_refresh
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_faithful
  kimi_k3_256k: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  independent_of_author: true
  review_commit: 62d575a7593324d4c2df3412621e2146f56b69f6
audited_declarations_count: 18
audited_declarations:
- FormalChem.PolymerAndSoftMatter.FloryExponent.modelAssumptions_nonempty
- FormalChem.PolymerAndSoftMatter.FloryExponent.elasticEnergy_eq_stretching_work
- FormalChem.PolymerAndSoftMatter.FloryExponent.floryRadius_pos
- FormalChem.PolymerAndSoftMatter.FloryExponent.floryRadius_balance
- FormalChem.PolymerAndSoftMatter.FloryExponent.freeEnergy_strictConvexOn
- FormalChem.PolymerAndSoftMatter.FloryExponent.critical_iff
- FormalChem.PolymerAndSoftMatter.FloryExponent.freeEnergy_strict_minimum
- FormalChem.PolymerAndSoftMatter.FloryExponent.gaussian_freeEnergy_strict_minimum
- FormalChem.PolymerAndSoftMatter.FloryExponent.floryExponent_dimensions
- FormalChem.PolymerAndSoftMatter.FloryExponent.floryRadius_three
- FormalChem.PolymerAndSoftMatter.FloryExponent.swelling_power_law
- FormalChem.PolymerAndSoftMatter.FloryExponent.swelling_eq_fixman
- FormalChem.PolymerAndSoftMatter.FloryExponent.swelling_tendsto_atTop
- FormalChem.PolymerAndSoftMatter.FloryExponent.swelling_eventually_gt_one
- FormalChem.PolymerAndSoftMatter.FloryExponent.idealEnergyRatio_eq_fixman
- FormalChem.PolymerAndSoftMatter.FloryExponent.crossoverLength_formula
- FormalChem.PolymerAndSoftMatter.FloryExponent.idealEnergyRatio_at_crossover
- FormalChem.PolymerAndSoftMatter.FloryExponent.crossover_regimes
```

### `SA-M5-W29-Koopmans-v1`

```yaml
record_id: SA-M5-W29-Koopmans-v1
audit_kind: catalog_entry
entry_id: M5-W29-Koopmans
module: FormalChem/QuantumChemistry/Koopmans.lean
watched_files:
- Chemlib/QuantumChemistry/BrillouinTheorem.lean
- Chemlib/QuantumChemistry/DeterminantExpansion.lean
- Chemlib/QuantumChemistry/SlaterDeterminant.lean
- Chemlib/QuantumChemistry/SpinHalf.lean
- FormalChem/QuantumChemistry/Koopmans.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 086c7b7d619e1ad06ccfa0586fdeb0467392b0fa
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  gemini_4_neon: verified_with_caveats
  gpt_6_2_astra: verified_faithful
verdict: verified_with_caveats
audited_declarations_count: 14
audited_declarations:
- FormalChem.QuantumChemistry.Koopmans.double_counting
- FormalChem.QuantumChemistry.Koopmans.pairSum_insert
- FormalChem.QuantumChemistry.Koopmans.frozen_energy_insert
- FormalChem.QuantumChemistry.Koopmans.orbitalEnergy_erase
- FormalChem.QuantumChemistry.Koopmans.ionization_potential
- FormalChem.QuantumChemistry.Koopmans.electron_affinity
- FormalChem.QuantumChemistry.Koopmans.ionization_extrema
- FormalChem.QuantumChemistry.Koopmans.relaxed_ionization_bound
- FormalChem.QuantumChemistry.Koopmans.fockMatrix_occupiedSet
- FormalChem.QuantumChemistry.Koopmans.canonical_ionization_potential
- FormalChem.QuantumChemistry.Koopmans.fock_occupied_action
- FormalChem.QuantumChemistry.Koopmans.occupied_rayleigh_bounds
- FormalChem.QuantumChemistry.Koopmans.single_hole_bracketing
- FormalChem.QuantumChemistry.Koopmans.two_electron_witness
```

### `SA-M5-W29-PulayForces-v1`

```yaml
record_id: SA-M5-W29-PulayForces-v1
audit_kind: catalog_entry
entry_id: M5-W29-PulayForces
module: FormalChem/QuantumChemistry/PulayForces.lean
watched_files:
- Chemlib/QuantumChemistry/DeterminantExpansion.lean
- Chemlib/QuantumChemistry/GaussianIntegrals.lean
- Chemlib/QuantumChemistry/SlaterDeterminant.lean
- Chemlib/QuantumChemistry/SpinHalf.lean
- FormalChem/QuantumChemistry/PulayForces.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 086c7b7d619e1ad06ccfa0586fdeb0467392b0fa
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  gemini_4_neon: verified_with_caveats
  gpt_6_2_astra: verified_faithful
verdict: verified_with_caveats
audited_declarations_count: 11
audited_declarations:
- FormalChem.QuantumChemistry.PulayForces.gram_deriv
- FormalChem.QuantumChemistry.PulayForces.orthonormality_deriv
- FormalChem.QuantumChemistry.PulayForces.gradient_decomposition
- FormalChem.QuantumChemistry.PulayForces.stationary_response_zero
- FormalChem.QuantumChemistry.PulayForces.stationary_gradient
- FormalChem.QuantumChemistry.PulayForces.integral_derivatives
- FormalChem.QuantumChemistry.PulayForces.fixed_basis_derivatives
- FormalChem.QuantumChemistry.PulayForces.fixed_basis_hellmann_feynman
- FormalChem.QuantumChemistry.PulayForces.normalized_rayleigh_deriv
- FormalChem.QuantumChemistry.PulayForces.moving_overlap_deriv
- FormalChem.QuantumChemistry.PulayForces.stationary_gaussian_pulay
```

### `SA-M5-W29-RoothaanHall-v3`

```yaml
record_id: SA-M5-W29-RoothaanHall-v3
audit_kind: catalog_entry
entry_id: M5-W29-RoothaanHall
module: FormalChem/QuantumChemistry/RoothaanHall.lean
watched_files:
- Chemlib/QuantumChemistry/BrillouinTheorem.lean
- Chemlib/QuantumChemistry/DeterminantExpansion.lean
- Chemlib/QuantumChemistry/SlaterDeterminant.lean
- Chemlib/QuantumChemistry/SpinHalf.lean
- FormalChem/Foundations/CauchyBinet.lean
- FormalChem/QuantumChemistry/LowdinOrthogonalization.lean
- FormalChem/QuantumChemistry/RoothaanHall.lean
- lake-manifest.json
- lean-toolchain
audited_commit: de75f6e50398d0b103a240736233c4b238979d8b
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_faithful
  deepseek_v4_1_flash: verified_with_caveats
verdict: verified_with_caveats
caveats:
- Real closed-shell RHF in a finite linearly independent AO basis with linear symmetric reciprocal two-electron response;
  occupied orbitals may be any invariant subspace without Aufbau ordering, and brillouin_stationarity relies on upstream BrillouinTheorem.ModelAssumptions.
provenance:
  independent_of_author: true
  generating_model_family: gpt
  review_commit: de75f6e50398d0b103a240736233c4b238979d8b
audited_declarations_count: 17
audited_declarations:
- FormalChem.QuantumChemistry.RoothaanHall.fock_symmetric
- FormalChem.QuantumChemistry.RoothaanHall.density_idempotent
- FormalChem.QuantumChemistry.RoothaanHall.density_electron_count
- FormalChem.QuantumChemistry.RoothaanHall.reducedFock_symmetric
- FormalChem.QuantumChemistry.RoothaanHall.lowdin_equivalence
- FormalChem.QuantumChemistry.RoothaanHall.lowdin_commutator
- FormalChem.QuantumChemistry.RoothaanHall.energy_derivative
- FormalChem.QuantumChemistry.RoothaanHall.stationary_iff_normalized_paths
- FormalChem.QuantumChemistry.RoothaanHall.stationary_iff_zeroBlock
- FormalChem.QuantumChemistry.RoothaanHall.density_rotation
- FormalChem.QuantumChemistry.RoothaanHall.zeroBlock_iff_canonical
- FormalChem.QuantumChemistry.RoothaanHall.stationary_iff_canonical
- FormalChem.QuantumChemistry.RoothaanHall.brillouin_stationarity
- FormalChem.QuantumChemistry.RoothaanHall.density_representation
- FormalChem.QuantumChemistry.RoothaanHall.scf_fixed_point_iff
- FormalChem.QuantumChemistry.RoothaanHall.generalized_eigenbasis
- FormalChem.QuantumChemistry.RoothaanHall.two_orbital_fixed_point
```

### `SA-M5-W29-FermiGoldenRule-v1`

```yaml
record_id: SA-M5-W29-FermiGoldenRule-v1
audit_kind: catalog_entry
entry_id: M5-W29-FermiGoldenRule
module: FormalChem/QuantumChemistry/FermiGoldenRule.lean
watched_files:
- Chemlib/QuantumChemistry/AngularMomentum.lean
- Chemlib/QuantumChemistry/PerturbationSeries.lean
- Chemlib/QuantumChemistry/SpinHalf.lean
- FormalChem/QuantumChemistry/FermiGoldenRule.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 086c7b7d619e1ad06ccfa0586fdeb0467392b0fa
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  gemini_4_neon: verified_faithful
  gpt_6_2_astra: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 17
audited_declarations:
- FormalChem.QuantumChemistry.FermiGoldenRule.amplitude_off_resonance
- FormalChem.QuantumChemistry.FermiGoldenRule.probability_off_resonance
- FormalChem.QuantumChemistry.FermiGoldenRule.amplitude_resonance
- FormalChem.QuantumChemistry.FermiGoldenRule.probability_resonance
- FormalChem.QuantumChemistry.FermiGoldenRule.probability_sinc
- FormalChem.QuantumChemistry.FermiGoldenRule.probability_continuous
- FormalChem.QuantumChemistry.FermiGoldenRule.model_transition_probability
- FormalChem.QuantumChemistry.FermiGoldenRule.harmonic_amplitude
- FormalChem.QuantumChemistry.FermiGoldenRule.integral_sinc_sq
- FormalChem.QuantumChemistry.FermiGoldenRule.kernel_nonneg
- FormalChem.QuantumChemistry.FermiGoldenRule.kernel_off_resonance
- FormalChem.QuantumChemistry.FermiGoldenRule.kernel_tail_bound
- FormalChem.QuantumChemistry.FermiGoldenRule.kernel_unit_mass
- FormalChem.QuantumChemistry.FermiGoldenRule.kernel_tail_mass_le
- FormalChem.QuantumChemistry.FermiGoldenRule.kernel_tail_tendsto
- FormalChem.QuantumChemistry.FermiGoldenRule.kernel_tendsto_delta
- FormalChem.QuantumChemistry.FermiGoldenRule.golden_rule
```

### `SA-M5-W29-ThirdLawNernst-v2`

```yaml
record_id: SA-M5-W29-ThirdLawNernst-v2
audit_kind: catalog_entry
entry_id: M5-W29-ThirdLawNernst
module: FormalChem/Thermodynamics/ThirdLawNernst.lean
watched_files:
- Chemlib/Thermodynamics/HeatCapacityRelations.lean
- Chemlib/Thermodynamics/MaxwellRelations.lean
- FormalChem/Thermodynamics/ThirdLawNernst.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 4585da219a7cefe9033811e30604c1cccb4ef924
scope: v0.12.0 namespace migration / transitive dependency refresh after chemlib v0.12.0 promotion and Stereochemistry deduplication
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_faithful
  kimi_k3_1_pro: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  independent_of_author: true
  review_commit: 4585da219a7cefe9033811e30604c1cccb4ef924
audited_declarations_count: 19
audited_declarations:
- FormalChem.Thermodynamics.ThirdLawNernst.entropy_strictMono
- FormalChem.Thermodynamics.ThirdLawNernst.entropy_tendsto
- FormalChem.Thermodynamics.ThirdLawNernst.nernst_entropy_difference
- FormalChem.Thermodynamics.ThirdLawNernst.capacity_liminf_zero
- FormalChem.Thermodynamics.ThirdLawNernst.capacity_limit_eq_zero
- FormalChem.Thermodynamics.ThirdLawNernst.capacity_tendsto_of_monotone_near
- FormalChem.Thermodynamics.ThirdLawNernst.cp_cv_tendsto_zero
- FormalChem.Thermodynamics.ThirdLawNernst.expansion_tendsto_zero
- FormalChem.Thermodynamics.ThirdLawNernst.finite_cooling_positive
- FormalChem.Thermodynamics.ThirdLawNernst.adiabat_to_zero_of_gap
- FormalChem.Thermodynamics.ThirdLawNernst.ground_entropy_eq_iff_no_adiabat
- FormalChem.Thermodynamics.ThirdLawNernst.adiabat_to_zero_at_intermediate_pressure
- FormalChem.Thermodynamics.ThirdLawNernst.ground_entropy_eq_iff_finite_cooling
- FormalChem.Thermodynamics.ThirdLawNernst.debye_integral
- FormalChem.Thermodynamics.ThirdLawNernst.debye_low_temperature
- FormalChem.Thermodynamics.ThirdLawNernst.debye_pressure_maxwell
- FormalChem.Thermodynamics.ThirdLawNernst.coolingRatio_spec
- FormalChem.Thermodynamics.ThirdLawNernst.debye_adiabat_temperature
- FormalChem.Thermodynamics.ThirdLawNernst.debye_geometric_cooling
```

### `SA-M5-W29-RRKMRate-v2`

```yaml
record_id: SA-M5-W29-RRKMRate-v2
audit_kind: catalog_entry
entry_id: M5-W29-RRKMRate
module: FormalChem/Kinetics/RRKMRate.lean
watched_files:
- Chemlib/Foundations/Premises.lean
- Chemlib/Kinetics/ArrheniusLaw.lean
- Chemlib/Kinetics/CollisionTheory.lean
- Chemlib/Kinetics/LindemannFalloff.lean
- Chemlib/Kinetics/TransitionStateTheory.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/StatisticalMechanics/Equipartition.lean
- FormalChem/Kinetics/RRKMRate.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 6197494bc4f8f7d0c61b9090180d719767f46f8c
scope: v0.13.0 namespace migration / transitive dependency refresh after chemlib v0.13.0 promotion
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_faithful
  kimi_k3_1_pro: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  independent_of_author: true
  review_commit: 6197494bc4f8f7d0c61b9090180d719767f46f8c
audited_declarations_count: 20
audited_declarations:
- FormalChem.Kinetics.RRKMRate.microRate_below
- FormalChem.Kinetics.RRKMRate.microRate_above
- FormalChem.Kinetics.RRKMRate.microRate_at_threshold
- FormalChem.Kinetics.RRKMRate.stateSum_pos
- FormalChem.Kinetics.RRKMRate.microRate_pos
- FormalChem.Kinetics.RRKMRate.microRate_monotone_of_log_slopes
- FormalChem.Kinetics.RRKMRate.harmonic_stateSum
- FormalChem.Kinetics.RRKMRate.harmonic_rate_eq
- FormalChem.Kinetics.RRKMRate.harmonic_strictMono
- FormalChem.Kinetics.RRKMRate.harmonic_lt_prefactor
- FormalChem.Kinetics.RRKMRate.harmonic_high_energy_limit
- FormalChem.Kinetics.RRKMRate.partition_pos
- FormalChem.Kinetics.RRKMRate.boltzmann_stateSum
- FormalChem.Kinetics.RRKMRate.boltzmann_stateSum_at_temperature
- FormalChem.Kinetics.RRKMRate.thermal_rate_eq_tst
- FormalChem.Kinetics.RRKMRate.collisionRate_eq_lindemann
- FormalChem.Kinetics.RRKMRate.collisionRate_limit
- FormalChem.Kinetics.RRKMRate.unimolecular_le_thermal
- FormalChem.Kinetics.RRKMRate.unimolecular_high_pressure_limit
- FormalChem.Kinetics.RRKMRate.modelAssumptions_nonempty
```

### `SA-M5-W29-ChainBranching-v2`

```yaml
record_id: SA-M5-W29-ChainBranching-v2
audit_kind: catalog_entry
entry_id: M5-W29-ChainBranching
module: FormalChem/Kinetics/ChainBranching.lean
watched_files:
- Chemlib/Foundations/Premises.lean
- Chemlib/Kinetics/ArrheniusLaw.lean
- Chemlib/Kinetics/CollisionTheory.lean
- Chemlib/Kinetics/LindemannFalloff.lean
- Chemlib/Kinetics/TransitionStateTheory.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/StatisticalMechanics/Equipartition.lean
- FormalChem/Kinetics/ChainBranching.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 6197494bc4f8f7d0c61b9090180d719767f46f8c
scope: v0.13.0 namespace migration / transitive dependency refresh after chemlib v0.13.0 promotion
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_with_caveats
  kimi_k3_1_pro: verified_faithful
verdict: verified_with_caveats
caveats:
- Constant initiation, branching and termination rates at fixed temperature in an isothermal model.
- A constant initiation source changes both the critical trajectory and the induction-time limit.
- The pressure model assumes fixed composition with bath concentration proportional to pressure, and the coupled model tracks
  radicals and one precursor only.
provenance:
  independent_of_author: true
  review_commit: 6197494bc4f8f7d0c61b9090180d719767f46f8c
audited_declarations_count: 27
audited_declarations:
- FormalChem.Kinetics.ChainBranching.netRate_continuous
- FormalChem.Kinetics.ChainBranching.critical_iff
- FormalChem.Kinetics.ChainBranching.concentration_isSolution
- FormalChem.Kinetics.ChainBranching.solution_iff
- FormalChem.Kinetics.ChainBranching.subcritical_formula
- FormalChem.Kinetics.ChainBranching.subcritical_steady_state
- FormalChem.Kinetics.ChainBranching.subcritical_limit
- FormalChem.Kinetics.ChainBranching.subcritical_monotone
- FormalChem.Kinetics.ChainBranching.critical_growth
- FormalChem.Kinetics.ChainBranching.supercritical_growth
- FormalChem.Kinetics.ChainBranching.runaway_iff
- FormalChem.Kinetics.ChainBranching.runaway_indicator_discontinuous
- FormalChem.Kinetics.ChainBranching.steadyState_diverges
- FormalChem.Kinetics.ChainBranching.induction_hits_iff
- FormalChem.Kinetics.ChainBranching.inductionTime_pos
- FormalChem.Kinetics.ChainBranching.subcritical_threshold_domain
- FormalChem.Kinetics.ChainBranching.inductionTime_continuous_at_zero
- FormalChem.Kinetics.ChainBranching.homogeneous_hits_iff
- FormalChem.Kinetics.ChainBranching.homogeneous_induction_diverges
- FormalChem.Kinetics.ChainBranching.pressure_stabilization
- FormalChem.Kinetics.ChainBranching.pressureRate_from_generator
- FormalChem.Kinetics.ChainBranching.two_pressure_limits
- FormalChem.Kinetics.ChainBranching.below_pressure_tip
- FormalChem.Kinetics.ChainBranching.at_pressure_tip
- FormalChem.Kinetics.ChainBranching.jacobian_mulVec
- FormalChem.Kinetics.ChainBranching.trace_det_criterion
- FormalChem.Kinetics.ChainBranching.delayed_runaway
```

### `SA-M5-W29-SurfaceComplexation-v2`

```yaml
record_id: SA-M5-W29-SurfaceComplexation-v2
audit_kind: catalog_entry
entry_id: M5-W29-SurfaceComplexation
module: FormalChem/EnvironmentalAndGeochemistry/SurfaceComplexation.lean
watched_files:
- Chemlib/AnalyticalChemistry/AcidBase.lean
- Chemlib/ComputationalChemistry/ImplicitSolvationContinuum.lean
- Chemlib/Electrochemistry/DebyeHuckelActivity.lean
- Chemlib/Electrochemistry/GouyChapman.lean
- Chemlib/Kinetics/MassAction.lean
- Chemlib/Kinetics/Network.lean
- Chemlib/Meta/SimpSets.lean
- FormalChem/EnvironmentalAndGeochemistry/MetalSpeciation.lean
- FormalChem/EnvironmentalAndGeochemistry/SurfaceComplexation.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 4ce8dafb9fad8911cfc3489771ccb0750e7d786c
scope: v0.14.0 namespace migration dual-blind semantic audit refresh
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_faithful
  kimi_k3_1_pro: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  independent_of_author: true
  review_commit: 4ce8dafb9fad8911cfc3489771ccb0750e7d786c
audited_declarations_count: 28
audited_declarations:
- FormalChem.EnvironmentalAndGeochemistry.SurfaceComplexation.fractions_sum
- FormalChem.EnvironmentalAndGeochemistry.SurfaceComplexation.fractions_satisfy_mass_action
- FormalChem.EnvironmentalAndGeochemistry.SurfaceComplexation.speciation_of_mass_action
- FormalChem.EnvironmentalAndGeochemistry.SurfaceComplexation.charge_from_populations
- FormalChem.EnvironmentalAndGeochemistry.SurfaceComplexation.charge_eq_zero_iff_populations_eq
- FormalChem.EnvironmentalAndGeochemistry.SurfaceComplexation.charge_formula
- FormalChem.EnvironmentalAndGeochemistry.SurfaceComplexation.charge_eq_mean
- FormalChem.EnvironmentalAndGeochemistry.SurfaceComplexation.charge_strictMonoOn_h
- FormalChem.EnvironmentalAndGeochemistry.SurfaceComplexation.charge_bounds
- FormalChem.EnvironmentalAndGeochemistry.SurfaceComplexation.charge_zero_iff_h
- FormalChem.EnvironmentalAndGeochemistry.SurfaceComplexation.surface_fractions_of_mass_action
- FormalChem.EnvironmentalAndGeochemistry.SurfaceComplexation.siteCharge_formula
- FormalChem.EnvironmentalAndGeochemistry.SurfaceComplexation.siteCharge_strictAnti_ph
- FormalChem.EnvironmentalAndGeochemistry.SurfaceComplexation.siteCharge_strictAnti_potential
- FormalChem.EnvironmentalAndGeochemistry.SurfaceComplexation.fixedPotentialPzc_zero
- FormalChem.EnvironmentalAndGeochemistry.SurfaceComplexation.fixedPotential_signs
- FormalChem.EnvironmentalAndGeochemistry.SurfaceComplexation.zeroPotential_signs
- FormalChem.EnvironmentalAndGeochemistry.SurfaceComplexation.grahame_strictMono
- FormalChem.EnvironmentalAndGeochemistry.SurfaceComplexation.grahame_surjective
- FormalChem.EnvironmentalAndGeochemistry.SurfaceComplexation.existsUnique_potential
- FormalChem.EnvironmentalAndGeochemistry.SurfaceComplexation.equilibrium_grahame
- FormalChem.EnvironmentalAndGeochemistry.SurfaceComplexation.equilibriumPotential_strictAnti
- FormalChem.EnvironmentalAndGeochemistry.SurfaceComplexation.equilibriumCharge_strictAnti
- FormalChem.EnvironmentalAndGeochemistry.SurfaceComplexation.equilibriumCharge_strictMonoOn_bulkH
- FormalChem.EnvironmentalAndGeochemistry.SurfaceComplexation.equilibriumPotential_at_pzc
- FormalChem.EnvironmentalAndGeochemistry.SurfaceComplexation.equilibriumPotential_signs
- FormalChem.EnvironmentalAndGeochemistry.SurfaceComplexation.equilibriumCharge_signs
- FormalChem.EnvironmentalAndGeochemistry.SurfaceComplexation.equilibrium_potential_charge_signs
```

### `SA-M5-W29-StreeterPhelps-v5`

```yaml
record_id: SA-M5-W29-StreeterPhelps-v5
audit_kind: catalog_entry
entry_id: M5-W29-StreeterPhelps
module: FormalChem/EnvironmentalAndGeochemistry/StreeterPhelps.lean
watched_files:
- Chemlib/ChemicalEngineering/FickDiffusion.lean
- Chemlib/ChemicalEngineering/HagenPoiseuille.lean
- Chemlib/ChemicalEngineering/Transport.lean
- Chemlib/Dynamics/Flow.lean
- Chemlib/EnvironmentalAndGeochemistry/ContaminantTransport.lean
- Chemlib/EnvironmentalAndGeochemistry/DarcyFlow.lean
- Chemlib/Foundations/Premises.lean
- Chemlib/Kinetics/MassAction.lean
- Chemlib/Kinetics/Network.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/Thermodynamics/ChemicalEquilibrium.lean
- Chemlib/Thermodynamics/ChemicalPotential.lean
- Chemlib/Thermodynamics/GibbsHelmholtz.lean
- Chemlib/Thermodynamics/MaxwellRelations.lean
- FormalChem/EnvironmentalAndGeochemistry/StreeterPhelps.lean
- lake-manifest.json
- lean-toolchain
audited_commit: de75f6e50398d0b103a240736233c4b238979d8b
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_faithful
  deepseek_v4_1_flash: verified_with_caveats
verdict: verified_with_caveats
caveats:
- Plug flow without dispersion at constant positive velocity, temperature, and first-order rates, excluding photosynthesis,
  sediment demand, and distributed inputs; peak results additionally require rising deficit a*z < d*l.
provenance:
  independent_of_author: true
  generating_model_family: gpt
  review_commit: de75f6e50398d0b103a240736233c4b238979d8b
audited_declarations_count: 27
audited_declarations:
- FormalChem.EnvironmentalAndGeochemistry.StreeterPhelps.travelTime_eq
- FormalChem.EnvironmentalAndGeochemistry.StreeterPhelps.deficit_equal
- FormalChem.EnvironmentalAndGeochemistry.StreeterPhelps.deficit_distinct
- FormalChem.EnvironmentalAndGeochemistry.StreeterPhelps.deficit_rate_limit
- FormalChem.EnvironmentalAndGeochemistry.StreeterPhelps.deficit_distinct_limit
- FormalChem.EnvironmentalAndGeochemistry.StreeterPhelps.bod_hasDerivAt
- FormalChem.EnvironmentalAndGeochemistry.StreeterPhelps.deficit_hasDerivAt
- FormalChem.EnvironmentalAndGeochemistry.StreeterPhelps.deficit_nonneg
- FormalChem.EnvironmentalAndGeochemistry.StreeterPhelps.deficit_pos
- FormalChem.EnvironmentalAndGeochemistry.StreeterPhelps.deficit_recovery
- FormalChem.EnvironmentalAndGeochemistry.StreeterPhelps.trajectory_solves
- FormalChem.EnvironmentalAndGeochemistry.StreeterPhelps.trajectory_unique
- FormalChem.EnvironmentalAndGeochemistry.StreeterPhelps.critical_stationary
- FormalChem.EnvironmentalAndGeochemistry.StreeterPhelps.criticalTime_pos
- FormalChem.EnvironmentalAndGeochemistry.StreeterPhelps.criticalDeficit_eq
- FormalChem.EnvironmentalAndGeochemistry.StreeterPhelps.stationary_iff_criticalTime
- FormalChem.EnvironmentalAndGeochemistry.StreeterPhelps.critical_strict_max
- FormalChem.EnvironmentalAndGeochemistry.StreeterPhelps.deficit_strictAnti_of_nonrising
- FormalChem.EnvironmentalAndGeochemistry.StreeterPhelps.deficit_zero_data
- FormalChem.EnvironmentalAndGeochemistry.StreeterPhelps.boundary_max
- FormalChem.EnvironmentalAndGeochemistry.StreeterPhelps.expRatio_deriv
- FormalChem.EnvironmentalAndGeochemistry.StreeterPhelps.criticalDeficit_load_deriv
- FormalChem.EnvironmentalAndGeochemistry.StreeterPhelps.criticalDeficit_rate_deriv
- FormalChem.EnvironmentalAndGeochemistry.StreeterPhelps.criticalDeficit_sensitivity_signs
- FormalChem.EnvironmentalAndGeochemistry.StreeterPhelps.criticalDeficit_load_strictMono
- FormalChem.EnvironmentalAndGeochemistry.StreeterPhelps.criticalDeficit_rate_strictAnti
- FormalChem.EnvironmentalAndGeochemistry.StreeterPhelps.downstream_recovery
```

### `SA-M5-W29-SilicateWeathering-v2`

```yaml
record_id: SA-M5-W29-SilicateWeathering-v2
audit_kind: catalog_entry
entry_id: M5-W29-SilicateWeathering
module: FormalChem/EnvironmentalAndGeochemistry/SilicateWeathering.lean
watched_files:
- Chemlib/EnvironmentalAndGeochemistry/RadiativeForcing.lean
- Chemlib/Kinetics/ArrheniusLaw.lean
- Chemlib/Kinetics/FirstOrderRateLaws.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/QuantumChemistry/VariationalPrinciple.lean
- Chemlib/StatisticalMechanics/BoltzmannGibbs.lean
- Chemlib/StatisticalMechanics/Equipartition.lean
- Chemlib/StatisticalMechanics/HarmonicOscillatorEnsemble.lean
- Chemlib/SurfaceAndCatalysis/EyringTST.lean
- FormalChem/EnvironmentalAndGeochemistry/MineralDissolution.lean
- FormalChem/EnvironmentalAndGeochemistry/SilicateWeathering.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 03d4faae880f00be659f5ba517e4b69e5282e560
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_faithful
  gemini_4_neon: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  independent_of_author: true
  review_commit: 03d4faae880f00be659f5ba517e4b69e5282e560
audited_declarations_count: 27
audited_declarations:
- FormalChem.EnvironmentalAndGeochemistry.SilicateWeathering.mineral_eq
- FormalChem.EnvironmentalAndGeochemistry.SilicateWeathering.flux_eq
- FormalChem.EnvironmentalAndGeochemistry.SilicateWeathering.flux_pos
- FormalChem.EnvironmentalAndGeochemistry.SilicateWeathering.flux_differentiableAt
- FormalChem.EnvironmentalAndGeochemistry.SilicateWeathering.flux_temperature_response
- FormalChem.EnvironmentalAndGeochemistry.SilicateWeathering.flux_strictMono_temperature
- FormalChem.EnvironmentalAndGeochemistry.SilicateWeathering.climate_eq
- FormalChem.EnvironmentalAndGeochemistry.SilicateWeathering.climate_hasDerivAt
- FormalChem.EnvironmentalAndGeochemistry.SilicateWeathering.climate_strictMono
- FormalChem.EnvironmentalAndGeochemistry.SilicateWeathering.coupled_runoff_response
- FormalChem.EnvironmentalAndGeochemistry.SilicateWeathering.coupled_response
- FormalChem.EnvironmentalAndGeochemistry.SilicateWeathering.coupled_runoff_strictMono
- FormalChem.EnvironmentalAndGeochemistry.SilicateWeathering.coupled_strictMono
- FormalChem.EnvironmentalAndGeochemistry.SilicateWeathering.climate_pressureAt
- FormalChem.EnvironmentalAndGeochemistry.SilicateWeathering.physical_iff
- FormalChem.EnvironmentalAndGeochemistry.SilicateWeathering.existsUnique_steady
- FormalChem.EnvironmentalAndGeochemistry.SilicateWeathering.coupled_image
- FormalChem.EnvironmentalAndGeochemistry.SilicateWeathering.degassing_response
- FormalChem.EnvironmentalAndGeochemistry.SilicateWeathering.solar_buffering
- FormalChem.EnvironmentalAndGeochemistry.SilicateWeathering.sensitivity_threshold
- FormalChem.EnvironmentalAndGeochemistry.SilicateWeathering.feedback_jacobian
- FormalChem.EnvironmentalAndGeochemistry.SilicateWeathering.linearized_decay
- FormalChem.EnvironmentalAndGeochemistry.SilicateWeathering.lyapunov_descent
- FormalChem.EnvironmentalAndGeochemistry.SilicateWeathering.lyapunov_hasDerivAt
- FormalChem.EnvironmentalAndGeochemistry.SilicateWeathering.physical_forward_solution
- FormalChem.EnvironmentalAndGeochemistry.SilicateWeathering.physical_invariant
- FormalChem.EnvironmentalAndGeochemistry.SilicateWeathering.global_convergence
```

### `SA-M5-W30-BlackBoxing-v1`

```yaml
record_id: SA-M5-W30-BlackBoxing-v1
audit_kind: catalog_entry
entry_id: M5-W30-BlackBoxing
module: FormalChem/Composition/BlackBoxing.lean
watched_files:
- Chemlib/Composition/OpenNetworks.lean
- Chemlib/Composition/StoichiometricMonoid.lean
- Chemlib/Composition/SymmetricMonoidalNetworks.lean
- Chemlib/Foundations/Stoichiometry.lean
- Chemlib/Kinetics/MassAction.lean
- Chemlib/Kinetics/Network.lean
- Chemlib/Meta/SimpSets.lean
- FormalChem/Composition/BlackBoxing.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 086c7b7d619e1ad06ccfa0586fdeb0467392b0fa
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  gemini_4_neon: verified_faithful
  gpt_6_2_astra: verified_faithful
verdict: verified_faithful
audited_declarations_count: 27
audited_declarations:
- FormalChem.Composition.BlackBoxing.interface_current
- FormalChem.Composition.BlackBoxing.blackBox_serial
- FormalChem.Composition.BlackBoxing.blackBox_tensor
- FormalChem.Composition.BlackBoxing.blackBox_identity
- FormalChem.Composition.BlackBoxing.grayBox_serial
- FormalChem.Composition.BlackBoxing.grayBox_tensor
- FormalChem.Composition.BlackBoxing.grayBox_wire
- FormalChem.Composition.BlackBoxing.grayBox_identity
- FormalChem.Composition.BlackBoxing.blackBox_wiring_equiv
- FormalChem.Composition.BlackBoxing.blackBox_reaction_serial
- FormalChem.Composition.BlackBoxing.blackBox_reaction_tensor
- FormalChem.Composition.BlackBoxing.blackBox_reversible
- FormalChem.Composition.BlackBoxing.reversible_chain
- FormalChem.Composition.BlackBoxing.blackBox_iso
- FormalChem.Composition.BlackBoxing.grayBoxFunctor_map
- FormalChem.Composition.BlackBoxing.blackBoxFunctor_map
- FormalChem.Composition.BlackBoxing.generator_surjective
- FormalChem.Composition.BlackBoxing.blackBox_product
- FormalChem.Composition.BlackBoxing.boundaryTensor_assoc
- FormalChem.Composition.BlackBoxing.boundaryTensor_leftUnit
- FormalChem.Composition.BlackBoxing.boundaryTensor_rightUnit
- FormalChem.Composition.BlackBoxing.boundaryTensor_swap
- FormalChem.Composition.BlackBoxing.grayBoxFunctor_tensor
- FormalChem.Composition.BlackBoxing.blackBoxFunctor_tensor
- FormalChem.Composition.BlackBoxing.forget_serial
- FormalChem.Composition.BlackBoxing.forget_tensor
- FormalChem.Composition.BlackBoxing.blackBox_symmetry
```

### `SA-M5-W30-NetworkMorphisms-v2`

```yaml
record_id: SA-M5-W30-NetworkMorphisms-v2
audit_kind: catalog_entry
entry_id: M5-W30-NetworkMorphisms
module: FormalChem/Composition/NetworkMorphisms.lean
watched_files:
- Chemlib/Composition/PetriNet.lean
- Chemlib/Composition/PlaceInvariants.lean
- Chemlib/Kinetics/MassAction.lean
- Chemlib/Kinetics/Network.lean
- Chemlib/Meta/SimpSets.lean
- FormalChem/Composition/NetworkMorphisms.lean
- lake-manifest.json
- lean-toolchain
audited_commit: d619f4c214b7f965dafdaea574a49d9c2761f45c
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_3_astra: verified_faithful
verdict: verified_faithful
audited_declarations_count: 18
audited_declarations:
- FormalChem.Composition.NetworkMorphisms.complex_commutes
- FormalChem.Composition.NetworkMorphisms.endpoint_commutes
- FormalChem.Composition.NetworkMorphisms.incidence_commutes
- FormalChem.Composition.NetworkMorphisms.stoichiometry_commutes
- FormalChem.Composition.NetworkMorphisms.pullback_placeInvariant
- FormalChem.Composition.NetworkMorphisms.conserved_on_reachable
- FormalChem.Composition.NetworkMorphisms.monomial_pullback
- FormalChem.Composition.NetworkMorphisms.flux_pullback
- FormalChem.Composition.NetworkMorphisms.vectorField_of_flux
- FormalChem.Composition.NetworkMorphisms.vectorField_pullback
- FormalChem.Composition.NetworkMorphisms.complexBalanced_of_flux
- FormalChem.Composition.NetworkMorphisms.map_posEquilibrium
- FormalChem.Composition.NetworkMorphisms.map_complexBalanced
- FormalChem.Composition.NetworkMorphisms.deficiency_image_balance
- FormalChem.Composition.NetworkMorphisms.deficiency_eq_iff
- FormalChem.Composition.NetworkMorphisms.deficiency_le_iff
- FormalChem.Composition.NetworkMorphisms.deficiency_iso
- FormalChem.Composition.NetworkMorphisms.surjective_deficiency_counterexample
```

### `SA-M5-W30-PoincareBendixson-v3`

```yaml
record_id: SA-M5-W30-PoincareBendixson-v3
audit_kind: catalog_entry
entry_id: M5-W30-PoincareBendixson
module: FormalChem/Dynamics/PoincareBendixson.lean
watched_files:
- Chemlib/Dynamics/BendixsonDulac.lean
- Chemlib/Dynamics/FirstIntegrals.lean
- Chemlib/Dynamics/Flow.lean
- Chemlib/Dynamics/LaSalle.lean
- Chemlib/Dynamics/LinearSystems.lean
- Chemlib/Kinetics/MassAction.lean
- Chemlib/Kinetics/Network.lean
- Chemlib/Meta/SimpSets.lean
- FormalChem/Dynamics/PoincareBendixson.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 6197494bc4f8f7d0c61b9090180d719767f46f8c
scope: v0.13.0 namespace migration / transitive dependency refresh after chemlib v0.13.0 promotion
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_with_caveats
  kimi_k3_1_pro: verified_faithful
verdict: verified_with_caveats
caveats:
- Planar flows with joint C¹ dependence on time and initial state and forward precompact orbits.
- Transversal geometry enters through the explicit planar Jordan separation predicate rather than a fixed section.
- Orientation is tested immediately after departure and before a possible contact, so grazing contact is excluded.
provenance:
  independent_of_author: true
  review_commit: 6197494bc4f8f7d0c61b9090180d719767f46f8c
audited_declarations_count: 41
audited_declarations:
- FormalChem.Dynamics.PoincareBendixson.separation_of_return_loops
- FormalChem.Dynamics.PoincareBendixson.transversal_monotonicity
- FormalChem.Dynamics.PoincareBendixson.successive_crossings_monotone
- FormalChem.Dynamics.PoincareBendixson.omega_properties
- FormalChem.Dynamics.PoincareBendixson.straight_flow_box
- FormalChem.Dynamics.PoincareBendixson.regular_flow_box
- FormalChem.Dynamics.PoincareBendixson.transversal_unique
- FormalChem.Dynamics.PoincareBendixson.recurrent_limit
- FormalChem.Dynamics.PoincareBendixson.periodic_limit
- FormalChem.Dynamics.PoincareBendixson.poincare_bendixson
- FormalChem.Dynamics.PoincareBendixson.trapping_annulus
- FormalChem.Dynamics.PoincareBendixson.hopf_radial_ode
- FormalChem.Dynamics.PoincareBendixson.hopf_trajectory
- FormalChem.Dynamics.PoincareBendixson.hopf_initial
- FormalChem.Dynamics.PoincareBendixson.hopf_annulus_invariant
- FormalChem.Dynamics.PoincareBendixson.hopf_annulus_regular
- FormalChem.Dynamics.PoincareBendixson.hopf_cycle_periodic
- FormalChem.Dynamics.PoincareBendixson.hopf_omega
- FormalChem.Dynamics.PoincareBendixson.hopf_jordan_separation
- FormalChem.Dynamics.PoincareBendixson.hopf_section_separation
- FormalChem.Dynamics.PoincareBendixson.hopf_crossings
- FormalChem.Dynamics.PoincareBendixson.hopf_distinct_crossings
- FormalChem.Dynamics.PoincareBendixson.hopf_transverse
- FormalChem.Dynamics.PoincareBendixson.hopf_annulus_compact
- FormalChem.Dynamics.PoincareBendixson.hopf_annulus_limit
- FormalChem.Dynamics.PoincareBendixson.oscillator_separatedAt
- FormalChem.Dynamics.PoincareBendixson.oscillator_poincare_bendixson
- FormalChem.Dynamics.PoincareBendixson.oscillator_trapping_annulus
- FormalChem.Dynamics.PoincareBendixson.strict_divergence_excludes_cycle
- FormalChem.Dynamics.PoincareBendixson.spiralField_smooth
- FormalChem.Dynamics.PoincareBendixson.spiralFlow_smooth
- FormalChem.Dynamics.PoincareBendixson.spiralScale_closed_form
- FormalChem.Dynamics.PoincareBendixson.spiral_radial_ode
- FormalChem.Dynamics.PoincareBendixson.spiral_radius_order
- FormalChem.Dynamics.PoincareBendixson.spiral_separatedAt
- FormalChem.Dynamics.PoincareBendixson.spiral_distinct_crossings
- FormalChem.Dynamics.PoincareBendixson.spiral_radius_limit
- FormalChem.Dynamics.PoincareBendixson.spiral_annulus_invariant
- FormalChem.Dynamics.PoincareBendixson.spiral_annulus_omega
- FormalChem.Dynamics.PoincareBendixson.spiral_poincare_bendixson
- FormalChem.Dynamics.PoincareBendixson.spiral_trapping_annulus
```

### `SA-M5-W30-GlobalAttractor-v2`

```yaml
record_id: SA-M5-W30-GlobalAttractor-v2
audit_kind: catalog_entry
entry_id: M5-W30-GlobalAttractor
module: FormalChem/Dynamics/GlobalAttractor.lean
watched_files:
- Chemlib/Dynamics/Flow.lean
- Chemlib/Dynamics/LaSalle.lean
- Chemlib/Dynamics/LinearSystems.lean
- Chemlib/Kinetics/MassAction.lean
- Chemlib/Kinetics/Network.lean
- Chemlib/Meta/SimpSets.lean
- FormalChem/Dynamics/GlobalAttractor.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 4585da219a7cefe9033811e30604c1cccb4ef924
scope: v0.12.0 namespace migration / transitive dependency refresh after chemlib v0.12.0 promotion and Stereochemistry deduplication
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_faithful
  kimi_k3_1_pro: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  independent_of_author: true
  review_commit: 4585da219a7cefe9033811e30604c1cccb4ef924
audited_declarations_count: 16
audited_declarations:
- FormalChem.Dynamics.GlobalAttractor.setOmega_eq
- FormalChem.Dynamics.GlobalAttractor.attractor_nonempty
- FormalChem.Dynamics.GlobalAttractor.attractor_compact
- FormalChem.Dynamics.GlobalAttractor.attractor_attracts
- FormalChem.Dynamics.GlobalAttractor.attractor_invariant
- FormalChem.Dynamics.GlobalAttractor.globalAttractor
- FormalChem.Dynamics.GlobalAttractor.globalAttractor_unique
- FormalChem.Dynamics.GlobalAttractor.setOmega_absorbing_eq
- FormalChem.Dynamics.GlobalAttractor.exists_completeTrajectory
- FormalChem.Dynamics.GlobalAttractor.attractor_eq_completeBounded
- FormalChem.Dynamics.GlobalAttractor.gradient_trajectory_limits
- FormalChem.Dynamics.GlobalAttractor.gradient_attractor_eq_unstable
- FormalChem.Dynamics.GlobalAttractor.laSalle_nonincreasing
- FormalChem.Dynamics.GlobalAttractor.decay_absorbing
- FormalChem.Dynamics.GlobalAttractor.decay_equilibria
- FormalChem.Dynamics.GlobalAttractor.decay_globalAttractor
```

### `SA-M5-W30-GenericConvergence-v3`

```yaml
record_id: SA-M5-W30-GenericConvergence-v3
audit_kind: catalog_entry
entry_id: M5-W30-GenericConvergence
module: FormalChem/Dynamics/GenericConvergence.lean
watched_files:
- Chemlib/Dynamics/Flow.lean
- Chemlib/Dynamics/LinearSystems.lean
- Chemlib/Kinetics/MassAction.lean
- Chemlib/Kinetics/Network.lean
- Chemlib/Meta/SimpSets.lean
- FormalChem/Dynamics/GenericConvergence.lean
- FormalChem/Dynamics/Gronwall.lean
- FormalChem/Dynamics/KamkeComparison.lean
- lake-manifest.json
- lean-toolchain
audited_commit: e883850d8250613acd4739dcafac80f76fbf6a98
scope: Wave A boilerplate ModelAssumptions retirement full-module dual-blind re-audit (28 declarations)
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_faithful
  deepseek_v4_1_flash: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  independent_of_author: true
  review_commit: e883850d8250613acd4739dcafac80f76fbf6a98
audited_declarations_count: 28
audited_declarations:
- FormalChem.Dynamics.GenericConvergence.ordered_iff
- FormalChem.Dynamics.GenericConvergence.cooperative_solution_map_monotone
- FormalChem.Dynamics.GenericConvergence.StronglyMonotone.monotone
- FormalChem.Dynamics.GenericConvergence.omega_unordered
- FormalChem.Dynamics.GenericConvergence.omega_not_strongly_ordered
- FormalChem.Dynamics.GenericConvergence.periodic_mem_omega
- FormalChem.Dynamics.GenericConvergence.periodic_orbit_unordered
- FormalChem.Dynamics.GenericConvergence.converge_of_ordered_samples
- FormalChem.Dynamics.GenericConvergence.monotone_samples
- FormalChem.Dynamics.GenericConvergence.antitone_samples
- FormalChem.Dynamics.GenericConvergence.periodic_or_convergent_of_ordered_return
- FormalChem.Dynamics.GenericConvergence.common_limit_equilibrium
- FormalChem.Dynamics.GenericConvergence.limit_set_dichotomy
- FormalChem.Dynamics.GenericConvergence.countable_exceptional_parameters
- FormalChem.Dynamics.GenericConvergence.exceptional_parameters_volume_zero
- FormalChem.Dynamics.GenericConvergence.exceptional_volume_zero
- FormalChem.Dynamics.GenericConvergence.omega_connected
- FormalChem.Dynamics.GenericConvergence.converge_of_quasiconvergent
- FormalChem.Dynamics.GenericConvergence.dense_quasiconvergent
- FormalChem.Dynamics.GenericConvergence.stronglyMonotone_of_irreducible
- FormalChem.Dynamics.GenericConvergence.hirsch_generic_convergence
- FormalChem.Dynamics.GenericConvergence.dense_interior_convergent
- FormalChem.Dynamics.GenericConvergence.hirsch_approaches_equilibria
- FormalChem.Dynamics.GenericConvergence.hirsch_dense_open_convergence
- FormalChem.Dynamics.GenericConvergence.exchange_solution
- FormalChem.Dynamics.GenericConvergence.exchange_irreducible
- FormalChem.Dynamics.GenericConvergence.exchange_strongly_monotone
- FormalChem.Dynamics.GenericConvergence.exchange_converges
```

### `SA-M5-W30-PorousElectrodeImpedance-v3`

```yaml
record_id: SA-M5-W30-PorousElectrodeImpedance-v3
audit_kind: catalog_entry
entry_id: M5-W30-PorousElectrodeImpedance
module: FormalChem/Electrochemistry/PorousElectrodeImpedance.lean
watched_files:
- Chemlib/ComputationalChemistry/ImplicitSolvationContinuum.lean
- Chemlib/Electrochemistry/DebyeHuckelActivity.lean
- Chemlib/Electrochemistry/GouyChapman.lean
- FormalChem/Electrochemistry/PorousElectrodeImpedance.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 4ce8dafb9fad8911cfc3489771ccb0750e7d786c
scope: v0.14.0 namespace migration and full-module dual-blind semantic audit
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_with_caveats
  kimi_k3_1_pro: verified_with_caveats
verdict: verified_with_caveats
caveats:
- The transmission-line model assumes one uniform cylindrical pore with axial ohmic conduction, constant electrolyte resistivity,
  prescribed mouth voltage, and a blocking bottom with no Faradaic kinetics or concentration gradients.
- The wall response is a purely capacitive double layer linearized at fixed DC bias under the exp(+iωt) phasor convention;
  pore-size distributions, tortuous geometries, radial non-uniformity, and large-signal nonlinearity are excluded.
- When wall capacitance is specialized to Gouy–Chapman, only the diffuse-layer differential capacitance of a symmetric binary
  electrolyte is included, omitting the Stern layer and finite ion-size effects.
provenance:
  independent_of_author: true
  review_commit: 4ce8dafb9fad8911cfc3489771ccb0750e7d786c
audited_declarations_count: 29
audited_declarations:
- FormalChem.Electrochemistry.PorousElectrodeImpedance.line_product
- FormalChem.Electrochemistry.PorousElectrodeImpedance.gamma_sq
- FormalChem.Electrochemistry.PorousElectrodeImpedance.gamma_closed_form
- FormalChem.Electrochemistry.PorousElectrodeImpedance.characteristic_closed_form
- FormalChem.Electrochemistry.PorousElectrodeImpedance.impedance_closed_form
- FormalChem.Electrochemistry.PorousElectrodeImpedance.totalCapacitance_at_bias
- FormalChem.Electrochemistry.PorousElectrodeImpedance.totalCapacitance_zero_bias
- FormalChem.Electrochemistry.PorousElectrodeImpedance.transmission_line
- FormalChem.Electrochemistry.PorousElectrodeImpedance.ode_of_transmission_line
- FormalChem.Electrochemistry.PorousElectrodeImpedance.potential_solves
- FormalChem.Electrochemistry.PorousElectrodeImpedance.potential_unique
- FormalChem.Electrochemistry.PorousElectrodeImpedance.bottom_current
- FormalChem.Electrochemistry.PorousElectrodeImpedance.mouth_impedance
- FormalChem.Electrochemistry.PorousElectrodeImpedance.low_frequency_regular
- FormalChem.Electrochemistry.PorousElectrodeImpedance.low_frequency_real
- FormalChem.Electrochemistry.PorousElectrodeImpedance.low_frequency_capacitance
- FormalChem.Electrochemistry.PorousElectrodeImpedance.low_frequency_gouyChapman
- FormalChem.Electrochemistry.PorousElectrodeImpedance.high_frequency_coth
- FormalChem.Electrochemistry.PorousElectrodeImpedance.high_frequency_normalized
- FormalChem.Electrochemistry.PorousElectrodeImpedance.high_frequency_components
- FormalChem.Electrochemistry.PorousElectrodeImpedance.sqrt_imaginary_unit
- FormalChem.Electrochemistry.PorousElectrodeImpedance.high_frequency_phase
- FormalChem.Electrochemistry.PorousElectrodeImpedance.penetration_inverse_sqrt
- FormalChem.Electrochemistry.PorousElectrodeImpedance.penetration_closed_form
- FormalChem.Electrochemistry.PorousElectrodeImpedance.penetration_strictAnti
- FormalChem.Electrochemistry.PorousElectrodeImpedance.penetration_tendsto_zero
- FormalChem.Electrochemistry.PorousElectrodeImpedance.high_frequency_voltage
- FormalChem.Electrochemistry.PorousElectrodeImpedance.high_frequency_at_bottom
- FormalChem.Electrochemistry.PorousElectrodeImpedance.voltage_exponential_depth
```

### `SA-M5-W30-FokkerPlanck-v4`

```yaml
record_id: SA-M5-W30-FokkerPlanck-v4
audit_kind: catalog_entry
entry_id: M5-W30-FokkerPlanck
module: FormalChem/StatisticalMechanics/FokkerPlanck.lean
watched_files:
- Chemlib/Foundations/Premises.lean
- Chemlib/StatisticalMechanics/BrownianLangevin.lean
- Chemlib/StatisticalMechanics/RandomWalkDiffusion.lean
- FormalChem/StatisticalMechanics/FokkerPlanck.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 6197494bc4f8f7d0c61b9090180d719767f46f8c
scope: v0.13.0 namespace migration / transitive dependency refresh after chemlib v0.13.0 promotion
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_faithful
  kimi_k3_1_pro: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  independent_of_author: true
  review_commit: 6197494bc4f8f7d0c61b9090180d719767f46f8c
audited_declarations_count: 29
audited_declarations:
- FormalChem.StatisticalMechanics.FokkerPlanck.current_derivative
- FormalChem.StatisticalMechanics.FokkerPlanck.forward_eq_neg_deriv_current
- FormalChem.StatisticalMechanics.FokkerPlanck.forward_backward_adjoint
- FormalChem.StatisticalMechanics.FokkerPlanck.probability_conservation
- FormalChem.StatisticalMechanics.FokkerPlanck.kramers_moyal_truncation
- FormalChem.StatisticalMechanics.FokkerPlanck.kramers_moyal_of_fourth_moment
- FormalChem.StatisticalMechanics.FokkerPlanck.chapman_kolmogorov_forward
- FormalChem.StatisticalMechanics.FokkerPlanck.gibbs_zero_current
- FormalChem.StatisticalMechanics.FokkerPlanck.zero_current_stationary
- FormalChem.StatisticalMechanics.FokkerPlanck.zero_current_iff_gibbs
- FormalChem.StatisticalMechanics.FokkerPlanck.normalized_gibbs_unique
- FormalChem.StatisticalMechanics.FokkerPlanck.normalized_gibbs_stationary
- FormalChem.StatisticalMechanics.FokkerPlanck.ou_stationary
- FormalChem.StatisticalMechanics.FokkerPlanck.ou_gaussian_moments
- FormalChem.StatisticalMechanics.FokkerPlanck.ou_stationary_unique
- FormalChem.StatisticalMechanics.FokkerPlanck.langevin_stationary_variance
- FormalChem.StatisticalMechanics.FokkerPlanck.ou_variance_pos
- FormalChem.StatisticalMechanics.FokkerPlanck.ou_transition_equation
- FormalChem.StatisticalMechanics.FokkerPlanck.ou_transition_mass
- FormalChem.StatisticalMechanics.FokkerPlanck.ou_transition_initial
- FormalChem.StatisticalMechanics.FokkerPlanck.stationaryWeight_derivative
- FormalChem.StatisticalMechanics.FokkerPlanck.stationaryWeight_zero_current
- FormalChem.StatisticalMechanics.FokkerPlanck.mfpt_derivative
- FormalChem.StatisticalMechanics.FokkerPlanck.mfpt_absorbing
- FormalChem.StatisticalMechanics.FokkerPlanck.mfpt_reflecting
- FormalChem.StatisticalMechanics.FokkerPlanck.mfpt_pos
- FormalChem.StatisticalMechanics.FokkerPlanck.mfpt_backward_equation
- FormalChem.StatisticalMechanics.FokkerPlanck.mfpt_unique
- FormalChem.StatisticalMechanics.FokkerPlanck.mfpt_integral_formula
```

### `SA-M5-W31-GaussianPlume-v2`

```yaml
record_id: SA-M5-W31-GaussianPlume-v2
audit_kind: catalog_entry
entry_id: M5-W31-GaussianPlume
module: FormalChem/EnvironmentalAndGeochemistry/GaussianPlume.lean
watched_files:
- Chemlib/ChemicalEngineering/FickDiffusion.lean
- Chemlib/ChemicalEngineering/Transport.lean
- Chemlib/Foundations/Premises.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/Thermodynamics/ChemicalEquilibrium.lean
- Chemlib/Thermodynamics/ChemicalPotential.lean
- Chemlib/Thermodynamics/GibbsHelmholtz.lean
- Chemlib/Thermodynamics/MaxwellRelations.lean
- FormalChem/EnvironmentalAndGeochemistry/GaussianPlume.lean
- FormalChem/EnvironmentalAndGeochemistry/TransientDiffusion.lean
- lake-manifest.json
- lean-toolchain
audited_commit: e883850d8250613acd4739dcafac80f76fbf6a98
scope: Wave A boilerplate ModelAssumptions retirement full-module dual-blind re-audit (14 declarations)
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_faithful
  deepseek_v4_1_flash: verified_with_caveats
verdict: verified_with_caveats
caveats:
- Assumes steady uniform positive wind, constant crosswind and vertical eddy diffusivities with negligible downwind diffusion,
  a flat perfectly reflecting ground, and a point source without deposition or chemistry; constant diffusivities yield spread
  proportional to sqrt(x).
provenance:
  independent_of_author: true
  review_commit: e883850d8250613acd4739dcafac80f76fbf6a98
audited_declarations_count: 14
audited_declarations:
- FormalChem.EnvironmentalAndGeochemistry.GaussianPlume.spread_sqrt_distance
- FormalChem.EnvironmentalAndGeochemistry.GaussianPlume.freePlume_pde
- FormalChem.EnvironmentalAndGeochemistry.GaussianPlume.reflectedPlume_pde
- FormalChem.EnvironmentalAndGeochemistry.GaussianPlume.ground_zero_flux
- FormalChem.EnvironmentalAndGeochemistry.GaussianPlume.kernel_eq_gaussian
- FormalChem.EnvironmentalAndGeochemistry.GaussianPlume.centreline_ground
- FormalChem.EnvironmentalAndGeochemistry.GaussianPlume.centreline_ground_source
- FormalChem.EnvironmentalAndGeochemistry.GaussianPlume.centreline_pos
- FormalChem.EnvironmentalAndGeochemistry.GaussianPlume.crosswind_integral
- FormalChem.EnvironmentalAndGeochemistry.GaussianPlume.plane_flux
- FormalChem.EnvironmentalAndGeochemistry.GaussianPlume.spreads_proportional
- FormalChem.EnvironmentalAndGeochemistry.GaussianPlume.peak_spread_iff
- FormalChem.EnvironmentalAndGeochemistry.GaussianPlume.unique_downwind_maximum
- FormalChem.EnvironmentalAndGeochemistry.GaussianPlume.unit_parameter_witness
```

### `SA-M5-W31-FermiGoldenRule-v2`

```yaml
record_id: SA-M5-W31-FermiGoldenRule-v2
audit_kind: catalog_entry
entry_id: M5-W31-FermiGoldenRule
module: FormalChem/SpectroscopyAndPhotochemistry/FermiGoldenRule.lean
watched_files:
- Chemlib/Foundations/Premises.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/SpectroscopyAndPhotochemistry/EinsteinCoefficients.lean
- Chemlib/StatisticalMechanics/BoltzmannGibbs.lean
- Chemlib/StatisticalMechanics/HarmonicOscillatorEnsemble.lean
- FormalChem/SpectroscopyAndPhotochemistry/FermiGoldenRule.lean
- FormalChem/SpectroscopyAndPhotochemistry/TwoLevelRabi.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 58ddca3855e2df463bd864c4e728633019508e4e
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  gemini_4_neon: verified_faithful
  gpt_6_2_astra: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 15
audited_declarations:
- FormalChem.SpectroscopyAndPhotochemistry.FermiGoldenRule.rabi_population_sinc
- FormalChem.SpectroscopyAndPhotochemistry.FermiGoldenRule.rabi_weak_coupling_limit
- FormalChem.SpectroscopyAndPhotochemistry.FermiGoldenRule.first_order_short_time_limit
- FormalChem.SpectroscopyAndPhotochemistry.FermiGoldenRule.rabi_survival_loss_isBigO
- FormalChem.SpectroscopyAndPhotochemistry.FermiGoldenRule.integrable_sinc_sq
- FormalChem.SpectroscopyAndPhotochemistry.FermiGoldenRule.integral_sinc_sq
- FormalChem.SpectroscopyAndPhotochemistry.FermiGoldenRule.continuum_eq_integral
- FormalChem.SpectroscopyAndPhotochemistry.FermiGoldenRule.continuum_rate_limit
- FormalChem.SpectroscopyAndPhotochemistry.FermiGoldenRule.golden_rate_limit
- FormalChem.SpectroscopyAndPhotochemistry.FermiGoldenRule.golden_rate_scaling
- FormalChem.SpectroscopyAndPhotochemistry.FermiGoldenRule.continuum_short_time_limit
- FormalChem.SpectroscopyAndPhotochemistry.FermiGoldenRule.exponential_depletion_solution
- FormalChem.SpectroscopyAndPhotochemistry.FermiGoldenRule.exponential_survival_on
- FormalChem.SpectroscopyAndPhotochemistry.FermiGoldenRule.exponential_loss_linear
- FormalChem.SpectroscopyAndPhotochemistry.FermiGoldenRule.lorentzian_witness
```

### `SA-M5-W31-ZeemanEffect-v2`

```yaml
record_id: SA-M5-W31-ZeemanEffect-v2
audit_kind: catalog_entry
entry_id: M5-W31-ZeemanEffect
module: FormalChem/SpectroscopyAndPhotochemistry/ZeemanEffect.lean
watched_files:
- Chemlib/SpectroscopyAndPhotochemistry/KoopmansIonization.lean
- Chemlib/SpectroscopyAndPhotochemistry/TermSymbols.lean
- FormalChem/SpectroscopyAndPhotochemistry/ZeemanEffect.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 03d4faae880f00be659f5ba517e4b69e5282e560
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_with_caveats
  gemini_4_neon: verified_with_caveats
verdict: verified_with_caveats
caveats:
- Weak-field LS coupling assuming a joint J, L and S Casimir eigenstate; the Lande projection follows from abstract angular-momentum
  commutation relations without constructing the Hilbert space.
- Angular momenta are in units of hbar, nuclear Zeeman terms are omitted, and line sets encode magnetic selection rules without
  intensities.
provenance:
  independent_of_author: true
  review_commit: 03d4faae880f00be659f5ba517e4b69e5282e560
audited_declarations_count: 26
audited_declarations:
- FormalChem.SpectroscopyAndPhotochemistry.ZeemanEffect.projection_eigenstate
- FormalChem.SpectroscopyAndPhotochemistry.ZeemanEffect.moment_projection
- FormalChem.SpectroscopyAndPhotochemistry.ZeemanEffect.lande_formula
- FormalChem.SpectroscopyAndPhotochemistry.ZeemanEffect.singlet_twoJ
- FormalChem.SpectroscopyAndPhotochemistry.ZeemanEffect.lande_pure_orbital
- FormalChem.SpectroscopyAndPhotochemistry.ZeemanEffect.lande_pure_spin
- FormalChem.SpectroscopyAndPhotochemistry.ZeemanEffect.lande_equal_orbital_spin
- FormalChem.SpectroscopyAndPhotochemistry.ZeemanEffect.sodium_term_factors
- FormalChem.SpectroscopyAndPhotochemistry.ZeemanEffect.singlet_p_d_factors
- FormalChem.SpectroscopyAndPhotochemistry.ZeemanEffect.mem_magneticTwoM
- FormalChem.SpectroscopyAndPhotochemistry.ZeemanEffect.magneticSublevel_count
- FormalChem.SpectroscopyAndPhotochemistry.ZeemanEffect.adjacent_spacing
- FormalChem.SpectroscopyAndPhotochemistry.ZeemanEffect.field_scaling
- FormalChem.SpectroscopyAndPhotochemistry.ZeemanEffect.distinct_energy_count
- FormalChem.SpectroscopyAndPhotochemistry.ZeemanEffect.endpoint_span
- FormalChem.SpectroscopyAndPhotochemistry.ZeemanEffect.zero_center_shift
- FormalChem.SpectroscopyAndPhotochemistry.ZeemanEffect.weak_field_splitting
- FormalChem.SpectroscopyAndPhotochemistry.ZeemanEffect.transition_frequency
- FormalChem.SpectroscopyAndPhotochemistry.ZeemanEffect.frequency_count
- FormalChem.SpectroscopyAndPhotochemistry.ZeemanEffect.equal_factor_shifts
- FormalChem.SpectroscopyAndPhotochemistry.ZeemanEffect.normal_triplet
- FormalChem.SpectroscopyAndPhotochemistry.ZeemanEffect.singlet_triplet
- FormalChem.SpectroscopyAndPhotochemistry.ZeemanEffect.sodium_D1_shifts
- FormalChem.SpectroscopyAndPhotochemistry.ZeemanEffect.sodium_D2_shifts
- FormalChem.SpectroscopyAndPhotochemistry.ZeemanEffect.sodium_D1_frequencies
- FormalChem.SpectroscopyAndPhotochemistry.ZeemanEffect.sodium_D2_frequencies
```

### `SA-M5-W31-ResonanceEnergyTransfer-v1`

```yaml
record_id: SA-M5-W31-ResonanceEnergyTransfer-v1
audit_kind: catalog_entry
entry_id: M5-W31-ResonanceEnergyTransfer
module: FormalChem/SpectroscopyAndPhotochemistry/ResonanceEnergyTransfer.lean
watched_files:
- Chemlib/Foundations/Premises.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/SpectroscopyAndPhotochemistry/EinsteinCoefficients.lean
- Chemlib/SpectroscopyAndPhotochemistry/FluorescenceAnisotropy.lean
- Chemlib/StatisticalMechanics/BoltzmannGibbs.lean
- Chemlib/StatisticalMechanics/HarmonicOscillatorEnsemble.lean
- FormalChem/SpectroscopyAndPhotochemistry/ResonanceEnergyTransfer.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 086c7b7d619e1ad06ccfa0586fdeb0467392b0fa
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  gemini_4_neon: verified_faithful
  gpt_6_2_astra: verified_faithful
verdict: verified_faithful
audited_declarations_count: 38
audited_declarations:
- FormalChem.SpectroscopyAndPhotochemistry.ResonanceEnergyTransfer.kappa_sq_bounds
- FormalChem.SpectroscopyAndPhotochemistry.ResonanceEnergyTransfer.direction_unit
- FormalChem.SpectroscopyAndPhotochemistry.ResonanceEnergyTransfer.kappa_spherical
- FormalChem.SpectroscopyAndPhotochemistry.ResonanceEnergyTransfer.kappa_sq_orthogonal
- FormalChem.SpectroscopyAndPhotochemistry.ResonanceEnergyTransfer.kappa_sq_collinear
- FormalChem.SpectroscopyAndPhotochemistry.ResonanceEnergyTransfer.acceptor_mean
- FormalChem.SpectroscopyAndPhotochemistry.ResonanceEnergyTransfer.acceptor_mean_anisotropy
- FormalChem.SpectroscopyAndPhotochemistry.ResonanceEnergyTransfer.isotropic_kappa_sq_mean
- FormalChem.SpectroscopyAndPhotochemistry.ResonanceEnergyTransfer.goldenRate_coupling
- FormalChem.SpectroscopyAndPhotochemistry.ResonanceEnergyTransfer.goldenRate_eq_transferRate
- FormalChem.SpectroscopyAndPhotochemistry.ResonanceEnergyTransfer.transferRate_scale
- FormalChem.SpectroscopyAndPhotochemistry.ResonanceEnergyTransfer.transferRate_strictAntiOn
- FormalChem.SpectroscopyAndPhotochemistry.ResonanceEnergyTransfer.donorYield_eq
- FormalChem.SpectroscopyAndPhotochemistry.ResonanceEnergyTransfer.overlap_nonneg
- FormalChem.SpectroscopyAndPhotochemistry.ResonanceEnergyTransfer.overlap_pos_iff
- FormalChem.SpectroscopyAndPhotochemistry.ResonanceEnergyTransfer.overlap_zero_of_disjoint
- FormalChem.SpectroscopyAndPhotochemistry.ResonanceEnergyTransfer.radiusSixth_pos
- FormalChem.SpectroscopyAndPhotochemistry.ResonanceEnergyTransfer.radiusSixth_orientation_strictMono
- FormalChem.SpectroscopyAndPhotochemistry.ResonanceEnergyTransfer.radiusSixth_yield_strictMono
- FormalChem.SpectroscopyAndPhotochemistry.ResonanceEnergyTransfer.radiusSixth_overlap_strictMono
- FormalChem.SpectroscopyAndPhotochemistry.ResonanceEnergyTransfer.radiusSixth_index_strictAntiOn
- FormalChem.SpectroscopyAndPhotochemistry.ResonanceEnergyTransfer.foersterRadius_sixth
- FormalChem.SpectroscopyAndPhotochemistry.ResonanceEnergyTransfer.spectralRate_factor
- FormalChem.SpectroscopyAndPhotochemistry.ResonanceEnergyTransfer.spectroscopic_transferRate
- FormalChem.SpectroscopyAndPhotochemistry.ResonanceEnergyTransfer.integrated_transfer_probability
- FormalChem.SpectroscopyAndPhotochemistry.ResonanceEnergyTransfer.efficiency_from_rates
- FormalChem.SpectroscopyAndPhotochemistry.ResonanceEnergyTransfer.efficiency_from_lifetime
- FormalChem.SpectroscopyAndPhotochemistry.ResonanceEnergyTransfer.efficiency_bounds
- FormalChem.SpectroscopyAndPhotochemistry.ResonanceEnergyTransfer.efficiency_half
- FormalChem.SpectroscopyAndPhotochemistry.ResonanceEnergyTransfer.efficiency_strictAntiOn
- FormalChem.SpectroscopyAndPhotochemistry.ResonanceEnergyTransfer.efficiency_zero_limit
- FormalChem.SpectroscopyAndPhotochemistry.ResonanceEnergyTransfer.efficiency_infinity_limit
- FormalChem.SpectroscopyAndPhotochemistry.ResonanceEnergyTransfer.efficiency_hasDerivAt
- FormalChem.SpectroscopyAndPhotochemistry.ResonanceEnergyTransfer.efficiency_second_deriv
- FormalChem.SpectroscopyAndPhotochemistry.ResonanceEnergyTransfer.efficiency_inflection
- FormalChem.SpectroscopyAndPhotochemistry.ResonanceEnergyTransfer.efficiency_distance_sensitivity_max
- FormalChem.SpectroscopyAndPhotochemistry.ResonanceEnergyTransfer.efficiency_log_deriv
- FormalChem.SpectroscopyAndPhotochemistry.ResonanceEnergyTransfer.efficiency_log_sensitivity_max
```

### `SA-M5-W31-ExcitonCoupling-v2`

```yaml
record_id: SA-M5-W31-ExcitonCoupling-v2
audit_kind: catalog_entry
entry_id: M5-W31-ExcitonCoupling
module: FormalChem/SpectroscopyAndPhotochemistry/ExcitonCoupling.lean
watched_files:
- Chemlib/SpectroscopyAndPhotochemistry/VibrationalNormalModes.lean
- FormalChem/SpectroscopyAndPhotochemistry/ExcitonCoupling.lean
- FormalChem/SpectroscopyAndPhotochemistry/FranckCondon.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 895d2657a9fece609ddbc9538e61ad7b2027a695
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  gemini_4_neon: verified_faithful
  gpt_6_2_astra: verified_faithful
verdict: verified_faithful
audited_declarations_count: 21
audited_declarations:
- FormalChem.SpectroscopyAndPhotochemistry.ExcitonCoupling.homodimer_eigenstates
- FormalChem.SpectroscopyAndPhotochemistry.ExcitonCoupling.exciton_orthonormal
- FormalChem.SpectroscopyAndPhotochemistry.ExcitonCoupling.davydov_splitting
- FormalChem.SpectroscopyAndPhotochemistry.ExcitonCoupling.heterodimer_spectrum
- FormalChem.SpectroscopyAndPhotochemistry.ExcitonCoupling.heterodimer_splitting
- FormalChem.SpectroscopyAndPhotochemistry.ExcitonCoupling.transition_dipoles
- FormalChem.SpectroscopyAndPhotochemistry.ExcitonCoupling.dipole_strengths
- FormalChem.SpectroscopyAndPhotochemistry.ExcitonCoupling.dipole_strength_sum
- FormalChem.SpectroscopyAndPhotochemistry.ExcitonCoupling.parallel_selection
- FormalChem.SpectroscopyAndPhotochemistry.ExcitonCoupling.slip_coupling
- FormalChem.SpectroscopyAndPhotochemistry.ExcitonCoupling.magic_angle_cos_sq
- FormalChem.SpectroscopyAndPhotochemistry.ExcitonCoupling.magic_angle_degrees
- FormalChem.SpectroscopyAndPhotochemistry.ExcitonCoupling.zero_coupling_iff
- FormalChem.SpectroscopyAndPhotochemistry.ExcitonCoupling.slip_selection
- FormalChem.SpectroscopyAndPhotochemistry.ExcitonCoupling.h_aggregate
- FormalChem.SpectroscopyAndPhotochemistry.ExcitonCoupling.j_aggregate
- FormalChem.SpectroscopyAndPhotochemistry.ExcitonCoupling.oblique_selection
- FormalChem.SpectroscopyAndPhotochemistry.ExcitonCoupling.oblique_selection_sine
- FormalChem.SpectroscopyAndPhotochemistry.ExcitonCoupling.oblique_intensity_ratio
- FormalChem.SpectroscopyAndPhotochemistry.ExcitonCoupling.condon_transition_strength
- FormalChem.SpectroscopyAndPhotochemistry.ExcitonCoupling.vibronic_strength_sum
```

### `SA-M5-W31-RamanDepolarization-v2`

```yaml
record_id: SA-M5-W31-RamanDepolarization-v2
audit_kind: catalog_entry
entry_id: M5-W31-RamanDepolarization
module: FormalChem/SpectroscopyAndPhotochemistry/RamanDepolarization.lean
watched_files:
- Chemlib/Foundations/Premises.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/SpectroscopyAndPhotochemistry/EinsteinCoefficients.lean
- Chemlib/SpectroscopyAndPhotochemistry/FluorescenceAnisotropy.lean
- Chemlib/SpectroscopyAndPhotochemistry/VibrationalNormalModes.lean
- Chemlib/StatisticalMechanics/BoltzmannGibbs.lean
- Chemlib/StatisticalMechanics/HarmonicOscillatorEnsemble.lean
- FormalChem/SpectroscopyAndPhotochemistry/RamanDepolarization.lean
- FormalChem/SpectroscopyAndPhotochemistry/RamanScattering.lean
- lake-manifest.json
- lean-toolchain
audited_commit: d619f4c214b7f965dafdaea574a49d9c2761f45c
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_3_astra: verified_faithful
verdict: verified_faithful
audited_declarations_count: 35
audited_declarations:
- FormalChem.SpectroscopyAndPhotochemistry.RamanDepolarization.placzek_tensor
- FormalChem.SpectroscopyAndPhotochemistry.RamanDepolarization.component_active_iff
- FormalChem.SpectroscopyAndPhotochemistry.RamanDepolarization.mean_rotate
- FormalChem.SpectroscopyAndPhotochemistry.RamanDepolarization.anisotropy_nonneg
- FormalChem.SpectroscopyAndPhotochemistry.RamanDepolarization.anisotropy_centered_trace
- FormalChem.SpectroscopyAndPhotochemistry.RamanDepolarization.anisotropy_rotate
- FormalChem.SpectroscopyAndPhotochemistry.RamanDepolarization.anisotropy_zero_iff_isotropic
- FormalChem.SpectroscopyAndPhotochemistry.RamanDepolarization.skewAnisotropy_nonneg
- FormalChem.SpectroscopyAndPhotochemistry.RamanDepolarization.reflection_average
- FormalChem.SpectroscopyAndPhotochemistry.RamanDepolarization.isotropic_fourth_moments
- FormalChem.SpectroscopyAndPhotochemistry.RamanDepolarization.parallel_invariants
- FormalChem.SpectroscopyAndPhotochemistry.RamanDepolarization.perpendicular_invariants
- FormalChem.SpectroscopyAndPhotochemistry.RamanDepolarization.asymmetric_ratio
- FormalChem.SpectroscopyAndPhotochemistry.RamanDepolarization.linear_ratio_formula
- FormalChem.SpectroscopyAndPhotochemistry.RamanDepolarization.natural_ratio_formula
- FormalChem.SpectroscopyAndPhotochemistry.RamanDepolarization.active_iff_nonzero
- FormalChem.SpectroscopyAndPhotochemistry.RamanDepolarization.active_iff_component_transition
- FormalChem.SpectroscopyAndPhotochemistry.RamanDepolarization.linear_bounds
- FormalChem.SpectroscopyAndPhotochemistry.RamanDepolarization.linear_zero_iff
- FormalChem.SpectroscopyAndPhotochemistry.RamanDepolarization.linear_depolarized_iff
- FormalChem.SpectroscopyAndPhotochemistry.RamanDepolarization.linear_polarized_iff
- FormalChem.SpectroscopyAndPhotochemistry.RamanDepolarization.natural_bounds
- FormalChem.SpectroscopyAndPhotochemistry.RamanDepolarization.natural_linear_conversion
- FormalChem.SpectroscopyAndPhotochemistry.RamanDepolarization.asymmetric_classification
- FormalChem.SpectroscopyAndPhotochemistry.RamanDepolarization.inverse_requires_skew
- FormalChem.SpectroscopyAndPhotochemistry.RamanDepolarization.traceless_skew_inverse
- FormalChem.SpectroscopyAndPhotochemistry.RamanDepolarization.zero_orbit_sum_mean
- FormalChem.SpectroscopyAndPhotochemistry.RamanDepolarization.character_depolarized
- FormalChem.SpectroscopyAndPhotochemistry.RamanDepolarization.polarized_character_trivial
- FormalChem.SpectroscopyAndPhotochemistry.RamanDepolarization.polarized_totallySymmetric
- FormalChem.SpectroscopyAndPhotochemistry.RamanDepolarization.polarized_band_count
- FormalChem.SpectroscopyAndPhotochemistry.RamanDepolarization.ccl4_breathing
- FormalChem.SpectroscopyAndPhotochemistry.RamanDepolarization.ccl4_traceless_components
- FormalChem.SpectroscopyAndPhotochemistry.RamanDepolarization.diagonal_fixed
- FormalChem.SpectroscopyAndPhotochemistry.RamanDepolarization.water_a1_witnesses
```

### `SA-M5-W31-BoseEinsteinCondensation-v3`

```yaml
record_id: SA-M5-W31-BoseEinsteinCondensation-v3
audit_kind: catalog_entry
entry_id: M5-W31-BoseEinsteinCondensation
module: FormalChem/StatisticalMechanics/BoseEinsteinCondensation.lean
watched_files:
- Chemlib/Meta/SimpSets.lean
- Chemlib/StatisticalMechanics/BoltzmannGibbs.lean
- Chemlib/StatisticalMechanics/HarmonicOscillatorEnsemble.lean
- Chemlib/StatisticalMechanics/MicrocanonicalEnsemble.lean
- FormalChem/StatisticalMechanics/BoseEinsteinCondensation.lean
- FormalChem/StatisticalMechanics/PlanckRadiation.lean
- lake-manifest.json
- lean-toolchain
audited_commit: de75f6e50398d0b103a240736233c4b238979d8b
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_with_caveats
  deepseek_v4_1_flash: verified_with_caveats
verdict: verified_with_caveats
caveats:
- Uses the thermodynamic-limit continuum density of states for a homogeneous 3D noninteracting spinless Bose gas; wavelength
  totalizes Real.sqrt(scale/T) to 0 for T <= 0, and condensateFraction becomes negative for T > Tc.
- Condensation results (condensed_pinning, equilibrium_condensate_fraction) take the finite-volume fugacity sequence and its
  ground-state density limit as hypotheses rather than deriving them.
provenance:
  independent_of_author: true
  generating_model_family: gpt
  review_commit: de75f6e50398d0b103a240736233c4b238979d8b
audited_declarations_count: 34
audited_declarations:
- FormalChem.StatisticalMechanics.BoseEinsteinCondensation.bose_hasSum
- FormalChem.StatisticalMechanics.BoseEinsteinCondensation.bose_continuous
- FormalChem.StatisticalMechanics.BoseEinsteinCondensation.bose_strictMono
- FormalChem.StatisticalMechanics.BoseEinsteinCondensation.bose_zero
- FormalChem.StatisticalMechanics.BoseEinsteinCondensation.saturation_zeta
- FormalChem.StatisticalMechanics.BoseEinsteinCondensation.bose_le_saturation
- FormalChem.StatisticalMechanics.BoseEinsteinCondensation.kernel_integrable
- FormalChem.StatisticalMechanics.BoseEinsteinCondensation.bose_integral
- FormalChem.StatisticalMechanics.BoseEinsteinCondensation.zeta_bounds
- FormalChem.StatisticalMechanics.BoseEinsteinCondensation.Gas.wavelength_formula
- FormalChem.StatisticalMechanics.BoseEinsteinCondensation.Gas.excited_series
- FormalChem.StatisticalMechanics.BoseEinsteinCondensation.Gas.saturated_density
- FormalChem.StatisticalMechanics.BoseEinsteinCondensation.Gas.saturated_density_scaling
- FormalChem.StatisticalMechanics.BoseEinsteinCondensation.Gas.critical_pos
- FormalChem.StatisticalMechanics.BoseEinsteinCondensation.Gas.critical_formula
- FormalChem.StatisticalMechanics.BoseEinsteinCondensation.Gas.critical_characterization
- FormalChem.StatisticalMechanics.BoseEinsteinCondensation.Gas.critical_existsUnique
- FormalChem.StatisticalMechanics.BoseEinsteinCondensation.Gas.normal_existsUnique
- FormalChem.StatisticalMechanics.BoseEinsteinCondensation.Gas.normal_chemicalPotential
- FormalChem.StatisticalMechanics.BoseEinsteinCondensation.Gas.fugacity_at_critical
- FormalChem.StatisticalMechanics.BoseEinsteinCondensation.Gas.chemicalPotential_at_critical
- FormalChem.StatisticalMechanics.BoseEinsteinCondensation.Gas.load_high
- FormalChem.StatisticalMechanics.BoseEinsteinCondensation.Gas.fugacity_high
- FormalChem.StatisticalMechanics.BoseEinsteinCondensation.Gas.boltzmann_limit
- FormalChem.StatisticalMechanics.BoseEinsteinCondensation.Gas.condensed_capacity
- FormalChem.StatisticalMechanics.BoseEinsteinCondensation.Gas.ground_occupation
- FormalChem.StatisticalMechanics.BoseEinsteinCondensation.Gas.condensed_pinning
- FormalChem.StatisticalMechanics.BoseEinsteinCondensation.Gas.condensate_fraction
- FormalChem.StatisticalMechanics.BoseEinsteinCondensation.Gas.equilibrium_condensate_fraction
- FormalChem.StatisticalMechanics.BoseEinsteinCondensation.Gas.condensate_positive
- FormalChem.StatisticalMechanics.BoseEinsteinCondensation.Gas.condensed_state_exists
- FormalChem.StatisticalMechanics.BoseEinsteinCondensation.Gas.condensate_decreasing
- FormalChem.StatisticalMechanics.BoseEinsteinCondensation.Gas.condensate_at_zero
- FormalChem.StatisticalMechanics.BoseEinsteinCondensation.Gas.condensate_at_critical
```

### `SA-M5-W31-HardSphereFluid-v2`

```yaml
record_id: SA-M5-W31-HardSphereFluid-v2
audit_kind: catalog_entry
entry_id: M5-W31-HardSphereFluid
module: FormalChem/StatisticalMechanics/HardSphereFluid.lean
watched_files:
- Chemlib/Foundations/Premises.lean
- Chemlib/StatisticalMechanics/MicrocanonicalEnsemble.lean
- FormalChem/StatisticalMechanics/HardSphereFluid.lean
- FormalChem/StatisticalMechanics/StructureFactor.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 895d2657a9fece609ddbc9538e61ad7b2027a695
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  gemini_4_neon: verified_faithful
  gpt_6_2_astra: verified_faithful
verdict: verified_faithful
audited_declarations_count: 22
audited_declarations:
- FormalChem.StatisticalMechanics.HardSphereFluid.wertheim_thiele_core_solution
- FormalChem.StatisticalMechanics.HardSphereFluid.core_contact
- FormalChem.StatisticalMechanics.HardSphereFluid.py_contact_limit
- FormalChem.StatisticalMechanics.HardSphereFluid.py_radial_integral
- FormalChem.StatisticalMechanics.HardSphereFluid.spatial_direct_integral
- FormalChem.StatisticalMechanics.HardSphereFluid.py_compressibility_equation
- FormalChem.StatisticalMechanics.HardSphereFluid.inverse_structure_factor
- FormalChem.StatisticalMechanics.HardSphereFluid.py_thermodynamic_compressibility
- FormalChem.StatisticalMechanics.HardSphereFluid.py_virial_eos
- FormalChem.StatisticalMechanics.HardSphereFluid.py_pressure_derivative
- FormalChem.StatisticalMechanics.HardSphereFluid.py_pressure_integral
- FormalChem.StatisticalMechanics.HardSphereFluid.py_compressibility_eos
- FormalChem.StatisticalMechanics.HardSphereFluid.cs_interpolation
- FormalChem.StatisticalMechanics.HardSphereFluid.cs_strict_bracket
- FormalChem.StatisticalMechanics.HardSphereFluid.cs_virial_series
- FormalChem.StatisticalMechanics.HardSphereFluid.cs_contact_relation
- FormalChem.StatisticalMechanics.HardSphereFluid.cs_contact_from_pressure
- FormalChem.StatisticalMechanics.HardSphereFluid.hard_sphere_virial_integrals
- FormalChem.StatisticalMechanics.HardSphereFluid.virial_coefficients
- FormalChem.StatisticalMechanics.HardSphereFluid.cs_excess_free_energy
- FormalChem.StatisticalMechanics.HardSphereFluid.cs_strict_mono
- FormalChem.StatisticalMechanics.HardSphereFluid.cs_mechanical_stability
```

### `SA-M5-W31-SabatierOptimum-v4`

```yaml
record_id: SA-M5-W31-SabatierOptimum-v4
audit_kind: catalog_entry
entry_id: M5-W31-SabatierOptimum
module: FormalChem/SurfaceAndCatalysis/SabatierOptimum.lean
watched_files:
- Chemlib/Dynamics/Flow.lean
- Chemlib/Dynamics/ScalarFlows.lean
- Chemlib/Foundations/Premises.lean
- Chemlib/Kinetics/ArrheniusLaw.lean
- Chemlib/Kinetics/MassAction.lean
- Chemlib/Kinetics/Network.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/StatisticalMechanics/BoltzmannGibbs.lean
- Chemlib/StatisticalMechanics/Equipartition.lean
- Chemlib/SurfaceAndCatalysis/ArrheniusLaw.lean
- Chemlib/SurfaceAndCatalysis/CatalyticCycle.lean
- Chemlib/SurfaceAndCatalysis/LangmuirIsotherm.lean
- Chemlib/Thermodynamics/LegendreStability.lean
- FormalChem/SurfaceAndCatalysis/AdsorptionVanHoff.lean
- FormalChem/SurfaceAndCatalysis/BellEvansPolanyi.lean
- FormalChem/SurfaceAndCatalysis/SabatierOptimum.lean
- lake-manifest.json
- lean-toolchain
audited_commit: de75f6e50398d0b103a240736233c4b238979d8b
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_faithful
  deepseek_v4_1_flash: verified_with_caveats
verdict: verified_with_caveats
caveats:
- Two-step irreversible cycle at unit site loading with affine BEP barriers extrapolated over the full real descriptor axis
  for tail limits, excluding coverage interactions and reverse flux; symmetric formulas assume equal slopes and prefactors.
provenance:
  independent_of_author: true
  generating_model_family: gpt
  review_commit: de75f6e50398d0b103a240736233c4b238979d8b
audited_declarations_count: 22
audited_declarations:
- FormalChem.SurfaceAndCatalysis.SabatierOptimum.tof_eq_series
- FormalChem.SurfaceAndCatalysis.SabatierOptimum.tof_eq_inv_wait
- FormalChem.SurfaceAndCatalysis.SabatierOptimum.balance_iff_optimum
- FormalChem.SurfaceAndCatalysis.SabatierOptimum.rate_ratio_iff_optimum
- FormalChem.SurfaceAndCatalysis.SabatierOptimum.inverse_tof_strictConvex
- FormalChem.SurfaceAndCatalysis.SabatierOptimum.stationary_iff_balance
- FormalChem.SurfaceAndCatalysis.SabatierOptimum.volcano_strictMono
- FormalChem.SurfaceAndCatalysis.SabatierOptimum.volcano_strictAnti
- FormalChem.SurfaceAndCatalysis.SabatierOptimum.strict_global_maximum
- FormalChem.SurfaceAndCatalysis.SabatierOptimum.global_maximum_iff
- FormalChem.SurfaceAndCatalysis.SabatierOptimum.tof_tendsto_zero
- FormalChem.SurfaceAndCatalysis.SabatierOptimum.tof_lt_min
- FormalChem.SurfaceAndCatalysis.SabatierOptimum.tof_geometric_bound
- FormalChem.SurfaceAndCatalysis.SabatierOptimum.optimal_tof
- FormalChem.SurfaceAndCatalysis.SabatierOptimum.symmetric_optimum
- FormalChem.SurfaceAndCatalysis.SabatierOptimum.symmetric_optimum_zero_reference
- FormalChem.SurfaceAndCatalysis.SabatierOptimum.symmetric_barrier_matching
- FormalChem.SurfaceAndCatalysis.SabatierOptimum.symmetric_peak
- FormalChem.SurfaceAndCatalysis.SabatierOptimum.optimal_enthalpy_at_temperature
- FormalChem.SurfaceAndCatalysis.SabatierOptimum.symmetric_temperature_shift
- FormalChem.SurfaceAndCatalysis.SabatierOptimum.optimal_enthalpy_temperature_deriv
- FormalChem.SurfaceAndCatalysis.SabatierOptimum.concrete_volcano
```

### `SA-M5-W31-OsmoticVirial-v2`

```yaml
record_id: SA-M5-W31-OsmoticVirial-v2
audit_kind: catalog_entry
entry_id: M5-W31-OsmoticVirial
module: FormalChem/Thermodynamics/OsmoticVirial.lean
watched_files:
- Chemlib/Foundations/Premises.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/Thermodynamics/ActivityCoefficients.lean
- Chemlib/Thermodynamics/ChemicalEquilibrium.lean
- Chemlib/Thermodynamics/ChemicalPotential.lean
- Chemlib/Thermodynamics/GibbsDuhem.lean
- Chemlib/Thermodynamics/GibbsHelmholtz.lean
- Chemlib/Thermodynamics/IdealSolutionMixing.lean
- Chemlib/Thermodynamics/MaxwellRelations.lean
- Chemlib/Thermodynamics/OpenThermodynamics.lean
- FormalChem/Thermodynamics/ColligativeProperties.lean
- FormalChem/Thermodynamics/OsmoticVirial.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 58ddca3855e2df463bd864c4e728633019508e4e
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  gemini_4_neon: verified_faithful
  gpt_6_2_astra: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 16
audited_declarations:
- FormalChem.Thermodynamics.OsmoticVirial.activity_local_inverse
- FormalChem.Thermodynamics.OsmoticVirial.activity_inversion
- FormalChem.Thermodynamics.OsmoticVirial.cluster_to_virial
- FormalChem.Thermodynamics.OsmoticVirial.reduced_expansion
- FormalChem.Thermodynamics.OsmoticVirial.pressure_zero
- FormalChem.Thermodynamics.OsmoticVirial.molar_pressure_slope
- FormalChem.Thermodynamics.OsmoticVirial.vanTHoff_limit
- FormalChem.Thermodynamics.OsmoticVirial.mcmillan_mayer
- FormalChem.Thermodynamics.OsmoticVirial.molar_reduced_expansion
- FormalChem.Thermodynamics.OsmoticVirial.mayer_slope
- FormalChem.Thermodynamics.OsmoticVirial.repulsive_sign
- FormalChem.Thermodynamics.OsmoticVirial.attractive_sign
- FormalChem.Thermodynamics.OsmoticVirial.pressure_deviation
- FormalChem.Thermodynamics.OsmoticVirial.hardSphere_coefficient
- FormalChem.Thermodynamics.OsmoticVirial.squareWell_coefficient
- FormalChem.Thermodynamics.OsmoticVirial.squareWell_theta
```

### `SA-M5-W31-OnsagerReciprocity-v3`

```yaml
record_id: SA-M5-W31-OnsagerReciprocity-v3
audit_kind: catalog_entry
entry_id: M5-W31-OnsagerReciprocity
module: FormalChem/Thermodynamics/OnsagerReciprocity.lean
watched_files:
- Chemlib/Thermodynamics/ClausiusInequality.lean
- Chemlib/Thermodynamics/EntropyProduction.lean
- FormalChem/Thermodynamics/OnsagerReciprocity.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 4ce8dafb9fad8911cfc3489771ccb0750e7d786c
scope: v0.14.0 namespace migration dual-blind semantic audit refresh
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_faithful
  kimi_k3_1_pro: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  independent_of_author: true
  review_commit: 4ce8dafb9fad8911cfc3489771ccb0750e7d786c
audited_declarations_count: 18
audited_declarations:
- FormalChem.Thermodynamics.OnsagerReciprocity.correlation_reversal
- FormalChem.Thermodynamics.OnsagerReciprocity.correlation_symmetric
- FormalChem.Thermodynamics.OnsagerReciprocity.entropy_differential
- FormalChem.Thermodynamics.OnsagerReciprocity.flux_drift
- FormalChem.Thermodynamics.OnsagerReciprocity.regression_of_force_law
- FormalChem.Thermodynamics.OnsagerReciprocity.reciprocal_relations
- FormalChem.Thermodynamics.OnsagerReciprocity.reciprocal_symmetric
- FormalChem.Thermodynamics.OnsagerReciprocity.production_upstream
- FormalChem.Thermodynamics.OnsagerReciprocity.production_symmetric_part
- FormalChem.Thermodynamics.OnsagerReciprocity.second_law_iff
- FormalChem.Thermodynamics.OnsagerReciprocity.cross_coupling_bounds
- FormalChem.Thermodynamics.OnsagerReciprocity.Coupled.covariance_explicit
- FormalChem.Thermodynamics.OnsagerReciprocity.Coupled.static_covariance
- FormalChem.Thermodynamics.OnsagerReciprocity.Coupled.covariance_matrix_exp
- FormalChem.Thermodynamics.OnsagerReciprocity.Coupled.covariance_evolution
- FormalChem.Thermodynamics.OnsagerReciprocity.Coupled.regression
- FormalChem.Thermodynamics.OnsagerReciprocity.Coupled.second_law
- FormalChem.Thermodynamics.OnsagerReciprocity.Coupled.coupled_reciprocity
```

### `SA-M5-W31-MaximumWork-v1`

```yaml
record_id: SA-M5-W31-MaximumWork-v1
audit_kind: catalog_entry
entry_id: M5-W31-MaximumWork
module: FormalChem/Thermodynamics/MaximumWork.lean
watched_files:
- FormalChem/Thermodynamics/CarnotTheorems.lean
- FormalChem/Thermodynamics/FirstLawCycle.lean
- FormalChem/Thermodynamics/MaximumWork.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 086c7b7d619e1ad06ccfa0586fdeb0467392b0fa
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  gemini_4_neon: verified_faithful
  gpt_6_2_astra: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 21
audited_declarations:
- FormalChem.Thermodynamics.MaximumWork.exergy_eq_differences
- FormalChem.Thermodynamics.MaximumWork.exergy_at_dead_state
- FormalChem.Thermodynamics.MaximumWork.exergy_nonneg_of_support
- FormalChem.Thermodynamics.MaximumWork.entropyGeneration_nonneg
- FormalChem.Thermodynamics.MaximumWork.gouy_stodola
- FormalChem.Thermodynamics.MaximumWork.lostWork_eq
- FormalChem.Thermodynamics.MaximumWork.lostWork_nonneg
- FormalChem.Thermodynamics.MaximumWork.maximum_useful_work
- FormalChem.Thermodynamics.MaximumWork.maximum_work_eq_iff
- FormalChem.Thermodynamics.MaximumWork.work_lt_maximum_iff
- FormalChem.Thermodynamics.MaximumWork.availability_nonincreasing
- FormalChem.Thermodynamics.MaximumWork.availability_strictly_decreases
- FormalChem.Thermodynamics.MaximumWork.restoration_work_bound
- FormalChem.Thermodynamics.MaximumWork.restoration_work_eq_iff
- FormalChem.Thermodynamics.MaximumWork.isochoric_isothermal_maximum
- FormalChem.Thermodynamics.MaximumWork.isobaric_isothermal_maximum
- FormalChem.Thermodynamics.MaximumWork.heat_availability_decrease
- FormalChem.Thermodynamics.MaximumWork.maximum_work_from_heat
- FormalChem.Thermodynamics.MaximumWork.carnot_heat_exergy
- FormalChem.Thermodynamics.MaximumWork.rigid_ideal_gas_exergy_nonneg
- FormalChem.Thermodynamics.MaximumWork.ideal_gas_thermal_relaxation
```

### `SA-M5-W32-StableManifold-v1`

```yaml
record_id: SA-M5-W32-StableManifold-v1
audit_kind: catalog_entry
entry_id: M5-W32-StableManifold
module: FormalChem/Dynamics/StableManifold.lean
watched_files:
- Chemlib/Dynamics/Flow.lean
- Chemlib/Dynamics/LinearSystems.lean
- Chemlib/Kinetics/MassAction.lean
- Chemlib/Kinetics/Network.lean
- Chemlib/Meta/SimpSets.lean
- FormalChem/Dynamics/HartmanGrobman.lean
- FormalChem/Dynamics/StableManifold.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 086c7b7d619e1ad06ccfa0586fdeb0467392b0fa
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  gemini_4_neon: verified_with_caveats
  gpt_6_2_astra: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 17
audited_declarations:
- FormalChem.Dynamics.StableManifold.invariantGraph
- FormalChem.Dynamics.StableManifold.stableGraph_set
- FormalChem.Dynamics.StableManifold.invariantGraph_regular
- FormalChem.Dynamics.StableManifold.localStableManifold
- FormalChem.Dynamics.StableManifold.stableUnstableManifolds
- FormalChem.Dynamics.StableManifold.FlowPatch.unique_germ
- FormalChem.Dynamics.StableManifold.FlowPatch.backward
- FormalChem.Dynamics.StableManifold.flowStableUnstableManifolds
- FormalChem.Dynamics.StableManifold.hyperbolicFlowManifolds
- FormalChem.Dynamics.StableManifold.odeStableUnstableManifolds
- FormalChem.Dynamics.StableManifold.centerStableUnstableManifolds
- FormalChem.Dynamics.StableManifold.trichotomy_gap
- FormalChem.Dynamics.StableManifold.tangentGraph_flow_invariant
- FormalChem.Dynamics.StableManifold.stableGraph_linearization
- FormalChem.Dynamics.StableManifold.saddleFlow_solves
- FormalChem.Dynamics.StableManifold.saddle_exact_manifolds
- FormalChem.Dynamics.StableManifold.saddle_instantiates
```

### `SA-M5-W32-MeanFieldLimit-v3`

```yaml
record_id: SA-M5-W32-MeanFieldLimit-v3
audit_kind: catalog_entry
entry_id: M5-W32-MeanFieldLimit
module: FormalChem/Kinetics/MeanFieldLimit.lean
watched_files:
- Chemlib/Kinetics/ArrheniusLaw.lean
- Chemlib/Kinetics/FirstOrderRateLaws.lean
- Chemlib/Kinetics/MassAction.lean
- Chemlib/Kinetics/Network.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/StatisticalMechanics/Equipartition.lean
- FormalChem/Kinetics/MeanFieldLimit.lean
- FormalChem/Kinetics/StochasticSimulation.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 895d2657a9fece609ddbc9538e61ad7b2027a695
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  gemini_4_neon: verified_with_caveats
  gpt_6_2_astra: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 38
audited_declarations:
- FormalChem.Kinetics.MeanFieldLimit.density_rate_scaling
- FormalChem.Kinetics.MeanFieldLimit.density_rate_limit
- FormalChem.Kinetics.MeanFieldLimit.density_generator_drift
- FormalChem.Kinetics.MeanFieldLimit.mass_action_drift
- FormalChem.Kinetics.MeanFieldLimit.pair_rate_limit
- FormalChem.Kinetics.MeanFieldLimit.pair_gillespie_limit
- FormalChem.Kinetics.MeanFieldLimit.diffusion_psd
- FormalChem.Kinetics.MeanFieldLimit.diffusion_symmetric
- FormalChem.Kinetics.MeanFieldLimit.fluctuation_drift_limit
- FormalChem.Kinetics.MeanFieldLimit.linear_noise_generator_limit
- FormalChem.Kinetics.MeanFieldLimit.lyapunov_derivative
- FormalChem.Kinetics.MeanFieldLimit.lyapunov_integral
- FormalChem.Kinetics.MeanFieldLimit.gaussian_diffusion_covariance
- FormalChem.Kinetics.MeanFieldLimit.propagated_covariance_psd
- FormalChem.Kinetics.MeanFieldLimit.initial_density_limit
- FormalChem.Kinetics.MeanFieldLimit.decay_binomial_law
- FormalChem.Kinetics.MeanFieldLimit.decay_moments
- FormalChem.Kinetics.MeanFieldLimit.square_tail
- FormalChem.Kinetics.MeanFieldLimit.jump_path_bound
- FormalChem.Kinetics.MeanFieldLimit.uniform_mean_square
- FormalChem.Kinetics.MeanFieldLimit.uniform_mean_square_initial
- FormalChem.Kinetics.MeanFieldLimit.kurtz_probability_bound
- FormalChem.Kinetics.MeanFieldLimit.uniform_rms_rate
- FormalChem.Kinetics.MeanFieldLimit.kurtz_uniform_lln
- FormalChem.Kinetics.MeanFieldLimit.doob_path_square
- FormalChem.Kinetics.MeanFieldLimit.poisson_count_moments
- FormalChem.Kinetics.MeanFieldLimit.poisson_reaction_covariance
- FormalChem.Kinetics.MeanFieldLimit.generator_square
- FormalChem.Kinetics.MeanFieldLimit.compensated_jump_variance
- FormalChem.Kinetics.MeanFieldLimit.jump_noise_bound
- FormalChem.Kinetics.MeanFieldLimit.kurtz_jump_estimates
- FormalChem.Kinetics.MeanFieldLimit.decay_covariance_ode
- FormalChem.Kinetics.MeanFieldLimit.decay_mean_limit
- FormalChem.Kinetics.MeanFieldLimit.decay_variance_limit
- FormalChem.Kinetics.MeanFieldLimit.decay_variance_bound
- FormalChem.Kinetics.MeanFieldLimit.decay_probability_limit
- FormalChem.Kinetics.MeanFieldLimit.first_order_decay
- FormalChem.Kinetics.MeanFieldLimit.decay_gaussian_limit
```

### `SA-M5-W32-SecondQuantization-v1`

```yaml
record_id: SA-M5-W32-SecondQuantization-v1
audit_kind: catalog_entry
entry_id: M5-W32-SecondQuantization
module: FormalChem/QuantumChemistry/SecondQuantization.lean
watched_files:
- Chemlib/QuantumChemistry/DeterminantExpansion.lean
- Chemlib/QuantumChemistry/SlaterDeterminant.lean
- Chemlib/QuantumChemistry/SpinHalf.lean
- FormalChem/QuantumChemistry/SecondQuantization.lean
- FormalChem/QuantumChemistry/SlaterCondonRules.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 086c7b7d619e1ad06ccfa0586fdeb0467392b0fa
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  gemini_4_neon: verified_faithful
  gpt_6_2_astra: verified_faithful
verdict: verified_faithful
audited_declarations_count: 26
audited_declarations:
- FormalChem.QuantumChemistry.SecondQuantization.ket_orthonormal
- FormalChem.QuantumChemistry.SecondQuantization.create_ket
- FormalChem.QuantumChemistry.SecondQuantization.annihilate_ket
- FormalChem.QuantumChemistry.SecondQuantization.create_adjoint
- FormalChem.QuantumChemistry.SecondQuantization.car_create
- FormalChem.QuantumChemistry.SecondQuantization.car_annihilate
- FormalChem.QuantumChemistry.SecondQuantization.car_mixed
- FormalChem.QuantumChemistry.SecondQuantization.create_square
- FormalChem.QuantumChemistry.SecondQuantization.annihilate_square
- FormalChem.QuantumChemistry.SecondQuantization.number_projection
- FormalChem.QuantumChemistry.SecondQuantization.number_ket
- FormalChem.QuantumChemistry.SecondQuantization.number_self_adjoint
- FormalChem.QuantumChemistry.SecondQuantization.number_eigenvalues
- FormalChem.QuantumChemistry.SecondQuantization.total_number_ket
- FormalChem.QuantumChemistry.SecondQuantization.annihilate_vacuum
- FormalChem.QuantumChemistry.SecondQuantization.vacuum_unique
- FormalChem.QuantumChemistry.SecondQuantization.wick
- FormalChem.QuantumChemistry.SecondQuantization.wick_odd
- FormalChem.QuantumChemistry.SecondQuantization.wick_two
- FormalChem.QuantumChemistry.SecondQuantization.wick_four
- FormalChem.QuantumChemistry.SecondQuantization.ordered_determinant
- FormalChem.QuantumChemistry.SecondQuantization.determinant_overlap
- FormalChem.QuantumChemistry.SecondQuantization.determinant_exterior_sector
- FormalChem.QuantumChemistry.SecondQuantization.determinant_permutation
- FormalChem.QuantumChemistry.SecondQuantization.oneBody_matrix_element
- FormalChem.QuantumChemistry.SecondQuantization.twoBody_matrix_element
```

### `SA-M5-W32-WignerEckart-v1`

```yaml
record_id: SA-M5-W32-WignerEckart-v1
audit_kind: catalog_entry
entry_id: M5-W32-WignerEckart
module: FormalChem/QuantumChemistry/WignerEckart.lean
watched_files:
- Chemlib/QuantumChemistry/AngularMomentum.lean
- Chemlib/QuantumChemistry/SpinHalf.lean
- FormalChem/QuantumChemistry/ClebschGordan.lean
- FormalChem/QuantumChemistry/WignerEckart.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 086c7b7d619e1ad06ccfa0586fdeb0467392b0fa
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  gemini_4_neon: verified_faithful
  gpt_6_2_astra: verified_faithful
verdict: verified_faithful
audited_declarations_count: 12
audited_declarations:
- FormalChem.QuantumChemistry.WignerEckart.magnetic_selection_rule
- FormalChem.QuantumChemistry.WignerEckart.wigner_eckart
- FormalChem.QuantumChemistry.WignerEckart.forbidden_channel
- FormalChem.QuantumChemistry.WignerEckart.triangle_selection_rule
- FormalChem.QuantumChemistry.WignerEckart.orientation_independence
- FormalChem.QuantumChemistry.WignerEckart.component_ratio
- FormalChem.QuantumChemistry.WignerEckart.scalar_spin_selection
- FormalChem.QuantumChemistry.WignerEckart.scalar_operator
- FormalChem.QuantumChemistry.WignerEckart.dipole_selection_rules
- FormalChem.QuantumChemistry.WignerEckart.angular_momentum_witness
- FormalChem.QuantumChemistry.WignerEckart.angular_momentum_reduced
- FormalChem.QuantumChemistry.WignerEckart.lande_projection
```

### `SA-M5-W32-DegreeBoundedTrees-v2`

```yaml
record_id: SA-M5-W32-DegreeBoundedTrees-v2
audit_kind: catalog_entry
entry_id: M5-W32-DegreeBoundedTrees
module: FormalChem/Structure/DegreeBoundedTrees.lean
watched_files:
- Chemlib/Structure/BurnsideOrbits.lean
- Chemlib/Structure/PolyaEnumeration.lean
- FormalChem/Structure/AlkaneIsomers.lean
- FormalChem/Structure/DegreeBoundedTrees.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 4ce8dafb9fad8911cfc3489771ccb0750e7d786c
scope: v0.14.0 namespace migration and full-module dual-blind semantic audit
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_faithful
  kimi_k3_1_pro: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  independent_of_author: true
  review_commit: 4ce8dafb9fad8911cfc3489771ccb0750e7d786c
audited_declarations_count: 15
audited_declarations:
- FormalChem.Structure.DegreeBoundedTrees.finite_tree_iso_class
- FormalChem.Structure.DegreeBoundedTrees.planted_coeff
- FormalChem.Structure.DegreeBoundedTrees.planted_cycle_index
- FormalChem.Structure.DegreeBoundedTrees.vertex_cycle_index
- FormalChem.Structure.DegreeBoundedTrees.free_coeff
- FormalChem.Structure.DegreeBoundedTrees.otter_dissymmetry
- FormalChem.Structure.DegreeBoundedTrees.planted_first_ten
- FormalChem.Structure.DegreeBoundedTrees.free_first_ten
- FormalChem.Structure.DegreeBoundedTrees.butane_dissymmetry
- FormalChem.Structure.DegreeBoundedTrees.free_card_centered
- FormalChem.Structure.DegreeBoundedTrees.otter_count
- FormalChem.Structure.DegreeBoundedTrees.planted_supermultiplicative
- FormalChem.Structure.DegreeBoundedTrees.planted_exponential_bound
- FormalChem.Structure.DegreeBoundedTrees.planted_growth
- FormalChem.Structure.DegreeBoundedTrees.otter_growth
```

### `SA-M5-W32-ColourRefinement-v1`

```yaml
record_id: SA-M5-W32-ColourRefinement-v1
audit_kind: catalog_entry
entry_id: M5-W32-ColourRefinement
module: FormalChem/Structure/ColourRefinement.lean
watched_files:
- Chemlib/Meta/SimpSets.lean
- Chemlib/Structure/DegreeSequences.lean
- Chemlib/Structure/MolecularGraph.lean
- FormalChem/Structure/CanonicalLabelling.lean
- FormalChem/Structure/ColourRefinement.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 086c7b7d619e1ad06ccfa0586fdeb0467392b0fa
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  gemini_4_neon: verified_faithful
  gpt_6_2_astra: verified_faithful
verdict: verified_faithful
audited_declarations_count: 15
audited_declarations:
- FormalChem.Structure.ColourRefinement.refinement_projects
- FormalChem.Structure.ColourRefinement.classes_increase_iff
- FormalChem.Structure.ColourRefinement.stable_by_order_sub_one
- FormalChem.Structure.ColourRefinement.stable_equitable
- FormalChem.Structure.ColourRefinement.stable_neighbour_counts
- FormalChem.Structure.ColourRefinement.colours_iso
- FormalChem.Structure.ColourRefinement.histogram_iso
- FormalChem.Structure.ColourRefinement.stableHistogram_iso
- FormalChem.Structure.ColourRefinement.trees_iso_of_stableHistogram_eq
- FormalChem.Structure.ColourRefinement.cycleSix_regular
- FormalChem.Structure.ColourRefinement.twoTriangles_regular
- FormalChem.Structure.ColourRefinement.cycleSix_twoTriangles_colours
- FormalChem.Structure.ColourRefinement.cycleSix_twoTriangles_stable_zero
- FormalChem.Structure.ColourRefinement.cycleSix_twoTriangles_histogram
- FormalChem.Structure.ColourRefinement.cycleSix_twoTriangles_not_iso
```

### `SA-M5-W33-UnderwoodReflux-v2`

```yaml
record_id: SA-M5-W33-UnderwoodReflux-v2
audit_kind: catalog_entry
entry_id: M5-W33-UnderwoodReflux
module: FormalChem/ChemicalEngineering/UnderwoodReflux.lean
watched_files:
- Chemlib/ChemicalEngineering/BubbleDewPoint.lean
- Chemlib/Foundations/Premises.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/Thermodynamics/ChemicalEquilibrium.lean
- Chemlib/Thermodynamics/ChemicalPotential.lean
- Chemlib/Thermodynamics/GibbsHelmholtz.lean
- Chemlib/Thermodynamics/MaxwellRelations.lean
- FormalChem/ChemicalEngineering/McCabeThiele.lean
- FormalChem/ChemicalEngineering/Separations.lean
- FormalChem/ChemicalEngineering/UnderwoodReflux.lean
- lake-manifest.json
- lean-toolchain
audited_commit: d619f4c214b7f965dafdaea574a49d9c2761f45c
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_with_caveats
  gpt_6_3_astra: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 29
audited_declarations:
- FormalChem.ChemicalEngineering.UnderwoodReflux.sum_strictMonoOn
- FormalChem.ChemicalEngineering.UnderwoodReflux.feed_strictMonoOn
- FormalChem.ChemicalEngineering.UnderwoodReflux.feed_tendsto_atBot
- FormalChem.ChemicalEngineering.UnderwoodReflux.feed_tendsto_atTop
- FormalChem.ChemicalEngineering.UnderwoodReflux.existsUnique_root
- FormalChem.ChemicalEngineering.UnderwoodReflux.root_spec
- FormalChem.ChemicalEngineering.UnderwoodReflux.root_strictAnti
- FormalChem.ChemicalEngineering.UnderwoodReflux.polynomial_eq_zero_iff
- FormalChem.ChemicalEngineering.UnderwoodReflux.reflux_equation
- FormalChem.ChemicalEngineering.UnderwoodReflux.root_of_section_balances
- FormalChem.ChemicalEngineering.UnderwoodReflux.reflux_of_rectifying_mode
- FormalChem.ChemicalEngineering.UnderwoodReflux.physical_reflux_bound_iff
- FormalChem.ChemicalEngineering.UnderwoodReflux.active_root_feasible
- FormalChem.ChemicalEngineering.UnderwoodReflux.stripping_vapor_nonneg_of_liquid_feed
- FormalChem.ChemicalEngineering.UnderwoodReflux.minReflux_nonneg_iff
- FormalChem.ChemicalEngineering.UnderwoodReflux.sharp_split_nonneg
- FormalChem.ChemicalEngineering.UnderwoodReflux.minReflux_strictAnti_quality
- FormalChem.ChemicalEngineering.UnderwoodReflux.minReflux_enrich
- FormalChem.ChemicalEngineering.UnderwoodReflux.minReflux_strictMono_purity
- FormalChem.ChemicalEngineering.UnderwoodReflux.tendsto_minReflux_feed
- FormalChem.ChemicalEngineering.UnderwoodReflux.tendsto_physicalReflux_zero
- FormalChem.ChemicalEngineering.UnderwoodReflux.binary_root_liquid
- FormalChem.ChemicalEngineering.UnderwoodReflux.binary_reflux_liquid
- FormalChem.ChemicalEngineering.UnderwoodReflux.binary_eq_mccabeThiele
- FormalChem.ChemicalEngineering.UnderwoodReflux.binary_pure_reflux
- FormalChem.ChemicalEngineering.UnderwoodReflux.tendsto_binary_pure_reflux
- FormalChem.ChemicalEngineering.UnderwoodReflux.binary_example
- FormalChem.ChemicalEngineering.UnderwoodReflux.ternary_example
- FormalChem.ChemicalEngineering.UnderwoodReflux.modelAssumptions_nonempty
```

### `SA-M5-W33-CottrellResponse-v5`

```yaml
record_id: SA-M5-W33-CottrellResponse-v5
audit_kind: catalog_entry
entry_id: M5-W33-CottrellResponse
module: FormalChem/Electrochemistry/CottrellResponse.lean
watched_files:
- Chemlib/ChemicalEngineering/FickDiffusion.lean
- Chemlib/ChemicalEngineering/HagenPoiseuille.lean
- Chemlib/ChemicalEngineering/Transport.lean
- Chemlib/Electrochemistry/ElectrochemicalPotential.lean
- Chemlib/Electrochemistry/LimitingCurrent.lean
- Chemlib/Electrochemistry/NernstPlanck.lean
- Chemlib/EnvironmentalAndGeochemistry/ContaminantTransport.lean
- Chemlib/EnvironmentalAndGeochemistry/DarcyFlow.lean
- Chemlib/Foundations/Premises.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/Thermodynamics/ChemicalEquilibrium.lean
- Chemlib/Thermodynamics/ChemicalPotential.lean
- Chemlib/Thermodynamics/GibbsHelmholtz.lean
- Chemlib/Thermodynamics/MaxwellRelations.lean
- FormalChem/Electrochemistry/CottrellResponse.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 2daef48a034343800102bc2acd1a542f838e4ffb
scope: v0.15.0 chemlib migration (ContaminantTransport) and full-module dual-blind semantic audit
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_with_caveats
  kimi_k3_1_pro: verified_with_caveats
verdict: verified_with_caveats
caveats:
- Models an instantaneous diffusion-limited potential step clamping surface concentration to zero on a planar semi-infinite
  electrode with constant diffusivity and one electroactive species; finite kinetics, charging, migration, convection, and
  finite-domain effects are excluded.
- The inverse-square-root current divergence as t -> 0+ is an integrable short-time idealization, and the initial trace applies
  at strictly positive distance with a discontinuity at the space-time corner.
provenance:
  independent_of_author: true
  review_commit: 2daef48a034343800102bc2acd1a542f838e4ffb
audited_declarations_count: 23
audited_declarations:
- FormalChem.Electrochemistry.CottrellResponse.erf_eq_integral
- FormalChem.Electrochemistry.CottrellResponse.depletion_eq_erfc
- FormalChem.Electrochemistry.CottrellResponse.concentration_surface
- FormalChem.Electrochemistry.CottrellResponse.concentration_hasDerivAt_space
- FormalChem.Electrochemistry.CottrellResponse.diffusion_equation
- FormalChem.Electrochemistry.CottrellResponse.concentration_bulk
- FormalChem.Electrochemistry.CottrellResponse.concentration_initial
- FormalChem.Electrochemistry.CottrellResponse.surfaceFlux_eq
- FormalChem.Electrochemistry.CottrellResponse.cottrell_current
- FormalChem.Electrochemistry.CottrellResponse.current_scaling
- FormalChem.Electrochemistry.CottrellResponse.current_strictAntiOn
- FormalChem.Electrochemistry.CottrellResponse.current_second_deriv_pos
- FormalChem.Electrochemistry.CottrellResponse.current_strictConvexOn
- FormalChem.Electrochemistry.CottrellResponse.current_tendsto_zero_time
- FormalChem.Electrochemistry.CottrellResponse.current_tendsto_infty
- FormalChem.Electrochemistry.CottrellResponse.current_intervalIntegrable
- FormalChem.Electrochemistry.CottrellResponse.charge_scaling
- FormalChem.Electrochemistry.CottrellResponse.integrated_charge
- FormalChem.Electrochemistry.CottrellResponse.charge_strictMonoOn
- FormalChem.Electrochemistry.CottrellResponse.charge_strictConcaveOn
- FormalChem.Electrochemistry.CottrellResponse.current_eq_faraday_flux
- FormalChem.Electrochemistry.CottrellResponse.current_eq_limitingCurrent
- FormalChem.Electrochemistry.CottrellResponse.worked_example
```

### `SA-M5-W33-FloryRehnerSwelling-v4`

```yaml
record_id: SA-M5-W33-FloryRehnerSwelling-v4
audit_kind: catalog_entry
entry_id: M5-W33-FloryRehnerSwelling
module: FormalChem/PolymerAndSoftMatter/FloryRehnerSwelling.lean
watched_files:
- Chemlib/Foundations/JensenConvexity.lean
- Chemlib/Foundations/Premises.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/PolymerAndSoftMatter/FloryHuggins.lean
- Chemlib/PolymerAndSoftMatter/FreelyJointedChain.lean
- Chemlib/PolymerAndSoftMatter/GaussianChainSpring.lean
- Chemlib/StatisticalMechanics/BoltzmannGibbs.lean
- FormalChem/PolymerAndSoftMatter/FloryRehnerSwelling.lean
- FormalChem/PolymerAndSoftMatter/RubberElasticity.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 62d575a7593324d4c2df3412621e2146f56b69f6
scope: v090_chemlib_upgrade_and_bridge_dual_blind_refresh
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_with_caveats
  kimi_k3_256k: verified_faithful
verdict: verified_with_caveats
caveats:
- Homogeneous neutral network swelling isotropically in pure solvent with additive polymer and solvent volumes, excluding
  ionic and polydispersity effects.
- Uniqueness of equilibrium swelling requires an interaction parameter chi of at most 1/2.
provenance:
  independent_of_author: true
  review_commit: 62d575a7593324d4c2df3412621e2146f56b69f6
audited_declarations_count: 27
audited_declarations:
- FormalChem.PolymerAndSoftMatter.FloryRehnerSwelling.modelAssumptions_nonempty
- FormalChem.PolymerAndSoftMatter.FloryRehnerSwelling.coupling_monomer_count
- FormalChem.PolymerAndSoftMatter.FloryRehnerSwelling.affine_energy_from_network
- FormalChem.PolymerAndSoftMatter.FloryRehnerSwelling.mixingEnergy_hasDerivAt
- FormalChem.PolymerAndSoftMatter.FloryRehnerSwelling.elasticEnergy_hasDerivAt
- FormalChem.PolymerAndSoftMatter.FloryRehnerSwelling.totalEnergy_hasDerivAt
- FormalChem.PolymerAndSoftMatter.FloryRehnerSwelling.stationary_iff
- FormalChem.PolymerAndSoftMatter.FloryRehnerSwelling.molarTotalEnergy_hasDerivAt
- FormalChem.PolymerAndSoftMatter.FloryRehnerSwelling.model_pressure_balance
- FormalChem.PolymerAndSoftMatter.FloryRehnerSwelling.mixingDensity_from_chains
- FormalChem.PolymerAndSoftMatter.FloryRehnerSwelling.normalized_residual_strictAntiOn
- FormalChem.PolymerAndSoftMatter.FloryRehnerSwelling.existsUnique_equilibrium
- FormalChem.PolymerAndSoftMatter.FloryRehnerSwelling.equilibrium_spec
- FormalChem.PolymerAndSoftMatter.FloryRehnerSwelling.stable_equilibrium
- FormalChem.PolymerAndSoftMatter.FloryRehnerSwelling.stable_branch_interaction_derivative
- FormalChem.PolymerAndSoftMatter.FloryRehnerSwelling.equilibrium_strictMonoOn_interaction
- FormalChem.PolymerAndSoftMatter.FloryRehnerSwelling.equilibrium_strictMonoOn_coupling
- FormalChem.PolymerAndSoftMatter.FloryRehnerSwelling.swellingRatio_strictAntiOn_interaction
- FormalChem.PolymerAndSoftMatter.FloryRehnerSwelling.good_solvent_scaling
- FormalChem.PolymerAndSoftMatter.FloryRehnerSwelling.theta_solvent_scaling
- FormalChem.PolymerAndSoftMatter.FloryRehnerSwelling.good_solvent_scaling_monomer_count
- FormalChem.PolymerAndSoftMatter.FloryRehnerSwelling.theta_solvent_scaling_monomer_count
- FormalChem.PolymerAndSoftMatter.FloryRehnerSwelling.good_solvent_swelling_scaling
- FormalChem.PolymerAndSoftMatter.FloryRehnerSwelling.half_fraction_witness
- FormalChem.PolymerAndSoftMatter.FloryRehnerSwelling.unit_coupling_witness
- FormalChem.PolymerAndSoftMatter.FloryRehnerSwelling.ModelAssumptions.toPositiveTemperature_T
- FormalChem.PolymerAndSoftMatter.FloryRehnerSwelling.ModelAssumptions.kBT_pos
```

### `SA-M5-W33-BlockSpinRG-v1`

```yaml
record_id: SA-M5-W33-BlockSpinRG-v1
audit_kind: catalog_entry
entry_id: M5-W33-BlockSpinRG
module: FormalChem/StatisticalMechanics/BlockSpinRG.lean
watched_files:
- Chemlib/Foundations/PerronFrobenius.lean
- Chemlib/StatisticalMechanics/IsingChain.lean
- Chemlib/StatisticalMechanics/MicrocanonicalEnsemble.lean
- FormalChem/StatisticalMechanics/BlockSpinRG.lean
- FormalChem/StatisticalMechanics/TransferMatrix.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 086c7b7d619e1ad06ccfa0586fdeb0467392b0fa
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  gemini_4_neon: verified_faithful
  gpt_6_2_astra: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 26
audited_declarations:
- FormalChem.StatisticalMechanics.BlockSpinRG.tanh_blockCoupling
- FormalChem.StatisticalMechanics.BlockSpinRG.blockCoupling_two
- FormalChem.StatisticalMechanics.BlockSpinRG.transfer_power
- FormalChem.StatisticalMechanics.BlockSpinRG.transfer_square
- FormalChem.StatisticalMechanics.BlockSpinRG.transfer_square_entries
- FormalChem.StatisticalMechanics.BlockSpinRG.sum_middle_spin
- FormalChem.StatisticalMechanics.BlockSpinRG.partition_decimation
- FormalChem.StatisticalMechanics.BlockSpinRG.free_energy_decimation
- FormalChem.StatisticalMechanics.BlockSpinRG.blockCoupling_lt
- FormalChem.StatisticalMechanics.BlockSpinRG.finite_fixed_iff
- FormalChem.StatisticalMechanics.BlockSpinRG.compact_iterate
- FormalChem.StatisticalMechanics.BlockSpinRG.compact_flow
- FormalChem.StatisticalMechanics.BlockSpinRG.iterate_coupling
- FormalChem.StatisticalMechanics.BlockSpinRG.iterate_strictAnti
- FormalChem.StatisticalMechanics.BlockSpinRG.iterate_tendsto_zero
- FormalChem.StatisticalMechanics.BlockSpinRG.xi_eq
- FormalChem.StatisticalMechanics.BlockSpinRG.xi_blockCoupling
- FormalChem.StatisticalMechanics.BlockSpinRG.thermalVariable_tendsto_zero
- FormalChem.StatisticalMechanics.BlockSpinRG.tanh_zero_temperature
- FormalChem.StatisticalMechanics.BlockSpinRG.xi_thermal
- FormalChem.StatisticalMechanics.BlockSpinRG.thermal_length_amplitude
- FormalChem.StatisticalMechanics.BlockSpinRG.xi_tendsto_atTop
- FormalChem.StatisticalMechanics.BlockSpinRG.thermalMap_coupling
- FormalChem.StatisticalMechanics.BlockSpinRG.thermalMap_linearization
- FormalChem.StatisticalMechanics.BlockSpinRG.fixed_point_scaling
- FormalChem.StatisticalMechanics.BlockSpinRG.ising_scaling_exponents
```

### `SA-M5-W33-RotatingDisk-v3`

```yaml
record_id: SA-M5-W33-RotatingDisk-v3
audit_kind: catalog_entry
entry_id: M5-W33-RotatingDisk
module: FormalChem/Electrochemistry/RotatingDisk.lean
watched_files:
- Chemlib/ChemicalEngineering/FickDiffusion.lean
- Chemlib/ChemicalEngineering/Transport.lean
- Chemlib/Electrochemistry/ElectrochemicalPotential.lean
- Chemlib/Electrochemistry/LimitingCurrent.lean
- Chemlib/Electrochemistry/NernstPlanck.lean
- Chemlib/Foundations/Premises.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/Thermodynamics/ChemicalEquilibrium.lean
- Chemlib/Thermodynamics/ChemicalPotential.lean
- Chemlib/Thermodynamics/GibbsHelmholtz.lean
- Chemlib/Thermodynamics/MaxwellRelations.lean
- FormalChem/Electrochemistry/RotatingDisk.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 4ce8dafb9fad8911cfc3489771ccb0750e7d786c
scope: v0.14.0 namespace migration dual-blind semantic audit refresh
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_faithful
  kimi_k3_1_pro: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  independent_of_author: true
  review_commit: 4ce8dafb9fad8911cfc3489771ccb0750e7d786c
audited_declarations_count: 23
audited_declarations:
- FormalChem.Electrochemistry.RotatingDisk.cubicIntegral_eq_gamma
- FormalChem.Electrochemistry.RotatingDisk.thickness_pos
- FormalChem.Electrochemistry.RotatingDisk.concentration_zero
- FormalChem.Electrochemistry.RotatingDisk.concentration_at_infinity
- FormalChem.Electrochemistry.RotatingDisk.concentration_hasDerivAt
- FormalChem.Electrochemistry.RotatingDisk.concentration_ode
- FormalChem.Electrochemistry.RotatingDisk.thickness_eq_surface_ratio
- FormalChem.Electrochemistry.RotatingDisk.concentration_unique
- FormalChem.Electrochemistry.RotatingDisk.thickness_eq
- FormalChem.Electrochemistry.RotatingDisk.current_eq_surface_gradient
- FormalChem.Electrochemistry.RotatingDisk.levich_plot
- FormalChem.Electrochemistry.RotatingDisk.current_div_sqrt
- FormalChem.Electrochemistry.RotatingDisk.current_strictMono_rotation
- FormalChem.Electrochemistry.RotatingDisk.current_scale_rotation
- FormalChem.Electrochemistry.RotatingDisk.thickness_scale_rotation
- FormalChem.Electrochemistry.RotatingDisk.current_scale_diffusivity
- FormalChem.Electrochemistry.RotatingDisk.current_scale_viscosity
- FormalChem.Electrochemistry.RotatingDisk.totalCurrent_scale_radius
- FormalChem.Electrochemistry.RotatingDisk.density_independent_radius
- FormalChem.Electrochemistry.RotatingDisk.sherwood_relation
- FormalChem.Electrochemistry.RotatingDisk.cubicIntegral_bounds
- FormalChem.Electrochemistry.RotatingDisk.levich_rounding_bounds
- FormalChem.Electrochemistry.RotatingDisk.levich_factor_bounds
```

### `SA-M5-W33-SemiconductorCarriers-v4`

```yaml
record_id: SA-M5-W33-SemiconductorCarriers-v4
audit_kind: catalog_entry
entry_id: M5-W33-SemiconductorCarriers
module: FormalChem/MaterialsAndSolidState/SemiconductorCarriers.lean
watched_files:
- Chemlib/ChemicalEngineering/FickDiffusion.lean
- Chemlib/ChemicalEngineering/Transport.lean
- Chemlib/Foundations/Premises.lean
- Chemlib/Foundations/Units.lean
- Chemlib/Kinetics/ArrheniusLaw.lean
- Chemlib/MaterialsAndSolidState/DulongPetit.lean
- Chemlib/Meta/Attributes.lean
- Chemlib/Meta/DimEq.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/StatisticalMechanics/BoltzmannGibbs.lean
- Chemlib/StatisticalMechanics/Equipartition.lean
- Chemlib/StatisticalMechanics/MicrocanonicalEnsemble.lean
- Chemlib/Thermodynamics/ChemicalEquilibrium.lean
- Chemlib/Thermodynamics/ChemicalPotential.lean
- Chemlib/Thermodynamics/GibbsHelmholtz.lean
- Chemlib/Thermodynamics/MaxwellRelations.lean
- FormalChem/MaterialsAndSolidState/DrudeConductivity.lean
- FormalChem/MaterialsAndSolidState/SemiconductorCarriers.lean
- FormalChem/MaterialsAndSolidState/SolidStateDiffusion.lean
- FormalChem/StatisticalMechanics/FermiGas.lean
- lake-manifest.json
- lean-toolchain
audited_commit: d619f4c214b7f965dafdaea574a49d9c2761f45c
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_with_caveats
  gpt_6_3_astra: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 25
audited_declarations:
- FormalChem.MaterialsAndSolidState.SemiconductorCarriers.bandDOS_eq
- FormalChem.MaterialsAndSolidState.SemiconductorCarriers.relative_boltzmann_weight
- FormalChem.MaterialsAndSolidState.SemiconductorCarriers.sqrt_boltzmann_integral
- FormalChem.MaterialsAndSolidState.SemiconductorCarriers.electronDensity_eq
- FormalChem.MaterialsAndSolidState.SemiconductorCarriers.holeDensity_eq
- FormalChem.MaterialsAndSolidState.SemiconductorCarriers.carrier_integrability
- FormalChem.MaterialsAndSolidState.SemiconductorCarriers.intrinsicDensity_pos
- FormalChem.MaterialsAndSolidState.SemiconductorCarriers.intrinsicDensity_sq
- FormalChem.MaterialsAndSolidState.SemiconductorCarriers.mass_action
- FormalChem.MaterialsAndSolidState.SemiconductorCarriers.intrinsic_level_iff
- FormalChem.MaterialsAndSolidState.SemiconductorCarriers.intrinsic_level_midgap_iff
- FormalChem.MaterialsAndSolidState.SemiconductorCarriers.intrinsic_level_shifts
- FormalChem.MaterialsAndSolidState.SemiconductorCarriers.carriers_at_intrinsic_level
- FormalChem.MaterialsAndSolidState.SemiconductorCarriers.intrinsic_strictMonoOn
- FormalChem.MaterialsAndSolidState.SemiconductorCarriers.intrinsic_activation_limit
- FormalChem.MaterialsAndSolidState.SemiconductorCarriers.intrinsic_zero_temperature
- FormalChem.MaterialsAndSolidState.SemiconductorCarriers.doped_pos
- FormalChem.MaterialsAndSolidState.SemiconductorCarriers.doped_pair
- FormalChem.MaterialsAndSolidState.SemiconductorCarriers.charge_neutrality_iff
- FormalChem.MaterialsAndSolidState.SemiconductorCarriers.doping_order
- FormalChem.MaterialsAndSolidState.SemiconductorCarriers.extrinsic_error
- FormalChem.MaterialsAndSolidState.SemiconductorCarriers.extrinsic_limit
- FormalChem.MaterialsAndSolidState.SemiconductorCarriers.conductivity_from_drude
- FormalChem.MaterialsAndSolidState.SemiconductorCarriers.conductivity_minimum
- FormalChem.MaterialsAndSolidState.SemiconductorCarriers.silicon_like_witness
```

### `SA-M5-W33-DebyeHeatCapacity-v2`

```yaml
record_id: SA-M5-W33-DebyeHeatCapacity-v2
audit_kind: catalog_entry
entry_id: M5-W33-DebyeHeatCapacity
module: FormalChem/MaterialsAndSolidState/DebyeHeatCapacity.lean
watched_files:
- Chemlib/Foundations/Premises.lean
- Chemlib/Foundations/Units.lean
- Chemlib/MaterialsAndSolidState/DulongPetit.lean
- Chemlib/MaterialsAndSolidState/EinsteinHeatCapacity.lean
- Chemlib/Meta/Attributes.lean
- Chemlib/Meta/DimEq.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/StatisticalMechanics/BoltzmannGibbs.lean
- Chemlib/StatisticalMechanics/Equipartition.lean
- Chemlib/StatisticalMechanics/HarmonicOscillatorEnsemble.lean
- Chemlib/StatisticalMechanics/MicrocanonicalEnsemble.lean
- FormalChem/MaterialsAndSolidState/DebyeHeatCapacity.lean
- FormalChem/StatisticalMechanics/DebyeModel.lean
- FormalChem/StatisticalMechanics/EinsteinSolid.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 6197494bc4f8f7d0c61b9090180d719767f46f8c
scope: v0.13.0 namespace migration / transitive dependency refresh after chemlib v0.13.0 promotion
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_faithful
  kimi_k3_1_pro: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  independent_of_author: true
  review_commit: 6197494bc4f8f7d0c61b9090180d719767f46f8c
audited_declarations_count: 19
audited_declarations:
- FormalChem.MaterialsAndSolidState.DebyeHeatCapacity.corresponding_states
- FormalChem.MaterialsAndSolidState.DebyeHeatCapacity.reducedCapacity_strictMono
- FormalChem.MaterialsAndSolidState.DebyeHeatCapacity.reducedCapacity_bounds
- FormalChem.MaterialsAndSolidState.DebyeHeatCapacity.heatCapacity_bounds
- FormalChem.MaterialsAndSolidState.DebyeHeatCapacity.reducedCapacity_strictAnti_theta
- FormalChem.MaterialsAndSolidState.DebyeHeatCapacity.heatCapacity_lt_of_theta_lt
- FormalChem.MaterialsAndSolidState.DebyeHeatCapacity.reducedCapacity_cubic_law
- FormalChem.MaterialsAndSolidState.DebyeHeatCapacity.reducedCapacity_tendsto_zero
- FormalChem.MaterialsAndSolidState.DebyeHeatCapacity.reducedCapacity_tendsto_one
- FormalChem.MaterialsAndSolidState.DebyeHeatCapacity.einstein_to_debye_tendsto_zero
- FormalChem.MaterialsAndSolidState.DebyeHeatCapacity.waveNumber_count_iff
- FormalChem.MaterialsAndSolidState.DebyeHeatCapacity.debyeTemperature_formula
- FormalChem.MaterialsAndSolidState.DebyeHeatCapacity.debyeTemperature_spacing
- FormalChem.MaterialsAndSolidState.DebyeHeatCapacity.debyeTemperature_inverse_spacing
- FormalChem.MaterialsAndSolidState.DebyeHeatCapacity.debyeTemperature_speed_scaling
- FormalChem.MaterialsAndSolidState.DebyeHeatCapacity.debyeTemperature_lt_of_speed_lt
- FormalChem.MaterialsAndSolidState.DebyeHeatCapacity.heatCapacity_lt_of_speed_lt
- FormalChem.MaterialsAndSolidState.DebyeHeatCapacity.soundSpeed_bounds
- FormalChem.MaterialsAndSolidState.DebyeHeatCapacity.worked_example
```

### `SA-M5-W33-ReptationDynamics-v4`

```yaml
record_id: SA-M5-W33-ReptationDynamics-v4
audit_kind: catalog_entry
entry_id: M5-W33-ReptationDynamics
module: FormalChem/PolymerAndSoftMatter/ReptationDynamics.lean
watched_files:
- Chemlib/Dynamics/Flow.lean
- Chemlib/Foundations/Premises.lean
- Chemlib/Kinetics/MassAction.lean
- Chemlib/Kinetics/Network.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/PolymerAndSoftMatter/FreelyJointedChain.lean
- Chemlib/PolymerAndSoftMatter/GaussianChainSpring.lean
- Chemlib/PolymerAndSoftMatter/RouseDynamics.lean
- Chemlib/StatisticalMechanics/BoltzmannGibbs.lean
- FormalChem/PolymerAndSoftMatter/ReptationDynamics.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 2daef48a034343800102bc2acd1a542f838e4ffb
scope: v0.15.0 chemlib migration (RouseDynamics) and full-module dual-blind semantic audit
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_with_caveats
  kimi_k3_1_pro: verified_with_caveats
verdict: verified_with_caveats
caveats:
- Models a monodisperse Gaussian chain reptating in a fixed tube with additive friction and absorbing ends; constraint release,
  tube dilation, and polydispersity are excluded.
- Center-of-mass diffusivity treats tube renewal as one 3D random-walk step whose prefactor depends on the renewal-time convention
  (first Dirichlet mode versus mean-square crossing time), and the finite-Z contour-length slope applies to the specified
  phenomenological correction with Z > c^2.
provenance:
  independent_of_author: true
  review_commit: 2daef48a034343800102bc2acd1a542f838e4ffb
audited_declarations_count: 37
audited_declarations:
- FormalChem.PolymerAndSoftMatter.ReptationDynamics.strand_mesh
- FormalChem.PolymerAndSoftMatter.ReptationDynamics.primitive_path
- FormalChem.PolymerAndSoftMatter.ReptationDynamics.tube_diffusion_from_rouse
- FormalChem.PolymerAndSoftMatter.ReptationDynamics.renewal_cubic
- FormalChem.PolymerAndSoftMatter.ReptationDynamics.scaling_renewal_cubic
- FormalChem.PolymerAndSoftMatter.ReptationDynamics.discrete_rouse_limit
- FormalChem.PolymerAndSoftMatter.ReptationDynamics.renewal_eq_three_strands_rouse
- FormalChem.PolymerAndSoftMatter.ReptationDynamics.discrete_rouse_to_renewal
- FormalChem.PolymerAndSoftMatter.ReptationDynamics.gaussian_step_diffusion
- FormalChem.PolymerAndSoftMatter.ReptationDynamics.terminal_step_diffusion
- FormalChem.PolymerAndSoftMatter.ReptationDynamics.terminal_step_ratio
- FormalChem.PolymerAndSoftMatter.ReptationDynamics.terminal_step_slower_iff
- FormalChem.PolymerAndSoftMatter.ReptationDynamics.crossing_step_diffusion
- FormalChem.PolymerAndSoftMatter.ReptationDynamics.crossing_step_inverse_square
- FormalChem.PolymerAndSoftMatter.ReptationDynamics.crossing_step_slower
- FormalChem.PolymerAndSoftMatter.ReptationDynamics.odd_inverse_square
- FormalChem.PolymerAndSoftMatter.ReptationDynamics.odd_inverse_fourth
- FormalChem.PolymerAndSoftMatter.ReptationDynamics.survival_series
- FormalChem.PolymerAndSoftMatter.ReptationDynamics.survival_initial
- FormalChem.PolymerAndSoftMatter.ReptationDynamics.survival_strictAnti
- FormalChem.PolymerAndSoftMatter.ReptationDynamics.survival_exp_bound
- FormalChem.PolymerAndSoftMatter.ReptationDynamics.survival_tendsto_zero
- FormalChem.PolymerAndSoftMatter.ReptationDynamics.viscosity_integral
- FormalChem.PolymerAndSoftMatter.ReptationDynamics.viscosity_cubic
- FormalChem.PolymerAndSoftMatter.ReptationDynamics.corrected_viscosity
- FormalChem.PolymerAndSoftMatter.ReptationDynamics.clf_log_slope
- FormalChem.PolymerAndSoftMatter.ReptationDynamics.clf_exponent_gt_three
- FormalChem.PolymerAndSoftMatter.ReptationDynamics.clf_exponent_strictAnti
- FormalChem.PolymerAndSoftMatter.ReptationDynamics.clf_exponent_limit
- FormalChem.PolymerAndSoftMatter.ReptationDynamics.worked_example
- FormalChem.PolymerAndSoftMatter.ReptationDynamics.initial_interior
- FormalChem.PolymerAndSoftMatter.ReptationDynamics.tube_heat_equation
- FormalChem.PolymerAndSoftMatter.ReptationDynamics.absorbing_ends
- FormalChem.PolymerAndSoftMatter.ReptationDynamics.uniform_sine_coefficient
- FormalChem.PolymerAndSoftMatter.ReptationDynamics.amplitude_from_initial_projection
- FormalChem.PolymerAndSoftMatter.ReptationDynamics.survival_is_spatial_average
- FormalChem.PolymerAndSoftMatter.ReptationDynamics.uniform_initial_trace
```

### `SA-M5-W33-ZimmDynamics-v4`

```yaml
record_id: SA-M5-W33-ZimmDynamics-v4
audit_kind: catalog_entry
entry_id: M5-W33-ZimmDynamics
module: FormalChem/PolymerAndSoftMatter/ZimmDynamics.lean
watched_files:
- Chemlib/Dynamics/Flow.lean
- Chemlib/Foundations/Premises.lean
- Chemlib/Kinetics/MassAction.lean
- Chemlib/Kinetics/Network.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/PolymerAndSoftMatter/FreelyJointedChain.lean
- Chemlib/PolymerAndSoftMatter/GaussianChainSpring.lean
- Chemlib/PolymerAndSoftMatter/RouseDynamics.lean
- Chemlib/StatisticalMechanics/BoltzmannGibbs.lean
- FormalChem/PolymerAndSoftMatter/ZimmDynamics.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 2daef48a034343800102bc2acd1a542f838e4ffb
scope: v0.15.0 chemlib migration (RouseDynamics) and full-module dual-blind semantic audit
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_with_caveats
  kimi_k3_1_pro: verified_with_caveats
verdict: verified_with_caveats
caveats:
- Uses preaveraged isotropic Oseen mobility and continuum cosine-mode scaling approximations rather than exact simultaneous
  diagonalization of finite hydrodynamic and connectivity matrices.
- Models a single dilute unentangled chain with independent equally weighted Maxwell stress modes decaying at twice the coordinate
  rate; Kirkwood diffusivity is the short-time coefficient including self friction, and infinite-mode integrated results require
  nu > 1/3.
provenance:
  independent_of_author: true
  review_commit: 2daef48a034343800102bc2acd1a542f838e4ffb
audited_declarations_count: 45
audited_declarations:
- FormalChem.PolymerAndSoftMatter.ZimmDynamics.oseen_preaverage
- FormalChem.PolymerAndSoftMatter.ZimmDynamics.hydrodynamicRadius_pos_of_pairSum_pos
- FormalChem.PolymerAndSoftMatter.ZimmDynamics.center_of_mass_variance
- FormalChem.PolymerAndSoftMatter.ZimmDynamics.kirkwood_formula
- FormalChem.PolymerAndSoftMatter.ZimmDynamics.kirkwood_radius_decomposition
- FormalChem.PolymerAndSoftMatter.ZimmDynamics.kirkwoodDiffusivity_beadMobility
- FormalChem.PolymerAndSoftMatter.ZimmDynamics.fixman_kirkwood_product
- FormalChem.PolymerAndSoftMatter.ZimmDynamics.fixman_kirkwood_inequality
- FormalChem.PolymerAndSoftMatter.ZimmDynamics.fixman_kirkwood_eq_of_uniform_rows
- FormalChem.PolymerAndSoftMatter.ZimmDynamics.fixman_kirkwood_eq_iff_uniform_rows
- FormalChem.PolymerAndSoftMatter.ZimmDynamics.contour_radius_scaling
- FormalChem.PolymerAndSoftMatter.ZimmDynamics.gaussian_inverse_distance
- FormalChem.PolymerAndSoftMatter.ZimmDynamics.gaussian_radius_ratio
- FormalChem.PolymerAndSoftMatter.ZimmDynamics.nondraining_limit
- FormalChem.PolymerAndSoftMatter.ZimmDynamics.stokes_einstein_limit
- FormalChem.PolymerAndSoftMatter.ZimmDynamics.pairSum_by_separation
- FormalChem.PolymerAndSoftMatter.ZimmDynamics.discrete_radius_scaling
- FormalChem.PolymerAndSoftMatter.ZimmDynamics.discrete_diffusion_scaling
- FormalChem.PolymerAndSoftMatter.ZimmDynamics.ZimmModeAssumptions.zimm_spectrum
- FormalChem.PolymerAndSoftMatter.ZimmDynamics.ZimmModeAssumptions.cosine_mode_rate
- FormalChem.PolymerAndSoftMatter.ZimmDynamics.ModelAssumptions.zimm_spectrum
- FormalChem.PolymerAndSoftMatter.ZimmDynamics.ModelAssumptions.cosine_mode_rate
- FormalChem.PolymerAndSoftMatter.ZimmDynamics.ModelAssumptions.longest_time_size
- FormalChem.PolymerAndSoftMatter.ZimmDynamics.ModelAssumptions.longest_mode
- FormalChem.PolymerAndSoftMatter.ZimmDynamics.ZimmModeAssumptions.rouse_ratio_scaling
- FormalChem.PolymerAndSoftMatter.ZimmDynamics.ZimmModeAssumptions.faster_than_rouse
- FormalChem.PolymerAndSoftMatter.ZimmDynamics.ModelAssumptions.rouse_ratio_scaling
- FormalChem.PolymerAndSoftMatter.ZimmDynamics.ModelAssumptions.faster_than_rouse
- FormalChem.PolymerAndSoftMatter.ZimmDynamics.ModelAssumptions.eventually_shorter
- FormalChem.PolymerAndSoftMatter.ZimmDynamics.mode_weights_summable
- FormalChem.PolymerAndSoftMatter.ZimmDynamics.zetaSum_pos
- FormalChem.PolymerAndSoftMatter.ZimmDynamics.integrated_stress
- FormalChem.PolymerAndSoftMatter.ZimmDynamics.intrinsic_viscosity
- FormalChem.PolymerAndSoftMatter.ZimmDynamics.ZimmModeAssumptions.viscosity_mode_sum
- FormalChem.PolymerAndSoftMatter.ZimmDynamics.ZimmViscoelasticAssumptions.viscosity_eq
- FormalChem.PolymerAndSoftMatter.ZimmDynamics.ZimmViscoelasticAssumptions.intrinsic_viscosity_limit
- FormalChem.PolymerAndSoftMatter.ZimmDynamics.ZimmViscoelasticAssumptions.mark_houwink
- FormalChem.PolymerAndSoftMatter.ZimmDynamics.ModelAssumptions.floryFactor_pos
- FormalChem.PolymerAndSoftMatter.ZimmDynamics.ModelAssumptions.flory_fox
- FormalChem.PolymerAndSoftMatter.ZimmDynamics.ModelAssumptions.mark_houwink
- FormalChem.PolymerAndSoftMatter.ZimmDynamics.solvent_exponents
- FormalChem.PolymerAndSoftMatter.ZimmDynamics.worked_example
- FormalChem.PolymerAndSoftMatter.ZimmDynamics.modelAssumptions_nonempty
- FormalChem.PolymerAndSoftMatter.ZimmDynamics.zimmModeAssumptions_nonempty
- FormalChem.PolymerAndSoftMatter.ZimmDynamics.zimmViscoelasticAssumptions_nonempty
```

### `SA-M5-W33-CoordinateScaling-v1`

```yaml
record_id: SA-M5-W33-CoordinateScaling-v1
audit_kind: catalog_entry
entry_id: M5-W33-CoordinateScaling
module: FormalChem/QuantumChemistry/CoordinateScaling.lean
watched_files:
- Chemlib/QuantumChemistry/AngularMomentum.lean
- Chemlib/QuantumChemistry/PerturbationSeries.lean
- Chemlib/QuantumChemistry/SpinHalf.lean
- FormalChem/QuantumChemistry/CoordinateScaling.lean
- FormalChem/QuantumChemistry/VirialTheorem.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 086c7b7d619e1ad06ccfa0586fdeb0467392b0fa
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  gemini_4_neon: verified_with_caveats
  gpt_6_2_astra: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 44
audited_declarations:
- FormalChem.QuantumChemistry.CoordinateScaling.scale_one
- FormalChem.QuantumChemistry.CoordinateScaling.scale_mass
- FormalChem.QuantumChemistry.CoordinateScaling.weizsaecker_scale
- FormalChem.QuantumChemistry.CoordinateScaling.thomasFermi_scale
- FormalChem.QuantumChemistry.CoordinateScaling.diracExchange_scale
- FormalChem.QuantumChemistry.CoordinateScaling.external_pullback
- FormalChem.QuantumChemistry.CoordinateScaling.external_homogeneous
- FormalChem.QuantumChemistry.CoordinateScaling.nuclear_scale
- FormalChem.QuantumChemistry.CoordinateScaling.hartree_scale
- FormalChem.QuantumChemistry.CoordinateScaling.fockExchange_scale
- FormalChem.QuantumChemistry.CoordinateScaling.state_mass
- FormalChem.QuantumChemistry.CoordinateScaling.stateKinetic_scale
- FormalChem.QuantumChemistry.CoordinateScaling.statePotential_scale
- FormalChem.QuantumChemistry.CoordinateScaling.electronRepulsion_scale
- FormalChem.QuantumChemistry.CoordinateScaling.HasDensity.compress
- FormalChem.QuantumChemistry.CoordinateScaling.scaled_fiber
- FormalChem.QuantumChemistry.CoordinateScaling.constrainedKinetic_scale
- FormalChem.QuantumChemistry.CoordinateScaling.levyLieb_scale
- FormalChem.QuantumChemistry.CoordinateScaling.Search.correlation_eq_search
- FormalChem.QuantumChemistry.CoordinateScaling.Search.correlation_ratio_monotone
- FormalChem.QuantumChemistry.CoordinateScaling.Search.correlation_compression
- FormalChem.QuantumChemistry.CoordinateScaling.Search.correlation_expansion
- FormalChem.QuantumChemistry.CoordinateScaling.Search.correlation_ratio_deriv
- FormalChem.QuantumChemistry.CoordinateScaling.Search.correlation_compression_strict
- FormalChem.QuantumChemistry.CoordinateScaling.Search.strict_of_disjoint_minimizers
- FormalChem.QuantumChemistry.CoordinateScaling.Search.correlation_virial
- FormalChem.QuantumChemistry.CoordinateScaling.Search.correlation_not_linear
- FormalChem.QuantumChemistry.CoordinateScaling.Search.xc_derivative
- FormalChem.QuantumChemistry.CoordinateScaling.densitySearch_correlation
- FormalChem.QuantumChemistry.CoordinateScaling.densitySearch_correlation_ks
- FormalChem.QuantumChemistry.CoordinateScaling.scaledCorrelation_scaling
- FormalChem.QuantumChemistry.CoordinateScaling.scaledCorrelation_virial
- FormalChem.QuantumChemistry.CoordinateScaling.external_derivative
- FormalChem.QuantumChemistry.CoordinateScaling.density_virial
- FormalChem.QuantumChemistry.CoordinateScaling.xc_virial
- FormalChem.QuantumChemistry.CoordinateScaling.atomic_virial
- FormalChem.QuantumChemistry.CoordinateScaling.levyLieb_stationary_virial
- FormalChem.QuantumChemistry.CoordinateScaling.levyLieb_atomic_virial
- FormalChem.QuantumChemistry.CoordinateScaling.kohnSham_stationary_virial
- FormalChem.QuantumChemistry.CoordinateScaling.hydrogenDensity_formula
- FormalChem.QuantumChemistry.CoordinateScaling.hydrogen_mass
- FormalChem.QuantumChemistry.CoordinateScaling.hydrogen_weizsaecker
- FormalChem.QuantumChemistry.CoordinateScaling.hydrogen_nuclear
- FormalChem.QuantumChemistry.CoordinateScaling.hydrogen_stationary
```

### `SA-M5-W33-LandauTheory-v3`

```yaml
record_id: SA-M5-W33-LandauTheory-v3
audit_kind: catalog_entry
entry_id: M5-W33-LandauTheory
module: FormalChem/StatisticalMechanics/LandauTheory.lean
watched_files:
- Chemlib/StatisticalMechanics/IsingChain.lean
- Chemlib/StatisticalMechanics/MeanFieldMagnetization.lean
- Chemlib/StatisticalMechanics/MicrocanonicalEnsemble.lean
- FormalChem/StatisticalMechanics/LandauTheory.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 2daef48a034343800102bc2acd1a542f838e4ffb
scope: v0.15.0 chemlib migration (MeanFieldMagnetization) and full-module dual-blind semantic audit
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_with_caveats
  kimi_k3_1_pro: verified_with_caveats
verdict: verified_with_caveats
caveats:
- Models continuous second-order phase transitions with a scalar real order parameter and a quartic Landau expansion (constant
  positive quartic term and linear temperature dependence of the quadratic term), excluding sixth-order terms, first-order
  transitions, and spatial fluctuations.
- The reference free energy is constant, so entropy and heat capacity represent only the ordering contribution and the heat-capacity
  jump is formulated via one-sided limits at the transition.
provenance:
  independent_of_author: true
  review_commit: 2daef48a034343800102bc2acd1a542f838e4ffb
audited_declarations_count: 28
audited_declarations:
- FormalChem.StatisticalMechanics.LandauTheory.freeEnergy_hasDerivAt
- FormalChem.StatisticalMechanics.LandauTheory.freeEnergy_curvature
- FormalChem.StatisticalMechanics.LandauTheory.equilibrium_iff
- FormalChem.StatisticalMechanics.LandauTheory.zero_unique_iff
- FormalChem.StatisticalMechanics.LandauTheory.nonzero_equilibrium_iff
- FormalChem.StatisticalMechanics.LandauTheory.origin_unstable
- FormalChem.StatisticalMechanics.LandauTheory.origin_stable
- FormalChem.StatisticalMechanics.LandauTheory.ordered_curvature
- FormalChem.StatisticalMechanics.LandauTheory.minimum_attained
- FormalChem.StatisticalMechanics.LandauTheory.equilibrium_magnitude
- FormalChem.StatisticalMechanics.LandauTheory.temperature_phase_iff
- FormalChem.StatisticalMechanics.LandauTheory.order_parameter_scaling
- FormalChem.StatisticalMechanics.LandauTheory.continuous_transition
- FormalChem.StatisticalMechanics.LandauTheory.minimumEnergy_hasDerivAt
- FormalChem.StatisticalMechanics.LandauTheory.entropy_continuous
- FormalChem.StatisticalMechanics.LandauTheory.heatCapacity_off_critical
- FormalChem.StatisticalMechanics.LandauTheory.heatCapacity_jump
- FormalChem.StatisticalMechanics.LandauTheory.heatCapacity_discontinuous
- FormalChem.StatisticalMechanics.LandauTheory.susceptibility_above
- FormalChem.StatisticalMechanics.LandauTheory.susceptibility_below
- FormalChem.StatisticalMechanics.LandauTheory.susceptibility_ratio
- FormalChem.StatisticalMechanics.LandauTheory.critical_isotherm
- FormalChem.StatisticalMechanics.LandauTheory.rushbrooke_scaling
- FormalChem.StatisticalMechanics.LandauTheory.weiss_quartic_expansion
- FormalChem.StatisticalMechanics.LandauTheory.weiss_critical_coefficients
- FormalChem.StatisticalMechanics.LandauTheory.weiss_heatCapacity_jump
- FormalChem.StatisticalMechanics.LandauTheory.weiss_scaling_amplitudes
- FormalChem.StatisticalMechanics.LandauTheory.weiss_equilibrium_heatCapacity_jump
```

### `SA-M5-W34-LatticeGas-v3`

```yaml
record_id: SA-M5-W34-LatticeGas-v3
audit_kind: catalog_entry
entry_id: M5-W34-LatticeGas
module: FormalChem/StatisticalMechanics/LatticeGas.lean
watched_files:
- Chemlib/Dynamics/Flow.lean
- Chemlib/Dynamics/ScalarFlows.lean
- Chemlib/Kinetics/MassAction.lean
- Chemlib/Kinetics/Network.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/StatisticalMechanics/BoltzmannGibbs.lean
- Chemlib/StatisticalMechanics/IsingChain.lean
- Chemlib/StatisticalMechanics/MeanFieldMagnetization.lean
- Chemlib/StatisticalMechanics/MicrocanonicalEnsemble.lean
- Chemlib/SurfaceAndCatalysis/LangmuirIsotherm.lean
- FormalChem/StatisticalMechanics/LatticeGas.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 2daef48a034343800102bc2acd1a542f838e4ffb
scope: v0.15.0 chemlib migration (MeanFieldMagnetization) and full-module dual-blind semantic audit
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_with_caveats
  kimi_k3_1_pro: verified_with_caveats
verdict: verified_with_caveats
caveats:
- Finite-graph lattice-gas/Ising partition, coverage, and noninteracting Langmuir identities are exact, whereas the attractive
  coexistence pressure jump and discontinuous isotherm belong to the homogeneous Weiss mean-field variational model rather
  than an exact finite-lattice phase transition.
- Assumes single site occupancy, pairwise nearest-neighbour attraction, and a grand-canonical ideal reservoir; spatial fluctuations,
  inhomogeneity, and longer-range interactions are excluded.
provenance:
  independent_of_author: true
  review_commit: 2daef48a034343800102bc2acd1a542f838e4ffb
audited_declarations_count: 27
audited_declarations:
- FormalChem.StatisticalMechanics.LatticeGas.spin_eq
- FormalChem.StatisticalMechanics.LatticeGas.hamiltonian_correspondence
- FormalChem.StatisticalMechanics.LatticeGas.regular_hamiltonian
- FormalChem.StatisticalMechanics.LatticeGas.partition_correspondence
- FormalChem.StatisticalMechanics.LatticeGas.grandPotential_correspondence
- FormalChem.StatisticalMechanics.LatticeGas.coverage_correspondence
- FormalChem.StatisticalMechanics.LatticeGas.independent_partition
- FormalChem.StatisticalMechanics.LatticeGas.independent_coverage
- FormalChem.StatisticalMechanics.LatticeGas.mean_coverage_correspondence
- FormalChem.StatisticalMechanics.LatticeGas.noninteracting_mean
- FormalChem.StatisticalMechanics.LatticeGas.independent_langmuir
- FormalChem.StatisticalMechanics.LatticeGas.langmuir_pressure_law
- FormalChem.StatisticalMechanics.LatticeGas.weiss_iff_frumkin
- FormalChem.StatisticalMechanics.LatticeGas.frumkin_log_odds
- FormalChem.StatisticalMechanics.LatticeGas.frumkin_log_iff
- FormalChem.StatisticalMechanics.LatticeGas.critical_scale
- FormalChem.StatisticalMechanics.LatticeGas.coexistence_field
- FormalChem.StatisticalMechanics.LatticeGas.high_temperature_isotherm
- FormalChem.StatisticalMechanics.LatticeGas.equilibrium_exists
- FormalChem.StatisticalMechanics.LatticeGas.equilibrium_global
- FormalChem.StatisticalMechanics.LatticeGas.equilibrium_selfConsistent
- FormalChem.StatisticalMechanics.LatticeGas.condensation_jump
- FormalChem.StatisticalMechanics.LatticeGas.discontinuous_equilibrium
- FormalChem.StatisticalMechanics.LatticeGas.dimer_partition
- FormalChem.StatisticalMechanics.LatticeGas.dimer_numeric
- FormalChem.StatisticalMechanics.LatticeGas.unit_pressure_jump
- FormalChem.StatisticalMechanics.LatticeGas.modelAssumptions_nonempty
```

### `SA-M5-W34-MatchingPolynomial-v1`

```yaml
record_id: SA-M5-W34-MatchingPolynomial-v1
audit_kind: catalog_entry
entry_id: M5-W34-MatchingPolynomial
module: FormalChem/Structure/MatchingPolynomial.lean
watched_files:
- Chemlib/Foundations/PerronFrobenius.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/Structure/AdjacencySpectrum.lean
- Chemlib/Structure/MolecularGraph.lean
- Chemlib/Structure/SachsTheorem.lean
- FormalChem/Structure/MatchingPolynomial.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 086c7b7d619e1ad06ccfa0586fdeb0467392b0fa
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  gemini_4_neon: verified_faithful
  gpt_6_2_astra: verified_faithful
verdict: verified_faithful
audited_declarations_count: 20
audited_declarations:
- FormalChem.Structure.MatchingPolynomial.matchingCount_eq_edge_sets
- FormalChem.Structure.MatchingPolynomial.matchingCount_zero
- FormalChem.Structure.MatchingPolynomial.matchingCount_one
- FormalChem.Structure.MatchingPolynomial.matchingCount_eq_zero_of_lt
- FormalChem.Structure.MatchingPolynomial.matchingPoly_eq_sum
- FormalChem.Structure.MatchingPolynomial.matchingPoly_eq_of_matchingCounts
- FormalChem.Structure.MatchingPolynomial.matchingPoly_coeff_even
- FormalChem.Structure.MatchingPolynomial.matchingPoly_coeff_odd
- FormalChem.Structure.MatchingPolynomial.matchingPoly_natDegree
- FormalChem.Structure.MatchingPolynomial.matchingPoly_monic
- FormalChem.Structure.MatchingPolynomial.matchingPoly_eval_neg
- FormalChem.Structure.MatchingPolynomial.matchingPoly_eq_charPoly_of_isAcyclic
- FormalChem.Structure.MatchingPolynomial.matchingPoly_delete_edge
- FormalChem.Structure.MatchingPolynomial.matchingCount_delete_edge
- FormalChem.Structure.MatchingPolynomial.matchingPoly_delete_vertex
- FormalChem.Structure.MatchingPolynomial.matchingPoly_disjoint_union
- FormalChem.Structure.MatchingPolynomial.butane_matchingPoly
- FormalChem.Structure.MatchingPolynomial.triangle_matchingPoly
- FormalChem.Structure.MatchingPolynomial.triangle_matchingPoly_ne_charPoly
- FormalChem.Structure.MatchingPolynomial.isobutane_matchingPoly
```

### `SA-M5-W34-CoulsonFormula-v2`

```yaml
record_id: SA-M5-W34-CoulsonFormula-v2
audit_kind: catalog_entry
entry_id: M5-W34-CoulsonFormula
module: FormalChem/Structure/CoulsonFormula.lean
watched_files:
- Chemlib/Foundations/PerronFrobenius.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/Structure/AdjacencySpectrum.lean
- Chemlib/Structure/MolecularGraph.lean
- Chemlib/Structure/SachsTheorem.lean
- FormalChem/Structure/CoulsonFormula.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 895d2657a9fece609ddbc9538e61ad7b2027a695
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  gemini_4_neon: verified_faithful
  gpt_6_2_astra: verified_faithful
verdict: verified_faithful
audited_declarations_count: 36
audited_declarations:
- FormalChem.Structure.CoulsonFormula.scalar_coulson
- FormalChem.Structure.CoulsonFormula.det_eq_prod
- FormalChem.Structure.CoulsonFormula.one_le_det
- FormalChem.Structure.CoulsonFormula.integrable_log_det
- FormalChem.Structure.CoulsonFormula.matrix_coulson
- FormalChem.Structure.CoulsonFormula.graph_coulson
- FormalChem.Structure.CoulsonFormula.occupation_at_half_filling
- FormalChem.Structure.CoulsonFormula.half_filling_of_symmetric
- FormalChem.Structure.CoulsonFormula.occupied_energy_coulson
- FormalChem.Structure.CoulsonFormula.half_filling_of_bipartite
- FormalChem.Structure.CoulsonFormula.det_eq_normSq
- FormalChem.Structure.CoulsonFormula.imaginary_det_eq_evenSum
- FormalChem.Structure.CoulsonFormula.det_eq_evenSum_sq
- FormalChem.Structure.CoulsonFormula.forest_even_coefficients
- FormalChem.Structure.CoulsonFormula.forest_det
- FormalChem.Structure.CoulsonFormula.even_coulson
- FormalChem.Structure.CoulsonFormula.forest_coulson
- FormalChem.Structure.CoulsonFormula.even_coefficients_of_symmetric
- FormalChem.Structure.CoulsonFormula.symmetric_det
- FormalChem.Structure.CoulsonFormula.forest_absCoeff
- FormalChem.Structure.CoulsonFormula.energy_mono
- FormalChem.Structure.CoulsonFormula.energy_strictMono
- FormalChem.Structure.CoulsonFormula.forest_energy_mono
- FormalChem.Structure.CoulsonFormula.forest_energy_strictMono
- FormalChem.Structure.CoulsonFormula.star_four_charPoly
- FormalChem.Structure.CoulsonFormula.star_four_matchings
- FormalChem.Structure.CoulsonFormula.path_four_matchings
- FormalChem.Structure.CoulsonFormula.star_path_matching_order
- FormalChem.Structure.CoulsonFormula.star_energy_lt_path
- FormalChem.Structure.CoulsonFormula.star_four_roots
- FormalChem.Structure.CoulsonFormula.path_four_roots
- FormalChem.Structure.CoulsonFormula.ethylene_roots
- FormalChem.Structure.CoulsonFormula.star_four_energy
- FormalChem.Structure.CoulsonFormula.path_four_energy
- FormalChem.Structure.CoulsonFormula.ethylene_energy
- FormalChem.Structure.CoulsonFormula.modelAssumptions_nonempty
```

### `SA-M5-W34-DeDonderAffinity-v4`

```yaml
record_id: SA-M5-W34-DeDonderAffinity-v4
audit_kind: catalog_entry
entry_id: M5-W34-DeDonderAffinity
module: FormalChem/Thermodynamics/DeDonderAffinity.lean
watched_files:
- Chemlib/Thermodynamics/ChemicalEquilibrium.lean
- Chemlib/Thermodynamics/ClausiusInequality.lean
- Chemlib/Thermodynamics/EntropyProduction.lean
- Chemlib/Thermodynamics/GibbsHelmholtz.lean
- Chemlib/Thermodynamics/MaxwellRelations.lean
- FormalChem/Thermodynamics/DeDonderAffinity.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 4ce8dafb9fad8911cfc3489771ccb0750e7d786c
scope: v0.14.0 namespace migration dual-blind semantic audit refresh
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_faithful
  kimi_k3_1_pro: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  independent_of_author: true
  review_commit: 4ce8dafb9fad8911cfc3489771ccb0750e7d786c
audited_declarations_count: 16
audited_declarations:
- FormalChem.Thermodynamics.DeDonderAffinity.networkAffinity_eq_neg_transpose
- FormalChem.Thermodynamics.DeDonderAffinity.gibbs_extent_hasDerivAt
- FormalChem.Thermodynamics.DeDonderAffinity.affinity_mass_action
- FormalChem.Thermodynamics.DeDonderAffinity.affinity_zero_iff_quotient
- FormalChem.Thermodynamics.DeDonderAffinity.extent_equilibrium
- FormalChem.Thermodynamics.DeDonderAffinity.single_entropy_balance
- FormalChem.Thermodynamics.DeDonderAffinity.network_entropy_balance
- FormalChem.Thermodynamics.DeDonderAffinity.networkProduction_onsager
- FormalChem.Thermodynamics.DeDonderAffinity.rate_log_dissipation
- FormalChem.Thermodynamics.DeDonderAffinity.spontaneous_direction
- FormalChem.Thermodynamics.DeDonderAffinity.mass_action_production
- FormalChem.Thermodynamics.DeDonderAffinity.mass_action_network_nonneg
- FormalChem.Thermodynamics.DeDonderAffinity.gibbs_time_dissipation
- FormalChem.Thermodynamics.DeDonderAffinity.coupling_criterion
- FormalChem.Thermodynamics.DeDonderAffinity.reversible_isomerization
- FormalChem.Thermodynamics.DeDonderAffinity.atp_driven_conversion
```

### `SA-M5-W34-RuleSchemes-v1`

```yaml
record_id: SA-M5-W34-RuleSchemes-v1
audit_kind: catalog_entry
entry_id: M5-W34-RuleSchemes
module: FormalChem/Composition/RuleSchemes.lean
watched_files:
- Chemlib/Composition/PetriNet.lean
- Chemlib/Composition/TInvariants.lean
- Chemlib/Kinetics/MassAction.lean
- Chemlib/Kinetics/Network.lean
- Chemlib/Meta/SimpSets.lean
- FormalChem/Composition/RuleSchemes.lean
- FormalChem/Composition/StochasticPetri.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 086c7b7d619e1ad06ccfa0586fdeb0467392b0fa
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  gemini_4_neon: verified_with_caveats
  gpt_6_2_astra: verified_faithful
verdict: verified_with_caveats
audited_declarations_count: 28
audited_declarations:
- FormalChem.Composition.RuleSchemes.product_outside
- FormalChem.Composition.RuleSchemes.rewrite_commutes
- FormalChem.Composition.RuleSchemes.reachable_isLeast
- FormalChem.Composition.RuleSchemes.reachable_eq_finite
- FormalChem.Composition.RuleSchemes.reachable_iff_derivation
- FormalChem.Composition.RuleSchemes.action_coefficient
- FormalChem.Composition.RuleSchemes.step_iff_positive_action
- FormalChem.Composition.RuleSchemes.action_mul
- FormalChem.Composition.RuleSchemes.basis_product
- FormalChem.Composition.RuleSchemes.rule_mul_assoc
- FormalChem.Composition.RuleSchemes.represent_atom
- FormalChem.Composition.RuleSchemes.represent_mul
- FormalChem.Composition.RuleSchemes.instance_count
- FormalChem.Composition.RuleSchemes.embedding_symmetry_factor
- FormalChem.Composition.RuleSchemes.instance_activity
- FormalChem.Composition.RuleSchemes.dimer_bond
- FormalChem.Composition.RuleSchemes.dimer_first_overlap_not_admissible
- FormalChem.Composition.RuleSchemes.dimer_reachability
- FormalChem.Composition.RuleSchemes.dimer_reachable_count
- FormalChem.Composition.RuleSchemes.dimer_embedding_count
- FormalChem.Composition.RuleSchemes.dimer_matches_proper
- FormalChem.Composition.RuleSchemes.dimer_instance_count
- FormalChem.Composition.RuleSchemes.dimer_activity
- FormalChem.Composition.RuleSchemes.kinase_admissible
- FormalChem.Composition.RuleSchemes.kinase_overlaps
- FormalChem.Composition.RuleSchemes.kinase_square
- FormalChem.Composition.RuleSchemes.dimer_composition
- FormalChem.Composition.RuleSchemes.dimer_symmetry
```

### `SA-M5-W34-MarkovComposition-v2`

```yaml
record_id: SA-M5-W34-MarkovComposition-v2
audit_kind: catalog_entry
entry_id: M5-W34-MarkovComposition
module: FormalChem/Composition/MarkovComposition.lean
watched_files:
- Chemlib/Composition/OpenNetworks.lean
- Chemlib/Composition/SignalFlowGraphs.lean
- Chemlib/Composition/StoichiometricMonoid.lean
- Chemlib/Composition/SymmetricMonoidalNetworks.lean
- Chemlib/Composition/WiringDiagrams.lean
- Chemlib/Dynamics/DetailedBalance.lean
- Chemlib/Dynamics/Flow.lean
- Chemlib/Dynamics/LinearSystems.lean
- Chemlib/Foundations/PerronFrobenius.lean
- Chemlib/Foundations/Stoichiometry.lean
- Chemlib/Kinetics/MassAction.lean
- Chemlib/Kinetics/Network.lean
- Chemlib/Meta/SimpSets.lean
- FormalChem/Composition/HypergraphCategory.lean
- FormalChem/Composition/MarkovComposition.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 2daef48a034343800102bc2acd1a542f838e4ffb
scope: v0.15.0 chemlib migration (SignalFlowGraphs) and full-module dual-blind semantic audit
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_with_caveats
  kimi_k3_1_pro: verified_with_caveats
verdict: verified_with_caveats
caveats:
- Models finite-state time-independent real continuous-time generators whose open-system semantics records steady-state boundary
  populations and signed currents as a linear relation rather than transient evolution.
- Reversibility and dissipation results require an explicitly supplied strictly positive reference weight satisfying pairwise
  detailed balance; probability normalization, nonnegativity, and irreducibility are not imposed.
provenance:
  independent_of_author: true
  review_commit: 2daef48a034343800102bc2acd1a542f838e4ffb
audited_declarations_count: 31
audited_declarations:
- FormalChem.Composition.MarkovComposition.diagonal_rate
- FormalChem.Composition.MarkovComposition.transport_entry
- FormalChem.Composition.MarkovComposition.identify
- FormalChem.Composition.MarkovComposition.glue_unique
- FormalChem.Composition.MarkovComposition.serial_action
- FormalChem.Composition.MarkovComposition.parallel_action
- FormalChem.Composition.MarkovComposition.parallel_generator
- FormalChem.Composition.MarkovComposition.steady_iff
- FormalChem.Composition.MarkovComposition.serial_steady_iff
- FormalChem.Composition.MarkovComposition.steady_glue_unique
- FormalChem.Composition.MarkovComposition.closed_equilibrium_iff
- FormalChem.Composition.MarkovComposition.mem_blackBox
- FormalChem.Composition.MarkovComposition.blackBox_serial
- FormalChem.Composition.MarkovComposition.blackBox_identity
- FormalChem.Composition.MarkovComposition.parallel_steady_iff
- FormalChem.Composition.MarkovComposition.blackBox_parallel
- FormalChem.Composition.MarkovComposition.serial_detailed_balance
- FormalChem.Composition.MarkovComposition.blackBox_reciprocity
- FormalChem.Composition.MarkovComposition.blackBox_dissipation
- FormalChem.Composition.MarkovComposition.iso_matrix
- FormalChem.Composition.MarkovComposition.iso_wiring
- FormalChem.Composition.MarkovComposition.wiring_serial
- FormalChem.Composition.MarkovComposition.wiring_parallel
- FormalChem.Composition.MarkovComposition.blackBox_iso
- FormalChem.Composition.MarkovComposition.composite_boundary_laws
- FormalChem.Composition.MarkovComposition.Example.edge_reversible
- FormalChem.Composition.MarkovComposition.Example.chain_reversible
- FormalChem.Composition.MarkovComposition.Example.chain_generator
- FormalChem.Composition.MarkovComposition.Example.chain_equilibrium
- FormalChem.Composition.MarkovComposition.Example.normalized_chain_equilibrium
- FormalChem.Composition.MarkovComposition.Example.chain_blackBox
```

### `SA-M5-W35-Autocatalysis-v1`

```yaml
record_id: SA-M5-W35-Autocatalysis-v1
audit_kind: catalog_entry
entry_id: M5-W35-Autocatalysis
module: FormalChem/Kinetics/Autocatalysis.lean
watched_files:
- Chemlib/Dynamics/DetailedBalance.lean
- Chemlib/Dynamics/Flow.lean
- Chemlib/Dynamics/LinearSystems.lean
- Chemlib/Dynamics/ScalarFlows.lean
- Chemlib/Foundations/PerronFrobenius.lean
- Chemlib/Kinetics/ArrheniusLaw.lean
- Chemlib/Kinetics/FirstOrderRateLaws.lean
- Chemlib/Kinetics/MassAction.lean
- Chemlib/Kinetics/Network.lean
- Chemlib/Kinetics/RelaxationStability.lean
- Chemlib/Kinetics/ReversibleFirstOrder.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/StatisticalMechanics/Equipartition.lean
- FormalChem/Kinetics/Autocatalysis.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 086c7b7d619e1ad06ccfa0586fdeb0467392b0fa
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  gemini_4_neon: verified_faithful
  gpt_6_2_astra: verified_faithful
verdict: verified_faithful
audited_declarations_count: 38
audited_declarations:
- FormalChem.Kinetics.Autocatalysis.product_hasDerivAt
- FormalChem.Kinetics.Autocatalysis.product_bounds
- FormalChem.Kinetics.Autocatalysis.product_initial
- FormalChem.Kinetics.Autocatalysis.batch_balance
- FormalChem.Kinetics.Autocatalysis.product_limits
- FormalChem.Kinetics.Autocatalysis.product_strictMono
- FormalChem.Kinetics.Autocatalysis.product_inflection
- FormalChem.Kinetics.Autocatalysis.product_sigmoidal
- FormalChem.Kinetics.Autocatalysis.fold_order
- FormalChem.Kinetics.Autocatalysis.field_hasDerivAt
- FormalChem.Kinetics.Autocatalysis.stationary_slopes
- FormalChem.Kinetics.Autocatalysis.hysteresis_width
- FormalChem.Kinetics.Autocatalysis.fold_factorizations
- FormalChem.Kinetics.Autocatalysis.extinction_pos_iff
- FormalChem.Kinetics.Autocatalysis.extinction_eq_zero_iff
- FormalChem.Kinetics.Autocatalysis.extinction_neg_iff
- FormalChem.Kinetics.Autocatalysis.positive_steady_state
- FormalChem.Kinetics.Autocatalysis.branch_monotonicity
- FormalChem.Kinetics.Autocatalysis.branch_separation
- FormalChem.Kinetics.Autocatalysis.three_steady_states
- FormalChem.Kinetics.Autocatalysis.unique_steady_state
- FormalChem.Kinetics.Autocatalysis.steady_state_linearization
- FormalChem.Kinetics.Autocatalysis.stability_signs
- FormalChem.Kinetics.Autocatalysis.stability_of_equilibrium
- FormalChem.Kinetics.Autocatalysis.three_steady_states_stability
- FormalChem.Kinetics.Autocatalysis.basin_convergence
- FormalChem.Kinetics.Autocatalysis.sweep_equilibria
- FormalChem.Kinetics.Autocatalysis.sweep_separation
- FormalChem.Kinetics.Autocatalysis.branches_continuous
- FormalChem.Kinetics.Autocatalysis.ignition_jump
- FormalChem.Kinetics.Autocatalysis.extinction_jump
- FormalChem.Kinetics.Autocatalysis.positive_feed_hysteresis
- FormalChem.Kinetics.Autocatalysis.example_folds
- FormalChem.Kinetics.Autocatalysis.example_steady_states
- FormalChem.Kinetics.Autocatalysis.positiveFeed_folds
- FormalChem.Kinetics.Autocatalysis.positiveFeed_steady_states
- FormalChem.Kinetics.Autocatalysis.positiveFeed_stability
- FormalChem.Kinetics.Autocatalysis.positiveFeed_jumps
```

### `SA-M5-W35-SensitivityControl-v1`

```yaml
record_id: SA-M5-W35-SensitivityControl-v1
audit_kind: catalog_entry
entry_id: M5-W35-SensitivityControl
module: FormalChem/Kinetics/SensitivityControl.lean
watched_files:
- Chemlib/Dynamics/DetailedBalance.lean
- Chemlib/Dynamics/Flow.lean
- Chemlib/Dynamics/LinearSystems.lean
- Chemlib/Foundations/PerronFrobenius.lean
- Chemlib/Kinetics/ArrheniusLaw.lean
- Chemlib/Kinetics/FirstOrderRateLaws.lean
- Chemlib/Kinetics/MassAction.lean
- Chemlib/Kinetics/Network.lean
- Chemlib/Kinetics/RelaxationStability.lean
- Chemlib/Kinetics/ReversibleFirstOrder.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/StatisticalMechanics/Equipartition.lean
- FormalChem/Kinetics/SensitivityControl.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 086c7b7d619e1ad06ccfa0586fdeb0467392b0fa
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  gemini_4_neon: verified_faithful
  gpt_6_2_astra: verified_faithful
verdict: verified_faithful
audited_declarations_count: 24
audited_declarations:
- FormalChem.Kinetics.SensitivityControl.jacobian_det_ne_zero
- FormalChem.Kinetics.SensitivityControl.rates_strictDeriv
- FormalChem.Kinetics.SensitivityControl.concentration_reference
- FormalChem.Kinetics.SensitivityControl.flux_chain_rule
- FormalChem.Kinetics.SensitivityControl.steady_flux_balance
- FormalChem.Kinetics.SensitivityControl.concentration_sensitivity_identity
- FormalChem.Kinetics.SensitivityControl.flux_sensitivity_identity
- FormalChem.Kinetics.SensitivityControl.fluxControl_normalized_derivative
- FormalChem.Kinetics.SensitivityControl.concentrationControl_normalized_derivative
- FormalChem.Kinetics.SensitivityControl.elasticity_normalized_derivative
- FormalChem.Kinetics.SensitivityControl.branch_scaling
- FormalChem.Kinetics.SensitivityControl.flux_control_summation
- FormalChem.Kinetics.SensitivityControl.concentration_control_summation
- FormalChem.Kinetics.SensitivityControl.unbranched_flux_summation
- FormalChem.Kinetics.SensitivityControl.flux_control_connectivity
- FormalChem.Kinetics.SensitivityControl.concentration_control_connectivity
- FormalChem.Kinetics.SensitivityControl.TwoEnzyme.equilibrium_iff
- FormalChem.Kinetics.SensitivityControl.TwoEnzyme.stable
- FormalChem.Kinetics.SensitivityControl.TwoEnzyme.steady_state
- FormalChem.Kinetics.SensitivityControl.TwoEnzyme.local_closed_forms
- FormalChem.Kinetics.SensitivityControl.TwoEnzyme.elasticities
- FormalChem.Kinetics.SensitivityControl.TwoEnzyme.control_identities
- FormalChem.Kinetics.SensitivityControl.TwoEnzyme.controls
- FormalChem.Kinetics.SensitivityControl.modelAssumptions_nonempty
```

### `SA-M5-W35-NonequilibriumWork-v4`

```yaml
record_id: SA-M5-W35-NonequilibriumWork-v4
audit_kind: catalog_entry
entry_id: M5-W35-NonequilibriumWork
module: FormalChem/StatisticalMechanics/NonequilibriumWork.lean
watched_files:
- Chemlib/Foundations/Premises.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/StatisticalMechanics/BoltzmannGibbs.lean
- Chemlib/StatisticalMechanics/BrownianLangevin.lean
- Chemlib/StatisticalMechanics/RandomWalkDiffusion.lean
- FormalChem/StatisticalMechanics/KuboLinearResponse.lean
- FormalChem/StatisticalMechanics/NonequilibriumWork.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 6197494bc4f8f7d0c61b9090180d719767f46f8c
scope: v0.13.0 namespace migration / transitive dependency refresh after chemlib v0.13.0 promotion
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_with_caveats
  kimi_k3_1_pro: verified_faithful
verdict: verified_with_caveats
caveats:
- Isolated classical protocol represented by a measure-preserving Liouville map between endpoint phase spaces with an involutive
  momentum reversal.
- The reverse experiment starts in the final canonical ensemble with reversed momenta at both ends of the inverse flow.
- Work is positive for energy supplied to the system, and the second law follows with an integrability hypothesis on the work.
provenance:
  independent_of_author: true
  review_commit: 6197494bc4f8f7d0c61b9090180d719767f46f8c
audited_declarations_count: 47
audited_declarations:
- FormalChem.StatisticalMechanics.NonequilibriumWork.Canonical.measurable_density
- FormalChem.StatisticalMechanics.NonequilibriumWork.Canonical.density_pos
- FormalChem.StatisticalMechanics.NonequilibriumWork.Canonical.density_integral
- FormalChem.StatisticalMechanics.NonequilibriumWork.Canonical.integral_law
- FormalChem.StatisticalMechanics.NonequilibriumWork.reverse_liouville
- FormalChem.StatisticalMechanics.NonequilibriumWork.measurable_work
- FormalChem.StatisticalMechanics.NonequilibriumWork.measurable_reverseWork
- FormalChem.StatisticalMechanics.NonequilibriumWork.work_antisymmetry
- FormalChem.StatisticalMechanics.NonequilibriumWork.exp_freeEnergy
- FormalChem.StatisticalMechanics.NonequilibriumWork.jarzynski_partition
- FormalChem.StatisticalMechanics.NonequilibriumWork.jarzynski
- FormalChem.StatisticalMechanics.NonequilibriumWork.crooks
- FormalChem.StatisticalMechanics.NonequilibriumWork.jarzynski_of_crooks
- FormalChem.StatisticalMechanics.NonequilibriumWork.crooks_pushforward
- FormalChem.StatisticalMechanics.NonequilibriumWork.crooks_density_ratio
- FormalChem.StatisticalMechanics.NonequilibriumWork.crooks_work_density
- FormalChem.StatisticalMechanics.NonequilibriumWork.crooks_continuous_density
- FormalChem.StatisticalMechanics.NonequilibriumWork.second_law
- FormalChem.StatisticalMechanics.NonequilibriumWork.dissipated_work_nonneg
- FormalChem.StatisticalMechanics.NonequilibriumWork.second_law_eq_iff
- FormalChem.StatisticalMechanics.NonequilibriumWork.violation_tail
- FormalChem.StatisticalMechanics.NonequilibriumWork.gaussian_freeEnergy
- FormalChem.StatisticalMechanics.NonequilibriumWork.gaussian_dissipation
- FormalChem.StatisticalMechanics.NonequilibriumWork.crooks_atom_ratio
- FormalChem.StatisticalMechanics.NonequilibriumWork.FiniteProtocol.integral_paths
- FormalChem.StatisticalMechanics.NonequilibriumWork.FiniteProtocol.forward_expectation
- FormalChem.StatisticalMechanics.NonequilibriumWork.FiniteProtocol.reverse_expectation
- FormalChem.StatisticalMechanics.NonequilibriumWork.FiniteProtocol.exponential_work
- FormalChem.StatisticalMechanics.NonequilibriumWork.FiniteProtocol.mean_work_bound
- FormalChem.StatisticalMechanics.NonequilibriumWork.FiniteProtocol.histogram_ratio
- FormalChem.StatisticalMechanics.NonequilibriumWork.TranslatingTrap.trap_partition
- FormalChem.StatisticalMechanics.NonequilibriumWork.TranslatingTrap.canonical_law
- FormalChem.StatisticalMechanics.NonequilibriumWork.TranslatingTrap.freeEnergy_difference
- FormalChem.StatisticalMechanics.NonequilibriumWork.TranslatingTrap.quench_work
- FormalChem.StatisticalMechanics.NonequilibriumWork.TranslatingTrap.forward_work_law
- FormalChem.StatisticalMechanics.NonequilibriumWork.TranslatingTrap.reflected_work_law
- FormalChem.StatisticalMechanics.NonequilibriumWork.TranslatingTrap.mean_work
- FormalChem.StatisticalMechanics.NonequilibriumWork.TranslatingTrap.mean_work_pos
- FormalChem.StatisticalMechanics.NonequilibriumWork.TranslatingTrap.work_variance
- FormalChem.StatisticalMechanics.NonequilibriumWork.TranslatingTrap.exponential_work
- FormalChem.StatisticalMechanics.NonequilibriumWork.TranslatingTrap.density_ratio
- FormalChem.StatisticalMechanics.NonequilibriumWork.TranslatingTrap.freeFlight_hamilton_equations
- FormalChem.StatisticalMechanics.NonequilibriumWork.TranslatingTrap.freeFlight_liouville
- FormalChem.StatisticalMechanics.NonequilibriumWork.TranslatingTrap.release_exponential_work
- FormalChem.StatisticalMechanics.NonequilibriumWork.TranslatingTrap.modelAssumptions_nonempty
- FormalChem.StatisticalMechanics.NonequilibriumWork.FiniteProtocol.modelAssumptions_nonempty
- FormalChem.StatisticalMechanics.NonequilibriumWork.modelAssumptions_nonempty
```

### `SA-M5-W35-StereoisomerCounting-v7`

```yaml
record_id: SA-M5-W35-StereoisomerCounting-v7
audit_kind: catalog_entry
entry_id: M5-W35-StereoisomerCounting
module: FormalChem/Structure/StereoisomerCounting.lean
watched_files:
- Chemlib/Meta/SimpSets.lean
- Chemlib/Structure/AutomorphismActions.lean
- Chemlib/Structure/BurnsideOrbits.lean
- Chemlib/Structure/MolecularGraph.lean
- Chemlib/Structure/PointGroupOperations.lean
- Chemlib/Structure/PolyaEnumeration.lean
- Chemlib/Structure/TetrahedralChirality.lean
- FormalChem/Structure/ChiralityCriterion.lean
- FormalChem/Structure/Stereochemistry.lean
- FormalChem/Structure/StereoisomerCounting.lean
- lake-manifest.json
- lean-toolchain
audited_commit: b58e04087527bee6f3e9248cf8ca8c0cd644cf44
scope: v0.16.0 upstream promotion (PointGroupOperations) and full-module dual-blind semantic audit
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_with_caveats
  kimi_k3_1_pro: verified_with_caveats
verdict: verified_with_caveats
caveats:
- Ligand sites are rigid vertices of ideal regular tetrahedra or octahedra with interchangeable monodentate ligand types;
  chelation, geometric distortions, and internal ligand structure are not represented.
- Rotation-orbit totals count enantiomers separately while full-symmetry totals count each enantiomeric pair once; fluxional
  rearrangements, energetic stability, and absolute configuration labels are outside the model.
provenance:
  independent_of_author: true
  review_commit: b58e04087527bee6f3e9248cf8ca8c0cd644cf44
audited_declarations_count: 29
audited_declarations:
- FormalChem.Structure.StereoisomerCounting.mirror_fibre
- FormalChem.Structure.StereoisomerCounting.mirror_eq_iff
- FormalChem.Structure.StereoisomerCounting.mirror_multiplicity
- FormalChem.Structure.StereoisomerCounting.orbit_decomposition
- FormalChem.Structure.StereoisomerCounting.stereoisomer_counts
- FormalChem.Structure.StereoisomerCounting.improper_burnside
- FormalChem.Structure.StereoisomerCounting.chiral_stereoisomer_count
- FormalChem.Structure.StereoisomerCounting.spatial_model
- FormalChem.Structure.StereoisomerCounting.tetrahedral_achiral_iff
- FormalChem.Structure.StereoisomerCounting.octahedral_determinant
- FormalChem.Structure.StereoisomerCounting.octahedral_conjugacy
- FormalChem.Structure.StereoisomerCounting.group_orders
- FormalChem.Structure.StereoisomerCounting.octRotationGroup_characterization
- FormalChem.Structure.StereoisomerCounting.octRotationGroup_order
- FormalChem.Structure.StereoisomerCounting.rotation_indices
- FormalChem.Structure.StereoisomerCounting.tetra_rotation_index
- FormalChem.Structure.StereoisomerCounting.tetra_full_index
- FormalChem.Structure.StereoisomerCounting.oct_rotation_index
- FormalChem.Structure.StereoisomerCounting.oct_full_index
- FormalChem.Structure.StereoisomerCounting.tetra_reflection_index
- FormalChem.Structure.StereoisomerCounting.composition_coefficient
- FormalChem.Structure.StereoisomerCounting.tetrahedral_compositions
- FormalChem.Structure.StereoisomerCounting.octahedral_binary
- FormalChem.Structure.StereoisomerCounting.octahedral_multiligand
- FormalChem.Structure.StereoisomerCounting.tetrahedral_spatial_fibre
- FormalChem.Structure.StereoisomerCounting.octahedral_all_cis_pair
- FormalChem.Structure.StereoisomerCounting.tetrahedral_palette
- FormalChem.Structure.StereoisomerCounting.octahedral_binary_geometry
- FormalChem.Structure.StereoisomerCounting.octahedral_binary_total
```

### `SA-M5-W34-PassiveNetworks-v2`

```yaml
record_id: SA-M5-W34-PassiveNetworks-v2
audit_kind: catalog_entry
entry_id: M5-W34-PassiveNetworks
module: FormalChem/Composition/PassiveNetworks.lean
watched_files:
- Chemlib/Composition/SignalFlowGraphs.lean
- Chemlib/Composition/WiringDiagrams.lean
- FormalChem/Composition/GraphicalLinearAlgebra.lean
- FormalChem/Composition/PassiveNetworks.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 2daef48a034343800102bc2acd1a542f838e4ffb
scope: v0.15.0 transitive dependency (SignalFlowGraphs) and full-module dual-blind semantic audit
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_with_caveats
  kimi_k3_1_pro: verified_with_caveats
verdict: verified_with_caveats
caveats:
- Models finite linear time-invariant resistive or positive-semidefinite Gram networks and single-frequency sinusoidal steady-state
  series RL networks using RMS phasors; capacitors, nonlinear/time-varying elements, and transient or broadband response are
  outside scope.
- Internal potentials may be nonunique on floating internal components while boundary currents stay unique; the 1-Lipschitz
  Dirichlet contraction holds for real resistive networks and is explicitly shown to fail for feasible single-frequency AC
  states.
provenance:
  independent_of_author: true
  review_commit: 2daef48a034343800102bc2acd1a542f838e4ffb
audited_declarations_count: 81
audited_declarations:
- FormalChem.Composition.PassiveNetworks.Network.power_nonneg
- FormalChem.Composition.PassiveNetworks.Network.green
- FormalChem.Composition.PassiveNetworks.Network.extension_kcl
- FormalChem.Composition.PassiveNetworks.Network.power_difference
- FormalChem.Composition.PassiveNetworks.Network.kcl_iff_minimizes
- FormalChem.Composition.PassiveNetworks.Network.response_symmetric
- FormalChem.Composition.PassiveNetworks.Network.boundary_current_unique
- FormalChem.Composition.PassiveNetworks.Network.boundary_power
- FormalChem.Composition.PassiveNetworks.Network.response_psd
- FormalChem.Composition.PassiveNetworks.Network.dirichlet_minimum
- FormalChem.Composition.PassiveNetworks.Network.mem_behavior
- FormalChem.Composition.PassiveNetworks.Network.behavior_passive
- FormalChem.Composition.PassiveNetworks.Network.behavior_isotropic
- FormalChem.Composition.PassiveNetworks.Network.behavior_lagrangian
- FormalChem.Composition.PassiveNetworks.Network.response_schur
- FormalChem.Composition.PassiveNetworks.ResistorGraph.weighted_drop
- FormalChem.Composition.PassiveNetworks.ResistorGraph.laplacian_entry
- FormalChem.Composition.PassiveNetworks.ResistorGraph.laplacian_diag
- FormalChem.Composition.PassiveNetworks.ResistorGraph.laplacian_offdiag
- FormalChem.Composition.PassiveNetworks.ResistorGraph.drop_split
- FormalChem.Composition.PassiveNetworks.ResistorGraph.dissipation
- FormalChem.Composition.PassiveNetworks.ResistorGraph.laplacian_power
- FormalChem.Composition.PassiveNetworks.ResistorGraph.laplacian_currents
- FormalChem.Composition.PassiveNetworks.ResistorGraph.response_contraction
- FormalChem.Composition.PassiveNetworks.rl_admittance_real
- FormalChem.Composition.PassiveNetworks.rl_passive
- FormalChem.Composition.PassiveNetworks.rl_phasor_power
- FormalChem.Composition.PassiveNetworks.RLGraph.green
- FormalChem.Composition.PassiveNetworks.RLGraph.boundary_work
- FormalChem.Composition.PassiveNetworks.RLGraph.active_power
- FormalChem.Composition.PassiveNetworks.RLGraph.joule_dissipation
- FormalChem.Composition.PassiveNetworks.RLGraph.passive
- FormalChem.Composition.PassiveNetworks.RLGraph.stationary
- FormalChem.Composition.PassiveNetworks.RLGraph.shared_port_dissipation
- FormalChem.Composition.PassiveNetworks.RLGraph.existsUnique_extension
- FormalChem.Composition.PassiveNetworks.series_impedance
- FormalChem.Composition.PassiveNetworks.series_active_power
- FormalChem.Composition.PassiveNetworks.mixed_phase_witness
- FormalChem.Composition.PassiveNetworks.RLGraph.idealInductor_unit_voltage
- FormalChem.Composition.PassiveNetworks.RLGraph.seriesPair_solution
- FormalChem.Composition.PassiveNetworks.RLGraph.complexSymplectic_apply
- FormalChem.Composition.PassiveNetworks.RLGraph.ComplexSelfOrthogonal.finrank_eq
- FormalChem.Composition.PassiveNetworks.RLGraph.mem_behavior
- FormalChem.Composition.PassiveNetworks.RLGraph.behavior_selfOrthogonal
- FormalChem.Composition.PassiveNetworks.RLGraph.behavior_lagrangian
- FormalChem.Composition.PassiveNetworks.RLGraph.behavior_passive
- FormalChem.Composition.PassiveNetworks.RLGraph.mem_composedBehavior
- FormalChem.Composition.PassiveNetworks.RLGraph.composedBehavior_lagrangian
- FormalChem.Composition.PassiveNetworks.RLGraph.composedBehavior_power
- FormalChem.Composition.PassiveNetworks.RLGraph.composedBehavior_passive
- FormalChem.Composition.PassiveNetworks.RLGraph.kcl_zero_reactance
- FormalChem.Composition.PassiveNetworks.RLGraph.idealInductor_behavior
- FormalChem.Composition.PassiveNetworks.RLGraph.idealInductor_lossless
- FormalChem.Composition.PassiveNetworks.RLGraph.threePortStar_abs_counterexample
- FormalChem.Composition.PassiveNetworks.RLGraph.threePortStar_not_contractive
- FormalChem.Composition.PassiveNetworks.Circuit.blackBox_exact
- FormalChem.Composition.PassiveNetworks.Circuit.blackBox_wire
- FormalChem.Composition.PassiveNetworks.Circuit.blackBox_swap
- FormalChem.Composition.PassiveNetworks.Circuit.blackBox_series
- FormalChem.Composition.PassiveNetworks.Circuit.blackBox_tensor
- FormalChem.Composition.PassiveNetworks.Circuit.power_balance
- FormalChem.Composition.PassiveNetworks.Circuit.blackBox_passive
- FormalChem.Composition.PassiveNetworks.Circuit.series_dissipation
- FormalChem.Composition.PassiveNetworks.Circuit.blackBox_selfOrthogonal
- FormalChem.Composition.PassiveNetworks.SelfOrthogonal.finrank_eq
- FormalChem.Composition.PassiveNetworks.Circuit.blackBox_lagrangian
- FormalChem.Composition.PassiveNetworks.blackBox_respects
- FormalChem.Composition.PassiveNetworks.CircuitCat.blackBoxQuot_id
- FormalChem.Composition.PassiveNetworks.CircuitCat.blackBoxQuot_comp
- FormalChem.Composition.PassiveNetworks.CircuitCat.blackBoxQuot_tensor
- FormalChem.Composition.PassiveNetworks.CircuitCat.blackBoxQuot_braiding
- FormalChem.Composition.PassiveNetworks.CircuitCat.image_lagrangian_passive
- FormalChem.Composition.PassiveNetworks.CircuitCat.image_passive
- FormalChem.Composition.PassiveNetworks.Examples.parallelDevice_law
- FormalChem.Composition.PassiveNetworks.Examples.parallelDevice_power
- FormalChem.Composition.PassiveNetworks.Examples.resistor_law
- FormalChem.Composition.PassiveNetworks.Examples.series_resistance
- FormalChem.Composition.PassiveNetworks.Examples.parallel_resistance
- FormalChem.Composition.PassiveNetworks.Examples.rl_dirichlet
- FormalChem.Composition.PassiveNetworks.Examples.series_joule
- FormalChem.Composition.PassiveNetworks.Examples.rl_series_witness
```

### `SA-M5-W35-JahnTeller-v3`

```yaml
record_id: SA-M5-W35-JahnTeller-v3
audit_kind: catalog_entry
entry_id: M5-W35-JahnTeller
module: FormalChem/QuantumChemistry/JahnTeller.lean
watched_files:
- Chemlib/Meta/SimpSets.lean
- Chemlib/QuantumChemistry/AngularMomentum.lean
- Chemlib/QuantumChemistry/PerturbationSeries.lean
- Chemlib/QuantumChemistry/SpinHalf.lean
- Chemlib/Structure/AutomorphismActions.lean
- Chemlib/Structure/BurnsideOrbits.lean
- Chemlib/Structure/MolecularGraph.lean
- Chemlib/Structure/PointGroupOperations.lean
- FormalChem/OrganicAndInorganic/JahnTellerTheorem.lean
- FormalChem/QuantumChemistry/DegeneratePerturbation.lean
- FormalChem/QuantumChemistry/JahnTeller.lean
- FormalChem/Structure/CharacterTables.lean
- lake-manifest.json
- lean-toolchain
audited_commit: de75f6e50398d0b103a240736233c4b238979d8b
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_with_caveats
  deepseek_v4_1_flash: verified_with_caveats
verdict: verified_with_caveats
caveats:
- Linear harmonic spin-free vibronic model; jahn_teller_instability assumes an active nonzero Hermitian vibronic derivative
  because symmetry guarantees only a nonzero allowed coupling space.
- General free-orbit selection assumes a faithful nonabelian point group, noncollinear geometry, and an absolutely irreducible
  orbital block (AX4 handled separately); linear-molecule Renner-Teller splitting enters quadratically.
provenance:
  independent_of_author: true
  generating_model_family: gpt
  review_commit: de75f6e50398d0b103a240736233c4b238979d8b
audited_declarations_count: 99
audited_declarations:
- FormalChem.QuantumChemistry.JahnTeller.tensor_character_split
- FormalChem.QuantumChemistry.JahnTeller.symmetric_square_character
- FormalChem.QuantumChemistry.JahnTeller.symmetric_square_dimension
- FormalChem.QuantumChemistry.JahnTeller.coupling_multiplicity
- FormalChem.QuantumChemistry.JahnTeller.symmetric_square_multiplicity
- FormalChem.QuantumChemistry.JahnTeller.symmetry_allowed_iff
- FormalChem.QuantumChemistry.JahnTeller.nontotal_conjugation_trace
- FormalChem.QuantumChemistry.JahnTeller.nontotal_trace_zero
- FormalChem.QuantumChemistry.JahnTeller.nontotal_displacement_lowers_symmetry
- FormalChem.QuantumChemistry.JahnTeller.invariant_tensor_iff_scalar
- FormalChem.QuantumChemistry.JahnTeller.totally_symmetric_multiplicity
- FormalChem.QuantumChemistry.JahnTeller.c3v_symmetric_square
- FormalChem.QuantumChemistry.JahnTeller.c3v_coupling_multiplicities
- FormalChem.QuantumChemistry.JahnTeller.c3v_planar_coupling
- FormalChem.QuantumChemistry.JahnTeller.branch_derivative
- FormalChem.QuantumChemistry.JahnTeller.projected_branches
- FormalChem.QuantumChemistry.JahnTeller.positive_ray_descent
- FormalChem.QuantumChemistry.JahnTeller.secular_slope
- FormalChem.QuantumChemistry.JahnTeller.adapted_row_slope
- FormalChem.QuantumChemistry.JahnTeller.strict_splitting
- FormalChem.QuantumChemistry.JahnTeller.harmonic_instability
- FormalChem.QuantumChemistry.JahnTeller.traceless_dimension
- FormalChem.QuantumChemistry.JahnTeller.splitting_channel_iff
- FormalChem.QuantumChemistry.JahnTeller.vibrational_selection
- FormalChem.QuantumChemistry.JahnTeller.jahn_teller_instability
- FormalChem.QuantumChemistry.JahnTeller.orbital_block_properties
- FormalChem.QuantumChemistry.JahnTeller.real_displacement_ray
- FormalChem.QuantumChemistry.JahnTeller.doublet_covariance
- FormalChem.QuantumChemistry.JahnTeller.doublet_eigenvalues
- FormalChem.QuantumChemistry.JahnTeller.doublet_cone
- FormalChem.QuantumChemistry.JahnTeller.doublet_trough
- FormalChem.QuantumChemistry.JahnTeller.linear_bend_parity
- FormalChem.QuantumChemistry.JahnTeller.FreeOrbit.noncommuting_of_degenerate
- FormalChem.QuantumChemistry.JahnTeller.FreeOrbit.rigid_multiplicities
- FormalChem.QuantumChemistry.JahnTeller.FreeOrbit.regular_site_embedding
- FormalChem.QuantumChemistry.JahnTeller.FreeOrbit.regular_cartesian_embedding
- FormalChem.QuantumChemistry.JahnTeller.FreeOrbit.regular_cartesian_character
- FormalChem.QuantumChemistry.JahnTeller.FreeOrbit.cartesian_multiplicity
- FormalChem.QuantumChemistry.JahnTeller.FreeOrbit.vibrational_character
- FormalChem.QuantumChemistry.JahnTeller.FreeOrbit.vibrational_multiplicity
- FormalChem.QuantumChemistry.JahnTeller.FreeOrbit.geometry_selection
- FormalChem.QuantumChemistry.JahnTeller.FreeOrbit.real_geometry_selection
- FormalChem.QuantumChemistry.JahnTeller.Triangle.equilateral_nonlinear
- FormalChem.QuantumChemistry.JahnTeller.Triangle.spatial_permutation
- FormalChem.QuantumChemistry.JahnTeller.Triangle.cartesian_action
- FormalChem.QuantumChemistry.JahnTeller.Triangle.rigid_independent
- FormalChem.QuantumChemistry.JahnTeller.Triangle.internal_dimension
- FormalChem.QuantumChemistry.JahnTeller.Triangle.shape_equivariant
- FormalChem.QuantumChemistry.JahnTeller.Triangle.internal_invariant
- FormalChem.QuantumChemistry.JahnTeller.Triangle.internal_iff_orthogonal
- FormalChem.QuantumChemistry.JahnTeller.Triangle.rigid_actions
- FormalChem.QuantumChemistry.JahnTeller.Triangle.displacement_characters
- FormalChem.QuantumChemistry.JahnTeller.Triangle.internal_character
- FormalChem.QuantumChemistry.JahnTeller.Triangle.mode_dimensions
- FormalChem.QuantumChemistry.JahnTeller.Triangle.internal_normal_coordinates
- FormalChem.QuantumChemistry.JahnTeller.Triangle.breathing_radial
- FormalChem.QuantumChemistry.JahnTeller.Triangle.breathing_fixed
- FormalChem.QuantumChemistry.JahnTeller.Triangle.doublet_invariant
- FormalChem.QuantumChemistry.JahnTeller.Triangle.active_multiplicities
- FormalChem.QuantumChemistry.JahnTeller.Triangle.geometry_selection
- FormalChem.QuantumChemistry.JahnTeller.Triangle.real_internal_iff
- FormalChem.QuantumChemistry.JahnTeller.Triangle.nonlinear_instability
- FormalChem.QuantumChemistry.JahnTeller.OrbitStabilizer.permutation_character
- FormalChem.QuantumChemistry.JahnTeller.OrbitStabilizer.orbit_induced_character
- FormalChem.QuantumChemistry.JahnTeller.OrbitStabilizer.orbit_reciprocity
- FormalChem.QuantumChemistry.JahnTeller.OrbitStabilizer.single_orbit
- FormalChem.QuantumChemistry.JahnTeller.OrbitStabilizer.vibration_multiplicity
- FormalChem.QuantumChemistry.JahnTeller.RealDoublet.operator_coordinates
- FormalChem.QuantumChemistry.JahnTeller.RealDoublet.split_of_nonzero
- FormalChem.QuantumChemistry.JahnTeller.RealDoublet.equivariant_displacement
- FormalChem.QuantumChemistry.JahnTeller.RealDoublet.conjugate_pair_direction
- FormalChem.QuantumChemistry.JahnTeller.RealDoublet.conjugate_pair_splitting
- FormalChem.QuantumChemistry.JahnTeller.RealDoublet.cyclic_order
- FormalChem.QuantumChemistry.JahnTeller.RealDoublet.cyclic_real_irreducible
- FormalChem.QuantumChemistry.JahnTeller.RealDoublet.complexification_action
- FormalChem.QuantumChemistry.JahnTeller.RealDoublet.cyclic_complex_decomposition
- FormalChem.QuantumChemistry.JahnTeller.RealDoublet.cyclic_coupling_covariant
- FormalChem.QuantumChemistry.JahnTeller.RealDoublet.cyclic_internal_splitting
- FormalChem.QuantumChemistry.JahnTeller.Tetrahedral.orthogonal
- FormalChem.QuantumChemistry.JahnTeller.Tetrahedral.position_covariant
- FormalChem.QuantumChemistry.JahnTeller.Tetrahedral.nonlinear
- FormalChem.QuantumChemistry.JahnTeller.Tetrahedral.stabilizer_orders
- FormalChem.QuantumChemistry.JahnTeller.Tetrahedral.no_free_orbit
- FormalChem.QuantumChemistry.JahnTeller.Tetrahedral.faithful
- FormalChem.QuantumChemistry.JahnTeller.Tetrahedral.regular_vertices
- FormalChem.QuantumChemistry.JahnTeller.Tetrahedral.full_vertex_symmetry
- FormalChem.QuantumChemistry.JahnTeller.Tetrahedral.vibration_decomposition
- FormalChem.QuantumChemistry.JahnTeller.Tetrahedral.symmetric_square_decomposition
- FormalChem.QuantumChemistry.JahnTeller.Tetrahedral.doublet_irreducible
- FormalChem.QuantumChemistry.JahnTeller.Tetrahedral.polar_irreducible
- FormalChem.QuantumChemistry.JahnTeller.Tetrahedral.active_embeddings
- FormalChem.QuantumChemistry.JahnTeller.Tetrahedral.real_dimensions
- FormalChem.QuantumChemistry.JahnTeller.Tetrahedral.internalMode_injective
- FormalChem.QuantumChemistry.JahnTeller.Tetrahedral.strain_covariant
- FormalChem.QuantumChemistry.JahnTeller.Tetrahedral.internalMode_equivariant
- FormalChem.QuantumChemistry.JahnTeller.Tetrahedral.derivative_covariant
- FormalChem.QuantumChemistry.JahnTeller.Tetrahedral.internal_splitting
- FormalChem.QuantumChemistry.JahnTeller.Tetrahedral.real_vibration_decomposition
- FormalChem.QuantumChemistry.JahnTeller.modelAssumptions_nonempty
```

### `SA-M5-W36-CenterManifold-v2`

```yaml
record_id: SA-M5-W36-CenterManifold-v2
audit_kind: catalog_entry
entry_id: M5-W36-CenterManifold
module: FormalChem/Dynamics/CenterManifold.lean
watched_files:
- Chemlib/Dynamics/Flow.lean
- Chemlib/Dynamics/LaSalle.lean
- Chemlib/Dynamics/LinearSystems.lean
- Chemlib/Kinetics/MassAction.lean
- Chemlib/Kinetics/Network.lean
- Chemlib/Meta/SimpSets.lean
- FormalChem/Dynamics/CenterManifold.lean
- FormalChem/Dynamics/HartmanGrobman.lean
- FormalChem/Dynamics/StableManifold.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 4585da219a7cefe9033811e30604c1cccb4ef924
scope: v0.12.0 namespace migration / transitive dependency refresh after chemlib v0.12.0 promotion and Stereochemistry deduplication
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_with_caveats
  kimi_k3_1_pro: verified_faithful
verdict: verified_with_caveats
caveats:
- The graph transform acts on the backward time-one map of a cutoff flow whose normal block expands in backward time.
- Local invariant graphs can differ, so the selected graph is the one with bounded backward normal orbits.
- Carr's estimate holds on a small closed ball where the trial graph has small derivative.
provenance:
  independent_of_author: true
  review_commit: 4585da219a7cefe9033811e30604c1cccb4ef924
audited_declarations_count: 37
audited_declarations:
- FormalChem.Dynamics.CenterManifold.exists_centerGraph
- FormalChem.Dynamics.CenterManifold.firstOrder_agreement
- FormalChem.Dynamics.CenterManifold.reducedFlow_solves
- FormalChem.Dynamics.CenterManifold.exponential_attraction
- FormalChem.Dynamics.CenterManifold.tracking
- FormalChem.Dynamics.CenterManifold.reduction
- FormalChem.Dynamics.CenterManifold.carr_approximation
- FormalChem.Dynamics.CenterManifold.ode_centerManifold
- FormalChem.Dynamics.CenterManifold.flatGraph_smooth
- FormalChem.Dynamics.CenterManifold.flatGraph_equation
- FormalChem.Dynamics.CenterManifold.planarOrbit_solves
- FormalChem.Dynamics.CenterManifold.flatGraph_invariant
- FormalChem.Dynamics.CenterManifold.flatGraph_two_sided_invariant
- FormalChem.Dynamics.CenterManifold.flatGraph_distinct
- FormalChem.Dynamics.CenterManifold.reflected_graph_fails
- FormalChem.Dynamics.CenterManifold.quadratic_residual
- FormalChem.Dynamics.CenterManifold.quadratic_reduction
- FormalChem.Dynamics.CenterManifold.triangular_approximation
- FormalChem.Dynamics.CenterManifold.triangularOrbit_solves
- FormalChem.Dynamics.CenterManifold.triangular_escape
- FormalChem.Dynamics.CenterManifold.center_positive_multiplier
- FormalChem.Dynamics.CenterManifold.asymptoticallyStable_reduction
- FormalChem.Dynamics.CenterManifold.local_cutoff_pullback
- FormalChem.Dynamics.CenterManifold.linearExample_centerManifold
- FormalChem.Dynamics.CenterManifold.flatVelocity_flat
- FormalChem.Dynamics.CenterManifold.leadingOrder_halfAxis
- FormalChem.Dynamics.CenterManifold.leadingOrder_stability
- FormalChem.Dynamics.CenterManifold.carr_finiteDeterminacy
- FormalChem.Dynamics.CenterManifold.quadratic_solution_escape
- FormalChem.Dynamics.CenterManifold.quadratic_firstExit
- FormalChem.Dynamics.CenterManifold.quadratic_instability
- FormalChem.Dynamics.CenterManifold.quadratic_escape_continuation
- FormalChem.Dynamics.CenterManifold.flatVelocity_counterexample
- FormalChem.Dynamics.CenterManifold.threeBlock_linearization
- FormalChem.Dynamics.CenterManifold.threeBlock_centerManifold
- FormalChem.Dynamics.CenterManifold.threeBlock_cutoff_pullback
- FormalChem.Dynamics.CenterManifold.modelAssumptions_nonempty
```

### `SA-M5-W36-CoupledCluster-v1`

```yaml
record_id: SA-M5-W36-CoupledCluster-v1
audit_kind: catalog_entry
entry_id: M5-W36-CoupledCluster
module: FormalChem/QuantumChemistry/CoupledCluster.lean
watched_files:
- Chemlib/QuantumChemistry/AngularMomentum.lean
- Chemlib/QuantumChemistry/BrillouinTheorem.lean
- Chemlib/QuantumChemistry/DeterminantExpansion.lean
- Chemlib/QuantumChemistry/PerturbationSeries.lean
- Chemlib/QuantumChemistry/SlaterDeterminant.lean
- Chemlib/QuantumChemistry/SpinHalf.lean
- Chemlib/QuantumChemistry/VariationalPrinciple.lean
- FormalChem/ComputationalChemistry/CoupledClusterExponential.lean
- FormalChem/QuantumChemistry/CoupledCluster.lean
- FormalChem/QuantumChemistry/MollerPlesset.lean
- FormalChem/QuantumChemistry/SecondQuantization.lean
- FormalChem/QuantumChemistry/SlaterCondonRules.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 086c7b7d619e1ad06ccfa0586fdeb0467392b0fa
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  gemini_4_neon: verified_faithful
  gpt_6_2_astra: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 35
audited_declarations:
- FormalChem.QuantumChemistry.CoupledCluster.nilpotent_cluster
- FormalChem.QuantumChemistry.CoupledCluster.finite_exponential
- FormalChem.QuantumChemistry.CoupledCluster.exponential_inverse
- FormalChem.QuantumChemistry.CoupledCluster.adjoint_reference
- FormalChem.QuantumChemistry.CoupledCluster.intermediate_normalization
- FormalChem.QuantumChemistry.CoupledCluster.norm_strict
- FormalChem.QuantumChemistry.CoupledCluster.exact_bch
- FormalChem.QuantumChemistry.CoupledCluster.eigenstate_iff_projected
- FormalChem.QuantumChemistry.CoupledCluster.eigenstate_energy
- FormalChem.QuantumChemistry.CoupledCluster.two_body_bch
- FormalChem.QuantumChemistry.CoupledCluster.similarity_linear_coefficient
- FormalChem.QuantumChemistry.CoupledCluster.first_order_amplitudes
- FormalChem.QuantumChemistry.CoupledCluster.second_order_correlation
- FormalChem.QuantumChemistry.CoupledCluster.formal_mp2
- FormalChem.QuantumChemistry.CoupledCluster.disjoint_commute
- FormalChem.QuantumChemistry.CoupledCluster.product_exponential
- FormalChem.QuantumChemistry.CoupledCluster.fragment_separation
- FormalChem.QuantumChemistry.CoupledCluster.fragment_truncation
- FormalChem.QuantumChemistry.CoupledCluster.fragment_projected_solution
- FormalChem.QuantumChemistry.CoupledCluster.additive_correlation
- FormalChem.QuantumChemistry.CoupledCluster.size_extensivity
- FormalChem.QuantumChemistry.CoupledCluster.pair_root_properties
- FormalChem.QuantumChemistry.CoupledCluster.pair_ci_ground
- FormalChem.QuantumChemistry.CoupledCluster.cid_is_compression
- FormalChem.QuantumChemistry.CoupledCluster.pair_cluster_restriction
- FormalChem.QuantumChemistry.CoupledCluster.pair_ccd_dimer
- FormalChem.QuantumChemistry.CoupledCluster.cid_strictly_above_ccd
- FormalChem.QuantumChemistry.CoupledCluster.pair_dimer_ground
- FormalChem.QuantumChemistry.CoupledCluster.pair_ccd_monomer
- FormalChem.QuantumChemistry.CoupledCluster.cisd_retained_space
- FormalChem.QuantumChemistry.CoupledCluster.cisd_size_failure
- FormalChem.QuantumChemistry.CoupledCluster.modelAssumptions_nonempty
- FormalChem.QuantumChemistry.CoupledCluster.perturbationModelAssumptions_nonempty
- FormalChem.QuantumChemistry.CoupledCluster.fragmentSolutionAssumptions_nonempty
- FormalChem.QuantumChemistry.CoupledCluster.pairModelAssumptions_nonempty
```

### `SA-M5-W36-HyperfineStructure-v1`

```yaml
record_id: SA-M5-W36-HyperfineStructure-v1
audit_kind: catalog_entry
entry_id: M5-W36-HyperfineStructure
module: FormalChem/SpectroscopyAndPhotochemistry/HyperfineStructure.lean
watched_files:
- Chemlib/QuantumChemistry/AngularMomentum.lean
- Chemlib/QuantumChemistry/SpinHalf.lean
- Chemlib/SpectroscopyAndPhotochemistry/KoopmansIonization.lean
- Chemlib/SpectroscopyAndPhotochemistry/TermSymbols.lean
- FormalChem/QuantumChemistry/ClebschGordan.lean
- FormalChem/QuantumChemistry/WignerEckart.lean
- FormalChem/SpectroscopyAndPhotochemistry/HyperfineStructure.lean
- FormalChem/SpectroscopyAndPhotochemistry/ZeemanEffect.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 086c7b7d619e1ad06ccfa0586fdeb0467392b0fa
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  gemini_4_neon: verified_faithful
  gpt_6_2_astra: verified_faithful
verdict: verified_faithful
audited_declarations_count: 27
audited_declarations:
- FormalChem.SpectroscopyAndPhotochemistry.HyperfineStructure.mem_allowedTwoF
- FormalChem.SpectroscopyAndPhotochemistry.HyperfineStructure.card_allowedTwoF
- FormalChem.SpectroscopyAndPhotochemistry.HyperfineStructure.allowed_iff_channel
- FormalChem.SpectroscopyAndPhotochemistry.HyperfineStructure.dimension_sum
- FormalChem.SpectroscopyAndPhotochemistry.HyperfineStructure.coupled_multiplets
- FormalChem.SpectroscopyAndPhotochemistry.HyperfineStructure.lande_interval
- FormalChem.SpectroscopyAndPhotochemistry.HyperfineStructure.lande_interval_ratio
- FormalChem.SpectroscopyAndPhotochemistry.HyperfineStructure.normalized_interval
- FormalChem.SpectroscopyAndPhotochemistry.HyperfineStructure.quadrupole_breaks_interval_rule
- FormalChem.SpectroscopyAndPhotochemistry.HyperfineStructure.dipole_center_of_gravity
- FormalChem.SpectroscopyAndPhotochemistry.HyperfineStructure.quadrupole_center_of_gravity
- FormalChem.SpectroscopyAndPhotochemistry.HyperfineStructure.spins_commute
- FormalChem.SpectroscopyAndPhotochemistry.HyperfineStructure.total_casimir_expansion
- FormalChem.SpectroscopyAndPhotochemistry.HyperfineStructure.spin_dot_from_casimirs
- FormalChem.SpectroscopyAndPhotochemistry.HyperfineStructure.spin_dot_eigenvalue
- FormalChem.SpectroscopyAndPhotochemistry.HyperfineStructure.dipole_hamiltonian_eigenvalue
- FormalChem.SpectroscopyAndPhotochemistry.HyperfineStructure.hyperfine_lande_projection
- FormalChem.SpectroscopyAndPhotochemistry.HyperfineStructure.weak_field_spacing
- FormalChem.SpectroscopyAndPhotochemistry.HyperfineStructure.nuclear_intertwining
- FormalChem.SpectroscopyAndPhotochemistry.HyperfineStructure.uncoupled_fixed_sector
- FormalChem.SpectroscopyAndPhotochemistry.HyperfineStructure.nuclear_selection
- FormalChem.SpectroscopyAndPhotochemistry.HyperfineStructure.electric_dipole_selection
- FormalChem.SpectroscopyAndPhotochemistry.HyperfineStructure.hydrogen_ground
- FormalChem.SpectroscopyAndPhotochemistry.HyperfineStructure.sodium_intervals
- FormalChem.SpectroscopyAndPhotochemistry.HyperfineStructure.sodium_hyperfine_lande
- FormalChem.SpectroscopyAndPhotochemistry.HyperfineStructure.sodium_quadrupole
- FormalChem.SpectroscopyAndPhotochemistry.HyperfineStructure.modelAssumptions_nonempty
```

### `SA-M5-W36-TwoPhotonAbsorption-v2`

```yaml
record_id: SA-M5-W36-TwoPhotonAbsorption-v2
audit_kind: catalog_entry
entry_id: M5-W36-TwoPhotonAbsorption
module: FormalChem/SpectroscopyAndPhotochemistry/TwoPhotonAbsorption.lean
watched_files:
- Chemlib/Foundations/Premises.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/SpectroscopyAndPhotochemistry/EinsteinCoefficients.lean
- Chemlib/StatisticalMechanics/BoltzmannGibbs.lean
- Chemlib/StatisticalMechanics/HarmonicOscillatorEnsemble.lean
- FormalChem/SpectroscopyAndPhotochemistry/FermiGoldenRule.lean
- FormalChem/SpectroscopyAndPhotochemistry/TwoLevelRabi.lean
- FormalChem/SpectroscopyAndPhotochemistry/TwoPhotonAbsorption.lean
- lake-manifest.json
- lean-toolchain
audited_commit: d619f4c214b7f965dafdaea574a49d9c2761f45c
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_with_caveats
  gpt_6_3_astra: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 36
audited_declarations:
- FormalChem.SpectroscopyAndPhotochemistry.TwoPhotonAbsorption.kernel_off_resonance
- FormalChem.SpectroscopyAndPhotochemistry.TwoPhotonAbsorption.kernel_resonance
- FormalChem.SpectroscopyAndPhotochemistry.TwoPhotonAbsorption.ordered_integral
- FormalChem.SpectroscopyAndPhotochemistry.TwoPhotonAbsorption.ModelAssumptions.dyson_eq
- FormalChem.SpectroscopyAndPhotochemistry.TwoPhotonAbsorption.ModelAssumptions.transient_div_time_bound
- FormalChem.SpectroscopyAndPhotochemistry.TwoPhotonAbsorption.ModelAssumptions.transient_div_time_limit
- FormalChem.SpectroscopyAndPhotochemistry.TwoPhotonAbsorption.dyson_rate_limit
- FormalChem.SpectroscopyAndPhotochemistry.TwoPhotonAbsorption.two_color_dyson
- FormalChem.SpectroscopyAndPhotochemistry.TwoPhotonAbsorption.two_color_rate_limit
- FormalChem.SpectroscopyAndPhotochemistry.TwoPhotonAbsorption.identical_color_reduction
- FormalChem.SpectroscopyAndPhotochemistry.TwoPhotonAbsorption.BeamAssumptions.field_rate
- FormalChem.SpectroscopyAndPhotochemistry.TwoPhotonAbsorption.BeamAssumptions.quadratic_scaling
- FormalChem.SpectroscopyAndPhotochemistry.TwoPhotonAbsorption.BeamAssumptions.rate_positive
- FormalChem.SpectroscopyAndPhotochemistry.TwoPhotonAbsorption.BeamAssumptions.rate_strictMono
- FormalChem.SpectroscopyAndPhotochemistry.TwoPhotonAbsorption.BeamAssumptions.rate_eq_flux_squared
- FormalChem.SpectroscopyAndPhotochemistry.TwoPhotonAbsorption.BeamAssumptions.one_photon_field_rate
- FormalChem.SpectroscopyAndPhotochemistry.TwoPhotonAbsorption.BeamAssumptions.linear_scaling
- FormalChem.SpectroscopyAndPhotochemistry.TwoPhotonAbsorption.BeamAssumptions.ratio_scaling
- FormalChem.SpectroscopyAndPhotochemistry.TwoPhotonAbsorption.monochromatic_rate_limit
- FormalChem.SpectroscopyAndPhotochemistry.TwoPhotonAbsorption.parity_eigenvector
- FormalChem.SpectroscopyAndPhotochemistry.TwoPhotonAbsorption.parity_involution
- FormalChem.SpectroscopyAndPhotochemistry.TwoPhotonAbsorption.parity_selfadjoint
- FormalChem.SpectroscopyAndPhotochemistry.TwoPhotonAbsorption.parity_unitary
- FormalChem.SpectroscopyAndPhotochemistry.TwoPhotonAbsorption.ParityAssumptions.one_photon_forbidden
- FormalChem.SpectroscopyAndPhotochemistry.TwoPhotonAbsorption.ParityAssumptions.path_selection
- FormalChem.SpectroscopyAndPhotochemistry.TwoPhotonAbsorption.ParityAssumptions.two_photon_forbidden
- FormalChem.SpectroscopyAndPhotochemistry.TwoPhotonAbsorption.ThreeLevelAssumptions.allowed_transition
- FormalChem.SpectroscopyAndPhotochemistry.TwoPhotonAbsorption.ThreeLevelAssumptions.three_level_witness
- FormalChem.SpectroscopyAndPhotochemistry.TwoPhotonAbsorption.modelAssumptions_nonempty
- FormalChem.SpectroscopyAndPhotochemistry.TwoPhotonAbsorption.bandAssumptions_nonempty
- FormalChem.SpectroscopyAndPhotochemistry.TwoPhotonAbsorption.secondColorAssumptions_nonempty
- FormalChem.SpectroscopyAndPhotochemistry.TwoPhotonAbsorption.twoColorBandAssumptions_nonempty
- FormalChem.SpectroscopyAndPhotochemistry.TwoPhotonAbsorption.beamAssumptions_nonempty
- FormalChem.SpectroscopyAndPhotochemistry.TwoPhotonAbsorption.parityAssumptions_nonempty
- FormalChem.SpectroscopyAndPhotochemistry.TwoPhotonAbsorption.nontrivial_bandAssumptions_witness
- FormalChem.SpectroscopyAndPhotochemistry.TwoPhotonAbsorption.nontrivial_twoColorBandAssumptions_witness
```

### `SA-M5-W36-TreeIsomorphism-v2`

```yaml
record_id: SA-M5-W36-TreeIsomorphism-v2
audit_kind: catalog_entry
entry_id: M5-W36-TreeIsomorphism
module: FormalChem/Structure/TreeIsomorphism.lean
watched_files:
- Chemlib/Meta/SimpSets.lean
- Chemlib/Structure/DegreeSequences.lean
- Chemlib/Structure/MolecularGraph.lean
- FormalChem/Structure/CanonicalLabelling.lean
- FormalChem/Structure/ColourRefinement.lean
- FormalChem/Structure/TreeIsomorphism.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 895d2657a9fece609ddbc9538e61ad7b2027a695
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  gemini_4_neon: verified_with_caveats
  gpt_6_2_astra: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 30
audited_declarations:
- FormalChem.Structure.TreeIsomorphism.parse_canonString
- FormalChem.Structure.TreeIsomorphism.canonString_prefix_free
- FormalChem.Structure.TreeIsomorphism.rootedIso_iff_canonString
- FormalChem.Structure.TreeIsomorphism.canonString_length
- FormalChem.Structure.TreeIsomorphism.avoid_iff_reachable_induce
- FormalChem.Structure.TreeIsomorphism.isCentroid_iff
- FormalChem.Structure.TreeIsomorphism.centroid_exists
- FormalChem.Structure.TreeIsomorphism.centroids_adjacent
- FormalChem.Structure.TreeIsomorphism.centroid_card
- FormalChem.Structure.TreeIsomorphism.centroid_edge_halves
- FormalChem.Structure.TreeIsomorphism.centroid_edge_components
- FormalChem.Structure.TreeIsomorphism.centroid_iso
- FormalChem.Structure.TreeIsomorphism.centroids_map
- FormalChem.Structure.TreeIsomorphism.Pointed.iso_iff_rootedIso
- FormalChem.Structure.TreeIsomorphism.centroid_iff_minimizes
- FormalChem.Structure.TreeIsomorphism.rootAt_size
- FormalChem.Structure.TreeIsomorphism.rootAt_iso_iff
- FormalChem.Structure.TreeIsomorphism.unrootedCanon_attained
- FormalChem.Structure.TreeIsomorphism.labelledTreeIso_iff_unrootedCanon
- FormalChem.Structure.TreeIsomorphism.refinement_of_equal_words
- FormalChem.Structure.TreeIsomorphism.butane_isobutane_distinguished
- FormalChem.Structure.TreeIsomorphism.butane_reindexing
- FormalChem.Structure.TreeIsomorphism.Radix.sortTuples_spec
- FormalChem.Structure.TreeIsomorphism.Radix.tupleSteps_bound
- FormalChem.Structure.TreeIsomorphism.AHU.levelRanks_spec
- FormalChem.Structure.TreeIsomorphism.AHU.rootIDs_eq_iff
- FormalChem.Structure.TreeIsomorphism.AHU.canonicalWord_eq
- FormalChem.Structure.TreeIsomorphism.AHU.childRankEntries_eq
- FormalChem.Structure.TreeIsomorphism.AHU.canonicalWordWithSteps_correct
- FormalChem.Structure.TreeIsomorphism.AHU.ahuSteps_linear
```

### `SA-M5-W37-SandEquation-v5`

```yaml
record_id: SA-M5-W37-SandEquation-v5
audit_kind: catalog_entry
entry_id: M5-W37-SandEquation
module: FormalChem/Electrochemistry/SandEquation.lean
watched_files:
- Chemlib/ChemicalEngineering/FickDiffusion.lean
- Chemlib/ChemicalEngineering/HagenPoiseuille.lean
- Chemlib/ChemicalEngineering/Transport.lean
- Chemlib/Electrochemistry/ElectrochemicalPotential.lean
- Chemlib/Electrochemistry/LimitingCurrent.lean
- Chemlib/Electrochemistry/NernstPlanck.lean
- Chemlib/EnvironmentalAndGeochemistry/ContaminantTransport.lean
- Chemlib/EnvironmentalAndGeochemistry/DarcyFlow.lean
- Chemlib/Foundations/Premises.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/Thermodynamics/ChemicalEquilibrium.lean
- Chemlib/Thermodynamics/ChemicalPotential.lean
- Chemlib/Thermodynamics/GibbsHelmholtz.lean
- Chemlib/Thermodynamics/MaxwellRelations.lean
- FormalChem/Electrochemistry/CottrellResponse.lean
- FormalChem/Electrochemistry/SandEquation.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 2daef48a034343800102bc2acd1a542f838e4ffb
scope: v0.15.0 transitive dependency (ContaminantTransport) and full-module dual-blind semantic audit
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_with_caveats
  kimi_k3_1_pro: verified_with_caveats
verdict: verified_with_caveats
caveats:
- Models constant-current chronopotentiometry with semi-infinite one-dimensional planar Fickian diffusion of a single electroactive
  species at constant diffusivity; migration, convection, double-layer charging, homogeneous reactions, finite-domain confinement,
  and secondary processes are excluded.
- Physical single-species validity ends at the Sand transition time where surface concentration vanishes uniquely; negative
  surface concentrations afterward are only the analytical continuation.
provenance:
  independent_of_author: true
  review_commit: 2daef48a034343800102bc2acd1a542f838e4ffb
audited_declarations_count: 22
audited_declarations:
- FormalChem.Electrochemistry.SandEquation.concentration_eq
- FormalChem.Electrochemistry.SandEquation.concentration_time_zero
- FormalChem.Electrochemistry.SandEquation.concentration_bulk
- FormalChem.Electrochemistry.SandEquation.concentration_initial
- FormalChem.Electrochemistry.SandEquation.concentration_hasDerivAt_space
- FormalChem.Electrochemistry.SandEquation.gradient_eq_cottrell_depletion
- FormalChem.Electrochemistry.SandEquation.surface_flux
- FormalChem.Electrochemistry.SandEquation.diffusion_equation
- FormalChem.Electrochemistry.SandEquation.concentration_surface
- FormalChem.Electrochemistry.SandEquation.transitionTime_pos
- FormalChem.Electrochemistry.SandEquation.sand_product
- FormalChem.Electrochemistry.SandEquation.sand_total_current
- FormalChem.Electrochemistry.SandEquation.sand_product_independent
- FormalChem.Electrochemistry.SandEquation.identify_concentration_diffusivity
- FormalChem.Electrochemistry.SandEquation.transitionTime_scaling
- FormalChem.Electrochemistry.SandEquation.sand_cottrell_ratio
- FormalChem.Electrochemistry.SandEquation.surface_strictAntiOn
- FormalChem.Electrochemistry.SandEquation.surface_at_transition
- FormalChem.Electrochemistry.SandEquation.surface_pos_before
- FormalChem.Electrochemistry.SandEquation.surface_neg_after
- FormalChem.Electrochemistry.SandEquation.surface_zero_iff
- FormalChem.Electrochemistry.SandEquation.worked_example
```

### `SA-M5-W37-ThomasFermi-v1`

```yaml
record_id: SA-M5-W37-ThomasFermi-v1
audit_kind: catalog_entry
entry_id: M5-W37-ThomasFermi
module: FormalChem/QuantumChemistry/ThomasFermi.lean
watched_files:
- Chemlib/QuantumChemistry/AngularMomentum.lean
- Chemlib/QuantumChemistry/PerturbationSeries.lean
- Chemlib/QuantumChemistry/SpinHalf.lean
- FormalChem/QuantumChemistry/CoordinateScaling.lean
- FormalChem/QuantumChemistry/ThomasFermi.lean
- FormalChem/QuantumChemistry/VirialTheorem.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 086c7b7d619e1ad06ccfa0586fdeb0467392b0fa
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  gemini_4_neon: verified_faithful
  gpt_6_2_astra: verified_faithful
verdict: verified_faithful
audited_declarations_count: 35
audited_declarations:
- FormalChem.QuantumChemistry.ThomasFermi.kineticCoefficient_pos
- FormalChem.QuantumChemistry.ThomasFermi.fermiSphere_density
- FormalChem.QuantumChemistry.ThomasFermi.fermiSphere_kinetic
- FormalChem.QuantumChemistry.ThomasFermi.kinetic_nonneg
- FormalChem.QuantumChemistry.ThomasFermi.kinetic_scale
- FormalChem.QuantumChemistry.ThomasFermi.potential_scale
- FormalChem.QuantumChemistry.ThomasFermi.energy_scale
- FormalChem.QuantumChemistry.ThomasFermi.stationary_virial
- FormalChem.QuantumChemistry.ThomasFermi.minimizer_stationary
- FormalChem.QuantumChemistry.ThomasFermi.optimal_scale
- FormalChem.QuantumChemistry.ThomasFermi.power_strictConvex
- FormalChem.QuantumChemistry.ThomasFermi.kinetic_strictConvex
- FormalChem.QuantumChemistry.ThomasFermi.hartree_line
- FormalChem.QuantumChemistry.ThomasFermi.gaussian_mass
- FormalChem.QuantumChemistry.ThomasFermi.hartree_nonneg
- FormalChem.QuantumChemistry.ThomasFermi.energy_strictConvex
- FormalChem.QuantumChemistry.ThomasFermi.minimizer_unique_on
- FormalChem.QuantumChemistry.ThomasFermi.atomic_mass
- FormalChem.QuantumChemistry.ThomasFermi.atomic_energy
- FormalChem.QuantumChemistry.ThomasFermi.atomic_groundEnergy
- FormalChem.QuantumChemistry.ThomasFermi.firstVariation
- FormalChem.QuantumChemistry.ThomasFermi.variational_inequality
- FormalChem.QuantumChemistry.ThomasFermi.eulerLagrange
- FormalChem.QuantumChemistry.ThomasFermi.density_formula_iff
- FormalChem.QuantumChemistry.ThomasFermi.gaussian_kinetic
- FormalChem.QuantumChemistry.ThomasFermi.gaussian_nuclear
- FormalChem.QuantumChemistry.ThomasFermi.gaussian_hartree
- FormalChem.QuantumChemistry.ThomasFermi.gaussian_trial
- FormalChem.QuantumChemistry.ThomasFermi.atomic_mem_finiteDensities
- FormalChem.QuantumChemistry.ThomasFermi.gaussian_mem_finiteDensities
- FormalChem.QuantumChemistry.ThomasFermi.atomic_scaling
- FormalChem.QuantumChemistry.ThomasFermi.minimizer_equation
- FormalChem.QuantumChemistry.ThomasFermi.minimizer_unique
- FormalChem.QuantumChemistry.ThomasFermi.minimizer_virial
- FormalChem.QuantumChemistry.ThomasFermi.occupied_variation
```

### `SA-M5-W37-HosoyaIndex-v1`

```yaml
record_id: SA-M5-W37-HosoyaIndex-v1
audit_kind: catalog_entry
entry_id: M5-W37-HosoyaIndex
module: FormalChem/Structure/HosoyaIndex.lean
watched_files:
- Chemlib/Foundations/PerronFrobenius.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/Structure/AdjacencySpectrum.lean
- Chemlib/Structure/MolecularGraph.lean
- Chemlib/Structure/SachsTheorem.lean
- FormalChem/Structure/HosoyaIndex.lean
- FormalChem/Structure/MatchingPolynomial.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 086c7b7d619e1ad06ccfa0586fdeb0467392b0fa
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  gemini_4_neon: verified_faithful
  gpt_6_2_astra: verified_faithful
verdict: verified_faithful
audited_declarations_count: 21
audited_declarations:
- FormalChem.Structure.HosoyaIndex.hosoyaIndex_eq_sum_matchingCount
- FormalChem.Structure.HosoyaIndex.matchingGeneratingPoly_eval_one
- FormalChem.Structure.HosoyaIndex.card_edges_add_one_le
- FormalChem.Structure.HosoyaIndex.one_le_hosoyaIndex
- FormalChem.Structure.HosoyaIndex.hosoyaIndex_bot
- FormalChem.Structure.HosoyaIndex.hosoyaIndex_eq_one_iff
- FormalChem.Structure.HosoyaIndex.hosoyaIndex_iso
- FormalChem.Structure.HosoyaIndex.matchingPoly_eval_I
- FormalChem.Structure.HosoyaIndex.hosoyaIndex_delete_edge
- FormalChem.Structure.HosoyaIndex.hosoyaIndex_delete_vertex
- FormalChem.Structure.HosoyaIndex.hosoyaIndex_leaf
- FormalChem.Structure.HosoyaIndex.hosoyaIndex_disjoint_union
- FormalChem.Structure.HosoyaIndex.hosoyaIndex_connectedComponents
- FormalChem.Structure.HosoyaIndex.hosoyaIndex_path
- FormalChem.Structure.HosoyaIndex.hosoyaIndex_cycle
- FormalChem.Structure.HosoyaIndex.hosoyaIndex_star
- FormalChem.Structure.HosoyaIndex.hosoyaIndex_le_fib_of_isAcyclic
- FormalChem.Structure.HosoyaIndex.hosoyaIndex_tree_bounds
- FormalChem.Structure.HosoyaIndex.hosoyaIndex_star_lt_path
- FormalChem.Structure.HosoyaIndex.butane_isomers
- FormalChem.Structure.HosoyaIndex.pentane_isomers
```

### `SA-M5-W37-GruneisenExpansion-v3`

```yaml
record_id: SA-M5-W37-GruneisenExpansion-v3
audit_kind: catalog_entry
entry_id: M5-W37-GruneisenExpansion
module: FormalChem/MaterialsAndSolidState/GruneisenExpansion.lean
watched_files:
- Chemlib/Foundations/Premises.lean
- Chemlib/Foundations/Units.lean
- Chemlib/MaterialsAndSolidState/DulongPetit.lean
- Chemlib/MaterialsAndSolidState/EinsteinHeatCapacity.lean
- Chemlib/Meta/Attributes.lean
- Chemlib/Meta/DimEq.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/StatisticalMechanics/BoltzmannGibbs.lean
- Chemlib/StatisticalMechanics/Equipartition.lean
- Chemlib/StatisticalMechanics/HarmonicOscillatorEnsemble.lean
- Chemlib/StatisticalMechanics/MicrocanonicalEnsemble.lean
- Chemlib/Thermodynamics/HeatCapacityRelations.lean
- Chemlib/Thermodynamics/MaxwellRelations.lean
- FormalChem/MaterialsAndSolidState/DebyeHeatCapacity.lean
- FormalChem/MaterialsAndSolidState/GruneisenExpansion.lean
- FormalChem/StatisticalMechanics/DebyeModel.lean
- FormalChem/StatisticalMechanics/EinsteinSolid.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 6197494bc4f8f7d0c61b9090180d719767f46f8c
scope: v0.13.0 namespace migration / transitive dependency refresh after chemlib v0.13.0 promotion
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_with_caveats
  kimi_k3_1_pro: verified_faithful
verdict: verified_with_caveats
caveats:
- Quasi-harmonic lattice with one Gruneisen frequency scale and no explicit anharmonicity beyond the volume dependence.
- Isotropic dilation and pressure only, describing the lattice contribution alone.
- Differentiability of the equation of state and isobar plus a positive isothermal bulk modulus are assumed at the state considered.
provenance:
  independent_of_author: true
  review_commit: 6197494bc4f8f7d0c61b9090180d719767f46f8c
audited_declarations_count: 28
audited_declarations:
- FormalChem.MaterialsAndSolidState.GruneisenExpansion.gruneisen_log_derivative
- FormalChem.MaterialsAndSolidState.GruneisenExpansion.internalEnergy_eq
- FormalChem.MaterialsAndSolidState.GruneisenExpansion.mie_gruneisen
- FormalChem.MaterialsAndSolidState.GruneisenExpansion.thermalPressure_hasDerivAt
- FormalChem.MaterialsAndSolidState.GruneisenExpansion.isobar_expansion
- FormalChem.MaterialsAndSolidState.GruneisenExpansion.cyclic_derivative_product
- FormalChem.MaterialsAndSolidState.GruneisenExpansion.isotropic_expansion
- FormalChem.MaterialsAndSolidState.GruneisenExpansion.linear_formula
- FormalChem.MaterialsAndSolidState.GruneisenExpansion.volumetric_formula
- FormalChem.MaterialsAndSolidState.GruneisenExpansion.isotropic_linear_formula
- FormalChem.MaterialsAndSolidState.GruneisenExpansion.harmonic_zero
- FormalChem.MaterialsAndSolidState.GruneisenExpansion.expansion_ne_zero_iff
- FormalChem.MaterialsAndSolidState.GruneisenExpansion.inverse_volume_example
- FormalChem.MaterialsAndSolidState.GruneisenExpansion.expansion_proportional
- FormalChem.MaterialsAndSolidState.GruneisenExpansion.expansion_strictMono
- FormalChem.MaterialsAndSolidState.GruneisenExpansion.capacity_difference
- FormalChem.MaterialsAndSolidState.GruneisenExpansion.capacity_ratio
- FormalChem.MaterialsAndSolidState.GruneisenExpansion.capacity_example
- FormalChem.MaterialsAndSolidState.GruneisenExpansion.debye_internalEnergy
- FormalChem.MaterialsAndSolidState.GruneisenExpansion.debye_heatCapacity
- FormalChem.MaterialsAndSolidState.GruneisenExpansion.debye_pressure_derivative
- FormalChem.MaterialsAndSolidState.GruneisenExpansion.debye_isotropic_expansion
- FormalChem.MaterialsAndSolidState.GruneisenExpansion.debye_cubic_law
- FormalChem.MaterialsAndSolidState.GruneisenExpansion.debye_dulongPetit
- FormalChem.MaterialsAndSolidState.GruneisenExpansion.helmholtz_volumetric_formula
- FormalChem.MaterialsAndSolidState.GruneisenExpansion.helmholtz_capacity_difference
- FormalChem.MaterialsAndSolidState.GruneisenExpansion.helmholtz_capacity_ratio
- FormalChem.MaterialsAndSolidState.GruneisenExpansion.quadratic_helmholtz_example
```

### `SA-M5-W37-OscillatoryInstability-v3`

```yaml
record_id: SA-M5-W37-OscillatoryInstability-v3
audit_kind: catalog_entry
entry_id: M5-W37-OscillatoryInstability
module: FormalChem/Kinetics/OscillatoryInstability.lean
watched_files:
- Chemlib/Dynamics/BendixsonDulac.lean
- Chemlib/Dynamics/DetailedBalance.lean
- Chemlib/Dynamics/FirstIntegrals.lean
- Chemlib/Dynamics/Flow.lean
- Chemlib/Dynamics/LaSalle.lean
- Chemlib/Dynamics/LinearSystems.lean
- Chemlib/Dynamics/LogisticGrowth.lean
- Chemlib/Dynamics/ScalarFlows.lean
- Chemlib/Foundations/PerronFrobenius.lean
- Chemlib/Kinetics/ArrheniusLaw.lean
- Chemlib/Kinetics/FirstOrderRateLaws.lean
- Chemlib/Kinetics/MassAction.lean
- Chemlib/Kinetics/Network.lean
- Chemlib/Kinetics/RelaxationStability.lean
- Chemlib/Kinetics/ReversibleFirstOrder.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/StatisticalMechanics/Equipartition.lean
- FormalChem/Dynamics/Brusselator.lean
- FormalChem/Dynamics/PoincareBendixson.lean
- FormalChem/Kinetics/Autocatalysis.lean
- FormalChem/Kinetics/OscillatoryInstability.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 6197494bc4f8f7d0c61b9090180d719767f46f8c
scope: v0.13.0 namespace migration / transitive dependency refresh after chemlib v0.13.0 promotion
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_with_caveats
  kimi_k3_1_pro: verified_faithful
verdict: verified_with_caveats
caveats:
- Six statement fingerprints changed solely because IsPeriodicOrbit now resolves to Chemlib.Dynamics.BendixsonDulac.IsPeriodicOrbit,
  a 1:1 upstream promotion of the retired local structure; the module source blob is unchanged.
provenance:
  independent_of_author: true
  review_commit: 6197494bc4f8f7d0c61b9090180d719767f46f8c
audited_declarations_count: 41
audited_declarations:
- FormalChem.Kinetics.OscillatoryInstability.positive_equilibrium_jacobian
- FormalChem.Kinetics.OscillatoryInstability.dimensional_equilibrium
- FormalChem.Kinetics.OscillatoryInstability.nondimensionalization
- FormalChem.Kinetics.OscillatoryInstability.dimensional_threshold
- FormalChem.Kinetics.OscillatoryInstability.autocatalytic_slice
- FormalChem.Kinetics.OscillatoryInstability.homogeneous_threshold
- FormalChem.Kinetics.OscillatoryInstability.critical_spectrum
- FormalChem.Kinetics.OscillatoryInstability.focus_interval
- FormalChem.Kinetics.OscillatoryInstability.translated_field
- FormalChem.Kinetics.OscillatoryInstability.rotation_coordinates
- FormalChem.Kinetics.OscillatoryInstability.firstLyapunov_value
- FormalChem.Kinetics.OscillatoryInstability.coefficient_normalization
- FormalChem.Kinetics.OscillatoryInstability.supercritical_crossing
- FormalChem.Kinetics.OscillatoryInstability.velocity_zero_iff
- FormalChem.Kinetics.OscillatoryInstability.compact_polygon
- FormalChem.Kinetics.OscillatoryInstability.steadyState_interior
- FormalChem.Kinetics.OscillatoryInstability.inward_velocity
- FormalChem.Kinetics.OscillatoryInstability.polygon_invariant
- FormalChem.Kinetics.OscillatoryInstability.cycleRadius_scaling
- FormalChem.Kinetics.OscillatoryInstability.radialSolution_solves
- FormalChem.Kinetics.OscillatoryInstability.radial_exponential_attraction
- FormalChem.Kinetics.OscillatoryInstability.periodic_radius_unique
- FormalChem.Kinetics.OscillatoryInstability.unit_feed_example
- FormalChem.Kinetics.OscillatoryInstability.energy_zero_iff
- FormalChem.Kinetics.OscillatoryInstability.displacement_velocity
- FormalChem.Kinetics.OscillatoryInstability.nonlinear_energy_estimate
- FormalChem.Kinetics.OscillatoryInstability.nonlinear_sink
- FormalChem.Kinetics.OscillatoryInstability.source_trapping_annulus
- FormalChem.Kinetics.OscillatoryInstability.normal_cycle
- FormalChem.Kinetics.OscillatoryInstability.forward_existence
- FormalChem.Kinetics.OscillatoryInstability.supercritical_periodic_orbit
- FormalChem.Kinetics.OscillatoryInstability.local_amplitude_equation
- FormalChem.Kinetics.OscillatoryInstability.local_cycle_amplitude
- FormalChem.Kinetics.OscillatoryInstability.normal_cycle_unique
- FormalChem.Kinetics.OscillatoryInstability.autocatalytic_gain
- FormalChem.Kinetics.OscillatoryInstability.attracting_hopf_branch
- FormalChem.Kinetics.OscillatoryInstability.transverse_variation_after_period
- FormalChem.Kinetics.OscillatoryInstability.nonlinear_asymptotic_stability
- FormalChem.Kinetics.OscillatoryInstability.nonlinear_source_escape
- FormalChem.Kinetics.OscillatoryInstability.spectrum_sides
- FormalChem.Kinetics.OscillatoryInstability.normal_radial_stability
```

### `SA-M5-W38-HopfBifurcation-v5`

```yaml
record_id: SA-M5-W38-HopfBifurcation-v5
audit_kind: catalog_entry
entry_id: M5-W38-HopfBifurcation
module: FormalChem/Dynamics/HopfBifurcation.lean
watched_files:
- Chemlib/Dynamics/BendixsonDulac.lean
- Chemlib/Dynamics/FirstIntegrals.lean
- Chemlib/Dynamics/Flow.lean
- Chemlib/Dynamics/LaSalle.lean
- Chemlib/Dynamics/LinearSystems.lean
- Chemlib/Kinetics/MassAction.lean
- Chemlib/Kinetics/Network.lean
- Chemlib/Meta/SimpSets.lean
- FormalChem/Dynamics/CenterManifold.lean
- FormalChem/Dynamics/HartmanGrobman.lean
- FormalChem/Dynamics/HopfBifurcation.lean
- FormalChem/Dynamics/StableManifold.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 6197494bc4f8f7d0c61b9090180d719767f46f8c
scope: v0.13.0 namespace migration / transitive dependency refresh after chemlib v0.13.0 promotion
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_with_caveats
  kimi_k3_1_pro: verified_faithful
verdict: verified_with_caveats
caveats:
- A smooth family with the equilibrium fixed for every parameter and a nonzero eigenvalue crossing speed.
- The first Lyapunov coefficient is nonzero, so the bifurcation is nondegenerate.
- Normal form computations use Cartesian coordinates with linear part (−ω y, ω x); center-manifold and suspension statements
  inherit the cutoff-flow hypotheses.
provenance:
  independent_of_author: true
  review_commit: 6197494bc4f8f7d0c61b9090180d719767f46f8c
audited_declarations_count: 40
audited_declarations:
- FormalChem.Dynamics.HopfBifurcation.quadratic_homological
- FormalChem.Dynamics.HopfBifurcation.correctedCubic_eval
- FormalChem.Dynamics.HopfBifurcation.cubic_homological
- FormalChem.Dynamics.HopfBifurcation.firstLyapunov_eq_resonant
- FormalChem.Dynamics.HopfBifurcation.periodic_reduction
- FormalChem.Dynamics.HopfBifurcation.orbital_stability_reduction
- FormalChem.Dynamics.HopfBifurcation.fiber_stability_reduction
- FormalChem.Dynamics.HopfBifurcation.radialFamily_cycle
- FormalChem.Dynamics.HopfBifurcation.radialFamily_amplitude
- FormalChem.Dynamics.HopfBifurcation.radialFamily_variation
- FormalChem.Dynamics.HopfBifurcation.supercritical_example
- FormalChem.Dynamics.HopfBifurcation.subcritical_example
- FormalChem.Dynamics.HopfBifurcation.spatialFamily_normal
- FormalChem.Dynamics.HopfBifurcation.spatialFamily_cycle
- FormalChem.Dynamics.HopfBifurcation.parameter_quadratic_homological
- FormalChem.Dynamics.HopfBifurcation.parameter_cubic_homological
- FormalChem.Dynamics.HopfBifurcation.PlanarJet.coefficient_formula
- FormalChem.Dynamics.HopfBifurcation.PlanarJet.coordinates_tangent
- FormalChem.Dynamics.HopfBifurcation.velocity_jet_of_derivatives
- FormalChem.Dynamics.HopfBifurcation.weighted_normal_form
- FormalChem.Dynamics.HopfBifurcation.planar_hopf
- FormalChem.Dynamics.HopfBifurcation.hopf_bifurcation
- FormalChem.Dynamics.HopfBifurcation.branch_direction
- FormalChem.Dynamics.HopfBifurcation.branch_return_stability
- FormalChem.Dynamics.HopfBifurcation.supercritical_quintic
- FormalChem.Dynamics.HopfBifurcation.subcritical_quintic
- FormalChem.Dynamics.HopfBifurcation.center_manifold_hopf
- FormalChem.Dynamics.HopfBifurcation.stableGraphQuadratic_unique
- FormalChem.Dynamics.HopfBifurcation.centerGraph_quadratic_homological
- FormalChem.Dynamics.HopfBifurcation.highDim_reduced_firstLyapunov
- FormalChem.Dynamics.HopfBifurcation.attracting_periodic_section
- FormalChem.Dynamics.HopfBifurcation.repelling_periodic_section
- FormalChem.Dynamics.HopfBifurcation.branch_first_section_hit
- FormalChem.Dynamics.HopfBifurcation.branch_orbital_stability
- FormalChem.Dynamics.HopfBifurcation.local_branch_orbital_stability
- FormalChem.Dynamics.HopfBifurcation.center_manifold_hopf_stability
- FormalChem.Dynamics.HopfBifurcation.spatial_suspension_data
- FormalChem.Dynamics.HopfBifurcation.spatial_suspension_attracting
- FormalChem.Dynamics.HopfBifurcation.flowAssumptions_nonempty
- FormalChem.Dynamics.HopfBifurcation.modelAssumptions_nonempty
```

### `SA-M5-W38-UniformElectronGas-v2`

```yaml
record_id: SA-M5-W38-UniformElectronGas-v2
audit_kind: catalog_entry
entry_id: M5-W38-UniformElectronGas
module: FormalChem/QuantumChemistry/UniformElectronGas.lean
watched_files:
- Chemlib/QuantumChemistry/AngularMomentum.lean
- Chemlib/QuantumChemistry/PerturbationSeries.lean
- Chemlib/QuantumChemistry/SpinHalf.lean
- FormalChem/QuantumChemistry/CoordinateScaling.lean
- FormalChem/QuantumChemistry/ThomasFermi.lean
- FormalChem/QuantumChemistry/UniformElectronGas.lean
- FormalChem/QuantumChemistry/VirialTheorem.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 58ddca3855e2df463bd864c4e728633019508e4e
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  gemini_4_neon: verified_faithful
  gpt_6_2_astra: verified_faithful
verdict: verified_faithful
audited_declarations_count: 45
audited_declarations:
- FormalChem.QuantumChemistry.UniformElectronGas.exchangeCoefficient_pos
- FormalChem.QuantumChemistry.UniformElectronGas.energyDensity_derivative
- FormalChem.QuantumChemistry.UniformElectronGas.exchangePotential_derivative
- FormalChem.QuantumChemistry.UniformElectronGas.curvature_neg
- FormalChem.QuantumChemistry.UniformElectronGas.exchangePotential_neg
- FormalChem.QuantumChemistry.UniformElectronGas.energyDensity_three_quarters
- FormalChem.QuantumChemistry.UniformElectronGas.perElectron_three_quarters
- FormalChem.QuantumChemistry.UniformElectronGas.slaterPotential_eq
- FormalChem.QuantumChemistry.UniformElectronGas.exchange_integral
- FormalChem.QuantumChemistry.UniformElectronGas.exchange_three_quarters
- FormalChem.QuantumChemistry.UniformElectronGas.energyDensity_strictConcave
- FormalChem.QuantumChemistry.UniformElectronGas.neg_energyDensity_strictConvex
- FormalChem.QuantumChemistry.UniformElectronGas.exchange_strictJensen
- FormalChem.QuantumChemistry.UniformElectronGas.exchange_strictConcaveOn
- FormalChem.QuantumChemistry.UniformElectronGas.secondVariation_neg
- FormalChem.QuantumChemistry.UniformElectronGas.exchange_scale
- FormalChem.QuantumChemistry.UniformElectronGas.tfd_scale
- FormalChem.QuantumChemistry.UniformElectronGas.tfd_virial
- FormalChem.QuantumChemistry.UniformElectronGas.tfd_minimizer_virial
- FormalChem.QuantumChemistry.UniformElectronGas.gaussian_exchange
- FormalChem.QuantumChemistry.UniformElectronGas.gaussian_tfd_minimum
- FormalChem.QuantumChemistry.UniformElectronGas.fermi_density_kinetic
- FormalChem.QuantumChemistry.UniformElectronGas.exchangePotential_fermiMomentum
- FormalChem.QuantumChemistry.UniformElectronGas.exchange_perElectron_fermiMomentum
- FormalChem.QuantumChemistry.UniformElectronGas.radius_momentum
- FormalChem.QuantumChemistry.UniformElectronGas.exchange_perElectron_density_radius
- FormalChem.QuantumChemistry.UniformElectronGas.hfEnergy_of_density
- FormalChem.QuantumChemistry.UniformElectronGas.hf_equilibrium
- FormalChem.QuantumChemistry.UniformElectronGas.sphereSelfEnergy_eq
- FormalChem.QuantumChemistry.UniformElectronGas.sphereSelfEnergy_comparison
- FormalChem.QuantumChemistry.UniformElectronGas.formFactor_continuous
- FormalChem.QuantumChemistry.UniformElectronGas.exchangeHole_nonpos
- FormalChem.QuantumChemistry.UniformElectronGas.exchangeHole_contact
- FormalChem.QuantumChemistry.UniformElectronGas.hole_coulomb_moment
- FormalChem.QuantumChemistry.UniformElectronGas.hole_number_moment
- FormalChem.QuantumChemistry.UniformElectronGas.exchangeHole_sum_rule
- FormalChem.QuantumChemistry.UniformElectronGas.exchangeHole_coulomb
- FormalChem.QuantumChemistry.UniformElectronGas.formFactor_fermi_sphere
- FormalChem.QuantumChemistry.UniformElectronGas.fock_radial_integral
- FormalChem.QuantumChemistry.UniformElectronGas.angular_coulomb_integral
- FormalChem.QuantumChemistry.UniformElectronGas.fockEnergyDensity_eq
- FormalChem.QuantumChemistry.UniformElectronGas.fock_dirac
- FormalChem.QuantumChemistry.UniformElectronGas.exchange_second_derivative
- FormalChem.QuantumChemistry.UniformElectronGas.gaussian_secondVariation
- FormalChem.QuantumChemistry.UniformElectronGas.gaussian_exchange_second_derivative
```

### `SA-M5-W38-VanDeemterDerivation-v1`

```yaml
record_id: SA-M5-W38-VanDeemterDerivation-v1
audit_kind: catalog_entry
entry_id: M5-W38-VanDeemterDerivation
module: FormalChem/AnalyticalChemistry/VanDeemterDerivation.lean
watched_files:
- Chemlib/AnalyticalChemistry/Chromatography.lean
- FormalChem/AnalyticalChemistry/VanDeemterDerivation.lean
- lake-manifest.json
- lean-toolchain
audited_commit: d619f4c214b7f965dafdaea574a49d9c2761f45c
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_3_astra: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 9
audited_declarations:
- FormalChem.AnalyticalChemistry.VanDeemterDerivation.finite_law_of_total_variance
- FormalChem.AnalyticalChemistry.VanDeemterDerivation.meanLength_pos
- FormalChem.AnalyticalChemistry.VanDeemterDerivation.totalVariance_eq_decomposition
- FormalChem.AnalyticalChemistry.VanDeemterDerivation.plateHeight_eq_vanDeemter
- FormalChem.AnalyticalChemistry.VanDeemterDerivation.derived_plateHeight_min_attainable
- FormalChem.AnalyticalChemistry.VanDeemterDerivation.existsUnique_plateHeight_eq_hMin
- FormalChem.AnalyticalChemistry.VanDeemterDerivation.plateHeight_strictAntiOn_of_zero_massTransfer
- FormalChem.AnalyticalChemistry.VanDeemterDerivation.derived_plateHeight_strictAnti_of_zero_massTransfer
- FormalChem.AnalyticalChemistry.VanDeemterDerivation.dispersionMixture_nonempty
```

### `SA-M5-W38-ControlReactionBridge-v1`

```yaml
record_id: SA-M5-W38-ControlReactionBridge-v1
audit_kind: catalog_entry
entry_id: M5-W38-ControlReactionBridge
module: FormalChem/Composition/ControlReactionBridge.lean
watched_files:
- Chemlib/Kinetics/ArrheniusLaw.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/StatisticalMechanics/Equipartition.lean
- FormalChem/Composition/ControlReactionBridge.lean
- lake-manifest.json
- lean-toolchain
audited_commit: d619f4c214b7f965dafdaea574a49d9c2761f45c
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_with_caveats
  gpt_6_3_astra: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 8
audited_declarations:
- FormalChem.Composition.ControlReactionBridge.cstrField_mass
- FormalChem.Composition.ControlReactionBridge.cstrField_thermal
- FormalChem.Composition.ControlReactionBridge.cstr_kinetics_hypotheses
- FormalChem.Composition.ControlReactionBridge.cstr_rate_enclosure
- FormalChem.Composition.ControlReactionBridge.cstr_box_faces_inward
- FormalChem.Composition.ControlReactionBridge.cstrReactionInterface_nonempty
- FormalChem.Composition.ControlReactionBridge.cstr_example_box_nonempty
- FormalChem.Composition.ControlReactionBridge.cstr_example_faces_inward
```

### `SA-M5-W38-ExperimentalFalsification-v1`

```yaml
record_id: SA-M5-W38-ExperimentalFalsification-v1
audit_kind: catalog_entry
entry_id: M5-W38-ExperimentalFalsification
module: FormalChem/Composition/ExperimentalFalsification.lean
watched_files:
- Chemlib/ChemicalEngineering/HenryLaw.lean
- Chemlib/Dynamics/Flow.lean
- Chemlib/Dynamics/ScalarFlows.lean
- Chemlib/Electrochemistry/ElectrochemicalPotential.lean
- Chemlib/Electrochemistry/NernstEquation.lean
- Chemlib/Foundations/Premises.lean
- Chemlib/Kinetics/ArrheniusLaw.lean
- Chemlib/Kinetics/MassAction.lean
- Chemlib/Kinetics/Network.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/StatisticalMechanics/BoltzmannGibbs.lean
- Chemlib/StatisticalMechanics/Equipartition.lean
- Chemlib/SurfaceAndCatalysis/LangmuirIsotherm.lean
- Chemlib/Thermodynamics/ChemicalEquilibrium.lean
- Chemlib/Thermodynamics/ChemicalPotential.lean
- Chemlib/Thermodynamics/GibbsDuhem.lean
- Chemlib/Thermodynamics/GibbsHelmholtz.lean
- Chemlib/Thermodynamics/MaxwellRelations.lean
- Chemlib/Thermodynamics/OpenThermodynamics.lean
- FormalChem/Composition/ExperimentalFalsification.lean
- lake-manifest.json
- lean-toolchain
audited_commit: d619f4c214b7f965dafdaea574a49d9c2761f45c
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_faithful
  gpt_6_3_astra: verified_faithful
verdict: verified_faithful
audited_declarations_count: 20
audited_declarations:
- FormalChem.Composition.ExperimentalFalsification.forward_envelope_of_bounds
- FormalChem.Composition.ExperimentalFalsification.falsification_of_outside_bounds
- FormalChem.Composition.ExperimentalFalsification.MonotoneWindow.forward
- FormalChem.Composition.ExperimentalFalsification.MonotoneWindow.falsification
- FormalChem.Composition.ExperimentalFalsification.AntitoneWindow.forward
- FormalChem.Composition.ExperimentalFalsification.AntitoneWindow.falsification
- FormalChem.Composition.ExperimentalFalsification.MonotoneWindow.realizable_of_continuous
- FormalChem.Composition.ExperimentalFalsification.AntitoneWindow.realizable_of_continuous
- FormalChem.Composition.ExperimentalFalsification.arrhenius_energy_forward
- FormalChem.Composition.ExperimentalFalsification.arrhenius_energy_falsification
- FormalChem.Composition.ExperimentalFalsification.arrhenius_temp_forward
- FormalChem.Composition.ExperimentalFalsification.arrhenius_temp_falsification
- FormalChem.Composition.ExperimentalFalsification.nernst_forward
- FormalChem.Composition.ExperimentalFalsification.nernst_falsification
- FormalChem.Composition.ExperimentalFalsification.langmuir_forward
- FormalChem.Composition.ExperimentalFalsification.langmuir_falsification
- FormalChem.Composition.ExperimentalFalsification.henryActivityWindow_assumptions_on_Icc
- FormalChem.Composition.ExperimentalFalsification.henry_equilibrium_forward
- FormalChem.Composition.ExperimentalFalsification.henry_equilibrium_falsification
- FormalChem.Composition.ExperimentalFalsification.langmuir_window_witness
```

### `SA-M5-W38-MicroMacroBridges-v3`

```yaml
record_id: SA-M5-W38-MicroMacroBridges-v3
audit_kind: catalog_entry
entry_id: M5-W38-MicroMacroBridges
module: FormalChem/Composition/MicroMacroBridges.lean
watched_files:
- Chemlib/ChemicalEngineering/HenryLaw.lean
- Chemlib/Dynamics/Flow.lean
- Chemlib/Dynamics/ScalarFlows.lean
- Chemlib/Foundations/JensenConvexity.lean
- Chemlib/Foundations/Premises.lean
- Chemlib/Foundations/Units.lean
- Chemlib/Foundations/UnitsBridge.lean
- Chemlib/Kinetics/ArrheniusLaw.lean
- Chemlib/Kinetics/MassAction.lean
- Chemlib/Kinetics/Network.lean
- Chemlib/Meta/Attributes.lean
- Chemlib/Meta/DimEq.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/PolymerAndSoftMatter/FloryHuggins.lean
- Chemlib/PolymerAndSoftMatter/OsmoticVirial.lean
- Chemlib/QuantumChemistry/VariationalPrinciple.lean
- Chemlib/StatisticalMechanics/BoltzmannGibbs.lean
- Chemlib/StatisticalMechanics/Equipartition.lean
- Chemlib/StatisticalMechanics/HarmonicOscillatorEnsemble.lean
- Chemlib/SurfaceAndCatalysis/EyringTST.lean
- Chemlib/SurfaceAndCatalysis/LangmuirIsotherm.lean
- Chemlib/Thermodynamics/ChemicalEquilibrium.lean
- Chemlib/Thermodynamics/ChemicalPotential.lean
- Chemlib/Thermodynamics/GibbsDuhem.lean
- Chemlib/Thermodynamics/GibbsHelmholtz.lean
- Chemlib/Thermodynamics/MaxwellRelations.lean
- Chemlib/Thermodynamics/OpenThermodynamics.lean
- FormalChem/Composition/MicroMacroBridges.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 51fbf53afa129ee06636a14ca5d40d80628e4437
scope: v0.11.0 chemlib UnitsBridge promotion importer re-audit (11 declarations, zero fingerprint drift)
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_with_caveats
  kimi_k3_1_pro: verified_faithful
verdict: verified_with_caveats
caveats:
- The Arrhenius-to-Boltzmann Langmuir identity assumes first-order Arrhenius adsorption and desorption, the ideal-gas chemical-potential
  relation mu = mu0 + (R*T)*log(p/p0), and the energy bookkeeping mu0 - eps = Ed - Ea.
- 'Channel detailed balance is taken at the complex-energy level: detailedBalance_of_stoichiometric_energies assumes channel
  balance directly, detailedBalance_of_eyring_saddle specializes to Eyring rates with shared saddle energy, and detailedBalance_boltz_of_unitComplexes
  requires single-species unit-multiplicity complexes.'
- The Flory-Huggins osmotic-pressure expansion uses the finite-lattice thermodynamic limit (k -> infinity) with osmoticPressure_taylor_remainder_bound
  restricted to 0 <= c and vBar * c < 1, and the Henry-constant standard-state shift holds in the infinite-dilution limit
  (phi -> 0+).
provenance:
  independent_of_author: true
  review_commit: 51fbf53afa129ee06636a14ca5d40d80628e4437
audited_declarations_count: 11
audited_declarations:
- FormalChem.Composition.MicroMacroBridges.langmuir_kinetic_eq_singleSite_boltzmann
- FormalChem.Composition.MicroMacroBridges.monomial_exp_eq_exp_complexEnergy
- FormalChem.Composition.MicroMacroBridges.detailedBalance_of_stoichiometric_energies
- FormalChem.Composition.MicroMacroBridges.detailedBalance_of_eyring_saddle
- FormalChem.Composition.MicroMacroBridges.detailedBalance_boltz_of_unitComplexes
- FormalChem.Composition.MicroMacroBridges.finiteLattice_osmoticPressure_tendsto
- FormalChem.Composition.MicroMacroBridges.osmoticPressure_secondDeriv_zero
- FormalChem.Composition.MicroMacroBridges.osmoticPressure_taylor_remainder_bound
- FormalChem.Composition.MicroMacroBridges.solutePotential_eq_freeEnergy_add
- FormalChem.Composition.MicroMacroBridges.soluteExcessPotential_tendsto_zero
- FormalChem.Composition.MicroMacroBridges.henryConstant_of_lattice_excess
```

### `SA-M5-W38-GraphGroupAdditivity-v2`

```yaml
record_id: SA-M5-W38-GraphGroupAdditivity-v2
audit_kind: catalog_entry
entry_id: M5-W38-GraphGroupAdditivity
module: FormalChem/OrganicAndInorganic/GraphGroupAdditivity.lean
watched_files:
- Chemlib/Thermodynamics/OpenThermodynamics.lean
- FormalChem/OrganicAndInorganic/BensonGroupAdditivity.lean
- FormalChem/OrganicAndInorganic/GraphGroupAdditivity.lean
- lake-manifest.json
- lean-toolchain
audited_commit: de75f6e50398d0b103a240736233c4b238979d8b
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_faithful
  deepseek_v4_1_flash: verified_faithful
verdict: verified_faithful
caveats: []
provenance:
  independent_of_author: true
  generating_model_family: gpt
  review_commit: de75f6e50398d0b103a240736233c4b238979d8b
audited_declarations_count: 7
audited_declarations:
- FormalChem.OrganicAndInorganic.GraphGroupAdditivity.firstShell_map_iso
- FormalChem.OrganicAndInorganic.GraphGroupAdditivity.vertexEnv_map_iso
- FormalChem.OrganicAndInorganic.GraphGroupAdditivity.estimate_eq_vertexSum
- FormalChem.OrganicAndInorganic.GraphGroupAdditivity.composition_eq_vertexSum
- FormalChem.OrganicAndInorganic.GraphGroupAdditivity.occurrences_perm_of_iso
- FormalChem.OrganicAndInorganic.GraphGroupAdditivity.estimate_eq_of_iso
- FormalChem.OrganicAndInorganic.GraphGroupAdditivity.composition_eq_of_iso
```

### `SA-M5-W38-HammettMicroscopic-v2`

```yaml
record_id: SA-M5-W38-HammettMicroscopic-v2
audit_kind: catalog_entry
entry_id: M5-W38-HammettMicroscopic
module: FormalChem/OrganicAndInorganic/HammettMicroscopic.lean
watched_files:
- Chemlib/Foundations/Premises.lean
- Chemlib/Foundations/Units.lean
- Chemlib/Foundations/UnitsBridge.lean
- Chemlib/Kinetics/ArrheniusLaw.lean
- Chemlib/Meta/Attributes.lean
- Chemlib/Meta/DimEq.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/OrganicAndInorganic/HammettEquation.lean
- Chemlib/StatisticalMechanics/Equipartition.lean
- FormalChem/OrganicAndInorganic/HammettMicroscopic.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 51fbf53afa129ee06636a14ca5d40d80628e4437
scope: v0.11.0 chemlib UnitsBridge promotion importer re-audit (4 declarations, 1 definitionally equivalent namespace fingerprint
  refresh)
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_with_caveats
  kimi_k3_1_pro: verified_faithful
verdict: verified_with_caveats
caveats:
- hasDerivAt_log10_seriesRate_zero gives only the local first derivative of log10(k/k0) at sigma = 0, with nonlinear phi and
  E_mol entering only through their derivatives at that point.
- The global identities in hammett_of_electrostatic_perturbation and its SI specialization require constant derivatives (affine
  response) of phi and E_mol on all of R.
- 'Entropy and solvation changes are not modeled separately: sigma-independent contributions are folded into the Arrhenius
  prefactor A and reference rate; the SI theorem fixes N_A, R, and k_B to exact 2019 SI constants via Chemlib.Foundations.UnitsBridge.'
provenance:
  independent_of_author: true
  review_commit: 51fbf53afa129ee06636a14ca5d40d80628e4437
audited_declarations_count: 4
audited_declarations:
- FormalChem.OrganicAndInorganic.HammettMicroscopic.eq_affine_of_constant_slope
- FormalChem.OrganicAndInorganic.HammettMicroscopic.hasDerivAt_log10_seriesRate_zero
- FormalChem.OrganicAndInorganic.HammettMicroscopic.hammett_of_electrostatic_perturbation
- FormalChem.OrganicAndInorganic.HammettMicroscopic.hammett_of_electrostatic_perturbation_SI
```

### `SA-M5-W38-PolanyiWigner-v1`

```yaml
record_id: SA-M5-W38-PolanyiWigner-v1
audit_kind: catalog_entry
entry_id: M5-W38-PolanyiWigner
module: FormalChem/SurfaceAndCatalysis/PolanyiWigner.lean
watched_files:
- Chemlib/Dynamics/Flow.lean
- Chemlib/Dynamics/ScalarFlows.lean
- Chemlib/Kinetics/ArrheniusLaw.lean
- Chemlib/Kinetics/MassAction.lean
- Chemlib/Kinetics/Network.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/QuantumChemistry/VariationalPrinciple.lean
- Chemlib/StatisticalMechanics/BoltzmannGibbs.lean
- Chemlib/StatisticalMechanics/Equipartition.lean
- Chemlib/StatisticalMechanics/HarmonicOscillatorEnsemble.lean
- Chemlib/SurfaceAndCatalysis/ArrheniusLaw.lean
- Chemlib/SurfaceAndCatalysis/EyringTST.lean
- Chemlib/SurfaceAndCatalysis/LangmuirIsotherm.lean
- Chemlib/SurfaceAndCatalysis/ThermalDesorption.lean
- FormalChem/SurfaceAndCatalysis/PolanyiWigner.lean
- lake-manifest.json
- lean-toolchain
audited_commit: d619f4c214b7f965dafdaea574a49d9c2761f45c
scope: full_registered_decls
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_with_caveats
  gpt_6_3_astra: verified_with_caveats
verdict: verified_with_caveats
audited_declarations_count: 7
audited_declarations:
- FormalChem.SurfaceAndCatalysis.PolanyiWigner.multidentate_desorption_is_first_order
- FormalChem.SurfaceAndCatalysis.PolanyiWigner.discrete_multidentate_desorption_rate
- FormalChem.SurfaceAndCatalysis.PolanyiWigner.twice_card_edges_eq_coordination_mul_card
- FormalChem.SurfaceAndCatalysis.PolanyiWigner.recombinative_desorption_is_second_order
- FormalChem.SurfaceAndCatalysis.PolanyiWigner.eyring_firstOrder_rate_eq_gibbsRate
- FormalChem.SurfaceAndCatalysis.PolanyiWigner.recombinative_tpd_ode
- FormalChem.SurfaceAndCatalysis.PolanyiWigner.desorption_lattice_nonempty
```

### `SA-M5-W39-DimensionalChains-v4`

```yaml
record_id: SA-M5-W39-DimensionalChains-v4
audit_kind: catalog_entry
entry_id: M5-W39-DimensionalChains
module: FormalChem/Foundations/DimensionalChains.lean
watched_files:
- Chemlib/ChemicalEngineering/HenryLaw.lean
- Chemlib/Dynamics/Flow.lean
- Chemlib/Dynamics/ScalarFlows.lean
- Chemlib/Electrochemistry/ButlerVolmer.lean
- Chemlib/Electrochemistry/ElectrochemicalPotential.lean
- Chemlib/Electrochemistry/InterfaceKinetics.lean
- Chemlib/Electrochemistry/Marcus.lean
- Chemlib/Electrochemistry/NernstEquation.lean
- Chemlib/Foundations/DimensionalLaws.lean
- Chemlib/Foundations/Premises.lean
- Chemlib/Foundations/Stoichiometry.lean
- Chemlib/Foundations/UnitSystems.lean
- Chemlib/Foundations/Units.lean
- Chemlib/Foundations/UnitsBridge.lean
- Chemlib/Kinetics/ArrheniusLaw.lean
- Chemlib/Kinetics/CollisionTheory.lean
- Chemlib/Kinetics/FirstOrderRateLaws.lean
- Chemlib/Kinetics/MassAction.lean
- Chemlib/Kinetics/Network.lean
- Chemlib/Kinetics/TransitionStateTheory.lean
- Chemlib/Meta/Attributes.lean
- Chemlib/Meta/Automation.lean
- Chemlib/Meta/DimEq.lean
- Chemlib/Meta/Positivity.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/Meta/Tactics.lean
- Chemlib/StatisticalMechanics/BoltzmannGibbs.lean
- Chemlib/StatisticalMechanics/EnsembleCore.lean
- Chemlib/StatisticalMechanics/Equipartition.lean
- Chemlib/StatisticalMechanics/HarmonicOscillatorEnsemble.lean
- Chemlib/SurfaceAndCatalysis/LangmuirIsotherm.lean
- Chemlib/Thermodynamics/ChemicalEquilibrium.lean
- Chemlib/Thermodynamics/ChemicalPotential.lean
- Chemlib/Thermodynamics/ClapeyronEquation.lean
- Chemlib/Thermodynamics/GibbsDuhem.lean
- Chemlib/Thermodynamics/GibbsHelmholtz.lean
- Chemlib/Thermodynamics/GibbsPhaseRule.lean
- Chemlib/Thermodynamics/MaxwellRelations.lean
- Chemlib/Thermodynamics/OpenThermodynamics.lean
- Chemlib/Thermodynamics/PhaseCoexistence.lean
- FormalChem/Foundations/DimensionalChains.lean
- lake-manifest.json
- lean-toolchain
audited_commit: e883850d8250613acd4739dcafac80f76fbf6a98
scope: Wave A boilerplate ModelAssumptions retirement full-module dual-blind re-audit (18 declarations)
derived_status: current
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_with_caveats
  deepseek_v4_1_flash: verified_with_caveats
verdict: verified_with_caveats
caveats:
- Quantity d tracks SI base-dimension exponents rather than unit prefixes, and the quantity wrappers are algebraic identities
  requiring callers to supply coherent SI magnitudes and physical positivity/domain preconditions.
- The six 2019 SI interval bounds are outward-rounded mathematical enclosures rather than experimental measurement uncertainties.
provenance:
  independent_of_author: true
  review_commit: e883850d8250613acd4739dcafac80f76fbf6a98
audited_declarations_count: 18
audited_declarations:
- FormalChem.Foundations.DimensionalChains.molarActivationRatio_eq_particle
- FormalChem.Foundations.DimensionalChains.arrheniusRate_value
- FormalChem.Foundations.DimensionalChains.nernstPotential_value
- FormalChem.Foundations.DimensionalChains.langmuirCoverage_value
- FormalChem.Foundations.DimensionalChains.langmuirAdsorbed_value
- FormalChem.Foundations.DimensionalChains.henryConstantQ_value
- FormalChem.Foundations.DimensionalChains.henryPressure_of_equilibrium
- FormalChem.Foundations.DimensionalChains.idealGasQ_iff
- FormalChem.Foundations.DimensionalChains.idealGasQ_iff_molar
- FormalChem.Foundations.DimensionalChains.gasConstant_si_bounds
- FormalChem.Foundations.DimensionalChains.faradayConstant_si_bounds
- FormalChem.Foundations.DimensionalChains.thermalPotential_298_15K_bounds
- FormalChem.Foundations.DimensionalChains.nernst_decade_drop_298_15K_bounds
- FormalChem.Foundations.DimensionalChains.idealGas_molarVolume_273_15K_101325Pa_bounds
- FormalChem.Foundations.DimensionalChains.arrhenius_ratio_298K_308K_50kJ_bounds
- FormalChem.Foundations.DimensionalChains.idealGasQ_iff_dimensionalLaws
- FormalChem.Foundations.DimensionalChains.nernstPotential_eq_dimensionalLaws
- FormalChem.Foundations.DimensionalChains.toUnits_molarActivationRatio
```

### `SA-M5-W39-MultiPointFalsification-v2`

```yaml
record_id: SA-M5-W39-MultiPointFalsification-v2
audit_kind: catalog_entry
entry_id: M5-W39-MultiPointFalsification
module: FormalChem/Composition/MultiPointFalsification.lean
watched_files:
- Chemlib/ChemicalEngineering/HenryLaw.lean
- Chemlib/Dynamics/Flow.lean
- Chemlib/Dynamics/ScalarFlows.lean
- Chemlib/Electrochemistry/ElectrochemicalPotential.lean
- Chemlib/Electrochemistry/NernstEquation.lean
- Chemlib/Foundations/Premises.lean
- Chemlib/Foundations/Units.lean
- Chemlib/Kinetics/ArrheniusLaw.lean
- Chemlib/Kinetics/MassAction.lean
- Chemlib/Kinetics/Network.lean
- Chemlib/Meta/Attributes.lean
- Chemlib/Meta/DimEq.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/StatisticalMechanics/BoltzmannGibbs.lean
- Chemlib/StatisticalMechanics/Equipartition.lean
- Chemlib/SurfaceAndCatalysis/LangmuirIsotherm.lean
- Chemlib/Thermodynamics/ChemicalEquilibrium.lean
- Chemlib/Thermodynamics/ChemicalPotential.lean
- Chemlib/Thermodynamics/GibbsDuhem.lean
- Chemlib/Thermodynamics/GibbsHelmholtz.lean
- Chemlib/Thermodynamics/MaxwellRelations.lean
- Chemlib/Thermodynamics/OpenThermodynamics.lean
- FormalChem/Composition/MultiPointFalsification.lean
- lake-manifest.json
- lean-toolchain
audited_commit: 7b7dcf990a27c21f3149fdaa98ecf0b4e43ca2f9
scope: chemlib_v060_migration_dual_blind_audit
derived_status: fresh
supersedes: null
baseline_commit: 588c7f89163edf6151b4032ed2d89b0ca8a24887
auditors:
  claude_opus_5_5: verified_with_caveats
  gemini_4_neon: verified_with_caveats
verdict: verified_with_caveats
caveats:
- TwoPointObservationAssumptions (used only by its nonemptiness witness) and MultiPointRealizable are unbridged scaffolding
  declarations; every falsification theorem states its scalar domain and error hypotheses directly.
- Falsification theorems assume deterministic inclusive worst-case error bands on untyped reals with strictly shared parameters,
  some domain hypotheses are proof-irrelevant (making the statements slightly wider than the docstring domain), and langmuir_three_pressure_adsorbed_falsification
  is phrased in reciprocal coordinates (1/p, 1/y).
- The paired concrete examples are synthetic regime benchmarks (with unitless normalized constants such as R = 1 outside the
  298.15 K SI Nernst cases), and strict-monotonicity theorems (nernst_two_quotient_sign_falsification, langmuir_coverage_above_one_falsification)
  falsify even at touching endpoints.
provenance:
  independent_of_author: true
  review_commit: 7b7dcf990a27c21f3149fdaa98ecf0b4e43ca2f9
audited_declarations_count: 24
audited_declarations:
- FormalChem.Composition.MultiPointFalsification.twoPointObservationAssumptions_nonempty
- FormalChem.Composition.MultiPointFalsification.falsification_of_disjoint_param_intervals
- FormalChem.Composition.MultiPointFalsification.affine_two_point_slope_bounds
- FormalChem.Composition.MultiPointFalsification.affine_three_point_falsification
- FormalChem.Composition.MultiPointFalsification.affine_three_point_symmetric_falsification
- FormalChem.Composition.MultiPointFalsification.arrhenius_two_temp_Ea_bounds
- FormalChem.Composition.MultiPointFalsification.arrhenius_three_temp_log_falsification
- FormalChem.Composition.MultiPointFalsification.arrhenius_three_temp_linear_falsification
- FormalChem.Composition.MultiPointFalsification.nernst_two_quotient_falsification
- FormalChem.Composition.MultiPointFalsification.nernst_two_quotient_sign_falsification
- FormalChem.Composition.MultiPointFalsification.nernst_three_quotient_falsification
- FormalChem.Composition.MultiPointFalsification.langmuir_coverage_above_one_falsification
- FormalChem.Composition.MultiPointFalsification.langmuir_two_pressure_coverage_falsification
- FormalChem.Composition.MultiPointFalsification.langmuir_three_pressure_adsorbed_falsification
- FormalChem.Composition.MultiPointFalsification.henry_two_activity_falsification
- FormalChem.Composition.MultiPointFalsification.henry_two_equilibrium_falsification
- FormalChem.Composition.MultiPointFalsification.nernst_298K_benchmark_consistent
- FormalChem.Composition.MultiPointFalsification.nernst_298K_benchmark_falsified
- FormalChem.Composition.MultiPointFalsification.arrhenius_three_temp_benchmark_consistent
- FormalChem.Composition.MultiPointFalsification.arrhenius_three_temp_benchmark_falsified
- FormalChem.Composition.MultiPointFalsification.langmuir_two_pressure_benchmark_consistent
- FormalChem.Composition.MultiPointFalsification.langmuir_two_pressure_benchmark_falsified
- FormalChem.Composition.MultiPointFalsification.henry_two_activity_benchmark_consistent
- FormalChem.Composition.MultiPointFalsification.henry_two_activity_benchmark_falsified
```

## chemlib v0.20.0 Dependency Migration & Re-Audit Records

### `SA-MIGRATION-DEPS-v1`

```yaml
record_id: SA-MIGRATION-DEPS-v1
audit_kind: migration
migration_type: deps
source_commit: 95bf6c75b5739d8270a806745f581bcfc73dd063
migration_commit: 8ac12b71801916db7afeeeb6b576c15f8db8960f
upstream_repo: FormalChem/chemlib
upstream_from_rev: v0.19.0
upstream_from_commit: edecf69b5b6e9dc0d804b58326deafbba0a2fb1d
upstream_to_rev: v0.20.0
upstream_to_commit: ac0b7dfe4d2999a52b1e61a8a7b8864f07271563
toolchain_before: leanprover/lean4:v4.36.0
toolchain_after: leanprover/lean4:v4.36.0
toolchain_before_sha256: 582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a
toolchain_after_sha256: 582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a
manifest_before_sha256: 1b9d7f06539c45adc5a2ab62cd9727db43625c8635bb7e24b3f6ce5693fafb0a
manifest_after_sha256: f0dfc0fd04b41d95077bb66c34b1df2531faf6c0a3f50669c222562ca22cb3b5
catalog_pin_before: v0.19.0
catalog_pin_after: v0.20.0
formalization_before_sha256: 5c44394d58975904a411f49d6e7f0e4e1f95145dbf095779f3ea51387d2596c0
formalization_after_sha256: 3189e48bd9ab8e289d6d7c1d951840ed593f256f057de63d905e2362091cf32b
statement_fingerprints_before_sha256: 1b449aeb57c57a7671d2a2a6831e4b19bee48dcbda60f28c10552344dbbe682c
statement_fingerprints_after_sha256: 9de842c304dba2d26eef9456f5eab00497b10bce242e328c309115d8d27cf3ef
changed_fingerprint_declarations:
- FormalChem.ComputationalChemistry.ConformationalAveraging.average_bounds
- FormalChem.ComputationalChemistry.ConformationalAveraging.average_const
- FormalChem.ComputationalChemistry.ConformationalAveraging.average_shift
- FormalChem.ComputationalChemistry.ConformationalAveraging.partition_ge_lowest
- FormalChem.ComputationalChemistry.ConformationalAveraging.partition_pos
- FormalChem.ComputationalChemistry.ConformationalAveraging.weight_pos
- FormalChem.ComputationalChemistry.ConformationalAveraging.weight_ratio
- FormalChem.ComputationalChemistry.ConformationalAveraging.weights_sum_one
- FormalChem.StatisticalMechanics.FreeEnergyPerturbation.zwanzig
- FormalChem.StatisticalMechanics.FreeEnergyPerturbation.zwanzig_forward_reverse
changed_local_files:
  FormalChem/ComputationalChemistry/ConformationalAveraging.lean:
    before_sha256: 87f670f05ca92368a51fdaa778546b45bad87d73480478be949f2ac2b37bcf69
    after_sha256: 0f89a6109aea8bb09a9975d26dc6ddb0ce085e41481d12612f5e402f516c3bd7
  FormalChem/MaterialsAndSolidState/GruneisenExpansion.lean:
    before_sha256: 4ba44732040d2dfde65278151402ea8f9454cb92bb2c5b8d10bf0a04cdb9ef3a
    after_sha256: 2e5a9c08b1c606f4799a16b6bf08dc9114624f5f276e0d3a25c3bdb177f2b7a2
  FormalChem/StatisticalMechanics/FreeEnergyPerturbation.lean:
    before_sha256: ad884c2cb778180793ea5bd4045132132610dfa86770f33bf53e0aca16b4b0c7
    after_sha256: dd775847978bb45a5e836ca5aace4f2d42ba9e71e04db7f796f3e9f052cf9520
  FormalChem/Thermodynamics/LeChatelierBraun.lean:
    before_sha256: 515093211a206c2e7d73fa34298383a1dbadf9612578104f644e4ae992a4742c
    after_sha256: 0950e7f712c02613b2d13a04b2b03933d3aa61777060c3c356ce3381e098c28e
changed_watched_upstream_files:
  Chemlib/Electrochemistry/LimitingCurrent.lean:
    before_sha256: 093f34929d47663723e4f01e3c8bf29e495aae3f5c35abf102e1ffdb7328392d
    after_sha256: 7ea2f2b71e5ab297e3f069915c6606f7ede244429a9484ee3a1195aad22d1a31
  Chemlib/EnvironmentalAndGeochemistry/ContaminantTransport.lean:
    before_sha256: d73f69aba965c6a5309593c942916230e25f492c0fd89cca448da42e4e16f526
    after_sha256: 2111553bac090ca0ad291504b8879d3d945fcf5d8da566d9f59fc66db5f3a771
  Chemlib/Foundations/DimensionalLawsExt.lean:
    before_sha256: null
    after_sha256: e5ca982ba88c45e49ddf09749452b64013bc881e587c4e83ca380f19da566bad
  Chemlib/Kinetics/ActivatedRateClass.lean:
    before_sha256: null
    after_sha256: b31dfd388d4909434a5cd68863afe425d889cb8e8486d15d929a40526fe70dcc
  Chemlib/Meta/Automation.lean:
    before_sha256: dc040a47eff27cee3a896b4720703877dbb3937f29169d8e03fc91b2dfdaf069
    after_sha256: f47cd25a4e0c4c215c7134345ec71c3836d1ad54f4e926a257bb069910d7df8a
  Chemlib/Meta/FunProp.lean:
    before_sha256: null
    after_sha256: 29b3471af0832f875f0b02b72a641dfab428cb8732254539a750b74257863049
  Chemlib/Meta/PositivityExt.lean:
    before_sha256: null
    after_sha256: 903d0db5cd09a7d23c4756074f33792a3026ec326cd50aadc5a6ac1522df6c2d
  Chemlib/StatisticalMechanics/CanonicalSystem.lean:
    before_sha256: null
    after_sha256: bf3cecec768e7fc8e9dd62154dd563e70e4192c067084af7959f0599e55c71de
  Chemlib/StatisticalMechanics/FinsetEnsemble.lean:
    before_sha256: ac0c21235158d5417b6c46e243008a51092e35237a5d3f6eb4c4a89266228712
    after_sha256: e487fc61445ceb54519ff2db37473831538da29934071bb3927a4a8174041d8a
  Chemlib/Thermodynamics/HeatCapacityRelations.lean:
    before_sha256: a2555d37d9792ffa5c70676efc24e473836ece39823cb4f30d059039e79c62fa
    after_sha256: b698aa6102cb8b9f4102db0e363f1dc59139da6817d6850a64a4ac1fb6eaee8c
  Chemlib/Thermodynamics/VanDerWaals.lean:
    before_sha256: fc02fec0aacddf3a2710dd6fb487e21222b6381f7ac006361ea813c7ea706d20
    after_sha256: 976eac5695223b7f35b514c5184aa0d53687547cc65b88f73a3157adc8a392e4
upstream_audit_sha256: 83415a0b55db2f706af30c988d3b296b83355f3fe6ed241fa3f36218e32d9ca1
upstream_catalog_sha256: d687491af37011d66443f102cc406cfd393c50e4487a1f914b28f716a68090e7
```

### `SA-M4-W2-ConformationalAveraging-v5`

```yaml
record_id: SA-M4-W2-ConformationalAveraging-v5
entry_id: M4-W2-ConformationalAveraging
audit_kind: catalog_entry
module: FormalChem/ComputationalChemistry/ConformationalAveraging.lean
audited_commit: 8ac12b71801916db7afeeeb6b576c15f8db8960f
verdict: verified_faithful
scope: independent dual-blind semantic re-audit after adopting chemlib v0.20.0
derived_status: fresh
supersedes: SA-M4-W2-ConformationalAveraging-v4
auditors:
  claude_opus_5_5: verified_faithful
  deepseek_v4_1_flash: verified_faithful
caveats: []
provenance:
  generating_model_family: openai
  independent_of_author: true
  review_commit: 8ac12b71801916db7afeeeb6b576c15f8db8960f
audited_declarations:
- FormalChem.ComputationalChemistry.ConformationalAveraging.weight_pos
- FormalChem.ComputationalChemistry.ConformationalAveraging.weight_ratio
- FormalChem.ComputationalChemistry.ConformationalAveraging.weights_sum_one
- FormalChem.ComputationalChemistry.ConformationalAveraging.average_bounds
- FormalChem.ComputationalChemistry.ConformationalAveraging.average_const
- FormalChem.ComputationalChemistry.ConformationalAveraging.partition_pos
- FormalChem.ComputationalChemistry.ConformationalAveraging.partition_ge_lowest
- FormalChem.ComputationalChemistry.ConformationalAveraging.freeEnergy_le_energy
- FormalChem.ComputationalChemistry.ConformationalAveraging.freeEnergy_ge_min
- FormalChem.ComputationalChemistry.ConformationalAveraging.freeEnergy_shift
- FormalChem.ComputationalChemistry.ConformationalAveraging.partition_shift
- FormalChem.ComputationalChemistry.ConformationalAveraging.weight_le_of_energy_le
- FormalChem.ComputationalChemistry.ConformationalAveraging.partition_antitone
- FormalChem.ComputationalChemistry.ConformationalAveraging.gap_decay
- FormalChem.ComputationalChemistry.ConformationalAveraging.average_highEnergy_contribution
- FormalChem.ComputationalChemistry.ConformationalAveraging.weight_lt_one_of_pos
- FormalChem.ComputationalChemistry.ConformationalAveraging.partition_le_card_mul
- FormalChem.ComputationalChemistry.ConformationalAveraging.average_shift
audited_declarations_count: 18
watched_files:
- Chemlib/StatisticalMechanics/FinsetEnsemble.lean
- Chemlib/StatisticalMechanics/MicrocanonicalEnsemble.lean
- FormalChem/ComputationalChemistry/ConformationalAveraging.lean
- lake-manifest.json
- lean-toolchain
```

### `SA-M5-W23-FreeEnergyPerturbation-v4`

```yaml
record_id: SA-M5-W23-FreeEnergyPerturbation-v4
entry_id: M5-W23-FreeEnergyPerturbation
audit_kind: catalog_entry
module: FormalChem/StatisticalMechanics/FreeEnergyPerturbation.lean
audited_commit: 8ac12b71801916db7afeeeb6b576c15f8db8960f
verdict: verified_faithful
scope: independent dual-blind semantic re-audit after adopting chemlib v0.20.0
derived_status: fresh
supersedes: SA-M5-W23-FreeEnergyPerturbation-v3
auditors:
  claude_opus_5_5: verified_faithful
  deepseek_v4_1_flash: verified_faithful
caveats: []
provenance:
  generating_model_family: openai
  independent_of_author: true
  review_commit: 8ac12b71801916db7afeeeb6b576c15f8db8960f
audited_declarations:
- FormalChem.StatisticalMechanics.FreeEnergyPerturbation.partition_pos
- FormalChem.StatisticalMechanics.FreeEnergyPerturbation.weight_sum
- FormalChem.StatisticalMechanics.FreeEnergyPerturbation.weight_on_shell
- FormalChem.StatisticalMechanics.FreeEnergyPerturbation.zwanzig
- FormalChem.StatisticalMechanics.FreeEnergyPerturbation.zwanzig_forward_reverse
- FormalChem.StatisticalMechanics.FreeEnergyPerturbation.constant_shift
- FormalChem.StatisticalMechanics.FreeEnergyPerturbation.zero_shift
- FormalChem.StatisticalMechanics.FreeEnergyPerturbation.gibbs_bogoliubov
- FormalChem.StatisticalMechanics.FreeEnergyPerturbation.variance_nonneg
- FormalChem.StatisticalMechanics.FreeEnergyPerturbation.freeEnergy_path_hasDerivAt
- FormalChem.StatisticalMechanics.FreeEnergyPerturbation.thermodynamic_integration
- FormalChem.StatisticalMechanics.FreeEnergyPerturbation.thermodynamic_integration_eq_zwanzig
- FormalChem.StatisticalMechanics.FreeEnergyPerturbation.coupling_freeEnergy_hasDerivAt
- FormalChem.StatisticalMechanics.FreeEnergyPerturbation.coupling_freeEnergy_second
- FormalChem.StatisticalMechanics.FreeEnergyPerturbation.cumulants_at_zero
- FormalChem.StatisticalMechanics.FreeEnergyPerturbation.coupling_freeEnergy_concave
- FormalChem.StatisticalMechanics.FreeEnergyPerturbation.linear_thermodynamic_integration
- FormalChem.StatisticalMechanics.FreeEnergyPerturbation.second_order_cumulant
- FormalChem.StatisticalMechanics.FreeEnergyPerturbation.two_state_truncation_strict
audited_declarations_count: 19
watched_files:
- Chemlib/StatisticalMechanics/FinsetEnsemble.lean
- Chemlib/StatisticalMechanics/MicrocanonicalEnsemble.lean
- FormalChem/StatisticalMechanics/FreeEnergyPerturbation.lean
- lake-manifest.json
- lean-toolchain
```

### `SA-M5-W27-LeChatelierBraun-v4`

```yaml
record_id: SA-M5-W27-LeChatelierBraun-v4
entry_id: M5-W27-LeChatelierBraun
audit_kind: catalog_entry
module: FormalChem/Thermodynamics/LeChatelierBraun.lean
audited_commit: 8ac12b71801916db7afeeeb6b576c15f8db8960f
verdict: verified_faithful
scope: independent dual-blind semantic re-audit after adopting chemlib v0.20.0
derived_status: fresh
supersedes: SA-M5-W27-LeChatelierBraun-v3
auditors:
  claude_opus_5_5: verified_faithful
  deepseek_v4_1_flash: verified_faithful
caveats: []
provenance:
  generating_model_family: openai
  independent_of_author: true
  review_commit: 8ac12b71801916db7afeeeb6b576c15f8db8960f
audited_declarations:
- FormalChem.Thermodynamics.LeChatelierBraun.susceptibility_posDef
- FormalChem.Thermodynamics.LeChatelierBraun.susceptibility_posSemidef
- FormalChem.Thermodynamics.LeChatelierBraun.semidefinite_response
- FormalChem.Thermodynamics.LeChatelierBraun.extensive_response
- FormalChem.Thermodynamics.LeChatelierBraun.potential_response
- FormalChem.Thermodynamics.LeChatelierBraun.single_force_response
- FormalChem.Thermodynamics.LeChatelierBraun.response_work_pos
- FormalChem.Thermodynamics.LeChatelierBraun.relaxed_force
- FormalChem.Thermodynamics.LeChatelierBraun.relaxed_stiffness_bounds
- FormalChem.Thermodynamics.LeChatelierBraun.stiffness_drop_pos_iff
- FormalChem.Thermodynamics.LeChatelierBraun.relaxed_stiffness_lt
- FormalChem.Thermodynamics.LeChatelierBraun.stiffness_drop_posDef
- FormalChem.Thermodynamics.LeChatelierBraun.susceptibility_block
- FormalChem.Thermodynamics.LeChatelierBraun.relaxed_susceptibility_bounds
- FormalChem.Thermodynamics.LeChatelierBraun.responseMatrix_posDef_iff
- FormalChem.Thermodynamics.LeChatelierBraun.two_coordinate_bounds
- FormalChem.Thermodynamics.LeChatelierBraun.heatCapacity_schur
- FormalChem.Thermodynamics.LeChatelierBraun.heatCapacity_difference_nonneg
- FormalChem.Thermodynamics.LeChatelierBraun.compressibility_schur
- FormalChem.Thermodynamics.LeChatelierBraun.compressibility_difference_nonneg
audited_declarations_count: 20
watched_files:
- Chemlib/Thermodynamics/HeatCapacityRelations.lean
- Chemlib/Thermodynamics/MaxwellRelations.lean
- FormalChem/Thermodynamics/LeChatelierBraun.lean
- lake-manifest.json
- lean-toolchain
```

### `SA-M5-W37-GruneisenExpansion-v4`

```yaml
record_id: SA-M5-W37-GruneisenExpansion-v4
entry_id: M5-W37-GruneisenExpansion
audit_kind: catalog_entry
module: FormalChem/MaterialsAndSolidState/GruneisenExpansion.lean
audited_commit: 8ac12b71801916db7afeeeb6b576c15f8db8960f
verdict: verified_faithful
scope: independent dual-blind semantic re-audit after adopting chemlib v0.20.0
derived_status: fresh
supersedes: SA-M5-W37-GruneisenExpansion-v3
auditors:
  claude_opus_5_5: verified_faithful
  deepseek_v4_1_flash: verified_faithful
caveats: []
provenance:
  generating_model_family: openai
  independent_of_author: true
  review_commit: 8ac12b71801916db7afeeeb6b576c15f8db8960f
audited_declarations:
- FormalChem.MaterialsAndSolidState.GruneisenExpansion.gruneisen_log_derivative
- FormalChem.MaterialsAndSolidState.GruneisenExpansion.internalEnergy_eq
- FormalChem.MaterialsAndSolidState.GruneisenExpansion.mie_gruneisen
- FormalChem.MaterialsAndSolidState.GruneisenExpansion.thermalPressure_hasDerivAt
- FormalChem.MaterialsAndSolidState.GruneisenExpansion.isobar_expansion
- FormalChem.MaterialsAndSolidState.GruneisenExpansion.cyclic_derivative_product
- FormalChem.MaterialsAndSolidState.GruneisenExpansion.isotropic_expansion
- FormalChem.MaterialsAndSolidState.GruneisenExpansion.linear_formula
- FormalChem.MaterialsAndSolidState.GruneisenExpansion.volumetric_formula
- FormalChem.MaterialsAndSolidState.GruneisenExpansion.isotropic_linear_formula
- FormalChem.MaterialsAndSolidState.GruneisenExpansion.harmonic_zero
- FormalChem.MaterialsAndSolidState.GruneisenExpansion.expansion_ne_zero_iff
- FormalChem.MaterialsAndSolidState.GruneisenExpansion.inverse_volume_example
- FormalChem.MaterialsAndSolidState.GruneisenExpansion.expansion_proportional
- FormalChem.MaterialsAndSolidState.GruneisenExpansion.expansion_strictMono
- FormalChem.MaterialsAndSolidState.GruneisenExpansion.capacity_difference
- FormalChem.MaterialsAndSolidState.GruneisenExpansion.capacity_ratio
- FormalChem.MaterialsAndSolidState.GruneisenExpansion.capacity_example
- FormalChem.MaterialsAndSolidState.GruneisenExpansion.debye_internalEnergy
- FormalChem.MaterialsAndSolidState.GruneisenExpansion.debye_heatCapacity
- FormalChem.MaterialsAndSolidState.GruneisenExpansion.debye_pressure_derivative
- FormalChem.MaterialsAndSolidState.GruneisenExpansion.debye_isotropic_expansion
- FormalChem.MaterialsAndSolidState.GruneisenExpansion.debye_cubic_law
- FormalChem.MaterialsAndSolidState.GruneisenExpansion.debye_dulongPetit
- FormalChem.MaterialsAndSolidState.GruneisenExpansion.helmholtz_volumetric_formula
- FormalChem.MaterialsAndSolidState.GruneisenExpansion.helmholtz_capacity_difference
- FormalChem.MaterialsAndSolidState.GruneisenExpansion.helmholtz_capacity_ratio
- FormalChem.MaterialsAndSolidState.GruneisenExpansion.quadratic_helmholtz_example
audited_declarations_count: 28
watched_files:
- Chemlib/Foundations/Premises.lean
- Chemlib/Foundations/Units.lean
- Chemlib/MaterialsAndSolidState/DulongPetit.lean
- Chemlib/MaterialsAndSolidState/EinsteinHeatCapacity.lean
- Chemlib/Meta/Attributes.lean
- Chemlib/Meta/DimEq.lean
- Chemlib/Meta/SimpSets.lean
- Chemlib/StatisticalMechanics/BoltzmannGibbs.lean
- Chemlib/StatisticalMechanics/Equipartition.lean
- Chemlib/StatisticalMechanics/HarmonicOscillatorEnsemble.lean
- Chemlib/StatisticalMechanics/MicrocanonicalEnsemble.lean
- Chemlib/Thermodynamics/HeatCapacityRelations.lean
- Chemlib/Thermodynamics/MaxwellRelations.lean
- FormalChem/MaterialsAndSolidState/DebyeHeatCapacity.lean
- FormalChem/MaterialsAndSolidState/GruneisenExpansion.lean
- FormalChem/StatisticalMechanics/DebyeModel.lean
- FormalChem/StatisticalMechanics/EinsteinSolid.lean
- lake-manifest.json
- lean-toolchain
```
