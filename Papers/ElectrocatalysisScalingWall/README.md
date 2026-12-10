# The Universal Scaling Wall for Four-Electron OER/ORR

Formalization of the thermodynamic bound that a linear scaling relation imposes on the four-electron oxygen evolution and reduction cycles, together with the criterion under which the bound is attained exactly.

**Source.** This suite formalizes a standard model rather than transcribing one publication: the four-electron OER/ORR cycle with a linear relation between two adsorbed-intermediate formation energies. The cycle, the step family and the scaling hypothesis are fixed in `Defs.lean`.

**Catalog entry.** `M4-A4` — `proved`, `standard_only`, 21 theorems.

## Theorem mapping

| Result | Lean declaration |
|---|---|
| The four step energies of the cycle sum to $4U$ at equilibrium potential $U$ | `oerSteps_sum` |
| Every step vector satisfying the scaling relation lies in the parametrized family | `oerScalingFamily_eq_oerSteps` |
| The scaling relation fixes the sum of the first pair, and cycle closure fixes the sum of the complementary pair | `oerScalingFamily_pairSum`, `oerScalingFamily_complementSum` |
| For any two indices whose entries sum to $c$, half that sum is at most the supremum and at least the infimum | `pair_le_sup`, `inf_le_pair` |
| Scaling wall: $\max(c/2,\; 2U - c/2)$ bounds the limiting step energy | `oer_scaling_wall_lower` |
| Overpotential lower bounds for OER and for ORR | `oer_overpotential_lower`, `orr_overpotential_lower` |
| The bounds are sharp: an explicit family attains each of them | `oer_sharp`, `orr_sharp` |
| Equality conditions for the wall, in both directions | `oer_wall_eq_iff`, `oer_wall_eq_iff_lower` |
| A numerical instance at the experimental triple $(0.86, 2.46, 4.06)$ eV and $U = 1.23$ V | `oer_wall_value_3_2` |
| The wall vanishes exactly when the scaling intercept equals $2U$ | `oer_wall_zero_at_c_eq_two_U` |
| An exact breaking witness whenever the intercept differs from $2U$ | `wall_breaking_witness` |
| Flat-face characterization: zero overpotential exactly when every step energy equals $U$ | `flat_face_sup_iff`, `flat_face_overpotential_iff` |
| Chain version for a bond-indexed step family, with sharpness and a cardinality statement | `chain_wall`, `chain_sharp`, `chain_card` |

All declarations live in `Papers.ElectrocatalysisScalingWall.Statement`.

## Assumptions

- **Scaling relation.** `ModelAssumptions` carries the single field `scaling : dG_OOH = dG_OH + c`. This is the empirical content of the model; everything else is algebra on the cycle.
- **Cycle closure.** The fourth step closes the cycle, so its energy is determined by the other three and by the equilibrium potential. The theorems quantify over all admissible step vectors, not over a fitted one.
- **Units.** Step energies are in electronvolts and the overpotential is a difference of energies, so no unit conversion or dimensional check is performed inside the proofs.
- **What is bounded.** The results bound limiting-step energies and theoretical overpotentials. They do not model kinetics, barriers, coverage dependence, or the solvation of intermediates.

## File layout

| File | Role |
|---|---|
| `Defs.lean` | Cycle, step family, scaling hypothesis, overpotential, witness family |
| `ScalingWall.lean` | Pair-sum bounds, the wall, sharpness, equality conditions, chain version |
| `Statement.lean` | Public theorem statements, one per result |

## Verification

```bash
bash scripts/build_all.sh
scripts/verify_axioms.sh --profile standard_only Papers.ElectrocatalysisScalingWall.Statement \
  Papers.ElectrocatalysisScalingWall.oer_scaling_wall_lower \
  Papers.ElectrocatalysisScalingWall.oer_overpotential_lower \
  Papers.ElectrocatalysisScalingWall.orr_overpotential_lower \
  Papers.ElectrocatalysisScalingWall.oer_sharp \
  Papers.ElectrocatalysisScalingWall.orr_sharp \
  Papers.ElectrocatalysisScalingWall.oer_wall_eq_iff \
  Papers.ElectrocatalysisScalingWall.oer_wall_zero_at_c_eq_two_U \
  Papers.ElectrocatalysisScalingWall.wall_breaking_witness \
  Papers.ElectrocatalysisScalingWall.chain_wall \
  Papers.ElectrocatalysisScalingWall.chain_sharp
```

## Not formalized

Kinetic overpotentials, potential-dependent coverages, explicit solvent and interfacial field effects, and the microscopic origin of the scaling relation are outside this suite. The statement file is hash-locked in `scripts/statement_hashes.json`; changing it requires updating the lock in the same reviewed commit.
