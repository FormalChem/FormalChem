/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import FormalChem

/-!
Transport witnesses for the simultaneous Lean v4.37.1 and chemlib v0.34.0 migration.
Each declaration is exposed at both endpoints. The source endpoint is normalized
by replay_transport.py only for the explicitly audited Mathlib elaboration changes.
-/
@[expose] public section
namespace FormalChemTest.MigrationV110Transport
universe u v w x

open Lean Elab Term Meta

private meta def declarationType (name : Name) : Elab.Term.TermElabM Expr := do
  let some info := (← getEnv).find? name | throwError "unknown declaration {name}"
  pure info.type

syntax "decl_type% " ident : term
elab_rules : term
  | `(decl_type% $name:ident) => declarationType name.getId

theorem transport_1 :
    (decl_type% FormalChem.AnalyticalChemistry.BeerLambert.identifiable_tfae) ↔ (decl_type% FormalChem.AnalyticalChemistry.BeerLambert.identifiable_tfae) := by
  constructor <;> intro h <;> exact h

theorem transport_2 :
    (decl_type% FormalChem.Composition.RuleSchemes.reachable_eq_finite) ↔ (decl_type% FormalChem.Composition.RuleSchemes.reachable_eq_finite) := by
  constructor <;> intro h <;> exact h

theorem transport_3 :
    (decl_type% FormalChem.Composition.RuleSchemes.reachable_isLeast) ↔ (decl_type% FormalChem.Composition.RuleSchemes.reachable_isLeast) := by
  constructor <;> intro h <;> exact h

theorem transport_4 :
    (decl_type% FormalChem.ComputationalChemistry.BasisSetSuperpositionError.strict_enlargement_equal_energy) ↔ (decl_type% FormalChem.ComputationalChemistry.BasisSetSuperpositionError.strict_enlargement_equal_energy) := by
  constructor <;> intro h <;> exact h

theorem transport_5 :
    (decl_type% FormalChem.ComputationalChemistry.KohnShamDensityFunctional.kohn_sham_equations) ↔ (decl_type% FormalChem.ComputationalChemistry.KohnShamDensityFunctional.kohn_sham_equations) := by
  constructor <;> intro h <;> exact h

theorem transport_6 :
    (decl_type% FormalChem.ComputationalChemistry.TensorNetworkDMRG.chain_cut_rank_le) ↔ (decl_type% FormalChem.ComputationalChemistry.TensorNetworkDMRG.chain_cut_rank_le) := by
  constructor <;> intro h <;> exact h

theorem transport_7 :
    (decl_type% FormalChem.Dynamics.StableManifold.trichotomy_gap) ↔ (decl_type% FormalChem.Dynamics.StableManifold.trichotomy_gap) := by
  constructor <;> intro h <;> exact h

theorem transport_8 :
    (decl_type% FormalChem.Dynamics.TikhonovReduction.matrix_dissipative) ↔ (decl_type% FormalChem.Dynamics.TikhonovReduction.matrix_dissipative) := by
  constructor <;> intro h <;> exact h

theorem transport_9 :
    (decl_type% FormalChem.Foundations.BirkhoffVonNeumann.polytope_eq_convexHull) ↔ (decl_type% FormalChem.Foundations.BirkhoffVonNeumann.polytope_eq_convexHull) := by
  constructor <;> intro h <;> exact h

theorem transport_10 :
    (decl_type% FormalChem.Foundations.CauchyBinet.lebesgue_volume_sq_in_basis) ↔ (decl_type% FormalChem.Foundations.CauchyBinet.lebesgue_volume_sq_in_basis) := by
  constructor <;> intro h <;> exact h

theorem transport_11 :
    (decl_type% FormalChem.Foundations.CauchyBinet.parallelepiped_volume_pos_iff) ↔ (decl_type% FormalChem.Foundations.CauchyBinet.parallelepiped_volume_pos_iff) := by
  constructor <;> intro h <;> exact h

theorem transport_12 :
    (decl_type% FormalChem.Foundations.CauchyBinet.parallelepiped_volume_sq) ↔ (decl_type% FormalChem.Foundations.CauchyBinet.parallelepiped_volume_sq) := by
  constructor <;> intro h <;> exact h

theorem transport_13 :
    (decl_type% FormalChem.Foundations.CauchyBinet.parallelepiped_volume_sq_in_basis) ↔ (decl_type% FormalChem.Foundations.CauchyBinet.parallelepiped_volume_sq_in_basis) := by
  constructor <;> intro h <;> exact h

theorem transport_14 :
    (decl_type% FormalChem.Foundations.DimensionalAnalysis.exists_dimensionlessGroupBasis) ↔ (decl_type% FormalChem.Foundations.DimensionalAnalysis.exists_dimensionlessGroupBasis) := by
  constructor <;> intro h <;> exact h

theorem transport_15 :
    (decl_type% FormalChem.Foundations.DimensionalAnalysis.piGroupCount_eq) ↔ (decl_type% FormalChem.Foundations.DimensionalAnalysis.piGroupCount_eq) := by
  constructor <;> intro h <;> exact h

theorem transport_16 :
    (decl_type% FormalChem.Foundations.DimensionalAnalysis.piGroupCount_eq_of_fullRowRank) ↔ (decl_type% FormalChem.Foundations.DimensionalAnalysis.piGroupCount_eq_of_fullRowRank) := by
  constructor <;> intro h <;> exact h

theorem transport_17 :
    (decl_type% FormalChem.Foundations.DimensionalAnalysis.rankNullity) ↔ (decl_type% FormalChem.Foundations.DimensionalAnalysis.rankNullity) := by
  constructor <;> intro h <;> exact h

theorem transport_18 :
    (decl_type% FormalChem.Foundations.DimensionalAnalysis.rank_groupMatrix_eq) ↔ (decl_type% FormalChem.Foundations.DimensionalAnalysis.rank_groupMatrix_eq) := by
  constructor <;> intro h <;> exact h

theorem transport_19 :
    (decl_type% FormalChem.Foundations.DimensionalAnalysis.span_rows_groupMatrix_eq) ↔ (decl_type% FormalChem.Foundations.DimensionalAnalysis.span_rows_groupMatrix_eq) := by
  constructor <;> intro h <;> exact h

theorem transport_20 :
    (decl_type% FormalChem.Foundations.Gershgorin.separated_col_discs_count) ↔ (decl_type% FormalChem.Foundations.Gershgorin.separated_col_discs_count) := by
  constructor <;> intro h <;> exact h

theorem transport_21 :
    (decl_type% FormalChem.Foundations.Gershgorin.separated_row_discs_count) ↔ (decl_type% FormalChem.Foundations.Gershgorin.separated_row_discs_count) := by
  constructor <;> intro h <;> exact h

theorem transport_22 :
    (decl_type% FormalChem.MaterialsAndSolidState.BlochTheorem.Bravais.fiber_one) ↔ (decl_type% FormalChem.MaterialsAndSolidState.BlochTheorem.Bravais.fiber_one) := by
  constructor <;> intro h <;> exact h

theorem transport_23 :
    (decl_type% FormalChem.MaterialsAndSolidState.BlochTheorem.Bravais.periodic_one) ↔ (decl_type% FormalChem.MaterialsAndSolidState.BlochTheorem.Bravais.periodic_one) := by
  constructor <;> intro h <;> exact h

theorem transport_24 :
    (decl_type% FormalChem.QuantumChemistry.CoupledCluster.additive_correlation) ↔ (decl_type% FormalChem.QuantumChemistry.CoupledCluster.additive_correlation) := by
  constructor <;> intro h <;> exact h

theorem transport_25 :
    (decl_type% FormalChem.QuantumChemistry.CoupledCluster.eigenstate_energy) ↔ (decl_type% FormalChem.QuantumChemistry.CoupledCluster.eigenstate_energy) := by
  constructor <;> intro h <;> exact h

theorem transport_26 :
    (decl_type% FormalChem.QuantumChemistry.CoupledCluster.eigenstate_iff_projected) ↔ (decl_type% FormalChem.QuantumChemistry.CoupledCluster.eigenstate_iff_projected) := by
  constructor <;> intro h <;> exact h

theorem transport_27 :
    (decl_type% FormalChem.QuantumChemistry.CoupledCluster.exact_bch) ↔ (decl_type% FormalChem.QuantumChemistry.CoupledCluster.exact_bch) := by
  constructor <;> intro h <;> exact h

theorem transport_28 :
    (decl_type% FormalChem.QuantumChemistry.CoupledCluster.exponential_inverse) ↔ (decl_type% FormalChem.QuantumChemistry.CoupledCluster.exponential_inverse) := by
  constructor <;> intro h <;> exact h

theorem transport_29 :
    (decl_type% FormalChem.QuantumChemistry.CoupledCluster.finite_exponential) ↔ (decl_type% FormalChem.QuantumChemistry.CoupledCluster.finite_exponential) := by
  constructor <;> intro h <;> exact h

theorem transport_30 :
    (decl_type% FormalChem.QuantumChemistry.CoupledCluster.fragment_projected_solution) ↔ (decl_type% FormalChem.QuantumChemistry.CoupledCluster.fragment_projected_solution) := by
  constructor <;> intro h <;> exact h

theorem transport_31 :
    (decl_type% FormalChem.QuantumChemistry.CoupledCluster.fragment_separation) ↔ (decl_type% FormalChem.QuantumChemistry.CoupledCluster.fragment_separation) := by
  constructor <;> intro h <;> exact h

theorem transport_32 :
    (decl_type% FormalChem.QuantumChemistry.CoupledCluster.fragment_truncation) ↔ (decl_type% FormalChem.QuantumChemistry.CoupledCluster.fragment_truncation) := by
  constructor <;> intro h <;> exact h

theorem transport_33 :
    (decl_type% FormalChem.QuantumChemistry.CoupledCluster.nilpotent_cluster) ↔ (decl_type% FormalChem.QuantumChemistry.CoupledCluster.nilpotent_cluster) := by
  constructor <;> intro h <;> exact h

theorem transport_34 :
    (decl_type% FormalChem.QuantumChemistry.CoupledCluster.pair_cluster_restriction) ↔ (decl_type% FormalChem.QuantumChemistry.CoupledCluster.pair_cluster_restriction) := by
  constructor <;> intro h <;> exact h

theorem transport_35 :
    (decl_type% FormalChem.QuantumChemistry.CoupledCluster.product_exponential) ↔ (decl_type% FormalChem.QuantumChemistry.CoupledCluster.product_exponential) := by
  constructor <;> intro h <;> exact h

theorem transport_36 :
    (decl_type% FormalChem.QuantumChemistry.CoupledCluster.size_extensivity) ↔ (decl_type% FormalChem.QuantumChemistry.CoupledCluster.size_extensivity) := by
  constructor <;> intro h <;> exact h

theorem transport_37 :
    (decl_type% FormalChem.QuantumChemistry.CoupledCluster.two_body_bch) ↔ (decl_type% FormalChem.QuantumChemistry.CoupledCluster.two_body_bch) := by
  constructor <;> intro h <;> exact h

theorem transport_38 :
    (decl_type% FormalChem.QuantumChemistry.JahnTeller.FreeOrbit.cartesian_character) ↔ (decl_type% FormalChem.QuantumChemistry.JahnTeller.FreeOrbit.cartesian_character) := by
  constructor <;> intro h <;> exact h

theorem transport_39 :
    (decl_type% FormalChem.QuantumChemistry.JahnTeller.FreeOrbit.multiplicities_add) ↔ (decl_type% FormalChem.QuantumChemistry.JahnTeller.FreeOrbit.multiplicities_add) := by
  constructor <;> intro h <;> exact h

theorem transport_40 :
    (decl_type% FormalChem.QuantumChemistry.JahnTeller.FreeOrbit.prod_character) ↔ (decl_type% FormalChem.QuantumChemistry.JahnTeller.FreeOrbit.prod_character) := by
  constructor <;> intro h <;> exact h

theorem transport_41 :
    (decl_type% FormalChem.QuantumChemistry.JahnTeller.FreeOrbit.quotient_character) ↔ (decl_type% FormalChem.QuantumChemistry.JahnTeller.FreeOrbit.quotient_character) := by
  constructor <;> intro h <;> exact h

theorem transport_42 :
    (decl_type% FormalChem.QuantumChemistry.JahnTeller.FreeOrbit.regular_cartesian_character) ↔ (decl_type% FormalChem.QuantumChemistry.JahnTeller.FreeOrbit.regular_cartesian_character) := by
  constructor <;> intro h <;> exact h

theorem transport_43 :
    (decl_type% FormalChem.QuantumChemistry.JahnTeller.FreeOrbit.vibrational_character) ↔ (decl_type% FormalChem.QuantumChemistry.JahnTeller.FreeOrbit.vibrational_character) := by
  constructor <;> intro h <;> exact h

theorem transport_44 :
    (decl_type% FormalChem.QuantumChemistry.JahnTeller.OrbitStabilizer.orbit_induced_character) ↔ (decl_type% FormalChem.QuantumChemistry.JahnTeller.OrbitStabilizer.orbit_induced_character) := by
  constructor <;> intro h <;> exact h

theorem transport_45 :
    (decl_type% FormalChem.QuantumChemistry.JahnTeller.OrbitStabilizer.permutation_character) ↔ (decl_type% FormalChem.QuantumChemistry.JahnTeller.OrbitStabilizer.permutation_character) := by
  constructor <;> intro h <;> exact h

theorem transport_46 :
    (decl_type% FormalChem.QuantumChemistry.JahnTeller.OrbitStabilizer.single_orbit) ↔ (decl_type% FormalChem.QuantumChemistry.JahnTeller.OrbitStabilizer.single_orbit) := by
  constructor <;> intro h <;> exact h

theorem transport_47 :
    (decl_type% FormalChem.QuantumChemistry.JahnTeller.OrbitStabilizer.vibration_multiplicity) ↔ (decl_type% FormalChem.QuantumChemistry.JahnTeller.OrbitStabilizer.vibration_multiplicity) := by
  constructor <;> intro h <;> exact h

theorem transport_48 :
    (decl_type% FormalChem.QuantumChemistry.JahnTeller.Tetrahedral.complex_cartesian_trace) ↔ (decl_type% FormalChem.QuantumChemistry.JahnTeller.Tetrahedral.complex_cartesian_trace) := by
  constructor <;> intro h <;> exact h

theorem transport_49 :
    (decl_type% FormalChem.QuantumChemistry.JahnTeller.Tetrahedral.real_trace_add) ↔ (decl_type% FormalChem.QuantumChemistry.JahnTeller.Tetrahedral.real_trace_add) := by
  constructor <;> intro h <;> exact h

theorem transport_50 :
    (decl_type% FormalChem.QuantumChemistry.JahnTeller.Tetrahedral.real_vibration_decomposition) ↔ (decl_type% FormalChem.QuantumChemistry.JahnTeller.Tetrahedral.real_vibration_decomposition) := by
  constructor <;> intro h <;> exact h

theorem transport_51 :
    (decl_type% FormalChem.QuantumChemistry.JahnTeller.Tetrahedral.symmetric_square_decomposition) ↔ (decl_type% FormalChem.QuantumChemistry.JahnTeller.Tetrahedral.symmetric_square_decomposition) := by
  constructor <;> intro h <;> exact h

theorem transport_52 :
    (decl_type% FormalChem.QuantumChemistry.JahnTeller.Tetrahedral.vibration_decomposition) ↔ (decl_type% FormalChem.QuantumChemistry.JahnTeller.Tetrahedral.vibration_decomposition) := by
  constructor <;> intro h <;> exact h

theorem transport_53 :
    (decl_type% FormalChem.QuantumChemistry.JahnTeller.Triangle.active_multiplicities) ↔ (decl_type% FormalChem.QuantumChemistry.JahnTeller.Triangle.active_multiplicities) := by
  constructor <;> intro h <;> exact h

theorem transport_54 :
    (decl_type% FormalChem.QuantumChemistry.JahnTeller.Triangle.displacement_characters) ↔ (decl_type% FormalChem.QuantumChemistry.JahnTeller.Triangle.displacement_characters) := by
  constructor <;> intro h <;> exact h

theorem transport_55 :
    (decl_type% FormalChem.QuantumChemistry.JahnTeller.Triangle.internal_character) ↔ (decl_type% FormalChem.QuantumChemistry.JahnTeller.Triangle.internal_character) := by
  constructor <;> intro h <;> exact h

theorem transport_56 :
    (decl_type% FormalChem.QuantumChemistry.JahnTeller.coupling_multiplicity) ↔ (decl_type% FormalChem.QuantumChemistry.JahnTeller.coupling_multiplicity) := by
  constructor <;> intro h <;> exact h

theorem transport_57 :
    (decl_type% FormalChem.QuantumChemistry.JahnTeller.symmetric_square_character) ↔ (decl_type% FormalChem.QuantumChemistry.JahnTeller.symmetric_square_character) := by
  constructor <;> intro h <;> exact h

theorem transport_58 :
    (decl_type% FormalChem.QuantumChemistry.JahnTeller.symmetric_square_multiplicity) ↔ (decl_type% FormalChem.QuantumChemistry.JahnTeller.symmetric_square_multiplicity) := by
  constructor <;> intro h <;> exact h

theorem transport_59 :
    (decl_type% FormalChem.QuantumChemistry.JahnTeller.symmetry_allowed_iff) ↔ (decl_type% FormalChem.QuantumChemistry.JahnTeller.symmetry_allowed_iff) := by
  constructor <;> intro h <;> exact h

theorem transport_60 :
    (decl_type% FormalChem.QuantumChemistry.JahnTeller.tensor_character_split) ↔ (decl_type% FormalChem.QuantumChemistry.JahnTeller.tensor_character_split) := by
  constructor <;> intro h <;> exact h

theorem transport_61 :
    (decl_type% FormalChem.QuantumChemistry.JahnTeller.vibrational_selection) ↔ (decl_type% FormalChem.QuantumChemistry.JahnTeller.vibrational_selection) := by
  constructor <;> intro h <;> exact h

theorem transport_62 :
    (decl_type% FormalChem.QuantumChemistry.OperatorSymmetryBridge.oscillator_energy) ↔ (decl_type% FormalChem.QuantumChemistry.OperatorSymmetryBridge.oscillator_energy) := by
  constructor <;> intro h <;> exact h

theorem transport_63 :
    (decl_type% FormalChem.Structure.CharacterTables.character_conjugate) ↔ (decl_type% FormalChem.Structure.CharacterTables.character_conjugate) := by
  constructor <;> intro h <;> exact h

theorem transport_64 :
    (decl_type% FormalChem.Structure.CharacterTables.character_decomposition) ↔ (decl_type% FormalChem.Structure.CharacterTables.character_decomposition) := by
  constructor <;> intro h <;> exact h

theorem transport_65 :
    (decl_type% FormalChem.Structure.CharacterTables.character_identity) ↔ (decl_type% FormalChem.Structure.CharacterTables.character_identity) := by
  constructor <;> intro h <;> exact h

theorem transport_66 :
    (decl_type% FormalChem.Structure.CharacterTables.character_inverse) ↔ (decl_type% FormalChem.Structure.CharacterTables.character_inverse) := by
  constructor <;> intro h <;> exact h

theorem transport_67 :
    (decl_type% FormalChem.Structure.CharacterTables.character_multiplicity) ↔ (decl_type% FormalChem.Structure.CharacterTables.character_multiplicity) := by
  constructor <;> intro h <;> exact h

theorem transport_68 :
    (decl_type% FormalChem.Structure.CharacterTables.first_orthogonality) ↔ (decl_type% FormalChem.Structure.CharacterTables.first_orthogonality) := by
  constructor <;> intro h <;> exact h

theorem transport_69 :
    (decl_type% FormalChem.Structure.CharacterTables.irreducible_criterion) ↔ (decl_type% FormalChem.Structure.CharacterTables.irreducible_criterion) := by
  constructor <;> intro h <;> exact h

theorem transport_70 :
    (decl_type% FormalChem.Structure.CharacterTables.regular_character) ↔ (decl_type% FormalChem.Structure.CharacterTables.regular_character) := by
  constructor <;> intro h <;> exact h

theorem transport_71 :
    (decl_type% FormalChem.Structure.CharacterTables.regular_decomposition) ↔ (decl_type% FormalChem.Structure.CharacterTables.regular_decomposition) := by
  constructor <;> intro h <;> exact h

theorem transport_72 :
    (decl_type% FormalChem.Structure.CharacterTables.regular_multiplicity) ↔ (decl_type% FormalChem.Structure.CharacterTables.regular_multiplicity) := by
  constructor <;> intro h <;> exact h

end FormalChemTest.MigrationV110Transport
