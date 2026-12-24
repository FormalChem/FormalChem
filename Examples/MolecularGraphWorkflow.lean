/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
module

public import FormalChem.Structure.TreeIsomorphism
public import FormalChem.Structure.StereoisomerCounting
public import FormalChem.Structure.DegreeBoundedTrees

@[expose] public section

namespace Examples.MolecularGraphWorkflow

open FormalChem.Structure TreeIsomorphism DegreeBoundedTrees
open ChiralityCriterion

-- Enumerate the C₄ skeletons and match a relabelled sample to the linear one.
-- At the branched carbon, the three methyl groups share one ligand label.
example :
    PowerSeries.coeff 4 freeSeries = 2 ∧
    LabelledTreeIso reindexedButane butane ∧
    ¬ LabelledTreeIso reindexedButane isobutane ∧
    Achiral (tetrahedron ![0, 1, 1, (1 : ℕ)]) := by
  refine ⟨butane_dissymmetry.2.2, ?_, ?_, ?_⟩
  · exact (labelledTreeIso_iff_unrootedCanon _ _).mpr butane_reindexing.2.symm
  · intro iso
    have same := (labelledTreeIso_iff_unrootedCanon _ _).mp iso
    exact butane_isobutane_distinguished.1 (butane_reindexing.2.trans same)
  · apply (StereoisomerCounting.tetrahedral_achiral_iff _).mpr
    intro inj
    exact (by decide : (1 : Fin 4) ≠ 2) (inj (by norm_num))

end Examples.MolecularGraphWorkflow
