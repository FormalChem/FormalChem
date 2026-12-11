import Conjectures.LowerEndotacticPersistence.Defs

namespace LowerEndotacticPersistence

open GAC.Persistence (dot)

variable {d : ℕ}

/-- Every essential reaction on the minimal essential source face points inward. -/
def IsDirEndotactic (N : RealReactionNetwork d) (r : Fin d → ℝ) : Prop :=
  ∀ e : Reaction N, dot r (rxnVec e) ≠ 0 →
    (∀ j : Reaction N, dot r (rxnVec j) ≠ 0 → dot r e.val.1 ≤ dot r j.val.1) →
      0 < dot r (rxnVec e)

def IsLowerEndotactic (N : RealReactionNetwork d) : Prop :=
  ∀ r : Fin d → ℝ, (∀ i, 0 ≤ r i) → IsDirEndotactic N r

def IsOrdinaryEndotactic (N : RealReactionNetwork d) : Prop :=
  ∀ r : Fin d → ℝ, IsDirEndotactic N r

theorem exists_single_strict_witness_of_dirEndotactic {N : RealReactionNetwork d}
    {r : Fin d → ℝ} (hdir : IsDirEndotactic N r)
    (hadverse : ∃ e : Reaction N, dot r (rxnVec e) < 0) :
    ∃ eStar : Reaction N, 0 < dot r (rxnVec eStar) ∧
      ∀ e : Reaction N, dot r (rxnVec e) < 0 → dot r eStar.val.1 < dot r e.val.1 := by
  classical
  let essential := Finset.univ.filter fun e : Reaction N => dot r (rxnVec e) ≠ 0
  have mem_essential (e : Reaction N) : e ∈ essential ↔ dot r (rxnVec e) ≠ 0 := by
    simp [essential]
  obtain ⟨a, ha⟩ := hadverse
  obtain ⟨j, hj, hmin⟩ := essential.exists_min_image (fun e => dot r e.val.1)
    ⟨a, (mem_essential a).mpr ha.ne⟩
  have hface (e : Reaction N) (he : dot r (rxnVec e) ≠ 0) :
      dot r j.val.1 ≤ dot r e.val.1 := hmin e ((mem_essential e).mpr he)
  refine ⟨j, hdir j ((mem_essential j).mp hj) hface, ?_⟩
  intro e he
  apply lt_of_not_ge
  intro hle
  exact (hdir e he.ne (fun k hk => hle.trans (hface k hk))).asymm he

theorem isDirEndotactic_iff_witness {N : RealReactionNetwork d} {r : Fin d → ℝ} :
    IsDirEndotactic N r ↔ ∀ e : Reaction N, dot r (rxnVec e) < 0 →
      ∃ j : Reaction N, 0 < dot r (rxnVec j) ∧ dot r j.val.1 < dot r e.val.1 := by
  constructor
  · intro hdir e he
    obtain ⟨j, hj, hlt⟩ := exists_single_strict_witness_of_dirEndotactic hdir ⟨e, he⟩
    exact ⟨j, hj, hlt e he⟩
  · intro hw e he hmin
    rcases lt_or_gt_of_ne he with hneg | hpos
    · obtain ⟨j, hj, hlt⟩ := hw e hneg
      exact (hlt.not_ge (hmin j hj.ne')).elim
    · exact hpos

theorem isLowerEndotactic_iff_witness {N : RealReactionNetwork d} :
    IsLowerEndotactic N ↔ ∀ r : Fin d → ℝ, (∀ i, 0 ≤ r i) →
      ∀ e : Reaction N, dot r (rxnVec e) < 0 →
        ∃ j : Reaction N, 0 < dot r (rxnVec j) ∧ dot r j.val.1 < dot r e.val.1 :=
  ⟨fun h r hr => isDirEndotactic_iff_witness.mp (h r hr),
   fun h r hr => isDirEndotactic_iff_witness.mpr (h r hr)⟩

theorem exists_single_strict_witness_of_lowerEndotactic {N : RealReactionNetwork d}
    (hN : IsLowerEndotactic N) {r : Fin d → ℝ} (hr : ∀ i, 0 ≤ r i)
    (hadverse : ∃ e : Reaction N, dot r (rxnVec e) < 0) :
    ∃ eStar : Reaction N, 0 < dot r (rxnVec eStar) ∧
      ∀ e : Reaction N, dot r (rxnVec e) < 0 → dot r eStar.val.1 < dot r e.val.1 :=
  exists_single_strict_witness_of_dirEndotactic (hN r hr) hadverse

end LowerEndotacticPersistence
