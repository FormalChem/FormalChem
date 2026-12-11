import Conjectures.LowerEndotacticPersistence.Main

namespace LowerEndotacticPersistence

open GAC.Persistence (massAction monomial dot HasReaction WeaklyReversible IsGlobalForwardSolution
  PositiveState)

noncomputable section

private abbrev Complex3 := Fin 3 → ℕ

/-- The reactions in order, with species coordinates X, Y, Z. -/
private def edge : Fin 7 → Complex3 × Complex3 :=
  ![(![1, 0, 0], ![1, 1, 0]),
    (![0, 1, 0], ![0, 1, 1]),
    (![0, 0, 1], ![1, 0, 1]),
    (![2, 0, 0], ![0, 0, 0]),
    (![0, 2, 0], ![0, 1, 0]),
    (![0, 0, 2], ![0, 0, 1]),
    (![0, 0, 3], ![0, 0, 4])]

private def edgeEmbedding : Fin 7 ↪ Complex3 × Complex3 :=
  ⟨edge, by decide +revert⟩

def blowup3DNatNetwork : GAC.Persistence.ReactionNetwork 3 where
  reactions := Finset.univ.map edgeEmbedding
  complexes := Finset.univ.image (fun k => (edge k).1) ∪ Finset.univ.image (fun k => (edge k).2)
  source_mem := by
    rintro _ he
    obtain ⟨k, _, rfl⟩ := Finset.mem_map.mp he
    exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ k))
  target_mem := by
    rintro _ he
    obtain ⟨k, _, rfl⟩ := Finset.mem_map.mp he
    exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ k))
  source_ne_target := by
    rintro _ he
    obtain ⟨k, _, rfl⟩ := Finset.mem_map.mp he
    exact (show ∀ i, (edge i).1 ≠ (edge i).2 by decide) k

def blowup3DNetwork := ofNatNetwork blowup3DNatNetwork

private def indexedReaction (k : Fin 7) : GAC.Persistence.Reaction blowup3DNatNetwork :=
  ⟨edge k, Finset.mem_map.mpr ⟨k, Finset.mem_univ _, rfl⟩⟩

private def reactionEquiv : Fin 7 ≃ GAC.Persistence.Reaction blowup3DNatNetwork :=
  Equiv.ofBijective indexedReaction
    ⟨fun _ _ h => edgeEmbedding.injective (congrArg Subtype.val h), by
      rintro ⟨e, he⟩
      obtain ⟨k, _, rfl⟩ := Finset.mem_map.mp he
      exact ⟨k, rfl⟩⟩

private def realReactionEquiv : Fin 7 ≃ Reaction blowup3DNetwork :=
  reactionEquiv.trans (ofNatReactionEquiv blowup3DNatNetwork)

private def rateTable : Fin 7 → ℝ := ![1, 1, 1, 1 / 2, 1, 2, 1]

def blowup3DRates (e : GAC.Persistence.Reaction blowup3DNatNetwork) : ℝ :=
  rateTable (reactionEquiv.symm e)

theorem blowup3DRates_pos (e : GAC.Persistence.Reaction blowup3DNatNetwork) :
    0 < blowup3DRates e := by
  obtain ⟨k, rfl⟩ := reactionEquiv.surjective e
  simp only [blowup3DRates, Equiv.symm_apply_apply]
  fin_cases k <;> norm_num [rateTable, Matrix.cons_val]

private theorem massAction_sum (x : Fin 3 → ℝ) (i : Fin 3) :
    massAction blowup3DNatNetwork blowup3DRates x i =
      ∑ k : Fin 7, rateTable k * monomial x (edge k).1 *
        (((edge k).2 i : ℝ) - ((edge k).1 i : ℝ)) := by
  unfold massAction
  rw [← reactionEquiv.sum_comp]
  simp only [blowup3DRates, Equiv.symm_apply_apply]
  rfl

theorem blowup3D_massAction (x : Fin 3 → ℝ) :
    massAction blowup3DNatNetwork blowup3DRates x =
      ![x 2 - (x 0) ^ 2, x 0 - (x 1) ^ 2, x 1 - 2 * (x 2) ^ 2 + (x 2) ^ 3] := by
  funext i
  rw [massAction_sum]
  fin_cases i <;>
    norm_num [Fin.sum_univ_succ, Fin.prod_univ_succ, rateTable, edge, monomial, Matrix.cons_val] <;>
    ring

private theorem sourceScore (r : Fin 3 → ℝ) (k : Fin 7) :
    dot r (realReactionEquiv k).val.1 =
      ![r 0, r 1, r 2, 2 * r 0, 2 * r 1, 2 * r 2, 3 * r 2] k := by
  change (∑ i, r i * ((edge k).1 i : ℝ)) = _
  fin_cases k <;> norm_num [Fin.sum_univ_succ, edge, Matrix.cons_val] <;> ring

private theorem driftScore (r : Fin 3 → ℝ) (k : Fin 7) :
    dot r (rxnVec (realReactionEquiv k)) =
      ![r 1, r 2, r 0, -(2 * r 0), -(r 1), -(r 2), r 2] k := by
  change (∑ i, r i * (((edge k).2 i : ℝ) - ((edge k).1 i : ℝ))) = _
  fin_cases k <;> norm_num [Fin.sum_univ_succ, edge, Matrix.cons_val]; ring

theorem blowup3D_isLowerEndotactic : IsLowerEndotactic blowup3DNetwork := by
  apply isLowerEndotactic_iff_witness.mpr
  intro r hr e hneg
  obtain ⟨k, rfl⟩ := realReactionEquiv.surjective e
  by_contra! h
  -- If none of the three cyclic reactions witnesses inward drift, its source
  -- must be at least as costly as the adverse source whenever its successor is positive.
  have cycle (j : Fin 7) := h (realReactionEquiv j)
  simp only [sourceScore, driftScore] at cycle
  have hxy := cycle 0
  have hyz := cycle 1
  have hzx := cycle 2
  clear cycle h
  rw [driftScore] at hneg
  have hx := hr 0
  have hy := hr 1
  have hz := hr 2
  fin_cases k <;> simp [Matrix.cons_val] at hneg hxy hyz hzx <;> grind

theorem blowup3D_not_ordinaryEndotactic : ¬ IsOrdinaryEndotactic blowup3DNetwork := by
  intro h
  let r : Fin 3 → ℝ := ![0, 0, -1]
  have hmin (j : Reaction blowup3DNetwork) :
      dot r (realReactionEquiv 6).val.1 ≤ dot r j.val.1 := by
    obtain ⟨k, rfl⟩ := realReactionEquiv.surjective j
    rw [sourceScore, sourceScore]
    fin_cases k <;> norm_num [r, Matrix.cons_val]
  have hneg : dot r (rxnVec (realReactionEquiv 6)) = -1 := by
    rw [driftScore]
    rfl
  have hpos := h r (realReactionEquiv 6) (by rw [hneg]; norm_num) (fun j _ => hmin j)
  linarith

theorem blowup3D_not_weaklyReversible : ¬ WeaklyReversible blowup3DNatNetwork := by
  intro h
  obtain ⟨next, hout, _⟩ := Relation.TransGen.head'_iff.mp (h (indexedReaction 3))
  obtain ⟨k, _, he⟩ := Finset.mem_map.mp hout
  exact (show ∀ i, (edge i).1 ≠ (edge 3).2 by decide) k (congrArg Prod.fst he)

open Set

theorem blowup3D_no_global_positive_solution_from_blowup_seed :
    ¬ ∃ x : ℝ → Fin 3 → ℝ, IsGlobalForwardSolution blowup3DNatNetwork blowup3DRates ![1, 1, 4] x ∧
      ∀ t : ℝ, 0 ≤ t → PositiveState (x t) := by
  rintro ⟨x, hx, hpos⟩
  let z (t : ℝ) := x t 2
  let v (t : ℝ) := x t 1 - 2 * z t ^ 2 + z t ^ 3
  have hz₀ : z 0 = 4 := congrFun hx.1 2
  have hz (t : ℝ) (ht : 0 ≤ t) : HasDerivAt z (v t) t := by
    have hd := hasDerivAt_pi.mp (hx.2 t ht) 2
    rw [blowup3D_massAction] at hd
    exact hd
  have growth {t : ℝ} (ht : 0 ≤ t) (htz : 3 ≤ z t) : z t ^ 2 < v t := by
    dsimp only [v]
    nlinarith [hpos t ht 1, mul_nonneg (sq_nonneg (z t)) (sub_nonneg.mpr htz)]
  let T : ℝ := 1 / 4
  have hT : 0 ≤ T := by norm_num [T]
  have hc : ContinuousOn z (Icc 0 T) := fun t ht => (hz t ht.1).continuousAt.continuousWithinAt
  have habove (t : ℝ) (ht : t ∈ Icc 0 T) : 3 < z t := by
    by_contra! hbad
    let A := Icc 0 T ∩ z ⁻¹' Iic 3
    have hclosed : IsClosed A := hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    let τ := sInf A
    have hleast : IsLeast A τ := hclosed.isLeast_csInf ⟨t, ht, hbad⟩ ⟨0, fun _ hs => hs.1.1⟩
    have hτ : τ ∈ Icc 0 T := hleast.1.1
    have hhit : z τ ≤ 3 := hleast.1.2
    have hmono : MonotoneOn z (Icc 0 τ) := by
      apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := v) (convex_Icc ..)
      · exact hc.mono (Icc_subset_Icc le_rfl hτ.2)
      · exact fun s hs => (hz s (interior_subset hs).1).hasDerivWithinAt
      · rw [interior_Icc]
        intro s hs
        have hbefore : 3 < z s := by
          by_contra! hlow
          exact hs.2.not_ge (hleast.2 (show s ∈ A from ⟨⟨hs.1.le, hs.2.le.trans hτ.2⟩, hlow⟩))
        exact (sq_nonneg _).trans (growth hs.1.le hbefore.le).le
    have hinc := hmono (left_mem_Icc.mpr hτ.1) (right_mem_Icc.mpr hτ.1) hτ.1
    linarith
  let w (t : ℝ) := (z t)⁻¹ + t
  have hw (t : ℝ) (ht : 0 ≤ t) : HasDerivAt w (-v t / z t ^ 2 + 1) t :=
    ((hz t ht).inv (hpos t ht 2).ne').add (hasDerivAt_id t)
  have hanti : AntitoneOn w (Icc 0 T) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc ..)
    · exact fun s hs => (hw s hs.1).continuousAt.continuousWithinAt
    · exact fun s hs => (hw s (interior_subset hs).1).hasDerivWithinAt
    · intro s hs
      have hmem : s ∈ Icc 0 T := interior_subset hs
      have hsq : 0 < z s ^ 2 := sq_pos_of_pos (hpos s hmem.1 2)
      have hg := growth hmem.1 (habove s hmem).le
      rw [← le_sub_iff_add_le, div_le_iff₀ hsq]
      linarith
  have hend := hanti (left_mem_Icc.mpr hT) (right_mem_Icc.mpr hT) hT
  change (z T)⁻¹ + T ≤ (z 0)⁻¹ + 0 at hend
  have hstart : (z 0)⁻¹ + 0 = T := by rw [hz₀]; norm_num [T]
  rw [hstart] at hend
  have hpositive : 0 < (z T)⁻¹ := inv_pos.mpr (hpos T hT 2)
  linarith only [hend, hpositive]

theorem blowup3D_has_bounded_solution_and_persistent :
    (∃ x : ℝ → Fin 3 → ℝ, IsGlobalForwardSolution blowup3DNatNetwork blowup3DRates ![1, 1, 1] x ∧
      (∀ t : ℝ, 0 ≤ t → PositiveState (x t)) ∧
      (∃ M : ℝ, ∀ t : ℝ, 0 ≤ t → ∀ i : Fin 3, x t i ≤ M)) ∧
    (∀ κ : GAC.Persistence.Reaction blowup3DNatNetwork → ℝ, (∀ e, 0 < κ e) →
      ∀ (x₀ : Fin 3 → ℝ) (x : ℝ → Fin 3 → ℝ), IsGlobalForwardSolution blowup3DNatNetwork κ x₀ x →
        (∀ t : ℝ, 0 ≤ t → PositiveState (x t)) →
        (∃ M : ℝ, ∀ t : ℝ, 0 ≤ t → ∀ i : Fin 3, x t i ≤ M) →
        ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, 0 ≤ t → ∀ i : Fin 3, ε ≤ x t i) := by
  constructor
  · let p : Fin 3 → ℝ := ![1, 1, 1]
    have heq : massAction blowup3DNatNetwork blowup3DRates p = 0 := by
      rw [blowup3D_massAction]
      funext i
      fin_cases i <;> norm_num [p, Matrix.cons_val]
    refine ⟨fun _ => p, ⟨rfl, ?_⟩, ?_, 1, ?_⟩
    · intro t _
      rw [heq]
      exact hasDerivAt_const t p
    · intro _ _ i
      fin_cases i <;> norm_num [p, Matrix.cons_val]
    · intro _ _ i
      fin_cases i <;> norm_num [p, Matrix.cons_val]
  · exact bounded_persistent_of_lowerEndotactic (by decide) blowup3DNatNetwork
      blowup3D_isLowerEndotactic

end

end LowerEndotacticPersistence
