import Conjectures.LowerEndotacticPersistence.OneSidedBarrier

namespace LowerEndotacticPersistence

/-- Bounded positive trajectories have a common positive lower bound over the
entire rate box and initial box. -/
theorem uniform_persistence_of_lowerEndotactic_caratheodory
    {d : ℕ} (hd : 0 < d) (N : RealReactionNetwork d)
    (hN : IsLowerEndotactic N)
    {kmin kmax M δ₀ : ℝ}
    (hkmin : 0 < kmin) (hk : kmin ≤ kmax)
    (hM : 0 < M) (hδ₀ : 0 < δ₀) (hδM : δ₀ ≤ M) :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ (κ : ℝ → Reaction N → ℝ) (x₀ : Fin d → ℝ) (x : ℝ → Fin d → ℝ),
        IsAdmissibleRateHistory N kmin kmax κ →
        (∀ i, δ₀ ≤ x₀ i ∧ x₀ i ≤ M) →
        IsCaratheodorySolution N κ x₀ x →
        (∀ t : ℝ, 0 ≤ t → ∀ i : Fin d, x t i ≤ M) →
        ∀ t : ℝ, 0 ≤ t → ∀ i : Fin d, ε ≤ x t i :=
  match hd, hδM with
  | _, _ => uniform_persistence_of_lowerEndotactic_caratheodory_aux N hN hkmin hk hM hδ₀

private theorem persistent_trajectory {d : ℕ} (hd : 0 < d) (N : RealReactionNetwork d)
    (hN : IsLowerEndotactic N) {kmin kmax : ℝ} {κ : ℝ → Reaction N → ℝ}
    (hκ : IsAdmissibleRateHistory N kmin kmax κ)
    {x₀ : Fin d → ℝ} {x : ℝ → Fin d → ℝ} (hx : IsCaratheodorySolution N κ x₀ x)
    {M : ℝ} (hM : ∀ t : ℝ, 0 ≤ t → ∀ i : Fin d, x t i ≤ M) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, 0 ≤ t → ∀ i : Fin d, ε ≤ x t i := by
  classical
  let : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  obtain ⟨i, _, hi⟩ := Finset.univ.exists_min_image x₀ Finset.univ_nonempty
  have hpos : 0 < x₀ i := hx.1 ▸ hx.2.1 0 le_rfl i
  have hu (j : Fin d) : x₀ j ≤ M := hx.1 ▸ hM 0 le_rfl j
  obtain ⟨ε, hε, hbound⟩ := uniform_persistence_of_lowerEndotactic_caratheodory hd N hN
    hκ.1 hκ.2.1 (hpos.trans_le (hu i)) hpos (hu i)
  exact ⟨ε, hε, hbound κ x₀ x hκ (fun j => ⟨hi j (Finset.mem_univ j), hu j⟩) hx hM⟩

/-- Every species in a bounded positive Carathéodory trajectory has positive liminf. -/
theorem liminf_pos_of_lowerEndotactic_caratheodory
    {d : ℕ} (hd : 0 < d) (N : RealReactionNetwork d)
    (hN : IsLowerEndotactic N)
    {kmin kmax : ℝ} {κ : ℝ → Reaction N → ℝ}
    (hκ : IsAdmissibleRateHistory N kmin kmax κ)
    {x₀ : Fin d → ℝ} {x : ℝ → Fin d → ℝ}
    (hx : IsCaratheodorySolution N κ x₀ x)
    (hbdd : ∃ M : ℝ, ∀ t : ℝ, 0 ≤ t → ∀ i : Fin d, x t i ≤ M) :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ i : Fin d, ε ≤ Filter.liminf (fun t => x t i) Filter.atTop := by
  obtain ⟨M, hM⟩ := hbdd
  obtain ⟨ε, hε, hbound⟩ := persistent_trajectory hd N hN hκ hx hM
  refine ⟨ε, hε, fun i => Filter.le_liminf_of_le ?_ ?_⟩
  · apply Filter.isCoboundedUnder_ge_of_eventually_le Filter.atTop (f := fun t => x t i) (x := M)
    exact (Filter.eventually_ge_atTop 0).mono fun t ht => hM t ht i
  · exact (Filter.eventually_ge_atTop 0).mono fun t ht => hbound t ht i

/-- Classical mass-action systems with natural complexes inherit persistence
through the canonical real-complex embedding. -/
theorem bounded_persistent_of_lowerEndotactic
    {d : ℕ} (hd : 0 < d) (N : GAC.Persistence.ReactionNetwork d)
    (hN : IsLowerEndotactic (ofNatNetwork N))
    (κ : GAC.Persistence.Reaction N → ℝ) (hκ : ∀ e, 0 < κ e)
    (x₀ : Fin d → ℝ) (x : ℝ → Fin d → ℝ)
    (hx : GAC.Persistence.IsGlobalForwardSolution N κ x₀ x)
    (hpos : ∀ t : ℝ, 0 ≤ t → GAC.Persistence.PositiveState (x t))
    (hbdd : ∃ M : ℝ, ∀ t : ℝ, 0 ≤ t → ∀ i : Fin d, x t i ≤ M) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, 0 ≤ t → ∀ i : Fin d, ε ≤ x t i := by
  obtain ⟨M, hM⟩ := hbdd
  obtain ⟨lo, hi, hbox⟩ := exists_admissibleRateHistory_const (ofNatNetwork N)
    (fun e => κ ((ofNatReactionEquiv N).symm e)) (fun e => hκ ((ofNatReactionEquiv N).symm e))
  exact persistent_trajectory hd _ hN hbox (IsGlobalForwardSolution.toCaratheodory hx hpos) hM

end LowerEndotacticPersistence
