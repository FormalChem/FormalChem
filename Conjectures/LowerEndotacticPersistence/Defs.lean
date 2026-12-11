import Mathlib
import GAC.Persistence.Model.Network
import GAC.Persistence.Model.Smoothness

namespace LowerEndotacticPersistence

open MeasureTheory
open GAC.Persistence (PositiveState dot)
open scoped BigOperators

noncomputable section

structure RealReactionNetwork (d : ℕ) where
  reactions : Finset ((Fin d → ℝ) × (Fin d → ℝ))
  source_ne_target : ∀ e ∈ reactions, e.1 ≠ e.2

abbrev Reaction {d : ℕ} (N : RealReactionNetwork d) :=
  {e : (Fin d → ℝ) × (Fin d → ℝ) // e ∈ N.reactions}

def complexes {d : ℕ} (N : RealReactionNetwork d) : Finset (Fin d → ℝ) := by
  classical
  exact N.reactions.image Prod.fst ∪ N.reactions.image Prod.snd

def rxnVec {d : ℕ} {N : RealReactionNetwork d} (e : Reaction N) : Fin d → ℝ :=
  fun i => e.val.2 i - e.val.1 i

def realMonomial {d : ℕ} (x y : Fin d → ℝ) : ℝ :=
  Real.exp (∑ i, y i * Real.log (x i))

variable {d : ℕ}

theorem realMonomial_pos (x y : Fin d → ℝ) : 0 < realMonomial x y :=
  Real.exp_pos _

theorem realMonomial_eq_nat_monomial {x : Fin d → ℝ} (hx : PositiveState x)
    (y : Fin d → ℕ) :
    realMonomial x (fun i => (y i : ℝ)) = GAC.Persistence.monomial x y := by
  simp [realMonomial, GAC.Persistence.monomial, Real.exp_sum, Real.exp_nat_mul, Real.exp_log (hx _)]

theorem realMonomial_rpow {h : ℝ} (hh : 0 < h) (p y : Fin d → ℝ) :
    realMonomial (fun i => h ^ p i) y = h ^ (dot p y) := by
  simp only [realMonomial, Real.rpow_def_of_pos hh, Real.log_exp, dot, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem realMonomial_le_of_exponent_gap {h H : ℝ} (hh : 0 < h) (h₁ : h ≤ 1)
    (p y z : Fin d → ℝ) (hgap : H ≤ dot p (fun i => z i - y i)) :
    realMonomial (fun i => h ^ p i) z ≤ h ^ H * realMonomial (fun i => h ^ p i) y := by
  rw [realMonomial_rpow hh, realMonomial_rpow hh, ← Real.rpow_add hh]
  apply Real.rpow_le_rpow_of_exponent_ge hh h₁
  simpa [dot, mul_sub, Finset.sum_sub_distrib, le_sub_iff_add_le] using hgap

theorem realMonomial_mul_pos {D x : Fin d → ℝ} (hD : PositiveState D)
    (hx : PositiveState x) (y : Fin d → ℝ) :
    realMonomial (fun i => D i * x i) y = realMonomial D y * realMonomial x y := by
  simp [realMonomial, Real.log_mul (hD _).ne' (hx _).ne', mul_add, Finset.sum_add_distrib,
    Real.exp_add]

theorem realMonomial_div_const {x : Fin d → ℝ} (hx : PositiveState x)
    {S : ℝ} (hS : 0 < S) (y : Fin d → ℝ) :
    realMonomial x y = S ^ (∑ i, y i) * realMonomial (fun i => x i / S) y := by
  have h := realMonomial_mul_pos (D := fun _ => S) (x := fun i => x i / S)
    (fun _ => hS) (fun i => div_pos (hx i) hS) y
  have hc : realMonomial (fun _ : Fin d => S) y = S ^ (∑ i, y i) := by
    rw [realMonomial, ← Finset.sum_mul, mul_comm, Real.rpow_def_of_pos hS]
  simpa [hc, mul_div_cancel₀, hS.ne', mul_comm S] using h

theorem realMonomial_neg_mul (D y : Fin d → ℝ) :
    realMonomial D (-y) * realMonomial D y = 1 := by
  simp [realMonomial, neg_mul, Finset.sum_neg_distrib, ← Real.exp_add]

def realMassAction (N : RealReactionNetwork d) (κ : Reaction N → ℝ)
    (x : Fin d → ℝ) : Fin d → ℝ :=
  fun i => ∑ e : Reaction N, κ e * realMonomial x e.val.1 * rxnVec e i

def IsAdmissibleRateHistory (N : RealReactionNetwork d) (kmin kmax : ℝ)
    (κ : ℝ → Reaction N → ℝ) : Prop :=
  0 < kmin ∧ kmin ≤ kmax ∧
    (∀ e, AEMeasurable (fun t => κ t e) (volume.restrict (Set.Ici (0 : ℝ)))) ∧
    (∀ᵐ t ∂volume, 0 ≤ t → ∀ e, kmin ≤ κ t e ∧ κ t e ≤ kmax)

theorem exists_admissibleRateHistory_const (N : RealReactionNetwork d) (κ : Reaction N → ℝ)
    (hκ : ∀ e, 0 < κ e) :
    ∃ kmin kmax, IsAdmissibleRateHistory N kmin kmax (fun _ => κ) := by
  classical
  let s := insert 1 (Finset.univ.image κ)
  have hs : s.Nonempty := Finset.insert_nonempty _ _
  have hpos : ∀ a ∈ s, 0 < a := by
    intro a ha
    rcases Finset.mem_insert.mp ha with rfl | ha
    · exact zero_lt_one
    · obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp ha
      exact hκ e
  refine ⟨s.min' hs, s.max' hs, hpos _ (s.min'_mem hs), s.min'_le_max' hs,
    fun _ => aemeasurable_const, Filter.Eventually.of_forall fun _ _ e => ?_⟩
  have he : κ e ∈ s := Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ e))
  exact ⟨s.min'_le _ he, s.le_max' _ he⟩

def IsCaratheodorySolution (N : RealReactionNetwork d) (κ : ℝ → Reaction N → ℝ)
    (x₀ : Fin d → ℝ) (x : ℝ → Fin d → ℝ) : Prop :=
  x 0 = x₀ ∧
    (∀ t : ℝ, 0 ≤ t → PositiveState (x t)) ∧
    (∀ T : ℝ, 0 ≤ T → ∀ i : Fin d,
      IntervalIntegrable (fun τ => realMassAction N (κ τ) (x τ) i) volume 0 T) ∧
    (∀ t : ℝ, 0 ≤ t → ∀ i : Fin d,
      x t i = x₀ i + ∫ τ in (0 : ℝ)..t, realMassAction N (κ τ) (x τ) i)

theorem IsCaratheodorySolution.continuousOn {N : RealReactionNetwork d}
    {κ : ℝ → Reaction N → ℝ} {x₀ : Fin d → ℝ} {x : ℝ → Fin d → ℝ}
    (hx : IsCaratheodorySolution N κ x₀ x) {T : ℝ} (hT : 0 ≤ T) :
    ContinuousOn x (Set.Icc 0 T) := by
  apply continuousOn_pi.mpr
  intro i
  have hc := intervalIntegral.continuousOn_primitive_interval' (hx.2.2.1 T hT i)
    (Set.left_mem_uIcc (a := (0 : ℝ)) (b := T))
  rw [Set.uIcc_of_le hT] at hc
  exact (continuousOn_const.add hc).congr fun t ht => hx.2.2.2 t ht.1 i

private def natComplexEmbedding (d : ℕ) : (Fin d → ℕ) ↪ (Fin d → ℝ) where
  toFun y i := (y i : ℝ)
  inj' := by
    intro y z h
    funext i
    exact Nat.cast_injective (R := ℝ) (congrFun h i)

def ofNatNetwork (N : GAC.Persistence.ReactionNetwork d) : RealReactionNetwork d where
  reactions := N.reactions.map ((natComplexEmbedding d).prodMap (natComplexEmbedding d))
  source_ne_target := by
    intro e he
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp he
    exact fun h => N.source_ne_target a ha ((natComplexEmbedding d).injective h)

def ofNatReactionEquiv (N : GAC.Persistence.ReactionNetwork d) :
    GAC.Persistence.Reaction N ≃ Reaction (ofNatNetwork N) :=
  Finset.equivMap _ _

theorem realMassAction_ofNatNetwork (N : GAC.Persistence.ReactionNetwork d)
    (κ : GAC.Persistence.Reaction N → ℝ) {x : Fin d → ℝ} (hx : PositiveState x) :
    realMassAction (ofNatNetwork N) (fun e => κ ((ofNatReactionEquiv N).symm e)) x =
      GAC.Persistence.massAction N κ x := by
  funext i
  unfold realMassAction GAC.Persistence.massAction
  rw [← (ofNatReactionEquiv N).sum_comp]
  apply Finset.sum_congr rfl
  intro e _
  simp only [Equiv.symm_apply_apply]
  change κ e * realMonomial x (fun j => (e.val.1 j : ℝ)) *
    ((e.val.2 i : ℝ) - (e.val.1 i : ℝ)) = _
  rw [realMonomial_eq_nat_monomial hx]

theorem IsGlobalForwardSolution.toCaratheodory {N : GAC.Persistence.ReactionNetwork d}
    {κ : GAC.Persistence.Reaction N → ℝ} {x₀ : Fin d → ℝ} {x : ℝ → Fin d → ℝ}
    (hx : GAC.Persistence.IsGlobalForwardSolution N κ x₀ x)
    (hpos : ∀ t, 0 ≤ t → PositiveState (x t)) :
    IsCaratheodorySolution (ofNatNetwork N) (fun _ e => κ ((ofNatReactionEquiv N).symm e))
      x₀ x := by
  let v := fun t => realMassAction (ofNatNetwork N) (fun e => κ ((ofNatReactionEquiv N).symm e))
    (x t)
  have hv (t : ℝ) (ht : 0 ≤ t) : v t = GAC.Persistence.massAction N κ (x t) :=
    realMassAction_ofNatNetwork N κ (hpos t ht)
  have hint (T : ℝ) (hT : 0 ≤ T) (i : Fin d) :
      IntervalIntegrable (fun t => v t i) volume 0 T := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hT]
    have hc : ContinuousOn x (Set.Icc 0 T) :=
      fun t ht => (hx.2 t ht.1).continuousAt.continuousWithinAt
    have hf := (continuous_apply i).comp (GAC.Persistence.contDiff_massAction N κ).continuous
    exact (hf.comp_continuousOn hc).congr fun t ht => congrFun (hv t ht.1) i
  refine ⟨hx.1, hpos, hint, ?_⟩
  intro t ht i
  have hder (s : ℝ) (hs : s ∈ Set.uIcc 0 t) :
      HasDerivAt (fun u => x u i) (v s i) s := by
    rw [Set.uIcc_of_le ht] at hs
    rw [hv s hs.1]
    exact hasDerivAt_pi.mp (hx.2 s hs.1) i
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hder (hint t ht i)
  rw [hx.1] at hftc
  change x t i = x₀ i + ∫ s in (0 : ℝ)..t, v s i
  rw [hftc]
  ring

end

end LowerEndotacticPersistence
