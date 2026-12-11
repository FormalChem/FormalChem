import Conjectures.FancherHorowitz.RefutationAB_N5
import Conjectures.FancherHorowitz.BidirectedCycles
import Conjectures.FancherHorowitz.SubgraphClosure
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

open scoped BigOperators

namespace FancherHorowitz

noncomputable section

private def separatorCoefficient (r : Fin 5) (e : Fin 5 × Fin 5) : ℝ :=
  (if r = 4 ∧ e = (0, 2) then 1 else 0) -
  (if r = 1 ∧ e = (0, 2) then 1 else 0) +
  (if r = 1 ∧ e = (3, 4) then 1 else 0) -
  (if r = 0 ∧ e = (3, 4) then 1 else 0) +
  (if r = 2 ∧ e = (1, 2) then 1 else 0) -
  (if r = 0 ∧ e = (1, 2) then 1 else 0) +
  (if r = 2 ∧ e = (3, 0) then 1 else 0) -
  (if r = 0 ∧ e = (3, 0) then 1 else 0)

private theorem incidenceFunctional_separator (X : Fin 5 → (Fin 5 × Fin 5) → ℝ) :
    incidenceFunctional separatorCoefficient X = L_n5 X := by
  simp only [incidenceFunctional, separatorCoefficient, L_n5, add_mul, sub_mul,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, ite_and]
  simp
  ring

/-- Extend the five-state separator to every complete loopless digraph of
order at least five. The returned rates are positive on every edge and give
a common counterexample to Conjectures A and B. -/
theorem not_conjectureB_completeGraph_all_ge_five (N : ℕ) (hN : 5 ≤ N) :
    ∃ W : Fin N → Fin N → ℝ, (∀ u v, completeDigraph N u v → 0 < W u v) ∧
      (∀ r, 0 < treeSum (completeDigraph N) W r) ∧
      ¬ConjectureA (completeDigraph N) W ∧ ¬ConjectureB (completeDigraph N) W := by
  apply exists_not_conjectureB_completeGraph_of_witness (by decide) hN G_n5_loopless
    W_n5 W_n5_pos_on_edges treeSum_G_n5_pos separatorCoefficient 1
  · rw [incidenceFunctional_separator, L_n5_P_mat_G_n5]
    norm_num
  · simpa only [incidenceFunctional_separator] using L_n5_M_mat_le_one

/-- An orbit on `Fin N` that reaches a fixed point does so within `N` steps. -/
theorem iterate_eq_fixed_of_exists {N : ℕ} {p : Fin N → Fin N} {r v : Fin N}
    (hr : p r = r) (h : ∃ k, (p^[k]) v = r) : (p^[N]) v = r := by
  classical
  let k := Nat.find h
  have hk : (p^[k]) v = r := Nat.find_spec h
  have hle : k ≤ N := by
    by_contra! hlt
    have hinj : Function.Injective (fun i : Fin (N + 1) => (p^[i.val]) v) := by
      intro i j hij
      apply Fin.ext
      by_contra hne
      wlog hltij : i.val < j.val generalizing i j
      · exact this hij.symm (Ne.symm hne) (by omega)
      have hj := j.isLt
      have hjk : k - j.val + j.val = k := by omega
      have he := congrArg (p^[k - j.val]) hij
      rw [← Function.iterate_add_apply, ← Function.iterate_add_apply, hjk, hk] at he
      have := Nat.find_min' h he
      change k ≤ k - j.val + i.val at this
      omega
    have := Fintype.card_le_of_injective _ hinj
    simp at this
  calc
    _ = (p^[N - k + k]) v := congrArg (fun j => (p^[j]) v) (Nat.sub_add_cancel hle).symm
    _ = r := by rw [Function.iterate_add_apply, hk, Function.iterate_fixed hr]

private inductive PathTo {N : ℕ} (G : Fin N → Fin N → Prop) (r : Fin N) :
    ℕ → Fin N → Prop
  | nil : PathTo G r 0 r
  | cons {u v : Fin N} {k : ℕ} : G u v → PathTo G r k v → PathTo G r (k + 1) u

private theorem exists_pathTo {N : ℕ} {G : Fin N → Fin N → Prop} {r v : Fin N}
    (h : Relation.ReflTransGen G v r) : ∃ k, PathTo G r k v := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨0, .nil⟩
  | head he _ ih =>
    obtain ⟨k, hk⟩ := ih
    exact ⟨k + 1, .cons he hk⟩

/-- Choose a parent along a shortest path to obtain a spanning in-tree at every root. -/
theorem trees_of_strongly_connected {N : ℕ} {G : Fin N → Fin N → Prop}
    (hG : ∀ u v, Relation.ReflTransGen G u v) (r : Fin N) : Nonempty (RootedTree G r) := by
  classical
  let distance (v : Fin N) := Nat.find (exists_pathTo (hG v r))
  have hpath (v : Fin N) : PathTo G r (distance v) v := Nat.find_spec (exists_pathTo (hG v r))
  have hstep (v : Fin N) (hv : v ≠ r) :
      ∃ u, G v u ∧ distance u < distance v := by
    have he : ∃ k, PathTo G r k v ∧ k = distance v := ⟨_, hpath v, rfl⟩
    obtain ⟨k, hp, hk⟩ := he
    cases hp with
    | nil => exact (hv rfl).elim
    | @cons _ u k he ht =>
      exact ⟨u, he, by
        have hh := Nat.find_min' (exists_pathTo (hG u r)) ht
        change distance u ≤ _ at hh
        omega⟩
  let p (v : Fin N) := if hv : v = r then r else (hstep v hv).choose
  have hp : p r = r := by simp [p]
  have hparent (v : Fin N) (hv : v ≠ r) : G v (p v) ∧ distance (p v) < distance v := by
    simpa only [p, dite_eq_right hv] using (hstep v hv).choose_spec
  have hreach (v : Fin N) : ∃ k, (p^[k]) v = r := by
    generalize hd : distance v = d
    induction d using Nat.strong_induction_on generalizing v with
    | ind d ih =>
      by_cases hv : v = r
      · exact ⟨0, hv⟩
      · obtain ⟨k, hk⟩ := ih (distance (p v)) ((hparent v hv).2.trans_eq hd) (p v) rfl
        exact ⟨k + 1, by rwa [Function.iterate_succ_apply]⟩
  exact ⟨⟨p, hp, fun v hv => (hparent v hv).1,
    fun v => iterate_eq_fixed_of_exists hp (hreach v)⟩⟩

theorem conjectureA_bidirCycle_spanning_subgraph {N : ℕ} (hN : 3 ≤ N)
    (H : Fin N → Fin N → Prop) [DecidableRel H]
    (hSub : ∀ u v, H u v → bidirCycle N u v)
    (hConn : ∀ u v, Relation.ReflTransGen H u v) (W : Fin N → Fin N → ℝ)
    (hW : ∀ u v, H u v → 0 < W u v) : ConjectureA H W :=
  conjectureA_of_spanning_supergraph hSub (trees_of_strongly_connected hConn)
    (conjectureA_bidirCycle N hN) W hW

theorem conjectureB_bidirCycle_spanning_subgraph {N : ℕ} (hN : 3 ≤ N)
    (H : Fin N → Fin N → Prop) [DecidableRel H]
    (hSub : ∀ u v, H u v → bidirCycle N u v)
    (hConn : ∀ u v, Relation.ReflTransGen H u v) (W : Fin N → Fin N → ℝ)
    (hW : ∀ u v, H u v → 0 < W u v) : ConjectureB H W := by
  have hSum (r : Fin N) : 0 < treeSum H W r := by
    obtain ⟨T⟩ := trees_of_strongly_connected hConn r
    refine Finset.sum_pos (fun U _ => Finset.prod_pos fun v hv =>
      hW _ _ (U.valid_edge _ (Finset.mem_erase.mp hv).1)) ⟨T, Finset.mem_univ _⟩
  exact (conjectureA_iff_conjectureB hSum).mp
    (conjectureA_bidirCycle_spanning_subgraph hN H hSub hConn W hW)

theorem conjectureC_bidirCycle_spanning_subgraph {N : ℕ} (hN : 3 ≤ N)
    (H : Fin N → Fin N → Prop) [DecidableRel H]
    (hSub : ∀ u v, H u v → bidirCycle N u v)
    (hConn : ∀ u v, Relation.ReflTransGen H u v) (W : Fin N → Fin N → ℝ)
    (hW : ∀ u v, H u v → 0 < W u v) (d : Fin N × Fin N → ℝ) : ConjectureC H W d := by
  obtain ⟨θ, hθ, hB⟩ := conjectureB_bidirCycle_spanning_subgraph hN H hSub hConn W hW
  exact ⟨θ, hθ, hB d⟩

end

end FancherHorowitz
