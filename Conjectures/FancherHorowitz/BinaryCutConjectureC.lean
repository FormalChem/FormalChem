import Conjectures.FancherHorowitz.CactusClosure
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Combinatorics.Colex

open scoped BigOperators
open Function

namespace FancherHorowitz

noncomputable section

variable {N : ℕ} {G : Fin N → Fin N → Prop}

private theorem iterate_hits_of_agree {A : Type*} {p q : A → A} {s : A → Prop}
    {r x : A} {k : ℕ} (hx : s x) (hk : (p^[k]) x = r)
    (h : ∀ v, s v → v ≠ r → q v = p v ∧ s (p v)) :
    ∃ j, (q^[j]) x = r := by
  induction k generalizing x with
  | zero => exact ⟨0, hk⟩
  | succ k ih =>
    by_cases he : x = r
    · exact ⟨0, he⟩
    · obtain ⟨j, hj⟩ := ih (h x hx he).2 (by simpa only [iterate_succ_apply] using hk)
      exact ⟨j + 1, by rw [iterate_succ_apply, (h x hx he).1, hj]⟩

/-- A cycle vertex can be made the root by deleting its outgoing arc. -/
def onCycle (H : Fin N → Fin N) (r : Fin N) : Prop :=
  ∀ x, ((update H r r)^[N]) x = r

/-- A successor map with graph arcs everywhere and a single directed cycle. -/
abbrev Unicyclic (G : Fin N → Fin N → Prop) :=
  {H : Fin N → Fin N // (∀ x, G x (H x)) ∧ ∃ r, onCycle H r}

private theorem onCycle_iff (H : Fin N → Fin N) (r : Fin N) :
    onCycle H r ↔ ∀ x, ∃ k, (H^[k]) x = r := by
  constructor
  · intro h x
    exact iterate_hits_of_agree (s := fun _ => True) trivial (h x)
      (fun v _ hv => ⟨(update_of_ne hv r H).symm, trivial⟩)
  · intro h x
    obtain ⟨k, hk⟩ := h x
    exact iterate_eq_fixed_of_exists (update_self r r H)
      (iterate_hits_of_agree (s := fun _ => True) trivial hk
        (fun v _ hv => ⟨update_of_ne hv r H, trivial⟩))

private theorem restoreRoot {r u : Fin N} (T : RootedTree G r) :
    update (update T.parent r u) r r = T.parent := by
  rw [update_idem]
  exact (congrArg (update T.parent r) T.root_fixed.symm).trans (update_eq_self r T.parent)

private theorem addRootArc_onCycle {r u : Fin N} (T : RootedTree G r) :
    onCycle (update T.parent r u) r := by
  intro x
  rw [restoreRoot T]
  exact T.reaches_root x

private def addRootArc {r u : Fin N} (T : RootedTree G r) (hu : G r u) : Unicyclic G := by
  refine ⟨update T.parent r u, fun x => ?_, r, addRootArc_onCycle T⟩
  by_cases hx : x = r
  · simpa [hx] using hu
  · simpa only [update_of_ne hx] using T.valid_edge x hx

private def removeRootArc (H : Unicyclic G) {r : Fin N} (hr : onCycle H.val r) :
    RootedTree G r where
  parent := update H.val r r
  root_fixed := update_self r r H.val
  valid_edge x hx := by simpa only [update_of_ne hx] using H.property.1 x
  reaches_root := hr

/-- Adding a root arc is inverse to deleting the marked cycle arc. -/
def bijection_tree_arc_unicyclic (G : Fin N → Fin N → Prop) :
    (Σ r : Fin N, RootedTree G r × {u : Fin N // G r u}) ≃
      (Σ H : Unicyclic G, {r : Fin N // onCycle H.val r}) where
  toFun x := ⟨addRootArc x.2.1 x.2.2.property, x.1, addRootArc_onCycle x.2.1⟩
  invFun x := ⟨x.2.val, removeRootArc x.1 x.2.property, x.1.val x.2.val, x.1.property.1 x.2.val⟩
  left_inv := by
    rintro ⟨r, T, u, hu⟩
    refine Sigma.ext rfl (heq_of_eq (Prod.ext ?_ ?_))
    · exact RootedTree.ext (restoreRoot (u := u) T)
    · apply Subtype.ext
      change update T.parent r u r = u
      exact update_self r u T.parent
  right_inv := by
    rintro ⟨H, r, hr⟩
    have h : addRootArc (removeRootArc H hr) (H.property.1 r) = H := by
      apply Subtype.ext
      change update (update H.val r r) r (H.val r) = H.val
      rw [update_idem, update_eq_self]
    have hc (x : Fin N) :
        onCycle (addRootArc (removeRootArc H hr) (H.property.1 r)).val x ↔
          onCycle H.val x := by rw [h]
    refine Sigma.ext h ((Subtype.heq_iff_coe_eq hc).mpr ?_)
    rfl

private def cyclePerm (H : Unicyclic G) : Equiv.Perm {r : Fin N // onCycle H.val r} := by
  let f (r : {r : Fin N // onCycle H.val r}) : {r : Fin N // onCycle H.val r} :=
    ⟨H.val r, (onCycle_iff H.val _).mpr fun x => by
      obtain ⟨k, hk⟩ := (onCycle_iff H.val r).mp r.property x
      exact ⟨k + 1, by rw [iterate_succ_apply', hk]⟩⟩
  have hsurj : Surjective f := by
    intro r
    obtain ⟨k, hk⟩ := (onCycle_iff H.val r).mp r.property (H.val r)
    refine ⟨⟨(H.val^[k]) r, (onCycle_iff H.val _).mpr fun x => ?_⟩, Subtype.ext ?_⟩
    · obtain ⟨j, hj⟩ := (onCycle_iff H.val r).mp r.property x
      exact ⟨k + j, by rw [iterate_add_apply, hj]⟩
    · change H.val ((H.val^[k]) r) = r.val
      exact (iterate_succ_apply' H.val k r.val).symm.trans ((iterate_succ_apply H.val k r.val).trans hk)
  exact Equiv.ofBijective f ⟨Finite.injective_iff_surjective.mpr hsurj, hsurj⟩

def uniWeight (W : Fin N → Fin N → ℝ) (H : Unicyclic G) : ℝ :=
  ∏ x, W x (H.val x)

private theorem uniWeight_addRootArc (W : Fin N → Fin N → ℝ) {r u : Fin N}
    (T : RootedTree G r) (hu : G r u) :
    uniWeight W (addRootArc T hu) = treeWeight W T * W r u := by
  change (∏ x, W x (update T.parent r u x)) = _
  rw [← Finset.prod_erase_mul Finset.univ (fun x => W x (update T.parent r u x))
    (Finset.mem_univ r), update_self]
  congr 1
  exact Finset.prod_congr rfl fun x hx => by rw [update_of_ne (Finset.mem_erase.mp hx).1]

section Sums

variable (G) [DecidableRel G]

private instance : DecidablePred (fun H : Fin N → Fin N => (∀ x, G x (H x)) ∧
    ∃ r, onCycle H r) := fun H =>
  inferInstanceAs (Decidable ((∀ x, G x (H x)) ∧ ∃ r, ∀ x, ((update H r r)^[N]) x = r))

private instance : Fintype (Unicyclic G) :=
  inferInstanceAs (Fintype {H : Fin N → Fin N // (∀ x, G x (H x)) ∧ ∃ r, onCycle H r})

instance (H : Fin N → Fin N) : DecidablePred (onCycle H) :=
  fun r => inferInstanceAs (Decidable (∀ x, ((update H r r)^[N]) x = r))

omit [DecidableRel G] in
/-- One step around the unique cycle permutes its vertices. -/
theorem cycle_telescopes (H : Unicyclic G) (v : Fin N → ℝ) :
    ∑ r : {r : Fin N // onCycle H.val r}, (v r - v (H.val r)) = 0 := by
  rw [Finset.sum_sub_distrib, sub_eq_zero]
  exact (Equiv.sum_comp (cyclePerm H) (fun r => v r.val)).symm

private theorem sum_tree_arc (W : Fin N → Fin N → ℝ)
    (f : (Fin N → Fin N) → Fin N → ℝ) :
    (∑ r, ∑ T : RootedTree G r, ∑ u : {u // G r u},
      treeWeight W T * W r u * f (update T.parent r u) r) =
    ∑ H : Unicyclic G, uniWeight W H * ∑ r : {r // onCycle H.val r}, f H.val r := by
  let g (x : Σ H : Unicyclic G, {r // onCycle H.val r}) :=
    uniWeight W x.1 * f x.1.val x.2.val
  calc
    _ = ∑ r, ∑ T : RootedTree G r, ∑ u : {u // G r u},
          g (bijection_tree_arc_unicyclic G ⟨r, T, u⟩) := by
        apply Finset.sum_congr rfl
        intro r _
        apply Finset.sum_congr rfl
        intro T _
        apply Finset.sum_congr rfl
        intro u _
        change _ = uniWeight W (addRootArc T u.property) * f (update T.parent r u) r
        rw [uniWeight_addRootArc]
    _ = ∑ x, g (bijection_tree_arc_unicyclic G x) := by
      rw [Fintype.sum_sigma]
      exact Finset.sum_congr rfl fun r _ =>
        (Fintype.sum_prod_type (fun y => g (bijection_tree_arc_unicyclic G ⟨r, y⟩))).symm
    _ = ∑ x, g x := Equiv.sum_comp (bijection_tree_arc_unicyclic G) g
    _ = _ := by rw [Fintype.sum_sigma]; simp only [g, Finset.mul_sum]

/-- The unnormalized stationary flow on an arc. -/
def balFlux (W : Fin N → Fin N → ℝ) (a b : Fin N) : ℝ :=
  if G a b then treeSum G W a * W a b else 0

/-- The adjoint observable associated with a vertex potential. -/
def adjObs (W : Fin N → Fin N → ℝ) (v : Fin N → ℝ) (r : Fin N) : ℝ :=
  ∑ u, balFlux G W r u * (v r - v u)

private theorem adjObs_eq (W : Fin N → Fin N → ℝ) (v : Fin N → ℝ) (r : Fin N) :
    adjObs G W v r = treeSum G W r * ∑ u : {u // G r u}, W r u * (v r - v u) := by
  simp only [adjObs, balFlux, Finset.mul_sum]
  rw [← Finset.sum_subtype (Finset.univ.filter (G r)) (by simp)
    (fun u => treeSum G W r * (W r u * (v r - v u))), Finset.sum_filter]
  exact Finset.sum_congr rfl fun u _ => by by_cases h : G r u <;> simp [h, mul_assoc]

theorem sum_adjObs_eq_zero (W : Fin N → Fin N → ℝ) (v : Fin N → ℝ) :
    ∑ r, adjObs G W v r = 0 := by
  calc
    _ = ∑ r, ∑ T : RootedTree G r, ∑ u : {u // G r u},
          treeWeight W T * W r u * (v r - v (update T.parent r u r)) := by
        simp only [adjObs_eq, treeSum, Finset.sum_mul, update_self]
        exact Finset.sum_congr rfl fun r _ =>
          Finset.sum_congr rfl fun T _ => by simp only [Finset.mul_sum, mul_assoc]
    _ = ∑ H : Unicyclic G, uniWeight W H * ∑ r : {r // onCycle H.val r},
          (v r - v (H.val r)) := sum_tree_arc G W (fun H r => v r - v (H r))
    _ = 0 := by simp only [cycle_telescopes, mul_zero, Finset.sum_const_zero]

/-- The rooted-tree flux has equal incoming and outgoing mass at each vertex. -/
theorem balFlux_stationary (W : Fin N → Fin N → ℝ) (i : Fin N) :
    (∑ j, balFlux G W j i) = ∑ j, balFlux G W i j := by
  classical
  let v (r : Fin N) : ℝ := if r = i then 1 else 0
  have h := sum_adjObs_eq_zero G W v
  simp only [adjObs, mul_sub, Finset.sum_sub_distrib, sub_eq_zero] at h
  rw [Finset.sum_comm] at h
  simpa [v, ← Finset.sum_mul] using h.symm

/-- Kirchhoff stationarity for the rooted-tree sums, summing over graph arcs. -/
theorem kirchhoff_stationary_all_N (W : Fin N → Fin N → ℝ) (i : Fin N) :
    (∑ j ∈ Finset.univ.filter (fun j => G j i), treeSum G W j * W j i) =
      (∑ j ∈ Finset.univ.filter (G i), W i j) * treeSum G W i := by
  rw [Finset.sum_mul, Finset.sum_filter, Finset.sum_filter]
  simpa only [balFlux, mul_comm (W i _) (treeSum G W i)] using
    balFlux_stationary G W i

/-- The master equation for the normalized tree sums, with rates supported on `G`. -/
theorem steadyState_stationary_all_N (W : Fin N → Fin N → ℝ)
    (hW : ∀ u v, ¬ G u v → W u v = 0) (i : Fin N) :
    (∑ j, W j i * steadyState G W j) = (∑ j, W i j) * steadyState G W i := by
  have hb (u v) : balFlux G W u v = treeSum G W u * W u v := by
    by_cases h : G u v <;> simp [balFlux, h, hW]
  have h := balFlux_stationary G W i
  simp only [hb] at h
  simp only [steadyState, ← mul_div_assoc, ← Finset.sum_div, Finset.sum_mul]
  congr 1
  simpa only [mul_comm (W _ _) (treeSum G W _)] using h

omit [DecidableRel G] in
private theorem sum_cycle_without (H : Unicyclic G) (v : Fin N → ℝ) (a b : Fin N) :
    (∑ r : {r // onCycle H.val r}, if H.val a = b ∧ r.val ≠ a then
      v r - v (H.val r) else 0) =
    if H.val a = b ∧ onCycle H.val a then v b - v a else 0 := by
  classical
  by_cases he : H.val a = b
  · by_cases ha : onCycle H.val a
    · simp only [he, ha, true_and, ite_true]
      let z : {r // onCycle H.val r} := ⟨a, ha⟩
      have hterm (r : {r // onCycle H.val r}) :
          (if r.val ≠ a then v r - v (H.val r) else 0) =
            (v r - v (H.val r)) - (if r = z then v a - v b else 0) := by
        by_cases hr : r = z
        · subst r
          simp [z, he]
        · have hr' : r.val ≠ a := fun h => hr (Subtype.ext h)
          simp [hr, hr']
      simp only [hterm, Finset.sum_sub_distrib]
      have hsingle : (∑ r : {r // onCycle H.val r}, if r = z then v a - v b else 0) =
          v a - v b := by simp
      rw [← Finset.sum_sub_distrib, cycle_telescopes, hsingle]
      ring
    · have hne (r : {r // onCycle H.val r}) : r.val ≠ a := by
        intro h
        exact ha (h ▸ r.property)
      rw [ite_eq_right (fun h => ha h.2), ← cycle_telescopes G H v]
      exact Finset.sum_congr rfl fun r _ => ite_eq_left ⟨he, hne r⟩
  · simp [he]

omit [DecidableRel G] in
private def fixedArcEquiv {a b : Fin N} (he : G a b) :
    RootedTree G a ≃ {H : Unicyclic G // H.val a = b ∧ onCycle H.val a} where
  toFun T := ⟨addRootArc T he, by
    change update T.parent a b a = b
    exact update_self a b T.parent, addRootArc_onCycle T⟩
  invFun H := removeRootArc H.val H.property.2
  left_inv T := RootedTree.ext (restoreRoot (u := b) T)
  right_inv H := by
    apply Subtype.ext
    apply Subtype.ext
    change update (update H.val.val a a) a b = H.val.val
    rw [update_idem]
    exact (congrArg (update H.val.val a) H.property.1.symm).trans (update_eq_self a H.val.val)

private theorem sum_marked_arc (W : Fin N → Fin N → ℝ) (v : Fin N → ℝ)
    (a b : Fin N) :
    (∑ r, (∑ u : {u // G r u}, W r u * (v r - v u)) *
      ∑ T : RootedTree G r, if T.usesEdge (a, b) then treeWeight W T else 0) =
    balFlux G W a b * (v b - v a) := by
  classical
  calc
    _ = ∑ r, ∑ T : RootedTree G r, ∑ u : {u // G r u},
          treeWeight W T * W r u *
            (if update T.parent r u a = b ∧ r ≠ a then v r - v (update T.parent r u r) else 0) := by
      apply Finset.sum_congr rfl
      intro r _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro T _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro u _
      have hcond : T.usesEdge (a, b) = true ↔ update T.parent r u a = b ∧ r ≠ a := by
        by_cases hr : a = r
        · subst a
          simp
        · simp [RootedTree.usesEdge, hr, Ne.symm hr]
      rw [if_congr hcond rfl rfl, update_self]
      split <;> ring
    _ = ∑ H : Unicyclic G, uniWeight W H * ∑ r : {r // onCycle H.val r},
          (if H.val a = b ∧ r.val ≠ a then v r - v (H.val r) else 0) :=
      sum_tree_arc G W (fun H r => if H a = b ∧ r ≠ a then v r - v (H r) else 0)
    _ = _ := by
      simp only [sum_cycle_without]
      by_cases he : G a b
      · let p (H : Unicyclic G) := H.val a = b ∧ onCycle H.val a
        let f (H : Unicyclic G) := uniWeight W H * (v b - v a)
        have hs : (∑ H : Unicyclic G, uniWeight W H *
            (if H.val a = b ∧ onCycle H.val a then v b - v a else 0)) =
            ∑ H : {H // p H}, f H.val := by
          rw [← Finset.sum_subtype (Finset.univ.filter p) (by simp) f, Finset.sum_filter]
          exact Finset.sum_congr rfl fun H _ => by by_cases hh : p H <;> simp [f, hh, p] at *
        rw [hs, ← Equiv.sum_comp (fixedArcEquiv G he) (fun H => f H.val)]
        simp only [balFlux, he, ite_true, treeSum, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro T _
        change uniWeight W (addRootArc T he) * (v b - v a) = _
        rw [uniWeight_addRootArc]
      · rw [balFlux, ite_eq_right he, zero_mul]
        apply Finset.sum_eq_zero
        intro H _
        have h : H.val a ≠ b := fun h => he (h ▸ H.property.1 a)
        simp [h]

omit [DecidableRel G] in
private theorem treeWeight_nonneg (W : Fin N → Fin N → ℝ)
    (hW : ∀ a b, G a b → 0 ≤ W a b) {r : Fin N} (T : RootedTree G r) :
    0 ≤ treeWeight W T :=
  Finset.prod_nonneg fun x hx => hW _ _ (T.valid_edge x (Finset.mem_erase.mp hx).1)

private theorem treeSum_mul_P_mat (W : Fin N → Fin N → ℝ)
    (hW : ∀ a b, G a b → 0 ≤ W a b) (r : Fin N) (e : Fin N × Fin N) :
    treeSum G W r * P_mat G W r e =
      ∑ T : RootedTree G r, if T.usesEdge e then treeWeight W T else 0 := by
  rw [P_mat]
  by_cases h : treeSum G W r = 0
  · have htrees := (Finset.sum_eq_zero_iff_of_nonneg
        (fun T _ => treeWeight_nonneg G W hW T)).mp (show
          (∑ T : RootedTree G r, treeWeight W T) = 0 from h)
    simp [h, fun T => htrees T (Finset.mem_univ T)]
  · rw [← mul_div_assoc, mul_comm, mul_div_cancel_right₀ _ h]

/-- The coefficient of a single arc in the adjoint response. -/
theorem adjoint_edge_identity_all_N (W : Fin N → Fin N → ℝ)
    (hW : ∀ a b, G a b → 0 ≤ W a b) (v : Fin N → ℝ) (a b : Fin N) :
    (∑ r, adjObs G W v r * P_mat G W r (a, b)) = balFlux G W a b * (v b - v a) := by
  rw [← sum_marked_arc G W v a b]
  apply Finset.sum_congr rfl
  intro r _
  rw [adjObs_eq, mul_comm (treeSum G W r), mul_assoc, treeSum_mul_P_mat G W hW]

/-- The balanced-flux response is trilinear in flux, potential and edge data. -/
theorem adjoint_trilinear_identity_all_N (W : Fin N → Fin N → ℝ)
    (hW : ∀ a b, G a b → 0 ≤ W a b) (v : Fin N → ℝ) (d : Fin N × Fin N → ℝ) :
    (∑ r, adjObs G W v r * F_vec G W d r) =
      ∑ a, ∑ b, balFlux G W a b * (v b - v a) * d (a, b) := by
  simp only [F_vec, Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm, ← Fintype.sum_prod_type (fun e : Fin N × Fin N =>
    balFlux G W e.1 e.2 * (v e.2 - v e.1) * d e)]
  exact Finset.sum_congr rfl fun ⟨a, b⟩ _ => by
    rw [← Finset.sum_mul, adjoint_edge_identity_all_N G W hW]

/-- The adjoint response gap as a sum of edge contributions. -/
theorem adjoint_trilinear_gap_all_N (W : Fin N → Fin N → ℝ)
    (hW : ∀ a b, G a b → 0 ≤ W a b) (v : Fin N → ℝ)
    (d : Fin N × Fin N → ℝ) (α : TreeFamily G) :
    (∑ r, adjObs G W v r * (G_factor d α r - F_vec G W d r)) =
      ∑ a, ∑ b, balFlux G W a b * (v a - v b) * (G_factor d α a + d (a, b)) := by
  simp only [mul_sub, Finset.sum_sub_distrib]
  rw [adjoint_trilinear_identity_all_N G W hW]
  simp only [adjObs, Finset.sum_mul, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

end Sums

/-- A spanning in-tree of an induced subgraph, with its parent map on the ambient vertices. -/
structure InducedInTree (G : Fin N → Fin N → Prop) (S : Finset (Fin N)) (r : Fin N) where
  parent : Fin N → Fin N
  root_fixed : parent r = r
  valid_edge : ∀ x ∈ S, x ≠ r → G x (parent x) ∧ parent x ∈ S
  reaches_root : ∀ x ∈ S, ∃ k, (parent^[k]) x = r

private def glueCut {S : Finset (Fin N)} {a c b : Fin N}
    (ha : a ∈ S) (hc : c ∉ S) (hb : b ∈ S) (he : G c b)
    (A : InducedInTree G S a) (C : InducedInTree G Sᶜ c) : RootedTree G a := by
  let p (x : Fin N) := if x ∈ S then A.parent x else if x = c then b else C.parent x
  have hroot : p a = a := by simp [p, ha, A.root_fixed]
  have hA (x : Fin N) (hx : x ∈ S) : ∃ k, (p^[k]) x = a := by
    obtain ⟨k, hk⟩ := A.reaches_root x hx
    exact iterate_hits_of_agree hx hk
      (fun y hy hya => ⟨ite_eq_left hy, (A.valid_edge y hy hya).2⟩)
  refine ⟨p, hroot, ?_, fun x => iterate_eq_fixed_of_exists hroot ?_⟩
  · intro x hxa
    by_cases hs : x ∈ S
    · simpa [p, hs] using (A.valid_edge x hs hxa).1
    · by_cases hxc : x = c
      · simpa [p, hxc, hc] using he
      · simpa [p, hs, hxc] using (C.valid_edge x (Finset.mem_compl.mpr hs) hxc).1
  · by_cases hs : x ∈ S
    · exact hA x hs
    · obtain ⟨k, hk⟩ := C.reaches_root x (Finset.mem_compl.mpr hs)
      have hstep (y : Fin N) (hy : y ∉ S) (hyc : y ≠ c) :
          p y = C.parent y ∧ C.parent y ∉ S :=
        ⟨by simp [p, hy, hyc], Finset.mem_compl.mp
          (C.valid_edge y (Finset.mem_compl.mpr hy) hyc).2⟩
      obtain ⟨j, hj⟩ := iterate_hits_of_agree (s := fun y => y ∉ S) hs hk hstep
      obtain ⟨i, hi⟩ := hA b hb
      exact ⟨i + 1 + j, by rw [iterate_add_apply, hj, iterate_succ_apply]; simpa [p, hc]⟩

private def cutArcs (S : Finset (Fin N)) {r : Fin N} (T : RootedTree G r) :
    Finset (Fin N) :=
  (Finset.univ.erase r).filter fun x => ¬ (x ∈ S ↔ T.parent x ∈ S)

@[simp] private theorem cutArcs_compl (S : Finset (Fin N)) {r : Fin N} (T : RootedTree G r) :
    cutArcs Sᶜ T = cutArcs S T := by
  ext x
  simp [cutArcs, not_iff_not]

private theorem glueCut_cutArcs {S : Finset (Fin N)} {a c b : Fin N}
    (ha : a ∈ S) (hc : c ∉ S) (hb : b ∈ S) (he : G c b)
    (A : InducedInTree G S a) (C : InducedInTree G Sᶜ c) :
    cutArcs S (glueCut ha hc hb he A C) = {c} := by
  ext x
  simp only [cutArcs, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
    Finset.mem_singleton]
  change (x ≠ a ∧ ¬ (x ∈ S ↔ (if x ∈ S then A.parent x else
    if x = c then b else C.parent x) ∈ S)) ↔ x = c
  by_cases hxc : x = c
  · subst x
    simp [hc, hb, ne_of_mem_of_not_mem ha hc |>.symm]
  · by_cases ha' : x = a
    · simp [ha', ne_of_mem_of_not_mem ha hc]
    · by_cases hs : x ∈ S
      · simp [ha', hxc, hs, (A.valid_edge x hs ha').2]
      · have hp := Finset.mem_compl.mp (C.valid_edge x (Finset.mem_compl.mpr hs) hxc).2
        simp [ha', hxc, hs, hp]

private theorem exists_crossing_into {S : Finset (Fin N)} {r : Fin N}
    (T : RootedTree G r) (hr : r ∈ S) {x : Fin N} (hx : x ∉ S) :
    ∃ y ∈ cutArcs S T, y ∉ S := by
  have hpath (k : ℕ) (v : Fin N) (hv : v ∉ S) (hk : (T.parent^[k]) v ∈ S) :
      ∃ y ∈ cutArcs S T, y ∉ S := by
    induction k generalizing v with
    | zero => exact (hv hk).elim
    | succ k ih =>
      by_cases hp : T.parent v ∈ S
      · exact ⟨v, by simp [cutArcs, ne_of_mem_of_not_mem hr hv |>.symm, hv, hp], hv⟩
      · exact ih (T.parent v) hp (by simpa only [iterate_succ_apply] using hk)
  exact hpath N x hx (by simpa only [T.reaches_root x] using hr)

private def restrictToSide {S : Finset (Fin N)} {r : Fin N} (T : RootedTree G r)
    (hstay : ∀ x ∈ S, x ≠ r → T.parent x ∈ S) : InducedInTree G S r where
  parent := T.parent
  root_fixed := T.root_fixed
  valid_edge x hx hxr := ⟨T.valid_edge x hxr, hstay x hx hxr⟩
  reaches_root x _ := ⟨N, T.reaches_root x⟩

private theorem stays_on_root_side {S : Finset (Fin N)} {r : Fin N}
    (T : RootedTree G r) (hr : r ∈ S) (hc : Sᶜ.Nonempty)
    (hcard : (cutArcs S T).card ≤ 1) :
    ∀ x ∈ S, x ≠ r → T.parent x ∈ S := by
  obtain ⟨x, hx⟩ := hc
  obtain ⟨y, hy, hyS⟩ := exists_crossing_into T hr (Finset.mem_compl.mp hx)
  intro z hz hzr
  by_contra hzp
  have hzy : z = y := Finset.card_le_one.mp hcard z
    (by simp [cutArcs, hz, hzr, hzp]) y hy
  exact hyS (hzy ▸ hz)

private def treeScore {r : Fin N} (T : RootedTree G r) (d : Fin N × Fin N → ℝ) : ℝ :=
  ∑ x ∈ Finset.univ.erase r, d (x, T.parent x)

private theorem G_factor_eq_treeScore (d : Fin N × Fin N → ℝ) (α : TreeFamily G) (r : Fin N) :
    G_factor d α r = treeScore (α r) d := by
  rw [G_factor, Fintype.sum_prod_type]
  unfold treeScore
  have h : Finset.univ.erase r = Finset.univ.filter (fun x => x ≠ r) := by ext; simp
  rw [h, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : x = r
  · simp [M_mat, hx]
  · simp [M_mat, RootedTree.usesEdge, hx, eq_comm]

private def sideScore (S : Finset (Fin N)) {r : Fin N} (T : RootedTree G r)
    (d : Fin N × Fin N → ℝ) : ℝ :=
  ∑ x ∈ (Finset.univ.erase r).filter (· ∈ S), d (x, T.parent x)

private theorem treeScore_split (S : Finset (Fin N)) {r : Fin N} (T : RootedTree G r)
    (d : Fin N × Fin N → ℝ) :
    treeScore T d = sideScore S T d + sideScore Sᶜ T d := by
  simpa only [sideScore, treeScore, Finset.mem_compl] using
    (Finset.sum_filter_add_sum_filter_not (Finset.univ.erase r) (· ∈ S)
      (fun x => d (x, T.parent x))).symm

private def signedData (S : Finset (Fin N)) (d : Fin N × Fin N → ℝ) (e : Fin N × Fin N) : ℝ :=
  if e.1 ∈ S then -d e else d e

private theorem signedScore (S : Finset (Fin N)) {r : Fin N} (T : RootedTree G r)
    (d : Fin N × Fin N → ℝ) :
    treeScore T (signedData S d) = sideScore Sᶜ T d - sideScore S T d := by
  simp only [treeScore, signedData, sideScore, Finset.mem_compl, Finset.sum_filter,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun x _ => by by_cases h : x ∈ S <;> simp [h]

private theorem sideScores_glue {S : Finset (Fin N)} {a c b : Fin N}
    (ha : a ∈ S) (hc : c ∉ S) (hb : b ∈ S) (he : G c b)
    (A : RootedTree G a) (C : RootedTree G c)
    (hA : ∀ x ∈ S, x ≠ a → A.parent x ∈ S)
    (hC : ∀ x ∈ Sᶜ, x ≠ c → C.parent x ∈ Sᶜ) (d : Fin N × Fin N → ℝ) :
    let T := glueCut ha hc hb he (restrictToSide A hA) (restrictToSide C hC)
    sideScore S T d = sideScore S A d ∧ sideScore Sᶜ T d = sideScore Sᶜ C d + d (c, b) := by
  dsimp only
  constructor
  · apply Finset.sum_congr rfl
    intro x hx
    have hs := (Finset.mem_filter.mp hx).2
    change d (x, (if x ∈ S then A.parent x else if x = c then b else C.parent x)) = _
    rw [ite_eq_left hs]
  · let U := (Finset.univ : Finset (Fin N)).filter (· ∈ Sᶜ)
    have hcU : c ∈ U := by simp [U, hc]
    have hUa : (Finset.univ.erase a).filter (· ∈ Sᶜ) = U := by
      ext x
      by_cases h : x = a <;> simp [U, h, ha]
    have hUc : (Finset.univ.erase c).filter (· ∈ Sᶜ) = U.erase c := by
      ext x
      simp [U, and_comm]
    unfold sideScore
    rw [hUa, hUc, ← Finset.sum_erase_add _ _ hcU]
    congr 1
    · apply Finset.sum_congr rfl
      intro x hx
      obtain ⟨hxc, hxU⟩ := Finset.mem_erase.mp hx
      have hxS : x ∉ S := Finset.mem_compl.mp (Finset.mem_filter.mp hxU).2
      change d (x, (if x ∈ S then A.parent x else if x = c then b else C.parent x)) = _
      rw [ite_eq_right hxS, ite_eq_right hxc]
    · change d (c, (if c ∈ S then A.parent c else if c = c then b else C.parent c)) = _
      simp [hc]

private theorem exists_small_perturbation {I : Type*} [Fintype I] (A B : I → ℝ) :
    ∃ t : ℝ, 0 < t ∧ ∀ i j, A i < A j → A i + t * B i < A j + t * B j := by
  classical
  let gap (i j : I) := if A i < A j then (A j - A i) / (|B i - B j| + 1) else 1
  let bound : Option (I × I) → ℝ := fun x => x.elim 1 (fun p => gap p.1 p.2)
  have hpos (x) : 0 < bound x := by
    cases x with
    | none => norm_num [bound]
    | some p =>
      by_cases hp : A p.1 < A p.2
      · simpa [bound, gap, hp] using div_pos (sub_pos.mpr hp) (show 0 < |B p.1 - B p.2| + 1 by positivity)
      · simp [bound, gap, hp]
  obtain ⟨x, _, hx⟩ := Finset.exists_min_image Finset.univ bound ⟨none, Finset.mem_univ _⟩
  refine ⟨bound x, hpos x, fun i j hij => ?_⟩
  have hle : bound x ≤ (A j - A i) / (|B i - B j| + 1) := by
    simpa [bound, gap, hij] using hx (some (i, j)) (Finset.mem_univ _)
  have hden : 0 < |B i - B j| + 1 := by positivity
  have hmul := (le_div_iff₀ hden).mp hle
  have habs := mul_le_mul_of_nonneg_left (le_abs_self (B i - B j)) (hpos x).le
  nlinarith only [hmul, habs, hpos x]

private def edgeIndex (N : ℕ) : (Fin N × Fin N) ↪ ℕ :=
  (finProdFinEquiv : (Fin N × Fin N) ≃ Fin (N * N)).toEmbedding.trans
    ⟨Fin.val, fun _ _ => Fin.ext⟩

private def binaryData (e : Fin N × Fin N) : ℝ := (2 : ℝ) ^ (edgeIndex N e)

private def treeEdges {r : Fin N} (T : RootedTree G r) : Finset (Fin N × Fin N) :=
  (Finset.univ.erase r).map ⟨fun x => (x, T.parent x), fun _ _ h => congrArg Prod.fst h⟩

private theorem treeEdges_injective (r : Fin N) :
    Injective (treeEdges : RootedTree G r → Finset (Fin N × Fin N)) := by
  intro T U h
  apply RootedTree.ext
  funext x
  by_cases hx : x = r
  · subst x
    rw [T.root_fixed, U.root_fixed]
  · have hm : (x, T.parent x) ∈ treeEdges U := h ▸
      Finset.mem_map.mpr ⟨x, Finset.mem_erase.mpr ⟨hx, Finset.mem_univ _⟩, rfl⟩
    obtain ⟨y, _, hy⟩ := Finset.mem_map.mp hm
    change (y, U.parent y) = (x, T.parent x) at hy
    have hyx := congrArg Prod.fst hy
    change y = x at hyx
    subst y
    exact (congrArg Prod.snd hy).symm

private theorem binaryScore_injective (r : Fin N) :
    Injective (fun T : RootedTree G r => treeScore T binaryData) := by
  intro T U h
  apply treeEdges_injective r
  apply Finset.map_injective (edgeIndex N)
  apply Finset.geomSum_injective (n := 2) le_rfl
  simp only [treeEdges, Finset.sum_map]
  change treeScore T binaryData = treeScore U binaryData at h
  simp only [treeScore, binaryData] at h
  exact_mod_cast h

private def crossingData (S : Finset (Fin N)) (e : Fin N × Fin N) : ℝ :=
  if e.1 ∈ S ↔ e.2 ∈ S then 0 else 1

private theorem treeScore_crossing (S : Finset (Fin N)) {r : Fin N} (T : RootedTree G r) :
    treeScore T (crossingData S) = (cutArcs S T).card := by
  unfold treeScore crossingData cutArcs
  rw [← Finset.sum_boole (R := ℝ)]
  exact Finset.sum_congr rfl fun x _ => by split <;> simp_all

private theorem treeScore_add_scaled {r : Fin N} (T : RootedTree G r)
    (A B : Fin N × Fin N → ℝ) (t : ℝ) :
    treeScore T (fun e => A e + t * B e) = treeScore T A + t * treeScore T B := by
  simp only [treeScore, Finset.sum_add_distrib, Finset.mul_sum]

private theorem exists_cut_dominant [DecidableRel G] (S : Finset (Fin N))
    (d : Fin N × Fin N → ℝ)
    (hOne : ∀ r, ∃ T : RootedTree G r, (cutArcs S T).card = 1) :
    ∃ α : TreeFamily G, IsDominant G α ∧ ∀ r,
      (cutArcs S (α r)).card ≤ 1 ∧
      ∀ T : RootedTree G r, (cutArcs S T).card = (cutArcs S (α r)).card →
        treeScore T (signedData S d) ≤ treeScore (α r) (signedData S d) := by
  classical
  let I := Σ r, RootedTree G r
  let crossings (i : I) : ℝ := -(cutArcs S i.2).card
  let signed (i : I) : ℝ := treeScore i.2 (signedData S d)
  let binary (i : I) : ℝ := treeScore i.2 binaryData
  -- Minimize crossings first, maximize signed data second, then distinguish edge sets.
  obtain ⟨t, ht, hprimary⟩ := exists_small_perturbation crossings signed
  let base (i : I) := crossings i + t * signed i
  obtain ⟨ε, hε, hsecondary⟩ := exists_small_perturbation base binary
  let x (e : Fin N × Fin N) := -crossingData S e + t * signedData S d e + ε * binaryData e
  have hscore (r) (T : RootedTree G r) :
      treeScore T x = base ⟨r, T⟩ + ε * binary ⟨r, T⟩ := by
    unfold x
    rw [treeScore_add_scaled, treeScore_add_scaled]
    rw [show treeScore T (fun e => -crossingData S e) = -treeScore T (crossingData S) from
      Finset.sum_neg_distrib (fun v => crossingData S (v, T.parent v)), treeScore_crossing]
  have hinj (r) : Injective (fun T : RootedTree G r => treeScore T x) := by
    intro T U he
    change treeScore T x = treeScore U x at he
    rw [hscore, hscore] at he
    have hb : base ⟨r, T⟩ = base ⟨r, U⟩ :=
      le_antisymm (le_of_not_gt fun h => (hsecondary _ _ h).ne he.symm)
        (le_of_not_gt fun h => (hsecondary _ _ h).ne he)
    apply binaryScore_injective r
    change binary ⟨r, T⟩ = binary ⟨r, U⟩
    rw [hb, add_right_inj, mul_right_inj' hε.ne'] at he
    exact he
  have hmax (r) : ∃ T : RootedTree G r, ∀ U : RootedTree G r, treeScore U x ≤ treeScore T x := by
    obtain ⟨T, _⟩ := hOne r
    obtain ⟨V, _, hV⟩ := Finset.exists_max_image Finset.univ (fun U : RootedTree G r => treeScore U x)
      ⟨T, Finset.mem_univ T⟩
    exact ⟨V, fun U => hV U (Finset.mem_univ U)⟩
  choose α hα using hmax
  refine ⟨α, ⟨fun a b => Real.exp (x (a, b)), fun _ _ _ => Real.exp_pos _, ?_⟩, ?_⟩
  · intro r T hne
    simp only [treeWeight, ← Real.exp_sum, Real.exp_lt_exp]
    exact lt_of_le_of_ne (hα r T) (fun h => hne (hinj r h))
  · intro r
    have hbase (T : RootedTree G r) : base ⟨r, T⟩ ≤ base ⟨r, α r⟩ := by
      by_contra! hh
      exact (not_lt_of_ge (hα r T)) (by simpa only [hscore] using hsecondary _ _ hh)
    constructor
    · obtain ⟨T, hT⟩ := hOne r
      by_contra! h
      have hlt : crossings ⟨r, α r⟩ < crossings ⟨r, T⟩ := by
        change -(↑(cutArcs S (α r)).card : ℝ) < -(↑(cutArcs S T).card : ℝ)
        rw [neg_lt_neg_iff, hT]
        exact_mod_cast h
      exact (not_lt_of_ge (hbase T)) (hprimary _ _ hlt)
    · intro T hT
      have hb := hbase T
      change -(↑(cutArcs S T).card : ℝ) + t * signed ⟨r, T⟩ ≤
        -(↑(cutArcs S (α r)).card : ℝ) + t * signed ⟨r, α r⟩ at hb
      rw [hT, add_le_add_iff_left, mul_le_mul_iff_right₀ ht] at hb
      exact hb

private theorem cutArcs_card_eq_one {S : Finset (Fin N)} {r : Fin N} (T : RootedTree G r)
    (hr : r ∈ S) (hc : Sᶜ.Nonempty) (hcard : (cutArcs S T).card ≤ 1) :
    (cutArcs S T).card = 1 := by
  obtain ⟨x, hx⟩ := hc
  obtain ⟨y, hy, _⟩ := exists_crossing_into T hr (Finset.mem_compl.mp hx)
  exact le_antisymm hcard (Finset.card_pos.mpr ⟨y, hy⟩)

private theorem cut_separation {S : Finset (Fin N)} (hS : S.Nonempty) (hSc : Sᶜ.Nonempty)
    (d : Fin N × Fin N → ℝ) (α : TreeFamily G)
    (hOpt : ∀ r, (cutArcs S (α r)).card ≤ 1 ∧
      ∀ T : RootedTree G r, (cutArcs S T).card = (cutArcs S (α r)).card →
        treeScore T (signedData S d) ≤ treeScore (α r) (signedData S d))
    {a b c r : Fin N} (ha : a ∈ S) (hb : b ∉ S) (he : G a b)
    (hc : c ∉ S) (hr : r ∈ S) (hf : G c r) :
    G_factor d α c + d (c, r) ≤ G_factor d α a + d (a, b) := by
  have hc' : c ∈ Sᶜ := Finset.mem_compl.mpr hc
  have ha' : a ∉ Sᶜ := by simpa using ha
  have hSc' : (Sᶜ)ᶜ.Nonempty := by simpa using hS
  have hCardC : (cutArcs Sᶜ (α c)).card ≤ 1 := by simpa using (hOpt c).1
  have hA := stays_on_root_side (α a) ha hSc (hOpt a).1
  have hC := stays_on_root_side (α c) hc' hSc' hCardC
  let A := glueCut ha hc hr hf (restrictToSide (α a) hA) (restrictToSide (α c) hC)
  have hAc : (cutArcs S A).card = 1 := by simp [A, glueCut_cutArcs]
  have hAs := sideScores_glue ha hc hr hf (α a) (α c) hA hC d
  have hcompA := (hOpt a).2 A (hAc.trans (cutArcs_card_eq_one (α a) ha hSc (hOpt a).1).symm)
  rw [signedScore, signedScore] at hcompA
  change sideScore Sᶜ A d - sideScore S A d ≤ _ at hcompA
  rw [hAs.1, hAs.2] at hcompA
  have hA' : ∀ x ∈ (Sᶜ)ᶜ, x ≠ a → (α a).parent x ∈ (Sᶜ)ᶜ := by simpa using hA
  let C := glueCut hc' ha' (Finset.mem_compl.mpr hb) he
    (restrictToSide (α c) hC) (restrictToSide (α a) hA')
  have hCc : (cutArcs Sᶜ C).card = 1 := by simp only [C, glueCut_cutArcs, Finset.card_singleton]
  have hCs := sideScores_glue hc' ha' (Finset.mem_compl.mpr hb) he (α c) (α a) hC hA' d
  have hcompC := (hOpt c).2 C (by
    rw [← cutArcs_compl S C, ← cutArcs_compl S (α c), hCc,
      cutArcs_card_eq_one (α c) hc' hSc' hCardC])
  rw [signedScore, signedScore] at hcompC
  change sideScore Sᶜ C d - sideScore S C d ≤ _ at hcompC
  change sideScore Sᶜ C d = sideScore Sᶜ (α c) d ∧
    sideScore (Sᶜ)ᶜ C d = sideScore (Sᶜ)ᶜ (α a) d + d (a, b) at hCs
  rw [compl_compl] at hCs
  rw [hCs.1, hCs.2] at hcompC
  rw [G_factor_eq_treeScore, G_factor_eq_treeScore, treeScore_split S, treeScore_split S]
  linarith only [hcompA, hcompC]

/-- A single strictly dominant family separates all outgoing and incoming cut arcs. -/
theorem exists_dominant_cut_separation [DecidableRel G] (S : Finset (Fin N))
    (hS : S.Nonempty) (hSc : Sᶜ.Nonempty)
    (hTree : ∀ a ∈ S, Nonempty (InducedInTree G S a))
    (hTreec : ∀ c ∈ Sᶜ, Nonempty (InducedInTree G Sᶜ c))
    (hOut : ∃ a ∈ S, ∃ b ∉ S, G a b) (hIn : ∃ c ∉ S, ∃ r ∈ S, G c r)
    (d : Fin N × Fin N → ℝ) :
    ∃ α : TreeFamily G, IsDominant G α ∧
      ∀ a ∈ S, ∀ b ∉ S, G a b → ∀ c ∉ S, ∀ r ∈ S, G c r →
        G_factor d α c + d (c, r) ≤ G_factor d α a + d (a, b) := by
  have hOne (r : Fin N) : ∃ T : RootedTree G r, (cutArcs S T).card = 1 := by
    by_cases hr : r ∈ S
    · obtain ⟨c, hc, b, hb, he⟩ := hIn
      obtain ⟨A⟩ := hTree r hr
      obtain ⟨C⟩ := hTreec c (Finset.mem_compl.mpr hc)
      exact ⟨glueCut hr hc hb he A C, by rw [glueCut_cutArcs, Finset.card_singleton]⟩
    · obtain ⟨a, ha, b, hb, he⟩ := hOut
      obtain ⟨C⟩ := hTreec r (Finset.mem_compl.mpr hr)
      obtain ⟨A⟩ := hTree a ha
      let A' : InducedInTree G (Sᶜ)ᶜ a := by simpa using A
      have ha' : a ∉ Sᶜ := by simpa using ha
      let T := glueCut (Finset.mem_compl.mpr hr) ha' (Finset.mem_compl.mpr hb) he C A'
      exact ⟨T, by rw [← cutArcs_compl S T]; simp only [T, glueCut_cutArcs, Finset.card_singleton]⟩
  obtain ⟨α, hα, hOpt⟩ := exists_cut_dominant S d hOne
  exact ⟨α, hα, fun a ha b hb he c hc r hr hf => cut_separation hS hSc d α hOpt ha hb he hc hr hf⟩

/-- The binary vertex potential associated with the cut. -/
def cutIndicator (S : Finset (Fin N)) (a : Fin N) : ℝ := if a ∈ S then 1 else 0

/-- The binary-cut bound holds for one dominant family simultaneously for all rates. -/
theorem binaryCut_conjectureC_all_N (G : Fin N → Fin N → Prop) [DecidableRel G]
    (S : Finset (Fin N)) (hS : S.Nonempty) (hSc : Sᶜ.Nonempty)
    (hTree : ∀ a ∈ S, Nonempty (InducedInTree G S a))
    (hTreec : ∀ c ∈ Sᶜ, Nonempty (InducedInTree G Sᶜ c))
    (hOut : ∃ a ∈ S, ∃ b ∉ S, G a b) (hIn : ∃ c ∉ S, ∃ r ∈ S, G c r)
    (d : Fin N × Fin N → ℝ) :
    ∃ α : TreeFamily G, IsDominant G α ∧ IsUniquelyConstructable G α ∧
      ∀ W : Fin N → Fin N → ℝ, (∀ a b, G a b → 0 ≤ W a b) →
        (∑ r, adjObs G W (cutIndicator S) r * F_vec G W d r) ≤
          ∑ r, adjObs G W (cutIndicator S) r * G_factor d α r := by
  classical
  obtain ⟨α, hα, hsep⟩ := exists_dominant_cut_separation S hS hSc hTree hTreec hOut hIn d
  refine ⟨α, hα, isDominant_implies_unique hα, fun W hW => ?_⟩
  let incoming : Finset (Fin N × Fin N) :=
    Finset.univ.filter fun e => e.1 ∉ S ∧ e.2 ∈ S ∧ G e.1 e.2
  have hne : incoming.Nonempty := by
    obtain ⟨c, hc, r, hr, hf⟩ := hIn
    exact ⟨(c, r), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc, hr, hf⟩⟩
  let g (e : Fin N × Fin N) := G_factor d α e.1 + d e
  obtain ⟨e, he, hmax⟩ := Finset.exists_max_image incoming g hne
  obtain ⟨he₁, he₂, heG⟩ := (Finset.mem_filter.mp he).2
  let τ := g e
  let φ (a : Fin N) := τ * cutIndicator S a
  have hedge (a b : Fin N) (hG : G a b) :
      φ a - φ b ≤ (cutIndicator S a - cutIndicator S b) * g (a, b) := by
    by_cases ha : a ∈ S <;> by_cases hb : b ∈ S
    · simp [φ, cutIndicator, ha, hb]
    · have h := hsep a ha b hb hG e.1 he₁ e.2 he₂ heG
      simpa [φ, τ, g, cutIndicator, ha, hb] using h
    · have h := hmax (a, b) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha, hb, hG⟩)
      simpa [φ, τ, g, cutIndicator, ha, hb] using neg_le_neg h
    · simp [φ, cutIndicator, ha, hb]
  have hsum :
      0 ≤ ∑ a, ∑ b, balFlux G W a b * (cutIndicator S a - cutIndicator S b) * g (a, b) := by
    rw [← sum_adjObs_eq_zero G W φ]
    apply Finset.sum_le_sum
    intro a _
    apply Finset.sum_le_sum
    intro b _
    by_cases hG : G a b
    · have hnn : 0 ≤ balFlux G W a b := by
        rw [balFlux, ite_eq_left hG]
        exact mul_nonneg (Finset.sum_nonneg fun T _ => treeWeight_nonneg G W hW T) (hW a b hG)
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hedge a b hG) hnn
    · simp [balFlux, hG]
  rw [← sub_nonneg, ← Finset.sum_sub_distrib]
  simp_rw [← mul_sub]
  rw [adjoint_trilinear_gap_all_N G W hW]
  exact hsum

private def completeInducedTree (S : Finset (Fin N)) {r : Fin N} (hr : r ∈ S) :
    InducedInTree (completeDigraph N) S r where
  parent := fun _ => r
  root_fixed := rfl
  valid_edge _ _ hx := ⟨hx, hr⟩
  reaches_root _ _ := ⟨1, rfl⟩

/-- Every nonempty proper cut of the complete bidirected graph satisfies the binary-cut bound. -/
theorem binaryCut_conjectureC_completeGraph_all_N (_hN : 2 ≤ N)
    (S : Finset (Fin N)) (hS : S.Nonempty) (hSc : Sᶜ.Nonempty)
    (W : Fin N → Fin N → ℝ) (hW : ∀ a b, completeDigraph N a b → 0 < W a b)
    (d : Fin N × Fin N → ℝ) :
    ∃ α : TreeFamily (completeDigraph N),
      IsDominant (completeDigraph N) α ∧ IsUniquelyConstructable (completeDigraph N) α ∧
        (∑ r, adjObs (completeDigraph N) W (cutIndicator S) r * F_vec (completeDigraph N) W d r) ≤
          ∑ r, adjObs (completeDigraph N) W (cutIndicator S) r * G_factor d α r := by
  obtain ⟨a, ha⟩ := hS
  obtain ⟨b, hb⟩ := hSc
  have hb' := Finset.mem_compl.mp hb
  have he : a ≠ b := ne_of_mem_of_not_mem ha hb'
  obtain ⟨α, hα, huniq, hbound⟩ := binaryCut_conjectureC_all_N (completeDigraph N) S
    ⟨a, ha⟩ ⟨b, hb⟩ (fun _ hx => ⟨completeInducedTree S hx⟩)
    (fun _ hx => ⟨completeInducedTree Sᶜ hx⟩) ⟨a, ha, b, hb', he⟩ ⟨b, hb', a, ha, he.symm⟩ d
  exact ⟨α, hα, huniq, hbound W (fun a b h => (hW a b h).le)⟩

end

end FancherHorowitz
