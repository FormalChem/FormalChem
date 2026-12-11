import Conjectures.FancherHorowitz.CactusClosure
import Mathlib.Tactic.LinearCombination

open scoped BigOperators Function

namespace FancherHorowitz

noncomputable section

variable {N : ℕ} {G : Fin N → Fin N → Prop} {a b : Fin N}

private def undirectedEdge (T : RootedTree G a) (u v : Fin N) : Prop :=
  (u ≠ a ∧ T.parent u = v) ∨ (v ≠ a ∧ T.parent v = u)

private theorem reaches_of_eventually {p : Fin N → Fin N} {v r : Fin N}
    (hr : p r = r) (h : ∃ k, p^[k] v = r) : p^[N] v = r := by
  classical
  let k := Nat.find h
  have hk : p^[k] v = r := Nat.find_spec h
  have hle : k ≤ N := by
    have hinj : Function.Injective (fun i : Fin (k + 1) => p^[i.val] v) := by
      intro i j hij
      suffices ordered : ∀ i j : Fin (k + 1), i.val ≤ j.val → p^[i.val] v = p^[j.val] v →
          i = j by
        rcases le_total i.val j.val with hij' | hji
        · exact ordered i j hij' hij
        · exact (ordered j i hji hij.symm).symm
      intro i j hij' heq
      apply Fin.ext
      have hj : j.val ≤ k := by have := j.isLt; omega
      have hh : p^[k - j.val + i.val] v = r := by
        rw [Function.iterate_add_apply, heq, ← Function.iterate_add_apply, Nat.sub_add_cancel hj]
        exact hk
      have hmin : k ≤ k - j.val + i.val := Nat.find_min' h hh
      omega
    have hc := Fintype.card_le_of_injective _ hinj
    simp only [Fintype.card_fin] at hc
    omega
  calc
    p^[N] v = p^[N - k + k] v := congrArg (fun n => p^[n] v) (Nat.sub_add_cancel hle).symm
    _ = r := by rw [Function.iterate_add_apply, hk, Function.iterate_fixed hr]

private def shiftParent (T : RootedTree G a) (b v : Fin N) : Fin N :=
  if v = a ∨ v = b then b else T.parent v

private theorem shift_reaches (T : RootedTree G a) (b : Fin N) (k : ℕ) (v : Fin N)
    (h : T.parent^[k] v = b) : (shiftParent T b)^[k] v = b := by
  induction k generalizing v with
  | zero => exact h
  | succ k ih =>
    rw [Function.iterate_succ_apply] at h ⊢
    by_cases hv : v = a ∨ v = b
    · simp [shiftParent, hv, Function.iterate_fixed (show shiftParent T b b = b by simp [shiftParent])]
    · rw [show shiftParent T b v = T.parent v by simp [shiftParent, hv]]
      exact ih _ h

private def shiftRoot (hsym : ∀ u v, G u v → G v u) (T : RootedTree G a)
    (hne : b ≠ a) (hb : T.parent b = a) : RootedTree G b where
  parent := shiftParent T b
  root_fixed := by simp [shiftParent]
  valid_edge v hv := by
    by_cases ha : v = a
    · subst v
      simpa [shiftParent, hb] using hsym _ _ (T.valid_edge b hne)
    · simpa [shiftParent, ha, hv] using T.valid_edge v ha
  reaches_root v := by
    apply reaches_of_eventually (by simp [shiftParent])
    have reach (k : ℕ) (u : Fin N) (h : T.parent^[k] u = a) :
        ∃ j, (shiftParent T b)^[j] u = b := by
      induction k generalizing u with
      | zero =>
        have hu : u = a := h
        exact ⟨1, by simp [shiftParent, hu]⟩
      | succ k ih =>
        by_cases hu : u = a ∨ u = b
        · exact ⟨1, by simp [shiftParent, hu]⟩
        · obtain ⟨j, hj⟩ := ih _ (by simpa only [Function.iterate_succ_apply] using h)
          exact ⟨j + 1, by simpa [Function.iterate_succ_apply, shiftParent, hu] using hj⟩
    exact reach N v (T.reaches_root v)

private theorem shift_edges (hsym : ∀ u v, G u v → G v u) (T : RootedTree G a)
    (hne : b ≠ a) (hb : T.parent b = a) (u v : Fin N) :
    undirectedEdge (shiftRoot hsym T hne hb) u v ↔ undirectedEdge T u v := by
  change ((u ≠ b ∧ shiftParent T b u = v) ∨ (v ≠ b ∧ shiftParent T b v = u)) ↔ _
  grind [undirectedEdge, shiftParent]

private theorem shift_weight (hsym : ∀ u v, G u v → G v u) (T : RootedTree G a)
    (hne : b ≠ a) (hb : T.parent b = a) (W : Fin N → Fin N → ℝ) (π : Fin N → ℝ)
    (hπ : ∀ v, 0 < π v)
    (h : ∀ u v, G u v → π u * W u v = π v * W v u) :
    treeWeight W (shiftRoot hsym T hne hb) / π b = treeWeight W T / π a := by
  let S := shiftRoot hsym T hne hb
  have he : (Finset.univ.erase b).erase a = (Finset.univ.erase a).erase b := by
    ext v
    simp [and_comm]
  have hp : (∏ v ∈ (Finset.univ.erase b).erase a, W v (S.parent v)) =
      ∏ v ∈ (Finset.univ.erase a).erase b, W v (T.parent v) := by
    refine Finset.prod_congr he fun v hv => ?_
    have ⟨ha, hv'⟩ := Finset.mem_erase.mp hv
    simp [S, shiftRoot, shiftParent, ha, (Finset.mem_erase.mp hv').1]
  have hba := h b a (hb ▸ T.valid_edge b hne)
  apply (div_eq_div_iff (hπ b).ne' (hπ a).ne').mpr
  change treeWeight W S * π a = _
  rw [treeWeight, treeWeight,
    ← Finset.prod_erase_mul _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ a⟩),
    ← Finset.prod_erase_mul (Finset.univ.erase a) _
      (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ b⟩), hp, hb]
  simp only [S, shiftRoot, shiftParent, true_or, ite_true]
  linear_combination -(∏ v ∈ (Finset.univ.erase a).erase b, W v (T.parent v)) * hba

private theorem reorient_exists (hsym : ∀ u v, G u v → G v u) (T : RootedTree G a)
    (k : ℕ) (hk : T.parent^[k] b = a) :
    ∃ S : RootedTree G b, (∀ u v, undirectedEdge S u v ↔ undirectedEdge T u v) ∧
      ∀ (W : Fin N → Fin N → ℝ) (π : Fin N → ℝ),
        (∀ v, 0 < π v) → (∀ u v, G u v → π u * W u v = π v * W v u) →
        treeWeight W S / π b = treeWeight W T / π a := by
  induction k generalizing a T with
  | zero =>
    have hab : b = a := hk
    subst a
    exact ⟨T, fun _ _ => Iff.rfl, fun _ _ _ _ => rfl⟩
  | succ k ih =>
    let c := T.parent^[k] b
    by_cases hc : c = a
    · exact ih T hc
    · have hca : T.parent c = a := by simpa only [Function.iterate_succ_apply'] using hk
      let S := shiftRoot hsym T hc hca
      obtain ⟨R, he, hw⟩ := ih S (shift_reaches T c k b rfl)
      exact ⟨R, fun u v => (he u v).trans (shift_edges hsym T hc hca u v),
        fun W π hπ h => (hw W π hπ h).trans (shift_weight hsym T hc hca W π hπ h)⟩

private theorem eq_of_edges_subset (T S : RootedTree G a)
    (h : ∀ v, v ≠ a → undirectedEdge T v (S.parent v)) : S = T := by
  apply RootedTree.ext
  funext v
  by_contra hv
  have step (u : Fin N) (hu : S.parent u ≠ T.parent u) :
      S.parent (S.parent u) ≠ T.parent (S.parent u) := by
    have hua : u ≠ a := by rintro rfl; exact hu (S.root_fixed.trans T.root_fixed.symm)
    rcases h u hua with ⟨_, he⟩ | ⟨_, he⟩
    · exact (hu he.symm).elim
    · intro hh
      have hcycle : S.parent^[2] u = u := hh.trans he
      have hroot : S.parent^[2 * N] u = a := by
        rw [two_mul, Function.iterate_add_apply, S.reaches_root]
      rw [Function.iterate_mul, Function.iterate_fixed hcycle] at hroot
      exact hua hroot
  have diff (k : ℕ) : S.parent (S.parent^[k] v) ≠ T.parent (S.parent^[k] v) := by
    induction k with
    | zero => exact hv
    | succ k ih => rw [Function.iterate_succ_apply']; exact step _ ih
  exact diff N (by rw [S.reaches_root, S.root_fixed, T.root_fixed])

/-- Orient the same undirected spanning tree toward a new root. -/
def reorient (hsym : ∀ u v, G u v → G v u) (T : RootedTree G a) (b : Fin N) :
    RootedTree G b :=
  (reorient_exists hsym T N (T.reaches_root b)).choose

private theorem reorient_edges (hsym : ∀ u v, G u v → G v u) (T : RootedTree G a)
    (b u v : Fin N) : undirectedEdge (reorient hsym T b) u v ↔ undirectedEdge T u v :=
  (reorient_exists hsym T N (T.reaches_root b)).choose_spec.1 u v

private theorem reorient_reorient (hsym : ∀ u v, G u v → G v u) (T : RootedTree G a)
    (b : Fin N) : reorient hsym (reorient hsym T b) a = T := by
  apply eq_of_edges_subset T
  intro v hv
  exact (reorient_edges hsym T b _ _).mp
    ((reorient_edges hsym (reorient hsym T b) a _ _).mp (Or.inl ⟨hv, rfl⟩))

private def reorientEquiv (hsym : ∀ u v, G u v → G v u) (a b : Fin N) :
    RootedTree G a ≃ RootedTree G b :=
  ⟨fun T => reorient hsym T b, fun T => reorient hsym T a,
    fun T => reorient_reorient hsym T b, fun T => reorient_reorient hsym T a⟩

/-- The family that orients one undirected spanning tree toward each root. -/
def symFamily (hsym : ∀ u v, G u v → G v u) (T : RootedTree G a) : TreeFamily G :=
  fun b => reorient hsym T b

theorem symFamily_isDominant (hsym : ∀ u v, G u v → G v u) (T : RootedTree G a) :
    IsDominant G (symFamily hsym T) := by
  classical
  let W (u v : Fin N) : ℝ := if undirectedEdge T u v then 2 else 1
  have pos (u v : Fin N) : 0 < W u v := by dsimp [W]; split <;> norm_num
  refine ⟨W, fun u v _ => pos u v, fun r S hS => ?_⟩
  have htwo (v : Fin N) (hv : v ∈ Finset.univ.erase r) :
      W v ((symFamily hsym T r).parent v) = 2 :=
    ite_eq_left ((reorient_edges hsym T r _ _).mp (Or.inl ⟨(Finset.mem_erase.mp hv).1, rfl⟩))
  apply Finset.prod_lt_prod₀ (fun v _ => pos v (S.parent v))
  · intro v hv
    rw [htwo v hv]
    dsimp [W]
    split <;> norm_num
  · have hex : ∃ v, v ≠ r ∧ ¬undirectedEdge T v (S.parent v) := by
      by_contra! h
      exact hS (eq_of_edges_subset _ S fun v hv => (reorient_edges hsym T r _ _).mpr (h v hv))
    obtain ⟨v, hv, he⟩ := hex
    have hm : v ∈ Finset.univ.erase r := Finset.mem_erase.mpr ⟨hv, Finset.mem_univ v⟩
    exact ⟨v, hm, by rw [htwo v hm]; norm_num [W, he]⟩

/-- Positive rates satisfy detailed balance when the two stationary edge fluxes agree. -/
def DetailedBalance (G : Fin N → Fin N → Prop) (W : Fin N → Fin N → ℝ) : Prop :=
  ∃ π : Fin N → ℝ, (∀ u, 0 < π u) ∧ ∀ u v, G u v → π u * W u v = π v * W v u

variable [DecidableRel G] {W : Fin N → Fin N → ℝ}

theorem conjectureADom_detailedBalance (hsym : ∀ u v, G u v → G v u)
    (_hloop : ∀ u, ¬G u u) (hW : ∀ u v, G u v → 0 < W u v)
    (hdb : DetailedBalance G W) (hsum : ∀ r, 0 < treeSum G W r) :
    ConjectureADom G W := by
  classical
  rcases isEmpty_or_nonempty (Fin N) with h | h
  · let := h
    let : Unique (TreeFamily G) := Pi.uniqueOfIsEmpty _
    refine ⟨fun _ => 1, fun _ => zero_le_one, fun σ hσ => ?_, by simp, fun r _ => h.elim r⟩
    exact (hσ ⟨fun _ _ => 1, fun u => h.elim u, fun r => h.elim r⟩).elim
  obtain ⟨r₀⟩ := h
  obtain ⟨π, hπ, hb⟩ := hdb
  have scale (r : Fin N) (T : RootedTree G r₀) :
      treeWeight W (reorient hsym T r) / π r = treeWeight W T / π r₀ :=
    (reorient_exists hsym T N (T.reaches_root r)).choose_spec.2 W π hπ hb
  have sumScale (r : Fin N) : treeSum G W r / π r = treeSum G W r₀ / π r₀ := by
    simp only [treeSum, Finset.sum_div]
    exact (Fintype.sum_equiv (reorientEquiv hsym r₀ r) _ _ fun T => (scale r T).symm).symm
  let w (T : RootedTree G r₀) := treeWeight W T / treeSum G W r₀
  have ratio (r : Fin N) (T : RootedTree G r₀) :
      treeWeight W (reorient hsym T r) / treeSum G W r = w T := by
    calc
      _ = (treeWeight W (reorient hsym T r) / π r) / (treeSum G W r / π r) :=
        (div_div_div_cancel_right₀ (hπ r).ne' _ _).symm
      _ = w T := by rw [scale, sumScale, div_div_div_cancel_right₀ (hπ r₀).ne']
  let θ (σ : TreeFamily G) : ℝ := ∑ T, if symFamily hsym T = σ then w T else 0
  have push (f : TreeFamily G → ℝ) :
      (∑ σ, θ σ * f σ) = ∑ T, w T * f (symFamily hsym T) := by
    simp only [θ, Finset.sum_mul, ite_mul, zero_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun T _ => by simp
  refine ⟨θ, fun σ => Finset.sum_nonneg fun T _ => ?_, fun σ hσ => ?_, ?_, fun r e => ?_⟩
  · split
    · exact div_nonneg (Finset.prod_nonneg fun v hv =>
        (hW _ _ (T.valid_edge v (Finset.mem_erase.mp hv).1)).le) (hsum r₀).le
    · exact le_rfl
  · refine Finset.sum_eq_zero fun T _ => ?_
    have he : symFamily hsym T ≠ σ := fun he => hσ (he ▸ symFamily_isDominant hsym T)
    simp [he]
  · have mass := push (fun _ => 1)
    simp only [mul_one, w, ← Finset.sum_div] at mass
    rw [mass]
    exact div_self (hsum r₀).ne'
  · rw [push, P_mat, Finset.sum_div]
    refine (Fintype.sum_equiv (reorientEquiv hsym r₀ r) _ _ fun T => ?_).symm
    change w T * (if (reorient hsym T r).usesEdge e then 1 else 0) =
      (if (reorient hsym T r).usesEdge e then treeWeight W (reorient hsym T r) else 0) /
        treeSum G W r
    split <;> simp [ratio]

variable (hsym : ∀ u v, G u v → G v u) (hloop : ∀ u, ¬G u u)
  (hW : ∀ u v, G u v → 0 < W u v) (hdb : DetailedBalance G W)
  (hsum : ∀ r, 0 < treeSum G W r)

include hsym hloop hW hdb hsum in
theorem conjectureA_detailedBalance : ConjectureA G W :=
  (conjectureADom_detailedBalance hsym hloop hW hdb hsum).toConjectureA

include hsym hloop hW hdb hsum in
theorem conjectureB_detailedBalance : ConjectureB G W :=
  (conjectureA_iff_conjectureB hsum).mp (conjectureA_detailedBalance hsym hloop hW hdb hsum)

include hsym hloop hW hdb hsum in
theorem conjectureC_detailedBalance (d : Fin N × Fin N → ℝ) : ConjectureC G W d := by
  obtain ⟨θ, hθ, hm⟩ := conjectureB_detailedBalance hsym hloop hW hdb hsum
  exact ⟨θ, hθ, hm d⟩

end

end FancherHorowitz
