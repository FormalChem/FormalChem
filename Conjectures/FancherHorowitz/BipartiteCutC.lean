import Conjectures.FancherHorowitz.AdjointDualityC
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Bipartite and bidirected binary cuts

The two-vertex-side proof uses four threshold cases. The Voronoi proof allows all maximizing
arcs, including ties. The bidirected theorem contracts the monochromatic
strongly connected components and lifts the resulting tree family.
-/

open scoped BigOperators
open Function Relation

namespace FancherHorowitz

noncomputable section

variable {N : ℕ} {G : Fin N → Fin N → Prop}

/-- Each arc crosses the cut. -/
def PureBipartite (G : Fin N → Fin N → Prop) (S : Finset (Fin N)) : Prop :=
  ∀ a b, G a b → (a ∈ S ↔ b ∉ S)

/-- The same tree family bounds the adjoint response at every positive arc rate. -/
def BinaryCutBound (G : Fin N → Fin N → Prop) [DecidableRel G]
    (S : Finset (Fin N)) (d : Fin N × Fin N → ℝ) (α : TreeFamily G) : Prop :=
  ∀ W : Fin N → Fin N → ℝ, (∀ a b, G a b → 0 < W a b) →
    (∑ r, adjObs G W (cutIndicator S) r * F_vec G W d r) ≤
      ∑ r, adjObs G W (cutIndicator S) r * G_factor d α r

/-- Edgewise inequalities for a Bellman–Ford potential. -/
def BinaryCutPotential (G : Fin N → Fin N → Prop) (S : Finset (Fin N))
    (d : Fin N × Fin N → ℝ) (α : TreeFamily G) (ψ : Fin N → ℝ) : Prop :=
  ∀ a b, G a b → ψ a - ψ b ≤
    (cutIndicator S a - cutIndicator S b) * (G_factor d α a + d (a, b))

private theorem binaryCutBound_of_potential [DecidableRel G] {S : Finset (Fin N)}
    {d : Fin N × Fin N → ℝ} {α : TreeFamily G} {ψ : Fin N → ℝ}
    (hα : IsDominant G α) (hψ : BinaryCutPotential G S d α ψ) :
    BinaryCutBound G S d α := by
  classical
  let θ (β : TreeFamily G) : ℝ := if β = α then 1 else 0
  have hθ : UniqueWeights G θ := by
    refine ⟨fun β => ?_, fun β hβ => ?_, by simp [θ]⟩
    · by_cases h : β = α <;> simp [θ, h]
    · have h : β ≠ α := fun he => hβ (he.symm ▸ isDominant_implies_unique hα)
      simp [θ, h]
  have h := globalW_potential_implies_adjObs_bound G (cutIndicator S) d θ hθ ψ
    (by
      intro a b hab
      simpa [θ, ite_mul] using hψ a b hab)
  intro W hW
  simpa [θ, ite_mul] using (h W fun a b hab => (hW a b hab).le).1

private theorem tree_of_reachable {r : Fin N} (h : ∀ x, ReflTransGen G x r) :
    Nonempty (RootedTree G r) :=
  tree_of_reaches_root h

private theorem incoming_nonempty (hConn : ∀ a b, ReflTransGen G a b)
    (S : Finset (Fin N)) (hS : S.Nonempty) (hG : PureBipartite G S)
    {c : Fin N} (hc : c ∉ S) : ∃ a ∈ S, G a c := by
  obtain ⟨a, ha⟩ := hS
  rcases (hConn a c).cases_tail with h | ⟨b, _, hb⟩
  · exact (hc (h.symm ▸ ha)).elim
  · exact ⟨b, (hG b c hb).mpr hc, hb⟩

private theorem outgoing_nonempty (hConn : ∀ a b, ReflTransGen G a b)
    (S : Finset (Fin N)) (hS : S.Nonempty) (hG : PureBipartite G S)
    {c : Fin N} (hc : c ∉ S) : ∃ a ∈ S, G c a := by
  obtain ⟨a, ha⟩ := hS
  rcases (hConn c a).cases_head with h | ⟨b, hb, _⟩
  · exact (hc (h.symm ▸ ha)).elim
  · exact ⟨b, not_not.mp (mt (hG c b hb).mpr hc), hb⟩

private def rerootAlong {a c : Fin N} (T : RootedTree G a) (h : G a c) (hac : a ≠ c) :
    RootedTree G c := by
  let p := update (update T.parent a c) c c
  have hp : p c = c := update_self _ _ _
  have ha : p a = c := by simp [p, update_of_ne hac]
  have he (x : Fin N) (hxa : x ≠ a) (hxc : x ≠ c) : p x = T.parent x := by
    simp [p, update_of_ne hxa, update_of_ne hxc]
  refine ⟨p, hp, fun x hx => ?_, fun x => iterate_eq_fixed_of_exists hp ?_⟩
  · by_cases hxa : x = a
    · simpa [hxa, ha] using h
    · rw [he x hxa hx]
      exact T.valid_edge x hxa
  · have reach (k : ℕ) (y : Fin N) (hy : (T.parent^[k]) y = a) :
        ∃ j, (p^[j]) y = c := by
      induction k generalizing y with
      | zero => exact ⟨1, by simpa [show y = a from hy] using ha⟩
      | succ k ih =>
        by_cases hyc : y = c
        · exact ⟨0, hyc⟩
        by_cases hya : y = a
        · exact ⟨1, by simpa [hya] using ha⟩
        obtain ⟨j, hj⟩ := ih (T.parent y) (by simpa only [iterate_succ_apply] using hy)
        exact ⟨j + 1, by rw [iterate_succ_apply, he y hya hyc, hj]⟩
    exact reach N x (T.reaches_root x)

private abbrev score {r : Fin N} (T : RootedTree G r) (f : Fin N × Fin N → ℝ) : ℝ :=
  cutTreeScore T f

private theorem factor_eq_score (d : Fin N × Fin N → ℝ) (α : TreeFamily G) (r : Fin N) :
    G_factor d α r = score (α r) d :=
  G_factor_eq_cutTreeScore d α r

private theorem score_reroot {a c : Fin N} (T : RootedTree G a) (h : G a c) (hac : a ≠ c)
    (f : Fin N × Fin N → ℝ) :
    score (rerootAlong T h hac) f + f (c, T.parent c) = score T f + f (a, c) := by
  let U := rerootAlong T h hac
  have he : (Finset.univ.erase a : Finset (Fin N)).erase c =
      (Finset.univ.erase c).erase a := by ext x; simp [and_comm]
  have hs : (∑ x ∈ (Finset.univ.erase a).erase c, f (x, T.parent x)) =
      ∑ x ∈ (Finset.univ.erase c).erase a, f (x, U.parent x) := by
    rw [← he]
    apply Finset.sum_congr rfl
    intro x hx
    obtain ⟨hxc, hxa, _⟩ := (Finset.mem_erase.mp hx).imp_right Finset.mem_erase.mp
    simp [U, rerootAlong, update_of_ne hxc, update_of_ne hxa]
  have hT := Finset.sum_erase_add (Finset.univ.erase a) (fun x => f (x, T.parent x))
    (Finset.mem_erase.mpr ⟨hac.symm, Finset.mem_univ c⟩)
  have hU := Finset.sum_erase_add (Finset.univ.erase c) (fun x => f (x, U.parent x))
    (Finset.mem_erase.mpr ⟨hac, Finset.mem_univ a⟩)
  have hp : U.parent a = c := by simp [U, rerootAlong, update_of_ne hac]
  rw [hp, ← hs] at hU
  change (∑ x ∈ Finset.univ.erase c, f (x, U.parent x)) + f (c, T.parent c) =
    (∑ x ∈ Finset.univ.erase a, f (x, T.parent x)) + f (a, c)
  linarith only [hT, hU]

private def rightScore (S : Finset (Fin N)) (f : Fin N × Fin N → ℝ)
    (e : Fin N × Fin N) : ℝ := if e.1 ∈ S then 0 else f e

private def leftCost (S : Finset (Fin N)) (d : Fin N × Fin N → ℝ)
    (e : Fin N × Fin N) : ℝ := if e.1 ∈ S then -d e else 0

private theorem score_split {r : Fin N} (T : RootedTree G r)
    (S : Finset (Fin N)) (d : Fin N × Fin N → ℝ) :
    score T d = score T (rightScore S d) - score T (leftCost S d) := by
  change (∑ x ∈ Finset.univ.erase r, d (x, T.parent x)) =
    (∑ x ∈ Finset.univ.erase r, rightScore S d (x, T.parent x)) -
      ∑ x ∈ Finset.univ.erase r, leftCost S d (x, T.parent x)
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : x ∈ S <;> simp [rightScore, leftCost, hx]

private theorem best_successor (G : Fin N → Fin N → Prop)
    (w : Fin N × Fin N → ℝ) (c : Fin N) (h : ∃ a, G c a) :
    ∃ a, G c a ∧ ∀ b, G c b → w (c, b) ≤ w (c, a) := by
  classical
  let U := Finset.univ.filter (G c)
  obtain ⟨a, ha⟩ := h
  obtain ⟨b, hb, hmax⟩ := Finset.exists_max_image U (fun x => w (c, x))
    ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩⟩
  exact ⟨b, (Finset.mem_filter.mp hb).2,
    fun x hx => hmax x (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩)⟩

private theorem score_eq_of_saturates {r : Fin N} (S : Finset (Fin N))
    (w : Fin N × Fin N → ℝ) (m : Fin N → ℝ)
    (hmax : ∀ x y, x ∉ S → G x y → w (x, y) ≤ m x)
    (T : RootedTree G r) (hT : ∀ x, x ≠ r → x ∉ S → w (x, T.parent x) = m x)
    (U : RootedTree G r) (hU : score T (rightScore S w) ≤ score U (rightScore S w)) :
    ∀ x, x ≠ r → x ∉ S → w (x, U.parent x) = m x := by
  have hpoint (x : Fin N) (hx : x ∈ Finset.univ.erase r) :
      rightScore S w (x, U.parent x) ≤ rightScore S w (x, T.parent x) := by
    by_cases h : x ∈ S
    · simp [rightScore, h]
    · simpa [rightScore, h, hT x (Finset.mem_erase.mp hx).1 h] using
        hmax x (U.parent x) h (U.valid_edge x (Finset.mem_erase.mp hx).1)
  intro x hxr hxS
  have h := (Finset.sum_eq_sum_iff_of_le hpoint).mp
    (le_antisymm (Finset.sum_le_sum hpoint) hU) x (by simp [hxr])
  simpa [rightScore, hxS, hT x hxr hxS] using h

private theorem potential_of_two_step (S : Finset (Fin N)) (hG : PureBipartite G S)
    (hIn : ∀ c, c ∉ S → ∃ a ∈ S, G a c)
    (d : Fin N × Fin N → ℝ) (α : TreeFamily G) (p : Fin N → ℝ)
    (h : ∀ a c b, a ∈ S → c ∉ S → G a c → G c b →
      G_factor d α c + d (c, b) - p b ≤ G_factor d α a + d (a, c) - p a) :
    ∃ ψ, BinaryCutPotential G S d α ψ := by
  classical
  let ins (c : Fin N) := Finset.univ.filter (fun a => a ∈ S ∧ G a c)
  have hne (c : Fin N) (hc : c ∉ S) : (ins c).Nonempty := by
    obtain ⟨a, ha, he⟩ := hIn c hc
    exact ⟨a, by simp [ins, ha, he]⟩
  let cost (c a : Fin N) := G_factor d α a + d (a, c) - p a
  let ψ (a : Fin N) := if ha : a ∉ S then -(ins a).inf' (hne a ha) (cost a) else p a
  refine ⟨ψ, fun a b hab => ?_⟩
  by_cases ha : a ∈ S
  · have hb := (hG a b hab).mp ha
    have hmin := Finset.inf'_le (cost b) (show a ∈ ins b by simp [ins, ha, hab])
    simp [ψ, ha, hb, cutIndicator, cost] at hmin ⊢
    linarith only [hmin]
  · have hb := not_not.mp (mt (hG a b hab).mpr ha)
    have hmin : G_factor d α a + d (a, b) - p b ≤ (ins a).inf' (hne a ha) (cost a) := by
      apply Finset.le_inf'
      intro x hx
      have hm := (Finset.mem_filter.mp hx).2
      exact h x a b hm.1 ha hm.2 hab
    simp [ψ, ha, hb, cutIndicator]
    linarith only [hmin]

/-- The auxiliary graph contains every maximizing two-step realization. -/
def VoronoiArc (G : Fin N → Fin N → Prop) (S : Finset (Fin N))
    (d : Fin N × Fin N → ℝ) (a b : ↥S) : Prop :=
  ∃ c, c ∉ S ∧ G a c ∧ G c b ∧ ∀ x ∈ S, G c x → d (c, x) ≤ d (c, b)

/-- Strong connectivity of the maximizing Voronoi graph gives one dominant
family using the right-first, left-second scores. -/
theorem bipartite_voronoiSC_conjectureC_all_N [DecidableRel G]
    (hConn : ∀ a b, ReflTransGen G a b) (S : Finset (Fin N)) (hS : S.Nonempty)
    (_hSc : Sᶜ.Nonempty) (hG : PureBipartite G S) (d : Fin N × Fin N → ℝ)
    (hH : ∀ a b : ↥S, ReflTransGen (VoronoiArc G S d) a b) :
    ∃ α : TreeFamily G, IsDominant G α ∧
      (∃ ψ, BinaryCutPotential G S d α ψ) ∧ BinaryCutBound G S d α := by
  classical
  let R (x y : Fin N) := G x y ∧ (x ∉ S → ∀ z, G x z → d (x, z) ≤ d (x, y))
  have hOut (x : Fin N) (hx : x ∉ S) : ∃ y ∈ S, R x y := by
    obtain ⟨y, hy, hm⟩ := best_successor G d x (by
      obtain ⟨y, _, hy⟩ := outgoing_nonempty hConn S hS hG hx
      exact ⟨y, hy⟩)
    exact ⟨y, not_not.mp (mt (hG x y hy).mpr hx), hy, fun _ => hm⟩
  have hLeft (x y : ↥S) : ReflTransGen R x.val y.val := by
    induction hH x y with
    | refl => exact .refl
    | @tail u v _ he ih =>
      obtain ⟨c, _, hxc, hcy, hm⟩ := he
      refine (ih.tail ⟨hxc, fun hn => (hn u.property).elim⟩).tail ⟨hcy, fun hn z hz => ?_⟩
      exact hm z (not_not.mp (mt (hG c z hz).mpr hn)) hz
  have hR (x y : Fin N) : ReflTransGen R x y := by
    have go (a : ↥S) : ReflTransGen R a.val y := by
      by_cases hy : y ∈ S
      · exact hLeft a ⟨y, hy⟩
      · obtain ⟨b, hb, he⟩ := incoming_nonempty hConn S hS hG hy
        exact (hLeft a ⟨b, hb⟩).tail ⟨he, fun hn => (hn hb).elim⟩
    by_cases hx : x ∈ S
    · exact go ⟨x, hx⟩
    · obtain ⟨a, ha, he⟩ := hOut x hx
      exact (go ⟨a, ha⟩).head he
  have hChoice (x : Fin N) : ∃ q, x ∉ S → R x q := by
    by_cases hx : x ∉ S
    · obtain ⟨q, _, hq⟩ := hOut x hx
      exact ⟨q, fun _ => hq⟩
    · exact ⟨x, fun he => (hx he).elim⟩
  choose q hmax using hChoice
  let m (x : Fin N) := d (x, q x)
  have hm (x y) (hx : x ∉ S) (he : G x y) : d (x, y) ≤ m x := (hmax x hx).2 hx y he
  obtain ⟨α, hα, hopt⟩ := lexicographic_dominance
    (trees_of_strongly_connected hConn) (rightScore S d) (leftCost S d) (fun _ => 0)
  have hSat (r x : Fin N) (hx : x ≠ r) (hxs : x ∉ S) : d (x, (α r).parent x) = m x := by
    obtain ⟨T⟩ := trees_of_strongly_connected hR r
    let U : RootedTree G r := ⟨T.parent, T.root_fixed, fun x hx => (T.valid_edge x hx).1,
      T.reaches_root⟩
    apply score_eq_of_saturates S d m hm U _ (α r) (hopt r U).1 x hx hxs
    intro y hy hys
    exact le_antisymm (hm y _ hys (U.valid_edge y hy))
      ((T.valid_edge y hy).2 hys (q y) (hmax y hys).1)
  have hTwo (a c b) (ha : a ∈ S) (hc : c ∉ S) (hac : G a c) (hcb : G c b) :
      G_factor d α c + d (c, b) ≤ G_factor d α a + d (a, c) := by
    have hn : a ≠ c := fun he => hc (he ▸ ha)
    let U := rerootAlong (α a) hac hn
    have hA : score U (rightScore S d) = score (α c) (rightScore S d) := by
      apply Finset.sum_congr rfl
      intro x hx
      have hxc := (Finset.mem_erase.mp hx).1
      by_cases hxs : x ∈ S
      · simp [rightScore, hxs]
      · have hxa : x ≠ a := fun he => hxs (he.symm ▸ ha)
        simp [U, rerootAlong, update_of_ne hxa, update_of_ne hxc, rightScore, hxs,
          hSat a x hxa hxs, hSat c x hxc hxs]
    have hB := (hopt c U).2.1 hA
    have h := score_reroot (α a) hac hn d
    rw [score_split U S d, hA] at h
    have hle := hm c b hc hcb
    rw [hSat a c hn.symm hc] at h
    rw [factor_eq_score, factor_eq_score, score_split (α c) S d]
    linarith only [hB, h, hle]
  obtain ⟨ψ, hψ⟩ := potential_of_two_step S hG
    (fun _ => incoming_nonempty hConn S hS hG) d α (fun _ => 0)
    (by simpa using hTwo)
  exact ⟨α, hα, ⟨ψ, hψ⟩, binaryCutBound_of_potential hα hψ⟩


private theorem reaches_by_iterate {p : Fin N → Fin N} {r : Fin N}
    {x y : Fin N} (hxy : p x = y) (hy : ∃ k, (p^[k]) y = r) :
    ∃ k, (p^[k]) x = r := by
  obtain ⟨k, hk⟩ := hy
  exact ⟨k + 1, by rw [iterate_succ_apply, hxy, hk]⟩

private theorem two_step_to_root {a b : Fin N} (hab : a ≠ b)
    (hG : PureBipartite G {a, b}) (T : RootedTree G a) :
    T.parent (T.parent b) = a := by
  have hb : b ∈ ({a, b} : Finset (Fin N)) := by simp
  have he := T.valid_edge b hab.symm
  have hOut := (hG _ _ he).mp hb
  have hne : T.parent b ≠ a := fun h => hOut (by simp [h])
  have he' := T.valid_edge (T.parent b) hne
  have hIn := not_not.mp (mt (hG _ _ he').mpr hOut)
  rcases (Finset.mem_insert.mp hIn) with h | h
  · exact h
  · have hfix : (T.parent^[2]) b = b := by simpa [iterate_succ_apply] using h
    have hEven : (T.parent^[N * 2]) b = b := by
      rw [Nat.mul_comm, iterate_mul]
      exact iterate_fixed hfix N
    have hRoot : (T.parent^[N * 2]) b = a := by
      rw [show N * 2 = N + N by omega, iterate_add_apply, T.reaches_root]
    exact (hab (hRoot.symm.trans hEven)).elim

private theorem two_step_exists {a b : Fin N} (hab : a ≠ b)
    (hG : PureBipartite G {a, b}) (hConn : ∀ a b, ReflTransGen G a b) :
    ∃ c, G b c ∧ G c a := by
  obtain ⟨T⟩ := trees_of_strongly_connected hConn a
  have he := T.valid_edge b hab.symm
  have hc : T.parent b ≠ a := fun h => (hG _ _ he).mp (by simp) (by simp [h])
  refine ⟨T.parent b, he, ?_⟩
  exact (congrArg (G (T.parent b)) (two_step_to_root hab hG T)).mp (T.valid_edge _ hc)

/-- Build the tree by specifying the possible bridge from the other left vertex. -/
private def twoSideTree {a b r z : Fin N}
    (hab : a ≠ b) (hG : PureBipartite G {a, b})
    (hr : r = a ∨ G a r) (hbz : G b z) (q : Fin N → Fin N)
    (hq : ∀ x, x ∉ ({a, b} : Finset (Fin N)) → x ≠ r → G x (q x))
    (hz : z = r ∨ q z = a) : RootedTree G r := by
  let p (x : Fin N) := if x = r then r else if x = a then r else if x = b then z else q x
  have hp : p r = r := by simp [p]
  have ha : p a = r := by by_cases h : a = r <;> simp [p, h]
  have hbr : b ≠ r := by
    rcases hr with h | h
    · exact h.symm ▸ hab.symm
    · exact fun he => (hG a r h).mp (by simp) (by simp [← he])
  have hb : p b = z := by simp [p, hbr, hab.symm]
  have hzS := (hG b z hbz).mp (by simp)
  have hzReach : ∃ k, (p^[k]) z = r := by
    rcases hz with h | h
    · exact ⟨0, h⟩
    by_cases hzr : z = r
    · exact ⟨0, hzr⟩
    have hza : z ≠ a := fun he => hzS (by simp [he])
    have hzb : z ≠ b := fun he => hzS (by simp [he])
    exact reaches_by_iterate (y := a) (by simp [p, hzr, hza, hzb, h])
      ⟨1, by simpa using ha⟩
  have hbReach := reaches_by_iterate hb hzReach
  refine ⟨p, hp, fun x hxr => ?_, fun x => iterate_eq_fixed_of_exists hp ?_⟩
  · by_cases hxa : x = a
    · subst x
      exact ha ▸ hr.resolve_left (Ne.symm hxr)
    by_cases hxb : x = b
    · subst x
      exact hb ▸ hbz
    · simpa [p, hxr, hxa, hxb] using hq x (by simp [hxa, hxb]) hxr
  · by_cases hxr : x = r
    · exact ⟨0, hxr⟩
    by_cases hxa : x = a
    · subst x
      exact ⟨1, by simpa using ha⟩
    by_cases hxb : x = b
    · subst x
      exact hbReach
    have hxS : x ∉ ({a, b} : Finset (Fin N)) := by simp [hxa, hxb]
    have hIn := not_not.mp (mt (hG x _ (hq x hxS hxr)).mpr hxS)
    have hxq : p x = q x := by simp [p, hxr, hxa, hxb]
    rcases Finset.mem_insert.mp hIn with he | he
    · exact reaches_by_iterate (hxq.trans he) ⟨1, by simpa using ha⟩
    · exact reaches_by_iterate (hxq.trans (Finset.mem_singleton.mp he)) hbReach

private theorem twoSideTree_parent_right {a b r z : Fin N}
    (hab : a ≠ b) (hG : PureBipartite G {a, b})
    (hr : r = a ∨ G a r) (hbz : G b z) (q : Fin N → Fin N)
    (hq : ∀ x, x ∉ ({a, b} : Finset (Fin N)) → x ≠ r → G x (q x))
    (hz : z = r ∨ q z = a) {x : Fin N}
    (hx : x ∉ ({a, b} : Finset (Fin N))) (hxr : x ≠ r) :
    (twoSideTree hab hG hr hbz q hq hz).parent x = q x := by
  have hxa : x ≠ a := fun he => hx (by simp [he])
  have hxb : x ≠ b := fun he => hx (by simp [he])
  simp [twoSideTree, hxr, hxa, hxb]

private theorem right_sum_reroot {S : Finset (Fin N)} {a c : Fin N}
    (ha : a ∈ S) (hc : c ∉ S) (T : RootedTree G a) (h : G a c) (hac : a ≠ c)
    (w : Fin N × Fin N → ℝ) :
    score (rerootAlong T h hac) (rightScore S w) + w (c, T.parent c) =
      score T (rightScore S w) := by
  simpa [rightScore, ha, hc] using score_reroot T h hac (rightScore S w)

private theorem lex_two_step {S : Finset (Fin N)} {d w t : Fin N × Fin N → ℝ}
    {a c b : Fin N} {α : TreeFamily G} (ha : a ∈ S) (hc : c ∉ S)
    (hac : G a c) (hn : a ≠ c) (p : Fin N → ℝ) (k : ℝ)
    (hd : ∀ x y, d (x, y) = w (x, y) + k * t (x, y))
    (hA : score (rerootAlong (α a) hac hn) (rightScore S w) =
      score (α c) (rightScore S w))
    (hB : score (rerootAlong (α a) hac hn) (leftCost S d) ≤ score (α c) (leftCost S d))
    (hmax : w (c, b) ≤ w (c, (α a).parent c))
    (hcount : k * score (α c) (rightScore S t) + k * t (c, b) - p b ≤
      k * score (α a) (rightScore S t) - p a) :
    G_factor d α c + d (c, b) - p b ≤ G_factor d α a + d (a, c) - p a := by
  have hr (r) (T : RootedTree G r) :
      score T (rightScore S d) = score T (rightScore S w) + k * score T (rightScore S t) := by
    change (∑ x ∈ Finset.univ.erase r, rightScore S d (x, T.parent x)) =
      (∑ x ∈ Finset.univ.erase r, rightScore S w (x, T.parent x)) +
        k * ∑ x ∈ Finset.univ.erase r, rightScore S t (x, T.parent x)
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun x _ => by by_cases hx : x ∈ S <;> simp [rightScore, hx, hd])
  have hL := score_reroot (α a) hac hn (leftCost S d)
  simp [leftCost, ha, hc] at hL
  have hR := right_sum_reroot ha hc (α a) hac hn w
  rw [hA] at hR
  rw [factor_eq_score, factor_eq_score, score_split (α c) S d, score_split (α a) S d,
    hr, hr, hd c b]
  linarith only [hB, hmax, hcount, hL, hR]


private theorem no_two_cycle {r x : Fin N} (T : RootedTree G r) (hx : x ≠ r) :
    T.parent (T.parent x) ≠ x := by
  intro he
  have hfix : (T.parent^[2]) x = x := by simpa [iterate_succ_apply] using he
  have hEven : (T.parent^[N * 2]) x = x := by
    rw [Nat.mul_comm, iterate_mul]
    exact iterate_fixed hfix N
  have hRoot : (T.parent^[N * 2]) x = r := by
    rw [show N * 2 = N + N by omega, iterate_add_apply, T.reaches_root]
  exact hx (hEven.symm.trans hRoot)

private def headBonus (a : Fin N) (e : Fin N × Fin N) : ℝ := if e.2 = a then 1 else 0

private theorem twoLeft_maximizing (a b : Fin N) (hab : a ≠ b)
    (hG : PureBipartite G {a, b}) (hConn : ∀ x y, ReflTransGen G x y)
    (d : Fin N × Fin N → ℝ) (shift : ℝ) (hShift : 0 ≤ shift)
    (w : Fin N × Fin N → ℝ) (hw : ∀ x y, d (x, y) = w (x, y) + shift * headBonus a (x, y))
    (M : Fin N → ℝ) (Q : Fin N → Fin N)
    (hm : ∀ x y, x ∉ ({a, b} : Finset (Fin N)) → G x y → w (x, y) ≤ M x)
    (hq : ∀ x, x ∉ ({a, b} : Finset (Fin N)) →
      G x (Q x) ∧ w (x, Q x) = M x)
    (hpref : ∀ x, x ∉ ({a, b} : Finset (Fin N)) → G x a → w (x, a) = M x →
      Q x = a)
    (hall : shift ≠ 0 → ∀ z, G a z → Q z = a)
    (hbridge : (∃ z, G a z ∧ G z b ∧ w (z, b) = M z) ∧
      (∃ z, G b z ∧ G z a ∧ w (z, a) = M z)) :
    ∃ α : TreeFamily G, IsDominant G α ∧ ∃ ψ, BinaryCutPotential G {a, b} d α ψ := by
  classical
  let S : Finset (Fin N) := {a, b}
  let t := headBonus a
  let B := leftCost S d
  let D := rightScore S (fun e => (if shift = 0 then 0 else 1) * t e)
  let p (x : Fin N) := shift * t (x, x) - shift
  let Sat {r : Fin N} (T : RootedTree G r) := ∀ x, x ≠ r → x ∉ S → w (x, T.parent x) = M x
  have bridgeTree (u v z : Fin N) (huv : u ≠ v) (hS : ({u, v} : Finset (Fin N)) = S)
      (hvz : G v z) (hzu : G z u) (hzm : w (z, u) = M z) :
      ∃ T : RootedTree G u, Sat T ∧ T.parent v = z ∧
        ∀ x, x ∉ S → T.parent x = if x = z then u else Q x := by
    let f := update Q z u
    have hf (x : Fin N) (hx : x ∉ S) : G x (f x) ∧ w (x, f x) = M x := by
      by_cases he : x = z
      · subst x
        simpa [f] using And.intro hzu hzm
      · simpa [f, update_of_ne he] using hq x hx
    have hg : PureBipartite G {u, v} := hS.symm ▸ hG
    let T := twoSideTree huv hg (r := u) (Or.inl rfl) hvz f
      (fun x hx _ => (hf x (hS ▸ hx)).1) (Or.inr (update_self _ _ _))
    have hPar (x : Fin N) (hx : x ∉ S) : T.parent x = f x := by
      apply twoSideTree_parent_right huv hg _ hvz f _ _ (hS.symm ▸ hx)
      exact fun h => hx (by simp [← hS, h])
    exact ⟨T, fun x _ hx => by rw [hPar x hx]; exact (hf x hx).2,
      by simp [T, twoSideTree, huv.symm], fun x hx => by simp [hPar x hx, f, update]⟩
  have hSwap : ({b, a} : Finset (Fin N)) = S := by ext x; simp [S, or_comm]
  have satLeft (x : Fin N) (hx : x ∈ S) : ∃ T : RootedTree G x, Sat T := by
    rcases Finset.mem_insert.mp hx with h | h
    · subst x
      obtain ⟨z, hz, hza, hzm⟩ := hbridge.2
      obtain ⟨T, hT, _, _⟩ := bridgeTree a b z hab rfl hz hza hzm
      exact ⟨T, hT⟩
    · have hx' := Finset.mem_singleton.mp h
      subst x
      obtain ⟨z, hz, hzb, hzm⟩ := hbridge.1
      obtain ⟨T, hT, _, _⟩ := bridgeTree b a z hab.symm hSwap hz hzb hzm
      exact ⟨T, hT⟩
  have hS : S.Nonempty := ⟨a, by simp [S]⟩
  have hIn (c : Fin N) (hc : c ∉ S) := incoming_nonempty hConn S hS hG hc
  have satAll (r : Fin N) : ∃ T : RootedTree G r, Sat T := by
    by_cases hr : r ∈ S
    · exact satLeft r hr
    obtain ⟨x, hx, he⟩ := hIn r hr
    obtain ⟨T, hT⟩ := satLeft x hx
    have hn : x ≠ r := fun h => hr (h ▸ hx)
    refine ⟨rerootAlong T he hn, fun y hyr hy => ?_⟩
    have hyx : y ≠ x := fun h => hy (h.symm ▸ hx)
    simpa [rerootAlong, update_of_ne hyr, update_of_ne hyx] using hT y hyx hy
  let A := rightScore S w
  obtain ⟨α, hα, hopt⟩ := lexicographic_dominance
    (trees_of_strongly_connected hConn) A B D
  have hSat (r : Fin N) : Sat (α r) := by
    obtain ⟨T, hT⟩ := satAll r
    exact score_eq_of_saturates S w M hm T hT (α r) (hopt r T).1
  have point (x y) (hx : x ∉ S) (he : G x y) (hs : w (x, y) = M x) :
      t (x, y) ≤ t (x, Q x) := by
    by_cases hy : y = a
    · subst y
      rw [hpref x hx he hs]
    · by_cases h : Q x = a <;> simp [t, headBonus, hy, h]
  let f (x : Fin N) : ℝ := rightScore S t (x, Q x)
  let total := ∑ x, f x
  have hUp (r : Fin N) : score (α r) (rightScore S t) ≤ total - f r := by
    have hs := Finset.sum_erase_add Finset.univ f (Finset.mem_univ r)
    have hle : score (α r) (rightScore S t) ≤ ∑ x ∈ Finset.univ.erase r, f x := by
      apply Finset.sum_le_sum
      intro x hx
      have hxr := (Finset.mem_erase.mp hx).1
      by_cases hxs : x ∈ S
      · simp [rightScore, hxs, f]
      · simpa [rightScore, hxs, f] using point x _ hxs ((α r).valid_edge x hxr)
          (hSat r x hxr hxs)
    linarith only [hs, hle]
  have hLow (u v : Fin N) (huv : u ≠ v) (hSu : ({u, v} : Finset (Fin N)) = S)
      (hShift' : shift ≠ 0) :
      total - (1 - t (u, u)) ≤ score (α u) (rightScore S t) := by
    have hgu : PureBipartite G {u, v} := hSu.symm ▸ hG
    have hu : u ∈ S := hSu ▸ Finset.mem_insert_self _ _
    have hv : v ∈ S := hSu ▸ (by simp : v ∈ ({u, v} : Finset (Fin N)))
    let z := (α u).parent v
    have hvz := (α u).valid_edge v huv.symm
    have hzS : z ∉ S := (hG _ _ hvz).mp hv
    have hzu : (α u).parent z = u := two_step_to_root huv hgu (α u)
    have hzne : z ≠ u := fun he => hzS (he.symm ▸ hu)
    have hzuG : G z u := (congrArg (G z) hzu).mp ((α u).valid_edge z hzne)
    have hzm : w (z, u) = M z :=
      ((congrArg (fun y => w (z, y)) hzu).symm).trans (hSat u z hzne hzS)
    obtain ⟨T, hT, hpv, hpT⟩ := bridgeTree u v z huv hSu hvz hzuG hzm
    have hA : score T A = score (α u) A := by
      apply Finset.sum_congr rfl
      intro x hx
      have hxu := (Finset.mem_erase.mp hx).1
      by_cases hxs : x ∈ S <;> simp [A, rightScore, hxs, hT x hxu, hSat u x hxu]
    have hB : score T B = score (α u) B := by
      apply Finset.sum_congr rfl
      intro x hx
      have hxu := (Finset.mem_erase.mp hx).1
      by_cases hxs : x ∈ S
      · have hxv : x = v := by simpa [← hSu, hxu] using hxs
        subst x
        simp [B, hpv, z]
      · simp [B, leftCost, hxs]
    have hD := (hopt u T).2.2 hA hB
    change score T D ≤ score (α u) D at hD
    have hD' : score T (rightScore S t) ≤ score (α u) (rightScore S t) := by
      simpa [D, hShift'] using hD
    suffices h : total - (1 - t (u, u)) ≤ score T (rightScore S t) from h.trans hD'
    have hfe : f u = 0 := by simp [f, rightScore, hu]
    have hsum := Finset.sum_erase_add Finset.univ f (Finset.mem_univ u)
    have hsum' := Finset.sum_erase_add (Finset.univ.erase u) f
      (Finset.mem_erase.mpr ⟨hzne, Finset.mem_univ z⟩)
    let g (x : Fin N) := rightScore S t (x, T.parent x)
    have heq : ∑ x ∈ (Finset.univ.erase u).erase z, g x =
        ∑ x ∈ (Finset.univ.erase u).erase z, f x := by
      apply Finset.sum_congr rfl
      intro x hx
      by_cases hxs : x ∈ S
      · simp [g, f, rightScore, hxs]
      · simp [g, f, hpT x hxs, (Finset.mem_erase.mp hx).1]
    have hsumT := Finset.sum_erase_add (Finset.univ.erase u) g
      (Finset.mem_erase.mpr ⟨hzne, Finset.mem_univ z⟩)
    have hg : g z = t (u, u) := by simp [g, hpT z hzS, rightScore, hzS, t, headBonus]
    have hle : f z ≤ 1 := by
      by_cases he : Q z = a <;> simp [f, rightScore, hzS, t, headBonus, he]
    change total - (1 - t (u, u)) ≤ ∑ x ∈ Finset.univ.erase u, g x
    linarith only [hsum, hsum', hsumT, hfe, hg, hle, heq]
  refine ⟨α, hα, potential_of_two_step S hG hIn d α p ?_⟩
  intro u c v hu hc huc hcv
  have hn : u ≠ c := fun he => hc (he ▸ hu)
  let T := rerootAlong (α u) huc hn
  have hA : score T A = score (α c) A := by
    apply Finset.sum_congr rfl
    intro x hx
    have hxc := (Finset.mem_erase.mp hx).1
    by_cases hxs : x ∈ S
    · simp [A, rightScore, hxs]
    · have hxu : x ≠ u := fun he => hxs (he.symm ▸ hu)
      simp [A, T, rerootAlong, update_of_ne hxu, update_of_ne hxc, rightScore, hxs,
        hSat u x hxu hxs, hSat c x hxc hxs]
  have hB := (hopt c T).2.1 hA
  have hmax : w (c, v) ≤ w (c, (α u).parent c) := by
    rw [hSat u c hn.symm hc]
    exact hm c v hc hcv
  apply lex_two_step hu hc huc hn p shift hw hA hB hmax
  have htv : t (c, v) = t (v, v) := rfl
  change shift * score (α c) (rightScore S t) + shift * t (c, v) - (shift * t (v, v) - shift) ≤
    shift * score (α u) (rightScore S t) - (shift * t (u, u) - shift)
  rw [htv]
  by_cases hzero : shift = 0
  · simp [hzero]
  have hlower : total - (1 - t (u, u)) ≤ score (α u) (rightScore S t) := by
    rcases Finset.mem_insert.mp hu with he | he
    · subst u
      exact hLow a b hab rfl hzero
    · have he' := Finset.mem_singleton.mp he
      subst u
      exact hLow b a hab.symm hSwap hzero
  suffices hcount : score (α c) (rightScore S t) ≤ total - 1 by
    have hle : score (α c) (rightScore S t) ≤ score (α u) (rightScore S t) - t (u, u) := by
      linarith only [hlower, hcount]
    have hmul := mul_le_mul_of_nonneg_left hle hShift
    linarith only [hmul]
  by_cases hca : Q c = a
  · have hfc : f c = 1 := by simp [f, rightScore, hc, t, headBonus, hca]
    linarith only [hUp c, hfc]
  have hfc : f c = 0 := by simp [f, rightScore, hc, t, headBonus, hca]
  have hac : ¬ G a c := fun he => hca (hall hzero c he)
  have hane : a ≠ c := fun he => hc (he ▸ (show a ∈ S by simp [S]))
  let z := (α c).parent a
  have haz : G a z := (α c).valid_edge a hane
  have hzc : z ≠ c := fun he => hac (he ▸ haz)
  have hzS : z ∉ S := (hG _ _ haz).mp (by simp)
  have hza : (α c).parent z ≠ a := no_two_cycle (α c) hane
  have hfz : f z = 1 := by simp [f, rightScore, hzS, t, headBonus, hall hzero z haz]
  let g (x : Fin N) := rightScore S t (x, (α c).parent x)
  have hgz : g z = 0 := by simp [g, rightScore, hzS, t, headBonus, hza]
  have hle : ∑ x ∈ (Finset.univ.erase c).erase z, g x ≤
      ∑ x ∈ (Finset.univ.erase c).erase z, f x := by
    apply Finset.sum_le_sum
    intro x hx
    have hxc := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
    by_cases hxs : x ∈ S
    · simp [g, f, rightScore, hxs]
    · simpa [g, f, rightScore, hxs] using point x _ hxs ((α c).valid_edge x hxc)
        (hSat c x hxc hxs)
  have hcSum := Finset.sum_erase_add Finset.univ f (Finset.mem_univ c)
  have hzSum := Finset.sum_erase_add (Finset.univ.erase c) f
    (Finset.mem_erase.mpr ⟨hzc, Finset.mem_univ z⟩)
  have hgSum := Finset.sum_erase_add (Finset.univ.erase c) g
    (Finset.mem_erase.mpr ⟨hzc, Finset.mem_univ z⟩)
  change (∑ x ∈ Finset.univ.erase c, g x) ≤ total - 1
  linarith only [hle, hcSum, hzSum, hgSum, hfc, hfz, hgz]


private theorem separated_bridge {a b r : Fin N}
    (hab : a ≠ b) (hG : PureBipartite G {a, b}) (hr : r = a ∨ G a r)
    (Q : Fin N → Fin N) (hPart : ∀ x y, x ∈ ({a, b} : Finset (Fin N)) → G x y → Q y = x)
    (T : RootedTree G r) :
    let z := T.parent b
    z ∉ ({a, b} : Finset (Fin N)) ∧ z ≠ r ∧ Q z = b ∧ T.parent z = a := by
  have hbr : b ≠ r := by
    rcases hr with he | he
    · exact he.symm ▸ hab.symm
    · exact fun h => (hG a r he).mp (by simp) (by simp [← h])
  let z := T.parent b
  have hbz := T.valid_edge b hbr
  have hz := (hG b z hbz).mp (by simp)
  have hQz := hPart b z (by simp) hbz
  have hzr : z ≠ r := by
    rcases hr with he | he
    · exact fun h => hz (by simp [h, he])
    · intro h
      exact hab ((hPart a r (by simp) he).symm.trans (h ▸ hQz))
  have hze := T.valid_edge z hzr
  have h := not_not.mp (mt (hG z _ hze).mpr hz)
  refine ⟨hz, hzr, hQz, ?_⟩
  rcases Finset.mem_insert.mp h with h | h
  · exact h
  · exact (no_two_cycle T hbr (Finset.mem_singleton.mp h)).elim

private theorem twoLeft_separated [DecidableRel G] (a b : Fin N) (hab : a ≠ b)
    (hG : PureBipartite G {a, b}) (hConn : ∀ x y, ReflTransGen G x y)
    (d : Fin N × Fin N → ℝ) (shift : ℝ)
    (w : Fin N × Fin N → ℝ) (hw : ∀ x y, d (x, y) = w (x, y) + shift * headBonus a (x, y))
    (Q : Fin N → Fin N)
    (hq : ∀ x, x ∉ ({a, b} : Finset (Fin N)) →
      G x (Q x) ∧ ∀ y, G x y → y ≠ Q x → w (x, y) < w (x, Q x))
    (hPart : ∀ x y, x ∈ ({a, b} : Finset (Fin N)) → G x y → Q y = x) :
    ∃ α : TreeFamily G, IsDominant G α ∧ ∃ ψ, BinaryCutPotential G {a, b} d α ψ := by
  classical
  let S : Finset (Fin N) := {a, b}
  let t := headBonus a
  let A := rightScore S w
  let B := leftCost S d
  let p (x : Fin N) := shift * t (x, x) - shift
  let f (x : Fin N) : ℝ := rightScore S t (x, Q x)
  let total := ∑ x, f x
  obtain ⟨α, hα, hopt⟩ := lexicographic_dominance
    (trees_of_strongly_connected hConn) A B (fun _ => 0)
  have hSwap : ({b, a} : Finset (Fin N)) = S := by ext x; simp [S, or_comm]
  have bridge (u v r : Fin N) (huv : u ≠ v) (hSu : ({u, v} : Finset (Fin N)) = S)
      (hr : r = u ∨ G u r) :
      let z := (α r).parent v
      z ∉ S ∧ z ≠ r ∧ Q z = v ∧ (α r).parent z = u ∧
      (∀ x, x ∉ S → x ≠ r → x ≠ z → (α r).parent x = Q x) := by
    have hgu : PureBipartite G {u, v} := hSu.symm ▸ hG
    have hpart : ∀ x y, x ∈ ({u, v} : Finset (Fin N)) → G x y → Q y = x := hSu.symm ▸ hPart
    let T := α r
    let z := T.parent v
    have hbr : v ≠ r := by
      rcases hr with he | he
      · exact he.symm ▸ huv.symm
      · exact fun h => (hgu u r he).mp (by simp) (by simp [← h])
    have hvz := T.valid_edge v hbr
    obtain ⟨hz, hzr, hQz, hzu⟩ := separated_bridge huv hgu hr Q hpart T
    change z ∉ {u, v} at hz
    change z ≠ r at hzr
    change T.parent z = u at hzu
    have hzS : z ∉ S := hSu ▸ hz
    have hzuG : G z u := (congrArg (G z) hzu).mp (T.valid_edge z hzr)
    let F := update Q z u
    have hF (x : Fin N) (hx : x ∉ ({u, v} : Finset (Fin N))) (_ : x ≠ r) : G x (F x) := by
      by_cases he : x = z
      · subst x
        simpa [F] using hzuG
      · simpa [F, update_of_ne he] using (hq x (show x ∉ S from hSu ▸ hx)).1
    let U := twoSideTree huv hgu hr hvz F hF (Or.inr (update_self _ _ _))
    have hU (x : Fin N) (hx : x ∉ S) (hxr : x ≠ r) : U.parent x = F x :=
      twoSideTree_parent_right huv hgu hr hvz F hF _ (hSu.symm ▸ hx) hxr
    have hpoint (x : Fin N) (hx : x ∈ Finset.univ.erase r) :
        A (x, T.parent x) ≤ A (x, U.parent x) := by
      have hxr := (Finset.mem_erase.mp hx).1
      by_cases hxs : x ∈ S
      · simp [A, rightScore, hxs]
      by_cases hxz : x = z
      · subst x
        simp [hU z hzS hzr, F, hzu]
      · by_cases he : T.parent x = Q x
        · simp [hU x hxs hxr, F, update_of_ne hxz, he]
        · simpa [A, rightScore, hxs, hU x hxs hxr, F, update_of_ne hxz] using
            ((hq x hxs).2 _ (T.valid_edge x hxr) he).le
    have hEq := (Finset.sum_eq_sum_iff_of_le hpoint).mp
      (le_antisymm (Finset.sum_le_sum hpoint) (hopt r U).1)
    refine ⟨hzS, hzr, hQz, hzu, fun x hx hxr hxz => ?_⟩
    by_contra he
    have hlt := (hq x hx).2 _ (T.valid_edge x hxr) he
    have h := hEq x (by simp [hxr])
    change A (x, T.parent x) = A (x, U.parent x) at h
    rw [hU x hx hxr, show F x = Q x from update_of_ne hxz _ _] at h
    exact hlt.ne (by simpa [A, rightScore, hx] using h)
  have hCount (u v r : Fin N) (huv : u ≠ v) (hSu : ({u, v} : Finset (Fin N)) = S)
      (hr : r = u ∨ G u r) :
      score (α r) (rightScore S t) = total - f r + t (u, u) - t (v, v) := by
    let z := (α r).parent v
    obtain ⟨hz, hzr, hQz, hzu, hElse⟩ := bridge u v r huv hSu hr
    change z ∉ S at hz
    change z ≠ r at hzr
    change Q z = v at hQz
    change (α r).parent z = u at hzu
    let g (x : Fin N) := rightScore S t (x, (α r).parent x)
    have heq : ∑ x ∈ (Finset.univ.erase r).erase z, g x =
        ∑ x ∈ (Finset.univ.erase r).erase z, f x := by
      apply Finset.sum_congr rfl
      intro x hx
      obtain ⟨hxz, hxr, _⟩ := (Finset.mem_erase.mp hx).imp_right Finset.mem_erase.mp
      by_cases hxs : x ∈ S
      · simp [g, f, rightScore, hxs]
      · simp [g, f, hElse x hxs hxr hxz]
    have hrSum := Finset.sum_erase_add Finset.univ f (Finset.mem_univ r)
    have hzSum := Finset.sum_erase_add (Finset.univ.erase r) f
      (Finset.mem_erase.mpr ⟨hzr, Finset.mem_univ z⟩)
    have hgSum := Finset.sum_erase_add (Finset.univ.erase r) g
      (Finset.mem_erase.mpr ⟨hzr, Finset.mem_univ z⟩)
    have hgz : g z = t (u, u) := by simp [g, rightScore, hz, hzu, t, headBonus]
    have hfz : f z = t (v, v) := by simp [f, rightScore, hz, hQz, t, headBonus]
    change (∑ x ∈ Finset.univ.erase r, g x) = total - f r + t (u, u) - t (v, v)
    linarith only [hrSum, hzSum, hgSum, hgz, hfz, heq]
  have hIn (c : Fin N) (hc : c ∉ S) :=
    incoming_nonempty hConn S ⟨a, by simp [S]⟩ hG hc
  refine ⟨α, hα, potential_of_two_step S hG hIn d α p ?_⟩
  intro u c y hu hc huc hcy
  have hn : u ≠ c := fun he => hc (he ▸ hu)
  obtain ⟨v, huv, hSu⟩ : ∃ v, u ≠ v ∧ ({u, v} : Finset (Fin N)) = S := by
    rcases Finset.mem_insert.mp hu with he | he
    · subst u
      exact ⟨b, hab, rfl⟩
    · have he' := Finset.mem_singleton.mp he
      subst u
      exact ⟨a, hab.symm, hSwap⟩
  have hQu := hPart u c hu huc
  let z := (α u).parent v
  obtain ⟨_, _, hQz, _, hElse⟩ := bridge u v u huv hSu (Or.inl rfl)
  have hcz : c ≠ z := fun he => huv (hQu.symm.trans (he ▸ hQz))
  have hPar : (α u).parent c = u := (hElse c hc hn.symm hcz).trans hQu
  have hcu : G c u := hQu ▸ (hq c hc).1
  let T := rerootAlong (α u) huc hn
  let U := rerootAlong (α c) hcu hn.symm
  have hFwd := right_sum_reroot hu hc (α u) huc hn w
  change score T A + w (c, (α u).parent c) = score (α u) A at hFwd
  rw [hPar] at hFwd
  have hBack := score_reroot (α c) hcu hn.symm A
  have hZero : A (u, (α c).parent u) = 0 := by simp [A, rightScore, hu]
  have hW : A (c, u) = w (c, u) := by simp [A, rightScore, hc]
  change score U A + _ = _ + _ at hBack
  rw [hZero, hW] at hBack
  have hA : score T A = score (α c) A := by
    have h₁ := (hopt c T).1
    have h₂ := (hopt u U).1
    change score T A ≤ score (α c) A at h₁
    change score U A ≤ score (α u) A at h₂
    linarith only [h₁, h₂, hFwd, hBack]
  have hB := (hopt c T).2.1 hA
  have hmax : w (c, y) ≤ w (c, (α u).parent c) := by
    rw [hPar, ← hQu]
    by_cases he : y = Q c
    · rw [he]
    · exact ((hq c hc).2 y hcy he).le
  apply lex_two_step hu hc huc hn p shift hw hA hB hmax
  rw [hCount u v c huv hSu (Or.inr huc), hCount u v u huv hSu (Or.inl rfl)]
  have hfu : f u = 0 := by simp [f, rightScore, hu]
  have hfc : f c = t (u, u) := by simp [f, rightScore, hc, hQu, t, headBonus]
  have hty : headBonus a (c, y) = t (y, y) := rfl
  simp only [p, hfu, hfc, hty]
  ring_nf
  rfl


private def shiftedData (a : Fin N) (d : Fin N × Fin N → ℝ) (shift : ℝ)
    (e : Fin N × Fin N) : ℝ := d e - shift * headBonus a e

private def rightGap (G : Fin N → Fin N → Prop) [DecidableRel G]
    (a b : Fin N) (d : Fin N × Fin N → ℝ) (K : ℝ) (x : Fin N) : ℝ :=
  if G x a then if G x b then d (x, a) - d (x, b) else K else -K

private def Maximizing (G : Fin N → Fin N → Prop) (w : Fin N × Fin N → ℝ)
    (x y : Fin N) : Prop :=
  G x y ∧ ∀ z, G x z → w (x, z) ≤ w (x, y)

private theorem maximizing_iff_gap [DecidableRel G] {a b x : Fin N} (hab : a ≠ b)
    (hG : PureBipartite G {a, b}) (hx : x ∉ ({a, b} : Finset (Fin N)))
    (hOut : G x a ∨ G x b) (d : Fin N × Fin N → ℝ) {K shift : ℝ}
    (hlo : -K < shift) (hhi : shift < K) :
    (Maximizing G (shiftedData a d shift) x a ↔ shift ≤ rightGap G a b d K x) ∧
      (Maximizing G (shiftedData a d shift) x b ↔ rightGap G a b d K x ≤ shift) := by
  let w := shiftedData a d shift
  have hwa : w (x, a) = d (x, a) - shift := by simp [w, shiftedData, headBonus]
  have hwb : w (x, b) = d (x, b) := by simp [w, shiftedData, headBonus, hab.symm]
  have hy (y : Fin N) (he : G x y) : y = a ∨ y = b := by
    simpa using not_not.mp (mt (hG x y he).mpr hx)
  have hA : Maximizing G w x a ↔ G x a ∧ (G x b → w (x, b) ≤ w (x, a)) := by
    refine ⟨fun h => ⟨h.1, h.2 b⟩, fun h => ⟨h.1, fun y he => ?_⟩⟩
    rcases hy y he with hya | hyb
    · subst y
      rfl
    · subst y
      exact h.2 he
  have hB : Maximizing G w x b ↔ G x b ∧ (G x a → w (x, a) ≤ w (x, b)) := by
    refine ⟨fun h => ⟨h.1, h.2 a⟩, fun h => ⟨h.1, fun y he => ?_⟩⟩
    rcases hy y he with hya | hyb
    · subst y
      exact h.2 he
    · subst y
      rfl
  change (_ ↔ _) ∧ (_ ↔ _)
  rw [hA, hB, hwa, hwb]
  rcases hOut with ha | hb
  · by_cases hb : G x b
    · simp only [ha, hb, rightGap, ite_true, true_and, true_implies]
      exact ⟨⟨fun h => by linarith, fun h => by linarith⟩,
        ⟨fun h => by linarith, fun h => by linarith⟩⟩
    · simp [ha, hb, rightGap, hhi.le, hhi.not_ge]
  · by_cases ha : G x a
    · simp only [ha, hb, rightGap, ite_true, true_and, true_implies]
      exact ⟨⟨fun h => by linarith, fun h => by linarith⟩,
        ⟨fun h => by linarith, fun h => by linarith⟩⟩
    · simp [ha, hb, rightGap, hlo.le, hlo.not_ge]

private theorem twoLeft_saturated_of_maximizers [DecidableRel G]
    (a b : Fin N) (hab : a ≠ b) (hG : PureBipartite G {a, b})
    (hConn : ∀ x y, ReflTransGen G x y) (d : Fin N × Fin N → ℝ)
    (shift : ℝ) (hShift : 0 ≤ shift)
    (hbridge : (∃ z, G a z ∧ Maximizing G (shiftedData a d shift) z b) ∧
      (∃ z, G b z ∧ Maximizing G (shiftedData a d shift) z a))
    (hall : shift ≠ 0 → ∀ z, G a z → Maximizing G (shiftedData a d shift) z a) :
    ∃ α : TreeFamily G, IsDominant G α ∧ ∃ ψ, BinaryCutPotential G {a, b} d α ψ := by
  classical
  let S : Finset (Fin N) := {a, b}
  let w := shiftedData a d shift
  have hs : S.Nonempty := ⟨a, by simp [S]⟩
  have hex (x : Fin N) : ∃ y, x ∉ S → Maximizing G w x y := by
    by_cases hx : x ∉ S
    · by_cases ha : Maximizing G w x a
      · exact ⟨a, fun _ => ha⟩
      · obtain ⟨y, hy, hymax⟩ := best_successor G w x (by
          obtain ⟨y, _, he⟩ := outgoing_nonempty hConn S hs hG hx
          exact ⟨y, he⟩)
        exact ⟨y, fun _ => ⟨hy, hymax⟩⟩
    · exact ⟨x, fun he => (hx he).elim⟩
  let Q (x : Fin N) := if Maximizing G w x a then a else (hex x).choose
  have hq (x : Fin N) (hx : x ∉ S) : Maximizing G w x (Q x) := by
    by_cases ha : Maximizing G w x a
    · simp [Q, ha]
    · simpa [Q, ha] using (hex x).choose_spec hx
  let M (x : Fin N) := w (x, Q x)
  have eqMax (x y : Fin N) (hx : x ∉ S) (hy : Maximizing G w x y) : w (x, y) = M x :=
    le_antisymm ((hq x hx).2 y hy.1) (hy.2 (Q x) (hq x hx).1)
  have hw (x y : Fin N) : d (x, y) = w (x, y) + shift * headBonus a (x, y) := by
    simp [w, shiftedData]
  refine twoLeft_maximizing a b hab hG hConn d shift hShift w hw M Q ?_ ?_ ?_ ?_ ?_
  · exact fun x y hx he => (hq x hx).2 y he
  · exact fun x hx => ⟨(hq x hx).1, rfl⟩
  · intro x hx he hm
    have ha : Maximizing G w x a := ⟨he, fun y hy => ((hq x hx).2 y hy).trans_eq hm.symm⟩
    simp [Q, ha]
  · intro h z hz
    have he : Maximizing G w z a := hall h z hz
    simp [Q, he]
  · obtain ⟨⟨z, hz, hb⟩, ⟨z', hz', ha⟩⟩ := hbridge
    exact ⟨⟨z, hz, hb.1, eqMax z b ((hG a z hz).mp (by simp)) hb⟩,
      ⟨z', hz', ha.1, eqMax z' a ((hG b z' hz').mp (by simp)) ha⟩⟩

private theorem twoLeft_four_cases [DecidableRel G] (a b : Fin N) (hab : a ≠ b)
    (hG : PureBipartite G {a, b}) (hConn : ∀ x y, ReflTransGen G x y)
    (d : Fin N × Fin N → ℝ) :
    ∃ α : TreeFamily G, IsDominant G α ∧ ∃ ψ, BinaryCutPotential G {a, b} d α ψ := by
  classical
  let S : Finset (Fin N) := {a, b}
  let nbr (x : Fin N) := Finset.univ.filter (G x)
  obtain ⟨j, hj, hj'⟩ := two_step_exists hab.symm (by simpa [S, Finset.pair_comm] using hG) hConn
  obtain ⟨k, hk, hk'⟩ := two_step_exists hab hG hConn
  have haN : (nbr a).Nonempty := ⟨j, by simp [nbr, hj]⟩
  have hbN : (nbr b).Nonempty := ⟨k, by simp [nbr, hk]⟩
  -- The finite endpoints represent the two missing-arc infinities. Every
  -- shift chosen below lies strictly between these endpoints.
  let K := 1 + ∑ x : Fin N, |d (x, a) - d (x, b)|
  have hK : 0 < K := add_pos_of_pos_of_nonneg zero_lt_one
    (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have habs (x : Fin N) : |d (x, a) - d (x, b)| < K := by
    have h := Finset.single_le_sum (f := fun x => |d (x, a) - d (x, b)|)
      (fun y _ => abs_nonneg _) (Finset.mem_univ x)
    linarith only [h]
  let gap := rightGap G a b d K
  have loK (x : Fin N) (h : G x a) : -K < gap x := by
    by_cases hb : G x b <;>
      simp [gap, rightGap, h, hb, (abs_lt.mp (habs x)).1, neg_lt_self hK]
  have hiK (x : Fin N) (h : G x b) : gap x < K := by
    by_cases ha : G x a <;>
      simp [gap, rightGap, h, ha, (abs_lt.mp (habs x)).2, neg_lt_self hK]
  obtain ⟨l, hlm, hlow⟩ := Finset.exists_min_image (nbr a) gap haN
  obtain ⟨u, hum, hhigh⟩ := Finset.exists_max_image (nbr b) gap hbN
  let lower := gap l
  let upper := gap u
  have hl : G a l := (Finset.mem_filter.mp hlm).2
  have hu : G b u := (Finset.mem_filter.mp hum).2
  have hLower (x : Fin N) (h : G a x) : lower ≤ gap x := hlow x (by simp [nbr, h])
  have hUpper (x : Fin N) (h : G b x) : gap x ≤ upper := hhigh x (by simp [nbr, h])
  have hlK : lower < K := (hLower j hj).trans_lt (hiK j hj')
  have huK : -K < upper := (loK k hk').trans_le (hUpper k hk)
  have hout (x : Fin N) (hx : x ∉ S) : G x a ∨ G x b := by
    obtain ⟨y, hy, he⟩ := outgoing_nonempty hConn S ⟨a, by simp [S]⟩ hG hx
    rcases Finset.mem_insert.mp hy with h | h
    · exact Or.inl (h ▸ he)
    · exact Or.inr (Finset.mem_singleton.mp h ▸ he)
  have best (shift : ℝ) (h1 : -K < shift) (h2 : shift < K)
      (x : Fin N) (hx : x ∉ S) :=
    maximizing_iff_gap hab hG hx (hout x hx) d h1 h2
  have haS (x : Fin N) (h : G a x) : x ∉ S := (hG a x h).mp (by simp)
  have hbS (x : Fin N) (h : G b x) : x ∉ S := (hG b x h).mp (by simp)
  by_cases hOverlap : lower ≤ upper
  · by_cases hpos : 0 < lower
    · -- The positive endpoint, with the first left vertex preferred at ties.
      have hm := best lower (by linarith only [hK, hpos]) hlK
      exact twoLeft_saturated_of_maximizers a b hab hG hConn d lower hpos.le
        ⟨⟨l, hl, (hm l (haS l hl)).2.mpr le_rfl⟩,
          ⟨u, hu, (hm u (hbS u hu)).1.mpr hOverlap⟩⟩
        (fun _ x hx => (hm x (haS x hx)).1.mpr (hLower x hx))
    · by_cases hneg : upper < 0
      · -- Relabel the two vertices to apply the positive-endpoint argument.
        have hSwap : ({b, a} : Finset (Fin N)) = S := Finset.pair_comm _ _
        have hGb : PureBipartite G {b, a} := hSwap.symm ▸ hG
        have hbK : -upper < K := by linarith only [huK]
        have hbK' : -K < -upper := by linarith only [hneg, hK]
        have hg (x : Fin N) (hx : x ∉ S) : rightGap G b a d K x = -gap x := by
          rcases hout x hx with ha | hb
          · by_cases hb : G x b <;> simp [gap, rightGap, ha, hb]
          · by_cases ha : G x a <;> simp [gap, rightGap, ha, hb]
        have hm (x : Fin N) (hx : x ∉ S) :=
          maximizing_iff_gap hab.symm hGb (hSwap.symm ▸ hx) ((hout x hx).symm) d hbK' hbK
        have h₁ : Maximizing G (shiftedData b d (-upper)) u a := by
          apply (hm u (hbS u hu)).2.mpr
          rw [hg u (hbS u hu)]
        have h₂ : Maximizing G (shiftedData b d (-upper)) l b := by
          apply (hm l (haS l hl)).1.mpr
          rw [hg l (haS l hl)]
          exact neg_le_neg hOverlap
        have hAll (x : Fin N) (hx : G b x) : Maximizing G (shiftedData b d (-upper)) x b := by
          apply (hm x (hbS x hx)).1.mpr
          rw [hg x (hbS x hx)]
          exact neg_le_neg (hUpper x hx)
        simpa only [hSwap] using twoLeft_saturated_of_maximizers b a hab.symm hGb hConn d
          (-upper) (by linarith only [hneg]) ⟨⟨u, hu, h₁⟩, ⟨l, hl, h₂⟩⟩
          (fun _ => hAll)
      · -- Zero shift. Both bridges attain the primary maximum.
        have hm := best 0 (by linarith only [hK]) hK
        exact twoLeft_saturated_of_maximizers a b hab hG hConn d 0 le_rfl
          ⟨⟨l, hl, (hm l (haS l hl)).2.mpr (le_of_not_gt hpos)⟩,
            ⟨u, hu, (hm u (hbS u hu)).1.mpr (le_of_not_gt hneg)⟩⟩
          (fun h => (h rfl).elim)
  · -- Between disjoint thresholds, each right vertex has a unique preferred side.
    let shift := (lower + upper) / 2
    have hMid₁ : upper < shift := by dsimp [shift]; linarith only [lt_of_not_ge hOverlap]
    have hMid₂ : shift < lower := by dsimp [shift]; linarith only [lt_of_not_ge hOverlap]
    have hm := best shift (huK.trans hMid₁) (hMid₂.trans hlK)
    let w := shiftedData a d shift
    let Q (x : Fin N) := if shift < gap x then a else b
    have hPa (x : Fin N) (hx : G a x) : shift < gap x := hMid₂.trans_le (hLower x hx)
    have hPb (x : Fin N) (hx : G b x) : gap x < shift := (hUpper x hx).trans_lt hMid₁
    have hw (x y : Fin N) : d (x, y) = w (x, y) + shift * headBonus a (x, y) := by
      simp [w, shiftedData]
    refine twoLeft_separated a b hab hG hConn d shift w hw Q ?_ ?_
    · intro x hx
      obtain ⟨y, hy, he⟩ := incoming_nonempty hConn S ⟨a, by simp [S]⟩ hG hx
      have hne : shift ≠ gap x := by
        rcases Finset.mem_insert.mp hy with h | h
        · subst y
          exact (hPa x he).ne
        · have he' := Finset.mem_singleton.mp h
          subst y
          exact (hPb x he).ne'
      have hmax : Maximizing G w x (Q x) := by
        by_cases H : shift < gap x
        · simpa [Q, H] using (hm x hx).1.mpr H.le
        · simpa [Q, H] using (hm x hx).2.mpr (le_of_not_gt H)
      refine ⟨hmax.1, fun y hy hyQ => lt_of_le_of_ne (hmax.2 y hy) ?_⟩
      intro he
      have hyMax : Maximizing G w x y := ⟨hy, fun z hz => he ▸ hmax.2 z hz⟩
      have hys : y = a ∨ y = b := by simpa using not_not.mp (mt (hG x y hy).mpr hx)
      rcases hys with rfl | rfl
      · have hgt := lt_of_le_of_ne ((hm x hx).1.mp hyMax) hne
        change shift < gap x at hgt
        exact hyQ (by simp [Q, hgt])
      · have hlt := lt_of_le_of_ne ((hm x hx).2.mp hyMax) hne.symm
        change gap x < shift at hlt
        exact hyQ (by simp [Q, hlt.not_gt])
    · intro x y hx he
      rcases Finset.mem_insert.mp hx with h | h
      · subst x
        simp [Q, hPa y he]
      · have he' := Finset.mem_singleton.mp h
        subst x
        simp [Q, (hPb y he).not_gt]


private theorem pureBipartite_compl {S : Finset (Fin N)} (hG : PureBipartite G S) :
    PureBipartite G Sᶜ := by
  intro a b he
  simpa using (not_congr (hG a b he))

private theorem potential_compl_neg {S : Finset (Fin N)} {d : Fin N × Fin N → ℝ}
    {α : TreeFamily G} {ψ : Fin N → ℝ}
    (h : BinaryCutPotential G Sᶜ (fun e => -d e) α ψ) :
    BinaryCutPotential G S d α ψ := by
  intro a b he
  have hneg : G_factor (fun e => -d e) α a = -G_factor d α a := by
    simp only [G_factor, mul_neg, Finset.sum_neg_distrib]
  have h' := h a b he
  rw [hneg] at h'
  change ψ a - ψ b ≤ (cutIndicator S a - cutIndicator S b) * _
  by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;>
    simp [cutIndicator, ha, hb] at h' ⊢ <;> linarith only [h']

private theorem bipartite_minSideTwo_potential [DecidableRel G]
    (hConn : ∀ a b, ReflTransGen G a b) (S : Finset (Fin N))
    (hG : PureBipartite G S) (hTwo : S.card = 2 ∨ Sᶜ.card = 2)
    (d : Fin N × Fin N → ℝ) :
    ∃ α : TreeFamily G, IsDominant G α ∧ ∃ ψ, BinaryCutPotential G S d α ψ := by
  rcases hTwo with h | h
  · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp h
    exact twoLeft_four_cases a b hab hG hConn d
  · obtain ⟨a, b, hab, he⟩ := Finset.card_eq_two.mp h
    obtain ⟨α, hα, ψ, hψ⟩ := twoLeft_four_cases (G := G) a b hab
      (he ▸ pureBipartite_compl hG) hConn (fun e => -d e)
    exact ⟨α, hα, ψ, potential_compl_neg (he.symm ▸ hψ)⟩

/-- A pure bipartite cut with a two-vertex side has one dominant family and an
edgewise potential for every positive rate vector. -/
theorem bipartite_minSideTwo_conjectureC_all_N [DecidableRel G]
    (_hLoopless : ∀ a, ¬ G a a) (hConn : ∀ a b, ReflTransGen G a b)
    (S : Finset (Fin N)) (_hS : S.Nonempty) (_hSc : Sᶜ.Nonempty)
    (hG : PureBipartite G S) (hTwo : S.card = 2 ∨ Sᶜ.card = 2)
    (d : Fin N × Fin N → ℝ) :
    ∃ α : TreeFamily G, IsDominant G α ∧
      (∃ ψ, BinaryCutPotential G S d α ψ) ∧ BinaryCutBound G S d α := by
  obtain ⟨α, hα, ψ, hψ⟩ := bipartite_minSideTwo_potential hConn S hG hTwo d
  exact ⟨α, hα, ⟨ψ, hψ⟩, binaryCutBound_of_potential hα hψ⟩

/-- The bipartite two-vertex-side bound holds for arbitrary positive rates on
all parallel channels. -/
theorem multi_bipartite_minSideTwo_conjectureC_all_N {C : Type*} [Fintype C] [DecidableEq C]
    (M : MultiDigraph N C) (hConn : ∀ a b, ReflTransGen M.underlying a b)
    (S : Finset (Fin N)) (_hS : S.Nonempty) (_hSc : Sᶜ.Nonempty)
    (hG : PureBipartite M.underlying S) (hTwo : S.card = 2 ∨ Sᶜ.card = 2) (d : C → ℝ) :
    ∃ α : MultiTreeFamily M, MultiIsDominant M α ∧ MultiIsUniquelyConstructable M α ∧
      ∀ W : C → ℝ, (∀ c, 0 < W c) →
        (∑ r, multiAdjObs M W (cutIndicator S) r * MultiF_vec M W d r) ≤
          ∑ r, multiAdjObs M W (cutIndicator S) r * MultiG_factor d α r := by
  obtain ⟨sel, hsel⟩ := exists_cut_extremal_selection M S d
  obtain ⟨α, hα, ψ, hψ⟩ := bipartite_minSideTwo_potential hConn S hG hTwo
    (selectedArcData sel d)
  let β := liftFamily α sel
  have hβ : MultiIsDominant M β := liftFamily_isDominant hα sel
  refine ⟨β, hβ, multiIsDominant_implies_unique hβ, fun W hW => ?_⟩
  have hLift (r : Fin N) : MultiG_factor d β r =
      G_factor (selectedArcData sel d) α r :=
    liftFactor_eq sel d α r
  have hgap (c : C) : ψ (M.src c) - ψ (M.tgt c) ≤
      (cutIndicator S (M.src c) - cutIndicator S (M.tgt c)) *
        (MultiG_factor d β (M.src c) + d c) := by
    refine (hψ _ _ ⟨c, rfl, rfl⟩).trans ?_
    simp only [hLift, mul_add]
    exact add_le_add_right (hsel c) _
  have hz : (∑ c, multiTreeSum M W (M.src c) * W c * (ψ (M.src c) - ψ (M.tgt c))) = 0 := by
    have h := sum_multiAdjObs M W ψ (fun _ => 1)
    simp only [mul_one, multiAdjObs_eq_agg] at h
    rw [← h, sum_adjObs_eq_zero]
  rw [← sub_nonneg, ← Finset.sum_sub_distrib]
  simp_rw [← mul_sub]
  rw [multi_adjoint_trilinear_gap_all_N M W hW, ← hz]
  apply Finset.sum_le_sum
  intro c _
  rw [mul_assoc (multiTreeSum M W _ * W c)]
  exact mul_le_mul_of_nonneg_left (hgap c)
    (mul_nonneg (Finset.sum_nonneg fun T _ => Finset.prod_nonneg fun k _ => (hW _).le) (hW c).le)

/-- The dominant family for a bipartite two-vertex-side cut gives the Eq. (8)
covariance bound simultaneously at all positive rates. -/
theorem bipartite_minSideTwo_eq8_all_N [DecidableRel G]
    (hLoopless : ∀ a, ¬ G a a) (hConn : ∀ a b, ReflTransGen G a b)
    (S : Finset (Fin N)) (hS : S.Nonempty) (hSc : Sᶜ.Nonempty)
    (hG : PureBipartite G S) (hTwo : S.card = 2 ∨ Sᶜ.card = 2)
    (d : Fin N × Fin N → ℝ) :
    ∃ α : TreeFamily G, IsDominant G α ∧ IsUniquelyConstructable G α ∧
      ∀ W : Fin N → Fin N → ℝ, (∀ a b, G a b → 0 < W a b) →
        let Q r := adjObs G W (cutIndicator S) r / steadyState G W r
        (∑ r, steadyState G W r * Q r * logResponse G W d r) ≤
          covariance (steadyState G W) Q (G_factor d α) := by
  obtain ⟨α, hα, _, hbound⟩ :=
    bipartite_minSideTwo_conjectureC_all_N hLoopless hConn S hS hSc hG hTwo d
  refine ⟨α, hα, isDominant_implies_unique hα, fun W hW => ?_⟩
  exact (eq8_div_iff_zeroSum_bound G W
    (treeSum_pos_of_connected G W hConn hW) d _
    (sum_adjObs_eq_zero G W (cutIndicator S)) α).mpr (hbound W hW)


section Contraction

variable {K : ℕ} (π : Fin N → Fin K)

private def block (i : Fin K) : Finset (Fin N) := Finset.univ.filter fun x => π x = i

private theorem mem_block (i : Fin K) (x : Fin N) : x ∈ block π i ↔ π x = i := by
  simp [block]

private def internalCost (d : Fin N × Fin N → ℝ) (e : Fin N × Fin N) : ℝ :=
  if π e.1 = π e.2 then d e else 0

private def blockMarks {r : Fin N} (T : RootedTree G r) : Finset (Fin N) :=
  Finset.univ.filter fun x => x = r ∨ π (T.parent x) ≠ π x

private theorem mem_blockMarks {r : Fin N} (T : RootedTree G r) (x : Fin N) :
    x ∈ blockMarks π T ↔ x = r ∨ π (T.parent x) ≠ π x := by simp [blockMarks]

private def exitPenalty (e : Fin N × Fin N) : ℝ := if π e.1 = π e.2 then 0 else -1

private theorem score_exitPenalty {r : Fin N} (T : RootedTree G r) :
    score T (exitPenalty π) = 1 - (blockMarks π T).card := by
  have he : (Finset.univ.erase r).filter (fun x => π (T.parent x) ≠ π x) =
      (blockMarks π T).erase r := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, mem_blockMarks]
    tauto
  change (∑ x ∈ Finset.univ.erase r, exitPenalty π (x, T.parent x)) = _
  have hp (x : Fin N) : exitPenalty π (x, T.parent x) =
      if π (T.parent x) ≠ π x then (-1 : ℝ) else 0 := by
    by_cases h : π (T.parent x) = π x
    · change (if π x = π (T.parent x) then (0 : ℝ) else -1) = _
      rw [ite_eq_left h.symm, ite_eq_right (not_not_intro h)]
    · change (if π x = π (T.parent x) then (0 : ℝ) else -1) = _
      rw [ite_eq_right (Ne.symm h), ite_eq_left h]
  simp_rw [hp]
  rw [← Finset.sum_filter, he, Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem]
  · have hn : 1 ≤ (blockMarks π T).card :=
      Finset.card_pos.mpr ⟨r, (mem_blockMarks π T r).mpr (Or.inl rfl)⟩
    rw [Nat.cast_sub hn]
    ring
  · exact (mem_blockMarks π T r).mpr (Or.inl rfl)

private theorem blockMarks_surjective {r : Fin N} (T : RootedTree G r)
    (hπ : Surjective π) (i : Fin K) : ∃ x ∈ blockMarks π T, π x = i := by
  obtain ⟨x, hx⟩ := hπ i
  have go (k : ℕ) (y : Fin N) (hy : π y = i) (he : (T.parent^[k]) y = r) :
      ∃ x ∈ blockMarks π T, π x = i := by
    induction k generalizing y with
    | zero =>
      change y = r at he
      exact ⟨y, (mem_blockMarks π T y).mpr (Or.inl he), hy⟩
    | succ k ih =>
      by_cases h : π (T.parent y) = π y
      · exact ih _ (h.trans hy) (by simpa only [iterate_succ_apply] using he)
      · exact ⟨y, (mem_blockMarks π T y).mpr (Or.inr h), hy⟩
  exact go N x hx (T.reaches_root x)

private theorem blockMarks_card_ge {r : Fin N} (T : RootedTree G r) (hπ : Surjective π) :
    K ≤ (blockMarks π T).card := by
  have he : (blockMarks π T).image π = Finset.univ := by
    ext i
    simp only [Finset.mem_image, Finset.mem_univ, iff_true]
    exact blockMarks_surjective π T hπ i
  simpa [he] using Finset.card_image_le (s := blockMarks π T) (f := π)

private def ContractedArc (G : Fin N → Fin N → Prop) (i j : Fin K) : Prop :=
  i ≠ j ∧ ∃ x y, G x y ∧ π x = i ∧ π y = j

private theorem contracted_connected (hπ : Surjective π) (hConn : ∀ x y, ReflTransGen G x y) :
    ∀ i j, ReflTransGen (ContractedArc π G) i j := by
  intro i j
  obtain ⟨a, rfl⟩ := hπ i
  obtain ⟨b, rfl⟩ := hπ j
  induction hConn a b with
  | refl => exact .refl
  | @tail x y _ e ih =>
    by_cases h : π x = π y
    · exact h ▸ ih
    · exact ih.tail ⟨h, x, y, e, rfl, rfl⟩

private def expandTree {r : Fin N} (T : RootedTree (ContractedArc π G) (π r))
    (exit entry : Fin K → Fin N) (hExit : ∀ i, π (exit i) = i)
    (hRoot : exit (π r) = r)
    (hEntry : ∀ i, i ≠ π r → G (exit i) (entry i) ∧ π (entry i) = T.parent i)
    (L : ∀ x : Fin N, InducedInTree G (block π (π x)) x) : RootedTree G r := by
  let p (x : Fin N) :=
    if x = r then r else if x = exit (π x) then entry (π x) else (L (exit (π x))).parent x
  have hp : p r = r := by simp [p]
  have hne (x : Fin N) (hx : x ≠ exit (π x)) : x ≠ r := fun he => hx (by simp [he, hRoot])
  have hstep (x : Fin N) (hx : x ≠ exit (π x)) :
      G x (p x) ∧ π (p x) = π x := by
    have hm : x ∈ block π (π (exit (π x))) := (mem_block _ _ _).mpr (hExit _).symm
    have he := (L (exit (π x))).valid_edge x hm hx
    simpa [p, hx, hne x hx] using And.intro he.1
      (((mem_block _ _ _).mp he.2).trans (hExit _))
  have hex (i : Fin K) (hi : i ≠ π r) : p (exit i) = entry i := by
    have h : exit i ≠ r := fun he => hi ((hExit i).symm.trans (congrArg π he))
    simp [p, h, hExit]
  have hLocal (x : Fin N) : ∃ n, (p^[n]) x = exit (π x) := by
    let u := exit (π x)
    have hx : x ∈ block π (π u) := (mem_block _ _ _).mpr (hExit _).symm
    obtain ⟨n, hn⟩ := (L u).reaches_root x hx
    apply iterate_reaches_of_agree hx hn
    intro y hy hyu
    have hy' : π y = π x := ((mem_block _ _ _).mp hy).trans (hExit _)
    have hyne : y ≠ exit (π y) := by rwa [hy']
    have he := (L u).valid_edge y hy hyu
    refine ⟨?_, he.2⟩
    rw [show p y = (L (exit (π y))).parent y by simp only [p, ite_eq_right (hne y hyne), ite_eq_right hyne]]
    exact congrArg (fun i => (L (exit i)).parent y) hy'
  refine ⟨p, hp, fun x hx => ?_, fun x => iterate_eq_fixed_of_exists hp ?_⟩
  · by_cases he : x = exit (π x)
    · have hx' : π x ≠ π r := fun hi => hx (he.trans (hi.symm ▸ hRoot))
      have hh := (hEntry (π x) hx').1
      have hp' : p x = entry (π x) := by simp only [p, ite_eq_right hx, ite_eq_left he]
      exact (congrArg₂ G he.symm hp'.symm).mp hh
    · exact (hstep x he).1
  · have go (k : ℕ) (y : Fin N) (hy : (T.parent^[k]) (π y) = π r) : ∃ j, (p^[j]) y = r := by
      induction k generalizing y with
      | zero => exact ⟨(hLocal y).choose, (hLocal y).choose_spec.trans ((congrArg exit (show π y = π r from hy)).trans hRoot)⟩
      | succ k ih =>
        obtain ⟨n, hn⟩ := hLocal y
        by_cases h : π y = π r
        · exact ⟨n, hn.trans (h.symm ▸ hRoot)⟩
        have hh : (T.parent^[k]) (π (entry (π y))) = π r := by
          rw [(hEntry _ h).2]
          simpa only [iterate_succ_apply] using hy
        obtain ⟨j, hj⟩ := ih (entry (π y)) hh
        exact ⟨j + (n + 1), by rw [iterate_add_apply, iterate_succ_apply', hn, hex _ h, hj]⟩
    exact go K x (T.reaches_root (π x))

private theorem expandTree_parent {r : Fin N} (T : RootedTree (ContractedArc π G) (π r))
    (exit entry : Fin K → Fin N) (hExit : ∀ i, π (exit i) = i)
    (hRoot : exit (π r) = r)
    (hEntry : ∀ i, i ≠ π r → G (exit i) (entry i) ∧ π (entry i) = T.parent i)
    (L : ∀ x : Fin N, InducedInTree G (block π (π x)) x) (x : Fin N) :
    (expandTree π T exit entry hExit hRoot hEntry L).parent x =
      if x = r then r else if x = exit (π x) then entry (π x) else (L (exit (π x))).parent x :=
  rfl

private theorem expandTree_marks {r : Fin N} (T : RootedTree (ContractedArc π G) (π r))
    (exit entry : Fin K → Fin N) (hExit : ∀ i, π (exit i) = i) (hRoot : exit (π r) = r)
    (hEntry : ∀ i, i ≠ π r → G (exit i) (entry i) ∧ π (entry i) = T.parent i)
    (L : ∀ x : Fin N, InducedInTree G (block π (π x)) x) :
    blockMarks π (expandTree π T exit entry hExit hRoot hEntry L) = Finset.univ.image exit := by
  ext x
  rw [mem_blockMarks, expandTree_parent]
  have hm : x ∈ Finset.univ.image exit ↔ x = exit (π x) := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩
      rw [hExit]
    · exact fun he => ⟨π x, he.symm⟩
  rw [hm]
  by_cases hr : x = r
  · subst x
    simp [hRoot]
  by_cases he : x = exit (π x)
  · have hi : π x ≠ π r := fun hi => hr (he.trans (hi.symm ▸ hRoot))
    have hh : π (entry (π x)) ≠ π x := by
      rw [(hEntry _ hi).2]
      exact (T.valid_edge _ hi).1.symm
    refine ⟨fun _ => he, fun _ => Or.inr ?_⟩
    simpa only [ite_eq_right hr, ite_eq_left he] using hh
  · have h := ((L (exit (π x))).valid_edge x ((mem_block _ _ _).mpr (hExit _).symm) he).2
    have h' := ((mem_block _ _ _).mp h).trans (hExit (π x))
    simp [hr, he, h']


private theorem exact_blockMarks {r : Fin N} (T : RootedTree G r)
    (hπ : Surjective π) (h : (blockMarks π T).card = K) :
    ∃ exit : Fin K → Fin N, (∀ i, π (exit i) = i) ∧ exit (π r) = r ∧
      (∀ x, x ∈ blockMarks π T ↔ x = exit (π x)) := by
  have hs := blockMarks_surjective π T hπ
  choose exit hm he using hs
  have himage : (blockMarks π T).image π = Finset.univ := by
    ext i
    simp only [Finset.mem_image, Finset.mem_univ, iff_true]
    exact ⟨exit i, hm i, he i⟩
  have hinj : Set.InjOn π (blockMarks π T) :=
    Finset.card_image_iff.mp (by rw [himage, h]; simp)
  have hmem (x : Fin N) : x ∈ blockMarks π T ↔ x = exit (π x) :=
    ⟨fun hx => hinj hx (hm _) (he _).symm, fun e => e.symm ▸ hm _⟩
  exact ⟨exit, he, ((hmem r).mp ((mem_blockMarks π T r).mpr (Or.inl rfl))).symm, hmem⟩

private def compressTree {r : Fin N} (T : RootedTree G r)
    (exit : Fin K → Fin N) (he : ∀ i, π (exit i) = i) (hr : exit (π r) = r)
    (hm : ∀ x, x ∈ blockMarks π T ↔ x = exit (π x)) :
    RootedTree (ContractedArc π G) (π r) := by
  let q (i : Fin K) := π (T.parent (exit i))
  have hroot : q (π r) = π r := by simp [q, hr, T.root_fixed]
  have hex (i : Fin K) (hi : i ≠ π r) : exit i ≠ r := fun h => hi ((he i).symm.trans (congrArg π h))
  refine ⟨q, hroot, fun i hi => ?_, fun i => iterate_eq_fixed_of_exists hroot ?_⟩
  · have h : exit i ∈ blockMarks π T := (hm _).mpr (by rw [he])
    have hne := ((mem_blockMarks π T _).mp h).resolve_left (hex i hi)
    exact ⟨fun h => hne (h.symm.trans (he i).symm), exit i, T.parent (exit i),
      T.valid_edge _ (hex i hi), he i, rfl⟩
  · have go (k : ℕ) (x : Fin N) (hx : (T.parent^[k]) x = r) :
        ∃ l, (q^[l]) (π x) = π r := by
      induction k generalizing x with
      | zero => exact ⟨0, congrArg π hx⟩
      | succ k ih =>
        obtain ⟨l, hl⟩ := ih (T.parent x) (by simpa only [iterate_succ_apply] using hx)
        by_cases h : π (T.parent x) = π x
        · exact ⟨l, h ▸ hl⟩
        · have hmark := (hm x).mp ((mem_blockMarks π T x).mpr (Or.inr h))
          exact ⟨l + 1, by rw [iterate_succ_apply]; exact (congrArg (fun y => (q^[l]) (π (T.parent y)))
            hmark).symm.trans hl⟩
    exact go N (exit i) (T.reaches_root _) |> fun ⟨l, hl⟩ => ⟨l, he i ▸ hl⟩

private def extractBlockTree {r : Fin N} (T : RootedTree G r)
    (exit : Fin K → Fin N) (he : ∀ i, π (exit i) = i) (hr : exit (π r) = r)
    (hm : ∀ x, x ∈ blockMarks π T ↔ x = exit (π x)) (i : Fin K) :
    InducedInTree G (block π (π (exit i))) (exit i) := by
  let p := update T.parent (exit i) (exit i)
  have hstep (x : Fin N) (hx : π x = i) (hne : x ≠ exit i) :
      G x (T.parent x) ∧ π (T.parent x) = i := by
    have hx' : x ∉ blockMarks π T := fun h => hne (hx ▸ (hm x).mp h)
    have h := not_or.mp (mt (mem_blockMarks π T x).mpr hx')
    exact ⟨T.valid_edge x h.1, (not_not.mp h.2).trans hx⟩
  refine ⟨p, update_self _ _ _, fun x hx hne => ?_, fun x hx => ?_⟩
  · have heq := ((mem_block _ _ _).mp hx).trans (he i)
    have h := hstep x heq hne
    exact ⟨by simpa only [p, update_of_ne hne] using h.1,
      (mem_block _ _ _).mpr (by simpa only [p, update_of_ne hne] using h.2.trans (he i).symm)⟩
  · have go (k : ℕ) (y : Fin N) (hy : π y = i) (h : (T.parent^[k]) y = r) :
        ∃ l, (p^[l]) y = exit i := by
      induction k generalizing y with
      | zero =>
        change y = r at h
        subst y
        exact ⟨0, (hy ▸ hr).symm⟩
      | succ k ih =>
        by_cases hye : y = exit i
        · exact ⟨0, hye⟩
        obtain ⟨l, hl⟩ := ih (T.parent y) (hstep y hy hye).2
          (by simpa only [iterate_succ_apply] using h)
        exact ⟨l + 1, by rw [iterate_succ_apply, show p y = T.parent y from update_of_ne hye _ _, hl]⟩
    exact go N x (((mem_block _ _ _).mp hx).trans (he i)) (T.reaches_root x)

private def blockTreeScore {v : Fin N} (T : InducedInTree G (block π (π v)) v)
    (d : Fin N × Fin N → ℝ) : ℝ :=
  ∑ x ∈ (block π (π v)).erase v, d (x, T.parent x)

private theorem score_by_blocks {r : Fin N} (T : RootedTree G r)
    (exit : Fin K → Fin N) (he : ∀ i, π (exit i) = i) (hr : exit (π r) = r)
    (hm : ∀ x, x ∈ blockMarks π T ↔ x = exit (π x)) (d : Fin N × Fin N → ℝ) :
    score T (internalCost π d) =
      ∑ i, blockTreeScore π (extractBlockTree π T exit he hr hm i) d := by
  have hfilter (i : Fin K) : (Finset.univ.erase r).filter (fun x => π x = i ∧
      π (T.parent x) = π x) = (block π (π (exit i))).erase (exit i) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, mem_block, he]
    constructor
    · rintro ⟨hxr, hxi, hp⟩
      refine ⟨fun hx => ?_, hxi⟩
      have hmark := (hm x).mpr (hx.trans (congrArg exit hxi).symm)
      exact ((mem_blockMarks π T x).mp hmark).elim hxr (fun h => h hp)
    · rintro ⟨hxe, hxi⟩
      have hmark : x ∉ blockMarks π T := fun h => hxe (hxi ▸ (hm x).mp h)
      have hh := not_or.mp (mt (mem_blockMarks π T x).mpr hmark)
      exact ⟨hh.1, hxi, not_not.mp hh.2⟩
  change (∑ x ∈ Finset.univ.erase r, internalCost π d (x, T.parent x)) = _
  rw [← Finset.sum_fiberwise_of_maps_to (g := π) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)]
  apply Finset.sum_congr rfl
  intro i _
  have hp (x : Fin N) : internalCost π d (x, T.parent x) =
      if π (T.parent x) = π x then d (x, T.parent x) else 0 := by
    by_cases h : π (T.parent x) = π x
    · change (if π x = π (T.parent x) then d (x, T.parent x) else 0) = _
      rw [ite_eq_left h.symm, ite_eq_left h]
    · change (if π x = π (T.parent x) then d (x, T.parent x) else 0) = _
      rw [ite_eq_right (Ne.symm h), ite_eq_right h]
  simp_rw [hp]
  rw [← Finset.sum_filter, Finset.filter_filter, hfilter]
  apply Finset.sum_congr rfl
  intro x hx
  simp only [extractBlockTree, update_of_ne (Finset.mem_erase.mp hx).1]

private theorem score_by_exits {r : Fin N} (T : RootedTree G r)
    (exit : Fin K → Fin N) (he : ∀ i, π (exit i) = i) (hr : exit (π r) = r)
    (hm : ∀ x, x ∈ blockMarks π T ↔ x = exit (π x))
    (B : Fin N × Fin N → ℝ) (hB : ∀ x y, π x = π y → B (x, y) = 0) :
    score T B = ∑ i ∈ Finset.univ.erase (π r), B (exit i, T.parent (exit i)) := by
  let U := (Finset.univ.erase r).filter (fun x => π (T.parent x) ≠ π x)
  have hf : score T B = ∑ x ∈ U, B (x, T.parent x) := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro x hx hn
    apply hB
    exact (not_not.mp (fun he => hn (Finset.mem_filter.mpr ⟨hx, he⟩))).symm
  rw [hf]
  symm
  refine Finset.sum_bij (fun i _ => exit i) ?_ ?_ ?_ (by simp)
  · intro i hi
    have hri := (Finset.mem_erase.mp hi).1
    have hx : exit i ≠ r := fun h => hri ((he i).symm.trans (congrArg π h))
    have hmem := (hm (exit i)).mpr (by rw [he])
    exact Finset.mem_filter.mpr ⟨by simp [hx], ((mem_blockMarks π T _).mp hmem).resolve_left hx⟩
  · intro i _ j _ h
    exact (he i).symm.trans ((congrArg π h).trans (he j))
  · intro x hx
    obtain ⟨hxr, _⟩ := Finset.mem_erase.mp (Finset.mem_filter.mp hx).1
    have h := (hm x).mp ((mem_blockMarks π T x).mpr (Or.inr (Finset.mem_filter.mp hx).2))
    have hne : π x ≠ π r := fun heq => hxr (h.trans ((congrArg exit heq).trans hr))
    exact ⟨π x, by simp [hne], h.symm⟩


private theorem exists_best_blockTree (v : Fin N)
    (h : Nonempty (InducedInTree G (block π (π v)) v)) (d : Fin N × Fin N → ℝ) :
    ∃ L : InducedInTree G (block π (π v)) v, ∀ T : InducedInTree G (block π (π v)) v,
      blockTreeScore π T d ≤ blockTreeScore π L d := by
  classical
  let B := InducedInTree G (block π (π v)) v
  have : Finite B := Finite.of_injective (fun T : B => T.parent) (by
    intro T U h
    cases T
    cases U
    cases h
    rfl)
  let : Fintype B := Fintype.ofFinite B
  obtain ⟨L, _, hL⟩ := Finset.exists_max_image (Finset.univ : Finset B)
    (fun T => blockTreeScore π T d) ⟨h.some, Finset.mem_univ _⟩
  exact ⟨L, fun T => hL T (Finset.mem_univ _)⟩

private theorem quotient_has_potential {G' : Fin K → Fin K → Prop} [DecidableRel G']
    (hConn : ∀ a b, ReflTransGen G' a b)
    (S : Finset (Fin K)) (hS : S.Nonempty) (hSc : Sᶜ.Nonempty)
    (hG : PureBipartite G' S) (hCard : S.card ≤ 2)
    (d : Fin K × Fin K → ℝ) :
    ∃ α : TreeFamily G', IsDominant G' α ∧ ∃ ψ, BinaryCutPotential G' S d α ψ := by
  by_cases h : S.card = 2
  · exact bipartite_minSideTwo_potential hConn S hG (Or.inl h) d
  have hOne : S.card = 1 := by have := Finset.card_pos.mpr hS; omega
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hOne
  have hH (x y : ↥S) : ReflTransGen (VoronoiArc G' S d) x y := by
    have hx : x.val ∈ ({a} : Finset (Fin K)) := by simpa only [← ha] using x.property
    have hy : y.val ∈ ({a} : Finset (Fin K)) := by simpa only [← ha] using y.property
    have he : x = y := Subtype.ext ((Finset.mem_singleton.mp hx).trans
      (Finset.mem_singleton.mp hy).symm)
    subst y
    exact .refl
  obtain ⟨α, hα, hψ, _⟩ := bipartite_voronoiSC_conjectureC_all_N hConn S hS hSc hG d hH
  exact ⟨α, hα, hψ⟩

set_option maxHeartbeats 1200000 in
/-- Lift a certified quotient family after choosing an extremal representative
for each quotient arc. Internal block scores are charged to the exit arc,
except in the block of the root. -/
private theorem lift_contracted_potential [DecidableRel G]
    (hπ : Surjective π) (hConn : ∀ x y, ReflTransGen G x y)
    (S' : Finset (Fin K))
    (hQuot : ∀ d' : Fin K × Fin K → ℝ, ∃ α' : TreeFamily (ContractedArc π G),
      IsDominant (ContractedArc π G) α' ∧
        ∃ ψ', BinaryCutPotential (ContractedArc π G) S' d' α' ψ')
    (hLocal : ∀ v, Nonempty (InducedInTree G (block π (π v)) v))
    (d : Fin N × Fin N → ℝ) :
    ∃ α : TreeFamily G, IsDominant G α ∧ ∃ ψ,
      BinaryCutPotential G (Finset.univ.filter fun x => π x ∈ S') d α ψ := by
  classical
  let S := Finset.univ.filter fun x => π x ∈ S'
  let G' := ContractedArc π G
  choose L hL using (fun v => exists_best_blockTree π v (hLocal v) d)
  let cost (v : Fin N) := blockTreeScore π (L v) d
  let data (e : Fin N × Fin N) := d e + cost e.1
  have hSelect (i j : Fin K) :
      ∃ e : Fin N × Fin N, G' i j →
        G e.1 e.2 ∧ π e.1 = i ∧ π e.2 = j ∧
          ∀ f : Fin N × Fin N, G f.1 f.2 → π f.1 = i → π f.2 = j →
            (cutIndicator S' i - cutIndicator S' j) * data e ≤
              (cutIndicator S' i - cutIndicator S' j) * data f := by
    by_cases he : G' i j
    · let U := Finset.univ.filter (fun f : Fin N × Fin N =>
        G f.1 f.2 ∧ π f.1 = i ∧ π f.2 = j)
      let s (f : Fin N × Fin N) := (cutIndicator S' i - cutIndicator S' j) * data f
      obtain ⟨_, x, y, hxy, hx, hy⟩ := he
      obtain ⟨e, hm, hmin⟩ := Finset.exists_min_image U s ⟨(x, y), by simp [U, hxy, hx, hy]⟩
      obtain ⟨hev, hes, het⟩ := (Finset.mem_filter.mp hm).2
      exact ⟨e, fun _ => ⟨hev, hes, het, fun f hf hfs hft => hmin f (by simp [U, hf, hfs, hft])⟩⟩
    · obtain ⟨x, _⟩ := hπ i
      exact ⟨(x, x), fun h => (he h).elim⟩
  choose Z hZ using hSelect
  let d' (e : Fin K × Fin K) := data (Z e.1 e.2)
  obtain ⟨α', hDom', ψ', hψ'⟩ := hQuot d'
  obtain ⟨W, hW, hWopt⟩ := hDom'
  let w (e : Fin K × Fin K) := Real.log (W e.1 e.2)
  have hLog (i : Fin K) (T : RootedTree G' i) (h : T ≠ α' i) :
      score T w < score (α' i) w := by
    have hw (U : RootedTree G' i) : Real.exp (score U w) = treeWeight W U := by
      rw [treeWeight]
      change Real.exp (∑ x ∈ Finset.univ.erase i, Real.log (W x (U.parent x))) = _
      rw [Real.exp_sum]
      exact Finset.prod_congr rfl fun x hx =>
        Real.exp_log (hW _ _ (U.valid_edge x (Finset.mem_erase.mp hx).1))
    rw [← Real.exp_lt_exp, hw T, hw (α' i)]
    exact hWopt i T h
  -- First minimize exits, then expose the quotient tree and its selected
  -- representatives. The final level optimizes the internal tree scores
  -- with the exit vertices fixed.
  let B (e : Fin N × Fin N) : ℝ :=
    if π e.1 = π e.2 then 0 else
      w (π e.1, π e.2) - if e = Z (π e.1) (π e.2) then 0 else 1
  let D := internalCost π d
  have hB (x y : Fin N) (he : π x = π y) : B (x, y) = 0 := by simp [B, he]
  obtain ⟨α, hα, hopt⟩ := lexicographic_dominance
    (trees_of_strongly_connected hConn) (exitPenalty π) B D
  have hFactor (r : Fin N) : G_factor d α r = cost r + G_factor d' α' (π r) := by
    let Q := α' (π r)
    let X (i : Fin K) := if i = π r then r else (Z i (Q.parent i)).1
    let Y (i : Fin K) := if i = π r then r else (Z i (Q.parent i)).2
    have hX (i : Fin K) : π (X i) = i := by
      by_cases hi : i = π r
      · simp [X, hi]
      · simpa [X, hi] using (hZ _ _ (Q.valid_edge i hi)).2.1
    have hXr : X (π r) = r := by simp [X]
    have hY (i : Fin K) (hi : i ≠ π r) : G (X i) (Y i) ∧ π (Y i) = Q.parent i := by
      have he := hZ _ _ (Q.valid_edge i hi)
      simpa [X, Y, hi] using And.intro he.1 he.2.2.1
    let V := expandTree π Q X Y hX hXr hY L
    have hXinj : Injective X := fun i j he => (hX i).symm.trans ((congrArg π he).trans (hX j))
    have hVMarks : blockMarks π V = Finset.univ.image X := expandTree_marks π Q X Y hX hXr hY L
    have hVC : (blockMarks π V).card = K := by
      rw [hVMarks, Finset.card_image_of_injective _ hXinj, Finset.card_univ, Fintype.card_fin]
    have hVmem (x : Fin N) : x ∈ blockMarks π V ↔ x = X (π x) := by
      rw [hVMarks]
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨fun ⟨i, hi⟩ => by rw [← hi, hX], fun h => ⟨π x, h.symm⟩⟩
    have hVexit (i : Fin K) (hi : i ≠ π r) : V.parent (X i) = Y i := by
      have hx : X i ≠ r := fun he => hi ((hX i).symm.trans (congrArg π he))
      rw [expandTree_parent, ite_eq_right hx, hX, ite_eq_left rfl]
    have hAC : (blockMarks π (α r)).card = K := by
      have hh := (hopt r V).1
      change score V (exitPenalty π) ≤ score (α r) (exitPenalty π) at hh
      rw [score_exitPenalty, score_exitPenalty, hVC] at hh
      exact le_antisymm (by exact_mod_cast (by linarith only [hh] : ((blockMarks π (α r)).card : ℝ) ≤ K))
        (blockMarks_card_ge π (α r) hπ)
    have hA : score V (exitPenalty π) = score (α r) (exitPenalty π) := by
      rw [score_exitPenalty, score_exitPenalty, hVC, hAC]
    obtain ⟨exit, he, hr, hm⟩ := exact_blockMarks π (α r) hπ hAC
    let U := compressTree π (α r) exit he hr hm
    let e (i : Fin K) := (exit i, (α r).parent (exit i))
    let penalty (i : Fin K) : ℝ := if e i = Z i (U.parent i) then 0 else 1
    have hE (i : Fin K) : π (e i).1 = i ∧ π (e i).2 = U.parent i := ⟨he i, rfl⟩
    have hVB : score V B = score Q w := by
      rw [score_by_exits π V X hX hXr hVmem B hB]
      apply Finset.sum_congr rfl
      intro i hi
      have hir := (Finset.mem_erase.mp hi).1
      have hv := (Q.valid_edge i hir).1
      have hYi := (hY i hir).2
      have hProj (e : Fin N × Fin N) : (e.1, e.2) = e := rfl
      rw [hVexit i hir]
      simp only [B, hX, hYi, ite_eq_right hv]
      rw [show (X i, Y i) = Z i (Q.parent i) by simp only [X, Y, ite_eq_right hir, hProj]]
      simp
    have hUB : score (α r) B = score U w - ∑ i ∈ Finset.univ.erase (π r), penalty i := by
      rw [score_by_exits π (α r) exit he hr hm B hB]
      change _ = (∑ i ∈ Finset.univ.erase (π r), w (i, U.parent i)) - _
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      have hir := (Finset.mem_erase.mp hi).1
      have hu := (U.valid_edge i hir).1
      change B (e i) = _
      simp only [B, (hE i).1, (hE i).2, ite_eq_right hu, penalty]
    have hBopt := (hopt r V).2.1 hA
    change score V B ≤ score (α r) B at hBopt
    rw [hVB, hUB] at hBopt
    have hNonneg (i : Fin K) : 0 ≤ penalty i := by by_cases h : e i = Z i (U.parent i) <;> simp [penalty, h]
    have hSumNonneg := Finset.sum_nonneg (s := Finset.univ.erase (π r)) (fun i _ => hNonneg i)
    have hUQ : U = Q := by
      by_contra h
      have hlt := hLog _ U h
      linarith only [hBopt, hlt, hSumNonneg]
    have hSumZero : ∑ i ∈ Finset.univ.erase (π r), penalty i = 0 := by
      rw [hUQ] at hBopt
      linarith only [hBopt, hSumNonneg]
    have hEZ (i : Fin K) (hi : i ≠ π r) : e i = Z i (Q.parent i) := by
      have h := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hNonneg i)).mp hSumZero i (by simp [hi])
      by_contra hn
      have he : e i ≠ Z i (U.parent i) := by simpa [hUQ] using hn
      simp [penalty, he] at h
    have hEqualB : score V B = score (α r) B := by
      rw [hVB, hUB, hSumZero, sub_zero, hUQ]
    have hExitEqual (i : Fin K) : exit i = X i := by
      by_cases hi : i = π r
      · subst i
        exact hr.trans hXr.symm
      · simpa [e, X, hi] using congrArg Prod.fst (hEZ i hi)
    have hVD : score V D = ∑ i, cost (X i) := by
      rw [score_by_blocks π V X hX hXr hVmem d]
      apply Finset.sum_congr rfl
      intro i _
      change (∑ x ∈ (block π (π (X i))).erase (X i),
        d (x, (extractBlockTree π V X hX hXr hVmem i).parent x)) = _
      apply Finset.sum_congr rfl
      intro x hx
      obtain ⟨hxX, hxm⟩ := Finset.mem_erase.mp hx
      have hxi := ((mem_block _ _ _).mp hxm).trans (hX i)
      have hxr : x ≠ r := by
        intro h
        subst x
        exact hxX (hXr.symm.trans (congrArg X hxi))
      have heq : x ≠ X (π x) := fun heq => hxX (heq.trans (congrArg X hxi))
      simp only [extractBlockTree, update_of_ne hxX]
      rw [show V.parent x = _ from expandTree_parent π Q X Y hX hXr hY L x,
        ite_eq_right hxr, ite_eq_right heq]
      exact congrArg (fun j => d (x, (L (X j)).parent x)) hxi
    have hAD : score (α r) D = ∑ i, cost (exit i) := by
      have h₁ := (hopt r V).2.2 hA hEqualB
      change score V D ≤ score (α r) D at h₁
      rw [hVD, ← funext hExitEqual] at h₁
      refine le_antisymm ?_ h₁
      rw [score_by_blocks π (α r) exit he hr hm d]
      exact Finset.sum_le_sum fun i _ => hL (exit i) _
    let E (f : Fin N × Fin N) := if π f.1 = π f.2 then 0 else d f
    have hED : score (α r) d = score (α r) D + score (α r) E := by
      change (∑ x ∈ Finset.univ.erase r, d (x, (α r).parent x)) = _
      show _ = (∑ x ∈ Finset.univ.erase r, D (x, (α r).parent x)) +
        ∑ x ∈ Finset.univ.erase r, E (x, (α r).parent x)
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x _ => by
        by_cases hx : π x = π ((α r).parent x) <;> simp [D, E, internalCost, hx]
    have hExt : score (α r) E = ∑ i ∈ Finset.univ.erase (π r), d (e i) := by
      rw [score_by_exits π (α r) exit he hr hm E (fun x y h => by simp [E, h])]
      apply Finset.sum_congr rfl
      intro i hi
      have hn := (U.valid_edge i (Finset.mem_erase.mp hi).1).1
      change E (e i) = _
      simp [E, (hE i).1, (hE i).2, hn]
    have hsum := Finset.sum_erase_add Finset.univ (fun i => cost (exit i)) (Finset.mem_univ (π r))
    rw [hr] at hsum
    have hs : score Q d' = ∑ i ∈ Finset.univ.erase (π r), (d (e i) + cost (exit i)) := by
      apply Finset.sum_congr rfl
      intro i hi
      change data (Z i (Q.parent i)) = _
      rw [← hEZ i (Finset.mem_erase.mp hi).1]
    rw [Finset.sum_add_distrib] at hs
    rw [factor_eq_score, factor_eq_score]
    change score (α r) d = cost r + score Q d'
    linarith only [hED, hAD, hExt, hsum, hs]
  let ψ (x : Fin N) := ψ' (π x)
  refine ⟨α, hα, ψ, fun a b hab => ?_⟩
  have hInd (x : Fin N) : cutIndicator S x = cutIndicator S' (π x) := by simp [S, cutIndicator]
  change ψ' (π a) - ψ' (π b) ≤ (cutIndicator S a - cutIndicator S b) * _
  rw [hInd, hInd]
  by_cases he : π a = π b
  · simp [he]
  have hArc : G' (π a) (π b) := ⟨he, a, b, hab, rfl, rfl⟩
  refine (hψ' (π a) (π b) hArc).trans ?_
  have hh := (hZ _ _ hArc).2.2.2 (a, b) hab rfl rfl
  rw [hFactor]
  change _ ≤ (cutIndicator S' (π a) - cutIndicator S' (π b)) *
    (cost a + G_factor d' α' (π a) + d (a, b))
  change (cutIndicator S' (π a) - cutIndicator S' (π b)) * d' (π a, π b) ≤
    (cutIndicator S' (π a) - cutIndicator S' (π b)) * (d (a, b) + cost a) at hh
  simp only [mul_add] at hh ⊢
  linarith only [hh]

end Contraction


private def MonoArc (G : Fin N → Fin N → Prop) (S : Finset (Fin N)) (x y : Fin N) : Prop :=
  G x y ∧ (x ∈ S ↔ y ∈ S)

private def componentSetoid (S : Finset (Fin N)) (hSym : ∀ ⦃x y⦄, G x y → G y x) : Setoid (Fin N) where
  r := ReflTransGen (MonoArc G S)
  iseqv :=
    ⟨fun _ => .refl, fun h => by
      induction h with
      | refl => exact .refl
      | tail _ he ih => exact ih.head ⟨hSym he.1, he.2.symm⟩,
      fun h₁ h₂ => h₁.trans h₂⟩

private theorem mono_mem_iff {S : Finset (Fin N)} {x y : Fin N}
    (h : ReflTransGen (MonoArc G S) x y) : x ∈ S ↔ y ∈ S := by
  induction h with
  | refl => rfl
  | tail _ he ih => exact ih.trans he.2

private theorem induced_mono_path {S A : Finset (Fin N)} {r x : Fin N}
    (A' : InducedInTree G A r) (hA : A ⊆ S) (hx : x ∈ A) :
    ReflTransGen (MonoArc G S) x r :=
  induced_path A' hx fun y hy hyr =>
    ⟨(A'.valid_edge y hy hyr).1, iff_of_true (hA hy) (hA (A'.valid_edge y hy hyr).2)⟩

/-- One connected induced component, or a disjoint cover by two strongly
connected induced subgraphs. -/
def CutAtMostTwoComponents (G : Fin N → Fin N → Prop) (S : Finset (Fin N)) : Prop :=
  (∀ a ∈ S, Nonempty (InducedInTree G S a)) ∨
    ∃ A B : Finset (Fin N), S = A ∪ B ∧ A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧
      (∀ a ∈ A, Nonempty (InducedInTree G A a)) ∧
      (∀ b ∈ B, Nonempty (InducedInTree G B b))

private theorem component_cover {S : Finset (Fin N)} (hS : S.Nonempty)
    (hSide : CutAtMostTwoComponents G S) :
    ∃ a b, ∀ x ∈ S, ReflTransGen (MonoArc G S) x a ∨ ReflTransGen (MonoArc G S) x b := by
  rcases hSide with h | ⟨A, B, he, ⟨a, ha⟩, ⟨b, hb⟩, _, hA, hB⟩
  · obtain ⟨a, ha⟩ := hS
    obtain ⟨T⟩ := h a ha
    exact ⟨a, a, fun x hx => Or.inl (induced_mono_path T (fun _ h => h) hx)⟩
  · obtain ⟨T⟩ := hA a ha
    obtain ⟨U⟩ := hB b hb
    refine ⟨a, b, fun x hx => ?_⟩
    rcases Finset.mem_union.mp (he ▸ hx) with hx | hx
    · exact Or.inl (induced_mono_path T (he.symm ▸ Finset.subset_union_left) hx)
    · exact Or.inr (induced_mono_path U (he.symm ▸ Finset.subset_union_right) hx)

set_option maxHeartbeats 500000 in
private theorem bidirected_twoComponent_potential [DecidableRel G]
    (hSym : ∀ ⦃x y⦄, G x y → G y x) (hConn : ∀ a b, ReflTransGen G a b)
    (S : Finset (Fin N)) (hS : S.Nonempty) (hSc : Sᶜ.Nonempty)
    (hSide : CutAtMostTwoComponents G S) (d : Fin N × Fin N → ℝ) :
    ∃ α : TreeFamily G, IsDominant G α ∧ ∃ ψ, BinaryCutPotential G S d α ψ := by
  classical
  let Q := Quotient (componentSetoid S hSym)
  let : Fintype Q := Fintype.ofFinite Q
  let equiv : Q ≃ Fin (Fintype.card Q) := Fintype.equivFin Q
  let π (x : Fin N) := equiv (Quotient.mk (componentSetoid S hSym) x)
  have hπ : Surjective π := equiv.surjective.comp Quotient.mk_surjective
  have hπeq (x y : Fin N) : π x = π y ↔ ReflTransGen (MonoArc G S) x y :=
    ⟨fun h => Quotient.exact (equiv.injective h), fun h => congrArg equiv (Quotient.sound h)⟩
  let S' := S.image π
  have hmem (x : Fin N) : π x ∈ S' ↔ x ∈ S := by
    constructor
    · intro hx
      obtain ⟨y, hy, he⟩ := Finset.mem_image.mp hx
      exact (mono_mem_iff ((hπeq y x).mp he)).mp hy
    · exact fun hx => Finset.mem_image.mpr ⟨x, hx, rfl⟩
  have hS' : S'.Nonempty := hS.image π
  have hSc' : S'ᶜ.Nonempty := by
    obtain ⟨x, hx⟩ := hSc
    exact ⟨π x, Finset.mem_compl.mpr (mt (hmem x).mp (Finset.mem_compl.mp hx))⟩
  have hG' : PureBipartite (ContractedArc π G) S' := by
    rintro i j ⟨hne, x, y, hxy, rfl, rfl⟩
    rw [hmem, hmem]
    have h : ¬ (x ∈ S ↔ y ∈ S) := fun he => hne ((hπeq x y).mpr (.single ⟨hxy, he⟩))
    tauto
  obtain ⟨a, b, hab⟩ := component_cover hS hSide
  have hCard : S'.card ≤ 2 := by
    have hsub : S' ⊆ {π a, π b} := by
      intro i hi
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hi
      rcases hab x hx with h | h
      · exact Finset.mem_insert.mpr (Or.inl ((hπeq x a).mpr h))
      · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr ((hπeq x b).mpr h)))
    exact (Finset.card_le_card hsub).trans Finset.card_le_two
  have hLocal (r : Fin N) : Nonempty (InducedInTree G (block π (π r)) r) := by
    let R (x y : Fin N) :=
      if π x = π r then G x y ∧ π y = π r else y = r
    have hReach (x : Fin N) : ReflTransGen R x r := by
      by_cases hx : π x = π r
      · have hpath := (hπeq x r).mp hx
        induction hpath using ReflTransGen.head_induction_on with
        | refl => exact .refl
        | @head x y hxy _ ih =>
          have hSame := (hπeq x y).mpr (.single hxy)
          have hy := hSame.symm.trans hx
          exact (ih hy).head (by simpa [R, hx] using And.intro hxy.1 hy)
      · exact .single (by simp [R, hx])
    obtain ⟨T⟩ := tree_of_reachable hReach
    refine ⟨⟨T.parent, T.root_fixed, fun x hx hn => ?_, fun x _ => ⟨N, T.reaches_root x⟩⟩⟩
    have he := (mem_block _ _ _).mp hx
    have hT : G x (T.parent x) ∧ π (T.parent x) = π r := by
      simpa [R, he] using T.valid_edge x hn
    exact ⟨hT.1, (mem_block _ _ _).mpr hT.2⟩
  have he : (Finset.univ.filter fun x => π x ∈ S') = S := by ext x; simp [hmem]
  simpa only [he] using lift_contracted_potential π hπ hConn S'
    (quotient_has_potential (contracted_connected π hπ hConn) S' hS' hSc' hG' hCard) hLocal d

/-- A binary cut of a strongly connected bidirected graph has a uniform
dominant-family bound when one induced side has at most two components. -/
theorem bidirected_twoComponent_binaryCut_all_N [DecidableRel G]
    (_hLoopless : ∀ a, ¬ G a a) (hSym : ∀ x y, G x y ↔ G y x) (hConn : ∀ a b, ReflTransGen G a b)
    (S : Finset (Fin N)) (hS : S.Nonempty) (hSc : Sᶜ.Nonempty)
    (hSide : CutAtMostTwoComponents G S ∨ CutAtMostTwoComponents G Sᶜ)
    (d : Fin N × Fin N → ℝ) :
    ∃ α : TreeFamily G, IsDominant G α ∧ BinaryCutBound G S d α := by
  rcases hSide with h | h
  · obtain ⟨α, hα, ψ, hψ⟩ := bidirected_twoComponent_potential (by intro a b h; exact (hSym a b).mp h) hConn S hS hSc h d
    exact ⟨α, hα, binaryCutBound_of_potential hα hψ⟩
  · obtain ⟨α, hα, ψ, hψ⟩ := bidirected_twoComponent_potential (by intro a b h; exact (hSym a b).mp h) hConn Sᶜ hSc
      (by simpa using hS) h (fun e => -d e)
    exact ⟨α, hα, binaryCutBound_of_potential hα (potential_compl_neg hψ)⟩

private theorem cutAtMostTwo_of_card {S : Finset (Fin N)}
    (hS : S.Nonempty) (hcard : S.card ≤ 2) : CutAtMostTwoComponents G S := by
  by_cases h : S.card = 2
  · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp h
    refine Or.inr ⟨{a}, {b}, by ext x; simp, by simp, by simp, by simpa using hab, ?_, ?_⟩
    · exact fun x hx => singleton_induced a x hx
    · exact fun x hx => singleton_induced b x hx
  have he : S.card = 1 := by have := Finset.card_pos.mpr hS; omega
  obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp he
  exact Or.inl (fun x hx => singleton_induced a x hx)

/-- A cut with at most two vertices on either side satisfies the
uniform binary-cut bound on any strongly connected bidirected graph. -/
theorem bidirected_cardTwo_binaryCut_all_N [DecidableRel G]
    (hLoopless : ∀ a, ¬ G a a) (hSym : ∀ x y, G x y ↔ G y x) (hConn : ∀ a b, ReflTransGen G a b)
    (S : Finset (Fin N)) (hS : S.Nonempty) (hSc : Sᶜ.Nonempty)
    (hcard : S.card ≤ 2 ∨ Sᶜ.card ≤ 2) (d : Fin N × Fin N → ℝ) :
    ∃ α : TreeFamily G, IsDominant G α ∧ BinaryCutBound G S d α :=
  bidirected_twoComponent_binaryCut_all_N hLoopless hSym hConn S hS hSc
    (hcard.imp (cutAtMostTwo_of_card hS) (cutAtMostTwo_of_card hSc)) d

/-- Every nontrivial binary cut of a strongly connected bidirected graph with
at most five vertices has a dominant family simultaneously for all rates. -/
theorem bidirected_allCuts_N_le_five [DecidableRel G]
    (hN : N ≤ 5) (hLoopless : ∀ a, ¬ G a a) (hSym : ∀ x y, G x y ↔ G y x)
    (hConn : ∀ a b, ReflTransGen G a b)
    (S : Finset (Fin N)) (hS : S.Nonempty) (hSc : Sᶜ.Nonempty) (d : Fin N × Fin N → ℝ) :
    ∃ α : TreeFamily G, IsDominant G α ∧ BinaryCutBound G S d α := by
  have hcard : S.card + Sᶜ.card = N := by
    rw [Finset.card_compl, Fintype.card_fin, Nat.add_sub_of_le]
    simpa using Finset.card_le_univ S
  exact bidirected_cardTwo_binaryCut_all_N hLoopless hSym hConn S hS hSc (by omega) d

end

end FancherHorowitz
